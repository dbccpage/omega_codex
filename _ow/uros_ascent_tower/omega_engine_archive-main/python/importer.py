"""
--- yaml
title: importer
file_name: importer.py
file_location: ~/anomalon/anomalon_kernel/application/services/education/education/importer.py
status: Goo
invariance_level: Tier 0
logic_system: Subobject Classifier (Omega)
substrate: Python
---
"""

"""Education Engine Lesson Importer.

Imports lesson content from filesystem into the education database.

Usage:
    python -m backend.education.importer import_lessons 0_root/
    python -m backend.education.importer import_lesson 0_root/triangles_distinction_to_everything/lesson_001
"""

import argparse
import logging
import os
import re
from dataclasses import asdict
from pathlib import Path
from typing import Optional

from sqlalchemy import select
from sqlalchemy.orm import Session

from backend.education.db import Course, Lesson, Section, Unit
from backend.education.parser import SectionData, SectionParseError, SectionParser

logger = logging.getLogger(__name__)


class LessonImporter:
    """Imports lessons from filesystem into the education database."""

    def __init__(
        self,
        session: Session,
        schema_path: Optional[Path] = None,
        language: str = "en",
    ):
        """Initialize importer.

        Args:
            session: SQLAlchemy database session
            schema_path: Optional path to JSON schema for validation
            language: Language code for content (default: "en")
        """
        self.session = session
        self.parser = SectionParser(schema_path)
        self.language = language
        self.stats = {
            "courses_created": 0,
            "courses_updated": 0,
            "units_created": 0,
            "units_updated": 0,
            "lessons_created": 0,
            "lessons_updated": 0,
            "sections_created": 0,
            "sections_updated": 0,
            "sections_skipped": 0,
            "errors": 0,
        }

    def import_course_directory(
        self,
        root_dir: Path,
        course_code: Optional[str] = None,
        course_title: Optional[str] = None,
    ) -> dict:
        """Import all lessons from a course directory.

        Expected structure:
        root_dir/
            lesson_001/
                en/
                    001.0_master_outline.md
                    001.06_why_triangles_are_rigid.md
            lesson_002/
                en/
                    ...

        Args:
            root_dir: Root directory containing lesson_NNN folders
            course_code: Course code (default: derived from directory name)
            course_title: Course title (default: derived from directory name)

        Returns:
            Statistics dictionary
        """
        root_dir = Path(root_dir)

        if not root_dir.exists():
            raise FileNotFoundError(f"Directory not found: {root_dir}")

        # Derive course code and title from directory name if not provided
        if not course_code:
            course_code = root_dir.name.upper().replace(" ", "_")[:50]
        if not course_title:
            course_title = root_dir.name.replace("_", " ").title()

        # Get or create course
        course = self._get_or_create_course(course_code, course_title)

        # Find all lesson directories
        lesson_dirs = sorted(root_dir.glob("lesson_*"))

        if not lesson_dirs:
            logger.warning(f"No lesson directories found in {root_dir}")
            return self.stats

        logger.info(f"Found {len(lesson_dirs)} lesson directories")

        # Import each lesson
        for lesson_dir in lesson_dirs:
            try:
                self._import_lesson_directory(lesson_dir, course)
            except Exception as e:
                logger.error(f"Error importing {lesson_dir}: {e}")
                self.stats["errors"] += 1

        # Commit all changes
        self.session.commit()

        return self.stats

    def _get_or_create_course(self, course_code: str, title: str) -> Course:
        """Get existing course or create new one.

        Args:
            course_code: Unique course code
            title: Course title

        Returns:
            Course object
        """
        stmt = select(Course).where(Course.course_code == course_code)
        course = self.session.execute(stmt).scalar_one_or_none()

        if course:
            self.stats["courses_updated"] += 1
            course.title = title
        else:
            course = Course(
                course_code=course_code,
                title=title,
                language=self.language,
            )
            self.session.add(course)
            self.session.flush()  # Get the course_id
            self.stats["courses_created"] += 1
            logger.info(f"Created course: {course_code}")

        return course

    def _import_lesson_directory(self, lesson_dir: Path, course: Course) -> None:
        """Import a single lesson directory.

        Args:
            lesson_dir: Path to lesson_NNN directory
            course: Parent course
        """
        # Extract lesson number from directory name
        match = re.search(r"lesson_(\d+)", lesson_dir.name)
        if not match:
            logger.warning(f"Invalid lesson directory name: {lesson_dir.name}")
            return

        lesson_number = int(match.group(1))

        # Find language subdirectory
        lang_dir = lesson_dir / self.language
        if not lang_dir.exists():
            logger.warning(f"Language directory not found: {lang_dir}")
            return

        # Find all markdown files
        md_files = list(lang_dir.glob("*.md"))
        if not md_files:
            logger.warning(f"No markdown files found in {lang_dir}")
            return

        # Parse master outline first to get lesson metadata
        master_outline = None
        for md_file in md_files:
            if "master_outline" in md_file.name.lower():
                try:
                    master_outline = self.parser.parse_file(md_file)
                    break
                except SectionParseError as e:
                    logger.error(f"Error parsing master outline {md_file}: {e}")

        # Get or create unit (using part from master outline or default)
        unit_number = 1
        unit_title = f"Unit {unit_number}"
        if master_outline and master_outline.part:
            unit_number = master_outline.part
            unit_title = master_outline.part_title or f"Part {unit_number}"

        unit = self._get_or_create_unit(course, unit_number, unit_title)

        # Get or create lesson
        lesson = self._get_or_create_lesson(unit, lesson_number, master_outline, lesson_dir.name)

        # Import all section files
        for md_file in md_files:
            try:
                self._import_section_file(md_file, lesson)
            except SectionParseError as e:
                logger.error(f"Error parsing {md_file}: {e}")
                self.stats["errors"] += 1
            except Exception as e:
                logger.error(f"Error importing {md_file}: {e}")
                self.stats["errors"] += 1

    def _get_or_create_unit(self, course: Course, unit_number: int, title: str) -> Unit:
        """Get existing unit or create new one.

        Args:
            course: Parent course
            unit_number: Unit number
            title: Unit title

        Returns:
            Unit object
        """
        stmt = select(Unit).where(
            Unit.course_id == course.course_id,
            Unit.unit_number == unit_number,
        )
        unit = self.session.execute(stmt).scalar_one_or_none()

        if unit:
            self.stats["units_updated"] += 1
            unit.title = title
        else:
            unit = Unit(
                course_id=course.course_id,
                unit_number=unit_number,
                title=title,
            )
            self.session.add(unit)
            self.session.flush()
            self.stats["units_created"] += 1
            logger.info(f"Created unit: {title}")

        return unit

    def _get_or_create_lesson(
        self,
        unit: Unit,
        lesson_number: int,
        master_outline: Optional[SectionData],
        dir_name: str,
    ) -> Lesson:
        """Get existing lesson or create new one.

        Args:
            unit: Parent unit
            lesson_number: Lesson number
            master_outline: Parsed master outline (optional)
            dir_name: Directory name for fallback title

        Returns:
            Lesson object
        """
        lesson_code = f"{lesson_number:03d}"

        stmt = select(Lesson).where(Lesson.lesson_code == lesson_code)
        lesson = self.session.execute(stmt).scalar_one_or_none()

        title = dir_name.replace("_", " ").title()
        if master_outline and master_outline.title:
            title = master_outline.title

        if lesson:
            self.stats["lessons_updated"] += 1
            lesson.title = title
            if master_outline:
                lesson.learning_objectives = master_outline.learning_objectives or None
                lesson.one_minute_summary = master_outline.one_minute_summary
                lesson.lexicon = [{"term": e.term, "definition": e.definition} for e in master_outline.lexicon] or None
        else:
            lesson = Lesson(
                unit_id=unit.unit_id,
                lesson_number=lesson_number,
                lesson_code=lesson_code,
                title=title,
                learning_objectives=master_outline.learning_objectives if master_outline else None,
                one_minute_summary=master_outline.one_minute_summary if master_outline else None,
                lexicon=[{"term": e.term, "definition": e.definition} for e in master_outline.lexicon]
                if master_outline and master_outline.lexicon
                else None,
            )
            self.session.add(lesson)
            self.session.flush()
            self.stats["lessons_created"] += 1
            logger.info(f"Created lesson: {lesson_code} - {title}")

        return lesson

    def _import_section_file(self, file_path: Path, lesson: Lesson) -> None:
        """Import a single section file.

        Uses hash-based change detection to skip unchanged files.

        Args:
            file_path: Path to markdown file
            lesson: Parent lesson
        """
        # Parse the file
        data = self.parser.parse_file(file_path)

        # Check if section already exists
        section_code = f"{lesson.lesson_code}.{data.section:02d}"

        stmt = select(Section).where(Section.section_code == section_code)
        existing = self.session.execute(stmt).scalar_one_or_none()

        if existing:
            # Check if content has changed (hash-based)
            if existing.source_hash == data.source_hash:
                self.stats["sections_skipped"] += 1
                logger.debug(f"Skipped unchanged: {section_code}")
                return

            # Update existing section
            self._update_section(existing, data)
            self.stats["sections_updated"] += 1
            logger.info(f"Updated section: {section_code}")
        else:
            # Create new section
            self._create_section(lesson, data, section_code)
            self.stats["sections_created"] += 1
            logger.info(f"Created section: {section_code}")

    def _create_section(self, lesson: Lesson, data: SectionData, section_code: str) -> Section:
        """Create a new section record.

        Args:
            lesson: Parent lesson
            data: Parsed section data
            section_code: Computed section code

        Returns:
            Created Section object
        """
        section = Section(
            lesson_id=lesson.lesson_id,
            section_number=data.section,
            section_code=section_code,
            title=data.title,
            file_type=data.type,
            part_number=data.part,
            part_title=data.part_title,
            duration_minutes=data.duration_minutes,
            content_raw=data.content_raw,
            content_sections=[asdict(cs) for cs in data.content_sections] or None,
            big_idea=data.big_idea,
            summary=data.summary,
            lexicon=[asdict(e) for e in data.lexicon] or None,
            exercises=[asdict(e) for e in data.exercises] or None,
            precision_notes=data.precision_notes or None,
            physics_anchor=data.physics_anchor,
            next_section_code=data.next_section_code,
            prev_section_code=data.prev_section_code,
            source_file=data.source_file,
            source_hash=data.source_hash,
        )
        self.session.add(section)
        self.session.flush()
        return section

    def _update_section(self, section: Section, data: SectionData) -> None:
        """Update an existing section record.

        Args:
            section: Existing section to update
            data: New parsed section data
        """
        section.title = data.title
        section.file_type = data.type
        section.part_number = data.part
        section.part_title = data.part_title
        section.duration_minutes = data.duration_minutes
        section.content_raw = data.content_raw
        section.content_sections = [asdict(cs) for cs in data.content_sections] or None  # type: ignore[assignment]
        section.big_idea = data.big_idea
        section.summary = data.summary
        section.lexicon = [asdict(e) for e in data.lexicon] or None
        section.exercises = [asdict(e) for e in data.exercises] or None
        section.precision_notes = data.precision_notes or None
        section.physics_anchor = data.physics_anchor
        section.next_section_code = data.next_section_code
        section.prev_section_code = data.prev_section_code
        section.source_file = data.source_file
        section.source_hash = data.source_hash


def create_session():
    """Create database session for education database."""
    from sqlalchemy import create_engine
    from sqlalchemy.orm import sessionmaker

    # Get database URL from environment
    host = os.environ.get("PG_HOST", "localhost")
    port = os.environ.get("PG_PORT", "5432")
    user = os.environ.get("PG_USER", "postgres")
    password = os.environ.get("PG_PASSWORD", "password")

    database_url = f"postgresql://{user}:{password}@{host}:{port}/education"
    engine = create_engine(database_url)
    SessionLocal = sessionmaker(bind=engine)
    return SessionLocal()


def main():
    """CLI entry point."""
    parser = argparse.ArgumentParser(description="Education Engine Lesson Importer")
    parser.add_argument(
        "command",
        choices=["import_lessons", "import_lesson"],
        help="Command to run",
    )
    parser.add_argument(
        "path",
        type=Path,
        help="Path to course directory or lesson directory",
    )
    parser.add_argument(
        "--course-code",
        type=str,
        help="Course code (default: derived from directory name)",
    )
    parser.add_argument(
        "--course-title",
        type=str,
        help="Course title (default: derived from directory name)",
    )
    parser.add_argument(
        "--language",
        type=str,
        default="en",
        help="Language code (default: en)",
    )
    parser.add_argument(
        "--schema",
        type=Path,
        help="Path to JSON schema for validation",
    )
    parser.add_argument(
        "-v",
        "--verbose",
        action="store_true",
        help="Verbose output",
    )

    args = parser.parse_args()

    # Setup logging
    logging.basicConfig(
        level=logging.DEBUG if args.verbose else logging.INFO,
        format="%(levelname)s: %(message)s",
    )

    # Create session and importer
    session = create_session()
    importer = LessonImporter(
        session=session,
        schema_path=args.schema,
        language=args.language,
    )

    try:
        if args.command == "import_lessons":
            stats = importer.import_course_directory(
                args.path,
                course_code=args.course_code,
                course_title=args.course_title,
            )
        elif args.command == "import_lesson":
            # For single lesson import, we need to find the course directory
            course_dir = args.path.parent
            if course_dir.name.startswith("lesson_"):
                course_dir = course_dir.parent

            stats = importer.import_course_directory(
                course_dir,
                course_code=args.course_code,
                course_title=args.course_title,
            )

        # Print summary
        print("\nImport Summary:")
        print(f"  Courses: {stats['courses_created']} created, {stats['courses_updated']} updated")
        print(f"  Units: {stats['units_created']} created, {stats['units_updated']} updated")
        print(f"  Lessons: {stats['lessons_created']} created, {stats['lessons_updated']} updated")
        print(
            f"  Sections: {stats['sections_created']} created, {stats['sections_updated']} updated, {stats['sections_skipped']} skipped"
        )
        print(f"  Errors: {stats['errors']}")

    except Exception as e:
        logger.error(f"Import failed: {e}")
        session.rollback()
        raise
    finally:
        session.close()


if __name__ == "__main__":
    main()
