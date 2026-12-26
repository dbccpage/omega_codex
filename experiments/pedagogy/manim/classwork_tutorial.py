"""
Classwork Tutorial - Triangle Rigidity Complete Lesson
======================================================

10-30 minute comprehensive tutorial for classroom use.
Includes main concepts + worked practice problems.

Run: py -3.12 -m manim -pql classwork_tutorial.py [SceneName]
"""

from manim import *

# =============================================================================
# CONFIGURATION
# =============================================================================


class Config:
    """Shared configuration for animations."""
    PRIMARY = "#3B82F6"
    SECONDARY = "#10B981"
    ACCENT = "#F59E0B"
    DANGER = "#EF4444"
    MUTED = "#6B7280"
    NODE_COLOR = "#FBBF24"
    EDGE_COLOR = "#60A5FA"
    FILL_COLOR = "#3B82F680"
    CORRECT = "#22C55E"
    INCORRECT = "#EF4444"


# =============================================================================
# PART 1: INTRODUCTION - What We'll Learn
# =============================================================================


class LessonIntro(Scene):
    """
    Introduction and learning objectives.
    Duration: ~1 minute
    """

    def construct(self):
        # Title
        title = Text("Lesson 1: Triangle Rigidity", font_size=48, color=Config.PRIMARY)
        subtitle = Text("Why the Triangle is the Shape of Reality", font_size=28)
        header = VGroup(title, subtitle).arrange(DOWN, buff=0.3)

        self.play(Write(header), run_time=1.5)
        self.wait(1)
        self.play(header.animate.to_edge(UP))

        # Learning objectives
        objectives_title = Text("Learning Objectives", font_size=36, color=Config.SECONDARY)
        objectives_title.shift(UP * 1.5)

        objectives = VGroup(
            Text("1. Understand degrees of freedom (DOF)", font_size=24),
            Text("2. Apply the DOF = N - 3 formula", font_size=24),
            Text("3. Use the Triangle Inequality", font_size=24),
            Text("4. Calculate angles with Law of Cosines", font_size=24),
            Text("5. Compute area with Heron's Formula", font_size=24),
            Text("6. Distinguish intrinsic vs extrinsic properties", font_size=24),
        ).arrange(DOWN, aligned_edge=LEFT, buff=0.25)
        objectives.next_to(objectives_title, DOWN, buff=0.5)

        self.play(Write(objectives_title))
        for obj in objectives:
            self.play(Write(obj), run_time=0.6)

        self.wait(2)


# =============================================================================
# PART 2: Triangle Inequality
# =============================================================================


class TriangleInequality(Scene):
    """
    Triangle inequality theorem with examples.
    Duration: ~2 minutes
    """

    def construct(self):
        title = Text("Triangle Inequality", font_size=42)
        self.play(Write(title))
        self.wait(0.5)
        self.play(title.animate.to_edge(UP))

        # The rule
        rule = VGroup(
            Text("For ANY valid triangle with sides a, b, c:", font_size=28),
            Text("a + b > c", font_size=36, color=Config.PRIMARY),
            Text("(The sum of any two sides must exceed the third)", font_size=22, color=Config.MUTED),
        ).arrange(DOWN, buff=0.3)
        rule.shift(UP * 1)

        self.play(Write(rule), run_time=2)
        self.wait(1)

        # Clear for examples
        self.play(rule.animate.shift(UP * 1.5).scale(0.7))

        # Example 1: 3, 4, 5 - Valid
        ex1_title = Text("Example: 3, 4, 5", font_size=28)
        ex1_title.shift(LEFT * 3 + DOWN * 0.5)

        ex1_checks = VGroup(
            Text("3 + 4 = 7 > 5 ✓", font_size=22, color=Config.CORRECT),
            Text("3 + 5 = 8 > 4 ✓", font_size=22, color=Config.CORRECT),
            Text("4 + 5 = 9 > 3 ✓", font_size=22, color=Config.CORRECT),
        ).arrange(DOWN, aligned_edge=LEFT, buff=0.15)
        ex1_checks.next_to(ex1_title, DOWN, buff=0.3)

        ex1_result = Text("VALID triangle", font_size=24, color=Config.CORRECT)
        ex1_result.next_to(ex1_checks, DOWN, buff=0.3)

        # Example 2: 1, 2, 3 - Invalid
        ex2_title = Text("Example: 1, 2, 3", font_size=28)
        ex2_title.shift(RIGHT * 3 + DOWN * 0.5)

        ex2_checks = VGroup(
            Text("1 + 2 = 3 > 3 ✗", font_size=22, color=Config.INCORRECT),
            Text("NOT greater than 3!", font_size=22, color=Config.INCORRECT),
        ).arrange(DOWN, aligned_edge=LEFT, buff=0.15)
        ex2_checks.next_to(ex2_title, DOWN, buff=0.3)

        ex2_result = Text("DEGENERATE (flat line)", font_size=24, color=Config.INCORRECT)
        ex2_result.next_to(ex2_checks, DOWN, buff=0.3)

        self.play(Write(ex1_title), Write(ex2_title))
        self.play(Write(ex1_checks), Write(ex2_checks), run_time=1.5)
        self.play(Write(ex1_result), Write(ex2_result))
        self.wait(2)


class TriangleInequalityPractice(Scene):
    """
    Practice problem for triangle inequality.
    Duration: ~1.5 minutes
    """

    def construct(self):
        title = Text("Practice: Can these form triangles?", font_size=36, color=Config.ACCENT)
        title.to_edge(UP)
        self.add(title)

        # Problems
        problems = VGroup(
            Text("a) 5, 12, 13", font_size=28),
            Text("b) 2, 2, 5", font_size=28),
        ).arrange(DOWN, aligned_edge=LEFT, buff=0.5)
        problems.shift(LEFT * 3 + UP * 1)

        self.play(Write(problems))
        self.wait(1)

        # Pause text
        pause = Text("Pause and try it yourself!", font_size=24, color=Config.SECONDARY)
        pause.shift(UP * 0.5)
        self.play(Write(pause))
        self.wait(2)
        self.play(FadeOut(pause))

        # Solutions
        sol_a = VGroup(
            Text("a) 5 + 12 = 17 > 13 ✓", font_size=22, color=Config.CORRECT),
            Text("   5 + 13 = 18 > 12 ✓", font_size=22, color=Config.CORRECT),
            Text("   12 + 13 = 25 > 5 ✓", font_size=22, color=Config.CORRECT),
            Text("   YES - Valid triangle", font_size=24, color=Config.CORRECT),
        ).arrange(DOWN, aligned_edge=LEFT, buff=0.1)
        sol_a.shift(RIGHT * 1 + UP * 1)

        sol_b = VGroup(
            Text("b) 2 + 2 = 4 < 5 ✗", font_size=22, color=Config.INCORRECT),
            Text("   Sum doesn't exceed third side", font_size=22, color=Config.INCORRECT),
            Text("   NO - Cannot form triangle", font_size=24, color=Config.INCORRECT),
        ).arrange(DOWN, aligned_edge=LEFT, buff=0.1)
        sol_b.next_to(sol_a, DOWN, buff=0.5)

        self.play(Write(sol_a), run_time=1.5)
        self.wait(0.5)
        self.play(Write(sol_b), run_time=1.5)
        self.wait(2)


# =============================================================================
# PART 3: Degrees of Freedom
# =============================================================================


class DOFConcept(Scene):
    """
    Degrees of freedom explanation.
    Duration: ~2 minutes
    """

    def construct(self):
        title = Text("Degrees of Freedom (DOF)", font_size=42)
        self.play(Write(title))
        self.wait(0.5)
        self.play(title.animate.to_edge(UP))

        # Definition
        definition = VGroup(
            Text("DOF = How many independent ways", font_size=28),
            Text("a shape can deform internally", font_size=28),
            Text("(not counting translation and rotation)", font_size=22, color=Config.MUTED),
        ).arrange(DOWN, buff=0.2)
        definition.shift(UP * 1.5)

        self.play(Write(definition))
        self.wait(1)

        # The formula
        formula_box = VGroup(
            Text("For a polygon with N sides:", font_size=26),
            Text("Internal DOF = N - 3", font_size=40, color=Config.PRIMARY),
        ).arrange(DOWN, buff=0.2)
        box = SurroundingRectangle(formula_box, color=Config.PRIMARY, buff=0.3)
        formula_group = VGroup(box, formula_box)
        formula_group.shift(DOWN * 0.5)

        self.play(Create(box), Write(formula_box), run_time=1.5)
        self.wait(1)

        # Why -3?
        why_three = VGroup(
            Text("Why subtract 3?", font_size=24, color=Config.ACCENT),
            Text("2 translations (x, y) + 1 rotation = 3 rigid motions", font_size=20),
        ).arrange(DOWN, buff=0.15)
        why_three.shift(DOWN * 2.5)

        self.play(Write(why_three))
        self.wait(2)


class DOFExamples(Scene):
    """
    DOF for different polygons.
    Duration: ~1.5 minutes
    """

    def construct(self):
        title = Text("DOF = N - 3 in Action", font_size=36)
        title.to_edge(UP)
        self.add(title)

        # Triangle
        tri = RegularPolygon(3, color=Config.SECONDARY, stroke_width=4)
        tri.scale(0.7).shift(LEFT * 4 + DOWN * 0.5)
        tri_label = VGroup(
            Text("Triangle", font_size=22),
            Text("N = 3", font_size=20),
            Text("3 - 3 = 0", font_size=24, color=Config.SECONDARY),
            Text("RIGID", font_size=20, color=Config.SECONDARY),
        ).arrange(DOWN, buff=0.1)
        tri_label.next_to(tri, DOWN)

        # Square
        sq = RegularPolygon(4, color=Config.DANGER, stroke_width=4)
        sq.scale(0.7).shift(LEFT * 1 + DOWN * 0.5)
        sq_label = VGroup(
            Text("Square", font_size=22),
            Text("N = 4", font_size=20),
            Text("4 - 3 = 1", font_size=24, color=Config.DANGER),
            Text("1 DOF (wobbles)", font_size=20, color=Config.DANGER),
        ).arrange(DOWN, buff=0.1)
        sq_label.next_to(sq, DOWN)

        # Pentagon
        pent = RegularPolygon(5, color=Config.ACCENT, stroke_width=4)
        pent.scale(0.7).shift(RIGHT * 2 + DOWN * 0.5)
        pent_label = VGroup(
            Text("Pentagon", font_size=22),
            Text("N = 5", font_size=20),
            Text("5 - 3 = 2", font_size=24, color=Config.ACCENT),
            Text("2 DOF", font_size=20, color=Config.ACCENT),
        ).arrange(DOWN, buff=0.1)
        pent_label.next_to(pent, DOWN)

        # Hexagon
        hex_poly = RegularPolygon(6, color=Config.PRIMARY, stroke_width=4)
        hex_poly.scale(0.7).shift(RIGHT * 5 + DOWN * 0.5)
        hex_label = VGroup(
            Text("Hexagon", font_size=22),
            Text("N = 6", font_size=20),
            Text("6 - 3 = 3", font_size=24, color=Config.PRIMARY),
            Text("3 DOF", font_size=20, color=Config.PRIMARY),
        ).arrange(DOWN, buff=0.1)
        hex_label.next_to(hex_poly, DOWN)

        # Animate
        self.play(Create(tri), Write(tri_label))
        self.wait(0.3)
        self.play(Create(sq), Write(sq_label))
        self.wait(0.3)
        self.play(Create(pent), Write(pent_label))
        self.wait(0.3)
        self.play(Create(hex_poly), Write(hex_label))
        self.wait(1)

        # Highlight triangle
        highlight = SurroundingRectangle(VGroup(tri, tri_label), color=Config.SECONDARY, buff=0.2)
        key_point = Text("Only the triangle has 0 internal DOF!", font_size=28, color=Config.SECONDARY)
        key_point.to_edge(DOWN)

        self.play(Create(highlight), Write(key_point))
        self.wait(2)


class DOFPractice(Scene):
    """
    Practice problem for DOF.
    Duration: ~1.5 minutes
    """

    def construct(self):
        title = Text("Practice: Rigidity Calculation", font_size=36, color=Config.ACCENT)
        title.to_edge(UP)
        self.add(title)

        # Problem
        problem = VGroup(
            Text("A structure has 5 nodes and 6 edges in 2D.", font_size=26),
            Text("", font_size=20),
            Text("2D formula: DOF = 2n - e - 3", font_size=24, color=Config.PRIMARY),
            Text("where n = nodes, e = edges", font_size=20, color=Config.MUTED),
        ).arrange(DOWN, buff=0.2)
        problem.shift(UP * 1)

        self.play(Write(problem))
        self.wait(1)

        questions = VGroup(
            Text("a) Calculate the internal DOF", font_size=24),
            Text("b) Is it rigid, under-constrained, or over-constrained?", font_size=24),
        ).arrange(DOWN, aligned_edge=LEFT, buff=0.3)
        questions.next_to(problem, DOWN, buff=0.5)

        self.play(Write(questions))

        # Pause
        pause = Text("Pause and calculate!", font_size=24, color=Config.SECONDARY)
        pause.shift(DOWN * 1.5)
        self.play(Write(pause))
        self.wait(2)
        self.play(FadeOut(pause))

        # Solution
        solution = VGroup(
            Text("Solution:", font_size=26, color=Config.SECONDARY),
            Text("DOF = 2(5) - 6 - 3 = 10 - 6 - 3 = 1", font_size=24),
            Text("", font_size=16),
            Text("a) DOF = 1", font_size=24, color=Config.CORRECT),
            Text("b) Under-constrained (can still deform)", font_size=24, color=Config.CORRECT),
        ).arrange(DOWN, aligned_edge=LEFT, buff=0.15)
        solution.shift(DOWN * 1.5)

        self.play(Write(solution), run_time=2)
        self.wait(2)


# =============================================================================
# PART 4: Law of Cosines
# =============================================================================


class LawOfCosines(Scene):
    """
    Law of Cosines explanation.
    Duration: ~2 minutes
    """

    def construct(self):
        title = Text("Law of Cosines", font_size=42)
        self.play(Write(title))
        self.wait(0.5)
        self.play(title.animate.to_edge(UP))

        # The formula
        formula = Text("c² = a² + b² - 2ab·cos(C)", font_size=36, color=Config.PRIMARY)
        formula.shift(UP * 1.5)

        self.play(Write(formula))
        self.wait(1)

        # Triangle diagram
        A = LEFT * 1.5 + DOWN * 1
        B = RIGHT * 1.5 + DOWN * 1
        C = UP * 0.5 + LEFT * 0.5

        triangle = Polygon(A, B, C, fill_color=Config.FILL_COLOR, fill_opacity=0.3,
                           stroke_color=Config.EDGE_COLOR, stroke_width=3)

        # Labels
        label_a = Text("a", font_size=22, color=Config.PRIMARY)
        label_a.next_to(Line(B, C).get_center(), RIGHT, buff=0.15)
        label_b = Text("b", font_size=22, color=Config.SECONDARY)
        label_b.next_to(Line(A, C).get_center(), LEFT, buff=0.15)
        label_c = Text("c", font_size=22, color=Config.ACCENT)
        label_c.next_to(Line(A, B).get_center(), DOWN, buff=0.15)

        angle_arc = Arc(radius=0.3, start_angle=PI + 0.3, angle=-0.8,
                        arc_center=C, color=Config.ACCENT)
        label_C = Text("C", font_size=20, color=Config.ACCENT)
        label_C.next_to(angle_arc, DOWN, buff=0.15)

        tri_group = VGroup(triangle, label_a, label_b, label_c, angle_arc, label_C)
        tri_group.shift(DOWN * 0.5)

        self.play(Create(triangle), Write(label_a), Write(label_b), Write(label_c))
        self.play(Create(angle_arc), Write(label_C))
        self.wait(1)

        # Rearranged formula
        rearranged_title = Text("To find angle C:", font_size=24)
        rearranged_title.shift(DOWN * 2.5 + LEFT * 2)

        rearranged = Text("cos(C) = (a² + b² - c²) / (2ab)", font_size=28, color=Config.SECONDARY)
        rearranged.next_to(rearranged_title, RIGHT, buff=0.3)

        self.play(Write(rearranged_title), Write(rearranged))
        self.wait(2)


class LawOfCosinesPractice(Scene):
    """
    Worked example with Law of Cosines.
    Duration: ~2 minutes
    """

    def construct(self):
        title = Text("Practice: Finding an Angle", font_size=36, color=Config.ACCENT)
        title.to_edge(UP)
        self.add(title)

        # Problem
        problem = Text("Triangle with a = 5, b = 7, c = 8. Find angle C.", font_size=26)
        problem.shift(UP * 2)
        self.play(Write(problem))

        # Step by step
        step1 = VGroup(
            Text("Step 1: Use the formula", font_size=22, color=Config.MUTED),
            Text("cos(C) = (a² + b² - c²) / (2ab)", font_size=24),
        ).arrange(DOWN, aligned_edge=LEFT, buff=0.1)
        step1.shift(UP * 0.5 + LEFT * 2)

        step2 = VGroup(
            Text("Step 2: Substitute", font_size=22, color=Config.MUTED),
            Text("cos(C) = (5² + 7² - 8²) / (2 × 5 × 7)", font_size=24),
            Text("cos(C) = (25 + 49 - 64) / 70", font_size=24),
            Text("cos(C) = 10 / 70 = 1/7", font_size=24),
        ).arrange(DOWN, aligned_edge=LEFT, buff=0.1)
        step2.next_to(step1, DOWN, buff=0.4)

        step3 = VGroup(
            Text("Step 3: Take inverse cosine", font_size=22, color=Config.MUTED),
            Text("C = arccos(1/7) ≈ 81.79°", font_size=28, color=Config.CORRECT),
            Text("C ≈ 82°", font_size=32, color=Config.CORRECT),
        ).arrange(DOWN, aligned_edge=LEFT, buff=0.1)
        step3.next_to(step2, DOWN, buff=0.4)

        self.play(Write(step1), run_time=1.5)
        self.wait(0.5)
        self.play(Write(step2), run_time=2)
        self.wait(0.5)
        self.play(Write(step3), run_time=1.5)
        self.wait(2)


# =============================================================================
# PART 5: Heron's Formula
# =============================================================================


class HeronsFormula(Scene):
    """
    Heron's Formula for triangle area.
    Duration: ~1.5 minutes
    """

    def construct(self):
        title = Text("Heron's Formula", font_size=42)
        self.play(Write(title))
        self.wait(0.5)
        self.play(title.animate.to_edge(UP))

        # The formula
        subtitle = Text("Area from edge lengths alone - no angles needed!", font_size=24, color=Config.MUTED)
        subtitle.next_to(title, DOWN, buff=0.3)
        self.play(Write(subtitle))

        # Semi-perimeter
        s_formula = VGroup(
            Text("First: Calculate semi-perimeter", font_size=24),
            Text("s = (a + b + c) / 2", font_size=32, color=Config.PRIMARY),
        ).arrange(DOWN, buff=0.2)
        s_formula.shift(UP * 0.5)

        self.play(Write(s_formula))
        self.wait(1)

        # Area formula
        area_formula = VGroup(
            Text("Then: Apply Heron's Formula", font_size=24),
            Text("Area = √[s(s-a)(s-b)(s-c)]", font_size=32, color=Config.SECONDARY),
        ).arrange(DOWN, buff=0.2)
        area_formula.shift(DOWN * 1.5)

        self.play(Write(area_formula))
        self.wait(2)


class HeronsPractice(Scene):
    """
    Worked example with Heron's Formula.
    Duration: ~1.5 minutes
    """

    def construct(self):
        title = Text("Practice: Computing Area", font_size=36, color=Config.ACCENT)
        title.to_edge(UP)
        self.add(title)

        # Problem
        problem = Text("Triangle with a = 5, b = 7, c = 8. Find the area.", font_size=26)
        problem.shift(UP * 2)
        self.play(Write(problem))

        # Solution
        step1 = VGroup(
            Text("Step 1: Semi-perimeter", font_size=22, color=Config.MUTED),
            Text("s = (5 + 7 + 8) / 2 = 20 / 2 = 10", font_size=24),
        ).arrange(DOWN, aligned_edge=LEFT, buff=0.1)
        step1.shift(UP * 0.5 + LEFT * 2)

        step2 = VGroup(
            Text("Step 2: Apply Heron's Formula", font_size=22, color=Config.MUTED),
            Text("Area = √[s(s-a)(s-b)(s-c)]", font_size=24),
            Text("Area = √[10 × (10-5) × (10-7) × (10-8)]", font_size=24),
            Text("Area = √[10 × 5 × 3 × 2]", font_size=24),
            Text("Area = √300", font_size=24),
        ).arrange(DOWN, aligned_edge=LEFT, buff=0.08)
        step2.next_to(step1, DOWN, buff=0.3)

        step3 = VGroup(
            Text("Area ≈ 17.32 square units", font_size=28, color=Config.CORRECT),
        )
        step3.next_to(step2, DOWN, buff=0.3)

        self.play(Write(step1), run_time=1)
        self.wait(0.5)
        self.play(Write(step2), run_time=2)
        self.wait(0.5)
        self.play(Write(step3))
        self.wait(2)


# =============================================================================
# PART 6: Intrinsic vs Extrinsic Properties
# =============================================================================


class IntrinsicExtrinsic(Scene):
    """
    Intrinsic vs Extrinsic properties.
    Duration: ~2 minutes
    """

    def construct(self):
        title = Text("Intrinsic vs Extrinsic Properties", font_size=38)
        self.play(Write(title))
        self.wait(0.5)
        self.play(title.animate.to_edge(UP))

        # Definitions
        intrinsic_def = VGroup(
            Text("INTRINSIC", font_size=28, color=Config.SECONDARY),
            Text("Determined by edge lengths alone", font_size=22),
            Text("Independent of coordinates/orientation", font_size=20, color=Config.MUTED),
        ).arrange(DOWN, buff=0.1)
        intrinsic_def.shift(LEFT * 3 + UP * 1)

        extrinsic_def = VGroup(
            Text("EXTRINSIC", font_size=28, color=Config.DANGER),
            Text("Depends on external reference frame", font_size=22),
            Text("Changes with rotation/translation", font_size=20, color=Config.MUTED),
        ).arrange(DOWN, buff=0.1)
        extrinsic_def.shift(RIGHT * 3 + UP * 1)

        self.play(Write(intrinsic_def), Write(extrinsic_def))
        self.wait(1)

        # Examples
        intrinsic_ex = VGroup(
            Text("Examples:", font_size=22, color=Config.SECONDARY),
            Text("• Area", font_size=20),
            Text("• All angles", font_size=20),
            Text("• Edge length ratios", font_size=20),
            Text("• Perimeter", font_size=20),
        ).arrange(DOWN, aligned_edge=LEFT, buff=0.08)
        intrinsic_ex.shift(LEFT * 3 + DOWN * 1.5)

        extrinsic_ex = VGroup(
            Text("Examples:", font_size=22, color=Config.DANGER),
            Text("• Vertex coordinates", font_size=20),
            Text("• \"Points up\" or \"down\"", font_size=20),
            Text("• Position in space", font_size=20),
            Text("• Orientation", font_size=20),
        ).arrange(DOWN, aligned_edge=LEFT, buff=0.08)
        extrinsic_ex.shift(RIGHT * 3 + DOWN * 1.5)

        self.play(Write(intrinsic_ex), Write(extrinsic_ex), run_time=2)
        self.wait(2)


class IntrinsicExtrinsicPractice(Scene):
    """
    Practice classifying properties.
    Duration: ~1.5 minutes
    """

    def construct(self):
        title = Text("Practice: Classify Each Property", font_size=36, color=Config.ACCENT)
        title.to_edge(UP)
        self.add(title)

        # Problems
        problems = VGroup(
            Text("a) The area of the triangle", font_size=24),
            Text("b) The x-coordinate of vertex A", font_size=24),
            Text("c) The angle at vertex B", font_size=24),
            Text("d) Whether the triangle \"points up\"", font_size=24),
            Text("e) The ratio of longest to shortest edge", font_size=24),
        ).arrange(DOWN, aligned_edge=LEFT, buff=0.3)
        problems.shift(LEFT * 2 + UP * 0.5)

        self.play(Write(problems), run_time=2)

        # Pause
        pause = Text("Pause and classify!", font_size=24, color=Config.SECONDARY)
        pause.shift(DOWN * 2)
        self.play(Write(pause))
        self.wait(2)
        self.play(FadeOut(pause))

        # Answers
        answers = VGroup(
            Text("INTRINSIC", font_size=22, color=Config.SECONDARY),
            Text("EXTRINSIC", font_size=22, color=Config.DANGER),
            Text("INTRINSIC", font_size=22, color=Config.SECONDARY),
            Text("EXTRINSIC", font_size=22, color=Config.DANGER),
            Text("INTRINSIC", font_size=22, color=Config.SECONDARY),
        ).arrange(DOWN, buff=0.3)
        answers.shift(RIGHT * 3 + UP * 0.5)

        for ans in answers:
            self.play(Write(ans), run_time=0.4)

        self.wait(2)


# =============================================================================
# PART 7: Curvature and Angle Sum
# =============================================================================


class CurvatureFromAngles(Scene):
    """
    Angle sum reveals curvature.
    Duration: ~2 minutes
    """

    def construct(self):
        title = Text("Angle Sum and Curvature", font_size=42)
        self.play(Write(title))
        self.wait(0.5)
        self.play(title.animate.to_edge(UP))

        # Flat space
        flat = VGroup(
            Text("Flat surface (Euclidean)", font_size=24, color=Config.PRIMARY),
            Text("Angle sum = 180°", font_size=28, color=Config.PRIMARY),
        ).arrange(DOWN, buff=0.15)
        flat.shift(LEFT * 3.5 + UP * 0.5)

        flat_tri = RegularPolygon(3, color=Config.PRIMARY, stroke_width=3)
        flat_tri.scale(0.6).next_to(flat, DOWN, buff=0.3)

        # Positive curvature
        positive = VGroup(
            Text("Positive curvature (Sphere)", font_size=24, color=Config.SECONDARY),
            Text("Angle sum > 180°", font_size=28, color=Config.SECONDARY),
        ).arrange(DOWN, buff=0.15)
        positive.shift(UP * 0.5)

        pos_tri = RegularPolygon(3, color=Config.SECONDARY, stroke_width=3)
        pos_tri.scale(0.6).next_to(positive, DOWN, buff=0.3)
        # Make it look "bulging"
        pos_tri.stretch(1.2, 1)

        # Negative curvature
        negative = VGroup(
            Text("Negative curvature (Saddle)", font_size=24, color=Config.ACCENT),
            Text("Angle sum < 180°", font_size=28, color=Config.ACCENT),
        ).arrange(DOWN, buff=0.15)
        negative.shift(RIGHT * 3.5 + UP * 0.5)

        neg_tri = RegularPolygon(3, color=Config.ACCENT, stroke_width=3)
        neg_tri.scale(0.6).next_to(negative, DOWN, buff=0.3)
        neg_tri.stretch(0.8, 1)

        self.play(Write(flat), Create(flat_tri))
        self.wait(0.5)
        self.play(Write(positive), Create(pos_tri))
        self.wait(0.5)
        self.play(Write(negative), Create(neg_tri))
        self.wait(1)

        # Practice problem
        practice = VGroup(
            Text("Practice:", font_size=24, color=Config.MUTED),
            Text("A triangle has angle sum = 190°", font_size=24),
            Text("What curvature is this?", font_size=24, color=Config.ACCENT),
        ).arrange(DOWN, buff=0.15)
        practice.shift(DOWN * 2.5)

        self.play(Write(practice))
        self.wait(2)

        answer = Text("Answer: Positive curvature (like a sphere)", font_size=24, color=Config.CORRECT)
        answer.next_to(practice, DOWN, buff=0.3)
        self.play(Write(answer))
        self.wait(2)


# =============================================================================
# PART 8: Summary and Key Takeaways
# =============================================================================


class LessonSummary(Scene):
    """
    Summary of all key concepts.
    Duration: ~1.5 minutes
    """

    def construct(self):
        title = Text("Lesson 1 Summary", font_size=42, color=Config.PRIMARY)
        self.play(Write(title))
        self.wait(0.5)
        self.play(title.animate.to_edge(UP))

        # Key formulas
        formulas = VGroup(
            Text("Key Formulas:", font_size=28, color=Config.SECONDARY),
            Text("• Triangle Inequality: a + b > c", font_size=22),
            Text("• DOF = N - 3 (triangle has 0)", font_size=22),
            Text("• cos(C) = (a² + b² - c²) / 2ab", font_size=22),
            Text("• Area = √[s(s-a)(s-b)(s-c)]", font_size=22),
        ).arrange(DOWN, aligned_edge=LEFT, buff=0.15)
        formulas.shift(LEFT * 2 + UP * 0.5)

        # Key concepts
        concepts = VGroup(
            Text("Key Concepts:", font_size=28, color=Config.ACCENT),
            Text("• Triangle is minimally rigid", font_size=22),
            Text("• 3 edges determine everything", font_size=22),
            Text("• Intrinsic ≠ Extrinsic properties", font_size=22),
            Text("• Angle sum reveals curvature", font_size=22),
        ).arrange(DOWN, aligned_edge=LEFT, buff=0.15)
        concepts.shift(RIGHT * 2 + UP * 0.5)

        self.play(Write(formulas), Write(concepts), run_time=3)
        self.wait(2)

        # Final message
        final = VGroup(
            Text("The triangle isn't just IN reality.", font_size=28),
            Text("It's the SHAPE of reality.", font_size=32, color=Config.SECONDARY),
        ).arrange(DOWN, buff=0.2)
        final.shift(DOWN * 2)

        self.play(Write(final), run_time=1.5)
        self.wait(2)


class NextSteps(Scene):
    """
    What comes next.
    Duration: ~30 seconds
    """

    def construct(self):
        # Practice
        practice = VGroup(
            Text("Now:", font_size=32, color=Config.PRIMARY),
            Text("Complete the 10-problem practice set", font_size=28),
            Text("Score 7+ to proceed to Lesson 2", font_size=24, color=Config.MUTED),
        ).arrange(DOWN, buff=0.3)
        practice.shift(UP * 1)

        self.play(Write(practice), run_time=2)
        self.wait(1)

        # Next lesson tease
        next_lesson = VGroup(
            Text("Coming in Lesson 2:", font_size=28, color=Config.ACCENT),
            Text("The Triangle Gets a Dial", font_size=32, color=Config.SECONDARY),
            Text("And that dial runs quantum mechanics.", font_size=24),
        ).arrange(DOWN, buff=0.2)
        next_lesson.shift(DOWN * 1.5)

        self.play(Write(next_lesson), run_time=1.5)
        self.wait(2)


# =============================================================================
# RUN INSTRUCTIONS
# =============================================================================

if __name__ == "__main__":
    print("""
    Classwork Tutorial - Triangle Rigidity Complete Lesson
    ======================================================

    Run all scenes in order for the complete tutorial:

        py -3.12 -m manim -pql classwork_tutorial.py LessonIntro
        py -3.12 -m manim -pql classwork_tutorial.py TriangleInequality
        py -3.12 -m manim -pql classwork_tutorial.py TriangleInequalityPractice
        py -3.12 -m manim -pql classwork_tutorial.py DOFConcept
        py -3.12 -m manim -pql classwork_tutorial.py DOFExamples
        py -3.12 -m manim -pql classwork_tutorial.py DOFPractice
        py -3.12 -m manim -pql classwork_tutorial.py LawOfCosines
        py -3.12 -m manim -pql classwork_tutorial.py LawOfCosinesPractice
        py -3.12 -m manim -pql classwork_tutorial.py HeronsFormula
        py -3.12 -m manim -pql classwork_tutorial.py HeronsPractice
        py -3.12 -m manim -pql classwork_tutorial.py IntrinsicExtrinsic
        py -3.12 -m manim -pql classwork_tutorial.py IntrinsicExtrinsicPractice
        py -3.12 -m manim -pql classwork_tutorial.py CurvatureFromAngles
        py -3.12 -m manim -pql classwork_tutorial.py LessonSummary
        py -3.12 -m manim -pql classwork_tutorial.py NextSteps

    For production quality (1080p):
        py -3.12 -m manim -pqh classwork_tutorial.py [SceneName]

    Scene order for complete ~15-20 minute tutorial:
        1. LessonIntro
        2. TriangleInequality
        3. TriangleInequalityPractice
        4. DOFConcept
        5. DOFExamples
        6. DOFPractice
        7. LawOfCosines
        8. LawOfCosinesPractice
        9. HeronsFormula
        10. HeronsPractice
        11. IntrinsicExtrinsic
        12. IntrinsicExtrinsicPractice
        13. CurvatureFromAngles
        14. LessonSummary
        15. NextSteps
    """)
