---
name: content-factory
description: Produce multi-format content from a single source. Use when creating blog posts, video scripts, course lessons, or social media content. Triggers on "content-factory", "create content", "generate blog".
---

# Content Factory

Transform source content into multiple output formats through the Aletheia Council pipeline.

## Usage

```bash
# From URL
/content-factory url https://example.com/article

# From Triangles curriculum
/content-factory triangles lesson_001/en/001.01_the_foundational_problem.md

# From SADC documentation
/content-factory sadc anomalon_architecture/CANONICAL_ARCH.md
```

## Source Types

| Source | Content Type | Example |
|--------|--------------|---------|
| `url` | External web content | Web articles, blog posts |
| `triangles` | Panepistimion curriculum | Physics/math lessons |
| `sadc` | Technical documentation | Architecture docs, tutorials |
| `erc` | Research findings | Bias analysis, research papers |

## Output Formats

The pipeline produces 4 output formats from each source:

1. **Blog Post** - Hugo/WordPress markdown with frontmatter
2. **Video Script** - Production-ready script with timing
3. **Course Lesson** - Triangles curriculum format
4. **TikTok Short** - 30-60s social media script

## Pipeline Stages

| Stage | Agent | Purpose |
|-------|-------|---------|
| 1. Ingestion | aletheia_director | Parse source, extract content |
| 2. Draft Creation | Production team | Generate all 4 formats |
| 3. Bias Check | bias_detector | Verify objectivity |
| 4. SEO Optimization | seo_specialist | Add metadata, keywords |
| 5. LaTeX Validation | latex_validator | Verify math rendering |
| 6. Assembly | lead_production | Finalize outputs |
| 7. Publish | Publishing team | Deploy to Hugo/WordPress |

## MCP Tools

Use these tools to manage the pipeline:

```python
# Create content item
mcp__agents__create_content_item(
    source_path="lesson_001/en/001.01.md",
    source_type="triangles",
    title="The Foundational Problem"
)

# Check content status
mcp__agents__get_content_status(content_id="...")

# Submit for bias check
mcp__agents__submit_bias_check(content_id="...", content_text="...")

# Validate LaTeX
mcp__agents__validate_latex(content_id="...", content_text="...")

# Publish to target
mcp__agents__publish_content(content_id="...", output_id="...", target="hugo")
```

## Templates

Templates are in `.claude/skills/content-factory/templates/`:

- `blog_post.md.j2` - Hugo markdown with frontmatter
- `video_script.md.j2` - Script with scene directions
- `course_lesson.md.j2` - Triangles lesson format
- `tiktok_short.md.j2` - Social media script
- `seo_metadata.yaml.j2` - SEO optimization data

## Database

Content flows through the `content` database, `aletheia` schema:

| Table | Purpose |
|-------|---------|
| `content_items` | Source content registry |
| `content_outputs` | Generated outputs |
| `bias_checks` | Bias detection results |
| `seo_metadata` | SEO optimization data |
| `latex_validations` | Math rendering checks |
| `publications` | Published content records |

## Example Workflow

```bash
# 1. User invokes skill
/content-factory triangles lesson_001/en/001.01_the_foundational_problem.md

# 2. Pipeline creates content_item record
# 3. Production team generates 4 outputs
# 4. Quality checks run (bias, SEO, LaTeX)
# 5. User reviews and approves
# 6. Pipeline publishes to Hugo and WordPress
# 7. URLs returned for verification
```
