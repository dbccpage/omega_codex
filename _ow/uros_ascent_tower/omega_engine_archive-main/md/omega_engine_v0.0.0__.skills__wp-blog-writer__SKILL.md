--- yaml
title: wp-blog-writer_skill
file_name: SKILL.md
file_location: ~/anomalon/anomalon_kernel/.skills/wp-blog-writer/SKILL.md
status: Goo
invariance_level: Tier 0
logic_system: Subobject Classifier (Omega)
substrate: Markdown
---

# WordPress Blog Writer Skill

## Purpose

Standards and formatting rules for writing and publishing blog posts to WordPress via the ooutwire publishing pipeline.

## When to Use

- Writing new blog posts in Markdown
- Converting Markdown to WordPress HTML
- Publishing posts via `scripts/publish_blog.py`
- Reviewing blog post formatting

## Blog Post Structure

### Required Elements

1. **Title**: Single H1 at the start (`# Title Here`)
2. **Epigraph** (optional): Opening quotes in blockquote format
3. **Horizontal rule**: Separate epigraph from main content
4. **Sections**: Use H2 for major sections, H3 for subsections
5. **Closing horizontal rule**: Before references/footer

### Frontmatter (Optional)

```yaml
---
title: "Post Title"
categories:
  - Physics
  - Mathematics
tags:
  - information-theory
  - entropy
---
```

## Formatting Rules

### Horizontal Rules

- Always add **vertical space before AND after** horizontal rules
- Use `---` on its own line
- HR separates major logical sections
- Content after HR should have breathing room

**HTML Output:**

```html
<hr class="my-10 border-gray-300">
```

### Date and Category Line

- Displayed by WordPress theme, not in post content
- Template adds `mb-8` spacing after metadata line
- Format: `January 28, 2026 · Physics`

### LaTeX/Math Equations

#### Display Math (Block Equations)

- Use `$$...$$` delimiters
- Must be **centered** with flexbox
- Add vertical margin above and below
- Stand-alone paragraphs, not inline

**Markdown:**

```markdown
$$H = -\sum_{i} p_i \log_2 p_i$$
```

**HTML Output:**

```html
<div class="my-8 flex justify-center">
  <div class="text-lg">$$H = -\sum_{i} p_i \log_2 p_i$$</div>
</div>
```

#### Inline Math

- Use `$...$` delimiters (single dollar signs)
- Stays within paragraph flow
- Example: `The entropy $H$ measures uncertainty.`

### Paragraphs

- Natural spacing with `mb-4 leading-relaxed`
- Don't cram multiple ideas into one paragraph
- Use line breaks for readability

### Blockquotes

- For quotes, epigraphs, or callouts
- Styled with left border and italic text
- Use `>` prefix in Markdown

**HTML Output:**

```html
<blockquote class="border-l-4 border-gray-400 pl-4 my-6 italic text-gray-700">
  Quote content here
</blockquote>
```

### Headers

| Level | Use Case | Styling |
|-------|----------|---------|
| H1 | Post title only | text-3xl font-bold mt-10 mb-4 |
| H2 | Major sections | text-2xl font-bold mt-8 mb-3 |
| H3 | Subsections | text-xl font-semibold mt-6 mb-2 |

### Lists

- Use `-` for unordered lists
- Proper nesting with indentation
- Styled with `list-disc pl-6 my-4`

### Code

- Inline: \`code\` → `<code class="bg-gray-100 px-1 py-0.5 rounded text-sm">`
- Blocks: Triple backticks with language tag
- Dark theme for code blocks

### Links

- Standard Markdown: `[text](url)`
- Styled with `text-blue-600 hover:underline`

## Publishing Workflow

### New Post

```bash
python scripts/publish_blog.py "path/to/post.md" -c "Category Name"
```

### Update Existing Post

```bash
python scripts/publish_blog.py "path/to/post.md" --update POST_ID -c "Category Name"
```

### Draft Mode

```bash
python scripts/publish_blog.py "path/to/post.md" --draft
```

### HTML Preview

```bash
python scripts/publish_blog.py "path/to/post.md" --html-only
```

## Quality Checklist

### Before Publishing

- [ ] Title is compelling and clear
- [ ] Epigraph (if any) sets the tone
- [ ] Horizontal rules have proper spacing
- [ ] Math equations are centered and render correctly
- [ ] Headers follow hierarchy (H1 → H2 → H3)
- [ ] Links work and are descriptive
- [ ] Code blocks have language tags
- [ ] No orphaned paragraphs or widows
- [ ] Category is appropriate

### After Publishing

- [ ] View post at `http://localhost:8080/?p=POST_ID`
- [ ] Verify MathJax renders equations
- [ ] Check spacing around horizontal rules
- [ ] Confirm date/category display
- [ ] Test responsive layout

## Common Issues

### Math Not Rendering

1. Check MathJax is loaded (functions.php)
2. Verify `$$` delimiters are intact
3. Look for escaped backslashes in HTML

### Cramped Layout

1. Add `my-8` or `my-10` to container divs
2. Ensure HR has newlines before/after
3. Check paragraph spacing classes

### Category Not Showing

1. Verify category exists in WordPress
2. Check category ID assignment
3. Use `-c "Category Name"` flag

## Related Skills

- [wordpress](../wordpress/SKILL.md) - REST API and theme development
- [latex-rendering](../latex-rendering/SKILL.md) - LaTeX syntax reference

## Files

- Publishing script: `scripts/publish_blog.py`
- Single post template: `ooutwire/wp-content/themes/ooutwire-theme/single.php`
- Theme functions: `ooutwire/wp-content/themes/ooutwire-theme/functions.php`
