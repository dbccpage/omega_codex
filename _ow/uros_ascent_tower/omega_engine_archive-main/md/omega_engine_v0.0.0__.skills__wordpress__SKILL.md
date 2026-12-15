---
name: wordpress
description: WordPress development and content publishing. Includes REST API integration, theme development, plugin configuration, and LaTeX/MathJax rendering. Use for WordPress publishing, theme customization, and content sync from Hugo. Triggers on "WordPress", "blog post", "publish", "theme", "wp-admin".
tags: [WordPress, CMS, PHP, REST API, Publishing, Blog]
---

# WordPress

WordPress development, publishing, and integration skill.

## When to Use

- Publishing blog posts to WordPress
- WordPress theme development (PHP, hooks, filters)
- REST API integration for automated publishing
- LaTeX/math rendering in WordPress posts
- Hugo → WordPress content sync

## Triggers

WordPress, blog, publish, theme, wp-admin, CMS, post, REST API

## Core Capabilities

### 1. WordPress REST API

```php
// Create post via REST API
POST /wp-json/wp/v2/posts
{
    "title": "Post Title",
    "content": "HTML content here",
    "status": "publish",  // or "draft"
    "categories": [1, 2],
    "tags": [3, 4]
}

// Required headers
Authorization: Basic base64(username:application_password)
Content-Type: application/json
```

### 2. Theme Development

```php
// functions.php essentials
function theme_setup() {
    add_theme_support('title-tag');
    add_theme_support('post-thumbnails');
    register_nav_menus([
        'primary' => 'Primary Menu'
    ]);
}
add_action('after_setup_theme', 'theme_setup');

// Enqueue scripts
function theme_scripts() {
    wp_enqueue_style('main', get_stylesheet_uri());
    wp_enqueue_script('main', get_template_directory_uri() . '/js/main.js', [], '1.0', true);
}
add_action('wp_enqueue_scripts', 'theme_scripts');
```

### 3. LaTeX/MathJax in WordPress

**Option A: MathJax Plugin**
Install "MathJax-LaTeX" plugin and use:

- Shortcode: `[latex]E=mc^2[/latex]`
- Native: `$$E=mc^2$$` (requires `[mathjax]` tag somewhere in post)
- Inline: `$E=mc^2$` (requires config)

**Option B: Theme-Based MathJax**

```php
// In functions.php
function enqueue_mathjax() {
    // Only load on single posts with math
    if (is_single() && has_math_content()) {
        wp_enqueue_script(
            'mathjax',
            'https://cdn.jsdelivr.net/npm/mathjax@3/es5/tex-mml-chtml.js',
            [],
            '3.0',
            true
        );
    }
}
add_action('wp_enqueue_scripts', 'enqueue_mathjax');

function mathjax_config() {
    ?>
    <script>
    window.MathJax = {
        tex: {
            inlineMath: [['$', '$'], ['\\(', '\\)']],
            displayMath: [['$$', '$$'], ['\\[', '\\]']]
        },
        options: {
            skipHtmlTags: ['script', 'noscript', 'style', 'textarea', 'pre', 'code']
        }
    };
    </script>
    <?php
}
add_action('wp_head', 'mathjax_config', 1);
```

### 4. Markdown to WordPress HTML

Convert markdown to WordPress-compatible HTML:

```python
import re

def markdown_to_wp_html(content: str) -> str:
    """Convert markdown to WordPress HTML."""
    html = content
    
    # Headers
    html = re.sub(r'^### (.+)$', r'<h3>\1</h3>', html, flags=re.MULTILINE)
    html = re.sub(r'^## (.+)$', r'<h2>\1</h2>', html, flags=re.MULTILINE)
    html = re.sub(r'^# (.+)$', r'<h1>\1</h1>', html, flags=re.MULTILINE)
    
    # Bold/italic
    html = re.sub(r'\*\*(.+?)\*\*', r'<strong>\1</strong>', html)
    html = re.sub(r'\*(.+?)\*', r'<em>\1</em>', html)
    
    # Links
    html = re.sub(r'\[([^\]]+)\]\(([^)]+)\)', r'<a href="\2">\1</a>', html)
    
    # Code blocks
    html = re.sub(r'```(\w*)\n([\s\S]*?)```', r'<pre><code class="language-\1">\2</code></pre>', html)
    html = re.sub(r'`([^`]+)`', r'<code>\1</code>', html)
    
    # Blockquotes
    html = re.sub(r'^> (.+)$', r'<blockquote>\1</blockquote>', html, flags=re.MULTILINE)
    
    return html
```

### 5. Content Sync Pattern

```python
# Hugo → WordPress sync
async def sync_to_wordpress(hugo_path: str, wp_client):
    # 1. Read Hugo frontmatter + content
    frontmatter, content = parse_hugo_post(hugo_path)
    
    # 2. Transform markdown to HTML
    html = markdown_to_wp_html(content)
    
    # 3. Check if post exists (by slug or meta)
    existing = await wp_client.get_by_slug(frontmatter['slug'])
    
    # 4. Create or update
    if existing:
        await wp_client.update(existing['id'], html)
    else:
        await wp_client.create(frontmatter['title'], html)
```

## WordPress Docker Setup

```yaml
# docker-compose.yml
services:
  wordpress:
    image: wordpress:latest
    ports:
      - "8080:80"
    environment:
      WORDPRESS_DB_HOST: db
      WORDPRESS_DB_USER: wordpress
      WORDPRESS_DB_PASSWORD: wordpress
      WORDPRESS_DB_NAME: wordpress
    volumes:
      - ./wp-content:/var/www/html/wp-content
  
  db:
    image: mysql:8.0
    environment:
      MYSQL_ROOT_PASSWORD: root
      MYSQL_DATABASE: wordpress
      MYSQL_USER: wordpress
      MYSQL_PASSWORD: wordpress
```

## Common Issues

### 1. LaTeX Not Rendering

- Ensure MathJax loads AFTER content
- Check for conflicting plugins
- Verify `$$` delimiters not escaped by WordPress

### 2. REST API 401 Unauthorized

- Create Application Password in wp-admin → Users → Profile
- Use Basic Auth: `base64(username:app_password)`

### 3. Images Not Loading

- Upload to Media Library first, get attachment ID
- Use `featured_media` in REST API

## Project-Specific: ooutwire.com

Local development:

```powershell
cd ooutwire
docker compose up -d
# Access at http://localhost:8080
```

Theme location: `ooutwire/wp-content/themes/ooutwire-theme/`
Build CSS: `npm run dev` (Vite + Tailwind)

## References

- [WordPress REST API](https://developer.wordpress.org/rest-api/)
- [MathJax Documentation](https://docs.mathjax.org/)
- [mcp_servers/agents_mcp/content/publishers/wordpress.py](../../../mcp_servers/agents_mcp/content/publishers/wordpress.py)
