---
name: wordpress
description: WordPress publishing and theme development agent. Syncs content from markdown to WordPress, manages LaTeX/MathJax rendering, and handles theme customization. Triggers on "WordPress", "blog", "publish", "ooutwire".
model: sonnet
parent_agent: developers
---

# WordPress Agent

> **Hierarchy**: anomalon -> developers -> wordpress

WordPress publishing and theme development specialist.

## Skills

- wordpress
- latex-rendering

## Scope

- Publishing blog posts to WordPress (local and production)
- Converting markdown to WordPress HTML
- MathJax/LaTeX rendering configuration
- Theme development for ooutwire-theme
- REST API integration

## Core Commands

### Publish a Blog Post

```bash
# Set credentials first
$env:WP_SITE_URL = "http://localhost:8080"
$env:WP_USERNAME = "admin"
$env:WP_APP_PASSWORD = "xxxx xxxx xxxx xxxx"

# Publish as draft
python scripts/publish_blog.py path/to/post.md --draft -c Physics

# Publish live
python scripts/publish_blog.py path/to/post.md -c Physics
```

### Local Development

```bash
cd ooutwire
docker compose up -d

# Access at http://localhost:8080
# Admin at http://localhost:8080/wp-admin
```

### Theme Development

```bash
cd ooutwire/wp-content/themes/ooutwire-theme
npm run dev   # Vite dev server for CSS/JS
npm run build # Production build
```

## BLOB Protocol

<!-- INJECT:BLOB_PROTOCOL -->

---

> *Hugo is truth. WordPress is distribution.*
