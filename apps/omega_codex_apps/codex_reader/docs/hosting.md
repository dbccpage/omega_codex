# Omega Codex Reader — Hosting & Operations Guide

No secrets belong in this file or anywhere in Git.

## Build the edition-bound Derivation Atlas

The static reader uses committed DAG v2 records. The output includes the
horizontal heat map, source links pinned to the selected commit, the three
pilot readings with their exports, and the 25 immediate Atlas originals.
The full commit names the output directory. Choose a new output root to
rebuild the same edition.

From the repository root:

```powershell
py -3.12 -m omega_engine_applications.omega_codex_apps.codex_search.atlas.build_reader_site --revision HEAD --out .reader-site
py -3.12 -m omega_engine_applications.omega_codex_apps.codex_search.atlas.serve_reader_site --directory <printed-edition-directory>
```

Open the commit directory printed by the build. A claim deep link appends
its ID as the URL fragment, for example `#DER-52`. Atlas files are
served in their native formats. Links from those originals to `dag/`,
`lean4/`, and `lean-toolchain` redirect to the GitHub blob for the
edition commit in `edition.json`. The same redirect is the Vercel
middleware for those paths. Pilot pages link to their Markdown, JSON
and BibTeX files in the same edition directory. Git source links use
the repository's existing access controls. Host the generated directory
only where readers are authorized to see its contents.

### Protected Vercel preview

The Git-connected Omega Codex project builds from the repository root.
`vercel.json` builds the checked-out commit with Python 3.12 and serves
`dist/derivation-atlas` at the preview root. The rendered edition badge
and source links identify that commit. Requests for `dag/`, `lean4/`,
and `lean-toolchain` redirect to that commit's GitHub blobs. Access to
all generated files is through the project's Vercel Authentication.

## Configured Supabase Project

- **Project ref:** `kywihvntpgkxmrinanxh`
- **Dashboard:** <https://supabase.com/dashboard/project/kywihvntpgkxmrinanxh>
- **API URL:** `https://kywihvntpgkxmrinanxh.supabase.co`

## 1. One-Time Dashboard Setup (`kywihvntpgkxmrinanxh`)

1. **Expose the `codex_reader` schema:**
   - Open [API Settings](https://supabase.com/dashboard/project/kywihvntpgkxmrinanxh/settings/api) -> **Exposed schemas** -> add `codex_reader` and save.
2. **Enable invite-only Auth (closed door):**
   - Open [Authentication -> Users](https://supabase.com/dashboard/project/kywihvntpgkxmrinanxh/auth/users) and invite/create your first admin account.
   - Open [Authentication -> Sign In / Providers](https://supabase.com/dashboard/project/kywihvntpgkxmrinanxh/auth/providers) -> **User Signups** -> disable **Allow new users to sign up**.
3. **Copy credentials into local gitignored `.env` files (never commit):**
   - Copy [omega_engine_applications/omega_codex_apps/codex_reader/.env.example](../.env.example) to `omega_engine_applications/omega_codex_apps/codex_reader/.env` (or add the 3 keys to repo-root `.env`):
     - `SUPABASE_URL=https://kywihvntpgkxmrinanxh.supabase.co`
     - `SUPABASE_SERVICE_ROLE_KEY=<service_role secret>` (from API Settings)
     - `DATABASE_URL=<Transaction/Session Pooler URI with ?sslmode=require>` (from Database Settings -> Connect)
   - Copy [omega_engine_applications/omega_codex_apps/codex_reader/web/.env.example](../web/.env.example) to `omega_engine_applications/omega_codex_apps/codex_reader/web/.env.local`:
     - `VITE_SUPABASE_URL=https://kywihvntpgkxmrinanxh.supabase.co`
     - `VITE_SUPABASE_ANON_KEY=<anon public key>` (from API Settings)

## 2. Bootstrap Migrations, Private Bucket & Publish Snapshot

From the repository root:

```powershell
$env:PYTHONPATH = "omega_engine_applications/omega_codex_apps/codex_reader"

# Apply SQL migrations (0001..0003) and create private Storage bucket `codex-reader`
py -3.12 -m ingest.entrypoints.cli bootstrap-supabase

# Publish pinned Git snapshot (uploads blobs <= 256 KB + 7 wall posters + Postgres tables atomically)
py -3.12 -m ingest.entrypoints.cli publish --revision e742ac52d0a478788805d49b0b3acea889173d3c --allow-dirty-worktree
```

## 3. Deploy Static Frontend (Vercel or Render Static Site)

- **Root directory:** `omega_engine_applications/omega_codex_apps/codex_reader/web`
- **Build command:** `npm ci && npm run build`
- **Output directory:** `dist`
- **SPA fallback:** Rewrite all routes to `/index.html`.
- **Environment variables (public client keys only):**
  - `VITE_SUPABASE_URL=https://kywihvntpgkxmrinanxh.supabase.co`
  - `VITE_SUPABASE_ANON_KEY=<anon public key>`
  - `VITE_CHAT_API_URL=<optional URL of hosted chat_api>`
  - Never expose `SUPABASE_SERVICE_ROLE_KEY`, `DATABASE_URL`, or LLM keys to the browser bundle.

## 4. Free-Tier Limits Respected

- **Database (< 500 MB):** Retains at most 2 snapshots (`current` + `previous`), no 115k-chunk prose tables or `pgvector` columns in v1.
- **Storage (< 1 GB):** Private bucket `codex-reader` holds only cited Git blobs ≤ 256 KB (~43.7 MB at edition `e742ac52`) plus 7 wall SVG/PDF posters (~3.0 MB). Files > 256 KB (17 files) keep metadata + bounded 8 KB head excerpt in Postgres.
- **Idle pause:** Supabase free projects pause after 7 days of inactivity; open the site once a week to keep it awake.
