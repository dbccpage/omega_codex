# Sprint 202 Plan: "The Glass Cockpit" (MVC Frontend)

**Goal:** Build a user-friendly Web Interface for the News Engine using MVC patterns familiar to .NET developers.
**Context:** Moving away from CLI tools towards a unified dashboard.

## The Stack (Python's Answer to ASP.NET MVC)

We will replicate the Razor/MVC experience using Python's best-in-class tools:

| Concept | .NET / Razor | Python / Anomalon |
| :--- | :--- | :--- |
| **Controller** | `HomeController.cs` | `routers/news.py` (FastAPI) |
| **View** | `Index.cshtml` | `templates/news/index.html` (Jinja2) |
| **ViewModel** | `NewsViewModel.cs` | `schemas/news.py` (Pydantic) |
| **ORM** | Entity Framework | SQLAlchemy |
| **Run** | `IIS / Kestrel` | `Uvicorn` |

## Stories

### STORY-202-001: The MVC Foundation

**Goal:** Set up the template engine and static file serving.

* Configure `FastAPI.mount("/static", ...)`
* Configure `Jinja2Templates(directory="templates")`
* Create `_Layout.html` (Master Page) with Bootstrap/Tailwind.

### STORY-202-002: The News Controller (Index)

**Goal:** Display the "Truth Brief" in a browser.

* Route: `GET /news`
* Logic: Query `claims_judge` results -> Map to ViewModel -> Render `news/index.html`.

### STORY-202-003: The Claim Detail (Drill-down)

**Goal:** View the full analysis of a specific claim.

* Route: `GET /news/claim/{id}`
* View: Show Frankfurtian Score, Cognitive Warfare Context, and Source HTML efficiency.

### STORY-202-004: The HTML Economist View

**Goal:** Visualize the Signal-to-Noise ratio.

* Visual bar chart of `text_len` vs `html_len` for each source.

### STORY-202-005: The Source Manager (UI)

**Goal:** Input URLs for scraping via UI.
**Backend:** Reuses existing `backend.api.news` logic.

* Route: `GET /sources` (List View) -> `templates/sources/index.html`
* Route: `POST /sources` (Form Submit)
* Route: `POST /sources/seed` (Seed URL Form)

### STORY-202-006: The Pipeline Monitor (Dashboard Widget)

**Goal:** Visualize scraping pipeline status (Pending, Scraping, Errors).
**Context:** Replaces functionality from legacy Electron app.

* Source: `news.pipeline_counts` View.
* UI: Cards/Widgets on `GET /news` dashboard.
