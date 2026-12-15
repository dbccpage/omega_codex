# Sprint 170: The .NET Sovereign Bridge (WIP)

## 🛑 State of Logic

We have pivoted from Rust to **C# / .NET 9.0** for the Trinity core logic. The Rust build toolchain was missing on the host, so we leaned into the native strength of the environment.

### 🏛️ Architecture (v0.7)

* **Trinity.sln**: The new monorepo solution.
* **Trinity.Core**: Shared logic (Data Models, Interfaces).
* **Trinity.Bridge**: ASP.NET Core Web API + SignalR (The "Daemon" replacement).
* **Trinity.CLI**: `.dotnet tool` console app (The "Client").

### 🚧 Current Status

* **Scaffolding**: Complete. `trinity-tool.sln` is active.
* **Auth Kernel**: DPAPI storage implemented in `AuthService.cs`.
* **CLI**: Login/Logout/Whoami commands implemented.
* **Build Status**: **FAILING** (Compilation Errors).
  * `CS1501`: `AuthResponse` constructor mismatch in `Program.cs`.
  * `CS1061`: `WebApplication` missing extension method (likely `Accepts<T>`).

## 🎯 Goals for Next Session

1. **Fix Compilation**:
    * Align `Program.cs` with `AuthModels.cs` (Constructor arguments).
    * Fix Minimal API calls (`Accepts<T>` vs `Produces<T>`).
2. **Verify Auth**: Run `dotnet run --project Trinity.CLI login` and confirm DPAPI encrypts the PAT.
3. **SignalR Mesh**: Implement the `MeshHub` to broadcast git events to connected clients.

## 📝 Manifest

* `Trinity.Bridge/Services/AuthService.cs`: DPAPI logic (Good).
* `Trinity.CLI/Program.cs`: Command structure (Good).
* `nuget.config`: Added to fix PackageSourceMapping (Fixed).

**Commit Hash:** (Pending Push)
**Branch:** `sprint-gh-gui` (to be merged)
