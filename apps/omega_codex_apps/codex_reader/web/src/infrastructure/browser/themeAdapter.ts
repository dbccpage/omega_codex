import type { ThemeMode } from "../../domain/models";
import type { PreferencesPort } from "../../domain/ports";

const STORAGE_KEY = "omega_codex_reader_theme_v1";

export class BrowserThemeAdapter implements PreferencesPort {
  getTheme(): ThemeMode {
    try {
      const saved = window.localStorage.getItem(STORAGE_KEY);
      if (saved === "light" || saved === "medium" || saved === "dark") {
        return saved;
      }
    } catch {
      // Ignore storage failures in private browsing
    }
    return "light";
  }

  setTheme(theme: ThemeMode): void {
    document.documentElement.setAttribute("data-theme", theme);
    if (theme === "dark") {
      document.documentElement.classList.add("dark");
    } else {
      document.documentElement.classList.remove("dark");
    }
    try {
      window.localStorage.setItem(STORAGE_KEY, theme);
    } catch {
      // Ignore storage failures
    }
  }
}
