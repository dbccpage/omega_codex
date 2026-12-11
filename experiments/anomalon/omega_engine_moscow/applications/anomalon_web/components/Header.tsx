import Link from "next/link";
import { Show, UserButton } from "@clerk/nextjs";

// Same markup and links as the header of the static hub pages (hub/build.py).
const NAV = [
  ["Tools", "/"],
  ["Research", "/research/"],
  ["Education", "/education/"],
  ["About", "/about/"],
  ["Contact", "/contact/"],
] as const;

function Mark() {
  return (
    <svg viewBox="0 0 22 22" aria-hidden="true">
      <rect x="1" y="1" width="20" height="20" rx="4" fill="none" stroke="currentColor" strokeWidth="1.6" />
      <path d="M6 15.5 11 6l5 9.5" fill="none" stroke="currentColor" strokeWidth="1.6" strokeLinejoin="round" />
      <circle cx="11" cy="12.6" r="1.7" fill="var(--an-accent)" />
    </svg>
  );
}

// Light/dark switch. /ds/v1/anomalon.js handles the click (delegated), keeps the
// choice in localStorage("an-theme") and sets data-theme on <html>; light is the default.
function ThemeButton() {
  return (
    <button type="button" className="an-btn an-btn--ghost an-theme" data-an-theme aria-label="Dark theme" aria-pressed="false">
      <svg className="an-theme__moon" viewBox="0 0 24 24" aria-hidden="true">
        <path d="M19.5 14.6A7.8 7.8 0 0 1 9.4 4.5a7.8 7.8 0 1 0 10.1 10.1Z" fill="none" stroke="currentColor" strokeWidth="1.6" strokeLinejoin="round" />
      </svg>
      <svg className="an-theme__sun" viewBox="0 0 24 24" aria-hidden="true">
        <circle cx="12" cy="12" r="4.2" fill="none" stroke="currentColor" strokeWidth="1.6" />
        <path
          d="M12 2.5v2.2M12 19.3v2.2M2.5 12h2.2M19.3 12h2.2M5.3 5.3l1.6 1.6M17.1 17.1l1.6 1.6M5.3 18.7l1.6-1.6M17.1 6.9l1.6-1.6"
          stroke="currentColor"
          strokeWidth="1.6"
          strokeLinecap="round"
        />
      </svg>
    </button>
  );
}

export default function Header({ hasClerk = true }: { hasClerk?: boolean }) {
  return (
    <header className="an-header">
      <div className="an-header__in">
        {/* Plain links: these pages are static files, not Next.js routes. */}
        <a className="an-brand" href="/">
          <Mark /> Anomalon
        </a>
        <button className="an-btn an-btn--ghost an-nav__toggle" aria-expanded="false" aria-controls="an-nav">
          Menu
        </button>
        <nav className="an-nav" id="an-nav" aria-label="Main">
          {NAV.map(([label, href]) => (
            <a key={href} href={href}>
              {label}
            </a>
          ))}
          {hasClerk ? (
            <>
              <Show when="signed-out">
                <Link href="/sign-in">Sign in</Link>
              </Show>
              <Show when="signed-in">
                <UserButton />
              </Show>
            </>
          ) : (
            <Link href="/sign-in">Sign in</Link>
          )}
        </nav>
        <ThemeButton />
      </div>
    </header>
  );
}
