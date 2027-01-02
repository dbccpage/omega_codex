import Link from "next/link";
import type { ReactNode } from "react";

const TOOLS = [
  ["Prompt workbench", "/app/workbench"],
  ["Prompt analyzer", "/app"],
  ["Observation cost", "/app/context"],
  ["Paper review", "/app/review"],
  ["Your API key", "/app/settings"],
] as const;

// The tool family bar under the site header (ds/v1 .an-subnav): one row of tabs,
// aligned with the page container, scrolling sideways on a phone instead of wrapping.
export default function AppNav({ current, end }: { current: string; end?: ReactNode }) {
  return (
    <div className="an-subnav">
      <nav aria-label="Tools" className="an-wrap an-subnav__in">
        <span className="an-label an-subnav__label">Tools</span>
        {TOOLS.map(([label, href]) => (
          <Link key={href} href={href} aria-current={href === current ? "page" : undefined}>
            {label}
          </Link>
        ))}
        {end && <span className="an-subnav__end">{end}</span>}
      </nav>
    </div>
  );
}
