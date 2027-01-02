// Vercel "Ignored Build Step" for anomalon_web. Exit 0 skips the build,
// exit 1 builds. The app imports code outside its own directory, so a diff of
// this directory alone can leave production on a stale build. This script also
// builds when any file in web_dependencies.json's "build" list changed (the
// list the fast gate recomputes and refuses when stale). It compares against
// VERCEL_GIT_PREVIOUS_SHA, the last successful deployment, never against HEAD^:
// HEAD^ can hide a change from an earlier commit whose deployment was skipped
// or cancelled. It builds whenever it cannot tell: no previous deployment SHA,
// that commit missing from the clone, no git, or no manifest. It never skips
// on doubt.
// AuthorityEffect: None.
import { execFileSync } from "node:child_process";
import { readFileSync } from "node:fs";
import path from "node:path";
import { fileURLToPath } from "node:url";

export const WEB_ROOT = "omega_engine_applications/anomalon_web";

// Pure decision over the changed repository paths and the parsed manifest.
export function decide(changed, manifest) {
  const build = Array.isArray(manifest?.build) ? manifest.build : null;
  if (build === null) return { build: true, reason: "web_dependencies.json unreadable" };
  for (const file of changed) {
    if (file.startsWith(`${WEB_ROOT}/`)) return { build: true, reason: `changed ${file}` };
    if (build.some((dep) => file === dep || file.startsWith(`${dep}/`))) return { build: true, reason: `changed dependency ${file}` };
  }
  return { build: false, reason: `no change in ${WEB_ROOT} or its ${build.length} external build dependencies` };
}

function git(args, cwd) {
  return execFileSync("git", args, { cwd, encoding: "utf8", stdio: ["ignore", "pipe", "ignore"] });
}

// The changed paths since the last successful deployment, or null when that
// cannot be established (which means: build).
export function changedSince(previous, app, run = git) {
  if (!previous || !/^[0-9a-f]{7,40}$/.test(previous)) return null;
  const root = run(["rev-parse", "--show-toplevel"], app).trim();
  run(["cat-file", "-e", `${previous}^{commit}`], root); // throws when the clone lacks it
  // --no-renames lists both sides of a rename, so moving a tracked dependency
  // away still names it; -z keeps unusual file names intact.
  return run(["diff", "--no-renames", "--name-only", "-z", previous, "HEAD"], root).split("\0").filter(Boolean);
}

function main() {
  const app = path.resolve(path.dirname(fileURLToPath(import.meta.url)), "..");
  let result;
  try {
    const manifest = JSON.parse(readFileSync(path.join(app, "web_dependencies.json"), "utf8"));
    const changed = changedSince(process.env.VERCEL_GIT_PREVIOUS_SHA, app);
    result = changed === null
      ? { build: true, reason: "no previous successful deployment SHA to compare against" }
      : decide(changed, manifest);
  } catch (error) {
    result = { build: true, reason: `cannot decide (${error.message.split("\n")[0]})` };
  }
  console.log(`${result.build ? "build" : "skip"}: ${result.reason}`);
  process.exit(result.build ? 1 : 0);
}

if (process.argv[1] && path.resolve(process.argv[1]) === fileURLToPath(import.meta.url)) main();
