const COMMIT = /^[0-9a-f]{40}$/;
const EXACT = new Set(["lean-toolchain"]);
const PREFIXES = ["dag/", "lean4/", "fm/", "code/"];

export function pinnedSourceLocation(commit, repoPath) {
  if (!COMMIT.test(commit)) return null;
  if (!repoPath || repoPath.startsWith("/") || repoPath.startsWith("\\") || repoPath.includes("\\")) {
    return null;
  }
  for (let i = 0; i < repoPath.length; i += 1) {
    const code = repoPath.charCodeAt(i);
    if (code < 32 || repoPath[i] === "?" || repoPath[i] === "#") return null;
  }
  const parts = repoPath.split("/");
  if (parts.some((part) => part === "" || part === "." || part === "..")) return null;
  if (!EXACT.has(repoPath) && !PREFIXES.some((prefix) => repoPath.startsWith(prefix))) return null;
  const encoded = parts.map((part) => encodeURIComponent(part)).join("/");
  return `https://github.com/dbccpage/omega_codex/blob/${commit}/${encoded}`;
}
