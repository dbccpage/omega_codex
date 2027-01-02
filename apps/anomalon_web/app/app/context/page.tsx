import AppNav from "@/components/AppNav";
import PilotView from "@/components/context/PilotView";
import pins from "@/lib/context/fixtures/manifest.json";
import manifest from "@/lib/context/fixtures/evidence_manifest.json";
import codexPin from "@/lib/context/fixtures/codex_pin.json";
import correspondence from "@/lib/context/fixtures/obl04_record.json";
import seed from "@/lib/context/fixtures/recorded/seed.json";
import solve from "@/lib/context/fixtures/recorded/solve_response.json";
import verify from "@/lib/context/fixtures/recorded/verify_response.json";
import report from "@/lib/context/fixtures/recorded/verifier_report.json";

// Protected by middleware (/app(.*)). The evidence files are copies of the
// engine's own, pinned by digest in lib/context/fixtures/manifest.json.
export default function ContextPage() {
  const manifestSha256 = pins.files.find((f) => f.path === "evidence_manifest.json")?.sha256 ?? "";
  return (
    <>
      <AppNav current="/app/context" />
      <PilotView evidence={{ manifest, codexPin, correspondence, manifestSha256 }} recorded={{ seed, solve, verify, report }} />
    </>
  );
}
