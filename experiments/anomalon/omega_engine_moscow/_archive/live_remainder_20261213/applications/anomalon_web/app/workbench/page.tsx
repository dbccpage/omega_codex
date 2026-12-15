import type { Metadata } from "next";
import RecordedDemo from "@/components/workbench/RecordedDemo";
import bundle from "@/lib/workbench/recorded/supplier.bundle.json";
import type { RecordedBundle } from "@/lib/workbench/types";

// Public: no sign-in and no engine call. The page renders a recorded bundle that
// ships with the site (lib/workbench/recorded) and offers its recorded ZIP.
export const metadata: Metadata = {
  title: "Prompt Workbench: recorded example | Anomalon",
  description: "A recorded example of turning a rough prompt into an inspectable prompt package. No model ran.",
};

export default function WorkbenchPublicPage() {
  return <RecordedDemo bundle={bundle as unknown as RecordedBundle} />;
}
