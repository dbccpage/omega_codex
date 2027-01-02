import type { Metadata } from "next";
import DemoTour from "@/components/demo/DemoTour";

// Public: no sign-in and no engine or model call. The tour replays recorded runs
// that ship with the site (lib/demo).
export const metadata: Metadata = {
  title: "Omega Engine demo | Anomalon",
  description: "A guided tour of one recorded Woland run: the agent loop, evals, tracing and context engineering, with real cost and digests.",
  robots: { index: false, follow: false },
};

export default function DemoPage() {
  return <DemoTour />;
}
