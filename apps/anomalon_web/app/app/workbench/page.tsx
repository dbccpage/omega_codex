import AppNav from "@/components/AppNav";
import Workbench from "@/components/workbench/Workbench";
import { keyStatus } from "@/lib/keyvault";
import { auth } from "@clerk/nextjs/server";

// Protected by middleware (/app(.*)). The saved-key status is read here, on the
// server, only to tell the user whether live can work; the key itself never
// leaves the server.
export default async function WorkbenchPage() {
  const localLibrary = process.env.NODE_ENV === "development" && process.env.WORKBENCH_LOCAL_OFFLINE === "1";
  const { userId } = localLibrary
    ? { userId: null }
    : await auth();
  let saved: { present: boolean; last4?: string } | null = null;
  if (userId) {
    try {
      const s = await keyStatus(userId);
      saved = { present: s.present, last4: s.present ? s.last4 : undefined };
    } catch {
      saved = null;
    }
  }
  return (
    <>
      <AppNav current="/app/workbench" />
      <Workbench savedKey={saved} localLibrary={localLibrary} />
    </>
  );
}
