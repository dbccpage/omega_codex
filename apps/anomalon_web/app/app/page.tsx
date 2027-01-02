import Link from "next/link";
import Analyzer from "@/components/Analyzer";
import AppNav from "@/components/AppNav";
import { currentUser } from "@clerk/nextjs/server";

export default async function AppPage() {
  let email: string | null = null;
  if (process.env.NEXT_PUBLIC_CLERK_PUBLISHABLE_KEY) {
    try {
      const user = await currentUser();
      email = user?.primaryEmailAddress?.emailAddress ?? null;
    } catch {
      email = null;
    }
  }

  return (
    <>
    <AppNav
      current="/app"
      end={
        email ? (
          <>Signed in as {email}</>
        ) : (
          <>
            Example runs without sign-in &middot; <Link href="/sign-in">Sign in</Link> to check your own prompt
          </>
        )
      }
    />
    <section className="an-page an-page--tool" style={{ paddingTop: "16px", paddingBottom: "10px" }}>
      <div className="an-callout" style={{ marginBottom: "8px" }}>
        <strong>Prompt Workbench.</strong>
        <span>Turn a rough prompt into an inspectable prompt package you can download.</span>
        <Link href="/app/workbench">Open the workbench</Link>
        <span aria-hidden="true">·</span>
        <Link href="/workbench">See a recorded example</Link>
      </div>
      <Analyzer isSignedIn={Boolean(email)} />
    </section>
    </>
  );
}
