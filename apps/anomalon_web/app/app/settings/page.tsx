import AppNav from "@/components/AppNav";
import KeySettings from "@/components/KeySettings";

export default function SettingsPage() {
  return (
    <>
      <AppNav current="/app/settings" />
      <section className="mx-auto max-w-3xl px-4 py-12">
        <KeySettings />
      </section>
    </>
  );
}
