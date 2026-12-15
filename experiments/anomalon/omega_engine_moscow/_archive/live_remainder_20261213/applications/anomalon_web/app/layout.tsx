import type { Metadata } from "next";
import Script from "next/script";
import { ClerkProvider } from "@clerk/nextjs";
import Header from "@/components/Header";
import "./globals.css";

export const metadata: Metadata = {
  title: "Anomalon",
  description:
    "Anomalon builds tools that check what software and models claim, and show the evidence behind each answer.",
  icons: { icon: "/ds/v1/favicon.svg" },
};

export default function RootLayout({ children }: LayoutProps<"/">) {
  const hasClerk = Boolean(process.env.NEXT_PUBLIC_CLERK_PUBLISHABLE_KEY);
  const shell = (
    <>
      <Header hasClerk={hasClerk} />
      <main className="flex-1">{children}</main>
      <footer className="an-footer">
        <div className="an-footer__in">
          <span>&copy; {new Date().getFullYear()} Anomalon</span>
          <a href="/about/">About</a>
          <a href="/contact/">Contact</a>
        </div>
      </footer>
    </>
  );

  return (
    // suppressHydrationWarning: the inline script below may set data-theme on <html> before React hydrates.
    <html lang="en" className="h-full" suppressHydrationWarning>
      <head>
        {/* Applies a visitor's saved light/dark choice before first paint (same snippet as hub/build.py). */}
        <script
          dangerouslySetInnerHTML={{
            __html:
              'try{var t=localStorage.getItem("an-theme");if(t==="dark"||t==="light")document.documentElement.setAttribute("data-theme",t)}catch(e){}',
          }}
        />
        {/* Same stylesheet as the static hub pages and the *.anomalon.com tools. */}
        {/* eslint-disable-next-line @next/next/no-css-tags */}
        <link rel="stylesheet" href="/ds/v1/anomalon.css" />
      </head>
      <body className="an min-h-full flex flex-col">
        {hasClerk ? (
          <ClerkProvider signInUrl="/sign-in" signUpUrl="/sign-up">
            {shell}
          </ClerkProvider>
        ) : (
          shell
        )}
        <Script src="/ds/v1/anomalon.js" strategy="afterInteractive" />
      </body>
    </html>
  );
}
