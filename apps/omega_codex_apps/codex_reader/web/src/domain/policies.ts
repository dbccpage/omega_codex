import type { StatusCategory } from "./models";

export interface StatusTone {
  readonly label: string;
  readonly tone: "derived" | "owed" | "open" | "planned";
  readonly isOpenObligation: boolean;
}

export function classifyStatusTone(category: StatusCategory): StatusTone {
  switch (category) {
    case "DERIVED_VERIFIED":
      return { label: "Verified", tone: "derived", isOpenObligation: false };
    case "DERIVED_CONDITIONAL":
      return { label: "Derived (Conditional)", tone: "derived", isOpenObligation: false };
    case "DISCHARGED_OBLIGATION":
      return { label: "Discharged", tone: "derived", isOpenObligation: false };
    case "OPEN_OBLIGATION":
      return { label: "Open Obligation", tone: "open", isOpenObligation: true };
    case "PRICED_OBLIGATION":
      return { label: "Priced Obligation", tone: "owed", isOpenObligation: true };
    case "SUPPLIED_HOST_TERMS":
      return { label: "Supplied Host Terms", tone: "owed", isOpenObligation: true };
    case "ARCHIVED_UNREPLAYED":
      return { label: "Archived Unreplayed", tone: "owed", isOpenObligation: true };
    case "UNRECONSTRUCTED_EMPIRICAL":
      return { label: "Unreconstructed Empirical", tone: "owed", isOpenObligation: true };
    case "PLANNED_STAGE":
      return { label: "Planned Stage", tone: "planned", isOpenObligation: false };
    default:
      return { label: "Recorded", tone: "planned", isOpenObligation: false };
  }
}

export function groupEvidenceRoles(role: string): string {
  const labels: Record<string, string> = {
    lean_file: "Lean 4 Source Files",
    lean_module: "Lean 4 Modules",
    lean_theorem: "Lean 4 Theorems",
    receipt_json: "Lean Verification Receipts",
    rust_check: "Rust Executable Checks",
    rust_module: "Rust Modules",
    rust_receipt_json: "Rust Verification Receipts",
    rust_adapter: "Rust Adapters",
    rust_diagnostic: "Rust Diagnostics",
    rust_correspondence: "Rust Correspondence Notes",
    receipt_checker_after_registration: "Post-Registration Checkers",
    agda_file: "Cubical Agda Sources",
    legacy_audit_script: "Historical Audit Scripts",
    doc_ref: "Derivation & Reference Docs",
  };
  return labels[role] ?? role;
}
