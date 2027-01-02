import type {
  AtlasPassage,
  AtlasSectionItem,
  AuthSession,
  ChangelogItem,
  ClaimCardDetail,
  ClaimMapLink,
  ClaimSummary,
  EdgeRecord,
  EvidenceRecord,
  ObligationCheckResult,
  ObligationCheckRow,
  OpenObligationItem,
  PlaceGroup,
  ProvenanceItem,
  ReadingStepItem,
  RungInfo,
  RungMicroStepItem,
  SearchHit,
  SnapshotManifest,
  SourceBlobView,
  StatusCategory,
  TfqmBundle,
  TrackedFileItem,
  WallAssetItem,
} from "../../domain/models";
import type { AuthPort, CatalogQueryPort, SourceBlobPort } from "../../domain/ports";
import { err, ok, type AppError, type Result } from "../../domain/result";

const PREVIEW_SESSION_KEY = "omega_codex_preview_auth_v1";

export class LocalPreviewAuthAdapter implements AuthPort {
  readonly mode = "local_preview" as const;

  async getSession(): Promise<Result<AuthSession | null, AppError>> {
    try {
      const saved = window.localStorage.getItem(PREVIEW_SESSION_KEY);
      if (saved) {
        return ok(JSON.parse(saved) as AuthSession);
      }
    } catch {
      // Ignore storage errors
    }
    return ok(null);
  }

  async signInWithPassword(
    email: string,
    password: string
  ): Promise<Result<AuthSession, AppError>> {
    if (!email.trim() || !password.trim()) {
      return err({
        code: "INVALID_INPUT",
        message: "Enter an email and passphrase to unlock local preview mode.",
      });
    }
    const session: AuthSession = {
      userId: "local-preview-reviewer",
      email: email.trim(),
      mode: "local_preview",
    };
    try {
      window.localStorage.setItem(PREVIEW_SESSION_KEY, JSON.stringify(session));
    } catch {
      // Ignore storage errors
    }
    return ok(session);
  }

  async signOut(): Promise<Result<void, AppError>> {
    try {
      window.localStorage.removeItem(PREVIEW_SESSION_KEY);
    } catch {
      // Ignore storage errors
    }
    return ok(undefined);
  }
}

interface RawManifest {
  git_revision: string;
  claim_map_revision: string | null;
  preferred_path_rule: string;
  node_count: number;
  edge_count: number;
  evidence_count: number;
  file_count: number;
  open_obligation_count: number;
  reading_step_count: number;
  rung_micro_step_count: number;
  claim_map_link_count: number;
  atlas_section_count: number;
  changelog_count: number;
  provenance_count: number;
  tfqm_count: number;
  wall_asset_count: number;
  blob_uploaded_count: number;
  blob_omitted_count: number;
  generated_at: string;
}

interface RawClaim {
  id: string;
  code: string;
  title: string;
  statement: string;
  bucket: string;
  status_detail: string;
  status_category: StatusCategory;
  is_open_obligation: boolean;
  layer: string;
  place: string;
  holds_on: string[];
  defines_terms: string[];
  statement_sha256: string;
}

interface RawEdge {
  ordinal: number;
  from_id: string;
  to_id: string;
  kind: string;
  is_deductive: boolean;
  note: string;
}

interface RawEvidence {
  ordinal: number;
  claim_id: string;
  role: string;
  raw_ref: string;
  resolved_path: string | null;
  fragment: string | null;
  symbol: string | null;
  annotation: string | null;
  path_exists: boolean;
}

interface RawBlobIndexEntry {
  git_blob: string;
  byte_size: number;
  content_type: string;
  body_omitted: boolean;
  head_excerpt: string | null;
  head_excerpt_lines: number;
  preview_url: string | null;
}

async function fetchJson<T>(url: string): Promise<T> {
  const res = await fetch(url);
  if (!res.ok) {
    throw new Error(`Failed loading ${url} (HTTP ${res.status})`);
  }
  return (await res.json()) as T;
}

export class LocalPreviewCatalogAdapter implements CatalogQueryPort, SourceBlobPort {
  private manifestP?: Promise<SnapshotManifest>;
  private claimsP?: Promise<ClaimSummary[]>;
  private edgesP?: Promise<EdgeRecord[]>;
  private evidenceP?: Promise<EvidenceRecord[]>;
  private termsP?: Promise<Record<string, string>>;
  private openP?: Promise<OpenObligationItem[]>;
  private filesP?: Promise<TrackedFileItem[]>;
  private rungsP?: Promise<RungInfo[]>;
  private stepsP?: Promise<ReadingStepItem[]>;
  private microStepsP?: Promise<RungMicroStepItem[]>;
  private claimMapP?: Promise<ClaimMapLink[]>;
  private passagesP?: Promise<Record<string, { heading: string; body: string }>>;
  private sectionsP?: Promise<AtlasSectionItem[]>;
  private changelogP?: Promise<ChangelogItem[]>;
  private provenanceP?: Promise<ProvenanceItem[]>;
  private tfqmP?: Promise<TfqmBundle>;
  private wallsP?: Promise<WallAssetItem[]>;
  private blobsIndexP?: Promise<Record<string, RawBlobIndexEntry>>;

  private loadManifest(): Promise<SnapshotManifest> {
    if (!this.manifestP) {
      this.manifestP = fetchJson<RawManifest>("/preview/manifest.json").then((m) => ({
        gitRevision: m.git_revision,
        claimMapRevision: m.claim_map_revision,
        preferredPathRule: m.preferred_path_rule,
        nodeCount: m.node_count,
        edgeCount: m.edge_count,
        evidenceCount: m.evidence_count,
        fileCount: m.file_count,
        openObligationCount: m.open_obligation_count,
        readingStepCount: m.reading_step_count,
        rungMicroStepCount: m.rung_micro_step_count,
        claimMapLinkCount: m.claim_map_link_count,
        atlasSectionCount: m.atlas_section_count,
        changelogCount: m.changelog_count,
        provenanceCount: m.provenance_count,
        tfqmCount: m.tfqm_count,
        wallAssetCount: m.wall_asset_count,
        blobUploadedCount: m.blob_uploaded_count,
        blobOmittedCount: m.blob_omitted_count,
        generatedAt: m.generated_at,
      }));
    }
    return this.manifestP;
  }

  private loadClaims(): Promise<ClaimSummary[]> {
    if (!this.claimsP) {
      this.claimsP = fetchJson<RawClaim[]>("/preview/claims.json").then((rows) =>
        rows.map((c) => ({
          id: c.id,
          code: c.code,
          title: c.title,
          statement: c.statement,
          bucket: c.bucket,
          statusDetail: c.status_detail,
          statusCategory: c.status_category,
          isOpenObligation: c.is_open_obligation,
          layer: c.layer,
          place: c.place,
          holdsOn: c.holds_on,
          definesTerms: c.defines_terms,
          statementSha256: c.statement_sha256,
        }))
      );
    }
    return this.claimsP;
  }

  private loadEdges(): Promise<EdgeRecord[]> {
    if (!this.edgesP) {
      this.edgesP = fetchJson<RawEdge[]>("/preview/edges.json").then((rows) =>
        rows.map((e) => ({
          ordinal: e.ordinal,
          fromId: e.from_id,
          toId: e.to_id,
          kind: e.kind,
          isDeductive: e.is_deductive,
          note: e.note,
        }))
      );
    }
    return this.edgesP;
  }

  private loadEvidence(): Promise<EvidenceRecord[]> {
    if (!this.evidenceP) {
      this.evidenceP = fetchJson<RawEvidence[]>("/preview/evidence.json").then((rows) =>
        rows.map((ev) => ({
          ordinal: ev.ordinal,
          claimId: ev.claim_id,
          role: ev.role,
          rawRef: ev.raw_ref,
          resolvedPath: ev.resolved_path,
          fragment: ev.fragment,
          symbol: ev.symbol,
          annotation: ev.annotation,
          pathExists: ev.path_exists,
        }))
      );
    }
    return this.evidenceP;
  }

  private loadTerms(): Promise<Record<string, string>> {
    if (!this.termsP) {
      this.termsP = fetchJson<Array<{ term_name: string; supplier_claim_id: string }>>(
        "/preview/terms.json"
      ).then((rows) => {
        const map: Record<string, string> = {};
        for (const r of rows) map[r.term_name] = r.supplier_claim_id;
        return map;
      });
    }
    return this.termsP;
  }

  private loadOpen(): Promise<OpenObligationItem[]> {
    if (!this.openP) {
      this.openP = fetchJson<
        Array<{
          dag_id: string;
          place: string;
          place_group: PlaceGroup;
          dag_status: string;
          status_category: StatusCategory;
          title: string;
          statement: string;
          source_documents: string[];
          local_followup: string;
        }>
      >("/preview/open_obligations.json").then((rows) =>
        rows.map((r) => ({
          dagId: r.dag_id,
          place: r.place,
          placeGroup: r.place_group,
          dagStatus: r.dag_status,
          statusCategory: r.status_category,
          title: r.title,
          statement: r.statement,
          sourceDocuments: r.source_documents,
          localFollowup: r.local_followup,
        }))
      );
    }
    return this.openP;
  }

  private loadFiles(): Promise<TrackedFileItem[]> {
    if (!this.filesP) {
      this.filesP = fetchJson<
        Array<{
          path: string;
          git_mode: string;
          git_blob: string;
          bytes: number;
          topic: string;
          kind: string;
          preferred_path: string;
          same_blob_paths: number;
          owner_ids: string[];
          previous_paths: string[];
        }>
      >("/preview/files.json").then((rows) =>
        rows.map((f) => ({
          path: f.path,
          gitMode: f.git_mode,
          gitBlob: f.git_blob,
          bytes: f.bytes,
          topic: f.topic,
          kind: f.kind,
          preferredPath: f.preferred_path,
          sameBlobPaths: f.same_blob_paths,
          ownerIds: f.owner_ids,
          previousPaths: f.previous_paths,
        }))
      );
    }
    return this.filesP;
  }

  private loadRungs(): Promise<RungInfo[]> {
    if (!this.rungsP) {
      this.rungsP = fetchJson<
        Array<{
          rung_key: string;
          rung_order: number;
          name: string;
          about: string;
          exit_test: string;
          status: string;
          forced_summary: string;
          admitted_summary: string;
          missing_summary: string;
        }>
      >("/preview/rungs.json").then((rows) =>
        rows.map((r) => ({
          rungKey: r.rung_key,
          rungOrder: r.rung_order,
          name: r.name,
          about: r.about,
          exitTest: r.exit_test,
          status: r.status,
          forcedSummary: r.forced_summary,
          admittedSummary: r.admitted_summary,
          missingSummary: r.missing_summary,
        }))
      );
    }
    return this.rungsP;
  }

  private loadSteps(): Promise<ReadingStepItem[]> {
    if (!this.stepsP) {
      this.stepsP = fetchJson<
        Array<{
          rung: string;
          step_in_rung: number;
          dag_id: string;
          caption: string;
          price_or_result_on_terms: string;
          rung_section: string;
          open_obligations_in_closure: string[];
          input_closure_dag_ids: string[];
          priced_intermediate_steps: Array<{ step: string; price: string }>;
          ledger_gap: string;
          remaining_obligation: string;
        }>
      >("/preview/reading_steps.json").then((rows) =>
        rows.map((s) => ({
          rung: s.rung,
          stepInRung: s.step_in_rung,
          dagId: s.dag_id,
          caption: s.caption,
          priceOrResultOnTerms: s.price_or_result_on_terms,
          rungSection: s.rung_section,
          openObligationsInClosure: s.open_obligations_in_closure,
          inputClosureDagIds: s.input_closure_dag_ids,
          pricedIntermediateSteps: s.priced_intermediate_steps,
          ledgerGap: s.ledger_gap,
          remainingObligation: s.remaining_obligation,
        }))
      );
    }
    return this.stepsP;
  }

  private loadMicroSteps(): Promise<RungMicroStepItem[]> {
    if (!this.microStepsP) {
      this.microStepsP = fetchJson<
        Array<{
          rung: string;
          row_ordinal: number;
          section: string;
          dag_id: string;
          step_in_record: number;
          step_label: string;
          price: string;
          direct_terms: string;
          dag_status: string;
        }>
      >("/preview/rung_micro_steps.json").then((rows) =>
        rows.map((m) => ({
          rung: m.rung,
          rowOrdinal: m.row_ordinal,
          section: m.section,
          dagId: m.dag_id,
          stepInRecord: m.step_in_record,
          stepLabel: m.step_label,
          price: m.price,
          directTerms: m.direct_terms,
          dagStatus: m.dag_status,
        }))
      );
    }
    return this.microStepsP;
  }

  private loadClaimMap(): Promise<ClaimMapLink[]> {
    if (!this.claimMapP) {
      this.claimMapP = fetchJson<
        Array<{
          dag_id: string;
          ledger_claim_id: string;
          link_strength: "primary" | "claim_specific" | "context";
          ledger_status: string;
          ledger_lines: string;
          has_atlas_prose: boolean;
          atlas_prose_lines: number[];
        }>
      >("/preview/claim_map_links.json").then((rows) =>
        rows.map((l) => ({
          dagId: l.dag_id,
          ledgerClaimId: l.ledger_claim_id,
          linkStrength: l.link_strength,
          ledgerStatus: l.ledger_status,
          ledgerLines: l.ledger_lines,
          hasAtlasProse: l.has_atlas_prose,
          atlasProseLines: l.atlas_prose_lines,
        }))
      );
    }
    return this.claimMapP;
  }

  private loadPassages(): Promise<Record<string, { heading: string; body: string }>> {
    if (!this.passagesP) {
      this.passagesP = fetchJson<Record<string, { heading: string; body: string }>>(
        "/preview/atlas_passages.json"
      );
    }
    return this.passagesP;
  }

  private loadSections(): Promise<AtlasSectionItem[]> {
    if (!this.sectionsP) {
      this.sectionsP = fetchJson<
        Array<{
          ordinal: number;
          level: number;
          anchor: string;
          heading: string;
          line_start: number;
          line_end: number;
          body: string;
          body_truncated: boolean;
          referenced_ids: string[];
        }>
      >("/preview/atlas_sections.json").then((rows) =>
        rows.map((s) => ({
          ordinal: s.ordinal,
          level: s.level,
          anchor: s.anchor,
          heading: s.heading,
          lineStart: s.line_start,
          lineEnd: s.line_end,
          body: s.body,
          bodyTruncated: s.body_truncated,
          referencedIds: s.referenced_ids,
        }))
      );
    }
    return this.sectionsP;
  }

  private loadChangelog(): Promise<ChangelogItem[]> {
    if (!this.changelogP) {
      this.changelogP = fetchJson<
        Array<{
          ordinal: number;
          heading: string;
          line_start: number;
          body: string;
          referenced_ids: string[];
        }>
      >("/preview/changelog.json").then((rows) =>
        rows.map((c) => ({
          ordinal: c.ordinal,
          heading: c.heading,
          lineStart: c.line_start,
          body: c.body,
          referencedIds: c.referenced_ids,
        }))
      );
    }
    return this.changelogP;
  }

  private loadProvenance(): Promise<ProvenanceItem[]> {
    if (!this.provenanceP) {
      this.provenanceP = fetchJson<
        Array<{
          ordinal: number;
          current_path: string;
          source_path: string;
          sha256: string;
          size_bytes: number;
          edited_after_copy: boolean;
          category: string;
        }>
      >("/preview/provenance.json").then((rows) =>
        rows.map((p) => ({
          ordinal: p.ordinal,
          currentPath: p.current_path,
          sourcePath: p.source_path,
          sha256: p.sha256,
          sizeBytes: p.size_bytes,
          editedAfterCopy: p.edited_after_copy,
          category: p.category,
        }))
      );
    }
    return this.provenanceP;
  }

  private loadTfqm(): Promise<TfqmBundle> {
    if (!this.tfqmP) {
      this.tfqmP = fetchJson<{
        migration_markdown: string;
        atlas_readme_markdown: string;
        records: Array<{
          ordinal: number;
          source_revision: string;
          record_type: string;
          record_id: string;
          stage: string;
          status: string;
          joint_inputs: string[];
          output_id: string;
          summary: string;
        }>;
      }>("/preview/tfqm.json").then((raw) => ({
        migrationMarkdown: raw.migration_markdown,
        atlasReadmeMarkdown: raw.atlas_readme_markdown,
        records: raw.records.map((r) => ({
          ordinal: r.ordinal,
          sourceRevision: r.source_revision,
          recordType: r.record_type,
          recordId: r.record_id,
          stage: r.stage,
          status: r.status,
          jointInputs: r.joint_inputs,
          outputId: r.output_id,
          summary: r.summary,
        })),
      }));
    }
    return this.tfqmP;
  }

  private loadWalls(): Promise<WallAssetItem[]> {
    if (!this.wallsP) {
      this.wallsP = fetchJson<
        Array<{
          asset_key: string;
          title: string;
          rung: string | null;
          media_type: string;
          byte_size: number;
          url: string;
        }>
      >("/preview/walls.json").then((rows) =>
        rows.map((w) => ({
          assetKey: w.asset_key,
          title: w.title,
          rung: w.rung,
          mediaType: w.media_type,
          byteSize: w.byte_size,
          url: w.url,
        }))
      );
    }
    return this.wallsP;
  }

  private loadBlobsIndex(): Promise<Record<string, RawBlobIndexEntry>> {
    if (!this.blobsIndexP) {
      this.blobsIndexP = fetchJson<Record<string, RawBlobIndexEntry>>(
        "/preview/blobs_index.json"
      );
    }
    return this.blobsIndexP;
  }

  async getManifest(): Promise<Result<SnapshotManifest, AppError>> {
    try {
      return ok(await this.loadManifest());
    } catch (e) {
      return err({ code: "NETWORK_ERROR", message: String(e) });
    }
  }

  async listOpenObligations(filter?: {
    placeGroup?: PlaceGroup | "ALL";
    place?: string;
    statusCategory?: string;
    query?: string;
  }): Promise<Result<readonly OpenObligationItem[], AppError>> {
    try {
      const all = await this.loadOpen();
      const q = (filter?.query ?? "").trim().toLowerCase();
      const filtered = all.filter((item) => {
        if (filter?.placeGroup && filter.placeGroup !== "ALL" && item.placeGroup !== filter.placeGroup) {
          return false;
        }
        if (filter?.place && filter.place !== "ALL" && item.place !== filter.place) {
          return false;
        }
        if (
          filter?.statusCategory &&
          filter.statusCategory !== "ALL" &&
          item.statusCategory !== filter.statusCategory
        ) {
          return false;
        }
        if (q) {
          const hay = `${item.dagId} ${item.title} ${item.statement} ${item.place}`.toLowerCase();
          if (!hay.includes(q)) return false;
        }
        return true;
      });
      return ok(filtered);
    } catch (e) {
      return err({ code: "NETWORK_ERROR", message: String(e) });
    }
  }

  async getClaimCard(claimId: string): Promise<Result<ClaimCardDetail, AppError>> {
    try {
      const [claims, edges, evidence, terms, links, passages, steps] = await Promise.all([
        this.loadClaims(),
        this.loadEdges(),
        this.loadEvidence(),
        this.loadTerms(),
        this.loadClaimMap(),
        this.loadPassages(),
        this.loadSteps(),
      ]);
      const target = claims.find((c) => c.id.toUpperCase() === claimId.toUpperCase());
      if (!target) {
        return err({ code: "NOT_FOUND", message: `Claim ${claimId} not found in this snapshot.` });
      }
      const claimLinks = links.filter((l) => l.dagId === target.id);
      const passageLineSet = new Set<number>();
      for (const link of claimLinks) {
        for (const ln of link.atlasProseLines) passageLineSet.add(ln);
      }
      const atlasPassages: AtlasPassage[] = Array.from(passageLineSet)
        .sort((a, b) => a - b)
        .map((ln) => {
          const found = passages[String(ln)];
          return found ? { sourceLine: ln, heading: found.heading, body: found.body } : null;
        })
        .filter((x): x is AtlasPassage => x !== null);

      const step = steps.find((s) => s.dagId === target.id);
      const termSuppliers: Record<string, string> = {};
      for (const term of target.holdsOn) {
        if (terms[term]) termSuppliers[term] = terms[term];
      }

      return ok({
        claim: target,
        evidence: evidence.filter((ev) => ev.claimId === target.id),
        incomingEdges: edges.filter((e) => e.toId === target.id),
        outgoingEdges: edges.filter((e) => e.fromId === target.id),
        termSuppliers,
        claimMapLinks: claimLinks,
        atlasPassages,
        onReadingPath: Boolean(step),
        readingRung: step?.rung ?? null,
      });
    } catch (e) {
      return err({ code: "NETWORK_ERROR", message: String(e) });
    }
  }

  async runObligationCheck(
    claimId: string,
    includeMotivationEdges: boolean
  ): Promise<Result<ObligationCheckResult, AppError>> {
    try {
      const [claims, edges, steps] = await Promise.all([
        this.loadClaims(),
        this.loadEdges(),
        this.loadSteps(),
      ]);
      const byId = new Map(claims.map((c) => [c.id, c]));
      const target = byId.get(claimId);
      if (!target) {
        return err({ code: "NOT_FOUND", message: `Claim ${claimId} not found.` });
      }
      const step = steps.find((s) => s.dagId === target.id);
      if (step) {
        const openSet = new Set(step.openObligationsInClosure);
        const ids = new Set<string>(step.openObligationsInClosure);
        for (const cid of step.inputClosureDagIds) {
          const c = byId.get(cid);
          if (c && c.isOpenObligation) ids.add(cid);
        }
        const rows: ObligationCheckRow[] = [];
        for (const id of ids) {
          const c = byId.get(id);
          if (!c) continue;
          rows.push({
            targetId: c.id,
            title: c.title,
            bucket: c.bucket,
            statusDetail: c.statusDetail,
            statusCategory: c.statusCategory,
            isOpenObligation: c.isOpenObligation,
            hopDepth: 0,
            edgeKind: openSet.has(id) ? "open_closure" : "input_closure",
          });
        }
        rows.sort((a, b) => Number(b.isOpenObligation) - Number(a.isOpenObligation) || a.targetId.localeCompare(b.targetId));
        return ok({
          claimId: target.id,
          checkKind: "reading_path_closure",
          includeMotivationEdges,
          rows,
          pricedIntermediateSteps: step.pricedIntermediateSteps,
        });
      }

      const incomingByTo = new Map<string, EdgeRecord[]>();
      for (const e of edges) {
        if (!includeMotivationEdges && !e.isDeductive) continue;
        const list = incomingByTo.get(e.toId) ?? [];
        list.push(e);
        incomingByTo.set(e.toId, list);
      }

      const found = new Map<string, { depth: number; kind: string }>();
      const hop1: string[] = [];
      for (const e of incomingByTo.get(target.id) ?? []) {
        if (e.fromId === target.id) continue;
        if (!found.has(e.fromId)) {
          found.set(e.fromId, { depth: 1, kind: e.kind });
          hop1.push(e.fromId);
        }
      }
      for (const h1 of hop1) {
        for (const e of incomingByTo.get(h1) ?? []) {
          if (e.fromId === target.id || e.fromId === h1) continue;
          if (!found.has(e.fromId)) {
            found.set(e.fromId, { depth: 2, kind: e.kind });
          }
        }
      }

      const rows: ObligationCheckRow[] = [];
      for (const [id, info] of found.entries()) {
        const c = byId.get(id);
        if (!c) continue;
        rows.push({
          targetId: c.id,
          title: c.title,
          bucket: c.bucket,
          statusDetail: c.statusDetail,
          statusCategory: c.statusCategory,
          isOpenObligation: c.isOpenObligation,
          hopDepth: info.depth,
          edgeKind: info.kind,
        });
      }
      rows.sort(
        (a, b) =>
          Number(b.isOpenObligation) - Number(a.isOpenObligation) ||
          a.hopDepth - b.hopDepth ||
          a.targetId.localeCompare(b.targetId)
      );
      return ok({
        claimId: target.id,
        checkKind: "incoming_depth_2",
        includeMotivationEdges,
        rows,
        pricedIntermediateSteps: [],
      });
    } catch (e) {
      return err({ code: "NETWORK_ERROR", message: String(e) });
    }
  }

  async searchClaims(query: string, limit = 20): Promise<Result<readonly SearchHit[], AppError>> {
    try {
      const q = query.trim();
      if (!q) return ok([]);
      const claims = await this.loadClaims();
      const qUpper = q.toUpperCase();
      const tokens = q
        .toLowerCase()
        .split(/\s+/)
        .filter((t) => t.length > 1);

      const hits: SearchHit[] = [];
      for (const c of claims) {
        if (c.id.toUpperCase() === qUpper || c.code.toUpperCase() === qUpper) {
          hits.push({
            id: c.id,
            code: c.code,
            title: c.title,
            bucket: c.bucket,
            statusDetail: c.statusDetail,
            statusCategory: c.statusCategory,
            place: c.place,
            matchKind: "exact_id",
            score: 1000,
          });
          continue;
        }
        if (tokens.length === 0) continue;
        const titleHay = `${c.id} ${c.code} ${c.title}`.toLowerCase();
        const stmtHay = c.statement.toLowerCase();
        let score = 0;
        let allMatched = true;
        for (const tok of tokens) {
          const inTitle = titleHay.includes(tok);
          const inStmt = stmtHay.includes(tok);
          if (!inTitle && !inStmt) {
            allMatched = false;
            break;
          }
          if (inTitle) score += 6;
          if (inStmt) score += 2;
        }
        if (allMatched && score > 0) {
          hits.push({
            id: c.id,
            code: c.code,
            title: c.title,
            bucket: c.bucket,
            statusDetail: c.statusDetail,
            statusCategory: c.statusCategory,
            place: c.place,
            matchKind: "full_text",
            score,
          });
        }
      }
      hits.sort((a, b) => b.score - a.score || a.id.localeCompare(b.id));
      return ok(hits.slice(0, limit));
    } catch (e) {
      return err({ code: "NETWORK_ERROR", message: String(e) });
    }
  }

  async listFiles(filter?: {
    owner?: string;
    pathPrefix?: string;
    kind?: string;
    query?: string;
  }): Promise<Result<readonly TrackedFileItem[], AppError>> {
    try {
      const files = await this.loadFiles();
      const ownerUpper = filter?.owner?.trim().toUpperCase() ?? "";
      const prefix = filter?.pathPrefix?.trim().toLowerCase() ?? "";
      const kind = filter?.kind?.trim() ?? "";
      const q = filter?.query?.trim().toLowerCase() ?? "";
      return ok(
        files.filter((f) => {
          if (ownerUpper && !f.ownerIds.some((id) => id.toUpperCase() === ownerUpper)) return false;
          if (prefix && !f.path.toLowerCase().startsWith(prefix)) return false;
          if (kind && kind !== "ALL" && f.kind !== kind) return false;
          if (q) {
            const hay = `${f.path} ${f.gitBlob} ${f.topic} ${f.ownerIds.join(" ")} ${f.previousPaths.join(" ")}`.toLowerCase();
            if (!hay.includes(q)) return false;
          }
          return true;
        })
      );
    } catch (e) {
      return err({ code: "NETWORK_ERROR", message: String(e) });
    }
  }

  async readSource(path: string): Promise<Result<SourceBlobView, AppError>> {
    try {
      const [manifest, blobsIndex, files] = await Promise.all([
        this.loadManifest(),
        this.loadBlobsIndex(),
        this.loadFiles(),
      ]);
      const cleanPath = path.split("#")[0].trim();
      const entry = blobsIndex[cleanPath];
      if (!entry) {
        const tracked = files.find((f) => f.path === cleanPath);
        return ok({
          path: cleanPath,
          gitBlob: tracked?.gitBlob ?? null,
          byteSize: tracked?.bytes ?? 0,
          contentType: "text/plain",
          bodyOmitted: true,
          isCited: false,
          content: null,
          headExcerpt: null,
          headExcerptLines: 0,
          snapshotRevision: manifest.gitRevision,
        });
      }

      let content: string | null = null;
      if (!entry.body_omitted && entry.preview_url) {
        const res = await fetch(entry.preview_url);
        if (res.ok) content = await res.text();
      }
      return ok({
        path: cleanPath,
        gitBlob: entry.git_blob,
        byteSize: entry.byte_size,
        contentType: entry.content_type,
        bodyOmitted: entry.body_omitted || content === null,
        isCited: true,
        content,
        headExcerpt: entry.head_excerpt,
        headExcerptLines: entry.head_excerpt_lines,
        snapshotRevision: manifest.gitRevision,
      });
    } catch (e) {
      return err({ code: "NETWORK_ERROR", message: String(e) });
    }
  }

  async listRungs(): Promise<Result<readonly RungInfo[], AppError>> {
    try {
      return ok(await this.loadRungs());
    } catch (e) {
      return err({ code: "NETWORK_ERROR", message: String(e) });
    }
  }

  async listReadingSteps(rung: string): Promise<Result<readonly ReadingStepItem[], AppError>> {
    try {
      const steps = await this.loadSteps();
      return ok(
        steps
          .filter((s) => s.rung.toUpperCase() === rung.toUpperCase())
          .sort((a, b) => a.stepInRung - b.stepInRung)
      );
    } catch (e) {
      return err({ code: "NETWORK_ERROR", message: String(e) });
    }
  }

  async listAllReadingSteps(): Promise<Result<readonly ReadingStepItem[], AppError>> {
    try {
      return ok(await this.loadSteps());
    } catch (e) {
      return err({ code: "NETWORK_ERROR", message: String(e) });
    }
  }

  async listRungMicroSteps(rung: string): Promise<Result<readonly RungMicroStepItem[], AppError>> {
    try {
      const all = await this.loadMicroSteps();
      return ok(all.filter((m) => m.rung.toUpperCase() === rung.toUpperCase()));
    } catch (e) {
      return err({ code: "NETWORK_ERROR", message: String(e) });
    }
  }

  async listAtlasSections(query?: string): Promise<Result<readonly AtlasSectionItem[], AppError>> {
    try {
      const all = await this.loadSections();
      const q = (query ?? "").trim().toLowerCase();
      if (!q) return ok(all);
      return ok(
        all.filter(
          (s) =>
            s.heading.toLowerCase().includes(q) ||
            s.body.toLowerCase().includes(q) ||
            s.referencedIds.some((id) => id.toLowerCase().includes(q))
        )
      );
    } catch (e) {
      return err({ code: "NETWORK_ERROR", message: String(e) });
    }
  }

  async listChangelog(): Promise<Result<readonly ChangelogItem[], AppError>> {
    try {
      return ok(await this.loadChangelog());
    } catch (e) {
      return err({ code: "NETWORK_ERROR", message: String(e) });
    }
  }

  async listProvenance(query?: string): Promise<Result<readonly ProvenanceItem[], AppError>> {
    try {
      const all = await this.loadProvenance();
      const q = (query ?? "").trim().toLowerCase();
      if (!q) return ok(all);
      return ok(
        all.filter(
          (p) =>
            p.currentPath.toLowerCase().includes(q) ||
            p.sourcePath.toLowerCase().includes(q) ||
            p.sha256.toLowerCase().includes(q)
        )
      );
    } catch (e) {
      return err({ code: "NETWORK_ERROR", message: String(e) });
    }
  }

  async getTfqmBundle(): Promise<Result<TfqmBundle, AppError>> {
    try {
      return ok(await this.loadTfqm());
    } catch (e) {
      return err({ code: "NETWORK_ERROR", message: String(e) });
    }
  }

  async listWallAssets(): Promise<Result<readonly WallAssetItem[], AppError>> {
    try {
      return ok(await this.loadWalls());
    } catch (e) {
      return err({ code: "NETWORK_ERROR", message: String(e) });
    }
  }

  async getStatusBreakdown(): Promise<
    Result<
      {
        readonly byBucketStatus: readonly {
          readonly bucket: string;
          readonly statusDetail: string;
          readonly count: number;
        }[];
        readonly byPlaceGroup: readonly { readonly placeGroup: string; readonly count: number }[];
        readonly byRungBucket: readonly {
          readonly rung: string;
          readonly derived: number;
          readonly owed: number;
          readonly imagined: number;
        }[];
      },
      AppError
    >
  > {
    try {
      const [claims, open] = await Promise.all([this.loadClaims(), this.loadOpen()]);
      const bsMap = new Map<string, { bucket: string; statusDetail: string; count: number }>();
      const rungMap = new Map<string, { derived: number; owed: number; imagined: number }>();
      for (const rk of ["R1", "R2", "R3", "R4", "R5", "R6", "R7"]) {
        rungMap.set(rk, { derived: 0, owed: 0, imagined: 0 });
      }
      for (const c of claims) {
        const key = `${c.bucket}|${c.statusDetail}`;
        const cur = bsMap.get(key) ?? {
          bucket: c.bucket,
          statusDetail: c.statusDetail,
          count: 0,
        };
        cur.count += 1;
        bsMap.set(key, cur);

        const rEntry = rungMap.get(c.place);
        if (rEntry) {
          if (c.bucket === "DERIVED") rEntry.derived += 1;
          else if (c.bucket === "OWED") rEntry.owed += 1;
          else rEntry.imagined += 1;
        }
      }
      const pgMap = new Map<string, number>();
      for (const o of open) {
        pgMap.set(o.placeGroup, (pgMap.get(o.placeGroup) ?? 0) + 1);
      }

      return ok({
        byBucketStatus: Array.from(bsMap.values()).sort((a, b) => b.count - a.count),
        byPlaceGroup: Array.from(pgMap.entries()).map(([placeGroup, count]) => ({
          placeGroup,
          count,
        })),
        byRungBucket: Array.from(rungMap.entries()).map(([rung, v]) => ({ rung, ...v })),
      });
    } catch (e) {
      return err({ code: "NETWORK_ERROR", message: String(e) });
    }
  }
}
