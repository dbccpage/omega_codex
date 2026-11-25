import type {
  AuthPort,
  CatalogQueryPort,
  ChatPort,
  DagV2Port,
  PreferencesPort,
  SourceBlobPort,
} from "../domain/ports";
import type { PlaceGroup, ThemeMode } from "../domain/models";

export interface ReaderUseCases {
  readonly auth: AuthPort;
  readonly preferences: {
    getTheme: () => ThemeMode;
    setTheme: (theme: ThemeMode) => void;
  };
  readonly getManifest: CatalogQueryPort["getManifest"];
  readonly listOpenObligations: (filter?: {
    placeGroup?: PlaceGroup | "ALL";
    place?: string;
    statusCategory?: string;
    query?: string;
  }) => ReturnType<CatalogQueryPort["listOpenObligations"]>;
  readonly getClaimCard: CatalogQueryPort["getClaimCard"];
  readonly runObligationCheck: CatalogQueryPort["runObligationCheck"];
  readonly searchClaims: CatalogQueryPort["searchClaims"];
  readonly listFiles: CatalogQueryPort["listFiles"];
  readonly readSource: SourceBlobPort["readSource"];
  readonly listRungs: CatalogQueryPort["listRungs"];
  readonly listReadingSteps: CatalogQueryPort["listReadingSteps"];
  readonly listRungMicroSteps: CatalogQueryPort["listRungMicroSteps"];
  readonly listAllReadingSteps: CatalogQueryPort["listAllReadingSteps"];
  readonly listAtlasSections: CatalogQueryPort["listAtlasSections"];
  readonly listChangelog: CatalogQueryPort["listChangelog"];
  readonly listProvenance: CatalogQueryPort["listProvenance"];
  readonly getTfqmBundle: CatalogQueryPort["getTfqmBundle"];
  readonly listWallAssets: CatalogQueryPort["listWallAssets"];
  readonly getStatusBreakdown: CatalogQueryPort["getStatusBreakdown"];
  readonly chat: ChatPort;
  readonly dagV2: DagV2Port;
}

export function createReaderUseCases(deps: {
  auth: AuthPort;
  preferences: PreferencesPort;
  catalog: CatalogQueryPort;
  blobs: SourceBlobPort;
  chat: ChatPort;
  dagV2: DagV2Port;
}): ReaderUseCases {
  return {
    auth: deps.auth,
    preferences: {
      getTheme: () => deps.preferences.getTheme(),
      setTheme: (theme: ThemeMode) => deps.preferences.setTheme(theme),
    },
    getManifest: () => deps.catalog.getManifest(),
    listOpenObligations: (filter) => deps.catalog.listOpenObligations(filter),
    getClaimCard: (claimId) => deps.catalog.getClaimCard(claimId),
    runObligationCheck: (claimId, includeMotivationEdges) =>
      deps.catalog.runObligationCheck(claimId, includeMotivationEdges),
    searchClaims: (query, limit) => deps.catalog.searchClaims(query, limit),
    listFiles: (filter) => deps.catalog.listFiles(filter),
    readSource: (path) => deps.blobs.readSource(path),
    listRungs: () => deps.catalog.listRungs(),
    listReadingSteps: (rung) => deps.catalog.listReadingSteps(rung),
    listRungMicroSteps: (rung) => deps.catalog.listRungMicroSteps(rung),
    listAllReadingSteps: () => deps.catalog.listAllReadingSteps(),
    listAtlasSections: (query) => deps.catalog.listAtlasSections(query),
    listChangelog: () => deps.catalog.listChangelog(),
    listProvenance: (query) => deps.catalog.listProvenance(query),
    getTfqmBundle: () => deps.catalog.getTfqmBundle(),
    listWallAssets: () => deps.catalog.listWallAssets(),
    getStatusBreakdown: () => deps.catalog.getStatusBreakdown(),
    chat: deps.chat,
    dagV2: deps.dagV2,
  };
}
