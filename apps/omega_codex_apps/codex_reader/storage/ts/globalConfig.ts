// Vercel Global Config (formerly Edge Config) adapter with env & default fallback.

export interface GlobalConfigSdkLike {
  get: <T = unknown>(key: string) => Promise<T | undefined>;
  getAll: <T = Record<string, unknown>>(keys?: string[]) => Promise<T>;
  has: (key: string) => Promise<boolean>;
}

const DEFAULT_FLAGS: Record<string, unknown> = {
  dag_v2_enabled: true,
  require_100pct_edge_terms_approval: true,
  max_packet_token_budget: 4000,
  max_inline_blob_bytes: 262_144,
};

export interface GlobalConfigOptions {
  sdk?: GlobalConfigSdkLike;
  env?: Record<string, string | undefined>;
}

export async function getFeatureFlag<T = unknown>(
  key: string,
  fallbackValue?: T,
  options: GlobalConfigOptions = {}
): Promise<T | undefined> {
  const env = options.env ?? process.env;
  const hasConnection = Boolean((env.GLOBAL_CONFIG ?? env.EDGE_CONFIG ?? "").trim());
  if (options.sdk || hasConnection) {
    try {
      const sdk = options.sdk ?? ((await import("@vercel/global-config")) as unknown as GlobalConfigSdkLike);
      const val = await sdk.get<T>(key);
      if (val !== undefined) return val;
    } catch {
      // Fall back cleanly when SDK package is absent in offline test environments
    }
  }
  const rawEnv = (env.GLOBAL_CONFIG ?? env.EDGE_CONFIG ?? "").trim();
  if (rawEnv.startsWith("{")) {
    const parsed = JSON.parse(rawEnv) as Record<string, unknown>;
    if (key in parsed) return parsed[key] as T;
  }
  if (key in DEFAULT_FLAGS) {
    return DEFAULT_FLAGS[key] as T;
  }
  return fallbackValue;
}
