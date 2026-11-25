// Lazy Postgres / Neon / Supabase server database helpers.
// Uses explicit getDb() lazy initialization without JavaScript Proxy wrappers.

export interface DbQueryClient {
  query: (sqlText: string, params?: unknown[]) => Promise<{ rows: Record<string, unknown>[] }>;
}

export interface DbDependencies {
  loadNeon?: () => Promise<{ neon: (url: string) => unknown }>;
  loadPg?: () => Promise<{ Pool: new (opts: { connectionString: string }) => DbQueryClient }>;
  loadVercelFunctions?: () => Promise<{ attachDatabasePool?: (pool: unknown) => void }>;
  loadSupabase?: () => Promise<{ createClient: (url: string, key: string) => unknown }>;
  env?: Record<string, string | undefined>;
}

let cachedDb: DbQueryClient | null = null;
let cachedPool: DbQueryClient | null = null;
let cachedSupabase: unknown = null;

export function resetDbCacheForTests(): void {
  cachedDb = null;
  cachedPool = null;
  cachedSupabase = null;
}

export async function getDb(deps: DbDependencies = {}): Promise<DbQueryClient> {
  if (cachedDb) {
    return cachedDb;
  }
  const env = deps.env ?? process.env;
  const databaseUrl = (env.DATABASE_URL ?? "").trim();
  if (!databaseUrl) {
    throw new Error("DATABASE_URL is required to initialize Neon database client");
  }
  const neonMod = deps.loadNeon
    ? await deps.loadNeon()
    : ((await import("@neondatabase/serverless")) as { neon: (url: string) => unknown });
  const sqlFn = neonMod.neon(databaseUrl) as {
    query?: (sqlText: string, params?: unknown[]) => Promise<Record<string, unknown>[]>;
    (strings: TemplateStringsArray, ...values: unknown[]): Promise<Record<string, unknown>[]>;
  };

  cachedDb = {
    async query(sqlText: string, params: unknown[] = []): Promise<{ rows: Record<string, unknown>[] }> {
      if (typeof sqlFn.query === "function") {
        const rows = await sqlFn.query(sqlText, params);
        return { rows: Array.isArray(rows) ? rows : [] };
      }
      const strings = Object.assign([sqlText], { raw: [sqlText] }) as TemplateStringsArray;
      const rows = await sqlFn(strings, ...params);
      return { rows: Array.isArray(rows) ? rows : [] };
    },
  };
  return cachedDb;
}

export async function getPooledPg(deps: DbDependencies = {}): Promise<DbQueryClient> {
  if (cachedPool) {
    return cachedPool;
  }
  const env = deps.env ?? process.env;
  const connStr = (env.DATABASE_URL_POOLED ?? env.DATABASE_URL ?? "").trim();
  if (!connStr) {
    throw new Error("DATABASE_URL_POOLED or DATABASE_URL is required for pooled pg connection");
  }
  const pgMod = deps.loadPg
    ? await deps.loadPg()
    : ((await import("pg")) as { Pool: new (opts: { connectionString: string }) => DbQueryClient });
  const pool = new pgMod.Pool({ connectionString: connStr });
  try {
    const vf = deps.loadVercelFunctions
      ? await deps.loadVercelFunctions()
      : ((await import("@vercel/functions")) as { attachDatabasePool?: (p: unknown) => void });
    if (typeof vf.attachDatabasePool === "function") {
      vf.attachDatabasePool(pool);
    }
  } catch {
    // @vercel/functions is optional outside Fluid compute runtimes
  }
  cachedPool = pool;
  return cachedPool;
}

export async function getSupabaseServerClient(deps: DbDependencies = {}): Promise<unknown> {
  if (cachedSupabase) {
    return cachedSupabase;
  }
  const env = deps.env ?? process.env;
  const url = (env.SUPABASE_URL ?? env.NEXT_PUBLIC_SUPABASE_URL ?? "").trim();
  const key = (env.SUPABASE_SERVICE_ROLE_KEY ?? env.NEXT_PUBLIC_SUPABASE_ANON_KEY ?? "").trim();
  if (!url || !key) {
    throw new Error("SUPABASE_URL and SUPABASE_SERVICE_ROLE_KEY (or anon key) are required");
  }
  const supaMod = deps.loadSupabase
    ? await deps.loadSupabase()
    : ((await import("@supabase/supabase-js")) as { createClient: (u: string, k: string) => unknown });
  cachedSupabase = supaMod.createClient(url, key);
  return cachedSupabase;
}
