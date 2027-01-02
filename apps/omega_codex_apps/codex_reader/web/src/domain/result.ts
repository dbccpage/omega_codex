export type Result<T, E> =
  | { readonly ok: true; readonly value: T }
  | { readonly ok: false; readonly error: E };

export function ok<T, E = never>(value: T): Result<T, E> {
  return { ok: true, value };
}

export function err<E, T = never>(error: E): Result<T, E> {
  return { ok: false, error };
}

export interface AppError {
  readonly code:
    | "UNAUTHENTICATED"
    | "NOT_FOUND"
    | "CONFLICT"
    | "GATE_BLOCKED"
    | "RATE_LIMITED"
    | "ABORTED"
    | "NETWORK_ERROR"
    | "INVALID_INPUT"
    | "BACKEND_ERROR";
  readonly message: string;
  readonly details?: Readonly<Record<string, unknown>>;
}
