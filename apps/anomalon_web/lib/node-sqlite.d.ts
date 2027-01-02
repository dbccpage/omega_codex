declare module "node:sqlite" {
  export class DatabaseSync {
    constructor(path: string, options?: { readOnly?: boolean });
    exec(sql: string): void;
    prepare(sql: string): { run(...args: (string | number)[]): { changes: number | bigint }; all(...args: (string | number)[]): unknown[]; get(...args: (string | number)[]): unknown };
    close(): void;
  }
}
