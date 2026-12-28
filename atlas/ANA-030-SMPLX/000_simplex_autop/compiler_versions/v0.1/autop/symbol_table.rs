use std::collections::HashMap;

#[derive(
    Debug,
    Clone,
    Copy,
    PartialEq,
    Eq,
    PartialOrd,
    Ord,
    Hash,
    Default,
    serde::Serialize,
    serde::Deserialize,
)]
pub struct SymbolId(pub u32);

impl SymbolId {
    /// The reserved "unknown" symbol id.
    pub const UNKNOWN: SymbolId = SymbolId(0);

    pub fn is_known(self) -> bool {
        self.0 != 0
    }
}

impl std::fmt::Display for SymbolId {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "#{}", self.0)
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum SymbolNamespace {
    User,
    Witness,
}

#[derive(Debug, Default)]
pub struct SymbolTable {
    // Forward map: (namespace, name) -> SymbolId
    forward: HashMap<(SymbolNamespace, String), SymbolId>,
    // Reverse map: SymbolId -> (namespace, interned name)
    reverse: Vec<(SymbolNamespace, String)>,
}

impl SymbolTable {
    /// Create a new empty symbol table.
    pub fn new() -> Self {
        // Slot 0 is reserved for SymbolId::UNKNOWN
        SymbolTable {
            forward: HashMap::new(),
            reverse: vec![(SymbolNamespace::User, String::new())],
        }
    }

    /// Intern a name in the given namespace, returning its `SymbolId`.
    /// If the name was already interned in that namespace, returns the existing id.
    pub fn intern(&mut self, name: &str, ns: SymbolNamespace) -> SymbolId {
        let key = (ns, name.to_string());
        if let Some(&id) = self.forward.get(&key) {
            return id;
        }
        let id = SymbolId(self.reverse.len() as u32);
        self.reverse.push((ns, name.to_string()));
        self.forward.insert(key, id);
        id
    }

    /// Convenience: intern a user-defined symbol.
    pub fn intern_user(&mut self, name: &str) -> SymbolId {
        self.intern(name, SymbolNamespace::User)
    }

    /// Convenience: intern a compiler-generated witness symbol.
    pub fn intern_witness(&mut self, name: &str) -> SymbolId {
        self.intern(name, SymbolNamespace::Witness)
    }

    /// Look up the `SymbolId` for an already-interned name.
    /// Returns `SymbolId::UNKNOWN` if the name has not been interned.
    pub fn lookup(&self, name: &str, ns: SymbolNamespace) -> SymbolId {
        self.forward
            .get(&(ns, name.to_string()))
            .copied()
            .unwrap_or(SymbolId::UNKNOWN)
    }

    /// Look up a user symbol by name.
    pub fn lookup_user(&self, name: &str) -> SymbolId {
        self.lookup(name, SymbolNamespace::User)
    }

    /// Resolve a `SymbolId` back to its string representation.
    ///
    /// Returns `None` for `SymbolId::UNKNOWN` (the empty sentinel) or
    /// for out-of-range ids. Callers should use this to distinguish
    /// "valid resolved name" from "unresolved / unknown".
    pub fn resolve(&self, id: SymbolId) -> Option<&str> {
        if id == SymbolId::UNKNOWN {
            return None;
        }
        self.reverse.get(id.0 as usize).map(|(_, s)| s.as_str())
    }

    /// Resolve a `SymbolId` back to its namespace.
    pub fn namespace(&self, id: SymbolId) -> Option<SymbolNamespace> {
        self.reverse.get(id.0 as usize).map(|(ns, _)| *ns)
    }

    /// Total number of interned symbols (excluding sentinel slot 0).
    pub fn len(&self) -> usize {
        self.reverse.len() - 1
    }

    pub fn is_empty(&self) -> bool {
        self.len() == 0
    }

    /// Iterate over all interned (namespace, name, id) triples.
    pub fn iter(&self) -> impl Iterator<Item = (SymbolNamespace, &str, SymbolId)> {
        self.reverse
            .iter()
            .enumerate()
            .skip(1) // skip sentinel
            .map(|(i, (ns, name))| (*ns, name.as_str(), SymbolId(i as u32)))
    }

    /// Build a fresh symbol table by scanning all declaration names in an
    /// `AtpModule`.  This is the canonical entry point called by the compiler
    /// driver (`py_bridge.rs`) immediately after parsing.
    pub fn from_module(module: &super::parser::AtpModule) -> Self {
        let mut table = SymbolTable::new();
        use super::parser::Declaration;
        for decl in &module.declarations {
            match decl {
                Declaration::Manifold(m) => {
                    table.intern_user(&m.name);
                }
                Declaration::Morphism(m) => {
                    table.intern_user(&m.name);
                }
                Declaration::Sheaf(s) => {
                    table.intern_user(&s.name);
                }
                Declaration::Bundle(b) => {
                    table.intern_user(&b.name);
                }
                Declaration::Topos(t) => {
                    table.intern_user(&t.name);
                }
                Declaration::Presheaf(p) => {
                    table.intern_user(&p.name);
                }
                Declaration::Category(c) => {
                    table.intern_user(&c.name);
                }
                Declaration::Adjunction(a) => {
                    table.intern_user(&a.name);
                }
                Declaration::Tensor(t) => {
                    table.intern_user(&t.name);
                }
                Declaration::Orbit(o) => {
                    table.intern_user(&o.name);
                }
                Declaration::NaturalTransformation(nt) => {
                    table.intern_user(&nt.name);
                    table.intern_user(&nt.source_functor);
                    table.intern_user(&nt.target_functor);
                }
                Declaration::Functor(f) => {
                    table.intern_user(&f.name);
                    table.intern_user(&f.source_cat);
                    table.intern_user(&f.target_cat);
                }
                Declaration::Operad(o) => {
                    table.intern_user(&o.name);
                }
                Declaration::Network(n) => {
                    table.intern_user(&n.name);
                }
                Declaration::Deploy(_)
                | Declaration::Cohomology(_)
                | Declaration::Operator(_)
                | Declaration::Type(_)
                | Declaration::Structure(_)
                | Declaration::Diagram(_)
                | Declaration::Rule(_)
                | Declaration::Complex(_)
                | Declaration::Include(_)
                | Declaration::Cell(_) => {}
            }
        }
        table
    }
}

pub type SymbolIdMap<V> = HashMap<SymbolId, V>;

// ============================================================================
// Tests
// ============================================================================

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_intern_and_resolve() {
        let mut table = SymbolTable::new();
        let id_a = table.intern_user("Alpha");
        let id_b = table.intern_user("Beta");
        assert_ne!(id_a, id_b);
        // Same name in same namespace → same id
        assert_eq!(table.intern_user("Alpha"), id_a);
        // Same name in different namespace → different id
        let id_a_witness = table.intern_witness("Alpha");
        assert_ne!(id_a, id_a_witness);
        // Resolve
        assert_eq!(table.resolve(id_a), Some("Alpha"));
        assert_eq!(table.resolve(id_b), Some("Beta"));
        // UNKNOWN sentinel resolves to None, not Some("")
        assert_eq!(table.resolve(SymbolId::UNKNOWN), None);
    }

    #[test]
    fn test_lookup_unknown() {
        let table = SymbolTable::new();
        assert_eq!(table.lookup_user("NoSuchName"), SymbolId::UNKNOWN);
    }

    #[test]
    fn test_len() {
        let mut table = SymbolTable::new();
        assert_eq!(table.len(), 0);
        table.intern_user("A");
        table.intern_user("B");
        table.intern_user("A"); // duplicate → no change
        assert_eq!(table.len(), 2);
    }

    #[test]
    fn test_witness_namespace_separation() {
        let mut table = SymbolTable::new();
        let user = table.intern_user("__adj_unit_x");
        let witness = table.intern_witness("__adj_unit_x");
        assert_ne!(user, witness);
        assert_eq!(table.namespace(user), Some(SymbolNamespace::User));
        assert_eq!(table.namespace(witness), Some(SymbolNamespace::Witness));
    }

    #[test]
    fn test_symbol_id_is_copy() {
        let id = SymbolId(42);
        let id2 = id; // must be Copy
        assert_eq!(id, id2);
    }

    #[test]
    fn test_iter() {
        let mut table = SymbolTable::new();
        table.intern_user("Foo");
        table.intern_witness("Bar");
        let names: Vec<&str> = table.iter().map(|(_, name, _)| name).collect();
        assert_eq!(names, vec!["Foo", "Bar"]);
    }
}
