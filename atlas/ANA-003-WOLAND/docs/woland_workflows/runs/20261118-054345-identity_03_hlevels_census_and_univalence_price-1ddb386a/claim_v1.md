FAMILY: identity
# Stage 3 Problem 3 (DER-14302 / OWE-350): Witnessed h-levels, finite presentation automorphism censuses, untruncated WPath univalence, and the host-equality price

Freeze this text as `claim_v1` for Stage 3 Problem 3 (`DER-14302`, retiring `univalent_identity_host_terms` on `OWE-350` as `NEEDED DER-14302`). No file in `dag/` or `lean4/` is modified by a `swarm3` run.

## Setting and comparison classes

In `DER-701`, `PresClass` identifies isomorphic bundled presentations in a quotient (`PresClass.mk A = PresClass.mk B <-> Iso A B`), keeping existence of an isomorphism while forgetting which isomorphism witnessed it, whereas `PresIso.ofEq` on fixed-carrier `DiffObs X R` is injective and misses `negIso` on `xorObs`. `OWE-350` (`univalent_identity_host_terms`) asks for the untruncated equivalence between identifications of presentations and `PresIso` records (keeping both automorphisms of `xorObs`), and prices what host terms are needed when host `Eq` vs witnessed `WPath` is used as the identification family.

Fix bundled presentations `Pres` (`X : Type`, `R : Type`, `obs : DiffObs X R`), witnessed 1-paths `WPath A B := PresIso A.obs B.obs`, and witnessed 2-paths `WPath2 K L` (`car_htpy`, `res_htpy`):
1. **Witnessed h-levels on `Pres`:**
   - `IsPropPath (A B : Pres) : Prop := forall K L : WPath A B, Nonempty (WPath2 K L)`
   - `IsSetPres (A : Pres) : Prop := IsPropPath A A`
2. **Bundled host-equality map:**
   - `bundledOfEq {A B : Pres} (h : A = B) : WPath A B := h ▸ PresIso.refl A.obs`
   - `HostEqUnivalentAt (A B : Pres) : Prop := forall K : WPath A B, exists h : A = B, bundledOfEq h = K`
   - `HostEqUnivalenceOnClass (C : Pres -> Prop) : Prop := forall A B, C A -> C B -> HostEqUnivalentAt A B`

## Claim I3

Establish each part in Lean 4.33.0 core (`#print axioms` within `{propext, Quot.sound}`):
1. **Set-level characterization and witnesses:** Show `isSetPres_iff_aut_trivial : IsSetPres A <-> (forall K : PresIso A.obs A.obs, K = PresIso.refl A.obs)` (and show `IsSetPres` is invariant along `WPath A B`). Exhibit a positive rigid `IsSetPres` witness (such as the 1-point 1-readout presentation or an asymmetric 2-point presentation) and two negative 1-groupoid witnesses (`not (IsSetPres ⟨Bool, Bool, xorObs⟩)` and `not (IsSetPres ⟨Unit, Bool x Bool, offImageObs⟩)`).
2. **Witnessed-identity untruncated univalence (zero extra host terms):** Construct the explicit two-sided bijection `Bij (WPath A B) (PresIso A.obs B.obs)` preserving identity (`refl`), composition (`trans`), and inverses (`symm`), and show that on `xorPres := ⟨Bool, Bool, xorObs⟩`, `WPath xorPres xorPres` retains two distinct self-paths (`idPath` and `negIso`, classified exhaustively on `Bool` so every `K : WPath xorPres xorPres` equals `PresIso.refl xorObs` or `negIso`) without quotient truncation and with zero host terms beyond `S0_lean_core_host`.
3. **Host-`Eq` obstruction and exact price (`OWE-350`):** Show `bundledOfEq` sends `rfl` to `PresIso.refl A.obs`, is injective (`bundledOfEq h1 = bundledOfEq h2 -> h1 = h2` by proof irrelevance of `Eq`), and satisfies `HostEqUnivalentAt A A <-> IsSetPres A`. Refute `HostEqUnivalentAt xorPres xorPres`, and show that for any class `C : Pres -> Prop`, `(forall A, C A -> HostEqUnivalentAt A A) <-> (forall A, C A -> IsSetPres A)` (hence `HostEqUnivalenceOnClass C` forces every `A` in `C` to be rigid `IsSetPres A`). This prices `univalent_identity_host_terms` (`OWE-350`) as `NEEDED` specifically when host `Eq` (rather than witnessed `WPath`) is required to carry untruncated `PresIso` paths on non-set presentations.

## Finite census (`checked_*` Rust test)

In the standalone integer-only Rust test file (`checked_*` and `try_from` only, zero floats):
1. **Lawful `DiffObs` h-level and `|Aut(P)|` histogram census:** Using equivalence-partition-guided enumeration with 100% `checked_*` arithmetic, compute exact `(total_presentations, set_count, non_set_count, iso_classes, max_aut)` and `|Aut(P)|` histograms across:
   - all `(n, m)` with `1 <= n <= 3, 1 <= m <= 3` (verifying parity with `(1,1)->(1,1,1,1)`, `(1,2)->(4,4,2,1)`, `(1,3)->(12,6,3,2)`, `(2,1)->(1,0,1,2)`, `(2,2)->(20,8,8,2)`, `(2,3)->(156,72,21,4)`, `(3,1)->(1,0,1,6)`, `(3,2)->(522,420,55,6)`, plus `(3,3)`),
   - `(4, 1)` and `(4, 2)`, and
   - proper-zero `(4, 3)` (`1 <= zero_popcount < 3`, where `Zero` is neither empty nor all of `0..3`).
2. **Unary `OmegaCodex.Presentation` (`DER-600`) census:** Exhaustively enumerate all unary presentations (`carrier 0..n`, `act : Fin n -> Fin n`, `observe : Fin n -> Fin m`) across `1 <= n <= 4, 1 <= m <= 3` (`26,122` total presentations), computing `(total_presentations, set_count, non_set_count, iso_classes, max_aut)` and `|Aut|` histograms under both `(car, res)` permutation automorphisms and readout-fixing carrier automorphisms.

## Deliverable

One exact finite/core statement and its terms; standalone integer-only `checked_*` Rust test file; standalone core-only Lean 4.33.0 file naming all selected declarations in `lean_theorems`; explicit `OWE-350` retirement analysis (`WPath` zero-extra-term univalence vs `NEEDED` non-UIP host term for host `Eq`); a `statement500` summary; and one required JSON record block.
