import Gln.ArtinConjecture.AllFields.Complexes.Statement
import Gln.ArtinConjecture.AllFields.RigidSpaces.Defs
noncomputable section
namespace ArtinAllFields
open ArtinSoluble Iwasawa Polynomial Fld.Lev IsLocalRing
variable {p : ℕ} [Fact p.Prime]

structure Ends (E : ImagQuad p) (O : Type) [CommRing O] : Type 1 where
  T : (ℕ → Bool) → ∀ {F : Fld E} {S : F.Lev} {N : ℕ} {R : Type} [CommRing R] [IsLocalRing R], Pt O (S.Tor N) R → Ideal R
  e₀ : ℕ → Bool
  hecke : ∀ {F : Fld E} {S : F.Lev} {N : ℕ} {R : Type} [CommRing R] [IsLocalRing R], Pt O (S.Tor N) R → F.Prime → R[X]

variable {E : ImagQuad p} {F : Fld E} {O : Type} [CommRing O] [PComplete p O] {N : ℕ}

structure Fld.Lev.Nil (S : F.Lev) {R : Type} [CommRing R] [IsLocalRing R] (x : Pt O (S.Tor N) R) : Prop where
  seed : S.IsSeedPt x.centre
  nil : ∃ k : ℕ, S.eis O N ^ k ≤ RingHom.ker x

structure Fld.Lev.IsStalkPt (S : F.Lev) {R : Type} [CommRing R] [IsLocalRing R] (x : Pt O (S.Tor N) R) : Prop where
  seed : S.IsSeedPt x.centre
  stalk : IsStalk p x (residue R)
  closed : IsAlgClosed (ResidueField R)

namespace Ends
variable (D : Ends E O) (e : ℕ → Bool)

structure IsPointOfLocus {S : F.Lev} {R : Type} [CommRing R] [IsLocalRing R] (x : Pt O (S.Tor N) R) : Prop where
  nil : S.Nil x
  eq_bot : D.T e x = ⊥

def hat {S : F.Lev} {R : Type} [CommRing R] (x : Pt O (S.Tor N) R) : Ideal R :=
  sInf {J | IsArtinianRing (R ⧸ J) ∧ ∃ _ : IsLocalRing (R ⧸ J), D.IsPointOfLocus e (x.map (Ideal.Quotient.mk J))}

def hat₀ {S : F.Lev} {R : Type} [CommRing R] (x : Pt O (S.Tor N) R) : Ideal R := D.hat e x ⊔ (tors O _).map x

def _root_.ArtinAllFields.Fld.Lev.endLValue (S : F.Lev) (b : Bool) {R : Type} [CommRing R] (μ : Iwasawa R S.LevelClassGroup) : R :=
  aug R _ μ + if b then F.q * S.int μ F.dε else 0

structure Step {S : F.Lev} {R : Type} [CommRing R] (x : Pt O (S.Tor (N + 1)) R) (μ : Iwasawa R S.LevelClassGroup) : Prop where
  reduce : ∃ c : (Iwasawa R S.LevelClassGroup)ˣ, μ - c * ∏ i : Fin N, (x.pull (S.glob i.castSucc / S.glob (Fin.last N))).zp.taylor S.zeta ∈
    ((S.eis O _).map x).map (algebraMap R _)
  cut : D.hat e x ⊔ (S.GlobalCharacterIdeal O (Fin.last N)).map x =
    D.hat e (x.pull (S.trunc N)) ⊔ (S.GlobalCharacterIdeal O (Fin.last N)).map x ⊔ Ideal.span {S.endLValue (e N) μ}
  ann : (D.hat₀ e x).colon ((S.GlobalCharacterIdeal O (Fin.last N)).map x : Ideal R) ⊔ (S.GlobalCharacterIdeal O (Fin.last N)).map x =
    D.hat₀ e x ⊔ (S.GlobalCharacterIdeal O (Fin.last N)).map x ⊔ Ideal.span {S.int μ F.dε}
  cm : IsCM (R ⧸ D.hat₀ e x)
  flat : ∀ r : R, p * r ∈ D.hat₀ e x → r ∈ D.hat₀ e x

structure IsKatz {S : F.Lev} {𝔰 : Ideal (S.𝔸 O N)} (θ : S.BoundedMeasures 𝔰) : Prop where
  seed : S.IsSeedPt 𝔰
  reduce : ∀ T (h : S.DeepLE T), ∃ c : (Iwasawa O (S.Tor N × T.LevelClassGroup))ˣ,
    ∀ {R : Type} [CommRing R] [IsLocalRing R] [IsArtinianRing R] (y : Pt O (S.Tor N × T.LevelClassGroup) R), D.IsPointOfLocus D.e₀ y.fst → y.fst.centre ≤ 𝔰 →
      (∀ i, S.GlobalCharacterIdeal O i ≤ RingHom.ker y.fst) → θ.val T y = y c * ∏ i, (y.pull (mulTw h.le i)).zp T.zeta
  euler : ∀ T, S.DeepLE T → ∀ w ∉ T, w.IsDeep F.G → ∀ φ : F.G, w.IsFrob F.G φ →
    ∀ {R : Type} [CommRing R] [IsLocalRing R] [IsArtinianRing R] (y : Pt O (S.Tor N × T.LevelClassGroup) R), D.IsPointOfLocus D.e₀ y.fst → y.fst.centre ≤ 𝔰 →
      θ.val (T.add w) (y.pull (.prodMap (.id _) (lower (T := T.add w) fun _ => Or.inl))) =
        (D.hecke y.fst (F.prime w)).eval (y.snd.chr (T.toCl φ) : R) * θ.val T y
  cut : ∀ T, S.DeepLE T → T.Large → ∀ {R : Type} [CommRing R] [IsLocalRing R] [IsArtinianRing R] (x : Pt O (T.Tor (N + 1)) R), T.Nil x →
    T.GlobalCharacterIdeal O (Fin.last N) ≤ RingHom.ker x →
    ∀ ρ, ρ = x.pull (T.trunc N) → ∀ ρ₀, ρ₀ = ρ.pull (S.toTor T N le_rfl) → D.IsPointOfLocus D.e₀ ρ → T.Unr S ρ → D.IsPointOfLocus D.e₀ ρ₀ → ρ₀.centre ≤ 𝔰 →
    S = T ∨ T.IsRegularPt ρ.centre ∧ S.IsRegularPt ρ₀.centre ∧ (∀ w ∈ T, w ∉ S → ∀ φ, w.IsFrob F.G φ →
      D.hecke ρ₀ (F.prime w) = ∏ i, (1 - Polynomial.C (ρ.chr (T.emb i (T.loc w φ))).1 * Polynomial.X)) →
    D.T D.e₀ x = Ideal.span {T.endLValue (D.e₀ N) (θ.L x)}
  ann : ∀ {R : Type} [CommRing R] [IsLocalRing R] [IsArtinianRing R] (x : Pt O (S.Tor (N + 1)) R), D.IsPointOfLocus D.e₀ x →
    (x.pull (S.trunc N)).centre ≤ 𝔰 → tors O _ ≤ RingHom.ker x →
    ∀ a ∈ S.U, x (S.u O N a) * S.int (θ.L x) F.dε ∈ (S.GlobalCharacterIdeal O (Fin.last N)).map x ^ 2
  law : ∀ {R : Type} [CommRing R] [IsLocalRing R] [IsArtinianRing R] (x : Pt O (S.Tor (N + 1)) R), D.IsPointOfLocus D.e₀ x →
    (x.pull (S.trunc N)).centre ≤ 𝔰 →
    ∀ a ∈ S.U, ∀ b ∈ S.U, x (S.u O N a) * S.der (θ.L x) (S.kummerClass b) - x (S.u O N b) * S.der (θ.L x) (S.kummerClass a) ∈
      (Ideal.span {(p : R)} ⊔ (S.GlobalCharacterIdeal O (Fin.last N)).map x) * (S.GlobalCharacterIdeal O (Fin.last N)).map x

structure AtLevel (S : F.Lev) (N : ℕ) : Prop where
  T_map : ∀ e {R R' : Type} [CommRing R] [IsLocalRing R] [IsNoetherianRing R] [CommRing R'] [IsLocalRing R'] [IsArtinianRing R']
    (x : Pt O (S.Tor N) R) (g : R →+* R'), S.Nil x → S.Nil (x.map g) → D.T e (x.map g) = (D.T e x).map g
  hecke_map : ∀ {R R' : Type} [CommRing R] [IsLocalRing R] [IsNoetherianRing R] [CommRing R'] [IsLocalRing R'] [IsArtinianRing R']
    (x : Pt O (S.Tor N) R) (g : R →+* R'),
    S.Nil x → D.IsPointOfLocus D.e₀ (x.map g) → ∀ w ∉ S, D.hecke (x.map g) (F.prime w) = (D.hecke x (F.prime w)).map g
  T_congr : ∀ e e' : ℕ → Bool, (∀ j < N, e j = e' j) → ∀ {R : Type} [CommRing R] [IsLocalRing R] [IsArtinianRing R] (x : Pt O (S.Tor N) R),
    S.Nil x → D.T e x = D.T e' x
  step : ∀ (e : ℕ → Bool) {R : Type} [CommRing R] [IsLocalRing R] (x : Pt O (S.Tor (N + 1)) R), S.IsStalkPt x →
    ∃ μ, ∀ b, D.Step (Function.update e N b) x μ
  agree : ∀ e e' {R : Type} [CommRing R] [IsLocalRing R] (x : Pt O (S.Tor N) R), S.IsStalkPt x →
    ∃ k : ℕ, (S.bdry O N).map x ^ k * D.hat e x ≤ D.hat e' x
  T_flat : ∀ {R : Type} [CommRing R] [IsLocalRing R] (x : Pt O (S.Tor N) R), S.IsStalkPt x →
    ∃ f : MonoidAlgebra ℤ (CommGroup.torsion (S.Tor N) ⧸ (S.U.map (Pi.constMonoidHom (Fin N) S.H)).subgroupOf _) →+* R ⧸ D.hat D.e₀ x,
      f.Flat ∧ ∀ t : CommGroup.torsion (S.Tor N), f (.single (QuotientGroup.mk t) 1) = Ideal.Quotient.mk _ (x.chr t : R)
  central : ∀ {R : Type} [CommRing R] [IsLocalRing R] [IsArtinianRing R] (x : Pt O (S.Tor N) R), D.IsPointOfLocus D.e₀ x →
    ∀ a ∈ S.U, x.chr (fun _ => a) = 1
  hecke_deg : ∀ {R : Type} [CommRing R] [IsLocalRing R] [IsArtinianRing R] (x : Pt O (S.Tor N) R), D.IsPointOfLocus D.e₀ x →
    ∀ w ∉ S, (D.hecke x (F.prime w)).coeff 0 = 1 ∧ (D.hecke x (F.prime w)).natDegree ≤ N
  hecke_bdd : ∀ {R : Type} [CommRing R] [IsLocalRing R] [IsNoetherianRing R] (x : Pt O (S.Tor N) R), D.IsPointOfLocus D.e₀ x →
    ∃ c ∉ x.centre, ∀ w ∉ S, ∀ i, x c * (D.hecke x (F.prime w)).coeff i ∈ x.range
  hecke_eis : ∀ {R : Type} [CommRing R] [IsLocalRing R] [IsArtinianRing R] (x : Pt O (S.Tor (N + 1)) R), D.IsPointOfLocus D.e₀ x →
    S.GlobalCharacterIdeal O (Fin.last N) ≤ RingHom.ker x → ∀ w ∉ S, ∀ φ : F.G, w.IsFrob F.G φ → D.hecke x (F.prime w) =
      D.hecke (x.pull (S.trunc N)) (F.prime w) * (1 - Polynomial.C (x.chr (S.glob (Fin.last N) (S.toCl φ)) : R) * Polynomial.X)
  exists_katz : ∀ 𝔰 : Ideal (S.𝔸 O N), S.IsSeedPt 𝔰 → ∃ θ : S.BoundedMeasures 𝔰, D.IsKatz θ
  katz_eis : ∀ 𝔰 : Ideal (S.𝔸 O (N + 1)), S.IsSeedPt 𝔰 → ∀ k : ℕ,
    ∃ (θ : S.BoundedMeasures 𝔰) (θ' : S.BoundedMeasures (𝔰.comap (push O (S.trunc N)))), D.IsKatz θ ∧ D.IsKatz θ' ∧
      ∀ {R : Type} [CommRing R] [IsLocalRing R] [IsArtinianRing R] (y : Pt O (S.Tor (N + 1) × S.LevelClassGroup) R), D.IsPointOfLocus D.e₀ y.fst → y.fst.centre ≤ 𝔰 →
        S.GlobalCharacterIdeal O (Fin.last N) ⊔ S.eis O _ ^ k ≤ RingHom.ker y.fst → Associated (θ.val S y)
          (θ'.val S (y.pull ((S.trunc N).prodMap (.id _))) * (y.pull (mulTw le_rfl (Fin.last N))).zp S.zeta)
  conj : ∀ g ∈ E.E, ∀ h : ∀ a, g * a * g⁻¹ ∈ F.G ↔ a ∈ F.G, (∀ w : Place p, g • w ∈ S ↔ w ∈ S) →
    ∀ {R : Type} [CommRing R] [IsLocalRing R] [IsArtinianRing R] (x x' : Pt O (S.Tor N) R),
      x' = x.pull (torMap N (S.levelConjugationHom S g fun a => (h a).2)) → D.IsPointOfLocus D.e₀ x → S.Nil x' →
        D.IsPointOfLocus D.e₀ x' ∧ ∀ w ∉ S, D.hecke x' (F.prime w) = D.hecke x (F.prime (g • w))
  katz_conj : ∀ g ∈ E.E, ∀ (h : ∀ a, g * a * g⁻¹ ∈ F.G ↔ a ∈ F.G) (hS : ∀ w : Place p, g • w ∈ S ↔ w ∈ S),
    ∀ c, c = torMap N (S.levelConjugationHom S g fun a => (h a).2) → ∀ 𝔰 : Ideal (S.𝔸 O N), S.IsSeedPt 𝔰 → S.IsSeedPt (𝔰.comap (push O c)) →
    ∃ (θ : S.BoundedMeasures 𝔰) (θ' : S.BoundedMeasures (𝔰.comap (push O c))), D.IsKatz θ ∧ D.IsKatz θ' ∧
      ∀ {R : Type} [CommRing R] [IsLocalRing R] [IsArtinianRing R] (y : Pt O (S.Tor N × S.LevelClassGroup) R), D.IsPointOfLocus D.e₀ y.fst → y.fst.centre ≤ 𝔰 →
        Associated (θ'.val S (y.pull (c.prodMap (Cl.conj g (fun a => (h a).2) fun w => (hS w).1)))) (θ.val S y)

structure PartI : Prop where
  atLevel : ∀ {F : Fld E} {S : F.Lev}, S.Large → ∀ n, D.AtLevel S (n + 1)
  one : ∀ {F : Fld E} {S : F.Lev}, S.Large → ∀ {R : Type} [CommRing R] [IsLocalRing R] [IsArtinianRing R] (x : Pt O (S.Tor 1) R), S.Nil x →
    (∀ e, D.T e x = (S.GlobalCharacterIdeal O 0).map x) ∧ (D.IsPointOfLocus D.e₀ x → ∀ w ∉ S, ∀ φ : F.G, w.IsFrob F.G φ →
      D.hecke x (F.prime w) = 1 - Polynomial.C (x.chr (S.glob 0 (S.toCl φ)) : R) * Polynomial.X)
  level : ∀ {F : Fld E} {S T : F.Lev}, S.Large → T.Large → S ≤ T →
    ∀ {n : ℕ} {R : Type} [CommRing R] [IsLocalRing R] [IsArtinianRing R] (x : Pt O (T.Tor (n + 2)) R), T.Nil x → T.Unr S x →
    ∀ x₀, x₀ = x.pull (S.toTor T _ le_rfl) → D.IsPointOfLocus D.e₀ x₀ → T.IsRegularPt x.centre → S.IsRegularPt x₀.centre →
    (∀ w ∈ T, w ∉ S → ∀ φ, w.IsFrob F.G φ →
      D.hecke x₀ (F.prime w) = ∏ i, (1 - Polynomial.C (x.chr (T.emb i (T.loc w φ)) : R) * Polynomial.X)) →
    D.IsPointOfLocus D.e₀ x ∧ ∀ w ∉ T, D.hecke x (F.prime w) = D.hecke x₀ (F.prime w)

structure Gives (Th : Theory E O) : Prop where
  T_eq : ∀ {F : Fld E} {S : F.Lev}, S.Large → ∀ {n : ℕ} {R : Type} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    (x : Pt O (S.Tor (n + 1)) R), S.Nil x → Th.T x = D.T D.e₀ x
  hecke_eq : ∀ {F : Fld E} {S : F.Lev}, S.Large → ∀ {n : ℕ} {R : Type} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    (x : Pt O (S.Tor (n + 1)) R), D.IsPointOfLocus D.e₀ x → ∀ w ∉ S, Th.hecke x (F.prime w) = D.hecke x (F.prime w)

end Ends
end ArtinAllFields
