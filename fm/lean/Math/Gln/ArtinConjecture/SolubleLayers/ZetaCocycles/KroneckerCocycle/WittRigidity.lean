import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.WittRigidity.IsotypicProjectors
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.WittRigidity.ConjugateTypes
noncomputable section
open Matrix NumberField IsDedekindDomain Filter Topology Set
open scoped Real ComplexOrder
namespace ArtinSoluble.Z.K.CMTypeData
variable {k : Type} [Field k] [NumberField k] {p : ℕ} [Fact p.Prime] {X : CMTypeData k p} {n : Type} [Fintype n]
  {U : Set (n → Af k)} {F : (n → Af k) → ℂ_[p]} {R : Subring ℂ_[p]}

theorem IsTube.exists_teich (h : X.IsTube U) (hF : F ∈ X.sec ⊤ U) (h1 : ∀ x ∈ X.core U, ‖F x‖ ≤ 1) :
    ∃ T : ℕ → (n → Af k) → ℂ_[p], (∀ r, T r ∈ X.sec (Witt p) U ∧ X.IsLimit U (T r) ∧ T (r + 1) ^ p = T r) ∧
      ∃ ε < 1, ∀ x ∈ X.core U, ‖F x - T 0 x‖ ≤ ε :=
  let ⟨_, a, e, l⟩ := WittRigidity.of_core h hF.1; let ⟨T, t, ε, lt, c⟩ := WittRigidity.teich h a (l 1 h1)
  ⟨T, fun r => ⟨t.sec h r, t.lim r, funext (t.pow · r)⟩, ε, lt, fun x hx => e hx ▸ c x hx.1⟩

theorem IsTube.exists_witt (h : X.IsTube U) (hF : F ∈ X.sec ⊤ U) {r ε : ℝ} (hr : ∀ x ∈ X.core U, ‖F x‖ ≤ r) (hε : 0 < ε) :
    ∃ (m : ℕ) (c : Fin m → ℂ_[p]) (G : Fin m → (n → Af k) → ℂ_[p]), (∀ i, ‖c i‖ ≤ r ∧ G i ∈ X.sec (Witt p) U) ∧
      ∀ x ∈ X.core U, ‖F x - ∑ i, c i * G i x‖ ≤ ε :=
  let ⟨_, a, e, l⟩ := WittRigidity.of_core h hF.1; let ⟨m, c, T, t, d⟩ := WittRigidity.span h a (l r hr) hε
  ⟨m, c, (T · 0), fun i => ⟨(t i).1, (t i).2.sec h 0⟩, fun x hx => e hx ▸ d x hx.1⟩

theorem IsTube.exists_conj (h : X.IsTube U) (hF : F ∈ X.sec ⊤ U) (s : ℂ_[p] ≃+* ℂ_[p]) (hs : ∀ x, ‖s x‖ = ‖x‖)
    {a b : ℕ} (hd : ∀ x, ‖x‖ ≤ 1 → ‖s x ^ p ^ b - x ^ p ^ a‖ < 1) :
    ∃ F', X.IsLimit U F' ∧ ∀ x ∈ U ∩ zeroAt X.conn, F' x = s (F x) :=
  let ⟨_, l, e, _⟩ := WittRigidity.of_core h hF.1; let ⟨_, c⟩ := WittRigidity.conj X hs hd
  (c h l).imp fun _ q => ⟨q.1, fun x hx => e (WittRigidity.etale_core hx) ▸ (q.2 x hx).1⟩

theorem IsTube.exists_sum_eq_one (h : X.IsTube U) (hR : R = Witt p ∨ R = ⊤) {d : ℕ} {a : Fin d → (n → Af k) → ℂ_[p]}
    (ha : ∀ i, a i ∈ X.sec R U) (h1 : ∀ x ∈ X.core U, (∀ i, ‖a i x‖ ≤ 1) ∧ ∃ i, ‖a i x‖ = 1) :
    ∃ t : Fin d → (n → Af k) → ℂ_[p], (∀ i, t i ∈ X.sec R U) ∧
      ∀ x ∈ X.core U, (∀ i, ‖t i x‖ ≤ 1) ∧ ∑ i, t i x * a i x = 1 := WittRigidity.sum_eq_one h hR ha h1

theorem IsTube.norm_eigen_le (h : X.IsTube U) {S : Smoothing k n} (hS : S.Good X) (hU : S.Stable U) {I : Type} [Fintype I]
    {y : I → n → Af k} (hy : ∀ i j, (∀ t ∈ S.trans, psi k (y i ⬝ᵥ t) = psi k (y j ⬝ᵥ t)) → i = j)
    {F : I → (n → Af k) → ℂ_[p]} (hF : ∀ j, X.IsLimit U (F j))
    (e : ∀ j, ∀ x ∈ U, ∀ t ∈ S.trans, F j (x + t) = X.ι (psi k (y j ⬝ᵥ t)) * F j x) {r : ℝ}
    (hr : ∀ x ∈ U, ‖∑ j, F j x‖ ≤ r) (j : I) : ∀ x ∈ U, ‖F j x‖ ≤ r := WittRigidity.eigen_le h hS hU hy hF e hr j

theorem exists_projector {S : Smoothing k n} (hS : S.Good X) :
    ∃ e : ((n → Af k) → ℂ_[p]) →ₗ[ℂ_[p]] (n → Af k) → ℂ_[p], ∀ U, X.IsTube U → S.Stable U →
      ∀ R, R = Witt p ∨ R = ⊤ → ∀ F ∈ X.sec R U, e F ∈ X.sec R U ∧ X.HasSpec S U (e F) ∧
        (X.HasSpec S U F → EqOn (e F) F (X.core U)) ∧ ∀ r, (∀ x ∈ X.core U, ‖F x‖ ≤ r) → ∀ x ∈ X.core U, ‖e F x‖ ≤ r := WittRigidity.projector hS

theorem exists_same (X X' : CMTypeData k p) (hj : X'.j = X.j) (s : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p)
    (h : ∀ σ σ' : k →+* ℂ, (∀ x, X.j (σ' x) = s (X.j (σ x))) → (σ' ∈ X'.Φ ↔ σ ∈ X.Φ)) :
    ∃ b : (Af k)ˣ, ∀ b' : (Af k)ˣ, (∀ w ∉ X.mixed, b'.val w = b.val w) → X.Same { X' with b := b' } := WittRigidity.same X X' hj s h

end ArtinSoluble.Z.K.CMTypeData
