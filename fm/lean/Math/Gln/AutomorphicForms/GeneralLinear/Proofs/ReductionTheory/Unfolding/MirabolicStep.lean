import Gln.AutomorphicForms.GeneralLinear.ReductionTheory.Part01

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.UnfoldingCount
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory

section pure
variable {k : Type} [Field k] {n p : ℕ}

theorem mirabolic_of_mirabolic_pred {g : GL (Fin n) k} (hg : IsUnipotentFromRow (p - 1) g) : IsUnipotentFromRow p g := fun a b ha hb => hg a b (by omega) hb

theorem mirabolic_blockEmbedding_rep (hm : St_mat) (h : p ≤ n) (ξ : Fin p → k) : IsUnipotentFromRow p (up h (rep ξ) : GL (Fin n) k) :=
  (((hm k n).up p h (rep ξ)).2.1 p le_rfl).2 ((hm k p).z0 (rep ξ)).2.2.2.2.1

def cos (hm : St_mat) (h : p ≤ n) (x : {δ : GL (Fin n) k // IsUnipotentFromRow (p - 1) δ} × NonzeroVector k p) : {γ : GL (Fin n) k // IsUnipotentFromRow p γ} :=
  ⟨x.1.1 * up h (rep x.2.1), ((hm k n).qs p).2.1 _ _ (mirabolic_of_mirabolic_pred x.1.2) (mirabolic_blockEmbedding_rep hm h _)⟩

theorem cos_bij (hm : St_mat) (hr : St_rep) (h : p ≤ n) (hp : 0 < p) : Function.Bijective (cos (k := k) hm h) := by
  constructor
  · rintro ⟨δ, ξ⟩ ⟨δ', ξ'⟩ e
    have e' : δ.1 * up h (rep ξ.1) = δ'.1 * up h (rep ξ'.1) := congrArg Subtype.val e
    obtain ⟨_, _, hu⟩ := (hr k n p h hp).2 _ (cos hm h (δ, ξ)).2
    have h1 : ξ = ξ' := by
      have a1 := hu ξ (by show IsUnipotentFromRow (p - 1) (δ.1 * up h (rep ξ.1) * (up h (rep ξ.1))⁻¹); simpa using δ.2)
      have a2 := hu ξ' (by show IsUnipotentFromRow (p - 1) (δ.1 * up h (rep ξ.1) * (up h (rep ξ'.1))⁻¹); rw [e']; simpa using δ'.2)
      rw [a1, a2]
    subst h1
    have : δ.1 = δ'.1 := mul_right_cancel e'
    rw [Subtype.ext this]
  · rintro ⟨γ, hγ⟩
    obtain ⟨ξ, hξ, _⟩ := (hr k n p h hp).2 γ hγ
    exact ⟨(⟨_, hξ⟩, ξ), Subtype.ext (by simp [cos])⟩

def mirabolicCosetEquiv (hm : St_mat) (hr : St_rep) (h : p ≤ n) (hp : 0 < p) :
    {δ : GL (Fin n) k // IsUnipotentFromRow (p - 1) δ} × NonzeroVector k p ≃ {γ : GL (Fin n) k // IsUnipotentFromRow p γ} :=
  Equiv.ofBijective _ (cos_bij hm hr h hp)

end pure

section meas
variable {k : Type} [Field k] [NumberField k] [AdeleTopologyProperties k] {n p : ℕ}

theorem nz_count (hm : St_mat) (hr : St_rep) (hq : ReductionTheoryDef4) (h : p ≤ n) (hp : 0 < p) : Countable (NonzeroVector k p) := by
  have := (hq k n p).1
  have one : IsUnipotentFromRow (p - 1) (1 : GL (Fin n) k) := ((hm k n).qs (p - 1)).1
  refine Function.Injective.countable (f := fun ξ => mirabolicCosetEquiv hm hr h hp (⟨1, one⟩, ξ)) ?_
  intro a b e
  have := (mirabolicCosetEquiv hm hr h hp).injective e
  exact (Prod.ext_iff.1 this).2

theorem part1 (hm : St_mat) (hr : St_rep) (hq : ReductionTheoryDef4) (h : p ≤ n) (hp : 0 < p) (f : G k n → ℝ≥0∞)
    (hf : Measurable f) (hi : IsInvariantRationalUnipotentFromRow (p - 1) f) :
    ∫⁻ g, f g ∂qm k n (p - 1) = ∫⁻ g, ∑' ξ : NonzeroVector k p, f (rat (up h (rep ξ.1)) * g) ∂qm k n p := by
  obtain ⟨_, _, _, D, hD, hqD, huD⟩ := hq k n (p - 1)
  rw [hqD, ← lintegral_indicator hD, (hq k n p).2.2.1 _ (hf.indicator hD)]
  congr 1; funext g
  rw [← (mirabolicCosetEquiv hm hr h hp).tsum_eq, ENNReal.tsum_prod', ENNReal.tsum_comm]
  congr 1; funext ξ
  have hx : ∀ δ : {δ : GL (Fin n) k // IsUnipotentFromRow (p - 1) δ},
      rat ((mirabolicCosetEquiv hm hr h hp) (δ, ξ)).1 * g = rat δ.1 * (rat (up h (rep ξ.1)) * g) := by
    intro δ; simp [mirabolicCosetEquiv, cos, map_mul, mul_assoc]
  simp only [hx]
  obtain ⟨δ0, h0, hu⟩ := huD (rat (up h (rep ξ.1)) * g)
  rw [tsum_eq_single δ0, Set.indicator_of_mem h0, hi _ _ δ0.2]
  intro δ hδ
  exact Set.indicator_of_notMem (fun m => hδ (hu δ m)) _

end meas

end GeneralLinearForms.Proofs₂.UnfoldingCount
