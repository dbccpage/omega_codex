import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaStatements.QuotientHomomorphisms
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.Homomorphisms.Basic

noncomputable section

open Classical

namespace PadicSections.G.PointFieldHomFixed

open PadicSections.G.ThetaVarieties PadicSections.G.ZarhinThetaJacobians

variable {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
  [IsScalarTower K k Ω]

section fl
variable {p h : ℕ} {T : ThetaVarietyData K Ω} (hT : T.IsThetaVariety p k h)
include hT

theorem fieldOfDefinition_zero₂ : T.fl 0 = ⊥ := hT.o5c 0 T.Λ.zero_mem

theorem fieldOfDefinition_neg_le₂ (X : T.M) : T.fl (-X) ≤ T.fl X := by
  have := hT.o5d 0 X
  rw [zero_sub, fieldOfDefinition_zero₂ hT, bot_sup_eq] at this
  exact this

theorem fieldOfDefinition_add_le₂ (X Y : T.M) : T.fl (X + Y) ≤ T.fl X ⊔ T.fl Y := by
  have := hT.o5d X (-Y)
  rw [sub_neg_eq_add] at this
  exact this.trans (sup_le_sup_left (fieldOfDefinition_neg_le₂ hT Y) _)

theorem fieldOfDefinition_nsmul_le₃ (n : ℕ) (X : T.M) : T.fl (n • X) ≤ T.fl X := by
  induction n with
  | zero => rw [zero_smul, fieldOfDefinition_zero₂ hT]; exact bot_le
  | succ n ih => rw [succ_nsmul]; exact (fieldOfDefinition_add_le₂ hT _ _).trans (sup_le ih le_rfl)

theorem fieldOfDefinition_le_of_sub_mem_lattice {X Y : T.M} (hXY : X - Y ∈ T.Λ) : T.fl X ≤ T.fl Y := by
  have e : X = Y + (X - Y) := by abel
  rw [e]
  refine (fieldOfDefinition_add_le₂ hT _ _).trans (sup_le le_rfl ?_)
  rw [hT.o5c _ hXY]; exact bot_le

end fl

theorem cl_eq_iff {T : ThetaVarietyData K Ω} (X Y : T.M) : cl T X = cl T Y ↔ X - Y ∈ T.Λ := by
  rw [cl, cl, QuotientAddGroup.eq]
  constructor
  · intro h; have := T.Λ.neg_mem h; simpa [neg_add_eq_sub, neg_sub] using this
  · intro h; have := T.Λ.neg_mem h; simpa [neg_add_eq_sub, neg_sub] using this

theorem mem_k0 (c : k) : algebraMap k Ω c ∈ k0 K k Ω := ⟨c, rfl⟩

theorem k0_le (E : IntermediateField k Ω) : ∀ c ∈ k0 K k Ω, c ∈ E := by
  rintro _ ⟨x, rfl⟩
  exact E.algebraMap_mem x

theorem zero_mem_Hom {p h' : ℕ} {T T' : ThetaVarietyData K Ω} (hT' : T'.IsThetaVariety p k h') :
    (0 : ThetaQuotientGroup T →+ ThetaQuotientGroup T') ∈ Hom k T T' := by
  intro X X' hX
  have h0 : X' ∈ T'.Λ := by
    have := (cl_eq_iff (T := T') X' 0).1 (by rw [← hX]; rfl)
    simpa using this
  refine ⟨fun σ _ => ?_, fun s hs => ?_⟩
  · have := ((cl_eq_iff (T := T') (σ • X') 0).2 (by simpa using (hT'.o4 σ).1 X' h0))
    rw [AddMonoidHom.zero_apply, this]; rfl
  · have := ((cl_eq_iff (T := T') (T'.red s X') 0).2 (by simpa using (hT'.o8 s hs).1 X' h0))
    rw [AddMonoidHom.zero_apply, this]; rfl

theorem nsmul_mem_Hom {p h h' : ℕ} (hp : p.Prime) (hU : IsUniversalDomain p K k Ω) {T T' : ThetaVarietyData K Ω}
    (hT : T.IsThetaVariety p k h) (hT' : T'.IsThetaVariety p k h') {u : ThetaQuotientGroup T →+ ThetaQuotientGroup T'} (hu : u ∈ Hom k T T') (n : ℕ) :
    n • u ∈ Hom k T T' := by
  induction n with
  | zero => rw [zero_smul]; exact zero_mem_Hom hT'
  | succ n ih =>
    rw [succ_nsmul]
    exact ((PadicSections.G.HomClosureProperties.homClosedUnderOperations_holds p K k Ω hp hU h h' h' T T' T' hT hT' hT').1 _ ih _ hu).1

theorem fix_of_hom {p h h' : ℕ} {T T' : ThetaVarietyData K Ω} (hT : T.IsThetaVariety p k h) (hT' : T'.IsThetaVariety p k h')
    {u : ThetaQuotientGroup T →+ ThetaQuotientGroup T'} (hu : u ∈ Hom k T T') (E : IntermediateField k Ω) {z : T.M}
    (hz : (T.fl z : Set Ω) ⊆ E) {y : T'.M} (hy : u (cl T z) = cl T' y) (σ : Ω ≃ₐ[K] Ω)
    (hσ : ∀ c ∈ E, σ c = c) : ∀ a ∈ T'.fl y, σ a = a := by
  have h1 := (hu z y hy).1 σ (fun c hc => hσ c (k0_le E c hc))
  have h2 : cl T (σ • z) = cl T z :=
    (cl_eq_iff _ _).2 (hT.o5e z σ (fun a ha => hσ a (hz ha)))
  rw [h2, hy] at h1
  exact hT'.o5f y σ ((cl_eq_iff _ _).1 h1.symm)

end PadicSections.G.PointFieldHomFixed
