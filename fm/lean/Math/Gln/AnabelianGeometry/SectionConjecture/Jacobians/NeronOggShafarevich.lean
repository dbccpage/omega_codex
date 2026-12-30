import Gln.AnabelianGeometry.SectionConjecture.Jacobians.TorsionFixer
import Gln.AnabelianGeometry.SectionConjecture.Jacobians.InertiaGroups
import Gln.Motives.AbelianVarieties.ClassicalResults.AbelianVarieties.NeronOggShafarevich.HenselianCase
import Gln.Motives.AbelianVarieties.ClassicalResults.AbelianVarieties.NeronOggShafarevich.TorsionInjectivity
import Gln.Motives.AbelianVarieties.ClassicalResults.AbelianVarieties.NeronOggShafarevich.DivisionField
import Gln.Motives.AbelianVarieties.ClassicalResults.AbelianVarieties.NeronOggShafarevich.InertiaLifting

set_option autoImplicit false

noncomputable section
namespace SectionsAndComplements.Jac
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonObj MainClauses.AbelianCuspForms Filter Topology AbelianMotives.ClassicalResults₂

namespace Local
variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (A : AbelianVariety K) (n : ℕ)

theorem split (R : Type) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Finite (IsLocalRing.ResidueField R)] [CharZero K] [Algebra R K]
    [IsFractionRing R K] [IsAlgClosure K Ω] (w : ValuationSubring Ω) (hw : ∀ a : K, algebraMap K Ω a ∈ w ↔ a ∈ (algebraMap R K).range) (g : ℕ)
    (hg : SmoothOfRelativeDimension g A.X.hom) (hn : n ≠ 0) (hu : ∀ σ, ActsAs w 1 σ → σ ∈ torsionFixingSubgroup₂ Ω A n) : NeronOggShafarevich₂.Split R A n (n ^ (2 * g)) := by
  have := IsAlgClosure.isAlgClosed K (K := Ω)
  have : IsGalois K Ω := {}
  have : CharZero R := (algebraMap R K).charZero
  let : Algebra R Ω := ((algebraMap K Ω).comp (algebraMap R K)).toAlgebra
  have : IsScalarTower R K Ω := .of_algebraMap_eq fun _ => rfl
  have hc := count K Ω (algebraMap K _) A g n hg (Nat.cast_ne_zero.2 hn)
  have hf : {y : specOver K Ω ⟶ A.X | y ^ n = 1}.Finite := Nat.finite_of_card_ne_zero (hc.trans_ne (pow_ne_zero _ hn))
  have ho : IsOpen (torsionFixingSubgroup₂ Ω A n : Set Gal(Ω/K)) :=
    (torsionFixingSubgroup₂ Ω A n).isOpen_of_mem_nhds (g := 1) ((eventually_all_finite hf).2 fun y _ => stabiliser_nhds A.X y)
  let L : IntermediateField K Ω := IntermediateField.fixedField (torsionFixingSubgroup₂ Ω A n)
  have hL : L.fixingSubgroup = torsionFixingSubgroup₂ Ω A n := InfiniteGalois.fixingSubgroup_fixedField ⟨torsionFixingSubgroup₂ Ω A n, (torsionFixingSubgroup₂ Ω A n).isClosed_of_isOpen ho⟩
  obtain ⟨h₁, h₂⟩ := (InfiniteGalois.isOpen_and_normal_iff_finite_and_isGalois L).1 (by rw [hL]; exact ⟨ho, fixer_normal Ω A n⟩)
  have he : Algebra.Etale R (integralClosure R L) := NeronOggShafarevich₂.Etale.etale_of_inertia (K := K) fun Q τ hQ hm hτ => by
    obtain ⟨P, σ, hP, hPu, hσ, hστ⟩ := NeronOggShafarevich₂.Etale.exists_lift (Ω := Ω) Q τ hτ
    obtain ⟨t, ht⟩ := exists_conj hw P (hPu.trans hm) σ hσ
    have h := (fixer_normal Ω A n).conj_mem' _ (hu (t * σ * t⁻¹) fun a ha => by rw [pow_one]; exact ht a ha) t
    rw [show t⁻¹ * (t * σ * t⁻¹) * t = σ by group, ← hL] at h
    exact AlgEquiv.ext fun y => Subtype.ext ((hστ y).symm.trans (h y))
  obtain ⟨h₃, h₄⟩ := NeronOggShafarevich₂.SplitAux.cover R K L
  refine ⟨integralClosure R L, L, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, he, h₃, h₄, le_trans (le_of_eq ?_) (NeronOggShafarevich₂.SplitAux.encard_le (Ω := Ω) A n fun y hy σ => ?_)⟩
  · rw [← hc]
    exact hf.cast_ncard_eq
  · have : σ.restrictScalars K ∈ torsionFixingSubgroup₂ Ω A n := by
      rw [← hL, IntermediateField.mem_fixingSubgroup_iff]
      exact fun x hx => σ.commutes ⟨x, hx⟩
    exact this y hy

end Local

theorem localModel : LocalModel := by
  intro R K κ _ _ _ _ _ _ _ _ _ _ _ _ w hw A p hp hu h
  let D : NeronOggShafarevich₂.DenseExtension R K :=
    { R' := R, K' := K, approx := fun r x _ => ⟨x, 0, by simp⟩, dvd := fun x hx => ⟨x, hx, dvd_rfl⟩ }
  obtain ⟨g, hg, -⟩ := dimension K A
  exact NeronOggShafarevich₂.hensel NeronOggShafarevich₂.inject R K D A A (𝟙 _) g (Local.isBaseChange_id A) hg fun c =>
    ⟨p ^ c, Nat.lt_pow_self hp, by rw [Nat.cast_pow]; exact hu.pow c,
      Local.split A _ R w hw g hg (pow_ne_zero _ (by omega)) fun σ hσ y hy => h σ hσ y c hy⟩

end SectionsAndComplements.Jac
