import Gln.ArtinConjecture.GaloisFields.Families.IwasawaAlgebra.ProductPoints
set_option autoImplicit false
open Filter ArtinGalois.Fam
open DworkFamily.St (Fld Qb Zb Ql)
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.F8R_S
variable {B : Base} {D : Datum B} [ArtinSoluble.IsFiniteZpModule B.p (WeightGroup D)]

theorem delta_red {χ : Arith D} {n : ℕ} (hL : χ.Lev n) (g : Dg D) (hg : diamondReduction D n g = 1) : χ.δ g = 1 := by
  obtain ⟨g', rfl⟩ := exists_pow_of_red hg
  convert hL (Multiplicative.toAdd g') using 2
  refine Multiplicative.toAdd.injective ?_
  rw [toAdd_pow, toAdd_ofAdd]
  ext i; simp

set_option maxHeartbeats 800000 in
theorem exists_points (hok : ∀ c : Coef B, CoefficientRingFacts c) (c : Coef B) (χ : Arith D) :
    (∃! f : WeightDiamondIwasawaAlgebra D c →+* Ql B.p, EvSr χ f) ∧ ∀ n, χ.Lev n → (∃! f : LevelWeightDiamondAlgebra D c n →+* Ql B.p, EvS χ n f) ∧
      ∀ (f : WeightDiamondIwasawaAlgebra D c →+* Ql B.p) (g : LevelWeightDiamondAlgebra D c n →+* Ql B.p), EvSr χ f → EvS χ n g → ∀ s, g s = f (liftLevelToIwasawa D c s) := by
  let θ : WeightGroup D × Dg D →* (Ql B.p)ˣ := χ.μ.comp (MonoidHom.fst _ _) * χ.δ.comp (MonoidHom.snd _ _)
  have hθ : Continuous fun g => (θ g : Ql B.p) := by
    show Continuous fun g : WeightGroup D × Dg D => (χ.μ g.1 : Ql B.p) * (χ.δ g.2 : Ql B.p)
    exact (χ.cμ.comp continuous_fst).mul (χ.cδ.comp continuous_snd)
  refine ⟨existsUnique_characterEvaluation hok c hθ, fun n hL => ?_⟩
  obtain ⟨h1, h2⟩ := point_level (c := c) (diamondReduction D n) diamondRepresentativeLift diamondReduction_diamondLift hok χ.cμ (delta_red hL)
  exact ⟨h1, fun f g hf hg s => (h2 θ (fun _ => rfl) f g hf hg.1 hg.2 s).trans (congrArg f (levelLift_eq_iwasawaSectionLift s).symm)⟩

set_option maxHeartbeats 800000 in
theorem exists_arith (μ : WeightGroup D →* (Ql B.p)ˣ) (δ : Dg D →* (Ql B.p)ˣ) (hμ : IsOfFinOrder μ) (hδ : IsOfFinOrder δ)
    {m : ℕ} (b : WeightGroup D ≃ₜ* Multiplicative (Fin m → ℤ_[B.p])) :
    ∃ χ : Arith D, χ.μ = μ ∧ χ.δ = δ ∧ (∀ τ, χ.m τ = 0) ∧ ∀ᶠ n in NatHyperfilter₂, χ.Lev n := by
  obtain ⟨cμ, -⟩ := finOrder_cont b μ hμ
  obtain ⟨cδ, a, ha⟩ := finOrder_cont (ContinuousMulEquiv.refl (Dg D)) δ hδ
  obtain ⟨N, hN, hN1⟩ := isOfFinOrder_iff_pow_eq_one.1 hμ
  let ι : ∀ v : D.P, (v.1.adicCompletionIntegers D.F)ˣ →* WeightGroup D := fun v =>
    (QuotientGroup.mk' _).comp (MonoidHom.mulSingle (fun v : D.P => (v.1.adicCompletionIntegers D.F)ˣ) v)
  refine ⟨{ μ := μ, δ := δ, cμ := cμ, cδ := cδ, fδ := hδ, χ := fun v => μ.comp (ι v),
            fχ := fun v => isOfFinOrder_iff_pow_eq_one.2 ⟨N, hN, MonoidHom.ext fun x => DFunLike.congr_fun hN1 (ι v x)⟩,
            m := fun _ => 0, m0 := fun _ _ => rfl,
            eq := fun v x => ?_ }, rfl, rfl, fun _ => rfl, ?_⟩
  · simp [ι, atv]
  · have : ∀ᶠ n in (hyperfilter ℕ : Filter ℕ), a ≤ n := Filter.Eventually.filter_mono hyperfilter_le_cofinite
      (by rw [Nat.cofinite_eq_atTop]; exact eventually_ge_atTop a)
    refine this.mono fun n hn x => ?_
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
    convert ha (Multiplicative.ofAdd ((B.p : ℤ_[B.p]) ^ k • x)) using 2
    refine Multiplicative.toAdd.injective ?_
    rw [toAdd_pow, toAdd_ofAdd, toAdd_ofAdd]
    ext i; simp [pow_add, mul_assoc]

set_option maxHeartbeats 800000 in
theorem exists_base (hok : ∀ c : Coef B, CoefficientRingFacts c) {c : Coef B} (b : FiniteOrderDiamondBase D c) : ∃! f, b.IsTo f := by
  let δ₁ : Dg D →* (Ql B.p)ˣ := (Units.map (Subring.subtype (Oof B b.c'.Ep)).toMonoidHom).comp b.δ
  have hinj : Function.Injective (Units.map (Subring.subtype (Oof B b.c'.Ep)).toMonoidHom) :=
    Units.map_injective Subtype.val_injective
  obtain ⟨N, hN, hN1⟩ := isOfFinOrder_iff_pow_eq_one.1 b.fin
  obtain ⟨-, a, ha⟩ := finOrder_cont (ContinuousMulEquiv.refl (Dg D)) δ₁ (isOfFinOrder_iff_pow_eq_one.2 ⟨N, hN,
    MonoidHom.ext fun g => by
      show Units.map _ (b.δ g) ^ N = 1
      rw [← map_pow, show b.δ g ^ N = 1 from DFunLike.congr_fun hN1 g, map_one]⟩)
  refine base_change (diamondReduction D a) diamondRepresentativeLift diamondReduction_diamondLift (hok c) (hok b.c') (isOpen_ker_red a) (Coef.inc b.le) b.δ
    (fun g hg => ?_) (fun e => ?_)
  · obtain ⟨g', rfl⟩ := exists_pow_of_red hg
    exact hinj ((ha g').trans (map_one _).symm)
  · refine norm_sub_one_lt (mem_Oof.1 (b.δ e : b.c'.O).2).2 a ?_
    have := congrArg (fun u : (Ql B.p)ˣ => (u : Ql B.p)) (ha e)
    simp [δ₁] at this
    simp [this]

end ArtinGaloisProofs.F8R_S
