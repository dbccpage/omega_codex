import Gln.ArtinConjecture.AllFields.EveryField.Companions.ParallelLocusDefs
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.ProductDefs
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Propagation.Theta.FaceUnit
import Gln.ArtinConjecture.AllFields.EveryField.Operators.SemilocalMeasure
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Classical Matrix PowerSeries
namespace ArtinAllFields.EF.LocalAtP.TrivialZeros₂.FaceUnit₂
open ArtinSoluble ArtinSoluble.L ArtinSoluble.CA Filter Topology IsLocalRing ArtinAllFields.EF.MC
open ArtinSoluble.L.Loc (Z2 Curve)
open ArtinSoluble.L.Op (Witt)
open Gal (wildLev)
open scoped ArtinAllFields.EF.An
variable {p a b : ℕ} [Fact p.Prime] [Fact (7 ≤ p)] {D : Setting p} {X T : D.K.Lev} {R : Type} [CommRing R] [IsCNL R] [PComplete p R] {𝔫 : Sh.Num D.K} {𝔨 : GlobalChoices₂ D.B}
  {v : D.B.PrimesAboveP D.K.K} {𝒯 : EF.Companions₂.Torus v.K} {C : EF.Companions₂.CompleteFieldOverPadicComplex p}

namespace SwapAux

section
variable {G : Type} [CommGroup G] [TopologicalSpace G]

omit [Fact (7 ≤ p)] [PComplete p R] in
theorem ext_co {θ θ' : 𝔸 R G} (h : ∀ U g k, co θ U g k = co θ' U g k) : θ = θ' :=
  Iwasawa.ext_coeff fun U q => QuotientGroup.induction_on q fun g => 𝕆.ext fun k => h U g k

omit [Fact (7 ≤ p)] [PComplete p R] in
theorem co_zsmul (n : ℤ) (θ : 𝔸 R G) (U g k) : co (n • θ) U g k = n • co θ U g k :=
  map_zsmul (AddMonoidHom.mk' (fun θ : 𝔸 R G => co θ U g k) fun _ _ => (𝕆.isLinear_coeff k).map_add _ _) n θ
end

theorem integ_comp_of_preimage {Z M : Type} [TopologicalSpace Z] [CommRing M] (μ μ' : Set Z → M) (σ : Z → Z) (u : ℤˣ)
    (hu : ∀ U, IsClopen U → μ' (σ ⁻¹' U) = u • μ U) (g : Z → M) (lc : IsLocallyConstant g) :
    ArtinAllFields.Cx.integ μ' (g ∘ σ) = u • ArtinAllFields.Cx.integ μ g := by
  unfold ArtinAllFields.Cx.integ
  have e (w : M) : μ' ((g ∘ σ) ⁻¹' {w}) • w = u • (μ (g ⁻¹' {w}) • w) := by
    have cl : IsClopen (g ⁻¹' {w}) := lc.isClopen_fiber w
    rw [Set.preimage_comp, hu _ cl, Units.smul_def, Units.smul_def, smul_assoc]
  simp only [e]
  exact ((DistribMulAction.toAddEquiv M u).map_finsum _).symm

abbrev blockSwap₄ : (wildLev D.K).H × (wildLev D.K).H →ₜ* (wildLev D.K).H × (wildLev D.K).H := ContinuousMonoidHom.swap _ _

theorem kapOn_swap {A : Type} [CommRing A] [Algebra ℤ_[p] A] [Algebra (Witt p) A] (𝔬 : FieldChoices 𝔨 𝔫) (a b : ℕ) (nil : IsNilpotent (p : A)) (τ : 𝔬.Cyc A) :
    ∃ u : ℤˣ, ∀ (O : OpenSubgroup ((wildLev D.K).H × (wildLev D.K).H)) (g : (wildLev D.K).H × (wildLev D.K).H),
      𝔬.kapOn b a τ {x | QuotientGroup.mk (s := O.toSubgroup) x = QuotientGroup.mk g} =
        u • 𝔬.kapOn a b τ {x | QuotientGroup.mk (s := (O.comap (blockSwap₄ (D := D)).toMonoidHom (blockSwap₄ (D := D)).continuous).toSubgroup) x = QuotientGroup.mk g.swap} := by
  let := 𝔬.alg
  obtain ⟨u, hu⟩ := EF.Op.kappaAll_swap 𝔨.Q 𝔬.M (a + 1) (b + 1) τ.1.𝔟 τ.1.s (EF.Op.Bd.CentralCharacter₄.root 𝔬.𝔰 𝔫.X)
  refine ⟨u, fun O g => ?_⟩
  rw [MainConjecturePropagation.ThetaPropagation.kapOn_eq, MainConjecturePropagation.ThetaPropagation.kapOn_eq]
  refine (congrArg (ArtinAllFields.Cx.integ (𝔬.kapDist b a τ)) (funext fun z => ?_)).trans
    (integ_comp_of_preimage (𝔬.kapDist a b τ) (𝔬.kapDist b a τ) (fun x => Prod.swap ∘ x) u hu _ ?_)
  · simp only [Function.comp_apply]
    have hm : MainConjecturePropagation.ThetaPropagation.pos 𝔬 z ∈ {x | QuotientGroup.mk (s := O.toSubgroup) x = QuotientGroup.mk g} ↔
        MainConjecturePropagation.ThetaPropagation.pos 𝔬 (Prod.swap ∘ z) ∈ {x | QuotientGroup.mk (s := (O.comap (blockSwap₄ (D := D)).toMonoidHom (blockSwap₄ (D := D)).continuous).toSubgroup) x = QuotientGroup.mk g.swap} := by
      simp only [Set.mem_setOf_eq, QuotientGroup.eq, OpenSubgroup.mem_toSubgroup, OpenSubgroup.mem_comap]
      exact Iff.rfl
    have hv : algebraMap ℤ_[p] (LaurentRing₃ A) (MainConjecturePropagation.ThetaPropagation.nu 𝔬 b a z).1 = algebraMap ℤ_[p] (LaurentRing₃ A) (MainConjecturePropagation.ThetaPropagation.nu 𝔬 a b (Prod.swap ∘ z)).1 := by
      show algebraMap ℤ_[p] (LaurentRing₃ A) ((cenWt 𝔫 b) (𝔬.blockCentres z).1 * (cenWt 𝔫 a) (𝔬.blockCentres z).2).1 =
        algebraMap ℤ_[p] (LaurentRing₃ A) ((cenWt 𝔫 a) (𝔬.blockCentres z).2 * (cenWt 𝔫 b) (𝔬.blockCentres z).1).1
      rw [mul_comm]
    split_ifs with h1 h2 h2
    · exact hv
    · exact absurd (hm.1 h1) h2
    · exact absurd (hm.2 h2) h1
    · rfl
  · have key := (MainConjecturePropagation.ThetaPropagation.pos_smooth 𝔬 (O.comap (blockSwap₄ (D := D)).toMonoidHom (blockSwap₄ (D := D)).continuous)).comp₂ (MainConjecturePropagation.ThetaPropagation.nu_smooth 𝔬 a b nil)
      fun q y => if q = QuotientGroup.mk g.swap then y else 0
    convert key using 1
    funext z
    split_ifs with h1 h2 h2
    · rfl
    · exact absurd h1 h2
    · exact absurd h2 h1
    · rfl

set_option synthInstance.maxHeartbeats 200000 in
theorem kap_swap (𝔬 : FieldChoices 𝔨 𝔫) (a b : ℕ) : ∃ u : ℤˣ, 𝔬.kap b a = (u : ℤ) • Iwasawa.push _ (blockSwap₄ (D := D)) (𝔬.kap a b) := by
  let _ := (padicIntHom p (Witt p)).toAlgebra
  have σ (e : ℕ) : 𝔬.Cyc (MainConjecturePropagation.ThetaPropagation.WittQuotient p e) := (𝔬.nonempty_cyc _ (MainConjecturePropagation.ThetaPropagation.isNilpotent_prime_wittQuotient e)).some
  choose U hU using fun e => kapOn_swap 𝔬 a b (MainConjecturePropagation.ThetaPropagation.isNilpotent_prime_wittQuotient e) (σ e)
  obtain ⟨u, hu⟩ := Finite.exists_infinite_fiber U
  refine ⟨u, ext_co fun O g k => ?_⟩
  have hp : co (Iwasawa.push _ (blockSwap₄ (D := D)) (𝔬.kap a b)) O g k = co (𝔬.kap a b) (O.comap (blockSwap₄ (D := D)).toMonoidHom (blockSwap₄ (D := D)).continuous) g.swap k :=
    Th.co_push (blockSwap₄ (D := D)) (𝔬.kap a b) O g.swap k
  rw [co_zsmul, hp]
  refine BoundaryRing₂.sep fun I n hI => ?_
  obtain ⟨e, he, hne⟩ := (Set.infinite_coe_iff.1 hu).exists_gt n
  have he' : U e = u := he
  have h1 := MainConjecturePropagation.ThetaPropagation.kap_spec 𝔬 b a (MainConjecturePropagation.ThetaPropagation.isNilpotent_prime_wittQuotient e) (σ e) O g k
  have h2 := MainConjecturePropagation.ThetaPropagation.kap_spec 𝔬 a b (MainConjecturePropagation.ThetaPropagation.isNilpotent_prime_wittQuotient e) (σ e) (O.comap (blockSwap₄ (D := D)).toMonoidHom (blockSwap₄ (D := D)).continuous) g.swap k
  have key : algebraMap (Witt p) (MainConjecturePropagation.ThetaPropagation.WittQuotient p e) (co (𝔬.kap b a) O g k) =
      algebraMap (Witt p) (MainConjecturePropagation.ThetaPropagation.WittQuotient p e) ((u : ℤ) • co (𝔬.kap a b) (O.comap (blockSwap₄ (D := D)).toMonoidHom (blockSwap₄ (D := D)).continuous) g.swap k) := by
    rw [h1, hU e O g, he', Units.smul_def, map_zsmul (LaurentRing₃.coeff (A := MainConjecturePropagation.ThetaPropagation.WittQuotient p e) k), ← h2]
    exact (map_zsmul (algebraMap (Witt p) (MainConjecturePropagation.ThetaPropagation.WittQuotient p e)) _ _).symm
  rw [Ideal.Quotient.algebraMap_eq, Ideal.Quotient.eq] at key
  exact Ideal.Quotient.eq.2 (hI (Ideal.pow_le_pow_right hne.le key))

section
variable {G G' : Type} [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G] [CommGroup G'] [TopologicalSpace G'] [IsFiniteZpModule p G']

theorem tw_push (π : G →ₜ* G') (χ : G' →* Rˣ) (sm : ∀ g, (χ g).1 - 1 ∈ maximalIdeal R) (θ : 𝔸 R G) :
    tw χ (Iwasawa.push _ π θ) = Iwasawa.push _ π (tw (χ.comp π.toMonoidHom) θ) := by
  obtain ⟨ta, tg, tm⟩ := Det.tw_spec (p := p) sm
  obtain ⟨ta', tg', -⟩ := Det.tw_spec (p := p) (χ := χ.comp π.toMonoidHom) fun g => sm (π g)
  have e : (tw χ).comp (Iwasawa.push (𝕆 R) π).toRingHom = (Iwasawa.push (𝕆 R) π).toRingHom.comp (tw (χ.comp π.toMonoidHom)) := by
    refine Iwasawa.ringHom_ext' (p := p) (maximalIdeal (𝔸 R G')) (PComplete.mem_maximalIdeal p _) (fun g => ?_) (fun r => ?_) (fun g => ?_)
    · simpa [Iwasawa.push_of] using tm (π g)
    · exact (congrArg (tw χ) ((Iwasawa.push (𝕆 R) π).commutes r)).trans ((ta r).trans
        ((congrArg (Iwasawa.push (𝕆 R) π) (ta' r)).trans ((Iwasawa.push (𝕆 R) π).commutes r)).symm)
    · have h := congrArg (Iwasawa.push (𝕆 R) π) (tg' g)
      rw [map_mul, AlgHom.commutes, Iwasawa.push_of] at h
      simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Iwasawa.push_of, tg]
      exact h.symm
  exact DFunLike.congr_fun e θ
end

end SwapAux

open SwapAux in
theorem unit_swap (𝔬 : FieldChoices 𝔨 𝔫) (j : Witt p →+* R) [IsLocalHom j] (a b : ℕ) (d d' : (wildLev D.K).H →* Rˣ)
    (sm : ∀ g, (d g).1 - 1 ∈ maximalIdeal R) (sm' : ∀ g, (d' g).1 - 1 ∈ maximalIdeal R) :
    ∃ u : ℤˣ, 𝔬.unit j b a d' d = (u : ℤ) • 𝔬.unit j a b d d' := by
  obtain ⟨u, hu⟩ := kap_swap (D := D) 𝔬 a b
  refine ⟨u, ?_⟩
  have sm2 (h : (wildLev D.K).H × (wildLev D.K).H) : ((d'.coprod d) h).1 - 1 ∈ maximalIdeal R := by
    simpa using Ideal.mul_sub_mul_mem _ (sm' h.1) (sm h.2)
  have ha : measureRingMap j (Iwasawa.push _ (blockSwap₄ (D := D)) (𝔬.kap a b)) = Iwasawa.push _ (blockSwap₄ (D := D)) (measureRingMap j (𝔬.kap a b)) :=
    (Iwasawa.push_mapCoeff _ _ _).symm
  have e1 : ContinuousMonoidHom.comp (ContinuousMonoidHom.fst (wildLev D.K).H (wildLev D.K).H ^ (b + 1) * ContinuousMonoidHom.snd (wildLev D.K).H (wildLev D.K).H ^ (a + 1)) (blockSwap₄ (D := D)) =
      ContinuousMonoidHom.fst (wildLev D.K).H (wildLev D.K).H ^ (a + 1) * ContinuousMonoidHom.snd (wildLev D.K).H (wildLev D.K).H ^ (b + 1) := by
    ext x; simp [mul_comm]
  have e2 : (d'.coprod d).comp (blockSwap₄ (D := D)).toMonoidHom = d.coprod d' := by
    ext x; simp [mul_comm]
  unfold FieldChoices.unit
  rw [hu, map_zsmul (measureRingMap j), map_zsmul (tw _), map_zsmul (Iwasawa.push _ _), ha, tw_push _ _ sm2, Iwasawa.push_push, e1, e2]

end ArtinAllFields.EF.LocalAtP.TrivialZeros₂.FaceUnit₂
