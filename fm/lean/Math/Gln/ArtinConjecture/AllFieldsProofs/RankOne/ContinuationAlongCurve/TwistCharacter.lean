import Gln.ArtinConjecture.AllFieldsProofs.RankOne.ContinuationAlongCurve.Defs
import Gln.ArtinConjecture.AllFields.EveryField.Analysis.Continuation.AlgebraicWeights
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
noncomputable section
open scoped Classical Matrix PowerSeries
namespace ArtinAllFieldsProofs.RankOneLaplace
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.Companions₂ ArtinAllFields.EF.MC ArtinSoluble ArtinSoluble.L ArtinSoluble.CA Filter Topology IsLocalRing
open ArtinSoluble.L.Loc (Z2 Curve)
open ArtinSoluble.L.Blk (weilToGalois recip primeUnit₂)
open ArtinSoluble.C.Rec (CompletedUnramifiedIntegers)
open ArtinAllFields.EF.An (HolOn IsPt)
open ArtinAllFields.EF.LocalAtP (OfType IsOrd V2)
open scoped ArtinAllFields.EF.An
variable {p N : ℕ} [Fact p.Prime] [Fact (7 ≤ p)] [NeZero N] {𝔈 : Curve p} {E : ImagQuad p} {B : Base p} {F : Fld E} [B.Over F.G] {u : B.PrimesAboveP F.K} {𝒯 : Torus u.K}
  {t : Bool} {C : CompleteFieldOverPadicComplex p} {R : Type} [CommRing R] [IsCNL R] [PComplete p R] {X S T : F.Lev} {j : CompletedUnramifiedIntegers p u.K →+* R}

variable [Algebra (Z2 p) R]

namespace TwistCharacter

theorem norm_lt_one {Λ A : Type} [CommRing Λ] [IsLocalRing Λ] [NormedField A] {ι : Λ →+* A} (h : IsPoint ι) {a : Λ}
    (ha : a ∈ maximalIdeal Λ) : ‖ι a‖ < 1 := by
  obtain ⟨M, ρ, h0, h1, hb⟩ := h
  by_contra hc
  replace hc := not_lt.1 hc
  obtain ⟨n, hn⟩ := (((tendsto_pow_atTop_nhds_zero_of_lt_one h0 h1).const_mul M).eventually
    (gt_mem_nhds (show M * 0 < 1 by simp))).exists
  have b := hb n (a ^ n) (Ideal.pow_mem_pow ha n)
  rw [map_pow, norm_pow] at b
  linarith [one_le_pow₀ (n := n) hc]

theorem padic_eq {A : Type} [NormedField A] [NormedAlgebra ℂ_[p] A] (ψ : ℤ_[p] →+* A) {M : ℝ} (h : ∀ a, ‖ψ a‖ ≤ M) (a : ℤ_[p]) :
    ψ a = algebraMap ℂ_[p] A (algebraMap ℚ_[p] ℂ_[p] a) := by
  let _ := NormedAlgebra.restrictScalars ℚ_[p] ℂ_[p] A
  show ψ a = algebraMap ℚ_[p] A a
  refine congrFun (PadicInt.denseRange_natCast.equalizer (h := fun a : ℤ_[p] => algebraMap ℚ_[p] A a) (AddMonoidHomClass.continuous_of_bound ψ M fun a => ?_)
    ((continuous_algebraMap ℚ_[p] A).comp continuous_subtype_val) (by ext; simp)) a
  obtain rfl | n := eq_or_ne a 0
  · simp
  rw [PadicInt.unitCoeff_spec n, map_mul, norm_mul, norm_mul, PadicInt.norm_units, one_mul, map_pow, norm_pow, norm_pow, map_natCast,
    ← map_natCast (algebraMap ℚ_[p] A), norm_algebraMap', Padic.norm_p, PadicInt.norm_p]
  gcongr; exact h _

theorem coe_zpow (v : ℤ_[p]ˣ) (k : ℤ) : (((v ^ k : ℤ_[p]ˣ) : ℤ_[p]) : ℚ_[p]) = ((v : ℤ_[p]) : ℚ_[p]) ^ k := by
  have e := congrArg Units.val (map_zpow (Units.map (PadicInt.Coe.ringHom (p := p)).toMonoidHom) v k)
  rw [Units.val_zpow_eq_zpow_val, Units.coe_map, Units.coe_map] at e
  exact e

theorem exists_char {δ : 𝒯.G →* (𝕆 R)ˣ} (hh : ∀ g, (δ g : 𝕆 R) - 1 ∈ maximalIdeal (𝕆 R)) {ι : 𝕆 R →+* C} (hι : IsPoint ι) :
    ∃ χ₀ : Chars 𝒯.G C, ∀ g, ι (δ g : 𝕆 R) = (χ₀ g : C) := by
  have hz : IsFiniteZpModule p 𝒯.G := 𝒯.i₃
  have : IsTopologicalGroup 𝒯.G := by cases hz; infer_instance
  have c : Continuous (ι.toMonoidHom.comp ((Units.coeHom _).comp δ)) := continuous_of_continuousAt_one _ <| Metric.tendsto_nhds.2 fun ε pos => by
    obtain ⟨M, ρ, a, b, h⟩ := hι
    obtain ⟨k, l⟩ := (((tendsto_pow_atTop_nhds_zero_of_lt_one a b).const_mul M).eventually_lt_const (u := ε) (by simpa)).exists
    obtain ⟨U, m⟩ := Iwasawa.AdicCont.of_sub_one_mem (PComplete.mem_maximalIdeal p (𝕆 R)) hh k
    filter_upwards [U.mem_nhds_one] with g i
    simpa [dist_eq_norm] using (h k _ (m g i)).trans_lt l
  exact ⟨⟨(Units.map ι.toMonoidHom).comp δ, Units.isEmbedding_val₀.continuous_iff.2 c⟩, fun _ => rfl⟩

theorem twist_units {χ : F.G →* Rˣ} {δ : 𝒯.G →* (𝕆 R)ˣ}
    (hδ : ∀ g, δ (𝒯.π g) = algebraMap R (𝕆 R) (χ (B.loc F.K u.emb g))) {k : ℤ}
    (wt : ∀ s : Blk.weil u.K, Blk.deg s.1 = 0 → χ (B.loc F.K u.emb (weilToGalois s)) = padicIntHom p R ↑(fixingCyclotomicCharacter (weilToGalois s) ^ k))
    {ι : 𝕆 R →+* C} (hι : IsPoint ι) (z : u.Kˣ) (hz : ‖(z : u.K)‖ = 1) :
    ι (δ (𝒯.S.π z) : 𝕆 R) = algebraMap ℂ_[p] C (Loc.algHom (fun _ => k) z : ℂ_[p]) := by
  obtain ⟨w, rfl⟩ := Blk.recip_surjective z
  have hd : Blk.deg w.1 = 0 := by
    have e := Blk.norm_recip w
    rw [hz, one_pow] at e
    have p1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
    by_contra hne
    rcases lt_or_gt_of_ne (neg_ne_zero.2 hne) with hl | hl
    · exact absurd e.symm (ne_of_lt (zpow_lt_one_of_neg₀ p1 hl))
    · exact absurd e.symm (ne_of_gt (one_lt_zpow₀ p1 hl))
  have hb : ∀ a, ‖(ι.comp ((algebraMap R (𝕆 R)).comp (padicIntHom p R))) a‖ ≤ Classical.choose hι := fun a => by
    obtain ⟨ρ, -, -, h⟩ := Classical.choose_spec hι
    simpa using h 0 _ (by simp)
  rw [Torus.π_recip, hδ, wt w hd]
  have e1 := padic_eq _ hb ((fixingCyclotomicCharacter (weilToGalois w) ^ k : ℤ_[p]ˣ) : ℤ_[p])
  simp only [RingHom.comp_apply] at e1
  rw [e1, Vec.OverconvergentProduct.algHom_const, Blk.algNorm_recip, hd, zpow_zero, mul_one, coe_zpow]
  rfl

end TwistCharacter

end ArtinAllFieldsProofs.RankOneLaplace
