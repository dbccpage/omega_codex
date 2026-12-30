import Gln.ArtinConjecture.AllFieldsProofs.RankOne.ContinuationAlongCurve.Defs
import Gln.ArtinConjecture.AllFields.EveryField.Analysis.Classical.LocallyAlgebraic
import Gln.ArtinConjecture.AllFieldsProofs.RankOne.ContinuationAlongCurve.CharacterFromPoint
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Multivectors.BalancedPairs.Basic
set_option autoImplicit false
set_option maxSynthPendingDepth 3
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

variable [Algebra (Z2 p) R] {M : Loc.Model 𝔈 u.K}

set_option maxHeartbeats 600000 in
theorem scal_twist_value {χ : F.G →* Rˣ} {δ : 𝒯.G →* (𝕆 R)ˣ}
    (hδ : ∀ g, δ (𝒯.π g) = algebraMap R (𝕆 R) (χ (B.loc F.K u.emb g))) {k : ℤ}
    (wt : ∀ s : Blk.weil u.K, Blk.deg s.1 = 0 → χ (B.loc F.K u.emb (weilToGalois s)) = padicIntHom p R ↑(fixingCyclotomicCharacter (weilToGalois s) ^ k))
    {ι : 𝕆 R →+* C} (pt : IsCoefficientCompatiblePoint (baseCoefficientHom j) ι) {m : Emb p u.K → ℤ} (hi : High t m ![k])
    (hh : ∀ g, (δ g : 𝕆 R) - 1 ∈ maximalIdeal (𝕆 R)) {Vv : Vec.Vectors M .one} {φ : Vec.lat u.K (𝕆 R) .one}
    (hφ : φ.1 = (Vec.cpt u.K 1).indicator 1) :
    ∀ᶠ y in 𝒯.far 𝔈 t C m, ∀ α, An.tn M t (ι ∘ An.ref (𝕆 R) ![k]) y.1 α =
      algebraMap ℂ_[p] C (Vv.u t 1 y.1.n (Loc.algHom (fun _ => k) * y.1.χ)) * 𝒯.E.val ι (𝒯.E.twist δ hh (Vv.a 𝒯.S (𝕆 R) t φ α)) y.2 := by
  let _ : NormedAlgebra ℚ_[p] C := NormedAlgebra.restrictScalars ℚ_[p] ℂ_[p] C.C
  have hp : (p : 𝕆 R) ∈ maximalIdeal (𝕆 R) := PComplete.mem_maximalIdeal p (𝕆 R)
  obtain ⟨χ₀, h₀⟩ := exists_chars pt.point hp δ hh
  have unit : ∀ z : (u.K)ˣ, ‖(z : u.K)‖ = 1 → (χ₀ (𝒯.S.π z) : C) = algebraMap ℂ_[p] C (Loc.algHom (fun _ => k) z) := by
    intro z hz
    obtain ⟨s, rfl⟩ := Blk.recip_surjective (K := u.K) z
    have d : Blk.deg s.1 = 0 := by
      have := Blk.norm_recip s
      rw [hz, one_pow, eq_comm, zpow_eq_one_iff_right₀ (by positivity) (mod_cast (Fact.out : p.Prime).one_lt.ne')] at this
      simpa using this
    rw [h₀, Torus.π_recip, hδ, wt s d, show ∀ x, algebraMap R (𝕆 R) (padicIntHom p R x) = ((algebraMap R (𝕆 R)).comp (padicIntHom p R)) x from fun _ => rfl,
      point_int pt.point hp, An.ClassicalWeights.algHom_const_eq_norm_zpow, map_zpow₀, show An.ClassicalWeights.NormToPadicComplex (Blk.recip s : u.K) = algebraMap ℚ_[p] ℂ_[p] (Algebra.norm ℚ_[p] (Blk.recip s : u.K)) by
        rw [IsScalarTower.algebraMap_apply ℚ_[p] (PadicAlgCl p) ℂ_[p], Algebra.norm_eq_prod_embeddings, map_prod]; rfl,
      Blk.algNorm_recip, d, zpow_zero, mul_one, ← map_zpow₀ (algebraMap ℚ_[p] ℂ_[p])]
    rw [show (((fixingCyclotomicCharacter (weilToGalois s) ^ k : ℤ_[p]ˣ) : ℤ_[p]) : ℚ_[p]) = ((Blk.cyc s.1 : ℤ_[p]) : ℚ_[p]) ^ k by
      change ((PadicInt.Coe.ringHom : ℤ_[p] →+* ℚ_[p]) _) = (PadicInt.Coe.ringHom _) ^ k
      exact (congrArg Units.val (map_zpow (Units.map (PadicInt.Coe.ringHom (p := p)).toMonoidHom) (Blk.cyc s.1) k)).trans (Units.val_zpow_eq_zpow_val _ k)]
  have alg := Loc.isAlg_algHom (K := u.K) fun _ => k
  have pro : Multivectors.BalancedPairs.Pro (Loc.algHom (K := u.K) fun _ => k) := fun z hz => by
    have := Chars.norm_sub_one_lt (p := p) χ₀ (𝒯.S.π z)
    rwa [unit z hz, ← map_one (algebraMap ℂ_[p] C), ← map_sub, norm_algebraMap'] at this
  let mv : Vec.Pt u.K × Chars 𝒯.G C → Vec.Pt u.K × Chars 𝒯.G C := fun y => (⟨y.1.n, y.1.η, Loc.algHom (fun _ => k) * y.1.χ⟩, χ₀ * y.2)
  have mvT : Tendsto mv (𝒯.S.far 𝔈 C) (𝒯.S.far 𝔈 C) := by
    have T1 : Tendsto (fun x : Vec.Pt u.K => (⟨x.n, x.η, Loc.algHom (fun _ => k) * x.χ⟩ : Vec.Pt u.K)) (Vec.far 𝔈 u.K) (Vec.far 𝔈 u.K) :=
      fun P h => Multivectors.BalancedPairs.far_mul alg.1 pro h
    refine tendsto_inf.2 ⟨(T1.prodMap (𝒯.E.tendsto_mul χ₀)).mono_left inf_le_left, tendsto_principal.2 ?_⟩
    exact eventually_inf_principal.2 (.of_forall fun y hy z hz => by
      change ((χ₀ (𝒯.S.π z) * y.2 (𝒯.S.π z) : Cˣ) : C) = algebraMap _ _ ((Loc.algHom (fun _ => k) z * y.1.χ z : ℂ_[p]ˣ) : ℂ_[p])
      rw [Units.val_mul, Units.val_mul, map_mul, unit z hz, hy z hz])
  let Φ : GL (Fin 1) u.K → Loc.Weight.End u.K .one ℂ_[p] := (Vec.cpt u.K 1).indicator 1
  have cc : Loc.IsCc Φ := ⟨((LocallyConstant.const _ 1).indicator Vec.RationalInterpolation.isClopen_cpt).isLocallyConstant,
    (Vec.RationalInterpolation.isCompact_cpt (K := u.K) (N := 1)).of_isClosed_subset (isClosed_tsupport _) (closure_minimal (Function.support_subset_iff'.2 fun g hg => Set.indicator_of_notMem hg _) Vec.RationalInterpolation.isClopen_cpt.isClosed)⟩
  have eq : ∀ g, Vec.coef .one Φ g = (Vec.cpt u.K 1).indicator 1 g := fun g => by
    have sh : Loc.Weight.one.shift = 0 := by simp [Loc.Weight.shift, Loc.Weight.one]
    have ρ1 : ∀ x : Matrix (Fin 1) (Fin 1) ℂ_[p], Loc.Weight.one.ρ x = (1 : Matrix Loc.Weight.one.d Loc.Weight.one.d ℂ_[p]) := fun x => Matrix.map_one _ (map_zero _) (map_one _)
    have r1 : ∀ x : GL (Fin 1) ℂ_[p], Loc.Weight.one.rep x = 1 := fun x => by
      change ((x.det ^ Loc.Weight.one.shift : ℂ_[p]ˣ) : ℂ_[p]) • Loc.Weight.one.ρ (R := ℂ_[p]) (x : Matrix (Fin 1) (Fin 1) ℂ_[p]) = 1
      rw [sh, ρ1, zpow_zero, Units.val_one, one_smul]
    have l1 : ∀ x : GL (Fin 1) u.K, Loc.Weight.one.loc (R := ℂ_[p]) 1 x = 1 := fun x => by
      change ((1 : ℂ_[p]ˣ) : ℂ_[p]) • Loc.Weight.one.tens (fun σ : Emb p u.K => Loc.Weight.one.rep (Matrix.GeneralLinearGroup.map (Loc.embIn ℂ_[p] σ) x)) = 1
      simp only [r1, Units.val_one, one_smul, ← Pi.one_def, map_one]
    rw [Vec.coef, l1, mul_one]
    by_cases hg : g ∈ Vec.cpt u.K 1 <;> simp [Φ, hg, Matrix.trace_one, show Fintype.card Loc.Weight.one.d = 1 from Fintype.card_unit]
  have cen : ∀ (z : (Z2 p)ˣ) g, ((1 : (Z2 p)ˣ →* ℂ_[p]ˣ) z : ℂ_[p]) • Φ (Vec.cen 1 M z * g) = Φ g := fun z g => by
    have : Vec.cen 1 M z * g ∈ Vec.cpt u.K 1 ↔ g ∈ Vec.cpt u.K 1 := (Vec.OverconvergentVectorExistence.compactSubgroupGL u.K 1).mul_mem_cancel_left (Vec.GroupRingFactorisation.cen_mem M z)
    by_cases hg : g ∈ Vec.cpt u.K 1 <;> simp [Φ, hg, this]
  obtain ⟨c, ⟨m₀, o⟩, -⟩ := (Vv.isVectors 𝒯.S (𝕆 R)).null t φ
  have val := mvT.eventually ((Vv.isVectors 𝒯.S (𝕆 R)).value t φ C ι pt.point pt.z2 1 Unit 1 (fun _ => Φ) (fun _ => cc) (fun _ => cen)
    fun g => by by_cases hg : g ∈ Vec.cpt u.K 1 <;> simp [hφ, eq, hg, Algebra.smul_def])
  have L : ∀ χ : (u.K)ˣ →ₜ* ℂ_[p]ˣ, (fun g : GL (Fin 1) u.K => (χ g.det : ℂ_[p])⁻¹ • (ι ∘ An.ref (𝕆 R) ![k]) g) =
      algebraMapCLM ℂ_[p] C ∘ fun g => ((Loc.algHom (fun _ => k) * χ : (u.K)ˣ →ₜ* ℂ_[p]ˣ) g.det : ℂ_[p])⁻¹ • Vec.coef .one Φ g := by
    intro χ; funext g
    have iw : ∀ g, g ∈ An.iwahoriSubgroup₈ u.K 1 ↔ g ∈ Vec.cpt u.K 1 := fun g =>
      ⟨fun h => (Subgroup.closure_le (K := Vec.OverconvergentVectorExistence.compactSubgroupGL u.K 1)).2 (fun x hx => hx.1) h, fun h => Subgroup.subset_closure ⟨h, fun i j hij => by omega⟩⟩
    show _ • ι (An.ref (𝕆 R) ![k] g) = _
    simp only [An.ref, iw, Function.comp_apply, eq]
    by_cases hg : g ∈ Vec.cpt u.K 1
    · have nd : ‖((g⁻¹).det : u.K)‖ = 1 := by
        rw [map_inv, Units.val_inv_eq_inv_val, norm_inv, hg.2, inv_one]
      simp only [hg, if_true, Set.indicator_of_mem, pt.z2, algebraMapCLM_apply]
      simp
      have d1 : (g.det : u.K) = g.1 0 0 := Matrix.det_fin_one _
      have n1 : ‖(g.1 0 0)⁻¹‖ = 1 := by rw [← d1, norm_inv, hg.2, inv_one]
      rw [show ((An.cycPow k ((g.1 0 0)⁻¹) : PadicAlgCl p) : ℂ_[p]) = An.ClassicalWeights.NormToPadicComplex (((g.1 0 0)⁻¹) ^ k) from An.ClassicalWeights.inc_cycPow n1 k,
        An.ClassicalWeights.algHom_const_eq_norm_zpow, d1, inv_zpow, map_inv₀, map_inv₀, Algebra.smul_def, map_inv₀]
    · simp [hg]
  have base : 𝒯.far 𝔈 t C m ≤ 𝒯.S.far 𝔈 C := inf_le_left.trans inf_le_left
  filter_upwards [base val, base (Filter.Eventually.filter_mono inf_le_left ((Filter.Eventually.prod_inl
      (Vec.eventually_far.2 fun _ => ⟨0, fun _ _ h => h.isAlg⟩ : ∀ᶠ x in Vec.far 𝔈 u.K, Loc.IsAlg x.χ) _))),
    base (Filter.Eventually.filter_mono inf_le_left ((𝒯.E.val_twist_uniform pt.point δ hh χ₀ (fun g => (h₀ g).symm) c).prod_inr _)),
    (inf_le_right : 𝒯.far 𝔈 t C m ≤ _) (mem_principal_self _)] with y hv ha ht hy α
  obtain ⟨-, hm, hc⟩ := hy
  have wts : ∀ σ ∈ cmType u.K t, 2 ≤ Loc.integerWeights (Loc.algHom (fun _ => k) * y.1.χ) σ := fun σ hσ => by
    have e := ArtinSoluble.L.wt_map y.1.χ (algebraMap ℂ_[p] C) (continuous_algebraMap _ _)
      (fun a => (IsScalarTower.algebraMap_apply (PadicAlgCl p) ℂ_[p] C a).symm) (η := fun z => y.2 (𝒯.S.π z)) hc σ
    have e' : ArtinSoluble.L.wt y.1.χ σ = (m σ : ℂ_[p]) := (algebraMap ℂ_[p] C).injective (by rw [← e, map_intCast]; exact hm σ hσ)
    have := hi σ hσ 0
    rw [(alg.1.mul ha).2, Pi.add_apply, alg.2, Loc.integerWeights_eq_of_wt_eq e']
    simp at this ⊢; omega
  have pos : M.PosOn t .one (Loc.algHom (fun _ => k) * y.1.χ) := ⟨(alg.1.mul ha).1, fun i => by
    have := wts (M.emb (t, i)) (by simp [cmType])
    simp [Loc.Weight.one]; omega⟩
  obtain ⟨⟨_, _, d⟩, te⟩ := An.ClassicalWeights.T1.coef (F := M) (s := t) (y := ⟨y.1.n, y.1.η, Loc.algHom (fun _ => k) * y.1.χ⟩) (alg.1.mul ha).1
    (fun σ hσ => by have := wts σ hσ; simp [Loc.Weight.one]; omega) cc α
  rw [ht m₀ _ (o α), ← Algebra.smul_def, ← hv pos α, Fintype.sum_unique, ← te, Pi.one_apply, ← Algebra.algebraMap_eq_smul_one]
  simp only [An.tn, L]
  exact An.tt_map M d _ _

end ArtinAllFieldsProofs.RankOneLaplace
