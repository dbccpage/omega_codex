import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.TateZetaIntegral.ProductIntegral
import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.TateZetaIntegral.LocalGammaFactor
import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.TateZetaIntegral.LocalTestFunctions
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 800000
noncomputable section
open NumberField IsDedekindDomain Filter Topology
open scoped Classical
namespace ArtinAllFieldsLemmas.FiniteOrderTateZeta
open ArtinAllFieldsProofs.Z ArtinSoluble.Z.K

variable {K : Type} [Field K] [NumberField K] {p : ℕ} [Fact p.Prime] {ι : ℂ →+* ℂ_[p]} {S P : Set (ArtinAllFieldsProofs.Z.FinitePlaceType K)}
  {χ : ArtinAllFieldsProofs.Z.Gal K S →* ℂ_[p]ˣ} {k : (K →+* ℂ) → ℤ} {Uw : ∀ w : ArtinAllFieldsProofs.Z.FinitePlaceType K, Subgroup (GL (Fin 1) (w.adicCompletion K))}
  {U : Subgroup (ArtinGalois.Z.FiniteAdelicGeneralLinear₂ K 1)}

theorem selfDual_prod (F : Finset (ArtinAllFieldsProofs.Z.FinitePlaceType K)) :
    ArtinSoluble.X.Katz.selfDual (F : Set (ArtinAllFieldsProofs.Z.FinitePlaceType K)) = ∏ w ∈ F, ArtinSoluble.X.Katz.selfDual ({w} : Set (ArtinAllFieldsProofs.Z.FinitePlaceType K)) := by
  simp only [ArtinSoluble.X.Katz.selfDual, finprod_mem_singleton, finprod_mem_coe_finset]
  rw [Finset.prod_inv_distrib]
  congr 1
  induction F using Finset.induction_on with
  | empty => simp
  | @insert v F hv ih => rw [Finset.prod_insert hv, Finset.prod_insert hv, Real.sqrt_mul (pow_nonneg (Nat.cast_nonneg _) _), ih]

theorem psi_idem (F : Finset (ArtinAllFieldsProofs.Z.FinitePlaceType K)) (x : ArtinAllFieldsProofs.Z.FiniteAdeles₆ K) :
    psi K (-(idem (F : Set (ArtinAllFieldsProofs.Z.FinitePlaceType K)) * x)) = ∏ w ∈ F, localAdditiveCharacter w (-(x w)) := by
  have e : -(idem (F : Set (ArtinAllFieldsProofs.Z.FinitePlaceType K)) * x) = ∑ w ∈ F, single w (-(x w)) := Ad.ev_ext fun v => by
    show Ad.ev v _ = Ad.ev v _
    rw [map_neg, map_mul, Ad.ev_idem, map_sum]
    by_cases hv : v ∈ F
    · rw [if_pos (Finset.mem_coe.2 hv), one_mul, Finset.sum_eq_single v (fun b _ hb => ev_single_ne hb.symm _)
        (fun h => absurd hv h), ev_single_self]
      rfl
    · rw [if_neg (mt Finset.mem_coe.1 hv), zero_mul, neg_zero,
        Finset.sum_eq_zero fun b hb => ev_single_ne (fun e => hv (by rw [e]; exact hb)) _]
  rw [e]
  induction F using Finset.induction_on with
  | empty => simp
  | @insert v F hv _ => simp only [localAddChar_eq_psi_single]; exact map_sum_psi _ _
where
  map_sum_psi (G : Finset (ArtinAllFieldsProofs.Z.FinitePlaceType K)) (f : ArtinAllFieldsProofs.Z.FinitePlaceType K → ArtinAllFieldsProofs.Z.FiniteAdeles₆ K) : psi K (∑ w ∈ G, f w) = ∏ w ∈ G, psi K (f w) := by
    induction G using Finset.induction_on with
    | empty => simp
    | @insert v G hv ih => rw [Finset.sum_insert hv, Finset.prod_insert hv, AddChar.map_add_eq_mul, ih]

theorem fourier_testFunction_eq (hI : ArtinAllFieldsProofs.Z.X.HeadFourierInv) (D : Dat ι χ k (LocalDeterminantGroup Uw)) (hm : ∀ x, x ∈ U ↔ ∀ w, ArtinGalois.Z.cpt w x ∈ Uw w)
    (hP : P ⊆ S) (hne : P.Nonempty) (hp : ∀ w ∈ P, (p : 𝓞 K) ∈ w.asIdeal) (a : ArtinGalois.Z.FiniteAdelicGeneralLinear₂ K 1)
    (ha : ∀ w ∈ S, loc w (dt a) = 1) (l : Kˣ) :
    ArtinSoluble.X.Katz.ft P (ArtinAllFieldsProofs.Z.X.hA ι S P U a χ k) (ArtinGalois.Z.iK K 1 (ArtinAllFieldsProofs.Z.X.gl1 l)).val =
      if ∀ w, w ∉ S → Valued.v ((loc w (ArtinAllFieldsProofs.Z.X.principalIdele K l * (dt a)⁻¹) : (w.adicCompletion K)ˣ) : w.adicCompletion K) ≤ 1 then
        (D.C (dt a))⁻¹ * ∏ w ∈ D.fin.toFinset,
          (if w ∈ P then phi (LocalDeterminantGroup Uw w) (D.cW w) else fU (LocalDeterminantGroup Uw w) (D.cW w)⁻¹)
            ((loc w (ArtinAllFieldsProofs.Z.X.principalIdele K l * (dt a)⁻¹) : (w.adicCompletion K)ˣ) : w.adicCompletion K)
      else 0 := by
  set L := ArtinAllFieldsProofs.Z.X.principalIdele K l with hL
  let F := (D.fin.subset hP).toFinset
  have hF : (F : Set (ArtinAllFieldsProofs.Z.FinitePlaceType K)) = P := Set.Finite.coe_toFinset _
  have hFS : F ⊆ D.fin.toFinset := fun w hw => D.fin.mem_toFinset.2 (hP ((D.fin.subset hP).mem_toFinset.1 hw))
  have hmem : ∀ w, w ∈ F ↔ w ∈ P := fun w => (D.fin.subset hP).mem_toFinset
  have hgS : ∀ w ∈ S, loc w (L * (dt a)⁻¹) = loc w L := fun w hw => by rw [map_mul, map_inv, ha w hw, inv_one, mul_one]
  have hl : ∀ w, (ArtinGalois.Z.iK K 1 (ArtinAllFieldsProofs.Z.X.gl1 l)).val 0 0 w = (loc w L : w.adicCompletion K) := fun w => by rw [val_at, dt_iK_eq_principalIdele]
  let cond := ∀ w, w ∉ S → Valued.v ((loc w (L * (dt a)⁻¹) : (w.adicCompletion K)ˣ) : w.adicCompletion K) ≤ 1
  let K0 : ℂ := if cond then (D.C (dt a))⁻¹ * ∏ w ∈ D.fin.toFinset \ F, fU (LocalDeterminantGroup Uw w) (D.cW w)⁻¹ (loc w L : w.adicCompletion K) else 0
  obtain ⟨w0, hw0⟩ := hne
  let g : ∀ w : ArtinAllFieldsProofs.Z.FinitePlaceType K, w.adicCompletion K → ℂ := fun w u =>
    (if w = w0 then K0 else 1) * (fU (LocalDeterminantGroup Uw w) (D.cW w) u * localAdditiveCharacter w (-(loc w L : w.adicCompletion K) * u))
  have hsch : ∀ w ∈ F, ArtinAllFieldsProofs.Z.IsLocalSchwartz w fun u => fU (LocalDeterminantGroup Uw w) (D.cW w) u * localAdditiveCharacter w (-(loc w L : w.adicCompletion K) * u) :=
    fun w hw => localSchwartz_mul_of_isLocallyConstant (schwartz_restrictedChar (D.isOpen w) (D.unit w) (D.isLocallyConstant_localComponent (hp w ((hmem w).1 hw)))) (isLocallyConstant_localAddChar_mul _)
  have hg : ∀ w ∈ F, ArtinAllFieldsProofs.Z.IsLocalSchwartz w (g w) := fun w hw => ⟨(hsch w hw).1.comp (_ * ·), (hsch w hw).2.mul_left⟩
  have hint : (ArtinSoluble.X.Katz.integralMatricesOff P).indicator (fun u => ArtinAllFieldsProofs.Z.X.hA ι S P U a χ k (ArtinSoluble.X.Katz.mix P u (ArtinGalois.Z.iK K 1 (ArtinAllFieldsProofs.Z.X.gl1 l)).val) *
      psi K (-(idem P * (u * (ArtinGalois.Z.iK K 1 (ArtinAllFieldsProofs.Z.X.gl1 l)).val).trace))) = prodFn F g := by
    funext u
    unfold prodFn
    rw [hF]
    refine congrFun (Set.indicator_congr fun u _ => ?_) u
    have hy : ∀ w, (ArtinSoluble.X.Katz.mix P u (ArtinGalois.Z.iK K 1 (ArtinAllFieldsProofs.Z.X.gl1 l)).val) 0 0 w =
        if w ∈ P then co w u else (loc w L : w.adicCompletion K) := fun w => by
      rw [ArtinAllFieldsLemmas.LinearFormBound.mix_at, hl]; rfl
    have hc : (∀ w, w ∉ S → Valued.v ((ArtinSoluble.X.Katz.mix P u (ArtinGalois.Z.iK K 1 (ArtinAllFieldsProofs.Z.X.gl1 l)).val) 0 0 w *
        ((loc w (dt a))⁻¹ : (w.adicCompletion K)ˣ)) ≤ 1) ↔ cond := forall₂_congr fun w hw => by
      rw [hy, if_neg fun h => hw (hP h), ← Units.val_mul, map_mul (loc w), map_inv (loc w)]
    rw [hA_eq D hm hP a ha, ← hF, psi_idem, hF]
    have hps : ∀ w, localAdditiveCharacter w (-((u * (ArtinGalois.Z.iK K 1 (ArtinAllFieldsProofs.Z.X.gl1 l)).val).trace w)) =
        localAdditiveCharacter w (-(loc w L : w.adicCompletion K) * co w u) := fun w => by
      rw [Matrix.trace_fin_one, mat_mul, hl, neg_mul, mul_comm]; rfl
    simp only [hps, g]
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_ite_eq', if_pos ((hmem w0).2 hw0)]
    by_cases h : cond
    · rw [if_pos (hc.2 h)]
      simp only [K0, if_pos h]
      rw [← Finset.prod_sdiff hFS]
      have e1 : ∀ w ∈ D.fin.toFinset \ F, hloc D P w ((ArtinSoluble.X.Katz.mix P u (ArtinGalois.Z.iK K 1 (ArtinAllFieldsProofs.Z.X.gl1 l)).val) 0 0 w) =
          fU (LocalDeterminantGroup Uw w) (D.cW w)⁻¹ (loc w L : w.adicCompletion K) := fun w hw => by
        have := fun h => (Finset.mem_sdiff.1 hw).2 ((hmem w).2 h)
        rw [hy, if_neg this, hloc, if_neg this]
      have e2 : ∀ w ∈ F, hloc D P w ((ArtinSoluble.X.Katz.mix P u (ArtinGalois.Z.iK K 1 (ArtinAllFieldsProofs.Z.X.gl1 l)).val) 0 0 w) =
          fU (LocalDeterminantGroup Uw w) (D.cW w) (co w u) := fun w hw => by
        rw [hy, if_pos ((hmem w).1 hw), hloc, if_pos ((hmem w).1 hw)]
      rw [Finset.prod_congr rfl e1, Finset.prod_congr rfl e2]
      ring
    · rw [if_neg (mt hc.1 h)]
      simp only [K0, if_neg h, zero_mul]
  unfold ArtinSoluble.X.Katz.ft
  rw [hint, mean_prod F hg, one_mul, pow_one, ← hF, selfDual_prod, Complex.ofReal_prod, hF, ← Finset.prod_mul_distrib]
  have hfac : ∀ w ∈ F, (ArtinSoluble.X.Katz.selfDual ({w} : Set (ArtinAllFieldsProofs.Z.FinitePlaceType K)) : ℂ) * mean w (g w) =
      (if w = w0 then K0 else 1) * phi (LocalDeterminantGroup Uw w) (D.cW w) (loc w L : w.adicCompletion K) := fun w hw => by
    simp only [g, mean_const_mul _ (hsch w hw)]
    rw [mul_left_comm]
    rfl
  rw [Finset.prod_congr rfl hfac, Finset.prod_mul_distrib, Finset.prod_ite_eq', if_pos ((hmem w0).2 hw0)]
  by_cases h : cond
  · rw [if_pos h]
    simp only [K0, if_pos h]
    rw [← Finset.prod_sdiff hFS, mul_assoc]
    congr 2
    · exact Finset.prod_congr rfl fun w hw => by
        rw [if_neg fun h => (Finset.mem_sdiff.1 hw).2 ((hmem w).2 h), hgS w (D.fin.mem_toFinset.1 (Finset.mem_sdiff.1 hw).1)]
    · exact Finset.prod_congr rfl fun w hw => by
        rw [if_pos ((hmem w).1 hw), hgS w (hP ((hmem w).1 hw))]
  · rw [if_neg h]
    simp only [K0, if_neg h, zero_mul]

end ArtinAllFieldsLemmas.FiniteOrderTateZeta
