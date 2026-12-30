import Mathlib
import Gln.AnabelianGeometry.Foundations.RigidGeometry.SubstitutionOnClasses.Main
import Gln.AnabelianGeometry.Foundations.RigidGeometry.SemilinearSubstitution.Statement
noncomputable section
open Classical Filter Topology
set_option linter.unusedSectionVars false
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf Ac OnK PicardTorsionBasis)
section U5SE
variable {r : ℕ} {S K O : Type} [NormedField S] [IsUltrametricDist S] [CompleteSpace S] [NormedCommRing K]
  [NormedCommRing O] {D : PolarGapData r O}

theorem coeff_subst_point (L : Lr r S K) (ζ : K →+* K) (π : Equiv.Perm (Fin (r + 1))) (U : Kˣ) (φ : S →+* S)
    (hz : ∀ x d m, HasSum (fun n : ℤ => φ (L.co x (π d) n) * L.co ((U ^ n : Kˣ) : K) d m) (L.co (ζ x) d m))
    (j : Fin (r + 1)) (w : S) (d : Fin (r + 1)) :
    L.co (ζ (L.pt j w)) d = if π d = j then L.co (1 - L.c (φ w) * ((U⁻¹ : Kˣ) : K)) d else L.co 1 d := by
  funext m
  refine (hz _ d m).unique ?_
  have hs : ∀ n ∉ ({0, -1} : Finset ℤ), φ (L.co (L.pt j w) (π d) n) * L.co ((U ^ n : Kˣ) : K) d m = 0 := by
    intro n hn
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
    by_cases h : π d = j
    · rw [h, co_pt_eq, laurentCoeff_one₂, if_neg hn.1, if_neg hn.2, sub_zero, map_zero, zero_mul]
    · rw [co_pt_ne L j w h, laurentCoeff_one₂, if_neg hn.1, map_zero, zero_mul]
  rw [show (if π d = j then L.co (1 - L.c (φ w) * ((U⁻¹ : Kˣ) : K)) d else L.co 1 d) m =
      ∑ n ∈ ({0, -1} : Finset ℤ), φ (L.co (L.pt j w) (π d) n) * L.co ((U ^ n : Kˣ) : K) d m from ?_]
  · exact hasSum_sum_of_ne_finset_zero hs
  rw [Finset.sum_pair (by norm_num), zpow_zero, zpow_neg_one]
  by_cases h : π d = j
  · rw [if_pos h, h, co_pt_eq, co_pt_eq, map_sub, Pi.sub_apply, Pi.sub_apply, coeff_const_mul_pointClass]
    simp [laurentCoeff_one₂]
    ring
  · rw [if_neg h, co_pt_ne L j w h]
    simp [laurentCoeff_one₂]

theorem class_substitution_pt_eq_sub (C : PolarGapLaurentChart D S K) (ζ : K →+* K) (π : Equiv.Perm (Fin (r + 1))) (U : Kˣ) (φ : S →+* S)
    (hz : ∀ x d m, HasSum (fun n : ℤ => φ (C.co x (π d) n) * C.co ((U ^ n : Kˣ) : K) d m) (C.co (ζ x) d m))
    {i j : Fin (r + 1)} (hij : π i = j) (hu : ∀ m, ‖C.co (U : K) i m‖ ≤ 1) (hU : ∀ m, m < 0 → C.co (U : K) i m = 0)
    (h0 : ‖C.co (U : K) i 0‖ < 1) (h1 : ‖C.co (U : K) i 1‖ = 1) {x y w : S} (hx : ‖x‖ < 1) (hy : ‖y‖ < 1)
    (hw : ‖w‖ < 1) (hwx : φ w = C.ev (U : K) i x) (hy0 : C.ev (U : K) i y = 0) :
    C.toCe.cl (ζ (C.pt j w)) = C.toCe.cl (C.pt i x) - C.toCe.cl (C.pt i y) := by
  have hGA : ζ (C.pt j w) * (C.pt i y * DividedDifferenceSeries C.toLr U i y) = C.pt i x * DividedDifferenceSeries C.toLr U i x := by
    apply laurentCoeff_injective₂ C.toLr
    funext d
    by_cases hd : d = i
    · rw [hd]
      have hG : C.co (ζ (C.pt j w)) i = C.co (1 - C.c (C.ev (U : K) i x) * ((U⁻¹ : Kˣ) : K)) i := by
        rw [coeff_subst_point C.toLr ζ π U φ hz j _ i, if_pos hij, hwx]
      have hA : C.co (C.pt i y * DividedDifferenceSeries C.toLr U i y) i = C.co ((LaurentParameterInv C.toLr : K) * (U : K)) i := by
        rw [coeff_point_mul_dividedDifferenceSeries_self C.toLr hu hU hy, hy0, map_zero, sub_zero]
      rw [laurentCoeff_mul_congr_on_disc C.toLr i hG hA, coeff_point_mul_dividedDifferenceSeries_self C.toLr hu hU hx]
      have hUU : ((U⁻¹ : Kˣ) : K) * (U : K) = 1 := Units.inv_mul U
      have hring : (1 - C.c (C.ev (U : K) i x) * ((U⁻¹ : Kˣ) : K)) * ((LaurentParameterInv C.toLr : K) * (U : K)) =
          (LaurentParameterInv C.toLr : K) * ((U : K) - C.c (C.ev (U : K) i x)) := by
        linear_combination (-(C.c (C.ev (U : K) i x)) * (LaurentParameterInv C.toLr : K)) * hUU
      rw [hring]
    · have hπ : π d ≠ j := fun h => hd (π.injective (h.trans hij.symm))
      have hG : C.co (ζ (C.pt j w)) d = C.co 1 d := by
        rw [coeff_subst_point C.toLr ζ π U φ hz j _ d, if_neg hπ]
      rw [laurentCoeff_mul_congr_on_disc C.toLr d hG (coeff_point_mul_dividedDifferenceSeries_of_ne C.toLr hu hy hd), one_mul, coeff_point_mul_dividedDifferenceSeries_of_ne C.toLr hu hx hd]
  have hux : IsUnit (C.pt i x) := principalUnit_isUnit C.toCe (principalUnit_point_of_norm_lt_one C.toLr i hx)
  have huy : IsUnit (C.pt i y) := principalUnit_isUnit C.toCe (principalUnit_point_of_norm_lt_one C.toLr i hy)
  obtain ⟨hVx, hVy, hV⟩ := cl_V C hu h1 hx hy
  have hG : IsUnit (ζ (C.pt j w)) := (principalUnit_isUnit C.toCe (principalUnit_point_of_norm_lt_one C.toLr j hw)).map ζ
  have h := congrArg C.toCe.cl hGA
  rw [unitClass_mul C.toCe hG (huy.mul hVy), unitClass_mul C.toCe huy hVy, unitClass_mul C.toCe hux hVx, hV,
    ← add_assoc] at h
  exact eq_sub_of_add_eq (add_right_cancel h)

end U5SE

section U5SF
variable {r : ℕ} {S K : Type} [NormedField S] [IsUltrametricDist S] [CompleteSpace S] [NormedCommRing K] (L : Lr r S K)

theorem substitution_regular_and_const_coeff_le (ζ : K →+* K) (π : Equiv.Perm (Fin (r + 1))) (U : Kˣ) (φ : S →+* S) (hφ : ∀ z, ‖φ z‖ = ‖z‖)
    (hz : ∀ x d m, HasSum (fun n : ℤ => φ (L.co x (π d) n) * L.co ((U ^ n : Kˣ) : K) d m) (L.co (ζ x) d m))
    {i : Fin (r + 1)} (hU : ∀ m, m < 0 → L.co (U : K) i m = 0) (h0 : ‖L.co (U : K) i 0‖ < 1)
    {x : K} (hx : ∀ n, n < 0 → L.co x (π i) n = 0) (hb : ∀ n, ‖L.co x (π i) n‖ ≤ 1) :
    (∀ m, m < 0 → L.co (ζ x) i m = 0) ∧ ‖L.co (ζ x) i 0 - φ (L.co x (π i) 0)‖ ≤ ‖L.co (U : K) i 0‖ := by
  refine ⟨fun m hm => ?_, ?_⟩
  · refine (hz x i m).unique ?_
    convert (hasSum_zero : HasSum (fun _ : ℤ => (0 : S)) 0) using 1
    funext n
    rcases lt_or_ge n 0 with hn | hn
    · rw [hx n hn, map_zero, zero_mul]
    · obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hn
      rw [val_units_zpow_natCast, (coeff_pow_neg_eq_zero_and_constCoeff_pow L hU k).1 m hm, mul_zero]
  · have h1 := (hz x i 0).sub (hasSum_ite_eq (0 : ℤ) (φ (L.co x (π i) 0)))
    refine norm_le_of_hasSum_of_forall_le₂ (norm_nonneg _) h1 (fun n => ?_)
    rcases lt_trichotomy n 0 with hn | hn | hn
    · rw [hx n hn, map_zero, zero_mul, if_neg hn.ne, sub_zero, norm_zero]; exact norm_nonneg _
    · subst hn
      rw [if_pos rfl, zpow_zero, Units.val_one, laurentCoeff_one₂, if_pos rfl, mul_one, sub_self, norm_zero]
      exact norm_nonneg _
    · obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hn.le
      have hk : k ≠ 0 := by rintro rfl; exact lt_irrefl _ hn
      rw [if_neg hn.ne', sub_zero, val_units_zpow_natCast, (coeff_pow_neg_eq_zero_and_constCoeff_pow L hU k).2, norm_mul, norm_pow, hφ]
      calc ‖L.co x (π i) k‖ * ‖L.co (U : K) i 0‖ ^ k ≤ 1 * ‖L.co (U : K) i 0‖ ^ k :=
            mul_le_mul_of_nonneg_right (hb _) (pow_nonneg (norm_nonneg _) _)
        _ ≤ ‖L.co (U : K) i 0‖ := by rw [one_mul]; exact pow_le_of_le_one (norm_nonneg _) h0.le hk

end U5SF

section U5SG
variable {l : ℕ} [Fact l.Prime] {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F] {b : ConstantFieldWithResidueMap l Ω κ} {M : GaussModel b F}
  {k : FinitePadicSubfield l} {r : ℕ} {D : PolarGapData r (IntegerSubring₃ k)} {K : Type} [NormedCommRing K] {τ : Au l → ConstantPreservingAut₃ Ω F} {C : PolarGapLaurentChart D ℂ_[l] K}
  (X : ModelInDiscsAtInfinity M τ C)

theorem val_red_semilinear_image (s : ConstantPreservingAut₃ Ω F) (he : PreservesIntegralConstants b M.t s.σ) (j : Fin (r + 1)) (a : F) (c c' : b.O)
    (hcc : s.σ (algebraMap Ω F c.1) = algebraMap Ω F c'.1)
    (hv : Val (X.w j).2 (M.red (X.w j).1 a) (b.r c)) :
    Val (X.w (ImageDisc X he j)).2 (M.red (X.w (ImageDisc X he j)).1 (s.σ a)) (b.r c') := by
  obtain ⟨i, h, e'⟩ := imageDisc_spec X he j
  rw [e']
  show Val (DiscTransport M he (X.w j) i h).2 (M.red i (s.σ a)) (b.r c')
  rw [red_map_eq_componentResidueFieldEquiv M s.σ (X.w j).1 i h a]
  exact PadicSections.G.LtL_Tr_val (ComponentResidueFieldEquiv M s.σ (X.w j).1 i h) (X.w j).2.1 _
    (fun z => PadicSections.G.placeTransport_mem _ (exists_componentResidueFieldEquiv_symm_algebraMap M he (X.w j).1 i h) (X.w j).2 z) _ (b.r c) (b.r c')
    (componentResidueFieldEquiv_algebraMap_r M s.σ (X.w j).1 i h c c' hcc) hv

def SemilinearSubstitutionData (ζ : K →+* K) (π : Equiv.Perm (Fin (r + 1))) (U : Kˣ) (φ : ℂ_[l] →+* ℂ_[l]) : Prop :=
  (∀ j i, i < 0 → C.co (U : K) j i = 0) ∧ (∀ j, ‖C.co (U : K) j 0‖ < 1 ∧ ‖C.co (U : K) j 1‖ = 1) ∧
    (∀ j i, ‖C.co (U : K) j i‖ ≤ 1) ∧
    ∀ x j m, HasSum (fun n : ℤ => φ (C.co x (π j) n) * C.co ((U ^ n : Kˣ) : K) j m) (C.co (ζ x) j m)

theorem substPlace_pi (s : ConstantPreservingAut₃ Ω F) (g : Ω ≃+* Ω) (σ : Au l) (hs : OnK s g) (hg : ∀ c, b.j (g c) = σ (b.j c)) (hσ : Iso σ)
    (ht : s.σ M.t = M.t) (ζ : K →+* K)
    (hex : ∀ x, X.ex (s.σ x) = ζ (X.ex x)) (π : Equiv.Perm (Fin (r + 1))) (U : Kˣ)
    (hU : SemilinearSubstitutionData (C := C) ζ π U σ.toRingHom) (j : Fin (r + 1)) : π (ImageDisc X (preservesIntegralConstants_of_OnK_of_Iso hs hg hσ ht) j) = j := by
  have he := preservesIntegralConstants_of_OnK_of_Iso hs hg hσ ht
  have he' : PreservesIntegralConstants b M.t s.inv.σ := preservesIntegralConstants_symm he
  have hσn : ∀ z, ‖σ.toRingHom z‖ = ‖z‖ := fun z => hσ z
  have hsm : M.SameChartValues (X.w (π (ImageDisc X he j))) (X.w j) := by
    intro a ha
    have hIt : ∀ e, a ∈ IntegralOverChart b (M.ch (X.w e)) := fun e => by
      rw [chart_discCentre_eq_inv X e]; rw [chart_discCentre_eq_inv X] at ha; exact ha
    obtain ⟨c, -, hc⟩ := centrePlace_over_disc X (π (ImageDisc X he j)) a ha
    refine ⟨b.r c, hc, ?_⟩
    have hV : ∀ e, a ∈ M.V (X.w e).1 := fun e => mem_V_of_mem_integralOverChart M (X.w e) _ a (hIt e)
    have hreg : ∀ e, ∀ n, n < (0 : ℤ) → C.co (X.ex a) e n = 0 := fun e =>
      ((X.xp.2.2 a).2.2.2 e).2.1.1 (fun P hP => mem_place_of_mem_integralOverChart hP (hIt e))
    have hbd : ∀ e n, ‖C.co (X.ex a) e n‖ ≤ 1 := fun e => ((X.xp.2.2 a).2.2.2 e).1.1 (hV e)
    have hvd := ((((X.xp.2.2 a).2.2.2 (π (ImageDisc X he j))).2.2 (hV _) c).1 hc).1
    have hVs : s.σ a ∈ M.V (X.w (ImageDisc X he j)).1 := map_mem_valuationRing_imageDisc X he j a (hV j)
    obtain ⟨hA1, hA2⟩ := substitution_regular_and_const_coeff_le C.toLr ζ π U σ.toRingHom hσn hU.2.2.2 (hU.1 _) (hU.2.1 _).1 (hreg _) (hbd _)
    have hgc : g c.1 ∈ b.O := by rw [b.ok.2.2.1, hg, hσ]; exact (b.ok.2.2.1 c.1).1 c.2
    have hvs : Val (X.w (ImageDisc X he j)).2 (M.red _ (s.σ a)) (b.r ⟨g c.1, hgc⟩) := by
      refine ((((X.xp.2.2 (s.σ a)).2.2.2 (ImageDisc X he j)).2.2 hVs ⟨g c.1, hgc⟩).2 ⟨?_, fun n hn => ?_⟩)
      · rw [hex]
        have e1 : C.co (ζ (X.ex a)) (ImageDisc X he j) 0 - b.j (g c.1) =
            (C.co (ζ (X.ex a)) (ImageDisc X he j) 0 - σ.toRingHom (C.co (X.ex a) (π (ImageDisc X he j)) 0)) +
              σ.toRingHom (C.co (X.ex a) (π (ImageDisc X he j)) 0 - b.j c) := by
          rw [map_sub, hg]; ring_nf; rfl
        rw [e1]
        refine lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt (lt_of_le_of_lt hA2 (hU.2.1 _).1) ?_)
        rw [hσn]; exact hvd
      · rw [hex, hA1 n hn, norm_zero]; exact one_pos
    have hcc : s.inv.σ (algebraMap Ω F (g c.1)) = algebraMap Ω F c.1 := by
      show s.σ.symm _ = _
      rw [RingEquiv.symm_apply_eq, hs]
    have h2 := val_red_semilinear_image X s.inv he' (ImageDisc X he j) (s.σ a) ⟨g c.1, hgc⟩ c hcc hvs
    rw [imageDisc_inv_imageDisc X s he he' j] at h2
    have h3 : s.inv.σ (s.σ a) = a := s.σ.symm_apply_apply a
    rw [h3] at h2
    exact h2
  have := ((X.pl.2.2.2.2 (π (ImageDisc X he j))).1).1 (X.w j) hsm
  exact (X.pl.2.2.1 this).symm

end U5SG

section U5SH
variable {l : ℕ} [Fact l.Prime] {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F] {b : ConstantFieldWithResidueMap l Ω κ} {M : GaussModel b F}
  {k : FinitePadicSubfield l} {r : ℕ} {D : PolarGapData r (IntegerSubring₃ k)} {K : Type} [NormedCommRing K] {τ : Au l → ConstantPreservingAut₃ Ω F} {C : PolarGapLaurentChart D ℂ_[l] K}
  (X : ModelInDiscsAtInfinity M τ C)

theorem substDisc_tau (ζ : K →+* K) (π : Equiv.Perm (Fin (r + 1))) (U : Kˣ) (φ : ℂ_[l] →+* ℂ_[l])
    (hU : SemilinearSubstitutionData (C := C) ζ π U φ) {i j : Fin (r + 1)} (hij : π i = j) (x : K) (hx : C.co x j = Pi.single 1 1) :
    C.co (ζ x) i = C.co (U : K) i := by
  funext m
  refine (hU.2.2.2 x i m).unique ?_
  rw [hij, hx]
  rw [show C.co (U : K) i m = φ ((Pi.single (1 : ℤ) (1 : ℂ_[l]) : ℤ → ℂ_[l]) 1) * C.co ((U ^ (1 : ℤ) : Kˣ) : K) i m by simp]
  exact hasSum_single 1 (fun n hn => by simp [Pi.single_apply, hn])

theorem substDisc_push (s : ConstantPreservingAut₃ Ω F) (g : Ω ≃+* Ω) (σ : Au l) (hs : OnK s g) (hg : ∀ c, b.j (g c) = σ (b.j c))
    (hσ : Iso σ) (ht : s.σ M.t = M.t) (ζ : K →+* K)
    (hex : ∀ x, X.ex (s.σ x) = ζ (X.ex x)) (π : Equiv.Perm (Fin (r + 1))) (U : Kˣ)
    (hU : SemilinearSubstitutionData (C := C) ζ π U σ.toRingHom) (j : Fin (r + 1)) (z : Ω) (hz : ‖b.j z‖ < 1) :
    ∃ z' : Ω, ‖b.j z'‖ < 1 ∧ HPlace.push s (X.Q j z) = X.Q (ImageDisc X (preservesIntegralConstants_of_OnK_of_Iso hs hg hσ ht) j) z' ∧
      C.ev (U : K) (ImageDisc X (preservesIntegralConstants_of_OnK_of_Iso hs hg hσ ht) j) (b.j z') = b.j (g z) := by
  have he := preservesIntegralConstants_of_OnK_of_Iso hs hg hσ ht
  have hpi : π (ImageDisc X he j) = j := substPlace_pi X s g σ hs hg hσ ht ζ hex π U hU j
  obtain ⟨hQov, hQval⟩ := ((X.pt j z hz).1 (X.Q j z)).1 rfl
  have hOv : M.PlaceReducesTo₂ (HPlace.push s (X.Q j z)) (X.w (ImageDisc X he j)) := push_place_over_imageDisc X s he j _ hQov
  have hta : X.ta (ImageDisc X he j) ∈ IntegralOverChart b (M.ch (X.w (ImageDisc X he j))) := by
    rw [chart_discCentre_eq_inv X]; exact (X.pl.2.2.2.2 _).2.1
  obtain ⟨c, hVc, hvc⟩ := hOv _ hta
  have hc1 : ‖b.j c‖ < 1 := by
    have := ((((X.xp.2.2 (X.ta (ImageDisc X he j))).2.2.2 (ImageDisc X he j)).2.2 (discParameter_mem_valuationRing X _) c).1 hvc).1
    rwa [coeff_expansion_discParameter X, Pi.single_eq_of_ne (by norm_num : (0 : ℤ) ≠ 1), zero_sub, norm_neg] at this
  have hPQ : HPlace.push s (X.Q j z) = X.Q (ImageDisc X he j) c := ((X.pt _ c hc1).1 _).2 ⟨hOv, hVc⟩
  refine ⟨c, hc1, hPQ, ?_⟩
  have hv2 : Val (HPlace.push s (X.Q j z)) (s.σ (X.ta j)) (g z) :=
    PadicSections.G.LtL_Tr_val s.σ (X.Q j z).1 (HPlace.push s (X.Q j z)).1 (fun _ => Iff.rfl) (X.ta j) z (g z)
      (hs z) hQval
  rw [hPQ] at hv2
  have hco : C.co (X.ex (s.σ (X.ta j))) (ImageDisc X he j) = C.co (U : K) (ImageDisc X he j) := by
    rw [hex]; exact substDisc_tau ζ π U _ hU hpi _ (coeff_expansion_discParameter X j)
  have hreg : ∀ n, n < (0 : ℤ) → C.co (X.ex (s.σ (X.ta j))) (ImageDisc X he j) n = 0 := fun n hn => by
    rw [hco]; exact hU.1 _ _ hn
  have hval := (X.pt _ c hc1).2.2.1 (s.σ (X.ta j)) (g z) hreg hv2
  rw [hval]
  simp only [Lr.ev, hco]

end U5SH

section U5SI
variable {l : ℕ} [Fact l.Prime] {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F] {b : ConstantFieldWithResidueMap l Ω κ} {M : GaussModel b F}
  {k : FinitePadicSubfield l} {r : ℕ} {D : PolarGapData r (IntegerSubring₃ k)} {K : Type} [NormedCommRing K] {τ : Au l → ConstantPreservingAut₃ Ω F} {C : PolarGapLaurentChart D ℂ_[l] K}
  (X : ModelInDiscsAtInfinity M τ C)

theorem substExt_gen (s : ConstantPreservingAut₃ Ω F) (g : Ω ≃+* Ω) (σ : Au l) (hs : OnK s g) (hg : ∀ c, b.j (g c) = σ (b.j c))
    (hσ : Iso σ) (ht : s.σ M.t = M.t) (ζ : K →+* K)
    (hex : ∀ x, X.ex (s.σ x) = ζ (X.ex x)) (π : Equiv.Perm (Fin (r + 1))) (U : Kˣ)
    (hU : SemilinearSubstitutionData (C := C) ζ π U σ.toRingHom)
    (ψ : C.toCe.Q →+ C.toCe.Q) (h1 : ∀ u, IsUnit u → ψ (C.toCe.cl u) = C.toCe.cl (ζ u))
    (j : Fin (r + 1)) (z : Ω) (hz : ‖b.j z‖ < 1) (h : df (X.Q j z) (X.Q j 0) ∈ M.SameDiscClasses)
    (h' : Pic.push s (df (X.Q j z) (X.Q j 0)) ∈ M.SameDiscClasses) :
    ψ (X.io ⟨_, h⟩) = X.io ⟨_, h'⟩ := by
  have h00 : ‖b.j 0‖ < 1 := by rw [map_zero, norm_zero]; exact one_pos
  obtain ⟨z1, hz1, hP1, he1⟩ := substDisc_push X s g σ hs hg hσ ht ζ hex π U hU j z hz
  obtain ⟨z0, hz0, hP0, he0⟩ := substDisc_push X s g σ hs hg hσ ht ζ hex π U hU j 0 h00
  have hpi := substPlace_pi X s g σ hs hg hσ ht ζ hex π U hU j
  have hg1 : df (X.Q (ImageDisc X (preservesIntegralConstants_of_OnK_of_Iso hs hg hσ ht) j) z1) (X.Q (ImageDisc X (preservesIntegralConstants_of_OnK_of_Iso hs hg hσ ht) j) 0) ∈ M.SameDiscClasses := by
    rw [X.cls.2]; exact AddSubgroup.subset_closure ⟨_, z1, hz1, rfl⟩
  have hg0 : df (X.Q (ImageDisc X (preservesIntegralConstants_of_OnK_of_Iso hs hg hσ ht) j) z0) (X.Q (ImageDisc X (preservesIntegralConstants_of_OnK_of_Iso hs hg hσ ht) j) 0) ∈ M.SameDiscClasses := by
    rw [X.cls.2]; exact AddSubgroup.subset_closure ⟨_, z0, hz0, rfl⟩
  have hsub : (⟨_, h'⟩ : M.SameDiscClasses) = ⟨_, hg1⟩ - ⟨_, hg0⟩ := by
    apply Subtype.ext
    rw [AddSubgroup.coe_sub]
    show Pic.push s (df (X.Q j z) (X.Q j 0)) = _
    rw [push_df, hP1, hP0, placeDifference_eq_sub _ _ (X.Q (ImageDisc X (preservesIntegralConstants_of_OnK_of_Iso hs hg hσ ht) j) 0)]
  have hunit : IsUnit (C.pt j (b.j z)) := principalUnit_isUnit C.toCe (principalUnit_point_of_norm_lt_one C.toLr j hz)
  rw [hsub, map_sub, (X.pt _ z1 hz1).2.2.2 hg1, (X.pt _ z0 hz0).2.2.2 hg0, (X.pt j z hz).2.2.2 h, h1 _ hunit]
  refine class_substitution_pt_eq_sub C ζ π U σ.toRingHom hU.2.2.2 hpi (hU.2.2.1 _) (hU.1 _) (hU.2.1 _).1 (hU.2.1 _).2 hz1 hz0 hz ?_ ?_
  · rw [he1]; exact (hg z).symm
  · rw [he0, map_zero, map_zero]

theorem io_semilinearSubstitution (s : ConstantPreservingAut₃ Ω F) (g : Ω ≃+* Ω) (σ : Au l) (hs : OnK s g) (hg : ∀ c, b.j (g c) = σ (b.j c))
    (hσ : Iso σ) (ht : s.σ M.t = M.t) (ζ : K →+* K)
    (hex : ∀ x, X.ex (s.σ x) = ζ (X.ex x)) (π : Equiv.Perm (Fin (r + 1))) (U : Kˣ)
    (hU : SemilinearSubstitutionData (C := C) ζ π U σ.toRingHom)
    (ψ : C.toCe.Q →+ C.toCe.Q) (h1 : ∀ u, IsUnit u → ψ (C.toCe.cl u) = C.toCe.cl (ζ u)) (x : M.SameDiscClasses) :
    ψ (X.io x) = X.io (PicPushRestrict s (preservesIntegralConstants_of_OnK_of_Iso hs hg hσ ht) x) := by
  obtain ⟨x, hx⟩ := x
  have hx' := hx
  rw [X.cls.2] at hx'
  refine AddSubgroup.closure_induction
    (p := fun y _ => ∀ hy : y ∈ M.SameDiscClasses, ψ (X.io ⟨y, hy⟩) = X.io (PicPushRestrict s (preservesIntegralConstants_of_OnK_of_Iso hs hg hσ ht) ⟨y, hy⟩))
    ?_ ?_ ?_ ?_ hx' hx
  · rintro _ ⟨j, z, hz, rfl⟩ hy
    exact substExt_gen X s g σ hs hg hσ ht ζ hex π U hU ψ h1 j z hz hy _
  · intro hy
    rw [show (⟨0, hy⟩ : M.SameDiscClasses) = 0 from rfl]
    simp only [map_zero]
  · intro a c ha hc iha ihc hy
    have haP : a ∈ M.SameDiscClasses := by rw [X.cls.2]; exact ha
    have hcP : c ∈ M.SameDiscClasses := by rw [X.cls.2]; exact hc
    rw [show (⟨a + c, hy⟩ : M.SameDiscClasses) = ⟨a, haP⟩ + ⟨c, hcP⟩ from rfl]
    simp only [map_add]
    rw [iha haP, ihc hcP]
  · intro a ha iha hy
    have haP : a ∈ M.SameDiscClasses := by rw [X.cls.2]; exact ha
    rw [show (⟨-a, hy⟩ : M.SameDiscClasses) = -⟨a, haP⟩ from rfl]
    simp only [map_neg]
    rw [iha haP]

end U5SI

theorem U5s_of (hN4 : N4) : U5s := by
  intro l r f _ k ρ R Ω κ F _ _ _ _ _ P b M τ S X s g σ ζ hs hg hσ ht hz hmo _
  obtain ⟨π, U, hU0, h01, hle, hf⟩ := hz.2.2.2.2.2.1
  have hU : SemilinearSubstitutionData (C := S.C) ζ.toRingHom π U σ.toRingHom := ⟨hU0, h01, hle, hf⟩
  obtain ⟨ψ, s', h1, h2, h3⟩ := exists_induced_map_on_classes hN4 S ζ hmo
  refine ⟨s', levelComponent_eq_unitClass_map S ζ ψ s' h1 h3, ?_, ⟨1 / 2, by norm_num, 1 / 2, by norm_num, fun x n hx => ?_⟩⟩
  · intro y z hyz n
    obtain ⟨h, hzn⟩ := hyz n
    refine ⟨semilinearAutPreservesPicSubgroup_holds l Ω κ F b M s (preservesIntegralConstants_of_OnK_of_Iso hs hg hσ ht).1 ht _ h, ?_⟩
    rw [h3 z n, hzn]
    exact io_semilinearSubstitution X s g σ hs hg hσ ht ζ.toRingHom hz.1 π U hU ψ h1 ⟨y n, h⟩
  · show S.at (s' x) n ∈ S.C.toCe.G (1 / 2)
    rw [h3]; exact h2 _ _ hx

end PadicSections.G.LocalCurveModels
