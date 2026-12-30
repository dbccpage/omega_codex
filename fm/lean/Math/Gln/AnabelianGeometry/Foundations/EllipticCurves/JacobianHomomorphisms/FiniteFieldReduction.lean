import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.CurveModels.GenericPoint
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.BasicProperties
import Gln.AnabelianGeometry.Foundations.EllipticCurves.JacobianHomomorphisms.Correspondences
import Gln.AnabelianGeometry.Foundations.EllipticCurves.JacobianHomomorphisms.DescentOfConstants
import Gln.AnabelianGeometry.Foundations.EllipticCurves.JacobianHomomorphisms.FinitelyManyConstants
import Gln.AnabelianGeometry.Foundations.EllipticCurves.JacobianHomomorphisms.PowersOfAutomorphism
import Gln.AnabelianGeometry.Foundations.EllipticCurves.JacobianHomomorphisms.TwistedConstants
noncomputable section
open Classical
namespace PadicSections.G.FiniteFieldReductionIterates
open PadicSections.B PadicSections.G.LocalCurveModels PadicSections.G.JacobianFrobeniusFixedField PadicSections.G.JacobianDescentOfConstants PadicSections.G.JacobianFinitelyManyConstants PadicSections.G.FunctionFieldAutomorphismPowers PadicSections.G.AutomorphismOnCurvePoints PadicSections.G.JacobianTwistedConstants

theorem ringEquiv_pow_apply {F : Type} [Field F] (σ : F ≃+* F) (N : ℕ) (x : F) : (σ ^ N) x = σ^[N] x := by
  induction N generalizing x with
  | zero => rfl
  | succ N ih => rw [pow_succ]; change (σ ^ N) (σ x) = _; rw [ih, Function.iterate_succ_apply]

theorem iter_const {κ F : Type} [Field κ] [Field F] [Algebra κ F] (σ : F → F) (q : ℕ)
    (h : ∀ c, σ (algebraMap κ F c) = algebraMap κ F (c ^ q)) : ∀ (j : ℕ) (c : κ), σ^[j] (algebraMap κ F c) = algebraMap κ F (c ^ (q ^ j)) := by
  intro j
  induction j with
  | zero => intro c; simp
  | succ j ih => intro c; rw [Function.iterate_succ_apply', ih, h, ← pow_mul, ← pow_succ]

theorem iter_fix {F : Type} (σ : F → F) (x : F) (h : σ x = x) : ∀ j : ℕ, σ^[j] x = x := by
  intro j; induction j with
  | zero => rfl
  | succ j ih => rw [Function.iterate_succ_apply', ih, h]

theorem coords_fin {κ : Type} [Field κ] {a : κ} (P : Pt a) : ∃ C0 : Finset κ, ∀ x y, HasAffineCoordinates₂ P x y → x ∈ C0 ∧ y ∈ C0 := by
  cases P with
  | zero => exact ⟨∅, fun x y h => absurd rfl (co_ne_zero h)⟩
  | some x y h =>
    refine ⟨{x, y}, fun x' y' h' => ?_⟩
    obtain ⟨e1, e2⟩ := co_unique (⟨h, rfl⟩ : HasAffineCoordinates₂ (WeierstrassCurve.Affine.Point.some x y h : Pt a) x y) h'
    subst e1; subst e2; simp


theorem finite_field_reduction_of_parts (hZK : ZarhinThetaJacobians.ZarhinJacobianStatement) (hKE : H.GenericPointStatement₄) (hTR : H.SupersingularPointTraceStatement) (hE2 : E2) (hE3 : E3) (hIz : H.PointMapFibreStatement) : H.FrobeniusPointsStatement := by
  intro l p f n _ κ F _ _ _ a ε s φ hX hpl hf hSs hFo hφ
  have hX' := hX
  obtain ⟨hl, hch, hac, hFb, -, hFF, -, -, -⟩ := hX'
  haveI := hac
  haveI := hch
  haveI : Fact l.Prime := ⟨hl⟩
  have hp : p.Prime := Fact.out
  have hBase : PadicSections.V.CurveBasicProperties.{0} := PadicSections.V.CBaseT_base
  have hOk : IsLegendreParameter a := hSs.1
  set κ0 : ℤ := ((ε : ℤ) * l) ^ f with hκ0
  obtain ⟨S, hS⟩ := hFF.1
  have hper : ∀ z : F, ∃ N > 0, (s.σ ^ N) z = z := fun z => (hFo.2 z).2
  choose Nz hNz0 hNz using hper
  set N := ∏ z ∈ S, Nz z with hN
  have hN0 : 0 < N := Finset.prod_pos fun z _ => hNz0 z
  have hsN : ∀ z ∈ S, s.σ^[N] z = z := by
    intro z hz
    obtain ⟨k, hk⟩ := Finset.dvd_prod_of_mem Nz hz
    rw [← hN] at hk
    rw [hk, Function.iterate_mul]
    apply iter_fix
    rw [← ringEquiv_pow_apply]; exact hNz z
  set t := powAut s N
  set eT := 2 * f * N
  have heT : 0 < eT := by positivity
  have hsc : ∀ c, s.σ (algebraMap κ F c) = algebraMap κ F (c ^ (l ^ (2 * f))) := hFo.1
  have htc : ∀ c, t.σ (algebraMap κ F c) = algebraMap κ F (c ^ (l ^ eT)) := by
    intro c
    rw [powAut_apply, iter_const s.σ _ hsc N c, ← pow_mul]
  have htS : ∀ z ∈ S, t.σ z = z := fun z hz => by rw [powAut_apply]; exact hsN z hz
  have hFbz : ∀ x : κ, IsIntegral ℤ x := hFb
  obtain ⟨hKf, htF₀⟩ := descent hl heT hFbz t htc S htS hS
  set K := fixF (κ := κ) hl eT
  set F₀ := Subfield.closure (Set.range (ZarhinThetaJacobians.cK (k := κ) : K → F) ∪ (S : Set F))
  obtain ⟨⟨L, _, _, u0, hGn⟩, hKE2⟩ := hKE κ a hOk
  obtain ⟨hNc, hbij, hPb, hUP⟩ := hKE2 L u0 hGn
  obtain ⟨hFL, X, Y, hCo, hgen⟩ := hGn
  have hXc : X ∉ Set.range (algebraMap κ L) := by
    rintro ⟨c, hc⟩
    obtain ⟨hns, hu⟩ := id hCo
    have heq := (PadicSections.G.LegendreNegation.legendre_nonsingular_iff _ _ _).1 hns
    have hYint : IsIntegral κ Y := by
      refine ⟨Polynomial.X ^ 2 - Polynomial.C (c * (c - 1) * (c - a)), ?_, ?_⟩
      · exact Polynomial.monic_X_pow_sub_C _ (by norm_num)
      · rw [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C, heq.1, ← hc]
        simp only [map_mul, map_sub, map_one]; ring
    obtain ⟨d, hd⟩ := hFL.2.2 Y hYint.isAlgebraic
    apply hNc
    have hns0 : (LegendreAffineCurve a).Nonsingular c d := by
      rw [PadicSections.G.LegendreNegation.legendre_nonsingular_iff] at hns ⊢
      rw [← hc, ← hd] at hns
      obtain ⟨h1, h2⟩ := hns
      refine ⟨(algebraMap κ L).injective (by simpa using h1), ?_⟩
      rcases h2 with h2 | h2
      · left; intro h3; apply h2
        have := congrArg (algebraMap κ L) h3
        simp only [map_sub, map_mul, map_add, map_pow, map_one, map_zero, map_ofNat] at this
        exact this
      · right; intro h3; apply h2
        have := congrArg (algebraMap κ L) h3
        simp only [map_neg] at this
        exact this
    refine ⟨WeierstrassCurve.Affine.Point.some c d hns0, ?_⟩
    exact im_eq _ _ (fun _ _ _ h1 h2 => h1.symm.trans h2) ⟨hns0, rfl⟩ hCo hc hd
  obtain ⟨hPuL, -, -⟩ := hE2 κ L a hFL hOk u0
  obtain ⟨-, hPl, -, -⟩ := hE3 κ L a hFL hOk u0 hNc
  set eV := Equiv.ofBijective _ hbij
  have hvQ : ∀ P, vp a u0 (eV.symm P) = P := fun P => eV.apply_symm_apply P
  have hPb' : ∀ P, IsPointPullback a u0 P (Finsupp.single (eV.symm P) 1) := fun P => by
    have h := hPb (eV.symm P); rwa [hvQ] at h
  have hplf : ∀ P, pl a u0 P = QuotientAddGroup.mk (Finsupp.single (eV.symm P) 1 - Finsupp.single (eV.symm 0) 1) :=
    fun P => hPl P _ _ (hPb' P) (hPb' 0)
  have hpupl : ∀ P, pu a u0 (pl a u0 P) = P := by
    intro P
    rw [hplf, QuotientAddGroup.mk_sub, map_sub, hPuL, hPuL, hvQ, hvQ, sub_zero]
  have haK : a ∈ K := by
    rw [mem_fixF]
    have h2 : a ^ (l ^ 2) = a := hSs.2.1
    have := pow_iter h2 (f * N)
    rwa [← pow_mul, ← mul_assoc] at this
  have hKfL := kf_L K haK u0 X Y hUP hCo hXc hgen
  set L₀ := Subfield.closure (Set.range (ZarhinThetaJacobians.cK (k := κ) : K → L) ∪ ({X, Y} : Set L))
  haveI : Finite K := fixF_finite hl eT heT
  haveI : Fintype K := Fintype.ofFinite K
  haveI : CharP K l := ⟨fun x => by
    rw [← (algebraMap K κ).injective.eq_iff, map_natCast, map_zero]; exact CharP.cast_eq_zero_iff κ l x⟩
  haveI : IsAlgClosure K κ := ⟨hac, ⟨fun x => (hFbz x).tower_top.isAlgebraic⟩⟩
  have hKfg : ∃ s0 : Finset K, Subfield.closure (s0 : Set K) = ⊤ :=
    ⟨Finset.univ, by rw [Finset.coe_univ, Subfield.closure_univ]⟩
  have hprim : ∀ x : AddCommGroup.primaryComponent (Pic κ F) p,
      Pic.push s x.1 ∈ AddCommGroup.primaryComponent (Pic κ F) p := by
    intro x
    obtain ⟨k, hk⟩ := x.2
    exact ⟨k, by rw [← map_nsmul, hk, map_zero]⟩
  have hiter : ∀ (m : ℕ) (x y : AddCommGroup.primaryComponent (Pic κ F) p), y.1 = (Pic.push s)^[m] x.1 →
      φ y = κ0 ^ m • φ x := by
    intro m
    induction m with
    | zero => intro x y h; rw [pow_zero, one_zsmul]; congr 1; exact Subtype.ext h
    | succ m ih =>
      intro x y h
      have hz : (Pic.push s)^[m] x.1 ∈ AddCommGroup.primaryComponent (Pic κ F) p := by
        clear ih h y
        induction m with
        | zero => exact x.2
        | succ m ihm => rw [Function.iterate_succ_apply']; exact hprim ⟨_, ihm⟩
      rw [Function.iterate_succ_apply'] at h
      rw [hφ ⟨_, hz⟩ y h, ih x ⟨_, hz⟩ rfl, pow_succ', mul_zsmul]
  have htop : Subfield.closure (Set.range (algebraMap κ F) ∪ (F₀ : Set F)) = ⊤ := hKf.2.1
  choose zQ hzQ1 hzQ2 using fun Q : HPlace κ F => unique_pole hBase hFF Q
  choose CQ hCQ using fun Q : HPlace κ F => fin_consts F₀ htop (zQ Q)
  have hcompat : ∀ (d : κ ≃ₐ[K] κ) (s1 : ConstantPreservingAut₃ κ F) (s1' : ConstantPreservingAut₃ κ L), ZarhinThetaJacobians.FixesSubfieldActsOnConstants F₀ d s1 → ZarhinThetaJacobians.FixesSubfieldActsOnConstants L₀ d s1' →
      ∀ x y : AddCommGroup.primaryComponent (Pic κ F) p, y.1 = Pic.push s1 x.1 →
        ((pl a u0).comp φ) y = Pic.push s1' (((pl a u0).comp φ) x) := by
    intro d s1 s1' hAc hAc' x y hy
    obtain ⟨D, hD⟩ := QuotientAddGroup.mk_surjective x.1
    obtain ⟨C0, hC0⟩ := coords_fin (φ x)
    set C := D.support.biUnion CQ ∪ C0
    obtain ⟨j, hj⟩ := frob_pow hl hFbz eT heT d C
    set tj := powAut t j
    have htj : ∀ z, tj.σ z = t.σ^[j] z := fun z => powAut_apply t j z
    have hagree : ∀ z ∈ Subfield.closure ((F₀ : Set F) ∪ algebraMap κ F '' (C : Set κ)), s1.σ z = tj.σ z := by
      apply agree_closure s1.σ.toRingHom tj.σ.toRingHom
      rintro z (hz | ⟨c, hc, rfl⟩)
      · change s1.σ z = tj.σ z
        rw [hAc.1 z hz, htj, iter_fix _ _ (htF₀ z hz)]
      · change s1.σ (algebraMap κ F c) = tj.σ (algebraMap κ F c)
        rw [hAc.2, htj, iter_const t.σ _ htc j c, hj c hc]
    have hpushQ : ∀ Q ∈ D.support, HPlace.push s1 Q = HPlace.push tj Q := by
      intro Q hQ
      apply push_eq_of_agree Q (zQ Q) (hzQ1 Q) (hzQ2 Q)
      apply hagree
      have hsub : (CQ Q : Set κ) ⊆ C := by
        intro c hc; exact Finset.mem_union_left _ (Finset.mem_biUnion.2 ⟨Q, hQ, hc⟩)
      exact Subfield.closure_mono (Set.union_subset_union_right _ (Set.image_mono hsub)) (hCQ Q)
    have hpx : Pic.push s1 x.1 = (Pic.push s)^[N * j] x.1 := by
      rw [← hD, pic_push_congr s1 tj D hpushQ, pic_push_kpow_eq_iterate, Function.iterate_mul]
      congr 1
      funext w
      exact pic_push_kpow_eq_iterate s N w
    have hφy : φ y = κ0 ^ (N * j) • φ x := hiter (N * j) x y (hy.trans hpx)
    change pl a u0 (φ y) = Pic.push s1' (pl a u0 (φ x))
    have hXY : s1'.σ X = X ∧ s1'.σ Y = Y :=
      ⟨hAc'.1 X (Subfield.subset_closure (Or.inr (Or.inl rfl))),
        hAc'.1 Y (Subfield.subset_closure (Or.inr (Or.inr rfl)))⟩
    have hga : d.toRingEquiv a = a := d.commutes ⟨a, haK⟩
    rw [picard_push_point_class u0 X Y hCo hbij hplf s1' d.toRingEquiv hga hAc'.2 hXY.1 hXY.2]
    congr 1
    rw [frob_im hSs d.toRingEquiv (f * (N * j)) (φ x), hφy, hκ0, ← pow_mul]
    intro x' y' hxy
    obtain ⟨hx', hy'⟩ := hC0 x' y' hxy
    have e : l ^ (2 * (f * (N * j))) = (l ^ eT) ^ j := by rw [← pow_mul]; congr 1; ring
    rw [e]
    exact ⟨hj x' (Finset.mem_union_right _ hx'), hj y' (Finset.mem_union_right _ hy')⟩
  have hout := hZK l p K κ F L F₀ L₀ hpl hKfg hFF hFL hKf hKfL ((pl a u0).comp φ) hcompat n
  exact PadicSections.G.SupersingularCorrespondenceTorsion.z4 hTR hE2 hIz hBase hl hch hpl hFF hFL hSs u0 X hXc hpupl φ hout

end PadicSections.G.FiniteFieldReductionIterates
namespace PadicSections.G.LocalCurveModels
theorem ze_of_zk_ke_tr_e2_e3_iz (hZK : ZarhinThetaJacobians.ZarhinJacobianStatement) (hKE : H.GenericPointStatement₄) (hTR : H.SupersingularPointTraceStatement) (hE2 : E2) (hE3 : E3) (hIz : H.PointMapFibreStatement) : H.FrobeniusPointsStatement :=
  PadicSections.G.FiniteFieldReductionIterates.finite_field_reduction_of_parts hZK hKE hTR hE2 hE3 hIz
end PadicSections.G.LocalCurveModels
