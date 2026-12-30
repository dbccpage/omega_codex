import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.BranchLocusPurity.GenericSmoothness
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.BranchLocusPurity.Localization
import Gln.AnabelianGeometry.Foundations.Valuations.Specialization.Cocycles
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.LevelZeroDatum.AutomorphismGroupCompact
noncomputable section
open Classical Polynomial IsLocalRing Topology
namespace PadicSections.G.FunctionFieldLanglands.LocalSystemEquidistribution
open HE SpecializationOpenStabilizer PurityLocalization
theorem branchLocusPurity_of_smooth_factoriality (hL : HeightOnePrimesLocallyPrincipal) : BranchLocusPurity := by
  intro ka kb _ _ _ l _ A _ _ _ a R ⟨_, hcl, hl⟩ hN hO
  have := hcl.isAlgClosed
  have := hcl.isAlgebraic
  have hlb : (l : kb) ≠ 0 := by rw [← map_natCast (algebraMap ka kb)]; exact (_root_.map_ne_zero _).2 hl
  let j : kb →ₐ[ka] FractionFieldClosure A := IsAlgClosed.lift
  let _ : Algebra kb (FractionFieldClosure A) := j.toRingHom.toAlgebra
  have : IsScalarTower ka kb (FractionFieldClosure A) := .of_algebraMap_eq fun x => (j.commutes x).symm
  have hj : ∀ c, IsIntegral ka (j c) := fun c => (Algebra.IsIntegral.isIntegral c).map j
  let j' : kb →+* Ab A := j.toRingHom.codRestrict (Ab A) fun c => (hj c).tower_top
  obtain ⟨T, hT⟩ := fin (U := {h : FractionFieldGaloisGroup A | ∀ i k, ‖((R.ρ h).val - 1) i k‖ < 1}) (IsOpen.mem_nhds (by
    simp only [Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun k => isOpen_lt ((R.cont i k).sub continuous_const).norm continuous_const) (by simp))
  obtain ⟨s, hs⟩ := hN.2.1.out
  obtain ⟨b, hb, b0, C, _, _, ψ, c1, c2, c3, c4⟩ := PurityTowerChart.chart kb (insert (algebraMap A (FractionFieldClosure A) a)⁻¹ (s.image (algebraMap A (FractionFieldClosure A)) ∪ T.image Subtype.val))
  set B := Algebra.adjoin kb ((insert (algebraMap A (FractionFieldClosure A) a)⁻¹ (s.image (algebraMap A (FractionFieldClosure A)) ∪ T.image Subtype.val) : Finset (FractionFieldClosure A)) : Set (FractionFieldClosure A))
  have hA : ∀ x, algebraMap A (FractionFieldClosure A) x ∈ B := fun x =>
    (Algebra.adjoin_le (S := (B.restrictScalars ka).comap (IsScalarTower.toAlgHom ka A (FractionFieldClosure A))) fun y hy => Algebra.subset_adjoin (by
      simp only [Finset.coe_insert, Finset.coe_union, Finset.coe_image]; exact Or.inr (Or.inl ⟨y, hy, rfl⟩))) (hs ▸ Algebra.mem_top : x ∈ Algebra.adjoin ka (s : Set A))
  obtain ⟨e, b', e0, eb⟩ := mult b
  choose d d0 hd using sep (A := A)
  have p0 : b' * ∏ t ∈ T, d t ≠ 0 := mul_ne_zero (fun h => mul_ne_zero e0 b0 (by rw [eb, h]; rfl)) (Finset.prod_ne_zero_iff.2 fun t _ => d0 t)
  obtain ⟨a', a0, ha'⟩ := (Algebra.IsIntegral.isIntegral (R := A) (b' * ∏ t ∈ T, d t)).isAlgebraic.exists_nonzero_dvd (mem_nonZeroDivisors_of_ne_zero p0)
  refine ⟨a * a', dvd_mul_right _ _, nice hN a0, fun z hz g ⟨ph, h1, h2⟩ => ?_⟩
  simp only [pow_zero, pow_one] at h2
  rw [map_mul] at hz
  have h3 : ∀ x, x ∣ b' * ∏ t ∈ T, d t → ph x ≠ 0 := fun x hx => ne_zero_of_dvd_ne_zero (right_ne_zero_of_mul hz) (h1 a' ▸ map_dvd ph (hx.trans ha'))
  obtain ⟨S, _, s1, s2, s3, s4⟩ := loc ph hlb g h2
  have gT : ∀ t ∈ T, g t = t := fun t ht => by
    obtain ⟨y, hy⟩ := act g t
    by_contra h
    exact h3 _ (((hd t g y hy (by rintro rfl; exact h hy)).trans (Finset.dvd_prod_of_mem d ht)).mul_left _) (by rw [map_sub, h2 _ _ hy, sub_self])
  have hBS : ∀ x ∈ B, x ∈ S ∧ g x = x := fun x hx => by
    induction hx using Algebra.adjoin_induction with
    | mem x hx =>
      simp only [Finset.coe_insert, Finset.coe_union, Finset.coe_image] at hx
      obtain rfl | ⟨x, -, rfl⟩ | ⟨t, ht, rfl⟩ := hx
      · exact ⟨s3 (algebraMap A _ a) (h1 a ▸ left_ne_zero_of_mul hz), by rw [map_inv₀, galois_apply_algebraMap]⟩
      · exact ⟨s2 (algebraMap A _ x), galois_apply_algebraMap _ _⟩
      · exact ⟨s2 t, gT t ht⟩
    | algebraMap c =>
      obtain ⟨c', hc⟩ := (((hj c).map (g.restrictScalars ka).toAlgHom).tower_top (A := kb)).mem_range_algebraMap_of_minpoly_splits (K := kb) (IsAlgClosed.splits _)
      exact ⟨s2 (j' c), hc.symm.trans (congrArg j ((ph.comp j').injective (h2 (j' c) (j' c') hc.symm)))⟩
    | add x y _ _ p q => exact ⟨add_mem p.1 q.1, by rw [map_add, p.2, q.2]⟩
    | mul x y _ _ p q => exact ⟨mul_mem p.1 q.1, by rw [map_mul, p.2, q.2]⟩
  have hC : ∀ c, ψ c ∈ S ∧ g (ψ c) = ψ c := fun c => by
    obtain ⟨x, hx, n, h⟩ := c4 c
    have hi : b⁻¹ ∈ S := by
      have := mul_mem (s3 b' (h3 _ (dvd_mul_right _ _))) (hBS _ (hA e)).1
      rwa [← eb, mul_inv_rev, inv_mul_cancel_right₀ e0] at this
    rw [(eq_mul_inv_iff_mul_eq₀ (pow_ne_zero n b0)).2 h, ← inv_pow]
    exact ⟨mul_mem (hBS x hx).1 (pow_mem hi _), by rw [map_mul, map_pow, map_inv₀, (hBS x hx).2, (hBS b hb).2]⟩
  let _ : Algebra C (FractionFieldClosure A) := ψ.toAlgebra
  have : IsDomain C := c2.isDomain ψ
  have : FaithfulSMul C (FractionFieldClosure A) := (faithfulSMul_iff_algebraMap_injective _ _).2 c2
  have : Algebra.IsAlgebraic C (FractionFieldClosure A) := ⟨fun x => by
    obtain ⟨p, hp, h⟩ := isAlgebraic_fractionField_closure.1 x
    obtain ⟨q, hq⟩ := (mem_lifts _).1 ((lifts_iff_coeff_lifts (f := ψ) (p.map (algebraMap A (FractionFieldClosure A)))).2 fun n => by rw [coeff_map]; exact c3 _ (hA _))
    refine ⟨q, fun e => (Polynomial.map_ne_zero_iff inj).2 hp (by rw [← hq, e, Polynomial.map_zero]), ?_⟩
    rw [aeval_def, eval₂_eq_eval_map] at h ⊢
    exact hq ▸ h⟩
  have fx : ∀ (h : FractionFieldClosure A ≃ₐ[C] FractionFieldClosure A), ∀ x ∈ B, h x = x := fun h x hx => by obtain ⟨c, rfl⟩ := c3 x hx; exact h.commutes c
  let H : Subgroup (FractionFieldGaloisGroup A) := ⨅ t : T, MulAction.stabilizer _ t.1.1
  have hH : ∀ h, h ∈ H ↔ ∀ t ∈ T, h t = t := fun h => Subgroup.mem_iInf.trans Subtype.forall
  have ho : IsOpen (H : Set (FractionFieldGaloisGroup A)) := by rw [Subgroup.coe_iInf]; exact isOpen_iInter_of_finite fun t => stab_open _
  have : CompactSpace (FractionFieldGaloisGroup A) := absoluteGaloisCompact_holds _
  have : CompactSpace H := isCompact_iff_compactSpace.1 (H.isClosed_of_isOpen ho).isCompact
  let r : (FractionFieldClosure A ≃ₐ[C] FractionFieldClosure A) →* H := MonoidHom.mk' (fun h => ⟨AlgEquiv.ofRingEquiv (f := h.toRingEquiv) fun x => by
    obtain ⟨u, v, -, rfl⟩ := IsFractionRing.div_surjective (A := A) x
    simp [← IsScalarTower.algebraMap_apply, fx h _ (hA _)], (hH _).2 fun t ht => fx h _ (Algebra.subset_adjoin (by
      simp only [Finset.coe_insert, Finset.coe_union, Finset.coe_image]; exact Or.inr (Or.inr ⟨t, ht, rfl⟩)))⟩) fun _ _ => rfl
  refine Units.ext (SpecializationMatrixCocycle.mat ((Units.coeHom _).comp (R.ρ.comp H.subtype)) (fun i k => (R.cont i k).comp continuous_subtype_val)
    (fun h => hT _ ((hH _).1 h.2)) ⟨g, (hH _).2 gT⟩ fun U _ hU u1 u2 => ?_)
  have := U.quotient_finite_of_isOpen hU
  obtain ⟨T', hT'⟩ := fin (U := Subtype.val '' (U : Set H)) ((ho.isOpenMap_subtype_val _ hU).mem_nhds ⟨1, one_mem _, rfl⟩)
  refine (QuotientGroup.eq_one_iff _).1 (PurityTowerChart.tower hL kb (Q := H ⧸ U) hlb (fun q => ?_) S s1 (T'.image Subtype.val) _ C ((QuotientGroup.mk' U).comp r) (fun c => (hC c).1)
    (fun h hh => (QuotientGroup.eq_one_iff _).2 ?_) (fun O h p q v w => (QuotientGroup.eq_one_iff _).2 (u2 _ (congrArg Units.val (hO O _ p ?_ ?_ ⟨v, w⟩))))
    (Nat.lt_succ_self _) (AlgEquiv.ofRingEquiv (f := g.toRingEquiv) fun c => (hC c).2) s4)
  · obtain ⟨h, rfl⟩ := QuotientGroup.mk_surjective q
    exact (u1 h).imp fun n hn => (QuotientGroup.eq_one_iff _).2 hn
  · obtain ⟨u, hu, e⟩ := hT' (r h).1 fun t ht => hh _ (Finset.mem_image_of_mem _ ht)
    exact Subtype.ext e ▸ hu
  · intro x; obtain ⟨c, hc⟩ := c3 _ (hA x); exact hc ▸ q c
  · obtain ⟨c, hc⟩ := c3 _ (hA a)
    obtain ⟨c', hc'⟩ := c3 _ (Algebra.subset_adjoin (Finset.mem_insert_self _ _))
    rw [SpecializationValuationComparison.eq_iff, SpecializationValuationComparison.lt_iff, not_or, not_not]
    exact ⟨hc ▸ q c, (map_ne_zero_iff _ inj).2 hN.1, hc' ▸ q c'⟩
end PadicSections.G.FunctionFieldLanglands.LocalSystemEquidistribution
