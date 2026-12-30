import Gln.AnabelianGeometry.Foundations.Statements.CuspFormsGLn.HoweMean
import Gln.AnabelianGeometry.Foundations.AutomorphicForms.Unfolding.Main
import Gln.AnabelianGeometry.Foundations.HarmonicAnalysis.AdelicFourier.Part01
import Gln.AnabelianGeometry.Foundations.GroupTheory.DoubleCosetMass.Part06
noncomputable section
open Classical
namespace PadicSections.G.FunctionFieldLanglands.B2
open DoubleCosetMass (ms HasFiniteDoubleCosetSupport IsBiInvariant₂ po)
variable {ka K : Type} [Field ka] [Field K] [Algebra ka K] {Om : Type} [Field Om] {k n : ℕ}

def CoordinateSubspace (K : Type) [Field K] (k j : ℕ) : Submodule K (Fin k → K) :=
  LinearMap.range (Matrix.diagonal fun b : Fin k => if (b : ℕ) < j then (1 : K) else 0).mulVecLin

theorem mem_coordinateSubspace {j : ℕ} (v : Fin k → K) : v ∈ CoordinateSubspace K k j ↔ ∀ a : Fin k, j ≤ a → v a = 0 := by
  constructor
  · rintro ⟨x, rfl⟩ a ha
    simp [Matrix.mulVec_diagonal, not_lt.2 ha]
  · intro h
    refine ⟨v, funext fun a => ?_⟩
    by_cases ha : (a : ℕ) < j
    · simp [Matrix.mulVec_diagonal, ha]
    · simp [Matrix.mulVec_diagonal, h a (not_lt.1 ha)]

theorem finrank_coordinateSubspace {j : ℕ} (h : j ≤ k) : Module.finrank K (CoordinateSubspace K k j) = j := by
  refine (Matrix.rank_diagonal _).trans ?_
  rw [Fintype.card_subtype]
  simp only [ne_eq, ite_eq_right_iff, one_ne_zero, imp_false, not_not]
  rw [Fin.card_filter_val_lt, min_eq_right h]

theorem mem_Pj_iff_map_coordinateSubspace {j : ℕ} (γ : GL (Fin k) K) : γ ∈ MaximalParabolicSubgroup₂ k j K ↔ (CoordinateSubspace K k j).map γ.val.mulVecLin = CoordinateSubspace K k j := by
  constructor
  · intro h
    induction h using Subgroup.closure_induction with
    | mem x hx =>
      refine Submodule.eq_of_le_of_finrank_eq ?_ ?_
      · rintro _ ⟨v, hv, rfl⟩
        refine (mem_coordinateSubspace _).2 fun a ha => show ∑ b, x.val a b * v b = 0 from Finset.sum_eq_zero fun b _ => ?_
        by_cases hb : (b : ℕ) < j
        · exact mul_eq_zero_of_left (hx a b hb ha) _
        · exact mul_eq_zero_of_right _ ((mem_coordinateSubspace v).1 hv b (not_lt.1 hb))
      · exact (Submodule.equivMapOfInjective _ (Matrix.mulVec_injective_iff_isUnit.2 x.isUnit) _).finrank_eq.symm
    | one => simp
    | mul x y _ _ p q => rw [Units.val_mul, Matrix.mulVecLin_mul, Submodule.map_comp, q, p]
    | inv x _ p =>
      conv_lhs => rw [← p, ← Submodule.map_comp, ← Matrix.mulVecLin_mul, ← Units.val_mul, inv_mul_cancel]
      simp
  · intro h
    refine Subgroup.subset_closure fun a b hb ha => ?_
    have : γ.val.mulVecLin (Pi.single b 1) ∈ CoordinateSubspace K k j := h ▸ Submodule.mem_map_of_mem ((mem_coordinateSubspace _).2 fun c hc =>
      Pi.single_eq_of_ne (fun q => by omega) _)
    simpa using (mem_coordinateSubspace _).1 this a ha

def HasCoordinateColumnSpace (j : ℕ) (y : Matrix (Fin k) (Fin n) K) : Prop := LinearMap.range y.mulVecLin = CoordinateSubspace K k j

theorem hasCoordinateColumnSpace_mul_iff {j : ℕ} {y : Matrix (Fin k) (Fin n) K} (h : HasCoordinateColumnSpace j y) (γ : GL (Fin k) K) : HasCoordinateColumnSpace j (γ.val * y) ↔ γ ∈ MaximalParabolicSubgroup₂ k j K := by
  unfold HasCoordinateColumnSpace at *
  rw [mem_Pj_iff_map_coordinateSubspace, Matrix.mulVecLin_mul, LinearMap.range_comp, h]

theorem exists_hasCoordinateColumnSpace_iff_rank {j : ℕ} (hj : j ≤ k) (y : Matrix (Fin k) (Fin n) K) : (∃ γ : GL (Fin k) K, HasCoordinateColumnSpace j (γ.val * y)) ↔ y.rank = j := by
  constructor
  · rintro ⟨γ, h⟩
    rw [← Matrix.rank_mul_eq_right_of_isUnit_det γ.val y ((Matrix.isUnit_iff_isUnit_det _).1 γ.isUnit), Matrix.rank, h, finrank_coordinateSubspace hj]
  · intro h
    let f := LinearEquiv.ofFinrankEq (LinearMap.range y.mulVecLin) (CoordinateSubspace K k j) (h.trans (finrank_coordinateSubspace hj).symm)
    obtain ⟨g, hg⟩ := Submodule.exists_linearEquiv_restrict_eq f
    have e : (LinearMap.toMatrix' g.toLinearMap).mulVecLin = g.toLinearMap := Matrix.toLin'_toMatrix' _
    obtain ⟨γ, hγ⟩ : IsUnit (LinearMap.toMatrix' g.toLinearMap) :=
      Matrix.mulVec_injective_iff_isUnit.1 (show Function.Injective (LinearMap.toMatrix' g.toLinearMap).mulVecLin by rw [e]; exact g.injective)
    refine ⟨γ, ?_⟩
    unfold HasCoordinateColumnSpace
    rw [Matrix.mulVecLin_mul, LinearMap.range_comp, hγ, e]
    refine le_antisymm ?_ fun w hw => ?_
    · rintro _ ⟨v, hv, rfl⟩
      exact (hg ⟨v, hv⟩) ▸ (f ⟨v, hv⟩).2
    · exact ⟨_, (f.symm ⟨w, hw⟩).2, (hg _).symm.trans (by simp)⟩

theorem eq_uj_mul_of_hasCoordinateColumnSpace {j : ℕ} {y : Matrix (Fin k) (Fin n) K} (h : HasCoordinateColumnSpace j y) (u : PlaceIndexedVector ka K (Fin k × Fin k)) (V : P ka K) :
    y = (uj j u V).val * y := by
  have z : ∀ (a : Fin k) c, j ≤ a → y a c = 0 := fun a c ha => by
    have : y.mulVecLin (Pi.single c 1) ∈ CoordinateSubspace K k j := h ▸ LinearMap.mem_range_self _ _
    simpa using (mem_coordinateSubspace _).1 this a ha
  unfold uj gl
  split
  · ext a c
    rw [Matrix.mul_apply, Finset.sum_eq_single a]
    · simp [Matrix.GeneralLinearGroup.mkOfDetNeZero]
    · intro b _ hb
      by_cases q : j ≤ b
      · rw [z b c q, mul_zero]
      · simp [Matrix.GeneralLinearGroup.mkOfDetNeZero, q, hb.symm]
    · simp
  · simp

theorem sum_cosets_Pj_eq_sum_rank {j : ℕ} (hj : j ≤ k) (w : Matrix (Fin k) (Fin n) K → Om) (T : Finset (Matrix (Fin k) (Fin n) K)) :
    {c : GL (Fin k) K ⧸ MaximalParabolicSubgroup₂ k j K | (∑ y ∈ T, if HasCoordinateColumnSpace j ((Quotient.out c)⁻¹.val * y) then w y else 0) ≠ 0}.Finite ∧
    ∑ᶠ c : GL (Fin k) K ⧸ MaximalParabolicSubgroup₂ k j K, (∑ y ∈ T, if HasCoordinateColumnSpace j ((Quotient.out c)⁻¹.val * y) then w y else 0) =
      ∑ y ∈ T, if y.rank = j then w y else 0 := by
  have key : ∀ (y : Matrix (Fin k) (Fin n) K) (γ : GL (Fin k) K), HasCoordinateColumnSpace j (γ.val * y) → ∀ c : GL (Fin k) K ⧸ MaximalParabolicSubgroup₂ k j K,
      (HasCoordinateColumnSpace j ((Quotient.out c)⁻¹.val * y) ↔ c = ↑γ⁻¹) := fun y γ h c => by
    conv_rhs => rw [← QuotientGroup.out_eq' c, QuotientGroup.eq, ← hasCoordinateColumnSpace_mul_iff h, ← Matrix.mul_assoc, ← Units.val_mul, inv_mul_cancel_right]
  have fin : ∀ y : Matrix (Fin k) (Fin n) K, {c : GL (Fin k) K ⧸ MaximalParabolicSubgroup₂ k j K | HasCoordinateColumnSpace j ((Quotient.out c)⁻¹.val * y)}.Finite := fun y =>
    Set.Subsingleton.finite fun c hc c' hc' => ((key y _ hc c).1 hc).trans ((key y _ hc c').1 hc').symm
  refine ⟨(T.finite_toSet.biUnion fun y _ => fin y).subset fun c hc => ?_, ?_⟩
  · obtain ⟨y, hy, q⟩ := Finset.exists_ne_zero_of_sum_ne_zero hc
    exact Set.mem_biUnion hy (ite_ne_right_iff.1 q).1
  · refine (finsum_sum_comm _ _ fun y _ => (fin y).subset fun c hc => by exact (ite_ne_right_iff.1 hc).1).trans ?_
    refine Finset.sum_congr rfl fun y _ => ?_
    split_ifs with q
    · obtain ⟨γ, h⟩ := (exists_hasCoordinateColumnSpace_iff_rank hj y).2 q
      rw [finsum_eq_single _ (↑γ⁻¹ : GL (Fin k) K ⧸ MaximalParabolicSubgroup₂ k j K) fun c hc => if_neg fun r => hc ((key y γ h c).1 r), if_pos ((key y γ h _).2 rfl)]
    · rw [finsum_congr fun c => if_neg fun r => q ((exists_hasCoordinateColumnSpace_iff_rank hj y).1 ⟨_, r⟩), finsum_zero]

def LeftMulMatrixEquiv (n : ℕ) (γ : GL (Fin k) K) : Matrix (Fin k) (Fin n) K ≃ Matrix (Fin k) (Fin n) K :=
  ⟨fun y => γ.val * y, fun y => γ⁻¹.val * y, fun y => by
    show _ * (_ * y) = y
    rw [← Matrix.mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mul], fun y => by
    show _ * (_ * y) = y
    rw [← Matrix.mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.one_mul]⟩

theorem finiteSupport_and_mass_sum_eq_zero (m0 : DoubleCosetMass.M0) [CharZero Om] {G : Type} [Group G] (Γ J : Subgroup G) (f : ℕ → G → Om) (s : Finset ℕ)
    (h : ∀ j ∈ s, HasFiniteDoubleCosetSupport Γ J (f j) ∧ ms Γ J (f j) = 0) : HasFiniteDoubleCosetSupport Γ J (∑ j ∈ s, f j) ∧ ms Γ J (∑ j ∈ s, f j) = 0 := by
  refine Finset.sum_induction f (fun x => HasFiniteDoubleCosetSupport Γ J x ∧ ms Γ J x = 0) (fun a b p q => ?_) ?_ h
  · obtain ⟨r, t⟩ := (m0 G Om Γ J a b p.1).1 q.1
    exact ⟨r, by rw [t, p.2, q.2, add_zero]⟩
  · exact ⟨⟨fun _ _ _ _ _ => rfl, by simp, fun _ q => absurd rfl q⟩, by simp [ms]⟩

theorem rank_stratum_unfolding_holds : DoubleCosetMass.M0 → G0 → C0 → PartialSubgroupMassIdentity → CuspFormsFiniteSupport → SingularTermsVanish := by
  intro m0 g0 c0 aj fs ka K Om _ _ _ _ gen K0 om ψ k fr N d φ n F hφ hr hF
  have := fr.2.2.1
  obtain ⟨V⟩ : Nonempty (P ka K) := PadicSections.G.ResidueLiftLayer.nonempty_place_of_isFunField₃ fr.2.1
  obtain ⟨ga, gc, gN⟩ := g0 ka K Om gen K0 om ψ k fr
  replace c0 := c0 ka K Om gen K0 om ψ k fr N
  have hN := hφ.1
  obtain ⟨gJ, -, gS, gI⟩ := gN N hN
  have k1 : IsInPrincipalCongruenceLevel N (1 : Fam ka K k) := (gJ 1).1 (one_mem _)
  obtain ⟨aφ, cφ⟩ := (c0 φ).1.1 hφ
  have cc : ∀ γ (g h : Fam ka K k), IsInPrincipalCongruenceLevel N h → (IsAdelicFamily (cst γ * g * h) ∧ IsDeg (cst γ * g * h) d ↔ IsAdelicFamily g ∧ IsDeg g d) := fun γ g h hh => by
    have a := (gI d (fun _ => (1 : Om)) ⟨hN, fun _ _ _ _ _ _ => rfl⟩).1 g _ ((mem_constSubgroup_iff _ _).2 ⟨γ, trivial, rfl⟩) h ((gJ h).2 hh)
    unfold cut at a
    split_ifs at a with p q q
    · exact iff_of_true p q
    · exact absurd a one_ne_zero
    · exact absurd a zero_ne_one
    · exact iff_of_false p q
  have c1 : ∀ γ (g : Fam ka K k), (IsAdelicFamily (cst γ * g) ∧ IsDeg (cst γ * g) d ↔ IsAdelicFamily g ∧ IsDeg g d) := fun γ g => by
    simpa only [mul_one] using cc γ g 1 k1
  have tr : ∀ (p : Matrix (Fin k) (Fin n) K → Prop) γ (g h : Fam ka K k), IsAdelicFamily g → IsInPrincipalCongruenceLevel N h →
      ∑ᶠ y, (if p y then F y (cst γ * g * h) else 0) = ∑ᶠ y, if p (γ.val * y) then F y g else 0 := fun p γ g h hg hh => by
    rw [← finsum_comp_equiv (LeftMulMatrixEquiv n γ)]
    exact finsum_congr fun y => if_congr Iff.rfl ((hF g hg).2 y _ _ h (gc γ).1 hh fun _ => rfl) rfl
  have fn : ∀ (p : Matrix (Fin k) (Fin n) K → Prop) g (hg : IsAdelicFamily g),
      ∑ᶠ y, (if p y then F y g else 0) = ∑ y ∈ (hF g hg).1.toFinset, if p y then F y g else 0 := fun p g hg =>
    finsum_eq_sum_of_support_subset _ fun y hy => by simpa using (ite_ne_right_iff.1 hy).2
  have main : ∀ j ∈ Finset.Ioo 0 k, HasFiniteDoubleCosetSupport (cG ka ⊤) (AdelicCongruenceSubgroup k N) (cut d ((fun g => ∑ᶠ y, if y.rank = j then F y g else 0) * φ)) ∧
      ms (cG ka ⊤) (AdelicCongruenceSubgroup k N) (cut d ((fun g => ∑ᶠ y, if y.rank = j then F y g else 0) * φ)) = 0 := by
    intro j hj
    rw [Finset.mem_Ioo] at hj
    let κ : Fam ka K k → Om := fun g => ∑ᶠ y, if HasCoordinateColumnSpace j y then F y g else 0
    have aκ : IsLeftRightInvariantOfLevel (MaximalParabolicSubgroup₂ k j K) N (κ * φ) := ⟨hN, fun g hg γ hγ h hh => by
      rw [Pi.mul_apply, Pi.mul_apply, aφ.2 g hg γ trivial h hh]
      congr 1
      refine (tr _ γ g h hg hh).trans (finsum_congr fun y => if_congr ⟨fun q => ?_, fun q => (hasCoordinateColumnSpace_mul_iff q γ).2 hγ⟩ rfl rfl)
      exact (LeftMulMatrixEquiv n γ).left_inv y ▸ (hasCoordinateColumnSpace_mul_iff q γ⁻¹).2 (inv_mem hγ)⟩
    have κe : ∀ γ g (hg : IsAdelicFamily g), κ (cst γ * g) = ∑ y ∈ (hF g hg).1.toFinset, if HasCoordinateColumnSpace j (γ.val * y) then F y g else 0 := fun γ g hg => by
      rw [← fn _ g hg, ← tr _ γ g 1 hg k1, mul_one]
    have iv : IsBiInvariant₂ (cG ka (MaximalParabolicSubgroup₂ k j K)) (AdelicCongruenceSubgroup k N) (cut d (κ * φ)) := by
      intro g x hx h hh
      obtain ⟨γ, hγ, rfl⟩ := (mem_constSubgroup_iff _ _).1 hx
      replace hh := (gJ h).1 hh
      exact if_ctx_congr (cc _ g h hh) (fun hg => aκ.2 g hg.1 γ hγ h hh) fun _ => rfl
    obtain ⟨e, he⟩ := exists_coset_equiv_out_inv_eq V (MaximalParabolicSubgroup₂ k j K)
    have ev : ∀ g c, cut d (κ * φ) (((Quotient.out (e c))⁻¹ : cG ka (⊤ : Subgroup (GL (Fin k) K))) * g) =
        κ (cst (Quotient.out c)⁻¹ * g) * cut d φ g := fun g c => by
      obtain ⟨δ, hδ, q⟩ := he c
      have a := iv (cst (Quotient.out c)⁻¹ * g) δ hδ 1 (one_mem _)
      rw [q, mul_assoc, ← mul_one (δ * _), a]
      unfold cut
      rw [mul_ite, mul_zero]
      refine if_ctx_congr (c1 _ g) (fun hg => ?_) fun _ => rfl
      rw [Pi.mul_apply, hφ.2.1 g hg.1]
    obtain ⟨u1, u2, -⟩ := mass_unfolding_holds _ Om (cG ka ⊤) (AdelicCongruenceSubgroup k N) (cG ka (MaximalParabolicSubgroup₂ k j K))
      (Subgroup.closure_mono (Set.image_mono (Set.subset_univ _))) _ iv fun g hg => (gS g (ite_ne_right_iff.1 hg).1.1).1
    have Fi : HasFiniteDoubleCosetSupport (cG ka (MaximalParabolicSubgroup₂ k j K)) (AdelicCongruenceSubgroup k N) (cut d (κ * φ)) := by
      refine u1.2 ⟨(finite_quot_out_congr ?_ (fun g => IsAdelicFamily g ∧ IsDeg g d ∧ ∃ φ : Fam ka K k → Om, IsCuspFormWithoutCentralCharacter N φ ∧ φ g ≠ 0)
        (fs ka K Om gen K0 om ψ k fr N d)).subset ?_, fun g => ?_⟩
      · funext g g'
        refine propext ⟨fun ⟨γ, h, hh, q⟩ => ⟨_, (mem_constSubgroup_iff _ _).2 ⟨γ, trivial, rfl⟩, h, (gJ h).2 hh, q⟩, fun ⟨x, hx, h, hh, q⟩ => ?_⟩
        obtain ⟨γ, -, rfl⟩ := (mem_constSubgroup_iff _ _).1 hx
        exact ⟨γ, h, (gJ h).1 hh, q⟩
      · rintro x ⟨y, hy, q⟩
        obtain ⟨γ, -, rfl⟩ := (mem_constSubgroup_iff _ _).1 hy
        obtain ⟨a, b⟩ := ite_ne_right_iff.1 q
        replace a := (c1 _ _).1 a
        exact ⟨a.1, a.2, φ, hφ, hφ.2.1 _ a.1 γ ▸ right_ne_zero_of_mul b⟩
      · refine Set.Finite.of_preimage ?_ e.surjective
        by_cases hg : IsAdelicFamily g
        · exact (sum_cosets_Pj_eq_sum_rank hj.2.le (F · g) (hF g hg).1.toFinset).1.subset fun c hc =>
            (κe _ g hg).symm.trans_ne (left_ne_zero_of_mul ((ev g c).symm.trans_ne hc))
        · exact Set.finite_empty.subset fun c hc => hg (ite_ne_right_iff.1 (right_ne_zero_of_mul ((ev g c).symm.trans_ne hc))).1.1
    have pe : po (cG ka ⊤) (cG ka (MaximalParabolicSubgroup₂ k j K)) (cut d (κ * φ)) = cut d ((fun g => ∑ᶠ y, if y.rank = j then F y g else 0) * φ) := by
      funext g
      unfold po
      rw [← finsum_comp_equiv e, finsum_congr (ev g), ← finsum_mul]
      unfold cut
      rw [mul_ite, mul_zero]
      refine if_ctx_congr Iff.rfl (fun hg => ?_) fun _ => rfl
      rw [finsum_congr fun c => κe _ g hg.1, (sum_cosets_Pj_eq_sum_rank hj.2.le (F · g) _).2, Pi.mul_apply]
      congr 1
      convert (fn (fun y => y.rank = j) g hg.1).symm
    have z : cut d (ct j (κ * φ)) = 0 := by
      funext g
      refine ite_eq_right_iff.2 fun hg => ?_
      have a0 : AdV (0 : PlaceIndexedVector ka K (Fin k × Fin k)) := fun _ => zero_mem _
      have le : UpperUnitriangularSubgroup₂ k K ≤ MaximalParabolicSubgroup₂ k j K := Subgroup.closure_mono fun x hx a b hb ha =>
        (hx a b (by omega)).trans (if_neg (by omega))
      have p1 := fun u hu => ((c0 φ).2 j).2 g u ⟨hN, fun g hg γ _ => aφ.2 g hg γ trivial⟩ hg.1 hu
      have s2 := (((c0 (κ * φ)).2 j).2 g 0 ⟨hN, fun g hg γ q => aκ.2 g hg γ (le q)⟩ hg.1 a0).1
      have f1 := adelicFourier_mean_holds ka K Om gen K0 om ψ k fr (Fin k × Fin k)
      obtain ⟨s3, -, e3⟩ := (f1 _ (p1 0 a0).1).2.2.2.1 _ (-κ g) s2
      rw [(f1 _ s3).2.2.1 0 fun u hu => ?_] at e3
      · have := cφ j hj.1 hj.2 g hg.1
        unfold ct at this ⊢
        rw [this, mul_zero, zero_add] at e3
        exact e3.symm
      · have : κ (uj j u * g) = κ g := finsum_congr fun y => if_ctx_congr Iff.rfl (fun q => by
          simpa only [mul_one] using (hF g hg.1).2 y y _ 1 (p1 u hu).2.1 k1 (eq_uj_mul_of_hasCoordinateColumnSpace q u)) fun _ => rfl
        simp [this]
    rw [← pe]
    refine ⟨(u2 Fi).1, ?_⟩
    rw [(u2 Fi).2, ← (aj ka K Om gen K0 om ψ k fr N j d _ aκ Fi).2, z]
    simp [ms]
  rw [(gI d _ ⟨hN, fun g hg γ _ h hh => ?_⟩).2, ← (finiteSupport_and_mass_sum_eq_zero m0 _ _ _ _ main).2]
  · congr 1
    funext g
    rw [Finset.sum_apply]
    unfold cut
    split_ifs with hg
    · simp only [Pi.mul_apply]
      rw [← Finset.sum_mul, mul_comm, ← finsum_sum_comm _ _ fun j _ => (hF g hg.1).1.subset fun y hy => (ite_ne_right_iff.1 hy).2]
      congr 1
      refine finsum_congr fun y => ?_
      rw [Finset.sum_ite_eq]
      refine (ite_eq_left_iff.2 fun q => ?_).symm
      by_contra r
      obtain ⟨a, b⟩ := hr y g (Ne.symm r)
      refine q (Finset.mem_Ioo.2 ⟨Nat.pos_of_ne_zero fun t => a ?_, b⟩)
      exact Matrix.toLin'.map_eq_zero_iff.1 (LinearMap.range_eq_bot.1 (Submodule.finrank_eq_zero.1 t))
    · simp
  · rw [aφ.2 g hg γ trivial h hh]
    congr 1
    simpa using tr (fun _ => True) γ g h hg hh
end PadicSections.G.FunctionFieldLanglands.B2
