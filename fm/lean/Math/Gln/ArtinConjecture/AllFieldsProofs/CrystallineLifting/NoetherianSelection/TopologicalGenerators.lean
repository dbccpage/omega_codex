import Gln.ArtinConjecture.AllFieldsProofs.DeformationComponents.WeightChoice.Statements
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.PeriodModules.KernelsAndMinors
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.DeRhamClasses.SplittingModule
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedVariables false
noncomputable section
namespace ArtinAllFieldsProofs.NoetherianSelection
open PadicHodge ArtinAllFields.EF.EveryFieldAutomorphy
variable {p : ℕ} [Fact p.Prime] {N : ℕ}

theorem p_pos : (0 : ℝ) < ‖(p : PadicAlgCl p)‖ :=
  norm_pos_iff.2 (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)

theorem p_lt : ‖(p : PadicAlgCl p)‖ < 1 := by
  have h : (p : PadicAlgCl p) = algebraMap ℚ_[p] (PadicAlgCl p) (p : ℚ_[p]) := (map_natCast _ p).symm
  rw [h, PadicAlgCl.norm_extends]
  exact Padic.norm_p_lt_one

theorem one_apply_le (i k : Fin N) : ‖(1 : Matrix (Fin N) (Fin N) (PadicAlgCl p)) i k‖ ≤ 1 := by
  rw [Matrix.one_apply]
  split <;> simp

theorem mul_le {X Y : Matrix (Fin N) (Fin N) (PadicAlgCl p)} {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hX : ∀ i k, ‖X i k‖ ≤ a) (hY : ∀ i k, ‖Y i k‖ ≤ b) (i k : Fin N) : ‖(X * Y) i k‖ ≤ a * b := by
  rw [Matrix.mul_apply]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (mul_nonneg ha hb) fun l _ => ?_
  rw [norm_mul]
  exact mul_le_mul (hX i l) (hY l k) (norm_nonneg _) ha

theorem add_le {x y : PadicAlgCl p} {a : ℝ} (hx : ‖x‖ ≤ a) (hy : ‖y‖ ≤ a) : ‖x + y‖ ≤ a :=
  (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hx hy)

theorem pow_p_step {X : Matrix (Fin N) (Fin N) (PadicAlgCl p)} {j : ℕ}
    (h : ∀ i k, ‖(X - 1) i k‖ ≤ ‖(p : PadicAlgCl p)‖ ^ (j + 1)) :
    ∀ i k, ‖(X ^ p - 1) i k‖ ≤ ‖(p : PadicAlgCl p)‖ ^ (j + 2) := by
  set q := ‖(p : PadicAlgCl p)‖
  have hq0 : 0 ≤ q := norm_nonneg _
  have hq1 : q ≤ 1 := (p_lt (p := p)).le
  set Y := X - 1
  have key : ∀ m : ℕ, ∀ i k, ‖(X ^ m - 1 - (m : PadicAlgCl p) • Y) i k‖ ≤ q ^ (j + 2) := by
    intro m
    induction m with
    | zero => intro i k; simp [pow_nonneg hq0]
    | succ m ih =>
      intro i k
      have e : X ^ (m + 1) - 1 - ((m + 1 : ℕ) : PadicAlgCl p) • Y =
          (X ^ m - 1 - (m : PadicAlgCl p) • Y) + ((X ^ m - 1 - (m : PadicAlgCl p) • Y) * Y + ((m : PadicAlgCl p) • Y) * Y) := by
        rw [← add_mul, sub_add_cancel, sub_mul, one_mul, pow_succ, show X = Y + 1 by simp [Y], mul_add, mul_one]
        push_cast
        rw [add_smul, one_smul]
        abel
      rw [e, Matrix.add_apply, Matrix.add_apply]
      refine add_le (ih i k) (add_le ?_ ?_)
      · refine (mul_le (pow_nonneg hq0 _) (pow_nonneg hq0 _) ih h i k).trans ?_
        exact mul_le_of_le_one_right (pow_nonneg hq0 _) (pow_le_one₀ hq0 hq1)
      · refine (mul_le (pow_nonneg hq0 (j + 1)) (pow_nonneg hq0 _) (fun a b => ?_) h i k).trans ?_
        · rw [Matrix.smul_apply, smul_eq_mul, norm_mul]
          exact le_trans (mul_le_of_le_one_left (norm_nonneg _) (IsUltrametricDist.norm_natCast_le_one _ _)) (h a b)
        · rw [← pow_add]
          exact pow_le_pow_of_le_one hq0 hq1 (by omega)
  intro i k
  have e : X ^ p - 1 = (X ^ p - 1 - (p : PadicAlgCl p) • Y) + (p : PadicAlgCl p) • Y := by abel
  rw [e, Matrix.add_apply]
  refine add_le (key p i k) ?_
  rw [Matrix.smul_apply, smul_eq_mul, norm_mul, pow_succ' q (j + 1)]
  exact mul_le_mul_of_nonneg_left (h i k) hq0

def cong {J : Type} (H : Subgroup (Γ p)) (V : J → LRep p N)
    (hom : ∀ n, ∀ a ∈ H, ∀ b ∈ H, V n (a * b) = V n a * V n b)
    (one : ∀ n, ∀ g ∈ H, ∀ i k, ‖((V n g).val - 1) i k‖ ≤ ‖(p : PadicAlgCl p)‖)
    (F : Finset J) (e : ℕ) : Subgroup H where
  carrier := {g | ∀ n ∈ F, ∀ i k, ‖((V n g.1).val - 1) i k‖ ≤ ‖(p : PadicAlgCl p)‖ ^ e}
  one_mem' := fun n _ i k => by
    have h := hom n 1 H.one_mem 1 H.one_mem
    rw [mul_one] at h
    have h1 : V n 1 = 1 := left_eq_mul.1 h
    simp [h1, pow_nonneg (norm_nonneg (p : PadicAlgCl p))]
  mul_mem' {a b} ha hb n hn i k := by
    have h1 : ∀ i k, ‖(V n b.1).val i k‖ ≤ 1 := fun i k => by
      rw [show (V n b.1).val i k = ((V n b.1).val - 1) i k + (1 : Matrix _ _ (PadicAlgCl p)) i k by simp]
      exact add_le ((one n _ b.2 i k).trans p_lt.le) (one_apply_le i k)
    rw [show ((V n (a * b : H).1).val - 1) = ((V n a.1).val - 1) * (V n b.1).val + ((V n b.1).val - 1) by
      rw [Subgroup.coe_mul, hom n _ a.2 _ b.2, Units.val_mul, sub_mul, one_mul]; abel, Matrix.add_apply]
    refine add_le ?_ (hb n hn i k)
    simpa using mul_le (pow_nonneg (norm_nonneg _) e) zero_le_one (ha n hn) h1 i k
  inv_mem' {a} ha n hn i k := by
    have h1 : ∀ i k, ‖(V n a.1⁻¹).val i k‖ ≤ 1 := fun i k => by
      rw [show (V n a.1⁻¹).val i k = ((V n a.1⁻¹).val - 1) i k + (1 : Matrix _ _ (PadicAlgCl p)) i k by simp]
      exact add_le ((one n _ (inv_mem a.2) i k).trans p_lt.le) (one_apply_le i k)
    have hm := hom n _ (inv_mem a.2) _ a.2
    rw [inv_mul_cancel] at hm
    have h0 : V n 1 = 1 := by
      have h := hom n 1 H.one_mem 1 H.one_mem
      rw [mul_one] at h
      exact left_eq_mul.1 h
    rw [h0] at hm
    have e' : (V n (a⁻¹ : H).1).val - 1 = -((V n a.1⁻¹).val * ((V n a.1).val - 1)) := by
      rw [mul_sub, mul_one, neg_sub, ← Units.val_mul, ← hm, Units.val_one]
      rfl
    rw [e', Matrix.neg_apply, norm_neg]
    simpa using mul_le zero_le_one (pow_nonneg (norm_nonneg _) e) h1 (ha n hn) i k

theorem gen_fin (H : Subgroup (Γ p)) (hH : IsOpen (H : Set (Γ p))) :
    ∃ R : Finset (Γ p), (∀ r ∈ R, r ∈ H) ∧ ∀ {J : Type} (V : J → LRep p N),
      (∀ n, ∀ a ∈ H, ∀ b ∈ H, V n (a * b) = V n a * V n b) → (∀ n, ContinuousOn (fun g => (V n g).val) H) →
      (∀ n, ∀ g ∈ H, ∀ i k, ‖((V n g).val - 1) i k‖ ≤ ‖(p : PadicAlgCl p)‖) →
      ∀ (F : Finset J) (ε : ℝ), 0 < ε → ∀ g ∈ H, ∃ h ∈ Submonoid.closure (R : Set (Γ p)),
        ∀ n ∈ F, ∀ i k, ‖(V n h).val i k - (V n g).val i k‖ ≤ ε := by
  classical
  have hp : p.Prime := Fact.out
  have : NeZero p := ⟨hp.ne_zero⟩
  have hX := PeriodModule.ContinuousHomFiniteness.finite_continuousHomZMod (PhiModuleTheory.X.tateS p) (PhiModuleTheory.X.untAll p) hH
  have := hX.to_subtype
  let Θ : H → (PeriodModule.ContinuousHomModP.ContinuousHomZMod p H → ZMod p) := fun g ψ => ψ.1 g
  have : Nonempty H := ⟨1⟩
  let R' : Finset H := (Set.toFinite (Set.range Θ)).toFinset.image (Function.invFun Θ)
  refine ⟨R'.image Subtype.val, fun r hr => ?_, ?_⟩
  · obtain ⟨r', -, rfl⟩ := Finset.mem_image.1 hr
    exact r'.2
  intro J V hom cont one F ε hε g hg
  have hR : ∀ g : H, ∃ r ∈ R', ∀ ψ ∈ PeriodModule.ContinuousHomModP.ContinuousHomZMod p H, ψ g = ψ r := by
    intro g
    refine ⟨Function.invFun Θ (Θ g), ?_, fun ψ hψ => ?_⟩
    · exact Finset.mem_image.2 ⟨Θ g, (Set.toFinite _).mem_toFinset.2 ⟨g, rfl⟩, rfl⟩
    · exact (congrFun (Function.invFun_eq ⟨g, rfl⟩ : Θ (Function.invFun Θ (Θ g)) = Θ g) ⟨ψ, hψ⟩).symm
  obtain ⟨e, he⟩ := exists_pow_lt_of_lt_one hε (p_lt (p := p))
  let K := cong H V hom one F (e + 1)
  have h1 : ∀ n, ∀ g ∈ H, ∀ i k, ‖(V n g).val i k‖ ≤ 1 := fun n g hg i k => by
    rw [show (V n g).val i k = ((V n g).val - 1) i k + (1 : Matrix _ _ (PadicAlgCl p)) i k by simp]
    exact add_le ((one n g hg i k).trans p_lt.le) (one_apply_le i k)
  have hn : K.Normal := ⟨fun a ha b n hnF i k => by
    have hb := hom n _ b.2 _ (inv_mem b.2)
    have h0 : V n 1 = 1 := by
      have h := hom n 1 H.one_mem 1 H.one_mem
      rw [mul_one] at h
      exact left_eq_mul.1 h
    rw [mul_inv_cancel, h0] at hb
    have ex : (V n (b * a * b⁻¹ : H).1).val - 1 = (V n b.1).val * ((V n a.1).val - 1) * (V n b.1⁻¹).val := by
      rw [mul_sub, sub_mul, mul_one, ← Units.val_mul, ← Units.val_mul, ← Units.val_mul, ← hb, Units.val_one,
        ← hom n _ b.2 _ a.2, ← hom n _ (mul_mem b.2 a.2) _ (inv_mem b.2)]
      rfl
    rw [ex]
    have := mul_le (pow_nonneg (norm_nonneg _) (e + 1)) zero_le_one
      (fun i k => (mul_le zero_le_one (pow_nonneg (norm_nonneg _) (e + 1)) (h1 n b.1 b.2) (ha n hnF) i k).trans_eq (one_mul _))
      (h1 n b.1⁻¹ (inv_mem b.2)) i k
    rwa [mul_one] at this⟩
  have hK : IsOpen (K : Set H) := by
    have hs : (K : Set H) = ⋂ n ∈ F, ⋂ i, ⋂ k, (fun g : H => ((V n g.1).val - 1) i k) ⁻¹'
        Metric.closedBall 0 (‖(p : PadicAlgCl p)‖ ^ (e + 1)) := by
      ext g
      simp [K, cong]
    rw [hs]
    refine isOpen_biInter_finset fun n _ => isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun k => ?_
    refine (IsUltrametricDist.isOpen_closedBall _ (pow_pos p_pos _).ne').preimage ?_
    have hcn : Continuous fun g : H => (V n g.1).val := continuousOn_iff_continuous_restrict.1 (cont n)
    exact (hcn.sub continuous_const).matrix_elem i k
  have : CompactSpace H := isCompact_iff_compactSpace.1 (Subgroup.isClosed_of_isOpen H hH).isCompact
  have : Finite (H ⧸ K) := K.quotient_finite_of_isOpen hK
  have hP : IsPGroup p (H ⧸ K) := by
    intro x
    obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective x
    refine ⟨e, ?_⟩
    have hj : ∀ j : ℕ, ∀ n ∈ F, ∀ i k,
        ‖((V n (a ^ p ^ j : H).1).val - 1) i k‖ ≤ ‖(p : PadicAlgCl p)‖ ^ (j + 1) := by
      intro j n hnF
      induction j with
      | zero => simpa using one n a.1 a.2
      | succ j ih =>
        have hpw : ∀ (m : ℕ) (b : H), 0 < m → (V n (b ^ m : H).1).val = (V n b.1).val ^ m := by
          intro m b hm
          induction m with
          | zero => omega
          | succ m ihm =>
            rcases Nat.eq_zero_or_pos m with rfl | hm'
            · simp
            · rw [pow_succ, Subgroup.coe_mul, hom n _ (b ^ m).2 _ b.2, Units.val_mul, ihm hm', pow_succ]
        intro i k
        rw [pow_succ, pow_mul, hpw p _ hp.pos]
        exact pow_p_step ih i k
    rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]
    exact hj e
  let q : H →* H ⧸ K := QuotientGroup.mk' K
  have htop : Subgroup.closure (q '' (R' : Set H)) = ⊤ := by
    by_contra hne
    obtain hM | ⟨M, hM, hLM⟩ := eq_top_or_exists_le_coatom (Subgroup.closure (q '' (R' : Set H)))
    · exact hne hM
    have : Group.IsNilpotent (H ⧸ K) := hP.isNilpotent
    have hMn : M.Normal := Subgroup.NormalizerCondition.normal_of_coatom M Group.normalizerCondition_of_isNilpotent hM
    let π : H ⧸ K →* (H ⧸ K) ⧸ M := QuotientGroup.mk' M
    have : Nontrivial ((H ⧸ K) ⧸ M) := QuotientGroup.nontrivial_iff.2 hM.1
    have hP' : IsPGroup p ((H ⧸ K) ⧸ M) := hP.to_quotient M
    have : IsSimpleGroup ((H ⧸ K) ⧸ M) := ⟨fun S _ => by
      rcases (hM.le_iff (x := S.comap π)).1 (fun x hx => by simp [π, (QuotientGroup.eq_one_iff x).2 hx, S.one_mem]) with h | h
      · refine Or.inr ?_
        rw [← Subgroup.map_comap_eq_self_of_surjective (QuotientGroup.mk'_surjective M) S]
        change (S.comap π).map π = ⊤
        rw [h]
        exact Subgroup.map_top_of_surjective π (QuotientGroup.mk'_surjective M)
      · refine Or.inl ?_
        rw [← Subgroup.map_comap_eq_self_of_surjective (QuotientGroup.mk'_surjective M) S]
        change (S.comap π).map π = ⊥
        rw [h, Subgroup.map_eq_bot_iff, QuotientGroup.ker_mk']⟩
    have : Group.IsNilpotent ((H ⧸ K) ⧸ M) := hP'.isNilpotent
    have hcard : Nat.card ((H ⧸ K) ⧸ M) = p := by
      have := hP'.center_nontrivial
      have hC : IsPGroup p (Subgroup.center ((H ⧸ K) ⧸ M)) := hP'.to_subgroup _
      obtain ⟨a, ha0, ha⟩ := (hC.nontrivial_iff_card).1 this
      obtain ⟨z, hz⟩ := exists_prime_orderOf_dvd_card' p (G := Subgroup.center ((H ⧸ K) ⧸ M))
        (ha ▸ dvd_pow_self p ha0.ne')
      rw [← Subgroup.orderOf_coe] at hz
      have hzn : (Subgroup.zpowers z.1).Normal := ⟨fun x hx y => by
        obtain ⟨m, rfl⟩ := Subgroup.mem_zpowers_iff.1 hx
        have hc : y * z.1 ^ m = z.1 ^ m * y := Subgroup.mem_center_iff.1 (zpow_mem z.2 m) y
        rw [hc, mul_inv_cancel_right]
        exact zpow_mem (Subgroup.mem_zpowers _) m⟩
      rcases hzn.eq_bot_or_eq_top with h | h
      · rw [Subgroup.zpowers_eq_bot, ← orderOf_eq_one_iff, hz] at h
        exact absurd h hp.ne_one
      · rw [← Subgroup.card_top, ← h, Nat.card_zpowers, hz]
    have : IsCyclic ((H ⧸ K) ⧸ M) := isCyclic_of_prime_card hcard
    let eq1 := (zmodCyclicMulEquiv (G := (H ⧸ K) ⧸ M) inferInstance)
    let f : H → ZMod p := fun g => (ZMod.ringEquivCongr hcard) (Multiplicative.toAdd (eq1.symm (π (q g))))
    have hfC : f ∈ PeriodModule.ContinuousHomModP.ContinuousHomZMod p H := by
      refine ⟨fun a b => by simp [f], K.map H.subtype, ?_, ?_⟩
      · exact hH.isOpenMap_subtype_val _ hK
      · rintro g ⟨k, hk, hkg⟩
        obtain rfl : k = g := Subtype.ext hkg
        simp [f, q, (QuotientGroup.eq_one_iff k).2 hk]
    have hf0 : ∀ g : H, f g = 0 := fun g => by
      obtain ⟨r, hr, hrg⟩ := hR g
      rw [hrg f hfC]
      have : π (q r) = 1 := (QuotientGroup.eq_one_iff _).2 (hLM (Subgroup.subset_closure ⟨r, hr, rfl⟩))
      simp [f, this]
    refine hM.1 (eq_top_iff.2 fun x _ => ?_)
    obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective x
    have := hf0 a
    simp only [f, EmbeddingLike.map_eq_zero_iff, toAdd_eq_zero, EmbeddingLike.map_eq_one_iff] at this
    exact (QuotientGroup.eq_one_iff _).1 this
  have hmem : q ⟨g, hg⟩ ∈ Submonoid.closure (q '' (R' : Set H)) := by
    rw [← Subgroup.closure_toSubmonoid_of_finite, htop]
    trivial
  rw [← MonoidHom.map_mclosure] at hmem
  obtain ⟨h, hh, hhg⟩ := Submonoid.mem_map.1 hmem
  refine ⟨h.1, ?_, fun n hnF i k => ?_⟩
  · rw [Finset.coe_image]
    have := Submonoid.mem_map_of_mem H.subtype hh
    rwa [MonoidHom.map_mclosure] at this
  have hk := (QuotientGroup.eq (s := K)).1 hhg.symm n hnF
  have hmul := hom n g hg _ (mul_mem (inv_mem hg) h.2)
  rw [mul_inv_cancel_left] at hmul
  rw [← Matrix.sub_apply, show (V n h.1).val - (V n g).val = (V n g).val * ((V n (g⁻¹ * h.1)).val - 1) by
    rw [mul_sub, mul_one, ← Units.val_mul, ← hmul]]
  refine (mul_le zero_le_one (pow_nonneg (norm_nonneg _) (e + 1)) (h1 n g hg) hk i k).trans ?_
  rw [one_mul]
  exact ((pow_le_pow_of_le_one (norm_nonneg _) p_lt.le (by omega)).trans he.le)

end ArtinAllFieldsProofs.NoetherianSelection
