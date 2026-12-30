import Gln.ArtinConjecture.AllFieldsProofs.CrystallineLifting.WeightAndLatticeChoice.LatticeCongruence
import Gln.ArtinConjecture.AllFieldsProofs.DeformationComponents.WeightChoice.CharacterExists
import Gln.ArtinConjecture.AllFieldsProofs.DeformationComponents.WeightChoice.UnramifiedExists
import Gln.ArtinConjecture.AllFieldsProofs.DeformationComponents.WeightChoice.BaseFieldEquality
import Gln.ArtinConjecture.AllFieldsProofs.DeformationComponents.WeightChoice.SelmerSequence

noncomputable section
namespace ArtinAllFieldsProofs.WeightLatticeChoice
open ArtinAllFields.EF ArtinAllFields.EF.EveryFieldAutomorphy ArtinSoluble ArtinSoluble.L ArtinAllFieldsProofs.CrystallinePath Filter Polynomial
variable {p : ℕ} [Fact p.Prime] (C : Const p)

theorem h_anti {i j : Fin C.N} (h : i < j) : C.h j + 2 ≤ C.h i := by
  have hp := C.B.seven_le
  have := Nat.le_of_dvd C.κ_pos C.dvd_κ
  have : 1 ≤ p ^ 2 - 1 := by have : 7 ≤ p ^ 2 := hp.trans (Nat.le_self_pow two_ne_zero p); omega
  have k2 : (2 : ℤ) ≤ C.κ := by omega
  have d : (1 : ℤ) ≤ (j.val : ℤ) - i.val := by have : i.val < j.val := h; omega
  simp only [ArtinAllFields.EF.Const.h]
  nlinarith

theorem fix_root (γ : PadicHodge.Γ p) : γ (C.B.j C.B.root) = C.B.j C.B.root ↔ γ ∈ H0 p := by
  rw [H0, k0_eq C, IntermediateField.mem_fixingSubgroup_iff]
  refine ⟨fun h x hx => ?_, fun h => h _ (IntermediateField.subset_adjoin _ _ rfl)⟩
  induction hx using IntermediateField.adjoin_induction with
  | mem x hx => rw [Set.mem_singleton_iff.1 hx]; exact h
  | algebraMap x => exact AlgEquiv.commutes γ x
  | add x y _ _ a b => rw [map_add, a, b]
  | inv x _ a => rw [map_inv₀, a]
  | mul x y _ _ a b => rw [map_mul, a, b]

theorem H0_eq : H0 p = (UnramifiedQuadraticBase C).fixingSubgroup := by rw [H0, k0_eq C]

theorem sub_H0 {𝒦 : PField p} (le : UnramifiedQuadraticBase C ≤ 𝒦) : 𝒦.fixingSubgroup ≤ H0 p := by
  rw [H0_eq C]; exact IntermediateField.fixingSubgroup_le le

variable {χ : PadicHodge.Γ p → (PadicHodge.Qp p)ˣ} {u : Fin C.N → PadicHodge.Γ p → (PadicHodge.Qp p)ˣ} {w : ℕ} {V : PadicHodge.LRep p C.N}

theorem on_K (G : Good (n := 2 * C.b) C.h χ u w V) (𝒦 : PField p) [FiniteDimensional ℚ_[p] 𝒦] (le : UnramifiedQuadraticBase C ≤ 𝒦) :
    IsCrys 𝒦 (hodge C w) V ∧ ∃ m A, 0 < m ∧ resDeg 𝒦 = 2 * m ∧ EichlerShimuraIwahori.ResidueFieldDegreeDivides 𝒦.fixingSubgroup (2 * m) ∧
      EichlerShimuraIwahori.HasFrobeniusMatrix 𝒦.fixingSubgroup V (2 * m) A ∧
      A.charpoly = ∏ j : Fin C.N, (X - Polynomial.C ((rt (n := 2 * C.b) C.h w j) ^ m)) := by
  obtain ⟨hc, hh⟩ := htRes (sub_H0 C le) (isOpen_fix 𝒦) 1 (V := V) (V' := V) (fun g _ => by simp) G.crys _ G.ht
  refine ⟨⟨hc, fun γ => ?_⟩, ?_⟩
  · have e : hodge C w γ = htn C.h w γ := by
      funext i
      have i0 : i = 0 ↔ i.val = 0 := Fin.ext_iff
      by_cases hi : i.val = 0 <;> by_cases hg : γ ∈ H0 p <;> simp [hodge, htn, fix_root C, i0, hi, hg]
    rw [e]; exact hh γ
  · obtain ⟨m, m0, em, rd⟩ := resDeg_spec 𝒦 (sub_H0 C le)
    obtain ⟨A, hA, hc'⟩ := G.roots
    exact ⟨m, A ^ m, m0, em, rd, frobeniusMatrix_restrict_pow (sub_H0 C le) hA m, charpoly_pow hc' m (rt_pow_injective _ _ m0)⟩

theorem psiRoots_prod (𝒦 : PField p) {m : ℕ} (em : resDeg 𝒦 = 2 * m) (ev : 2 ∣ w) :
    ∏ i, (X - Polynomial.C (psiRoots C 𝒦 w (basePointMarks C 𝒦) i)) =
      ∏ j : Fin C.N, (X - Polynomial.C ((rt (n := 2 * C.b) C.h w j) ^ m)) := by
  show ∏ i : Fin (2 * C.b + 1), _ = ∏ j : Fin (2 * C.b + 1), _
  rw [Fin.prod_univ_succ, Fin.prod_univ_castSucc (n := 2 * C.b), mul_comm]
  obtain ⟨v, rfl⟩ := ev
  have hm : resDeg 𝒦 / 2 = m := by omega
  congr 1
  · refine Finset.prod_congr rfl fun i _ => ?_
    congr 2
    simp only [psiRoots, basePointMarks, zs, rt, Fin.val_succ, Nat.succ_ne_zero, if_false, Nat.add_sub_cancel,
      (Fin.castSucc_lt_last i).ne, sub_zero]
    rw [hm, em, mul_pow]
    congr 1
    rw [← zpow_natCast, ← zpow_mul]
    congr 1
    push_cast
    ring_nf
    rfl
  · congr 2
    simp only [psiRoots, basePointMarks, zs, rt, Fin.val_zero, if_true]
    rw [hm, em, mul_pow, Nat.mul_div_cancel_left v two_pos]
    congr 1
    rw [← zpow_natCast, ← zpow_mul]
    congr 1
    push_cast
    ring

theorem baseRep (G : Good (n := 2 * C.b) C.h χ u w V) (wt : (p ^ 2 - 1) ∣ w ∧
      (w = 0 ∨ 2 * (C.h 0 - C.h (Fin.last (2 * C.b))) < (w : ℤ)) ∧ p ^ 2 ∣ w) (ev : 2 ∣ w)
    (one : ∀ g ∈ H0 p, (p : ℤ_[p]) ∣ (epsL g : ℤ_[p]) - 1 → ∀ i j, ‖((V g).val - 1) i j‖ ≤ ‖(p : PadicHodge.Qp p)‖)
    (𝒦 : PField p) [FiniteDimensional ℚ_[p] 𝒦] (big : Big C 𝒦) : BaseRep C 𝒦 w V := by
  obtain ⟨hc, m, A, -, em, -, hA, hcp⟩ := on_K C G 𝒦 big.1
  refine ⟨wt, hc, ⟨A, ?_, ?_⟩, fun s hs i j => one s (sub_H0 C big.1 hs) (big.2 s hs) i j⟩
  · rw [em]
    exact PeriodModule.PeriodDataCongruence.frobeniusMatrix_of_eqOn 𝒦.fixingSubgroup V _ _ A (fun g hg => by
      ext i j
      simp only [toL, hg, dite_true]
      rw [dif_pos ((Matrix.isUnit_iff_isUnit_det _).1 (V g).isUnit)]
      rfl) hA
  · rw [psiRoots_prod C 𝒦 em ev]; exact hcp

theorem sumAndPoleConditionAt_of_good (G : Good (n := 2 * C.b) C.h χ u w V) (hχ : IsChi χ)
    (hu : ∀ j : Fin C.N, IsUnr (u j) ((1 + (p : PadicHodge.Qp p)) ^ 2 ^ (j.val + 1))) : SumAndPoleConditionAt C w V :=
  ⟨G.coef, χ, hχ, u, hu, fun g hg i j h => G.sum g hg i j h, G.pole⟩

theorem sum_lt (hw : 0 < w) (T : Finset (Fin C.N)) (t1 : T.card < C.N) :
    ∑ j ∈ T, (2 * C.h j + if j = Fin.last (2 * C.b) then (w : ℤ) else 0) <
      w + 2 * ∑ i with i.val < T.card, C.h i := by
  let F : Finset (Fin C.N) := Finset.univ.filter fun i => i.val < T.card
  have cF : F.card = T.card := by simp [F, Fin.card_filter_val_lt]; omega
  let c : ℤ := C.h ⟨T.card, t1⟩
  have cd : (T \ F).card = (F \ T).card := Finset.card_sdiff_comm cF.symm
  have hT : ∀ j ∈ T \ F, C.h j - c ≤ 0 := fun j hj => by
    simp [F] at hj
    rcases hj.2.eq_or_lt with e | e
    · simp [c, e]
    · have := h_anti C (i := ⟨T.card, t1⟩) (j := j) e; omega
  have hF : ∀ j ∈ F \ T, 0 < C.h j - c := fun j hj => by
    simp [F] at hj
    have := h_anti C (i := j) (j := ⟨T.card, t1⟩) hj.1; omega
  have s1 := Finset.sum_nonpos hT
  have s2 := Finset.sum_nonneg fun j hj => (hF j hj).le
  have key : ∑ j ∈ T, C.h j - ∑ j ∈ F, C.h j = ∑ j ∈ T \ F, (C.h j - c) - ∑ j ∈ F \ T, (C.h j - c) := by
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.sum_const, cd,
      ← Finset.sum_sdiff_sub_sum_sdiff]
    ring
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_ite_eq']
  change _ < _ + 2 * ∑ j ∈ F, C.h j
  by_cases hl : Fin.last (2 * C.b) ∈ T
  · rw [if_pos hl]
    have lF : Fin.last (2 * C.b) ∉ F := by
      have : C.N = 2 * C.b + 1 := rfl
      simp [F]; omega
    have ne : (F \ T).Nonempty := Finset.card_pos.1
      (cd ▸ Finset.card_pos.2 ⟨_, Finset.mem_sdiff.2 ⟨hl, lF⟩⟩)
    have := Finset.sum_pos hF ne
    linarith
  · rw [if_neg hl]
    have : (0 : ℤ) < w := by exact_mod_cast hw
    linarith

theorem unbroken (G : Good (n := 2 * C.b) C.h χ u w V) (hw : 0 < w) (𝒦 : PField p) [FiniteDimensional ℚ_[p] 𝒦]
    (le : UnramifiedQuadraticBase C ≤ 𝒦) : Unbroken C w 𝒦 V := by
  classical
  obtain ⟨hc, m, A, m0, -, rd, hA, hcp⟩ := on_K C G 𝒦 le
  refine ⟨le (IntermediateField.subset_adjoin _ _ rfl), hc, 2 * m, A, rd, hA, fun s hs s0 s1 => ?_⟩
  let R : Fin C.N → PadicHodge.Qp p := fun j => (rt (n := 2 * C.b) C.h w j) ^ m
  have inj : Function.Injective R := rt_pow_injective _ _ m0
  have e : A.charpoly.roots = Finset.univ.val.map R := by
    rw [hcp]
    show (Finset.univ.prod fun j => X - Polynomial.C (R j)).roots = _
    rw [Finset.prod_eq_multiset_prod]
    show (Multiset.map ((fun a => X - Polynomial.C a) ∘ R) Finset.univ.val).prod.roots = _
    rw [← Multiset.map_map, roots_multiset_prod_X_sub_C]
  rw [e] at hs
  obtain ⟨T, rfl⟩ : ∃ T : Finset (Fin C.N), s = T.val.map R := by
    refine ⟨Finset.univ.filter fun j => R j ∈ s, ((Multiset.nodup_of_le hs ((Finset.univ.nodup.map inj))).ext
      (Multiset.Nodup.map inj (Finset.nodup _))).2 fun a => ?_⟩
    simp only [Multiset.mem_map, Finset.mem_val, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ha => by
      obtain ⟨j, -, rfl⟩ := Multiset.mem_map.1 (Multiset.mem_of_le hs ha)
      exact ⟨j, ha, rfl⟩, fun ⟨j, hj, ej⟩ => ej ▸ hj⟩
  rw [Multiset.card_map] at s0 s1 ⊢
  change ‖∏ j ∈ T, R j‖ ^ 2 < _
  have hp := (Fact.out : p.Prime)
  have en : ‖∏ j ∈ T, R j‖ ^ 2 =
      (p : ℝ) ^ (((2 * m : ℕ) : ℤ) * ∑ j ∈ T, (2 * C.h j + if j = Fin.last (2 * C.b) then (w : ℤ) else 0)) := by
    rw [norm_prod, ← Finset.prod_pow, Finset.mul_sum]
    have p0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hp.ne_zero
    clear s0 s1 hs
    induction T using Finset.induction with
    | empty => simp
    | insert a T ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha, zpow_add₀ p0]
      congr 1
      · simp only [R, norm_frobeniusRoot_pow]
        rw [← zpow_natCast, ← zpow_mul]
        congr 1
        push_cast
        ring_nf
  rw [en]
  refine zpow_lt_zpow_right₀ (by exact_mod_cast hp.one_lt) (mul_lt_mul_of_pos_left ?_ (by exact_mod_cast (by omega : 0 < 2 * m)))
  exact sum_lt C hw T s1

theorem main : ST.divisibleWeightExists (p := p) := by
  intro C d hd
  have hp := (Fact.out : p.Prime)
  have odd : p ≠ 2 := C.B.odd
  obtain ⟨χ, hχ⟩ := chi_exists (p := p)
  let z : ℕ → ℤ_[p] := fun j => (1 + (p : ℤ_[p])) ^ 2 ^ (j + 1)
  have hz : ∀ j, (p : ℤ_[p]) ∣ z j - 1 := fun j => by
    simpa [z] using sub_one_dvd_pow_sub_one (1 + (p : ℤ_[p])) (2 ^ (j + 1))
  choose u hu using fun j : Fin C.N => unr_exists (p := p) (z j.val) (hz j.val)
  have hu' : ∀ j : Fin C.N, IsUnr (u j) ((1 + (p : PadicHodge.Qp p)) ^ 2 ^ (j.val + 1)) := fun j => by
    convert hu j
    simp [z, map_pow]
  let K : ℕ := (2 * (C.h 0 - C.h (Fin.last (2 * C.b)))).toNat
  let w₀ : ℕ → ℕ := fun k => d * (2 * (p ^ 2 - 1)) * p ^ (k + 2) * (K + 1)
  have q : 0 < p ^ 2 - 1 := by have := Nat.one_lt_pow two_ne_zero hp.one_lt; omega
  have mono : StrictMono w₀ := fun a b hab => by
    exact Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_right hp.one_lt (by omega))
      (Nat.mul_pos hd (by omega))) (by omega)
  have dp : ∀ k, p ^ (k + 2) ∣ w₀ k := fun k => (dvd_mul_left _ _).mul_right _
  have d2 : ∀ k, 2 * (p ^ 2 - 1) ∣ w₀ k := fun k => ((dvd_mul_left _ _).mul_right _).mul_right _
  have dd : ∀ k, d ∣ w₀ k := fun k => (((dvd_mul_right _ _)).mul_right _).mul_right _
  have big : ∀ k, 2 * (C.h 0 - C.h (Fin.last (2 * C.b))) < (w₀ k : ℤ) := fun k => by
    have : K + 1 ≤ w₀ k := Nat.le_mul_of_pos_left _ (Nat.mul_pos (Nat.mul_pos hd (by omega)) (pow_pos hp.pos _))
    omega
  have lim : ∀ m : ℕ, ∀ᶠ k in atTop, p ^ m ∣ w₀ k := fun m =>
    eventually_atTop.2 ⟨m, fun k hk => (pow_dvd_pow p (by omega)).trans (dp k)⟩
  obtain ⟨φ, hφ, Vs, Vinf, Ginf, Gs, tri, lim', int1, one⟩ :=
    family (n := 2 * C.b) (by have := C.two_le; omega) C.h (fun i j h => h_anti C h) odd hχ hu' w₀
      (fun k => (dvd_mul_left _ 2).trans (d2 k)) big lim
  obtain ⟨S, -, hS, hseq⟩ := subsequenceSelection C (fun k => w₀ (φ k)) Vs Vinf
    (fun k => by rw [← H0_eq C]; exact (Gs k).crys.1)
    (by rw [← H0_eq C]; exact Ginf.crys.1)
    (fun k g hg i j => by
      rw [← H0_eq C] at hg
      exact ⟨by rw [← k0_eq C]; exact (Gs k).coef g hg i j, (int1 k g hg i j).1⟩)
    (fun g hg i j => by
      rw [← H0_eq C] at hg
      exact ⟨by rw [← k0_eq C]; exact Ginf.coef g hg i j, (int1 0 g hg i j).2⟩)
    (fun ε hε => by rw [← H0_eq C]; exact lim' ε hε)
    (fun k g hg he i j => one k g (by rwa [H0_eq C]) he i j)
    (fun k => (pow_dvd_pow p (by omega)).trans (dp (φ k)))
    (fun m => hφ.tendsto_atTop.eventually (lim m)) Set.univ Set.infinite_univ
  obtain ⟨n₁, hn₁⟩ := hS.nonempty
  have pos : ∀ k, 0 < w₀ k := fun k => Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hd (by omega)) (pow_pos hp.pos _)) (by omega)
  refine ⟨fun k => w₀ (φ k), Vs, Vinf, S, n₁, hS, hn₁, dd _, d2 _, pos _, hseq,
    fun a _ b _ ab e => ab (hφ.injective (mono.injective e)), fun 𝒦 fd bK => ?_, fun 𝒦 fd le => ?_⟩
  · have := fd
    refine ⟨fun k _ => ⟨baseRep C (Gs k) ⟨(dvd_mul_left _ 2).trans (d2 _), Or.inr (big _),
      (pow_dvd_pow p (by omega)).trans (dp (φ k))⟩ ((dvd_mul_right 2 _).trans (d2 _))
      (fun g hg he i j => (one k g hg he i j).1) 𝒦 bK, sumAndPoleConditionAt_of_good C (Gs k) hχ hu'⟩,
      baseRep C Ginf ⟨dvd_zero _, Or.inl rfl, dvd_zero _⟩ (dvd_zero _)
        (fun g hg he i j => (one 0 g hg he i j).2) 𝒦 bK,
      sumAndPoleConditionAt_of_good C Ginf hχ hu', fun s hs i j ji => (tri s (sub_H0 C bK.1 hs) i j).1 ji, fun s i => ?_⟩
    have hs := sub_H0 C bK.1 s.2
    obtain ⟨m, -, em, -⟩ := resDeg_spec 𝒦 (sub_H0 C bK.1)
    have e : (Vinf s.1).val i i = toQ (epsL s.1) ^ C.h i * (u i s.1 : PadicHodge.Qp p) := by
      rw [(tri s.1 hs i i).2]
      simp [ps, Units.val_zpow_eq_zpow_val]
      rfl
    refine ⟨fun h0 => ?_, fun hr => ?_⟩
    · rw [e, hasDeg_val (hu' i) (m := 0) h0, pow_zero, mul_one]
    · rw [em] at hr
      rw [e, hasDeg_val (hu' i) hr, basePointMarks, zs, em, Nat.mul_div_cancel_left m two_pos]
  · have := fd
    exact unbroken C (Gs n₁) (pos _) 𝒦 le

end ArtinAllFieldsProofs.WeightLatticeChoice
