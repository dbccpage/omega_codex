import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.ModuloQMinusOne.MonomialMatrices
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.f44
open ArtinGalois.CyclicBaseChangeInputs ArtinGalois.ParahoricJacquetModule
variable {x : LocalCorrespondence.LF} {n : ℕ}

theorem exists_perm {k c : Matrix (Fin n) (Fin n) x.K} (hk : ∀ p q, Valued.v (k p q) ≤ 1)
    (hc : ∀ p q, Valued.v (c p q) ≤ 1) (h : k * c = 1) :
    ∃ σ : Equiv.Perm (Fin n), ∀ j, Valued.v (k (σ j) j) = 1 := by
  have hsign : ∀ (σ : Equiv.Perm (Fin n)) (z : x.K), Valued.v (Equiv.Perm.sign σ • z) = Valued.v z := fun σ z => by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
  by_contra hno
  push Not at hno
  have hk' : Valued.v k.det < 1 := by
    rw [det_apply]
    refine Valuation.map_sum_lt _ one_ne_zero fun σ _ => ?_
    obtain ⟨j, hj⟩ := hno σ
    rw [hsign, map_prod, ← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
    exact lt_le (lt_of_le_of_ne (hk _ _) hj) (Finset.prod_le_one' fun a _ => hk _ _)
  have hc' : Valued.v c.det ≤ 1 := by
    rw [det_apply]
    refine Valuation.map_sum_le _ fun σ _ => ?_
    rw [hsign, map_prod]
    exact Finset.prod_le_one' fun a _ => hc _ _
  have := lt_le hk' hc'
  rw [← map_mul, ← det_mul, h, det_one, map_one] at this
  exact lt_irrefl _ this

theorem exists_sort {i : ℕ} {k c : Matrix (Fin n) (Fin n) x.K} (hk : ∀ p q, Valued.v (k p q) ≤ 1)
    (hc : ∀ p q, Valued.v (c p q) ≤ 1) (h : k * c = 1)
    (hE : ∀ a p q : Fin n, i ≤ p.val → q.val < i → Valued.v (c p a * k a q) < 1) :
    ∃ σ : Equiv.Perm (Fin n), ∀ a q : Fin n, i ≤ a.val → q.val < i → Valued.v (k (σ a) q) < 1 := by
  obtain ⟨σ, hσ⟩ := exists_perm hk hc h
  obtain ⟨τ, hτ⟩ := exists_perm hc hk (mul_eq_one_comm.1 h)
  refine ⟨σ, fun a q ha hq => lt_of_le_of_ne (hk _ _) fun he => ?_⟩
  let S : Finset (Fin n) := Finset.univ.filter fun b => ∃ q : Fin n, q.val < i ∧ Valued.v (k b q) = 1
  have h1 : ∀ b ∈ S, (τ b).val < i := fun b hb => by
    obtain ⟨q, hq, hb⟩ := (Finset.mem_filter.1 hb).2
    by_contra hn
    have := hE b (τ b) q (not_lt.1 hn) hq
    rw [map_mul, hτ, hb, one_mul] at this
    exact lt_irrefl _ this
  have h2 : S.image (τ.trans σ) = S := by
    refine Finset.eq_of_subset_of_card_le (fun b hb => ?_) ?_
    · obtain ⟨d, hd, rfl⟩ := Finset.mem_image.1 hb
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, τ d, h1 d hd, hσ _⟩
    · rw [Finset.card_image_of_injective _ (Equiv.injective _)]
  have hS : σ a ∈ S.image (τ.trans σ) := by
    rw [h2]; exact Finset.mem_filter.2 ⟨Finset.mem_univ _, q, hq, he⟩
  obtain ⟨d, hd, hd'⟩ := Finset.mem_image.1 hS
  have := h1 d hd
  rw [σ.injective (show σ (τ d) = σ a from hd')] at this
  omega

theorem v_zpow {ϖ : x.Kˣ} (hϖ : RamanujanSelberg.Unif x.v ϖ) (e : ℤ) :
    Valued.v ((ϖ ^ e : x.Kˣ) : x.K) = WithZero.exp (-e) := by
  rw [Units.val_zpow_eq_zpow_val, map_zpow₀, show Valued.v (ϖ : x.K) = _ from hϖ, ← WithZero.exp_zsmul]
  simp

theorem exists_mono {i : ℕ} {ϖ : x.Kˣ} (hϖ : RamanujanSelberg.Unif x.v ϖ) (h : G x n)
    (hA : ∀ a p q, Valued.v ((h⁻¹).val p a * h.val a q) ≤ 1)
    (hB : ∀ a p q : Fin n, i ≤ p.val → q.val < i → Valued.v ((h⁻¹).val p a * h.val a q) < 1) :
    ∃ w : G x n, Mono ϖ w ∧ w⁻¹ * h ∈ J1g (x := x) (n := n) i := by
  have hrow : ∀ a, ∃ z : ℤ, (∀ q, Valued.v (h.val a q) ≤ WithZero.exp (-z)) ∧
      ∃ q, Valued.v (h.val a q) = WithZero.exp (-z) := fun a => by
    haveI : Nonempty (Fin n) := ⟨a⟩
    obtain ⟨q, hq⟩ := Finite.exists_max fun q => Valued.v (h.val a q)
    have hne : Valued.v (h.val a q) ≠ 0 := fun h0 => by
      have hz : ∀ r, h.val a r = 0 := fun r => (Valuation.zero_iff _).1 (le_antisymm (h0 ▸ hq r) zero_le)
      have := congrFun (congrFun h.mul_inv a) a
      simp [mul_apply, hz] at this
    refine ⟨-WithZero.log (Valued.v (h.val a q)), ?_, q, ?_⟩
    · simpa [WithZero.exp_log hne] using hq
    · simp [WithZero.exp_log hne]
  choose e he qa hqa using hrow
  let k : Matrix (Fin n) (Fin n) x.K := Matrix.of fun a q => ((ϖ ^ (-e a) : x.Kˣ) : x.K) * h.val a q
  let c : Matrix (Fin n) (Fin n) x.K := Matrix.of fun p a => (h⁻¹).val p a * ((ϖ ^ e a : x.Kˣ) : x.K)
  have hk : ∀ a q, Valued.v (k a q) ≤ 1 := fun a q => by
    rw [show k a q = _ * _ from rfl, map_mul, v_zpow hϖ]
    calc _ ≤ WithZero.exp (- -e a) * WithZero.exp (-e a) := mul_le_mul_right (he a q) _
      _ = 1 := by rw [← WithZero.exp_add]; simp
  have hc : ∀ p a, Valued.v (c p a) ≤ 1 := fun p a => by
    rw [show c p a = _ * _ from rfl, map_mul, v_zpow hϖ, ← hqa a, ← map_mul]
    exact hA a p (qa a)
  have hkc : k * c = 1 := by
    refine Matrix.ext fun a b => ?_
    have h1 := congrFun (congrFun h.mul_inv a) b
    rw [mul_apply] at h1 ⊢
    calc ∑ r, k a r * c r b
        = ((ϖ ^ (-e a) : x.Kˣ) : x.K) * (∑ r, h.val a r * (h⁻¹).val r b) * ((ϖ ^ e b : x.Kˣ) : x.K) := by
          rw [Finset.mul_sum, Finset.sum_mul]
          exact Finset.sum_congr rfl fun r _ => by simp only [k, c, of_apply]; ring
      _ = (1 : Matrix (Fin n) (Fin n) x.K) a b := by
          rw [h1, one_apply]; split_ifs with hab
          · subst hab; rw [mul_one, ← Units.val_mul, ← _root_.zpow_add, neg_add_cancel, zpow_zero, Units.val_one]
          · simp
  have hE : ∀ a p q : Fin n, i ≤ p.val → q.val < i → Valued.v (c p a * k a q) < 1 := fun a p q hp hq => by
    have : c p a * k a q = (h⁻¹).val p a * h.val a q := by
      simp only [k, c, of_apply]
      rw [mul_assoc, ← mul_assoc ((ϖ ^ e a : x.Kˣ) : x.K), ← Units.val_mul, ← _root_.zpow_add, add_neg_cancel, zpow_zero,
        Units.val_one, one_mul]
    rw [this]; exact hB a p q hp hq
  obtain ⟨σ, hσ⟩ := exists_sort hk hc hkc hE
  let M : Matrix (Fin n) (Fin n) x.K := Matrix.of fun a b => if σ b = a then ((ϖ ^ e (σ b) : x.Kˣ) : x.K) else 0
  let N : Matrix (Fin n) (Fin n) x.K := Matrix.of fun a b => if σ a = b then ((ϖ ^ (-e (σ a)) : x.Kˣ) : x.K) else 0
  have hNM : N * M = 1 := by
    refine Matrix.ext fun a b => ?_
    rw [mul_apply, Finset.sum_eq_single (σ a)]
    · simp only [N, M, of_apply, if_true, one_apply]
      by_cases hab : a = b
      · subst hab; rw [if_pos rfl, if_pos rfl, ← Units.val_mul, ← _root_.zpow_add, neg_add_cancel, zpow_zero, Units.val_one]
      · rw [if_neg hab, if_neg (fun h => hab (σ.injective h.symm)), mul_zero]
    · intro r _ hr; simp only [N, of_apply, if_neg (Ne.symm hr), zero_mul]
    · simp
  let w : G x n := ⟨M, N, mul_eq_one_comm.1 hNM, hNM⟩
  refine ⟨w, ⟨σ, fun b => e (σ b), fun a b => rfl⟩, ?_⟩
  have hg : ∀ a q, (w⁻¹ * h).val a q = k (σ a) q := fun a q => by
    show (N * h.val) a q = _
    rw [mul_apply, Finset.sum_eq_single (σ a)]
    · simp [N, k]
    · intro r _ hr; simp only [N, of_apply, if_neg (Ne.symm hr), zero_mul]
    · simp
  have hg' : ∀ p b, ((w⁻¹ * h)⁻¹).val p b = c p (σ b) := fun p b => by
    rw [_root_.mul_inv_rev, inv_inv]
    show ((h⁻¹).val * M) p b = _
    rw [mul_apply, Finset.sum_eq_single (σ b)]
    · simp [M, c]
    · intro r _ hr; simp only [M, of_apply, if_neg (Ne.symm hr), mul_zero]
    · simp
  refine mem_parahoricSubgroup.2 ⟨mem_integralGL_iff_entries.2 ⟨fun a q => ?_, fun p b => ?_⟩, fun a q => ?_, fun a q ha hq => ?_⟩
  · rw [hg]; exact hk _ _
  · rw [hg']; exact hc _ _
  · rw [hg]; exact hk _ _
  · rw [hg]; exact hσ a q ha hq

theorem mono_of_sep {i : ℕ} {ϖ : x.Kˣ} (hϖ : RamanujanSelberg.Unif x.v ϖ) (h : G x n)
    (sep : ∀ a b : Fin n, a ≠ b → ∃ t : Fin n → (O x)ˣ,
      h⁻¹ * D t * h ∈ J1g (x := x) (n := n) i ∧
        IsLocalRing.residue (O x) (t a : O x) ≠ IsLocalRing.residue (O x) (t b : O x)) :
    ∃ w : G x n, Mono ϖ w ∧ w⁻¹ * h ∈ J1g (x := x) (n := n) i := by
  let P : (Fin n → x.K) → Prop := fun d => IsBlockTriangularModMaximalIdeal i ((h⁻¹).val * diagonal d * h.val)
  have Pmul : ∀ d d', P d → P d' → P (d * d') := fun d d' hd hd' => by
    have := IsBlockTriangularModMaximalIdeal.mul hd hd'
    simp only [P] at this ⊢
    convert this using 1
    rw [show diagonal (d * d') = diagonal d * diagonal d' by rw [diagonal_mul_diagonal]; rfl]
    simp only [mul_assoc, Units.mul_inv_cancel_left]
  have Pone : P 1 := by
    simp only [P, diagonal_one', mul_one, Units.inv_mul]; exact IsBlockTriangularModMaximalIdeal.one i
  have Pe : ∀ a, P (Pi.single a 1) := fun a => by
    let f : Fin n → Fin n → x.K := fun b =>
      if hb : a = b then 1 else
        let t := Classical.choose (sep a b hb)
        fun r => (((t a : O x) : x.K) - ((t b : O x) : x.K))⁻¹ * (((t r : O x) : x.K) - ((t b : O x) : x.K))
    have key : ∀ b, P (f b) ∧ f b a = 1 ∧ (a ≠ b → f b b = 0) := fun b => by
      by_cases hb : a = b
      · simp only [f, dif_pos hb]; exact ⟨Pone, rfl, fun h => absurd hb h⟩
      simp only [f, dif_neg hb]
      obtain ⟨ht, hne⟩ := Classical.choose_spec (sep a b hb)
      generalize Classical.choose (sep a b hb) = t at ht hne
      have hu : Valued.v (((t a : O x) : x.K) - ((t b : O x) : x.K)) = 1 := by
        refine le_antisymm ((t a : O x) - (t b : O x)).2 (not_lt.1 fun hl => hne (sub_eq_zero.1 ?_))
        rw [← map_sub]; exact (AutomorphyLiftingStatement.nonunit_iff x.v _).2 hl
      refine ⟨?_, inv_mul_cancel₀ (fun h0 => by simp [h0] at hu), fun _ => by simp⟩
      have h1 : P fun r => ((t r : O x) : x.K) := (mem_parahoricSubgroup.1 ht).2
      have h2 := (IsBlockTriangularModMaximalIdeal.add h1 (IsBlockTriangularModMaximalIdeal.smul Pone (c := -((t b : O x) : x.K)) (by rw [Valuation.map_neg]; exact (t b : O x).2))).smul
        (c := (((t a : O x) : x.K) - ((t b : O x) : x.K))⁻¹) (by rw [map_inv₀, hu, inv_one])
      simp only [P] at h2 ⊢
      convert h2 using 1
      rw [← Matrix.smul_mul, ← Matrix.mul_smul, ← Matrix.add_mul, ← Matrix.mul_add, ← Matrix.smul_mul, ← Matrix.mul_smul]
      congr 2
      refine Matrix.ext fun p q => ?_
      by_cases hpq : p = q
      · subst hpq
        simp only [Matrix.smul_apply, Matrix.add_apply, diagonal_apply_eq, Pi.one_apply, smul_eq_mul]
        ring
      · simp [hpq]
    have hp : P (∏ b, f b) := Finset.prod_induction f P Pmul Pone fun b _ => (key b).1
    have : (∏ b, f b) = Pi.single a 1 := by
      refine funext fun r => ?_
      rw [Finset.prod_apply]
      by_cases hr : r = a
      · subst hr; rw [Pi.single_eq_same]; exact Finset.prod_eq_one fun b _ => (key b).2.1
      · rw [Pi.single_eq_of_ne hr]; exact Finset.prod_eq_zero (Finset.mem_univ r) ((key r).2.2 (Ne.symm hr))
    rwa [this] at hp
  have hentry : ∀ a p q, ((h⁻¹).val * (diagonal (Pi.single a 1) : Matrix (Fin n) (Fin n) x.K) * h.val) p q = (h⁻¹).val p a * h.val a q :=
    fun a p q => by
      rw [mul_apply, Finset.sum_eq_single a]
      · simp
      · intro r _ hr; simp [hr]
      · simp
  exact exists_mono hϖ h (fun a p q => hentry a p q ▸ (Pe a).1 p q)
    fun a p q hp hq => hentry a p q ▸ (Pe a).2 p q hp hq

end ArtinGaloisProofs.f44
