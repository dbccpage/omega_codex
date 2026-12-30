import Gln.AbelianVarieties.MumfordTate.TateForms.Motives.HodgeTensors.Defs
import Gln.AbelianVarieties.MumfordTate.TateForms.Lattices.PadicSpan.ShortVectorInBox

open Complex Matrix
open scoped NumberField

namespace MumfordTateTateForms

variable {g n : ℕ}

theorem lmC9_ev_mul {S J : Type} [CommRing S] [Fintype J] [DecidableEq J]
    (w : (J → Fin n) → S) (A B : Matrix (Fin n) (Fin n) S) (I : J → Fin n) :
    ev (ev w A) B I = ev w (A * B) I := by
  simp only [ev, Matrix.mul_apply, Finset.sum_mul, Fintype.prod_sum, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.prod_mul_distrib]; ring

theorem lmC9_ev_diag {S J : Type} [CommRing S] [Fintype J] [DecidableEq J]
    (x : (J → Fin n) → S) (d : Fin n → S) (I : J → Fin n) :
    ev x (diagonal d) I = x I * ∏ s, d (I s) := by
  unfold ev
  rw [Finset.sum_eq_single I]
  · simp [Matrix.diagonal_apply_eq]
  · intro i _ hi
    obtain ⟨s, hs⟩ := Function.ne_iff.1 hi
    exact mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_univ s) (Matrix.diagonal_apply_ne _ hs))
  · intro h; exact absurd (Finset.mem_univ I) h

theorem lmC9_ev_one {S J : Type} [CommRing S] [Fintype J] [DecidableEq J]
    (x : (J → Fin n) → S) (I : J → Fin n) : ev x 1 I = x I := by
  rw [← Matrix.diagonal_one, lmC9_ev_diag]; simp

theorem lmC9_ev_smul {S J : Type} [CommRing S] [Fintype J] [DecidableEq J]
    (c : S) (x : (J → Fin n) → S) (B : Matrix (Fin n) (Fin n) S) (I : J → Fin n) :
    ev (fun i => c * x i) B I = c * ev x B I := by
  simp only [ev, Finset.mul_sum, mul_assoc]

theorem lmC9_ev_map {S T J : Type} [CommRing S] [CommRing T] [Fintype J] [DecidableEq J]
    (f : S →+* T) (w : (J → Fin n) → S) (v : Matrix (Fin n) (Fin n) S) (I : J → Fin n) :
    f (ev w v I) = ev (fun i => f (w i)) (v.map f) I := by
  simp [ev, map_sum, map_mul, map_prod, Matrix.map_apply]

theorem formFixed_iff_ev {S : Type} [Field S] {k : ℕ} {R v : Matrix (Fin n) (Fin n) S}
    {d : Fin n → S} (hv : v.det ≠ 0) (h : R * v = v * diagonal d) (u : S)
    (w : (Fin (2 * k) → Fin n) → S) :
    FormFixed R u w ↔ ∀ I, ev w v I ≠ 0 → ∏ s, d (I s) = u ^ k := by
  have hL : ∀ I, ev (ev w R) v I = ev w v I * ∏ s, d (I s) := by
    intro I; rw [lmC9_ev_mul, h, ← lmC9_ev_mul, lmC9_ev_diag]
  have hR : ∀ I, ev (fun j => u ^ k * w j) v I = u ^ k * ev w v I := fun I =>
    lmC9_ev_smul _ _ _ _
  constructor
  · intro hf I hI
    have e : ev w R = fun j => u ^ k * w j := funext hf
    have := hL I
    rw [e, hR] at this
    exact mul_left_cancel₀ hI (this.symm.trans (mul_comm _ _))
  · intro hd j
    have e : ev (ev w R) v = ev (fun j => u ^ k * w j) v := by
      funext I; rw [hL, hR]
      by_cases hI : ev w v I = 0
      · simp [hI]
      · rw [hd I hI, mul_comm]
    have : ev (ev (ev w R) v) v⁻¹ j = ev (ev (fun j => u ^ k * w j) v) v⁻¹ j := by rw [e]
    rw [lmC9_ev_mul (ev w R), lmC9_ev_mul (fun j => u ^ k * w j), Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hv),
      lmC9_ev_one, lmC9_ev_one] at this
    exact this

theorem Eigen.conj {b : Fin n → Fin g → ℂ} {a α} (E : Eigen b a α) (τ : Qb ≃+* Qb) :
    ∃ π : Equiv.Perm (Fin n), (∀ i, τ (E.lam i) = E.lam (π i)) ∧
      ∀ (J : Type) [Fintype J] [DecidableEq J] (w : (J → Fin n) → ℚ) I,
        ev (fun i => (w i : Qb)) E.v (π ∘ I) ≠ 0 ↔ ev (fun i => (w i : Qb)) E.v I ≠ 0 := by
  classical
  obtain ⟨f, hf⟩ : ∃ f : Qb →+* Qb, ∀ x, f x = τ x := ⟨τ.toRingHom, fun _ => rfl⟩
  have hdet : E.v.det ≠ 0 := E.det
  have hA : (α.map ((↑) : ℤ → Qb)).map f = α.map ((↑) : ℤ → Qb) := by
    ext i j; simp [Matrix.map_apply]
  have heig : α.map ((↑) : ℤ → Qb) * E.v.map f = E.v.map f * diagonal (fun i => f (E.lam i)) := by
    have := congrArg (fun X => X.map f) E.eig
    simp only [Matrix.map_mul, hA] at this
    rw [Matrix.diagonal_map (map_zero f)] at this
    exact this
  obtain ⟨M, hMdef⟩ : ∃ M, M = E.v⁻¹ * E.v.map f := ⟨_, rfl⟩
  have hvM : E.v * M = E.v.map f := by
    rw [hMdef, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hdet),
      Matrix.one_mul]
  have hDM : diagonal E.lam * M = M * diagonal (fun i => f (E.lam i)) := by
    have h1 : E.v * (diagonal E.lam * M) = E.v * (M * diagonal (fun i => f (E.lam i))) := by
      rw [← Matrix.mul_assoc, ← E.eig, Matrix.mul_assoc, hvM, heig, ← Matrix.mul_assoc, hvM]
    have := congrArg (fun X => E.v⁻¹ * X) h1
    simpa only [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hdet),
      Matrix.one_mul] using this
  have hent : ∀ r j, E.lam r * M r j = M r j * f (E.lam j) := by
    intro r j
    have := congrFun (congrFun hDM r) j
    simpa [Matrix.diagonal_mul, Matrix.mul_diagonal] using this
  have hvtdet : (E.v.map f).det ≠ 0 := by
    have h := RingHom.map_det f E.v
    rw [RingHom.mapMatrix_apply] at h
    rw [← h]; exact (map_ne_zero f).2 hdet
  have hcol : ∀ j, ∃ r, M r j ≠ 0 := by
    intro j; by_contra hc; push_neg at hc
    apply hvtdet
    refine Matrix.det_eq_zero_of_column_eq_zero j fun r => ?_
    rw [← hvM, Matrix.mul_apply]
    exact Finset.sum_eq_zero fun t _ => by rw [hc t, mul_zero]
  choose π0 hπ0 using hcol
  have hlam : ∀ j, E.lam (π0 j) = f (E.lam j) := fun j =>
    mul_right_cancel₀ (hπ0 j) ((hent _ _).trans (mul_comm _ _))
  have hinj : Function.Injective π0 := by
    intro j j' h
    have : f (E.lam j) = f (E.lam j') := by rw [← hlam, ← hlam, h]
    exact E.inj (f.injective this)
  let π := Equiv.ofBijective π0 (Finite.injective_iff_bijective.1 hinj)
  have hzero : ∀ r j, r ≠ π0 j → M r j = 0 := by
    intro r j hr
    by_contra hM
    have := mul_right_cancel₀ hM ((hent r j).trans (mul_comm _ _))
    exact hr (E.inj (this.trans (hlam j).symm))
  have hvt : ∀ r j, E.v.map f r j = E.v r (π0 j) * M (π0 j) j := by
    intro r j
    rw [← hvM, Matrix.mul_apply, Finset.sum_eq_single (π0 j)]
    · intro t _ ht; rw [hzero t j ht, mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  refine ⟨π, fun i => by rw [← hf]; exact (hlam i).symm, ?_⟩
  intro J _ _ w I
  have key : f (ev (fun i => (w i : Qb)) E.v I)
      = (∏ s, M (π0 (I s)) (I s)) * ev (fun i => (w i : Qb)) E.v (π0 ∘ I) := by
    rw [lmC9_ev_map]
    simp only [map_ratCast]
    simp only [ev, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [hvt, Finset.prod_mul_distrib, Function.comp]
    ring
  have hc : (∏ s, M (π0 (I s)) (I s)) ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    intro s _; exact hπ0 (I s)
  show ev (fun i => (w i : Qb)) E.v (π0 ∘ I) ≠ 0 ↔ _
  constructor
  · intro h0 h1
    apply h0
    have : f (ev (fun i => (w i : Qb)) E.v I) = 0 := by rw [h1, map_zero]
    rw [key] at this
    exact (mul_eq_zero.1 this).resolve_left hc
  · intro h0 h1
    apply h0
    have : f (ev (fun i => (w i : Qb)) E.v I) = 0 := by rw [key, h1, mul_zero]
    exact (map_eq_zero f).1 this

theorem lmC9_pow_conj {a b k : ℕ} (hab : a + b = 2 * k) :
    (∀ z : ℂ, z ^ a * (starRingEnd ℂ z) ^ b = (Complex.normSq z : ℂ) ^ k) ↔ a = k := by
  constructor
  · intro h
    by_contra hne
    have hab' : ((a : ℝ) - b) ≠ 0 := by
      intro h0; apply hne
      have h2 : (a : ℝ) = b := by linarith
      have h3 : a = b := by exact_mod_cast h2
      omega
    set x : ℝ := Real.pi / ((a : ℝ) - b) with hx
    have h1 := h (Complex.exp (x * Complex.I))
    rw [← Complex.exp_conj, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_add]
      at h1
    have hn : Complex.normSq (Complex.exp (x * Complex.I)) = 1 := by
      rw [Complex.normSq_eq_norm_sq, Complex.norm_exp_ofReal_mul_I]; norm_num
    rw [hn] at h1
    have h2 : (a : ℂ) * (x * Complex.I) + b * (starRingEnd ℂ (x * Complex.I))
        = Real.pi * Complex.I := by
      rw [map_mul, Complex.conj_ofReal, Complex.conj_I]
      have h4 : x * ((a : ℝ) - b) = Real.pi := by rw [hx]; field_simp
      have h5 : (x : ℂ) * ((a : ℂ) - b) = Real.pi := by exact_mod_cast h4
      linear_combination Complex.I * h5
    rw [h2, Complex.exp_pi_mul_I] at h1
    norm_num at h1
  · rintro rfl
    have hb : b = a := by omega
    subst hb
    intro z
    rw [← mul_pow, Complex.mul_conj]

theorem Eigen.hodge_iff {b : Fin n → Fin g → ℂ} {a α} (E : Eigen b a α)
    (ex : ∀ z, ∃ h, IsHodgeMatrix b z h) {k : ℕ} (w : (Fin (2 * k) → Fin n) → ℚ) :
    w ∈ HodgeForms b k ↔ ∀ I, ev (fun i => (w i : Qb)) E.v I ≠ 0 →
      (Finset.univ.filter fun s => I s ∈ E.Φ).card = k := by
  classical
  have hdet : (E.v.map ((↑) : Qb → ℂ)).det ≠ 0 := by
    have h := RingHom.map_det (algebraMap Qb ℂ) E.v
    rw [RingHom.mapMatrix_apply] at h
    change _ = (E.v.map ((↑) : Qb → ℂ)).det at h
    rw [← h]; exact (map_ne_zero _).2 E.det
  have hev : ∀ I, ev (fun i => ((w i : ℚ) : ℂ)) (E.v.map ((↑) : Qb → ℂ)) I = 0 ↔
      ev (fun i => ((w i : ℚ) : Qb)) E.v I = 0 := by
    intro I
    have h := lmC9_ev_map (algebraMap Qb ℂ) (fun i => ((w i : ℚ) : Qb)) E.v I
    simp only [map_ratCast] at h
    change _ = ev (fun i => ((w i : ℚ) : ℂ)) (E.v.map ((↑) : Qb → ℂ)) I at h
    rw [← h]; exact map_eq_zero _
  have e1 : ∀ z (h : Matrix (Fin n) (Fin n) ℝ),
      FormFixed h (Complex.normSq z) (fun i => ((w i : ℚ) : ℝ)) ↔
      FormFixed (h.map ((↑) : ℝ → ℂ)) (Complex.normSq z : ℂ) (fun i => ((w i : ℚ) : ℂ)) := by
    intro z h
    unfold FormFixed
    refine forall_congr' fun j => ?_
    rw [← Complex.ofReal_inj]
    push_cast
    simp only [Matrix.map_apply]
  have hprod : ∀ (z : ℂ) (I : Fin (2 * k) → Fin n),
      ∏ s, (fun i => if i ∈ E.Φ then z else (starRingEnd ℂ) z) (I s)
        = z ^ (Finset.univ.filter fun s => I s ∈ E.Φ).card
          * (starRingEnd ℂ z) ^ (Finset.univ.filter fun s => ¬ I s ∈ E.Φ).card := by
    intro z I
    simp only [Finset.prod_ite, Finset.prod_const]
  have hcard : ∀ I : Fin (2 * k) → Fin n, (Finset.univ.filter fun s => I s ∈ E.Φ).card
      + (Finset.univ.filter fun s => ¬ I s ∈ E.Φ).card = 2 * k := by
    intro I
    rw [Finset.card_filter_add_card_filter_not, Finset.card_univ, Fintype.card_fin]
  have hz : ∀ z h, IsHodgeMatrix b z h →
      (FormFixed h (Complex.normSq z) (fun i => ((w i : ℚ) : ℝ)) ↔
        ∀ I, ev (fun i => ((w i : ℚ) : Qb)) E.v I ≠ 0 →
          z ^ (Finset.univ.filter fun s => I s ∈ E.Φ).card
            * (starRingEnd ℂ z) ^ (Finset.univ.filter fun s => ¬ I s ∈ E.Φ).card
            = (Complex.normSq z : ℂ) ^ k) := by
    intro z h hh
    rw [e1, formFixed_iff_ev hdet (E.hodge z h hh)]
    refine forall_congr' fun I => ?_
    rw [hprod, Ne, Ne, hev]
  simp only [HodgeForms, Set.mem_setOf_eq]
  constructor
  · intro hw I hI
    refine (lmC9_pow_conj (hcard I)).1 fun z => ?_
    obtain ⟨h, hh⟩ := ex z
    exact (hz z h hh).1 (hw z h hh) I hI
  · intro hw z h hh
    refine (hz z h hh).2 fun I hI => ?_
    exact (lmC9_pow_conj (hcard I)).2 (hw I hI) z

theorem mem_of_mem_padicSpan {J : Type} [Fintype J] (l : ℕ) [Fact l.Prime]
    {W : Submodule ℚ (J → ℚ)} {w : J → ℚ} :
    (fun i => (w i : ℚ_[l])) ∈ padicSpan W l ↔ w ∈ W := by
  constructor
  · intro hw
    obtain ⟨W', hW'⟩ : ∃ W', W' = W ⊔ Submodule.span ℚ {w} := ⟨_, rfl⟩
    have hle : W ≤ W' := by rw [hW']; exact le_sup_left
    have hsp : padicSpan W' l ≤ padicSpan W l := by
      rw [padicSpan, Submodule.span_le]
      rintro _ ⟨x, hx, rfl⟩
      rw [hW'] at hx
      obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.1 hx
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hz
      have e : (fun i => (((y + c • w) i : ℚ) : ℚ_[l]))
          = (fun i => ((y i : ℚ) : ℚ_[l])) + (c : ℚ_[l]) • (fun i => ((w i : ℚ) : ℚ_[l])) := by
        funext i; simp
      rw [SetLike.mem_coe]
      show (fun i => (((y + c • w) i : ℚ) : ℚ_[l])) ∈ padicSpan W l
      rw [e]
      exact Submodule.add_mem _ (Submodule.subset_span ⟨y, hy, rfl⟩) (Submodule.smul_mem _ _ hw)
    have hge : padicSpan W l ≤ padicSpan W' l := Submodule.span_mono (Set.image_mono hle)
    have hr := finrank_padicSpan l W'
    rw [le_antisymm hsp hge, finrank_padicSpan] at hr
    have hEq := Submodule.eq_of_le_of_finrank_eq hle hr
    have hw' : w ∈ W' := by
      rw [hW']; exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self w)
    rwa [← hEq] at hw'
  · intro hw
    exact Submodule.subset_span ⟨w, hw, rfl⟩


end MumfordTateTateForms
