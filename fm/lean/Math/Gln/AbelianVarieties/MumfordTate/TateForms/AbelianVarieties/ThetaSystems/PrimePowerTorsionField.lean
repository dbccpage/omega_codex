import Gln.AbelianVarieties.MumfordTate.TateForms.Heights.SmallAlgebraicIntegers.FieldTower
import Gln.AbelianVarieties.MumfordTate.TateForms.AbelianVarieties.ThetaSystems.TorsionValueSize

open Complex Matrix
open scoped NumberField

namespace MumfordTateTateForms

variable {n g : ℕ} {K : IntermediateField ℚ ℂ} {ι : Type} [Fintype ι] {X : GalRep K n}
  {Rel : (ℂ ≃+* ℂ) → ℕ → Matrix (Fin n) (Fin n) ℤ → Prop}

theorem bilinearForm_rationalVector_smul (E : Matrix (Fin n) (Fin n) ℤ) {N p : ℕ} (hN : N ≠ 0) (hp : p ≠ 0)
    (u t : Fin n → ℤ) : IntMatrixBilinearForm E (rq N u) (zc ((p : ℤ) • t)) = (p ^ 2 : ℕ) * IntMatrixBilinearForm E (rq (N * p) u) (zc t) := by
  have h1 : (N : ℂ) ≠ 0 := by exact_mod_cast hN
  have h2 : (p : ℂ) ≠ 0 := by exact_mod_cast hp
  simp only [IntMatrixBilinearForm, rq, zc, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp only [Pi.smul_apply, smul_eq_mul]
  push_cast
  field_simp

theorem rationalVector_mul_smul {N p : ℕ} (hp : p ≠ 0) (m : Fin n → ℤ) :
    rq (N * p) ((p : ℤ) • m) = rq N m := by
  have h2 : (p : ℂ) ≠ 0 := by exact_mod_cast hp
  funext a
  simp only [rq, Pi.smul_apply, smul_eq_mul]
  push_cast
  rw [mul_comm (p : ℂ), mul_div_mul_right _ _ h2]

theorem exists_rootOfUnity_torsionValue_shift (T : ThetaSystem₂ X g ι) {N p : ℕ} (hN : N ≠ 0) (hp : p ≠ 0) (u t : Fin n → ℤ)
    (h : ∀ i, T.Y i (rq N (u + ((N * (8 * p) : ℕ) : ℤ) • t)) 0 = T.Y i (rq N u) 0) :
    ∃ c : ℂ, c ^ (p ^ 2) = 1 ∧ ∀ i,
      T.Y i (rq (N * p) (u + ((N * (8 * p) : ℕ) : ℤ) • t)) 0 = c * T.Y i (rq (N * p) u) 0 := by
  have h1 : (N : ℂ) ≠ 0 := by exact_mod_cast hN
  have h2 : (p : ℂ) ≠ 0 := by exact_mod_cast hp
  have e1 : rq (N * p) (u + ((N * (8 * p) : ℕ) : ℤ) • t) = rq (N * p) u + zc (8 • t) := by
    funext a
    simp only [rq, zc, Pi.smul_apply, smul_eq_mul, Pi.add_apply]
    rw [nsmul_eq_mul]
    push_cast
    field_simp
  have e2 : rq N (u + ((N * (8 * p) : ℕ) : ℤ) • t) = rq N u + zc (8 • ((p : ℤ) • t)) := by
    funext a
    simp only [rq, zc, Pi.smul_apply, smul_eq_mul, Pi.add_apply]
    rw [nsmul_eq_mul]
    push_cast
    field_simp
  refine ⟨_, ?_, fun i => by rw [e1, T.per]⟩
  obtain ⟨i, hi⟩ := T.nz (rq N u)
  have := h i
  rw [e2, T.per, bilinearForm_rationalVector_smul _ hN hp] at this
  rw [← Complex.exp_nat_mul]
  have h3 := mul_right_cancel₀ hi (this.trans (one_mul _).symm)
  rw [← h3]
  congr 1
  ring

theorem exists_finset_galoisOrbit_torsionValue_card_le (T : ThetaSystem₂ X g ι) {N p : ℕ} (hN : N ≠ 0) (hp : p ≠ 0) (m : Fin n → ℤ) (i : ι) :
    ∃ S : Finset ℂ, S.card ≤ (8 * p) ^ n * p ^ 2 ∧ ∀ γ : ℂ ≃ₐ[K] ℂ,
      (∀ j, γ (T.Y j (rq N m) 0) = T.Y j (rq N m) 0) → γ (T.Y i (rq (N * p) m) 0) ∈ S := by
  classical
  haveI : NeZero (8 * p) := ⟨by omega⟩
  let Q : (Fin n → ZMod (8 * p)) → (Fin n → ℤ) → Prop := fun f l =>
    (∀ a, (l a : ZMod (8 * p)) = f a) ∧
      ∀ j, T.Y j (rq N (m + (N : ℤ) • l)) 0 = T.Y j (rq N m) 0
  let r : (Fin n → ZMod (8 * p)) → Fin n → ℤ := fun f => Classical.epsilon (Q f)
  refine ⟨((Finset.univ : Finset (Fin n → ZMod (8 * p))) ×ˢ
      Polynomial.nthRootsFinset (p ^ 2) (1 : ℂ)).image
      fun z => z.2 * T.Y i (rq (N * p) (m + (N : ℤ) • r z.1)) 0, ?_, fun γ hγ => ?_⟩
  · refine Finset.card_image_le.trans ?_
    rw [Finset.card_product]
    refine Nat.mul_le_mul (by simp) ?_
    rw [Polynomial.nthRootsFinset_def]
    exact (Multiset.toFinset_card_le _).trans (Polynomial.card_nthRoots _ _)
  obtain ⟨U, -, hU⟩ := T.law γ (N * p) (Nat.mul_ne_zero hN hp)
  have h1 : ∀ j, T.Y j (rq N (U *ᵥ m)) 0 = T.Y j (rq N m) 0 := fun j => by
    have := hU ((p : ℤ) • m) j
    rw [mulVec_smul, rationalVector_mul_smul hp, rationalVector_mul_smul hp, hγ] at this
    exact this.symm
  have h2 := T.inj N hN m (U *ᵥ m) 1 (fun j => by rw [h1, one_mul])
  have h3 : ∀ a, ∃ z : ℤ, (U *ᵥ m) a - m a = N * z := fun a =>
    (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 (h2 a)
  choose l hl using h3
  have h4 : U *ᵥ m = m + (N : ℤ) • l := by
    funext a
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linarith [hl a]
  let f : Fin n → ZMod (8 * p) := fun a => l a
  have h5 : Q f (r f) := Classical.epsilon_spec ⟨l, fun _ => rfl, fun j => by rw [← h4, h1]⟩
  have h6 : ∀ a, ∃ z : ℤ, l a - r f a = (8 * p : ℕ) * z := fun a =>
    (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 (h5.1 a)
  choose t ht using h6
  have h7 : U *ᵥ m = (m + (N : ℤ) • r f) + ((N * (8 * p) : ℕ) : ℤ) • t := by
    rw [h4]
    funext a
    have := ht a
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    push_cast at this ⊢
    linear_combination (N : ℤ) * this
  obtain ⟨c, hc, hc'⟩ := exists_rootOfUnity_torsionValue_shift T hN hp (m + (N : ℤ) • r f) t
    (fun j => by rw [← h7, h1, h5.2])
  rw [hU, h7, hc']
  refine Finset.mem_image.2 ⟨(f, c), Finset.mem_product.2 ⟨Finset.mem_univ _, ?_⟩, rfl⟩
  exact (Polynomial.mem_nthRootsFinset (by positivity) _).2 hc

theorem exists_finset_galoisOrbit_levelOne_card_le (T : ThetaSystem₂ X g ι) (m : Fin n → ℤ) (i : ι) :
    ∃ S : Finset ℂ, S.card ≤ (8 * 8) ^ n * 8 ^ 2 ∧ ∀ γ : ℂ ≃ₐ[K] ℂ, γ (T.Y i (rq 1 m) 0) ∈ S := by
  obtain ⟨S, h1, h2⟩ := exists_finset_galoisOrbit_torsionValue_card_le T (N := 1) (p := 8) one_ne_zero (by norm_num)
    (((8 : ℕ) : ℤ) • m) i
  refine ⟨S, h1, fun γ => ?_⟩
  rw [← rationalVector_mul_smul (p := 8) (by norm_num)]
  refine h2 γ fun j => ?_
  have e : ((8 : ℕ) : ℤ) • m = 0 + (8 * 1 ^ 2) • m := by
    funext a; simp
  have h3 := T.periodic (N := 1) one_ne_zero j 0 m
  obtain ⟨U, -, hU⟩ := T.law γ 1 one_ne_zero
  rw [e, h3, hU, mulVec_zero]

theorem finrank_rat_eq_mul_finrank (L : IntermediateField K ℂ) :
    Module.finrank ℚ L = Module.finrank ℚ K * Module.finrank K L := by
  haveI : Module.Free K L := Module.Free.of_divisionRing K L
  haveI : Module.Free ℚ K := Module.Free.of_divisionRing ℚ K
  exact (Module.finrank_mul_finrank ℚ K L).symm

theorem mul_pow_succ_le_pow_succ {a b C : ℝ} (ha : 1 ≤ a) (hb : 0 ≤ b) (h : a * b ≤ C) (s : ℕ) :
    a * b ^ (s + 1) ≤ C ^ (s + 1) := by
  refine le_trans ?_ (pow_le_pow_left₀ (by positivity) h _)
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_right (le_self_pow₀ ha (by omega)) (by positivity)

theorem ThetaSystem₂.big_field [NumberField K] (T : ThetaSystem₂ X g ι) {p : ℕ} (hp : p ≠ 0) : ∃ C : ℝ, 1 ≤ C ∧
    ∀ s : ℕ, ∃ L' : IntermediateField K ℂ, FiniteDimensional K L' ∧
      (Module.finrank ℚ L' : ℝ) ≤ C ^ (s + 1) ∧
      (∀ x ∈ L', x ∈ Submodule.span ℚ {t | t ∈ L' ∧ IsSmallAlgebraicInteger (C ^ (s + 1)) t}) ∧
      ∀ γ : ℂ ≃ₐ[K] ℂ, (∀ x ∈ L', γ x = x) → X.r (p ^ s) γ = 1 := by
  classical
  obtain ⟨C₀, hC₀, tw⟩ := tower_small (K := K)
  obtain ⟨δ, H, hδ, hH, sz⟩ := T.size
  have hδ' : (δ : ℂ) ≠ 0 := by exact_mod_cast hδ
  set c := Fintype.card (Fin n × ι)
  let e : Fin c ≃ Fin n × ι := (Fintype.equivFin _).symm
  set C₁ : ℕ := (8 * p) ^ n * p ^ 2 + (8 * 8) ^ n * 8 ^ 2 with hC₁
  have hd : (1 : ℝ) ≤ Module.finrank ℚ K := by exact_mod_cast Module.finrank_pos (R := ℚ) (M := K)
  have k1 : (0 : ℝ) ≤ Module.finrank ℚ K * (C₁ : ℝ) ^ c := by positivity
  have k2 : (1 : ℝ) ≤ C₀ * H ^ (C₁ * c) := one_le_mul_of_one_le_of_one_le hC₀ (one_le_pow₀ hH)
  refine ⟨Module.finrank ℚ K * (C₁ : ℝ) ^ c + C₀ * H ^ (C₁ * c), by linarith, fun s => ?_⟩
  let y : ℕ → Fin n × ι → ℂ := fun j q => T.Y q.2 (rq (p ^ j) (Pi.single q.1 1)) 0
  let w : Fin ((s + 1) * c) → ℂ := fun k =>
    δ * y (finProdFinEquiv.symm k).1 (e (finProdFinEquiv.symm k).2)
  have hw : ∀ (j : Fin (s + 1)) q, w (finProdFinEquiv (j, e.symm q)) = δ * y j q := fun j q => by
    simp only [w, Equiv.symm_apply_apply, Equiv.apply_symm_apply]
  have hfix : ∀ (γ : ℂ ≃ₐ[K] ℂ) (x : ℂ), γ (δ * x) = δ * x → γ x = x := fun γ x h => by
    rw [map_mul, map_natCast] at h
    exact mul_left_cancel₀ hδ' h
  obtain ⟨f1, f2, f3⟩ := tw ((s + 1) * c) C₁ H w hH
    (fun k => (sz _ (pow_ne_zero _ hp) _ _).1) (fun k => by
      obtain ⟨⟨j, r⟩, rfl⟩ := finProdFinEquiv.surjective k
      obtain ⟨q, rfl⟩ := e.symm.surjective r
      suffices h : ∃ S : Finset ℂ, S.card ≤ C₁ ∧ ∀ γ : ℂ ≃ₐ[K] ℂ,
          (∀ j' : Fin (s + 1), j' < j → ∀ q', γ (y j' q') = y j' q') → γ (y j q) ∈ S by
        obtain ⟨S, h1, h2⟩ := h
        refine ⟨S.image (fun x => δ * x), Finset.card_image_le.trans h1, fun γ hγ => ?_⟩
        rw [hw, map_mul, map_natCast]
        refine Finset.mem_image_of_mem _ (h2 γ fun j' hj q' => hfix _ _ ?_)
        rw [← hw]
        refine hγ _ ?_
        rw [Fin.lt_def] at hj ⊢
        simp only [finProdFinEquiv_apply_val]
        have := (e.symm q').2
        have h3 : c * (j'.1 + 1) ≤ c * j.1 := Nat.mul_le_mul_left _ hj
        rw [mul_add, mul_one] at h3
        omega
      obtain ⟨j, hj⟩ := j
      cases j with
      | zero =>
        obtain ⟨S, h1, h2⟩ := exists_finset_galoisOrbit_levelOne_card_le T (Pi.single q.1 1) q.2
        exact ⟨S, by omega, fun γ _ => by simpa only [y, pow_zero] using h2 γ⟩
      | succ j =>
        obtain ⟨S, h1, h2⟩ := exists_finset_galoisOrbit_torsionValue_card_le T (pow_ne_zero j hp) hp (Pi.single q.1 1) q.2
        refine ⟨S, by omega, fun γ hγ => ?_⟩
        have := h2 γ fun i => hγ ⟨j, by omega⟩ (by simp [Fin.lt_def]) (q.1, i)
        simpa only [y, pow_succ] using this)
  refine ⟨_, f1, ?_, fun x hx => Submodule.span_mono ?_ (f3 x hx), fun γ hγ => ?_⟩
  · rw [finrank_rat_eq_mul_finrank]
    refine le_trans ?_ (mul_pow_succ_le_pow_succ hd (b := (C₁ : ℝ) ^ c) (by positivity) (by linarith) s)
    rw [← pow_mul, mul_comm c]
    push_cast
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast f2) (by positivity)
  · rintro t ⟨h1, h2⟩
    refine ⟨h1, h2.mono ?_⟩
    refine le_trans (le_of_eq ?_) (mul_pow_succ_le_pow_succ hC₀ (b := H ^ (C₁ * c)) (by positivity) (by linarith) s)
    rw [← pow_mul]
    congr 2
    ring
  · refine T.ker_of_fixed γ (pow_ne_zero s hp) fun a i => hfix _ _ ?_
    have := hw (Fin.last s) (a, i)
    exact hγ _ (IntermediateField.subset_adjoin _ _ ⟨_, this⟩)

end MumfordTateTateForms
