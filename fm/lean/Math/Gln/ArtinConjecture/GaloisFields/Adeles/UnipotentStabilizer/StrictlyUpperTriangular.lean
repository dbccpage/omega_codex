import Gln.ArtinConjecture.GaloisFields.Statements.Orbits.StabilizerUnimodular
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
open NumberField MeasureTheory Matrix
noncomputable section
namespace ArtinGaloisProofs.StabiliserUnipotent

section alg
variable {R : Type} [CommRing R] {N : ℕ}

def SU (X : Matrix (Fin N) (Fin N) R) : Prop := ∀ i j : Fin N, j ≤ i → X i j = 0

theorem strictlyUpper_zero : SU (0 : Matrix (Fin N) (Fin N) R) := fun _ _ _ => rfl

theorem strictlyUpper_add {X Y : Matrix (Fin N) (Fin N) R} (hX : SU X) (hY : SU Y) : SU (X + Y) := fun i j h => by
  rw [Matrix.add_apply, hX i j h, hY i j h, add_zero]

theorem strictlyUpper_neg {X : Matrix (Fin N) (Fin N) R} (hX : SU X) : SU (-X) := fun i j h => by
  rw [Matrix.neg_apply, hX i j h, neg_zero]

theorem strictlyUpper_smul {X : Matrix (Fin N) (Fin N) R} (a : R) (hX : SU X) : SU (a • X) := fun i j h => by
  rw [Matrix.smul_apply, hX i j h, smul_zero]

theorem pow_entry {A : Matrix (Fin N) (Fin N) R} (hA : SU A) :
    ∀ (i : ℕ) (a b : Fin N), b.val < a.val + i → (A ^ i) a b = 0 := by
  intro i
  induction i with
  | zero =>
    intro a b h
    rw [pow_zero, one_apply, if_neg]
    intro e; subst e; omega
  | succ i ih =>
    intro a b h
    rw [pow_succ, mul_apply]
    refine Finset.sum_eq_zero fun l _ => ?_
    by_cases hl : l.val < a.val + i
    · rw [ih a l hl, zero_mul]
    · rw [hA l b (by rw [Fin.le_def]; omega), mul_zero]

theorem strictlyUpper_pow {A : Matrix (Fin N) (Fin N) R} (hA : SU A) {i : ℕ} (hi : 0 < i) : SU (A ^ i) :=
  fun a b h => pow_entry hA i a b (by rw [Fin.le_def] at h; omega)

theorem pow_N {A : Matrix (Fin N) (Fin N) R} (hA : SU A) {i : ℕ} (hi : N ≤ i) : A ^ i = 0 := by
  ext a b; exact pow_entry hA i a b (by have := b.2; omega)

theorem strictlyUpper_mul {A X : Matrix (Fin N) (Fin N) R} (hA : SU A) (hX : SU X) : SU (A * X) := fun i j h => by
  rw [mul_apply]
  refine Finset.sum_eq_zero fun l _ => ?_
  by_cases hl : l ≤ i
  · rw [hA i l hl, zero_mul]
  · rw [hX l j (le_trans h (le_of_lt (not_le.1 hl))), mul_zero]

theorem geom_l {X : Matrix (Fin N) (Fin N) R} (hX : SU X) :
    (1 + X) * ∑ i ∈ Finset.range N, (-X) ^ i = 1 := by
  have h1 : (1 + X) = -(-X - 1) := by abel
  rw [h1, neg_mul, mul_geom_sum, pow_N (strictlyUpper_neg hX) le_rfl]; simp

theorem geom_r {X : Matrix (Fin N) (Fin N) R} (hX : SU X) :
    (∑ i ∈ Finset.range N, (-X) ^ i) * (1 + X) = 1 := by
  have h1 : (1 + X) = -(-X - 1) := by abel
  rw [h1, mul_neg, geom_sum_mul, pow_N (strictlyUpper_neg hX) le_rfl]; simp

theorem strictlyUpper_geom_sum_sub_one {X : Matrix (Fin N) (Fin N) R} (hX : SU X) : SU (∑ i ∈ Finset.range N, (-X) ^ i - 1) := by
  intro a b h
  rw [Matrix.sub_apply, Matrix.sum_apply, Finset.sum_eq_single 0 (fun i _ hi => strictlyUpper_pow (strictlyUpper_neg hX)
    (Nat.pos_of_ne_zero hi) a b h) (fun h0 => absurd (Finset.mem_range.2 (by have := a.2; omega)) h0),
    pow_zero, sub_self]

theorem strictlyUpper_inv_sub_one {u : GL (Fin N) R} (hu : SU (u.val - 1)) : SU ((u⁻¹).val - 1) := by
  have e1 : u.val = 1 + (u.val - 1) := by abel
  have hG := geom_l hu
  rw [← e1] at hG
  have e : (u⁻¹).val = ∑ i ∈ Finset.range N, (-(u.val - 1)) ^ i := by
    calc (u⁻¹).val = (u⁻¹).val * (u.val * ∑ i ∈ Finset.range N, (-(u.val - 1)) ^ i) := by rw [hG, mul_one]
      _ = _ := by rw [← mul_assoc, Units.inv_mul, one_mul]
  rw [e]; exact strictlyUpper_geom_sum_sub_one hu

def uni (X : Matrix (Fin N) (Fin N) R) (hX : SU X) : GL (Fin N) R :=
  ⟨1 + X, ∑ i ∈ Finset.range N, (-X) ^ i, geom_l hX, geom_r hX⟩

end alg

theorem SU_sub_one_of_mem_UA {k : Type} [Field k] [NumberField k] {N : ℕ} {u : RamanujanSelberg.G k N} (hu : u ∈ ArtinGalois.AdelicMeasuresSpectralDensities.AdelicUpperUnipotent k N) :
    SU (u.val - 1) := by
  unfold ArtinGalois.AdelicMeasuresSpectralDensities.AdelicUpperUnipotent at hu
  induction hu using Subgroup.closure_induction with
  | mem x hx =>
    intro i j h
    rw [Matrix.sub_apply, one_apply]
    rcases lt_or_eq_of_le h with h | h
    · rw [hx.1 (show id j < id i from h), if_neg h.ne', sub_zero]
    · rw [h, hx.2 i, if_pos rfl, sub_self]
  | one => intro i j h; simp
  | mul x y _ _ hx hy =>
    have : (x * y).val - 1 = (x.val - 1) * (y.val - 1) + (x.val - 1) + (y.val - 1) := by
      rw [Units.val_mul]; noncomm_ring
    rw [this]; exact strictlyUpper_add (strictlyUpper_add (strictlyUpper_mul hx hy) hx) hy
  | inv x _ hx => exact strictlyUpper_inv_sub_one hx

theorem unipotent_mem_adelicUnipotent {k : Type} [Field k] [NumberField k] {N : ℕ} (X : Matrix (Fin N) (Fin N) (RamanujanSelberg.Ad k)) (hX : SU X) :
    uni X hX ∈ ArtinGalois.AdelicMeasuresSpectralDensities.AdelicUpperUnipotent k N := by
  unfold ArtinGalois.AdelicMeasuresSpectralDensities.AdelicUpperUnipotent
  refine Subgroup.subset_closure ⟨fun i j (h : j < i) => ?_, fun i => ?_⟩
  · show (1 + X) i j = 0
    rw [Matrix.add_apply, one_apply_ne h.ne', hX i j h.le, add_zero]
  · show (1 + X) i i = 1
    rw [Matrix.add_apply, one_apply_eq, hX i i le_rfl, add_zero]

section conj
variable {k : DworkFamily.St.Fld} [NumberField k] [IsCMField k]

theorem two_ne (w : InfinitePlace k) : (2 : w.Completion) ≠ 0 := by
  intro h
  have := congrArg (InfinitePlace.Completion.extensionEmbedding w) h
  rw [map_ofNat, map_zero] at this
  exact two_ne_zero this

theorem fst_mul' (x y : RamanujanSelberg.Ad k) : (x * y).1 = x.1 * y.1 := rfl
theorem snd_mul' (x y : RamanujanSelberg.Ad k) : (x * y).2 = x.2 * y.2 := rfl
theorem fst_sub' (x y : RamanujanSelberg.Ad k) : (x - y).1 = x.1 - y.1 := rfl
theorem snd_sub' (x y : RamanujanSelberg.Ad k) : (x - y).2 = x.2 - y.2 := rfl
theorem fst_neg' (x : RamanujanSelberg.Ad k) : (-x).1 = -x.1 := rfl
theorem snd_neg' (x : RamanujanSelberg.Ad k) : (-x).2 = -x.2 := rfl
theorem fst_add' (x y : RamanujanSelberg.Ad k) : (x + y).1 = x.1 + y.1 := rfl
theorem snd_add' (x y : RamanujanSelberg.Ad k) : (x + y).2 = x.2 + y.2 := rfl

theorem ce (hS : ArtinGalois.BaseChangeLemmaOfInputs.ConjStd) (c : RamanujanSelberg.Ad k ≃+* RamanujanSelberg.Ad k) (hc : ArtinGalois.AutomorphicAnalyticInputs.IsConj c) :
    c ((1, 0) : RamanujanSelberg.Ad k) = (1, 0) := by
  obtain ⟨h1, h2⟩ := hS k c hc
  have z : ∀ y : RamanujanSelberg.Ad k, y.2 = 0 → (c y).2 = 0 := fun y hy => by
    ext1 v
    have := h2 y v
    rw [hy] at this
    exact norm_eq_zero.1 (by rw [this]; exact norm_zero)
  set e : RamanujanSelberg.Ad k := (1, 0) with he
  set q := c e with hqd
  have hq2 : q.2 = 0 := z e rfl
  have ee : e * e = e := Prod.ext (one_mul _) (mul_zero _)
  have eq : e * q = q := Prod.ext (one_mul _) (by rw [snd_mul', hq2, mul_zero])
  have qq : q * q = q := by rw [hqd, ← map_mul, ee]
  have rr : (e - q) * (e - q) = e - q := by
    have : (e - q) * (e - q) = e * e - 2 * (e * q) + q * q := by ring
    rw [this, eq, qq, ee]; ring
  have cr : c (e - q) = -(e - q) := by rw [map_sub, hqd, h1 e]; ring
  have rneg : e - q = -(e - q) := by
    have := congrArg c rr
    rw [map_mul, cr, neg_mul_neg, rr] at this
    exact this
  have r2 : (e - q).2 = 0 := by rw [snd_sub', hq2, he, sub_zero]
  have r1 : (e - q).1 = 0 := by
    funext w
    have h := congrArg (fun x : RamanujanSelberg.Ad k => x.1 w) rneg
    rw [fst_neg'] at h
    have h3 : (2 : w.Completion) * (e - q).1 w = 0 := by
      rw [two_mul]; nth_rewrite 2 [h]; exact add_neg_cancel _
    exact (mul_eq_zero.1 h3).resolve_left (two_ne w)
  exact (sub_eq_zero.1 (Prod.ext r1 r2)).symm
end conj
end ArtinGaloisProofs.StabiliserUnipotent
