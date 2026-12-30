import Gln.AbelianVarieties.PadicPeriodBound.HeightLimitLattices.TorsionCongruence.FourierOperatorStatements

open Fintype
noncomputable section
namespace HeightLimitLattices
open AbcFoundations
variable {Ω Ω' Γ Γ' : Type}

theorem Det.of_le {Y Y' : Setoid Ω} (h : Y ≤ Y') : Det 1 Y Y' :=
  fun ω => ⟨{ω}, by simp, fun _ e => ⟨ω, by simp, h e⟩⟩
theorem Det.mono {m m' : ℕ} {Y Y' : Setoid Ω} (h : Det m Y Y') (l : m ≤ m') : Det m' Y Y' :=
  fun ω => let ⟨s, a, b⟩ := h ω; ⟨s, a.trans l, b⟩
theorem Det.mono_left {m : ℕ} {Y₀ Y Y' : Setoid Ω} (h : Det m Y Y') (l : Y₀ ≤ Y) : Det m Y₀ Y' :=
  fun ω => let ⟨s, a, b⟩ := h ω; ⟨s, a, fun ω' e => b ω' (l e)⟩
theorem Det.mono_right {m : ℕ} {Y Y' Y'' : Setoid Ω} (h : Det m Y Y') (l : Y' ≤ Y'') : Det m Y Y'' :=
  fun ω => let ⟨s, a, b⟩ := h ω; ⟨s, a, fun ω' e => let ⟨x, c, d⟩ := b ω' e; ⟨x, c, l d⟩⟩
theorem Det.trans {m m' : ℕ} {Y Y' Y'' : Setoid Ω} (h : Det m Y Y') (h' : Det m' Y' Y'') : Det (m * m') Y Y'' := by
  classical
  intro ω
  obtain ⟨s, a, b⟩ := h ω
  choose t c d using h'
  refine ⟨s.biUnion t, (Finset.card_biUnion_le_card_mul s t m' fun x _ => c x).trans (Nat.mul_le_mul_right _ a),
    fun ω' e => ?_⟩
  obtain ⟨x, hx, e'⟩ := b ω' e
  obtain ⟨y, hy, e''⟩ := d x ω' e'
  exact ⟨y, Finset.mem_biUnion.2 ⟨x, hx, hy⟩, e''⟩
theorem det_ker_iff {m : ℕ} {Y : Setoid Ω} {f : Ω → Γ} :
    Det m Y (Setoid.ker f) ↔ ∀ ω, ∃ T : Finset Γ, T.card ≤ m ∧ ∀ ω', Y ω ω' → f ω' ∈ T := by
  classical
  refine forall_congr' fun ω => ⟨fun ⟨s, a, b⟩ => ⟨s.image f, Finset.card_image_le.trans a, fun ω' e => ?_⟩,
    fun ⟨T, a, b⟩ => ?_⟩
  · obtain ⟨x, hx, e'⟩ := b ω' e
    exact Finset.mem_image.2 ⟨x, hx, e'⟩
  · haveI : Nonempty Ω := ⟨ω⟩
    exact ⟨T.image (Function.invFun f), Finset.card_image_le.trans a, fun ω' e =>
      ⟨_, Finset.mem_image_of_mem _ (b ω' e), Function.invFun_eq ⟨ω', rfl⟩⟩⟩
theorem Det.pair {m m' : ℕ} {Y : Setoid Ω} {f : Ω → Γ} {g : Ω → Γ'} (h : Det m Y (Setoid.ker f))
    (h' : Det m' Y (Setoid.ker g)) : Det (m * m') Y (Setoid.ker fun ω => (f ω, g ω)) := by
  rw [det_ker_iff] at *
  intro ω
  obtain ⟨T, a, b⟩ := h ω
  obtain ⟨T', a', b'⟩ := h' ω
  exact ⟨T ×ˢ T', by rw [Finset.card_product]; exact Nat.mul_le_mul a a',
    fun ω' e => Finset.mem_product.2 ⟨b ω' e, b' ω' e⟩⟩
theorem Det.inf {m m' : ℕ} {Y Y' Y'' : Setoid Ω} (h : Det m Y Y') (h' : Det m' Y Y'') :
    Det (m * m') Y (Y' ⊓ Y'') := by
  rw [← Setoid.ker_mk_eq Y'] at h
  rw [← Setoid.ker_mk_eq Y''] at h'
  exact (h.pair h').mono_right fun x y e =>
    ⟨Quotient.exact (congrArg Prod.fst e), Quotient.exact (congrArg Prod.snd e)⟩
theorem Det.pi {R : Type} [Fintype R] {Δ : R → Type} {m : ℕ} {Y : Setoid Ω} {f : Ω → ∀ ρ, Δ ρ}
    (h : ∀ ρ, Det m Y (Setoid.ker fun ω => f ω ρ)) : Det (m ^ card R) Y (Setoid.ker f) := by
  classical
  simp only [det_ker_iff] at *
  intro ω
  choose T a b using fun ρ => h ρ ω
  refine ⟨Fintype.piFinset T, ?_, fun ω' e => Fintype.mem_piFinset.2 fun ρ => b ρ ω' e⟩
  rw [Fintype.card_piFinset]
  simpa using Finset.prod_le_pow_card Finset.univ _ m fun ρ _ => a ρ
theorem ker_le_ker {f : Ω → Γ} {g : Ω → Γ'} (h : ∀ x y, f x = f y → g x = g y) : Setoid.ker f ≤ Setoid.ker g :=
  fun x y e => h x y e
theorem ker_eq_ker {f : Ω → Γ} {g : Ω → Γ'} (h : ∀ x y, f x = f y ↔ g x = g y) : Setoid.ker f = Setoid.ker g :=
  Setoid.ext h

theorem val_digits {N M K : ℕ} [NeZero N] (h : N = M * K) (a r : ℤ) (h0 : 0 ≤ r) (h1 : r < M) :
    ((((a * M + r : ℤ) : ZMod N).val : ℕ) : ℤ) = a % K * M + r := by
  have hK : (0 : ℤ) < K := by
    have : K ≠ 0 := fun e => NeZero.ne N (by simp [h, e])
    positivity
  have b0 := Int.emod_nonneg a hK.ne'
  have b1 := Int.emod_lt_of_pos a hK
  have e : a * M + r = (a % K * M + r) + (N : ℤ) * (a / K) := by
    have := Int.mul_ediv_add_emod a K
    rw [h]; push_cast
    linear_combination (-(M : ℤ)) * this
  rw [ZMod.val_intCast, e, Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by positivity)]
  rw [h]; push_cast
  nlinarith [(Nat.cast_nonneg M : (0 : ℤ) ≤ M)]

theorem div_digits {N M : ℕ} [NeZero N] (h : M ∣ N) (a r r' : ℤ) (h0 : 0 ≤ r) (h1 : r < M) (h0' : 0 ≤ r')
    (h1' : r' < M) : ((a * M + r : ℤ) : ZMod N).val / M = ((a * M + r' : ℤ) : ZMod N).val / M := by
  obtain ⟨K, hK⟩ := h
  have hM : (M : ℤ) ≠ 0 := by omega
  apply Int.natCast_inj.1
  rw [Int.natCast_div, Int.natCast_div, val_digits hK a r h0 h1, val_digits hK a r' h0' h1', add_comm,
    Int.add_mul_ediv_right _ _ hM, add_comm (_ * _), Int.add_mul_ediv_right _ _ hM,
    Int.ediv_eq_zero_of_lt h0 h1, Int.ediv_eq_zero_of_lt h0' h1']

theorem exists_cell_shift {N M : ℕ} [NeZero N] (h : M ∣ N) (z : ZMod N) (c : ℕ) (d : ℤ) (hd : |d| ≤ c * M) :
    ∃ k ∈ Finset.Icc (-(c : ℤ)) c, (z + d).val / M = (z + ((k * M : ℤ) : ZMod N)).val / M := by
  have hM : (0 : ℤ) < M := by exact_mod_cast Nat.pos_of_dvd_of_pos h (NeZero.pos N)
  obtain ⟨v, rfl⟩ := ZMod.intCast_surjective z
  have a0 := Int.emod_nonneg v hM.ne'
  have a1 := Int.emod_lt_of_pos v hM
  have a2 := Int.mul_ediv_add_emod v M
  have b0 := Int.emod_nonneg (v % M + d) hM.ne'
  have b1 := Int.emod_lt_of_pos (v % M + d) hM
  have b2 := Int.mul_ediv_add_emod (v % M + d) M
  obtain ⟨d0, d1⟩ := abs_le.1 hd
  refine ⟨(v % M + d) / M, Finset.mem_Icc.2 ⟨?_, ?_⟩, ?_⟩
  · exact Int.le_ediv_of_mul_le hM (by linarith)
  · exact Int.lt_add_one_iff.1 (Int.ediv_lt_of_lt_mul hM (by linarith))
  · rw [← Int.cast_add, ← Int.cast_add]
    convert div_digits h (v / M + (v % M + d) / M) _ _ b0 b1 a0 a1 using 4 <;> linarith

theorem heightLimitLattices_lemma1 : BoundedCellShift := by
  intro Ω R _ _ N _ M hM Y Z c h
  refine Det.pi fun ρ => det_ker_iff.2 fun ω => ?_
  refine ⟨(Finset.Icc (-(c : ℤ)) c).image fun k => (Z ω ρ + ((k * M ρ : ℤ) : ZMod N)).val / M ρ,
    Finset.card_image_le.trans (by rw [Int.card_Icc]; omega), fun ω' e => ?_⟩
  obtain ⟨d, hd, e'⟩ := h ω ω' e ρ
  obtain ⟨k, hk, e''⟩ := exists_cell_shift (hM ρ) (Z ω ρ) c d hd
  exact Finset.mem_image.2 ⟨k, hk, by rw [cell, e', e'']⟩

section Unif
variable [Fintype Ω]
theorem Unif.comp [Fintype Γ] {f : Ω → Γ} {g : Γ → Γ'} (hf : Unif f) (hg : Unif g) : Unif fun ω => g (f ω) := by
  classical
  rcases isEmpty_or_nonempty Γ with h | ⟨⟨b₀⟩⟩
  · haveI : IsEmpty Ω := f.isEmpty
    intro a b; simp
  have key : ∀ a, (Finset.univ.filter fun ω => g (f ω) = a).card =
      (Finset.univ.filter fun b => g b = a).card * (Finset.univ.filter fun ω => f ω = b₀).card := fun a => by
    rw [Finset.card_eq_sum_card_fiberwise (f := f) (t := Finset.univ.filter fun b => g b = a)
      (fun ω hω => by simpa using hω), ← smul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_congr rfl fun b hb => ?_
    have hb' : g b = a := by simpa using hb
    rw [← hf b b₀]
    congr 1
    ext ω
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_iff_right_iff_imp]
    rintro rfl; exact hb'
  intro a b
  rw [key, key, hg a b]
theorem unif_of_bijective {f : Ω → Γ} (h : Function.Bijective f) : Unif f := by
  classical
  have key : ∀ a, (Finset.univ.filter fun ω => f ω = a).card = 1 := fun a => by
    obtain ⟨x, rfl⟩ := h.2 a
    exact Finset.card_eq_one.2 ⟨x, by ext; simp [h.1.eq_iff]⟩
  intro a b
  exact (key a).trans (key b).symm
theorem Unif.comp_bij [Fintype Γ] {f : Ω → Γ} {g : Γ → Γ'} (hf : Unif f) (hg : Function.Bijective g) :
    Unif fun ω => g (f ω) := hf.comp (unif_of_bijective hg)
theorem Unif.precomp [Fintype Ω'] {f : Ω → Γ} (hf : Unif f) {e : Ω' → Ω} (he : Function.Bijective e) :
    Unif fun ω => f (e ω) := (unif_of_bijective he).comp hf
theorem unif_fst [Fintype Γ] [Fintype Γ'] : Unif (Prod.fst : Γ × Γ' → Γ) := by
  classical
  intro a b
  refine Finset.card_bij (fun p _ => (b, p.2)) (by simp) ?_ ?_
  · intro p hp q hq e
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Prod.mk.injEq] at hp hq e
    exact Prod.ext (hp.trans hq.symm) e
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
    exact ⟨(a, p.2), by simp, by rw [← hp]⟩
theorem unif_snd [Fintype Γ] [Fintype Γ'] : Unif (Prod.snd : Γ × Γ' → Γ') :=
  (unif_fst (Γ := Γ') (Γ' := Γ)).precomp Prod.swap_bijective
theorem Unif.fst [Fintype Γ] [Fintype Γ'] {f : Ω → Γ} {g : Ω → Γ'} (h : Unif fun ω => (f ω, g ω)) : Unif f :=
  h.comp unif_fst
theorem Unif.snd [Fintype Γ] [Fintype Γ'] {f : Ω → Γ} {g : Ω → Γ'} (h : Unif fun ω => (f ω, g ω)) : Unif g :=
  h.comp unif_snd
theorem Unif.comp_inj [Fintype Γ] [Fintype Γ'] {f : Ω → Γ} {g : Γ → Γ'} (hf : Unif f) (hg : Function.Injective g)
    (hc : card Γ = card Γ') : Unif fun ω => g (f ω) :=
  hf.comp_bij ((Fintype.bijective_iff_injective_and_card g).2 ⟨hg, hc⟩)
end Unif

section Digits
variable {N M : ℕ} [NeZero N]
def hi (h : M ∣ N) (z : ZMod N) : Fin (N / M) :=
  ⟨z.val / M, Nat.div_lt_div_of_lt_of_dvd h (ZMod.val_lt z)⟩
def lo (h : M ∣ N) (z : ZMod N) : Fin M := ⟨z.val % M, Nat.mod_lt _ (Nat.pos_of_dvd_of_pos h (NeZero.pos N))⟩
@[simp] theorem hi_val (h : M ∣ N) (z : ZMod N) : (hi h z : ℕ) = z.val / M := rfl
@[simp] theorem lo_val (h : M ∣ N) (z : ZMod N) : (lo h z : ℕ) = z.val % M := rfl
theorem eq_of_hi_lo {z z' : ZMod N} (a : z.val / M = z'.val / M) (b : z.val % M = z'.val % M) : z = z' :=
  ZMod.val_injective N (by rw [← Nat.div_add_mod z.val M, a, b, Nat.div_add_mod])
theorem digits_bijective (h : M ∣ N) : Function.Bijective fun z : ZMod N => (hi h z, lo h z) :=
  (Fintype.bijective_iff_injective_and_card _).2 ⟨fun _ _ e =>
    eq_of_hi_lo (congrArg (fun p => (p.1 : ℕ)) e) (congrArg (fun p => (p.2 : ℕ)) e),
    by simp [Nat.div_mul_cancel h]⟩
def digits (h : M ∣ N) : ZMod N ≃ Fin (N / M) × Fin M := Equiv.ofBijective _ (digits_bijective h)
@[simp] theorem digits_apply (h : M ∣ N) (z : ZMod N) : digits h z = (hi h z, lo h z) := rfl
theorem res_eq_iff (h : M ∣ N) {z z' : ZMod N} :
    res M z = res M z' ↔ ZMod.castHom h (ZMod M) z = ZMod.castHom h (ZMod M) z' := by
  rw [ZMod.castHom_apply, ZMod.castHom_apply, ← ZMod.natCast_val, ← ZMod.natCast_val, ZMod.natCast_eq_natCast_iff']
  rfl
theorem exists_of_div_eq (h : M ∣ N) {z z' : ZMod N} (e : z.val / M = z'.val / M) :
    ∃ d : ℤ, |d| < M ∧ z' = z + d := by
  have hM := Nat.pos_of_dvd_of_pos h (NeZero.pos N)
  refine ⟨(z'.val : ℤ) - z.val, ?_, by simp⟩
  have a := Nat.div_add_mod z.val M
  have b := Nat.div_add_mod z'.val M
  have c := Nat.mod_lt z.val hM
  have d := Nat.mod_lt z'.val hM
  rw [e] at a
  rw [abs_lt]; omega
end Digits

end HeightLimitLattices
