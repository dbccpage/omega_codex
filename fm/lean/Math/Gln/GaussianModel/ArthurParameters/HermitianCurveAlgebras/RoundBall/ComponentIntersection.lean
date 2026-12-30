import Gln.GaussianModel.ArthurParameters.HermitianCurveAlgebras.RoundBall.ComponentIdeal

namespace ArthurParameters.Spectator.Round.Plane

open Function Module Filter Line

noncomputable section

variable {k K G : Type} [Field k] [CommRing K] [Algebra k K] [AddCommGroup G] {c : ℕ} {P : Plane k K c} {x z : K} {L M D : P.Line} {f : P.Line → G}

theorem form_comm (f : P.Line → G) (L M) : form f L M = form f M L := by rw [form, form, add_comm L, sub_right_comm]

theorem Quadratic.add (h : Quadratic f) (L M N) : form f L (M + N) = form f L M + form f L N := by rw [← h M L N, form, form]; abel_nf

def Quadratic.bilin (h : Quadratic f) : P.Line →+ P.Line →+ G :=
  .mk' (fun L => .mk' (form f L) (h.add L)) fun L M => AddMonoidHom.ext fun N => by simpa [form_comm f N] using h.add N L M

theorem slope_nonneg {b : ℝ} (a : ℝ) (h : ∀ᶠ n : ℕ in atTop, 0 ≤ a + n * b) : 0 ≤ b := not_lt.1 fun l =>
  let ⟨_, x, y⟩ := (h.and ((tendsto_natCast_atTop_atTop.atTop_mul_const_of_neg l).eventually_lt_atBot (-a))).exists
  by linarith

namespace Part

variable (s : P.Part)

theorem ne_zero : s.ε ≠ 0 := fun e =>
  let ⟨j, h⟩ := (s.grows.eventually_gt_atTop 0).exists
  h.ne' (Submodule.finrank_eq_zero.2 (by simp [part, e]))

theorem exists_section (g : L.Gen) : ∃ z ∈ L.Γ, s.ε * z ≠ 0 := by
  by_contra! h
  exact s.ne_zero (mul_one s.ε ▸ Submodule.mul_induction_on (C := (s.ε * · = 0)) (g (.fin, .fin)) (fun a m _ _ => by rw [← mul_assoc, h a m, zero_mul])
    (by simp +contextual [mul_add]))

variable [Infinite k]

def dot : P.Line →+ P.Line →+ ℝ := s.quadratic.bilin

theorem dot_eq (L M) : s.dot L M = s.χ (L + M) - s.χ L - s.χ M + s.χ 0 := rfl

theorem dot_comm (L M) : s.dot L M = s.dot M L := form_comm ..

attribute [irreducible] dot

def linear : P.Line →+ ℝ := .mk' (fun L => s.χ L - s.χ 0 - s.dot L L / 2) fun L M => by
  simp only [map_add, AddMonoidHom.add_apply]; linarith [s.dot_eq L M, s.dot_comm L M]

theorem χ_eq (L) : s.χ L = s.χ 0 + s.linear L + s.dot L L / 2 := by simp [linear]; ring

theorem dot_nonneg (g : M.Gen) (m : z ∈ L.Γ) (n : s.ε * z ≠ 0) : 0 ≤ s.dot M L := by
  obtain ⟨j, a, b⟩ := ((s.exists_acyclic g 0).and (s.exists_acyclic g L)).exists
  refine slope_nonneg (s.χ L - s.χ 0 + s.dot (j • P.h₁ + j • P.h₂) L) (.of_forall fun l => ?_)
  have h := s.h_le n m (j • P.h₁ + j • P.h₂ + (l : ℤ) • M)
  rw [← (a l).eq (M := j • P.h₁ + j • P.h₂ + (l : ℤ) • M), ← (b l).eq (M := j • P.h₁ + j • P.h₂ + (l : ℤ) • M + L)] at h
  have e := s.dot_eq (j • P.h₁ + j • P.h₂ + (l : ℤ) • M) L
  rw [map_add, map_zsmul, AddMonoidHom.add_apply, AddMonoidHom.smul_apply, zsmul_eq_mul, Int.cast_natCast] at e
  linarith

theorem dot_gen (g : M.Gen) (h : L.Gen) : 0 ≤ s.dot M L := let ⟨_, m, n⟩ := s.exists_section h; s.dot_nonneg g m n

theorem dot_eq_zero (a : x ∈ L.Γ) (b : z ∈ (-L).Γ) (m : s.ε * x ≠ 0) (n : s.ε * z ≠ 0) : s.dot L = 0 := AddMonoidHom.ext fun M => by
  simpa [s.dot_comm L] using shift_eq (f := (s.dot · L))
    (fun X N g => by simpa using le_antisymm (by simpa using s.dot_nonneg g b n) (s.dot_nonneg g a m)) 0 M

theorem eventually_twist : ∀ᶠ j : ℤ in atTop, s.Acyclic ((c : ℤ) • P.h₂ + j • P.h₁) := s.eventually_acyclic gen_zero.relGen.cast

theorem dot_self (M : P.Line) (h : ∀ n ≥ (0 : ℤ), s.χ (M + n • L) = s.h (M + n • L))
    (e : s.h (M + (0 + 1 + 1 : ℤ) • L) + s.h (M + (0 : ℤ) • L) = 2 * s.h (M + (0 + 1 : ℤ) • L)) : s.dot L L = 0 := by
  rw [← h _ (by omega), ← h _ le_rfl, ← h _ (by omega)] at e
  simp only [add_smul, zero_smul, one_smul, add_zero, ← add_assoc] at e
  linarith [(s.quadratic M L L).trans (s.dot_eq L L).symm]

@[simp] theorem dot₁ : s.dot P.h₁ P.h₁ = 0 := let ⟨j, a⟩ := s.eventually_twist.exists
  s.dot_self ((c : ℤ) • P.h₂ + j • P.h₁) (fun n _ => (a.mono n 0).eq) (s.step₁ (a.van 0 le_rfl).cast)

@[simp] theorem dot₂ : s.dot P.h₂ P.h₂ = 0 := let ⟨j, a⟩ := s.eventually_twist.exists
  s.dot_self ((c : ℤ) • P.h₂ + j • P.h₁) (fun n _ => (a.mono 0 n).eq) (s.step₂ a.gen.cast (a.van 0 le_rfl).cast)

theorem eventually_finrank : ∀ᶠ j : ℤ in atTop, s.linear P.h₂ + j * s.dot P.h₁ P.h₂ ∈
    Set.Icc (finrank k ↥(P.S j 0 ⊓ part k s.ε) : ℝ) (finrank k ↥(P.S j 0 ⊓ part k s.ε) * (c + 1)) := s.eventually_twist.mono fun j a => by
  have H (m : ℕ) (l : c ≤ m) : finrank k ↥(P.S j m ⊓ part k s.ε) = s.χ 0 + j * s.linear P.h₁ + m * (s.linear P.h₂ + j * s.dot P.h₁ P.h₂) := by
    rw [show P.S j m = (j • P.h₁ + (m : ℤ) • P.h₂).Γ from le_antisymm (fun _ h => S_le_Γ h) fun _ h => Γ_le_S h, ← h,
      ← (a.mono 0 (m - c)).eq (M := j • P.h₁ + (m : ℤ) • P.h₂), χ_eq]
    simp [s.dot_comm P.h₂ P.h₁]
    ring
  have lo (m) := (Nat.cast_le (α := ℝ)).2 (s.product j m).1
  have hi (m) := (Nat.cast_le (α := ℝ)).2 (s.product j m).2
  push_cast at lo hi
  generalize (finrank k ↥(P.S j 0 ⊓ part k s.ε) : ℝ) = d at *
  exact ⟨sub_nonneg.1 (slope_nonneg (s.χ 0 + j * s.linear P.h₁ - d) (eventually_atTop.2 ⟨c, fun m l => by linarith [H m l, lo m]⟩)),
    sub_nonneg.1 (slope_nonneg (d * (c + 1) - s.χ 0 - j * s.linear P.h₁) (eventually_atTop.2 ⟨c, fun m l => by linarith [H m l, hi m]⟩))⟩

theorem dot_pos : 0 < s.dot P.h₁ P.h₂ := by
  obtain ⟨j, h, a, b⟩ := (s.eventually_finrank.and (((tendsto_natCast_atTop_atTop.comp s.grows).eventually_gt_atTop (s.linear P.h₂)).and (eventually_ge_atTop 0))).exists
  exact pos_of_mul_pos_right ((lt_add_iff_pos_right _).1 (a.trans_le h.1)) (mod_cast b)

theorem dot_restrict {a b : Fin 3 → K} (one : 1 ∈ D.Γ) (ha : Spans (fun _ => L) a) (hb : Spans (fun _ => M) b)
    (h : ∀ i j, a i * b j - a j * b i ∈ (L + M - D).Γ) : s.dot D L = s.dot D M := by
  have ev (L : P.Line) : ∀ᶠ j : ℤ in atTop, s.Acyclic (j • P.h₁ + j • P.h₂ + L) := (s.exists_acyclic gen_zero L).mono fun j h => by convert h 0 using 1; lines
  obtain ⟨j, H⟩ := (eventually_all.2 fun i : Fin 2 => let N := ![L, M] i; (ev N).and ((ev (N - D)).and ((ev (-N)).and (ev (-N - N))))).exists
  generalize j • P.h₁ + j • P.h₂ = T at H
  let V := T.Γ ⊓ part k s.ε
  let f (a : Fin 3 → K) : (Fin 3 → V) →ₗ[k] K := dotProductBilin k k a ∘ₗ V.subtype.compLeft _
  have dim {L a} (ha : Spans (fun _ => L) a) (H : s.Acyclic (T + L) ∧ s.Acyclic (T + (L - D)) ∧ s.Acyclic (T + -L) ∧ s.Acyclic (T + (-L - L))) :
      s.χ (T + L) - s.χ (T + (L - D)) = finrank k ((Fin 3 → V) ⧸ ((T + (L - D)).Γ ⊓ part k s.ε).comap (f a)) := by
    let g := (f a).codRestrict ((T + L).Γ ⊓ part k s.ε) fun v => show ∑ i, a i * v i ∈ _ from sum_mem fun i _ => ⟨mul_Γ (ha.mem i) (v i).2.1, mul_mem_part _ (v i).2.2⟩
    have surj : Surjective g := fun x => by
      obtain ⟨v, m, e⟩ := ha.exact₀_inf (L := T + L) (H.2.2.2.gen.cast.glues _ s.large) (fun _ => H.2.2.1.gen.cast.glues _ s.large)
        (fun _ => s.glues (H.2.2.1.van 0 le_rfl).cast) x x.2
      exact ⟨fun i => ⟨v i, cast_Γ (m i).1, (m i).2⟩, Subtype.ext e⟩
    let W := ((T + (L - D)).Γ ⊓ part k s.ε).comap ((T + L).Γ ⊓ part k s.ε).subtype
    have e := ((W.mkQ ∘ₗ g).quotKerEquivOfSurjective (W.mkQ_surjective.comp surj)).finrank_eq
    rw [LinearMap.ker_comp, W.ker_mkQ] at e
    rw [H.1.eq, H.2.1.eq, Part.h, Part.h, ← W.finrank_quotient_add_finrank, ← e, Nat.cast_add,
      (Submodule.comapSubtypeEquivOfLe (inf_le_inf_right _ fun x m => one_mul x ▸ mul_Γ one m)).finrank_eq, add_sub_cancel_right]
    rfl
  have le {L M a b} (ha : Spans (fun _ => L) a) (hb : Spans (fun _ => M) b) (h : ∀ i j, a i * b j - a j * b i ∈ (L + M - D).Γ) :
      ((T + (L - D)).Γ ⊓ part k s.ε).comap (f a) ≤ ((T + (M - D)).Γ ⊓ part k s.ε).comap (f b) := fun v (m : ∑ i, a i * v i ∈ (T + (L - D)).Γ ⊓ part k s.ε) => by
    refine show ∑ i, b i * v i ∈ (T + (M - D)).Γ ⊓ part k s.ε from ⟨mem_Γ.2 fun l => ?_, sum_mem fun i _ => mul_mem_part _ (v i).2.2⟩
    obtain ⟨σ, hσ, e⟩ := ha.one l
    rw [← one_mul (∑ i, _), ← e, dotProduct, Finset.sum_mul]
    refine sum_mem fun i _ => ?_
    have : b i * ∑ j, a j * v j + ∑ j, (a i * b j - a j * b i) * v j ∈ (T + L + M - D).Γ := add_mem (mul_Γ (hb.mem i) m.1) (sum_mem fun j _ => mul_Γ (h i j) (v j).2.1)
    exact Set.mem_of_eq_of_mem (by simp only [Fin.sum_univ_three]; ring) (mul_mem (hσ i) (mem_Γ.1 this l))
  have e := dim ha (H 0)
  rw [(le ha hb h).antisymm (le hb ha fun i j => by simpa only [mul_comm, add_comm] using h j i), ← dim hb (H 1), s.χ_eq (T + L), s.χ_eq (T + M),
    s.χ_eq (T + (L - D)), s.χ_eq (T + (M - D))] at e
  simp only [map_add, map_sub, AddMonoidHom.add_apply, AddMonoidHom.sub_apply, s.dot_comm _ D] at e
  linarith

theorem count (g : (L - (c : ℤ) • P.h₂).RelGen) (flat : s.dot P.h₂ L = 0) : s.χ (L - P.h₁) ≤ 0 ∧
    ∀ l, -s.χ (L - P.h₁) < finrank k ↥(P.S l 0 ⊓ part k s.ε) → Glues fun α => (L + (l - 1) • P.h₁).E α ⊓ part k s.ε := by
  obtain ⟨J, a⟩ := (tendsto_natCast_atTop_atTop.eventually (s.eventually_acyclic (L := L - P.h₁) (g.mono (-1) 0))).exists
  have p := L.pencil.inf (s.pencil _)
  have _ (j : ℤ) : Module.Finite k (sec fun α => (L + j • P.h₁).E α ⊓ part k s.ε) := by rw [s.sec_eq]; infer_instance
  have key (l : ℤ) (U) (le : U ≤ P.S l 0 ⊓ part k s.ε) (no : U = ⊥ ∨ ¬Glues fun α => (L + (l - 1) • P.h₁).E α ⊓ part k s.ε) : finrank k U ≤ -s.χ (L - P.h₁) := by
    have := p.count (eq_bot_iff.2 fun x m => (s.mem_part.1 m.1.2).symm.trans <| by_contra fun n =>
        s.dot_pos.not_ge (by simpa [flat, s.dot_comm P.h₂ P.h₁] using s.dot_nonneg gen₂ (L := L + (-1 : ℤ) • P.h₁) ⟨m.1.1, m.2.1⟩ n)) U J
      (s.glues (a.van 0 le_rfl).cast) no (fun f h α x m => ⟨mul_E (Γ_le_E (S_le_Γ (le h).1 rfl)) m.1, mul_mem_part _ m.2⟩) fun f h n => by
        obtain ⟨q, monic, j, z, hz, e⟩ := s.div (le h).1 ((s.mem_part.1 (le h).2).trans_ne n)
        exact ⟨q, monic, fun x m => ⟨z * x, p.of (i := j) ⟨mul_E (Γ_le_E (S_le_Γ hz rfl)) m.1, mul_mem_part _ m.2⟩, by rw [← mul_assoc, e, mul_assoc, s.mem_part.1 m.2]⟩⟩
    rw [s.sec_eq, s.sec_eq] at this
    have : finrank k U + 2 * s.h (L + (J - 1 : ℤ) • P.h₁) ≤ s.h (L + (2 * J - 1 : ℤ) • P.h₁) := by unfold h; exact_mod_cast this
    rw [← a.eq (M := L + (J - 1 : ℤ) • P.h₁), ← (a.mono J 0).eq (M := L + (2 * J - 1 : ℤ) • P.h₁), s.χ_eq (L + _), s.χ_eq (L + _)] at this
    rw [χ_eq]
    simp at this ⊢
    linarith
  exact ⟨by simpa using key 0 ⊥ bot_le (.inl rfl), fun l h => by_contra fun n => h.not_ge (key l _ le_rfl (.inr n))⟩

end Part

end

end ArthurParameters.Spectator.Round.Plane
