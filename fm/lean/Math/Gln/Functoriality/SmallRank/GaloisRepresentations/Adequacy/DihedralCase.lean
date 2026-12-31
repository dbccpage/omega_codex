import Gln.Functoriality.SmallRank.GaloisRepresentations.Adequacy.CocyclesModuloScalars
import Gln.Functoriality.SmallRank.PadicHodgeTheory.TameInertiaWeights.EquivariantTriangularForm
section

open CharactersWithLocalConditions AutomorphyLiftingStatement Matrix ResidualImage

namespace TameTaylorWilesSystems
variable {n c l : ℕ} [Fact l.Prime] {e : Fin n ≃ ZMod l × ZMod c}

theorem col_ne (g : GL (Fin n) (kl l)) (j : Fin n) : ∃ i, g.val i j ≠ 0 := by
  by_contra h
  push Not at h
  have := congrFun (congrFun (Units.inv_mul g) j) j
  simp [Matrix.mul_apply, h] at this

theorem Aff.mul {g g' : GL (Fin n) (kl l)} {s b s' b' : ZMod l} {d d' : ZMod c} (h : Aff e g s b d)
    (h' : Aff e g' s' b' d') : Aff e (g * g') (s * s') (s * b' + b) (d' + d) := fun i j hij => by
  obtain ⟨x, -, hx⟩ := Finset.exists_ne_zero_of_sum_ne_zero (s := Finset.univ)
    (f := fun x => g.val i x * g'.val x j) (by simpa [Matrix.mul_apply] using hij)
  rw [h i x (left_ne_zero_of_mul hx), h' x j (right_ne_zero_of_mul hx)]
  ext <;> simp <;> ring

theorem Aff.ne {g : GL (Fin n) (kl l)} {s b : ZMod l} {d : ZMod c} (h : Aff e g s b d) {i j : Fin n}
    (hij : e i = (s * (e j).1 + b, (e j).2 + d)) : g.val i j ≠ 0 := by
  obtain ⟨i', hi'⟩ := col_ne g j
  have := h i' j hi'
  rw [← hij] at this
  rwa [← e.injective this]

theorem Aff.row {g : GL (Fin n) (kl l)} {s b : ZMod l} {d : ZMod c} (hs : s * s = 1) (h : Aff e g s b d)
    {i j j' : Fin n} (h1 : g.val i j ≠ 0) (h2 : g.val i j' ≠ 0) : j = j' := by
  have a := (h i j h1).symm.trans (h i j' h2)
  simp only [Prod.mk.injEq, add_left_inj] at a
  apply e.injective
  ext
  · have := congrArg (s * ·) a.1
    simpa [← mul_assoc, hs] using this
  · exact a.2

theorem Aff.inv {g : GL (Fin n) (kl l)} {s b : ZMod l} {d : ZMod c} (hs : s * s = 1) (h : Aff e g s b d) :
    Aff e g⁻¹ s (-(s * b)) (-d) := fun i j hij => by
  set i' := e.symm (s * (e i).1 + b, (e i).2 + d)
  have hi' : g.val i' i ≠ 0 := h.ne (by simp [i'])
  have := congrFun (congrFun (Units.mul_inv g) i') j
  rw [Matrix.mul_apply, Finset.sum_eq_single i (fun t _ hk => by
    by_cases z : g.val i' t = 0
    · rw [z, zero_mul]
    · exact absurd (h.row hs hi' z) (Ne.symm hk)) (by simp)] at this
  have ij : i' = j := by
    by_contra ne
    rw [one_apply_ne ne] at this
    exact mul_ne_zero hi' hij this
  rw [← ij]
  simp only [i', Equiv.apply_symm_apply]
  ext
  · simp only
    linear_combination (-(e i).1) * hs
  · simp

theorem Aff.one' : Aff e (1 : GL (Fin n) (kl l)) 1 0 0 := fun i j h => by
  rw [Units.val_one] at h
  by_cases e' : i = j
  · subst e'; simp
  · exact absurd (one_apply_ne e') h

theorem Aff.pow1 {g : GL (Fin n) (kl l)} {b : ZMod l} {d : ZMod c} (h : Aff e g 1 b d) (t : ℕ) :
    Aff e (g ^ t) 1 (t * b) (t * d) := by
  induction t with
  | zero => simpa using Aff.one'
  | succ t ih =>
    have := ih.mul h
    rw [← pow_succ] at this
    convert this using 2 <;> push_cast <;> ring

theorem Aff.diag {a : GL (Fin n) (kl l)} (h : Aff e a 1 0 0) : a.val = diagonal fun i => a.val i i := by
  ext i j
  by_cases ij : i = j
  · subst ij; simp
  · rw [diagonal_apply_ne _ ij]
    by_contra z
    exact ij (e.injective (by simpa using h i j z))

theorem Aff.diag_ne {a : GL (Fin n) (kl l)} (h : Aff e a 1 0 0) (i : Fin n) : a.val i i ≠ 0 :=
  h.ne (by simp)

theorem Aff.ord_diag {a : GL (Fin n) (kl l)} (h : Aff e a 1 0 0) : ∃ N, ¬ l ∣ N ∧ a ^ N = 1 := by
  obtain ⟨-, N, hN, hx⟩ := LarsenPink.TameInertiaTriangularForm.periodic GaloisComparison.fin_order_kl fun i => a.val i i
  refine ⟨N, fun d => (Nat.Prime.coprime_iff_not_dvd Fact.out).1 hN.symm d, Units.ext ?_⟩
  rw [Units.val_pow_eq_pow_val, h.diag, diagonal_pow, Units.val_one, ← diagonal_one]
  congr 1; funext i; exact hx i (h.diag_ne i)

theorem Aff.ord_refl (hl : l ≠ 2) (hc : ¬ l ∣ c) {g : GL (Fin n) (kl l)} {b : ZMod l} {d : ZMod c}
    (h : Aff e g (-1) b d) : ∃ N, ¬ l ∣ N ∧ g ^ N = 1 := by
  have h1 : Aff e (g * g) 1 0 (d + d) := by convert h.mul h using 2 <;> ring
  have h2 := h1.pow1 c
  rw [← pow_two, ← pow_mul] at h2
  obtain ⟨N, hN, hg⟩ := Aff.ord_diag (a := g ^ (2 * c)) (by
    convert h2 using 2 <;> simp)
  refine ⟨2 * c * N, fun dv => ?_, by rw [pow_mul, hg]⟩
  have hp : l.Prime := Fact.out
  rcases hp.dvd_mul.1 dv with d1 | d1
  · rcases hp.dvd_mul.1 d1 with d2 | d2
    · exact hl ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 d2)
    · exact hc d2
  · exact hN d1

end TameTaylorWilesSystems
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement Matrix ResidualImage

namespace TameTaylorWilesSystems
variable {n c l : ℕ} [Fact l.Prime] {e : Fin n ≃ ZMod l × ZMod c}

theorem hom_pow {H : Subgroup (GL (Fin n) (kl l))} {f : GL (Fin n) (kl l) → (kl l)}
    (hf : ∀ g ∈ (H : Set _), ∀ h ∈ (H : Set _), f (g * h) = f g + f h) {g : GL (Fin n) (kl l)} (hg : g ∈ H)
    {N : ℕ} (hN : ¬ l ∣ N) (h1 : g ^ N = 1) : f g = 0 := by
  have f1 : f 1 = 0 := by have := hf 1 H.one_mem 1 H.one_mem; simpa using this
  have p : ∀ t : ℕ, f (g ^ t) = t * f g := fun t => by
    induction t with
    | zero => simp [f1]
    | succ t ih => rw [pow_succ, hf _ (pow_mem hg t) _ hg, ih]; push_cast; ring
  have := p N
  rw [h1, f1] at this
  exact (mul_eq_zero.1 this.symm).resolve_left fun z => hN ((CharP.cast_eq_zero_iff _ l N).1 z)

theorem dihedral_additiveHom_eq_zero (hl : l ≠ 2) (hc : ¬ l ∣ c) {H : Subgroup (GL (Fin n) (kl l))}
    (h1 : ∀ g ∈ H, ∃ s b d, (s = 1 ∨ s = -1) ∧ Aff e g s b d) (h2 : ∀ b d, ∃ g ∈ H, Aff e g (-1) b d)
    (f : GL (Fin n) (kl l) → (kl l)) (hf : ∀ g ∈ (H : Set _), ∀ h ∈ (H : Set _), f (g * h) = f g + f h) :
    ∀ g ∈ (H : Set _), f g = 0 := by
  have refl : ∀ g ∈ H, ∀ b d, Aff e g (-1) b d → f g = 0 := fun g hg b d h => by
    obtain ⟨N, hN, hp⟩ := h.ord_refl hl hc
    exact hom_pow hf hg hN hp
  intro g hg
  obtain ⟨s, b, d, hs | hs, h⟩ := h1 g hg
  · subst hs
    obtain ⟨ρ, hρ, hρ'⟩ := h2 0 0
    have := refl _ (H.mul_mem hρ hg) _ _ (by convert hρ'.mul h using 2 <;> ring)
    rwa [hf _ hρ _ hg, refl _ hρ _ _ hρ', zero_add] at this
  · subst hs; exact refl g hg b d h

theorem dihedral_span_primeToChar_eq_top (hl : l ≠ 2) (hc : ¬ l ∣ c) {H : Subgroup (GL (Fin n) (kl l))}
    (h2 : ∀ b d, ∃ g ∈ H, Aff e g (-1) b d)
    (h3 : ∀ i j, i ≠ j → ∃ a ∈ H, Aff e a 1 0 0 ∧ a.val i i ≠ a.val j j) :
    Submodule.span (kl l) {x | ∃ g ∈ (H : Set (GL (Fin n) (kl l))), g.val = x ∧ ¬ l ∣ orderOf g} = ⊤ := by
  classical
  set S := {x | ∃ g ∈ (H : Set (GL (Fin n) (kl l))), g.val = x ∧ ¬ l ∣ orderOf g}
  let T : Set (Mat n (kl l)) := {x | ∃ a ∈ H, Aff e a 1 0 0 ∧ a.val = x}
  have ordR : ∀ g : GL (Fin n) (kl l), ∀ b d, Aff e g (-1) b d → ¬ l ∣ orderOf g := fun g b d h dv => by
    obtain ⟨N, hN, hp⟩ := h.ord_refl hl hc
    exact hN (dv.trans (orderOf_dvd_of_pow_eq_one hp))
  have clT : ∀ x ∈ Submonoid.closure T, x ∈ T := fun x hx => by
    induction hx using Submonoid.closure_induction with
    | mem x hx => exact hx
    | one => exact ⟨1, H.one_mem, Aff.one', rfl⟩
    | mul x y _ _ a b =>
      obtain ⟨a, ha, a1, rfl⟩ := a
      obtain ⟨b, hb, b1, rfl⟩ := b
      exact ⟨a * b, H.mul_mem ha hb, by convert a1.mul b1 using 2 <;> simp, rfl⟩
  have stepA : ∀ g ∈ H, ∀ b d, Aff e g (-1) b d → ∀ z ∈ Algebra.adjoin (kl l) T,
      z * g.val ∈ Submodule.span (kl l) S := fun g hg b d h z hz => by
    rw [← Subalgebra.mem_toSubmodule, Algebra.adjoin_eq_span] at hz
    induction hz using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨a, ha, a1, rfl⟩ := clT x hx
      exact Submodule.subset_span ⟨a * g, H.mul_mem ha hg, rfl, ordR _ _ _ (by
        convert a1.mul h using 2 <;> simp)⟩
    | zero => simp
    | add x y _ _ a b => rw [add_mul]; exact Submodule.add_mem _ a b
    | smul a x _ b => rw [smul_mul_assoc]; exact Submodule.smul_mem _ a b
  have stepB : ∀ i, single i i (1 : (kl l)) ∈ Algebra.adjoin (kl l) T := fun i => by
    choose! a ha using fun j (hj : j ≠ i) => h3 i j (Ne.symm hj)
    let f : Fin n → Fin n → (kl l) := fun j t =>
      ((a j).val i i - (a j).val j j)⁻¹ * ((a j).val t t - (a j).val j j)
    have hF : ∀ j ∈ Finset.univ.erase i, diagonal (f j) ∈ Algebra.adjoin (kl l) T := fun j hj => by
      have hj := Finset.ne_of_mem_erase hj
      have e1 : diagonal (f j) = ((a j).val i i - (a j).val j j)⁻¹ •
          ((a j).val - algebraMap (kl l) (Mat n (kl l)) ((a j).val j j)) := by
        rw [(ha j hj).2.1.diag]
        ext p q
        by_cases pq : p = q
        · subst pq; simp [f, algebraMap_eq_diagonal]
        · simp [f, algebraMap_eq_diagonal, diagonal_apply_ne _ pq]
      rw [e1]
      exact Subalgebra.smul_mem _ (Subalgebra.sub_mem _
        (Algebra.subset_adjoin (show (a j).val ∈ T from ⟨a j, (ha j hj).1, (ha j hj).2.1, rfl⟩)) (Subalgebra.algebraMap_mem _ _)) _
    have key : ∀ s : Finset (Fin n), s ⊆ Finset.univ.erase i →
        diagonal (fun t => ∏ j ∈ s, f j t) ∈ Algebra.adjoin (kl l) T := fun s => by
      induction s using Finset.induction_on with
      | empty => intro _; simp only [Finset.prod_empty, diagonal_one]; exact Subalgebra.one_mem _
      | insert a s ha ih =>
        intro hs
        have e2 : diagonal (fun t => ∏ j ∈ insert a s, f j t) =
            diagonal (f a) * diagonal (fun t => ∏ j ∈ s, f j t) := by
          rw [diagonal_mul_diagonal]; congr 1; funext t; rw [Finset.prod_insert ha]
        rw [e2]
        exact Subalgebra.mul_mem _ (hF a (hs (Finset.mem_insert_self a s)))
          (ih ((Finset.subset_insert a s).trans hs))
    have := key _ le_rfl
    convert this using 1
    ext p q
    by_cases pq : p = q
    · subst pq
      by_cases pi : p = i
      · subst pi
        rw [diagonal_apply_eq, Finset.prod_eq_one fun j hj => inv_mul_cancel₀ (sub_ne_zero.2
          (ha j (Finset.ne_of_mem_erase hj)).2.2)]
        simp
      · rw [diagonal_apply_eq, Finset.prod_eq_zero (i := p) (Finset.mem_erase.2 ⟨pi, Finset.mem_univ _⟩)
          (by simp [f])]
        simp [single_apply, Ne.symm pi]
    · rw [diagonal_apply_ne _ pq]; simp only [single_apply]; rw [if_neg (fun h => pq (h.1.symm.trans h.2))]
  have stepC : ∀ i j, single i j (1 : (kl l)) ∈ Submodule.span (kl l) S := fun i j => by
    obtain ⟨g, hg, h⟩ := h2 ((e i).1 + (e j).1) ((e i).2 - (e j).2)
    have gij : g.val i j ≠ 0 := h.ne (by ext <;> simp)
    have e1 : single i i (1 : (kl l)) * g.val = g.val i j • single i j 1 := by
      ext p q
      rw [Matrix.mul_apply, Matrix.smul_apply]
      by_cases pi : i = p
      · subst pi
        rw [Finset.sum_eq_single i (fun b _ hb => by simp [single_apply, Ne.symm hb]) (by simp)]
        by_cases jq : j = q
        · subst jq; simp
        · have : g.val i q = 0 := by
            by_contra z; exact jq (h.row (by ring) gij z)
          simp [jq, this, single_apply]
      · simp [pi, single_apply]
    have := Submodule.smul_mem _ (g.val i j)⁻¹ (stepA g hg _ _ h _ (stepB i))
    rwa [e1, smul_smul, inv_mul_cancel₀ gij, one_smul] at this
  rw [eq_top_iff]
  intro X _
  rw [Matrix.matrix_eq_sum_single X]
  exact Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun j _ => by
    rw [← mul_one (X i j), ← smul_eq_mul, ← smul_single]
    exact Submodule.smul_mem _ _ (stepC i j)

end TameTaylorWilesSystems
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement Matrix ResidualImage

namespace TameTaylorWilesSystems
variable {n c l : ℕ} [Fact l.Prime] [NeZero c] {e : Fin n ≃ ZMod l × ZMod c}

theorem Aff.conj {g a : GL (Fin n) (kl l)} {s b b' : ZMod l} {d : ZMod c} (hs : s * s = 1)
    (h : Aff e g s b d) (ha : Aff e a 1 b' 0) : Aff e (g * a * g⁻¹) 1 (s * b') 0 := by
  convert (h.mul ha).mul (h.inv hs) using 2
  · linear_combination -hs
  · linear_combination b * hs
  · ring

theorem Aff.conjDiag {g : GL (Fin n) (kl l)} {s b : ZMod l} {d : ZMod c} (hs : s * s = 1)
    (h : Aff e g s b d) (u : Fin n → (kl l)) : g.val * diagonal u * g⁻¹.val =
      diagonal fun i => u (e.symm (s * ((e i).1 - b), (e i).2 - d)) := by
  have key : g.val * diagonal u = diagonal (fun i => u (e.symm (s * ((e i).1 - b), (e i).2 - d))) *
      g.val := by
    ext i j
    rw [mul_diagonal, diagonal_mul]
    by_cases z : g.val i j = 0
    · simp [z]
    · have hij := h i j z
      have : e.symm (s * ((e i).1 - b), (e i).2 - d) = j := by
        rw [hij, Equiv.symm_apply_eq]
        ext
        · simp only; linear_combination ((e j).1) * hs
        · simp
      rw [this, mul_comm]
  rw [key, mul_assoc, Units.mul_inv, mul_one]

noncomputable def rowProjector (e : Fin n ≃ ZMod l × ZMod c) (y : ZMod c) : Mat n (kl l) :=
  diagonal fun i => if (e i).2 = y then 1 else 0

theorem trace_rowProjector_mul (y : ZMod c) (D : Mat n (kl l)) :
    (rowProjector e y * D).trace = ∑ x : ZMod l, D (e.symm (x, y)) (e.symm (x, y)) := by
  classical
  rw [rowProjector, trace]
  simp only [diag_apply, diagonal_mul, ite_mul, one_mul, zero_mul]
  rw [← e.symm.sum_comp, Fintype.sum_prod_type]
  simp only [Equiv.apply_symm_apply]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_eq_single y (fun y' _ hy => if_neg hy) (by simp), if_pos rfl]

theorem trace_rowProjector (y : ZMod c) : (rowProjector (l := l) e y).trace = 0 := by
  have := trace_rowProjector_mul (e := e) y 1
  rw [mul_one] at this
  rw [this]
  simp [one_apply, ZMod.card, CharP.cast_eq_zero]

theorem Aff.commute_rowProjector_of_affine {g : GL (Fin n) (kl l)} {s b : ZMod l} (h : Aff e g s b 0) (y : ZMod c) :
    g.val * rowProjector e y = rowProjector e y * g.val := by
  ext i j
  rw [rowProjector, mul_diagonal, diagonal_mul]
  by_cases z : g.val i j = 0
  · simp [z]
  · have := congrArg Prod.snd (h i j z)
    simp only [add_zero] at this
    rw [this, mul_comm]

theorem telescope (w : ZMod l → (kl l)) (hw : ∑ x, w x = 0) :
    ∃ v : ZMod l → (kl l), ∀ x, v (x - 1) - v x = w x := by
  classical
  have l1 : (1 : ZMod l).val = 1 := ZMod.val_one l
  refine ⟨fun x => -∑ t ∈ Finset.univ.filter (fun t : ZMod l => t ≠ 0 ∧ t.val ≤ x.val), w t,
    fun x => ?_⟩
  by_cases x0 : x = 0
  · subst x0
    have e1 : Finset.univ.filter (fun t : ZMod l => t ≠ 0 ∧ t.val ≤ (0 : ZMod l).val) = ∅ := by
      ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      rintro ⟨h1, h2⟩; exact h1 ((ZMod.val_eq_zero t).1 (by simpa using h2))
    have e2 : Finset.univ.filter (fun t : ZMod l => t ≠ 0 ∧ t.val ≤ (0 - 1 : ZMod l).val) =
        Finset.univ.erase 0 := by
      ext t
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true,
        and_iff_left_iff_imp]
      intro _
      rw [zero_sub, ZMod.val_neg_of_ne_zero, l1]
      have := ZMod.val_lt t
      omega
    beta_reduce
    rw [e1, e2, Finset.sum_empty, neg_zero, sub_zero]
    have := Finset.add_sum_erase Finset.univ w (Finset.mem_univ 0)
    linear_combination -this - hw
  · have hx : 1 ≤ x.val := Nat.one_le_iff_ne_zero.2 ((ZMod.val_ne_zero x).2 x0)
    have vs : (x - 1).val = x.val - 1 := by rw [ZMod.val_sub (by rw [l1]; exact hx), l1]
    beta_reduce
    rw [neg_sub_neg, Finset.sum_filter, Finset.sum_filter, ← Finset.sum_sub_distrib,
      Finset.sum_eq_single x (fun t _ tx => by
        have : t.val ≠ x.val := fun h => tx (ZMod.val_injective _ h)
        rw [vs]
        by_cases t0 : t = 0 <;> simp only [t0, ne_eq, not_true_eq_false, false_and, if_false,
          sub_zero, not_false_eq_true, true_and]
        by_cases a : t.val ≤ x.val - 1
        · rw [if_pos (by omega), if_pos a, sub_self]
        · rw [if_neg (by omega), if_neg a, sub_zero]) (by simp)]
    rw [vs, if_pos ⟨x0, le_rfl⟩, if_neg (by omega), sub_zero]

end TameTaylorWilesSystems
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement Matrix ResidualImage

namespace TameTaylorWilesSystems
variable {n c l : ℕ} [Fact l.Prime] [NeZero c] {e : Fin n ≃ ZMod l × ZMod c}

theorem dihedral_cocycle_isCoboundary (hl : l ≠ 2) (hc : ¬ l ∣ c) {H : Subgroup (GL (Fin n) (kl l))} [Finite H]
    (h1 : ∀ g ∈ H, ∃ s b d, (s = 1 ∨ s = -1) ∧ Aff e g s b d) (h2 : ∀ b d, ∃ g ∈ H, Aff e g (-1) b d)
    (h3 : ∀ i j, i ≠ j → ∃ a ∈ H, Aff e a 1 0 0 ∧ a.val i i ≠ a.val j j)
    (c' : GL (Fin n) (kl l) → Mat n (kl l)) (hc' : Ad.Coc (MonoidHom.id _) H c') :
    Ad.Cob (MonoidHom.id _) H c' := by
  classical
  have hs1 : ∀ g ∈ H, ∃ s b d, s * s = 1 ∧ Aff e g s b d := fun g hg => by
    obtain ⟨s, b, d, hs, h⟩ := h1 g hg
    exact ⟨s, b, d, by rcases hs with rfl | rfl <;> ring, h⟩
  let A : Subgroup (GL (Fin n) (kl l)) :=
    { carrier := {a | a ∈ H ∧ Aff e a 1 0 0}
      mul_mem' := fun {a b} ha hb => ⟨H.mul_mem ha.1 hb.1, by convert ha.2.mul hb.2 using 2 <;> simp⟩
      one_mem' := ⟨H.one_mem, Aff.one'⟩
      inv_mem' := fun {a} ha => ⟨H.inv_mem ha.1, by convert ha.2.inv (by simp) using 2 <;> simp⟩ }
  have AH : A ≤ H := fun a ha => ha.1
  have : Finite A := Finite.of_injective _ (Subgroup.inclusion_injective AH)
  have ixA : ¬ l ∣ (⊥ : Subgroup (GL (Fin n) (kl l))).relIndex A := Ad.idx_of_pow
    (fun g _ h _ hh => by rw [Subgroup.mem_bot] at hh ⊢; rw [hh]; group) (fun g hg => by
      obtain ⟨N, hN, hp⟩ := hg.2.ord_diag
      exact ⟨N, hN, by rw [hp]; exact one_mem _⟩)
  obtain ⟨X, hX⟩ := Ad.cob_res ixA (hc'.mono AH) (Ad.cob_bot (hc'.mono AH))
  refine Ad.Cob.of_sub (X := X) ?_
  set d := fun g => c' g - ((MonoidHom.id (GL (Fin n) (kl l)) g).val * X *
    (MonoidHom.id (GL (Fin n) (kl l)) g)⁻¹.val - X) with hd'
  have hd : Ad.Coc (MonoidHom.id _) H d := hc'.sub X
  have hdA : ∀ a ∈ A, ∃ β : (kl l), d a = β • 1 := fun a ha => by
    obtain ⟨β, hβ⟩ := hX a ha
    exact ⟨β, by simp only [hd', hβ]; abel⟩
  have sc : ∀ g ∈ H, ∀ a ∈ A, ∃ β : (kl l), a.val * d g * a⁻¹.val = d g + β • 1 := by
    intro g hg a ha
    obtain ⟨s, b, δ, hs, hgA⟩ := hs1 g hg
    have m1 : g⁻¹ * a * g ∈ A := ⟨mul_mem (mul_mem (inv_mem hg) (AH ha)) hg, by
      simpa using (hgA.inv hs).conj hs ha.2⟩
    obtain ⟨α, e1⟩ := hd a (AH ha) g hg
    obtain ⟨β₁, e2⟩ := hdA a ha
    obtain ⟨α', e3⟩ := hd g hg _ m1.1
    obtain ⟨β₂, e4⟩ := hdA _ m1
    simp only [MonoidHom.id_apply] at e1 e3
    rw [show g * (g⁻¹ * a * g) = a * g by group, e4, Ad.conj_smul] at e3
    refine ⟨β₂ + α' - β₁ - α, ?_⟩
    calc a.val * d g * a⁻¹.val = (d a + a.val * d g * a⁻¹.val + α • 1) - d a - α • 1 := by abel
      _ = (d g + β₂ • 1 + α' • 1) - β₁ • 1 - α • 1 := by rw [← e1, e3, e2]
      _ = _ := by simp only [sub_smul, add_smul]; abel
  have off : ∀ g ∈ H, ∀ i j, i ≠ j → d g i j = 0 := by
    intro g hg i j ij
    obtain ⟨a, ha, a1, a2⟩ := h3 i j ij
    obtain ⟨β, hβ⟩ := sc g hg a ⟨ha, a1⟩
    have ai' : Aff e a⁻¹ 1 0 0 := by simpa using a1.inv (by simp)
    have en := congrFun (congrFun hβ i) j
    rw [a1.diag, ai'.diag, mul_diagonal, diagonal_mul, Matrix.add_apply, Matrix.smul_apply,
      one_apply_ne ij, smul_zero, add_zero] at en
    have inv1 : a⁻¹.val j j * a.val j j = 1 := by
      have := congrFun (congrFun (Units.inv_mul a) j) j
      rw [ai'.diag, a1.diag, diagonal_mul_diagonal, diagonal_apply_eq, one_apply_eq] at this
      exact this
    by_contra hD
    apply a2
    have en' : (a.val i i * a⁻¹.val j j) * d g i j = 1 * d g i j := by linear_combination en
    have q := mul_right_cancel₀ hD en'
    calc a.val i i = a.val i i * (a⁻¹.val j j * a.val j j) := by rw [inv1, mul_one]
      _ = _ := by rw [← mul_assoc, q, one_mul]
  have lmul : ∀ g ∈ H, ∀ s b, Aff e g s b 0 → ∀ h ∈ H, ∀ y,
      (rowProjector e y * d (g * h)).trace = (rowProjector e y * d g).trace + (rowProjector e y * d h).trace := by
    intro g hg s b hA h hh y
    obtain ⟨α, hα⟩ := hd g hg h hh
    simp only [MonoidHom.id_apply] at hα
    rw [hα, mul_add, mul_add, trace_add, trace_add, mul_smul_comm, mul_one, trace_smul, trace_rowProjector,
      smul_zero, add_zero]
    congr 1
    rw [show rowProjector e y * (g.val * d h * g⁻¹.val) = g.val * (rowProjector e y * d h) * g⁻¹.val by
      simp only [← mul_assoc, hA.commute_rowProjector_of_affine y], Matrix.trace_mul_comm, ← mul_assoc, Units.inv_mul,
      one_mul]
  have l1 : ∀ y, (rowProjector e y * d 1).trace = 0 := fun y => by
    obtain ⟨β, hβ⟩ := hd.one
    rw [hβ, mul_smul_comm, mul_one, trace_smul, trace_rowProjector, smul_zero]
  have lr : ∀ g ∈ H, ∀ b, Aff e g (-1) b 0 → ∀ y, (rowProjector e y * d g).trace = 0 := by
    intro g hg b hA y
    obtain ⟨N, hN, hp⟩ := hA.ord_refl hl hc
    have p : ∀ t : ℕ, (rowProjector e y * d (g ^ t)).trace = t * (rowProjector e y * d g).trace := fun t => by
      induction t with
      | zero => simp [l1]
      | succ t ih =>
        rw [pow_succ', lmul g hg _ _ hA _ (pow_mem hg t) y, ih]; push_cast; ring
    have := p N
    rw [hp, l1] at this
    exact (mul_eq_zero.1 this.symm).resolve_left fun z => hN ((CharP.cast_eq_zero_iff _ l N).1 z)
  obtain ⟨ρ1, hρ1, A1⟩ := h2 1 0
  obtain ⟨ρ0, hρ0, A0⟩ := h2 0 0
  set σ := ρ1 * ρ0
  have hσ : σ ∈ H := mul_mem hρ1 hρ0
  have Aσ : Aff e σ 1 1 0 := by convert A1.mul A0 using 2 <;> ring
  have lσ : ∀ y, (rowProjector e y * d σ).trace = 0 := fun y => by
    rw [lmul ρ1 hρ1 _ _ A1 ρ0 hρ0 y, lr ρ1 hρ1 1 A1 y, lr ρ0 hρ0 0 A0 y, add_zero]
  choose v hv using fun y => telescope (fun x => d σ (e.symm (x, y)) (e.symm (x, y))) (by
    rw [← trace_rowProjector_mul]; exact lσ y)
  let u : Fin n → (kl l) := fun i => v (e i).2 (e i).1
  have dσ : d σ = σ.val * diagonal u * σ⁻¹.val - diagonal u := by
    rw [Aσ.conjDiag (by ring) u]
    ext i j
    by_cases ij : i = j
    · subst ij
      have := hv (e i).2 (e i).1
      simp only [Prod.mk.eta, Equiv.symm_apply_apply] at this
      simp only [Matrix.sub_apply, diagonal_apply_eq, u, Equiv.apply_symm_apply, one_mul, sub_zero]
      exact this.symm
    · rw [Matrix.sub_apply, diagonal_apply_ne _ ij, diagonal_apply_ne _ ij, sub_zero, off σ hσ i j ij]
  refine Ad.Cob.of_sub (X := diagonal u) ?_
  set d₂ := fun g => d g - ((MonoidHom.id (GL (Fin n) (kl l)) g).val * diagonal u *
    (MonoidHom.id (GL (Fin n) (kl l)) g)⁻¹.val - diagonal u) with hd2'
  have hd2 : Ad.Coc (MonoidHom.id _) H d₂ := hd.sub (diagonal u)
  have d2σ : d₂ σ = 0 := by simp only [hd2', MonoidHom.id_apply, dσ, sub_self]
  have d2A : ∀ a ∈ A, ∃ β : (kl l), d₂ a = β • 1 := fun a ha => by
    obtain ⟨β, hβ⟩ := hdA a ha
    refine ⟨β, ?_⟩
    simp only [hd2', MonoidHom.id_apply, hβ]
    rw [ha.2.conjDiag (by ring) u]
    simp [u]
  have hpowScalar : ∀ t : ℕ, ∃ β : (kl l), d₂ (σ ^ t) = β • 1 := fun t => by
    induction t with
    | zero => simpa using hd2.one
    | succ t ih =>
      obtain ⟨β, hβ⟩ := ih
      obtain ⟨α, hα⟩ := hd2 σ hσ (σ ^ t) (pow_mem hσ t)
      simp only [MonoidHom.id_apply] at hα
      rw [← pow_succ'] at hα
      rw [hα, d2σ, hβ, Ad.conj_smul, zero_add]
      exact ⟨β + α, by rw [add_smul]⟩
  have L1 : ∀ g ∈ H, ∀ b, Aff e g 1 b 0 → ∃ β : (kl l), d₂ g = β • 1 := by
    intro g hg b hgA
    have Ai : Aff e σ⁻¹ 1 (-1) 0 := by simpa using Aσ.inv (by ring)
    have At := Ai.pow1 b.val
    have aA : (σ⁻¹) ^ b.val * g ∈ A := ⟨mul_mem (pow_mem (inv_mem hσ) _) hg, by
      convert At.mul hgA using 2
      · simp
      · rw [ZMod.natCast_zmod_val]; ring
      · simp⟩
    obtain ⟨β₁, h₁⟩ := hpowScalar b.val
    obtain ⟨β₂, h₂⟩ := d2A _ aA
    obtain ⟨α, hα⟩ := hd2 (σ ^ b.val) (pow_mem hσ _) _ aA.1
    simp only [MonoidHom.id_apply] at hα
    rw [show σ ^ b.val * ((σ⁻¹) ^ b.val * g) = g by rw [inv_pow, mul_inv_cancel_left]] at hα
    rw [hα, h₁, h₂, Ad.conj_smul]
    exact ⟨β₁ + β₂ + α, by simp only [add_smul]⟩
  let Lg : Subgroup (GL (Fin n) (kl l)) :=
    { carrier := {g | g ∈ H ∧ ∃ b, Aff e g 1 b 0}
      mul_mem' := fun {a b} ha hb => by
        obtain ⟨x, hx⟩ := ha.2
        obtain ⟨y, hy⟩ := hb.2
        exact ⟨H.mul_mem ha.1 hb.1, _, by convert hx.mul hy using 2 <;> simp⟩
      one_mem' := ⟨H.one_mem, 0, Aff.one'⟩
      inv_mem' := fun {a} ha => by
        obtain ⟨x, hx⟩ := ha.2
        exact ⟨H.inv_mem ha.1, _, by convert hx.inv (by simp) using 2 <;> simp⟩ }
  have cobL : Ad.Cob (MonoidHom.id _) Lg d₂ := ⟨0, fun g hg => by
    obtain ⟨b, hb⟩ := hg.2
    obtain ⟨β, hβ⟩ := L1 g hg.1 b hb
    exact ⟨β, by simp [hβ]⟩⟩
  have ixL : ¬ l ∣ Lg.relIndex H := Ad.idx_of_pow (fun g hg h hh hL => by
      obtain ⟨s, b, δ, hs, hgA⟩ := hs1 g hg
      obtain ⟨b', hb'⟩ := hL.2
      exact ⟨mul_mem (mul_mem hg hh) (inv_mem hg), _, hgA.conj hs hb'⟩) (fun g hg => by
      obtain ⟨s, b, δ, hs, hgA⟩ := hs1 g hg
      have h1' : Aff e (g * g) 1 (s * b + b) (δ + δ) := by
        convert hgA.mul hgA using 2 <;> first | exact hs.symm | ring
      refine ⟨2 * c, fun dv => ?_, ?_⟩
      · have hp : l.Prime := Fact.out
        rcases hp.dvd_mul.1 dv with d1 | d1
        · exact hl ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 d1)
        · exact hc d1
      · rw [pow_mul, pow_two]
        exact ⟨pow_mem (mul_mem hg hg) _, _, by simpa using h1'.pow1 c⟩)
  exact Ad.cob_res ixL hd2 cobL

end TameTaylorWilesSystems
end
section

namespace TameTaylorWilesSystems

theorem adDih : T.AdequacyDihedralCase := by
  intro n c l _ e H hl hc fH h1 h2 h3
  haveI : NeZero c := ⟨fun h => hc (h ▸ dvd_zero l)⟩
  exact Ad.as_of H (fun f hf => dihedral_additiveHom_eq_zero hl hc h1 h2 f hf)
    (fun c' hc' => dihedral_cocycle_isCoboundary hl hc h1 h2 h3 c' hc') (dihedral_span_primeToChar_eq_top hl hc h2 h3)

end TameTaylorWilesSystems

end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement Matrix ResidualImage

namespace TameTaylorWilesSystems.Ad
variable {m l : ℕ} [Fact l.Prime]

theorem frob_eq (t : ℕ) : (fun x : (kl l) => x ^ l ^ t) = ⇑(iterateFrobenius (kl l) l t) := by
  funext x; rw [iterateFrobenius_def]

theorem kind_two {f : ℕ} {F' : GL (Fin m) (kl l) →* GL (Fin m) (kl l)} (hF : LarsenPink.Kind (l ^ f) F') (g) :
    (F' (F' g)).val = g.val.map (· ^ l ^ (2 * f)) := by
  have e2 : (fun x : (kl l) => x ^ l ^ (2 * f)) = (fun x : (kl l) => x ^ l ^ f) ∘ (fun x : (kl l) => x ^ l ^ f) := by
    funext x; simp only [Function.comp]; rw [← pow_mul, ← pow_add]; ring_nf
  rcases hF with h | h
  · rw [h, h, Matrix.map_map, e2]
  · rw [h, ← map_inv, h, inv_inv, Matrix.transpose_map, Matrix.map_map, Matrix.transpose_transpose, e2]

theorem kind_iter {f : ℕ} {F' : GL (Fin m) (kl l) →* GL (Fin m) (kl l)} (hF : LarsenPink.Kind (l ^ f) F') (i : ℕ) (g) :
    (F'^[2 * i] g).val = g.val.map (· ^ l ^ (2 * f * i)) := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [show 2 * (i + 1) = 2 + 2 * i by ring, Function.iterate_add_apply, Function.iterate_succ_apply,
      Function.iterate_one, kind_two hF, ih, Matrix.map_map]
    congr 1; funext x; simp only [Function.comp]; rw [← pow_mul, ← pow_add]; ring_nf

theorem det_frob (t : ℕ) (M : Mat m (kl l)) : (M.map (· ^ l ^ t)).det = M.det ^ l ^ t := by
  rw [frob_eq]; exact (RingHom.map_det _ M).symm.trans (iterateFrobenius_def _ _ _)

theorem kind_det {f : ℕ} {F' : GL (Fin m) (kl l) →* GL (Fin m) (kl l)} (hF : LarsenPink.Kind (l ^ f) F') :
    ∃ e1 : ℤ, (e1 = (l ^ f : ℕ) ∨ e1 = -(l ^ f : ℕ)) ∧
      ∀ g, Matrix.GeneralLinearGroup.det (F' g) = Matrix.GeneralLinearGroup.det g ^ e1 := by
  rcases hF with h | h
  · refine ⟨(l ^ f : ℕ), .inl rfl, fun g => Units.ext ?_⟩
    rw [zpow_natCast, Units.val_pow_eq_pow_val, GeneralLinearGroup.val_det_apply,
      GeneralLinearGroup.val_det_apply, h, det_frob]
  · refine ⟨-(l ^ f : ℕ), .inr rfl, fun g => Units.ext ?_⟩
    rw [_root_.zpow_neg, zpow_natCast, ← inv_pow, Units.val_pow_eq_pow_val,
      GeneralLinearGroup.val_det_apply, h, det_transpose, det_frob, ← map_inv,
      GeneralLinearGroup.val_det_apply]

theorem kind_center {f : ℕ} {F' : GL (Fin m) (kl l) →* GL (Fin m) (kl l)} (hF : LarsenPink.Kind (l ^ f) F') {z}
    (hz : z ∈ Subgroup.center (GL (Fin m) (kl l))) : F' z ∈ Subgroup.center (GL (Fin m) (kl l)) := by
  obtain ⟨c, hc⟩ := GeneralLinearGroup.mem_center_iff_val_mem_range_scalar.1 hz
  obtain ⟨c', hc'⟩ := GeneralLinearGroup.mem_center_iff_val_mem_range_scalar.1 (inv_mem hz)
  refine GeneralLinearGroup.mem_center_iff_val_mem_range_scalar.2 ?_
  have hl := (Fact.out : l.Prime).ne_zero
  rcases hF with h | h
  · exact ⟨c ^ l ^ f, by rw [h, ← hc]; ext i j; by_cases e : i = j <;> simp [e, hl]⟩
  · refine ⟨c' ^ l ^ f, ?_⟩
    rw [h, ← hc']
    ext i j
    by_cases e : i = j
    · simp [e, hl]
    · have e' : j ≠ i := fun x => e x.symm
      simp [e, e', hl]

theorem comm_diag {M : Mat m (kl l)} {w : Fin m → (kl l)} (hw : Function.Injective w)
    (h : M * diagonal w = diagonal w * M) : M = diagonal fun i => M i i := by
  ext i j
  by_cases ij : i = j
  · subst ij; simp
  · rw [diagonal_apply_ne _ ij]
    have := congrFun (congrFun h i) j
    rw [mul_diagonal, diagonal_mul] at this
    have : M i j * (w j - w i) = 0 := by linear_combination this
    exact (mul_eq_zero.1 this).resolve_right (sub_ne_zero.2 fun e => ij (hw e).symm)

end TameTaylorWilesSystems.Ad
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement Matrix ResidualImage

namespace TameTaylorWilesSystems.Ad
variable {m l : ℕ} [Fact l.Prime]

theorem exists_zpow_eq₂ {S : ℤ} (hS : S ≠ 0) (D : (kl l)ˣ) : ∃ a : (kl l)ˣ, a ^ S = D := by
  have hn : 0 < S.natAbs := Int.natAbs_pos.2 hS
  rcases Int.natAbs_eq S with e | e
  · obtain ⟨b, hb⟩ := IsAlgClosed.exists_pow_nat_eq (D : (kl l)) hn
    have b0 : b ≠ 0 := fun z => D.ne_zero (by rw [← hb, z, zero_pow hn.ne'])
    exact ⟨Units.mk0 b b0, by rw [e, zpow_natCast]; exact Units.ext (by simpa using hb)⟩
  · obtain ⟨b, hb⟩ := IsAlgClosed.exists_pow_nat_eq ((D⁻¹ : (kl l)ˣ) : (kl l)) hn
    have b0 : b ≠ 0 := fun z => D⁻¹.ne_zero (by rw [← hb, z, zero_pow hn.ne'])
    refine ⟨Units.mk0 b b0, ?_⟩
    rw [e, _root_.zpow_neg, zpow_natCast, inv_eq_iff_eq_inv]
    exact Units.ext (by simpa using hb)

theorem torus_norm (hm : 0 < m) {f : ℕ} {F' : GL (Fin m) (kl l) →* GL (Fin m) (kl l)} (hq : 23 ≤ l ^ f)
    (hF : LarsenPink.Kind (l ^ f) F') (B : GL (Fin m) (kl l)) (w : Fin m → (kl l)) (hw : Function.Injective w)
    (x' : GL (Fin m) (kl l)) (hx : x'.val = B.val * diagonal w * B⁻¹.val)
    (hxF : ∃ z ∈ Subgroup.center (GL (Fin m) (kl l)), F' x' = x' * z) (f₀ : GL (Fin m) (kl l)) (hf₀ : F' f₀ = f₀) :
    ∃ τ, F' τ = τ ∧ Matrix.GeneralLinearGroup.det τ = Matrix.GeneralLinearGroup.det f₀ ∧
      τ * x' = x' * τ := by
  obtain ⟨e1, he1, hdet⟩ := kind_det hF
  set D := Matrix.GeneralLinearGroup.det f₀
  have hDe : D ^ e1 = D := by rw [← hdet, hf₀]
  let Cm : GL (Fin m) (kl l) → Prop := fun y => y * x' = x' * y
  have dg : ∀ y, Cm y → (B⁻¹ * y * B).val = diagonal fun i => (B⁻¹ * y * B).val i i := fun y hy =>
    comm_diag hw (by
      have e := congrArg Units.val hy
      simp only [Units.val_mul] at e ⊢
      calc B⁻¹.val * y.val * B.val * diagonal w = B⁻¹.val * (y.val * x'.val) * B.val := by
            rw [hx]; simp only [mul_assoc, Units.inv_mul, mul_one]
        _ = B⁻¹.val * (x'.val * y.val) * B.val := by rw [e]
        _ = _ := by
            rw [hx]; simp only [← mul_assoc, Units.inv_mul, one_mul])
  have comm : ∀ y₁ y₂, Cm y₁ → Cm y₂ → y₁ * y₂ = y₂ * y₁ := fun y₁ y₂ h₁ h₂ => by
    have e : B⁻¹ * y₁ * B * (B⁻¹ * y₂ * B) = B⁻¹ * y₂ * B * (B⁻¹ * y₁ * B) :=
      Units.ext (by rw [Units.val_mul (B⁻¹ * y₁ * B), Units.val_mul (B⁻¹ * y₂ * B), dg _ h₁, dg _ h₂, diagonal_mul_diagonal,
        diagonal_mul_diagonal]; congr 1; funext i; ring)
    have e2 : ∀ a b : GL (Fin m) (kl l), B⁻¹ * a * B * (B⁻¹ * b * B) = B⁻¹ * (a * b) * B := fun a b => by
      group
    rw [e2, e2] at e
    simpa using e
  obtain ⟨z, hz, hzx⟩ := hxF
  have Fp : ∀ y, Cm y → Cm (F' y) := fun y hy => by
    have e := congrArg F' hy
    rw [map_mul, map_mul, hzx] at e
    have c := Subgroup.mem_center_iff.1 hz (F' y)
    apply mul_right_cancel (b := z)
    calc F' y * x' * z = F' y * (x' * z) := by group
      _ = x' * z * F' y := e
      _ = _ := by rw [mul_assoc, ← c, ← mul_assoc]
  have Fi : ∀ i y, Cm y → Cm (F'^[i] y) := fun i => by
    induction i with
    | zero => exact fun y h => h
    | succ i ih => exact fun y h => by rw [Function.iterate_succ_apply']; exact Fp _ (ih y h)
  obtain ⟨⟨N, N0, hN⟩, -⟩ := LarsenPink.TameInertiaTriangularForm.periodic GaloisComparison.fin_order_kl
    (fun p : (Fin m × Fin m) ⊕ (Fin m × Fin m) => Sum.elim (fun ij => B.val ij.1 ij.2)
      (fun ij => B⁻¹.val ij.1 ij.2) p)
  set R := 2 * N
  have fix_of : ∀ g : GL (Fin m) (kl l), (∀ a b, g.val a b ^ l ^ (2 * f * N) = g.val a b) → F'^[R] g = g :=
    fun g h => Units.ext (by rw [kind_iter hF N g]; ext a b; exact h a b)
  have ex : 2 * f * N = N * (2 * f) := by ring
  have FB : F'^[R] B = B := fix_of B fun a b => by rw [ex]; exact hN (Sum.inl (a, b)) (2 * f)
  have FBi : F'^[R] B⁻¹ = B⁻¹ := fix_of _ fun a b => by rw [ex]; exact hN (Sum.inr (a, b)) (2 * f)
  have itm : ∀ (i : ℕ) (g h : GL (Fin m) (kl l)), F'^[i] (g * h) = F'^[i] g * F'^[i] h := fun i => by
    induction i with
    | zero => exact fun g h => rfl
    | succ i ih => exact fun g h => by simp only [Function.iterate_succ_apply', ih, map_mul]
  set S : ℤ := ∑ j ∈ Finset.range R, e1 ^ j
  have hS : S * (e1 - 1) = e1 ^ R - 1 := geom_sum_mul e1 R
  have eR : e1 ^ R = ((l ^ (2 * f * N) : ℕ) : ℤ) := by
    rcases he1 with h | h
    · rw [h]; push_cast; ring
    · rw [h, show R = 2 * N from rfl, pow_mul, neg_sq]; push_cast; ring
  have S0 : S ≠ 0 := fun h => by
    rw [h, zero_mul, eR] at hS
    have : l ^ (2 * f * N) = 1 := by omega
    have h0 : 2 * f * N = 0 := (Nat.pow_eq_one.1 this).resolve_left (Fact.out : l.Prime).ne_one
    have : f = 0 := by rcases Nat.mul_eq_zero.1 h0 with h | h <;> omega
    subst this; simp at hq
  obtain ⟨a, ha⟩ := exists_zpow_eq₂ S0 D
  have haR : a ^ (l ^ (2 * f * N)) = a := by
    rw [← zpow_natCast, ← eR, show e1 ^ R = S * (e1 - 1) + 1 by rw [hS]; ring, _root_.zpow_add, _root_.zpow_mul, ha,
      _root_.zpow_sub, hDe, zpow_one, mul_inv_cancel, one_mul, zpow_one]
  let i0 : Fin m := ⟨0, hm⟩
  let y := B * TensorProductLifting.dAt i0 a * B⁻¹
  have Dfix : F'^[R] (TensorProductLifting.dAt i0 a) = TensorProductLifting.dAt i0 a := fix_of _ fun p q => by
    simp only [TensorProductLifting.dAt]
    by_cases pq : p = q
    · subst pq; by_cases pi : p = i0
      · simp only [diagonal_apply_eq, pi, if_true]
        exact congrArg Units.val haR
      · simp [pi]
    · simp [diagonal_apply_ne _ pq, (Fact.out : l.Prime).ne_zero]
  have Cy : Cm y := Units.ext (by
    simp only [y, Units.val_mul, hx, TensorProductLifting.dAt]
    simp only [mul_assoc, Units.inv_mul_cancel_left]
    rw [← mul_assoc (diagonal _) (diagonal w), ← mul_assoc (diagonal w) (diagonal _),
      diagonal_mul_diagonal, diagonal_mul_diagonal]
    congr 3; funext i; ring)
  have Fy : F'^[R] y = y := by
    simp only [y, itm, FB, FBi, Dfix]
  have dy : Matrix.GeneralLinearGroup.det y = a := by
    simp only [y, map_mul, map_inv]
    rw [mul_comm, ← mul_assoc, inv_mul_cancel, one_mul]
    exact Units.ext (TensorProductLifting.det_dAt i0 a)
  let P : ℕ → GL (Fin m) (kl l) := fun i => Nat.rec 1 (fun _ p => y * F' p) i
  have P0 : P 0 = 1 := rfl
  have PS : ∀ i, P (i + 1) = y * F' (P i) := fun i => rfl
  have PC : ∀ i, Cm (P i) := fun i => by
    induction i with
    | zero => show 1 * x' = x' * 1; simp
    | succ i ih =>
      rw [PS]
      have h1 := Fp _ ih
      show y * F' (P i) * x' = x' * (y * F' (P i))
      rw [mul_assoc, h1, ← mul_assoc, Cy, mul_assoc]
  have PS' : ∀ i, P (i + 1) = P i * F'^[i] y := fun i => by
    induction i with
    | zero => rw [PS, P0]; simp
    | succ i ih =>
      calc P (i + 1 + 1) = y * F' (P (i + 1)) := PS (i + 1)
        _ = y * F' (P i * F'^[i] y) := by rw [ih]
        _ = y * F' (P i) * F'^[i + 1] y := by rw [map_mul, Function.iterate_succ_apply']; exact (mul_assoc _ _ _).symm
        _ = P (i + 1) * F'^[i + 1] y := by rw [PS i]
  have Pd : ∀ i, Matrix.GeneralLinearGroup.det (P i) = a ^ (∑ j ∈ Finset.range i, e1 ^ j) := fun i => by
    induction i with
    | zero => simp [P0]
    | succ i ih =>
      rw [PS, map_mul, hdet, ih, dy, ← _root_.zpow_mul, Finset.sum_range_succ', pow_zero, ← _root_.zpow_one_add,
        Finset.sum_mul]
      congr 1
      rw [add_comm]; congr 1
      exact Finset.sum_congr rfl fun j _ => by ring
  refine ⟨P R, ?_, by rw [Pd]; exact ha, PC R⟩
  have e := (PS R).symm.trans (PS' R)
  rw [Fy, comm _ _ (PC R) Cy] at e
  exact mul_left_cancel e

end TameTaylorWilesSystems.Ad
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement Matrix ResidualImage

namespace TameTaylorWilesSystems.Ad
variable {m l : ℕ} [Fact l.Prime]

theorem zeta_pow {t q : ℕ} {ζ : (kl l)} (hζ : IsPrimitiveRoot ζ t) (ht : 0 < t)
    (hord : orderOf (q : ZMod t) = m) (hm : 0 < m) (a b : ℕ) :
    ζ ^ q ^ a = ζ ^ q ^ b ↔ a ≡ b [MOD m] := by
  have f1 : IsOfFinOrder ζ := (isOfFinOrder_iff_pow_eq_one).2 ⟨t, ht, hζ.pow_eq_one⟩
  have f2 : IsOfFinOrder (q : ZMod t) := orderOf_pos_iff.1 (hord ▸ hm)
  rw [f1.pow_eq_pow_iff_modEq, ← hζ.eq_orderOf, ← hord, ← f2.pow_eq_pow_iff_modEq,
    ← ZMod.natCast_eq_natCast_iff]
  push_cast; rfl

theorem zeta_inj {t q : ℕ} {ζ : (kl l)} (hζ : IsPrimitiveRoot ζ t) (ht : 0 < t)
    (hord : orderOf (q : ZMod t) = m) (hm : 0 < m) :
    Function.Injective fun j : Fin m => ζ ^ q ^ j.val := fun i j h => by
  have := (zeta_pow hζ ht hord hm i.val j.val).1 h
  exact Fin.ext (Nat.ModEq.eq_of_lt_of_lt this i.2 j.2)

theorem mem_sup_center {A : Type} [Group A] {F : Subgroup A} {g : A}
    (h : g ∈ F ⊔ Subgroup.center A) : ∃ f ∈ F, ∃ z ∈ Subgroup.center A, g = f * z := by
  rw [← SetLike.mem_coe, Subgroup.mul_normal] at h
  obtain ⟨f, hf, z, hz, rfl⟩ := h
  exact ⟨f, hf, z, hz, rfl⟩

theorem exists_conj_apply_eq_pow {Δ : Type} [Group Δ] (r : Δ →* GL (Fin m) (kl l)) (hm : 0 < m) {f : ℕ}
    {F' : GL (Fin m) (kl l) →* GL (Fin m) (kl l)} {N₀ : Subgroup (GL (Fin m) (kl l))} {X : GL (Fin m) (kl l)}
    (hq : 23 ≤ l ^ f) (hF : LarsenPink.Kind (l ^ f) F')
    (hN : N₀ = LarsenPink.fix F' ⊓ Matrix.GeneralLinearGroup.det.ker)
    (hH : ∀ g, X * r g * X⁻¹ ∈ LarsenPink.fix F' ⊔ Subgroup.center _) {t q : ℕ} (ht : 0 < t)
    (hord : orderOf (q : ZMod t) = m) {x φ : Δ} (hx : Cyc t q (r x)) (hφ : r (φ * x * φ⁻¹) = r x ^ q)
    (L : Subgroup Δ) (hL : ∀ ν ∈ N₀, ∃ n ∈ L, X * r n * X⁻¹ = ν) (g₀ : Δ) :
    ∃ n ∈ L, r (g₀ * n * x * (g₀ * n)⁻¹) = r x ^ q := by
  obtain ⟨Y, ζ, hζ, hY⟩ := hx
  set x' := X * r x * X⁻¹
  have hx' : x'.val = (X * Y⁻¹).val * diagonal (fun j : Fin m => ζ ^ q ^ j.val) * (X * Y⁻¹)⁻¹.val := by
    rw [← hY]
    simp only [x', ← Units.val_mul]
    congr 1; group
  have hxF : ∃ z ∈ Subgroup.center (GL (Fin m) (kl l)), F' x' = x' * z := by
    obtain ⟨g, hg, z, hz, e⟩ := mem_sup_center (hH x)
    refine ⟨z⁻¹ * F' z, Subgroup.mul_mem _ (inv_mem hz) (kind_center hF hz), ?_⟩
    rw [show x' = g * z from e, map_mul, show F' g = g from hg]
    group
  obtain ⟨f₁, hf₁, z₁, hz₁, e₁⟩ := mem_sup_center (hH (φ⁻¹ * g₀))
  obtain ⟨τ, hτ, dτ, cτ⟩ := torus_norm hm hq hF (X * Y⁻¹) _ (zeta_inj hζ ht hord hm) x' hx' hxF f₁ hf₁
  have hν : f₁⁻¹ * τ ∈ N₀ := by
    rw [hN]
    refine ⟨show F' (f₁⁻¹ * τ) = f₁⁻¹ * τ by rw [map_mul, map_inv, show F' f₁ = f₁ from hf₁, hτ], ?_⟩
    show Matrix.GeneralLinearGroup.det (f₁⁻¹ * τ) = 1
    rw [map_mul, map_inv, dτ, inv_mul_cancel]
  obtain ⟨n, hnL, hn⟩ := hL _ hν
  refine ⟨n, hnL, ?_⟩
  obtain ⟨c, hcd⟩ : ∃ c, c = φ⁻¹ * g₀ * n := ⟨_, rfl⟩
  have hc : X * r c * X⁻¹ = z₁ * τ := by
    have : X * r c * X⁻¹ = (X * r (φ⁻¹ * g₀) * X⁻¹) * (X * r n * X⁻¹) := by
      rw [hcd, map_mul]; group
    rw [this, e₁, hn]
    have cz := Subgroup.mem_center_iff.1 hz₁ f₁
    calc f₁ * z₁ * (f₁⁻¹ * τ) = (f₁ * z₁) * f₁⁻¹ * τ := by group
      _ = z₁ * τ := by rw [cz]; group
  have h1 : (X * r c * X⁻¹) * x' = x' * (X * r c * X⁻¹) := by
    rw [hc]
    calc z₁ * τ * x' = z₁ * (τ * x') := mul_assoc _ _ _
      _ = z₁ * (x' * τ) := by rw [cτ]
      _ = (z₁ * x') * τ := (mul_assoc _ _ _).symm
      _ = (x' * z₁) * τ := by rw [Subgroup.mem_center_iff.1 hz₁ x']
      _ = x' * (z₁ * τ) := mul_assoc _ _ _
  have cm : r c * r x = r x * r c := by
    have : X * (r c * r x) * X⁻¹ = X * (r x * r c) * X⁻¹ := by
      calc X * (r c * r x) * X⁻¹ = (X * r c * X⁻¹) * x' := by simp only [x']; group
        _ = x' * (X * r c * X⁻¹) := h1
        _ = _ := by simp only [x']; group
    simpa using this
  have e2 : g₀ * n * x * (g₀ * n)⁻¹ = φ * (c * x * c⁻¹) * φ⁻¹ := by rw [hcd]; group
  rw [e2, ← hφ]
  simp only [map_mul, map_inv]
  rw [cm]
  group

end TameTaylorWilesSystems.Ad
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement Matrix ResidualImage Polynomial

namespace TameTaylorWilesSystems.Ad
variable {m l : ℕ} [Fact l.Prime]

theorem charpoly_shift {t q : ℕ} {ζ : (kl l)} (hζ : IsPrimitiveRoot ζ t) (ht : 0 < t)
    (hord : orderOf (q : ZMod t) = m) (hm : 0 < m) (G D : GL (Fin m) (kl l))
    (hD : D.val = diagonal fun j : Fin m => ζ ^ q ^ j.val) (hG : G * D * G⁻¹ = D ^ q) :
    ∃ a : (kl l), G.val.charpoly = X ^ m - C a := by
  classical
  set M := G.val
  have hGD : M * D.val = (D ^ q).val * M := by
    have := congrArg Units.val (congrArg (· * G) hG)
    simpa [mul_assoc] using this
  have one : ∀ i j : Fin m, M i j ≠ 0 → j.val ≡ i.val + 1 [MOD m] := fun i j h => by
    have e := congrFun (congrFun hGD i) j
    rw [Units.val_pow_eq_pow_val, hD, diagonal_pow, mul_diagonal, diagonal_mul] at e
    have : ζ ^ q ^ j.val = ζ ^ q ^ (i.val + 1) := by
      refine mul_left_cancel₀ h ?_
      rw [e, Pi.pow_apply, ← pow_mul, ← pow_succ, mul_comm]
    exact (zeta_pow hζ ht hord hm _ _).1 this
  have sh : ∀ n (i j : Fin m), (M ^ n) i j ≠ 0 → j.val ≡ i.val + n [MOD m] := fun n => by
    induction n with
    | zero => intro i j h; rw [pow_zero] at h; by_cases e : i = j
              · subst e; rfl
              · exact absurd (one_apply_ne e) h
    | succ n ih =>
      intro i j h
      rw [pow_succ, Matrix.mul_apply] at h
      obtain ⟨p, -, hp⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
      have a1 := ih i p (left_ne_zero_of_mul hp)
      have a2 := one p j (right_ne_zero_of_mul hp)
      rw [← add_assoc]
      exact a2.trans (Nat.ModEq.add_right 1 a1)
  let o : Fin m := ⟨0, hm⟩
  have row : ∀ n, ∃ j, (M ^ n) o j ≠ 0 := fun n => by
    by_contra h
    push Not at h
    have : (M ^ n).det = 0 := det_eq_zero_of_row_eq_zero o h
    rw [det_pow] at this
    exact (G.det_ne_zero) (pow_eq_zero_iff'.1 this).1
  have diag : ∀ n (hn : n < m), (M ^ n) o ⟨n, hn⟩ ≠ 0 := fun n hn => by
    obtain ⟨j, hj⟩ := row n
    have := sh n o j hj
    simp only [o, zero_add] at this
    have : j = ⟨n, hn⟩ := Fin.ext (Nat.ModEq.eq_of_lt_of_lt this j.2 hn)
    rwa [this] at hj
  have zer : ∀ n (k' : Fin m), n ≤ m → 0 < k'.val → k'.val ≠ n → (M ^ n) o k' = 0 := fun n k' hn h0 hne => by
    by_contra z
    have := sh n o k' z
    simp only [o, zero_add] at this
    rcases hn.lt_or_eq with hn | e
    · exact hne (Nat.ModEq.eq_of_lt_of_lt this k'.2 hn)
    · rw [e] at this
      have : k'.val % m = 0 := by rw [this]; exact Nat.mod_self m
      rw [Nat.mod_eq_of_lt k'.2] at this
      omega
  have mon := Matrix.charpoly_monic M
  have deg : M.charpoly.natDegree = m := by rw [Matrix.charpoly_natDegree_eq_dim]; simp
  have ch := Matrix.aeval_self_charpoly M
  rw [aeval_eq_sum_range, deg] at ch
  have cz : ∀ n, 0 < n → n < m → M.charpoly.coeff n = 0 := fun n h0 hn => by
    have e := congrFun (congrFun ch o) ⟨n, hn⟩
    rw [Matrix.sum_apply, Finset.sum_eq_single n (fun b hb hbn => by
      rw [Matrix.smul_apply, zer b ⟨n, hn⟩ (by simp at hb; omega) h0 (Ne.symm hbn), smul_zero])
      (by simp; omega)] at e
    rw [Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply] at e
    exact (mul_eq_zero.1 e).resolve_right (diag n hn)
  refine ⟨-M.charpoly.coeff 0, Polynomial.ext fun n => ?_⟩
  rw [coeff_sub, coeff_X_pow, coeff_C]
  have hc1 : M.charpoly.coeff m = 1 := by have := mon.coeff_natDegree; rwa [deg] at this
  rcases Nat.lt_trichotomy n m with h | e | h
  · rcases Nat.eq_zero_or_pos n with e0 | h0
    · subst e0; simp [hm.ne]
    · rw [cz n h0 h, if_neg h.ne, if_neg h0.ne']; simp
  · rw [if_pos e, if_neg (by omega), e, hc1]; simp
  · rw [if_neg h.ne', if_neg (by omega), coeff_eq_zero_of_natDegree_lt (by rw [deg]; exact h)]; simp

end TameTaylorWilesSystems.Ad
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement Matrix ResidualImage

namespace TameTaylorWilesSystems.Ad
variable {m l : ℕ} [Fact l.Prime]

theorem derived_anti {A : Type} [Group A] {i j : ℕ} (h : i ≤ j) :
    derivedSeries A j ≤ derivedSeries A i := by
  induction j, h using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih => rw [derivedSeries_succ]; exact (Subgroup.commutator_le_self _).trans ih

theorem derived_stable {A : Type} [Group A] [Finite A] :
    ∃ N, ∀ i, N ≤ i → derivedSeries A i = derivedSeries A N := by
  have ne : (Set.range fun i => Nat.card (derivedSeries A i)).Nonempty := ⟨_, 0, rfl⟩
  obtain ⟨N, hN⟩ := Nat.sInf_mem ne
  refine ⟨N, fun i hi => Subgroup.eq_of_le_of_card_ge (derived_anti hi) ?_⟩
  have hN' : Nat.card (derivedSeries A N) = sInf _ := hN
  rw [hN']; exact Nat.sInf_le ⟨i, rfl⟩

def DerivedSeriesImage {Δ : Type} [Group Δ] (M : Subgroup Δ) (i : ℕ) : Subgroup Δ := (derivedSeries M i).map M.subtype

theorem Dm_succ_eq_commutator {Δ : Type} [Group Δ] (M : Subgroup Δ) (i : ℕ) : DerivedSeriesImage M (i + 1) = ⁅DerivedSeriesImage M i, DerivedSeriesImage M i⁆ := by
  rw [DerivedSeriesImage, derivedSeries_succ, Subgroup.map_commutator]; rfl

theorem derivedSeriesImage_zero {Δ : Type} [Group Δ] (M : Subgroup Δ) : DerivedSeriesImage M 0 = M := by
  rw [DerivedSeriesImage, derivedSeries_zero, ← MonoidHom.range_eq_map, Subgroup.range_subtype]

theorem normal_Dm_of_normal {Δ : Type} [Group Δ] (M : Subgroup Δ) (hM : M.Normal) (i : ℕ) : (DerivedSeriesImage M i).Normal := by
  induction i with
  | zero => rw [derivedSeriesImage_zero]; exact hM
  | succ i ih => rw [Dm_succ_eq_commutator]; exact Subgroup.commutator_normal _ _

theorem perfect_le_map_Dm {Δ B : Type} [Group Δ] [Group B] (M : Subgroup Δ) (f : Δ →* B) (N' : Subgroup B)
    (per : ⁅N', N'⁆ = N') (h : N' ≤ M.map f) (i : ℕ) : N' ≤ (DerivedSeriesImage M i).map f := by
  induction i with
  | zero => rwa [derivedSeriesImage_zero]
  | succ i ih => rw [Dm_succ_eq_commutator, Subgroup.map_commutator, ← per]; exact Subgroup.commutator_mono ih ih

theorem core_J {Δ : Type} [Group Δ] [Finite Δ] (M : Subgroup Δ) (hM : M.Normal) :
    ∃ J : Subgroup Δ, J.Normal ∧ (∀ n : M, (n : Δ) ∈ J → ∀ i, n ∈ derivedSeries M i) ∧
      (∀ n ∈ J, n ∈ M) ∧
      ∀ (B : Type) [Group B] (f : Δ →* B) (N' : Subgroup B), ⁅N', N'⁆ = N' → N' ≤ M.map f →
        N' ≤ J.map f := by
  obtain ⟨N, hN⟩ := derived_stable (A := M)
  refine ⟨DerivedSeriesImage M N, normal_Dm_of_normal M hM N, fun n hn i => ?_, fun n hn => ?_,
    fun B _ f N' per h => perfect_le_map_Dm M f N' per h N⟩
  · obtain ⟨n', hn', e⟩ := hn
    obtain rfl : n' = n := Subtype.ext e
    rcases le_total i N with h | h
    · exact derived_anti h hn'
    · rwa [hN i h]
  · obtain ⟨n', -, rfl⟩ := hn; exact n'.2

theorem exists_normal_subgroup_conj {Δ : Type} [Group Δ] (r : Δ →* GL (Fin m) (kl l)) (hm : 3 ≤ m) (hB : IsBigSimpleModCentre (Set.range r)) :
    ∃ (f : ℕ) (F' : GL (Fin m) (kl l) →* GL (Fin m) (kl l)) (N₀ : Subgroup (GL (Fin m) (kl l))) (X : GL (Fin m) (kl l))
      (N' : Subgroup (GL (Fin m) (kl l))), 23 ≤ l ^ f ∧ LarsenPink.Kind (l ^ f) F' ∧
      N₀ = LarsenPink.fix F' ⊓ Matrix.GeneralLinearGroup.det.ker ∧
      (∀ g, X * r g * X⁻¹ ∈ LarsenPink.fix F' ⊔ Subgroup.center _) ∧ ⁅N', N'⁆ = N' ∧
      (∀ K : Subgroup Δ, K.Normal → ¬ K.map r ≤ Subgroup.center _ → N' ≤ K.map r) ∧
      ∀ L : Subgroup Δ, N' ≤ L.map r → ∀ ν ∈ N₀, ∃ n ∈ L, X * r n * X⁻¹ = ν := by
  have hB' := hB
  obtain ⟨f, F', N₀, H, H₁, X, hq, hF, hN, hH, hH1, fin, a1, a2, ind, per, sim⟩ := hB'
  have eH : H = r.range := SetLike.coe_injective (hH.trans r.coe_range.symm)
  subst eH hH1
  set N' := N₀.map (MulAut.conj X⁻¹).toMonoidHom
  have back : N' ≤ r.range := by
    rintro _ ⟨ν, hν, rfl⟩
    obtain ⟨g, hg, rfl⟩ := a1 hν
    simpa [mul_assoc] using hg
  have pN : ⁅N', N'⁆ = N' := by rw [← Subgroup.map_commutator, per]
  refine ⟨f, F', N₀, X, N', hq, hF, hN, fun g => a2 ⟨r g, ⟨g, rfl⟩, rfl⟩, pN, fun K hK hns => ?_,
    fun L hL ν hν => ?_⟩
  · have hB'' : IsBigSimpleModCentre (r.range : Set (GL (Fin m) (kl l))) := by rw [r.coe_range]; exact hB
    have := ((adNormal m l r.range hm).2 (K.map r) (K.map r) hB'' le_rfl
      (by rintro _ ⟨g, -, rfl⟩; exact ⟨g, rfl⟩) (by
        rintro _ ⟨g, rfl⟩ _ ⟨h, hh, rfl⟩
        exact ⟨g * h * g⁻¹, hK.conj_mem h hh g, by simp⟩) hns).1
    rw [← pN]
    exact (Subgroup.commutator_mono back back).trans this
  · obtain ⟨n, hn, e⟩ := hL ⟨ν, hν, rfl⟩
    exact ⟨n, hn, by rw [e]; simp [mul_assoc]⟩

theorem scal_one {t q : ℕ} (ht : t.Prime) (hord : orderOf (q : ZMod t) = m) (hm : 0 < m)
    {y g z : GL (Fin m) (kl l)} (hz : z ∈ Subgroup.center _) (hy : y ^ t = 1)
    (hdet : Matrix.GeneralLinearGroup.det (y ^ q) = Matrix.GeneralLinearGroup.det y)
    (h : g * y * g⁻¹ = z * y ^ q) : z = 1 := by
  have : Fact t.Prime := ⟨ht⟩
  obtain ⟨c, hc⟩ := GeneralLinearGroup.mem_center_iff_val_mem_range_scalar.1 hz
  have zt : z ^ t = 1 := by
    have e := congrArg (· ^ t) h
    simp only [conj_pow, hy, mul_one, mul_inv_cancel] at e
    have cz : Commute z (y ^ q) := (Subgroup.mem_center_iff.1 hz (y ^ q)).symm
    rw [cz.mul_pow, ← pow_mul, mul_comm, pow_mul, hy,
      one_pow, mul_one] at e
    exact e.symm
  have zd : Matrix.GeneralLinearGroup.det z = 1 := by
    have e := congrArg Matrix.GeneralLinearGroup.det h
    rw [map_mul, map_mul, map_mul, map_inv, hdet, mul_comm, ← mul_assoc, inv_mul_cancel, one_mul] at e
    exact (mul_eq_right.1 e.symm)
  have o : (z ^ t).val ⟨0, hm⟩ ⟨0, hm⟩ = (1 : GL (Fin m) (kl l)).val ⟨0, hm⟩ ⟨0, hm⟩ := by rw [zt]
  rw [Units.val_pow_eq_pow_val, ← hc, scalar_apply, diagonal_pow, Units.val_one] at o
  simp only [diagonal_apply_eq, Pi.pow_apply, one_apply_eq] at o
  have dm : c ^ m = 1 := by
    have := congrArg Units.val zd
    rw [GeneralLinearGroup.val_det_apply, ← hc, scalar_apply, det_diagonal] at this
    simpa using this
  have q0 : (q : ZMod t) ≠ 0 := fun e => by
    rw [e, orderOf_eq_zero_iff'.2 (fun n hn => by simp [zero_pow hn.ne'])] at hord; omega
  have cop : Nat.Coprime m t := by
    have d := ZMod.orderOf_dvd_card_sub_one q0
    rw [hord] at d
    have : Nat.Coprime (t - 1) t := by
      have := ht.one_lt
      rw [Nat.coprime_comm, Nat.coprime_self_sub_right (by omega)]; simp
    exact this.coprime_dvd_left d
  have c1 : c = 1 := by simpa [cop] using (pow_gcd_eq_one (a := c)).2 ⟨dm, o⟩
  exact Units.ext (by rw [← hc, c1, scalar_apply]; simp)

end TameTaylorWilesSystems.Ad
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement Matrix ResidualImage Polynomial

namespace TameTaylorWilesSystems
open Ad
variable {m l : ℕ} [Fact l.Prime]

theorem Ad.charpoly_of {Δ : Type} [Group Δ] (r : Δ →* GL (Fin m) (kl l)) {t q : ℕ} (ht : t.Prime)
    (hord : orderOf (q : ZMod t) = m) (hm : 0 < m) {x g : Δ} (hx : Cyc t q (r x))
    (h : r (g * x * g⁻¹) = r x ^ q) : ∃ a : (kl l), (r g).val.charpoly = X ^ m - C a := by
  obtain ⟨Y, ζ, hζ, hY⟩ := hx
  obtain ⟨a, ha⟩ := charpoly_shift hζ ht.pos hord hm (Y * r g * Y⁻¹) (Y * r x * Y⁻¹) hY (by
    rw [show Y * r g * Y⁻¹ * (Y * r x * Y⁻¹) * (Y * r g * Y⁻¹)⁻¹ = Y * (r g * r x * (r g)⁻¹) * Y⁻¹ by
      group, conj_pow, ← map_inv, ← map_mul, ← map_mul, h])
  refine ⟨a, ?_⟩
  rw [← ha, Units.val_mul, Units.val_mul, Matrix.coe_units_inv, Matrix.charpoly_units_conj]

theorem Ad.cyc_pow {t q : ℕ} {y : GL (Fin m) (kl l)} (hx : Cyc t q y) : y ^ t = 1 := by
  obtain ⟨Y, ζ, hζ, hY⟩ := hx
  have : (Y * y * Y⁻¹) ^ t = 1 := Units.ext (by
    rw [Units.val_pow_eq_pow_val, hY, diagonal_pow, Units.val_one, ← diagonal_one]
    congr 1; funext j; simp only [Pi.pow_apply]; rw [← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow])
  rw [conj_pow] at this
  simpa using this

theorem adElt : T.AdequacyElement := by
  intro m l t q _ Δ _ _ r M x φ g₀ hm ho ht hord hB hx hφ hMn hns
  classical
  have m0 : 0 < m := by omega
  obtain ⟨f, F', N₀, X, N', hq, hF, hN, hH, pN, hK, hL⟩ := exists_normal_subgroup_conj r hm hB
  obtain ⟨J, hJn, hJd, hJM, hJi⟩ := core_J M hMn
  have h1 : N' ≤ M.map r := hK M hMn fun h => by
    obtain ⟨h0, hh0, hc⟩ := hns; exact hc (h ⟨h0, hh0, rfl⟩)
  obtain ⟨n, hnJ, hn⟩ := exists_conj_apply_eq_pow r m0 hq hF hN hH ht.pos hord hx hφ J (hL J (hJi _ r N' pN h1)) g₀
  exact ⟨⟨n, hJM n hnJ⟩, fun i => hJd ⟨n, hJM n hnJ⟩ hnJ i, hn, charpoly_of r ht hord m0 hx hn⟩

theorem adequacyElementPair_holds : T.AdequacyElementPair := by
  intro m l t q _ Δ _ _ r M x φ g₀ hm ho ht hord hMn hr
  classical
  have m0 : 0 < m := by omega
  choose hB hx hφ hns using hr
  obtain ⟨f, F', N₀, X, N', hq, hF, hN, hH, pN, hK, hL⟩ := exists_normal_subgroup_conj (r 0) hm (hB 0)
  obtain ⟨f₁, F₁, N₁, X₁, N₁', hq₁, hF₁, hN₁, hH₁, pN₁, hK₁, hL₁⟩ := exists_normal_subgroup_conj (r 1) hm (hB 1)
  obtain ⟨J, hJn, hJd, hJM, hJi⟩ := core_J M hMn
  have ns : ∀ i, ¬ M.map (r i) ≤ Subgroup.center _ := fun i h => by
    obtain ⟨h0, hh0, hc⟩ := hns i; exact hc (h ⟨h0, hh0, rfl⟩)
  have j1 : N₁' ≤ J.map (r 1) := hJi _ (r 1) N₁' pN₁ (hK₁ M hMn (ns 1))
  obtain ⟨n₁, hn₁J, hn₁⟩ := exists_conj_apply_eq_pow (r 0) m0 hq hF hN hH ht.pos hord (hx 0) (hφ 0) J
    (hL J (hJi _ (r 0) N' pN (hK M hMn (ns 0)))) g₀
  suffices ∃ n ∈ J, r 0 (g₀ * n * x * (g₀ * n)⁻¹) = r 0 x ^ q ∧
      r 1 (g₀ * n * x * (g₀ * n)⁻¹) = r 1 x ^ q by
    obtain ⟨n, hnJ, e0, e1⟩ := this
    refine ⟨⟨n, hJM n hnJ⟩, fun i => hJd ⟨n, hJM n hnJ⟩ hnJ i, fun i => ?_⟩
    fin_cases i
    · exact charpoly_of (r 0) ht hord m0 (hx 0) e0
    · exact charpoly_of (r 1) ht hord m0 (hx 1) e1
  by_cases hc : (r 0).ker.map (r 1) ≤ Subgroup.center _
  · refine ⟨n₁, hn₁J, hn₁, ?_⟩
    set g := g₀ * n₁
    have hw : g * x * g⁻¹ * (x ^ q)⁻¹ ∈ (r 0).ker := by
      rw [MonoidHom.mem_ker, map_mul, hn₁, map_inv, map_pow, mul_inv_cancel]
    have z := hc ⟨_, hw, rfl⟩
    have e : r 1 g * r 1 x * (r 1 g)⁻¹ = r 1 (g * x * g⁻¹ * (x ^ q)⁻¹) * r 1 x ^ q := by
      simp only [map_mul, map_inv, map_pow]; group
    have z1 := scal_one ht hord m0 z (cyc_pow (hx 1)) (by
      rw [← hφ 1, map_mul, map_mul, map_mul, map_mul, map_inv, map_inv, mul_right_comm, mul_inv_cancel,
        one_mul]) e
    rw [z1, one_mul] at e
    simpa [map_mul, map_inv] using e
  · have : (r 0).ker.Normal := (r 0).normal_ker
    have j2 : N₁' ≤ ((r 0).ker ⊓ J).map (r 1) := by
      rw [← pN₁]
      calc ⁅N₁', N₁'⁆ ≤ ⁅(r 0).ker.map (r 1), J.map (r 1)⁆ :=
            Subgroup.commutator_mono (hK₁ _ this hc) j1
        _ = ⁅(r 0).ker, J⁆.map (r 1) := (Subgroup.map_commutator _ _ _).symm
        _ ≤ _ := Subgroup.map_mono (Subgroup.commutator_le_inf _ _)
    obtain ⟨n₂, hn₂, e1⟩ := exists_conj_apply_eq_pow (r 1) m0 hq₁ hF₁ hN₁ hH₁ ht.pos hord (hx 1) (hφ 1) _
      (hL₁ _ j2) (g₀ * n₁)
    refine ⟨n₁ * n₂, J.mul_mem hn₁J hn₂.2, ?_, by simpa [mul_assoc] using e1⟩
    have k2 : r 0 n₂ = 1 := hn₂.1
    have := hn₁
    simp only [map_mul, map_inv, k2, mul_one] at this ⊢
    exact this

end TameTaylorWilesSystems
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement Matrix ResidualImage

namespace TameTaylorWilesSystems.Ad
variable {m l : ℕ} [Fact l.Prime]

noncomputable def cX (X : GL (Fin m) (kl l)) : Mat m (kl l) →ₗ[(kl l)] Mat m (kl l) :=
  LinearMap.mulLeft (kl l) X.val ∘ₗ LinearMap.mulRight (kl l) X⁻¹.val

theorem cX_apply_eq_conj (X : GL (Fin m) (kl l)) (x : Mat m (kl l)) : cX X x = X.val * x * X⁻¹.val := by
  simp [cX, mul_assoc]

theorem cX_cX_inv_cancel (X : GL (Fin m) (kl l)) (x : Mat m (kl l)) : cX X (cX X⁻¹ x) = x := by
  simp only [cX_apply_eq_conj, inv_inv, ← mul_assoc, Units.mul_inv, one_mul]
  rw [mul_assoc, Units.mul_inv, mul_one]

theorem cX_inv_cX_cancel (X : GL (Fin m) (kl l)) (x : Mat m (kl l)) : cX X⁻¹ (cX X x) = x := by
  simpa using cX_cX_inv_cancel X⁻¹ x

theorem cX_map_mul (X : GL (Fin m) (kl l)) (A B : Mat m (kl l)) : cX X (A * B) = cX X A * cX X B := by
  simp only [cX_apply_eq_conj, mul_assoc, Units.inv_mul_cancel_left]

theorem cX_map_one (X : GL (Fin m) (kl l)) : cX X 1 = 1 := by simp [cX_apply_eq_conj]

theorem val_conj_eq_cX (X g : GL (Fin m) (kl l)) : (X * g * X⁻¹).val = cX X g.val := by
  rw [cX_apply_eq_conj]; simp

theorem val_conj_inv_eq_cX (X g : GL (Fin m) (kl l)) : (X * g * X⁻¹)⁻¹.val = cX X g⁻¹.val := by
  rw [cX_apply_eq_conj, show (X * g * X⁻¹)⁻¹ = X * g⁻¹ * X⁻¹ by group]; simp

theorem conjBy_conj₂ (X g : GL (Fin m) (kl l)) (x : Mat m (kl l)) :
    cX X (g.val * x * g⁻¹.val) = (X * g * X⁻¹).val * cX X x * (X * g * X⁻¹)⁻¹.val := by
  rw [val_conj_eq_cX, val_conj_inv_eq_cX, cX_map_mul, cX_map_mul]

theorem adequate_conj (S : Set (GL (Fin m) (kl l))) (X : GL (Fin m) (kl l)) (h : Adequate S) :
    Adequate ((fun g => X * g * X⁻¹) '' S) := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨fun c hc g hg => ?_, fun c hc => ?_, fun V hV inv min => ?_⟩
  · obtain ⟨g, hg, rfl⟩ := hg
    exact h1 (fun g => c (X * g * X⁻¹)) (fun a ha b hb => by
      rw [← hc _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩]; congr 1; group) g hg
  · obtain ⟨Y, hY⟩ := h2 (fun g => cX X⁻¹ (c (X * g * X⁻¹))) fun a ha b hb => by
      obtain ⟨z, hz⟩ := hc _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
      refine ⟨z, ?_⟩
      simp only at hz ⊢
      rw [show X * (a * b) * X⁻¹ = X * a * X⁻¹ * (X * b * X⁻¹) by group, hz, map_add, map_add,
        map_smul, val_conj_eq_cX, val_conj_inv_eq_cX, cX_map_mul, cX_map_mul, cX_map_one, cX_inv_cX_cancel, cX_inv_cX_cancel]
    refine ⟨cX X Y, ?_⟩
    rintro _ ⟨g, hg, rfl⟩
    obtain ⟨z, hz⟩ := hY g hg
    refine ⟨z, ?_⟩
    have := congrArg (cX X) hz
    rw [cX_cX_inv_cancel, map_add, map_sub, map_smul, conjBy_conj₂, cX_map_one] at this
    exact this
  · let V' := V.comap (cX X)
    have mV : ∀ x, x ∈ V' ↔ cX X x ∈ V := fun x => Iff.rfl
    have hV' : V' ≠ ⊥ := fun e => by
      obtain ⟨v, hv, v0⟩ := (Submodule.ne_bot_iff V).1 hV
      have : cX X⁻¹ v ∈ V' := by rw [mV, cX_cX_inv_cancel]; exact hv
      rw [e, Submodule.mem_bot] at this
      exact v0 (by rw [← cX_cX_inv_cancel X v, this, map_zero])
    have iV : ∀ g ∈ S, ∀ x ∈ V', g.val * x * g⁻¹.val ∈ V' := fun g hg x hx => by
      rw [mV, conjBy_conj₂]; exact inv _ ⟨g, hg, rfl⟩ _ hx
    obtain ⟨σ, hσ, ho, α, e, e1, e2, e3, e4, x, hx, ht⟩ := h3 V' hV' iV fun W hW iW => by
      let W' := W.comap (cX X⁻¹)
      have le : W' ≤ V := fun x hx => by have := hW hx; rwa [mV, cX_cX_inv_cancel] at this
      have iW' : ∀ g ∈ (fun g => X * g * X⁻¹) '' S, ∀ x ∈ W', g.val * x * g⁻¹.val ∈ W' := by
        rintro _ ⟨g, hg, rfl⟩ x hx
        show cX X⁻¹ _ ∈ W
        have := iW g hg _ hx
        rw [← cX_inv_cX_cancel X (g.val * cX X⁻¹ x * g⁻¹.val), conjBy_conj₂, cX_cX_inv_cancel] at this
        exact this
      rcases min W' le iW' with e | e
      · left
        rw [eq_bot_iff]
        intro x hx
        have : cX X x ∈ W' := by show cX X⁻¹ _ ∈ W; rwa [cX_inv_cX_cancel]
        rw [e, Submodule.mem_bot] at this
        rw [Submodule.mem_bot, ← cX_inv_cX_cancel X x, this, map_zero]
      · right
        refine le_antisymm hW fun x hx => ?_
        have h' : cX X x ∈ W' := by rw [e]; exact hx
        have h'' : cX X⁻¹ (cX X x) ∈ W := h'
        rwa [cX_inv_cX_cancel] at h''
    refine ⟨X * σ * X⁻¹, ⟨σ, hσ, rfl⟩, ?_, α, cX X e, ?_, ?_, ?_, fun v hv => ?_, cX X x, hx, ?_⟩
    · rwa [show X * σ * X⁻¹ = MulAut.conj X σ from rfl, MulEquiv.orderOf_eq]
    · rw [← cX_map_mul, e1]
    · rw [val_conj_eq_cX, ← cX_map_mul, e2, map_smul]
    · rw [val_conj_eq_cX, ← cX_map_mul, e3, map_smul]
    · have w : σ.val *ᵥ (X⁻¹.val *ᵥ v) = α • (X⁻¹.val *ᵥ v) := by
        rw [val_conj_eq_cX, cX_apply_eq_conj] at hv
        have := congrArg (X⁻¹.val *ᵥ ·) hv
        simp only [Matrix.mulVec_mulVec, Matrix.mulVec_smul] at this
        rw [Matrix.mulVec_mulVec, ← this]
        simp [mul_assoc]
      have := e4 _ w
      rw [cX_apply_eq_conj, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, this, Matrix.mulVec_mulVec]
      simp
    · rw [← cX_map_mul, cX_apply_eq_conj, Matrix.trace_mul_comm, ← mul_assoc, Units.inv_mul, one_mul]
      exact ht

end TameTaylorWilesSystems.Ad
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement Matrix ResidualImage

namespace TameTaylorWilesSystems
open Ad

theorem adBasic : T.AdBasic := by
  intro m l _ S
  refine ⟨fun hB => ⟨TameTaylorWilesSystems.Ad.BigS.big hB, fun hm ho => ?_⟩, fun H₀ r e h => ?_, fun X => ⟨fun h => ?_, fun h => ?_⟩⟩
  · obtain ⟨N, H, hH, fH, le, ind, per, ⟨ad1, ad2, -⟩, cp⟩ := TensorProductLifting.big_struct hm ho (TameTaylorWilesSystems.Ad.BigS.big hB)
    rw [← hH]
    refine as_of H (fun c hc => hom_res ind hc fun g hg =>
      ad1 c (fun a ha b hb => hc a (le ha) b (le hb)) g hg) (fun c hc => cob_res ind hc ?_) ?_
    · obtain ⟨X, hX⟩ := ad2 c fun g hg h hh => by simpa using hc g (le hg) h (le hh)
      exact ⟨X, fun g hg => by simpa using hX g hg⟩
    · refine eq_top_mono (Submodule.span_mono ?_) (cp 1 H.one_mem)
      rintro _ ⟨n, hn, n', hn', rfl, hg⟩
      have mem : n * 1 * n' ∈ H := H.mul_mem (H.mul_mem (le hn) H.one_mem) (le hn')
      exact ⟨_, mem, rfl, GaloisComparison.not_dvd_order _ (ord_ne mem) hg.semisimple⟩
  · subst e; exact irr_of_as h
  · obtain ⟨H, hH, fH, ad, sp⟩ := h
    refine ⟨H.map (MulAut.conj X).toMonoidHom, ?_,
      Finite.of_surjective _ (MonoidHom.subgroupMap_surjective _ _), adequate_conj S X ad, ?_⟩
    · rw [Subgroup.coe_map, hH]; rfl
    · rw [eq_top_iff]
      intro Z _
      have hZ : cX X⁻¹ Z ∈ Submodule.span (kl l)
          {x | ∃ g ∈ S, g.val = x ∧ ¬ l ∣ orderOf g} := by rw [sp]; trivial
      have := Submodule.mem_map_of_mem (f := cX X) hZ
      rw [Submodule.map_span, cX_cX_inv_cancel] at this
      refine (Submodule.span_mono ?_) this
      rintro _ ⟨y, ⟨g, hg, rfl, o⟩, rfl⟩
      exact ⟨X * g * X⁻¹, ⟨g, hg, rfl⟩, val_conj_eq_cX X g, by
        rwa [show X * g * X⁻¹ = MulAut.conj X g from rfl, MulEquiv.orderOf_eq]⟩
  · obtain ⟨f, F', N₀, H, H₁, X₀, hq, hF, hN, hH, hH1, fin, a1, a2, ind, per, sim⟩ := h
    refine ⟨f, F', N₀, H.map (MulAut.conj X).toMonoidHom, H₁, X₀ * X⁻¹, hq, hF, hN, ?_, ?_,
      Finite.of_surjective _ (MonoidHom.subgroupMap_surjective _ _), a1, a2, ind, per, sim⟩
    · rw [Subgroup.coe_map, hH]; rfl
    · rw [hH1, Subgroup.map_map]
      congr 1
      ext g
      simp only [MonoidHom.coe_comp, Function.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
      group

end TameTaylorWilesSystems

end
