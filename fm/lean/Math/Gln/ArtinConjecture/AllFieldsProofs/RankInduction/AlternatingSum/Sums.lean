import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.InductionDefs
set_option autoImplicit false
set_option maxSynthPendingDepth 3
namespace ArtinAllFieldsProofs.AlternatingSumFacts
open ArtinAllFields.EF.RankInduction₂
open Finset
variable {G R : Type} [CommRing R]

theorem map' [Mul G] {R' : Type} [CommRing R'] (f : R →+* R') (T : G → R) (m : ℕ) (g : Fin m → G) :
    f (frobSum T m g) = frobSum (f ∘ T) m g := by
  induction m with
  | zero => simp [frobSum]
  | succ m ih => simp [frobSum, ih, map_sub, map_mul, map_sum]

theorem comp' [Mul G] {H : Type} [Mul H] (f : H → G) (hf : ∀ a b, f (a * b) = f a * f b) (T : G → R) (m : ℕ) (g : Fin m → H) :
    frobSum (T ∘ f) m g = frobSum T m (f ∘ g) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [frobSum, ih, Function.comp_update, hf, Function.comp_apply]
    rfl

theorem twist' [Monoid G] (χ : G →* R) (T : G → R) (m : ℕ) (g : Fin m → G) :
    frobSum (fun x => χ x * T x) m g = (∏ i, χ (g i)) * frobSum T m g := by
  induction m with
  | zero => simp [frobSum]
  | succ m ih =>
    have h : ∀ i : Fin m, ∏ j, χ (Function.update (Fin.tail g) i (g 0 * g i.succ) j) = χ (g 0) * ∏ j : Fin m, χ (g j.succ) := by
      intro i
      have e : ∀ j, χ (Function.update (Fin.tail g) i (g 0 * g i.succ) j) = (if j = i then χ (g 0) else 1) * χ (g j.succ) := by
        intro j
        by_cases hj : j = i
        · subst hj; simp
        · simp [hj, Fin.tail]
      simp only [e, Finset.prod_mul_distrib, Finset.prod_ite_eq', Finset.mem_univ, if_true]
    simp only [frobSum, ih, h, Fin.prod_univ_succ, ← Finset.mul_sum]
    simp only [Fin.tail]
    ring

theorem one' [MulOneClass G] (T : G → R) (m : ℕ) :
    frobSum T m 1 = ∏ i ∈ Finset.range m, (T 1 - i) := by
  induction m with
  | zero => simp [frobSum]
  | succ m ih =>
    have ht : Fin.tail (1 : Fin (m + 1) → G) = 1 := rfl
    have hu : ∀ i : Fin m, Function.update (1 : Fin m → G) i 1 = 1 := fun i => Function.update_eq_self_iff.2 rfl
    simp only [frobSum, ht, Pi.one_apply, mul_one, hu, ih, Finset.prod_range_succ, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    ring

theorem mono' [Mul G] {T : G → R} {m n : ℕ} (h : frobSum T m = 0) (l : m ≤ n) : frobSum T n = 0 := by
  induction n, l using Nat.le_induction with
  | base => exact h
  | succ n _ ih => funext g; simp [frobSum, ih]

theorem frobSum_orderEmb [Mul G] (T : G → R) {m k : ℕ} (g : Fin m → G) (J : Finset (Fin m)) (e : Fin k → Fin m)
    (hk : J.card = k) (he : StrictMono e) (hJ : ∀ x, e x ∈ J) :
    frobSum T J.card (g ∘ J.orderEmbOfFin rfl) = frobSum T k (g ∘ e) := by
  subst hk
  rw [Finset.orderEmbOfFin_unique rfl hJ he]

def glue {m : ℕ} (x : Bool × Finset (Fin m)) : Finset (Fin (m + 1)) :=
  bif x.1 then insert 0 (x.2.map (Fin.succEmb m)) else x.2.map (Fin.succEmb m)

theorem succ_mem_glue {m : ℕ} (b : Bool) (J : Finset (Fin m)) (i : Fin m) : i.succ ∈ glue (b, J) ↔ i ∈ J := by
  cases b <;> simp [glue, Fin.succ_ne_zero]

theorem zero_mem_glue {m : ℕ} (b : Bool) (J : Finset (Fin m)) : (0 : Fin (m + 1)) ∈ glue (b, J) ↔ b = true := by
  cases b <;> simp [glue, Fin.succ_ne_zero]

theorem glue_bijective (m : ℕ) : Function.Bijective (glue (m := m)) := by
  refine (Fintype.bijective_iff_injective_and_card _).2 ⟨?_, ?_⟩
  · rintro ⟨b, J⟩ ⟨b', J'⟩ h
    have h0 : b = b' := Bool.eq_iff_iff.2 (by rw [← zero_mem_glue b J, h, zero_mem_glue])
    have h1 : J = J' := Finset.ext fun i => by rw [← succ_mem_glue b J, h, succ_mem_glue]
    rw [h0, h1]
  · simp [pow_succ']

theorem glue_compl {m : ℕ} (b : Bool) (J : Finset (Fin m)) : (glue (b, J))ᶜ = glue (!b, Jᶜ) := by
  ext i
  induction i using Fin.cases with
  | zero => simp [Finset.mem_compl, zero_mem_glue]
  | succ j => simp [Finset.mem_compl, succ_mem_glue]

theorem glue_false [Mul G] (T : G → R) {m : ℕ} (g : Fin (m + 1) → G) (J : Finset (Fin m)) :
    frobSum T _ (g ∘ (glue (false, J)).orderEmbOfFin rfl) = frobSum T J.card (Fin.tail g ∘ J.orderEmbOfFin rfl) :=
  frobSum_orderEmb T g _ (fun i => (J.orderEmbOfFin rfl i).succ) (by simp [glue])
    (fun _ _ h => Fin.succ_lt_succ_iff.2 ((J.orderEmbOfFin rfl).strictMono h))
    fun i => (succ_mem_glue _ _ _).2 (J.orderEmbOfFin_mem rfl i)

theorem glue_true [Mul G] (T : G → R) {m : ℕ} (g : Fin (m + 1) → G) (J : Finset (Fin m)) :
    frobSum T _ (g ∘ (glue (true, J)).orderEmbOfFin rfl) = T (g 0) * frobSum T J.card (Fin.tail g ∘ J.orderEmbOfFin rfl) -
      ∑ i ∈ J, frobSum T J.card (Function.update (Fin.tail g) i (g 0 * g i.succ) ∘ J.orderEmbOfFin rfl) := by
  have hc : (glue (true, J)).card = J.card + 1 := by simp [glue, Fin.succ_ne_zero]
  rw [frobSum_orderEmb T g _ (Fin.cons 0 fun i => (J.orderEmbOfFin rfl i).succ) hc]
  · have hs : ∀ f : Fin m → R, ∑ i ∈ J, f i = ∑ j, f (J.orderEmbOfFin rfl j) := fun f =>
      (Finset.sum_congr (Finset.map_orderEmbOfFin_univ J rfl).symm fun _ _ => rfl).trans (Finset.sum_map _ _ _)
    rw [hs]
    simp only [frobSum, Function.comp_apply, Fin.cons_zero, Fin.cons_succ]
    congr 1
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [Function.update_comp_eq_of_injective _ (J.orderEmbOfFin rfl).injective]
      rfl
  · intro a b h
    induction b using Fin.cases with
    | zero => simp at h
    | succ b =>
      induction a using Fin.cases with
      | zero => simp [Fin.succ_pos]
      | succ a => simpa using (J.orderEmbOfFin rfl).strictMono (Fin.succ_lt_succ_iff.1 h)
  · intro i
    induction i using Fin.cases with
    | zero => simpa using (zero_mem_glue true J).2 rfl
    | succ i => simpa using (succ_mem_glue true J _).2 (J.orderEmbOfFin_mem rfl i)

theorem frobSum_set_congr [Mul G] (T : G → R) {m : ℕ} (g : Fin m → G) {J J' : Finset (Fin m)} (h : J = J') :
    frobSum T J.card (g ∘ J.orderEmbOfFin rfl) = frobSum T J'.card (g ∘ J'.orderEmbOfFin rfl) := by
  subst h; rfl

theorem update_outside [Mul G] (T : G → R) {m : ℕ} (g : Fin m → G) (J : Finset (Fin m)) {i : Fin m} (hi : i ∉ J) (x : G) :
    frobSum T J.card (Function.update g i x ∘ J.orderEmbOfFin rfl) = frobSum T J.card (g ∘ J.orderEmbOfFin rfl) := by
  rw [Function.update_comp_eq_of_forall_ne]
  exact fun j e => hi (e ▸ J.orderEmbOfFin_mem rfl j)

theorem add' [Mul G] (T T' : G → R) (m : ℕ) (g : Fin m → G) : frobSum (T + T') m g =
    ∑ J : Finset (Fin m), frobSum T _ (g ∘ J.orderEmbOfFin rfl) * frobSum T' _ (g ∘ Jᶜ.orderEmbOfFin rfl) := by
  induction m with
  | zero =>
    rw [Fintype.sum_subsingleton _ (∅ : Finset (Fin 0))]
    have e : ∀ (S : G → R) (J : Finset (Fin 0)), frobSum S J.card (g ∘ J.orderEmbOfFin rfl) = 1 := fun S J =>
      frobSum_orderEmb S g J id (by simp [Subsingleton.elim J ∅]) strictMono_id (fun x => x.elim0)
    rw [e, e, mul_one]
    rfl
  | succ m ih =>
    rw [← (glue_bijective m).sum_comp, Fintype.sum_prod_type, Fintype.sum_bool, ← Finset.sum_add_distrib]
    rw [frobSum, ih]
    simp only [ih, Finset.mul_sum]
    rw [Finset.sum_comm, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun J _ => ?_
    rw [frobSum_set_congr T' g (glue_compl true J), frobSum_set_congr T' g (glue_compl false J), Bool.not_true, Bool.not_false,
      glue_true, glue_true, glue_false, glue_false, ← Finset.sum_add_sum_compl J (fun i =>
      frobSum T J.card (Function.update (Fin.tail g) i (g 0 * g i.succ) ∘ J.orderEmbOfFin rfl) *
      frobSum T' Jᶜ.card (Function.update (Fin.tail g) i (g 0 * g i.succ) ∘ Jᶜ.orderEmbOfFin rfl))]
    rw [Finset.sum_congr rfl fun i (hi : i ∈ J) => congrArg _ (update_outside T' (Fin.tail g) Jᶜ (by simpa using hi) _),
      Finset.sum_congr (s₁ := Jᶜ) rfl fun i hi => congrArg (· * _) (update_outside T (Fin.tail g) J (Finset.mem_compl.1 hi) _),
      ← Finset.sum_mul, ← Finset.mul_sum, Pi.add_apply]
    ring

end ArtinAllFieldsProofs.AlternatingSumFacts
