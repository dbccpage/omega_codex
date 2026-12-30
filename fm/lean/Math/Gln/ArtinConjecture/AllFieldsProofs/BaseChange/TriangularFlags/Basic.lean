import Mathlib
import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Ladder.FlagDefs

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ArtinAllFieldsProofs.MatrixOrderBasic
open ArtinAllFields.Gal ArtinAllFields.EisensteinLadder

variable {n : ℕ} {R : Type} [CommRing R]

theorem side_symm_lt_iff {up : Bool} {l k : Fin (n + 1)} :
    (side up).symm k < (side up).symm l ↔ Out up l k := by
  cases up <;> simp [Out, side, ← Equiv.Perm.inv_def]
  all_goals simp [Fin.revPerm_symm]

theorem out_not_iff {up : Bool} {m i : Fin (n + 1)} : Out (!up) m i ↔ Out up i m := by
  cases up <;> simp [Out]

theorem prod_zero_of_flag (e : Equiv.Perm (Fin (n + 1))) (F : Fin (n + 1) → Mat n R)
    (hF : ∀ i l k, e.symm k < e.symm l → F i l k = 0) (hd : ∀ i, F i (e i) (e i) = 0) :
    (List.ofFn F).prod = 0 := by
  suffices h : ∀ j, j ≤ n + 1 → ∀ m k, (e.symm k).1 < j → ((List.ofFn F).take j).prod m k = 0 by
    ext m k
    have := h (n + 1) le_rfl m k (Fin.isLt _)
    rwa [List.take_of_length_le (by simp)] at this
  intro j
  induction j with
  | zero => intro _ m k h; omega
  | succ j ih =>
    intro hj m k hk
    rw [List.prod_take_succ _ _ (by simp; omega), List.getElem_ofFn, Matrix.mul_apply]
    refine Finset.sum_eq_zero fun l _ => ?_
    by_cases h1 : (e.symm l).1 < j
    · rw [ih (by omega) m l h1, zero_mul]
    by_cases h2 : e.symm k < e.symm l
    · rw [hF _ _ _ h2, mul_zero]
    have hl : e.symm l = ⟨j, by omega⟩ := Fin.ext (show (e.symm l).1 = j by omega)
    have hk' : e.symm k = ⟨j, by omega⟩ := Fin.ext (show (e.symm k).1 = j by omega)
    rw [Equiv.symm_apply_eq] at hl hk'
    rw [hl, hk', hd, mul_zero]

theorem mul_mem_tri {up : Bool} {x y : Mat n R} (hx : x ∈ tri n R up) (hy : y ∈ tri n R up) :
    x * y ∈ tri n R up := by
  intro i k h
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun m _ => ?_
  by_cases a : Out up i m
  · simp [hx _ _ a]
  by_cases b : Out up m k
  · simp [hy _ _ b]
  cases up <;> simp_all [Out] <;> omega

theorem one_mem_tri {up : Bool} : (1 : Mat n R) ∈ tri n R up := by
  intro i k h
  refine Matrix.one_apply_ne ?_
  rintro rfl
  cases up <;> simp [Out] at h

theorem mul_diag_of_tri {up : Bool} {x y : Mat n R} (hx : x ∈ tri n R up) (hy : y ∈ tri n R up) (i : Fin (n + 1)) :
    (x * y) i i = x i i * y i i := by
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_single i (fun m _ hm => ?_) (by simp)
  by_cases a : Out up i m
  · simp [hx _ _ a]
  · have : Out up m i := by cases up <;> simp_all [Out] <;> omega
    simp [hy _ _ this]

theorem of_list_prod (t : Fin n → R) {up : Bool} : ∀ L : List (Mat n R), (∀ x ∈ L, x ∈ tri n R up) →
    (L.map (Ot.of t)).prod = Ot.of t L.prod ∧ L.prod ∈ tri n R up
  | [], _ => ⟨by simp, by simpa using one_mem_tri⟩
  | a :: L, h => by
    obtain ⟨h1, h2⟩ := of_list_prod t L fun x hx => h x (by simp [hx])
    have ha := h a (by simp)
    refine ⟨?_, by simpa using mul_mem_tri ha h2⟩
    rw [List.map_cons, List.prod_cons, List.prod_cons, h1, ← Ot.of_algebraMul, triangularAlgebraMul_eq_mul_of_triangular t ha h2]

theorem algebraMap_eq_of_smul_one (t : Fin n → R) (c : R) : algebraMap R (Ot t) c = Ot.of t (c • 1) := by
  rw [map_smul, Ot.of_one, Algebra.algebraMap_eq_smul_one]

theorem ofFn_prod_tri (t : Fin n → R) {up : Bool} (F : Fin (n + 1) → Mat n R) (c : Fin (n + 1) → R)
    (hF : ∀ i, F i ∈ tri n R up) :
    (List.ofFn fun i => Ot.of t (F i) - algebraMap R (Ot t) (c i)).prod =
      Ot.of t (List.ofFn fun i => F i - c i • 1).prod := by
  rw [← (of_list_prod t (up := up) _ ?_).1, List.map_ofFn]
  · congr 2
  · intro x hx
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hx
    exact Submodule.sub_mem _ (hF i) (Submodule.smul_mem _ _ one_mem_tri)

theorem hasFlag_tri {D : Type} (t : Fin n → R) (up : Bool) (y : D → Mat n R) (h : ∀ g, y g ∈ tri n R up) :
    HasFlag (fun g => Ot.of t (y g)) fun i g => y g (side up i) (side up i) := by
  intro g
  rw [ofFn_prod_tri t (up := up) (fun i => y (g i)) (fun i => y (g i) (side up i) (side up i)) fun i => h (g i),
    prod_zero_of_flag (side up), map_zero]
  · intro i l k hlk
    have ho := side_symm_lt_iff.1 hlk
    simp [h (g i) l k ho, show l ≠ k by rintro rfl; simp at hlk]
  · intro i; simp

theorem hasFlag_of_upper {D : Type} (e : Equiv.Perm (Fin (n + 1))) (y : D → Mat n R)
    (hF : ∀ g l k, e.symm k < e.symm l → y g l k = 0) :
    HasFlag y fun i g => y g (e i) (e i) := by
  intro g
  refine prod_zero_of_flag e _ ?_ ?_
  · intro i l k hlk
    simp [hF (g i) l k hlk, Matrix.algebraMap_matrix_apply, show l ≠ k by rintro rfl; simp at hlk]
  · intro i; simp [Matrix.algebraMap_matrix_apply]

def conjHom {B : Type} [Ring B] [Algebra R B] (u : Bˣ) : B →ₐ[R] B :=
  AlgHom.ofLinearMap ((LinearMap.mulLeft R (u : B)).comp (LinearMap.mulRight R (↑u⁻¹ : B))) (by simp)
    (fun x y => by simp [mul_assoc])

@[simp] theorem conjHom_apply {B : Type} [Ring B] [Algebra R B] (u : Bˣ) (x : B) :
    conjHom (R := R) u x = ↑u * x * ↑u⁻¹ := by simp [conjHom, mul_assoc]

theorem hasFlag_map {B B' D : Type} [Ring B] [Algebra R B] [Ring B'] [Algebra R B'] (f : B →ₐ[R] B')
    {ρ : D → B} {δ : Fin (n + 1) → D → R} (H : HasFlag ρ δ) : HasFlag (fun g => f (ρ g)) δ := by
  intro g
  have := congrArg f (H g)
  rw [map_zero, map_list_prod, List.map_ofFn] at this
  rw [← this]
  congr 2; funext i; simp

theorem multilinear_zero {ι M N : Type} [DecidableEq ι] [Fintype ι] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] (f : MultilinearMap R (fun _ : ι => M) N) (S : Set M)
    (h : ∀ m, (∀ i, m i ∈ S) → f m = 0) :
    ∀ m, (∀ i, m i ∈ Submodule.span R S) → f m = 0 := by
  suffices H : ∀ s : Finset ι, ∀ m, (∀ i ∈ s, m i ∈ Submodule.span R S) → (∀ i, i ∉ s → m i ∈ S) → f m = 0 from
    fun m hm => H Finset.univ m (fun i _ => hm i) (by simp)
  intro s
  induction s using Finset.induction with
  | empty => exact fun m _ hm => h m fun i => hm i (by simp)
  | @insert a s ha ih =>
    intro m hs hn
    have key : ∀ x ∈ Submodule.span R S, f (Function.update m a x) = 0 := by
      intro x hx
      induction hx using Submodule.span_induction with
      | mem x hx =>
        refine ih _ (fun i hi => ?_) (fun i hi => ?_)
        · rw [Function.update_of_ne (fun e : i = a => ha (e ▸ hi))]; exact hs i (by simp [hi])
        · rcases eq_or_ne i a with rfl | hne
          · simpa using hx
          · rw [Function.update_of_ne hne]; exact hn i (by simp [hne, hi])
      | zero => exact f.map_update_zero m a
      | add x y _ _ hx hy => rw [f.map_update_add, hx, hy, add_zero]
      | smul r x _ hx => rw [f.map_update_smul, hx, smul_zero]
    simpa using key (m a) (hs a (by simp))

theorem perm_eq_one_of_no_inversion (p : Equiv.Perm (Fin (n + 1))) (h : ∀ a b, a < b → ¬ p b < p a) : p = 1 := by
  have hm : StrictMono p := fun a b hab =>
    lt_of_le_of_ne (not_lt.1 (h a b hab)) fun e => hab.ne (p.injective e)
  have := congrArg (fun q : Fin (n + 1) ≃o Fin (n + 1) => (q : Fin (n + 1) → Fin (n + 1)))
    (Subsingleton.elim (hm.orderIsoOfSurjective _ p.surjective) (OrderIso.refl _))
  exact Equiv.ext fun x => congrFun this x

open Matrix in
theorem eq_side' {D : Type} {Ω : Type} [Field Ω] {up : Bool} (t : Fin n → Ω) (y : D → Mat n Ω)
    (h : Submodule.span Ω (Set.range y) = tri n Ω up) {π : Equiv.Perm (Fin (n + 1))}
    (H : HasFlag (fun g => Ot.of t (y g)) fun i g => y g (π i) (π i)) : π = side up := by
  classical
  by_contra hπ
  obtain ⟨a, b, hab, hinv⟩ : ∃ a b, a < b ∧ (side up).symm (π b) < (side up).symm (π a) := by
    by_contra hc
    push Not at hc
    refine hπ (Equiv.ext fun x => ?_)
    have := perm_eq_one_of_no_inversion (π.trans (side up).symm) fun a b hab => not_lt.2 (by simpa using hc a b hab)
    have := Equiv.congr_fun this x
    simpa [Equiv.symm_apply_eq] using this
  let L : Fin (n + 1) → (Mat n Ω →ₗ[Ω] Ot t) := fun i =>
    (Ot.of t).toLinearMap - (Algebra.linearMap Ω (Ot t)).comp (Matrix.entryLinearMap Ω Ω (π i) (π i))
  let f := (MultilinearMap.mkPiAlgebraFin Ω (n + 1) (Ot t)).compLinearMap L
  have hf : ∀ m, f m = (List.ofFn fun i => Ot.of t (m i) - algebraMap Ω (Ot t) (m i (π i) (π i))).prod := fun m => rfl
  have h0 : ∀ m, (∀ i, m i ∈ tri n Ω up) → f m = 0 := by
    intro m hm
    refine multilinear_zero f (Set.range y) (fun m hm => ?_) m (fun i => h ▸ hm i)
    choose g hg using hm
    rw [hf]
    have := H g
    simpa [hg] using this
  have huv : ¬ Out up (π b) (π a) := fun ho => absurd (side_symm_lt_iff.2 ho) hinv.asymm
  have hne : π b ≠ π a := fun e => by rw [e] at hinv; exact lt_irrefl _ hinv
  let m : Fin (n + 1) → Mat n Ω := fun j =>
    if j < b then Matrix.single (π b) (π b) 1 else if j = b then Matrix.single (π b) (π a) 1 else Matrix.single (π a) (π a) 1
  have hmem : ∀ u v, ¬ Out up u v → (Matrix.single u v (1 : Ω) : Mat n Ω) ∈ tri n Ω up := by
    intro u v huv i k hik
    refine Matrix.single_apply_of_ne _ _ _ _ _ ?_
    rintro ⟨rfl, rfl⟩; exact huv hik
  have hself : ∀ u : Fin (n + 1), ¬ Out up u u := by intro u; cases up <;> simp [Out]
  have hm : ∀ j, m j ∈ tri n Ω up := by
    intro j; simp only [m]; split_ifs
    · exact hmem _ _ (hself _)
    · exact hmem _ _ huv
    · exact hmem _ _ (hself _)
  have := h0 m hm
  rw [hf, ofFn_prod_tri t m _ hm] at this
  have h1 : (List.ofFn fun j => m j - m j (π j) (π j) • (1 : Mat n Ω)) = List.ofFn m := by
    congr 1; funext j
    have : m j (π j) (π j) = 0 := by
      simp only [m]
      split_ifs with c1 c2
      · exact Matrix.single_apply_of_ne _ _ _ _ _ fun e => c1.ne (π.injective e.1).symm
      · exact Matrix.single_apply_of_ne _ _ _ _ _ fun e => hne (e.1.trans e.2.symm)
      · exact Matrix.single_apply_of_ne _ _ _ _ _ fun e =>
          absurd (π.injective e.1) (fun ea => c1 (ea ▸ hab))
    rw [this, zero_smul, sub_zero]
  rw [h1, LinearEquiv.map_eq_zero_iff] at this
  have key : ∀ j : ℕ, j ≤ n + 1 → ((List.ofFn m).take j).prod (π b) (if j ≤ b.1 then π b else π a) = 1 := by
    intro j
    induction j with
    | zero => intro _; simp
    | succ j ih =>
      intro hj
      rw [List.prod_take_succ _ _ (by simp; omega), List.getElem_ofFn]
      specialize ih (by omega)
      generalize ((List.ofFn m).take j).prod = Q at ih ⊢
      simp only [m, Fin.lt_def, Fin.ext_iff]
      split_ifs at ih ⊢ with c1 c2 c3 <;> first
        | (exfalso; omega)
        | (rw [Matrix.mul_single_apply_same, ih, one_mul])
  have := key (n + 1) le_rfl
  rw [List.take_of_length_le (by simp)] at this
  simp_all

end ArtinAllFieldsProofs.MatrixOrderBasic
