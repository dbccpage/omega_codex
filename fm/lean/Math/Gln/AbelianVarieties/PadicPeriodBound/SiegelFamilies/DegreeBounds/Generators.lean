import Gln.AbelianVarieties.PadicPeriodBound.SiegelFamilies.Rows

noncomputable section
namespace MumfordTateTateForms.LG.LevelRing.T

inductive HasGeneratorDegreeLE {R : Type} [CommRing R] (Γ U : Set R) : ℕ → R → Prop
  | one D : HasGeneratorDegreeLE Γ U D 1
  | sub {D x y} : HasGeneratorDegreeLE Γ U D x → HasGeneratorDegreeLE Γ U D y → HasGeneratorDegreeLE Γ U D (x - y)
  | mu {D x u} : u ∈ U → HasGeneratorDegreeLE Γ U D x → HasGeneratorDegreeLE Γ U D (u * x)
  | mg {D x c} : c ∈ Γ → HasGeneratorDegreeLE Γ U D x → HasGeneratorDegreeLE Γ U (D + 1) (c * x)

section
variable {R S : Type} [CommRing R] [CommRing S] {Γ U Γ' U' : Set R} {D E : ℕ} {x y : R}

def GeneratorDegreeSubgroup (Γ U : Set R) (D : ℕ) : AddSubgroup R :=
  AddSubgroup.ofSub {x | HasGeneratorDegreeLE Γ U D x} ⟨1, .one D⟩ fun _ hx _ hy => by
    simpa [sub_eq_add_neg] using HasGeneratorDegreeLE.sub hx hy

theorem GeneratorDegreeSubgroup.mono (h : x ∈ GeneratorDegreeSubgroup Γ U D) (h1 : Γ ⊆ Γ') (h2 : U ⊆ U') (h3 : D ≤ E) : x ∈ GeneratorDegreeSubgroup Γ' U' E := by
  change HasGeneratorDegreeLE _ _ _ _ at h ⊢
  induction h generalizing E with
  | one => exact .one _
  | sub _ _ a b => exact .sub (a h3) (b h3)
  | mu u _ a => exact .mu (h2 u) (a h3)
  | mg u _ a =>
    obtain ⟨E, rfl⟩ : ∃ E', E = E' + 1 := ⟨E - 1, by omega⟩
    exact .mg (h1 u) (a (by omega))

theorem GeneratorDegreeSubgroup.up (h : x ∈ GeneratorDegreeSubgroup Γ U D) (h3 : D ≤ E) : x ∈ GeneratorDegreeSubgroup Γ U E := GeneratorDegreeSubgroup.mono h le_rfl le_rfl h3

theorem GeneratorDegreeSubgroup.mul (h : x ∈ GeneratorDegreeSubgroup Γ U D) (h' : y ∈ GeneratorDegreeSubgroup Γ U E) : x * y ∈ GeneratorDegreeSubgroup Γ U (D + E) := by
  change HasGeneratorDegreeLE _ _ _ _ at h ⊢
  induction h with
  | one => rw [one_mul]; exact GeneratorDegreeSubgroup.up h' (by omega)
  | sub _ _ a b => rw [sub_mul]; exact .sub a b
  | mu u _ a => rw [mul_assoc]; exact .mu u a
  | mg u _ a => rw [mul_assoc, Nat.add_right_comm]; exact .mg u a

theorem GeneratorDegreeSubgroup.one : (1 : R) ∈ GeneratorDegreeSubgroup Γ U D := HasGeneratorDegreeLE.one D
theorem GeneratorDegreeSubgroup.int (k : ℤ) : (k : R) ∈ GeneratorDegreeSubgroup Γ U D := by simpa using (GeneratorDegreeSubgroup Γ U D).zsmul_mem GeneratorDegreeSubgroup.one k
theorem GeneratorDegreeSubgroup.ofU (h : x ∈ U) : x ∈ GeneratorDegreeSubgroup Γ U D := mul_one x ▸ HasGeneratorDegreeLE.mu h (HasGeneratorDegreeLE.one D)
theorem GeneratorDegreeSubgroup.ofG (h : x ∈ Γ) : x ∈ GeneratorDegreeSubgroup Γ U 1 := mul_one x ▸ HasGeneratorDegreeLE.mg h (HasGeneratorDegreeLE.one 0)

theorem GeneratorDegreeSubgroup.pow (h : x ∈ GeneratorDegreeSubgroup Γ U D) (k : ℕ) : x ^ k ∈ GeneratorDegreeSubgroup Γ U (k * D) := by
  induction k with
  | zero => simpa using GeneratorDegreeSubgroup.one
  | succ k a => rw [pow_succ, Nat.succ_mul]; exact GeneratorDegreeSubgroup.mul a h

theorem GeneratorDegreeSubgroup.prod {ι : Type} (s : Finset ι) (f : ι → R) (e : ι → ℕ) (h : ∀ i ∈ s, f i ∈ GeneratorDegreeSubgroup Γ U (e i)) :
    ∏ i ∈ s, f i ∈ GeneratorDegreeSubgroup Γ U (∑ i ∈ s, e i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using GeneratorDegreeSubgroup.one
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact GeneratorDegreeSubgroup.mul (h a (by simp)) (ih fun i hi => h i (by simp [hi]))

theorem GeneratorDegreeSubgroup.ex (h : x ∈ Subring.closure (U ∪ Γ)) : ∃ D, x ∈ GeneratorDegreeSubgroup Γ U D := by
  induction h using Subring.closure_induction with
  | mem x h => exact h.elim (fun h => ⟨0, GeneratorDegreeSubgroup.ofU h⟩) fun h => ⟨1, GeneratorDegreeSubgroup.ofG h⟩
  | zero => exact ⟨0, zero_mem _⟩
  | one => exact ⟨0, GeneratorDegreeSubgroup.one⟩
  | add _ _ _ _ a b =>
    obtain ⟨D, a⟩ := a
    obtain ⟨E, b⟩ := b
    exact ⟨D + E, add_mem (GeneratorDegreeSubgroup.up a (by omega)) (GeneratorDegreeSubgroup.up b (by omega))⟩
  | neg _ _ a => exact a.imp fun _ a => neg_mem a
  | mul _ _ _ _ a b =>
    obtain ⟨D, a⟩ := a
    obtain ⟨E, b⟩ := b
    exact ⟨_, GeneratorDegreeSubgroup.mul a b⟩

theorem GeneratorDegreeSubgroup.cl (h : x ∈ Subring.closure U) : x ∈ GeneratorDegreeSubgroup Γ U D := by
  refine GeneratorDegreeSubgroup.up (D := 0) ?_ (Nat.zero_le _)
  induction h using Subring.closure_induction with
  | mem x h => exact GeneratorDegreeSubgroup.ofU h
  | zero => exact zero_mem _
  | one => exact GeneratorDegreeSubgroup.one
  | add _ _ _ _ a b => exact add_mem a b
  | neg _ _ a => exact neg_mem a
  | mul _ _ _ _ a b => exact GeneratorDegreeSubgroup.mul a b

theorem bound {ι : Type} [Finite ι] (P : ι → ℕ → Prop) (hm : ∀ i D E, D ≤ E → P i D → P i E) (h : ∀ i, ∃ D, P i D) :
    ∃ D, ∀ i, P i D := by
  choose D hD using h
  obtain ⟨E, hE⟩ := (Set.finite_range D).bddAbove
  exact ⟨E, fun i => hm i _ _ (hE ⟨i, rfl⟩) (hD i)⟩

theorem GeneratorDegreeSubgroup.mem (V : Subring R) (h : x ∈ GeneratorDegreeSubgroup Γ U D) (h1 : Γ ⊆ V) (h2 : U ⊆ V) : x ∈ V := by
  change HasGeneratorDegreeLE _ _ _ _ at h
  induction h with
  | one => exact one_mem _
  | sub _ _ a b => exact sub_mem a b
  | mu u _ a => exact mul_mem (h2 u) a
  | mg u _ a => exact mul_mem (h1 u) a

theorem GeneratorDegreeSubgroup.lift (f : R →+* S) {Γ' U' : Set S} (h1 : Γ' ⊆ f '' Γ) (h2 : U' ⊆ f '' U) {y : S} (h : y ∈ GeneratorDegreeSubgroup Γ' U' D) :
    ∃ x ∈ GeneratorDegreeSubgroup Γ U D, f x = y := by
  change HasGeneratorDegreeLE _ _ _ _ at h
  induction h with
  | one => exact ⟨1, GeneratorDegreeSubgroup.one, map_one _⟩
  | sub _ _ a b =>
    obtain ⟨x, a, rfl⟩ := a
    obtain ⟨y, b, rfl⟩ := b
    exact ⟨_, sub_mem a b, map_sub _ _ _⟩
  | mu u _ a =>
    obtain ⟨x, a, rfl⟩ := a
    obtain ⟨y, b, rfl⟩ := h2 u
    exact ⟨_, HasGeneratorDegreeLE.mu b a, map_mul _ _ _⟩
  | mg u _ a =>
    obtain ⟨x, a, rfl⟩ := a
    obtain ⟨y, b, rfl⟩ := h1 u
    exact ⟨_, HasGeneratorDegreeLE.mg b a, map_mul _ _ _⟩

open MvPolynomial in
theorem GeneratorDegreeSubgroup.iff {v τ : Type} (γ : v → R) (u : τ → R) : x ∈ GeneratorDegreeSubgroup (Set.range γ) (Set.range u) D ↔
    ∃ P : MP τ (MP v ℤ), (∀ d, (P.coeff d).totalDegree ≤ D) ∧ P.eval₂ (aeval γ).toRingHom u = x := by
  classical
  constructor
  · intro h
    change HasGeneratorDegreeLE _ _ _ _ at h
    induction h with
    | one => exact ⟨1, fun d => by rw [coeff_one]; split_ifs <;> simp, by simp⟩
    | sub _ _ a b =>
      obtain ⟨P, a, rfl⟩ := a
      obtain ⟨Q, b, rfl⟩ := b
      exact ⟨P - Q, fun d => by rw [coeff_sub]; exact (totalDegree_sub _ _).trans (max_le (a d) (b d)), by simp⟩
    | mu h _ a =>
      obtain ⟨P, a, rfl⟩ := a
      obtain ⟨t, rfl⟩ := h
      exact ⟨X t * P, fun d => by rw [coeff_X_mul']; split_ifs; exacts [a _, by simp], by simp⟩
    | mg h _ a =>
      obtain ⟨P, a, rfl⟩ := a
      obtain ⟨t, rfl⟩ := h
      refine ⟨C (X t) * P, fun d => ?_, by simp⟩
      rw [coeff_C_mul]
      have := totalDegree_mul (X t : MP v ℤ) (P.coeff d)
      have := a d
      simp only [totalDegree_X] at *
      omega
  · rintro ⟨P, a, rfl⟩
    rw [eval₂_eq]
    refine sum_mem fun d _ => GeneratorDegreeSubgroup.mul (E := 0) ?_ (GeneratorDegreeSubgroup.cl (prod_mem fun i _ => pow_mem (Subring.subset_closure (Set.mem_range_self i)) _))
    change aeval γ _ ∈ _
    rw [aeval_def, eval₂_eq]
    refine sum_mem fun e he => GeneratorDegreeSubgroup.up (GeneratorDegreeSubgroup.mul (GeneratorDegreeSubgroup.int (D := 0) _) (GeneratorDegreeSubgroup.prod _ _ (fun i => e i * 1) fun i _ => GeneratorDegreeSubgroup.pow (GeneratorDegreeSubgroup.ofG (Set.mem_range_self i)) _)) ?_
    simpa [Finsupp.sum] using (le_totalDegree he).trans (a d)
end

end MumfordTateTateForms.LG.LevelRing.T
