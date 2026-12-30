import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.GaloisForms

noncomputable section
namespace ArtinSoluble.C.Mix.Loc
open Module Function Submodule

section
variable {k M J ι : Type} [Field k] [AddCommGroup M] [Module k M] [Fintype J] [Fintype ι] {Z : Submodule k M}

variable (Z J) in
def Cut (S : Set M) : Prop := ∃ Λ : M →ₗ[k] J → k, (∀ a, ∃ h ∈ Z, Λ h = a) ∧ ∀ h, h ∈ S ↔ h ∈ Z ∧ Λ h = 0

theorem Cut.of {V : Type} [AddCommGroup V] [Module k V] [FiniteDimensional k V] {S : Set M} (R : Z →ₗ[k] V) (o : Surjective R)
    (d : finrank k V = Fintype.card J) (l : S ⊆ Z) (e : ∀ h : Z, ↑h ∈ S ↔ R h = 0) : Cut J Z S := by
  let E := LinearEquiv.ofFinrankEq (R := k) V (J → k) (by simpa)
  obtain ⟨Λ, hΛ⟩ := (E.toLinearMap ∘ₗ R).exists_extend
  have f : ∀ h : Z, Λ h = E (R h) := LinearMap.congr_fun hΛ
  refine ⟨Λ, (E.surjective.comp o).forall.2 fun h => ⟨h, h.2, f h⟩, fun h => ?_⟩
  by_cases m : h ∈ Z
  · simpa [m, f ⟨h, m⟩] using e ⟨h, m⟩
  · exact iff_of_false (mt (@l h) m) fun a => m a.1

theorem Cut.sup {n : ℕ} {N : Submodule k M} (c : Cut (Fin n) Z N) (X : (ι → k) →ₗ[k] M) (m : ∀ a, X a ∈ Z) (i : ∀ a, X a ∈ N → a = 0)
    (d : Fintype.card ι + Fintype.card J = n) : Cut J Z (N ⊔ LinearMap.range X : Submodule k M) := by
  obtain ⟨R, o, e⟩ := c
  have := (LinearMap.range (R ∘ₗ X)).finrank_quotient_add_finrank
  rw [LinearMap.finrank_range_of_inj ((injective_iff_map_eq_zero _).2 fun a z => i a ((e _).2 ⟨m a, z⟩)), finrank_pi, finrank_fin_fun] at this
  refine .of ((LinearMap.range (R ∘ₗ X)).mkQ ∘ₗ R.domRestrict Z) ((mkQ_surjective _).comp fun a => by simpa using o a) (by omega)
    (show _ ≤ Z from sup_le (fun h a => ((e h).1 a).1) (Set.range_subset_iff.2 m)) fun h => ?_
  refine mem_sup.trans (Iff.trans ⟨?_, ?_⟩ (Quotient.mk_eq_zero _).symm)
  · rintro ⟨y, hy, _, ⟨a, rfl⟩, z⟩; exact ⟨a, by simp [← z, ((e y).1 hy).2]⟩
  · exact fun ⟨a, z⟩ => ⟨h - X a, (e _).2 ⟨sub_mem h.2 (m a), by rw [map_sub]; exact sub_eq_zero.2 z.symm⟩, _, ⟨a, rfl⟩, by simp⟩

theorem Cut.exists_chain {G : Type} {Z : Submodule k (G → k)} {H : Set G} (c : Cut J Z {h | ∀ g ∈ H, h g = 0}) (l : Dual k (G → k))
    (z : ∀ h, (∀ g ∈ H, h g = 0) → l h = 0) : ∃ e : H →₀ k, ∀ h ∈ Z, Gal.val e (fun g => h g) = l h := by
  obtain ⟨R, -, e⟩ := c
  let W : Submodule k (Dual k Z) := span k (Set.range fun g : H => (LinearMap.proj g.1).domRestrict Z)
  have : FiniteDimensional k W := finiteDimensional_of_le (S₂ := LinearMap.range (R.domRestrict Z).dualMap) (by
    rw [LinearMap.range_dualMap_eq_dualAnnihilator_ker, span_le, Set.range_subset_iff]
    exact fun g => (mem_dualAnnihilator _).2 fun h a => (e h).2 ⟨h.2, a⟩ g g.2)
  obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 ((Subspace.dualCoannihilator_dualAnnihilator_eq (W := W)).le
    ((mem_dualAnnihilator (l.domRestrict Z)).2 fun h a => z h fun g m => (mem_dualCoannihilator _).1 a _ (subset_span ⟨⟨g, m⟩, rfl⟩)))
  exact ⟨c, fun h m => by simpa [Finsupp.linearCombination_apply] using LinearMap.congr_fun hc ⟨h, m⟩⟩

theorem Cut.exists_comb {U : Type} [Field U] [Algebra k U] {S : Set M} (C : Cut J Z S) (c : J → M →ₗ[k] U) (d : M →ₗ[k] U)
    (kc : ∀ j, ∀ h ∈ S, c j h = 0) (kd : ∀ h ∈ S, d h = 0) (i : ∀ a : J → U, (∀ h ∈ Z, ∑ j, a j * c j h = 0) → a = 0) :
    ∃ a : J → U, ∀ h ∈ Z, ∑ j, a j * c j h = d h := by
  classical
  obtain ⟨Λ, o, e⟩ := C
  choose y m hy using fun j => o (Pi.single j 1)
  let A := Fintype.linearCombination U fun j i => c j (y i)
  have key : ∀ (d : M →ₗ[k] U) a, (∀ h ∈ S, d h = 0) → A a = d ∘ y → ∀ h ∈ Z, ∑ j, a j * c j h = d h := fun d a kd z h hz => by
    have s := (e (h - ∑ i, Λ h i • y i)).2 ⟨sub_mem hz (sum_mem fun i _ => Z.smul_mem _ (m i)), by ext; simp [hy, Pi.single_apply]⟩
    obtain ⟨f, hf⟩ : ∃ f : M →ₗ[k] U, ∀ h, f h = ∑ j, a j * c j h - d h := ⟨∑ j, a j • c j - d, by simp⟩
    have y0 : ∀ i, f (y i) = 0 := fun i => by simpa [hf, sub_eq_zero, A, Fintype.linearCombination_apply] using congrFun z i
    have := hf (h - ∑ i, Λ h i • y i)
    simp only [kc _ _ s, kd _ s] at this
    rw [← sub_eq_zero, ← hf]; simpa [y0] using this
  exact (LinearMap.surjective_of_injective ((injective_iff_map_eq_zero A).2 fun a z => i a (key 0 a (fun _ _ => rfl) z)) _).imp (key d · kd)

end

variable {R G ι X : Type} [Field R] [CharZero R] [Group G] [Fintype ι] [DecidableEq ι] (b : ι → X) (D : X → Subgroup G)
  (null : ι → Set (G →₀ R))

structure Good (Δ : (ι → G) → R) : Prop where
  null : ∀ x : ι → G, (∀ i, x i ∈ D (b i)) → ∀ i, ∀ e ∈ Finsupp.supported R R (D (b i) : Set G), e ∈ null i →
    Gal.val e (fun g => Δ (update x i g)) = 0
  alt : ∀ x : ι → G, (∀ i, x i ∈ D (b i)) → ∀ i j, i ≠ j → b i = b j → Δ (x ∘ Equiv.swap i j) = -Δ x

abbrev Supp (c : ι → G →₀ R) : Prop := ∀ i, c i ∈ Finsupp.supported R R (D (b i) : Set G)

variable {b D null} {Δ : (ι → G) → R} {c d : ι → G →₀ R}

theorem Supp.eq_zero (s : Supp b D c) (f : MultilinearMap R (fun _ : ι => G →₀ R) R)
    (h : ∀ x : ι → G, (∀ i, x i ∈ D (b i)) → f (fun i => .single (x i) 1) = 0) : f c = 0 := by
  have := Gal.app_multilinear f (Finsupp.single · 1) c
  simp only [Finsupp.linearCombination_apply, Finsupp.smul_single_one, Finsupp.sum_single] at this
  exact this.symm.trans (Finset.sum_eq_zero fun x m => mul_eq_zero_of_right _ (h x fun i => s i (Fintype.mem_piFinset.1 m i)))

theorem Good.app_null (g : Good b D null Δ) (s : Supp b D c) (i) (n : c i ∈ null i) : Gal.app Δ c = 0 := by
  obtain ⟨f, e, hf⟩ := Gal.exists_multilinear Δ
  obtain ⟨F, hF⟩ : ∃ F : MultilinearMap R (fun _ : ι => G →₀ R) R, ∀ v, F v = f (update v i (Gal.val (v i) 1 • c i)) :=
    ⟨f.compLinearMap (update (fun _ => .id) i ((Finsupp.linearCombination R (1 : G → R)).smulRight (c i))),
      fun v => congrArg f (funext fun j => by by_cases h : j = i <;> simp [h])⟩
  have s' : Supp b D (update c i (.single 1 1)) := fun j => by
    by_cases h : j = i
    · simpa [h] using Finsupp.single_mem_supported R (1 : R) (show (1 : G) ∈ (D (b i) : Set G) from one_mem _)
    · simpa [h] using s j
  simpa [e, hF] using s'.eq_zero F fun x m => by
    have : f.toLinearMap (fun i => .single (x i) 1) i = Finsupp.linearCombination R fun g => Δ (update x i g) := by
      ext g
      simpa [← hf, comp_def] using congrArg f (comp_update (Finsupp.single · (1 : R)) x i g).symm
    simpa [hF] using (LinearMap.congr_fun this (c i)).trans (g.null x m i _ (s i) n)

theorem Good.app_swap (g : Good b D null Δ) (s : Supp b D c) {i j} (n : i ≠ j) (h : b i = b j) :
    Gal.app Δ (c ∘ Equiv.swap i j) + Gal.app Δ c = 0 := by
  obtain ⟨f, e, hf⟩ := Gal.exists_multilinear Δ
  rw [e]
  exact s.eq_zero (f.domDomCongr (.swap i j) + f) fun x m =>
    (congrArg₂ (· + ·) (hf _) (hf x)).trans (add_eq_zero_iff_eq_neg.2 (g.alt x m i j n h))

variable (null) in
theorem Supp.exists_sign (s : Supp b D c) (σ : ι → ι) (h : ∀ i, b (σ i) = b i) :
    ∃ r : R, ∀ Δ, Good b D null Δ → Gal.app Δ (c ∘ σ) = r * Gal.app Δ c := by
  obtain ⟨t, fix⟩ : ∃ t : Finset ι, ∀ i ∉ t, σ i = i := ⟨.univ, by simp⟩
  induction t using Finset.induction generalizing σ with
  | empty => exact ⟨1, fun Δ _ => by simp [show σ = id from funext (fix · (by simp))]⟩
  | insert a t _ ih =>
    have s' : Supp b D (c ∘ σ) := fun i => h i ▸ s (σ i)
    by_cases inj : Injective σ
    · obtain ⟨j, rfl⟩ := Finite.surjective_of_injective inj a
      by_cases n : σ j = j
      · exact ih σ h (by grind)
      obtain ⟨r, e⟩ := ih (σ ∘ Equiv.swap (σ j) j) (fun i => (h _).trans (Equiv.apply_swap_eq_self (h j) i)) (by grind)
      exact ⟨-r, fun Δ g => by rw [neg_mul, ← e Δ g]; exact eq_neg_of_add_eq_zero_right (g.app_swap s' n (h j))⟩
    · obtain ⟨i, j, e, n⟩ := not_injective_iff.1 inj
      exact ⟨0, fun Δ g => by simpa [comp_def, Equiv.apply_swap_eq_self e] using g.app_swap s' n (by rw [← h, e, h])⟩

theorem Supp.ratio [DecidableEq X] (s : Supp b D c) (s' : Supp b D d) (a : ∀ i, {j // b j = b i} → R)
    (n : ∀ i, d i - ∑ j, a i j • c j ∈ null i) : ∃ r : R, ∀ Δ, Good b D null Δ → Gal.app Δ d = r * Gal.app Δ c := by
  choose r hr using fun σ : ∀ i, {j // b j = b i} => s.exists_sign null (σ ·) fun i => (σ i).2
  refine ⟨∑ σ : ∀ i, {j // b j = b i}, (∏ i, a i (σ i)) * r σ, fun Δ g => ?_⟩
  simp only [Finset.sum_mul, mul_assoc, ← hr _ Δ g]
  refine Eq.trans ?_ (Gal.app_sum (Δ := Δ) a fun _ j => c j)
  set v := fun i => ∑ j, a i j • c j
  have sv : Supp b D v := fun i => sum_mem fun j _ => smul_mem _ _ (by have := s j; rwa [j.2] at this)
  obtain ⟨f, e, -⟩ := Gal.exists_multilinear Δ
  rw [← sub_add_cancel d v, e, f.map_add_univ, Fintype.sum_eq_single ∅, Finset.piecewise_empty]
  intro t ne
  obtain ⟨i, m⟩ := Finset.nonempty_of_ne_empty ne
  rw [← e]
  exact g.app_null (fun j => by by_cases h : j ∈ t <;> simp [h, sv j, sub_mem (s' j) (sv j)]) i (by simpa [m] using n i)

end ArtinSoluble.C.Mix.Loc
