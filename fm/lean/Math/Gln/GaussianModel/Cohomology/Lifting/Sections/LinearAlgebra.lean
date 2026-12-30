import Gln.GaussianModel.Cohomology.Rank.Comparability
import Gln.GaussianModel.Cohomology.Rank.Induced

namespace GaussianCohomology.Lift.Sections

open Function Submodule

variable {S A B C A' B' C' : Type} [Ring S] [AddCommGroup A] [Module S A] [AddCommGroup B] [Module S B] [AddCommGroup C] [Module S C]
  [AddCommGroup A'] [AddCommGroup B'] [AddCommGroup C'] [Module S C']

theorem _root_.GaussianCohomology.IsInduced.ker_le {N : Type} [Ring N] [RegularRing S] [Module N A'] [Module N B'] {φ : S →+* N} {i : A →ₛₗ[φ] A'} {j : B →ₛₗ[φ] B'}
    (a : IsInduced i) (b : IsInduced j) (f : A →ₗ[S] B) {f' : A' →ₗ[N] B'} (w : ∀ x, f' (i x) = j (f x)) {K : Submodule N A'} (h : ∀ x, f x = 0 → i x ∈ K) :
    f'.ker ≤ K := fun y m => by
  have c := isInduced_of φ f.ker
  obtain ⟨x, rfl⟩ := (c.exact a b (c.map_apply f.ker.subtype) w f.exact_subtype_ker_map y).1 m
  exact c.induction x (fun s x => by simpa using K.smul_mem s (h x x.2)) fun _ _ u v => by simpa using add_mem u v

variable [Norm S] [Neumann S] [Module S A'] [Module S B'] [Module.Finite S C] [Module.Projective S C]

theorem exists_generators (τ : Module.End S C) (nil : IsNilpotent τ) (K : Submodule S C) [Module.Finite S K] (stable : ∀ x ∈ K, τ x ∈ K) {n : ℕ}
    (le : rdim S K ≤ n + rdim S (K.map τ)) : ∃ u : Fin n → C, (∀ i, u i ∈ K) ∧ ∀ L : Submodule S C, (∀ i, u i ∈ L) → (∀ x ∈ L, τ x ∈ L) → K ≤ L := by
  have e := realModuleDim_inf_ker_add_map (K.map τ).mkQ K
  rw [ker_mkQ, inf_eq_right.2 (map_le_iff_le_comap.2 stable)] at e
  obtain ⟨f, i⟩ := exists_injective_of_realDim_le (R := S) (M := K.map (K.map τ).mkQ) (N := Fin n → S) (by simp; linarith)
  obtain ⟨g, w⟩ := exists_leftInverse f i
  choose u mem eq using fun i => (g (Pi.single i 1)).2
  refine ⟨u, mem, fun L a b => ?_⟩
  have step (x) (m : x ∈ K) : ∃ y ∈ K, x - τ y ∈ L := by
    obtain ⟨c, h⟩ := LinearMap.surjective_of_comp_eq_id _ _ w ⟨_, x, m, rfl⟩
    rw [pi_eq_sum_univ' c] at h
    obtain ⟨y, m, z⟩ := (Submodule.Quotient.eq _).1 (show (K.map τ).mkQ x = (K.map τ).mkQ (∑ i, c i • u i) by simpa [-mkQ_apply, eq] using congr(($h).1).symm)
    exact ⟨y, m, by simpa [z] using sum_mem fun i _ => L.smul_mem _ (a i)⟩
  have key (m : ℕ) (x) (h : x ∈ K) : ∃ y ∈ K, x - (τ ^ m) y ∈ L := by
    induction m generalizing x with
    | zero => exact ⟨x, h, by simp⟩
    | succ m ih =>
      obtain ⟨y, h, p⟩ := step x h
      exact (ih y h).imp fun z q => ⟨q.1, by simpa [pow_succ'] using add_mem p (b _ q.2)⟩
  obtain ⟨m, z⟩ := nil
  exact fun x h => by simpa [z] using (key m x h).choose_spec.2

theorem ker_onto [FinDim S A] [Module.Finite S B] [Module.Projective S B'] {i : A →ₗ[S] B} {p : B →ₗ[S] C} {i' : A' →ₗ[S] B'} {p' : B' →ₗ[S] C'}
    {a : A →ₗ[S] A'} {b : B →ₗ[S] B'} {c : C →ₗ[S] C'} (e : Exact i p) (m : Injective i) (s : Surjective p) (m' : Injective i')
    (u : b ∘ₗ i = i' ∘ₗ a) (v : c ∘ₗ p = p' ∘ₗ b) (h : linearMapRealRank b = linearMapRealRank a + linearMapRealRank c) : b.ker.map p = c.ker := by
  refine eq_of_le_of_realDim_le (map_le_iff_le_comap.2 fun x (z : b x = 0) => by simpa [z] using congr($v x)) ?_
  have : b.ker ⊓ p.ker ≤ a.ker.map i := fun x ⟨z, l⟩ => by
    obtain ⟨x, rfl⟩ := (e x).1 l
    exact ⟨x, m' (by simpa using congr($u x).symm.trans z), rfl⟩
  linarith [realModuleDim_mono this, realModuleDim_inf_ker_add_map p b.ker, realModuleDim_inf_ker_add_map i a.ker, realModuleDim_nonneg (R := S) (M := ↥(a.ker ⊓ i.ker)), realDim_add_of_exact e m s,
    realDim_ker_add_lrank a, realDim_ker_add_lrank b, realDim_ker_add_lrank c]

end GaussianCohomology.Lift.Sections
