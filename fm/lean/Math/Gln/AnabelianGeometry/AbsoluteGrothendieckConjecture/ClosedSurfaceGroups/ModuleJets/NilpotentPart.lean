import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.ModuleJets.GeneralisedEigenvectors

namespace AbsoluteGrothendieck.ClosedSurfaceGroupGalois.ModuleJets
open Module
variable {K F : Type} [Field K] [Group F]

structure jetOperatorSystem (V N : Subgroup F) {h : ℕ} (x : Fin h → V → K) (w : Fin h → ℕ) (u : Fin h)
    (T : End K (F → K)) (E : ℕ → Submodule K (F → K)) (L : Fin h → End K (F → K)) : Prop where
  ind : LinearIndependent K x
  w1 : ∀ i, w i ≤ 1
  wu : w u = 0
  fin : ∀ j, FiniteDimensional K (E j)
  st : ∀ j, ∀ f ∈ E j, T f ∈ E j
  zero : ∀ f ∈ E 0, f = 0
  low : ∀ j, ∀ f ∈ E (j + 1), ∀ i, L i f ∈ E j
  lei : ∀ j, ∀ f ∈ E j, ∀ i, L i (T f) = T (L i f) + (w i : K) • L i f
  tay : ∀ j, ∀ f ∈ E j, ∀ (y : F) (c : Fin h → K), (∀ i (v : V), L i f (v * y) - L i f v = c i) →
    ∀ v : V, f (v * y) - f v = f y + ∑ i, c i * x i v
  onto : ∀ j, ∀ f ∈ E j, ∃ f' ∈ E (j + 1), L u f' = f
  cyc : ∀ j, ∀ f ∈ E j, ∀ μ, f ∈ T.maxGenEigenspace μ → (∀ a b : V, (T f - μ • f) (a * b) = (T f - μ • f) (b * a)) ∧
    ∀ r ∈ N, (T f - μ • f) r = 0
  cusp : ∀ j, ∀ f ∈ E j, ∀ μ, f ∈ T.maxGenEigenspace μ → μ ≠ 1 →
    (∀ v : V, ∀ r ∈ N, f (v * r) - f v = f r) → ∀ r ∈ N, f r = 0
  down : ∀ j, ∀ f ∈ E j, (∀ v : V, ∀ r ∈ N, f (v * r) = f v) → f ∈ ⨆ ν, T.eigenspace ν
  hom : ∀ j, ∀ f ∈ E j, ∀ μ, f ∈ T.maxGenEigenspace μ → (∀ (v : V) (y : F), f (v * y) = f v + f y) →
    (∀ r ∈ N, f r = 0) → ∃ a : Fin h → K, (∀ v : V, f v = ∑ i, a i * x i v) ∧ ∀ k, (w k : K) ≠ μ → a k = 0
  cst : ∀ j, ∀ f ∈ E j, (∀ (v : V) (y : F), f (v * y) = f y) → T f = 0

variable {V N : Subgroup F} {h : ℕ} {x : Fin h → V → K} {w : Fin h → ℕ} {u : Fin h}
  {T : End K (F → K)} {E : ℕ → Submodule K (F → K)} {L : Fin h → End K (F → K)}
  (S : jetOperatorSystem V N x w u T E L)
include S

theorem L_gen {j : ℕ} {f : F → K} (hf : f ∈ E j) {μ : K} (hg : f ∈ T.maxGenEigenspace μ) (i : Fin h) :
    L i f ∈ T.maxGenEigenspace (μ - w i) :=
  map_mem_maxGenEigenspace_sub T T (E j) (S.st j) (L i) _ (fun g hg => S.lei j g hg i) μ f hf hg

theorem direction_sub_smul_comm {j : ℕ} {f : F → K} (hf : f ∈ E j) (μ : K) (i : Fin h) :
    L i (T f - μ • f) = T (L i f) - (μ - w i) • L i f := by
  rw [map_sub, map_smul, S.lei j f hf i, sub_smul]; abel

theorem additive_of_directions_eq_zero {j : ℕ} {f : F → K} (hf : f ∈ E j) (h0 : ∀ i, L i f = 0) (v : V) (y : F) :
    f (v * y) = f v + f y := by
  have := S.tay j f hf y 0 (fun i v => by simp [h0]) v
  simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero] at this
  rw [← this]; ring

theorem moduleJet_B (j : ℕ) : ∀ f ∈ E j, ∀ μ, f ∈ T.maxGenEigenspace μ → (∀ k : ℕ, 1 ≤ k → k ≤ j → μ ≠ k) →
    ∀ v : V, ∀ r ∈ N, f (v * r) = f v := by
  induction j with
  | zero => intro f hf _ _ _ v r _; rw [S.zero f hf]; rfl
  | succ j ih =>
    intro f hf μ hg hk
    have h1 : ∀ v : V, ∀ r ∈ N, f (v * r) - f v = f r := fun v r hr => by
      have := S.tay _ f hf r 0 (fun i v => sub_eq_zero.2 (ih _ (S.low j f hf i) _ (L_gen S hf hg i)
        (fun k k1 kj e => hk (k + w i) (by omega) (by have := S.w1 i; omega)
          (by rw [Nat.cast_add, ← e]; ring)) v r hr)) v
      simpa using this
    intro v r hr
    have h2 := S.cusp _ f hf μ hg (by simpa using hk 1 le_rfl (by omega)) h1 r hr
    rw [← sub_eq_zero, h1 v r hr, h2]

variable [CharZero K]

theorem moduleJet_B0 {j : ℕ} {f : F → K} (hf : f ∈ E j) (hg : f ∈ T.maxGenEigenspace 0) : T f - (0 : K) • f = 0 :=
  sub_eq_zero.2 (eigenvector_of_genEigenvector_mem_iSup_eigenspace T 0 f hg (S.down j f hf (moduleJet_B S j f hf 0 hg fun k k1 _ e => by
    have : k = 0 := by exact_mod_cast e.symm
    omega)))

theorem moduleJet_W (j : ℕ) : ∀ f ∈ E j, ∀ μ, f ∈ T.maxGenEigenspace μ → (∀ k : ℕ, k ≤ j → μ ≠ k) → f = 0 := by
  induction j with
  | zero => intro f hf _ _ _; exact S.zero f hf
  | succ j ih =>
    intro f hf μ hg hk
    have hA := additive_of_directions_eq_zero S hf fun i => ih _ (S.low j f hf i) _ (L_gen S hf hg i)
      fun k kj e => hk (k + w i) (by have := S.w1 i; omega) (by rw [Nat.cast_add, ← e]; ring)
    have h1 : f 1 = 0 := by simpa using hA 1 1
    obtain ⟨a, ha, hw⟩ := S.hom _ f hf μ hg hA fun r hr => by
      simpa [h1] using moduleJet_B S _ f hf μ hg (fun k _ kj => hk k kj) 1 r hr
    have h2 : ∀ v : V, f v = 0 := fun v => by
      rw [ha]
      exact Finset.sum_eq_zero fun i _ => by
        rw [hw i (hk _ (by have := S.w1 i; omega)).symm, zero_mul]
    exact eq_zero_of_mem_maxGenEigenspace_of_ne₂ T f hg (c := 0) (by rw [S.cst _ f hf fun v y => by rw [hA, h2, zero_add], zero_smul])
      (by simpa using (hk 0 (by omega)).symm)

end AbsoluteGrothendieck.ClosedSurfaceGroupGalois.ModuleJets
