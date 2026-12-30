import Gln.ArtinConjecture.GaloisFields.Analysis.RelativeWhitneyForms.SimplexIntegrals
import Gln.ArtinConjecture.GaloisFields.HomologicalAlgebra.ListCochains.PrismIdentity
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000
open NumberField Matrix
open scoped Classical ComplexOrder
noncomputable section
namespace ArtinGaloisProofs.RelativeWhitneyForms
open ArtinGalois.Z
open ArtinGalois.GaussianPrismHomotopy (sk pr)
open ArtinGaloisProofs.WhitneyFormSplit (fs_pi)
variable {K : Type} [Field K] [NumberField K] {N : ℕ} {X : Setup K N} {ε t : ℝ} (D : Dat X ε t) {n : ℕ}

def cl (m l : ℕ) : Fin (m + 1) := ⟨min l m, by omega⟩

def Dat.mix (a : FiniteAdelicGeneralLinear₂ K N) (b : ℕ) {m : ℕ} (g : ℕ → X.H) (i : Fin (m + 1) → PartitionOfUnityIndex K N) (k : ℕ) : X.H :=
  if k < b then g k else D.p (i (cl m (k - b))) a

def Dat.Psi (F : X.VertexCochain n) (a : FiniteAdelicGeneralLinear₂ K N) (b m : ℕ) (g : ℕ → X.H) : X.δ → ℂ :=
  ∑ᶠ i : Fin (m + 1) → PartitionOfUnityIndex K N, D.J a (fun k => g (b + k.val)) i • F a fun k => D.mix a b g i k.val

def Dat.Phi (F : X.VertexCochain n) (a : FiniteAdelicGeneralLinear₂ K N) (b : ℕ) (g : ℕ → X.H) : X.δ → ℂ :=
  if b ≤ n then D.Psi F a b (n - b) g else F a fun k => g k.val

def Dat.B (F : X.VertexCochain n) (a : FiniteAdelicGeneralLinear₂ K N) (g : ℕ → X.H) : X.δ → ℂ :=
  ∑ i ∈ Finset.range n, (-1 : ℂ) ^ i • D.Phi F a (i + 1) (pr i g g)

theorem Dat.Psi_fin (F : X.VertexCochain n) (a : FiniteAdelicGeneralLinear₂ K N) (b m : ℕ) (g : ℕ → X.H) {S : Finset (PartitionOfUnityIndex K N)} {C : Set X.H}
    (hS : D.Fits a S C) (hC : convexHull ℝ (Set.range fun k : Fin (m + 1) => g (b + k.val)) ⊆ C) :
    D.Psi F a b m g = ∑ i : Fin (m + 1) → S, D.J a (fun k => g (b + k.val)) (fun k => (i k : PartitionOfUnityIndex K N)) •
      F a fun k => D.mix a b g (fun l => (i l : PartitionOfUnityIndex K N)) k.val :=
  fs_pi S _ fun i hi k => D.J_mem hS hC (left_ne_zero_of_smul hi) k

theorem prism_apply_self (i : ℕ) (g : ℕ → X.H) (k : ℕ) : pr i g g k = g (if k ≤ i then k else k - 1) := by
  unfold ArtinGalois.GaussianPrismHomotopy.pr
  split_ifs <;> rfl

theorem Dat.Phi_congr (F : X.VertexCochain n) (a : FiniteAdelicGeneralLinear₂ K N) (b : ℕ) {g g' : ℕ → X.H} (h : ∀ k ≤ n, g k = g' k) :
    D.Phi F a b g = D.Phi F a b g' := by
  unfold Dat.Phi
  split_ifs with hb
  · unfold Dat.Psi
    refine finsum_congr fun i => ?_
    congr 1
    · congr 1; funext k; exact h _ (by omega)
    · congr 1; funext k
      unfold Dat.mix
      split_ifs <;> first | rfl | exact h _ (by omega)
  · congr 1; funext k; exact h _ (by omega)

theorem Dat.B_congr (F : X.VertexCochain n) (a : FiniteAdelicGeneralLinear₂ K N) {g g' : ℕ → X.H} (h : ∀ k < n, g k = g' k) :
    D.B F a g = D.B F a g' := by
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Finset.mem_range] at hi
  rw [D.Phi_congr F a (i + 1) fun k hk => ?_]
  rw [prism_apply_self, prism_apply_self]
  exact h _ (by split_ifs <;> omega)

theorem sk_val {m : ℕ} (j : Fin (m + 1)) (k : Fin m) : (j.succAbove k).val = sk j.val k.val := by
  unfold ArtinGalois.GaussianPrismHomotopy.sk Fin.succAbove
  split_ifs <;> simp_all [Fin.lt_def]

theorem sign_eq {M : Type} [AddCommGroup M] [Module ℝ M] [Module ℂ M] (k : ℕ) (m : M) :
    (-1 : ℂ) ^ k • m = (-1 : ℝ) ^ k • m := (neg_one_smul k m).symm

theorem Dat.mixedCochain_cocycle_identity {c : ℝ} {F : X.VertexCochain n} (hF : ArtinGalois.Z4CPO.RelCo X c F) (a : FiniteAdelicGeneralLinear₂ K N) {b : ℕ} (hb1 : 1 ≤ b)
    (hb2 : b ≤ n + 1) (g : ℕ → X.H) (hg : ∀ k ≤ n + 1, g k ∈ X.cone) :
    ∑ j ∈ Finset.range (n + 2), (-1 : ℂ) ^ j • D.Phi F a (if j < b then b - 1 else b) (g ∘ sk j) = 0 := by
  obtain ⟨m, hm⟩ : ∃ m, n + 1 = b + m := ⟨n + 1 - b, by omega⟩
  set C := convexHull ℝ (Set.range fun k : Fin (n + 2) => g k.val) with hCdef
  obtain ⟨S, hS⟩ := D.fits a ((Set.finite_range _).isCompact_convexHull ℝ)
    (convexHull_min (Set.range_subset_iff.2 fun k : Fin (n + 2) => hg k.val (by omega)) (ArtinGaloisProofs.CapProductCycle.cone_convex X))
  have hsub : ∀ {l : ℕ} (y : Fin l → X.H), (∀ k, ∃ j ≤ n + 1, y k = g j) → convexHull ℝ (Set.range y) ⊆ C :=
    fun y h => convexHull_mono (Set.range_subset_iff.2 fun k => by
      obtain ⟨j, hj, e⟩ := h k; exact ⟨⟨j, by omega⟩, e.symm⟩)
  set y : Fin (m + 1) → X.H := fun k => g (b + k.val) with hy
  let z : (Fin (m + 1) → S) → Fin (n + 2) → X.H := fun i k => D.mix a b g (fun l => (i l : PartitionOfUnityIndex K N)) k.val
  let G : (Fin (m + 1) → S) → ℕ → X.δ → ℂ := fun i j =>
    F a fun k : Fin (n + 1) => D.mix a b g (fun l => (i l : PartitionOfUnityIndex K N)) (sk j k.val)
  let A : ℕ → X.δ → ℂ := fun j => ∑ i : Fin (m + 1) → S, D.J a y (fun l => (i l : PartitionOfUnityIndex K N)) • G i j
  have hA : ∑ j ∈ Finset.range (n + 2), (-1 : ℂ) ^ j • A j = 0 := by
    simp only [A, Finset.smul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun i _ => ?_
    simp only [smul_comm ((-1 : ℂ) ^ (_ : ℕ)), ← Finset.smul_sum]
    rw [Finset.sum_range (fun j => (-1 : ℂ) ^ j • G i j)]
    have hz : ∀ k, z i k ∈ X.cone := fun k => by
      simp only [z, Dat.mix]
      split_ifs <;> first | exact D.P.pcone _ a | exact hg _ (by omega)
    have := hF.relativeCocycle a (z i) hz
    rw [show (∑ j : Fin (n + 2), (-1 : ℂ) ^ j.val • G i j.val) =
      ∑ j : Fin (n + 2), (-1 : ℂ) ^ j.val • F a (z i ∘ j.succAbove) from Finset.sum_congr rfl fun j _ => by
        congr 1; simp only [G, z]; congr 1; funext k; simp [sk_val], this, smul_zero]
  have h1 : ∀ j < b, D.Phi F a (if j < b then b - 1 else b) (g ∘ sk j) = A j := fun j hj => by
    rw [if_pos hj, Dat.Phi, if_pos (by omega), show n - (b - 1) = m by omega]
    have ey : (fun k : Fin (m + 1) => (g ∘ sk j) (b - 1 + k.val)) = y := by
      funext k; simp only [hy, Function.comp, ArtinGalois.GaussianPrismHomotopy.sk]; rw [if_neg (by omega)]; congr 1; omega
    rw [D.Psi_fin F a _ m _ hS (by rw [ey]; exact hsub y fun k => ⟨b + k.val, by omega, rfl⟩), ey]
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 2
    funext k
    simp only [Dat.mix, Function.comp, ArtinGalois.GaussianPrismHomotopy.sk]
    split_ifs <;> first | rfl | omega | (congr 3; apply Fin.ext; simp only [cl]; omega)
  rw [show n + 2 = b + (m + 1) by omega, Finset.sum_range_add] at hA ⊢
  rw [Finset.sum_congr rfl fun j hj => by rw [h1 j (Finset.mem_range.1 hj)]]
  refine (congrArg _ ?_).trans hA
  cases m with
  | zero =>
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, add_zero, if_neg (lt_irrefl b)]
    congr 1
    rw [Dat.Phi, if_neg (by omega)]
    simp only [A]
    have hgF : ∀ i : Fin 1 → S, G i b = F a fun k => (g ∘ sk b) k.val := fun i => by
      simp only [G]
      congr 1; funext k
      have e : sk b k.val = k.val := by unfold ArtinGalois.GaussianPrismHomotopy.sk; rw [if_pos]; omega
      simp only [Dat.mix, Function.comp, e]
      rw [if_pos]; omega
    simp only [hgF, ← Finset.sum_smul]
    rw [D.J0_sum a (hg _ (by omega)) hS (hsub y fun k => ⟨b + k.val, by omega, rfl⟩), one_smul]
  | succ m =>
    let c' : (Fin (m + 1) → S) → X.δ → ℂ := fun i => F a fun k : Fin (n + 1) => D.mix a b g (fun l => (i l : PartitionOfUnityIndex K N)) k.val
    have hG : ∀ (i : Fin (m + 2) → S) (k' : Fin (m + 2)), G i (b + k'.val) = c' (fun l => i (k'.succAbove l)) := by
      intro i k'
      simp only [G, c']
      congr 1; funext k
      simp only [Dat.mix, ArtinGalois.GaussianPrismHomotopy.sk]
      split_ifs <;> first | rfl | omega |
        (congr 3; apply Fin.ext; rw [sk_val]; simp only [cl, ArtinGalois.GaussianPrismHomotopy.sk, min_def]; split_ifs <;> omega)
    have hT : ∀ k' : Fin (m + 2), D.Phi F a (if b + k'.val < b then b - 1 else b) (g ∘ sk (b + k'.val)) =
        ∑ i : Fin (m + 1) → S, D.J a (fun l => y (k'.succAbove l)) (fun l => (i l : PartitionOfUnityIndex K N)) • c' i := fun k' => by
      rw [if_neg (by omega), Dat.Phi, if_pos (by omega), show n - b = m by omega]
      have ey : (fun l : Fin (m + 1) => (g ∘ sk (b + k'.val)) (b + l.val)) = fun l => y (k'.succAbove l) := by
        funext l; simp only [hy, Function.comp, sk_val, ArtinGalois.GaussianPrismHomotopy.sk]; congr 1; split_ifs <;> omega
      rw [D.Psi_fin F a _ m _ hS (by rw [ey]; exact hsub _ fun l => ⟨b + (k'.succAbove l).val, by omega, rfl⟩), ey]
      refine Finset.sum_congr rfl fun i _ => ?_
      congr 2
      funext k
      simp only [Dat.mix, Function.comp, ArtinGalois.GaussianPrismHomotopy.sk]
      split_ifs <;> first | rfl | omega
    have e : ∀ f : ℕ → X.δ → ℂ, ∑ x ∈ Finset.range (m + 1 + 1), (-1 : ℂ) ^ (b + x) • f (b + x) =
        (-1 : ℂ) ^ b • ∑ x : Fin (m + 2), (-1 : ℝ) ^ x.val • f (b + x.val) := fun f => by
      rw [Finset.sum_range, Finset.smul_sum]
      exact Finset.sum_congr rfl fun x _ => by rw [pow_add, mul_smul, sign_eq x.val]
    rw [e fun j => A j]
    rw [e fun j => D.Phi F a (if j < b then b - 1 else b) (g ∘ sk j)]
    congr 1
    simp only [hT, A, hG, Finset.smul_sum]
    rw [Finset.sum_comm]
    simp only [smul_smul, ← Finset.sum_smul]
    simp only [D.chain a (y := y) (fun k => hg _ (by omega)) hS (hsub y fun k => ⟨b + k.val, by omega, rfl⟩)]
    rw [ArtinGaloisProofs.WhitneyFormSplit.alg (fun i : Fin (m + 2) → S => D.J a y fun l => (i l : PartitionOfUnityIndex K N)) c', Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun k _ => by rw [smul_smul, mul_comm]

end ArtinGaloisProofs.RelativeWhitneyForms
