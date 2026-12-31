import Gln.ArtinConjecture.GaloisFields.Analysis.RelativeWhitneyForms.FormOfCochain
import Gln.ArtinConjecture.GaloisFields.Analysis.WhitneyForms.KernelChainMap
import Gln.ArtinConjecture.GaloisFields.Topology.CapProduct.CycleGeometry
set_option autoImplicit false
set_option linter.unusedSectionVars false
open NumberField Matrix MeasureTheory Topology
open scoped Classical ContDiff ComplexOrder
noncomputable section
namespace ArtinGaloisProofs.RelativeWhitneyForms
open ArtinGalois.Z
open ArtinGaloisProofs.WhitneyFormSplit (simplexPoint_eq_pt hull_cone simplexIntegral_eq_zero fs_pi fs_one coe_insertNth)
variable {K : Type} [Field K] [NumberField K] {N : ℕ} {X : Setup K N} {ε t : ℝ} (D : Dat X ε t)

def Dat.J (a : FiniteAdelicGeneralLinear₂ K N) {n : ℕ} (y : Fin (n + 1) → X.H) (i : Fin (n + 1) → PartitionOfUnityIndex K N) : ℝ := ArtinGalois.StokesWedgeAlexanderWhitney.gI (D.W a n i) y

def Dat.Fits (a : FiniteAdelicGeneralLinear₂ K N) (S : Finset (PartitionOfUnityIndex K N)) (C : Set X.H) : Prop :=
  ∀ m i, ∀ z ∈ C, D.W a m i z ≠ 0 → ∀ k, i k ∈ S

theorem Dat.fits (a : FiniteAdelicGeneralLinear₂ K N) {C : Set X.H} (hC : IsCompact C) (hCc : C ⊆ X.cone) : ∃ S, D.Fits a S C :=
  ArtinGaloisProofs.WhitneyFormSplit.cpt_fin (D.supp a) (ArtinGaloisProofs.StabilizerFiniteness.cone_open X) (fun x hx => D.P.locfin x hx a) hC hCc

theorem Dat.exists_mem_convexHull_ne_zero_of_J_ne_zero (a : FiniteAdelicGeneralLinear₂ K N) {n : ℕ} {y : Fin (n + 1) → X.H} {i : Fin (n + 1) → PartitionOfUnityIndex K N} (h : D.J a y i ≠ 0) :
    ∃ x ∈ convexHull ℝ (Set.range y), D.W a n i x ≠ 0 := by
  by_contra hne
  push Not at hne
  exact h (simplexIntegral_eq_zero fun τ hτ => hne _ (ArtinGaloisProofs.StokesNonClosed.simplexPoint_mem_convexHull hτ))

theorem Dat.J_mem {a : FiniteAdelicGeneralLinear₂ K N} {S : Finset (PartitionOfUnityIndex K N)} {C : Set X.H} (hS : D.Fits a S C) {n : ℕ}
    {y : Fin (n + 1) → X.H} (hC : convexHull ℝ (Set.range y) ⊆ C) {i : Fin (n + 1) → PartitionOfUnityIndex K N} (h : D.J a y i ≠ 0)
    (k : Fin (n + 1)) : i k ∈ S := by
  obtain ⟨x, hx, hne⟩ := D.exists_mem_convexHull_ne_zero_of_J_ne_zero a h
  exact hS n i x (hC hx) hne k

theorem Dat.integ (a : FiniteAdelicGeneralLinear₂ K N) {n : ℕ} (i : Fin (n + 1) → PartitionOfUnityIndex K N) {y : Fin (n + 1) → X.H}
    (hy : ∀ k, y k ∈ X.cone) (u : Fin n → X.H) :
    IntegrableOn (fun τ => D.W a n i (X.pt y τ) u) (Setup.simp n) :=
  ((continuous_eval_const u).comp_continuousOn ((D.smooth a n i).continuousOn.comp
    (ArtinGaloisProofs.DeRhamCocycleStokes.pt_cont X y).continuousOn fun _ ht => ArtinGaloisProofs.DeRhamCocycleStokes.pt_mem X hy ht)).integrableOn_compact
      (ArtinGaloisProofs.DeRhamCocycleStokes.simp_compact n)

theorem Dat.J0 (a : FiniteAdelicGeneralLinear₂ K N) (i : Fin 1 → PartitionOfUnityIndex K N) {y : Fin 1 → X.H} (hy : y 0 ∈ X.cone) :
    D.J a y i = D.φ (i 0) (y 0) a := by
  unfold Dat.J ArtinGalois.StokesWedgeAlexanderWhitney.gI
  have h0 : ∀ τ : Fin 0 → ℝ, ArtinGalois.StokesWedgeAlexanderWhitney.associatedPoint y τ = y 0 := fun τ => by simp [ArtinGalois.StokesWedgeAlexanderWhitney.associatedPoint]
  rw [setIntegral_congr_fun (ArtinGaloisProofs.DeRhamCocycleStokes.simp_meas 0) fun τ _ => by rw [h0, Dat.W, D.deg0 a i (y 0) hy]]
  rw [setIntegral_const]
  have hu : Setup.simp 0 = Set.univ := by ext τ; simp [Setup.simp]
  simp [hu, Measure.real, MeasureTheory.volume_pi]

theorem Dat.J0_sum (a : FiniteAdelicGeneralLinear₂ K N) {y : Fin 1 → X.H} (hy : y 0 ∈ X.cone) {S : Finset (PartitionOfUnityIndex K N)} {C : Set X.H}
    (hS : D.Fits a S C) (hC : convexHull ℝ (Set.range y) ⊆ C) :
    ∑ i : Fin 1 → S, D.J a y (fun k => (i k : PartitionOfUnityIndex K N)) = 1 := by
  rw [← Fintype.sum_equiv (Equiv.funUnique (Fin 1) S).symm (fun j : S => D.φ (j : PartitionOfUnityIndex K N) (y 0) a) _ fun j => by
    rw [D.J0 a _ hy]; rfl]
  rw [← fs_one S (fun j => D.φ j (y 0) a) fun j hj => ?_, D.P.sum _ hy a]
  exact D.J_mem hS hC (i := fun _ => j) (by rw [D.J0 a _ hy]; exact hj) 0

theorem Dat.chain (a : FiniteAdelicGeneralLinear₂ K N) {m : ℕ} {y : Fin (m + 2) → X.H} (hy : ∀ k, y k ∈ X.cone) {S : Finset (PartitionOfUnityIndex K N)}
    {C : Set X.H} (hS : D.Fits a S C) (hC : convexHull ℝ (Set.range y) ⊆ C) (i : Fin (m + 1) → S) :
    ∑ k : Fin (m + 2), (-1 : ℝ) ^ k.val * D.J a (fun l => y (k.succAbove l)) (fun l => (i l : PartitionOfUnityIndex K N)) =
      ∑ g : S, ∑ k : Fin (m + 2), (-1 : ℝ) ^ k.val *
        D.J a y (fun l => ((Fin.insertNth (α := fun _ => S) k g i l : S) : PartitionOfUnityIndex K N)) := by
  have h1 := ArtinGalois.StokesWedgeAlexanderWhitney.stokesStraightSimplex_holds X.H ℝ X.cone m (D.W a m fun l => (i l : PartitionOfUnityIndex K N)) (ArtinGaloisProofs.StabilizerFiniteness.cone_open X)
    ((D.smooth a m _).of_le (by simp)) y (hull_cone hy)
  simp only [smul_eq_mul] at h1
  refine (Eq.trans (by rfl) h1).trans ?_
  simp only [Dat.J, coe_insertNth]
  unfold ArtinGalois.StokesWedgeAlexanderWhitney.gI
  simp only [simplexPoint_eq_pt]
  have hi : ∀ τ ∈ Setup.simp (m + 1), extDeriv (D.W a m fun l => (i l : PartitionOfUnityIndex K N)) (X.pt y τ) (fun l => y l.succ - y 0) =
      ∑ g : S, ∑ k : Fin (m + 2), (-1 : ℝ) ^ k.val *
        D.W a (m + 1) (Fin.insertNth k (g : PartitionOfUnityIndex K N) fun l => (i l : PartitionOfUnityIndex K N)) (X.pt y τ) (fun l => y l.succ - y 0) := by
    intro τ hτ
    unfold Dat.W
    rw [D.d a m _ _ (ArtinGaloisProofs.DeRhamCocycleStokes.pt_mem X hy hτ)]
    exact fs_one S _ fun g hg => by
      obtain ⟨k, -, hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero hg
      have h := hS _ (Fin.insertNth k g fun l => (i l : PartitionOfUnityIndex K N)) (X.pt y τ)
        (by rw [← simplexPoint_eq_pt]; exact hC (ArtinGaloisProofs.StokesNonClosed.simplexPoint_mem_convexHull hτ)) (fun h0 => hk (by
          have h0' := congrArg (fun f => f (fun l => y l.succ - y 0)) h0
          simp only [Dat.W] at h0'
          simp [h0'])) k
      simpa using h
  rw [setIntegral_congr_fun (ArtinGaloisProofs.DeRhamCocycleStokes.simp_meas (m + 1)) hi,
    integral_finsetSum _ fun g _ => integrable_finsetSum _ fun k _ => (D.integ a _ hy _).const_mul _]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [integral_finsetSum _ fun k _ => (D.integ a _ hy _).const_mul _]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [integral_const_mul]

theorem Dat.J_act (γ : GL (Fin N) K) (a : FiniteAdelicGeneralLinear₂ K N) {u : FiniteAdelicGeneralLinear₂ K N} (hu : u ∈ X.U) {n : ℕ} (i : Fin (n + 1) → PartitionOfUnityIndex K N)
    {y : Fin (n + 1) → X.H} (hy : ∀ k, y k ∈ X.cone) :
    D.J (iK K N γ * a * u) (fun k => X.act γ (y k)) (shiftTuple γ n i) = D.J a y i := by
  unfold Dat.J ArtinGalois.StokesWedgeAlexanderWhitney.gI
  refine setIntegral_congr_fun (ArtinGaloisProofs.DeRhamCocycleStokes.simp_meas n) fun τ hτ => ?_
  have e1 : X.pt (fun k => X.act γ (y k)) τ = X.act γ (X.pt y τ) := ArtinGaloisProofs.CapProductCycle.pt_act X γ y τ
  have e2 : (fun k : Fin n => X.act γ (y k.succ) - X.act γ (y 0)) = fun k => X.act γ (y k.succ - y 0) := by
    funext k
    exact (map_sub (ArtinGaloisProofs.WhitneyFormSplit.hermitianActionCLM X γ) _ _).symm
  rw [simplexPoint_eq_pt, simplexPoint_eq_pt, e1, e2]
  exact D.W_act γ a hu i (ArtinGaloisProofs.DeRhamCocycleStokes.pt_mem X hy hτ) _

theorem Dat.dRv_eta (a : FiniteAdelicGeneralLinear₂ K N) {n : ℕ} (F : X.VertexCochain n) {y : Fin (n + 1) → X.H} (hy : ∀ k, y k ∈ X.cone)
    {S : Finset (PartitionOfUnityIndex K N)} {C : Set X.H} (hS : D.Fits a S C) (hC : convexHull ℝ (Set.range y) ⊆ C) :
    X.straightSimplexDeRhamMap (D.eta F) a y = ∑ i : Fin (n + 1) → S, D.J a y (fun k => (i k : PartitionOfUnityIndex K N)) • F a fun k => D.p (i k) a := by
  unfold Setup.straightSimplexDeRhamMap
  rw [setIntegral_congr_fun (ArtinGaloisProofs.DeRhamCocycleStokes.simp_meas n) fun τ hτ =>
    (D.eta_apply F a (ArtinGaloisProofs.DeRhamCocycleStokes.pt_mem X hy hτ) _).trans (fs_pi S _ fun i hi k =>
      hS n i (X.pt y τ) (by rw [← simplexPoint_eq_pt]; exact hC (ArtinGaloisProofs.StokesNonClosed.simplexPoint_mem_convexHull hτ)) (fun h0 => hi (by rw [h0]; simp)) k)]
  rw [integral_finsetSum _ fun i _ => (D.integ a _ hy _).smul_const _]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_smul_const]
  rfl

end ArtinGaloisProofs.RelativeWhitneyForms
