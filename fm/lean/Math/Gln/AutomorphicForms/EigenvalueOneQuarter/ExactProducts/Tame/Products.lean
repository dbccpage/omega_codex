import Gln.AutomorphicForms.EigenvalueOneQuarter.ExactProducts.Tame.Defs

open Gaussian Discrete Discrete.PartitionProfile Matrix ValuedModule MetricLattice PlaceModule
  RankModule NumberField IsDedekindDomain Products Filter Topology
open Fintype (card)
open scoped Kronecker NNReal

noncomputable section

namespace ExactProducts

variable {K V ι κ ρ : Type} [Field K] [NumberField K] [Fintype ι] [Fintype κ] [Fintype ρ]
  {L : V → Loc K}

section Blocks

variable {R J : Type} [CommRing R] [Fintype J] [DecidableEq J]

private theorem sum_block {β : Type*} [AddCommMonoid β] {m n : J → Type} [∀ j, Fintype (n j)]
    (M : ∀ j, Matrix (m j) (n j) R) (G : (Σ j, n j) → R → β) (zero : ∀ x, G x 0 = 0) (j a) :
    ∑ x, G x (blockDiagonal' M ⟨j, a⟩ x) = ∑ k, G ⟨j, k⟩ (M j a k) := by
  rw [Fintype.sum_sigma, Finset.sum_eq_single j]
  · simp only [blockDiagonal'_apply_eq]
  · intro j' _ ne
    exact Finset.sum_eq_zero fun k _ => by rw [blockDiagonal'_apply_ne _ _ _ ne.symm, zero]
  · simp

private abbrev piFormula {μ : J → Type} (e : (Σ j, μ j) ≃ ι) (w : ∀ j, PositivePrimitiveFormula R ProfileWithHeight (μ j)) :
    PositivePrimitiveFormula R ProfileWithHeight ι where
  Var := Σ j, (w j).Var
  Eqn := Σ j, (w j).Eqn
  label x := (w x.1).label x.2
  eqn := blockDiagonal' fun j => (w j).eqn
  out := (blockDiagonal' fun j => (w j).out).submatrix e.symm id
  onto a y := by
    choose x hx hy using fun j => (w j).onto (fun k => a ⟨j, k⟩) fun k => y (e ⟨j, k⟩)
    refine ⟨fun z => x z.1 z.2, funext fun ⟨j, k⟩ => ?_, funext fun i => ?_⟩
    · exact (sum_block (fun j => (w j).eqn)
        (fun z c => c * x z.1 z.2) (fun _ => zero_mul _) j k).trans
        (congrFun (hx j) k)
    · obtain ⟨⟨j, k⟩, rfl⟩ := e.surjective i
      simp only [mulVec, dotProduct, submatrix_apply, Equiv.symm_apply_apply, id]
      exact (sum_block (fun j => (w j).out)
        (fun z c => c * x z.1 z.2) (fun _ => zero_mul _) j k).trans
        (congrFun (hy j) k)

end Blocks

variable {J : Type} [Fintype J] {μ : J → Type} [∀ j, Fintype (μ j)] (e : (Σ j, μ j) ≃ ι)

omit [NumberField K] in
private theorem lat_piFormula [DecidableEq J] (L : Loc K) (w : ∀ j, PositivePrimitiveFormula (𝓞 K) ProfileWithHeight (μ j)) :
    lat L.hf (L.read (piFormula e w)) = Sub.pi e fun j => lat L.hf (L.read (w j)) := by
  have eqn (x : (Σ j, (w j).Var) → L.hf.place.Carrier) (j k) :
      (L.read (piFormula e w)).eqn.onTuples _ x ⟨j, k⟩ =
        (L.read (w j)).eqn.onTuples _ (fun a => x ⟨j, a⟩) k :=
    sum_block (fun j => (w j).eqn)
        (fun z c => L.σ c • x z) (fun _ => by simp) j k
  have out (x : (Σ j, (w j).Var) → L.hf.place.Carrier) (j k) :
      (L.read (piFormula e w)).out.onTuples _ x (e ⟨j, k⟩) =
        (L.read (w j)).out.onTuples _ (fun a => x ⟨j, a⟩) k := by
    simp only [onTuples_apply, map_apply, submatrix_apply, Equiv.symm_apply_apply, id]
    exact sum_block _ (fun z c => L.σ c • x z) (fun _ => by simp) j k
  ext y
  simp only [Sub.mem_pi, mem_lat, Sub.mem_box]
  constructor
  · rintro ⟨x, mem, zero, rfl⟩ j
    exact ⟨fun a => x ⟨j, a⟩, fun a => mem ⟨j, a⟩,
      funext fun k => (eqn x j k).symm.trans (congrFun zero ⟨j, k⟩),
      funext fun k => (out x j k).symm⟩
  · intro h
    choose x mem zero eq using h
    refine ⟨fun z => x z.1 z.2, fun z => mem z.1 z.2,
      funext fun ⟨j, k⟩ => (eqn _ j k).trans (congrFun (zero j) k), funext fun i => ?_⟩
    obtain ⟨⟨j, k⟩, rfl⟩ := e.surjective i
    exact (out _ j k).trans (congrFun (eq j) k)

private theorem continuous_subPi {O : Type} [CommRing O] {M : ValuedModule O} :
    Continuous (Sub.pi e : (∀ j, M.Sub (μ j)) → M.Sub ι) := by
  refine (LipschitzWith.of_dist_le' (K := card J) fun U W => ?_).continuous
  have le : dist (Sub.pi e U) (Sub.pi e W) ≤ ∑ i, dist (U i) (W i) := by
    simpa only [dist_eq_relVal_add_relVal, Finset.sum_add_distrib] using!
      add_le_add (relVal_pi_le _ U W) (relVal_pi_le _ W U)
  refine le.trans ((Finset.sum_le_sum fun i _ => dist_le_pi_dist U W i).trans_eq ?_)
  simp

theorem near_pi {J : Type} [Fintype J] {μ : J → Type} [∀ j, Fintype (μ j)] (e : (Σ j, μ j) ≃ ι)
    {C r : ℝ} {A : ∀ j, LatticeTuple L (μ j)} (hA : ∀ j, A j ∈ Near L C fun _ => r) :
    (fun v => Sub.pi e fun j => A j v) ∈ Near L (card J * C) fun _ => r := by
  classical
  have cont : Continuous fun (A : ∀ j, LatticeTuple L (μ j)) (v : V) => Sub.pi e fun j => A j v :=
    continuous_pi fun v => (continuous_subPi e).comp
      (continuous_pi fun j => (continuous_apply v).comp (continuous_apply j))
  refine map_mem_closure cont (mem_closure_pi.2 fun j (_ : j ∈ Set.univ) => hA j) fun B hB => ?_
  choose w hc hr eq using fun j => hB j (Set.mem_univ j)
  have norm {m : J → Type} (M : ∀ j, Matrix (m j) (w j).Var (𝓞 K)) (j k) :
      (blockDiagonal' M).rowNorm ⟨j, k⟩ = (M j).rowNorm k :=
    sum_block M (fun _ c => house (c : K)) (fun _ => by simp [house]) j k
  refine ⟨piFormula e w, ?_, fun i => ?_, fun v => ?_⟩
  · have sum : cost (piFormula e w) = ∑ j, cost (w j) := by
      simp only [cost, hadamardSize, Finset.sum_add_distrib, Fintype.card_sigma, Nat.cast_sum,
        Fintype.sum_sigma, norm]
    rw [sum]
    exact (Finset.sum_le_sum fun j _ => hc j).trans_eq (by simp)
  · obtain ⟨⟨j, k⟩, rfl⟩ := e.surjective i
    refine le_of_eq_of_le (Eq.trans ?_ (norm (fun j => (w j).out) j k)) (hr j k)
    simp only [rowNorm, submatrix_apply, Equiv.symm_apply_apply, id]
  · rw [lat_piFormula]
    exact congrArg _ (funext fun j => eq j v)

end ExactProducts
