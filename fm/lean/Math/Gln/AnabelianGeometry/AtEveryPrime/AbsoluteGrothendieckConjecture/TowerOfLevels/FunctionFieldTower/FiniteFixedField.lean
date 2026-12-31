import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowerOfLevels.FunctionFieldTower.FiniteFixedField
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowerOfLevels.FunctionFieldTower.Action


namespace AbsoluteGrothendieck.LevelTower.To
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.L0
  AbsoluteGrothendieck.CrossedProductTowers Filter Topology Matrix

noncomputable section
variable {p : ℕ} [Fact p.Prime]
open AbsoluteGrothendieck.LevelTower.Dc AbsoluteGrothendieck.LevelTower.Nl
variable {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X} (Φ : FamAtEveryPrime A) {K : Type} [Field K] [Algebra (Qb p) K] (f : ∀ l, Φ.J l → K)
  (hf : IntermediateField.adjoin (Qb p) {u : K | ∃ l j, u = f l j} = ⊤)
include hf

theorem to_max_atEveryPrime {v : X.F} (hv : v ∈ Φ.V 0) (t g : K →+* Φ.C 0) (ht : Φ.IsOverPadicAlgClosure t) (hg : Φ.IsOverPadicAlgClosure g)
    (h : ∀ l, Φ.nF l v (fun j => g (f l j)) = fun j => t (f l j)) :
    ∃ h : SemidirectProduct.inl v ∈ to_E_atEveryPrime Φ f, ∀ u, g u = t (to_act_atEveryPrime Φ f hf ⟨_, h⟩ u) := by
  have hv0 := (inl_mem_E0_iff_mem_levelSubgroup_zero₂_atEveryPrime Φ.toScAtEveryPrime v).2 hv
  obtain ⟨α, h1, h2⟩ := to_mk_atEveryPrime Φ f hf (algebraMap (Qb p) (Φ.C 0)) hv0 t g ht
    ⟨hg, fun l => (nv_eq_algebraic_matrix_action₂_atEveryPrime Φ l hv0 _).symm.trans (h l)⟩
  refine ⟨⟨hv0, α, h1⟩, fun u => (h2 u).trans (congrArg t ?_)⟩
  exact DFunLike.congr_fun (to_uniq_atEveryPrime Φ f hf hv0 h1 (to_act_rel_atEveryPrime Φ f hf ⟨_, hv0, α, h1⟩)) u

theorem nv_embedding_act_eq_atEveryPrime (t : K →+* Φ.C 0) (ht : Φ.IsOverPadicAlgClosure t) (e : to_E_atEveryPrime Φ f) (l : ℕ) :
    Φ.nv l e (fun j => t (to_act_atEveryPrime Φ f hf e (f l j))) = fun j => t (f l j) := by
  funext j
  rw [nv_eq_algebraic_matrix_action₂_atEveryPrime Φ l e.2.1, ← congrFun ((to_act_rel_atEveryPrime Φ f hf e).2 l) j]
  exact (to_v_map_atEveryPrime Φ (algebraMap (Qb p) K) (algebraMap (Qb p) (Φ.C 0)) t (RingHom.id _) ht _ _ j).symm
variable [Algebra (RatFunc (Qb p)) K] [IsScalarTower (Qb p) (RatFunc (Qb p)) K] {j0 : Φ.J 0}
  (hx : algebraMap (RatFunc (Qb p)) K RatFunc.X = f 0 j0)
include hx

theorem towerAct_algebraMap_ratFunc_atEveryPrime (e : to_E_atEveryPrime Φ f) (he : (e : ArithSemidirectProduct₂AtEveryPrime A).right = 1) (r : RatFunc (Qb p)) :
    to_act_atEveryPrime Φ f hf e (algebraMap (RatFunc (Qb p)) K r) = algebraMap (RatFunc (Qb p)) K r := by
  have h1 : ∀ q : Polynomial (Qb p), to_act_atEveryPrime Φ f hf e (algebraMap (RatFunc (Qb p)) K (algebraMap _ _ q)) =
      algebraMap (RatFunc (Qb p)) K (algebraMap _ _ q) := fun q => by
    induction q using Polynomial.induction_on with
    | C s =>
      rw [RatFunc.algebraMap_C, ← RatFunc.algebraMap_eq_C, ← IsScalarTower.algebraMap_apply]
      refine ((to_act_rel_atEveryPrime Φ f hf e).1 s).trans ?_
      rw [glAtEveryPrime, he]
      rfl
    | add a b ha hb => simp only [map_add, ha, hb]
    | monomial n s h =>
      rw [pow_succ, ← mul_assoc, map_mul, map_mul, map_mul, h, RatFunc.algebraMap_X, hx,
        to_act_f_atEveryPrime Φ f hf e 0 (Φ.N_zero _ e.2.1)]
  rw [← RatFunc.num_div_denom r, map_div₀, map_div₀, h1, h1]

theorem to_fin_atEveryPrime (hyy : LimitPointPropertiesAtEveryPrime p) (hcnt : OrbitCountBoundAtEveryPrime p) (hG : G0AtEveryPrime X) {a : Φ.J 0} (τ : K →+* Φ.C 0)
    (hτ : Φ.IsOverPadicAlgClosure τ) (hch : Φ.Chain a fun l j => τ (f l j)) [Algebra.IsAlgebraic (RatFunc (Qb p)) K] :
    ∃ B : Finset K, ∀ z : K, (∀ e : to_E_atEveryPrime Φ f, (e : ArithSemidirectProduct₂AtEveryPrime A).right = 1 → to_act_atEveryPrime Φ f hf e z = z) →
      z ∈ Submodule.span (RatFunc (Qb p)) (B : Set K) := by
  classical
  let L0 : IntermediateField (RatFunc (Qb p)) K := IntermediateField.adjoin _ (Set.range (f 0))
  haveI : FiniteDimensional (RatFunc (Qb p)) L0 :=
    IntermediateField.finiteDimensional_adjoin fun x _ => (Algebra.IsAlgebraic.isAlgebraic x).isIntegral
  have hL0 : ∀ e : to_E_atEveryPrime Φ f, (e : ArithSemidirectProduct₂AtEveryPrime A).right = 1 → ∀ z ∈ L0, to_act_atEveryPrime Φ f hf e z = z := fun e he z hz => by
    induction hz using IntermediateField.adjoin_induction with
    | mem x hx => obtain ⟨j, rfl⟩ := hx; exact to_act_f_atEveryPrime Φ f hf e 0 (Φ.N_zero _ e.2.1) j
    | algebraMap x => exact towerAct_algebraMap_ratFunc_atEveryPrime Φ f hf hx e he x
    | add x y _ _ a b => rw [map_add, a, b]
    | inv x _ a => rw [map_inv₀, a]
    | mul x y _ _ a b => rw [map_mul, a, b]
  let L : IntermediateField L0 K :=
    { carrier := {z | ∀ e : to_E_atEveryPrime Φ f, (e : ArithSemidirectProduct₂AtEveryPrime A).right = 1 → to_act_atEveryPrime Φ f hf e z = z}
      mul_mem' := fun a b e he => by rw [map_mul, a e he, b e he]
      add_mem' := fun a b e he => by rw [map_add, a e he, b e he]
      algebraMap_mem' := fun r e he => hL0 e he r r.2
      inv_mem' := fun z a e he => by rw [map_inv₀, a e he] }
  letI : Algebra L0 (Φ.C 0) := (τ.comp (algebraMap L0 K)).toAlgebra
  haveI : CharZero L0 := (τ.comp (algebraMap L0 K)).charZero
  haveI : Algebra.IsAlgebraic L0 K := Algebra.IsAlgebraic.tower_top (K := RatFunc (Qb p)) L0
  have hι : ∀ m j, f m (Φ.ι0 m j) = f 0 j := fun m j => τ.injective (by
    induction m with
    | zero => rfl
    | succ m ih => exact ((hch m).2 _).trans ih)
  haveI : FiniteDimensional L0 L := to_fd (Ω := Φ.C 0) L (Φ.M 0).R fun ψ => by
    have h0 : ∀ i, ∀ z ∈ L0, ψ i z = τ z := fun i z hz => (ψ i).commutes ⟨z, hz⟩
    have hQ : ∀ i, Φ.IsOverPadicAlgClosure (ψ i : K →+* Φ.C 0) := fun i s => (h0 i _ (by
      rw [IsScalarTower.algebraMap_apply (Qb p) (RatFunc (Qb p)) K]
      exact L0.algebraMap_mem _)).trans (hτ s)
    have hy : ∀ i, Φ.Chain a fun m j => ψ i (f m j) := fun i m => by
      have h1 := (hyy X A hG Φ a m).2 _ (hch m).1
      refine ⟨?_, fun j => congrArg (ψ i) (τ.injective ((hch m).2 j))⟩
      have h2 := h1.1 1 (one_mem _) K (f m) τ (ψ i) hτ (fun _ => rfl) (hQ i) (by
        refine Eq.trans (Finset.sum_congr rfl fun j _ => ?_) h1.2.2.2.2.1
        exact congrArg _ (h0 i _ (IntermediateField.subset_adjoin _ _ ⟨j, (hι m j).symm⟩)))
      rwa [nv_eq_algebraic_matrix_action₂_atEveryPrime Φ m (one_mem _), to_N_one_atEveryPrime Φ m (one_mem _) (levelMatrix_inl_eq_one₆_atEveryPrime _ m (one_mem _)), to_v_one_atEveryPrime] at h2
    by_contra hc
    refine absurd ((hcnt X A hG Φ a).2.1 0 _ _ hy fun i j v hv h => ?_) (lt_irrefl _)
    obtain ⟨h1, h2⟩ := to_max_atEveryPrime Φ f hf hv (ψ j) (ψ i) (hQ j) (hQ i) fun m => (h m).symm
    by_contra hne
    exact hc ⟨i, j, hne, fun z hz => (h2 z).trans (congrArg (ψ j) (hz ⟨_, h1⟩ rfl))⟩
  haveI : Module.Finite (RatFunc (Qb p)) L := Module.Finite.trans L0 L
  obtain ⟨S, hS⟩ := Module.Finite.fg_top (R := RatFunc (Qb p)) (M := L)
  refine ⟨S.image Subtype.val, fun z hz => ?_⟩
  rw [Finset.coe_image]
  exact Submodule.apply_mem_span_image_of_mem_span (L.val.toLinearMap.restrictScalars (RatFunc (Qb p)))
    (x := ⟨z, hz⟩) (hS ▸ Submodule.mem_top)

end

end AbsoluteGrothendieck.LevelTower.To
