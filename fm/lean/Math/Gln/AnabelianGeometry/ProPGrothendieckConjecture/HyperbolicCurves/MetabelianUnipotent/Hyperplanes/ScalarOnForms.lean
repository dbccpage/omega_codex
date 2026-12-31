import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.MetabelianUnipotent.Forms.TwistedCanonical
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.MetabelianUnipotent.Propositions.SmallRepresentations
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.Assembly.ThreePoints

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open Filter ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.SurfaceActionLimitTower ProPGrothendieck.SurfaceActionLimitTower.J AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
open scoped Matrix
theorem exists_eq_mul_of_ker_le {K V : Type} [Field K] [AddCommGroup V] [Module K V] (f g : V →ₗ[K] K) (h : ∀ v, f v = 0 → g v = 0) : ∃ c : K, ∀ v, g v = c * f v := by
  have := mem_span_of_iInf_ker_le_ker (L := fun _ : Unit => f) (K := g) fun v m => h v (by simpa using m)
  rw [Set.range_const, Submodule.mem_span_singleton] at this
  exact this.imp fun c e v => by rw [← e]; rfl
variable {p : ℕ} [Fact p.Prime] {X : ClosedCurveField p} {Y : ClosedProPSurfaceGroup p} (A : Cu X Y.Q) {m n : ℕ} (E : (Fin m ⊕ Fin n → ℂ_[p]) →ₗ[ℂ_[p]] Y.Q → ℂ_[p]) (G : Fin n → X.Ω) {ξ : (Y.Q → ℂ_[p]) → Y.Q → ℂ_[p]}
structure IsWeightedCocycleBasis : Prop where
  li : LinearIndependent (Qb p) G
  lw : ∀ f, A.Lw ⊤ f ↔ f ∈ Submodule.span (Qb p) (Set.range G)
  zc : ∀ a, NodalCurveWithGroup.IsCharacterCocyclePair ⊤ 1 (E a)
  su : ∀ c, NodalCurveWithGroup.IsCharacterCocyclePair ⊤ 1 c → ∃ a, E a = c
  ij : Function.Injective E
  ga : HoldsNearIdentity₃ X fun s => ∀ κ, A.IsCompatibleAutomorphismPair s κ → ∀ a u, E (weightedGaloisAction (Sum.elim 0 (-1)) (X.res s) a) (κ u) = X.res s • E a u
  bz : ∀ a V, A.bz 1 (E a) V = ∑ i, a (.inr i) * X.ev V (G i)
theorem exists_isWeightedCocycleBasis (tg : A.IsProPGroupOfCurve₂) : ∃ (m n : ℕ) (E : (Fin m ⊕ Fin n → ℂ_[p]) →ₗ[ℂ_[p]] Y.Q → ℂ_[p]) (G : _), IsWeightedCocycleBasis A E G := by
  obtain ⟨m, n, e, l, G, li, sp, he, hl, ex⟩ := weightsZeroAndOne_holds p X Y.odd _ A tg ⟨⊤, Subgroup.normal_top⟩
  let b := Sum.elim e l
  have S := fun a => cocycle_sum_smul_and_form_sum (A := A) Y.odd ⊤ Finset.univ a (l := b) (Sum.rec (fun i => (he i).1.1) fun i => (hl i).1.1)
  have v : ∀ a u, Fintype.linearCombination ℂ_[p] b a u = ∑ i, a (.inl i) * e i u + ∑ i, a (.inr i) * l i u := fun a u => by simp [Fintype.linearCombination_apply, b]
  refine ⟨m, n, Fintype.linearCombination ℂ_[p] b, G, li, sp, fun a => (S a).1, fun c z => ?_, (injective_iff_map_eq_zero _).2 fun a h => ?_,
    nearOne_mono (nearOne_and (nearOne_forall fun i => (he i).1.2) (nearOne_forall fun i => (hl i).1.2)) fun s h κ g a u => ?_, fun a V => ?_⟩
  · obtain ⟨a, h, -⟩ := ex c z
    exact ⟨Sum.elim a.1 a.2, funext fun u => (v _ u).trans (h u trivial).symm⟩
  · have := (ex 0 (d1_zero _)).unique (y₁ := (a ∘ .inl, a ∘ .inr)) (y₂ := 0) (fun u _ => (congrFun h u).symm.trans (v a u)) (by simp)
    exact funext (Sum.rec (congrFun (congrArg Prod.fst this)) (congrFun (congrArg Prod.snd this)))
  · have n := right_ne_zero_of_mul_eq_one (padicCyclotomicChar_inv_mul_self (X.res s))
    have ad : ∀ y z : ℂ_[p], X.res s • (y + z) = X.res s • y + X.res s • z := smul_add (X.res s)
    rw [v, v, ad, galois_smul_sum_mul, galois_smul_sum_mul]
    congr 1 <;> refine Finset.sum_congr rfl fun i _ => ?_
    · simp [weightedGaloisAction, h.1 i κ g u trivial]
    · rw [h.2 i κ g u trivial, weightedGaloisAction, pow_one, mul_mul_mul_comm]
      exact (congrArg (· * _) ((congrArg (· * _) (zpow_neg_one _)).trans (inv_mul_cancel₀ n))).trans (one_mul _)
  · refine (congrFun (S a).2 V).trans ?_
    simp [b, fun i => (he i).2, fun i => (hl i).2]
theorem eq_zero_of_frequently_eq_zero_at_places {b : A.P → ℂ_[p]} (c : IsSumOfFunctionValues X A.t A.B b) (h : ∃ᶠ V in A.𝓩, b V = 0) : b = 0 :=
  (zeros_lemma_holds p X Y.odd _ _ A.mp.rc.1 A.mp.rc.2.1).1 b c fun f => h (mem_of_superset (preimage_mem_comap f.compl_mem_cofinite) fun V o e => o ⟨V, e, rfl⟩)
theorem homForm_smul_add (a : ℂ_[p]) {l l'} (z : NodalCurveWithGroup.IsCharacterCocyclePair ⊤ 1 l) (z' : NodalCurveWithGroup.IsCharacterCocyclePair ⊤ 1 l') : A.bz 1 (a • l + l') = a • A.bz 1 l + A.bz 1 l' :=
  ((co_holds p X Y.odd _ _ _ _ _ A.mp ⊤).2 1 l z).2.1 a l' z'
theorem isSumOfFunctionValues_form {l} (z : NodalCurveWithGroup.IsCharacterCocyclePair ⊤ 1 l) : IsSumOfFunctionValues X A.t A.B (A.bz 1 l) := ((co_holds p X Y.odd _ _ _ _ _ A.mp ⊤).2 1 l z).2.2.1 rfl
theorem isLinearOnHoms_map_zero (h : IsLinearOnHoms ξ) : ξ 0 = 0 := by simpa using (h 0 (d1_zero _)).2 1 0 (d1_zero _)
theorem weight_map_of_galois_equivariant (h : IsLinearOnHoms ξ) (e : HoldsNearIdentity₃ X fun s => ∀ κ, A.IsCompatibleAutomorphismPair s κ → ∀ l, NodalCurveWithGroup.IsCharacterCocyclePair ⊤ 1 l → ξ (X.res s • l ∘ κ.symm) ∘ κ = X.res s • ξ l) (k l) (w : A.HasWeight₂ ⊤ k l) : A.HasWeight₂ ⊤ k (ξ l) :=
  ⟨(h l w.1).1, nearOne_mono (nearOne_and e w.2) fun s o κ g u _ => by
    have z : NodalCurveWithGroup.IsCharacterCocyclePair ⊤ 1 (X.res s • l ∘ κ.symm) := e1_gal _ (dp_comp (fun _ _ _ => Iff.rfl) (continuous_mulAut_inv₃ g.1) w.1) fun _ _ => (map_one (galoisExtendCompletion _)).symm
    have a := (h _ z).2 (zC p (X.χ s) ^ k) 0 (d1_zero _)
    rw [isLinearOnHoms_map_zero h, add_zero, add_zero, show zC p (X.χ s) ^ k • (X.res s • l ∘ κ.symm) = l from funext fun v => by simpa using (o.2 κ g (κ.symm v) trivial).symm] at a
    exact (congrFun a _).trans (congrArg (_ * ·) (congrFun (o.1 κ g l w.1) u))⟩
theorem homForm_ne_zero_of_zeros {l k} {V : Fin (k + 1) → A.P} (h : A.HasDistinguishingStableLine l V) : A.bz 1 l ≠ 0 := fun e => by
  obtain ⟨-, -, ⟨G, z, b⟩, -⟩ := h
  obtain ⟨_, nz⟩ := neBot_and_eventually_eval_ne_zero (A := A) Y.odd
  have o : ∀ W : A.P, X.ev W G = 0 := fun W => by simpa [e] using (b W).symm
  have := z.1.2.2 (V 0) (o _)
  rw [show G = 0 from by_contra fun n => (nz G n).exists.elim fun W k => k (o W), map_zero, eq_comm, map_eq_zero] at this
  exact sub_const_ne_zero_of_transcendental₂ A.mp.rc.1 _ this
def CocycleHasForm (l : Y.Q → ℂ_[p]) (G : X.Ω) : Prop := NodalCurveWithGroup.IsCharacterCocyclePair ⊤ 1 l ∧ A.Lw ⊤ G ∧ ∀ V, A.bz 1 l V = X.ev V G
def formEigenspace₂ (h : IsLinearOnHoms ξ) (μ : ℂ_[p]) : Submodule ℂ_[p] (Y.Q → ℂ_[p]) where
  carrier := {l | NodalCurveWithGroup.IsCharacterCocyclePair ⊤ 1 l ∧ A.bz 1 (ξ l) = μ • A.bz 1 l}
  add_mem' := fun {l l'} a b => by
    rw [← one_smul ℂ_[p] l]
    exact ⟨d1_lin _ a.1 b.1, by rw [(h l a.1).2 _ _ b.1, homForm_smul_add A _ a.1 b.1, homForm_smul_add A _ (h _ a.1).1 (h _ b.1).1, a.2, b.2]; simp⟩
  zero_mem' := ⟨d1_zero _, by simp [isLinearOnHoms_map_zero h, show A.bz 1 0 = 0 by simpa using homForm_smul_add A 1 (d1_zero _) (d1_zero _)]⟩
  smul_mem' := fun c l a => by
    have z : A.bz 1 0 = 0 := by simpa using homForm_smul_add A 1 (d1_zero _) (d1_zero _)
    rw [← add_zero (c • l)]
    exact ⟨d1_lin _ a.1 (d1_zero _), by rw [(h l a.1).2 _ _ (d1_zero _), isLinearOnHoms_map_zero h, homForm_smul_add A _ a.1 (d1_zero _), homForm_smul_add A _ (h _ a.1).1 (d1_zero _), a.2, z, add_zero, add_zero, smul_comm]⟩
variable {A E G} (B : IsWeightedCocycleBasis A E G)
include B
theorem basisForm_mem_place (i) (V : A.P) : G i ∈ V.1 := ((B.lw _).2 (Submodule.subset_span ⟨i, rfl⟩)).2.1 V
theorem homForm_basis_eq_zero_iff (a) : A.bz 1 (E a) = 0 ↔ ∀ i, a (.inr i) = 0 :=
  ⟨fun e => coefficient_eq_zero_of_values_sum_eq_zero Y.odd A B.li (basisForm_mem_place B) _ fun V => (B.bz a V).symm.trans (congrFun e V), fun e => funext fun V => by simp [B.bz, e]⟩
theorem cocycleHasForm_basis_sum (c : Fin m ⊕ Fin n → Qb p) : CocycleHasForm A (E fun i => c i) (∑ i, c (.inr i) • G i) :=
  ⟨B.zc _, (B.lw _).2 (Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)), fun V => by
    simp only [Algebra.smul_def, ← c_eq_algebraMap₂]
    rw [B.bz, eval_sum_const_mul V.2.1 _ fun j => basisForm_mem_place B j V]
    simp only [PadicComplex.coe_eq, map_sum, map_mul]⟩
theorem exists_cocycleHasForm {f} (h : A.Lw ⊤ f) : ∃ l, CocycleHasForm A l f := by
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 ((B.lw f).1 h)
  exact ⟨_, cocycleHasForm_basis_sum B (Sum.elim 0 c)⟩
theorem cocycleHasForm_sub_smul {l l' f f'} (h : CocycleHasForm A l f) (h' : CocycleHasForm A l' f') (a : Qb p) : CocycleHasForm A (-(a : ℂ_[p]) • l' + l) (f - a • f') :=
  ⟨d1_lin _ h'.1 h.1, (B.lw _).2 (sub_mem ((B.lw _).1 h.2.1) (Submodule.smul_mem _ _ ((B.lw _).1 h'.2.1))), fun V => by
    rw [homForm_smul_add A _ h'.1 h.1, Algebra.smul_def a f', ← c_eq_algebraMap₂, place_ev_sub V.2.1 (h.2.1.2.1 V) (mul_mem (c_mem_valuationSubring V.2.1 _) (h'.2.1.2.1 V)), place_ev_c_mul V.2.1 _ (h'.2.1.2.1 V)]
    simp only [PadicComplex.coe_eq, map_sub, map_mul, Pi.add_apply, Pi.smul_apply, h.2.2, h'.2.2, smul_eq_mul]
    ring⟩
theorem mem_submodule_of_cocycleHasForm (K : Submodule ℂ_[p] (Y.Q → ℂ_[p])) (h : ∀ l f, CocycleHasForm A l f → l ∈ K) {l} (z : NodalCurveWithGroup.IsCharacterCocyclePair ⊤ 1 l) : l ∈ K := by
  classical
  obtain ⟨a, rfl⟩ := B.su l z
  rw [E.pi_apply_eq_sum_univ]
  refine K.sum_mem fun i _ => K.smul_mem _ ?_
  simpa [apply_ite, PadicComplex.coe_eq] using h _ _ (cocycleHasForm_basis_sum B fun j => if i = j then 1 else 0)
theorem mem_submodule_of_cocycleHasForm_hyperplane (K : Submodule ℂ_[p] (Y.Q → ℂ_[p])) (φ : (Y.Q → ℂ_[p]) →ₗ[ℂ_[p]] ℂ_[p]) (r : ∀ l f, CocycleHasForm A l f → ∃ a : Qb p, φ l = a) (h : ∀ l f, CocycleHasForm A l f → φ l = 0 → l ∈ K) {l}
    (z : NodalCurveWithGroup.IsCharacterCocyclePair ⊤ 1 l) (o : φ l = 0) : l ∈ K := by
  by_cases c : ∃ l f, CocycleHasForm A l f ∧ φ l ≠ 0
  · obtain ⟨l₀, f₀, a, b⟩ := c
    obtain ⟨a₀, e₀⟩ := r _ _ a
    suffices l - φ l • (φ l₀)⁻¹ • l₀ ∈ K by rwa [o, zero_smul, sub_zero] at this
    exact mem_submodule_of_cocycleHasForm B (K.comap (.id - φ.smulRight ((φ l₀)⁻¹ • l₀))) (fun l f k => by
      obtain ⟨a₁, e₁⟩ := r _ _ k
      have e : ((a₁ / a₀ : Qb p) : ℂ_[p]) = φ l * (φ l₀)⁻¹ := by rw [e₀, e₁]; simp only [PadicComplex.coe_eq, map_mul, map_inv₀, div_eq_mul_inv]
      have := h _ _ (cocycleHasForm_sub_smul B k a (a₁ / a₀)) (by simp [e, b])
      rw [e, neg_smul, neg_add_eq_sub, mul_smul] at this
      exact this) z
  · exact mem_submodule_of_cocycleHasForm B K (fun l f k => h l f k (by_contra fun n => c ⟨l, f, k, n⟩)) z
theorem exists_matrix_of_isLinearOnHoms (h : IsLinearOnHoms ξ) : ∃ M : Matrix _ _ ℂ_[p], ∀ a, ξ (E a) = E (a ᵥ* M) := by
  classical
  let T : _ →ₗ[ℂ_[p]] _ := ⟨⟨fun a => ξ (E a), fun a b => by simpa using (h _ (B.zc a)).2 1 _ (B.zc b)⟩, fun c a => by simpa [isLinearOnHoms_map_zero h] using (h _ (B.zc a)).2 c 0 (d1_zero _)⟩
  choose M hM using fun i => B.su _ (h _ (B.zc fun j => if i = j then 1 else 0)).1
  refine ⟨.of M, fun a => (T.pi_apply_eq_sum_univ a).trans (funext fun u => ?_)⟩
  rw [linearMap_vecMul_apply, Finset.sum_apply]
  exact Finset.sum_congr rfl fun i _ => by rw [hM]; rfl
theorem scalar_on_forms_of_preserves_hyperplanes (h : IsLinearOnHoms ξ) (k : ∃ᶠ W in A.𝓩, ∀ l, NodalCurveWithGroup.IsCharacterCocyclePair ⊤ 1 l → A.bz 1 l W = 0 → A.bz 1 (ξ l) W = 0) : ∃ μ : ℂ_[p], ∀ l, NodalCurveWithGroup.IsCharacterCocyclePair ⊤ 1 l → A.bz 1 (ξ l) = μ • A.bz 1 l := by
  classical
  obtain ⟨M, hM⟩ := exists_matrix_of_isLinearOnHoms B h
  let y : A.P → Module.Dual ℂ_[p] (Fin m ⊕ Fin n → ℂ_[p]) := fun V => ∑ i, (X.ev V (G i) : ℂ_[p]) • LinearMap.proj (.inr i)
  have e : ∀ a V, A.bz 1 (E a) V = y V a := fun a V => by simp [B.bz, y, mul_comm]
  let f : Module.End ℂ_[p] _ := M.vecMulLinear.dualMap
  have fin : (insert 0 (Set.ofPred f.HasEigenvalue)).Finite := f.finite_hasEigenvalue.insert 0
  obtain ⟨c, -, o⟩ : ∃ c ∈ insert 0 (Set.ofPred f.HasEigenvalue), ∃ᶠ V in A.𝓩, f (y V) = c • y V := by
    by_contra! o
    refine k (((eventually_all_finite fin).2 o).mono fun V o k => ?_)
    obtain ⟨c, q⟩ := exists_eq_mul_of_ker_le (y V) (f (y V)) fun a r => (e _ V).symm.trans ((congrArg (A.bz 1 · V) (hM a)).symm.trans (k _ (B.zc a) ((e a V).trans r)))
    replace q : f (y V) = c • y V := LinearMap.ext q
    by_cases z : y V = 0
    · exact o 0 (.inl rfl) (by simp [z])
    · exact o c (.inr (Module.End.hasEigenvalue_of_hasEigenvector ⟨Module.End.mem_eigenspace_iff.2 q, z⟩)) q
  refine ⟨c, fun l z => ?_⟩
  obtain ⟨a, rfl⟩ := B.su l z
  have := eq_zero_of_frequently_eq_zero_at_places A (isSumOfFunctionValues_form A (B.zc (a ᵥ* M - c • a))) (o.mono fun V q => by rw [e, map_sub, map_smul, sub_eq_zero]; exact LinearMap.congr_fun q a)
  funext V
  have := congrFun this V
  rw [e, map_sub, map_smul, Pi.zero_apply, sub_eq_zero] at this
  rw [hM, Pi.smul_apply, e, e, this]
end ProPGrothendieck.HyperbolicCurves
