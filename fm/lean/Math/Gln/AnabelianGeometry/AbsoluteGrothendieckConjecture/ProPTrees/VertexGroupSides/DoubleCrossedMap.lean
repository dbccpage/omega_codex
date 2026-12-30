import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPTrees.VertexGroupAction.NormalisingSection

namespace AbsoluteGrothendieck.ProPTreeDecomposition.VertexGroupSides
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ProcyclicUniformWeights.OrthogonalProcyclicFiniteness₂ AbsoluteGrothendieck.ProPTreeDecomposition.VertexGroupAction
noncomputable section
variable (p : ℕ) [Fact p.Prime]

instance zmod_isTopologicalAddGroup : IsTopologicalAddGroup (ZMod p) where
  continuous_add := continuous_of_discreteTopology
  continuous_neg := continuous_of_discreteTopology

section
variable {D : Type} [Group D] [TopologicalSpace D] [IsTopologicalGroup D] (X : Type) [TopologicalSpace X]
  [MulAction D X] [ContinuousSMul D X]

variable {X} in
def s2_cm (g : D) (f : locallyConstantModP p X) : locallyConstantModP p X := LocallyConstant.comap (smulContinuousMap g) f
variable {X} in
theorem s2_cm_apply (g : D) (f : locallyConstantModP p X) (x : X) : s2_cm p g f x = f (g • x) := rfl
variable {X} in
theorem s2_cm_mul (g h : D) (f : locallyConstantModP p X) : s2_cm p (g * h) f = s2_cm p h (s2_cm p g f) := by
  ext x; simp only [s2_cm_apply, mul_smul]
variable {X} in
theorem s2_cm_one (f : locallyConstantModP p X) : s2_cm p (1 : D) f = f := by
  ext x; simp only [s2_cm_apply, one_smul]

abbrev s2_M : Type := Multiplicative (locallyConstantModP p X → ZMod p)

def s2_rho : D →* MulAut (s2_M p X) := MonoidHom.mk' (fun g =>
  { toFun := fun m => Multiplicative.ofAdd fun f => m.toAdd (s2_cm p g f)
    invFun := fun m => Multiplicative.ofAdd fun f => m.toAdd (s2_cm p g⁻¹ f)
    left_inv := fun m => by
      apply Multiplicative.toAdd.injective
      funext f
      simp only [toAdd_ofAdd, ← s2_cm_mul, inv_mul_cancel, s2_cm_one]
    right_inv := fun m => by
      apply Multiplicative.toAdd.injective
      funext f
      simp only [toAdd_ofAdd, ← s2_cm_mul, mul_inv_cancel, s2_cm_one]
    map_mul' := fun _ _ => rfl })
  fun g h => MulEquiv.ext fun m => Multiplicative.toAdd.injective (funext fun f =>
    congrArg m.toAdd (s2_cm_mul p g h f))

theorem s2_rho_cont [CompactSpace X] :
    Continuous fun q : D × s2_M p X => s2_rho p X q.1 q.2 := by
  refine continuous_ofAdd.comp (continuous_pi fun f => ?_)
  let _ : TopologicalSpace (locallyConstantModP p X) := ⊥
  have : DiscreteTopology (locallyConstantModP p X) := ⟨rfl⟩
  have h1 : Continuous fun g : D => s2_cm p g f := (isLocallyConstant_comap_mapX p (F := D) f).continuous
  have h2 : Continuous fun q : locallyConstantModP p X × (locallyConstantModP p X → ZMod p) => q.2 q.1 :=
    continuous_prod_of_discrete_left.2 fun a => continuous_apply a
  exact h2.comp ((h1.comp continuous_fst).prodMk (continuous_toAdd.comp continuous_snd))

theorem proP_actionSemidirect [CompactSpace X] [CompactSpace D] (hP : ProP p D) :
    ProP p (ActionSemidirect (s2_rho p X : D →* _)) := by
  intro K hKo hKn
  have := isTopologicalGroup_actionSemidirect _ (s2_rho_cont p X (D := D))
  have : CompactSpace (ActionSemidirect (s2_rho p X : D →* _)) := (semidirectHomeomorphProd _).symm.compactSpace
  have : Finite (_ ⧸ K) := K.quotient_finite_of_isOpen hKo
  let j : D →* ActionSemidirect (s2_rho p X : D →* _) := SemidirectProduct.inr
  let j' : s2_M p X →* ActionSemidirect (s2_rho p X : D →* _) := SemidirectProduct.inl
  have hj : Continuous j := (semidirectHomeomorphProd _).symm.continuous.comp (continuous_const.prodMk continuous_id)
  obtain ⟨n, hn⟩ := hP (K.comap j) (hKo.preimage hj) (hKn.comap j)
  have hN := hKn.comap j
  refine IsPGroup.iff_card.1 fun q => ?_
  obtain ⟨q, rfl⟩ := QuotientGroup.mk_surjective q
  refine ⟨n + 1, ?_⟩
  have h1 : j (semidirectRight _ (q ^ p ^ n)) ∈ K := by
    rw [map_pow, ← hn]
    exact Subgroup.pow_index_mem (K.comap j) _
  have h2 : q ^ p ^ n = j' (semidirectLeft _ (q ^ p ^ n)) * j (semidirectRight _ (q ^ p ^ n)) :=
    (SemidirectProduct.inl_left_mul_inr_right _).symm
  have h3 : ∀ m : s2_M p X, m ^ p = 1 := fun m => by
    apply Multiplicative.toAdd.injective
    funext f
    simp
  rw [pow_succ, pow_mul, ← QuotientGroup.mk_pow, h2, QuotientGroup.mk_mul,
    (QuotientGroup.eq_one_iff _).2 h1, mul_one, ← QuotientGroup.mk_pow, ← map_pow, h3, map_one,
    QuotientGroup.mk_one]
end

section
variable {F D : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
  [Group D] [TopologicalSpace D] [IsTopologicalGroup D] [CompactSpace D] [T2Space D]
  [TotallyDisconnectedSpace D] {n G : ℕ} {x : Fin n → F} {A B : Fin G → (⊤ : Subgroup D)}
  {i i' : F →* D} {r : D →* F} {t : Fin n → D} {c0 : Fin n}

theorem s2_zero (hD : Dbl p x A B i i' r t c0) {Y : Type} (act : D → Y → Y) (h1 : ∀ y, act 1 y = y)
    (z : D → Y → ZMod p) (hz : ∀ g h y, z (g * h) y = z g y + z h (act g y))
    (hc : ∀ y, Continuous fun g => z g y) (hi : ∀ a y, z (i a) y = 0) (hi' : ∀ a y, z (i' a) y = 0)
    (ht : ∀ b y, z (t b) y = 0) (g : D) (y : Y) : z g y = 0 := by
  have h0 : ∀ y, z 1 y = 0 := fun y => by
    have := hz 1 1 y
    rw [mul_one, h1] at this
    linear_combination -this
  let S : Subgroup D :=
    { carrier := {g | ∀ y, z g y = 0}
      one_mem' := h0
      mul_mem' := fun {a b} ha hb y => by rw [hz, ha, hb, add_zero]
      inv_mem' := fun {a} ha y => by
        have := hz a⁻¹ a y
        rwa [inv_mul_cancel, h0, ha, add_zero, eq_comm] at this }
  have hS : IsClosed (S : Set D) := by
    have : (S : Set D) = ⋂ y, {g | z g y = 0} := by ext g; simp only [Set.mem_iInter]; rfl
    rw [this]
    exact isClosed_iInter fun y => isClosed_eq (hc y) continuous_const
  by_contra hne
  obtain ⟨m, hm, ⟨w, hw⟩, hm0⟩ := SharpEdgeCount.frattini_exists_hom_zmod_vanishing_on_closed_proper p hD.1 S hS (y := g) fun h => hne (h y)
  let T : D →* Multiplicative (ZMod p) := MonoidHom.mk' (fun v => Multiplicative.ofAdd (m v))
    fun u v => by rw [hm.2, ofAdd_add]
  obtain ⟨h0, -, hu⟩ := hD.2.2.2.2.2.2.2.2.2.1 (Multiplicative (ZMod p))
    (ORC.proP_of_finite_isPGroup₂ p (CuspGroups₂.grp_zmod_pgroup p)) 1 1 (fun _ => 1) continuous_const continuous_const rfl
    (fun b => by simp)
  have e1 := hu T ⟨(hm.1.comp Multiplicative.ofAdd).continuous,
    fun a => congrArg Multiplicative.ofAdd (hm0 _ (hi a)), fun a => congrArg Multiplicative.ofAdd (hm0 _ (hi' a)),
    fun a => congrArg Multiplicative.ofAdd (hm0 _ (ht a))⟩
  have e2 := hu 1 ⟨continuous_const, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
  exact hw (congrArg Multiplicative.toAdd (DFunLike.congr_fun (e1.trans e2.symm) w))

theorem exists_crossedMap_double_of_fixed_points (hD : Dbl p x A B i i' r t c0) (X : Type) [TopologicalSpace X] [CompactSpace X]
    [MulAction D X] [ContinuousSMul D X] (e : Fin n → X) (he : ∀ b, i (x b) • e b = e b) :
    ∃ u : D → measureModP p X, isCrossedMeasureMap p u ∧ (∀ a f, u (i a) f = 0) ∧
      (∀ a f, u (i' a) f = f (e c0) - f (i' a • e c0)) ∧ ∀ b f, u (t b) f = f (e b) - f (t b • e c0) := by
  have := isTopologicalGroup_actionSemidirect _ (s2_rho_cont p X (D := D))
  have : CompactSpace (ActionSemidirect (s2_rho p X : D →* _)) := (semidirectHomeomorphProd _).symm.compactSpace
  have : T2Space (ActionSemidirect (s2_rho p X : D →* _)) := (semidirectHomeomorphProd _).symm.t2Space
  have : TotallyDisconnectedSpace (ActionSemidirect (s2_rho p X : D →* _)) := (semidirectHomeomorphProd _).symm.totallyDisconnectedSpace
  let j : D →* ActionSemidirect (s2_rho p X : D →* _) := SemidirectProduct.inr
  have hj : Continuous j := (semidirectHomeomorphProd _).symm.continuous.comp (continuous_const.prodMk continuous_id)
  let μ : Fin n → ActionSemidirect (s2_rho p X : D →* _) := fun b => semidirectMk₂ _ (Multiplicative.ofAdd fun f => f (e b)) 1
  have hl : ∀ b b' g f, (semidirectLeft _ (μ b * j g * (μ b')⁻¹)).toAdd f = f (e b) - f (g • e b') := by
    intro b b' g f
    change f (e b) + 0 + - (s2_cm p (1 : D)⁻¹ (s2_cm p (1 * g) f)) (e b') = _
    simp only [s2_cm_apply, one_smul, inv_one, one_mul]
    ring
  have hr : ∀ b b' g, semidirectRight _ (μ b * j g * (μ b')⁻¹) = g := by
    intro b b' g
    change 1 * g * 1⁻¹ = g
    simp
  have hU := hD.2.2.2.2.2.2.2.2.2.1
  have ht0 := hD.2.2.2.2.2.2.2.1
  have hrel := hD.2.2.2.2.2.2.2.2.1
  obtain ⟨h, ⟨hc, h1, h2, h3⟩, -⟩ := hU _ (proP_actionSemidirect p X hD.1) (j.comp i)
    ((MulAut.conj (μ c0)).toMonoidHom.comp (j.comp i')) (fun b => μ b * j (t b) * (μ c0)⁻¹)
    (hj.comp hD.2.2.1) ((continuous_const.mul (hj.comp hD.2.2.2.1)).mul continuous_const)
    (by simp [ht0]) (fun b => by
      have e1 : μ b * j (i (x b)) * (μ b)⁻¹ = j (i (x b)) := by
        refine (actionSemidirectEquivProd _).injective (Prod.ext ?_ (hr b b _))
        refine Multiplicative.toAdd.injective (funext fun f => (hl b b _ f).trans ?_)
        rw [he, sub_self]
        rfl
      change j (i (x b)) = _ * (μ c0 * j (i' (x b)) * (μ c0)⁻¹) * _
      rw [← e1, hrel b, map_mul, map_mul, map_inv]
      group)
  have hrh : ∀ g, semidirectRight _ (h g) = g := by
    obtain ⟨h0, -, hu⟩ := hU D hD.1 i i' t hD.2.2.1 hD.2.2.2.1 ht0 hrel
    have e1 := hu ((semidirectRight _).comp h) ⟨(continuous_semidirectRight _).comp hc, fun a => by
      rw [MonoidHom.comp_apply, h1]; rfl, fun a => by
      rw [MonoidHom.comp_apply, h2]; exact hr c0 c0 _, fun a => by
      rw [MonoidHom.comp_apply, h3]; exact hr a c0 _⟩
    have e2 := hu (MonoidHom.id D) ⟨continuous_id, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
    exact fun g => DFunLike.congr_fun (e1.trans e2.symm) g
  let v : D → locallyConstantModP p X → ZMod p := fun g => (semidirectLeft _ (h g)).toAdd
  have hv : ∀ g g' f, v (g * g') f = v g f + v g' (s2_cm p g f) := fun g g' f => by
    simp only [v, map_mul, semidirectLeft_mul, hrh]
    rfl
  have hvc : ∀ f, Continuous fun g => v g f := fun f =>
    (continuous_apply f).comp (continuous_toAdd.comp ((continuous_semidirectLeft _).comp hc))
  have v1 : ∀ a f, v (i a) f = 0 := fun a f => by simp only [v, h1]; rfl
  have v2 : ∀ a f, v (i' a) f = f (e c0) - f (i' a • e c0) := fun a f => by
    simp only [v, h2]; exact hl c0 c0 _ f
  have v3 : ∀ b f, v (t b) f = f (e b) - f (t b • e c0) := fun a f => by
    simp only [v, h3]; exact hl a c0 _ f
  have hlin := s2_zero p hD (Y := locallyConstantModP p X × locallyConstantModP p X × ZMod p × ZMod p)
    (fun g y => (s2_cm p g y.1, s2_cm p g y.2.1, y.2.2)) (fun y => by simp only [s2_cm_one])
    (fun g y => v g (y.2.2.1 • y.1 + y.2.2.2 • y.2.1) - y.2.2.1 * v g y.1 - y.2.2.2 * v g y.2.1)
    (fun g g' y => by
      have : s2_cm p g (y.2.2.1 • y.1 + y.2.2.2 • y.2.1) =
          y.2.2.1 • s2_cm p g y.1 + y.2.2.2 • s2_cm p g y.2.1 := rfl
      simp only [hv, this]
      ring)
    (fun y => ((hvc _).sub ((continuous_of_discreteTopology (f := fun s => y.2.2.1 * s)).comp (hvc _))).sub
      ((continuous_of_discreteTopology (f := fun s => y.2.2.2 * s)).comp (hvc _)))
    (fun a y => by simp [v1]) (fun a y => by simp [v2]; ring) (fun a y => by simp [v3]; ring)
  refine ⟨fun g =>
    { toFun := v g
      map_add' := fun f f' => by
        have := hlin g (f, f', 1, 1)
        simp only [one_smul, one_mul] at this
        linear_combination this
      map_smul' := fun s f => by
        have := hlin g (f, f, s, 0)
        simp only [zero_smul, zero_mul, add_zero] at this
        simp only [RingHom.id_apply, smul_eq_mul]
        linear_combination this }, ⟨fun g g' => LinearMap.ext fun f => hv g g' f,
    fun f => (IsLocallyConstant.iff_continuous _).2 (hvc f)⟩, v1, v2, v3⟩
end
end
end AbsoluteGrothendieck.ProPTreeDecomposition.VertexGroupSides
