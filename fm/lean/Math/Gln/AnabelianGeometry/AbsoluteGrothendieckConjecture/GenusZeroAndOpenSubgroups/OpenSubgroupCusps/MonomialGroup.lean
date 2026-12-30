import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZeroAndOpenSubgroups.IntermediateStatements
namespace AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.CuspWreathProduct

section
variable {F X P : Type} [Group F] [MulAction F X] [Group P]

def isMonomialOver (w : Equiv.Perm (X × P)) (z : F) : Prop :=
  ∀ q a, w (q, a) = (z • q, (w (q, 1)).2 * a)

theorem isMonomialOver.fst {w : Equiv.Perm (X × P)} {z : F} (h : isMonomialOver w z) (q : X) (a : P) :
    (w (q, a)).1 = z • q := congrArg Prod.fst (h q a)

theorem isMonomialOver.one : isMonomialOver (1 : Equiv.Perm (X × P)) (1 : F) := fun q a => by simp

theorem isMonomialOver.mul {w w' : Equiv.Perm (X × P)} {z z' : F} (h : isMonomialOver w z) (h' : isMonomialOver w' z') :
    isMonomialOver (w * w') (z * z') := by
  intro q a
  have e1 : w' (q, 1) = (z' • q, (w' (q, 1)).2) := Prod.ext (h'.fst q 1) rfl
  simp only [Equiv.Perm.mul_apply]
  rw [h' q a, h (z' • q) _]
  conv_rhs => rw [e1, h (z' • q) _]
  simp only [mul_smul, mul_assoc]

theorem isMonomialOver.inv {w : Equiv.Perm (X × P)} {z : F} (h : isMonomialOver w z) : isMonomialOver w⁻¹ z⁻¹ := by
  intro q a
  have h0 : w (w⁻¹ (q, 1)) = (q, 1) := w.apply_symm_apply _
  rcases hqb : w⁻¹ (q, 1) with ⟨q', b⟩
  rw [hqb, h q' b] at h0
  have h1 : z • q' = q := congrArg Prod.fst h0
  have h2 : (w (q', 1)).2 * b = 1 := congrArg Prod.snd h0
  apply w.injective
  have h4 : w (w⁻¹ (q, a)) = (q, a) := w.apply_symm_apply _
  rw [h4, h]
  have h3 : z⁻¹ • q = q' := by rw [← h1, inv_smul_smul]
  rw [h3, h1, ← mul_assoc, h2, one_mul]

theorem isMonomialOver.pow {w : Equiv.Perm (X × P)} {z : F} (h : isMonomialOver w z) (j : ℕ) :
    isMonomialOver (w ^ j) (z ^ j) := by
  induction j with
  | zero => simpa using isMonomialOver.one
  | succ j ih => rw [pow_succ, pow_succ]; exact ih.mul h

variable (F X P)
def monomialPermSubgroup : Subgroup (Equiv.Perm (X × P)) where
  carrier := {w | ∃ z : F, isMonomialOver w z}
  one_mem' := ⟨1, isMonomialOver.one⟩
  mul_mem' := by rintro w w' ⟨z, hz⟩ ⟨z', hz'⟩; exact ⟨_, hz.mul hz'⟩
  inv_mem' := by rintro w ⟨z, hz⟩; exact ⟨_, hz.inv⟩

instance monomialPermSubgroup_top : TopologicalSpace (monomialPermSubgroup F X P) := ⊥
instance monomialPermSubgroup_disc : DiscreteTopology (monomialPermSubgroup F X P) := ⟨rfl⟩
variable {F X P}

theorem monomialPermSubgroup_eqv (w : monomialPermSubgroup F X P) (q : X) (a : P) :
    (w : Equiv.Perm (X × P)) (q, a) =
      (((w : Equiv.Perm (X × P)) (q, 1)).1, ((w : Equiv.Perm (X × P)) (q, 1)).2 * a) := by
  obtain ⟨z, hz⟩ := w.2
  rw [hz q a, hz.fst q 1]

theorem monomialPermSubgroup_pgroup (p : ℕ) [Fact p.Prime] [Finite P] (hP : IsPGroup p P)
    (hF : ∃ k : ℕ, ∀ (z : F) (q : X), z ^ (p ^ k) • q = q) : IsPGroup p (monomialPermSubgroup F X P) := by
  rintro ⟨w, z, hz⟩
  obtain ⟨k, hk⟩ := hF
  obtain ⟨m, hm⟩ := IsPGroup.iff_card.1 hP
  refine ⟨k + m, Subtype.ext ?_⟩
  simp only [Subgroup.coe_pow, Subgroup.coe_one]
  rw [pow_add, pow_mul]
  have h1 := hz.pow (p ^ k)
  set w1 := w ^ p ^ k with hw1
  have h2 : ∀ (j : ℕ) q a, (w1 ^ j) (q, a) = (q, (w1 (q, 1)).2 ^ j * a) := by
    intro j
    induction j with
    | zero => intro q a; simp
    | succ j ih =>
      intro q a
      rw [pow_succ, Equiv.Perm.mul_apply, h1 q a, hk, ih, pow_succ, mul_assoc]
  ext1 ⟨q, a⟩
  rw [h2, ← hm, pow_card_eq_one', one_mul]; rfl

def monomialFirstFactorAction : F →* monomialPermSubgroup F X P where
  toFun z := ⟨⟨fun s => (z • s.1, s.2), fun s => (z⁻¹ • s.1, s.2), fun s => by simp,
    fun s => by simp⟩, z, fun q a => by simp⟩
  map_one' := by apply Subtype.ext; ext1 s; simp
  map_mul' z z' := by apply Subtype.ext; ext1 s; simp [mul_smul]

theorem monomialFirstFactorAction_apply (z : F) (q : X) (a : P) :
    ((monomialFirstFactorAction z : monomialPermSubgroup F X P) : Equiv.Perm (X × P)) (q, a) = (z • q, a) := rfl

noncomputable def monomialUnderlying (w : monomialPermSubgroup F X P) : F := Classical.choose w.2

theorem monomialUnderlying_spec (w : monomialPermSubgroup F X P) : isMonomialOver (w : Equiv.Perm (X × P)) (monomialUnderlying w) :=
  Classical.choose_spec w.2

theorem monomialFirstFactorAction_z (w : monomialPermSubgroup F X P) (q : X) (a b : P) :
    ((monomialFirstFactorAction (monomialUnderlying w) : monomialPermSubgroup F X P) : Equiv.Perm (X × P)) (q, a) =
      (((w : Equiv.Perm (X × P)) (q, b)).1, a) := by
  rw [monomialFirstFactorAction_apply, (monomialUnderlying_spec w).fst q b]

noncomputable def monomialForgetSecond : monomialPermSubgroup F X P →* monomialPermSubgroup F X P where
  toFun w := monomialFirstFactorAction (monomialUnderlying w)
  map_one' := by
    apply Subtype.ext; ext1 ⟨q, a⟩
    rw [monomialFirstFactorAction_z _ q a 1]; rfl
  map_mul' w w' := by
    apply Subtype.ext; ext1 ⟨q, a⟩
    rw [Subgroup.coe_mul, Equiv.Perm.mul_apply, monomialFirstFactorAction_z _ q a 1, monomialFirstFactorAction_z w' q a 1,
      monomialFirstFactorAction_z w _ a ((w' : Equiv.Perm (X × P)) (q, 1)).2]
    rfl

theorem monomialForgetSecond_apply (w : monomialPermSubgroup F X P) (q : X) (a : P) :
    ((monomialForgetSecond w : monomialPermSubgroup F X P) : Equiv.Perm (X × P)) (q, a) =
      (((w : Equiv.Perm (X × P)) (q, 1)).1, a) := monomialFirstFactorAction_z w q a 1

variable (F) in
def monomialBase (b : X → P) : monomialPermSubgroup F X P :=
  ⟨⟨fun s => (s.1, b s.1 * s.2), fun s => (s.1, (b s.1)⁻¹ * s.2), fun s => by simp,
    fun s => by simp⟩, 1, fun q a => by simp⟩

theorem monomialBase_apply (b : X → P) (q : X) (a : P) :
    ((monomialBase F b : monomialPermSubgroup F X P) : Equiv.Perm (X × P)) (q, a) = (q, b q * a) := rfl

theorem monomialBase_inv (b : X → P) : (monomialBase F b)⁻¹ = monomialBase F fun q => (b q)⁻¹ := by
  apply inv_eq_of_mul_eq_one_right
  apply Subtype.ext; ext1 ⟨q, a⟩
  rw [Subgroup.coe_mul, Equiv.Perm.mul_apply, monomialBase_apply, monomialBase_apply]
  simp

theorem monomialForgetSecond_base (b : X → P) : monomialForgetSecond (monomialBase F b) = 1 := by
  apply Subtype.ext; ext1 ⟨q, a⟩
  rw [monomialForgetSecond_apply, monomialBase_apply]; rfl

theorem monomialForgetSecond_act (z : F) : monomialForgetSecond (monomialFirstFactorAction z : monomialPermSubgroup F X P) = monomialFirstFactorAction z := by
  apply Subtype.ext; ext1 ⟨q, a⟩
  rw [monomialForgetSecond_apply, monomialFirstFactorAction_apply, monomialFirstFactorAction_apply]
end

section
variable {F P : Type} [Group F] [Group P] (V : Subgroup F) (σ : F ⧸ V → F)
  (hσ : ∀ q, ((σ q : F) : F ⧸ V) = q)
include hσ in
theorem inducedActionCocycle_mem (z : F) (q : F ⧸ V) : (σ (z • q))⁻¹ * z * σ q ∈ V := by
  have h1 : ((σ (z • q) : F) : F ⧸ V) = ((z * σ q : F) : F ⧸ V) := by
    rw [hσ]; conv_lhs => rw [← hσ q]
    rfl
  have h2 := QuotientGroup.eq.1 h1
  rwa [← mul_assoc] at h2

def inducedActionCocycle (θ : V →* P) (z : F) (q : F ⧸ V) : P := θ ⟨_, inducedActionCocycle_mem V σ hσ z q⟩

theorem inducedActionCocycle_mul (θ : V →* P) (z z' : F) (q : F ⧸ V) :
    inducedActionCocycle V σ hσ θ (z * z') q = inducedActionCocycle V σ hσ θ z (z' • q) * inducedActionCocycle V σ hσ θ z' q := by
  unfold inducedActionCocycle
  rw [← map_mul]
  congr 1
  apply Subtype.ext
  simp only [Subgroup.coe_mul, mul_smul]
  group

theorem inducedActionCocycle_one (θ : V →* P) (q : F ⧸ V) : inducedActionCocycle V σ hσ θ 1 q = 1 := by
  unfold inducedActionCocycle
  rw [← map_one θ]
  congr 1
  apply Subtype.ext
  simp

def inducedMonomialHom (θ : V →* P) : F →* monomialPermSubgroup F (F ⧸ V) P where
  toFun z := ⟨⟨fun s => (z • s.1, inducedActionCocycle V σ hσ θ z s.1 * s.2),
      fun s => (z⁻¹ • s.1, inducedActionCocycle V σ hσ θ z⁻¹ s.1 * s.2),
      fun s => by
        have := inducedActionCocycle_mul V σ hσ θ z⁻¹ z s.1
        rw [inv_mul_cancel, inducedActionCocycle_one] at this
        simp only [inv_smul_smul, ← mul_assoc, ← this, one_mul],
      fun s => by
        have := inducedActionCocycle_mul V σ hσ θ z z⁻¹ s.1
        rw [mul_inv_cancel, inducedActionCocycle_one] at this
        simp only [smul_inv_smul, ← mul_assoc, ← this, one_mul]⟩, z, fun q a => by simp⟩
  map_one' := by apply Subtype.ext; ext1 s; simp [inducedActionCocycle_one]
  map_mul' z z' := by apply Subtype.ext; ext1 s; simp [mul_smul, inducedActionCocycle_mul, mul_assoc]

theorem inducedMonomialHom_apply (θ : V →* P) (z : F) (q : F ⧸ V) (a : P) :
    ((inducedMonomialHom V σ hσ θ z : monomialPermSubgroup F (F ⧸ V) P) : Equiv.Perm ((F ⧸ V) × P)) (q, a) =
      (z • q, inducedActionCocycle V σ hσ θ z q * a) := rfl

theorem monomialForgetSecond_ind (θ : V →* P) (z : F) : monomialForgetSecond (inducedMonomialHom V σ hσ θ z) = monomialFirstFactorAction z := by
  apply Subtype.ext; ext1 ⟨q, a⟩
  rw [monomialForgetSecond_apply, inducedMonomialHom_apply, monomialFirstFactorAction_apply]

theorem inducedMonomialHom_triv : inducedMonomialHom V σ hσ (1 : V →* P) = monomialFirstFactorAction := by
  ext1 z
  apply Subtype.ext; ext1 ⟨q, a⟩
  rw [inducedMonomialHom_apply, monomialFirstFactorAction_apply]
  simp [inducedActionCocycle]

theorem inducedMonomialHom_cont [TopologicalSpace F] [IsTopologicalGroup F] (hV : IsOpen (V : Set F))
    [Finite (F ⧸ V)] (θ : V →* P) (hθ : IsLocallyConstant θ) :
    Continuous (inducedMonomialHom V σ hσ θ) := by
  let W : Set F := Subtype.val '' {v : V | θ v = 1}
  have hW : IsOpen W := hV.isOpenMap_subtype_val _ (hθ.isOpen_fiber 1)
  let U : Set F := ⋂ q, (fun k => (σ q)⁻¹ * k * σ q) ⁻¹' W
  have hU : IsOpen U := isOpen_iInter_of_finite fun q => hW.preimage (by fun_prop)
  have h1 : (1 : F) ∈ U := by
    refine Set.mem_iInter.2 fun q => ⟨1, map_one θ, ?_⟩
    simp
  have hker : ∀ k ∈ U, inducedMonomialHom V σ hσ θ k = 1 := by
    intro k hk
    apply Subtype.ext; ext1 ⟨q, a⟩
    obtain ⟨v, hv1, hv2⟩ := Set.mem_iInter.1 hk q
    have hkq : k • q = q := by
      conv_lhs => rw [← hσ q]
      conv_rhs => rw [← hσ q]
      change ((k * σ q : F) : F ⧸ V) = _
      rw [QuotientGroup.eq]
      have : (k * σ q)⁻¹ * σ q = ((v : F))⁻¹ := by rw [hv2]; group
      rw [this]; exact V.inv_mem v.2
    have hc : inducedActionCocycle V σ hσ θ k q = 1 := by
      unfold inducedActionCocycle
      rw [← hv1]
      congr 1
      apply Subtype.ext
      simp only [hkq, hv2]
    rw [inducedMonomialHom_apply, hkq, hc, one_mul]; rfl
  apply continuous_of_continuousAt_one
  rw [ContinuousAt, map_one, nhds_discrete (monomialPermSubgroup F (F ⧸ V) P), Filter.tendsto_pure]
  exact Filter.eventually_of_mem (hU.mem_nhds h1) hker
end

end AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.CuspWreathProduct
