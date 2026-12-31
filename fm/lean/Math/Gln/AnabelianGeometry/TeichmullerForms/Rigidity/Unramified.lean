import Gln.AnabelianGeometry.TeichmullerForms.Rigidity.Divisors
import Gln.AnabelianGeometry.TeichmullerForms.Rigidity.Twists

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Rigidity
open IntermediateField
open scoped Pointwise

variable {k F E Ω : Type*} [Field k] [Field F] [Field E] [Field Ω] [Algebra k F] [Algebra k E]
  [Algebra k Ω] [Algebra F E] [Algebra F Ω]

theorem smul_valuationSubring_eq_iff {G : Type*} [Group G] [MulSemiringAction G E] {γ : G}
    {V W : ValuationSubring E} : γ • V = W ↔ ∀ x, x ∈ V ↔ γ • x ∈ W := by
  rw [smul_eq_iff_eq_inv_smul]
  simp [SetLike.ext_iff, ValuationSubring.mem_inv_pointwise_smul_iff]

variable (k) in
def KillsInertia {Q : Type*} [One Q] (f : (E ≃ₐ[F] E) → Q) : Prop :=
  ∀ (w : Place k E) (γ : E ≃ₐ[F] E), γ • w.ring = w.ring → f γ = 1

variable (k F E) in
def IsUnramifiedCover : Prop := KillsInertia k fun γ : E ≃ₐ[F] E => γ

omit [Algebra k F] in
theorem killsInertia_of_mulEquiv {G Q : Type*} [Group G] [One Q] [MulSemiringAction G E]
    (ψ : G ≃* (E ≃ₐ[F] E)) (hψ : ∀ γ y, ψ γ y = γ • y) {f : (E ≃ₐ[F] E) → Q}
    (h : ∀ (w : Place k E) (γ : G), γ • w.ring = w.ring → f (ψ γ) = 1) : KillsInertia k f :=
  fun w => ψ.surjective.forall.2 fun γ hγ =>
    h w γ (by simpa [smul_valuationSubring_eq_iff, hψ] using hγ)

namespace Place

variable (E) in
def under [Algebra E Ω] [IsScalarTower k E Ω] [Algebra.IsAlgebraic E Ω] (w : Place k Ω) :
    Place k E where
  ring := w.ring.comap (algebraMap E Ω)
  ne_top h := let ⟨a, ha⟩ := w.exists_algebraMap_notMem E; ha (h.ge (ValuationSubring.mem_top a))
  algebraMap_mem c := by simpa [← IsScalarTower.algebraMap_apply] using w.algebraMap_mem c

theorem exists_over (j : E →ₐ[k] Ω) (v : Place k E) :
    ∃ w : Place k Ω, ∀ x, j x ∈ w.ring ↔ x ∈ v.ring := by
  obtain ⟨W, hW, hl⟩ := IsLocalRing.exists_factor_valuationRing ((j : E →+* Ω).comp v.ring.subtype)
  have h (x) (hx : j x ∈ W) : x ∈ v.ring := by
    obtain rfl | h₀ := eq_or_ne x 0
    · exact zero_mem _
    refine (v.ring.mem_or_inv_mem x).elim id fun h => ?_
    simpa using Submonoid.inv_mem_of_isUnit
      (hl.1 ⟨_, h⟩ (.of_mul_eq_one ⟨_, hx⟩ (Subtype.ext (by simp [h₀]))))
  exact ⟨⟨W, fun e => v.ne_top (eq_top_iff.2 fun x _ => h x (e.ge trivial)),
    fun c => by simpa using hW ⟨_, v.algebraMap_mem c⟩⟩, fun x => ⟨h x, fun hx => hW ⟨x, hx⟩⟩⟩

end Place

variable [IsScalarTower k F E] [IsScalarTower k F Ω]

variable (k) in
theorem exists_galoisRestriction [Normal F E] [Normal F Ω] (j : E →ₐ[F] Ω) :
    ∃ r : (Ω ≃ₐ[F] Ω) →ₜ* (E ≃ₐ[F] E), Function.Surjective r ∧ (∀ σ y, j (r σ y) = σ (j y)) ∧
      ∀ {Q : Type} [One Q] (f : (E ≃ₐ[F] E) → Q), KillsInertia k f → KillsInertia k (f ∘ r) := by
  algebraize [j.toRingHom]
  have : IsScalarTower k E Ω := .to₁₃₄ k F E Ω
  have : Algebra.IsAlgebraic E Ω := .tower_top (K := F) E
  let r := AlgEquiv.restrictNormalHom (F := F) (K₁ := Ω) E
  have hr (σ y) : j (r σ y) = σ (j y) := σ.restrictNormal_commutes E y
  refine ⟨⟨r, continuous_of_isOpen_stabilizer r fun y => ?_⟩, AlgEquiv.restrictNormalHom_surjective Ω,
    hr, fun f hf w σ h => hf (w.under E) _ (smul_valuationSubring_eq_iff.2 fun y => ?_)⟩
  · simp only [← Function.Injective.eq_iff (f := j) j.injective, hr]
    exact stabilizer_isOpen_of_isIntegral (K := F) (j y)
  · exact (smul_valuationSubring_eq_iff.1 h (j y)).trans (iff_of_eq (congrArg _ (hr σ y).symm))

variable [IsFunctionField k F] [IsGalois F Ω]

theorem Place.exists_algEquiv_smul_eq {w w' : Place k Ω}
    (h : ∀ x, algebraMap F Ω x ∈ w.ring ↔ algebraMap F Ω x ∈ w'.ring) :
    ∃ σ : Ω ≃ₐ[F] Ω, σ • w.ring = w'.ring := by
  let _ : TopologicalSpace Ω := ⊥
  have : DiscreteTopology Ω := ⟨rfl⟩
  have : ContinuousSMul (Ω ≃ₐ[F] Ω) Ω :=
    continuousSMul_iff_stabilizer_isOpen.2 stabilizer_isOpen_of_isIntegral
  suffices (⋂ x, (fun σ : Ω ≃ₐ[F] Ω => σ • x) ⁻¹' {y | x ∈ w.ring ↔ y ∈ w'.ring}).Nonempty by
    simpa [smul_valuationSubring_eq_iff] using this
  refine CompactSpace.iInter_nonempty (fun x => (isClosed_discrete _).preimage (by fun_prop))
    fun s => ?_
  let L := FiniteGaloisIntermediateField.adjoin F (s : Set Ω)
  have := IsFunctionField.of_finite k F L
  have : IsScalarTower k L Ω := .to₁₃₄ k F L Ω
  obtain ⟨γ, hγ⟩ := exists_smul_eq_of_comap_eq (F := F) (L ≃ₐ[F] L) (w := w.under L)
    (w' := w'.under L) (Place.ext (SetLike.ext h))
  refine ⟨γ.liftNormal Ω, Set.mem_iInter₂.2 fun x hx => ?_⟩
  let y : L := ⟨x, FiniteGaloisIntermediateField.subset_adjoin F _ hx⟩
  exact (smul_valuationSubring_eq_iff.1 hγ y).trans
    (iff_of_eq (congrArg (· ∈ w'.ring) (γ.liftNormal_commutes Ω y).symm))

theorem isUnramifiedCover_of_fixed (L : IntermediateField F Ω)
    (h : ∀ (w : Place k Ω) (σ : Ω ≃ₐ[F] Ω), σ • w.ring = w.ring → ∀ y ∈ L, σ y = y) :
    IsUnramifiedCover k F L := by
  intro v γ hγ
  ext y
  obtain ⟨w, hw⟩ := v.exists_over (L.val.restrictScalars k)
  obtain ⟨σ, hσ⟩ : ∃ σ : Ω ≃ₐ[F] Ω, ∀ x : L, σ x = γ x := ⟨_, γ.liftNormal_commutes Ω⟩
  obtain ⟨w', hw'⟩ := w.exists_over (σ.symm.toAlgHom.restrictScalars k)
  replace hw' (x) : x ∈ w'.ring ↔ σ x ∈ w.ring := by simpa using hw' (σ x)
  have := adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral (R := F) y.1)
  have := IsFunctionField.of_finite k F F⟮y.1⟯
  have : IsScalarTower k F⟮y.1⟯ Ω := .to₁₃₄ k F _ Ω
  obtain ⟨τ, hτ⟩ := Place.exists_algEquiv_smul_eq (F := F⟮y.1⟯) (w := w) (w' := w') fun x => by
    let z : L := ⟨x, adjoin_simple_le_iff.2 y.2 x.2⟩
    change z.1 ∈ w.ring ↔ z.1 ∈ w'.ring
    rw [hw', hσ]
    exact (hw z).trans ((smul_valuationSubring_eq_iff.1 hγ z).trans (hw _).symm)
  have hy : τ y = y := τ.commutes (AdjoinSimple.gen F y.1)
  simpa [hy, hσ] using h w (σ * τ.restrictScalars F)
    (by simpa [smul_valuationSubring_eq_iff, hw'] using hτ) y y.2

theorem IsUnramifiedCover.intermediateField (h : IsUnramifiedCover k F Ω)
    (L : IntermediateField F Ω) : IsUnramifiedCover k F L :=
  isUnramifiedCover_of_fixed L fun w σ hσ y _ => DFunLike.congr_fun (h w σ hσ) y

theorem IsUnramifiedCover.ramificationIndex_eq_one [IsAlgClosed k] (h : IsUnramifiedCover k F Ω)
    (L : IntermediateField F Ω) [IsFunctionField k L] (w : Place k L) :
    w.ramificationIndex (IsScalarTower.toAlgHom k F L) = 1 := by
  have := IsFunctionField.finiteDimensional k F L
  let M := normalClosure F L Ω
  have := IsFunctionField.of_finite k F M
  let φ : L →ₐ[k] M := (inclusion L.le_normalClosure).restrictScalars k
  obtain ⟨u, rfl⟩ := Place.comap_surjective φ w
  obtain ⟨t, ht⟩ := (u.comap (IsScalarTower.toAlgHom k F M)).exists_ord_eq_one
  have : u.ord (φ (IsScalarTower.toAlgHom k F L t)) = 1 := by
    refine (u.ord_map (IsScalarTower.toAlgHom k F M) t).trans ?_
    rw [ht, ramificationIndex_eq_card_stabilizer (M ≃ₐ[F] M),
      Subgroup.card_eq_one.2 ((Subgroup.eq_bot_iff_forall _).2 (h.intermediateField M u))]
    rfl
  rw [Place.ord_map, Place.ord_map, mul_left_comm] at this
  exact_mod_cast Int.eq_one_of_mul_eq_one_right (Int.natCast_nonneg _) this

end MainClauses.AnabelianReciprocity.Forms.Rigidity
