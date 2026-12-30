import Gln.AnabelianGeometry.ProPReciprocityLaw.Eigenforms.Nodes.Clifford
import Gln.AnabelianGeometry.ProPReciprocityLaw.Eigenforms.Nodes.Fox
import Gln.AnabelianGeometry.ProPReciprocityLaw.Descent.Germs
import Gln.AnabelianGeometry.TeichmullerForms.Moduli.Burnside

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Eigenforms.Nodes
open Filter Topology Module AnabelianReciprocityLaw Density Forms.Moduli

variable {p : ℕ} [Fact p.Prime]

theorem IsIrreducible.of_commutator {P : Type} [Group P] [TopologicalSpace P] {t : Character p P}
    {T : Subgroup (MulAut P)} (derived : IsIrreducible t (⁅T, T⁆ : Subgroup (MulAut P)))
    (fixes : ∀ κ : T, FixesCharacter t κ) (pos : 0 < finrank (PadicAlgCl p) (cohomology t)) (H : Subgroup T) [H.Normal]
    [H.FiniteIndex] (hH : ∀ κ, ∃ n : ℕ, κ ^ p ^ n ∈ H) {S : Set (MulAut P)} (le : ∀ κ ∈ H, κ.1 ∈ S) :
    IsIrreducible t S := by
  have := Module.finite_of_finrank_pos pos
  have := Module.nontrivial_of_finrank_pos pos
  let ρ : Representation (PadicAlgCl p) T (cohomology t) := ⟨⟨fun κ => pullback t t κ⁻¹.1, pullback_one⟩, fun α β =>
    pullback_mul (fixes β⁻¹).continuous (fixes α⁻¹).continuous (fixes β⁻¹).apply_eq (fixes α⁻¹).apply_eq⟩
  refine fun W hW => isIrreducibleOn_of_commutator (σ := ρ) (fun U hU => derived U fun κ hκ => ?_) H hH W
    fun κ hκ => hW _ (le _ (inv_mem hκ))
  obtain ⟨α, hα, rfl⟩ := T.map_subtype_commutator.ge hκ
  exact hU (inv_mem hα)

theorem isLocallyConstant_apply {k L : Type} [Field k] [Field L] [Algebra k L] [Algebra.IsAlgebraic k L] (z : L) :
    IsLocallyConstant fun σ : Gal(L/k) => σ z := (IsLocallyConstant.iff_eventually_eq _).2 fun σ => by
  rw [← map_mul_left_nhds_one, eventually_map]
  filter_upwards [(stabilizer_isOpen_of_isIntegral (K := k) z).mem_nhds (Subgroup.one_mem _)] with τ hτ
  exact congrArg σ hτ

variable {K : Type} [Field K] {X : Extension K} {ι : AlgebraicClosure K →+* PadicAlgCl p} {A : Subgroup X.Δ}
  {U : Set X.E} {S : Set Gal(PadicAlgCl p/ℚ_[p])}

theorem ActsBy.continuous {e : X.E} {σ : Gal(PadicAlgCl p/ℚ_[p])} {κ : MulAut A} (h : ActsBy X ι A e σ κ) :
    Continuous κ :=
  continuous_induced_rng.2 <| continuous_induced_rng.2 <|
    (by fun_prop : Continuous fun y : A => e * y.1.1 * e⁻¹).congr fun y => (h.2 y).symm

variable (ι A) in
theorem exists_level (hU : U ∈ 𝓝 1) (hS : S ∈ 𝓝 1) : ∃ N : OpenNormalSubgroup X.E, ∀ e σ κ, ActsBy X ι A e σ κ →
    (∀ y, (y⁻¹ * κ y).1.1 ∈ N) → ∃ e' ∈ U, ∃ σ' ∈ S, ActsBy X ι A e' σ' κ := by
  have nonempty : Nonempty (OpenNormalSubgroup X.E) := ⟨⊤, Subgroup.normal_top⟩
  suffices ∃ N : OpenNormalSubgroup X.E, {z : X.E × Gal(PadicAlgCl p/ℚ_[p]) | (∀ c, ι (X.proj z.1 c) = z.2 (ι c)) ∧
      ∀ y : A, y.1.1⁻¹ * (z.1 * y.1.1 * z.1⁻¹) ∈ N} ⊆
        {z | ∀ κ, ActsBy X ι A z.1 z.2 κ → ∃ e' ∈ U, ∃ σ' ∈ S, ActsBy X ι A e' σ' κ} from
    this.imp fun N h e σ κ acts near => h (a := (e, σ)) ⟨acts.1, fun y => acts.2 y ▸ near y⟩ κ acts
  refine exists_subset_nhds_of_compactSpace
    (fun V W => ⟨V ⊓ W, ?_, ?_⟩) (fun N => ?_) (mem_nhdsSet_iff_forall.2 fun z hz => ?_)
  · exact fun _ h => ⟨h.1, fun y => (h.2 y).1⟩
  · exact fun _ h => ⟨h.1, fun y => (h.2 y).2⟩
  · simp only [Set.ofPred_and, Set.ofPred_forall]
    exact (isClosed_iInter fun c => isClosed_eq
      (((isLocallyConstant_apply c).comp ι).continuous.comp (X.continuous.comp continuous_fst))
      ((isLocallyConstant_apply (ι c)).continuous.comp continuous_snd)).inter
      (isClosed_iInter fun y => N.toOpenSubgroup.isClosed.preimage (by fun_prop))
  rw [Set.mem_iInter] at hz
  have one (y : A) : z.1 * y.1.1 * z.1⁻¹ = y.1.1 := .symm <| inv_mul_eq_one.1 <| by_contra fun ne => by
    obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one isOpen_ne (Ne.symm ne)
    exact hN ((hz N).2 y) rfl
  rw [← map_mul_right_nhds_one, mem_map]
  filter_upwards [prod_mem_nhds hU hS] with u hu κ acts
  refine ⟨u.1, hu.1, u.2, hu.2, (X.proj z.1).surjective.forall.2 fun c => ?_, fun y => ?_⟩
  · rw [(hz nonempty.some).1]
    simpa using acts.1 c
  · rw [acts.2]
    conv_rhs => rw [← one]
    simp only [Prod.fst_mul, mul_inv_rev, mul_assoc]

theorem exists_subgroup [CompactSpace A] (pro : ∀ N : OpenNormalSubgroup X.Δ, IsPGroup p (X.Δ ⧸ N.toSubgroup))
    {T : Subgroup (MulAut A)} (acts : ∀ κ ∈ T, ∃ e σ, ActsBy X ι A e σ κ)
    (torelli : ∀ κ ∈ T, ∀ t : Character p A, IsOpen (t.ker : Set A) → ∀ y, t (κ y) = t y) (hU : U ∈ 𝓝 1)
    (hS : S ∈ 𝓝 1) : ∃ H : Subgroup T, H.Normal ∧ H.FiniteIndex ∧ (∀ κ, ∃ n : ℕ, κ ^ p ^ n ∈ H) ∧
      ∀ κ ∈ H, ∃ e ∈ U, ∃ σ ∈ S, ActsBy X ι A e σ κ := by
  obtain ⟨N, hN⟩ := exists_level ι A hU hS
  let M : OpenNormalSubgroup X.Δ := ⟨N.toOpenSubgroup.comap X.Δ.subtype continuous_subtype_val, N.isNormal'.comap _⟩
  obtain ⟨V, hV⟩ : ∃ V : OpenNormalSubgroup A, ∀ y, y ∈ V.toSubgroup ↔ y.1.1 ∈ N.toSubgroup :=
    ⟨⟨M.toOpenSubgroup.comap A.subtype continuous_subtype_val, M.isNormal'.comap _⟩, fun _ => .rfl⟩
  have group : IsPGroup p (A ⧸ V.toSubgroup) := QuotientGroup.forall_mk.2 fun y => (pro M y.1).imp fun n h =>
    (QuotientGroup.eq_one_iff (y ^ p ^ n)).2 <| (hV _).2 <|
      (@QuotientGroup.eq_one_iff _ _ _ M.isNormal' (y.1 ^ p ^ n)).1 h
  have keeps (κ : T) (y : A) : κ.1 y ∈ V.toSubgroup ↔ y ∈ V.toSubgroup := by
    obtain ⟨e, σ, h⟩ := acts κ κ.2
    rw [hV, hV, h.2, N.isNormal'.mem_comm_iff, inv_mul_cancel_left]
  obtain ⟨φ, hφ⟩ : ∃ φ : T →* MulAut (A ⧸ V.toSubgroup), ∀ κ (y : A), φ κ y = κ.1 y :=
    ⟨.mk' (fun κ => QuotientGroup.congr _ _ κ.1 <| Subgroup.ext fun y => Subgroup.mem_map_equiv.trans (keeps κ⁻¹ y))
      fun _ _ => MulEquiv.ext (QuotientGroup.forall_mk.2 fun _ => rfl), fun _ _ => rfl⟩
  refine ⟨φ.ker, inferInstance, inferInstance, fun κ => ?_, fun κ hκ => ?_⟩
  · refine (Burnside.exists_pow_eq_one group (β := φ κ) <| QuotientGroup.forall_mk.2 fun y =>
      Burnside.mem_frattini group fun χ => by_contra fun ne => ?_).imp fun n => (φ.map_pow _ _).trans
    obtain ⟨u, hu⟩ := CommGroup.exists_apply_ne_one_of_hasEnoughRootsOfUnity _ (PadicAlgCl p) ne
    refine hu ((u.comp χ).eq_iff.1 ?_)
    rw [hφ]
    exact torelli κ κ.2 ((u.comp χ).comp (QuotientGroup.mk' _)) (Subgroup.isOpen_mono (H₁ := V.toSubgroup)
      (fun z hz => (congrArg (u.comp χ) ((QuotientGroup.eq_one_iff z).2 hz)).trans (map_one _)) V.isOpen) y
  · obtain ⟨e, σ, h⟩ := acts κ κ.2
    exact hN e σ κ h fun y => (hV _).1 <| QuotientGroup.eq.1
      (by rw [← hφ, MonoidHom.mem_ker.1 hκ, MulAut.one_apply])

variable (ι) in
structure IsLocallyIrreducible (t : Character p A) : Prop where
  ne_one : t ≠ 1
  two_le : 2 ≤ finrank (PadicAlgCl p) (cohomology t)
  irreducible : ∀ U ∈ 𝓝 1, ∀ S ∈ 𝓝 1, IsIrreducible t {κ | ∃ e ∈ U, ∃ σ ∈ S, ActsBy X ι A e σ κ}

theorem IsPiece.compactSpace (piece : IsPiece X ι A) : CompactSpace A :=
  isCompact_iff_compactSpace.1 piece.isClosed.isCompact

theorem IsPiece.exists_isIwasawa (piece : IsPiece X ι A)
    (pro : ∀ N : OpenNormalSubgroup X.Δ, IsPGroup p (X.Δ ⧸ N.toSubgroup)) :
    ∃ δ : Character p A → PadicAlgCl p, IsIwasawa δ ∧ (∃ t : Character p A, IsOpen (t.ker : Set A) ∧ δ t ≠ 0) ∧
      ∀ t : Character p A, IsOpen (t.ker : Set A) → δ t ≠ 0 → IsLocallyIrreducible ι t := by
  have := piece.compactSpace
  obtain ⟨r, x, T, two, span, acts⟩ := piece.irreducible
  have continuous : ∀ κ ∈ T, Continuous κ := fun κ hκ => let ⟨_, _, h⟩ := acts κ hκ; h.continuous
  obtain ⟨δ, iwasawa, nonzero, h⟩ := span.exists_isIwasawa continuous
  refine ⟨δ, iwasawa, nonzero, fun t ht ne => ?_⟩
  obtain ⟨t1, rank, derived⟩ := h t ht ne
  refine ⟨t1, two.trans rank.ge, fun U hU S hS => ?_⟩
  obtain ⟨H, _, _, group, le⟩ := exists_subgroup pro acts span.torelli hU hS
  exact derived.of_commutator (fun κ => ⟨continuous κ κ.2, span.torelli κ κ.2 t ht⟩) (by omega) H group le

end MainClauses.AnabelianReciprocity.ProP.Eigenforms.Nodes
