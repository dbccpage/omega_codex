import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MetabelianQuotients.PadicHomsOnQuotient

noncomputable section
namespace ProPGrothendieck.MetabelianQuotients
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ClassGroupPTorsion IntermediateField
open AbsoluteGrothendieck.L0 (Qb chi form GaussField₂)
section
variable {k G : Type} [Field k] [CharZero k] [IsAlgClosed k] [Group G] [TopologicalSpace G]
theorem exists_open_subgroup_fixing_function_field_image (T : BranchedGaloisCover k G) {M : Type} [Field M] [Algebra (RatFunc k) M] [FiniteDimensional (RatFunc k) M] [Algebra k M]
    [IsScalarTower k (RatFunc k) M] (φ : M →ₐ[k] T.KK) :
    ∃ V : Subgroup G, IsOpen (V : Set G) ∧ ∀ d ∈ V, ∀ m, T.af d (φ m) = φ m := by
  have h1 : Algebra.EssFiniteType k (RatFunc k) :=
    IntermediateField.fg_top_iff.1 ⟨{RatFunc.X}, by rw [Finset.coe_singleton]; exact RatFunc.adjoin_X⟩
  obtain ⟨B, hB⟩ := IntermediateField.fg_top_iff.2 (Algebra.EssFiniteType.comp k (RatFunc k) M)
  refine ⟨⨅ b ∈ B, (MulAction.stabilizer (RingAut T.KK) (φ b)).comap T.af, ?_, fun d hd m => ?_⟩
  · simp only [Subgroup.coe_iInf]
    exact isOpen_biInter_finset fun b _ => T.lin.2 (φ b)
  · simp only [Subgroup.mem_iInf] at hd
    have hm : m ∈ adjoin k (B : Set M) := hB ▸ mem_top
    induction hm using IntermediateField.adjoin_induction with
    | mem x hx => exact hd x hx
    | algebraMap x => rw [φ.commutes]; exact T.lin.1 d x
    | add x y _ _ hx hy => rw [map_add, map_add, hx, hy]
    | inv x _ hx => rw [map_inv₀, map_inv₀, hx]
    | mul x y _ _ hx hy => rw [map_mul, map_mul, hx, hy]

variable [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
theorem exists_tower_embedding_over_open_subgroup (T : BranchedGaloisCover k G) (V : Subgroup G) (hV : IsOpen (V : Set G)) : ∃ (M : Type) (_ : Field M) (_ : Algebra (RatFunc k) M)
    (_ : FiniteDimensional (RatFunc k) M) (_ : Algebra k M) (_ : IsScalarTower k (RatFunc k) M) (j : M →ₐ[k] T.KK)
    (ι : T.KK →+* AlgebraicClosure M) (π : GaM M → G), (∀ γ, π γ ∈ V) ∧ (∀ z, (∀ d ∈ V, T.af d z = z) → z ∈ j.fieldRange) ∧
      (∀ m, ι (j m) = algebraMap M _ m) ∧ ∀ γ z, ι (T.af (π γ) z) = γ (ι z) := by
  have : CompactSpace V := isCompact_iff_compactSpace.1 (V.isClosed_of_isOpen hV).isCompact
  obtain ⟨T1, i, h1, h2⟩ := allQuotientTowerExists_holds k V G T V (MonoidHom.id V) hV continuous_id Function.surjective_id
  obtain ⟨R⟩ := rep_ex T1
  let E : T1.KK ≃ₐ[k] T.KK := AlgEquiv.ofBijective i ⟨i.toRingHom.injective, fun y => (h2 y).2 fun v hv => by
    obtain rfl : v = 1 := hv
    simp⟩
  replace h1 : ∀ (v : V) z, E (T1.af v z) = T.af v (E z) := h1
  refine ⟨R.M, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, E.toAlgHom.comp R.j,
    R.ι.comp E.symm.toAlgHom.toRingHom, fun γ => R.π γ, fun γ => (R.π γ).2, fun z hz => ?_, fun m => ?_, fun γ z => ?_⟩
  · obtain ⟨z, rfl⟩ := E.surjective z
    obtain ⟨m, rfl⟩ := (R.fix z).2 fun d => E.injective (by rw [h1, hz _ d.2])
    exact ⟨m, rfl⟩
  · show R.ι (E.symm (E (R.j m))) = _
    rw [E.symm_apply_apply, R.ovr]
  · obtain ⟨z, rfl⟩ := E.surjective z
    show R.ι (E.symm _) = γ (R.ι (E.symm _))
    rw [← h1, E.symm_apply_apply, E.symm_apply_apply, R.eqv]
end

theorem exists_algHom_factor_of_mem_fieldRange {k M M' K : Type} [Field k] [Field M] [Field M'] [Field K] [Algebra k M] [Algebra k M'] [Algebra k K]
    (j : M →ₐ[k] K) (φ : M' →ₐ[k] K) (h : ∀ m, φ m ∈ j.fieldRange) : ∃ f : M' →ₐ[k] M, ∀ m, j (f m) = φ m := by
  let u := AlgEquiv.ofInjectiveField j
  exact ⟨u.symm.toAlgHom.comp (φ.codRestrict j.range h), fun m => congrArg Subtype.val (u.apply_symm_apply ⟨φ m, h m⟩)⟩

theorem uw_of : aRG → towerGroupProPFinitelyGenerated → padicFunctionFieldSecondProperty → aFE → aFF → compactGroupSeventhProperty := by
  rintro hRG hMF hFN hFE hFF p _ G _ _ _ _ _ _ T T' hM f f' ⟨U, -, oU, hU⟩ ⟨U', -, oU', hU'⟩
  obtain ⟨p2, -⟩ := hMF p (Qb p) G T' ⊤ hM
  obtain ⟨R'⟩ := rep_ex T'
  obtain ⟨g2, h, m, ab, c, g, hg, sp⟩ := hRG p G T' R' hM
  let u : R'.M ≃ₐ[Qb p] fx (Qb p) T'.af ⊤ := (AlgEquiv.ofInjectiveField R'.j).trans (equivOfEq R'.rng)
  have hu : ∀ x, (u x : T'.KK) = R'.j x := fun _ => rfl
  obtain ⟨V, oV, hV⟩ := exists_open_subgroup_fixing_function_field_image T (f.comp u.toAlgHom)
  obtain ⟨V', oV', hV'⟩ := exists_open_subgroup_fixing_function_field_image T (f'.comp u.toAlgHom)
  obtain ⟨M, _, _, _, _, _, j, ι, π, hπ, fix, ovr, eqv⟩ :=
    exists_tower_embedding_over_open_subgroup T ((U ⊓ U') ⊓ (V ⊓ V')) ((oU.inter oU').inter (oV.inter oV'))
  obtain ⟨a, ha⟩ := exists_algHom_factor_of_mem_fieldRange j (f.comp u.toAlgHom) fun x => fix _ fun d hd => hV d hd.2.1 x
  obtain ⟨a', ha'⟩ := exists_algHom_factor_of_mem_fieldRange j (f'.comp u.toAlgHom) fun x => fix _ fun d hd => hV' d hd.2.2 x
  replace ha : ∀ x, j (a x) = f (u x) := ha
  replace ha' : ∀ x, j (a' x) = f' (u x) := ha'
  obtain ⟨Θ, t, hΘ, ht⟩ := exists_algebraicClosure_equiv_extending (trdeg_eq_one_of_finite_ratFunc (Qb p) M) (trdeg_eq_one_of_finite_ratFunc (Qb p) R'.M) a
  obtain ⟨Θ', t', hΘ', ht'⟩ := exists_algebraicClosure_equiv_extending (trdeg_eq_one_of_finite_ratFunc (Qb p) M) (trdeg_eq_one_of_finite_ratFunc (Qb p) R'.M) a'
  have e : a = a' := (hFF p M R'.M g2 m g sp).1 a a' fun i => by
    obtain ⟨w, ch, fm⟩ := hg i
    obtain ⟨n1, n2⟩ := hFN p M R'.M a Θ t hΘ ht h (c i) (ab ∘ R'.π)
    obtain ⟨n1', n2'⟩ := hFN p M R'.M a' Θ' t' hΘ' ht' h (c i) (ab ∘ R'.π)
    obtain ⟨S, hS⟩ := n1 _ ch
    obtain ⟨S', hS'⟩ := n1' _ ch
    refine ((hFE p M p2 _ h _ _ hS).2 S' h (c i) _ _ _ hS' (n2 _ fm) (n2' _ fm)).2 fun γ => ?_
    refine (hU _ ι (Θ.toRingHom.comp R'.ι) γ.toRingEquiv (fun z => ?_) _ (hπ γ).1.1 (R'.π (t γ)) trivial
      (fun z => (eqv γ z).symm) (fun z => ?_) _ w).symm.trans
      (hU' _ ι (Θ'.toRingHom.comp R'.ι) γ.toRingEquiv (fun z => ?_) _ (hπ γ).1.2 (R'.π (t' γ)) trivial
      (fun z => (eqv γ z).symm) (fun z => ?_) _ w)
    · obtain ⟨x, rfl⟩ := u.surjective z
      show Θ (R'.ι _) = _
      rw [hu, R'.ovr, hΘ, ← ha, ovr]
    · show γ (Θ (R'.ι _)) = Θ (R'.ι _)
      rw [R'.eqv, ht]
    · obtain ⟨x, rfl⟩ := u.surjective z
      show Θ' (R'.ι _) = _
      rw [hu, R'.ovr, hΘ', ← ha', ovr]
    · show γ (Θ' (R'.ι _)) = Θ' (R'.ι _)
      rw [R'.eqv, ht']
  refine AlgHom.ext fun z => ?_
  obtain ⟨x, rfl⟩ := u.surjective z
  rw [← ha, ← ha', e]
end ProPGrothendieck.MetabelianQuotients
