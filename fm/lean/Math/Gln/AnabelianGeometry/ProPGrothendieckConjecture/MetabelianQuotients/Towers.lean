import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MetabelianQuotients.EquivariantMapExtension
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocal.WeightOneInjectivity.Reduction

noncomputable section
namespace ProPGrothendieck.MetabelianQuotients
open AbsoluteGrothendieck AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal IntermediateField
open AbsoluteGrothendieck.L0 (Qb chi)
theorem tw_n {M K Ω : Type} [Field M] [Field K] [Field Ω] [Algebra M K] [Normal M K] (S : IntermediateField M K) (g : S →+* Ω) (e : K →+* Ω)
    (h : ∀ c, g (algebraMap M S c) = e (algebraMap M K c)) : ∃ u : K ≃ₐ[M] K, ∀ z : S, e (u z) = g z := by
  let := (e.comp (algebraMap M K)).toAlgebra
  choose r hr using fun z : S => ((Algebra.IsIntegral.isIntegral z).map (⟨g, h⟩ : S →ₐ[M] Ω)).mem_range_algHom_of_minpoly_splits (by
    rw [minpoly.algHom_eq _ g.injective, ← minpoly.algHom_eq S.val Subtype.val_injective]; exact Normal.splits ‹_› _) (⟨e, fun _ => rfl⟩ : K →ₐ[M] Ω)
  replace hr : ∀ z, e (r z) = g z := hr
  let t : S →ₐ[M] K := ⟨⟨⟨⟨r, e.injective (by simp [hr])⟩, fun _ _ => e.injective (by simp only [hr, map_mul])⟩, e.injective (by simp [hr]), fun _ _ => e.injective (by simp only [hr, map_add])⟩,
    fun c => e.injective ((hr _).trans (h c))⟩
  exact ⟨.ofBijective (t.liftNormal K) (Algebra.IsAlgebraic.algHom_bijective _), fun z => (congrArg e (t.liftNormal_commutes K z)).trans (hr z)⟩
section
variable {k G : Type} [Field k] [CharZero k] [IsAlgClosed k] [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] (T : BranchedGaloisCover k G) {V : Subgroup G}
theorem tw_m (c : IsClosed (V : Set G)) {d} (h : ∀ z : fx k T.af V, T.af d z = z) : d ∈ V :=
  let ⟨_, a, b⟩ := exists_mem_closed_subgroup_eq_of_fixes T.lin.2 V c _ fun z o => h ⟨z, (tower_mem_fixedField_iff T V z).2 o⟩; T.inj b ▸ a
omit [IsTopologicalGroup G] [CompactSpace G] in
theorem tw_o {M : Type} [Field M] [Algebra k M] (h : (⊤ : IntermediateField k M).FG) (f : M →ₐ[k] T.KK) : ∃ W : Subgroup G, IsOpen (W : Set G) ∧ ∀ d ∈ W, ∀ z, T.af d (f z) = f z := by
  obtain ⟨s, hs⟩ := h
  refine ⟨⨅ z : s, (MulAction.stabilizer _ (f z)).comap T.af, by rw [Subgroup.coe_iInf]; exact isOpen_iInter_of_finite fun z => T.lin.2 _, fun d m z => (tower_mem_fixedField_iff T _ _).1
    ((adjoin_le_iff (T := (fx k T.af _).comap f)).2 (fun z o => (tower_mem_fixedField_iff ..).2 fun d m => Subgroup.mem_iInf.1 m ⟨z, o⟩) (hs.ge trivial)) d m⟩
omit [IsTopologicalGroup G] [CompactSpace G] in
theorem tw_i {M : Type} [Field M] [Algebra k M] {V'} (le : V ≤ V') (f : fx k T.af V →ₐ[k] M) : fx k T.af V' ≤ fx k T.af V ∧ ∃ g : fx k T.af V' →ₐ[k] M, ∀ z : fx k T.af V, ∀ m, g ⟨z, m⟩ = f z :=
  have i : fx k T.af V' ≤ fx k T.af V := fun z m => (tower_mem_fixedField_iff ..).2 fun d n => (tower_mem_fixedField_iff ..).1 m d (le n); ⟨i, f.comp (inclusion i), fun _ _ => rfl⟩
theorem tw_u {Ω : Type} [Field Ω] (g : fx k T.af V →+* Ω) (e : T.KK →+* Ω) (h : ∀ z : fx k T.af V, z.1 ∈ fx k T.af ⊤ → e z = g z) {γ : RingAut Ω} {d} (o : ∀ z, γ (e z) = e (T.af d z)) :
    ∃ u, (∀ z : fx k T.af V, e (T.af u z) = g z) ∧ ∀ z, γ (e (T.af u z)) = e (T.af u (T.af (u⁻¹ * d * u⁻¹⁻¹) z)) := by
  have := tower_isGalois_fixedField_top T
  obtain ⟨u, a⟩ := tw_n (extendScalars (tower_fixedField_top_le T V)) g e fun c => (h ⟨c, tower_fixedField_top_le T V c.2⟩ c.2).symm
  obtain ⟨v, -, b⟩ := exists_mem_closed_subgroup_eq_of_fixes T.lin.2 ⊤ isClosed_univ u.toRingEquiv fun z o => u.commutes ⟨z, (tower_mem_fixedField_iff T ⊤ z).2 o⟩
  exact ⟨v, fun z => by rw [b]; exact a z, fun z => by rw [o, ← branchedGaloisCover_action_mul, ← branchedGaloisCover_action_mul]; simp [mul_assoc]⟩
end
variable {p : ℕ} [Fact p.Prime] {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G] {T T' : BranchedGaloisCover (Qb p) G} {V V' : Subgroup G}
theorem tw_r (le : V ≤ V') (o : IsOpen (V : Set G)) {f f'} (i : ∀ z : fx _ T'.af V, ∀ m, f' ⟨z, m⟩ = f z) : InducesIdentityOnForms p T T' V f → InducesIdentityOnForms p T T' V' f' := by
  rintro ⟨U, u1, u2, u3⟩
  obtain ⟨⟨n, g⟩, -⟩ := (ga_holds₂ _ G T').2.1 V o
  obtain ⟨W, s, x⟩ := tw_o T (fg_and_trdeg_eq_one_and_exists_nonsquare_of_genus g).1 f
  refine ⟨U ⊓ W, inf_le_left.trans (u1.trans le), u2.inter s, fun Ω _ e e' γ a d m d' m' b c w ⟨w1, w2, B, w3⟩ => ?_⟩
  obtain ⟨u, v1, v2⟩ := tw_u T' (e.comp f.toRingHom) e' (fun z m => (a ⟨z, tower_fixedField_top_le T' V' m⟩).trans (congrArg e (i z _))) c
  rw [← ClosedSurfaceTowers.WeightOneInjectivity.additiveOn_conj w2 (inv_mem (tw_m T' (V'.isClosed_of_isOpen (Subgroup.isOpen_mono le o)) fun z => e'.injective ((v1 ⟨z, (tower_mem_fixedField_iff ..).2 fun d n =>
    (tower_mem_fixedField_iff ..).1 z.2 d (le n)⟩).trans ((congrArg e (i _ z.2).symm).trans (a z).symm)))) m']
  exact u3 Ω e (e'.comp (T'.af u).toRingHom) γ v1 d m.1 _ (tw_m T' (V.isClosed_of_isOpen o) fun z => (T'.af u).injective (e'.injective ((v2 z).symm.trans (by
    rw [v1]; exact (b _).trans (congrArg e (x d m.2 z)))))) b v2 w ⟨w1.mono le, fun v h v' h' => w2 v (le h) v' (le h'), B, fun σ τ κ h v h' => w3 σ τ κ h v (le h')⟩
theorem tw_main : aTW := by
  classical
  intro p _ G _ _ _ _ _ _ T T' V V' σ τ τ' κ f ⟨a1, a2, a3⟩ ⟨b1, b2, _⟩ o le h
  have c := (ga_holds₂ _ G T).2.2.1 σ τ κ ∅ ⟨a1, a2, a3⟩
  obtain ⟨i, g, v⟩ := tw_i T' (V' := V'.comap κ.toMonoidHom) le f
  obtain ⟨U, u1, u2, u3⟩ := tw_r le o v h
  let j : fx _ T'.af V' →+* fx _ T'.af V := (τ'.symm.toRingHom.comp (algebraMap _ _)).codRestrict _ fun z => (tower_mem_fixedField_iff ..).2 fun d m => τ'.eq_symm_apply.2 ((b2 ..).trans
    ((congrArg _ (τ'.apply_symm_apply _)).trans ((tower_mem_fixedField_iff ..).1 z.2 _ (le d m))))
  have r : ∀ (z : fx _ T'.af V) (z' : fx _ T'.af V'), z'.1 = τ' z → τ (f (j z')) = τ (f z) := fun z z' e => by rw [show j z' = z from Subtype.ext (τ'.symm_apply_eq.2 e)]
  refine ⟨⟨τ.toRingHom.comp (f.toRingHom.comp j), σ.surjective.forall.2 fun x => (r (algebraMap _ _ x) _ (b1 x).symm).trans (by rw [f.commutes, a1])⟩, ⟨U.map κ.toMonoidHom,
    Subgroup.map_le_iff_le_comap.2 u1, (c.homeoOfEquivCompactToT2 (f := κ.toEquiv)).isOpenMap _ u2, ?_⟩, r⟩
  rintro Ω _ e e' γ a _ ⟨d, m, rfl⟩ d' m' b b' w ⟨w1, w2, B, w3⟩
  obtain ⟨d', rfl⟩ := κ.surjective d'
  refine smul_left_cancel σ⁻¹ (u3 Ω (e.comp τ.toRingHom) (e'.comp τ'.toRingHom) γ (fun z => (a ⟨τ' z, (tower_mem_fixedField_iff ..).2 (κ.surjective.forall.2 fun d m => (b2 ..).symm.trans
    (congrArg τ' ((tower_mem_fixedField_iff ..).1 z.2 d m)))⟩).trans (congrArg e ((r ⟨z, i z.2⟩ _ rfl).trans (congrArg τ (v _ z.2).symm)))) d m d' m' (fun z => (b _).trans (congrArg e (a2 ..).symm)) (fun z => (b' _).trans (congrArg e' (b2 ..).symm))
    (fun v => σ⁻¹ • w (κ v)) ⟨(w1.comp c.continuousOn fun _ => id).const_smul σ⁻¹, fun v h v' h' => by beta_reduce; rw [map_mul, w2 (κ v) h (κ v') h']; exact smul_add .., B.image τ'.symm, fun s t l ⟨h1, h2, h3⟩ v h => ?_⟩)
  have := w3 (σ * s * σ⁻¹) (τ' * t * τ'⁻¹) (κ * l * κ⁻¹) ⟨σ.surjective.forall.2 fun x => by simp [← b1, h1], κ.surjective.forall.2 fun d => τ'.surjective.forall.2 fun z => by
    simp [← b2, h2], fun z m => τ'.eq_symm_apply.1 (h3 _ (Finset.mem_image_of_mem _ m))⟩ (κ v) h
  rw [show (κ * l * κ⁻¹) (κ v) = κ (l v) by simp, chi, map_mul, map_mul, map_inv, mul_inv_cancel_comm] at this
  beta_reduce
  rw [this]
  exact (smul_mul' ..).trans (congrArg₂ _ (padicAbsGalois_smul_algebraMap _ _) ((mul_smul ..).symm.trans (.trans (by rw [mul_assoc, inv_mul_cancel_left]) (mul_smul ..))))
theorem closedFieldGroupFirstProperty_of_properties (mx : twoClosedFieldsFirstProperty) (uw : compactGroupSeventhProperty) : closedFieldGroupFirstProperty := by
  intro p _ k _ _ _ G _ _ _ _ _ _ ⟨ι⟩ T T' N θ θ' m n c le a b z o
  obtain ⟨⟨U, J, e⟩, U', J', e'⟩ := And.intro (bcx_holds k _ G ι T) (bcx_holds k _ G ι T')
  obtain ⟨⟨t, a1, a2⟩, t', b1, b2⟩ := And.intro (exists_equivariant_extension_along_constants e e' n a) (exists_equivariant_extension_along_constants e e' n b)
  have i : ∀ t s, (∀ z : fx _ U'.af N, ∀ m, s ⟨z, m⟩ = t z) → IsEquivariantOnFixedField _ G U U' N t → InducesIdentityOnForms p U U' ⊤ s := fun t s v h => ⟨⊤, le_rfl, isOpen_univ, fun Ω _ e e' γ a d m d' m' b b' w ⟨w1, w2, _⟩ => by
    obtain ⟨u, v1, v2⟩ := tw_u U' (e.comp t.toRingHom) e' (fun z m => (a ⟨z, m⟩).trans (congrArg e (v z m))) b'
    let χ : G →* Multiplicative ℂ_[p] := .mk' w fun x y => w2 x m y m
    rw [← ClosedSurfaceTowers.WeightOneInjectivity.additiveOn_conj w2 (l := u⁻¹) m m']
    refine (χ.eq_iff.2 (Subgroup.topologicalClosure_minimal _ (Abelianization.commutator_subset_ker χ) (isClosed_singleton.preimage (continuousOn_univ.1 w1))
      (le (tw_m U' c fun z => (U'.af d).injective ((U'.af u).injective (e'.injective ?_)))))).symm
    rw [← branchedGaloisCover_action_mul U' d, mul_inv_cancel_left, ← v2, v1, v1 ⟨_, af_mem_fixedField_of_normal U' n d z.2⟩]
    exact (b _).trans (congrArg e (h d z _ rfl).symm)⟩
  obtain ⟨⟨-, s, v⟩, -, s', v'⟩ := And.intro (tw_i U' le_top t) (tw_i U' le_top t')
  obtain rfl := uw p G U U' ((mx p k _ G ι T' U' J' ⊤ ⟨.id _⟩ e').1 m) _ _ (i t s v a1) (i t' s' v' b1)
  exact J.injective ((a2 z ⟨_, map_mem_fixedField_of_ext e' z.2⟩ rfl).symm.trans (((v _ (map_mem_fixedField_of_ext e' o)).symm.trans (v' ..)).trans (b2 z _ rfl)))
end ProPGrothendieck.MetabelianQuotients
