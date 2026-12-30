import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.BigImage.TowerStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.Assembly.ThreePoints
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.Curves.ConstantExtension

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open Topology IntermediateField
theorem sc_tow {p : ℕ} [Fact p.Prime] (n : ℕ) : ∀ (K : Type) [Field K], IsGaloisTowerOverSubPadic p n K → ∃ (k : Type) (_ : Field k) (_ : Algebra k K), Algebra.IsAlgebraic k K ∧ ProPGrothendieck.IsSubPadic p k ∧
    ∀ (Ω E : Type) [Field Ω] (ι : K →+* Ω) [Group E] [TopologicalSpace E] (a : E →* RingAut Ω), (∀ z, IsClosed {g | a g z = z}) → (∀ g c, a g (ι (algebraMap k K c)) = ι (algebraMap k K c)) →
      ∀ N : Subgroup E, (∀ g, g ∈ N ↔ ∀ c, a g (ι c) = ι c) → IsClosedSubnormal N := by
  induction n with
  | zero => exact fun K _ h => ⟨K, _, _, inferInstance, h, fun Ω E _ ι _ _ a _ f N m => ⟨0, fun _ => ⊤, (eq_top_iff.2 fun g _ => (m g).2 (f g)).symm, rfl, fun _ => ⟨isClosed_univ, le_rfl, fun _ _ _ _ => trivial⟩⟩⟩
  | succ n ih =>
    rintro K _ ⟨F, _, _, _, h⟩
    obtain ⟨k, _, _, _, sp, H⟩ := ih F h
    let _ : Algebra k K := ((algebraMap F K).comp (algebraMap k F)).toAlgebra
    have : IsScalarTower k F K := .of_algebraMap_eq fun _ => rfl
    refine ⟨k, _, _, .trans k F K, sp, fun Ω E _ ι _ _ a cl f N m => ?_⟩
    obtain ⟨s, c, c0, c1, c2⟩ := H Ω E (ι.comp (algebraMap F K)) a cl f (⨅ x, (MulAction.stabilizer (RingAut Ω) (ι (algebraMap F K x))).comap a) fun g => Subgroup.mem_iInf
    refine ⟨s + 1, fun i => Nat.rec N (fun i _ => c i) i, rfl, c1, fun i => ?_⟩
    obtain _ | i := i
    swap
    · exact c2 i
    refine ⟨?_, fun g o => c0.ge (Subgroup.mem_iInf.2 fun x => (m g).1 o _), fun g o y q => (m _).2 fun x => ?_⟩
    · convert isClosed_iInter fun x => cl (ι x) using 1
      exact Set.ext fun g => (m g).trans (by simp)
    let _ := ι.toAlgebra
    let _ := (ι.comp (algebraMap F K)).toAlgebra
    have : IsScalarTower F K Ω := .of_algebraMap_eq fun _ => rfl
    have e : ι _ = a g⁻¹ (ι x) := AlgEquiv.restrictNormal_commutes (.ofRingEquiv (f := a g⁻¹) (Subgroup.mem_iInf.1 (inv_mem (c0.le o))) : Ω ≃ₐ[F] Ω) K x
    rw [map_mul, map_mul]
    change a g (a y (a g⁻¹ _)) = _
    rw [← e, (m y).1 q, e, map_inv]
    exact (a g).apply_symm_apply _
theorem sc_act {Γ Q : Type} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [T2Space Q] (H : Subgroup Γ) [H.Normal] [CompactSpace H] (h : H →* Q)
    (c : Continuous h) (s : Function.Surjective h) (n : (h.ker.map H.subtype).Normal) : ∃ κ : Γ →* MulAut Q, (Continuous fun z : Γ × Q => κ z.1 z.2) ∧ ∀ a v, κ a (h v) = h (MulAut.conjNormal a v) := by
  have k : ∀ a : Γ, h.ker ≤ (h.comp (MulAut.conjNormal a : MulAut H).toMonoidHom).ker := fun a v m => by
    obtain ⟨w, x, y⟩ := n.conj_mem _ ⟨v, m, rfl⟩ a
    exact (congrArg h (Subtype.ext y.symm : MulAut.conjNormal a v = w)).trans x
  choose f hf using fun a : Γ => show ∃ f : Q →* Q, ∀ v, f (h v) = h (MulAut.conjNormal a v) from ⟨_, h.liftOfRightInverse_comp_apply _ (Function.rightInverse_surjInv s) ⟨_, k a⟩⟩
  refine ⟨.mk' (fun a => MonoidHom.toMulEquiv (f a) (f a⁻¹) (MonoidHom.ext (s.forall.2 fun v => by simp [hf])) (MonoidHom.ext (s.forall.2 fun v => by simp [hf])))
    fun a b => MulEquiv.ext (s.forall.2 fun v => by simp [hf]), ?_, hf⟩
  refine (IsOpenQuotientMap.id.prodMap (MonoidHom.isOpenQuotientMap_of_isQuotientMap (c.isClosedMap.isQuotientMap c s))).continuous_comp_iff.1 ?_
  exact (c.comp (Continuous.subtype_mk (f := fun z : Γ × H => z.1 * z.2.1 * z.1⁻¹) (by fun_prop) _)).congr fun z => (hf z.1 z.2).symm
section
variable {K K' Ω Ω' : Type} [Field K] [Field K'] [Field Ω] [Field Ω'] [Algebra K Ω] [Algebra K' Ω'] {L : IntermediateField K Ω} {L' : IntermediateField K' Ω'} [Algebra.IsAlgebraic L Ω] [Algebra.IsAlgebraic L' Ω']
theorem exists_continuous_geometric_restriction_hom (ω : Ω' ≃+* Ω) (al : ∀ x, IsAlgebraic K' x → IsAlgebraic K (ω x)) (h : ∀ (u : ProPGrothendieck.Ge L), ∀ z ∈ L', u.1 (ω z) = ω z) :
    ∃ r : ProPGrothendieck.Ge L →* ProPGrothendieck.Ge L', Continuous r ∧ ∀ u x, ω ((r u).1 x) = u.1 (ω x) := by
  choose r hr using fun u : ProPGrothendieck.Ge L => show ∃ v : ProPGrothendieck.Ge L', ∀ x, ω (v.1 x) = u.1 (ω x) from ⟨⟨.ofRingEquiv (f := (ω.trans u.1.toRingEquiv).trans ω.symm) fun z => ω.symm_apply_eq.2 (h u z z.2),
    (hm_mem _).2 fun x m => ω.symm_apply_eq.2 ((hm_mem _).1 u.2 _ (al x m))⟩, fun _ => ω.apply_symm_apply _⟩
  refine ⟨.mk' r fun a b => Subtype.ext (AlgEquiv.ext fun x => ω.injective ((hr _ x).trans ((congrArg a.1 (hr b x).symm).trans (hr a _).symm))), continuous_induced_rng.2 (AbsoluteGrothendieck.CurveSurfaceGroup.continuous_algEquiv_of_eventually_eq _ fun x z => ?_), hr⟩
  exact Filter.mem_of_superset (((AbsoluteGrothendieck.CurveSurfaceGroup.isOpen_setOf_algEquiv_apply_eq (ω z) (x.1 (ω z))).preimage continuous_subtype_val).mem_nhds rfl) fun y hy => ω.injective ((hr y z).trans (hy.trans (hr x z).symm))
theorem sc_ge (p : ℕ) [hp : Fact p.Prime] (ω : Ω' ≃+* Ω) (al : ∀ x, IsAlgebraic K' x ↔ IsAlgebraic K (ω x)) (h : ∀ (u : ProPGrothendieck.Ge L), ∀ z ∈ L', u.1 (ω z) = ω z) (h' : ∀ (v : ProPGrothendieck.Ge L') z, ω z ∈ L → v.1 z = z) {C C'}
    (hC : ∀ V, ProPGrothendieck.IsPlaceTrivialOnConstants K V → ((V.comap (ω : Ω' →+* Ω)).comap (algebraMap L' Ω') ∈ C' ↔ V.comap (algebraMap L Ω) ∈ C)) :
    ∃ ψ : ProPGrothendieck.Ge L ≃* ProPGrothendieck.Ge L', Continuous ψ ∧ Continuous ψ.symm ∧ (∀ u x, ω ((ψ u).1 x) = u.1 (ω x)) ∧ ∀ u, u ∈ MaxProPUnramifiedKernel L C p ↔ ψ u ∈ MaxProPUnramifiedKernel L' C' p := by
  have al' : ∀ x, IsAlgebraic K x → IsAlgebraic K' (ω.symm x) := fun x m => (al _).2 (by simpa using m)
  obtain ⟨r, rc, hr⟩ := exists_continuous_geometric_restriction_hom ω (fun x => (al x).1) h
  obtain ⟨t, tc, ht⟩ := exists_continuous_geometric_restriction_hom (L := L') (L' := L) ω.symm al' fun v z m => h' v _ (by simpa using m)
  have i1 : ∀ u, t (r u) = u := fun u => Subtype.ext (AlgEquiv.ext fun x => ω.symm.injective ((ht _ x).trans (ω.injective (by rw [hr, ω.apply_symm_apply, ω.apply_symm_apply]))))
  have i2 : ∀ u, r (t u) = u := fun u => Subtype.ext (AlgEquiv.ext fun x => ω.injective ((hr _ x).trans (ω.symm.injective (by rw [ht, ω.symm_apply_apply, ω.symm_apply_apply]))))
  refine ⟨MonoidHom.toMulEquiv r t (MonoidHom.ext i1) (MonoidHom.ext i2), rc, tc, hr, fun u => ?_⟩
  rw [← proSigmaKernel_singleton_eq_maxProPUnramifiedKernel _ _ hp.out, ← proSigmaKernel_singleton_eq_maxProPUnramifiedKernel _ _ hp.out]
  refine ⟨restrict_mem_unramifiedKernel (J := (ω : Ω' →+* Ω)) (fun m => (al _).1 m) _ rc (fun v => ⟨_, i2 v⟩) hr fun V v o => (hC V v).1 o.2, fun m => ?_⟩
  rw [← i1 u]
  refine restrict_mem_unramifiedKernel (J := (ω.symm : Ω →+* Ω')) (fun m => al' _ m) _ tc (fun v => ⟨_, i1 v⟩) ht (fun V v o => ?_) m
  have e : (V.comap (ω.symm : Ω →+* Ω')).comap (ω : Ω' →+* Ω) = V := ValuationSubring.ext _ _ fun x => iff_of_eq (congrArg (· ∈ V) (ω.symm_apply_apply x))
  exact e ▸ (hC _ ⟨o.1, fun x m => v.2 _ (al' x m)⟩).2 o.2
end
section
variable {K F Ω : Type} [Field K] [Field F] [Field Ω] [Algebra K Ω] [Algebra F Ω]
def scP (L : IntermediateField K Ω) (B : Set Ω) : Set (ValuationSubring L) := {W | (∀ a, algebraMap K L a ∈ W) ∧ ∃ x : L, x.1 ∈ B ∧ x ∉ W}
theorem sc_p0 (L : IntermediateField K Ω) : scP L ∅ = ∅ := Set.eq_empty_of_forall_notMem fun _ ⟨_, _, m, _⟩ => m
theorem comap_mem_poles_iff_not_subset {L : IntermediateField K Ω} {B : Set Ω} (h : B ⊆ L) {V} (v : ProPGrothendieck.IsPlaceTrivialOnConstants K V) : V.comap (algebraMap L Ω) ∈ scP L B ↔ ¬ B ⊆ V :=
  ⟨fun ⟨_, _, a, b⟩ o => b (o a), fun o => ⟨fun _ => v.2 _ (isAlgebraic_algebraMap _), let ⟨x, a, b⟩ := Set.not_subset.1 o; ⟨⟨x, h a⟩, a, b⟩⟩⟩
theorem geometric_fixes_adjoin {T : Set Ω} (al : ∀ x : Ω, IsAlgebraic F x → IsAlgebraic K x) (u : ProPGrothendieck.Ge (adjoin K T)) : ∀ z ∈ adjoin F T, u.1 z = z :=
  ringHom_eq_on_adjoin (f := (u.1 : Ω →+* Ω)) (g := .id Ω) (fun c => (hm_mem _).1 u.2 _ (al _ (isAlgebraic_algebraMap c))) fun z m => u.1.commutes ⟨z, subset_adjoin _ _ m⟩
theorem sc_two (p : ℕ) [Fact p.Prime] {T B : Set Ω} (b : B ⊆ T) (al : ∀ x : Ω, IsAlgebraic F x ↔ IsAlgebraic K x) [Algebra.IsAlgebraic (adjoin K T) Ω] [Algebra.IsAlgebraic (adjoin F T) Ω] :
    ∃ ψ : ProPGrothendieck.Ge (adjoin K T) ≃* ProPGrothendieck.Ge (adjoin F T), Continuous ψ ∧ Continuous ψ.symm ∧ (∀ u x, (ψ u).1 x = u.1 x) ∧ ∀ u, u ∈ MaxProPUnramifiedKernel _ (scP _ B) p ↔ ψ u ∈ MaxProPUnramifiedKernel _ (scP _ B) p :=
  sc_ge p (.refl Ω) al (geometric_fixes_adjoin fun x => (al x).1) (geometric_fixes_adjoin fun x => (al x).2) fun V v =>
    (comap_mem_poles_iff_not_subset (V := V) (b.trans (subset_adjoin _ _)) ⟨v.1, fun x m => v.2 x ((al x).1 m)⟩).trans (comap_mem_poles_iff_not_subset (b.trans (subset_adjoin _ _)) v).symm
variable [IsAlgClosed Ω]
theorem isCurve_adjoin_of_transcendental [CharZero K] [IsAlgClosed K] (d : Algebra.trdeg K Ω = 1) (T : Finset Ω) {B : Set Ω} (b : B ⊆ T) {t} (m : t ∈ T) (ht : Transcendental K t) : Cv (adjoin K (T : Set Ω)) (scP _ B) := by
  obtain ⟨t1, t2⟩ := trdeg_eq_one_and_isAlgebraic_of_transcendental_mem d (adjoin K (T : Set Ω)) (subset_adjoin _ _ m) ht
  refine ⟨⟨T, rfl⟩, t1, eq_bot_of_isAlgClosed_of_isAlgebraic _, t2, (((T.finite_toSet.preimage Subtype.val_injective.injOn).sep fun x : adjoin K (T : Set Ω) => Transcendental K x.1).biUnion'
    fun x o => NodalFibres.finite_poles_of_nonconstant d ⟨T, rfl⟩ x o.2).subset fun W ⟨a, x, c, e⟩ => Set.mem_iUnion₂.2 ⟨x, ⟨b c, fun o => e ?_⟩, a, e⟩⟩
  obtain ⟨y, hy⟩ := AbsoluteGenusZero.exists_algebraMap_eq_of_isAlgebraic₃ o
  exact (Subtype.ext hy : algebraMap K _ y = x) ▸ a y
theorem exists_galois_action_on_curve_group {p : ℕ} [Fact p.Prime] [CharZero F] {T B : Set Ω} (b : B ⊆ T) (al : ∀ x : Ω, IsAlgebraic F x ↔ IsAlgebraic K x) [Algebra.IsAlgebraic (adjoin F T) Ω]
    {Q : Type} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [T2Space Q] {h : ProPGrothendieck.Ge (adjoin K T) →* Q} (G : GaloisHomCondition p (scP _ B) h) (R : IntermediateField F Ω) [Algebra.IsAlgebraic R Ω] (l : T ⊆ R) :
    ∃ κ : (Ω ≃ₐ[R] Ω) →* MulAut Q, (Continuous fun z : (Ω ≃ₐ[R] Ω) × Q => κ z.1 z.2) ∧ ∀ s : Ω ≃ₐ[R] Ω, CarriesHomTo s h (κ s ∘ h) := by
  have := G.1.2.2.2.1
  obtain ⟨ψ, -, c, e, n⟩ := sc_two p b al
  have := isGalois_of_isAlgClosed_of_charZero (adjoin F T)
  have := compactSpace_Ge (adjoin F T)
  have := Ge_normal₃ (adjoin F T)
  obtain ⟨κ, kc, hκ⟩ := sc_act _ (h.comp ψ.symm.toMonoidHom) (G.2.1.comp c) (G.2.2.1.comp ψ.symm.surjective) (by
    convert normal_map_Nu (adjoin F T) (scP _ B) p using 2
    exact Subgroup.ext fun v => (SetLike.ext_iff.1 G.2.2.2 (ψ.symm v)).trans ((n _).trans (by rw [ψ.apply_symm_apply])))
  obtain ⟨r, rc, hr⟩ := CuspidalExtension.exists_continuous_galois_restriction₂ (L := adjoin F T) (L' := R) (.id Ω) fun x => ⟨⟨x, adjoin_le_iff.2 l x.2⟩, rfl⟩
  replace hr : ∀ s y, r s y = s y := hr
  refine ⟨κ.comp r, kc.comp (rc.prodMap continuous_id), fun s u => ⟨ψ.symm (MulAut.conjNormal (r s)⁻¹ (ψ u)), fun z => ?_, (hκ _ _).trans (by simp)⟩⟩
  rw [← e, ← e, ← hr, ← hr]
  simp
end
end ProPGrothendieck.HyperbolicCurves
