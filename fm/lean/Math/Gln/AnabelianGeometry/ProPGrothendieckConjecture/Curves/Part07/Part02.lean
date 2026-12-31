import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Statements.Part07
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part03.Part03
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.ConjugationByMap
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.SmallAdditiveMap
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.ZariskiDensity.HyperellipticTower
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.WeightCriterion.ConstantsProjection
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.WeightCriterion.AffineCocycle
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.CurveTowers.FixedFieldCurve
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Part07.Part05
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.SurfaceGroupCase.Cohomology.StableSubspaces
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.SurfaceGroupCase.Cohomology.UniversalCharacter
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.SurfaceGroupCase.Cohomology.FoxCalculus
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.SurfaceGroupCase.Lemmas.PadicPowers

noncomputable section
namespace ProPGrothendieck.CurveTowers.M
open Filter Topology IntermediateField ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.SurfaceActionLimitTower.C Module
open AbsoluteGrothendieck.L0 (Qb)
variable {p : ℕ} [Fact p.Prime]
theorem ci_tw (Y : ClosedProPSurfaceGroup p) (T : BranchedGaloisCover (Qb p) Y.Q) (hT : T.IsFreeOnPlacesWithGenus Y.g) (Ω : Type) [Field Ω] [Algebra T.KK Ω] [Algebra (Qb p) Ω] [IsScalarTower (Qb p) T.KK Ω] [IsAlgClosed Ω] [Algebra.IsAlgebraic T.KK Ω]
    (M : IntermediateField (Qb p) Ω) (hM : ∀ y, y ∈ M ↔ ∃ z, algebraMap T.KK Ω z = y ∧ ∀ q, T.af q z = z) : ∃ h : Ge M →* Y.Q, HyperbolicCurves.IsProPCurveGroup p ∅ h ∧
      (∀ s z, algebraMap T.KK Ω (T.af (h s) z) = s.1 (algebraMap T.KK Ω z)) ∧ ∀ x, (∀ s, h s = 1 → s.1 x = x) → x ∈ Set.range (algebraMap T.KK Ω) := by
  have : CharZero T.KK := charZero_of_injective_algebraMap (algebraMap (Qb p) T.KK).injective
  obtain ⟨c1, c2, c3⟩ := TowerLevels₃.fixedField_fg_trdeg_one (F := Qb p) (j := .id Y.Q) (π := 1) (fun σ => ⟨1, AlgEquiv.ext fun c => (σ.commutes c).symm⟩) T T.af T.lin.1 (fun _ => rfl) T.lin.2
    (algebraMap T.KK Ω) M (fun c => (IsScalarTower.algebraMap_apply _ _ _ c).symm) hM
  obtain ⟨u, hu⟩ := fin_hom (algebraMap M Ω) (algebraMap T.KK Ω) fun m => ((hM m.1).1 m.2).imp fun _ h => h.1
  let _ := u.toAlgebra
  have : IsScalarTower M T.KK Ω := IsScalarTower.of_algebraMap_eq fun m => (hu m).symm
  obtain ⟨c4, i, hic, his, hie, hif⟩ := fin_gal (M := M) (Ω := Ω) T.af T.inj T.lin.2
    (fun z hz => ⟨⟨_, (hM _).2 ⟨z, rfl, hz⟩⟩, (algebraMap T.KK Ω).injective (hu _)⟩) fun e m => by
      obtain ⟨z, hz, hz'⟩ := (hM m.1).1 m.2
      have : algebraMap M T.KK m = z := (algebraMap T.KK Ω).injective ((hu m).trans hz.symm)
      rw [this, hz']
  have hC : Cv M ∅ := ⟨c1, c2, c3, c4, Set.finite_empty⟩
  obtain ⟨σ, hσ⟩ := fin_cl (Algebra.ofId (Qb p) Ω)
  let h := i.comp (Ge M).subtype
  have hc : Continuous h := hic.comp continuous_subtype_val
  have hs : Function.Surjective h := fun q => let ⟨s, e⟩ := his q; ⟨⟨s, AbsoluteGenusZero.algEquiv_mem_geometricGroup s⟩, e⟩
  have hker : i.ker = h.ker.map (Ge M).subtype := Subgroup.ext fun s => ⟨fun H => ⟨⟨s, AbsoluteGenusZero.algEquiv_mem_geometricGroup s⟩, H, rfl⟩, fun ⟨t, ht, e⟩ => e ▸ ht⟩
  have : CharZero (algebraicClosure (Qb p) Ω) := charZero_of_injective_algebraMap (algebraMap (Qb p) _).injective
  have : IsAlgClosed (algebraicClosure (Qb p) Ω) := IsAlgClosed.of_ringEquiv (Qb p) _ σ
  obtain ⟨T', J, hT', hJ, hJa⟩ := fin_tr T hT σ
  let e : T'.KK →ₐ[algebraicClosure (Qb p) Ω] Ω := ⟨(algebraMap T.KK Ω).comp J.toRingHom, fun c => by
    obtain ⟨c, rfl⟩ := σ.surjective c
    exact (congrArg (algebraMap T.KK Ω) (hJ c)).trans ((IsScalarTower.algebraMap_apply _ _ _ c).symm.trans (hσ c).symm)⟩
  have he : ∀ z, e z = algebraMap T.KK Ω (J z) := fun _ => rfl
  have h2 : ∀ s z, e (T'.af (h s) z) = s.1 (e z) := fun s z => by rw [he, he, hJa]; exact hie _ _
  have hf : ∀ x, (∀ s, h s = 1 → s.1 x = x) → x ∈ Set.range (algebraMap T.KK Ω) := fun x H => hif x fun s hs => H ⟨s, AbsoluteGenusZero.algEquiv_mem_geometricGroup s⟩ hs
  have hR : Rep M h T' e := by
    refine ⟨fun x => ⟨?_, fun H => ?_⟩, h2⟩
    · rintro ⟨z, rfl⟩ s hs
      rw [← h2, MonoidHom.mem_ker.1 hs, map_one]
      rfl
    · obtain ⟨z, rfl⟩ := hf x H
      exact ⟨J.symm z, by rw [he, J.apply_symm_apply]⟩
  have hQ : IsStableUnramifiedProPQuotient M ∅ p h := ⟨hc, hs, fin_nu p hC (fun N o _ => Y.pro ⟨N, o⟩) hc hs hR hT', hker ▸ i.normal_ker⟩
  exact ⟨h, ⟨hC, hc, hs, (genusOverAlgebraicClosure_holds p _ Ω Y.Q M ∅ Y.g _ _ h Y.odd hC Y.sf hQ ⟨σ.symm.toRingHom⟩ T' e hR).1 hT'⟩, fun s => hie s.1, hf⟩
theorem ci_cst {F : Type} [Field F] [Algebra (Qb p) F] (γ : RingAut F) (b : ∀ c : ℚ_[p], γ (algebraMap (Qb p) F (algebraMap _ _ c)) = algebraMap (Qb p) F (algebraMap _ _ c)) :
    ∃ g : RingAut (Qb p), ∀ c, γ (algebraMap _ F c) = algebraMap _ F (g c) := by
  let _ : Algebra ℚ_[p] F := ((algebraMap (Qb p) F).comp (algebraMap ℚ_[p] _)).toAlgebra
  have : IsScalarTower ℚ_[p] (Qb p) F := .of_algebraMap_eq fun _ => rfl
  let g : F ≃ₐ[ℚ_[p]] F := .ofRingEquiv (f := γ) b
  exact ⟨(g.restrictNormal (Qb p)).toRingEquiv, fun c => (g.restrictNormal_commutes (Qb p) c).symm⟩
theorem ci_mu (Y : ClosedProPSurfaceGroup p) (T : BranchedGaloisCover (Qb p) Y.Q) (hT : T.IsFreeOnPlacesWithGenus Y.g) (τ : RingAut T.KK) (b : ∀ c : ℚ_[p], τ (algebraMap (Qb p) _ (algebraMap _ _ c)) = algebraMap (Qb p) _ (algebraMap _ _ c))
    (c : ∀ q, Commute τ (T.af q)) {n : ℕ} {z : Qb p} (hz : z ^ p ^ n = 1) : τ (algebraMap _ _ z) = algebraMap _ _ z := by
  obtain ⟨g, hg⟩ := ci_cst τ b
  obtain ⟨ζ, hζ⟩ := AbsoluteGrothendieck.CurveSurfaceGroup.exists_compatible_primitiveRoots p (Qb p)
  obtain ⟨l, m, a1, a2, o⟩ := FinitelyGeneratedFields.et_ex_one Y.sf
  have := (h2_action_iff_forall_om_comp_eq_mul Y.a Y.b 1 _).1 (SurfaceZariskiDensity.actsOnSecondHomologyBy_cyclotomicCharacter_of_Ov ⟨.id _⟩ T hT hζ (σ := g) (τ := τ) ⟨hg, fun d z => DFunLike.congr_fun (c d).eq z, by simp⟩) l m a1 a2
  have e : ((cyclotomicCharacter (Qb p) p g : ℤ_[p]ˣ) : ℤ_[p]) = 1 := by
    rw [o, mul_one] at this
    exact this.symm.trans o
  have : NeZero (p : Qb p) := ⟨by exact_mod_cast (Fact.out : p.Prime).ne_zero⟩
  rw [hg, cyclotomicCharacter.spec p g z hz, e, map_one, ZMod.val_one_eq_one_mod, ← pow_eq_pow_mod 1 hz, pow_one]
theorem ci_r0 {O : Type} [Group O] [TopologicalSpace O] [IsTopologicalGroup O] (ψ : O →* ℂ_[p]) (d : O) (n : ψ d ≠ 1) (H : Submodule ℂ_[p] (ψ.ker → ℂ_[p]))
    (hH : ∀ l, l ∈ H ↔ l ∈ AbsoluteGenusZero.PadicComplexHoms p ∅ ∧ ∀ (d : O) x, l (MulAut.conjNormal d x) = ψ d * l x) [Module.Finite ℂ_[p] (IR.TwistedFirstCohomology (ψ.comp (⊤ : Subgroup O).subtype))] :
    finrank ℂ_[p] H ≤ finrank ℂ_[p] (IR.TwistedFirstCohomology (ψ.comp (⊤ : Subgroup O).subtype)) := by
  let ψ' := ψ.comp (⊤ : Subgroup O).subtype
  let k : (⊤ : Subgroup O) → ψ.ker := fun y => ⟨y.1 * d * y.1⁻¹ * d⁻¹, by
    rw [MonoidHom.mem_ker, map_mul, map_mul, map_mul, mul_right_comm (ψ _), ← map_mul, mul_assoc, ← map_mul]; simp⟩
  have kc : Continuous k := Continuous.subtype_mk (by fun_prop) _
  let F : H →ₗ[ℂ_[p]] IR.ContinuousTwistedCocycles ψ' := (LinearMap.funLeft _ _ k).restrict fun l m => Submodule.subset_span ⟨((hH l).1 m).1.1.comp kc, fun u v => by
    change l (k _) = l (k u) + ψ u.1 * l (k v)
    rw [← ((hH l).1 m).2, add_comm, ← ((hH l).1 m).1.2.1]
    exact congrArg l (Subtype.ext (by simp [k, mul_assoc]))⟩
  have i : Function.Injective ((Submodule.mkQ ((IR.TwistedCoboundaries ψ').submoduleOf (IR.ContinuousTwistedCocycles ψ'))).comp F) := (injective_iff_map_eq_zero _).2 fun l o => by
    rw [LinearMap.comp_apply, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at o
    obtain ⟨a, w⟩ := Submodule.mem_span_singleton.1 (show (F l).1 ∈ IR.TwistedCoboundaries ψ' from o)
    refine Subtype.ext (funext fun y => ?_)
    have w : a * (ψ y.1 - 1) = l.1 (k ⟨y.1, trivial⟩) := congrFun w ⟨y.1, trivial⟩
    have v := ((hH _).1 l.2).1.2.1 (k ⟨y.1, trivial⟩) (MulAut.conjNormal d y)
    rw [← w, show ψ y.1 = 1 from y.2, ((hH _).1 l.2).2, show k ⟨y.1, trivial⟩ * MulAut.conjNormal d y = y from Subtype.ext (by simp [k, mul_assoc])] at v
    exact mul_left_cancel₀ (sub_ne_zero.2 n) (show _ * l.1 y = _ * 0 by linear_combination -v)
  exact LinearMap.finrank_le_finrank_of_injective i
open scoped MvPowerSeries.WithPiTopology in
theorem ci_rk (Y : ClosedProPSurfaceGroup p) (O : OpenSubgroup Y.Q) (ψ : O.toSubgroup →* ℂ_[p]) (c : Continuous ψ) (d : O.toSubgroup) (n : ψ d ≠ 1) (H : Submodule ℂ_[p] (ψ.ker → ℂ_[p]))
    (hH : ∀ l, l ∈ H ↔ l ∈ AbsoluteGenusZero.PadicComplexHoms p ∅ ∧ ∀ (d : O.toSubgroup) x, l (MulAut.conjNormal d x) = ψ d * l x) : finrank ℂ_[p] H ≤ O.toSubgroup.index * (2 * Y.g - 2) := by
  have : CompactSpace O.toSubgroup := isCompact_iff_compactSpace.1 O.isClosed.isCompact
  obtain ⟨h, x, sy⟩ := (systemsCocyclesSecondHomology_holds p Y O.toSubgroup).1 O.isOpen
  have e1 := ((systemsCocyclesSecondHomology_holds p Y O.toSubgroup).2 h x sy).1
  obtain ⟨-, z, -, sf⟩ := sy
  let Z : ClosedProPSurfaceGroup p := { Q := O.toSubgroup, g := h, a := _, b := _, odd := Y.odd, pro := exists_index_eq_prime_pow_of_isOpen Y _ O.isOpen, sf := sf }
  have pr : AbsoluteGrothendieck.SecondMomentDistributions.ProP p Z.Q := fun N o _ => Z.pro ⟨N, o⟩
  have a5 : ∀ k ∈ (MulAut.conj (G := Z.Q)).range, Continuous k ∧ ∀ l m : Z.Q →* Multiplicative ℤ_[p], Continuous l → Continuous m → om p (k ∘ Z.a) (k ∘ Z.b) l m = om p Z.a Z.b l m := by
    rintro _ ⟨q, rfl⟩
    exact ⟨show Continuous fun y => q * y * q⁻¹ by fun_prop, fun l m _ _ => by simp [om]⟩
  obtain ⟨h', x', χ, uv⟩ := IR.universalStatement_holds p Z.Q _ _ _ _ Y.odd pr Z.sf le_rfl a5 ⊤ isOpen_univ
  have e2 := ((systemsCocyclesSecondHomology_holds p Z ⊤).2 h' _ ⟨isOpen_univ, x', fun _ => rfl, uv.2.1⟩).1
  have cr : MarkedSurfaceGroups.IsOpenCharacteristicSubgroup (⊤ : Subgroup Z.Q) := ⟨isOpen_univ, fun _ _ _ _ => trivial⟩
  obtain ⟨f1, -, f3, -⟩ := IR.foxVectorStatement_holds p Z.Q _ _ _ _ Y.odd pr Z.sf le_rfl a5 ⊤ h' x' χ cr uv
  obtain ⟨⟨J, t, δ, j⟩, r⟩ := IR.foxMatrixStatement_of_foxVector IR.foxVectorStatement_holds p Z.Q _ _ _ _ Y.odd pr Z.sf le_rfl a5 ⊤ h' x' χ cr uv id IR.gi_id
  let ψ' : (⊤ : Subgroup O.toSubgroup) →* ℂ_[p] := ψ.comp (Subgroup.subtype _)
  obtain ⟨ev, c', e⟩ := f3 ((TrivSqZeroExt.inlHom ℂ_[p] ℂ_[p]).toMonoidHom.comp ψ') (TrivSqZeroExt.continuous_inl.comp (c.comp continuous_subtype_val))
  have e' : ∀ y, ψ' y = ((TrivSqZeroExt.fstHom ℂ_[p] ℂ_[p] ℂ_[p]).toRingHom.comp ev) (χ y) := fun y => congrArg TrivSqZeroExt.fst (DFunLike.congr_fun e y).symm
  obtain ⟨β⟩ := (r J t δ j _ ((TrivSqZeroExt.fstHom ℂ_[p] ℂ_[p] ℂ_[p]).toRingHom.comp ev) ψ' (TrivSqZeroExt.continuous_fst.comp c') (MonoidHom.ext e') (by
      by_contra! u
      simp only [isUnit_iff_ne_zero, not_not] at u
      obtain ⟨α, -, w⟩ := f1 ⟨d, trivial⟩
      refine n ((e' ⟨d, trivial⟩).trans ?_)
      rw [sub_eq_iff_eq_add.1 w.symm, map_add, map_sum, map_one]
      simp only [map_mul, u, mul_zero, Finset.sum_const_zero, zero_add])).1
  have := Module.Finite.of_basis β
  refine (ci_r0 ψ d n H hH).trans ?_
  rw [finrank_eq_card_basis β, Fintype.card_fin, e2, Subgroup.index_top, show Z.g = h from rfl, e1, show 2 * Y.g - 2 = 2 * (Y.g - 1) by omega, Nat.mul_left_comm]
  omega
open scoped Pointwise in
theorem ci_grp {Q E R : Type} [Group Q] [TopologicalSpace Q] [CompactSpace Q] [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E] [TotallyDisconnectedSpace E] [Monoid R]
    {j : Q →* E} (jc : Continuous j) (ji : Function.Injective j) [j.range.Normal] (z : ∀ c : Q, (∀ s, s * c = c * s) → c = 1) (O : Subgroup Q) (ψ : O →* R)
    (o : IsOpen (ψ.ker.map O.subtype : Set Q)) : ∃ (W : OpenSubgroup E) (χ : W.toSubgroup →* R), IsOpen (χ.ker : Set W.toSubgroup) ∧ (∀ x, j x ∈ W ↔ x ∈ O) ∧ (∀ (x : O) w, w.1 = j x → χ w = ψ x) ∧
      (∀ e, (∀ x, j x = e * j x * e⁻¹) → e ∈ W) ∧ ∀ w, ∃ x, χ w = ψ x := by
  let Z := Subgroup.centralizer (j.range : Set E)
  have k : IsCompact ((Z : Set E) * j '' (ψ.ker.map O.subtype : Set Q)ᶜ) := (Set.isClosed_centralizer _).isCompact.mul (o.isClosed_compl.isCompact.image jc)
  obtain ⟨V, hV⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one k.isClosed.isOpen_compl (by
    rintro ⟨a, m, _, ⟨x, n, rfl⟩, e⟩
    have : j x ∈ Z := eq_inv_of_mul_eq_one_right e ▸ inv_mem m
    exact n (z x (fun s => ji (by rw [map_mul, map_mul]; exact this _ ⟨s, rfl⟩)) ▸ one_mem _))
  have := V.isNormal'
  let P := Z ⊔ V.toSubgroup
  have po : IsOpen (P : Set E) := Subgroup.isOpen_mono le_sup_right V.isOpen'
  have pk : ∀ x, j x ∈ P → x ∈ ψ.ker.map O.subtype := fun x m => by_contra fun n => by
    obtain ⟨a, s, b, t, e⟩ := (Subgroup.mul_normal Z V.toSubgroup).le m
    exact hV t ⟨a⁻¹, inv_mem s, _, ⟨x, n, rfl⟩, by simp [← e]⟩
  let W := O.map j ⊔ P
  have a : ∀ w : W, ∃ x : O, (j x)⁻¹ * w ∈ P := fun w => by
    obtain ⟨_, ⟨x, s, rfl⟩, b, t, e⟩ := (Subgroup.mul_normal (O.map j) P).le w.2
    exact ⟨⟨x, s⟩, by simpa [← e] using t⟩
  choose v hv using a
  have u : ∀ (w : W) (x : O), (j x)⁻¹ * w ∈ P → ψ (v w) = ψ x := fun w x m => by
    obtain ⟨y, s, e⟩ := pk (x.1⁻¹ * v w) (by simpa using mul_mem m (inv_mem (hv w)))
    rw [show v w = x * y from Subtype.ext (by simp [show y.1 = _ from e]), map_mul, show ψ y = 1 from s, mul_one]
  let χ : W →* R := ⟨⟨fun w => ψ (v w), (u 1 1 (by simp)).trans ψ.map_one⟩, fun a b => (u _ (v a * v b) (by
    convert mul_mem (Subgroup.Normal.conj_mem' inferInstance _ (hv a) (j (v b))) (hv b) using 1
    simp [mul_assoc])).trans (map_mul _ _ _)⟩
  refine ⟨⟨W, Subgroup.isOpen_mono le_sup_right po⟩, χ, Subgroup.isOpen_mono (H₁ := P.subgroupOf W) (fun w m => (u w 1 (by simpa [Subgroup.mem_subgroupOf] using m)).trans ψ.map_one) (po.preimage continuous_subtype_val),
    fun x => ⟨fun m => ?_, fun m => Subgroup.mem_sup_left ⟨x, m, rfl⟩⟩, fun x w e => u w x (by simp [e]), fun e m => Subgroup.mem_sup_right (Subgroup.mem_sup_left ?_), fun w => ⟨_, rfl⟩⟩
  · obtain ⟨y, -, e⟩ := pk ((v ⟨_, m⟩).1⁻¹ * x) (by simpa using hv ⟨_, m⟩)
    exact (mul_mem_cancel_left (inv_mem (v ⟨_, m⟩).2)).1 (e ▸ y.2)
  · rintro _ ⟨x, rfl⟩
    exact eq_mul_inv_iff_mul_eq.1 (m x)
theorem ci_inj {R G H V : Type} [Field R] [AddCommGroup H] [Module R H] [AddCommGroup V] [Module R V] {η : G → End R H} {ρ : G → End R V} (a : Algebra.adjoin R (Set.range η) = ⊤)
    {A : H →ₗ[R] V} (e : ∀ g, A ∘ₗ η g = ρ g ∘ₗ A) (n : A ≠ 0) : Function.Injective A := (injective_iff_map_eq_zero _).2 fun l o => by_contra fun m => n (LinearMap.ext fun l' => by
  have k : ∀ t ∈ Algebra.adjoin R (Set.range η), ∀ l, A l = 0 → A (t l) = 0 := fun t i => by
    induction i using Algebra.adjoin_induction with
    | mem t i => obtain ⟨g, rfl⟩ := i; exact fun l o => (LinearMap.congr_fun (e g) l).trans (by simp [o])
    | algebraMap r => exact fun l o => by simp [o]
    | add s t _ _ a b => exact fun l o => by simp [a l o, b l o]
    | mul s t _ _ a b => exact fun l o => a _ (b l o)
  obtain ⟨f, w⟩ := not_forall.1 (mt (Module.forall_dual_apply_eq_zero_iff R l).1 m)
  simpa [w] using k (f.smulRight l') (a ▸ trivial) l o)
theorem ci_span {R H V : Type} [Field R] [AddCommGroup H] [Module R H] [AddCommGroup V] [Module R V] {η : End R H} {ρ : End R V} {B : Set (H →ₗ[R] V)} (e : ∀ T ∈ B, T ∘ₗ η = ρ ∘ₗ T)
    {A} (m : A ∈ Submodule.span R B) : A ∘ₗ η = ρ ∘ₗ A :=
  Submodule.span_induction e (by simp) (fun _ _ _ _ a b => by rw [LinearMap.add_comp, LinearMap.comp_add, a, b]) (fun _ _ _ a => by rw [LinearMap.smul_comp, LinearMap.comp_smul, a]) m
theorem exists_hilbert90_resolvent {L Ω R : Type} [Field L] [Field Ω] [Algebra L Ω] [IsGalois L Ω] [Field R] (χ : (Ω ≃ₐ[L] Ω) →* R) (o : IsOpen (χ.ker : Set (Ω ≃ₐ[L] Ω))) {q : ℕ} [NeZero q] {d} (hd : IsPrimitiveRoot (χ d) q)
    (hq : ∀ γ, χ γ ^ q = 1) {ζ : L} (hζ : IsPrimitiveRoot ζ q) : ∃ y ≠ 0, d y = algebraMap L Ω ζ * y ∧ y ^ q ∈ Set.range (algebraMap L Ω) ∧ ∀ γ, γ y = y ↔ χ γ = 1 := by
  let W : ClosedSubgroup (Ω ≃ₐ[L] Ω) := ⟨χ.ker, χ.ker.isClosed_of_isOpen o⟩
  let E := fixedField χ.ker
  have h : ∀ s t, χ s = χ t ↔ ∀ x : E, s x = t x := fun s t => by
    rw [eq_comm, χ.eq_iff]
    refine (SetLike.ext_iff.1 (InfiniteGalois.fixingSubgroup_fixedField W) _).symm.trans ((mem_fixingSubgroup_iff _ _).trans ?_)
    exact ⟨fun m x => (s.symm_apply_eq.1 (m x x.2)).symm, fun m x n => s.symm_apply_eq.2 (m ⟨x, n⟩).symm⟩
  let c : Fin q → E →* Ω := fun i => ((d ^ i.1 : Ω ≃ₐ[L] Ω) : Ω →* Ω).comp (E.val : E →* Ω)
  have li := (linearIndependent_monoidHom E Ω).comp c fun i k e => Fin.ext (hd.pow_inj i.2 k.2 (by
    rw [← map_pow, ← map_pow]; exact (h _ _).2 fun x => DFunLike.congr_fun e x))
  obtain ⟨x, hx⟩ := Function.ne_iff.1 fun e => one_ne_zero ((by simp : (1 : Ω) = _).trans (Fintype.linearIndependent_iff.1 li (fun i => algebraMap L Ω (ζ⁻¹ ^ i.1)) e 0))
  obtain ⟨y, hy⟩ : ∃ y, y = ∑ i ∈ Finset.range q, ζ⁻¹ ^ i • (d ^ i) x := ⟨_, rfl⟩
  have y0 : y ≠ 0 := by
    rw [hy, Finset.sum_range]
    simpa [c, Algebra.smul_def] using hx
  have z0 := hζ.ne_zero (NeZero.ne q)
  have dy : d y = ζ • y := by
    have := (Finset.sum_range_succ (fun i => ζ⁻¹ ^ i • (d ^ i) x) q).symm.trans (Finset.sum_range_succ' _ q)
    rw [(h (d ^ q) (d ^ 0)).1 (by simp [hq]), hζ.inv.pow_eq_one, pow_zero ζ⁻¹, add_left_inj, ← hy] at this
    conv_rhs => rw [this]
    rw [hy, map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, smul_smul, pow_succ', mul_inv_cancel_left₀ z0, pow_succ', AlgEquiv.mul_apply]
  have dn : ∀ n : ℕ, (d ^ n) y = ζ ^ n • y := fun n => by
    induction n with
    | zero => simp
    | succ n i => rw [pow_succ, AlgEquiv.mul_apply, dy, map_smul, i, smul_smul, pow_succ']
  have ye : y ∈ E := fun g => by
    change g.1 y = y
    rw [hy, map_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [map_smul, ← AlgEquiv.mul_apply, (h _ (d ^ i)).1 (by rw [map_mul, show χ g = 1 from g.2, one_mul])]
  have a : ∀ γ, ∃ n, χ γ = χ d ^ n ∧ γ y = ζ ^ n • y := fun γ => by
    obtain ⟨n, -, e⟩ := hd.eq_pow_of_pow_eq_one (hq γ)
    exact ⟨n, e.symm, ((h γ (d ^ n)).1 (by rw [map_pow, e]) ⟨y, ye⟩).trans (dn n)⟩
  refine ⟨y, y0, dy.trans (Algebra.smul_def _ _), (InfiniteGalois.mem_range_algebraMap_iff_fixed _).2 fun γ => ?_, fun γ => ?_⟩ <;> obtain ⟨n, e, f⟩ := a γ
  · rw [map_pow, f, smul_pow, pow_right_comm, hζ.pow_eq_one, one_pow, one_smul]
  · rw [e, f, hd.pow_eq_one_iff_dvd, ← hζ.pow_eq_one_iff_dvd]
    exact ⟨fun o => smul_left_injective L y0 (o.trans (one_smul _ _).symm), fun o => by rw [o, one_smul]⟩
theorem hasConjugateTails_map {F F' : Type} [Field F] [Algebra (Qb p) F] [Field F'] [Algebra (Qb p) F'] (ε : F →ₐ[Qb p] F') {Γ : Set (RingAut F)} {Γ' : Set (RingAut F')} {C : IntermediateField (Qb p) F} {C' : IntermediateField (Qb p) F'}
    {d : RingAut F} {d' : RingAut F'} {m n} (g : ∀ τ ∈ Γ, ∃ γ ∈ Γ', ∀ z, γ (ε z) = ε (τ z))
    (c : ∀ z, z ∈ C' ↔ ∃ w ∈ C, ε w = z) (e : ∀ z, d' (ε z) = ε (d z)) (t : HasConjugateTails Γ C d m n) : HasConjugateTails Γ' C' d' m n := by
  obtain ⟨r, r1, w, w1, U, t1, t2, t3, t4, t5, t6, γ, t7⟩ := t
  obtain ⟨V, v1, v2⟩ := IsLocalRing.exists_factor_valuationRing (ε.toRingHom.comp U.subtype)
  have a : ∀ z, ε z ∈ V ↔ z ∈ U := fun z => ⟨fun o => (U.mem_or_inv_mem z).elim id fun i => by
    by_cases z0 : z = 0
    · exact z0 ▸ zero_mem U
    obtain ⟨b, hb⟩ := (v2.1 ⟨_, i⟩ (.of_mul_eq_one ⟨_, o⟩ (Subtype.ext (show ε z⁻¹ * ε z = 1 by rw [← map_mul, inv_mul_cancel₀ z0, map_one])))).exists_right_inv
    exact (inv_injective (eq_inv_of_mul_eq_one_left (congrArg Subtype.val hb)) : z = b.1) ▸ b.2, fun o => v1 ⟨z, o⟩⟩
  have b : ∀ z z', z' = ε z → U.valuation z < 1 → V.valuation z' < 1 := fun z z' o => by
    rw [o, FinitelyGeneratedFields.valuation_lt_one_iff_eq_zero_or_inv_not_mem₁₂, FinitelyGeneratedFields.valuation_lt_one_iff_eq_zero_or_inv_not_mem₁₂, ← map_inv₀, a, map_eq_zero]; exact id
  have b' : ∀ z z', z' = ε z → U.valuation z = 1 → V.valuation z' = 1 := fun z z' o => by
    rw [o, eq_iff_le_not_lt, eq_iff_le_not_lt, FinitelyGeneratedFields.valuation_lt_one_iff_eq_zero_or_inv_not_mem₁₂, FinitelyGeneratedFields.valuation_lt_one_iff_eq_zero_or_inv_not_mem₁₂, ← map_inv₀, a, map_eq_zero, V.valuation_le_one_iff, U.valuation_le_one_iff, a]; exact id
  have en : ∀ (k : ℕ) z, (d' ^ k) (ε z) = ε ((d ^ k) z) := fun k => by
    induction k with
    | zero => exact fun _ => rfl
    | succ k i => exact fun z => by rw [pow_succ, pow_succ, RingAut.mul_apply, RingAut.mul_apply, e, i]
  choose f f1 f2 using g
  refine ⟨ε r, (c _).2 ⟨r, r1, rfl⟩, ε w, (c _).2 ⟨w, w1, rfl⟩, V, fun x => ⟨by rw [← ε.commutes, a]; exact (t1 x).1, fun o => b' _ _ (by simp) ((t1 x).2 o)⟩, (a w).2 t2, b _ _ (by simp) t3, by rw [e, t4],
    b _ _ (by simp [en]) t5, fun z o u => ?_, fun i => ⟨_, f1 _ (γ i).2⟩, fun i k o => ?_⟩
  · obtain ⟨z, o', rfl⟩ := (c z).1 o
    obtain ⟨u1, u2⟩ := t6 z o' ((a z).1 u)
    obtain ⟨x, x1, y, y1, x2, y2⟩ := u2 _ rfl
    refine ⟨by rw [en, a]; exact u1, fun A hA => ?_⟩
    have l : Subring.closure ({r, w} ∪ algebraMap (Qb p) F '' {c | ‖c‖ ≤ 1}) ≤ A.comap ε.toRingHom := Subring.closure_le.2 (by
      rintro _ ((rfl | rfl) | ⟨x, i, rfl⟩) <;> refine hA.ge (Subring.subset_closure ?_)
      exacts [.inl (.inl rfl), .inl (.inr rfl), .inr ⟨x, i, (ε.commutes x).symm⟩])
    exact ⟨ε x, l x1, ε y, l y1, b' _ _ rfl x2, b _ _ (by simp) y2⟩
  · obtain ⟨σ, s, x, x1, x2⟩ := t7 i k o
    refine ⟨_, f1 σ s, x, x1, fun l z o u => ?_⟩
    obtain ⟨z, o', rfl⟩ := (c z).1 o
    refine b _ _ ?_ (x2 l z o' ((a z).1 u))
    obtain ⟨z, rfl⟩ := (γ l).1.surjective z
    have i : ∀ {K : Type} [Field K] (s : RingAut K) z, s⁻¹ (s z) = z := fun s => s.symm_apply_apply
    simp only [RingAut.mul_apply, map_sub]
    rw [i, ← en, ← f2 _ (γ l).2, ← f2 _ (γ l).2, i, f2 _ s]
end ProPGrothendieck.CurveTowers.M
