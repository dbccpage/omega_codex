import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Monodromy.LemmasPart07.Part02
import Gln.AnabelianGeometry.AtEveryPrime.ProPGrothendieckConjecture.IrreducibleLayers.SurfaceGroupCase.Jets.DualBasis
import Gln.AnabelianGeometry.AtEveryPrime.ProPGrothendieckConjecture.IrreducibleLayers.SurfaceGroupCase.Layers.Frame
import Gln.AnabelianGeometry.AtEveryPrime.ProPGrothendieckConjecture.IrreducibleLayers.SurfaceGroupCase.Jets.PolynomialDegree
import Gln.AnabelianGeometry.AtEveryPrime.ProPGrothendieckConjecture.IrreducibleLayers.SurfaceGroupCase.Lemmas.Part03
import Gln.AnabelianGeometry.AtEveryPrime.ProPGrothendieckConjecture.InfiniteGeometricImage.OuterAutomorphisms.Main
import Gln.AnabelianGeometry.AtEveryPrime.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.Assembly.Part03
import Gln.AnabelianGeometry.AtEveryPrime.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.Eigenfunctions.EigenvalueSum
import Gln.AnabelianGeometry.AtEveryPrime.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.UniformAction.SumOfConjugates
import Gln.AnabelianGeometry.AtEveryPrime.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.Assembly.OpenImageReduction
import Gln.AnabelianGeometry.AtEveryPrime.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.Eigenfunctions.ExtensionByZero
import Gln.AnabelianGeometry.AtEveryPrime.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.Eigenfunctions.ZeroWeight
import Gln.AnabelianGeometry.AtEveryPrime.ProPGrothendieckConjecture.MarkedGroups.GeometricInertiaDescent.Main
import Gln.AnabelianGeometry.AtEveryPrime.ProPGrothendieckConjecture.Monodromy.LemmasPart07.Statement


noncomputable section

namespace ProPGrothendieck.MonodromyTensorLemmas.T
open Filter Topology Matrix AbsoluteGrothendieck AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions ProPGrothendieck.SurfaceGroupOuterActions ProPGrothendieck.SurfaceGroupOuterActions.C ProPGrothendieck.IR ProPGrothendieck.MarkedSurfaceGroups
variable {p : ℕ} [hp : Fact p.Prime] {X : SurfaceGroupOuterActions.FrAtEveryPrime p} {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] {pr : E →* X.E} {rb : X.E →* padicAbsGaloisGroup p} (c1 : Continuous pr) (c2 : Continuous rb)
  (o : IsOpen ((rb.comp pr).range : Set (padicAbsGaloisGroup p))) (k1 : ∀ q, rb (X.j q) = 1 ∧ X.j q ∈ pr.range) (k2 : ∀ e, rb (pr e) = 1 → pr e ∈ X.j.range)
include c1 c2 o k1 k2

theorem th_s_atEveryPrime : ∃ (H : Subgroup (padicInertiaSubgroup p)) (s : H →* X.E), IsOpen (H : Set (padicInertiaSubgroup p)) ∧ Continuous s ∧ ∀ t, rb (s t) = t ∧ s t ∈ pr.range := by
  let E' := pr.range ⊓ (padicInertiaSubgroup p).comap rb
  have : CompactSpace E' := isCompact_iff_compactSpace.1 ((isCompact_range c1).inter_right ((padicInertiaSubgroup_closed p).preimage c2))
  let f : E' →* padicInertiaSubgroup p := (rb.comp E'.subtype).codRestrict _ fun x => x.2.2
  have o' : IsOpen (f.range : Set (padicInertiaSubgroup p)) := Subgroup.isOpen_mono (H₁ := (rb.comp pr).range.comap (padicInertiaSubgroup p).subtype) (fun t ⟨e, b⟩ => ⟨⟨pr e, ⟨e, rfl⟩, (congrArg (· ∈ padicInertiaSubgroup p) b).mpr t.2⟩, Subtype.ext b⟩) (o.preimage continuous_subtype_val)
  let i : X.Q →* f.rangeRestrict.ker := (X.j.codRestrict E' fun q => Subgroup.mem_inf.2 ⟨(k1 q).2, show rb _ ∈ padicInertiaSubgroup p from (k1 q).1 ▸ one_mem _⟩).codRestrict _ fun q => Subtype.ext (Subtype.ext (k1 q).1)
  obtain ⟨s, a, b⟩ := InertiaProjectiveLifting.inertiaProjectiveProP_holds p f.range E' f.rangeRestrict o' (((c2.comp continuous_subtype_val).subtype_mk _).subtype_mk _) f.rangeRestrict_surjective fun N u v => by
    rw [← N.index_comap_of_surjective (f := i)]
    · exact X.pro _ (u.preimage ((X.con.1.subtype_mk _).subtype_mk _)) inferInstance
    rintro ⟨⟨_, ⟨e, rfl⟩, l⟩, m⟩
    exact (k2 e (congrArg (·.1.1) m)).imp fun q w => Subtype.ext (Subtype.ext w)
  exact ⟨_, E'.subtype.comp s, o', continuous_subtype_val.comp a, fun t => ⟨congrArg (·.1.1) (b t), (s t).2.1⟩⟩

theorem th_c_atEveryPrime : ∃ (A : ℕ) (F : Module.End ℂ_[p] X.F),
    (∀ N l, IsOpenCharacteristicSubgroup N → IsZeroExtendedHom N l → IsZeroExtendedHom N (F l) ∧ (∀ N' ≤ N, IsOpenCharacteristicSubgroup N' → F (Set.indicator N' l) = Set.indicator N' (F l)) ∧ ∀ m ≤ (1 : ℕ), (∀ᶠ e in 𝓝 1, ∀ u ∈ N, l (X.κ (pr e) u) = zC p (padicCyclotomicChar (rb (pr e)) : ℤ_[p]ˣ) ^ m * rb (pr e) • l u) → F l = 0) ∧
    (∀ O, IsOpenCharacteristicSubgroup O → ∃ C : ℝ, ∀ n, ∃ N, (∀ y, y ∈ N ↔ y ∈ O ∧ ∀ f : X.Q → ZMod (p ^ n), IsZeroExtendedHom O f → f y = 0) ∧ IsOpenCharacteristicSubgroup N ∧ ∀ l (ρ : ℝ), IsZeroExtendedHom N l → (∀ y, ‖l y‖ ≤ ρ) → ∀ y, ‖F l y‖ ≤ C * p ^ (n * A) * ρ) ∧
    ((∀ N l, IsOpenCharacteristicSubgroup N → IsZeroExtendedHom N l → F l = 0) → SurfaceGroupOuterActions.K.HasWeightsZeroOneAlong p (fun e => X.κ (pr e)) (fun e => rb (pr e)) Set.univ) := by
  obtain ⟨H, s, oH, cs, hs⟩ := th_s_atEveryPrime c1 c2 o k1 k2
  obtain ⟨Θ, nt, se⟩ := se_holds₂_atEveryPrime p H X.odd oH
  obtain ⟨T, oT, hT, -⟩ := inducedOperatorExists_holds_atEveryPrime p X (Θ _ ((characterMatrixRep X.χ).comp s) () ()) (fun ι _ _ ρ => Θ ι (ρ.comp s)) ⟨fun ρ h => by rw [show ρ = characterMatrixRep X.χ from MonoidHom.ext fun e => Matrix.ext fun _ _ => h e], fun ι κ _ _ _ _ ρ ρ' a b =>
    (nt.2 ι κ _ _ (a.comp cs) (b.comp cs)).imp (fun h A e => h A ((cs.tendsto' 1 1 (map_one s)).eventually e)) fun h r e => h _ fun _ => e _⟩
  obtain ⟨C, A, hC⟩ := lp_holds_atEveryPrime.1 p H X.odd oH
  have st : ∀ {N : Subgroup X.Q}, IsOpenCharacteristicSubgroup N → IsOpenActionStableSubgroupAtEveryPrime N := fun c => ⟨c.1, fun e => c.2 _ (continuous_action_map_atEveryPrime e)⟩
  have cr := c2.comp c1
  have ev : ∀ {d} {ρ : X.E →* Matrix (Fin d) (Fin d) ℚ_[p]} {P : E → Prop}, SurfaceGroupOuterActions.IsOuterRepresentationAtEveryPrime ρ → (∀ᶠ e in 𝓝 1, P e) → ∀ᶠ t : H in 𝓝 1, ∃ e, P e ∧ rb (pr e) = t.1.1 ∧ ρ (s t) = ρ (pr e) := fun {d ρ P} h u => by
    obtain ⟨U, hU⟩ := exists_openNormal_integral_commuting_atEveryPrime h
    filter_upwards [ht_ev (r := rb.comp pr) cr o H (u.and ((c1.tendsto' 1 1 (map_one pr)).eventually U.mem_nhds_one)), (cs.tendsto' 1 1 (map_one s)).eventually U.mem_nhds_one] with t ⟨e, ⟨a, b⟩, c⟩ v
    obtain ⟨x, e', y⟩ := hs t
    obtain ⟨q, z⟩ := k2 (e⁻¹ * e') (by rw [map_mul, map_mul, y, x, map_inv, map_inv, show rb (pr e) = _ from c, inv_mul_cancel])
    rw [map_mul, map_inv, y] at z
    exact ⟨e, a, c, by rw [← mul_inv_cancel_left (pr e) (s t), map_mul, (hU _ (mul_mem (inv_mem b) v)).2.1 q (z ▸ rfl), mul_one]⟩
  have eF : ∀ {d} {ρ : X.E →* Matrix (Fin d) (Fin d) ℚ_[p]} {φ}, TransformsByAtEveryPrime ρ φ → ∀ c, (T + 1 : Module.End _ _) (cbAtEveryPrime φ c) = cbAtEveryPrime φ (Θ _ (ρ.comp s) *ᵥ c + c) := fun {_ ρ φ} t c => (congrArg (· + _) (oT _ ρ φ t c)).trans ((ntLAtEveryPrime φ).map_add ..).symm
  have ho : ∀ {N l}, IsOpenCharacteristicSubgroup N → IsZeroExtendedHom N l → IsZeroExtendedHom N (T l) ∧ IsZeroExtendedHom N ((T + 1 : Module.End _ _) l) ∧ ∀ N' ≤ N, IsOpenCharacteristicSubgroup N' → T (Set.indicator N' l) = Set.indicator N' (T l) := fun {N l} c h => by
    obtain ⟨-, d, ρ, φ, t, m⟩ := (layerCohomology_holds_atEveryPrime.1 p X N).2 (st c)
    obtain ⟨-, -, -, -, -, -, hh, -⟩ := layerCohomology_holds_atEveryPrime.2 p X _ ρ φ N t m
    refine and_assoc.1 ⟨let ⟨x, e⟩ := (hh l).2 h; e ▸ ⟨(hh _).1 ⟨_, oT _ ρ φ t x⟩, (hh _).1 ⟨_, eF t x⟩⟩, fun N' le c' => ?_⟩
    obtain ⟨-, a, b⟩ := hT N' 2 (subgroupCharFunctionAtEveryPrime N') l c'.1 (degreeBelow_subgroupCharFunction_atEveryPrime c'.1 1) (polynomialOnSubgroup_mono_atEveryPrime (polynomial_two_of_isZeroExtendedHom_atEveryPrime N l h) le le_rfl)
    have : ∀ l : X.F, Set.indicator N' l = subgroupCharFunctionAtEveryPrime N' * l := fun l => funext fun x => by by_cases i : x ∈ N' <;> simp [subgroupCharFunctionAtEveryPrime, i]
    rw [this, this, a, b (isLocallyConstant_subgroupCharFunction_atEveryPrime c'.1), zero_mul, zero_add]
  refine ⟨A * 2, T * (T + 1), fun N l c h => ⟨(ho c (ho c h).2.1).1, fun N' le c' => (congrArg T ((congrArg (· + Set.indicator N' l) ((ho c h).2.2 N' le c')).trans (Set.indicator_add' ..).symm)).trans ((ho c (ho c h).2.1).2.2 N' le c'), fun k k1 u => ?_⟩, fun O c => ?_, fun h O f cf => ?_⟩
  · obtain ⟨-, d, ρ, φ, t, m⟩ := (layerCohomology_holds_atEveryPrime.1 p X N).2 (st c)
    obtain ⟨-, rp, -, -, -, inj, hh, -⟩ := layerCohomology_holds_atEveryPrime.2 p X _ ρ φ N t m
    obtain ⟨x, rfl⟩ := (hh l).2 h
    have := senEigenvectors_of_senTheoryOnInertia_atEveryPrime se_holds₂_atEveryPrime p H _ (ρ.comp s) _ (-(k : ℤ)) x X.odd oH (t.1.comp cs) (((se _ _ (t.1.comp cs)).1 _).2 rfl) ((ev rp u).mono fun τ ⟨e, a, b, c'⟩ => by
      rw [_root_.zpow_neg, zpow_natCast, eq_inv_smul_iff₀ (pow_ne_zero _ ((cH τ).isUnit.map (zC p)).ne_zero)]
      refine inj (funext fun q => (em (q ∈ N)).elim (fun i => (congrFun ((ntLAtEveryPrime φ).map_smul ..) q).trans ?_) fun i => (((hh _).1 ⟨_, rfl⟩).2.1 q i).trans (h.2.1 q i).symm)
      have := a _ ((st c).2 (pr e)⁻¹ q i)
      rw [← MulAut.mul_apply, ← map_mul, mul_inv_cancel, map_one, b, ← cb_galois_smul_atEveryPrime, ← combination_mulVec_of_transformsBy_atEveryPrime t, ← c'] at this
      exact this.symm)
    rw [Module.End.mul_apply, eF t, oT _ ρ φ t, mulVec_add, this, mulVec_smul, this]
    exact (congrArg (cbAtEveryPrime φ) (by interval_cases k <;> simp)).trans (ntLAtEveryPrime φ).map_zero
  · obtain ⟨L, hL⟩ := abelianTowerOverLayer_holds_atEveryPrime p X O c
    refine ⟨(|C| * (2 * L) ^ A + 1) ^ 2, fun n => (hL n).imp fun N ⟨a, c, ly, _⟩ => ⟨a, c, fun l ε h b => ?_⟩⟩
    obtain ⟨d, ρ, φ, x, t, hx, b1, sp, b'⟩ := bd_bas_atEveryPrime (st c) 2
    have U := bd_up_atEveryPrime ((layerCohomology_holds_atEveryPrime.1 p X N).2 (st c)).1 ly t b' hx b1
    have bd := hC _ (ρ.comp s) _ _ (t.1.comp cs) ⟨fun e => U.1 _, fun l e i j => by simpa [Function.comp_def] using U.2 (l.map s) (by simpa using e) i j⟩ (((se _ _ (t.1.comp cs)).1 _).2 rfl)
    have p1 : (1 : ℝ) ≤ p ^ (n * A) := one_le_pow₀ (by exact_mod_cast hp.out.pos)
    have k : ∀ l (ε : ℝ), IsZeroExtendedHom N l → (∀ y, ‖l y‖ ≤ ε) → ∀ y, ‖T l y‖ ≤ (|C| * (2 * L) ^ A + 1) * p ^ (n * A) * ε := fun l ε h b y => by
      obtain ⟨v, rfl⟩ := sp l (polynomial_two_of_isZeroExtendedHom_atEveryPrime N l h)
      have e0 := (norm_nonneg _).trans (b y)
      rw [oT _ ρ φ t]
      refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun i _ => (norm_smul ..).trans_le ((mul_le_of_le_one_left (norm_nonneg _) (b1 i y)).trans ?_)
      rw [mulVec, dotProduct]
      refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun j _ => (norm_mul ..).trans_le (mul_le_mul ((bd i j).trans ?_) (by simpa [cbAtEveryPrime, hx] using b (x j)) (norm_nonneg _) (by positivity))
      push_cast
      rw [← mul_assoc, mul_pow, ← pow_mul, ← mul_assoc]
      gcongr
      exact (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)).trans (lt_add_one _).le
    exact fun y => (k _ _ (ho c h).2.1 (fun y => (IsUltrametricDist.norm_add_le_max ..).trans (max_le (k l ε h b y) ((b y).trans (le_mul_of_one_le_left ((norm_nonneg _).trans (b y))
      (one_le_mul_of_one_le_of_one_le (le_add_of_nonneg_left (by positivity)) p1))))) y).trans_eq (by ring)
  obtain ⟨N, le, c⟩ := VirtuallySolubleAction.exists_characteristic_le_of_isProPSurfaceGroup X.pro X.sf _ O.isOpen
  obtain ⟨-, d, ρ, φ, t, m⟩ := (layerCohomology_holds_atEveryPrime.1 p X N).2 (st c)
  obtain ⟨-, rp, -, -, -, inj, hh, -⟩ := layerCohomology_holds_atEveryPrime.2 p X _ ρ φ N t m
  obtain ⟨U, hU⟩ := exists_openNormal_integral_commuting_atEveryPrime rp
  let V := U.toSubgroup.comap pr
  have oV : IsOpen (V : Set E) := U.isOpen.preimage c1
  have : CompactSpace V := isCompact_iff_compactSpace.1 (Subgroup.isClosed_of_isOpen _ oV).isCompact
  obtain ⟨Ξ, a, b, -⟩ := (p0_holds_atEveryPrime p X.odd).fp V _ ((rb.comp pr).comp V.subtype) ((ρ.comp pr).comp V.subtype) (cr.comp continuous_subtype_val)
    (by rw [MonoidHom.range_comp, Subgroup.range_subtype]; exact ht_open cr o _ oV) ((t.1.comp c1).comp continuous_subtype_val) (fun e => (hU _ e.2).1) fun e i => let ⟨q, z⟩ := k2 e i; (hU _ e.2).2.1 q (z ▸ rfl)
  obtain ⟨P, a⟩ := (nv_preimage_coe_iff V oV Set.univ (rb.comp pr) (ρ.comp pr) _).1 a
  obtain rfl : Ξ = Θ _ (ρ.comp s) := ((se _ _ (t.1.comp cs)).1 _).1 ⟨P, (ev rp a).mono fun τ ⟨e, u, i, j⟩ => by
    have := u trivial
    rw [MonoidHom.comp_apply, MonoidHom.comp_apply, ← j, i] at this
    exact this⟩
  obtain ⟨w, P, hw, hP⟩ := SurfaceGroupOuterActions.K.exists_diagonal_of_mul_self_eq_neg (Θ _ (ρ.comp s)) (eq_neg_of_add_eq_zero_left (ext_of_mulVec_single fun i => inj (by
    rw [add_mulVec, ← mulVec_mulVec, ← mulVec_add, ← oT _ ρ φ t, ← eF t, zero_mulVec]; exact (h N _ c ((hh _).1 ⟨_, rfl⟩)).trans (ntLAtEveryPrime φ).map_zero.symm)))
  exact mem_span_cyclotomic_eigenhoms_atEveryPrime layerCohomology_holds_atEveryPrime t m O le pr c1 _ _ w hw ((nv_preimage_coe_iff V oV Set.univ (rb.comp pr) (ρ.comp pr) _).1 (b w P hP)) f cf
omit c1 c2 o k1 k2 hp

theorem th_holds_atEveryPrime : WeightZeroOneKillingOperatorAtEveryPrime := by
  intro p _ Y E _ _ _ α ck _ r cr o kr
  obtain ⟨X, ⟨φ, f1, f2⟩, N, ki, H⟩ := universalFrameExists_holds_atEveryPrime p Y
  have c1 : ∀ e, Continuous (α e) := fun e => ck.comp (.prodMk_right e)
  obtain ⟨V, hV⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one isOpen_interior (mem_interior_iff_mem_nhds.2 (isCompact_univ.eventually_forall_of_forall_eventually (x₀ := (1 : E)) (P := fun e q => (α e q)⁻¹ * q ∈ N)
    fun q _ => (ck.inv.mul continuous_snd).continuousAt.eventually_mem (N.isOpen.mem_nhds (by simp))))
  let R : Subgroup E := r.ker ⊔ V.toSubgroup
  have oR : IsOpen (R : Set E) := Subgroup.isOpen_mono le_sup_right V.isOpen
  choose s s2 using fun e : R => show ∃ x, ∀ q, φ (X.κ x q) = α e (φ q) by
    obtain ⟨a, i, u, m, o⟩ := (Subgroup.mul_normal r.ker V.toSubgroup).le e.2
    obtain ⟨x, -, x2⟩ := H _ _ (c1 a) (.inr (kr.le ⟨a, i, rfl⟩)) (SO.H.exists_actsOnSecondHomologyBy_atEveryPrime (c1 a)).choose_spec
    obtain ⟨y, -, y2⟩ := H _ _ (c1 u) (.inl fun q => interior_subset (hV m) q trivial) (SO.H.exists_actsOnSecondHomologyBy_atEveryPrime (c1 u)).choose_spec
    exact ⟨x * y, fun q => by rw [← o, map_mul, map_mul]; exact (x2 _).trans (congrArg _ (y2 q))⟩
  have un : ∀ x y, (∀ q, φ (X.κ x q) = φ (X.κ y q)) → x = y := fun x y h => ki (MulEquiv.ext fun q => φ.injective (h q))
  let pr : R →* (hdXAtEveryPrime X φ ⟨f1, f2⟩).E := (MonoidHom.mk' s fun a b => un _ _ fun q => by simp [s2]).prod (r.comp R.subtype)
  have cs : Continuous s := (Continuous.isClosedEmbedding (f := fun x q => φ (X.κ x q)) (continuous_pi fun q => f1.comp (X.con.2.2.comp (.prodMk_left q)))
    fun x y h => un x y (congrFun h)).isInducing.continuous_iff.2 (continuous_pi fun q => (ck.comp (continuous_subtype_val.prodMk continuous_const)).congr fun e => (s2 e q).symm)
  have k : ∀ e, (hdXAtEveryPrime X φ ⟨f1, f2⟩).κ (pr e) = α e := fun e => MulEquiv.ext fun q => (s2 e _).trans (congrArg _ (φ.apply_symm_apply q))
  have l : ∀ (e : R) q, r e = 1 → α e = MulAut.conj q → pr e = (hdXAtEveryPrime X φ ⟨f1, f2⟩).j q := fun e q i j => Prod.ext (un _ _ fun y => (s2 _ y).trans (by
    show _ = φ (X.κ (X.j (φ.symm q)) y)
    simp [j, (X.inn 1 _).2.1])) i
  have : CompactSpace R := isCompact_iff_compactSpace.1 (R.isClosed_of_isOpen oR).isCompact
  obtain ⟨A, F, a, b, c⟩ := th_c_atEveryPrime (pr := pr) (rb := .snd _ _) (cs.prodMk (cr.comp continuous_subtype_val)) continuous_snd (by
    rw [show (MonoidHom.snd _ _).comp pr = r.comp R.subtype from rfl, MonoidHom.range_comp, Subgroup.range_subtype]; exact ht_open cr o _ oR)
    (fun q => ⟨rfl, let ⟨e, i, j⟩ := kr.ge ⟨q, rfl⟩; ⟨⟨e, Subgroup.mem_sup_left i⟩, l _ q i j⟩⟩) fun e i => (kr.le ⟨e, i, rfl⟩).imp fun q j => (l e q i j.symm).symm
  simp only [k] at a c
  refine ⟨A, F, fun N l u v => (a N l u v).imp_right (.imp_right fun h m i j => h m i ((continuous_subtype_val.tendsto (1 : R)).eventually j :)),
    fun U => (VirtuallySolubleAction.exists_characteristic_le_of_isProPSurfaceGroup (fun N o _ => Y.pro ⟨N, o⟩) Y.sf _ U.isOpen).imp fun O => .imp_right fun u => ⟨u, b O u⟩, fun h O f cf => Submodule.span_mono ?_ (c (fun N l u v => ?_) O f cf)⟩
  · rintro ψ ⟨x, y, m, z, w⟩
    exact ⟨x, y, m, z, (oR.isOpenEmbedding_subtypeVal.map_nhds_eq 1).ge w⟩
  obtain ⟨M, x, y, z⟩ := h ⟨N, u.1⟩ l v
  exact eq_zero_of_isZeroExtendedHom_of_isOpen_atEveryPrime (X := hdXAtEveryPrime X φ ⟨f1, f2⟩) y.1 (a N l u v).1 fun q i => (Set.indicator_of_mem i _).symm.trans (congrFun (((a N l u v).2.1 M x y).symm.trans z) q)

end ProPGrothendieck.MonodromyTensorLemmas.T
