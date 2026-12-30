import Gln.Functoriality.SmallRank.AutomorphicForms.FlathNumberField.CasimirOperator
import Gln.Functoriality.SmallRank.AutomorphicForms.FlathNumberField.HilbertSpace
import Gln.Functoriality.SmallRank.AutomorphicForms.LocalComponents.AdelicTopology
import Gln.Functoriality.SmallRank.AutomorphicForms.Definitions.LocalLanglands
section
open Set Filter Topology Function MeasureTheory Matrix
open scoped ComplexConjugate InnerProductSpace
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocalHarmonicAnalysis.NumberFieldFlath
open SymplecticTransfer WhittakerFunctionals LocalHarmonicAnalysis.HarishChandraAdmissibility AutomorphicRepresentationsGL LocalHarmonicAnalysis.GlobalFlathSymplectic ContinuousLinearMap
open AutomorphicRepresentationsGL.Loc (mem_adelicMaximalCompact isCompact_adelicMaximalCompact₄ Kf mem_Kf cp)
theorem mem_of {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [SecondCountableTopology H] [T2Space H]
    (π : URep H) {K : Subgroup H} (hK : IsCompact (K : Set H)) [MeasurableSpace K] [BorelSpace K] (ν : Measure K)
    [ν.IsMulLeftInvariant] [IsProbabilityMeasure ν] {R : Submodule ℂ π.E} (hR : Dense (R : Set π.E))
    (hc : ∀ e : K → ℂ, Continuous e → ∀ r ∈ R, ∫ k, e k • π.ρ k r ∂ν ∈ R) {x} (hx : IsKFiniteVector₂ (ur π) K x)
    {W : Submodule ℂ π.E} [FiniteDimensional ℂ W]
    (hW : ∀ c : π.E →L[ℂ] π.E, (∀ k ∈ K, ∀ y, c (π.ρ k y) = π.ρ k (c y)) → c x ∈ W) : x ∈ R := by
  have : CompactSpace K := isCompact_iff_compactSpace.1 hK
  have cρ : ∀ y, Continuous fun k : K => π.ρ k y := fun y => (π.cont y).comp continuous_subtype_val
  have it : ∀ w u r, Integrable (fun k : K => ⟪π.ρ k w, u⟫_ℂ • π.ρ k r) ν := fun w u r =>
    (((cρ w).inner continuous_const).smul (cρ r)).integrable_of_hasCompactSupport (.of_compactSpace _)
  have bd : ∀ w u r, ‖∫ k : K, ⟪π.ρ k w, u⟫_ℂ • π.ρ k r ∂ν‖ ≤ ‖w‖ * ‖u‖ * ‖r‖ := fun w u r => by
    simpa using norm_integral_le_of_norm_le_const (μ := ν) (C := ‖w‖ * ‖u‖ * ‖r‖) (.of_forall fun k : K => by
      rw [norm_smul, LinearIsometryEquiv.norm_map]
      exact mul_le_mul_of_nonneg_right ((norm_inner_le_norm _ _).trans_eq (by rw [LinearIsometryEquiv.norm_map]))
        (norm_nonneg _))
  let A := R ⊓ W
  have : FiniteDimensional ℂ A := Submodule.finiteDimensional_of_le inf_le_right
  have key : ∀ w r, ∫ k : K, ⟪π.ρ k w, x⟫_ℂ • π.ρ k r ∂ν ∈ A := fun w r => by
    let T : π.E →L[ℂ] π.E := LinearMap.mkContinuous
      { toFun := fun r => ∫ k : K, ⟪π.ρ k w, x⟫_ℂ • π.ρ k r ∂ν
        map_add' := fun a b => by rw [← integral_add (it _ _ _) (it _ _ _)]; simp
        map_smul' := fun c a => by simp [smul_comm _ c, integral_smul] } _ (bd w x)
    refine hR.induction (P := fun r => T r ∈ A) (fun r hr => ⟨hc _ ((cρ w).inner continuous_const) r hr, ?_⟩)
      (A.closed_of_finiteDimensional.preimage T.continuous) r
    refine hW (LinearMap.mkContinuous
      { toFun := fun u => ∫ k : K, ⟪π.ρ k w, u⟫_ℂ • π.ρ k r ∂ν
        map_add' := fun a b => by rw [← integral_add (it _ _ _) (it _ _ _)]; simp [add_smul]
        map_smul' := fun c a => by simp [mul_smul, integral_smul] } (‖w‖ * ‖r‖) fun u => (bd w u r).trans_eq (by ring))
      fun k hk y => ?_
    show ∫ _, _ ∂ν = rL π k (∫ _, _ ∂ν)
    rw [← (rL π k).integral_comp_comm (it _ _ _), ← integral_mul_left_eq_self _ (⟨k, hk⟩ : K)]
    simp [rL]
  set U := Submodule.span ℂ ((fun k => π.ρ k x) '' K)
  have : FiniteDimensional ℂ U := hx
  have UK : ∀ k ∈ K, ∀ y ∈ U, π.ρ k y ∈ U := fun k hk => (Submodule.span_le (p := U.comap (rL π k).toLinearMap)).2 (by
    rintro _ ⟨k', h, rfl⟩; exact Submodule.subset_span ⟨k * k', mul_mem hk h, (ur π).mul _ _ _⟩)
  let b := stdOrthonormalBasis ℂ U
  have e : ∀ k : K, ∑ i, ⟪π.ρ k (b i).1, x⟫_ℂ • π.ρ k (b i).1 = x := fun k => by
    have m : π.ρ (k⁻¹ : K) x ∈ U := Submodule.subset_span ⟨_, (k⁻¹).2, rfl⟩
    have := congrArg (fun y : U => π.ρ k y.1) (b.sum_repr' ⟨_, m⟩)
    simp only [Submodule.coe_sum, Submodule.coe_smul, map_sum, map_smul, ← (ur π).mul, Subgroup.coe_inv,
      mul_inv_cancel, (ur π).one] at this
    refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) this
    rw [Submodule.coe_inner, ← (π.ρ k).inner_map_map (b i).1, ← (ur π).mul]; simp
  have : x = ∑ i, ∫ k : K, ⟪π.ρ k (b i).1, x⟫_ℂ • π.ρ k (b i).1 ∂ν := by
    rw [← integral_finsetSum _ fun i _ => it _ _ _]; simp [e]
  rw [this]
  exact (A.sum_mem fun i _ => key _ _).1
variable {K : Type} [Field K] [NumberField K] {n : ℕ} {π : Cusp K (Fin n)} (D : Dat π)
abbrev ArchimedeanGeneralLinear (K : Type) [Field K] [NumberField K] (n : ℕ) := (AutomorphicRepresentationsGL.RP K → GL (Fin n) ℝ) × (CP K → GL (Fin n) ℂ)
abbrev ArchimedeanMaximalCompactGL (K : Type) [Field K] [NumberField K] (n : ℕ) : Subgroup (ArchimedeanGeneralLinear K n) :=
  (Subgroup.pi univ fun _ => UnitaryMaximalCompact ℝ (Fin n)).prod (Subgroup.pi univ fun _ => UnitaryMaximalCompact ℂ (Fin n))
open Classical in
def archimedeanMatrixGroup (K : Type) [Field K] [NumberField K] (n : ℕ) : IwasawaMatrixGroup (ArchimedeanGeneralLinear K n) (ArchimedeanMaximalCompactGL K n) :=
  MatrixGroupProd (IwasawaMatrixGroup.pi fun _ => generalLinearMatrixGroup₂ ℝ n) (IwasawaMatrixGroup.pi fun _ => generalLinearMatrixGroup₂ ℂ n)
theorem mem_KA' {g : AutomorphicRepresentationsGL.GA K (Fin n)} : g ∈ AutomorphicRepresentationsGL.StandardMaximalCompactAdelic K n ↔ g.1 ∈ ArchimedeanMaximalCompactGL K n ∧ g.2 ∈ Kf K (Fin n) := by
  simp [mem_adelicMaximalCompact, Subgroup.mem_prod, Subgroup.mem_pi, and_assoc]
theorem tG_eq_zero_of_mem_KA {k} (hk : k ∈ AutomorphicRepresentationsGL.StandardMaximalCompactAdelic K n) : tG k = 0 := tG_eq_zero_of_mem_G1 ⟨k, Loc.KA_le_G1 heckeAbs hk⟩
def Tp (K : Type) [Field K] [NumberField K] (n : ℕ) : Prop :=
  HasCompactOpenSubgroupBasis (GL (Fin n) (AutomorphicRepresentationsGL.FiniteAdeles₄ K)) ∧ IsOpen (Kf K (Fin n) : Set (GL (Fin n) (AutomorphicRepresentationsGL.FiniteAdeles₄ K)))
theorem flI (T : Tp K n) : Fl (MonoidHom.inl (ArchimedeanGeneralLinear K n) (GL (Fin n) (AutomorphicRepresentationsGL.FiniteAdeles₄ K))) (MonoidHom.inr _ _) where
  c1 := Continuous.prodMk_left 1
  c2 := Continuous.prodMk_right 1
  comm a b := by simp
  surj h := ⟨h.1, h.2, by simp⟩
  lg := T.1
  nb J hJ := mem_of_superset ((hJ.preimage continuous_snd).mem_nhds J.one_mem) fun h a => ⟨h.1, h.2, a, by simp⟩
variable {G1 G2 : Type} [Group G1] [TopologicalSpace G1] [Group G2] [TopologicalSpace G2] [IsTopologicalGroup G2]
  {j1 : G1 →* AutomorphicRepresentationsGL.GA K (Fin n)} {j2 : G2 →* AutomorphicRepresentationsGL.GA K (Fin n)}
theorem Dat.pk (f : Fl j1 j2) : ∃ E ip, JSp E (ur D.E) j1 j2 ≠ ⊥ ∧ FlathSmoothTensorDecomposition f.toGen2 (ur D.E) E ip := by
  obtain ⟨μ, h1, h2⟩ := D.compactApproximateIdentity₂
  obtain ⟨⟨E, hE⟩, h⟩ := unitaryFlathProperty_holds G1 G2 j1 j2 f D.E μ h2
  obtain ⟨ip, P⟩ := h E (hom_ne_bot_of_multiplicitySpace_ne_bot hE)
  exact ⟨E, ip, hE, P⟩
theorem Dat.sm (f : Fl j1 j2) {K2 : Set G2} (h2 : K2 ∈ 𝓝 1) (h3 : ∀ b ∈ K2, j2 b ∈ AutomorphicRepresentationsGL.StandardMaximalCompactAdelic K n) {x}
    (hx : IsKFiniteVector₂ (ur D.E) (AutomorphicRepresentationsGL.StandardMaximalCompactAdelic K n) x) : x ∈ OpenFixedVectors (ur D.E) j2 :=
  nss f.lg ((ur D.E).comp j2 f.c2) h2 (IsKFiniteVector₂.map (π := ur D.E) (π' := (ur D.E).comp j2 f.c2) hx LinearMap.id
    fun b hb => ⟨_, h3 b hb, rfl⟩)
theorem Dat.i_K {k} (hk : k ∈ AutomorphicRepresentationsGL.StandardMaximalCompactAdelic K n) (φ : π.1) : D.i ⟨rt k φ.1, π.rinv k _ φ.2⟩ = D.E.ρ k (D.i φ) := by
  rw [D.eqv, tG_eq_zero_of_mem_KA hk]; simp
theorem Dat.range (T : Tp K n) {x} (hx : IsKFiniteVector₂ (ur D.E) (AutomorphicRepresentationsGL.StandardMaximalCompactAdelic K n) x) : x ∈ LinearMap.range D.i := by
  obtain ⟨E, ip, -, P⟩ := D.pk (flI T)
  have k2 : ∀ b ∈ Kf K (Fin n), MonoidHom.inr (ArchimedeanGeneralLinear K n) _ b ∈ AutomorphicRepresentationsGL.StandardMaximalCompactAdelic K n := fun b hb => mem_KA'.2 ⟨one_mem _, hb⟩
  have k1 : ∀ b ∈ ArchimedeanMaximalCompactGL K n, MonoidHom.inl _ (GL (Fin n) (AutomorphicRepresentationsGL.FiniteAdeles₄ K)) b ∈ AutomorphicRepresentationsGL.StandardMaximalCompactAdelic K n := fun b hb => mem_KA'.2 ⟨hb, one_mem _⟩
  obtain ⟨J, Jo, -, hJ⟩ := T.1 _ (inter_mem (D.sm (flI T) (T.2.mem_nhds (one_mem _)) k2 hx) (T.2.mem_nhds (one_mem _)))
  obtain ⟨m, e, -, -, -, h⟩ := P.basis J Jo
  choose W w1 w2 using fun b => exists_finiteDimensional_commutant_orbit (archimedeanMatrixGroup K n) E (u := adjoint (e b).1 x) (hx.map (π' := ur E)
    (adjoint (e b).1).toLinearMap fun k hk => ⟨_, k1 k hk, (adj_tw _ _ _ ((e b).2.1 k) _).symm⟩)
  have := isCompact_iff_compactSpace.1 (isCompact_adelicMaximalCompact₄ (K := K) (n := n))
  refine mem_of D.E isCompact_adelicMaximalCompact₄ (normalizedHaar _ univ) (R := LinearMap.range D.i) D.dense ?_ hx
    (W := ⨆ a, ⨆ b, (W b).map (e a).1.toLinearMap) fun c hc => ?_
  · rintro α hα _ ⟨φ, rfl⟩
    obtain ⟨ψ, -, e⟩ := D.conv (AutomorphicRepresentationsGL.StandardMaximalCompactAdelic K n) (normalizedHaar _ univ) _ continuous_subtype_val α hα φ
    exact ⟨ψ, e.trans (by simp [fun k : AutomorphicRepresentationsGL.StandardMaximalCompactAdelic K n => tG_eq_zero_of_mem_KA k.2])⟩
  · rw [← h (c x) fun k hk => by rw [← hc _ (k2 _ (hJ hk).2), (hJ hk).1]]
    refine Submodule.sum_mem _ fun a _ => ?_
    rw [← h x fun k hk => (hJ hk).1, map_sum, map_sum, map_sum]
    refine Submodule.sum_mem _ fun b _ => Submodule.mem_iSup_of_mem a (Submodule.mem_iSup_of_mem b
      ⟨_, w2 b (adjoint (e a).1 ∘L c ∘L (e b).1) fun k hk y => ?_, rfl⟩)
    show adjoint (e a).1 (c ((e b).1 _)) = _
    rw [(e b).2.1, hc _ (k1 k hk), adj_tw _ _ _ ((e a).2.1 k)]; rfl
theorem Dat.fin_iff (φ : π.1) : φ.1 ∈ π.fin ↔ IsKFiniteVector₂ (ur D.E) (AutomorphicRepresentationsGL.StandardMaximalCompactAdelic K n) (D.i φ) := by
  let S : Submodule ℂ π.1 := Submodule.span ℂ (Set.range fun k : AutomorphicRepresentationsGL.StandardMaximalCompactAdelic K n => ⟨rt k.1 φ.1, π.rinv _ _ φ.2⟩)
  have e1 : Submodule.span ℂ ((fun k => rt k φ.1) '' AutomorphicRepresentationsGL.StandardMaximalCompactAdelic K n) = S.map π.1.subtype := by
    rw [Submodule.map_span, ← Set.range_comp, image_eq_range]; rfl
  have e2 : Submodule.span ℂ ((fun k => D.E.ρ k (D.i φ)) '' AutomorphicRepresentationsGL.StandardMaximalCompactAdelic K n) = S.map D.i := by
    rw [Submodule.map_span, ← Set.range_comp, image_eq_range]
    exact congrArg _ (congrArg _ (funext fun k => (D.i_K k.2 φ).symm))
  refine ⟨fun h => ?_, fun h => ⟨φ.2, ?_⟩⟩
  · have : FiniteDimensional ℂ (S.map π.1.subtype) := e1 ▸ h.2
    have : Module.Finite ℂ S := Module.Finite.equiv (Submodule.equivMapOfInjective _ π.1.injective_subtype S).symm
    show FiniteDimensional ℂ (Submodule.span ℂ ((fun k => D.E.ρ k (D.i φ)) '' AutomorphicRepresentationsGL.StandardMaximalCompactAdelic K n))
    rw [e2]; infer_instance
  · have : FiniteDimensional ℂ (S.map D.i) := e2 ▸ h
    have : Module.Finite ℂ S := Module.Finite.equiv (Submodule.equivMapOfInjective _ D.inj S).symm
    show FiniteDimensional ℂ _
    rw [e1]; infer_instance
def Dat.rp : D.E.E →ₗ[ℂ] π.1 := (D.i.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 D.inj)).choose
theorem Dat.rp_i_eq_self (φ) : D.rp (D.i φ) = φ :=
  DFunLike.congr_fun (D.i.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 D.inj)).choose_spec φ
theorem Dat.inclusion_representative_of_kFinite (T : Tp K n) {x} (hx : IsKFiniteVector₂ (ur D.E) (AutomorphicRepresentationsGL.StandardMaximalCompactAdelic K n) x) : D.i (D.rp x) = x := by
  obtain ⟨φ, rfl⟩ := D.range T hx; rw [D.rp_i_eq_self]
include D in
theorem Dat.ex (T : Tp K n) : ∃ φ : π.1, φ.1 ∈ π.fin ∧ φ ≠ 0 := by
  obtain ⟨x, x0, hx⟩ := ex_kf D.E _ (isCompact_adelicMaximalCompact₄ (K := K) (n := n))
  obtain ⟨φ, rfl⟩ := D.range T hx
  exact ⟨φ, (D.fin_iff φ).2 hx, fun e => x0 (by rw [e, map_zero])⟩
def Dat.ch (j : G2 →* AutomorphicRepresentationsGL.GA K (Fin n)) : G2 →* ℂˣ := MonoidHom.toHomUnits
  { toFun := fun g => Complex.exp (D.s * tG (j g))
    map_one' := by simp [tG_eq_zero_of_mem_KA (one_mem _)]
    map_mul' := fun a b => by rw [map_mul, logNormDet_mul, ← Complex.exp_add]; push_cast; ring_nf }
theorem isOpen_stabilizer_of_mem_nhds {V : Type} [AddCommGroup V] [Module ℂ V] (τ : Representation ℂ G2 V) (y : V)
    (h : {g | τ g y = y} ∈ 𝓝 1) : IsOpen {g | τ g y = y} :=
  Subgroup.isOpen_of_mem_nhds (g := 1)
    { carrier := {g | τ g y = y}
      one_mem' := by simp
      mul_mem' := fun {a b} (ha : _ = _) (hb : _ = _) => by simp [ha, hb]
      inv_mem' := fun {a} (ha : _ = _) => by
        show τ a⁻¹ y = y
        conv_lhs => rw [← ha, ← Module.End.mul_apply, ← map_mul]
        simp } h
section tw
variable {V : Type} [AddCommGroup V] [Module ℂ V] {τ : Representation ℂ G2 V} {c : G2 →* ℂˣ} {K2 : Subgroup G2}
def twR (τ : Representation ℂ G2 V) (c : G2 →* ℂˣ) : Representation ℂ G2 V where
  toFun g := (c g : ℂ) • τ g
  map_one' := by simp
  map_mul' g h := by simp [smul_smul, mul_comm]
theorem twistRep_apply₂ (g y) : twR τ c g y = (c g : ℂ) • τ g y := rfl
theorem smooth_twistRep (o2 : IsOpen (K2 : Set G2)) (hc : ∀ k ∈ K2, c k = 1) (h : Smooth τ) : Smooth (twR τ c) := fun y =>
  isOpen_stabilizer_of_mem_nhds _ y (mem_of_superset (inter_mem (o2.mem_nhds K2.one_mem) ((h y).mem_nhds (by simp))) fun k hk => by
    show (c k : ℂ) • τ k y = y
    rw [hc k hk.1, hk.2]; simp)
theorem tw_irr (h : Irred τ) : Irred (twR τ c) := ⟨h.1, fun W hW => h.2 W fun g y hy => by
  simpa [twistRep_apply₂] using W.smul_mem ((c g)⁻¹ : ℂˣ) (hW g y hy)⟩
theorem tw_adm (o2 : IsOpen (K2 : Set G2)) (hc : ∀ k ∈ K2, c k = 1) (h : Admis τ) : Admis (twR τ c) :=
  ⟨smooth_twistRep o2 hc h.1, fun J Jo => let ⟨W, a, b⟩ := h.2 (J ⊓ K2) (Jo.inter o2)
    ⟨W, a, fun ξ hξ => b ξ fun k hk => by simpa [twistRep_apply₂, hc k hk.2] using hξ k hk.1⟩⟩
end tw
theorem kf_J {H : Type} [Group H] [TopologicalSpace H] {j1 : G1 →* H} {j2 : G2 →* H} (f : Gen2 j1 j2) {π : UnitaryContinuousRep H}
    {E : URep G1} (sm : Smooth (UnitaryMultiplicityRepresentation f E π)) {K : Set H} {K1 : Set G1} {K2 : Subgroup G2} (c2 : IsCompact (K2 : Set G2))
    (h : ∀ k ∈ K, ∃ a ∈ K1, ∃ b ∈ K2, k = j1 a * j2 b) {u} (ku : IsKFiniteVector₂ (ur E) K1 u) (y : JSp E π j1 j2) : IsKFiniteVector₂ π K (y.1 u) := by
  have := isCompact_iff_compactSpace.1 c2
  have fn := ((LB.orb_lc sm y).comp_continuous (continuous_subtype_val (p := (· ∈ (K2 : Set G2))))).range_finite
  set U := Submodule.span ℂ ((fun k => E.ρ k u) '' K1)
  have : FiniteDimensional ℂ U := ku
  have := fn.to_subtype
  refine Submodule.finiteDimensional_of_le (S₂ := ⨆ z : Set.range ((fun g => UnitaryMultiplicityRepresentation f E π g y) ∘
    (Subtype.val : ↥(K2 : Set G2) → G2)), U.map z.1.1.toLinearMap) (Submodule.span_le.2 ?_)
  rintro _ ⟨k, hk, rfl⟩
  obtain ⟨a, ha, b, hb, rfl⟩ := h k hk
  refine Submodule.mem_iSup_of_mem ⟨_, ⟨b, hb⟩, rfl⟩ ⟨_, Submodule.subset_span ⟨a, ha, rfl⟩, ?_⟩
  show π.ρ (j2 b) (y.1 (E.ρ a u)) = π.ρ _ _
  rw [y.2.1, f.comm, π.mul]
theorem twistRep_multiplicityRep_apply {H : Type} [Group H] [TopologicalSpace H] {j1 : G1 →* H} {j2 : G2 →* H} (f : Gen2 j1 j2) {π : UnitaryContinuousRep H}
    {E : URep G1} (c : G2 →* ℂˣ) (g) (y : JSp E π j1 j2) (u) :
    (twR (UnitaryMultiplicityRepresentation f E π) c g y).1 u = (c g : ℂ) • π.ρ (j2 g) (y.1 u) := rfl
theorem Dat.twistCharacter_val_eq_exp (j : G2 →* AutomorphicRepresentationsGL.GA K (Fin n)) (g) : (D.ch j g : ℂ) = Complex.exp (D.s * tG (j g)) := rfl
theorem Dat.split1 (T : Tp K n) (f : Fl j1 j2) (K1 : Set G1) (K2 : Subgroup G2) (o2 : IsOpen (K2 : Set G2))
    (c2 : IsCompact (K2 : Set G2)) (h1 : ∀ a ∈ K1, j1 a ∈ AutomorphicRepresentationsGL.StandardMaximalCompactAdelic K n) (h2 : ∀ b ∈ K2, j2 b ∈ AutomorphicRepresentationsGL.StandardMaximalCompactAdelic K n)
    (h : ∀ k ∈ AutomorphicRepresentationsGL.StandardMaximalCompactAdelic K n, ∃ a ∈ K1, ∃ b ∈ K2, k = j1 a * j2 b) {E ip} (P : FlathSmoothTensorDecomposition f.toGen2 (ur D.E) E ip)
    (W : Submodule ℂ (AutomorphicRepresentationsGL.GA K (Fin n) → ℂ)) (hW : ∀ j : JSp E (ur D.E) j1 j2 →ₗ[ℂ] (AutomorphicRepresentationsGL.GA K (Fin n) → ℂ),
      (∀ y, j y ∈ π.fin) → (∀ g y, j (twR (UnitaryMultiplicityRepresentation f.toGen2 E (ur D.E)) (D.ch j2) g y) = rt (j2 g) (j y)) → ∀ y, j y ∈ W)
    {φ} (hφ : φ ∈ π.fin) : φ ∈ W := by
  obtain ⟨m, e, u, ku, this⟩ : ∃ (m : ℕ) (e : Fin m → JSp E (ur D.E) j1 j2) (u : Fin m → E.E),
      (∀ a, IsKFiniteVector₂ (ur E) K1 (u a)) ∧ φ = ∑ a, (D.rp ((e a).1 (u a))).1 := by
    have kx := (D.fin_iff ⟨φ, hφ.1⟩).1 hφ
    have eφ : (D.rp (D.i ⟨φ, hφ.1⟩)).1 = φ := congrArg Subtype.val (D.rp_i_eq_self _)
    generalize D.i ⟨φ, hφ.1⟩ = x at kx eφ
    obtain ⟨m, e, -, s, -⟩ := good f.lg P ⊤ (fun _ _ _ => Submodule.mem_top) Submodule.mem_top
      (D.sm f (o2.mem_nhds K2.one_mem) h2 kx)
    refine ⟨m, e, fun a => adjoint (e a).1 x, fun a => kx.map (π' := ur E) (adjoint (e a).1).toLinearMap
      fun k hk => ⟨_, h1 k hk, (adj_tw _ _ _ ((e a).2.1 k) _).symm⟩, ?_⟩
    have := congrArg (π.1.subtype ∘ₗ D.rp) s
    rw [map_sum] at this
    exact eφ.symm.trans this.symm
  rw [this]
  refine Submodule.sum_mem _ fun a _ => ?_
  replace ku := ku a
  generalize u a = u at ku
  have kf := kf_J f.toGen2 P.adm.1 c2 h ku
  obtain ⟨L, hL⟩ : ∃ L : JSp E (ur D.E) j1 j2 →ₗ[ℂ] D.E.E, ∀ y, L y = y.1 u :=
    ⟨⟨⟨fun y => y.1 u, fun _ _ => rfl⟩, fun _ _ => rfl⟩, fun _ => rfl⟩
  rw [← hL]
  refine hW (π.1.subtype ∘ₗ D.rp ∘ₗ L) (fun y => (D.fin_iff (D.rp (L y))).2 (by rw [hL, D.inclusion_representative_of_kFinite T (kf y)]; exact kf y))
    (fun g y => ?_) (e a)
  refine congrArg Subtype.val (D.inj (a₁ := D.rp (L _)) (a₂ := ⟨_, π.rinv _ _ (D.rp (L y)).2⟩) ?_)
  have a1 : D.i (D.rp (L y)) = y.1 u := by rw [hL]; exact D.inclusion_representative_of_kFinite T (kf y)
  have a2 : ∀ z, D.i (D.rp (L z)) = L z := fun z => by rw [hL]; exact D.inclusion_representative_of_kFinite T (kf z)
  refine (a2 _).trans (Eq.trans ?_ (D.eqv _ _).symm)
  exact (hL _).trans ((twistRep_multiplicityRep_apply f.toGen2 (D.ch j2) g y u).trans
    (congrArg (fun z => Complex.exp (D.s * tG (j2 g)) • D.E.ρ (j2 g) z) a1.symm))
theorem Dat.split (T : Tp K n) (f : Fl j1 j2) (K1 : Set G1) (K2 : Subgroup G2) (o2 : IsOpen (K2 : Set G2))
    (c2 : IsCompact (K2 : Set G2)) (h1 : ∀ a ∈ K1, j1 a ∈ AutomorphicRepresentationsGL.StandardMaximalCompactAdelic K n) (h2 : ∀ b ∈ K2, j2 b ∈ AutomorphicRepresentationsGL.StandardMaximalCompactAdelic K n)
    (h : ∀ k ∈ AutomorphicRepresentationsGL.StandardMaximalCompactAdelic K n, ∃ a ∈ K1, ∃ b ∈ K2, k = j1 a * j2 b) :
    (∃ ρ : AutomorphicComparison.Rp G2, ρ.Good ∧ Admis ρ.π ∧ π.fin ⊆ Submodule.span ℂ
      {φ | ∃ j : ρ.Y →ₗ[ℂ] (AutomorphicRepresentationsGL.GA K (Fin n) → ℂ), (∀ y, j y ∈ π.fin) ∧
        (∀ g y, j (ρ.π g y) = rt (j2 g) (j y)) ∧ φ ∈ j.range}) ∧
    ∀ (ρ : AutomorphicComparison.Rp G2) (j : ρ.Y →ₗ[ℂ] (AutomorphicRepresentationsGL.GA K (Fin n) → ℂ)), ρ.Good → j ≠ 0 → (∀ y, j y ∈ π.1) →
      (∀ g y, j (ρ.π g y) = rt (j2 g) (j y)) → ∀ x : D.E.E, x ≠ 0 → (∀ k ∈ K2, D.E.ρ (j2 k) x = x) →
      ∃ y : ρ.Y, y ≠ 0 ∧ ∀ k ∈ K2, ρ.π k y = y := by
  obtain ⟨E, ip, hE, P⟩ := D.pk f
  have c1 : ∀ k ∈ K2, D.ch j2 k = 1 := fun k hk => Units.ext (by simp [Dat.ch, tG_eq_zero_of_mem_KA (h2 k hk)])
  refine ⟨⟨⟨_, twR (UnitaryMultiplicityRepresentation f.toGen2 E (ur D.E)) (D.ch j2)⟩, ⟨smooth_twistRep o2 c1 P.adm.1, tw_irr P.irr⟩, tw_adm o2 c1 P.adm,
    fun φ hφ => D.split1 T f K1 K2 o2 c2 h1 h2 h P _ (fun j a b y => by
      exact Submodule.subset_span ⟨j, a, b, y, rfl⟩) hφ⟩, fun ρ j hρ j0 j1' j2' x x0 hx => ?_⟩
  · obtain ⟨e, he⟩ := P.iso ρ.Y (twR ρ.π (D.ch j2)⁻¹) (smooth_twistRep o2 (fun k hk => by simp [c1 k hk]) hρ.1)
      (tw_irr hρ.2) (D.i ∘ₗ j.codRestrict _ j1') (fun z => j0 (LinearMap.ext fun y =>
        congrArg Subtype.val (D.inj ((DFunLike.congr_fun z y).trans (map_zero _).symm)))) fun g y => by
      have := D.eqv (j2 g) ⟨_, j1' y⟩
      simp only [← j2'] at this
      show D.i (j.codRestrict _ j1' ((((D.ch j2 g)⁻¹ : ℂˣ) : ℂ) • ρ.π g y)) = _
      rw [map_smul, map_smul, show j.codRestrict _ j1' (ρ.π g y) = ⟨_, j1' _⟩ from rfl, this, smul_smul]
      simp [Dat.ch]; rfl
    obtain ⟨m, b, b0, b1, -, b3⟩ := P.basis K2 o2
    have m0 : m ≠ 0 := by rintro rfl; exact x0 (by simpa using (b3 x hx).symm)
    let a : Fin m := ⟨0, Nat.pos_of_ne_zero m0⟩
    refine ⟨e.symm (b a), fun z => ?_, fun k hk => e.injective ?_⟩
    · have := b0 a a
      rw [e.symm.map_eq_zero_iff.1 z] at this; simp at this
    · have := he k (e.symm (b a))
      simp only [twistRep_apply₂, c1 k hk, MonoidHom.inv_apply, inv_one, Units.val_one, one_smul, e.apply_symm_apply] at this ⊢
      rw [this]; exact b1 a k hk
end LocalHarmonicAnalysis.NumberFieldFlath
end
end
section
open Set Filter Topology Function MeasureTheory Matrix
open scoped ComplexConjugate InnerProductSpace ContDiff
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocalHarmonicAnalysis.NumberFieldFlath
open SymplecticTransfer WhittakerFunctionals LocalHarmonicAnalysis.HarishChandraAdmissibility AutomorphicRepresentationsGL LocalHarmonicAnalysis.GlobalFlathSymplectic ContinuousLinearMap
open AutomorphicRepresentationsGL.Loc (mem_adelicMaximalCompact isCompact_adelicMaximalCompact₄ Kf mem_Kf cp isCompact_unitaryMaximalCompact expG_add expG_zero continuous_expG lD)
variable {K : Type} [Field K] [NumberField K] {n : ℕ} {π : Cusp K (Fin n)} (D : Dat π)
theorem Dat.hasDerivAt_pointwise {γ : ℝ → AutomorphicRepresentationsGL.GA K (Fin n)} (hc : Continuous γ) (h0 : γ 0 = 1) {φ ψ : π.1}
    (h : ∀ s, HasDerivAt (fun t => Complex.exp (D.s * tG (γ t)) • D.E.ρ (γ t) (D.i φ))
      (Complex.exp (D.s * tG (γ s)) • D.E.ρ (γ s) (D.i ψ)) s) (g) : HasDerivAt (fun t => φ.1 (g * γ t)) (ψ.1 g) 0 := by
  have cψ : Continuous fun t => ψ.1 (g * γ t) := (π.cont ψ.2).comp (continuous_const.mul hc)
  have cy : Continuous fun s => Complex.exp (D.s * tG (γ s)) • D.E.ρ (γ s) (D.i ψ) :=
    (Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_logNormDet.comp hc)))).smul
      ((D.E.cont _).comp hc)
  have e : ∀ t : ℝ, φ.1 (g * γ t) = φ.1 g + ∫ s in (0 : ℝ)..t, ψ.1 (g * γ s) := fun t => by
    obtain ⟨θ, e1, e2⟩ := D.conv (Icc (0 : ℝ) 1) volume (fun s => γ (t * s.1)) (by fun_prop) (fun _ => (t : ℂ))
      continuous_const ψ
    have k : ∀ {X : Type} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X] (f : ℝ → X),
        ∫ s : Icc (0 : ℝ) 1, (t : ℂ) • f (t * s.1) = ∫ s in (0 : ℝ)..t, f s := fun f => by
      rw [integral_subtype measurableSet_Icc fun s => (t : ℂ) • f (t * s), integral_Icc_eq_integral_Ioc,
        ← intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_smul, Complex.coe_smul,
        intervalIntegral.smul_integral_comp_mul_left]; simp
    have e3 : D.i θ = D.i (⟨_, π.rinv (γ t) _ φ.2⟩ - φ) := by
      rw [e2, map_sub, D.eqv]
      simp only [mul_smul]
      rw [k fun s => Complex.exp (D.s * tG (γ s)) • D.E.ρ (γ s) (D.i ψ),
        intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => h s) (cy.intervalIntegrable _ _), h0]
      simp [tG_eq_zero_of_mem_KA (one_mem _)]
    have := congrFun (e1.symm.trans (congrArg Subtype.val (D.inj e3))) g
    rw [← k fun s => ψ.1 (g * γ s)]
    exact eq_add_of_sub_eq' this.symm
  simp only [e]
  simpa [h0] using ((cψ.integral_hasStrictDerivAt 0 0).hasDerivAt).const_add (φ.1 g)
variable {𝕜 : Type} [RCLike 𝕜]
theorem der (A : URep (GL (Fin n) 𝕜)) {χ} (hχ : Ch χ) {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (ι : A.E →L[ℂ] E) (ρ : GL (Fin n) 𝕜 → E → E) (hι : ∀ g y, ι (A.ρ g y) = ρ g (ι y)) (X) (v : KFiniteVectorSpace A) (t : ℝ) :
    HasDerivAt (fun r => χ (matrixExpGL X r) • ρ (matrixExpGL X r) (ι v.1))
      (χ (matrixExpGL X t) • ρ (matrixExpGL X t) (ι (DL A X v + lD X χ 1 • v).1)) t := by
  have d1 := hχ.d X
  rw [← sub_self t] at d1
  have d2 : HasDerivAt (fun r => χ (matrixExpGL X r)) (χ (matrixExpGL X t) * lD X χ 1) t :=
    ((d1.comp_sub_const t t).const_mul (χ (matrixExpGL X t))).congr_of_eventuallyEq
      (.of_forall fun r => by simp only [← hχ.mul, ← expG_add, add_sub_cancel])
  have d3 := (ι.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t (hasDerivAt_rho_expG A X v t)
  simp only [← hι]
  refine (d2.fun_smul d3).congr_deriv ?_
  simp only [Function.comp, coe_restrictScalars', Submodule.coe_add, Submodule.coe_smul, map_add,
    map_smul, smul_add, smul_smul]
include D in
set_option maxHeartbeats 2000000 in
theorem Dat.arch (T : Tp K n) (j0 : GL (Fin n) 𝕜 →* ArchimedeanGeneralLinear K n) (p : ArchimedeanGeneralLinear K n →* GL (Fin n) 𝕜) (cj : Continuous j0)
    (cp : Continuous p) (pj : ∀ a, p (j0 a) = a) (cm : ∀ a b, p b = 1 → j0 a * b = b * j0 a)
    (k1 : ∀ k ∈ UnitaryMaximalCompact 𝕜 (Fin n), j0 k ∈ ArchimedeanMaximalCompactGL K n) (k2 : ∀ k ∈ ArchimedeanMaximalCompactGL K n, p k ∈ UnitaryMaximalCompact 𝕜 (Fin n)) {e : ℝ}
    (he : ∀ g, tG ((j0 g, 1) : AutomorphicRepresentationsGL.GA K (Fin n)) = e * Real.log ‖g.val.det‖) :
    ∃ M, IsIrreducibleAdmissibleLieKModule M ∧ π.fin ⊆ Submodule.span ℂ {φ | ∃ T, IsGKModuleMap ((MonoidHom.inl _ _).comp j0) M π.1 T ∧
      (∀ f ∈ M, T f ∈ π.fin) ∧ φ ∈ M.map T} := by
  set j : GL (Fin n) 𝕜 →* AutomorphicRepresentationsGL.GA K (Fin n) := (MonoidHom.inl _ _).comp j0 with hj
  have jK : ∀ k ∈ UnitaryMaximalCompact 𝕜 (Fin n), j k ∈ AutomorphicRepresentationsGL.StandardMaximalCompactAdelic K n := fun k hk => mem_KA'.2 ⟨k1 k hk, one_mem _⟩
  obtain ⟨A, hA⟩ : ∃ A : URep (GL (Fin n) 𝕜), BoundedIntertwiners A (ur D.E) j ≠ ⊥ := by
    obtain ⟨E, ip, hE, P⟩ := D.pk (flI T)
    obtain ⟨B, S, b, s1, s2, -⟩ := factor (archimedeanMatrixGroup K n).cpt (adm_of (archimedeanMatrixGroup K n)) E j0 cj _ isCompact_unitaryMaximalCompact (ArchimedeanMaximalCompactGL K n ⊓ p.ker)
      ((archimedeanMatrixGroup K n).cpt.inter_right (isClosed_singleton.preimage cp)) (fun a b => cm a b.1 b.2.2) fun k hk =>
        ⟨p k, k2 k hk, (j0 (p k))⁻¹ * k, Subgroup.mem_inf.2 ⟨mul_mem (inv_mem (k1 _ (k2 k hk))) hk,
          by simp [MonoidHom.mem_ker, pj]⟩, by simp⟩
    obtain ⟨y, hy, y0⟩ := (Submodule.ne_bot_iff _).1 hE
    refine ⟨B, (Submodule.ne_bot_iff _).2 ⟨y ∘L S, fun g u => (congrArg y (s1 g u)).trans (hy.1 _ _), fun z => ?_⟩⟩
    have := P.inner_eq ⟨y, hy⟩ ⟨y, hy⟩ (S b) (S b)
    rw [show y (S b) = 0 from DFunLike.congr_fun z b, inner_zero_left, eq_comm, mul_eq_zero, inner_self_eq_zero] at this
    refine s2 (this.resolve_left fun h => ?_)
    simpa [h] using P.pd.1 ⟨y, hy⟩ fun e => y0 (congrArg Subtype.val e)
  let C : Subgroup (AutomorphicRepresentationsGL.GA K (Fin n)) := (p.comp (MonoidHom.fst _ _)).ker
  have dec : ∀ k : AutomorphicRepresentationsGL.GA K (Fin n), (j (p k.1))⁻¹ * k ∈ C := fun k => by simp [C, hj, MonoidHom.mem_ker, pj]
  have cmm : ∀ a (b : C), j a * b.1 = b.1 * j a := fun a b => Prod.ext (cm a b.1.1 b.2) (by simp [hj])
  obtain ⟨B, Φ, h1, h2⟩ := multiplicitySpaceIrreducible_holds _ C j C.subtype ⟨(Continuous.prodMk_left 1).comp cj, continuous_subtype_val, cmm,
    fun k => ⟨p k.1, ⟨_, dec k⟩, by simp⟩⟩ D.E A hA
  let χ : GL (Fin n) 𝕜 → ℂ := fun g => Complex.exp (D.s * tG (j g))
  have hχ : Ch χ := ⟨⟨fun x => Complex.exp (D.s * (e * Real.log ‖(of x).det‖ : ℝ)), fun x hx =>
      (contDiffAt_const.mul (Complex.ofRealCLM.contDiff.contDiffAt.comp x (contDiffAt_const.mul
        ((Loc.contDiff_det_matrixOf.contDiffAt.norm 𝕜 hx).log (norm_ne_zero_iff.2 hx))))).cexp.contDiffWithinAt,
      fun g => congrArg (fun t : ℝ => Complex.exp (D.s * t)) (he g)⟩,
    fun a b => by simp only [χ, map_mul, logNormDet_mul, ← Complex.exp_add]; push_cast; ring_nf,
    fun k hk => by simp [χ, tG_eq_zero_of_mem_KA (jK k hk)]⟩
  have := A.nontriv
  obtain ⟨a0, ha⟩ := exists_ne (0 : A.E)
  obtain ⟨s, hs⟩ := (cf A χ a0).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 (matrixCoefficient_injective A hχ ha))
  have hs' : ∀ u, s (cf A χ a0 u) = u := DFunLike.congr_fun hs
  refine ⟨_, irrGK_range_coefficient A hχ ha, fun φ hφ => ?_⟩
  have kx := (D.fin_iff ⟨φ, hφ.1⟩).1 hφ
  have eφ := D.rp_i_eq_self ⟨φ, hφ.1⟩
  generalize D.i ⟨φ, hφ.1⟩ = x at kx eφ
  set U := Submodule.span ℂ ((fun k => D.E.ρ k x) '' AutomorphicRepresentationsGL.StandardMaximalCompactAdelic K n)
  have : FiniteDimensional ℂ U := kx
  let L : U →ₗ[ℂ] (UnitaryMaximalCompact 𝕜 (Fin n) → ℂ) := LinearMap.pi fun k => (innerₛₗ ℂ (D.E.ρ (j k) x)) ∘ₗ U.subtype
  obtain ⟨W, fd, hW⟩ := exists_finiteDimensional_of_inner_mem (generalLinearMatrixGroup₂ 𝕜 n) A (LinearMap.range L)
  let W0 := Submodule.span ℂ (Set.range fun b => adjoint (Φ b).1 x)
  have ad : ∀ b g y, adjoint (Φ b).1 (D.E.ρ (j g) y) = A.ρ g (adjoint (Φ b).1 y) := fun b g => adj_tw _ _ _ ((Φ b).2 g)
  have : FiniteDimensional ℂ W0 := Submodule.finiteDimensional_of_le (S₂ := W) (Submodule.span_le.2 (by
    rintro _ ⟨b, rfl⟩
    refine hW _ fun y => ⟨U.orthogonalProjectionOnto ((Φ b).1 y), funext fun k => ?_⟩
    show ⟪_, U.starProjection _⟫_ℂ = _
    rw [← ad, adjoint_inner_left, ← Submodule.inner_starProjection_left_eq_right,
      Submodule.starProjection_eq_self_iff.2 (show D.E.ρ (j k) x ∈ U from Submodule.subset_span ⟨_, jK _ k.2, rfl⟩)]))
  have WV : W0 ≤ KFiniteVectorSpace A := Submodule.span_le.2 (by
    rintro _ ⟨b, rfl⟩
    exact kx.map (π' := ur A) (adjoint (Φ b).1).toLinearMap fun k hk => ⟨_, jK k hk, (ad b k x).symm⟩)
  let u := stdOrthonormalBasis ℂ W0
  have nm : ∀ b (a : A.E), ‖(Φ b).1 a‖ = ‖a‖ * ‖b‖ := fun b a => by
    have := congrArg norm (h2 b b a a)
    simp only [inner_self_eq_norm_sq_to_K, norm_mul, norm_pow, norm_algebraMap', norm_norm] at this
    rw [← pow_left_inj₀ (norm_nonneg _) (by positivity) two_ne_zero, this]; ring
  let β : A.E → B.E →L[ℂ] D.E.E := fun a => LinearMap.mkContinuous
    { toFun := fun b => (Φ b).1 a, map_add' := fun _ _ => by simp, map_smul' := fun _ _ => by simp } ‖a‖ fun b => (nm b a).le
  have ex : x = ∑ i, (Φ (adjoint (β (u i).1) x)).1 (u i).1 := by
    obtain ⟨S, hS, S0⟩ := (Submodule.ne_bot_iff _).1 hA
    obtain ⟨a, ha⟩ := DFunLike.ne_iff.1 S0
    refine sub_eq_zero.1 (total D.E {y | ∃ b a, y = (Φ b).1 a} ?_ ⟨Φ.symm ⟨S, hS⟩, a, by simp⟩ ha ?_)
    · rintro g _ ⟨b, a, rfl⟩
      refine Submodule.subset_span ⟨B.ρ ⟨_, dec g⟩ b, A.ρ (p g.1) a, ?_⟩
      rw [(Φ _).2, h1, ← (ur D.E).mul]; simp
    · rintro _ ⟨b, a, rfl⟩
      have := congrArg (fun y : W0 => ⟪a, y.1⟫_ℂ) (u.sum_repr' ⟨_, Submodule.subset_span ⟨b, rfl⟩⟩)
      simp only [Submodule.coe_sum, Submodule.coe_smul, inner_sum, inner_smul_right, Submodule.coe_inner,
        adjoint_inner_right] at this
      rw [inner_sub_right, inner_sum, ← this, sub_eq_zero]
      exact Finset.sum_congr rfl fun i _ => by rw [h2, adjoint_inner_right]; rfl
  rw [show φ = ∑ i, (D.rp ((Φ (adjoint (β (u i).1) x)).1 (u i).1)).1 by
    rw [← Submodule.coe_sum, ← map_sum, ← ex, eφ]]
  refine Submodule.sum_mem _ fun i _ => Submodule.subset_span ?_
  have kc : IsKFiniteVector₂ (ur B) {b | b.1 ∈ AutomorphicRepresentationsGL.StandardMaximalCompactAdelic K n} (adjoint (β (u i).1) x) := kx.map (π' := ur B) (adjoint (β (u i).1)).toLinearMap
    fun k hk => ⟨k.1, hk, (adj_tw (β (u i).1) (B.ρ k) (D.E.ρ k.1) (fun b => h1 k b _) _).symm⟩
  generalize adjoint (β (u i).1) x = c at kc
  have kf : ∀ v : KFiniteVectorSpace A, IsKFiniteVector₂ (ur D.E) (AutomorphicRepresentationsGL.StandardMaximalCompactAdelic K n) ((Φ c).1 v.1) := fun v => by
    set Z := Submodule.span ℂ ((fun k => B.ρ k c) '' {b | b.1 ∈ AutomorphicRepresentationsGL.StandardMaximalCompactAdelic K n})
    have : FiniteDimensional ℂ Z := kc
    have : FiniteDimensional ℂ (sp A v.1) := v.2
    let b2 : Z →ₗ[ℂ] sp A v.1 →ₗ[ℂ] D.E.E := LinearMap.mk₂ ℂ (fun b a => (Φ b.1).1 a.1) (fun _ _ _ => by simp)
      (fun _ _ _ => by simp) (fun _ _ _ => map_add _ _ _) fun _ _ _ => map_smul _ _ _
    refine Submodule.finiteDimensional_of_le (S₂ := LinearMap.range (TensorProduct.lift b2)) (Submodule.span_le.2 ?_)
    rintro _ ⟨k, hk, rfl⟩
    have m := k2 _ (mem_KA'.1 hk).1
    refine ⟨(⟨_, Submodule.subset_span ⟨⟨_, dec k⟩, mul_mem (inv_mem (jK _ m)) hk, rfl⟩⟩ : Z) ⊗ₜ
      ⟨_, kSpan_invariant A _ _ m _ (mem_kSpan_self A _)⟩, ?_⟩
    show (Φ (B.ρ _ c)).1 (A.ρ _ v.1) = D.E.ρ k _
    rw [(Φ _).2, h1, ← (ur D.E).mul]; simp
  let T' : (GL (Fin n) 𝕜 → ℂ) →ₗ[ℂ] (AutomorphicRepresentationsGL.GA K (Fin n) → ℂ) :=
    π.1.subtype ∘ₗ D.rp ∘ₗ (Φ c).1.toLinearMap ∘ₗ (KFiniteVectorSpace A).subtype ∘ₗ s
  have eT : ∀ v, T' (cf A χ a0 v) = (D.rp ((Φ c).1 v.1)).1 := fun v => by simp [T', hs']
  have eI : ∀ v : KFiniteVectorSpace A, D.i (D.rp ((Φ c).1 v.1)) = (Φ c).1 v.1 := fun v => D.inclusion_representative_of_kFinite T (kf v)
  have hι : ∀ g y, (Φ c).1 (A.ρ g y) = D.E.ρ (j g) ((Φ c).1 y) := (Φ c).2
  clear_value T'
  generalize (Φ c).1 = ι at eT eI hι kf
  refine ⟨T', ?_, ?_, _, ⟨⟨_, WV (u i).2⟩, rfl⟩, eT _⟩
  · rintro _ ⟨v, rfl⟩
    refine ⟨by rw [eT]; exact (D.rp _).2, fun k hk => ?_, fun X g => ?_⟩
    · rw [rt_cf_eq_cf_kV A hχ a0 hk, eT, eT]
      refine congrArg Subtype.val (D.inj (a₂ := ⟨_, π.rinv _ _ (D.rp (ι v.1)).2⟩) ?_)
      exact (eI _).trans ((hι k v.1).trans ((congrArg _ (eI v).symm).trans (D.i_K (jK k hk) _).symm))
    · rw [show lieDerivativeAlong _ X _ = _ from lD_cf_eq_cf_DL_add A hχ a0 X v, eT, eT]
      refine D.hasDerivAt_pointwise (γ := fun t => j (matrixExpGL X t)) (((Continuous.prodMk_left 1).comp cj).comp (continuous_expG X))
        (by simp [expG_zero]) (fun t => ?_) g
      rw [eI, eI]
      exact der A hχ ι (fun g => D.E.ρ (j g)) hι X v t
  · rintro _ ⟨v, rfl⟩
    rw [eT]
    exact (D.fin_iff _).2 ((eI v).symm ▸ kf v)
end LocalHarmonicAnalysis.NumberFieldFlath
end
end
