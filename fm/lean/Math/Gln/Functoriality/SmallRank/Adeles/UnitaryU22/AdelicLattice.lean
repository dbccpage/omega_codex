import Gln.Functoriality.SmallRank.ModuliSpaces.ComplexUniformisation.HermitianDomain
import Gln.Functoriality.SmallRank.Adeles.UnitarySimilitudes.IntegralAdelesLattice
import Gln.Functoriality.SmallRank.AutomorphicForms.CuspidalBasics.AdelicGroup
section
open NumberField Matrix Filter Topology
open AdelicSymplecticBasics (Pl Fv toV)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace MiddleDegreeVanishing
variable {F : Type} [Field F] [NumberField F] [IsCMField F]
namespace AdelicLatticeRationalPoints
open AdelicSimilitudeCharacter IntegralAdeleLattice LevelSubgroupConjugation
def pSet (c : UnitarySimilitudeSetting F) (x : GUa F) : Set (AdVec F) := {w | inLat c ((x⁻¹ : GUa F).1.val *ᵥ w)}
variable {c : UnitarySimilitudeSetting F} {x : GUa F}
theorem mem_lat {y : UnitaryLift.EvenUnitaryIndex 2 → F} : y ∈ rationalAdelicLatticeSet c x ↔ rationalToAdelicVector₂ y ∈ pSet c x := Iff.rfl
theorem inLat_iff {v : AdVec F} : inLat c v ↔ v ∈ c.eV '' (c.D.Λ : Set c.D.V) :=
  ⟨fun h => ⟨_, h, c.eV.apply_symm_apply v⟩, by
    rintro ⟨y, hy, rfl⟩
    unfold inLat; simpa using hy⟩
theorem xi_x (x : GUa F) : (x⁻¹ : GUa F).1.val * x.1.val = 1 := by
  rw [← Units.val_mul, ← Subgroup.coe_mul, inv_mul_cancel]; rfl
theorem x_xi (x : GUa F) : x.1.val * (x⁻¹ : GUa F).1.val = 1 := by
  rw [← Units.val_mul, ← Subgroup.coe_mul, mul_inv_cancel]; rfl
theorem pSet_open : IsOpen (pSet c x) := by
  have : pSet c x = (fun w => (x⁻¹ : GUa F).1.val *ᵥ w) ⁻¹' (c.eV '' (c.D.Λ : Set c.D.V)) := by
    ext w; exact inLat_iff
  rw [this]
  exact c.Λ_open.preimage (Continuous.matrix_mulVec continuous_const continuous_id)
theorem pSet_compact : IsCompact (pSet c x) := by
  have : pSet c x = (fun w => x.1.val *ᵥ w) '' (c.eV '' (c.D.Λ : Set c.D.V)) := by
    ext w
    constructor
    · intro h
      exact ⟨_, inLat_iff.1 h, by simp [mulVec_mulVec, x_xi]⟩
    · rintro ⟨v, hv, rfl⟩
      show inLat c _
      rw [mulVec_mulVec, xi_x, one_mulVec]
      exact inLat_iff.2 hv
  rw [this]
  exact c.Λ_cpt.image (Continuous.matrix_mulVec continuous_const continuous_id)
theorem rationalVector_denseRange : DenseRange (rationalToAdelicVector₂ (F := F)) :=
  DenseRange.piMap fun _ => AutomorphicRepresentationsGL.strongApproximation_finiteAdeles
theorem rationalVector_add₄ (y y' : UnitaryLift.EvenUnitaryIndex 2 → F) : rationalToAdelicVector₂ (y + y') = rationalToAdelicVector₂ y + rationalToAdelicVector₂ y' := by
  funext i; simp [rationalToAdelicVector₂]
theorem rationalVector_sub₄ (y y' : UnitaryLift.EvenUnitaryIndex 2 → F) : rationalToAdelicVector₂ (y - y') = rationalToAdelicVector₂ y - rationalToAdelicVector₂ y' := by
  funext i; simp [rationalToAdelicVector₂]
theorem rationalVector_nsmul₂ (n : ℕ) (y : UnitaryLift.EvenUnitaryIndex 2 → F) : rationalToAdelicVector₂ (n • y) = n • rationalToAdelicVector₂ y := by
  funext i; simp [rationalToAdelicVector₂]
theorem rationalVector_mulVec₃ (g : Matrix (UnitaryLift.EvenUnitaryIndex 2) (UnitaryLift.EvenUnitaryIndex 2) F) (y : UnitaryLift.EvenUnitaryIndex 2 → F) :
    rationalToAdelicVector₂ (g *ᵥ y) = g.map (algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F)) *ᵥ rationalToAdelicVector₂ y := by
  funext i; exact RingHom.map_mulVec _ g y i
theorem nsmul_inj {n : ℕ} (hn : 0 < n) {v v' : AdVec F} (h : n • v = n • v') : v = v' := by
  funext i
  have := congrFun h i
  simp only [Pi.smul_apply, nsmul_eq_mul] at this
  exact (nat_unit hn).mul_left_cancel this
theorem mv_conj {A : Type} [CommRing A] {Xi Xv G K : Matrix (UnitaryLift.EvenUnitaryIndex 2) (UnitaryLift.EvenUnitaryIndex 2) A} (h1 : Xv * Xi = 1) (h2 : Xi * Xv = 1)
    (e : G * Xv = Xv * K) (w : UnitaryLift.EvenUnitaryIndex 2 → A) : Xi *ᵥ (G *ᵥ w) = K *ᵥ (Xi *ᵥ w) := by
  have : Xi * G = K * Xi := by
    calc Xi * G = Xi * (G * (Xv * Xi)) := by rw [h1, Matrix.mul_one]
      _ = Xi * (G * Xv) * Xi := by simp only [Matrix.mul_assoc]
      _ = (Xi * Xv) * K * Xi := by rw [e]; simp only [Matrix.mul_assoc]
      _ = K * Xi := by rw [h2, Matrix.one_mul]
  rw [mulVec_mulVec, mulVec_mulVec, this]
def rationalLatticeSubmodule₂ (c : UnitarySimilitudeSetting F) (x : GUa F) : Submodule (𝓞 F) (UnitaryLift.EvenUnitaryIndex 2 → F) where
  carrier := rationalAdelicLatticeSet c x
  zero_mem' := by
    show inLat c _
    have : rationalToAdelicVector₂ (0 : UnitaryLift.EvenUnitaryIndex 2 → F) = 0 := by funext i; simp [rationalToAdelicVector₂]
    rw [this, mulVec_zero]
    unfold inLat; simp
  add_mem' := fun {a b} ha hb => by
    show inLat c _
    rw [rationalVector_add₄, mulVec_add]
    exact inLattice_add ha hb
  smul_mem' := fun a y hy => by
    show inLat c _
    obtain ⟨b, rfl⟩ := c.eO.surjective a
    have e : rationalToAdelicVector₂ ((c.eO b) • y) = algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F) (c.eO b : F) • rationalToAdelicVector₂ y := by
      funext i
      simp [rationalToAdelicVector₂, Algebra.smul_def]
    rw [e, mulVec_smul]
    unfold inLat
    have e2 := c.eV_lin b (c.eV.symm ((x⁻¹ : GUa F).1.val *ᵥ rationalToAdelicVector₂ y))
    rw [c.eV.apply_symm_apply] at e2
    rw [← e2, c.eV.symm_apply_apply]
    exact c.D.Λ.smul_mem b hy
theorem mem_span {y : UnitaryLift.EvenUnitaryIndex 2 → F} : y ∈ Submodule.span (𝓞 F) (rationalAdelicLatticeSet c x) ↔ y ∈ rationalAdelicLatticeSet c x := by
  have : Submodule.span (𝓞 F) (rationalAdelicLatticeSet c x) = rationalLatticeSubmodule₂ c x := Submodule.span_eq (rationalLatticeSubmodule₂ c x)
  rw [this]; rfl
theorem ext_cong (g : Matrix (UnitaryLift.EvenUnitaryIndex 2) (UnitaryLift.EvenUnitaryIndex 2) F) (m : ℕ) (h : ∀ y ∈ rationalAdelicLatticeSet c x, ∃ y' ∈ rationalAdelicLatticeSet c x, g *ᵥ y - y = m • y')
    {w : AdVec F} (hw : w ∈ pSet c x) : ∃ z ∈ pSet c x, g.map (algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F)) *ᵥ w - w = m • z := by
  have hcl : IsClosed ((fun z : AdVec F => m • z) '' pSet c x) :=
    (pSet_compact.image (continuous_const_smul m)).isClosed
  have hT : IsClosed {w : AdVec F | g.map (algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F)) *ᵥ w - w ∈ (fun z : AdVec F => m • z) '' pSet c x} :=
    hcl.preimage ((Continuous.matrix_mulVec continuous_const continuous_id).sub continuous_id)
  have hs : pSet c x ∩ Set.range rationalToAdelicVector₂ ⊆ {w : AdVec F | g.map (algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F)) *ᵥ w - w ∈ (fun z : AdVec F => m • z) '' pSet c x} := by
    rintro _ ⟨h1, y, rfl⟩
    obtain ⟨y', hy', e⟩ := h y h1
    refine ⟨rationalToAdelicVector₂ y', hy', ?_⟩
    show m • rationalToAdelicVector₂ y' = _
    rw [← rationalVector_nsmul₂, ← e, rationalVector_sub₄, rationalVector_mulVec₃]
  obtain ⟨z, hz, e⟩ := hT.closure_subset_iff.2 hs (rationalVector_denseRange.open_subset_closure_inter pSet_open hw)
  exact ⟨z, hz, e.symm⟩
end AdelicLatticeRationalPoints
end MiddleDegreeVanishing
end
end
section
open NumberField Matrix Filter Topology
open AdelicSymplecticBasics (Pl Fv toV)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace MiddleDegreeVanishing
variable {F : Type} [Field F] [NumberField F] [IsCMField F]
namespace AdelicLatticeRationalPoints
open AdelicSimilitudeCharacter RationalLevelSimilitude IntegralAdeleLattice LevelSubgroupConjugation
variable {c : UnitarySimilitudeSetting F} {x : GUa F}
theorem star_conj (a : F) : star a = UniformisedCompactification.cmConj F a := rfl
theorem uni_iff (g : GL (UnitaryLift.EvenUnitaryIndex 2) F) : UniformisedCompactification.IsUni g ↔ g.valᴴ * UnitaryLift.EvenFormMatrix 2 F * g.val = UnitaryLift.EvenFormMatrix 2 F := by
  have e : (g.val.map (UniformisedCompactification.cmConj F))ᵀ = g.valᴴ := by
    ext i j; simp [star_conj]
  unfold UniformisedCompactification.IsUni
  rw [e]; rfl
theorem uni_core {i : MiddleDegreeVanishing.SG.Lev c.D} {γ : GL (UnitaryLift.EvenUnitaryIndex 2) F} (hγ : γ ∈ GUq F) {k : GUa F} (hk : k ∈ kLevel c i)
    (e : rationalToAdelicGL₆ γ * x.1 = x.1 * k.1) : UniformisedCompactification.IsUni γ := by
  obtain ⟨r, h0, hr⟩ := id hγ
  have e1 : adelicSimilitude (iotaMap ⟨γ, hγ⟩) = qUnit r h0.ne' := adelicSimilitude_eq _ _ (rat_sim γ r hr)
  have e2 : iotaMap ⟨γ, hγ⟩ * x = x * k := Subtype.ext e
  have e3 := congrArg adelicSimilitude e2
  rw [map_mul, map_mul, mul_comm, e1, mul_left_cancel_iff] at e3
  have e4 := level_rat c i k hk r h0 e3.symm
  subst e4
  exact (uni_iff γ).2 (by simpa using hr)
theorem lev_core {i : MiddleDegreeVanishing.SG.Lev c.D} (hr : i.r = 0) (hn : 0 < i.n) {γ : GL (UnitaryLift.EvenUnitaryIndex 2) F} {k : GUa F} (hk : k ∈ kLevel c i)
    (e : rationalToAdelicGL₆ γ * x.1 = x.1 * k.1) {y : UnitaryLift.EvenUnitaryIndex 2 → F} (hy : y ∈ rationalAdelicLatticeSet c x) :
    ∃ y' ∈ rationalAdelicLatticeSet c x, γ.val *ᵥ y - y = i.n • y' := by
  have hC := ((Kof_iff c i hr hn k).1 hk).2
  obtain ⟨z, hz, ez⟩ := hC _ hy
  have hn' : (i.n : F) ≠ 0 := by exact_mod_cast hn.ne'
  have e0 : i.n • ((i.n : F)⁻¹ • (γ.val *ᵥ y - y)) = γ.val *ᵥ y - y := by
    rw [← Nat.cast_smul_eq_nsmul F, smul_smul, mul_inv_cancel₀ hn', one_smul]
  have eM : γ.val.map (algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F)) * x.1.val = x.1.val * k.1.val := congrArg Units.val e
  refine ⟨_, ?_, e0.symm⟩
  have e1 : (x⁻¹ : GUa F).1.val *ᵥ rationalToAdelicVector₂ ((i.n : F)⁻¹ • (γ.val *ᵥ y - y)) = z := by
    apply nsmul_inj hn
    rw [← mulVec_smul, ← rationalVector_nsmul₂, e0, rationalVector_sub₄, rationalVector_mulVec₃, mulVec_sub, mv_conj (x_xi x) (xi_x x) eM]
    exact ez
  show inLat c _
  rw [e1]; exact hz
theorem stab_of {k : GUa F} (hs : adelicSimilitude k = 1) (h : ∀ v, inLat c v → inLat c (k.1.val *ᵥ v)) : StabilisesLattice₂ c k.1.val := by
  refine fun v => ⟨fun hv => ?_, h v⟩
  have hv' : c.eG.symm k • c.eV.symm v ∈ c.D.Λ := by
    rw [← act_symm]; exact hv
  refine (c.D.perf _).2 fun y' hy' => ?_
  have hy2 : c.eG.symm k • y' ∈ c.D.Λ := by
    have := h (c.eV y') (by unfold inLat; simpa using hy')
    unfold inLat at this
    rwa [act_symm, c.eV.symm_apply_apply] at this
  have e := psi_sim c (c.eG.symm k) (c.eV.symm v) y'
  rw [c.eG.apply_symm_apply, hs, (c.D.perf _).1 hv' _ hy2] at e
  rw [c.ψ_eq]
  simpa using e.symm
theorem cong_core {i : MiddleDegreeVanishing.SG.Lev c.D} (hr : i.r = 0) (hn : 0 < i.n) {γ : GL (UnitaryLift.EvenUnitaryIndex 2) F} (hu : UniformisedCompactification.IsUni γ)
    (h : ∀ y ∈ rationalAdelicLatticeSet c x, ∃ y' ∈ rationalAdelicLatticeSet c x, γ.val *ᵥ y - y = i.n • y') :
    γ ∈ GUq F ∧ ∃ k ∈ kLevel c i, rationalToAdelicGL₆ γ * x.1 = x.1 * k.1 := by
  have hU := (uni_iff γ).1 hu
  have hγ : γ ∈ GUq F := ⟨1, one_pos, by simpa using hU⟩
  refine ⟨hγ, x⁻¹ * iotaMap ⟨γ, hγ⟩ * x, ?_, ?_⟩
  · have s1 : adelicSimilitude (iotaMap ⟨γ, hγ⟩) = 1 := adelicSimilitude_eq _ _ (by
      have := rat_sim γ 1 (by simpa using hU)
      show (γ.val.map (algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F)))ᴴ * UnitaryLift.EvenFormMatrix 2 (AutomorphicRepresentationsGL.FiniteAdeles₄ F) * γ.val.map (algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F)) = _
      simpa using this)
    have hs : adelicSimilitude (x⁻¹ * iotaMap ⟨γ, hγ⟩ * x) = 1 := by
      rw [map_mul, map_mul, s1, map_inv]; simp
    have eM : γ.val.map (algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F)) * x.1.val = x.1.val * (x⁻¹ * iotaMap ⟨γ, hγ⟩ * x : GUa F).1.val := by
      have : (x⁻¹ * iotaMap ⟨γ, hγ⟩ * x : GUa F).1.val = (x⁻¹ : GUa F).1.val * γ.val.map (algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F)) * x.1.val := rfl
      rw [this, ← Matrix.mul_assoc, ← Matrix.mul_assoc, x_xi, Matrix.one_mul]
    have hC : IsCongruentOneOnLattice c i.n (x⁻¹ * iotaMap ⟨γ, hγ⟩ * x : GUa F).1.val := fun v hv => by
      have hw : x.1.val *ᵥ v ∈ pSet c x := by
        show inLat c _
        rwa [mulVec_mulVec, xi_x, one_mulVec]
      obtain ⟨z, hz, e⟩ := ext_cong γ.val i.n h hw
      refine ⟨_, hz, ?_⟩
      have t : (x⁻¹ : GUa F).1.val *ᵥ (x.1.val *ᵥ v) = v := by rw [mulVec_mulVec, xi_x, one_mulVec]
      have e2 := congrArg (fun u => (x⁻¹ : GUa F).1.val *ᵥ u) e
      rwa [mulVec_sub, mv_conj (x_xi x) (xi_x x) eM, mulVec_smul, t] at e2
    refine (Kof_iff c i hr hn _).2 ⟨stab_of hs fun v hv => ?_, hC⟩
    obtain ⟨z, hz, e⟩ := hC v hv
    rw [sub_eq_iff_eq_add.1 e]
    exact inLattice_add (inLattice_nsmul _ hz) hv
  · have : (x * (x⁻¹ * iotaMap ⟨γ, hγ⟩ * x) : GUa F) = iotaMap ⟨γ, hγ⟩ * x := by group
    exact (congrArg Subtype.val this).symm
theorem int_of_mem {t : F} (h : algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F) t ∈ intAd F) : t ∈ (algebraMap (𝓞 F) F).range := by
  refine IsDedekindDomain.HeightOneSpectrum.mem_integers_of_valuation_le_one F t fun v => ?_
  have := mem_intAd'.1 h v
  rwa [show (algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F) t) v = (t : v.adicCompletion F) from rfl,
    IsDedekindDomain.HeightOneSpectrum.valuedAdicCompletion_eq_valuation'] at this
theorem fg_core (c : UnitarySimilitudeSetting F) (x : GUa F) : (Submodule.span (𝓞 F) (rationalAdelicLatticeSet c x)).FG := by
  have hC : IsCompact (⋃ i, (fun v : AdVec F => v i) '' pSet c x) :=
    isCompact_iUnion fun i => pSet_compact.image (continuous_apply i)
  obtain ⟨b, hb, h⟩ := exists_clear hC
  have hb' : (b : F) ≠ 0 := by exact_mod_cast hb.ne'
  let φ : (UnitaryLift.EvenUnitaryIndex 2 → 𝓞 F) →ₗ[𝓞 F] (UnitaryLift.EvenUnitaryIndex 2 → F) :=
    { toFun := fun o i => (b : F)⁻¹ * (o i : F)
      map_add' := fun o o' => by funext i; simp [mul_add]
      map_smul' := fun a o => by
        funext i
        simp [Algebra.smul_def, mul_left_comm] }
  have hle : Submodule.span (𝓞 F) (rationalAdelicLatticeSet c x) ≤ LinearMap.range φ := by
    refine Submodule.span_le.2 fun y hy => ?_
    have hi : ∀ i, ∃ o : 𝓞 F, algebraMap (𝓞 F) F o = (b : F) * y i := fun i => by
      refine int_of_mem ?_
      have := h _ (Set.mem_iUnion.2 ⟨i, _, mem_lat.1 hy, rfl⟩)
      simpa [rationalToAdelicVector₂] using this
    choose o ho using hi
    refine ⟨o, funext fun i => ?_⟩
    show (b : F)⁻¹ * algebraMap (𝓞 F) F (o i) = y i
    rw [ho, inv_mul_cancel_left₀ hb']
  rw [← Submodule.map_comap_eq_of_le hle]
  exact (IsNoetherian.noetherian _).map φ
theorem span_core (c : UnitarySimilitudeSetting F) (x : GUa F) : Submodule.span F (Submodule.span (𝓞 F) (rationalAdelicLatticeSet c x) : Set (UnitaryLift.EvenUnitaryIndex 2 → F)) = ⊤ := by
  obtain ⟨a, ha, -, hL⟩ := lattice_cmp c
  refine eq_top_iff.2 fun y _ => ?_
  have hC : IsCompact (Set.range ((x⁻¹ : GUa F).1.val *ᵥ rationalToAdelicVector₂ y)) := (Set.finite_range _).isCompact
  obtain ⟨b, hb, h⟩ := exists_clear hC
  have hm : (a * b) • y ∈ rationalAdelicLatticeSet c x := by
    show inLat c _
    have e : (x⁻¹ : GUa F).1.val *ᵥ rationalToAdelicVector₂ ((a * b) • y) = a • b • ((x⁻¹ : GUa F).1.val *ᵥ rationalToAdelicVector₂ y) := by
      rw [rationalVector_nsmul₂, mulVec_smul, mul_smul]
    rw [e]
    refine hL _ fun i => ?_
    simpa using h _ ⟨i, rfl⟩
  have hn : ((a * b : ℕ) : F) ≠ 0 := by exact_mod_cast (mul_pos ha hb).ne'
  have e : y = ((a * b : ℕ) : F)⁻¹ • ((a * b) • y) := by
    rw [← Nat.cast_smul_eq_nsmul F, smul_smul, inv_mul_cancel₀ hn, one_smul]
  rw [e]
  exact Submodule.smul_mem _ _ (Submodule.subset_span (Submodule.subset_span hm))
end AdelicLatticeRationalPoints
end MiddleDegreeVanishing
end
end
