import Gln.AnabelianGeometry.ReciprocityLaw.GoodReduction.KummerField
import Gln.AnabelianGeometry.ProPReciprocityLaw.Descent.Universal
import Gln.AnabelianGeometry.ProPReciprocityLaw.Motives.LocalSteps

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Motives
open Filter Topology Matrix Function AnabelianReciprocityLaw AnabelianReciprocityLaw.DeRham
open AnabelianReciprocityLaw.Reduction (IsGeometricField)
open Forms.Rigidity (continuous_of_isOpen_stabilizer smul_valuationSubring_eq_iff)

namespace LevelCurve
variable {p : ℕ} {k κ P : Type} [Field k] [Field κ] [Group P] [TopologicalSpace P]
  [IsTopologicalGroup P] [CompactSpace P]

theorem exists_model [Algebra k κ] [IsGalois k κ] [IsAlgClosed κ] (X : Curve p κ P) {T : Finset X.E}
    (hT : IntermediateField.adjoin κ T = X.F)
    (h : ∀ σ : Gal(κ/k), σ.toRingEquiv ∈ X.galois ∧ ∀ y ∈ T, X.lift σ.toRingEquiv y = y) :
    ∃ (C : FieldCurve k) (ι : X.E →+* C.Ω) (θ : κ →ₐ[k] C.Ω), (∀ c, θ c = ι (algebraMap κ X.E c)) ∧
      (∀ y ∈ T, ι y ∈ C.F) ∧ IsGeometricField C κ (ι.comp (algebraMap X.F X.E)) := by
  obtain ⟨Ω, _, _, _, _⟩ : ∃ (Ω : Type) (_ : Field Ω) (_ : Algebra X.E Ω), IsAlgClosure X.E Ω :=
    ⟨AlgebraicClosure X.E, _, _, inferInstance⟩
  let ι := algebraMap X.E Ω
  let _ := (ι.comp (algebraMap κ X.E)).toAlgebra
  let _ := ((algebraMap κ Ω).comp (algebraMap k κ)).toAlgebra
  have : IsScalarTower κ X.E Ω := .of_algebraMap_eq' rfl
  have : IsScalarTower k κ Ω := .of_algebraMap_eq' rfl
  let F := IntermediateField.adjoin k (ι '' T)
  have mem (y) (hy : y ∈ T) : ι y ∈ F := IntermediateField.subset_adjoin _ _ ⟨y, hy, rfl⟩
  have const (x : Ω) : (∃ c, algebraMap κ Ω c = x) ↔ IsAlgebraic k x :=
    ⟨fun ⟨c, hc⟩ => hc ▸ (Algebra.IsAlgebraic.isAlgebraic c).algebraMap, fun hx =>
      minpoly.mem_range_of_degree_eq_one κ x
        (IsAlgClosed.degree_eq_one_of_irreducible κ (minpoly.irreducible hx.isIntegral.tower_top))⟩
  have above (S : Subfield Ω) (hκ : ∀ x, IsAlgebraic k x → x ∈ S) (hS : ∀ x ∈ F, x ∈ S) (y : X.F) :
      ι y ∈ S := (Subfield.closure_le (t := S.comap ι)).2 (Set.union_subset
    (Set.range_subset_iff.2 fun c => hκ _ ((const _).1 ⟨c, rfl⟩)) fun y hy => hS _ (mem y hy)) (hT.ge y.2)
  have below (S : Subfield X.E) (hk : ∀ c, algebraMap κ X.E (algebraMap k κ c) ∈ S)
      (hS : ∀ y ∈ T, y ∈ S) : F.toSubfield ≤ S.map ι := Subfield.closure_le.2
    (Set.union_subset (Set.range_subset_iff.2 fun c => ⟨_, hk c, rfl⟩) (Set.image_mono hS))
  have : Algebra.IsAlgebraic F Ω := by
    let A := algebraicClosure F Ω
    let j : X.F →+* A := (ι.comp (algebraMap X.F X.E)).codRestrict A <| above A.toSubfield
      (fun x hx => hx.isIntegral.tower_top (A := F)) fun x hx => A.algebraMap_mem ⟨x, hx⟩
    have : Algebra.IsIntegral A Ω := ⟨RingHom.IsIntegral.tower_top j (algebraMap A Ω)
      (.trans (algebraMap X.F X.E) ι Algebra.IsIntegral.isIntegral Algebra.IsIntegral.isIntegral)⟩
    have := this.isAlgebraic
    exact .trans F A Ω
  refine ⟨⟨Ω, F, IntermediateField.fg_adjoin_of_finite (T.finite_toSet.image _), ?_,
    eq_bot_iff.2 fun x hx => ?_, this, ∅, Set.finite_empty⟩, ι, IsScalarTower.toAlgHom k κ Ω,
    fun _ => rfl, mem, Set.ext const, le_antisymm ?_ (Subfield.closure_le.2 ?_)⟩
  · have e := trdeg_add_eq k F (A := Ω)
    rwa [← trdeg_add_eq k κ (A := Ω), ← trdeg_add_eq κ X.E (A := Ω), X.trdeg, trdeg_eq_zero (R := F),
      trdeg_eq_zero (A := κ), trdeg_eq_zero (R := X.E), add_zero, zero_add, add_zero] at e
  · obtain ⟨c, hc⟩ := (const x).2 (mem_algebraicClosure_iff.1 hx).algebraMap
    obtain ⟨c, rfl⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := k) c).2 fun σ => by
      have semi := X.lift_algebraMap _ (h σ).1
      obtain ⟨y, hy, e⟩ := below ((X.lift σ.toRingEquiv).toRingHom.eqLocusField (.id _))
        (fun c => (semi _).trans (congrArg _ (σ.commutes c))) (h σ).2 x.2
      obtain rfl := ι.injective (e.trans hc.symm)
      exact (algebraMap κ X.E).injective ((semi c).symm.trans hy)
    exact ⟨c, Subtype.ext hc⟩
  · rintro _ ⟨y, rfl⟩
    exact above _ (fun _ h => Subfield.subset_closure (.inr h))
      (fun _ h => Subfield.subset_closure (.inl h)) y
  · rintro x (hx | hx)
    · obtain ⟨y, hy, e⟩ := below X.F.toSubfield (fun _ => X.F.algebraMap_mem _)
        (IntermediateField.adjoin_le_iff.1 hT.le) hx
      exact ⟨⟨y, hy⟩, e⟩
    · obtain ⟨c, e⟩ := (const x).2 hx
      exact ⟨algebraMap κ _ c, e⟩

variable (X : UniversalCover p κ P) {C : FieldCurve k} {ι : X.E →+* C.Ω}

theorem exists_smul_eq {Ω : Type} [Field Ω] (ι φ : X.E →+* Ω) (h : ∀ y ∈ X.F, φ y = ι y) :
    ∃ γ : P, ∀ y, ι (γ • y) = φ y := by
  let _ := ι.toAlgebra
  let ψ : X.E →ₐ[X.F] Ω := ⟨φ, fun y => h y y.2⟩
  obtain ⟨γ, hγ⟩ := X.galoisEquiv.surjective (ψ.restrictNormal' X.E)
  exact ⟨γ, fun y => (congrArg ι (AlgEquiv.congr_fun hγ y)).trans (ψ.restrictNormal_commutes X.E y)⟩

theorem exists_conj (X : Curve p κ P) {T : Finset X.E} (hT : IntermediateField.adjoin κ T = X.F) {σ}
    (hσ : σ ∈ X.galois) (fixes : ∀ z ∈ T, X.lift σ z = z) {Ω : Type} [Field Ω] (ι : X.E →+* Ω)
    (s : Ω →+* Ω) (lies : ∀ c, ι (algebraMap κ X.E (σ c)) = s (ι (algebraMap κ X.E c)))
    (hs : ∀ z ∈ T, s (ι z) = ι z) {x y : Ω → Ω} {u v : P} (hx : ∀ z, ι (u • z) = x (ι z))
    (hy : ∀ z, ι (v • z) = y (ι z)) (h : ∀ z, y (s z) = s (x z)) : ∃ γ, v * γ = γ * X.aut σ u := by
  obtain ⟨γ, hγ⟩ : ∃ γ : P, ∀ z, ι (X.lift σ (γ • z)) = s (ι z) :=
    exists_smul_eq _ (ι.comp (X.lift σ).toRingHom) (s.comp ι) fun z hz => RingHom.eqOn_field_closure (by
      rintro z (⟨c, rfl⟩ | hz) <;> change s (ι _) = ι (X.lift σ _)
      · rw [X.lift_algebraMap σ hσ, lies]
      · rw [fixes z hz, hs z hz]) (hT.ge hz)
  exact ⟨X.aut σ γ, eq_of_smul_eq_smul (α := X.E) <| (X.lift σ).surjective.forall.2 fun z =>
    ι.injective <| by simp only [mul_smul, ← X.lift_smul, hx, hy, hγ, h]⟩

open Forms.Rigidity in
theorem eq_one_of_killsInertia [Fact p.Prime] [CharZero κ] [IsAlgClosed κ] {Ω : Type} [Field Ω]
    [Algebra κ Ω] [Algebra X.E Ω] [IsScalarTower κ X.E Ω] [IsGalois X.E Ω]
    (f : Gal(Ω/X.E) →* Multiplicative ℚ_[p]) (hf : Continuous f) (h : KillsInertia κ f) (σ) : f σ = 1 := by
  have : CompactSpace f.range := isCompact_iff_compactSpace.1 (isCompact_range hf)
  have : T2Space (Multiplicative ℚ_[p]) := inferInstanceAs (T2Space ℚ_[p])
  have pro : IsProPGroup p f.range := isProPGroup_of_tendsto fun x => tendsto_subtype_rng.2 <| by
    change Tendsto (p ^ · • x.1.toAdd) atTop (𝓝 0)
    simpa using (tendsto_pow_atTop_nhds_zero_of_norm_lt_one Padic.norm_p_lt_one).mul_const x.1.toAdd
  suffices f.rangeRestrict σ = 1 from congrArg Subtype.val this
  exact eq_of_forall_mk_eq fun N => X.eq_one_of_killsInertia (pro N)
    ((QuotientGroup.mk' _).comp f.rangeRestrict)
    ((isLocallyConstant_mk N).comp_continuous (hf.subtype_mk _))
    (fun w σ hσ => by simp [show f.rangeRestrict σ = 1 from Subtype.ext (h w σ hσ)]) σ

variable (hι : IsGeometricField C κ (ι.comp (algebraMap X.F X.E)))
include hι

theorem exists_restriction : ∃ r : C.geometric →* P, Continuous r ∧ Surjective r ∧
    ∀ x y, ι (r x • y) = x.1 (ι y) := by
  choose r hr using fun x : C.geometric => exists_smul_eq X ι (.comp (x.1 : C.Ω →+* C.Ω) ι)
    fun y hy => (AnabelianReciprocityLaw.Reduction.Kummer.mem_geometric_iff hι x).1 x.2 ⟨y, hy⟩
  replace hr (x y) : ι (r x • y) = x.1 (ι y) := hr x y
  have ext {γ δ : P} (h : ∀ y, ι (γ • y) = ι (δ • y)) : γ = δ :=
    eq_of_smul_eq_smul fun y => ι.injective (h y)
  let ρ : C.geometric →* P := .mk' r fun x x' => ext fun y => by rw [mul_smul, hr, hr, hr]; rfl
  refine ⟨ρ, X.galoisEquiv.toHomeomorph.comp_continuous_iff.1 <| continuous_of_isOpen_stabilizer
    ((MulSemiringAction.toAlgAut P X.F X.E).comp ρ) fun y => ?_, fun γ => ?_, hr⟩
  · change IsOpen {x | r x • y = y}
    simp only [← ι.injective.eq_iff, hr]
    exact (stabilizer_isOpen_of_isIntegral (K := C.F) (ι y)).preimage continuous_subtype_val
  let _ := ι.toAlgebra
  have : Algebra.IsIntegral X.F C.Ω := ⟨AnabelianReciprocityLaw.Reduction.Kummer.isIntegral hι⟩
  have : IsAlgClosure X.F C.Ω := ⟨inferInstance, inferInstance⟩
  obtain ⟨s, hs⟩ : ∃ s : Gal(C.Ω/X.F), ∀ y, s (ι y) = ι (γ • y) :=
    ⟨_, (X.galoisEquiv γ).liftNormal_commutes C.Ω⟩
  refine ⟨⟨.ofRingEquiv (f := s.toRingEquiv) fun x => ?_,
    (AnabelianReciprocityLaw.Reduction.Kummer.mem_geometric_iff hι _).2 s.commutes⟩, ext fun y => (hr _ y).trans (hs y)⟩
  obtain ⟨y, hy⟩ := AnabelianReciprocityLaw.Reduction.Kummer.exists_eq_of_mem hι x.2
  exact show s x = x from hy ▸ s.commutes y

omit [IsTopologicalGroup P] [CompactSpace P] in
theorem eq_one_of_mem_inertia {V} (hV : V ∈ C.places) {s} (hs : s ∈ C.inertia V) {γ : P}
    (h : ∀ y, ι (γ • y) = s (ι y)) : γ = 1 := by
  let _ := ι.toAlgebra
  have : Algebra.IsIntegral X.F C.Ω := ⟨AnabelianReciprocityLaw.Reduction.Kummer.isIntegral hι⟩
  refine X.unramified (V.comap ι) (fun e => hV.1 <| top_unique fun x _ =>
      Layers.Places.mem_of_isAlgebraic (F := X.F) (V := V) (fun y => e.ge (ValuationSubring.mem_top y.1))
        (this.isIntegral x).isAlgebraic)
    (fun c => hV.2 _ (hι.constants.le ⟨c, rfl⟩)) γ (smul_valuationSubring_eq_iff.2 fun y => ?_)
  rw [ValuationSubring.mem_comap, ValuationSubring.mem_comap, h]
  exact smul_valuationSubring_eq_iff.1 (C.smul_eq_of_mem_inertia hs) (ι y)

variable [Fact p.Prime]

theorem apply_eq_zero [CharZero κ] [IsAlgClosed κ] {f} (hf : f ∈ AnabelianReciprocityLaw.Reduction.cohomology C p)
    {x : C.geometric} (hx : ∀ y, x.1 (ι y) = ι y) : f x = 0 := by
  let _ := ι.toAlgebra
  let _ := (ι.comp (algebraMap κ X.E)).toAlgebra
  have : IsScalarTower κ X.E C.Ω := .of_algebraMap_eq' rfl
  have : IsScalarTower κ X.F C.Ω := .of_algebraMap_eq' rfl
  have : Algebra.IsIntegral X.F C.Ω := ⟨AnabelianReciprocityLaw.Reduction.Kummer.isIntegral hι⟩
  have := this.isAlgebraic
  have : IsAlgClosure X.E C.Ω := ⟨inferInstance, .tower_top (K := X.F) X.E⟩
  let i : Gal(C.Ω/X.E) →* Gal(C.Ω/C.F) := .mk' (fun s => .ofRingEquiv (f := s.toRingEquiv) fun z => by
    obtain ⟨y, hy⟩ := AnabelianReciprocityLaw.Reduction.Kummer.exists_eq_of_mem hι z.2
    exact show s z = z from hy ▸ s.commutes y) fun _ _ => rfl
  let j := i.codRestrict C.geometric fun s =>
    (AnabelianReciprocityLaw.Reduction.Kummer.mem_geometric_iff hι _).2 fun y => s.commutes y
  have hj : Continuous j :=
    (continuous_of_isOpen_stabilizer i (stabilizer_isOpen_of_isIntegral (K := X.E))).subtype_mk _
  refine eq_one_of_killsInertia X (.comp (.mk' (.ofAdd <| f ·) hf.2.1) j) (hf.1.comp hj)
    (fun w s hs => hf.2.2 w.ring ⟨w.ne_top, fun z hz => ?_⟩ (j s) fun z hz => ?_)
    (.ofRingEquiv (f := x.1.toRingEquiv) hx)
  · obtain ⟨c, rfl⟩ := hι.constants.ge hz
    exact w.algebraMap_mem c
  · exact Descent.Universal.valuation_sub_lt_one X.F w (s.toAlgHom.restrictScalars κ)
      (smul_valuationSubring_eq_iff.1 hs) hz

omit hι [IsTopologicalGroup P] [CompactSpace P] in
theorem exists_basis [CharZero k] [T2Space P] {U : Subgroup P} {N : ℕ} {h : P → Fin N → ℚ_[p]}
    (hh : IsHomologyBasis U h) {r : C.geometric →* U} (hc : Continuous r) (hs : Surjective r)
    (inertia : ∀ V ∈ C.places, ∀ x : C.geometric, x.1 ∈ C.inertia V → r x = 1)
    (ker : ∀ f ∈ AnabelianReciprocityLaw.Reduction.cohomology C p, ∀ x, r x = 1 → f x = 0) :
    ∃ b : Module.Basis (Fin N) ℚ_[p] (AnabelianReciprocityLaw.Reduction.cohomology C p), ∀ i x, (b i).1 x = h (r x) i := by
  have : CompactSpace C.geometric := isCompact_iff_compactSpace.1 C.isClosed_geometric.isCompact
  have one : h 1 = 0 := by simpa using hh.map_mul 1 U.one_mem 1 U.one_mem
  have all {q : P → Prop} : (∀ u ∈ U, q u) ↔ ∀ x, q (r x) := Subtype.forall'.trans hs.forall
  let L : (Fin N → ℚ_[p]) →ₗ[ℚ_[p]] AnabelianReciprocityLaw.Reduction.cohomology C p :=
    { toFun c := ⟨fun x => c ⬝ᵥ h (r x),
        continuous_const.dotProduct (hh.continuousOn.comp_continuous hc.subtype_val fun x => (r x).2),
        fun x y => by simp [hh.map_mul], fun V hV x hx => by simp [inertia V hV x hx, one]⟩
      map_add' c d := Subtype.ext (funext fun x => add_dotProduct c d (h (r x)))
      map_smul' a c := Subtype.ext (funext fun x => smul_dotProduct a c (h (r x))) }
  refine ⟨(Pi.basisFun _ _).map (.ofBijective L ((bijective_iff_existsUnique _).2 fun ⟨f, hf⟩ => ?_)),
    fun i x => (congrArg (· ⬝ᵥ h (r x)) (Pi.basisFun_apply ..)).trans (single_one_dotProduct ..)⟩
  obtain ⟨φ, hφ⟩ : ∃ φ : P → ℚ_[p], ∀ x, φ (r x) = f x :=
    ⟨_, FactorsThrough.extend_apply (f := fun x => (r x).1) (fun x y e => by
      rw [← mul_inv_cancel_left x y, hf.2.1, ker f hf (x⁻¹ * y)
        (by rw [map_mul, map_inv, Subtype.ext e, inv_mul_cancel]), add_zero]) 0⟩
  refine (existsUnique_congr fun c => all.trans ?_).1 <| hh.existsUnique φ
    (continuousOn_iff_continuous_domRestrict.2 <|
      (hc.isClosedMap.isQuotientMap hc hs).continuous_iff.2 (hf.1.congr fun x => (hφ x).symm))
    (all.2 fun x => all.2 fun y => by rw [← U.coe_mul, ← map_mul, hφ, hφ, hφ, hf.2.1])
  simp only [hφ, eq_comm (a := f _), Subtype.ext_iff, funext_iff]
  rfl

omit hι in
theorem exists_actsBy [CharZero k] [CharZero κ] [Algebra k κ] [IsGalois k κ] [IsAlgClosed κ] [T2Space P]
    {U : OpenSubgroup P} (X : Curve p κ U.toSubgroup) {T : Finset X.E}
    (hT : IntermediateField.adjoin κ T = X.F)
    (hk : ∀ σ : Gal(κ/k), σ.toRingEquiv ∈ X.galois ∧ ∀ y ∈ T, X.lift σ.toRingEquiv y = y)
    {N : ℕ} {h : P → Fin N → ℚ_[p]} (hh : IsHomologyBasis U.toSubgroup h) :
    ∃ (C : FieldCurve k) (θ : κ →ₐ[k] C.Ω) (b : Module.Basis (Fin N) ℚ_[p] (AnabelianReciprocityLaw.Reduction.cohomology C p)),
      ∀ (s : Gal(C.Ω/C.F)) (σ : κ ≃+* κ), (∀ y, θ (σ y) = s (θ y)) →
        (∀ c, σ (algebraMap k κ c) = algebraMap k κ c) ∧
          ∀ M, (∀ u, h (X.aut σ u) = M *ᵥ h u) → AnabelianReciprocityLaw.Reduction.ActsBy b s M := by
  have := Descent.Levels.compactSpace_openSubgroup U
  obtain ⟨C, ι, θ, hθ, mem, hι⟩ := exists_model X hT hk
  obtain ⟨r, hc, hs, hr⟩ := exists_restriction _ hι
  obtain ⟨b, hb⟩ := exists_basis hh hc hs (fun V hV x hx => eq_one_of_mem_inertia _ hι hV hx (hr x))
    fun f hf x hx => apply_eq_zero _ hι hf fun y => by rw [← hr, hx, one_smul]
  refine ⟨C, θ, b, fun s σ hσ => ?_⟩
  have linear (c) : σ (algebraMap k κ c) = algebraMap k κ c := θ.injective <| (hσ _).trans <|
    (((s.toAlgHom.restrictScalars k).comp θ).commutes c).trans (θ.commutes c).symm
  refine ⟨linear, fun M hM x y hy => ?_⟩
  obtain ⟨galois, fixes⟩ := hk (.ofRingEquiv linear)
  obtain ⟨γ, conj⟩ := exists_conj X hT (σ := σ) galois fixes ι (s : C.Ω →+* C.Ω)
    (fun c => by rw [← hθ, ← hθ]; exact hσ c) (fun z hz => s.commutes ⟨_, mem z hz⟩) (hr x) (hr y)
    (AlgEquiv.congr_fun (eq_mul_inv_iff_mul_eq.1 hy))
  have add (u v : U.toSubgroup) : h (u * v).1 = h u + h v := hh.map_mul u u.2 v v.2
  have := add (r y) γ
  rw [conj, add, add_comm, add_left_inj, hM] at this
  simpa only [hb] using this.symm

end LevelCurve

theorem levelsAreCurves (p : ℕ) [Fact p.Prime] : LevelsAreCurves p := by
  rintro N τ ⟨-, P, _, _, _, _, _, _, Y, U, h, -, hh, hτ⟩
  obtain ⟨X, hX⟩ : ∃ X : Curve p (PadicAlgCl p) U.toSubgroup,
      ∀ σ ∈ X.galois, ∀ γ, (X.aut σ γ : P) = Y.aut σ γ := ⟨_, fun _ => Y.coe_restrict_aut⟩
  obtain ⟨T, hT⟩ := X.fg_level_top
  have germ : Tendsto AlgEquiv.toRingEquiv (𝓝 (1 : LocalGroup p)) (globalGalois _) := tendsto_iInf.2
    fun c => tendsto_principal.2 ((stabilizer_isOpen_of_isIntegral (K := ℚ_[p]) c).mem_nhds rfl)
  obtain ⟨k, _, hk⟩ := (krullTopology_mem_nhds_one_iff _ _ _).1 <| hτ.and <| germ.eventually <|
    X.eventually_mem_galois.and (T.eventually_all.2 fun y _ => X.eventually_lift_eq y)
  obtain ⟨C, θ, b, hb⟩ := LevelCurve.exists_actsBy (k := k) X hT
    (fun σ => (@hk (σ.restrictScalars ℚ_[p]) σ.commutes).2) hh
  refine ⟨k, C, θ, b, ‹_›, fun s σ hσ => ?_⟩
  obtain ⟨linear, actsBy⟩ := hb s σ.toRingEquiv hσ
  obtain ⟨acts, galois, -⟩ := @hk σ linear
  exact actsBy _ fun u => by rw [hX _ galois, acts u u.2]

end MainClauses.AnabelianReciprocity.ProP.Motives
