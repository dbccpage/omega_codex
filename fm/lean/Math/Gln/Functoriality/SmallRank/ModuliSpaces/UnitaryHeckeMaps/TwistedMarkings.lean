import Gln.Functoriality.SmallRank.ModuliSpaces.ComplexUniformisation.ComponentGroupsLattices
import Gln.Functoriality.SmallRank.Adeles.UnitaryU22.CongruenceSubgroup
import Gln.Functoriality.SmallRank.AutomorphicForms.HermitianDomainU22.BorelElements
import Gln.Functoriality.SmallRank.ModuliSpaces.UnitaryUniformisation.CoframeAction
import Gln.Functoriality.SmallRank.ModuliSpaces.PELModuli.HodgeBundle
import Gln.Functoriality.SmallRank.ModuliSpaces.UnitaryUniformisation.ComponentAction
section
open NumberField Matrix CategoryTheory AlgebraicGeometry
open EtaleCohomologyTheory (Sp specMapOfRingHom₂)
set_option linter.unusedSectionVars false
noncomputable section
namespace MiddleDegreeVanishing
namespace MarkingTwist
section tw
variable {k : Type} [Field k] [NumberField k] {D : MiddleDegreeVanishing.SG.Dat k} {Ω : Type} [Field Ω] {s : 𝓞 k →+* Ω}
def twist (p : MiddleDegreeVanishing.SG.InfiniteLevelPoint₃ D s) (κ : D.G) (h1 : ∀ y, κ • y ∈ D.Λ ↔ y ∈ D.Λ)
    (h2 : ∀ y y', D.ψ (κ • y) (κ • y') = D.ψ y y') : MiddleDegreeVanishing.SG.InfiniteLevelPoint₃ D s :=
  { p with
    μ :=
      { η := p.μ.η.comp (DistribSMul.toAddMonoidHom D.V κ)
        lin := fun b y => by
          show p.μ.η (κ • b • y) = _
          rw [D.G_lin]; exact p.μ.lin b _
        ker := fun y => by
          show p.μ.η (κ • y) = 0 ↔ _
          rw [p.μ.ker, h1]
        surj := fun x n hn hx => by
          obtain ⟨y, hy⟩ := p.μ.surj x n hn hx
          exact ⟨κ⁻¹ • y, by show p.μ.η (κ • κ⁻¹ • y) = x; rw [smul_inv_smul, hy]⟩
        weil := by
          obtain ⟨ζ, hζ, h⟩ := p.μ.weil
          have hm : ∀ (n : ℕ) y, n • κ • y = κ • n • y := fun n y =>
            (map_nsmul (DistribSMul.toAddMonoidHom D.V κ) n y).symm
          refine ⟨ζ, hζ, fun m y y' h0 hy hy' => ?_⟩
          have := h m (κ • y) (κ • y') h0 (by rw [hm, h1]; exact hy) (by rw [hm, h1]; exact hy')
          rwa [hm, h2] at this } }
theorem isLevelImageBy_twist₂ {p : MiddleDegreeVanishing.SG.InfiniteLevelPoint₃ D s} {κ : D.G} (h1 : ∀ y, κ • y ∈ D.Λ ↔ y ∈ D.Λ)
    (h2 : ∀ y y', D.ψ (κ • y) (κ • y') = D.ψ y y') {i : MiddleDegreeVanishing.SG.Lev D} (hK : κ ∈ i.K) {v : MiddleDegreeVanishing.SG.NaiveModuliObject₃ i Ω}
    {t : _root_.UnitaryShimuraModels.AbS.Hom p.X v.X} (h : MiddleDegreeVanishing.SG.IsLevelImageBy i p v t) : MiddleDegreeVanishing.SG.IsLevelImageBy i (twist p κ h1 h2) v t := by
  have e : ∀ y, κ • y - y ∈ D.Λ → p.μ.η (κ • y) = p.μ.η y := fun y hy => by
    have := (p.μ.ker _).2 hy
    rwa [map_sub, sub_eq_zero] at this
  refine ⟨h.1, h.2.1, h.2.2.1, fun j => ?_, fun r => ?_⟩
  · show (p.μ.η (κ • _)).1 ≫ _ = _
    rw [e _ (hK.2.1 j)]; exact h.2.2.2.1 j
  · show (p.μ.η (κ • _)).1 ≫ _ = _
    rw [e _ (hK.2.2 r)]; exact h.2.2.2.2 r
end tw
variable {F : Type} [Field F] [NumberField F] [IsCMField F] {c : UnitarySimilitudeSetting F}
open AdelicSimilitudeCharacter in
theorem psi_of_adelicSimilitude {κ : c.D.G} (hs : adelicSimilitude (c.eG κ) = 1) (y y' : c.D.V) :
    c.D.ψ (κ • y) (κ • y') = c.D.ψ y y' := by
  have hg : (c.eG κ).1.valᴴ * UnitaryLift.EvenFormMatrix 2 (AutomorphicRepresentationsGL.FiniteAdeles₄ F) * (c.eG κ).1.val = UnitaryLift.EvenFormMatrix 2 (AutomorphicRepresentationsGL.FiniteAdeles₄ F) := by
    rw [adelicSimilitude_spec, hs]; simp
  rw [c.ψ_eq, c.ψ_eq, c.groupEquiv_smul, c.groupEquiv_smul]
  congr 2
  rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec, hg]
theorem componentGroup_unitary_det_eq_one {i : MiddleDegreeVanishing.SG.Lev c.D} {x : GUa F} (hU : UnitaryLift.Unr F) (hn : 10 ≤ i.n) (hr : i.r = 0)
    {γ : GL (UnitaryLift.EvenUnitaryIndex 2) F} (hγ : γ ∈ arithmeticComponentGroup c i x) :
    UniformisedCompactification.IsUni γ ∧ ∏ w : InfinitePlace F, (γ.val.map w.embedding).det = 1 := by
  have A := componentGroupArithmetic_holds F c i x hU hn hr
  have hd : γ.val.det = 1 := UniformisedCompactification.EisensteinHermitianForm.det_one_of A (UniformisedCompactification.eisensteinHermitianForm_pInt_holds _ _ _ A).1 γ hγ
  refine ⟨A.uni γ hγ, Finset.prod_eq_one fun w _ => ?_⟩
  rw [← RingHom.mapMatrix_apply, ← RingHom.map_det, hd, map_one]
open AdelicSimilitudeCharacter in
theorem adelicSimilitude_of_gam {x : GUa F} {γ : GL (UnitaryLift.EvenUnitaryIndex 2) F} (hq : γ ∈ GUq F) (hu : UniformisedCompactification.IsUni γ)
    {k : GUa F} (e : rationalToAdelicGL₆ γ * x.1 = x.1 * k.1) : adelicSimilitude k = 1 := by
  have e1 : adelicSimilitude (iotaMap ⟨γ, hq⟩) = 1 := adelicSimilitude_eq _ _ (by
    have := rat_sim γ 1 (by simpa using (AdelicLatticeRationalPoints.uni_iff γ).1 hu)
    show (rationalToAdelicGL₆ γ).valᴴ * UnitaryLift.EvenFormMatrix 2 (AutomorphicRepresentationsGL.FiniteAdeles₄ F) * (rationalToAdelicGL₆ γ).val = _
    simpa using this)
  have e2 : iotaMap ⟨γ, hq⟩ * x = x * k := Subtype.ext e
  have e3 := congrArg adelicSimilitude e2
  rw [map_mul, map_mul, mul_comm, e1, mul_one] at e3
  exact mul_left_cancel (a := adelicSimilitude x) (by rw [mul_one]; exact e3.symm)
theorem map_inv_mul (A : GL (UnitaryLift.EvenUnitaryIndex 2) F) (w : InfinitePlace F) :
    (A⁻¹).val.map w.embedding * A.val.map w.embedding = 1 := by
  rw [← Matrix.map_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.map_one _ (map_zero _) (map_one _)]
theorem map_mul_inv (A : GL (UnitaryLift.EvenUnitaryIndex 2) F) (w : InfinitePlace F) :
    A.val.map w.embedding * (A⁻¹).val.map w.embedding = 1 := by
  rw [← Matrix.map_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.map_one _ (map_zero _) (map_one _)]
def archimedeanActionEquiv₂ (A : GL (UnitaryLift.EvenUnitaryIndex 2) F) : (InfinitePlace F → UnitaryLift.EvenUnitaryIndex 2 → ℂ) ≃ₗ[ℝ] (InfinitePlace F → UnitaryLift.EvenUnitaryIndex 2 → ℂ) where
  toFun v := fun w => A.val.map w.embedding *ᵥ v w
  invFun v := fun w => (A⁻¹).val.map w.embedding *ᵥ v w
  map_add' u v := by funext w; simp [mulVec_add]
  map_smul' r v := by funext w; simp [mulVec_smul]
  left_inv v := by
    funext w
    show (A⁻¹).val.map w.embedding *ᵥ (A.val.map w.embedding *ᵥ v w) = v w
    rw [mulVec_mulVec, map_inv_mul, one_mulVec]
  right_inv v := by
    funext w
    show A.val.map w.embedding *ᵥ ((A⁻¹).val.map w.embedding *ᵥ v w) = v w
    rw [mulVec_mulVec, map_mul_inv, one_mulVec]
theorem archimedeanActionEquiv_embedding₂ (A : GL (UnitaryLift.EvenUnitaryIndex 2) F) (z : UnitaryLift.EvenUnitaryIndex 2 → F) : archimedeanActionEquiv₂ A (archimedeanEmbeddingVector₂ z) = archimedeanEmbeddingVector₂ (A.val *ᵥ z) := by
  funext w b
  exact (RingHom.map_mulVec w.embedding A.val z b).symm
theorem act_one_archimedeanActionEquiv_symm (A : GL (UnitaryLift.EvenUnitaryIndex 2) F) (z : InfinitePlace F → UnitaryLift.EvenUnitaryIndex 2 → ℂ) :
    UniformisedCompactification.actV A ((1 : ℝ) : ℂ) ((archimedeanActionEquiv₂ A).symm z) = z := by
  have : ∀ u, UniformisedCompactification.actV A ((1 : ℝ) : ℂ) u = archimedeanActionEquiv₂ A u := fun u => by
    funext w; simp [UniformisedCompactification.actV]; rfl
  rw [this, LinearEquiv.apply_symm_apply]
open scoped ComplexOrder in
theorem unit_M {Z : UniformisedCompactification.Frame₃ F} (hZ : UniformisedCompactification.IsNeg Z) (w : InfinitePlace F) :
    IsUnit ((Z w)ᴴ * UniformisedCompactification.Sfm ℂ * Z w).det := by
  have h2 : IsUnit ((Z w)ᴴ * UniformisedCompactification.Sfm ℂ * Z w) := by simpa using (hZ w).isUnit.neg
  exact (Matrix.isUnit_iff_isUnit_det _).1 h2
theorem frameComplexStructure_equivariant₂ {Z : UniformisedCompactification.Frame₃ F} (hZ : UniformisedCompactification.IsNeg Z) {A : GL (UnitaryLift.EvenUnitaryIndex 2) F} (hu : UniformisedCompactification.IsUni A) (w : InfinitePlace F)
    (v : UnitaryLift.EvenUnitaryIndex 2 → ℂ) : A.val.map w.embedding *ᵥ (FrameComplexStructure₄ Z w *ᵥ v) =
      FrameComplexStructure₄ (UniformisedCompactification.actF A.val Z) w *ᵥ (A.val.map w.embedding *ᵥ v) := by
  have hg : IsUnit (A.val.map w.embedding).det := by
    refine isUnit_iff_ne_zero.2 fun e => ?_
    have := congrArg Matrix.det (map_mul_inv A w)
    rw [det_mul, e, zero_mul, det_one] at this
    exact zero_ne_one this
  rw [«un-hol».complexStructure_smul_eq_conj Z w (c := 1) one_ne_zero (by simpa using (AdelicLatticeRationalPoints.uni_iff A).1 hu) hg (unit_M hZ w),
    mulVec_mulVec, mulVec_mulVec, Matrix.mul_assoc, Matrix.mul_assoc, nonsing_inv_mul _ hg, Matrix.mul_one]
variable {ε : Fin c.D.g ≃ InfinitePlace F × UnitaryLift.EvenUnitaryIndex 2} {i : MiddleDegreeVanishing.SG.Lev c.D} {R : Type} [CommRing R]
  {s₀ : 𝓞 c.k →+* R} {S : MiddleDegreeVanishing.SG.Sh i s₀} {ω : UnitaryShimuraModels.Coc S.X} {o : MiddleDegreeVanishing.SG.HodgeBundleLieFrames₂ S ω} {a : ω.I} {y : Sp ℂ ⟶ S.X}
  {Z : UniformisedCompactification.Frame₃ F} {x : GUa F}
theorem phiAt_act {γ : GL (UnitaryLift.EvenUnitaryIndex 2) F} (hγ : γ ∈ arithmeticComponentGroup c i x) (hu : UniformisedCompactification.IsUni γ)
    (hd : ∏ w : InfinitePlace F, (γ.val.map w.embedding).det = 1) (hZ : UniformisedCompactification.IsNeg Z) {φ : ℂ}
    (h : PhiAt c ε o a y Z x φ) : PhiAt c ε o a y (UniformisedCompactification.actF γ.val Z) x φ := by
  obtain ⟨hq, k, hk, e⟩ := hγ
  have hs := adelicSimilitude_of_gam hq hu e
  obtain ⟨κ, hκ, rfl⟩ := Subgroup.mem_map.1 hk
  have hs' : AdelicSimilitudeCharacter.adelicSimilitude (c.eG κ) = 1 := hs
  have m : (x⁻¹ : GUa F).1 * rationalToAdelicGL₆ γ = (c.eG κ).1 * (x⁻¹ : GUa F).1 := by
    rw [Subgroup.coe_inv, eq_mul_inv_iff_mul_eq, mul_assoc, e, inv_mul_cancel_left]; rfl
  have hv : ∀ z, κ • c.eV.symm ((x⁻¹ : GUa F).1.val *ᵥ rationalToAdelicVector₂ z) =
      c.eV.symm ((x⁻¹ : GUa F).1.val *ᵥ rationalToAdelicVector₂ (γ.val *ᵥ z)) := fun z => by
    apply c.eV.injective
    rw [c.groupEquiv_smul, AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply, AdelicLatticeRationalPoints.rationalVector_mulVec₃, mulVec_mulVec, mulVec_mulVec]
    exact congrArg (· *ᵥ rationalToAdelicVector₂ z) (congrArg Units.val m).symm
  intro χ v e₁ g bs p t Γ e₂ jR d ℓ Dt bs' h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
  have j6 : ∀ z, ((archimedeanActionEquiv₂ γ).trans jR) (fun w => FrameComplexStructure₄ Z w *ᵥ z w) = -(Complex.I • ((archimedeanActionEquiv₂ γ).trans jR) z) := fun z => by
    have := h6 (archimedeanActionEquiv₂ γ z)
    show jR (archimedeanActionEquiv₂ γ _) = -(Complex.I • jR (archimedeanActionEquiv₂ γ z))
    rw [← this]; congr 1; funext w; exact frameComplexStructure_equivariant₂ hZ hu w (z w)
  have j7 : ∀ z, ((twist p κ hκ.1 (psi_of_adelicSimilitude hs')).μ.η (c.eV.symm ((x⁻¹ : GUa F).1.val *ᵥ rationalToAdelicVector₂ z))).1 =
      (e₂.symm (((archimedeanActionEquiv₂ γ).trans jR (archimedeanEmbeddingVector₂ z)) : (Fin c.D.g → ℂ) ⧸ Γ.toAddSubgroup)).1 := fun z => by
    show (p.μ.η (κ • _)).1 = _
    have e3 : ((archimedeanActionEquiv₂ γ).trans jR) (archimedeanEmbeddingVector₂ z) = jR (archimedeanEmbeddingVector₂ (γ.val *ᵥ z)) := congrArg jR (archimedeanActionEquiv_embedding₂ γ z)
    rw [e3, ← h7, hv z]
  have E := h χ v e₁ g bs (twist p κ hκ.1 (psi_of_adelicSimilitude hs')) t Γ e₂ ((archimedeanActionEquiv₂ γ).trans jR) d ℓ Dt bs' h1 h2 h3
    (isLevelImageBy_twist₂ hκ.1 (psi_of_adelicSimilitude hs') hκ h4) h5 j6 j7 h8 h9 h10
  have C := UniformisedCompactification.UniformizationStabilizerGroups.coFrAct F c.D.g ε Z γ 1 (fun r => (archimedeanActionEquiv₂ γ).symm (jR.symm (ℓ (bs' r)))) hZ hu
  simp only [act_one_archimedeanActionEquiv_symm, hd] at C
  have C' : UniformisedCompactification.periodDeterminantProduct ε (UniformisedCompactification.actF γ.val Z) (fun r => jR.symm (ℓ (bs' r))) =
      UniformisedCompactification.periodDeterminantProduct ε Z (fun r => (archimedeanActionEquiv₂ γ).symm (jR.symm (ℓ (bs' r)))) := by simpa using C
  exact E.trans C'.symm
theorem frameAction_inv_cancel (γ : GL (UnitaryLift.EvenUnitaryIndex 2) F) (Z : UniformisedCompactification.Frame₃ F) : UniformisedCompactification.actF (γ⁻¹).val (UniformisedCompactification.actF γ.val Z) = Z := by
  funext w
  show (γ⁻¹).val.map w.embedding * (γ.val.map w.embedding * Z w) = Z w
  rw [← Matrix.mul_assoc, map_inv_mul, Matrix.one_mul]
theorem phiAt_eq (hok : ∀ γ ∈ arithmeticComponentGroup c i x, UniformisedCompactification.IsUni γ ∧ ∏ w : InfinitePlace F, (γ.val.map w.embedding).det = 1)
    {γ : GL (UnitaryLift.EvenUnitaryIndex 2) F} (hγ : γ ∈ arithmeticComponentGroup c i x) (hZ : UniformisedCompactification.IsNeg Z) :
    PhiAt c ε o a y (UniformisedCompactification.actF γ.val Z) x = PhiAt c ε o a y Z x := by
  funext φ
  have hi := (arithmeticComponentGroup c i x).inv_mem hγ
  refine propext ⟨fun h => ?_, phiAt_act hγ (hok γ hγ).1 (hok γ hγ).2 hZ⟩
  have := phiAt_act hi (hok _ hi).1 (hok _ hi).2 (UniformisedCompactification.HolomorphicFrames.neg_act (hok γ hγ).1 hZ) h
  rwa [frameAction_inv_cancel] at this
end MarkingTwist
end MiddleDegreeVanishing
end
end
section
open NumberField Matrix CategoryTheory AlgebraicGeometry
open EtaleCohomologyTheory (Sp specMapOfRingHom₂)
open UnitaryShimuraModels (evalAt)
set_option linter.unusedSectionVars false
noncomputable section
namespace MiddleDegreeVanishing
namespace MarkingTwist
theorem nonempty_iso_of_pullback_iso₂ {A B : EtaleCohomologyTheory.SmallScheme₂} (ι : B ⟶ A) [IsIso ι] {M N : A.Modules}
    (e : (Scheme.Modules.pullback ι).obj M ≅ (Scheme.Modules.pullback ι).obj N) : Nonempty (M ≅ N) := by
  have c : ∀ K : A.Modules, Nonempty ((Scheme.Modules.pullback (inv ι)).obj ((Scheme.Modules.pullback ι).obj K) ≅ K) :=
    fun K => ⟨(Scheme.Modules.pullbackComp (inv ι) ι).app K ≪≫
      eqToIso (by rw [IsIso.inv_hom_id]) ≪≫ (Scheme.Modules.pullbackId A).app K⟩
  obtain ⟨c1⟩ := c M
  obtain ⟨c2⟩ := c N
  exact ⟨c1.symm ≪≫ (Scheme.Modules.pullback (inv ι)).mapIso e ≪≫ c2⟩
theorem nonempty_iso_of_locIsoOnBase₄ {A : EtaleCohomologyTheory.SmallScheme₂} (f : A ⟶ Sp ℂ) {M N : A.Modules} (h : Polarisation.LocIsoOnBase f M N) :
    Nonempty (M ≅ N) := by
  obtain ⟨U, hs, ⟨e⟩⟩ := h (IsLocalRing.closedPoint ℂ)
  have hU : U = ⊤ := top_unique fun x _ => by
    have : x = IsLocalRing.closedPoint ℂ := Subsingleton.elim (α := PrimeSpectrum ℂ) _ _
    rw [this]; exact hs
  subst hU
  have : IsIso (f ⁻¹ᵁ ⊤).ι := isIso_of_isOpenImmersion_of_opensRange_eq_top _ (by simp)
  exact nonempty_iso_of_pullback_iso₂ _ e
variable {k : Type} [Field k] [NumberField k] {D : MiddleDegreeVanishing.SG.Dat k} {i : MiddleDegreeVanishing.SG.Lev D} {T : Type} [CommRing T]
theorem baseChange_of_baseChange_upToIso {φ : T →+* ℂ} {u : MiddleDegreeVanishing.SG.NaiveModuliObject₃ i T} {v : MiddleDegreeVanishing.SG.NaiveModuliObject₃ i ℂ} {g : v.X.A ⟶ u.X.A}
    (h : MiddleDegreeVanishing.SG.Md.IsNaiveBaseChangeMorphism φ u v g) : u.IsNaiveObjectBaseChange₃ φ v g :=
  ⟨h.b.bc, h.ι, nonempty_iso_of_locIsoOnBase₄ _ ((_root_.UnitaryShimuraModels.Cl.locIso_iff _ (_root_.UnitaryShimuraModels.Cl.invertible_pullback _ u.u.pol_isInvertible)
    v.u.pol_isInvertible).2 h.b.li), h.b.P, h.Q⟩
theorem comb {V : Type} [AddCommGroup V] [Module ℂ V] {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℂ) (h : A * B = 1)
    (f : Fin n → V) (r : Fin n) : ∑ l, A r l • ∑ q, B l q • f q = f r := by
  simp_rw [Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_smul, ← Matrix.mul_apply, h, Matrix.one_apply]
  simp
theorem eval_ne {X : EtaleCohomologyTheory.SmallScheme₂} (x : Sp ℂ ⟶ X) (U : X.Opens) (h : ⊤ ≤ x ⁻¹ᵁ U) (u : Γ(X, U)ˣ) :
    evalAt x U h (u : Γ(X, U)) ≠ 0 :=
  (((u.isUnit.map (x.appLE U ⊤ h).hom).map (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom.hom)).ne_zero
variable {F : Type} [Field F] [NumberField F] [IsCMField F] {c : UnitarySimilitudeSetting F}
  {ε : Fin c.D.g ≃ InfinitePlace F × UnitaryLift.EvenUnitaryIndex 2} {i : MiddleDegreeVanishing.SG.Lev c.D} {R : Type} [CommRing R]
  {s₀ : 𝓞 c.k →+* R} {S : MiddleDegreeVanishing.SG.Sh i s₀} {ω : UnitaryShimuraModels.Coc S.X} {o : MiddleDegreeVanishing.SG.HodgeBundleLieFrames₂ S ω} {a a' : ω.I} {y : Sp ℂ ⟶ S.X}
  {Z : UniformisedCompactification.Frame₃ F} {x : GUa F}
theorem exists_baseChange_at_complexPoint (h : ¬ (PhiAt c ε o a y Z x 0 ∧ PhiAt c ε o a y Z x 1)) :
    ∃ (χ : Γ(S.X, ω.U a) →+* ℂ) (v : MiddleDegreeVanishing.SG.NaiveModuliObject₃ i ℂ) (g : v.X.A ⟶ (o.u a).X.A),
      y = specMapOfRingHom₂ χ ≫ (ω.aff a).fromSpec ∧ (o.u a).IsNaiveObjectBaseChange₃ χ v g := by
  by_contra hn
  refine h ⟨?_, ?_⟩ <;>
    exact fun χ v _ g _ _ _ _ _ _ _ _ _ _ h1 h2 => (hn ⟨χ, v, g, h1, h2⟩).elim
theorem pt_iso {χ : Γ(S.X, ω.U a) →+* ℂ} {χ' : Γ(S.X, ω.U a') →+* ℂ} {v v' : MiddleDegreeVanishing.SG.NaiveModuliObject₃ i ℂ}
    {g : v.X.A ⟶ (o.u a).X.A} {g' : v'.X.A ⟶ (o.u a').X.A}
    (e : specMapOfRingHom₂ χ ≫ (ω.aff a).fromSpec = specMapOfRingHom₂ χ' ≫ (ω.aff a').fromSpec) (h : (o.u a).IsNaiveObjectBaseChange₃ χ v g)
    (h' : (o.u a').IsNaiveObjectBaseChange₃ χ' v' g') : v.Iso v' := by
  have e1 : specMapOfRingHom₂ χ ≫ (ω.aff a).fromSpec ≫ S.c = S.pt (χ.comp (o.str a)) v := by
    rw [o.hu a, S.pt_bc (o.str a) χ (o.u a) v g h]
  have e2 : specMapOfRingHom₂ χ' ≫ (ω.aff a').fromSpec ≫ S.c = S.pt (χ'.comp (o.str a')) v' := by
    rw [o.hu a', S.pt_bc (o.str a') χ' (o.u a') v' g' h']
  have e3 : S.pt (χ.comp (o.str a)) v = S.pt (χ'.comp (o.str a')) v' := by
    rw [← e1, ← e2, ← Category.assoc, e, Category.assoc]
  have e4 : χ.comp (o.str a) = χ'.comp (o.str a') :=
    _root_.UnitaryShimuraModels.Md.eq_of_specMap_eq₄ (by rw [← S.pt_over _ v, ← S.pt_over _ v', e3])
  rw [e4] at e3
  exact (S.pt_iff _ v v').1 e3
theorem chg_core (hZ : UniformisedCompactification.IsNeg Z) (h : ⊤ ≤ y ⁻¹ᵁ (ω.U a ⊓ ω.U a'))
    (hv : ¬ (PhiAt c ε o a' y Z x 0 ∧ PhiAt c ε o a' y Z x 1)) {φ' : ℂ} (P' : PhiAt c ε o a' y Z x φ') :
    PhiAt c ε o a y Z x (evalAt _ _ h (ω.c a a' : Γ(S.X, ω.U a ⊓ ω.U a')) * φ') := by
  obtain ⟨χ', v', g', hy', hb'⟩ := exists_baseChange_at_complexPoint hv
  intro χ v e₁ g bs p t Γ e jR d ℓ Dt bs' h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
  subst h1
  obtain ⟨θ, hθ⟩ := MiddleDegreeVanishing.SG.Md.IsNaiveBaseChangeMorphism.iso_iff.1 (pt_iso hy' h2 hb')
  have hB := baseChange_of_baseChange_upToIso ((MiddleDegreeVanishing.SG.Om.nb_of_baseChange₃ hb').comp hθ (RingHom.id_comp _))
  obtain ⟨b₂, hT⟩ := MiddleDegreeVanishing.SG.Om.tan_ex hB.1 (o.d a') e₁ (o.f a')
  obtain ⟨m, hm, hdet⟩ := o.chg a a' ℂ χ χ' v e₁ g (θ ≫ g') bs b₂ h h2 hB hy' h3 hT
  have hd0 : IsUnit m.det := isUnit_iff_ne_zero.2 (hdet ▸ eval_ne _ _ h _)
  have d3 : ∀ r, Dt (∑ l, m⁻¹ r l • bs' l) = b₂ r := fun r => by
    simp only [map_sum, map_smul, h10, hm]
    exact comb m⁻¹ m (Matrix.nonsing_inv_mul _ hd0) b₂ r
  have E' := P' χ' v e₁ (θ ≫ g') b₂ p t Γ e jR d ℓ Dt _ hy' hB hT h4 h5 h6 h7 h8 h9 d3
  have L := UniformisedCompactification.UniformizationStabilizerGroups.coFrLin F c.D.g ε Z jR (fun l => ℓ (∑ q, m⁻¹ l q • bs' q)) mᵀ hZ h6
  have e5 : ∀ r, ∑ l, mᵀ l r • ℓ (∑ q, m⁻¹ l q • bs' q) = ℓ (bs' r) := fun r => by
    simp only [transpose_apply, ← map_smul, ← map_sum]
    exact congrArg ℓ (comb m m⁻¹ (Matrix.mul_nonsing_inv _ hd0) bs' r)
  simp only [e5] at L
  rw [L, det_transpose, ← hdet, E']
  ring
theorem phiV_zero (h : PhiAt c ε o a y Z x 0 ∧ PhiAt c ε o a y Z x 1) : phiAtValue c ε o a y Z x = 0 := by
  unfold phiAtValue
  rw [if_pos h]
end MarkingTwist
end MiddleDegreeVanishing
end
end
section
open NumberField Matrix CategoryTheory AlgebraicGeometry
open EtaleCohomologyTheory (Sp specMapOfRingHom₂)
open UnitaryShimuraModels (evalAt)
set_option linter.unusedSectionVars false
noncomputable section
namespace MiddleDegreeVanishing
open MarkingTwist in
theorem phiInvM : PhiInv := by
  intro F _ _ _ u a j Z hZ γ hγ
  have hle : arithmeticComponentGroup u.c u.i' (u.x j) ≤ arithmeticComponentGroup u.c u.i (u.x j) := by
    rintro γ ⟨hq, k, hk, e⟩
    exact ⟨hq, k, Subgroup.map_mono u.le hk, e⟩
  have hok := fun γ (h : γ ∈ arithmeticComponentGroup u.c u.i (u.x j)) => componentGroup_unitary_det_eq_one u.unr u.ten u.r0 h
  have hg := hle hγ
  have hZ' := UniformisedCompactification.HolomorphicFrames.neg_act (hok γ hg).1 hZ
  have e2 : u.π j Z = u.π j (UniformisedCompactification.actF γ.val Z) :=
    (u.eqi j j Z _ hZ hZ').2 ⟨rfl, γ, hγ, fun _ => 1, by simp [UniformisedCompactification.detProd], by funext w; simp [UniformisedCompactification.changeFrame₃]⟩
  show phiAtValue u.c u.ε u.o a (u.π j (UniformisedCompactification.actF γ.val Z) ≫ u.b' ≫ u.p) (UniformisedCompactification.actF γ.val Z) (u.x j) =
    phiAtValue u.c u.ε u.o a (u.π j Z ≫ u.b' ≫ u.p) Z (u.x j)
  rw [← e2]
  unfold phiAtValue
  rw [phiAt_eq hok hg hZ]
open MarkingTwist in
theorem phiChgM (wd : PullbackValueWellDefined) (ne : PhiNe) : PhiChg := by
  intro F _ _ _ u a a' j Z h hZ
  have nz : ∀ b, ⊤ ≤ (u.pt j Z) ⁻¹ᵁ u.ω.U b → ¬ (PhiAt u.c u.ε u.o b (u.pt j Z) Z (u.x j) 0 ∧
      PhiAt u.c u.ε u.o b (u.pt j Z) Z (u.x j) 1) :=
    fun b hb hv => ne F u b j Z hZ hb (phiV_zero hv)
  have ha : ⊤ ≤ (u.pt j Z) ⁻¹ᵁ u.ω.U a := h.trans fun _ hx => hx.1
  have ha' : ⊤ ≤ (u.pt j Z) ⁻¹ᵁ u.ω.U a' := h.trans fun _ hx => hx.2
  exact PhiValueChangeOfFrame.phi_uniq (nz a ha) (PhiValueChangeOfFrame.phiAtValue_spec (wd F u a j Z hZ))
    (chg_core hZ h (nz a' ha') (PhiValueChangeOfFrame.phiAtValue_spec (wd F u a' j Z hZ)))
end MiddleDegreeVanishing
end
end
