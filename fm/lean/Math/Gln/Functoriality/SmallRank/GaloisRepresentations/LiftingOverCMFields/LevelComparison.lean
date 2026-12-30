import Gln.Functoriality.SmallRank.GaloisRepresentations.LiftingOverCMFields.BaseLevel
import Gln.Functoriality.SmallRank.NumberFields.Towers.CMFields
import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitaryGroups.SmallIwahoriLevels
import Gln.Functoriality.SmallRank.GaloisRepresentations.HarrisTrick.WildCharacters
import Gln.Functoriality.SmallRank.EllipticCurves.GaloisImage.TeichmullerSection
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField MvPolynomial PolarisedDeformation PolarisedDeformation.th1

noncomputable section
namespace DerivedPatching.TaylorWilesLevel
variable {l : ℕ} [Fact l.Prime] {E : Cf l} {q N : ℕ} {F : Fld} [NumberField F]

theorem one_sub_lam {u : OE E} (h : u ^ l = 1) : ‖((1 - u : OE E) : Ql l)‖ < 1 := by
  have : CharP (kl l) l := AutomorphicRepresentationsGL.LB.char_kl
  have h1 : (1 - rs E u) ^ l = 0 := by
    rw [sub_pow_char, one_pow, ← map_pow, h, map_one, sub_self]
  exact residue_eq_zero_iff_norm_lt_one₃.1 (by rw [map_sub, map_one]; exact pow_eq_zero_iff (Fact.out : l.Prime).ne_zero |>.1 h1)

theorem cc_diff {D : Finset (TameTaylorWilesSystems.Pl F)} {cU} {Q : TaylorWilesData F E q} {lg : ∀ i, TameTaylorWilesSystems.Fv (Q.w i) → ZMod (l ^ N)}
    (ord : ∀ w ∈ D, ∀ y, Valued.v y = 1 → cU w y ^ l = 1) (w : TameTaylorWilesSystems.Pl F) (y : TameTaylorWilesSystems.Fv w) (hy : Valued.v y = 1) :
    cc D 1 Q lg w y - cc D cU Q lg w y ∈ maximalIdealExtension₂ E (DiamondGroupRing E q N) := by
  by_cases hw : w ∈ D
  · rw [cc, cc, if_pos hw, if_pos hw, ← map_sub]
    exact Ideal.subset_span ⟨_, one_sub_lam (ord w hw y hy), rfl⟩
  · rw [cc, cc, if_neg hw, if_neg hw, sub_self]
    exact zero_mem _

theorem gal_sub {n : ℕ} : Gal (cyc (l ^ (n + 2))) ≤ Gal (cyc (l ^ n)) := fun g hg =>
  mem_Gal_cyc.2 fun z hz => mem_Gal_cyc.1 hg z (by rw [pow_add, pow_mul, hz, one_pow])

theorem loc_conj (hcm : CM (kp F) F) {s : G} (hs : ModularityOverCMFields.InducesComplexConjugation F s) {P : Ideal Zb} {n : ℕ}
    (h : loc F P ≤ Gal (cyc n)) : loc F (s • P) ≤ Gal (cyc n) := by
  rintro g ⟨hd, hg⟩
  have hk : Gal F ≤ Gal (kp F) := Gal_anti hcm.le
  have m1 : s⁻¹ * g * s ∈ Gal F := hcm.two _ (mul_mem (inv_mem hs.1) (hk hg)) _ hs.1
    (fun e => hs.2 (by simpa using inv_mem (mul_mem e (inv_mem hg)))) hs.2
  have m2 : s⁻¹ * g * s ∈ Dec P := by
    have h' : g • s • P = s • P := hd
    show (s⁻¹ * g * s) • P = P
    rw [mul_smul, mul_smul, h', inv_smul_smul]
  refine mem_Gal_cyc.2 fun z hz => ?_
  have h3 := mem_Gal_cyc.1 (h ⟨m2, m1⟩) (s⁻¹ z) (by rw [← map_pow, hz, map_one])
  have h4 := congrArg s h3
  simpa [AlgEquiv.mul_apply] using h4

theorem exists_conjugation_of_base_field (hb : ModularityOverCMFields.IsAdmissibleCMField F) : ∃ s, ModularityOverCMFields.InducesComplexConjugation F s := by
  obtain ⟨c, hc⟩ := mh1.exists_conj
  refine ⟨c, mem_Gal.2 fun x hx => ?_, hb.1.1.cx c hc⟩
  exact (IntermediateField.mem_fixedField_iff _ _).1 hx.2 c (Subgroup.subset_closure hc)

theorem far_w (hC : G.DiscreteLogarithmsExist) (hb : ModularityOverCMFields.IsAdmissibleCMField F) {I : Set (TameTaylorWilesSystems.Pl F)} {ρb : Rep 2 (kl l)} {Q : TaylorWilesData F E q}
    (hok : Q.Ok I ρb N) (hl : ∀ i, (l : Zb) ∉ Q.P i) {w : TameTaylorWilesSystems.Pl F} (hw : w ∈ I) (hn : w ∉ Q.off I) :
    Ideal.absNorm w.asIdeal ≡ 1 [MOD l ^ N] := by
  obtain ⟨s, hs⟩ := exists_conjugation_of_base_field hb
  have : ∃ i, w = Q.w i ∨ w = Q.w' i := by
    by_contra h
    simp only [not_exists, not_or] at h
    exact hn ⟨hw, h⟩
  obtain ⟨i, rfl | rfl⟩ := this
  · exact (hC l F _ _ N (hok.ov i) (hl i) ((hok.cyc i).trans gal_sub)).1
  · exact (hC l F _ _ N (hok.ov' i s hs) (fun h => hl i ((nat_smul s _ l).1 (by exact_mod_cast h) |> fun t => by exact_mod_cast t))
      (loc_conj hb.1.1 hs ((hok.cyc i).trans gal_sub))).1

theorem pw {A B : CompleteNoetherianLocalAlgebra E} (f : A.R →ₐ[OE E] B.R) {r : A.R} {n : ℕ} (h : r ∈ maximalIdeal A.R ^ n) :
    f r ∈ maximalIdeal B.R ^ n :=
  Ideal.pow_right_mono (I := (maximalIdeal A.R).map (f : A.R →+* B.R)) (J := maximalIdeal B.R)
    (Ideal.map_le_iff_le_comap.2 fun _ hx => Ideal.mem_comap.2 (LocalLiftingRing.A.map_max f hx)) n
    (Ideal.map_pow (f : A.R →+* B.R) _ n ▸ Ideal.mem_map_of_mem (f : A.R →+* B.R) h)

theorem unr_triv (hF : G.FrmEx) (fF : FiniteDimensional ℚ F) (fE : FiniteDimensional ℚ_[l] E) {P : Ideal Zb}
    (hP : P.IsMaximal) {A B : CompleteNoetherianLocalAlgebra E} (u : A.R →ₐ[OE E] B.R) {χ : G → A.Rˣ} {t : A.R} (h : IsUnramifiedCharacterWithFrobenius F P A χ t)
    (ht : u t = 1) (g : G) (hg : g ∈ loc F P) : u (χ g) = 1 := by
  have h1 : IsUnramifiedCharacterWithFrobenius F P B (fun g => Units.map (u : A.R →+* B.R).toMonoidHom (χ g)) 1 :=
    { hom := fun a ha b hb => by simp [h.hom a ha b hb]
      ine := fun g hg => by simp [h.ine g hg]
      frob := fun φ hφ => by simpa [ht] using congrArg u (h.frob φ hφ)
      cont := fun n => by
        obtain ⟨N, fN, hN⟩ := h.cont n
        refine ⟨N, fN, fun g hg hg' => ?_⟩
        have := pw u (hN g hg hg')
        rwa [map_sub, map_one] at this }
  have h0 : IsUnramifiedCharacterWithFrobenius F P B (fun _ => 1) 1 :=
    { hom := fun _ _ _ _ => by simp
      ine := fun _ _ => rfl
      frob := fun _ _ => rfl
      cont := fun _ => ⟨F, fF, fun _ _ _ => by simp⟩ }
  exact congrArg Units.val (((hF l E F fF fE).1 P B 1 hP (by simp)).2 _ _ h1 h0 g hg)

section
variable {T : Finset (Ideal Zb)} {ρb : Rep 2 (kl l)} {I : Set (TameTaylorWilesSystems.Pl F)} {Q : TaylorWilesData F E q} {c}
  {Rv : T → CompleteNoetherianLocalAlgebra E} {ρv : ∀ P, Rep 2 (Rv P).R} {Ri : CompleteNoetherianLocalAlgebra E} {f : ∀ P, (Rv P).R →ₐ[OE E] Ri.R} {R₀ : CompleteNoetherianLocalAlgebra E}
  {r₀ : Rep 2 R₀.R}

theorem tr_w (L0 : LG F ρb I Q N c ρv Ri f R₀ r₀) (w : Q.off I) {P φ} (o : TameTaylorWilesSystems.Ov w.1 P) (hφ : IsFrob F P φ) :
    L0.a (L0.κ (X w)) = (r₀ φ⁻¹).val.trace := by
  obtain ⟨β, -, hg⟩ := L0.ar
  have h1 := congrArg (fun x : GL (Fin 2) R₀.R => x.val.trace) (hg φ⁻¹ (inv_mem hφ.1))
  have h2 : ((cj β r₀ φ⁻¹).val).trace = (r₀ φ⁻¹).val.trace := Matrix.trace_units_conj β _
  rw [L0.κX w P φ o hφ, ← h2, ← h1]
  simp [Matrix.trace_fin_two, push]

def uu (L0 : LG F ρb I Q N c ρv Ri f R₀ r₀) : (psC L0.RN (4 * T.card)).R →ₐ[OE E] R₀.R :=
  L0.a.comp { (MvPowerSeries.constantCoeff (R := L0.RN.R) : _ →+* L0.RN.R) with
    commutes' := fun o => by
      show MvPowerSeries.constantCoeff (algebraMap (OE E) (MvPowerSeries _ L0.RN.R) o) = _
      rw [MvPowerSeries.algebraMap_apply, MvPowerSeries.constantCoeff_C] }

theorem levelComparisonMap_apply (L0 : LG F ρb I Q N c ρv Ri f R₀ r₀) (x) :
    uu L0 x = L0.a (MvPowerSeries.constantCoeff (R := L0.RN.R) x) := rfl

theorem lc_w (hF : G.FrmEx) (fF : FiniteDimensional ℚ F) (fE : FiniteDimensional ℚ_[l] E) (hT : ∀ P ∈ T, P.IsMaximal)
    (L0 : LG F ρb I Q N c ρv Ri f R₀ r₀) : ∃ β, One R₀ β ∧ ∀ P : T, ∀ g ∈ loc F P.1, ∀ i j,
      L0.a (MvPowerSeries.constantCoeff (R := L0.RN.R) (L0.p (f P ((ρv P g).val i j)))) = (cj β r₀ g).val i j := by
  obtain ⟨β, hβ, hg⟩ := L0.ar
  obtain ⟨ε, hfr⟩ := L0.framed₂
  refine ⟨β, hβ, fun P g hgP i j => ?_⟩
  obtain ⟨γ, hγ, χ, hχ, hcl⟩ := hfr P
  have hX : ∀ i j, uu L0 (γ.val i j) = (1 : Matrix (Fin 2) (Fin 2) R₀.R) i j := fun i j => by
    rw [hγ, Matrix.add_apply, map_add, Matrix.of_apply, levelComparisonMap_apply _ (MvPowerSeries.X _),
      MvPowerSeries.constantCoeff_X, map_zero, add_zero]
    by_cases h : i = j
    · subst h; rw [Matrix.one_apply_eq, Matrix.one_apply_eq, map_one]
    · rw [Matrix.one_apply_ne h, Matrix.one_apply_ne h, map_zero]
  have hΦ : Matrix.GeneralLinearGroup.map (uu L0 : _ →+* R₀.R) γ = 1 := Units.ext (Matrix.ext hX)
  have hdet : uu L0 γ.val.det = 1 := by simp [Matrix.det_fin_two, hX]
  have h1 := unr_triv hF fF fE (hT P.1 P.2) (uu L0) hχ hdet g hgP
  have h3 := congrArg (fun x : GL (Fin 2) _ => uu L0 (x.val i j)) (hcl g hgP)
  have h4 : Matrix.GeneralLinearGroup.map (uu L0 : _ →+* R₀.R) (cj γ (push (constPowerSeriesAlgHom L0.RN (4 * T.card) : _ →+* _) L0.r) g) =
      push (L0.a : L0.RN.R →+* R₀.R) L0.r g := by
    rw [cj, map_mul, map_mul, map_inv, hΦ, one_mul, inv_one, mul_one]
    refine Units.ext (Matrix.ext fun a b => ?_)
    show uu L0 (constPowerSeriesAlgHom L0.RN (4 * T.card) ((L0.r g).val a b)) = L0.a ((L0.r g).val a b)
    rw [levelComparisonMap_apply, constPowerSeriesAlgHom, IsScalarTower.coe_toAlgHom', MvPowerSeries.algebraMap_apply]
    simp
  rw [← hg g hgP.2, ← h4]
  refine Eq.trans ?_ (h3.trans ?_)
  · rfl
  · show uu L0 ((χ g : (psC L0.RN _).R) * _) = _
    rw [map_mul, h1, one_mul]
    rfl
end
end DerivedPatching.TaylorWilesLevel
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField MvPolynomial PolarisedDeformation PolarisedDeformation.th1 Module

noncomputable section
namespace DerivedPatching.TaylorWilesLevel
variable {l : ℕ} [Fact l.Prime] {E : Cf l} {q N : ℕ} {F : Fld} [NumberField F]

theorem dat_ex (hT : G.TaylorWilesDataExist₄) (hA : G.EnA) (hB : G.EnormousImage) (hC : G.DiscreteLogarithmsExist) {B U D T R τ ζ cU ϖ a₀}
    (hsu : LiftingSetup (l := l) (E := E) F B U D T R τ ζ cU ϖ a₀) (Da : AdjointTraceZero₂ E F (red R))
    (hfin : Module.Finite Da.k (Submodule.span Da.k (GreenbergWilesCohomology.DualSelmerCocycles₃ F Da.a' T ∅ fun _ => 0)))
    (hrk : finrank Da.k (Submodule.span Da.k (GreenbergWilesCohomology.DualSelmerCocycles₃ F Da.a' T ∅ fun _ => 0)) ≤ q) :
    ∃ (Q : TaylorWilesData F E q) (e : Ideal Zb → sl2 Da.k) (lg : ∀ i, TameTaylorWilesSystems.Fv (Q.w i) → ZMod (l ^ N)) (B' : Finset ℕ),
      Q.In T (red R) N ∧ (∀ i, ModularityOverCMFields.Cmp l F B U (Q.P i)) ∧ Da.Prj Q.P e ∧
      finrank Da.k (Submodule.span Da.k (GreenbergWilesCohomology.DualSelmerCocycles₃ F Da.a' T (Finset.univ.image Q.P) fun P => Da.B (e P))) ≤ 3 ∧
      (∀ P, Off B' P → Spl F P → ModularityOverCMFields.Cmp l F B U P) ∧
      (∀ i x y, Valued.v x = 1 → Valued.v y = 1 → lg i (x * y) = lg i x + lg i y) ∧
      (∀ i x, Valued.v (x - 1) < 1 → lg i x = 0) ∧
      ∀ i, ∃ τ, TameTaylorWilesSystems.GeneratesProLInertia l F (Q.P i) τ ∧ lg i (TameTaylorWilesSystems.rc (Q.w i) (Q.P i) τ) = 1 := by
  obtain ⟨B₁, hB₁⟩ := hsu.lv.fin
  have hcmp : ∀ P, Off (B ∪ B₁ ∪ {l}) P → Spl F P → ModularityOverCMFields.Cmp l F B U P := fun P h hs =>
    ⟨fun p hp pr => h p (by simp [hp]) pr, fun hu => hB₁ P hu fun p hp pr => h p (by simp [hp]) pr,
      h l (by simp) Fact.out, hs⟩
  have h5 : 5 < l := by have := hsu.lrg.1; omega
  have hen : Da.HasEnormousImage := hsu.tg.img.elim (fun h => hA l E F T _ Da hsu.residualCondition hsu.lrg.1 h)
    fun h => hB l E F T _ Da hsu.residualCondition hsu.lrg.1 ⟨h5, hsu.lrg.2⟩ h
  obtain ⟨Q, e, hIn, hOff, hPrj, h3⟩ := hT l E F T _ Da q N (B ∪ B₁ ∪ {l}) hsu.residualCondition hen hfin hrk
  have hc : ∀ i, ModularityOverCMFields.Cmp l F B U (Q.P i) := fun i => hcmp _ (hOff i) (hIn.2 i).2
  have hch := fun i => hC l F (Q.w i) (Q.P i) N (hIn.1.ov i) (hc i).2.2.1 ((hIn.1.cyc i).trans gal_sub)
  choose τ' hτ using fun i => (hch i).2.1
  choose lg g1 g2 g3 using fun i => (hch i).2.2.2 (τ' i) (hτ i)
  exact ⟨Q, e, lg, _, hIn, hc, hPrj, h3, hcmp, g2, g3, fun i => ⟨τ' i, hτ i, g1 i⟩⟩

theorem over_of_same_place₂ {w : TameTaylorWilesSystems.Pl F} {P P' : Ideal Zb} (ov : TameTaylorWilesSystems.Ov w P) (s : Same F P P') : TameTaylorWilesSystems.Ov w P' := by
  obtain ⟨g, hg, rfl⟩ := s
  have := ov.1
  exact ⟨Ideal.map_isMaximal_of_equiv (MulSemiringAction.toRingEquiv G Zb g),
    (EllipticTateModule.TeichmullerQuadraticTwisting.under_smul hg).trans ov.2⟩

theorem alt_U (hC : G.DiscreteLogarithmsExist) {B U D T R τ ζ cU ϖ a₀} (hsu : LiftingSetup (l := l) (E := E) F B U D T R τ ζ cU ϖ a₀) :
    ∀ w ∈ D, ∃ y, Valued.v y = 1 ∧ cU w y ≠ 1 := fun w hw => by
  obtain ⟨P, hP, o⟩ := (hsu.und w).1 hw
  have hout : ¬ GreenbergWilesCohomology.Out F T P := fun h => ((hsu.cov P (hsu.lv.max P hP)).1 h).1 hP
  obtain ⟨P', hT, g, hg, rfl⟩ : ∃ P' ∈ T, Same F P' P := by simpa [GreenbergWilesCohomology.Out] using hout
  have hU : P' ∈ U := by
    simpa using hsu.lv.inv _ hP g⁻¹ (inv_mem (Gal_anti (TameTaylorWilesSystems.UnitaryFormTowers.subfield_le_self F) hg))
  have hl := hsu.lv.ne P' hU
  have o' : TameTaylorWilesSystems.Ov w P' := over_of_same_place₂ o ⟨g⁻¹, inv_mem hg, by simp⟩
  refine ⟨TameTaylorWilesSystems.rc w P' (τ P'), (hC l F w P' 2 o' hl (hsu.lv.q P' hU)).2.2.1 _ (hsu.gen P' hT hl).1, ?_⟩
  rw [hsu.val P' hT hl w o']
  exact fun h => hsu.zeta.2 (Units.ext h)

section
variable {T : Finset (Ideal Zb)} {ρb : Rep 2 (kl l)} {I : Set (TameTaylorWilesSystems.Pl F)} {Q : TaylorWilesData F E q} {c}
  {Rv : T → CompleteNoetherianLocalAlgebra E} {ρv : ∀ P, Rep 2 (Rv P).R} {Ri : CompleteNoetherianLocalAlgebra E} {f : ∀ P, (Rv P).R →ₐ[OE E] Ri.R} {R₀ : CompleteNoetherianLocalAlgebra E}
  {r₀ : Rep 2 R₀.R}

theorem residue_group_generator_sub_one_mem (L0 : LG F ρb I Q N c ρv Ri f R₀ r₀) (i) : L0.κ (C (gn E q N i)) - 1 ∈ maximalIdeal L0.RN.R := by
  have h : L0.κ (C (gn E q N i) - 1) ∈ RingHom.ker L0.a := by
    rw [L0.ker]; exact Ideal.subset_span ⟨i, rfl⟩
  rw [map_sub, map_one] at h
  refine (mem_maximalIdeal _).2 fun hu => ?_
  have := hu.map L0.a
  rw [RingHom.mem_ker.1 h] at this
  exact not_isUnit_zero this

theorem res_X (L0 : LG F ρb I Q N c ρv Ri f R₀ r₀) (w : Q.off I) {a : OE E} (ht : Trc ρb w.1 a) :
    ∃ o, L0.κ (X w) - algebraMap _ _ o ∈ maximalIdeal L0.RN.R ∧ rs E o = rs E a := by
  obtain ⟨P, o⟩ := TameTaylorWilesSystems.A2.exists_prime_over_place₂ w.1
  have := o.1
  obtain ⟨φ, hφ⟩ := exists_frob F P
  have hl := L0.un.1.lift
  obtain ⟨o0, h0, e0⟩ := hl.red φ⁻¹ (inv_mem hφ.1) 0 0
  obtain ⟨o1, h1, e1⟩ := hl.red φ⁻¹ (inv_mem hφ.1) 1 1
  refine ⟨o0 + o1, ?_, ?_⟩
  · rw [L0.κX w P φ o hφ, Matrix.trace_fin_two, map_add]
    have := add_mem h0 h1
    rwa [show (L0.r φ⁻¹).val 0 0 - algebraMap _ _ o0 + ((L0.r φ⁻¹).val 1 1 - algebraMap _ _ o1) =
      (L0.r φ⁻¹).val 0 0 + (L0.r φ⁻¹).val 1 1 - (algebraMap _ _ o0 + algebraMap _ _ o1) by ring] at this
  · rw [map_add, e0, e1, ht P φ o hφ, Matrix.trace_fin_two]
end
end DerivedPatching.TaylorWilesLevel
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField MvPolynomial PolarisedDeformation PolarisedDeformation.th1 Module

noncomputable section
namespace DerivedPatching.TaylorWilesLevel
variable {l : ℕ} [Fact l.Prime] {E : Cf l} {q N : ℕ} {F : Fld} [NumberField F]

theorem lev_core (hC : G.DiscreteLogarithmsExist) (h1 : A.GaloisLevelExists) (h2 : A.TypedLiftGivesQuotient) (hS : PGLTwoSystemExists) (hf : A1f) (hx : B.ComplexProFree) (hp : B.PrimaryPartLocalisation)
    (hl : B.Low) (hF : G.FrmEx) {B U D} {T : Finset (Ideal Zb)} {R τ ζ cU ϖ a₀ g δ} {Rv : T → CompleteNoetherianLocalAlgebra E} {ρv}
    {Ri : CompleteNoetherianLocalAlgebra E} {f} {x : Fin g → Ri.R} {R₀ : CompleteNoetherianLocalAlgebra E} {r₀} {J : Bool → ∀ P, Ideal (Rv P).R}
    {Y₀ : PGL2IwahoriSystem (OE E) D 1 (HeckePolynomialComparisonPlaces l F B U) ϖ} {Da : AdjointTraceZero₂ E F (red R)} (hsu : LiftingSetup F B U D T E R τ ζ cU ϖ a₀)
    (hT2 : T2 F B U D R δ E) (hq : q ≤ g + 3 * finrank ℚ (kp F)) (hLo : AreUniversalLocalLifts F (red R) Rv ρv)
    (hCut : Cut F (red R) τ ζ ρv J) (hCop : IsCop Rv g Ri f x) (hUn : UnG F T (red R) emptyPrimeFamily 0 R₀ r₀)
    {Q : TaylorWilesData F E q} {e : Ideal Zb → sl2 Da.k} {lg : ∀ i, TameTaylorWilesSystems.Fv (Q.w i) → ZMod (l ^ N)} {B' : Finset ℕ}
    (hIn : Q.In T (red R) N) (hc : ∀ i, ModularityOverCMFields.Cmp l F B U (Q.P i)) (hPrj : Da.Prj Q.P e)
    (h3 : finrank Da.k (Submodule.span Da.k (GreenbergWilesCohomology.DualSelmerCocycles₃ F Da.a' T (Finset.univ.image Q.P) fun P => Da.B (e P))) ≤ 3)
    (hcmp : ∀ P, Off B' P → Spl F P → ModularityOverCMFields.Cmp l F B U P)
    (g1 : ∀ i x y, Valued.v x = 1 → Valued.v y = 1 → lg i (x * y) = lg i x + lg i y)
    (g2 : ∀ i x, Valued.v (x - 1) < 1 → lg i x = 0)
    (g3 : ∀ i, ∃ τ, TameTaylorWilesSystems.GeneratesProLInertia l F (Q.P i) τ ∧ lg i (TameTaylorWilesSystems.rc (Q.w i) (Q.P i) τ) = 1) :
    ∃ (L : Lw Ri R₀ (fun k => loI f (J k)) q (4 * T.card) δ N (HeckePolynomialComparisonPlaces l F B U) fun j =>
        Nat.card (PrimaryPart (residualSystemMaximalIdeal (RingHom.id _) a₀) (Y₀.H (OE E ⧸ maximalIdealExtension₂ E (OE E) ^ 1) j))) (Z : Set (HeckePolynomialComparisonPlaces l F B U)),
      IsAdmissibleLevel Y₀ a₀ ρv f r₀ L Z := by
  have hok : Q.Ok (HeckePolynomialComparisonPlaces l F B U) (red R) N := taylorWiles_admissible_comparison_places hsu.bs.1 hsu.lv (exists_conjugation_of_base_field hsu.bs) hIn.1 hc
  have hi := hok.inj
  have hqi : Function.Injective Q.w := hi.comp Sum.inl_injective
  have hD : ∀ i, Q.w i ∉ D ∧ Q.w' i ∉ D := fun i =>
    ⟨not_D hsu.und (hok.mem i).1, not_D hsu.und (hok.mem i).2⟩
  have hL5 : Lrg 5 l F := ⟨by have := hsu.lrg.1; omega, hsu.lrg.2⟩
  have fd := hsu.residualCondition.fd
  have tm1 : Tm (Q.lev D) (cc D 1 Q lg) ϖ :=
    tame_characters_taylorWiles_level hi (fun _ _ => ⟨rfl, fun _ _ _ _ => (mul_one _).symm, fun _ _ => rfl⟩) hsu.tame.2 g1 g2
  have tmF : Tm (Q.lev D) (cc D cU Q lg) ϖ := tame_characters_taylorWiles_level hi hsu.tame.1 hsu.tame.2 g1 g2
  have ch1 : Q.Ch N D (HeckePolynomialComparisonPlaces l F B U) (red R) 1 (cc D 1 Q lg) (aa Q a₀) :=
    taylorWiles_level_characters hi hD (fun _ _ _ _ => one_pow _) (Or.inl fun _ _ _ _ => rfl) hsu.trc
  have chF : Q.Ch N D (HeckePolynomialComparisonPlaces l F B U) (red R) cU (cc D cU Q lg) (aa Q a₀) :=
    taylorWiles_level_characters hi hD hsu.ord (Or.inr (alt_U hC hsu)) hsu.trc
  have tm : ∀ k : Bool, Tm (Q.lev D) (cc D (if k then 1 else cU) Q lg) ϖ := fun k => by
    cases k <;> simpa
  have ch : ∀ k : Bool, Q.Ch N D (HeckePolynomialComparisonPlaces l F B U) (red R) (if k then 1 else cU) (cc D (if k then 1 else cU) Q lg)
      (aa Q a₀) := fun k => by cases k <;> simpa
  have chT : Q.Ch N D (HeckePolynomialComparisonPlaces l F B U) (red R) 1 (cc D (if true = true then 1 else cU) Q lg) (aa Q a₀) := by
    simpa using ch1
  have hDg : Dgn Q N (cc D 1 Q lg) := fun i => ⟨tm1.1 _ (by simp [TaylorWilesData.lev]), by
    obtain ⟨t, ht, h⟩ := g3 i
    exact ⟨t, ht, by rw [cc, if_neg (hD i).1, c0_at hqi, h]; rfl⟩⟩
  obtain ⟨L0⟩ := h1 l E F T (red R) (HeckePolynomialComparisonPlaces l F B U) q N g Q (cc D 1 Q lg) Rv ρv Ri f x R₀ r₀ Da e hsu.residualCondition hIn hPrj h3 hq
    (fun w hw P o => (hsu.cov P o.1).2 ⟨(hw P o).2.1, (hw P o).2.2.1⟩)
    ⟨B', fun w P o h s => mem_heckePolynomialComparisonPlaces hsu.bs.1 hsu.lv o (hcmp P h s)⟩ hDg ch1.atQ hLo hCop hUn
  have Y : ∀ k : Bool, PGL2IwahoriSystem (DiamondGroupRing E q N) (Q.lev D) (cc D (if k then 1 else cU) Q lg) (HeckePolynomialComparisonPlaces l F B U) ϖ :=
    fun k => (hS F (DiamondGroupRing E q N) (Q.lev D) _ _ ϖ (tm k)).some
  have hmx : (residualSystemMaximalIdeal (aug E q N).toRingHom (aa Q a₀)).IsMaximal :=
    residualSystemMaximalIdeal_isMaximal _ (fun o => ⟨algebraMap _ _ o, (aug E q N).commutes o⟩) _
  have := noeth_gr (q := q) (N := N) fd
  have hsub : Q.off (HeckePolynomialComparisonPlaces l F B U) ⊆ HeckePolynomialComparisonPlaces l F B U := fun _ h => h.1
  have hlow := fun r (hr : r ≤ N + 1) j => hl l E F D (HeckePolynomialComparisonPlaces l F B U) ϖ q N r Q (red R) _ a₀ (aa Q a₀) Y₀ (Y true) j fd
    hsu.bs hL5 hr (fun w hw => ⟨not_D hsu.und hw, fun P o => (hw P o).2.2.1⟩) hok (tm true) chT hsu.residualCondition.det hsu.trc
  have hrk : ∀ j, Finite ((Y true).cx.LocalizedQuotientCohomology (residualSystemMaximalIdeal (aug E q N).toRingHom (aa Q a₀))
        (Ideal.span (Set.range fun i => iot hsub (sc _ (gn E q N i)) - 1) ⊔ maximalIdealExtension₂ E (MvPolynomial (HeckePolynomialComparisonPlaces l F B U) (DiamondGroupRing E q N))) j) ∧
      Nat.card ((Y true).cx.LocalizedQuotientCohomology (residualSystemMaximalIdeal (aug E q N).toRingHom (aa Q a₀))
        (Ideal.span (Set.range fun i => iot hsub (sc _ (gn E q N i)) - 1) ⊔ maximalIdealExtension₂ E (MvPolynomial (HeckePolynomialComparisonPlaces l F B U) (DiamondGroupRing E q N))) j) =
      Nat.card (PrimaryPart (residualSystemMaximalIdeal (RingHom.id _) a₀) (Y₀.H (OE E ⧸ maximalIdealExtension₂ E (OE E) ^ 1) j)) := fun j => by
    have h := annihilator_eq_primaryPart_annihilator hx hp hf fd hsu.bs hL5 (Y true) (aa Q a₀) (r := 1)
      (le_sup_right : _ ≤ Ideal.span (Set.range fun i => gn E q N i - 1) ⊔ maximalIdealExtension₂ E (DiamondGroupRing E q N) ^ 1) j
    rw [map_augmentation_ideal_eq_span_sup hsub, pow_one] at h
    obtain ⟨e', -⟩ := hlow 1 (by omega) j
    exact ⟨h.1, h.2.1.trans (Nat.card_congr e'.toEquiv)⟩
  have hann : ∀ y ∈ supported (OE E) {w : HeckePolynomialComparisonPlaces l F B U | w.1 ∉ Q.off (HeckePolynomialComparisonPlaces l F B U)}ᶜ, ∀ j, ∀ r ≤ N,
      iot hsub (aeval (eta (E := E) (q := q) (N := N) (Q.off (HeckePolynomialComparisonPlaces l F B U))) y) ∈
        (Y true).cx.Ann (residualSystemMaximalIdeal (aug E q N).toRingHom (aa Q a₀))
          (Ideal.span (Set.range fun i => iot hsub (sc _ (gn E q N i)) - 1) ⊔
            maximalIdealExtension₂ E (MvPolynomial (HeckePolynomialComparisonPlaces l F B U) (DiamondGroupRing E q N)) ^ r) j ↔
      y ∈ Y₀.PrimaryCohomologyAnnihilator₂ (residualSystemMaximalIdeal (RingHom.id _) a₀) (OE E ⧸ maximalIdealExtension₂ E (OE E) ^ r) j := fun y hy j r hr => by
    have hy' : y ∈ supported (OE E) {w : HeckePolynomialComparisonPlaces l F B U | w.1 ∈ Q.off (HeckePolynomialComparisonPlaces l F B U)} := by
      rwa [show {w : HeckePolynomialComparisonPlaces l F B U | w.1 ∉ Q.off (HeckePolynomialComparisonPlaces l F B U)}ᶜ = {w | w.1 ∈ Q.off (HeckePolynomialComparisonPlaces l F B U)} from
        Set.ext fun _ => not_not] at hy
    have h := (annihilator_eq_primaryPart_annihilator hx hp hf fd hsu.bs hL5 (Y true) (aa Q a₀) (r := r)
      (le_sup_right : _ ≤ Ideal.span (Set.range fun i => gn E q N i - 1) ⊔ maximalIdealExtension₂ E (DiamondGroupRing E q N) ^ r) j).2.2
    rw [map_augmentation_ideal_eq_span_sup hsub] at h
    obtain ⟨e', he'⟩ := hlow r (by omega) j
    rw [h, iot_aeval_eta hsub hy']
    exact ann_low e' he' hy'
  have hloc : ∀ t, iot hsub t ∈ residualSystemMaximalIdeal (aug E q N).toRingHom (aa Q a₀) ↔ L0.κ t ∈ maximalIdeal L0.RN.R :=
    rename_mem_residualSystemMaximalIdeal_iff L0.κ (aa Q a₀) (Set.inclusion hsub) (residue_group_generator_sub_one_mem L0) fun w => by
      rw [Set.inclusion, aa_eq_of_mem_off w.2]; exact res_X L0 w (hsu.trc ⟨w.1, w.2.1⟩)
  have hpf : ∀ k, (Y k).cx.HasProductTerms (C : DiamondGroupRing E q N →+* MvPolynomial (HeckePolynomialComparisonPlaces l F B U) (DiamondGroupRing E q N)) := fun k =>
    (hx F (DiamondGroupRing E q N) (Q.lev D) _ _ ϖ (Y k)).1
  have heq : (Y true).cx.Eqv (Y false).cx (maximalIdealExtension₂ E (MvPolynomial (HeckePolynomialComparisonPlaces l F B U) (DiamondGroupRing E q N))) := by
    have := (hx F (DiamondGroupRing E q N) (Q.lev D) _ _ ϖ (Y true)).2.2 _ (Y false) (maximalIdealExtension₂ E (DiamondGroupRing E q N)) (tm true) (tm false)
      (fun w _ y hy => by simpa using cc_diff hsu.ord w y hy)
    rwa [lam_C] at this
  refine ⟨{ T₀ := MvPolynomial (Q.off (HeckePolynomialComparisonPlaces l F B U)) (DiamondGroupRing E q N)
            T := MvPolynomial (HeckePolynomialComparisonPlaces l F B U) (DiamondGroupRing E q N)
            ι := iot hsub
            s := sc _
            𝔪 := residualSystemMaximalIdeal (aug E q N).toRingHom (aa Q a₀)
            mx := hmx
            C := fun k => (Y k).cx
            η := eta _
            RN := L0.RN
            κ := L0.κ
            p := L0.p
            a := L0.a
            pf := fun k j => by
              obtain ⟨ι', u, hu⟩ := hpf k j
              refine ⟨ι', u, fun a v => ?_⟩
              have h := hu a v
              rw [← iot_sc_eq_C hsub a] at h
              exact h
            eqv := by exact heq
            loc := by ext t; exact hloc t
            dn := by exact L0.dn
            ps := by exact L0.ps
            as := by exact L0.as
            ker := by exact L0.ker
            rk := by exact hrk
            gal := by
              exact fun k => gal_k hx hp hf h2 hsu hT2 hL5 L0 k hok hIn hDg ch1.atQ hLo hCut
                (fun i => (hD i).1) (tm k) (ch k) (Y k) }, {w | w.1 ∉ Q.off (HeckePolynomialComparisonPlaces l F B U)}, ?_⟩
  exact { far := fun w hw => far_w hC hsu.bs hok (fun i => (hc i).2.2.1) w.2 hw
          tr := fun w hw P φ o hφ => by
            have h : w.1 ∈ Q.off (HeckePolynomialComparisonPlaces l F B U) := not_not.1 hw
            show L0.a (L0.κ (eta _ w)) = _
            rw [eta, dif_pos h]
            exact tr_w L0 ⟨w.1, h⟩ o hφ
          ann := hann
          lc := lc_w hF hsu.bs.1.1.fd fd hsu.residualCondition.reps.1 L0 }
end DerivedPatching.TaylorWilesLevel

open DerivedPatching DerivedPatching.TaylorWilesLevel in
theorem DerivedPatching.A.level_comparison_holds (hT : G.TaylorWilesDataExist₄) (hA : G.EnA) (hB : G.EnormousImage) (hC : G.DiscreteLogarithmsExist) (h1 : A.GaloisLevelExists) (h2 : A.TypedLiftGivesQuotient) (hS : PGLTwoSystemExists)
    (hf : A1f) (hx : B.ComplexProFree) (hp : B.PrimaryPartLocalisation) (hl : B.Low) (hF : G.FrmEx) : A.Lev := by
  intro l _ E F _ B U D T R τ ζ cU ϖ a₀ q N g δ Rv ρv Ri f x R₀ r₀ J Y₀ Da hsu hT2 hfin hrk hq hLo hCut hCop hUn
  obtain ⟨Q, e, lg, B', hIn, hc, hPrj, h3, hcmp, g1, g2, g3⟩ := dat_ex (N := N) hT hA hB hC hsu Da hfin hrk
  exact lev_core hC h1 h2 hS hf hx hp hl hF hsu hT2 hq hLo hCut hCop hUn hIn hc hPrj h3 hcmp g1 g2 g3

end
end
