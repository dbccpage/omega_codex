import Gln.Functoriality.SmallRank.EtaleCohomology.DworkFamilyAllRanks.PowerSumsAndVanishing
import Gln.ForMathlib.Compatibility.MemLp
import Gln.Functoriality.SmallRank.EtaleCohomology.DworkFamilyAllRanks.Trait
import Gln.Functoriality.SmallRank.EtaleCohomology.DworkFamilyAllRanks.SymmetrisedLattice
import Gln.Functoriality.SmallRank.EtaleCohomology.DworkFamilyAllRanks.ProjectiveHypersurfaces
import Gln.Functoriality.SmallRank.EtaleCohomology.DworkFamilyAllRanks.JacobiAndGaussSums
section
open CategoryTheory Limits AlgebraicGeometry MvPolynomial EtaleCohomologyTheory.CoefficientVectorLinearForm CharactersWithLocalConditions AutomorphyLiftingStatement EtaleCohomologyTheory
noncomputable section
namespace DworkFamily.DworkGeometryAllRanks.DworkGenericFibre
attribute [local instance] MvPolynomial.gradedAlgebra
open SymmetrisedCharLattice
variable {M : ℕ}

def kcH : Qb →+* DworkFamily.Kb := (algebraMap (Polynomial Qb) DworkFamily.Kb).comp Polynomial.C
theorem constantHom_apply (x : Qb) : kcH x = DworkFamily.kc x := rfl
theorem constantHom_injective : Function.Injective kcH := kcH.injective
abbrev xK (hM : 1 ≤ M) : Scheme.{0} := dwX hM (1 : DworkFamily.Kb) DworkFamily.tt
abbrev iK (hM : 1 ≤ M) : xK hM ⟶ Proj (HomogeneousGrading₂ DworkFamily.Kb M) := dwI hM (1 : DworkFamily.Kb) DworkFamily.tt
theorem hK (hM : 1 ≤ M) : Hyp M (dwF M (1 : DworkFamily.Kb) DworkFamily.tt) (iK hM) := dwH hM _ _
abbrev aK (hM : 1 ≤ M) : Act M (xK hM) := hAct (iK hM) kcH

section plc
variable {t0 : Qb} (p : MoretBaillyTheory.PlaceOverPoint₂ t0)
def thO : Qb →+* p.O := kcH.codRestrict p.O.toSubring fun x => (p.pol (Polynomial.C x)).1
def tO : p.O := ⟨DworkFamily.tt, (p.pol Polynomial.X).1⟩
instance trO : EtaleCohomologyTheory.Trait p.O DworkFamily.Kb := (DworkFamily.DworkGeometryAllRanks.trait t0 p).1
def eO : IsLocalRing.ResidueField p.O ≃+* Qb := (DworkFamily.DworkGeometryAllRanks.trait t0 p).2.choose
theorem residueFieldEquiv_residue (z : p.O) : eO p (IsLocalRing.residue p.O z) = p.π z := (DworkFamily.DworkGeometryAllRanks.trait t0 p).2.choose_spec z
def piO : p.O →+* Qb := (eO p : IsLocalRing.ResidueField p.O →+* Qb).comp (IsLocalRing.residue p.O)
theorem residueMap_apply₂ (z : p.O) : piO p z = p.π z := residueFieldEquiv_residue p z
theorem residueMap_constant (x : Qb) : piO p (thO p x) = x := by
  rw [residueMap_apply₂]
  exact (p.pol (Polynomial.C x)).2.trans (by simp)
theorem residueMap_parameter : piO p (tO p) = t0 := by
  rw [residueMap_apply₂]
  exact (p.pol Polynomial.X).2.trans (by simp)
theorem unit_of (z : p.O) (h : piO p z ≠ 0) : IsUnit z := by
  by_contra hz
  exact h (by
    have : IsLocalRing.residue p.O z = 0 := (IsLocalRing.residue_eq_zero_iff z).2 ((IsLocalRing.mem_maximalIdeal z).2 hz)
    simp [piO, this])
theorem nat_unit (m : ℕ) (h : m ≠ 0) : IsUnit ((m : ℕ) : p.O) :=
  unit_of p _ (by rw [map_natCast]; exact Nat.cast_ne_zero.2 h)

variable (hM : 1 ≤ M)
abbrev xO : Scheme.{0} := dwX hM (1 : p.O) (tO p)
abbrev iO : xO p hM ⟶ Proj (HomogeneousGrading₂ p.O M) := dwI hM (1 : p.O) (tO p)
theorem hO : Hyp M (dwF M (1 : p.O) (tO p)) (iO p hM) := dwH hM _ _

theorem smoothProper_valuationRing_model (ht : t0 ^ (M + 1) ≠ 1) : UnitarySimilitudeShimura.SP (M - 1) (iO p hM ≫ ProjSpace.π p.O M) := by
  have h1 := ((dworkFormJacobianCriterion_holds₂ p.O M hM).1 1 (tO p)).2 (nat_unit p _ (Nat.succ_ne_zero M)) isUnit_one (unit_of p _ (by
    rw [map_sub, map_pow, residueMap_parameter, map_one]; exact sub_ne_zero.2 ht))
  obtain ⟨a, b⟩ := hypersurfaceSmoothProjective_holds₂ p.O M (M + 1) _ _ (iO p hM) hM (Nat.succ_pos _) ((dworkFormJacobianCriterion_holds₂ p.O M hM).1 1 (tO p)).1 (hO p hM) h1
  exact ⟨a, b⟩

variable (l : ℕ) [Fact l.Prime]
theorem gen_map (ht : t0 ^ (M + 1) ≠ 1) : ∃ ι : xK hM ⟶ xO p hM,
    ActsByPermSubstitution (iK hM) (iO p hM) (algebraMap p.O DworkFamily.Kb) (up (1 : DworkFamily.Kb)) 1 ι ∧
      ∀ n r, Function.Bijective (ConstantSheafCohomology.pull ι (Zn l n) r) := by
  have hl : IsUnit ((l : ℕ) : p.O) := nat_unit p l (Fact.out : l.Prime).ne_zero
  obtain ⟨a, ha, hE, -⟩ := lvl (hO p hM) (algebraMap p.O DworkFamily.Kb) (RingEquiv.refl DworkFamily.Kb) (hK hM) (1 : DworkFamily.Kbˣ) (by simp)
    (by simp [tO])
  refine ⟨a ≫ pullback.fst _ _, hE, fun n r => ?_⟩
  rw [ConstantSheafCohomology.pull_comp]
  have b1 := lev_gen (l := l) (K := DworkFamily.Kb) hl (smoothProper_valuationRing_model p hM ht) (IsPullback.of_hasPullback _ _) n r
  have b2 := iso_lev (l := l) a n r
  exact b2.comp b1

theorem exists_specialFibre_map_pull_bijective (ht : t0 ^ (M + 1) ≠ 1) {c τ : Qb} {Y : Scheme.{0}} {iY : Y ⟶ Proj (HomogeneousGrading₂ Qb M)}
    (hY : Hyp M (dwF M c τ) iY) (w : Qbˣ) (h1 : c = (w : Qb) ^ (M + 1)) (h2 : τ = t0 * w) :
    ∃ ι : Y ⟶ xO p hM, ActsByPermSubstitution iY (iO p hM) (piO p) (up (w : Qb)) 1 ι ∧
      ∀ n r, Function.Bijective (ConstantSheafCohomology.pull ι (Zn l n) r) := by
  have hl : IsUnit ((l : ℕ) : p.O) := nat_unit p l (Fact.out : l.Prime).ne_zero
  obtain ⟨a, ha, hE, -⟩ := lvl (hO p hM) (IsLocalRing.residue p.O) (eO p) hY w h1 (by
    have : eO p (IsLocalRing.residue p.O (tO p)) = piO p (tO p) := rfl
    rw [this, residueMap_parameter, h2])
  refine ⟨a ≫ pullback.fst _ _, hE, fun n r => ?_⟩
  rw [ConstantSheafCohomology.pull_comp]
  have b1 := pull_specialFibre_bijective (l := l) (K := DworkFamily.Kb) hl (smoothProper_valuationRing_model p hM ht) (IsPullback.of_hasPullback _ _) n r
  have b2 := iso_lev (l := l) a n r
  exact b2.comp b1
end plc

section comm
variable {R₁ R₂ : Type} [CommRing R₁] [CommRing R₂] {X₁ X₂ : Scheme.{0}} {i₁ : X₁ ⟶ Proj (HomogeneousGrading₂ R₁ M)}
  {i₂ : X₂ ⟶ Proj (HomogeneousGrading₂ R₂ M)} {c₁ τ₁ : R₁} {c₂ τ₂ : R₂} {ρ : R₁ →+* R₂} {w : R₂} {ι : X₂ ⟶ X₁}
  {θ₁ : Qb →+* R₁} {θ₂ : Qb →+* R₂}

theorem comm_h (H₁ : Hyp M (dwF M c₁ τ₁) i₁) (H₂ : Hyp M (dwF M c₂ τ₂) i₂) (E : ActsByPermSubstitution i₂ i₁ ρ (up w) 1 ι)
    (hθ : ρ.comp θ₁ = θ₂) (ξ : Fin (M + 1) → Qb) (hξ : ξ ∈ DiagonalRootsProdOne M) :
    ι ≫ (hAct i₁ θ₁).h ξ = (hAct i₂ θ₂).h ξ ≫ ι := by
  have := H₁.1
  refine sq_comm E (isSub_iff.1 (isSub_dwork_diagonalAction H₁ θ₁ ξ hξ)).2 (isSub_iff.1 (isSub_dwork_diagonalAction H₂ θ₂ ξ hξ)).2 (RingHom.ext fun _ => rfl) (fun k => ?_) (by simp)
  subst hθ
  simp [mul_comm]

theorem comm_p (H₁ : Hyp M (dwF M c₁ τ₁) i₁) (H₂ : Hyp M (dwF M c₂ τ₂) i₂) (E : ActsByPermSubstitution i₂ i₁ ρ (up w) 1 ι)
    (b : ZMod (M + 1)) : ι ≫ (hAct i₁ θ₁).p b = (hAct i₂ θ₂).p b ≫ ι := by
  have := H₁.1
  refine sq_comm E (isSub_iff.1 (isSub_dwork_permAction H₁ θ₁ b)).2 (isSub_iff.1 (isSub_dwork_permAction H₂ θ₂ b)).2 (RingHom.ext fun _ => rfl) (fun k => ?_) (by simp)
  have e : pm M b k = 0 ↔ k = 0 :=
    ⟨fun h => (pm M b).injective (h.trans (mulPerm_apply_zero b).symm), fun h => by rw [h]; exact mulPerm_apply_zero b⟩
  by_cases h : k = 0
  · subst h; simp [mulPerm_apply_zero]
  · simp [up_ne _ h, up_ne _ (mt e.1 h)]
end comm
end DworkFamily.DworkGeometryAllRanks.DworkGenericFibre
end
end
section

open CategoryTheory Limits AlgebraicGeometry MvPolynomial EtaleCohomologyTheory.CoefficientVectorLinearForm CharactersWithLocalConditions AutomorphyLiftingStatement IsDedekindDomain NumberField
open scoped Classical
noncomputable section
namespace DworkFamily.DworkGeometryAllRanks
attribute [local instance] MvPolynomial.gradedAlgebra
namespace DworkGaloisCoefficientActionAnyRank
open SymmetrisedCharLattice

section arith
variable {k : Fld}

theorem int_of {x : Qb} (hx : x ∈ k) (x₀ : Zb) (h : (x₀ : Qb) = x) :
    ∃ y : 𝓞 k, algebraMap (𝓞 k) Zb y = x₀ ∧ algebraMap k Qb (algebraMap (𝓞 k) k y) = x := by
  have hi : IsIntegral ℤ (⟨x, hx⟩ : k) := by
    have : IsIntegral ℤ x := h ▸ x₀.2
    exact (CompatibilityTheory.isIntegral_algebraMap_iff (A := k) (algebraMap k Qb).injective).1 this
  exact ⟨⟨⟨x, hx⟩, hi⟩, RingOfIntegers.coe_injective h.symm, rfl⟩

theorem toQ_alg (w : HeightOneSpectrum (𝓞 k)) (y : 𝓞 k) :
    UnitarySimilitudeShimura.LocalizedIntegers.toQ w (algebraMap (𝓞 k) (UnitarySimilitudeShimura.LocalizedIntegers w) y) = algebraMap k Qb (algebraMap (𝓞 k) k y) := by
  simp only [UnitarySimilitudeShimura.LocalizedIntegers.toQ, UnitarySimilitudeShimura.LocalizedIntegers.toK, RingHom.comp_apply]
  rw [IsLocalization.lift_eq]

theorem unit_of (w : HeightOneSpectrum (𝓞 k)) {y : 𝓞 k} (hy : y ∉ w.asIdeal) :
    IsUnit (algebraMap (𝓞 k) (UnitarySimilitudeShimura.LocalizedIntegers w) y) :=
  IsLocalization.map_units (M := w.asIdeal.primeCompl) _ (⟨y, hy⟩ : w.asIdeal.primeCompl)

theorem place [FiniteDimensional ℚ k] {M : ℕ} {c τ : Qb} {P : Ideal Zb} {cb τb : Zb ⧸ P} (hc : c ∈ k) (ht : τ ∈ k)
    (hP : P.IsMaximal) (hN : ((M + 1 : ℕ) : Zb) ∉ P) (hG : DworkFamily.Good (M + 1) P c τ cb τb) :
    ∃ (w : HeightOneSpectrum (𝓞 k)) (v : UnitarySimilitudeShimura.Over k w) (c' τ' : UnitarySimilitudeShimura.LocalizedIntegers w), v.P = P ∧ UnitarySimilitudeShimura.LocalizedIntegers.toQ w c' = c ∧
      UnitarySimilitudeShimura.LocalizedIntegers.toQ w τ' = τ ∧ IsUnit c' ∧ IsUnit (τ' ^ (M + 1) - c') ∧ IsUnit ((M + 1 : ℕ) : UnitarySimilitudeShimura.LocalizedIntegers w) := by
  have : NumberField k := { to_charZero := inferInstance, to_finiteDimensional := inferInstance }
  obtain ⟨c₀, τ₀, e1, e2, n1, n2, -, -⟩ := hG
  obtain ⟨cO, a1, a2⟩ := int_of hc c₀ e1
  obtain ⟨tO, b1, b2⟩ := int_of ht τ₀ e2
  let w : HeightOneSpectrum (𝓞 k) := ⟨P.under (𝓞 k), inferInstance, under_ne_bot k P⟩
  have mem : ∀ y : 𝓞 k, algebraMap (𝓞 k) Zb y ∉ P → y ∉ w.asIdeal := fun y h => h
  refine ⟨w, ⟨P, hP, rfl⟩, algebraMap _ _ cO, algebraMap _ _ tO, rfl, ?_, ?_, ?_, ?_, ?_⟩
  · rw [toQ_alg, a2]
  · rw [toQ_alg, b2]
  · exact unit_of w (mem _ (by rwa [a1]))
  · have := unit_of w (y := tO ^ (M + 1) - cO) (mem _ (by simpa only [map_sub, map_pow, a1, b1] using n2))
    simpa only [map_sub, map_pow] using this
  · have := unit_of w (y := ((M + 1 : ℕ) : 𝓞 k)) (mem _ (by simpa only [map_natCast] using hN))
    simpa only [map_natCast] using this
end arith

section cmp
variable {M : ℕ} {Y Z : Scheme.{0}} {i : Y ⟶ Proj (HomogeneousGrading₂ Qb M)} {j : Z ⟶ Proj (HomogeneousGrading₂ Qb M)}

theorem cmp [Mono i] [Mono j] {F : MvPolynomial (Fin (M + 1)) Qb} (h : Hyp M F i) (h' : Hyp M F j) :
    ∃ e : Y ⟶ Z, IsIso e ∧ ActsByPermSubstitution i j (RingHom.id Qb) (fun _ => 1) 1 e := by
  have hz : ∀ (B : Type) [CommRing B] (φ : Qb →+* B) (a : Fin (M + 1) → B), eval₂Hom φ a F = 0 →
      eval₂Hom (φ.comp (RingEquiv.refl Qb).toRingHom) (fun k => φ (((1 : Qbˣ) : Qb)) * a ((1 : Equiv.Perm (Fin (M + 1))) k)) F = 0 := by
    intro B _ φ a e
    have : φ.comp (RingEquiv.refl Qb).toRingHom = φ := RingHom.ext fun _ => rfl
    simpa [this] using e
  obtain ⟨α, a1, a2⟩ := DworkGenericFibre.smap (RingEquiv.refl Qb).toRingHom h' h (fun _ => 1) 1 hz
  obtain ⟨β, b1, b2⟩ := DworkGenericFibre.smap (RingEquiv.refl Qb).toRingHom h h' (fun _ => 1) 1 hz
  obtain ⟨c1, c2⟩ := DworkGenericFibre.iso_of (i := j) (i' := i) (RingEquiv.refl Qb) a1 b1 a2 b2 (by simp) (by simp) (by simp)
  exact ⟨α, ⟨β, c2, c1⟩, a1, fun B g a φ c e => by simpa using a2 B g a φ c e⟩

theorem eff_l {ψ : Qb →+* Qb} {ξ : Fin (M + 1) → Qb} {γ : Y ⟶ Y} {e : Y ⟶ Z} (h : ActsByPermSubstitution i i ψ ξ 1 γ)
    (h' : ActsByPermSubstitution i j (RingHom.id Qb) (fun _ => 1) 1 e) : ActsByPermSubstitution i j ψ ξ 1 (γ ≫ e) := by
  simpa using ActsByPermSubstitution.comp h h'

theorem eff_r {ψ : Qb →+* Qb} {ξ : Fin (M + 1) → Qb} {γ : Z ⟶ Z} {e : Y ⟶ Z}
    (h : ActsByPermSubstitution i j (RingHom.id Qb) (fun _ => 1) 1 e) (h' : ActsByPermSubstitution j j ψ ξ 1 γ) : ActsByPermSubstitution i j ψ ξ 1 (e ≫ γ) := by
  simpa using ActsByPermSubstitution.comp h h'
end cmp

section bm
variable {A : Type} [CommRing A] {M : ℕ} {X : Scheme.{0}} {i : X ⟶ Proj (HomogeneousGrading₂ A M)} {ψ : A →+* Qb}

theorem gal_eff (B : FermatCohomologyPairing.HypersurfaceBaseChange₂ i ψ) (g : Qb →+* Qb) (h : g.comp ψ = ψ) :
    ActsByPermSubstitution B.i₂ B.i₂ g (fun _ => 1) 1 (UnitarySimilitudeShimura.galMap (i ≫ ProjSpace.π A M) ψ g) := by
  refine ActsByPermSubstitution.of_eff (B.lift _ _ _ _ ?_ ?_)
  · rw [FermatCohomologyPairing.galMap_snd h, ← Category.assoc, B.snd]
  · rw [FermatCohomologyPairing.galMap_fst h, h]
    exact B.fst

theorem actsByPermSubstitution_baseChange (B : FermatCohomologyPairing.HypersurfaceBaseChange₂ i ψ) (ξ : Fin (M + 1) → A) (α : X ⟶ X)
    (hα : α ≫ i ≫ ProjSpace.π A M = i ≫ ProjSpace.π A M) (h : ActsByPermSubstitution i i (RingHom.id A) ξ 1 α) :
    ActsByPermSubstitution B.i₂ B.i₂ (RingHom.id Qb) (fun k => ψ (ξ k)) 1 (UnitarySimilitudeShimura.bcMap ψ α hα) := by
  refine ActsByPermSubstitution.of_eff (B.lift _ _ _ _ ?_ ?_)
  · have : UnitarySimilitudeShimura.spectrumMap₂ (RingHom.id Qb) = 𝟙 _ := by simp [UnitarySimilitudeShimura.spectrumMap₂]
    rw [this, Category.comp_id, B.snd]
    exact (pullback.lift_snd _ _ _).trans (Category.comp_id _)
  · have e := ActsByPermSubstitution.comp (ActsByPermSubstitution.of_eff B.fst) h
    have e' : ActsByPermSubstitution B.i₂ i ((RingHom.id Qb).comp ψ) (fun k => ψ (ξ k)) 1 (pullback.fst _ _ ≫ α) := by simpa using e
    have f : UnitarySimilitudeShimura.bcMap ψ α hα ≫ pullback.fst _ _ = pullback.fst _ _ ≫ α := pullback.lift_fst _ _ _
    rw [f]
    exact e'
end bm
end DworkGaloisCoefficientActionAnyRank

open SymmetrisedCharLattice DworkGaloisCoefficientActionAnyRank in
theorem dwork_integral_model : T.DworkSmoothModel := by
  intro M hM n u k _ c τ P cb τb hK hc ht hP hN hG
  obtain ⟨w, v, c', τ', hv, hcq, htq, uc, ud, uN⟩ := place (M := M) hc ht hP hN hG
  have H := dwH hM c' τ'
  obtain ⟨B, hB⟩ := FermatCohomologyPairing.exists_hypersurfaceBaseChange₂ H (UnitarySimilitudeShimura.LocalizedIntegers.toQ w)
  rw [map_dworkForm₂, hcq, htq] at hB
  have : Mono (iq hM n u c τ) := (dworkFibreBaseChangeDataAllRanks hM n u c τ).mono
  obtain ⟨e, ei, ee⟩ := cmp hB (iqH hM n u c τ)
  have hk0 : k0 (M := M) n u c τ ≤ k := sup_le hK ((IntermediateField.adjoin_le_iff).2 (by
    rintro x (rfl | rfl)
    · exact hc
    · exact ht))
  refine ⟨w, v, dwX hM c' τ', dwI hM c' τ', c', τ', e, hv, hcq, htq, H, uc, ud, uN, ?_, ei, ?_, ?_⟩
  · have C := (dworkFormJacobianCriterion_holds₂ (UnitarySimilitudeShimura.LocalizedIntegers w) M hM).1 c' τ'
    exact hypersurfaceSmoothProjective_holds₂ _ M (M + 1) _ _ _ hM (Nat.succ_pos _) C.1 H (C.2 uN uc ud)
  · intro g hg
    have h1 : (g : Qb →+* Qb).comp (UnitarySimilitudeShimura.LocalizedIntegers.toQ w) = UnitarySimilitudeShimura.LocalizedIntegers.toQ w :=
      RingHom.ext fun x => mem_Gal.1 hg _ (UnitarySimilitudeShimura.LocalizedIntegers.toK w x).2
    have h2 : (g : Qb →+* Qb).comp (fe (M := M) n u c τ) = fe (M := M) n u c τ :=
      RingHom.ext fun x => mem_Gal.1 hg _ (hk0 x.2)
    exact ActsByPermSubstitution.uniq (eff_l (gal_eff B g h1) ee) (eff_r ee (gal_eff (dworkFibreBaseChangeDataAllRanks hM n u c τ) g h2))
  · intro ξ α hα hE hx hτ
    have S := isSub_substitution_dworkForm (iqH hM n u c τ) (fun k => UnitarySimilitudeShimura.LocalizedIntegers.toQ w (ξ k)) 1 rfl hx hτ
    exact ActsByPermSubstitution.uniq (eff_l (actsByPermSubstitution_baseChange B _ α hα hE) ee) (eff_r ee (isSub_iff.1 S).2)
end DworkFamily.DworkGeometryAllRanks
end
end
section

open CategoryTheory Limits AlgebraicGeometry MvPolynomial EtaleCohomologyTheory.CoefficientVectorLinearForm CharactersWithLocalConditions AutomorphyLiftingStatement IsDedekindDomain
open scoped Classical
noncomputable section
namespace DworkFamily.DworkGeometryAllRanks
attribute [local instance] MvPolynomial.gradedAlgebra
namespace SymmetrisedCharLattice
def DiagonalEigenspace₂ (l : ℕ) [Fact l.Prime] (j : Qb →+* Ql l) {m M : ℕ} {X : Scheme.{0}} (i : X ⟶ Proj (HomogeneousGrading₂ Qb M))
    (a : Fin (M + 1) → ZMod m) (r : ℕ) : Submodule (Ql l) (V l X r) where
  carrier := {v | ∀ ξ : Fin (M + 1) → Qb, (∀ k, ξ k ^ m = 1) →
    pb l (sm i ξ 1) r v = (∏ k, j (ξ k) ^ (a k).val)⁻¹ • v}
  add_mem' hx hy ξ h := by rw [map_add, hx ξ h, hy ξ h, smul_add]
  zero_mem' ξ h := by simp
  smul_mem' c x hx ξ h := by rw [map_smul, hx ξ h, smul_comm]
end SymmetrisedCharLattice

namespace T
open SymmetrisedCharLattice
def FermatEigenspaceRanks₂ (l : ℕ) [Fact l.Prime] (j : Qb →+* Ql l) : Prop := ∀ (m M : ℕ), 0 < m → ¬ l ∣ m → 1 ≤ M →
  ∀ {X : Scheme.{0}} (i : X ⟶ Proj (HomogeneousGrading₂ Qb M)), Hyp M (fermatDiagonalForm M m (fun _ => 1)) i →
  ∀ a : Fin (M + 1) → ZMod m, ∑ k, a k = 0 → (∃ k, a k ≠ 0) →
    ((∀ k, a k ≠ 0) → Module.finrank (Ql l) (DiagonalEigenspace₂ l j i a (M - 1)) = 1) ∧
    ((∃ k, a k = 0) → DiagonalEigenspace₂ l j i a (M - 1) = ⊥) ∧
    ∀ r, r ≠ M - 1 → DiagonalEigenspace₂ l j i a r = ⊥
def JacobiCharacterOnEigenlines (l : ℕ) [Fact l.Prime] (j : Qb →+* Ql l) (J : DworkFamily.Jac l j) : Prop := ∀ (m M : ℕ), 0 < m → ¬ l ∣ m → 1 ≤ M →
  ∀ {X : Scheme.{0}} (i : X ⟶ Proj (HomogeneousGrading₂ Qb M)) (a : Fin (M + 1) → ZMod m) (g : G) (Γ : X ⟶ X), Hyp M (fermatDiagonalForm M m (fun _ => 1)) i →
  ∑ k, a k = 0 → (∀ k, a k ≠ 0) → g ∈ Gal (AutomorphyLiftingStatement.cyc m) → ActsByPermSubstitution i i (g : Qb →+* Qb) (fun _ => 1) 1 Γ →
  ∀ v ∈ DiagonalEigenspace₂ l j i a (M - 1), pb l Γ (M - 1) v = ((J.th m (M + 1) a g : Ol l) : Ql l) • v
def DworkLefschetzNumber : Prop := ∀ (l : ℕ) [Fact l.Prime] {M : ℕ} (hM : 1 ≤ M) (n u : ℕ) (k : Fld) (c τ : Qb) (P : Ideal Zb)
  (cb τb : Zb ⧸ P) (φ : G) (r : ℕ) (ξ : Fin (M + 1) → Qb) (η : Fin (M + 1) → Zb), FiniteDimensional ℚ k →
  DworkFamily.K0 (M + 1) n u ≤ k → AutomorphyLiftingStatement.cyc (M + 1) ≤ k → c ∈ k → τ ∈ k → P.IsMaximal → (l : Zb) ∉ P → ((M + 1 : ℕ) : Zb) ∉ P →
  DworkFamily.Good (M + 1) P c τ cb τb → IsFrob k P φ → 0 < r → GaloisComparison.qq k P ^ r ≡ 1 [MOD M + 1] →
  (∀ i, ξ i ^ (M + 1) = 1) → τ * ∏ i, ξ i = τ → (∀ i, ((η i : Zb) : Qb) * ξ i = 1) →
  (∑ i ∈ Finset.range (2 * (M - 1) + 1), (-1 : ℚ_[l]) ^ i * LinearMap.trace ℚ_[l] _
      ((EtaleCohomologyTheory.W l).pull (sm (iq hM n u c τ) ξ 1) i * (EtaleCohomologyTheory.W l).pull (gm hM n u c τ (φ⁻¹ ^ r)) i)) *
    (((GaloisComparison.qq k P ^ r : ℕ) : ℚ_[l]) - 1) =
  (Nat.card {x : Fin (M + 1) → Zb ⧸ P // x ≠ 0 ∧ DworkFamily.dw (M + 1) cb τb x = 0 ∧
    ∀ i, x i ^ (GaloisComparison.qq k P ^ r) = Ideal.Quotient.mk P (η i) * x i} : ℚ_[l])

def FermatFibreRankVanishing (l : ℕ) [Fact l.Prime] {M : ℕ} (hM : 1 ≤ M) (n u : ℕ) (j : Qb →+* Ql l) : Prop :=
  Module.finrank (Ql l) (SymmetrisedEigenspaceAllRanks l (fA hM n u 1 0) j (DworkFamily.labelNat (M + 1) n u) n u (M - 1)) = n ∧
  ∀ r, r ≠ M - 1 → Ech l (fA hM n u 1 0) j (DworkFamily.labelNat (M + 1) n u) r = 0
def FibreScalingEigenbasis (l : ℕ) [Fact l.Prime] {M : ℕ} (hM : 1 ≤ M) (n u : ℕ) (j : Qb →+* Ql l) : Prop :=
  ∀ c : Qb, c ≠ 0 → ∃ b, IsScalingEigenbasis₂ l (fA hM n u c 0) j (DworkFamily.labelNat (M + 1) n u) n u (M - 1) b

section fields
variable (l : ℕ) [Fact l.Prime] {M : ℕ} (hM : 1 ≤ M) (n u : ℕ) (j : Qb →+* Ql l)
def DworkFibreIsRep : Prop := ∀ (k : Fld) (c τ : Qb), FiniteDimensional ℚ k → DworkFamily.K0 (M + 1) n u ≤ k → c ∈ k → τ ∈ k → c ≠ 0 →
  τ ^ (M + 1) ≠ c → IsRep (Gal k) ((SymmetrisedCharLattice.R l hM n u j) c τ)
def DworkFibreUnramified : Prop := ∀ (k : Fld) (c τ : Qb) (P : Ideal Zb) cb τb, FiniteDimensional ℚ k → DworkFamily.K0 (M + 1) n u ≤ k → c ∈ k →
  τ ∈ k → P.IsMaximal → (l : Zb) ∉ P → ((M + 1 : ℕ) : Zb) ∉ P → DworkFamily.Good (M + 1) P c τ cb τb → Unram k P ((SymmetrisedCharLattice.R l hM n u j) c τ)
def DworkFibreFrobenius : Prop := ∀ (k : Fld) (c τ : Qb) (P : Ideal Zb) cb τb (φ : G) (r : ℕ), FiniteDimensional ℚ k →
  DworkFamily.K0 (M + 1) n u ≤ k → c ∈ k → τ ∈ k → P.IsMaximal → (l : Zb) ∉ P → ((M + 1 : ℕ) : Zb) ∉ P →
  DworkFamily.Good (M + 1) P c τ cb τb → IsFrob k P φ → 0 < r → GaloisComparison.qq k P ^ r ≡ 1 [MOD M + 1] →
  (gen ((SymmetrisedCharLattice.R l hM n u j) c τ) (φ⁻¹ ^ r)).val.trace = (-1) ^ (M + 1 - 2) * j (DworkFamily.cnt (M + 1) n u P cb τb (GaloisComparison.qq k P ^ r))
def DworkFibreCrystalline : Prop := ∀ (k : Fld) (c τ : Qb) (P : Ideal Zb) cb τb, FiniteDimensional ℚ k → DworkFamily.K0 (M + 1) n u ≤ k → c ∈ k →
  τ ∈ k → P.IsMaximal → (l : Zb) ∈ P → ((M + 1 : ℕ) : Zb) ∉ P → DworkFamily.Good (M + 1) P c τ cb τb →
  TameTaylorWilesSystems.Box n (M + 1 - 2) k P ((SymmetrisedCharLattice.R l hM n u j) c τ)
def DworkFibrePolarised : Prop := ∀ (k : Fld) (c τ : Qb), FiniteDimensional ℚ k → DworkFamily.K0 (M + 1) n u ≤ k → PolarisedDeformation.CM (PolarisedDeformation.kp k) k →
  c ∈ PolarisedDeformation.kp k → τ ∈ PolarisedDeformation.kp k → c ≠ 0 → τ ^ (M + 1) ≠ c →
  (∀ s ∈ Gal (PolarisedDeformation.kp k), s ∉ Gal k → ∃ a, DworkFamily.MemPowersMod (M + 1) n u a ∧ DworkFamily.ActsOnRootsOfUnityByPow (M + 1) s (-a)) →
  PolarisedDeformation.IsPolarisedOnTraces₂ (M + 1 - 2) (PolarisedDeformation.kp k) k (eps l) (gen ((SymmetrisedCharLattice.R l hM n u j) c τ))
def DworkFibreRational : Prop := ∀ (k : Fld) (c τ : Qb), FiniteDimensional ℚ k → DworkFamily.K0 (M + 1) n u ≤ k → c ∈ k → τ ∈ k → c ≠ 0 →
  τ ^ (M + 1) ≠ c → ∀ g ∈ Gal k, ∀ f : ℕ, l ^ f ≡ 1 [MOD M + 1] →
    (red ((SymmetrisedCharLattice.R l hM n u j) c τ) g).val.trace ^ (l ^ f) = (red ((SymmetrisedCharLattice.R l hM n u j) c τ) g).val.trace
def DworkFibreFermat (J : DworkFamily.Jac l j) : Prop := ∀ (k : Fld) (c : Qb), FiniteDimensional ℚ k → DworkFamily.K0 (M + 1) n u ≤ k → c ∈ k → c ≠ 0 →
  ∃ (θ : G → (Ol l)ˣ) (b e : ZMod (M + 1)), DworkFamily.MemPowersMod (M + 1) n u (-b) ∧ IsUnit e ∧
    IsRep (Gal (k ⊔ AutomorphyLiftingStatement.cyc (M + 1))) (PolarisedDeformation.c1 θ) ∧
    (∀ γ : Qb, γ ^ (M + 1) = c → ∀ g ∈ Gal (k ⊔ AutomorphyLiftingStatement.cyc (M + 1)), ((θ g : Ol l) : Ql l) =
      ((J.th (M + 1) (M + 1) (fun i => DworkFamily.lab (M + 1) n u (i.val : ZMod (M + 1)) + b) g : Ol l) : Ql l) *
        j (g γ / γ) ^ e.val) ∧
    ∀ σ : Fin n → G, (∀ i, σ i ∈ Gal k ∧ DworkFamily.ActsOnRootsOfUnityByPow (M + 1) (σ i) ((u : ZMod (M + 1)) ^ i.val)) →
      ∃ W : AutomorphyLiftingStatement.Rep n (Ol l), TensorProductLifting.IsInd k (k ⊔ AutomorphyLiftingStatement.cyc (M + 1)) σ θ W ∧ Iso (Gal k) W ((SymmetrisedCharLattice.R l hM n u j) c 0)
def DworkFibreScaling : Prop := ∀ (k : Fld) (c τ lam : Qb), FiniteDimensional ℚ k → DworkFamily.K0 (M + 1) n u ≤ k → c ∈ k → τ ∈ k → lam ∈ k →
  lam ≠ 0 → Iso (Gal k) ((SymmetrisedCharLattice.R l hM n u j) c τ) ((SymmetrisedCharLattice.R l hM n u j) (c * lam ^ (M + 1)) (τ * lam))
def DworkZeroFibreMultiplicative : Prop := ∀ σ σ' (z z' : Qb), σ ∈ Gal (DworkFamily.K0 (M + 1) n u) → σ' ∈ Gal (DworkFamily.K0 (M + 1) n u) → z ^ (M + 1) = 1 →
  z' ^ (M + 1) = 1 → (SymmetrisedCharLattice.V0 l hM n u j) (σ * σ') (z * σ z') = (SymmetrisedCharLattice.V0 l hM n u j) σ z * (SymmetrisedCharLattice.V0 l hM n u j) σ' z'
def DworkZeroFibreAgreesWithRep : Prop := ∀ σ ∈ Gal (DworkFamily.K0 (M + 1) n u), (SymmetrisedCharLattice.V0 l hM n u j) σ 1 = (SymmetrisedCharLattice.R l hM n u j) 1 0 σ
def DworkZeroFibreTwistIso : Prop := ∀ (k : Fld) (c γ : Qb), FiniteDimensional ℚ k → DworkFamily.K0 (M + 1) n u ≤ k → c ∈ k → γ ^ (M + 1) = c → c ≠ 0 →
  Iso (Gal k) (fun σ => (SymmetrisedCharLattice.V0 l hM n u j) σ (γ / σ γ)) ((SymmetrisedCharLattice.R l hM n u j) c 0)
def DworkZeroFibreScalingDiagonal : Prop := ∃ e : ZMod (M + 1), IsUnit e ∧ ∀ z : Qb, z ^ (M + 1) = 1 →
  (DworkFamily.gn ((SymmetrisedCharLattice.V0 l hM n u j) 1 z)).val = Matrix.diagonal fun i : Fin n => j z ^ (e * (u : ZMod (M + 1)) ^ i.val).val
end fields
end T
end DworkFamily.DworkGeometryAllRanks
end
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement
open scoped Classical
noncomputable section
namespace DworkFamily.DworkGeometryAllRanks
namespace EigenProjectorAlgebra
open SymmetrisedCharLattice

section sys
variable {l : ℕ} [Fact l.Prime] {M n u : ℕ} {W : Type} [AddCommGroup W] [Module (Ql l) W]
  {L : Submodule (Ol l) W} {D : (Fin (M + 1) → Qb) → (W →ₗ[Ql l] W)} {P : ZMod (M + 1) → (W →ₗ[Ql l] W)}
  (j : Qb →+* Ql l) (hs : Sys l n u L D P)
include hs

theorem symmetrisedLattice_fg₂ : (SymmetrisedEigenlattice₂ l j n u L D P).FG := by
  have e : SymmetrisedEigenlattice₂ l j n u L D P = ((L.map ((CharacterProjector₂ l j (DworkFamily.labelNat (M + 1) n u) D).restrictScalars (Ol l))).map
      ((SumOverPowersAllRanks l n u P).restrictScalars (Ol l))) := by
    have hEE := fun x => LinearMap.congr_fun (characterProjector_idempotent j (DworkFamily.labelNat (M + 1) n u) hs.Dm) x
    simp only [LinearMap.comp_apply] at hEE
    ext v
    rw [mem_symmetrisedLattice_iff₂ j hs]
    constructor
    · rintro ⟨w, hw, hE, rfl⟩
      exact ⟨w, ⟨w, hw, hE⟩, rfl⟩
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨_, eigenProjector_mem_lattice_allRanks j hs _ hx, hEE x, rfl⟩
  rw [e]
  exact (hs.fg.map _).map _

omit hs j in
theorem tors_free (K : Submodule (Ol l) W) : Submodule.torsion (Ol l) K = ⊥ := by
  refine eq_bot_iff.2 fun x hx => ?_
  obtain ⟨a, ha⟩ := (Submodule.mem_torsion_iff x).1 hx
  have h1 : ((a : Ol l) : Ql l) • (x : W) = 0 := congrArg Subtype.val ha
  have h2 : ((a : Ol l) : Ql l) ≠ 0 := fun e =>
    nonZeroDivisors.ne_zero a.2 (Subtype.ext e)
  exact Subtype.ext ((smul_eq_zero.1 h1).resolve_left h2)

theorem symmetrisedLattice_basis_linearIndependent_span₂ {m : ℕ} (b : Module.Basis (Fin m) (Ol l) (SymmetrisedEigenlattice₂ l j n u L D P)) :
    LinearIndependent (Ql l) (fun i => (b i : W)) ∧
      Submodule.span (Ql l) (Set.range fun i => (b i : W)) = SymmetrisedEigenspace₂ l j n u D P := by
  refine ⟨?_, le_antisymm ?_ ?_⟩
  · have h1 : LinearIndependent (Ol l) (fun i => (b i : W)) :=
      b.linearIndependent.map' (SymmetrisedEigenlattice₂ l j n u L D P).subtype (Submodule.ker_subtype _)
    exact (LinearIndependent.iff_fractionRing (Ol l) (Ql l)).1 h1
  · refine Submodule.span_le.2 ?_
    rintro _ ⟨i, rfl⟩
    exact (b i).2.2
  · rintro _ ⟨y, rfl⟩
    set B := Submodule.span (Ql l) (Set.range fun i => (b i : W)) with hB
    have hL : ∀ x ∈ L, (SumOverPowersAllRanks l n u P ∘ₗ CharacterProjector₂ l j (DworkFamily.labelNat (M + 1) n u) D) x ∈ B := fun x hx => by
      have hEE := LinearMap.congr_fun (characterProjector_idempotent j (DworkFamily.labelNat (M + 1) n u) hs.Dm) x
      rw [LinearMap.comp_apply] at hEE
      have h1 : (SumOverPowersAllRanks l n u P ∘ₗ CharacterProjector₂ l j (DworkFamily.labelNat (M + 1) n u) D) x ∈ SymmetrisedEigenlattice₂ l j n u L D P :=
        (mem_symmetrisedLattice_iff₂ j hs _).2 ⟨_, eigenProjector_mem_lattice_allRanks j hs _ hx, hEE, rfl⟩
      have h2 := b.linearCombination_repr ⟨_, h1⟩
      have h3 := congrArg Subtype.val h2
      simp only [] at h3
      rw [← h3, Finsupp.linearCombination_apply, Finsupp.sum, Submodule.coe_sum]
      refine B.sum_mem fun i _ => ?_
      exact B.smul_mem ((b.repr ⟨_, h1⟩ i : Ol l) : Ql l) (Submodule.subset_span ⟨i, rfl⟩)
    have hT : (⊤ : Submodule (Ql l) W) ≤ B.comap (SumOverPowersAllRanks l n u P ∘ₗ CharacterProjector₂ l j (DworkFamily.labelNat (M + 1) n u) D) := by
      rw [← hs.span]
      exact Submodule.span_le.2 fun x hx => hL x hx
    exact hT Submodule.mem_top

theorem nonempty_basis_symmetrisedLattice : Nonempty (Module.Basis (Fin (Module.finrank (Ql l) (SymmetrisedEigenspace₂ l j n u D P))) (Ol l) (SymmetrisedEigenlattice₂ l j n u L D P)) := by
  have : Module.Finite (Ol l) (SymmetrisedEigenlattice₂ l j n u L D P) := Module.Finite.iff_fg.2 (symmetrisedLattice_fg₂ j hs)
  have : Module.Flat (Ol l) (SymmetrisedEigenlattice₂ l j n u L D P) :=
    Module.Flat.flat_iff_torsion_eq_bot_of_isBezout.2 (tors_free _)
  have : Module.Free (Ol l) (SymmetrisedEigenlattice₂ l j n u L D P) := Module.free_of_flat_of_isLocalRing
  let b0 := (Module.Free.chooseBasis (Ol l) (SymmetrisedEigenlattice₂ l j n u L D P)).reindex
    (Fintype.equivFin (Module.Free.ChooseBasisIndex (Ol l) (SymmetrisedEigenlattice₂ l j n u L D P)))
  obtain ⟨h1, h2⟩ := symmetrisedLattice_basis_linearIndependent_span₂ j hs b0
  have h3 := finrank_span_eq_card h1
  rw [h2, Fintype.card_fin] at h3
  exact ⟨b0.reindex (finCongr h3.symm)⟩
end sys
end EigenProjectorAlgebra

open SymmetrisedCharLattice EigenProjectorAlgebra in
theorem eigenProjectorBasicFacts_holds₂ : T.EigenProjectorBasicFacts := by
  intro l _ M n u W _ _ L D P j hs E S
  exact ⟨characterProjector_idempotent j _ hs.Dm, fun v hv => eigenProjector_mem_lattice_allRanks j hs _ hv, fun ξ hξ => action_comp_characterProjector j _ hs.Dm hξ, fun v hv => characterProjector_symmetrise j hs hv,
    fun v => mem_symmetrisedLattice_iff₂ j hs v⟩

open SymmetrisedCharLattice EigenProjectorAlgebra in
theorem symmetrisedLatticeFree_holds₂ : T.SymmetrisedLatticeFree := by
  intro l _ M n u W _ _ L D P j hs
  exact ⟨nonempty_basis_symmetrisedLattice j hs, fun b => symmetrisedLattice_basis_linearIndependent_span₂ j hs b⟩

end DworkFamily.DworkGeometryAllRanks

end
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement
open scoped Classical
noncomputable section
namespace DworkFamily.DworkGeometryAllRanks
namespace FermatEigenspaceRank
open SymmetrisedCharLattice

section ar
variable {M n u : ℕ}

def fk (x : ZMod (M + 1)) : Fin (M + 1) := ⟨x.val, ZMod.val_lt x⟩
theorem natCast_val_fk (x : ZMod (M + 1)) : (((fk x).val : ℕ) : ZMod (M + 1)) = x := ZMod.natCast_zmod_val x

theorem sum_fin (f : ZMod (M + 1) → ZMod (M + 1)) :
    ∑ k : Fin (M + 1), f ((k.val : ℕ) : ZMod (M + 1)) = ∑ x, f x := by
  refine Fintype.sum_equiv (ZMod.finEquiv (M + 1)).toEquiv _ _ fun k => ?_
  show _ = f (ZMod.finEquiv (M + 1) k)
  rw [finEquiv_eq_natCast_val]

theorem sum_self (h : Odd (M + 1)) : ∑ x : ZMod (M + 1), x = 0 := by
  have e : ∑ x : ZMod (M + 1), x = - ∑ x : ZMod (M + 1), x := by
    rw [← Finset.sum_neg_distrib]
    exact Fintype.sum_equiv (Equiv.neg _) _ _ fun x => by simp
  obtain ⟨t, ht⟩ := h
  set s := ∑ x : ZMod (M + 1), x
  have h2 : 2 * s = 0 := by linear_combination e
  have hN : ((2 * t + 1 : ℕ) : ZMod (M + 1)) = 0 := by rw [← ht]; exact ZMod.natCast_self _
  push_cast at hN
  linear_combination s * hN - (t : ZMod (M + 1)) * h2

theorem label_eq_sub_ite₃ (x : ZMod (M + 1)) :
    DworkFamily.lab (M + 1) n u x = x - if DworkFamily.MemPowersMod (M + 1) n u x then x else 0 := by
  unfold DworkFamily.lab
  by_cases h0 : x = 0 <;> by_cases h1 : DworkFamily.MemPowersMod (M + 1) n u x <;> simp [h0, h1]

theorem pow_inj (hP : DworkFamily.IsDworkParameterAnyRank (M + 1) n u) : Set.InjOn (fun i => (u : ZMod (M + 1)) ^ i) (Finset.range n : Set ℕ) := by
  intro a ha b hb e
  refine pow_injOn_Iio_orderOf (x := (u : ZMod (M + 1))) ?_ ?_ e
  · simpa [hP.ord] using ha
  · simpa [hP.ord] using hb

theorem sum_A (hP : DworkFamily.IsDworkParameterAnyRank (M + 1) n u) :
    ∑ x : ZMod (M + 1), (if DworkFamily.MemPowersMod (M + 1) n u x then x else 0) = 0 := by
  have hf : (Finset.univ.filter fun x : ZMod (M + 1) => DworkFamily.MemPowersMod (M + 1) n u x) =
      (Finset.range n).image fun i => (u : ZMod (M + 1)) ^ i := by
    ext x
    rw [Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨-, i, h, rfl⟩
      exact ⟨i, Finset.mem_range.2 h, rfl⟩
    · rintro ⟨i, h, rfl⟩
      exact ⟨Finset.mem_univ _, i, Finset.mem_range.1 h, rfl⟩
  rw [← Finset.sum_filter, hf, Finset.sum_image (pow_inj hP)]
  have hn : 1 < n := hP.np.one_lt
  have e1 : (u : ZMod (M + 1)) ^ n = 1 := by rw [← hP.ord]; exact pow_orderOf_eq_one _
  have g := geom_sum_mul (u : ZMod (M + 1)) n
  rw [e1, sub_self] at g
  have hu : IsUnit ((u : ZMod (M + 1)) - 1) := by
    have := hP.unit1.neg
    rwa [neg_sub] at this
  exact hu.mul_left_eq_zero.1 g

abbrev ab (M n u : ℕ) (b : ZMod (M + 1)) : Fin (M + 1) → ZMod (M + 1) :=
  fun k => DworkFamily.lab (M + 1) n u ((k.val : ℕ) : ZMod (M + 1)) + b

theorem sum_ab (hP : DworkFamily.IsDworkParameterAnyRank (M + 1) n u) (b : ZMod (M + 1)) : ∑ k, ab M n u b k = 0 := by
  rw [Finset.sum_add_distrib, sum_fin (DworkFamily.lab (M + 1) n u)]
  simp only [label_eq_sub_ite₃, Finset.sum_sub_distrib, sum_self hP.odd, sum_A hP]
  simp

theorem ab_zero (b : ZMod (M + 1)) : ab M n u b 0 = b := by
  simp [DworkFamily.lab]

theorem ne_zero_of_memPowersMod_of_parX (hP : DworkFamily.IsDworkParameterAnyRank (M + 1) n u) {b : ZMod (M + 1)} (h : DworkFamily.MemPowersMod (M + 1) n u b) : b ≠ 0 := by
  have : Fact (1 < M + 1) := ⟨by have := hP.three; omega⟩
  obtain ⟨i, _, rfl⟩ := h
  exact ((EigenProjectorAlgebra.u_unit hP).pow i).ne_zero

theorem ab_ne (hP : DworkFamily.IsDworkParameterAnyRank (M + 1) n u) (b : ZMod (M + 1)) : ∃ k, ab M n u b k ≠ 0 := by
  by_cases hb : b = 0
  · obtain ⟨κ, h0, h1⟩ := EigenProjectorAlgebra.exists_k hP
    refine ⟨fk κ, ?_⟩
    simp only [ab, natCast_val_fk, hb, add_zero, DworkFamily.lab]
    rw [if_neg (by tauto)]
    exact h0
  · exact ⟨0, by rwa [ab_zero]⟩

theorem ab_all (hP : DworkFamily.IsDworkParameterAnyRank (M + 1) n u) {b : ZMod (M + 1)} (hb : DworkFamily.MemPowersMod (M + 1) n u (-b)) (k : Fin (M + 1)) :
    ab M n u b k ≠ 0 := by
  have hb0 : b ≠ 0 := fun e => ne_zero_of_memPowersMod_of_parX hP hb (by simp [e])
  simp only [ab, DworkFamily.lab]
  split_ifs with h
  · simpa using hb0
  · intro e
    rw [add_eq_zero_iff_eq_neg] at e
    exact h (Or.inr (e ▸ hb))

theorem ab_ex {b : ZMod (M + 1)} (hb : ¬ DworkFamily.MemPowersMod (M + 1) n u (-b)) : ∃ k, ab M n u b k = 0 := by
  by_cases h0 : b = 0
  · exact ⟨0, by rw [ab_zero, h0]⟩
  · refine ⟨fk (-b), ?_⟩
    simp only [ab, natCast_val_fk, DworkFamily.lab]
    rw [if_neg (by simp [h0, hb])]
    simp

theorem pow_val_add_of_pow_eq_one₅ {K : Type*} [Monoid K] {y : K} (h : y ^ (M + 1) = 1) (x x' : ZMod (M + 1)) :
    y ^ (x + x').val = y ^ x.val * y ^ x'.val := by
  rw [ZMod.val_add, ← pow_eq_pow_mod _ h, pow_add]

theorem pow_val_neg_mul_pow_val₂ {K : Type*} [Monoid K] {y : K} (h : y ^ (M + 1) = 1) (x : ZMod (M + 1)) :
    y ^ (-x).val * y ^ x.val = 1 := by
  rw [← pow_val_add_of_pow_eq_one₅ h, neg_add_cancel, ZMod.val_zero, pow_zero]

theorem prod_ab {l : ℕ} [Fact l.Prime] (j : Qb →+* Ql l) {ξ : Fin (M + 1) → Qb} (hξ : ∀ k, ξ k ^ (M + 1) = 1)
    (b : ZMod (M + 1)) : ∏ k, j (ξ k) ^ (ab M n u b k).val =
      diagonalCharValue l j (DworkFamily.labelNat (M + 1) n u) ξ * j (∏ k, ξ k) ^ b.val := by
  have hj : ∀ k, j (ξ k) ^ (M + 1) = 1 := fun k => by rw [← map_pow, hξ, map_one]
  have : ∀ k, j (ξ k) ^ (ab M n u b k).val = j (ξ k) ^ DworkFamily.labelNat (M + 1) n u k * j (ξ k) ^ b.val :=
    fun k => pow_val_add_of_pow_eq_one₅ (hj k) _ _
  rw [Finset.prod_congr rfl fun k _ => this k, Finset.prod_mul_distrib, map_prod, Finset.prod_pow]
  rfl
end ar

section proj
variable {l : ℕ} [Fact l.Prime] {M : ℕ} {W : Type} [AddCommGroup W] [Module (Ql l) W] (j : Qb →+* Ql l)
  (Z : Qb → (W →ₗ[Ql l] W))

def pj (b : ZMod (M + 1)) : W →ₗ[Ql l] W :=
  ((M + 1 : ℕ) : Ql l)⁻¹ • ∑ z ∈ Polynomial.nthRootsFinset (M + 1) (1 : Qb), (j z ^ b.val) • Z z

theorem scalingProjector_apply (b : ZMod (M + 1)) (x : W) : pj j Z b x =
    ((M + 1 : ℕ) : Ql l)⁻¹ • ∑ z ∈ Polynomial.nthRootsFinset (M + 1) (1 : Qb), (j z ^ b.val) • Z z x := by
  simp [pj, LinearMap.sum_apply]

theorem N_ne : ((M + 1 : ℕ) : Ql l) ≠ 0 := Nat.cast_ne_zero.2 (Nat.succ_ne_zero _)

theorem sum_chr {y : Ql l} (h : y ^ (M + 1) = 1) (h1 : y ≠ 1) : ∑ b : ZMod (M + 1), y ^ b.val = 0 := by
  have e : ∑ b : ZMod (M + 1), y ^ b.val = ∑ i ∈ Finset.range (M + 1), y ^ i :=
    Fin.sum_univ_eq_sum_range (fun i => y ^ i) (M + 1)
  rw [e]
  have g := geom_sum_mul y (M + 1)
  rw [h, sub_self] at g
  exact (mul_eq_zero.1 g).resolve_right (sub_ne_zero.2 h1)

theorem sum_scalingProjector (h1 : Z 1 = LinearMap.id) (x : W) : ∑ b : ZMod (M + 1), pj j Z b x = x := by
  simp only [scalingProjector_apply]
  rw [← Finset.smul_sum, Finset.sum_comm]
  simp only [← Finset.sum_smul]
  rw [Finset.sum_eq_single 1]
  · have hN := N_ne (l := l) (M := M)
    push_cast at hN
    simp [h1, ZMod.card, smul_smul]
    rw [inv_mul_cancel₀ hN, one_smul]
  · intro z hz hz1
    rw [sum_chr (by rw [← map_pow, EigenProjectorAlgebra.T_mem.1 hz, map_one]) (fun e => hz1 (j.injective (by rw [e, map_one]))), zero_smul]
  · intro h
    exact absurd (EigenProjectorAlgebra.T_mem.2 (one_pow _)) h

theorem scaling_apply_scalingProjector (hm : ∀ z z' : Qb, z ^ (M + 1) = 1 → z' ^ (M + 1) = 1 → Z (z * z') = Z z ∘ₗ Z z') (b : ZMod (M + 1))
    {z' : Qb} (hz : z' ^ (M + 1) = 1) (x : W) : Z z' (pj j Z b x) = (j z' ^ b.val)⁻¹ • pj j Z b x := by
  have h0 : z' ≠ 0 := fun e => by simp [e] at hz
  have hj0 : j z' ^ b.val ≠ 0 := pow_ne_zero _ ((map_ne_zero j).2 h0)
  rw [scalingProjector_apply, map_smul, map_sum, smul_comm]
  congr 1
  rw [Finset.smul_sum]
  refine Finset.sum_nbij' (fun z => z' * z) (fun z => z'⁻¹ * z) ?_ ?_ ?_ ?_ ?_
  · exact fun z h => EigenProjectorAlgebra.T_mem.2 (by rw [mul_pow, hz, EigenProjectorAlgebra.T_mem.1 h, one_mul])
  · exact fun z h => EigenProjectorAlgebra.T_mem.2 (by rw [mul_pow, inv_pow, hz, EigenProjectorAlgebra.T_mem.1 h, inv_one, one_mul])
  · intro z _; simp [h0]
  · intro z _; simp [h0]
  · intro z hz'
    rw [map_smul, hm z' z hz (EigenProjectorAlgebra.T_mem.1 hz'), LinearMap.comp_apply, smul_smul, map_mul, mul_pow, ← mul_assoc,
      inv_mul_cancel₀ hj0, one_mul]
end proj

section core
variable {l : ℕ} [Fact l.Prime] {M n u : ℕ} {W : Type} [AddCommGroup W] [Module (Ql l) W]
  {L : Submodule (Ol l) W} {D : (Fin (M + 1) → Qb) → (W →ₗ[Ql l] W)} {P : ZMod (M + 1) → (W →ₗ[Ql l] W)}
  (j : Qb →+* Ql l) (hs : Sys l n u L D P) {Z : Qb → (W →ₗ[Ql l] W)}
  (hN : ∀ z : Qb, z ^ (M + 1) = 1 → Nrm l n u D P 1 (Z z)) (h1 : Z 1 = LinearMap.id)
  (hm : ∀ z z' : Qb, z ^ (M + 1) = 1 → z' ^ (M + 1) = 1 → Z (z * z') = Z z ∘ₗ Z z')
  {Lz : ZMod (M + 1) → Submodule (Ql l) W}
  (a2 : ∀ b v, CharacterProjector₂ l j (DworkFamily.labelNat (M + 1) n u) D v = v →
    (∀ z : Qb, z ^ (M + 1) = 1 → Z z v = (j z ^ b.val)⁻¹ • v) → v ∈ Lz b)

include hs in
theorem comm_characterProjector {G : W →ₗ[Ql l] W} (hG : Nrm l n u D P 1 G) (a : Fin (M + 1) → ℕ) :
    G ∘ₗ CharacterProjector₂ l j a D = CharacterProjector₂ l j a D ∘ₗ G := by
  have : Fact (1 < M + 1) := ⟨by have := hs.par.three; omega⟩
  rw [EigenProjectorAlgebra.eigenProjector_eq_sum, LinearMap.comp_smul, LinearMap.smul_comp, EigenProjectorAlgebra.comp_sum', EigenProjectorAlgebra.sum_comp']
  congr 1
  refine Finset.sum_congr rfl fun ξ hξ => ?_
  rw [LinearMap.smul_comp, LinearMap.comp_smul, hG.2 ξ (EigenProjectorAlgebra.mem_HF.1 hξ)]
  simp [ZMod.val_one]

include hs hN a2 hm in
theorem scalingProjector_mem_eigenspace {x : W} (hx : CharacterProjector₂ l j (DworkFamily.labelNat (M + 1) n u) D x = x) (b : ZMod (M + 1)) : pj j Z b x ∈ Lz b := by
  refine a2 b _ ?_ fun z hz => scaling_apply_scalingProjector j Z hm b hz x
  have : ∀ z : Qb, z ^ (M + 1) = 1 → ∀ v, CharacterProjector₂ l j (DworkFamily.labelNat (M + 1) n u) D (Z z v) = Z z (CharacterProjector₂ l j (DworkFamily.labelNat (M + 1) n u) D v) :=
    fun z hz v => (LinearMap.congr_fun (comm_characterProjector j hs (hN z hz) _) v).symm
  rw [scalingProjector_apply, map_smul, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun z hz => ?_
  rw [map_smul, this z (EigenProjectorAlgebra.T_mem.1 hz), hx]

include hs hN h1 hm a2 in
theorem vanish (a0 : ∀ b, Lz b = ⊥) : CharacterProjector₂ l j (DworkFamily.labelNat (M + 1) n u) D = 0 := by
  obtain ⟨e1, -⟩ := eigenProjectorBasicFacts_holds₂ l j hs
  refine LinearMap.ext fun y => ?_
  have hx : CharacterProjector₂ l j (DworkFamily.labelNat (M + 1) n u) D (CharacterProjector₂ l j (DworkFamily.labelNat (M + 1) n u) D y) = CharacterProjector₂ l j (DworkFamily.labelNat (M + 1) n u) D y :=
    LinearMap.congr_fun e1 y
  rw [LinearMap.zero_apply, ← sum_scalingProjector j Z h1 (CharacterProjector₂ l j (DworkFamily.labelNat (M + 1) n u) D y)]
  refine Finset.sum_eq_zero fun b _ => ?_
  have := scalingProjector_mem_eigenspace j hs hN hm a2 hx b
  rwa [a0 b, Submodule.mem_bot] at this

include hs hN h1 hm a2 in
theorem core (a1 : ∀ b, ∀ v ∈ Lz b, CharacterProjector₂ l j (DworkFamily.labelNat (M + 1) n u) D v = v ∧
      ∀ z : Qb, z ^ (M + 1) = 1 → Z z v = (j z ^ b.val)⁻¹ • v)
    (a3 : ∀ b, DworkFamily.MemPowersMod (M + 1) n u (-b) → Module.finrank (Ql l) (Lz b) = 1)
    (a4 : ∀ b, ¬ DworkFamily.MemPowersMod (M + 1) n u (-b) → Lz b = ⊥) :
    Module.finrank (Ql l) (SymmetrisedEigenspace₂ l j n u D P) = n ∧
    ∀ m < n, ∃ v ∈ SymmetrisedEigenspace₂ l j n u D P, v ≠ 0 ∧ ∀ z : Qb, z ^ (M + 1) = 1 →
      Z z v = (j z ^ (((u : ZMod (M + 1)) ^ m).val)) • v := by
  have hP := hs.par
  obtain ⟨e1, -, -, e4, -⟩ := eigenProjectorBasicFacts_holds₂ l j hs
  set E := CharacterProjector₂ l j (DworkFamily.labelNat (M + 1) n u) D with hE
  set S := SumOverPowersAllRanks l n u P with hS
  have hv : ∀ m : Fin n, ∃ v ∈ Lz (-(u : ZMod (M + 1)) ^ m.val), v ≠ 0 ∧
      ∀ w ∈ Lz (-(u : ZMod (M + 1)) ^ m.val), ∃ c : Ql l, c • v = w := by
    intro m
    obtain ⟨v, h0, hv⟩ := finrank_eq_one_iff'.1 (a3 (-(u : ZMod (M + 1)) ^ m.val) ⟨m.val, m.2, by simp⟩)
    refine ⟨v, v.2, fun e => h0 (Subtype.ext e), fun w hw => ?_⟩
    obtain ⟨c, hc⟩ := hv ⟨w, hw⟩
    exact ⟨c, congrArg Subtype.val hc⟩
  choose v vL v0 vs using hv
  obtain ⟨ζ, hζ⟩ := EigenProjectorAlgebra.prim M
  have hζ1 : ζ ^ (M + 1) = 1 := hζ.pow_eq_one
  have hω : IsPrimitiveRoot (j ζ) (M + 1) := hζ.map_of_injective j.injective
  have li : LinearIndependent (Ql l) v := by
    refine Module.End.eigenvectors_linearIndependent' (Z ζ)
      (fun m : Fin n => (j ζ ^ (-(u : ZMod (M + 1)) ^ m.val).val)⁻¹) ?_ v fun m => ?_
    · intro m m' e
      have e2 := hω.pow_inj (ZMod.val_lt _) (ZMod.val_lt _) (inv_injective e)
      have e3 := neg_injective (ZMod.val_injective _ e2)
      exact Fin.ext (pow_inj hP (Finset.mem_coe.2 (Finset.mem_range.2 m.2)) (Finset.mem_coe.2 (Finset.mem_range.2 m'.2)) e3)
    · exact Module.End.hasEigenvector_iff.2 ⟨Module.End.mem_eigenspace_iff.2 ((a1 _ _ (vL m)).2 ζ hζ1), v0 m⟩
  have fixv : ∀ m, E (v m) = v m := fun m => (a1 _ _ (vL m)).1
  have sp : ∀ x, E x = x → x ∈ Submodule.span (Ql l) (Set.range v) := by
    intro x hx
    rw [← sum_scalingProjector j Z h1 x]
    refine Submodule.sum_mem _ fun b _ => ?_
    have hb := scalingProjector_mem_eigenspace j hs hN hm a2 hx b
    by_cases hA : DworkFamily.MemPowersMod (M + 1) n u (-b)
    · obtain ⟨i, hi, e⟩ := hA
      have e' : b = -(u : ZMod (M + 1)) ^ (⟨i, hi⟩ : Fin n).val := by rw [← e, neg_neg]
      rw [e'] at hb ⊢
      obtain ⟨c, hc⟩ := vs _ _ hb
      rw [← hc]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)
    · rw [a4 b hA, Submodule.mem_bot] at hb
      rw [hb]
      exact Submodule.zero_mem _
  have liS : LinearIndependent (Ql l) (S ∘ v) := by
    refine LinearIndependent.of_comp E ?_
    have : (E ∘ S ∘ v) = v := funext fun m => e4 _ (fixv m)
    rw [show (⇑E ∘ ⇑S ∘ v) = v from this]
    exact li
  have eq : SymmetrisedEigenspace₂ l j n u D P = Submodule.span (Ql l) (Set.range (S ∘ v)) := by
    apply le_antisymm
    · rintro _ ⟨y, rfl⟩
      have hy : E y ∈ Submodule.span (Ql l) (Set.range v) := sp _ (LinearMap.congr_fun e1 y)
      rw [Set.range_comp, ← Submodule.map_span]
      exact ⟨_, hy, rfl⟩
    · rw [Submodule.span_le]
      rintro _ ⟨m, rfl⟩
      exact ⟨v m, by show S (E (v m)) = S (v m); rw [fixv m]⟩
  refine ⟨by rw [eq, finrank_span_eq_card liS, Fintype.card_fin], fun m hmn => ?_⟩
  refine ⟨S (v ⟨m, hmn⟩), by rw [eq]; exact Submodule.subset_span ⟨_, rfl⟩, liS.ne_zero (⟨m, hmn⟩ : Fin n), fun z hz => ?_⟩
  have cs : ∀ w, Z z (S w) = S (Z z w) := by
    intro w
    simp only [hS, SumOverPowersAllRanks, LinearMap.sum_apply, map_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    exact LinearMap.congr_fun ((hN z hz).1 _ ⟨i, Finset.mem_range.1 hi, rfl⟩) w
  have hjz : j z ^ (M + 1) = 1 := by rw [← map_pow, hz, map_one]
  rw [cs, (a1 _ _ (vL ⟨m, hmn⟩)).2 z hz, map_smul]
  congr 1
  exact inv_eq_of_mul_eq_one_right (pow_val_neg_mul_pow_val₂ hjz _)
end core
end FermatEigenspaceRank
end DworkFamily.DworkGeometryAllRanks
end
end
