import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalGlobalTorsion.Statements
import Gln.Functoriality.SmallRank.HeckeAlgebras.TaylorWilesSystems.Lemmas
import Gln.Functoriality.SmallRank.GaloisRepresentations.ConjugateSelfDual.FromSplitPrimes
import Gln.Functoriality.SmallRank.NumberFields.Towers.CMFields
import Gln.Functoriality.SmallRank.GaloisRepresentations.ConjugateSelfDual.UnramifiedCMExtension
import Gln.Functoriality.SmallRank.LinearAlgebra.CharacteristicPolynomial.TracesOfPowers
import Gln.Functoriality.SmallRank.GaloisRepresentations.AutomorphyLifting.DoubleCosetCount
import Gln.Functoriality.SmallRank.HeckeAlgebras.CongruenceInterpolation.RankOneIdempotentLifting
import Gln.Functoriality.SmallRank.ClassFieldTheory.ArtinMap.ReciprocityStatements
import Gln.Functoriality.SmallRank.GaloisRepresentations.WeilDeligne.LocalParameters
import Gln.Functoriality.SmallRank.EtaleCohomology.Lefschetz.ArithmeticFrobenius
section

open CharactersWithLocalConditions LocalLiftingRing IsLocalRing Polynomial NumberField
open AutomorphyLiftingStatement hiding Pl
open scoped Matrix Classical
open UnitaryLift (cP)
open TameTaylorWilesSystems (Pl Fv)

noncomputable section
namespace LocalGlobalTorsion.T.GeometricFrobeniusDensity
variable {F : Fld} [NumberField F] [IsCMField F]
theorem ne_of_spl {w : Pl F} {P : Ideal Zb} (o : TameTaylorWilesSystems.Ov w P) (h : PolarisedDeformation.Spl F P) : cP (E := F) w ≠ w := by
  have hP := o.1
  have e : (PolarisedDeformation.pt F P hP).v = w := IsDedekindDomain.HeightOneSpectrum.ext o.2
  have := (PolarisedDeformation.ke.spl_iff F P hP).1 h
  rw [e] at this
  intro c
  apply this
  rw [UnitarySimilitudeShimura.ImaginaryQuadraticFields₂.cv_eq_cPl_apply]
  exact c
theorem dens (hcm : PolarisedDeformation.CM (PolarisedDeformation.kp F) F) (S : Finset (Pl F)) :
    (Gal F : Set G) ⊆ closure {g | ∃ (w : Pl F) (P : Ideal Zb) (φ : G), w ∉ S ∧ cP (E := F) w ≠ w ∧ TameTaylorWilesSystems.Ov w P ∧
      IsFrob F P φ ∧ g = φ⁻¹} := by
  obtain ⟨B, hB⟩ := UnitarySimilitudeShimura.FromSplitPrimes.off_of_finite (k := F) (S := (S : Set (Pl F))) S.finite_toSet
  refine TameTaylorWilesSystems.TaylorWilesLevels.splitDense (PolarisedDeformation.kp F) F ∅ B _ hcm isClosed_closure fun w P φ hw hP hO hφ => subset_closure ?_
  refine ⟨w, P, φ, fun hs => ?_, ne_of_spl hP (hw P hP).2, hP, hφ, rfl⟩
  refine hB P hP.1 hO ?_
  have e : (UnitarySimilitudeShimura.FromSplitPrimes.pk F P hP.1).v = w := IsDedekindDomain.HeightOneSpectrum.ext hP.2
  rw [e]
  exact hs
end LocalGlobalTorsion.T.GeometricFrobeniusDensity
end
end
section

open CharactersWithLocalConditions LocalLiftingRing IsLocalRing Polynomial NumberField
open AutomorphyLiftingStatement hiding Pl
open scoped Matrix Classical
open UnitaryLift (cP)
open TameTaylorWilesSystems (Pl Fv)

noncomputable section
namespace LocalGlobalTorsion.T.TwistedTraceFamily
variable {F : Fld} [NumberField F]

theorem Nin_le_Gal (S : Set (Pl F)) : Nin F S ≤ Gal F := by
  refine (Subgroup.closure_le _).2 ?_
  rintro n ⟨w, -, P, -, h⟩
  exact h.2

theorem gen_mem {S : Set (Pl F)} {w : Pl F} (hw : w ∈ S) {P : Ideal Zb} (hP : TameTaylorWilesSystems.Ov w P) {n : G}
    (hn : n ∈ Ine P ⊓ Gal F) : n ∈ Nin F S :=
  Subgroup.subset_closure ⟨w, hw, P, hP, hn⟩

theorem conj_mem_Nin (hg : GalP) (S : Set (Pl F)) : ∀ g ∈ Gal F, ∀ n ∈ Nin F S, g * n * g⁻¹ ∈ Nin F S := by
  intro g hg' n hn
  induction hn using Subgroup.closure_induction with
  | mem x hx =>
    obtain ⟨w, hw, P, hP, hx⟩ := hx
    obtain ⟨h1, h2⟩ := hg F g w P hg' hP
    exact gen_mem hw h1 (h2 x hx)
  | one => simp
  | mul x y _ _ ihx ihy =>
    have : g * (x * y) * g⁻¹ = (g * x * g⁻¹) * (g * y * g⁻¹) := by group
    rw [this]; exact mul_mem ihx ihy
  | inv x _ ih =>
    have : g * x⁻¹ * g⁻¹ = (g * x * g⁻¹)⁻¹ := by group
    rw [this]; exact inv_mem ih

theorem invariant_of_inertia_generators {A : Type} (S : Set (Pl F)) (t : G → A)
    (h : ∀ w ∈ S, ∀ P, TameTaylorWilesSystems.Ov w P → ∀ n ∈ Ine P ⊓ Gal F, ∀ g ∈ Gal F, t (g * n) = t g) :
    IsRightInvariantOn (Gal F) (Nin F S) t := by
  intro g hg n hn
  suffices H : n ∈ Gal F ∧ ∀ g ∈ Gal F, t (g * n) = t g from H.2 g hg
  induction hn using Subgroup.closure_induction with
  | mem x hx =>
    obtain ⟨w, hw, P, hP, hx⟩ := hx
    exact ⟨hx.2, fun g hg => h w hw P hP x hx g hg⟩
  | one => exact ⟨one_mem _, fun g _ => by simp⟩
  | mul x y _ _ ihx ihy =>
    refine ⟨mul_mem ihx.1 ihy.1, fun g hg => ?_⟩
    rw [← mul_assoc, ihy.2 _ (mul_mem hg ihx.1), ihx.2 g hg]
  | inv x _ ih =>
    refine ⟨inv_mem ih.1, fun g hg => ?_⟩
    have := ih.2 (g * x⁻¹) (mul_mem hg (inv_mem ih.1))
    rw [inv_mul_cancel_right] at this
    exact this.symm

theorem invariant_of_hom_trivial_on_inertia {M : Type} [Group M] (S : Set (Pl F)) (f : G → M) (hf : IsHom (Gal F) f)
    (h : ∀ w ∈ S, ∀ P, TameTaylorWilesSystems.Ov w P → ∀ n ∈ Ine P ⊓ Gal F, f n = 1) : IsRightInvariantOn (Gal F) (Nin F S) f :=
  invariant_of_inertia_generators S f fun w hw P hP n hn g hg => by rw [hf g hg n hn.2, h w hw P hP n hn, mul_one]

theorem solve2 {A : Type} [CommRing A] {p₀ q₀ p₁ q₁ x y : A} (hu : IsUnit (p₀ * q₁ - p₁ * q₀))
    (h₀ : p₀ * x + q₀ * y = 0) (h₁ : p₁ * x + q₁ * y = 0) : x = 0 ∧ y = 0 := by
  have ex : (p₀ * q₁ - p₁ * q₀) * x = 0 := by linear_combination q₁ * h₀ - q₀ * h₁
  have ey : (p₀ * q₁ - p₁ * q₀) * y = 0 := by linear_combination p₀ * h₁ - p₁ * h₀
  exact ⟨(hu.mul_right_eq_zero).1 ex, (hu.mul_right_eq_zero).1 ey⟩

theorem dens_eq [IsCMField F] (hcm : PolarisedDeformation.CM (PolarisedDeformation.kp F) F) (S : Finset (Pl F)) {A : Type} {f f' : G → A}
    (hf : LcOn (Gal F) f) (hf' : LcOn (Gal F) f')
    (h : ∀ w ∉ S, cP (E := F) w ≠ w → ∀ P φ, TameTaylorWilesSystems.Ov w P → IsFrob F P φ → f φ⁻¹ = f' φ⁻¹) :
    ∀ g ∈ Gal F, f g = f' g := by
  intro g hg
  let fr : Pl F × Ideal Zb × G → G := fun i => i.2.2⁻¹
  let s : Set (Pl F × Ideal Zb × G) := {i | i.1 ∉ S ∧ cP (E := F) i.1 ≠ i.1 ∧ TameTaylorWilesSystems.Ov i.1 i.2.1 ∧ IsFrob F i.2.1 i.2.2}
  have d : Dns (Gal F) fr s := by
    refine ⟨fun i hi => inv_mem hi.2.2.2.1, (GeometricFrobeniusDensity.dens hcm S).trans (closure_mono ?_)⟩
    rintro _ ⟨w, P, φ, h1, h2, h3, h4, rfl⟩
    exact ⟨(w, P, φ), ⟨h1, h2, h3, h4⟩, rfl⟩
  obtain ⟨i, hi, e⟩ := LocalGlobalTorsion.LocallyConstantGluing₂.dnsPt d (LocalGlobalTorsion.LocallyConstantGluing₂.lcPair hf hf') hg
  simp only [Prod.mk.injEq] at e
  rw [← e.1, ← e.2]
  exact h i.1 hi.1 hi.2.1 i.2.1 i.2.2 hi.2.2.1 hi.2.2.2

variable {l : ℕ} [Fact l.Prime] {E E' : Cf l} {D : PGL2HeckeData F E}

theorem cpp [IsCMField F] (w : Pl F) : cP (E := F) (cP (E := F) w) = w := AutomorphyLiftingStatement.cPl_cPl w

theorem sq_loc {A : Type} [CommRing A] (θ : RC F A) (w : Pl F) (y : Fv w) : θ.sq.loc w y = θ.loc w y ^ 2 := by
  by_cases h : y = 0
  · simp [RC.loc, h]
  · simp [RC.loc, h, RC.sq]

theorem sq_unr {A : Type} [CommRing A] {θ : RC F A} {w : Pl F} (h : θ.Unr w) : θ.sq.Unr w := fun y hy => by
  rw [sq_loc, h y hy, one_pow]

theorem adm_erase [IsCMField F] {c : Pc D E'} {X : Finset (Pl F)} {θ : RC F (OE E')} {R : Finset (Pl F)} (h : Adm c X θ R)
    {v : Pl F} (h1 : θ.Unr v) (h2 : θ.Unr (cP (E := F) v)) : Adm c X θ ((R.erase v).erase (cP (E := F) v)) := by
  have sub : (R.erase v).erase (cP (E := F) v) ⊆ R := fun x hx => Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hx)
  refine ⟨h.ord, h.tame, fun w hw => ?_, fun w hw => ?_, fun B => ?_, fun U Z hU => ?_⟩
  · by_cases hR : w ∈ R
    · by_cases hv : w = v
      · exact hv ▸ h1
      · by_cases hc : w = cP (E := F) v
        · exact hc ▸ h2
        · exact absurd (Finset.mem_erase.2 ⟨hc, Finset.mem_erase.2 ⟨hv, hR⟩⟩) hw
    · exact h.unr w hR
  · obtain ⟨hc, hv, hR⟩ : w ≠ cP (E := F) v ∧ w ≠ v ∧ w ∈ R := by
      simpa [Finset.mem_erase] using hw
    obtain ⟨a1, a2, a3, a4⟩ := h.cj w hR
    refine ⟨?_, a2, a3, a4⟩
    refine Finset.mem_erase.2 ⟨fun e => hv ?_, Finset.mem_erase.2 ⟨fun e => hc ?_, a1⟩⟩
    · rw [← cpp w, e, cpp]
    · rw [← cpp w, e]
  · obtain ⟨q, a1, a2, a3, a4⟩ := h.gen B
    refine ⟨q, a1, a2, a3, fun w hw => ⟨fun hm => (a4 w hw).1 ?_, (a4 w hw).2⟩⟩
    simp only [Finset.mem_union] at hm ⊢
    rcases hm with (hm | hm) | hm
    · exact Or.inl (Or.inl hm)
    · exact Or.inl (Or.inr hm)
    · exact Or.inr (sub hm)
  · obtain ⟨w, hw, rest⟩ := h.auxiliaryCondition₂ U Z hU
    refine ⟨w, fun hm => hw ?_, rest⟩
    simp only [Finset.mem_union] at hm ⊢
    rcases hm with ((hm | hm) | hm) | hm
    · exact Or.inl (Or.inl (Or.inl hm))
    · exact Or.inl (Or.inl (Or.inr hm))
    · exact Or.inl (Or.inr (sub hm))
    · exact Or.inr hm

end LocalGlobalTorsion.T.TwistedTraceFamily
end
end
section

open CharactersWithLocalConditions LocalLiftingRing IsLocalRing Polynomial NumberField
open AutomorphyLiftingStatement hiding Pl
open scoped Matrix Classical
open UnitaryLift (cP)
open TameTaylorWilesSystems (Pl Fv)

noncomputable section
namespace LocalGlobalTorsion.T
namespace GeometricFrobeniusDensity
variable {l : ℕ} [Fact l.Prime] {E E' : Cf l} {F : Fld} [NumberField F] [IsCMField F] {D : PGL2HeckeData F E}
abbrev Index (F : Fld) [NumberField F] : Type := Pl F × Ideal Zb × G × Bool
def good (D : PGL2HeckeData F E) (Z : Finset (Pl F)) : Set (Index F) :=
  {i | i.1 ∉ D.B ∪ Z ∧ cP (E := F) i.1 ≠ i.1 ∧ TameTaylorWilesSystems.Ov i.1 i.2.1 ∧ IsFrob F i.2.1 i.2.2.1}
def indexFrobenius (i : Index F) : G := if i.2.2.2 then i.2.2.1⁻¹ * i.2.2.1⁻¹ else i.2.2.1⁻¹
def indexTraceCoeff (c : Pc D E') (θ : RC F (OE E')) (i : Index F) : c.T.R :=
  if i.2.2.2 then (c.P4 θ i.1).coeff 3 ^ 2 - ((c.P4 θ i.1).coeff 2 + (c.P4 θ i.1).coeff 2) else -(c.P4 θ i.1).coeff 3
def goodPlaceOf {Z : Finset (Pl F)} (i : good D Z) : Gd D Z := ⟨i.1.1, i.2.1, i.2.2.1⟩
def substI {Z : Finset (Pl F)} : D.S ⊕ good D Z → MvPolynomial ((Gd D Z × ℕ) ⊕ D.S) (Ol l) :=
  Sum.elim (fun z => MvPolynomial.X (Sum.inr z)) fun i =>
    if i.1.2.2.2 then MvPolynomial.X (Sum.inl (goodPlaceOf i, 3)) ^ 2 -
      (MvPolynomial.X (Sum.inl (goodPlaceOf i, 2)) + MvPolynomial.X (Sum.inl (goodPlaceOf i, 2)))
    else -MvPolynomial.X (Sum.inl (goodPlaceOf i, 3))
theorem indexFrobenius_mem_gal {Z : Finset (Pl F)} {i : Index F} (h : i ∈ good D Z) : indexFrobenius i ∈ Gal F := by
  have := inv_mem h.2.2.2.1
  unfold indexFrobenius
  split_ifs
  · exact mul_mem this this
  · exact this
theorem dense_frobenius_good (hcm : PolarisedDeformation.CM (PolarisedDeformation.kp F) F) (Z : Finset (Pl F)) : Dns (Gal F) indexFrobenius (good D Z) := by
  refine ⟨fun i h => indexFrobenius_mem_gal h, (GeometricFrobeniusDensity.dens hcm (D.B ∪ Z)).trans (closure_mono ?_)⟩
  rintro _ ⟨w, P, φ, h1, h2, h3, h4, rfl⟩
  exact ⟨(w, P, φ, false), ⟨h1, h2, h3, h4⟩, by simp [indexFrobenius]⟩
theorem closure_relation_traces_goodFrobenii {c : Pc D E'} {θ : RC F (OE E')} {Z : Finset (Pl F)} {J : Type} {σ : J → D.S →+* Ol l}
    {b : J → Gd D Z × ℕ → Ol l} {r : J → Rep 4 (Ol l)}
    (hc : SatisfiesPointRelations c.T (Sum.elim (fun x : Gd D Z × ℕ => (c.P4 θ x.1.1).coeff x.2) fun z : D.S => c.ev (D.s z))
      fun j => Sum.elim (b j) (σ j))
    (hr : ∀ j, IsRep (Gal F) (r j))
    (hf : ∀ j (i : good D Z) (k : ℕ), (r j i.1.2.2.1⁻¹).val.charpoly.coeff k = b j (goodPlaceOf i, k)) :
    SatisfiesPointRelations c.T (Sum.elim (fun z : D.S => c.ev (D.s z)) fun i : good D Z => indexTraceCoeff c θ i.1)
      fun j => Sum.elim (σ j) fun i : good D Z => (r j (indexFrobenius i.1)).val.trace := by
  refine satisfiesPointRelations_subst (substI (l := l)) hc (fun j x => ?_) (fun R _ u v _ x => ?_)
  · rcases x with z | ⟨⟨w, P, φ, e⟩, hi⟩
    · simp [substI]
    · have h1 := hf j ⟨(w, P, φ, e), hi⟩ 3
      have h2 := hf j ⟨(w, P, φ, e), hi⟩ 2
      cases e
      · simp only [substI, Sum.elim_inr, indexFrobenius]
        simp [GeometricFrobeniusDensity.trace_eq, h1]
      · have hm := inv_mem hi.2.2.2.1
        simp only [substI, Sum.elim_inr, indexFrobenius]
        simp [(hr j).1 _ hm _ hm, GeometricFrobeniusDensity.trace_sq, h1, h2]
  · rcases x with z | ⟨⟨w, P, φ, e⟩, hi⟩
    · simp [substI]
    · cases e
      · simp [substI, indexTraceCoeff, goodPlaceOf, MvPolynomial.eval₂_neg]
      · simp [substI, indexTraceCoeff, goodPlaceOf, MvPolynomial.eval₂_sub, MvPolynomial.eval₂_add, MvPolynomial.eval₂_pow]
end GeometricFrobeniusDensity
open GeometricFrobeniusDensity
theorem galoisFamilyExists_of_ext_of_cft_of_galW (hext : Ext) (hcft : RayClassGaloisCharacters) (hgw : UnitaryTraceFormula.WeakGaloisRepresentationsOfCuspForms) : GaloisFamilyExists := by
  intro l _ ι E E' F _ _ D ρb c w₀ X θ R hP ⟨J, fJ, Pi, σ, b, hPi, hclo⟩
  have hk := hP.ok
  have hrep : ∀ j, ∃ r : Rep 4 (Ol l), IsRep (Gal F) r ∧ AutomorphicRepresentationsGL.IsSemisimpleOn₂ (Gal F) (gen r) ∧ UnitarySimilitudeShimura.IsConjugateSelfDual F r ∧
      ∀ (w : Pl F) (v : UnitarySimilitudeShimura.Over F w), w ∉ UnitaryTraceFormula.ovP F l → ((Pi j).loc w).Sph →
        UnitarySimilitudeShimura.HasFrobeniusCharpoly ι F v.P r (UnitaryTraceFormula.NormalizedHeckePolynomial 4 w (AutomorphicTensorProduct.sat ((Pi j).loc w))) := fun j =>
    hgw F l ι 4 (Pi j) (by norm_num) ⟨⟨_, (hPi j).1.2.2⟩, (hPi j).1.2.1⟩
  choose r h1 h2 h3 h4 using hrep
  obtain ⟨Θ, hΘ⟩ := hcft F c.T.R (productRayClassCharacter c θ) hP.pc.fin
  rw [productRayClassCharacter_loc] at hΘ
  have hw₀ : w₀ ∈ D.B := hk.sub.2.2 hP.w0
  have hf : ∀ j (i : good D (X ∪ R)) (k : ℕ), (r j i.1.2.2.1⁻¹).val.charpoly.coeff k = b j (goodPlaceOf i, k) := by
    rintro j ⟨⟨w, P, φ, e⟩, hw, hc, ho, hφ⟩ k
    have nB : w ∉ D.B := fun h => hw (Finset.mem_union_left _ h)
    have nZ : w ∉ X ∪ R := fun h => hw (Finset.mem_union_right _ h)
    have hs := (hPi j).2.2.1 w (by
        simp only [Finset.mem_union, not_or] at hw ⊢
        exact ⟨⟨fun h => hw.1 (hk.sub.2.1 h), hw.2.1⟩, hw.2.2⟩)
      (fun h => nB (h ▸ hw₀)) (fun h => nB (h ▸ hk.cj.1 _ hw₀))
    have := (h4 j w ⟨P, ho.1, ho.2.symm⟩ (fun h => nB (hk.sub.2.2 h)) hs).2 φ hφ
    exact coeff_of ι this ((hPi j).2.2.2.2.1 (goodPlaceOf ⟨(w, P, φ, e), hw, hc, ho, hφ⟩, k))
  obtain ⟨t, J', e, hF⟩ := hext l E' F c.T 4 D.S (Index F) J (fun z => c.ev (D.s z)) indexFrobenius (good D (X ∪ R)) (indexTraceCoeff c θ) r
    (fun j => σ j) ⟨inferInstance, hP.fd, hP.pc.fin, by have := hP.big; omega⟩ (GeometricFrobeniusDensity.dense_frobenius_good hP.res.bs.2.2 _) h1
    (closure_relation_traces_goodFrobenii hclo h1 hf)
  refine ⟨Θ, J', fun j => r j, fun j => σ j, t, hF, hΘ, fun w hw hc P φ ho hφ => ?_, fun ⟨j, _⟩ => ?_⟩
  · have hg : ∀ e : Bool, ((w, P, φ, e) : Index F) ∈ good D (X ∪ R) := fun e =>
      ⟨by rwa [← Finset.union_assoc], hc, ho, hφ⟩
    have a := e _ (hg false)
    have a' := e _ (hg true)
    simp only [indexFrobenius, indexTraceCoeff] at a a'
    simp at a a'
    exact ⟨a, a'.trans (by ring)⟩
  · exact ⟨Pi j, (hPi j).1, (hPi j).2.1, (hPi j).2.2.1, (hPi j).2.2.2.1, (hPi j).2.2.2.2.2, h2 j, h3 j, h4 j⟩
end LocalGlobalTorsion.T
end
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing LocalLiftingRing.A IsLocalRing
open scoped Classical Matrix
open UnitaryLift (cP)
open TameTaylorWilesSystems (Pl Fv)
set_option linter.unusedSectionVars false

noncomputable section
namespace LocalGlobalTorsion.T.RepresentationGluing
variable {l : ℕ} [Fact l.Prime] {E E' : Cf l} {n : ℕ}

theorem loc_const (A : CompleteNoetherianLocalAlgebra E') [Finite A.R] {H : Subgroup G} {ρ : Rep n A.R} (h : Cont H (maximalIdeal A.R) ρ) :
    ∃ U ∈ nhds (1 : G), ∀ u ∈ U, u ∈ H → ρ u = 1 := by
  obtain ⟨N, hN⟩ := nilp A
  obtain ⟨U, hU, h1⟩ := h N
  refine ⟨U, hU, fun u hu huH => Units.ext (Matrix.ext fun a b => ?_)⟩
  have := h1 u hu huH a b
  rw [hN, Ideal.mem_bot, Matrix.sub_apply, sub_eq_zero] at this
  simpa using this

theorem near {I : Type} [Finite I] {A : I → CompleteNoetherianLocalAlgebra E'} [∀ i, Finite (A i).R] {ρ : ∀ i, Rep n (A i).R}
    {H : Subgroup G} (S : Set G) (hd : (H : Set G) ⊆ closure S) (hS : S ⊆ H)
    (hc : ∀ i, Cont H (maximalIdeal (A i).R) (ρ i)) (hh : ∀ i, IsHom H (ρ i)) {g : G} (hg : g ∈ H) :
    ∃ s ∈ S, ∀ i, ρ i s = ρ i g := by
  have h := fun i => loc_const (A i) (hc i)
  choose U hU h1 using h
  have hV : (⋂ i, U i) ∈ nhds (1 : G) := Filter.iInter_mem.2 hU
  have hW : (fun x => g * x) '' (⋂ i, U i) ∈ nhds g := by
    have : (fun x => g * x) '' (⋂ i, U i) ∈ Filter.map (fun x => g * x) (nhds (1 : G)) := Filter.image_mem_map hV
    rwa [map_mul_left_nhds_one] at this
  obtain ⟨s, hs1, hs2⟩ := mem_closure_iff_nhds.1 (hd hg) _ hW
  obtain ⟨u, hu, rfl⟩ := hs1
  refine ⟨g * u, hs2, fun i => ?_⟩
  have huF : u ∈ H := by
    have := H.mul_mem (H.inv_mem hg) (hS hs2)
    simpa using this
  rw [hh i _ hg _ huF, h1 i u (Set.mem_iInter.1 hu i) huF, mul_one]

theorem residueMap_trace_of_isLift (A : CompleteNoetherianLocalAlgebra E') {H : Subgroup G} {ρb : Rep n (kl l)} {ρ : Rep n A.R}
    (h : IsLift E' H ρb (maximalIdeal A.R) ρ) {g : G} (hg : g ∈ H) : rr A (ρ g).val.trace = (ρb g).val.trace := by
  simp only [Matrix.trace, map_sum, Matrix.diag]
  refine Finset.sum_congr rfl fun a _ => ?_
  obtain ⟨o, h1, h2⟩ := h.red g hg a a
  rw [(residueMap_eq_iff_sub_mem_maximalIdeal A).2 h1, h2]

section
variable {T₀ : Type} [CommRing T₀] [Algebra (OE E) T₀] {I : Type} [Finite I] [Nonempty I] (T : I → CompleteNoetherianLocalAlgebra E')
  (ev : ∀ i, T₀ →+* (T i).R) [∀ i, Finite (T i).R]
  (hres : ∀ x : T₀, ∃ o : OE E, ∀ i, ev i (x - algebraMap _ _ o) ∈ maximalIdeal (T i).R)
  (hlam : ∀ o : OE E, ‖(o : Ql l)‖ < 1 → ∀ i, ev i (algebraMap _ _ o) ∈ maximalIdeal (T i).R)

def inO (hEE : E ≤ E') (o : OE E) : OE E' := ⟨o, hEE o.2.1, o.2.2⟩
theorem rs_inO_eq_rs (hEE : E ≤ E') (o : OE E) : rs E' (inO hEE o) = rs E o := rfl

theorem projection_algebraMap_eq_eval_algebraMap (i : I) (o : OE E) :
    prA T ev hres hlam i (algebraMap _ _ o) = ev i (algebraMap _ _ o) := by
  rw [← (evA T ev hres hlam).commutes o]; rfl

theorem rr_prA_eq_rr (hEE : E ≤ E')
    (halg : ∀ i (o : OE E) (o' : OE E'), (o : Ql l) = o' → ev i (algebraMap _ _ o) = algebraMap _ _ o')
    (i : I) (y : (GluedCoefficientRing T ev hres hlam).R) : rr (T i) (prA T ev hres hlam i y) = rr (GluedCoefficientRing T ev hres hlam) y := by
  obtain ⟨o, ho⟩ := (GluedCoefficientRing T ev hres hlam).res y
  rw [(residueMap_eq_iff_sub_mem_maximalIdeal _).2 ho, ← rs_inO_eq_rs hEE o]
  refine (residueMap_eq_iff_sub_mem_maximalIdeal _).2 ?_
  have h1 := (mem_maximalIdeal_iff_forall_prA T ev hres hlam).1 ho i
  rwa [map_sub, projection_algebraMap_eq_eval_algebraMap, halg i o (inO hEE o) rfl] at h1

theorem ex_R (hEE : E ≤ E')
    (halg : ∀ i (o : OE E) (o' : OE E'), (o : Ql l) = o' → ev i (algebraMap _ _ o) = algebraMap _ _ o')
    {H : Subgroup G} {ρb : Rep 2 (kl l)} (hO : Over E H ρb) (hI : Irr H ρb)
    (ρ : ∀ i, Rep 2 (T i).R) (hl : ∀ i, IsLift E' H ρb (maximalIdeal (T i).R) (ρ i))
    (t : G → T₀) (ht : ∀ g ∈ H, ∀ i, (ρ i g).val.trace = ev i (t g)) :
    ∃ R : Rep 2 (GluedCoefficientRing T ev hres hlam).R, IsHom H R ∧
      (∀ g ∈ H, Matrix.GeneralLinearGroup.map (rr _) (R g) = ρb g) ∧
      (∀ g ∈ H, (R g).val.trace = evA T ev hres hlam (t g)) ∧
      ∀ i, ∃ X : GL (Fin 2) (T i).R, ∀ g ∈ H,
        ρ i g = X * Matrix.GeneralLinearGroup.map (prA T ev hres hlam i) (R g) * X⁻¹ := by
  have := Fintype.ofFinite I
  set C := GluedCoefficientRing T ev hres hlam
  obtain ⟨ρ', hρ⟩ := TameTaylorWilesSystems.ParahoricCharacters.HeckeActingAlgebra.ex_rho C hO
  have := C.complete
  have hres' : ∀ g ∈ H, rr C (evA T ev hres hlam (t g)) = (ρb g).val.trace := fun g hg => by
    obtain ⟨i⟩ := ‹Nonempty I›
    rw [← rr_prA_eq_rr T ev hres hlam hEE halg i, prA_evA, ← ht g hg i]
    exact residueMap_trace_of_isLift _ (hl i) hg
  obtain ⟨R, h1, h2, h⟩ := UnitarySimilitudeShimura.carayol C.R I (fun i => (T i).R) (prA T ev hres hlam) H 2
    (fun i => MonoidHom.mk' (fun g => ρ i g) fun x y => (hl i).hom _ x.2 _ y.2)
    (fun g => evA T ev hres hlam (t g)) ρ' (eq_zero_of_forall_prA_eq_zero T ev hres hlam)
    (fun i g => (ht g g.2 i).symm) (TameTaylorWilesSystems.ParahoricCharacters.HeckeActingAlgebra.span_rho C (by norm_num) hO hI ρ' hρ) fun g =>
      TameTaylorWilesSystems.ParahoricCharacters.HeckeActingAlgebra.kap_inj C (by
        rw [TameTaylorWilesSystems.ParahoricCharacters.HeckeActingAlgebra.kap_res, hres' g g.2, ← hρ g]
        exact (AddMonoidHom.map_trace (TameTaylorWilesSystems.ParahoricCharacters.HeckeActingAlgebra.kap C).toAddMonoidHom _).symm)
  refine ⟨fun g => if hg : g ∈ H then R ⟨g, hg⟩ else 1, fun a ha b hb => ?_, fun g hg => ?_,
    fun g hg => ?_, fun i => ?_⟩
  · simp only [ha, hb, H.mul_mem ha hb, dite_true]
    exact map_mul R ⟨a, ha⟩ ⟨b, hb⟩
  · simp only [hg, dite_true]
    rw [← hρ ⟨g, hg⟩, ← h2 ⟨g, hg⟩]
    exact Units.ext (Matrix.ext fun a b => (TameTaylorWilesSystems.ParahoricCharacters.HeckeActingAlgebra.kap_res C _).symm)
  · simp only [hg, dite_true]
    exact h1 ⟨g, hg⟩
  · obtain ⟨X, hX⟩ := h i
    exact ⟨X, fun g hg => by simpa [hg] using hX ⟨g, hg⟩⟩
end
end LocalGlobalTorsion.T.RepresentationGluing
end
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing LocalLiftingRing.A IsLocalRing Polynomial
open scoped Classical Matrix
set_option linter.unusedSectionVars false

noncomputable section
namespace LocalGlobalTorsion.T.RepresentationGluing
variable {l : ℕ} [Fact l.Prime] {n : ℕ}

theorem trace_generalLinear_conj {A : Type} [CommRing A] (X u : GL (Fin n) A) : (X * u * X⁻¹).val.trace = u.val.trace := by
  rw [Units.val_mul, Units.val_mul, Matrix.trace_mul_comm, ← Matrix.mul_assoc, ← Units.val_mul, inv_mul_cancel,
    Units.val_one, Matrix.one_mul]
theorem det_generalLinear_conj {A : Type} [CommRing A] (X u : GL (Fin n) A) : (X * u * X⁻¹).val.det = u.val.det := by
  rw [Units.val_mul, Units.val_mul, Matrix.det_mul, Matrix.det_mul, mul_comm, ← mul_assoc, ← Matrix.det_mul,
    ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.det_one, one_mul]
theorem charpoly_generalLinear_conj {A : Type} [CommRing A] (X u : GL (Fin n) A) : (X * u * X⁻¹).val.charpoly = u.val.charpoly := by
  rw [Units.val_mul, Units.val_mul, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, ← Units.val_mul, inv_mul_cancel,
    Units.val_one, Matrix.one_mul]
theorem map_val {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) (u : GL (Fin n) A) :
    (Matrix.GeneralLinearGroup.map f u).val = u.val.map f := rfl

section
variable {C : Type} [CommRing C] {I : Type} {B : I → Type} [∀ i, CommRing (B i)] (p : ∀ i, C →+* B i)
  (inj : ∀ x, (∀ i, p i x = 0) → x = 0) {H : Subgroup G} {R : Rep n C} {ρ : ∀ i, Rep n (B i)}
  {X : ∀ i, GL (Fin n) (B i)}
  (hcj : ∀ i, ∀ g ∈ H, ρ i g = X i * Matrix.GeneralLinearGroup.map (p i) (R g) * (X i)⁻¹)
include inj in
theorem eqI {x y : C} (h : ∀ i, p i x = p i y) : x = y :=
  sub_eq_zero.1 (inj _ fun i => by rw [map_sub, h i, sub_self])
include inj in
theorem glI {u v : GL (Fin n) C} (h : ∀ i, Matrix.GeneralLinearGroup.map (p i) u = Matrix.GeneralLinearGroup.map (p i) v) :
    u = v :=
  Units.ext (Matrix.ext fun a b => eqI p inj fun i => by
    have := congrArg (fun w : GL (Fin n) (B i) => w.val a b) (h i)
    simpa [map_val] using this)
include hcj in
theorem trI (i : I) {g : G} (hg : g ∈ H) : p i (R g).val.trace = (ρ i g).val.trace := by
  rw [hcj i g hg, trace_generalLinear_conj, map_val]; simp [Matrix.trace, map_sum]
include hcj in
theorem projection_det_eq_det (i : I) {g : G} (hg : g ∈ H) : p i (R g).val.det = (ρ i g).val.det := by
  rw [hcj i g hg, det_generalLinear_conj, map_val, RingHom.map_det]; rfl
include hcj in
theorem cpI (i : I) {g : G} (hg : g ∈ H) : (R g).val.charpoly.map (p i) = (ρ i g).val.charpoly := by
  rw [hcj i g hg, charpoly_generalLinear_conj, map_val, Matrix.charpoly_map]
include hcj in
theorem oneI (i : I) {g : G} (hg : g ∈ H) (h : ρ i g = 1) : Matrix.GeneralLinearGroup.map (p i) (R g) = 1 := by
  have e := hcj i g hg
  rw [h] at e
  have : Matrix.GeneralLinearGroup.map (p i) (R g) = (X i)⁻¹ * 1 * X i := by
    rw [e]; group
  rw [this]; group
include inj hcj in
theorem eq_one_of_forall_rep_eq_one {g : G} (hg : g ∈ H) (h : ∀ i, ρ i g = 1) : R g = 1 :=
  glI p inj fun i => by rw [oneI p hcj i hg (h i), map_one]
include inj in
theorem polynomial_ext_of_map_projections {P Q : C[X]} (h : ∀ i, P.map (p i) = Q.map (p i)) : P = Q :=
  Polynomial.ext fun k => eqI p inj fun i => by
    have := congrArg (fun f => f.coeff k) (h i)
    simpa [Polynomial.coeff_map] using this
end
end LocalGlobalTorsion.T.RepresentationGluing
end
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing LocalLiftingRing.A IsLocalRing
open scoped Classical Matrix
set_option linter.unusedSectionVars false

noncomputable section
namespace LocalGlobalTorsion.T.RepresentationGluing
variable {l : ℕ} [Fact l.Prime] {n : ℕ}

def HasEntriesInIdeal {A : Type} [CommRing A] (𝔪 : Ideal A) (M : Matrix (Fin n) (Fin n) A) : Prop := ∀ a b, M a b ∈ 𝔪

section
variable {A : Type} [CommRing A] {𝔪 : Ideal A}
theorem Mm_sub_of_Mm {M N : Matrix (Fin n) (Fin n) A} (h : HasEntriesInIdeal 𝔪 M) (h' : HasEntriesInIdeal 𝔪 N) : HasEntriesInIdeal 𝔪 (M - N) := fun a b => by
  simpa using sub_mem (h a b) (h' a b)
theorem hasEntriesInIdeal_add {M N : Matrix (Fin n) (Fin n) A} (h : HasEntriesInIdeal 𝔪 M) (h' : HasEntriesInIdeal 𝔪 N) : HasEntriesInIdeal 𝔪 (M + N) := fun a b => by
  simpa using add_mem (h a b) (h' a b)
theorem hasEntriesInIdeal_neg {M : Matrix (Fin n) (Fin n) A} (h : HasEntriesInIdeal 𝔪 M) : HasEntriesInIdeal 𝔪 (-M) := fun a b => by
  simpa using neg_mem (h a b)
theorem Mm_smul_of_Mm (c : A) {M : Matrix (Fin n) (Fin n) A} (h : HasEntriesInIdeal 𝔪 M) : HasEntriesInIdeal 𝔪 (c • M) := fun a b => by
  simpa using Ideal.mul_mem_left _ c (h a b)
theorem Mm_mul_left_of_Mm (N : Matrix (Fin n) (Fin n) A) {M : Matrix (Fin n) (Fin n) A} (h : HasEntriesInIdeal 𝔪 M) : HasEntriesInIdeal 𝔪 (N * M) :=
  fun a b => by rw [Matrix.mul_apply]; exact Ideal.sum_mem _ fun c _ => Ideal.mul_mem_left _ _ (h c b)
theorem Mm_mul_right_of_Mm (N : Matrix (Fin n) (Fin n) A) {M : Matrix (Fin n) (Fin n) A} (h : HasEntriesInIdeal 𝔪 M) : HasEntriesInIdeal 𝔪 (M * N) :=
  fun a b => by rw [Matrix.mul_apply]; exact Ideal.sum_mem _ fun c _ => Ideal.mul_mem_right _ _ (h a c)
theorem Mm_pow_succ_pow_succ {M : Matrix (Fin n) (Fin n) A} (h : HasEntriesInIdeal 𝔪 M) (k : ℕ) : HasEntriesInIdeal (𝔪 ^ (k + 1)) (M ^ (k + 1)) := by
  induction k with
  | zero => simpa using h
  | succ k ih =>
    intro a b
    rw [pow_succ M, Matrix.mul_apply, pow_succ 𝔪]
    exact Ideal.sum_mem _ fun c _ => Ideal.mul_mem_mul (ih a c) (h c b)
theorem Mm_pow_sub_pow {u v : Matrix (Fin n) (Fin n) A} (h : HasEntriesInIdeal 𝔪 (u - v)) (k : ℕ) : HasEntriesInIdeal 𝔪 (u ^ k - v ^ k) := by
  induction k with
  | zero => intro a b; simp
  | succ k ih =>
    have e : u ^ (k + 1) - v ^ (k + 1) = u ^ k * (u - v) + (u ^ k - v ^ k) * v := by
      rw [pow_succ, pow_succ, Matrix.mul_sub, Matrix.sub_mul]; abel
    rw [e]; exact hasEntriesInIdeal_add (Mm_mul_left_of_Mm _ h) (Mm_mul_right_of_Mm _ ih)
theorem idem_zero {K : ℕ} (hK : 𝔪 ^ K = ⊥) {z : Matrix (Fin n) (Fin n) A} (hz : z * z = z) (h : HasEntriesInIdeal 𝔪 z) :
    z = 0 := by
  have hp : ∀ k : ℕ, z ^ (k + 1) = z := fun k => by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, ih, hz]
  have h2 := Mm_pow_succ_pow_succ h K
  rw [hp K] at h2
  have h1 : 𝔪 ^ (K + 1) ≤ ⊥ := hK ▸ Ideal.pow_le_pow_right (Nat.le_succ K)
  ext a b
  simpa using h1 (h2 a b)
theorem idem_eq {K : ℕ} (hK : 𝔪 ^ K = ⊥) {e f : Matrix (Fin n) (Fin n) A} (he : e * e = e) (hf : f * f = f)
    (hc : e * f = f * e) (h : HasEntriesInIdeal 𝔪 (e - f)) : e = f := by
  have half : ∀ {e f : Matrix (Fin n) (Fin n) A}, e * e = e → f * f = f → e * f = f * e → HasEntriesInIdeal 𝔪 (e - f) →
      e = e * f := fun {e f} he hf hc h => by
    have a1 : e * f * e = e * f := by rw [mul_assoc, ← hc, ← mul_assoc, he]
    have a2 : e * f * (e * f) = e * f := by rw [← mul_assoc, a1, mul_assoc, hf]
    have z := idem_zero hK (z := e - e * f) (by
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_mul, he, a1, a2, ← mul_assoc, he]; abel)
      (by rw [show e - e * f = e * (e - f) by rw [Matrix.mul_sub, he]]; exact Mm_mul_left_of_Mm e h)
    exact (sub_eq_zero.1 z)
  have h1 := half he hf hc h
  have h2 := half hf he hc.symm (by rw [← neg_sub]; exact hasEntriesInIdeal_neg h)
  calc e = e * f := h1
    _ = f * e := hc
    _ = f := h2.symm
end

theorem idem_pow {M : Type} [Monoid M] [Finite M] (y : M) : ∃ N, 0 < N ∧ y ^ N * y ^ N = y ^ N := by
  have key : ∀ a d, 0 < d → y ^ a = y ^ (a + d) → ∃ N, 0 < N ∧ y ^ N * y ^ N = y ^ N := by
    intro a d hd e
    have step : ∀ m, a ≤ m → y ^ (m + d) = y ^ m := fun m hm => by
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
      rw [show a + k + d = (a + d) + k by ring, pow_add, ← e, ← pow_add]
    have stepk : ∀ k m, a ≤ m → y ^ (m + k * d) = y ^ m := by
      intro k
      induction k with
      | zero => intro m _; simp
      | succ k ih =>
        intro m hm
        rw [show m + (k + 1) * d = (m + k * d) + d by ring, step _ (by nlinarith), ih m hm]
    refine ⟨(a + 1) * d, by positivity, ?_⟩
    rw [← pow_add, stepk (a + 1) _ (by nlinarith)]
  obtain ⟨a, b, hab, e⟩ := Finite.exists_ne_map_eq_of_infinite (fun k : ℕ => y ^ k)
  rcases lt_or_gt_of_ne hab with h | h
  · exact key a (b - a) (by omega) (by rw [show a + (b - a) = b by omega]; exact e)
  · exact key b (a - b) (by omega) (by rw [show b + (a - b) = a by omega]; exact e.symm)

theorem conj_back {B : Type} [CommRing B] (X : GL (Fin n) B) (M : Matrix (Fin n) (Fin n) B) :
    (X⁻¹).val * (X.val * M * (X⁻¹).val) * X.val = M := by
  simp only [← mul_assoc, Units.inv_mul, Matrix.one_mul]
  rw [mul_assoc, Units.inv_mul, Matrix.mul_one]
theorem map_smul' {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) (c : A) (M : Matrix (Fin n) (Fin n) A) :
    (c • M).map f = f c • M.map f := by ext; simp
theorem matrix_map_ringHom_sub₂ {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) (M N : Matrix (Fin n) (Fin n) A) :
    (M - N).map f = M.map f - N.map f := map_sub f.mapMatrix M N
theorem matrix_map_ringHom_add₂ {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) (M N : Matrix (Fin n) (Fin n) A) :
    (M + N).map f = M.map f + N.map f := map_add f.mapMatrix M N
theorem matrix_map_ringHom_mul {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) (M N : Matrix (Fin n) (Fin n) A) :
    (M * N).map f = M.map f * N.map f := map_mul f.mapMatrix M N
theorem matrix_map_ringHom_one₂ {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) :
    (1 : Matrix (Fin n) (Fin n) A).map f = 1 := map_one f.mapMatrix
theorem tr_map {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) (M : Matrix (Fin n) (Fin n) A) :
    f M.trace = (M.map f).trace := by simp [Matrix.trace, map_sum]

section
variable {E E' : Cf l} (C : CompleteNoetherianLocalAlgebra E) {I : Type} {T : I → CompleteNoetherianLocalAlgebra E'} [∀ i, Finite (T i).R]
  (p : ∀ i, C.R →+* (T i).R) (inj : ∀ x, (∀ i, p i x = 0) → x = 0)
  (hm : ∀ x, x ∈ maximalIdeal C.R ↔ ∀ i, p i x ∈ maximalIdeal (T i).R) {H : Subgroup G} {R : Rep 2 C.R}
  {ρ : ∀ i, Rep 2 (T i).R} {X : ∀ i, GL (Fin 2) (T i).R}
  (hcj : ∀ i, ∀ g ∈ H, ρ i g = X i * Matrix.GeneralLinearGroup.map (p i) (R g) * (X i)⁻¹)
include inj in
theorem matrix_ext_of_map_projections {M M' : Matrix (Fin 2) (Fin 2) C.R} (h : ∀ i, M.map (p i) = M'.map (p i)) : M = M' :=
  Matrix.ext fun a b => eqI p inj fun i => by simpa using congrFun (congrFun (h i) a) b
include hcj in
theorem cm (i : I) {g : G} (hg : g ∈ H) :
    (R g).val.map (p i) = ((X i)⁻¹).val * (ρ i g).val * (X i).val := by
  rw [hcj i g hg, Units.val_mul, Units.val_mul, map_val, conj_back]

include inj hm hcj in
theorem tw_desc [Finite C.R] {k : Fld} {P : Ideal Zb} {φ : G} (hφ : φ ∈ loc k P) (hH : loc k P ≤ H)
    (hIH : Ine P ⊓ Gal k ≤ H) (a b : C.R) (hu : IsUnit (a - b)) (d₁ d₂ : G → C.R)
    (h : ∀ i, ∃ e : Matrix (Fin 2) (Fin 2) (T i).R, e * e = e ∧ e.trace = 1 ∧
      (∀ g ∈ loc k P, (ρ i g).val * e = e * (ρ i g).val) ∧
      (∀ g ∈ Ine P ⊓ Gal k, (ρ i g).val = p i (d₁ g) • e + p i (d₂ g) • (1 - e)) ∧
      ∀ x y, ((ρ i φ).val - (p i a • e + p i b • (1 - e))) x y ∈ maximalIdeal (T i).R) :
    ∃ e : Matrix (Fin 2) (Fin 2) C.R, e * e = e ∧ e.trace = 1 ∧ (∀ g ∈ loc k P, (R g).val * e = e * (R g).val) ∧
      (∀ g ∈ Ine P ⊓ Gal k, (R g).val = d₁ g • e + d₂ g • (1 - e)) ∧
      ∀ x y, ((R φ).val - (a • e + b • (1 - e))) x y ∈ maximalIdeal C.R := by
  obtain ⟨c, hc⟩ : ∃ c, c * (a - b) = 1 := ⟨↑hu.unit⁻¹, hu.val_inv_mul⟩
  set y : Matrix (Fin 2) (Fin 2) C.R := c • ((R φ).val - b • 1) with hy
  obtain ⟨N, hN0, hN⟩ := idem_pow y
  choose e' he1 he2 he3 he4 he5 using h
  set f : ∀ i, Matrix (Fin 2) (Fin 2) (T i).R := fun i => ((X i)⁻¹).val * e' i * (X i).val with hf
  have fid : ∀ i, f i * f i = f i := fun i => by
    simp only [hf, mul_assoc]
    rw [← mul_assoc (X i).val, Units.mul_inv, Matrix.one_mul, ← mul_assoc (e' i), he1]
  have fpow : ∀ i (k : ℕ), f i ^ (k + 1) = f i := fun i k => by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, ih, fid]
  have hφH := hH hφ
  have W : ∀ i, ((X i)⁻¹).val * (p i a • e' i + p i b • (1 - e' i)) * (X i).val =
      p i a • f i + p i b • (1 - f i) := fun i => by
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Units.inv_mul]
  have Zm : ∀ i, HasEntriesInIdeal (maximalIdeal (T i).R) ((R φ).val.map (p i) - (p i a • f i + p i b • (1 - f i))) := fun i => by
    rw [cm C p hcj i hφH, ← W, ← Matrix.sub_mul, ← Matrix.mul_sub]
    exact Mm_mul_right_of_Mm _ (Mm_mul_left_of_Mm _ (he5 i))
  have key : ∀ i, (y ^ N).map (p i) = f i := fun i => by
    have e1 : (y ^ N).map (p i) = (y.map (p i)) ^ N := map_pow (p i).mapMatrix y N
    have e2 : y.map (p i) = p i c • ((R φ).val.map (p i) - p i b • 1) := by
      rw [hy, map_smul', matrix_map_ringHom_sub₂, map_smul', matrix_map_ringHom_one₂]
    have comm : (R φ).val.map (p i) * f i = f i * (R φ).val.map (p i) := by
      rw [cm C p hcj i hφH]
      simp only [hf, mul_assoc]
      rw [← mul_assoc (X i).val ((X i)⁻¹).val, Units.mul_inv, Matrix.one_mul,
        ← mul_assoc (X i).val ((X i)⁻¹).val, Units.mul_inv, Matrix.one_mul, ← mul_assoc (ρ i φ).val,
        he3 i φ hφ, mul_assoc]
    have cy : Commute (y.map (p i)) (f i) := by
      rw [e2]
      show _ * _ = _ * _
      rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.sub_mul, Matrix.mul_sub, comm, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.one_mul, Matrix.mul_one]
    have ym : HasEntriesInIdeal (maximalIdeal (T i).R) (y.map (p i) - f i) := by
      have e3 : y.map (p i) - f i = p i c • ((R φ).val.map (p i) - (p i a • f i + p i b • (1 - f i))) := by
        have hc' : p i c * (p i a - p i b) = 1 := by rw [← map_sub, ← map_mul, hc, map_one]
        rw [e2]
        calc p i c • ((R φ).val.map (p i) - p i b • 1) - f i
            = p i c • ((R φ).val.map (p i) - p i b • 1) - (p i c * (p i a - p i b)) • f i := by rw [hc', one_smul]
          _ = _ := by module
      rw [e3]; exact Mm_smul_of_Mm _ (Zm i)
    obtain ⟨K, hK⟩ := nilp (T i)
    rw [e1]
    refine idem_eq hK ?_ (fid i) (cy.pow_left N).eq ?_
    · have h0 : (y ^ N * y ^ N).map (p i) = (y ^ N).map (p i) := by rw [hN]
      rw [matrix_map_ringHom_mul, e1] at h0
      exact h0
    · obtain ⟨k, rfl⟩ : ∃ k, N = k + 1 := ⟨N - 1, by omega⟩
      have := Mm_pow_sub_pow ym (k + 1)
      rwa [fpow] at this
  refine ⟨y ^ N, hN, ?_, fun g hg => ?_, fun g hg => ?_, fun x z => ?_⟩
  · refine eqI p inj fun i => ?_
    have t1 : (f i).trace = 1 := by
      simp only [hf]
      rw [Matrix.trace_mul_comm, ← mul_assoc, Units.mul_inv, Matrix.one_mul]
      exact he2 i
    rw [map_one, tr_map, key i, t1]
  · refine matrix_ext_of_map_projections C p inj fun i => ?_
    rw [matrix_map_ringHom_mul, matrix_map_ringHom_mul, key, cm C p hcj i (hH hg)]
    simp only [hf, mul_assoc]
    rw [← mul_assoc (X i).val ((X i)⁻¹).val, Units.mul_inv, Matrix.one_mul,
      ← mul_assoc (X i).val ((X i)⁻¹).val, Units.mul_inv, Matrix.one_mul, ← mul_assoc (ρ i g).val,
      he3 i g hg, mul_assoc]
  · refine matrix_ext_of_map_projections C p inj fun i => ?_
    rw [cm C p hcj i (hIH hg), he4 i g hg, matrix_map_ringHom_add₂, map_smul', map_smul', matrix_map_ringHom_sub₂, matrix_map_ringHom_one₂, key, Matrix.mul_add,
      Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub,
      Matrix.sub_mul, Matrix.mul_one, Units.inv_mul]
  · refine (hm _).2 fun i => ?_
    have e6 : ((R φ).val - (a • y ^ N + b • (1 - y ^ N))).map (p i) =
        (R φ).val.map (p i) - (p i a • f i + p i b • (1 - f i)) := by
      rw [matrix_map_ringHom_sub₂, matrix_map_ringHom_add₂, map_smul', map_smul', matrix_map_ringHom_sub₂, matrix_map_ringHom_one₂, key]
    have := Zm i x z
    rw [← e6] at this
    exact this
end
end LocalGlobalTorsion.T.RepresentationGluing
end
end
section

open CharactersWithLocalConditions LocalLiftingRing LocalLiftingRing.A IsLocalRing Polynomial NumberField
open AutomorphyLiftingStatement hiding Pl
open scoped Matrix Classical
open UnitaryLift (cP)
open TameTaylorWilesSystems (Pl Fv)
set_option linter.unusedSectionVars false

noncomputable section
namespace LocalGlobalTorsion.T.RepresentationGluing
variable {l : ℕ} [Fact l.Prime] {E E' : Cf l} {F : Fld} [NumberField F] [IsCMField F] {D : PGL2HeckeData F E}

structure TypedGaloisConditions (D : PGL2HeckeData F E) (ρb : Rep 2 (kl l)) (w₀ : Pl F) (X : Finset (Pl F)) (A : CompleteNoetherianLocalAlgebra E') (ev : D.T₀ →+* A.R)
    (ρ : Rep 2 A.R) : Prop where
  lift : IsLift E' (Gal F) ρb (maximalIdeal A.R) ρ
  det : ∀ g ∈ Gal F, algebraMap _ A.R (PolarisedDeformation.integralCyclotomicChar E' g) * (ρ g).val.det = 1
  unr : ∀ w ∉ D.Y ∪ X, w ∉ UnitaryTraceFormula.ovP F l → ∀ P, TameTaylorWilesSystems.Ov w P → Unram F P ρ
  tr : ∀ w ∉ D.B ∪ X, cP (E := F) w ≠ w → ∀ P φ, TameTaylorWilesSystems.Ov w P → IsFrob F P φ → (ρ φ⁻¹).val.trace = ev (D.t w)
  tw : ∀ w, TWp D ρb w → TWp D ρb (cP (E := F) w) → ∀ P φ (α β : OE E'), TameTaylorWilesSystems.Ov w P → IsFrob F P φ →
    (α : Ql l) = D.u w → α * β = 1 →
    TaylorWilesSplitCondition F P φ⁻¹ α β A ρ (fun g => ev (D.s (D.d w 0 (TameTaylorWilesSystems.rc w P g)))) fun g => ev (D.s (D.d w 1 (TameTaylorWilesSystems.rc w P g)))
  ih : ∀ w ∈ D.Y, (∀ P, TameTaylorWilesSystems.Ov w P ∨ TameTaylorWilesSystems.Ov (cP (E := F) w) P → ∀ g ∈ loc F P, ρb g = 1) →
    (∃ n : ℕ, n.Prime ∧ n ≠ l ∧ 2 < n ∧ qw w ≡ 1 [MOD n]) → ∀ P, TameTaylorWilesSystems.Ov w P →
    Ihc F P ρ (fun g => ev (D.s (D.d w 0 (TameTaylorWilesSystems.rc w P g)))) fun g => ev (D.s (D.d w 1 (TameTaylorWilesSystems.rc w P g)))

theorem sub_algebraMap_mem_maximalIdeal_of_isResidue (hEE : E ≤ E') (T : CompleteNoetherianLocalAlgebra E') {a : T.R} {o : OE E} (h : Rsd T a (rs E o)) :
    a - algebraMap _ _ (inO hEE o) ∈ maximalIdeal T.R := by
  obtain ⟨o', h1, h2⟩ := h
  have h3 : algebraMap (OE E') T.R (o' - inO hEE o) ∈ maximalIdeal T.R := by
    refine T.lam _ (residue_eq_zero_iff_norm_lt_one₃.1 ?_)
    rw [map_sub, h2, rs_inO_eq_rs, sub_self]
  have := add_mem h1 h3
  rwa [map_sub, sub_add_sub_cancel] at this

section
variable {ι : Ql l ≃+* ℂ} {ρb : Rep 2 (kl l)} {w₀ : Pl F} {X : Finset (Pl F)} {I : Type} [Finite I] [Nonempty I]
  (c : I → Pc D E') (hP : ∀ i, PieceHypotheses ι ρb (c i) w₀ X)
include hP

theorem exists_eval_sub_algebraMap_mem_maximalIdeal (x : D.T₀) : ∃ o : OE E, ∀ i, (c i).ev (x - algebraMap _ _ o) ∈ maximalIdeal (c i).T.R := by
  obtain ⟨i₀⟩ := ‹Nonempty I›
  have hk := (hP i₀).ok
  let S : Subalgebra (OE E) D.T₀ :=
    { carrier := {x | ∃ o : OE E, ∀ i, (c i).ev (x - algebraMap _ _ o) ∈ maximalIdeal (c i).T.R}
      mul_mem' := fun {a b} ⟨o, ho⟩ ⟨o', ho'⟩ => ⟨o * o', fun i => by
        have e : a * b - algebraMap (OE E) D.T₀ (o * o') =
            a * (b - algebraMap _ _ o') + algebraMap _ _ o' * (a - algebraMap _ _ o) := by rw [map_mul]; ring
        rw [e, map_add, map_mul, map_mul]
        exact add_mem (Ideal.mul_mem_left _ _ (ho' i)) (Ideal.mul_mem_left _ _ (ho i))⟩
      add_mem' := fun {a b} ⟨o, ho⟩ ⟨o', ho'⟩ => ⟨o + o', fun i => by
        have e : a + b - algebraMap (OE E) D.T₀ (o + o') = (a - algebraMap _ _ o) + (b - algebraMap _ _ o') := by
          rw [map_add]; ring
        rw [e, map_add]; exact add_mem (ho i) (ho' i)⟩
      algebraMap_mem' := fun o => ⟨o, fun i => by simp⟩ }
  have hgen : Algebra.adjoin (OE E) (Set.range D.s ∪ D.t '' {w | w ∉ D.B ∧ cP (E := F) w ≠ w}) ≤ S := by
    refine Algebra.adjoin_le ?_
    rintro _ (⟨z, rfl⟩ | ⟨w, ⟨hw, hc⟩, rfl⟩)
    · refine ⟨D.e z, fun i => ?_⟩
      have := sub_algebraMap_mem_maximalIdeal_of_isResidue (hP i).le _ ((hP i).pc.dia z)
      rwa [map_sub, (hP i).pc.alg (D.e z) (inO (hP i).le (D.e z)) rfl]
    · obtain ⟨P, hPm, hPw⟩ := WeilDeligneTheory.exists_over F w
      have := hPm
      obtain ⟨φ, hφ⟩ := WeilDeligneTheory.ex_frob F P
      have hO := (hP i₀).res.ovr
      have hmem : (ρb φ⁻¹).val.trace ∈ (rs E).range := by
        have h1 := hO.2.2 φ⁻¹ (inv_mem hφ.1)
        simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_two]
        exact add_mem (h1 0 0) (h1 1 1)
      obtain ⟨o, ho⟩ := hmem
      refine ⟨o, fun i => ?_⟩
      have h2 := (hP i).pc.res w hw hc P φ ⟨hPm, hPw⟩ hφ
      rw [← ho] at h2
      have := sub_algebraMap_mem_maximalIdeal_of_isResidue (hP i).le _ h2
      rwa [map_sub, (hP i).pc.alg o (inO (hP i).le o) rfl]
  rw [hk.gen] at hgen
  exact hgen (Algebra.mem_top (x := x))

theorem eval_algebraMap_mem_maximalIdeal_of_norm_lt_one (o : OE E) (ho : ‖(o : Ql l)‖ < 1) (i : I) :
    (c i).ev (algebraMap _ _ o) ∈ maximalIdeal (c i).T.R := by
  rw [(hP i).pc.alg o (inO (hP i).le o) rfl]
  exact (c i).T.lam _ ho

theorem tr_run (ρ : ∀ i, Rep 2 (c i).T.R) (hT : ∀ i, PieceType₂ D ρb w₀ X (c i).T (c i).ev (ρ i)) {g : G}
    (hg : g ∈ Gal F) : ∃ x : D.T₀, ∀ i, (ρ i g).val.trace = (c i).ev x := by
  obtain ⟨i₀⟩ := ‹Nonempty I›
  have hcm := (hP i₀).res.bs.2.2
  have : ∀ i, Finite (c i).T.R := fun i => (hP i).pc.fin
  obtain ⟨s, ⟨w, P, φ, hw, hc, hO, hφ, rfl⟩, hs⟩ := near (A := fun i => (c i).T) (ρ := ρ) _
    (GeometricFrobeniusDensity.dens hcm (D.B ∪ X)) (by rintro _ ⟨w, P, φ, -, -, -, hφ, rfl⟩; exact inv_mem hφ.1)
    (fun i => (hT i).lift.cont) (fun i => (hT i).lift.hom) hg
  exact ⟨D.t w, fun i => by rw [← hs i]; exact (hT i).tr w hw hc P φ hO hφ⟩
end
end LocalGlobalTorsion.T.RepresentationGluing
end
end
section

open CharactersWithLocalConditions LocalLiftingRing LocalLiftingRing.A IsLocalRing Polynomial NumberField
open AutomorphyLiftingStatement hiding Pl
open scoped Matrix Classical
open UnitaryLift (cP)
open TameTaylorWilesSystems (Pl Fv)
set_option linter.unusedSectionVars false

noncomputable section
namespace LocalGlobalTorsion.T.RepresentationGluing
variable {l : ℕ} [Fact l.Prime] {E E' : Cf l} {F : Fld} [NumberField F] [IsCMField F] {D : PGL2HeckeData F E}

structure GluedHeckeRep (D : PGL2HeckeData F E) (ρb : Rep 2 (kl l)) (w₀ : Pl F) (X : Finset (Pl F)) {I : Type} (c : I → Pc D E')
    (ρ : ∀ i, Rep 2 (c i).T.R) (A : CompleteNoetherianLocalAlgebra E) (ev : D.T₀ →ₐ[OE E] A.R) (R : Rep 2 A.R)
    (p : ∀ i, A.R →+* (c i).T.R) (Y : ∀ i, GL (Fin 2) (c i).T.R) : Prop where
  fin : Finite A.R
  surj : Function.Surjective ev
  ker : RingHom.ker ev = ⨅ i, RingHom.ker (c i).ev
  typ : TypedGaloisConditions D ρb w₀ X A (ev : D.T₀ →+* A.R) R
  inj : ∀ x, (∀ i, p i x = 0) → x = 0
  max : ∀ x, x ∈ maximalIdeal A.R ↔ ∀ i, p i x ∈ maximalIdeal (c i).T.R
  alg : ∀ i (o : OE E) (o' : OE E'), (o : Ql l) = o' → p i (algebraMap _ _ o) = algebraMap _ _ o'
  evaluationAux : ∀ i x, p i (ev x) = (c i).ev x
  cj : ∀ i, ∀ g ∈ Gal F, ρ i g = Y i * Matrix.GeneralLinearGroup.map (p i) (R g) * (Y i)⁻¹

section
variable {ι : Ql l ≃+* ℂ} {ρb : Rep 2 (kl l)} {w₀ : Pl F} {X : Finset (Pl F)} {I : Type} [Finite I] [Nonempty I]
  (c : I → Pc D E') (hP : ∀ i, PieceHypotheses ι ρb (c i) w₀ X)
  (ρ : ∀ i, Rep 2 (c i).T.R) (hT : ∀ i, PieceType₂ D ρb w₀ X (c i).T (c i).ev (ρ i))
include hP hT

theorem run : ∃ (A : CompleteNoetherianLocalAlgebra E) (ev : D.T₀ →ₐ[OE E] A.R) (R : Rep 2 A.R) (p : ∀ i, A.R →+* (c i).T.R)
    (Y : ∀ i, GL (Fin 2) (c i).T.R), GluedHeckeRep D ρb w₀ X c ρ A ev R p Y := by
  obtain ⟨i₀⟩ := ‹Nonempty I›
  have : ∀ i, Finite (c i).T.R := fun i => (hP i).pc.fin
  have hres := exists_eval_sub_algebraMap_mem_maximalIdeal c hP
  have hlam := fun o ho i => eval_algebraMap_mem_maximalIdeal_of_norm_lt_one c hP o ho i
  have hEE := (hP i₀).le
  have halg : ∀ i (o : OE E) (o' : OE E'), (o : Ql l) = o' → (c i).ev (algebraMap _ _ o) = algebraMap _ _ o' :=
    fun i => (hP i).pc.alg
  have htr := fun g (hg : g ∈ Gal F) => tr_run c hP ρ hT hg
  choose t' ht' using htr
  let t : G → D.T₀ := fun g => if hg : g ∈ Gal F then t' g hg else 0
  have ht : ∀ g ∈ Gal F, ∀ i, (ρ i g).val.trace = (c i).ev (t g) := fun g hg i => by
    simp only [t, hg, dite_true]; exact ht' g hg i
  obtain ⟨R, hRh, hRr, -, hRc⟩ := ex_R (fun i => (c i).T) (fun i => (c i).ev) hres hlam hEE halg
    (hP i₀).res.ovr (hP i₀).res.irr ρ (fun i => (hT i).lift) t ht
  choose Y hY using hRc
  let A := GluedCoefficientRing (fun i => (c i).T) (fun i => (c i).ev) hres hlam
  let p := prA (fun i => (c i).T) (fun i => (c i).ev) hres hlam
  have inj := eq_zero_of_forall_prA_eq_zero (fun i => (c i).T) (fun i => (c i).ev) hres hlam
  have hm := fun x => mem_maximalIdeal_iff_forall_prA (fun i => (c i).T) (fun i => (c i).ev) hres hlam (x := x)
  have pal : ∀ i (o : OE E), p i (algebraMap _ _ o) = algebraMap _ _ (inO hEE o) := fun i o =>
    (projection_algebraMap_eq_eval_algebraMap _ _ hres hlam i o).trans (halg i o _ rfl)
  have : Finite A.R := finite_pieceQuotient (fun i => (c i).T) (fun i => (c i).ev)
  refine ⟨A, evA _ _ hres hlam, R, p, Y, ⟨this, evA_surjective _ _ hres hlam, ker_evA_eq_iInf _ _ hres hlam, ?_, inj, hm,
    fun i o o' h => (projection_algebraMap_eq_eval_algebraMap _ _ hres hlam i o).trans (halg i o o' h), fun i x => rfl, hY⟩⟩
  refine ⟨⟨hRh, fun N => ?_, fun g hg a b => ?_⟩, fun g hg => ?_, fun w hw hwl P hO g hg => ?_,
    fun w hw hc P φ hO hφ => ?_, fun w h1 h2 P φ α β hO hφ hα hαβ => ?_, fun w hw hρb hn P hO g hg => ?_⟩
  · have hU := fun i => loc_const (c i).T (hT i).lift.cont
    choose U hU1 hU2 using hU
    refine ⟨⋂ i, U i, Filter.iInter_mem.2 hU1, fun g hg hgF a b => ?_⟩
    rw [eq_one_of_forall_rep_eq_one p inj hY hgF fun i => hU2 i g (Set.mem_iInter.1 hg i) hgF]
    simp
  · obtain ⟨o, ho⟩ := A.res ((R g).val a b)
    refine ⟨o, ho, ?_⟩
    rw [← (residueMap_eq_iff_sub_mem_maximalIdeal A).2 ho]
    have := congrArg (fun u : GL (Fin 2) (kl l) => u.val a b) (hRr g hg)
    simpa [map_val] using this
  · refine eqI p inj fun i => ?_
    rw [map_mul, map_one, projection_det_eq_det p hY i hg, pal]
    exact (hT i).det g hg
  · exact eq_one_of_forall_rep_eq_one p inj hY hg.2 fun i => (hT i).unr w hw hwl P hO g hg
  · exact eqI p inj fun i => (trI p hY i (inv_mem hφ.1)).trans ((hT i).tr w hw hc P φ hO hφ)
  · have := hO.1
    have hφd : φ⁻¹ ∈ loc F P := (loc F P).inv_mem ⟨EtaleCohomologyTheory.Frob.frob_mem_dec hφ, hφ.1⟩
    have hne : rs E α ≠ rs E β := by
      intro e
      have hαu : α = D.u w := Subtype.ext hα
      apply h1.2.1
      rw [← hαu, sq]
      nth_rewrite 2 [e]
      rw [← map_mul, hαβ, map_one]
    have hu : IsUnit (α - β) := unit_iff.2 fun h => hne (sub_eq_zero.1 (by rw [← map_sub]; exact residue_eq_zero_iff_norm_lt_one₃.2 h))
    have hu' : IsUnit (algebraMap (OE E) A.R α - algebraMap (OE E) A.R β) := by
      rw [← map_sub]; exact hu.map _
    have hαβ' : inO hEE α * inO hEE β = 1 := Subtype.ext (by
      have := congrArg (fun x : OE E => (x : Ql l)) hαβ
      simpa [inO] using this)
    refine tw_desc A p inj hm hY hφd inf_le_right inf_le_right _ _ hu' _ _ fun i => ?_
    obtain ⟨e, e1, e2, e3, e4, e5⟩ := (hT i).tw w h1 h2 P φ (inO hEE α) (inO hEE β) hO hφ hα hαβ'
    refine ⟨e, e1, e2, e3, e4, ?_⟩
    rw [pal, pal]
    exact e5
  · refine polynomial_ext_of_map_projections p inj fun i => ?_
    rw [cpI p hY i hg.2, Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_sub, Polynomial.map_X,
      Polynomial.map_C, Polynomial.map_C]
    exact (hT i).ih w hw hρb hn P hO g hg
end
end LocalGlobalTorsion.T.RepresentationGluing
end
end
