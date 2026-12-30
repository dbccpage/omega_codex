import Gln.ArtinConjecture.GaloisFields.Families.GroundFieldChange.BaseChangeData
import Gln.ArtinConjecture.GaloisFields.Parts.AuxiliaryFamily
import Gln.ArtinConjecture.GaloisFields.Families.SolubleDescent.FormPredicates
import Gln.ArtinConjecture.GaloisFields.Families.InvariantForms.InvariantPoints
import Gln.ArtinConjecture.GaloisFields.Families.AxisConstruction.ValueAtPlace
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Polynomial Topology
noncomputable section
namespace ArtinGaloisProofs.OldPointHeckePolynomials
open ArtinGalois.Fam
open DworkFamily.St (Fld Ql)

section places
variable {K K' : Fld} [NumberField K] [NumberField K']

theorem fin_over (Z : Set (RamanujanSelberg.Pl K)) (hZ : Z.Finite) :
    ∀ᶠ w' : RamanujanSelberg.Pl K' in cofinite, ∀ z ∈ Z, ¬ PlaceLiesAbove w' z := by
  have hf : ∀ z : RamanujanSelberg.Pl K, {w' : RamanujanSelberg.Pl K' | ((Ideal.absNorm z.asIdeal : ℕ) : 𝓞 K') ∈ w'.asIdeal}.Finite := by
    intro z
    have h0 : Ideal.absNorm z.asIdeal ≠ 0 := fun h => z.ne_bot (Ideal.absNorm_eq_zero_iff.1 h)
    refine (Ideal.finite_factors (I := Ideal.span {((Ideal.absNorm z.asIdeal : ℕ) : 𝓞 K')}) ?_).subset fun u hu => ?_
    · rw [Ne, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot]
      exact_mod_cast h0
    · exact Ideal.dvd_span_singleton.2 hu
  refine ((hZ.biUnion fun z _ => hf z).subset ?_)
  intro w' hw'
  have hw'' : ¬ ∀ z ∈ Z, ¬ PlaceLiesAbove w' z := hw'
  push Not at hw''
  obtain ⟨z, hz, ho⟩ := hw''
  refine Set.mem_biUnion hz ?_
  exact (ArtinGaloisProofs.FamilyBaseChangeExistence.natCast_mem ho _).1 (Ideal.absNorm_mem _)

end places

variable {B : Base} {D : Datum B} {c : Coef B}

theorem off_ae : ∀ᶠ w : RamanujanSelberg.Pl D.K in cofinite, Off D fun _ => w := by
  filter_upwards [ArtinGaloisProofs.f7_71.eventually_not_in_badPlaces (D := D) 0] with w hw
  exact ArtinGaloisProofs.AnchorFamilyExistence.off_const (⟨w, hw⟩ : PlaceOutsideLevel D 0)

theorem map_HW_const_eq_satake_poly (hO : CoefficientRingProperties) {χ : Arith D} {φ : RamanujanSelberg.G D.K D.N → ℂ} {y : bT D c →+* Ql B.p}
    (h : LimOf χ y fun _ => φ) {w : RamanujanSelberg.Pl D.K} (hw : Off D fun _ => w) {a : Multiset ℂ} (ha : HasSatakeParameters₂ w φ a) :
    (LimitHeckePolynomial₂ D c fun _ => w).map y = hp B a := by
  obtain ⟨f, hf, hl⟩ := h
  ext k
  rw [coeff_map]
  refine tendsto_nhds_unique (ArtinGaloisProofs.AnchorFamilyExistence.tendsto_coeff_Hn_coeff_HW hw hl k) (tendsto_const_nhds.congr' ?_)
  filter_upwards [hw, hf] with n hn hn'
  rw [dif_pos hn]
  obtain ⟨ψ, hψ, hne, hsat⟩ := ha
  exact (ArtinGaloisProofs.AnchorFamilyExistence.map_coeff_heckePolynomial_of_satake hO ⟨w, hn⟩ (f n) a hsat.1 (fun i h0 h1 => hn'.2.2 ⟨w, hn⟩ i a h0 h1 ⟨ψ, hψ, hne, hsat⟩) k).symm

theorem hp_inj (w : RamanujanSelberg.Pl D.K) {a b : Multiset ℂ} (ha : a.card = D.N) (hb : b.card = D.N) (h : hp B a = hp B b) :
    a = b := by
  refine ArtinGaloisProofs.f7_71.sat_ext w ha hb fun i _ _ => ?_
  have e := congrArg (fun P : (Ql B.p)[X] => P.coeff i) h
  simp only [ArtinGaloisProofs.F10_one.hp_coeff] at e
  have e2 : a.esymm i = b.esymm i :=
    B.iC.symm.injective (mul_left_cancel₀ (pow_ne_zero _ (neg_ne_zero.2 one_ne_zero)) e)
  simp only [ArtinGaloisProofs.f7_71.evV, e2]

theorem nonAbS_congr {n : ℕ} {H H' : RamanujanSelberg.Pl D.K → (Ql B.p)[X]} (h : NonAbS n H) (he : ∀ᶠ w in cofinite, H' w = H w) :
    NonAbS n H' := by
  obtain ⟨w, α, hw, h1, h2⟩ := h
  refine ⟨w, α, hw, ?_, h2⟩
  have ht : Tendsto w atTop cofinite := Nat.cofinite_eq_atTop ▸ hw.1.tendsto_cofinite
  filter_upwards [h1, ht.eventually he] with m hm hm'
  rw [hm', hm]

end ArtinGaloisProofs.OldPointHeckePolynomials
