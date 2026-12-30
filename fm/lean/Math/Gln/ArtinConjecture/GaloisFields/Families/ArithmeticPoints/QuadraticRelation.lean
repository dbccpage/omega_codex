import Gln.ArtinConjecture.GaloisFields.Families.ArithmeticPoints.IsobaricPoint
import Gln.ArtinConjecture.GaloisFields.Families.BasePointForm.EvaluationLemmas
import Gln.ArtinConjecture.GaloisFields.Families.DihedralFamily.TrivialEvaluation
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField IsDedekindDomain Filter Polynomial Topology
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.HeckePointsOverArithmetic
open ArtinGalois.Fam ArtinGalois.Fam.HeckePolysInterpolate ArtinGalois.Fam.HeckePointsOverArithmetic
open DworkFamily.St (Fld Qb Zb Ql AbsGaloisRat Gal IsFrob)

variable {B : Base}

theorem multiset_eq_of_prod_one_sub_C_mul_X_eq₂ {F : Type} [Field F] {s t : Multiset F} (hc : Multiset.card s = Multiset.card t)
    (h : (s.map fun c => 1 - C c * X).prod = (t.map fun c => 1 - C c * X).prod) : s = t := by
  have he : ∀ i, s.esymm i = t.esymm i := by
    intro i
    have := congrArg (fun P => P.coeff i) h
    simp only [ArtinGaloisProofs.OffPSatakeIntegrality.prod_coeff] at this
    exact mul_left_cancel₀ (pow_ne_zero _ (neg_ne_zero.2 one_ne_zero)) this
  have hp : (s.map fun a => X - C a).prod = (t.map fun a => X - C a).prod := by
    rw [Multiset.prod_X_sub_X_eq_sum_esymm, Multiset.prod_X_sub_X_eq_sum_esymm, hc]
    simp only [he]
  have := congrArg Polynomial.roots hp
  rwa [Polynomial.roots_multiset_prod_X_sub_C, Polynomial.roots_multiset_prod_X_sub_C] at this

theorem hp_eq (a : Multiset ℂ) : hp B a = ((a.map B.iC.symm).map fun c => 1 - C c * X).prod := by
  rw [hp, Multiset.map_map]; rfl

theorem pow_rel {R : Type} [CommRing R] {N k : ℕ} (y : R →+* Ql B.p) {P Q : R[X]} (h : PowRoots N k P Q)
    (a : Multiset ℂ) (ha : P.map y = hp B a) (hcard : Multiset.card a = N) : Q.map y = hp B (a.map (· ^ k)) := by
  obtain ⟨β, h1, h2⟩ := h (Ql B.p) y
  have hs : a.map B.iC.symm = (Finset.univ.val.map β) := by
    refine multiset_eq_of_prod_one_sub_C_mul_X_eq₂ ?_ ?_
    · simp [hcard]
    · rw [← hp_eq, ← ha, h1, Finset.prod_eq_multiset_prod, Multiset.map_map]; rfl
  rw [h2, hp_eq, Multiset.map_map, Finset.prod_eq_multiset_prod]
  have : (a.map (B.iC.symm ∘ fun z => z ^ k)) = (Finset.univ.val.map β).map (· ^ k) := by
    rw [← hs, Multiset.map_map]; congr 1; funext z; simp
  have e2 : (a.map (· ^ k)).map ((fun c => 1 - C c * X) ∘ B.iC.symm) =
      (a.map (B.iC.symm ∘ fun z => z ^ k)).map (fun c => 1 - C c * X) := by
    rw [Multiset.map_map, Multiset.map_map]; rfl
  rw [e2, this, Multiset.map_map, Multiset.map_map]; rfl

theorem prime_notMem_asIdeal_of_over {K K' : Fld} [NumberField K] [NumberField K'] {w' : RamanujanSelberg.Pl K'} {w : RamanujanSelberg.Pl K} (h : PlaceLiesAbove w' w)
    (hw' : (B.p : 𝓞 K') ∉ w'.asIdeal) : (B.p : 𝓞 K) ∉ w.asIdeal := by
  obtain ⟨Q, -, h1, h2⟩ := h
  intro hp
  rw [← h2, Ideal.mem_comap, map_natCast] at hp
  exact hw' (by rw [← h1, Ideal.mem_comap, map_natCast]; exact hp)

theorem off_of {D' : Datum B} (hr : D'.r = 0) (hS0 : D'.S0p) (w : RamanujanSelberg.Pl D'.K)
    (hw : (B.p : 𝓞 D'.K) ∉ w.asIdeal) : Off D' (fun _ => w) := by
  refine Eventually.of_forall fun n => ?_
  rintro ⟨v, hv, hov⟩
  rcases hv with hv | hv
  · have := (hS0 v).1 hv
    obtain ⟨Q, -, h1, h2⟩ := hov
    rw [← h2, Ideal.mem_comap, map_natCast] at this
    exact hw (by rw [← h1, Ideal.mem_comap, map_natCast]; exact this)
  · unfold Datum.AuxiliaryPlaceSet₂ at hv
    split_ifs at hv with hn
    · exact hv
    · obtain ⟨i, -⟩ := hv
      exact (Fin.elim0 (hr ▸ i))

theorem k2_rel [CanP] (D : Datum B) (A : F0 D) (c : Coef B) (hS0 : D.S0p) (hV : A.ValIn c)
    (K2 : Fld) [NumberField K2] (h2 : D.kF ≤ K2) (hK2 : A.IsCharFieldExtension K2) (L : DatumLiesOver (D.noR D.K (kF_le D)) (D.noR K2 h2))
    {𝔊1 : Loci (D.noR D.K (kF_le D)) c} {φ1 : RamanujanSelberg.G D.K D.N → ℂ} (𝓕1 : FamilyThroughAnchor 𝔊1 φ1)
    {𝔊2 : Loci (D.noR K2 h2) c} {φ2 : RamanujanSelberg.G K2 D.N → ℂ} (𝓕2 : FamilyThroughAnchor 𝔊2 φ2)
    (f : 𝓕2.TT →+* 𝓕1.TT) (α : 𝓕2.TT →+* A.AxisIwasawaAlgebra c) (hBC : IsFamilyBaseChangeMap 𝓕2 𝓕1 L f)
    (hαH : ∀ (w : RamanujanSelberg.Pl K2) P f, (B.p : 𝓞 K2) ∉ w.asIdeal → Lies P w → IsFrob K2 P f →
      (𝓕2.FamilyHeckePolynomial fun _ => w).map α = (A.InducedAxisMatrix c f⁻¹).charpolyRev)
    (η : A.Wax →* (Ql B.p)ˣ) (e : A.AxisIwasawaAlgebra c →+* Ql B.p) (y : 𝓕1.TT →+* Ql B.p) (he : A.EvI η e) (hy : y.comp f = e.comp α)
    (w' : RamanujanSelberg.Pl K2) (w : RamanujanSelberg.Pl D.K) (k : ℕ) (a : Multiset ℂ) (P : Ideal Zb) (g : AbsGaloisRat)
    (hw' : (B.p : 𝓞 K2) ∉ w'.asIdeal) (hov : LiesOverWithResidueDegree w' w k) (hL : Lies P w') (hfr : IsFrob K2 P g)
    (ha : (𝓕1.FamilyHeckePolynomial fun _ => w).map y = hp B a) (hcard : Multiset.card a = B.p) :
    hp B (a.map (· ^ k)) = (IR A η g⁻¹).charpolyRev := by
  have hw := prime_notMem_asIdeal_of_over hov.1 hw'
  have hPR := hBC.1.2 (fun _ => w') (fun _ => w) k (off_of (D' := D.noR K2 h2) rfl hS0 w' hw')
    (off_of (D' := D.noR D.K (kF_le D)) rfl hS0 w hw) (Eventually.of_forall fun _ => hov)
  have key := pow_rel y hPR a ha hcard
  have hginv : g⁻¹ ∈ Gal D.K := inv_mem ((hK2 g).1 hfr.1).1
  rw [← key, Polynomial.map_map, hy, ← Polynomial.map_map, hαH w' P g hw' hL hfr, ArtinGaloisProofs.OffPSatakeIntegrality.map_charpolyRev,
    ← ArtinGaloisProofs.HeckePolysInterpolate.indRep_val A c hV he hginv]

end ArtinGaloisProofs.HeckePointsOverArithmetic
