import Gln.ArtinConjecture.SolubleLayers.Main.Defs
import Gln.ArtinConjecture.GaloisFields.Statements.FamilyAssembly.LargeScalars
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.BasePoint.PlacesAboveP
set_option autoImplicit false

open scoped Classical Pointwise NumberField
open NumberField
open DworkFamily.St (Fld Qb Zb Ql AbsGaloisRat Gal DecompositionGroupAt)
open ArtinGalois.Data (I1 I2 I3 I4 I5 I6 I7 I8 I9 AuxiliaryFieldDatum ReflectionTowerDatum LieOverSamePlace Over sqrtF)
noncomputable section
namespace ArtinGaloisProofs.BaseDataConstruction

variable {d1 : I1} (d2 : I2 d1)

abbrev s1 : Qb := ArtinGalois.Data.sq (-(d2.q1 : ℚ))

theorem q1_pos : 0 < d2.q1 := d2.prime.1.pos

theorem s1_mem : s1 d2 ∈ d2.E := IntermediateField.mem_adjoin_simple_self ℚ _

theorem finrank_E : Module.finrank ℚ d2.E = 2 := by
  show Module.finrank ℚ (IntermediateField.adjoin ℚ {s1 d2}) = 2
  rw [IntermediateField.adjoin.finrank (Algebra.IsIntegral.isIntegral (R := ℚ) (s1 d2))]
  have hm : (Polynomial.X ^ 2 - Polynomial.C (-(d2.q1 : ℚ))).Monic := Polynomial.monic_X_pow_sub_C _ two_ne_zero
  have hd : (Polynomial.X ^ 2 - Polynomial.C (-(d2.q1 : ℚ))).natDegree = 2 := Polynomial.natDegree_X_pow_sub_C
  have hi : Irreducible (Polynomial.X ^ 2 - Polynomial.C (-(d2.q1 : ℚ))) := by
    rw [Polynomial.irreducible_iff_roots_eq_zero_of_degree_le_three (by rw [hd]) (by rw [hd]; norm_num)]
    refine Multiset.eq_zero_of_forall_notMem fun r hr => ?_
    rw [Polynomial.mem_roots hm.ne_zero] at hr
    simp only [Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C] at hr
    have : (0 : ℚ) < (d2.q1 : ℚ) := by exact_mod_cast q1_pos d2
    nlinarith [sq_nonneg r]
  have e := minpoly.eq_of_irreducible_of_monic hi (x := s1 d2) (by simp [ArtinGaloisProofs.InducedHodgeTateWeightStep.sq_sq]) hm
  rw [← e, hd]

theorem isTotallyComplex_E : IsTotallyComplex d2.E := ⟨fun w => by
  rw [← InfinitePlace.not_isReal_iff_isComplex, InfinitePlace.isReal_iff]
  intro hw
  let s : d2.E := ⟨s1 d2, s1_mem d2⟩
  have h2 : (w.embedding s) ^ 2 = ((-(d2.q1 : ℚ) : ℚ) : ℂ) := by
    rw [← map_pow, show s ^ 2 = algebraMap ℚ d2.E (-(d2.q1 : ℚ)) from Subtype.ext (ArtinGaloisProofs.InducedHodgeTateWeightStep.sq_sq _),
      eq_ratCast, map_ratCast]
  have hi : (w.embedding s).im = 0 := Complex.conj_eq_iff_im.1 (RingHom.congr_fun hw s)
  have h3 := congrArg Complex.re h2
  rw [pow_two, Complex.mul_re, hi, Complex.ratCast_re] at h3
  have : (0 : ℝ) < (d2.q1 : ℝ) := by exact_mod_cast q1_pos d2
  push_cast at h3
  nlinarith [mul_self_nonneg (w.embedding s).re]⟩

variable {p : ℕ} [hpf : Fact p.Prime] {d2}

def placeUnder₄ {P : Ideal Zb} (hP : Over p P) : RamanujanSelberg.Pl d2.E where
  asIdeal := P.under (𝓞 d2.E)
  isPrime := by have := hP.1; infer_instance
  ne_bot := fun h => by
    have hm : (p : 𝓞 d2.E) ∈ P.under (𝓞 d2.E) := by
      rw [Ideal.mem_comap, map_natCast]; exact hP.2
    rw [h, Ideal.mem_bot] at hm
    exact hpf.out.ne_zero (by exact_mod_cast hm)

theorem spl_E (d3 : I3 p d1 d2) :
    ∃ v v' : RamanujanSelberg.Pl d2.E, v ≠ v' ∧ (p : 𝓞 d2.E) ∈ v.asIdeal ∧ (p : 𝓞 d2.E) ∈ v'.asIdeal := by
  obtain ⟨c, hc⟩ := ArtinGaloisProofs.InducedHodgeTateWeightStep.exists_cc
  have hPm : d3.v0.IsMaximal := d3.o0.1
  have hneg : (-(d2.q1 : ℚ)) < 0 := by
    have : (0 : ℚ) < (d2.q1 : ℚ) := by exact_mod_cast q1_pos d2
    linarith
  have hcs := ArtinGaloisProofs.InducedHodgeTateWeightStep.cc_neg hc hneg
  have hQ : Over p (c • d3.v0) := by
    refine ⟨Ideal.map_isMaximal_of_equiv (MulSemiringAction.toRingEquiv AbsGaloisRat Zb c) (p := d3.v0), ?_⟩
    have h := Ideal.smul_mem_pointwise_smul c _ _ d3.o0.2
    rwa [show c • (p : Zb) = (p : Zb) from map_natCast (MulSemiringAction.toRingHom AbsGaloisRat Zb c) p] at h
  refine ⟨placeUnder₄ d3.o0, placeUnder₄ hQ, fun e => ?_, ?_, ?_⟩
  · have h : LieOverSamePlace d2.E (c • d3.v0) d3.v0 := (congrArg IsDedekindDomain.HeightOneSpectrum.asIdeal e).symm
    have := hQ.1.isPrime
    have := hPm.isPrime
    obtain ⟨g, hg, he⟩ := ArtinGaloisProofs.InducedHodgeTateWeightStep.trans_F d2.E (c • d3.v0) d3.v0 h
    have hD : g * c ∈ DecompositionGroupAt d3.v0 := by
      rw [DworkFamily.St.DecompositionGroupAt, MulAction.mem_stabilizer_iff, mul_smul]; exact he.symm
    have hx := d3.split d3.v0 d3.o0.1 d3.o0.2 _ hD 1 (s1 d2)
      ((le_sup_left : d2.E ≤ d2.E ⊔ sqrtF (-(d2.q2 : ℚ))) (s1_mem d2))
    rw [AlgEquiv.one_apply, AlgEquiv.mul_apply, hcs, map_neg, ArtinGaloisProofs.InducedHodgeTateWeightStep.gal_iff.1 hg _ (s1_mem d2),
      neg_eq_iff_add_eq_zero, add_self_eq_zero] at hx
    have := ArtinGaloisProofs.InducedHodgeTateWeightStep.sq_sq (-(d2.q1 : ℚ))
    rw [show ArtinGalois.Data.sq (-(d2.q1 : ℚ)) = 0 from hx, zero_pow two_ne_zero, eq_comm, map_eq_zero] at this
    linarith
  · show (p : 𝓞 d2.E) ∈ d3.v0.under (𝓞 d2.E)
    rw [Ideal.mem_comap, map_natCast]; exact d3.o0.2
  · show (p : 𝓞 d2.E) ∈ (c • d3.v0).under (𝓞 d2.E)
    rw [Ideal.mem_comap, map_natCast]; exact hQ.2

theorem two_le_kappa {d3 : I3 p d1 d2} (d4 : I4 d3) : 2 ≤ d4.κ := by
  have h := Nat.le_of_dvd d4.pos d4.dvd
  have h7 := Nat.pow_le_pow_left d3.ge7 2
  omega

def base {d3 : I3 p d1 d2} (d4 : I4 d3) : ArtinGalois.Fam.Base :=
  haveI := isTotallyComplex_E d2
  { b := d3.b
    p := p
    hp := d3.hb
    h7 := d3.ge7
    κ := d4.κ
    hκ := two_le_kappa d4
    iC := d3.ι
    jp := d3.j
    E := d2.E
    dE := finrank_E d2
    spl := spl_E d3 }

end ArtinGaloisProofs.BaseDataConstruction

theorem ArtinGalois.LargeScalars.dataEx_holds : ArtinGalois.LargeScalars.DataEx := by
  unfold ArtinGalois.LargeScalars.DataEx
  intro p _ d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 h
  exact ⟨ArtinGaloisProofs.BaseDataConstruction.base d4, ⟨d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11, ⟨rfl, rfl, rfl, rfl, rfl⟩, h⟩, rfl, rfl,
    HEq.rfl, HEq.rfl, HEq.rfl, HEq.rfl, HEq.rfl, HEq.rfl, HEq.rfl, HEq.rfl, HEq.rfl, HEq.rfl⟩
