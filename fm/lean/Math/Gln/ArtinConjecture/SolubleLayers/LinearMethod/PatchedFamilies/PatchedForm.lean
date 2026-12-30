import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Families.InducedAxis.HeckePolynomials
import Gln.ArtinConjecture.SolubleLayers.Main.LayerFamilies.Polarised
import Gln.ArtinConjecture.GaloisFields.Statements.AuxiliaryFamily.Defs
noncomputable section
open Filter NumberField
namespace ArtinSoluble.L.PatchedFamilies.PatchedComplexes
open ArtinGalois.Fam (Datum Arith IsForm EvF AbstractLevelHeckeAlgebra)
open Main.LayerFamilies (AuxiliaryFamilyStatements Arch)
variable {J : ArtinGalois.Fam.Base} {D : Datum J} {c : ArtinGalois.Fam.Coef J} {B : Z.Base J.p} {n : ℕ} {χ : Arith D} {φ : RamanujanSelberg.G D.K D.N → ℂ} {π : Z.Form}

variable (D) in
theorem complex : IsTotallyComplex D.K := ⟨fun w =>
  ⟨w.embedding, fun r => IsTotallyComplex.complexEmbedding_not_isReal _ (r.comp (IntermediateField.inclusion D.hEK).toRingHom), w.mk_embedding⟩⟩

variable (D) in
theorem deg_eq : ∃ m, D.β = m + 1 ∧ ArtinGalois.Z.deg D.K D.N = m + 1 := by
  have := complex D
  have e : D.N * (D.N - 1) = (2 * J.b + 1) * J.b * 2 := by rw [show D.N = _ from J.hp, Nat.add_sub_cancel]; ring
  have : 0 < J.b := by have := J.hp; have := J.h7; omega
  obtain ⟨m, h⟩ := Nat.exists_eq_add_one.2 (show 0 < D.β by rw [Datum.β, e, Nat.mul_div_cancel _ two_pos]; positivity)
  refine ⟨m, h, Nat.div_eq_of_eq_mul_left four_pos ?_⟩
  rw [← h, Datum.β, e, Nat.mul_div_cancel _ two_pos, InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces, IsTotallyComplex.nrRealPlaces_eq_zero]
  erw [IsTotallyComplex.finrank D.K]; ring

variable (c) in
theorem isO : ArtinGalois.Z.IsO (ArtinGalois.ZZ.CoefficientSubring c) := by
  have := c.fin
  refine ⟨_, (c.Ep.equivMap (IsScalarTower.toAlgHom _ _ ℂ_[J.p])).toLinearEquiv.finiteDimensional, fun x => ⟨?_, ?_⟩⟩
  · rintro ⟨a, m, rfl⟩; exact ⟨⟨a, m.1, rfl⟩, (norm_algebraMap' ℂ_[J.p] a).trans_le m.2⟩
  · rintro ⟨⟨a, m, rfl⟩, l⟩; exact ⟨a, ⟨m, show ‖a‖ ≤ 1 from (norm_algebraMap' ℂ_[J.p] a).ge.trans l⟩, rfl⟩

theorem coefficientRing_le : ArtinGalois.Z.WittExtendedSubring (ArtinGalois.ZZ.CoefficientSubring c) ≤ ArtinGalois.Fam.Obr (ArtinGalois.Fam.Oof J c.Ep) :=
  sup_le (fun _ m => subset_closure (Subring.subset_closure (.inl m)))
    (closure_mono (Subring.closure_mono fun _ ⟨n, d, e⟩ => .inr ⟨n, (J.fp.out.coprime_iff_not_dvd.2 d).symm, e⟩))

theorem sph (h : IsForm n χ φ) : ArtinGalois.Aut.Sph φ := by_contra fun k => by
  obtain ⟨ψ, m, ne, -⟩ := h.2.2.2.2.1
  simp [ArtinGalois.Aut.SatakeSpan, k, ne] at m

theorem exists_is (hA : Arch) (h : IsForm n χ φ) : ∃ π : Z.Form, π.IsUnitaryFormOf φ := by
  suffices ∀ σ, ∃ (k : Finset ℤ) (ψ : RamanujanSelberg.G D.K D.N → ℂ), RamanujanSelberg.IsCuspForm ψ ∧ (∀ᶠ u in cofinite, ∀ a, RamanujanSelberg.Sat u φ a → RamanujanSelberg.Sat u ψ a) ∧
      RamanujanSelberg.HasInfinitesimalCharacter σ ψ (k.val.map fun k : ℤ => (k : ℂ) - (0 : ℝ)) by
    choose k hk using this; exact ⟨_, J.fp.out.pos, h.1, ⟨_, J.hp⟩, sph h, k, hk, rfl⟩
  intro σ
  have cx := (complex D).1 (.mk σ)
  obtain ⟨k, hk⟩ : ∃ k : Finset ℤ, ArtinGalois.Aut.HasComplexLocalParameter _ cx φ (k.val.map fun a => (2 * a, 0)) := by
    have inj τ : Function.Injective ((ArtinGalois.Fam.lamOf χ).a τ) := StrictAnti.injective fun i j l => by
      have := (ArtinGalois.Fam.lamOf χ).mono τ l; unfold ArtinGalois.Fam.RegularWeightTuple.a; omega
    obtain ⟨τ, a | a⟩ := Main.LayerFamilies.above (InfinitePlace.mk σ).embedding
    · exact ⟨.map ⟨_, inj τ⟩ .univ, by simpa [ArtinGalois.Fam.parOf, Function.comp_def] using (h.2.2.1 _ cx τ).1 a⟩
    · exact ⟨.map ⟨_, neg_injective.comp (inj τ)⟩ .univ, by simpa [ArtinGalois.Fam.parOf, Function.comp_def] using (h.2.2.1 _ cx τ).2 a⟩
  obtain ⟨ψ, m, ne, a, b⟩ := (hA.inf _ _ φ h.1 (sph h)).2 _ cx _ hk
  have s := hA.span _ _ φ J.fp.out.pos h.1 (sph h) ψ m ne
  obtain e | e := InfinitePlace.mk_eq_iff.1 (InfinitePlace.mk σ).mk_embedding
  · exact ⟨k, ψ, s.1, s.2, by simpa [e, AutomorphicRepresentationsGL.pz] using a⟩
  · exact ⟨k.map ⟨_, neg_injective⟩, ψ, s.1, s.2, by simpa [e, AutomorphicRepresentationsGL.antiholomorphicExponents, neg_div] using b⟩

open Polynomial in
theorem coeff_roots (a : Multiset ℂ) (j : ℕ) : a.esymm j = (-1) ^ j * (Z.ofRoots a).coeff j := by
  induction a using Multiset.induction generalizing j with
  | empty => cases j <;> simp [Z.ofRoots, Multiset.esymm, coeff_one, Multiset.powersetCard_zero_right]
  | cons x a ih =>
    rw [show Z.ofRoots (x ::ₘ a) = (1 - Polynomial.C x * X) * Z.ofRoots a by simp only [Z.ofRoots, Multiset.map_cons, Multiset.prod_cons]]
    rcases j with _ | j
    · simpa [Multiset.esymm] using ih 0
    rw [show (x ::ₘ a).esymm (j + 1) = a.esymm (j + 1) + x * a.esymm j by simp [Multiset.esymm, Multiset.sum_map_mul_left]]
    simp [ih, sub_mul, mul_assoc]; ring

variable (hM : AuxiliaryFamilyStatements)
include hM

theorem eigen (fits : B.Fits) (h : IsForm n χ φ) (is : π.IsUnitaryFormOf φ) {f : AbstractLevelHeckeAlgebra D c n →+* _} (ev : EvF n χ φ f) {v w} (u : ArtinGalois.Z.Under D.K v w)
    (off : ¬ D.LiesAbovePlaceSet₂ (↑D.S0 ∪ D.AuxiliaryPlaceSet₂ n) w) : π.Unr v ∧ ∀ j ≤ D.N, (-1) ^ j * (Ideal.absNorm w.asIdeal : ℂ_[J.p]) ^ (j * (D.N - j) / 2) *
      (π.H B.ι v).coeff j = algebraMap _ _ (f (AbstractLevelHeckeAlgebra.mk D c (ArtinGalois.Fam.HeckeGenerator n w j))) := by
  obtain rfl : w = Main.LayerFamilies.pl D.K v := IsDedekindDomain.HeightOneSpectrum.ext u
  obtain ⟨-, ψ, m, ne, a, s⟩ := h.2.2.2.1 _ off
  refine ⟨(Main.LayerFamilies.Pol.of_sat hM is ⟨ψ, m, ne, s⟩).1, fun j le => ?_⟩
  rw [Z.Form.H, (Fam.Tr.euler_satAt hM is).2.2 v a ⟨ψ, m, ne, s⟩]
  generalize Main.LayerFamilies.pl D.K v = w at *
  have : f (AbstractLevelHeckeAlgebra.mk D c (ArtinGalois.Fam.HeckeGenerator n w j)) = J.iC.symm ((Real.sqrt (Ideal.absNorm w.asIdeal) : ℂ) ^ (j * (D.N - j)) * a.esymm j) := by
    rw [ArtinGalois.Fam.HeckeGenerator, dif_pos off]
    rcases j.eq_zero_or_pos with rfl | pos
    · exact f.map_one.trans (by simp [Multiset.esymm])
    have := ev.2 ⟨_, off⟩ j a pos le ⟨ψ, m, ne, s⟩
    rw [ArtinGalois.Fam.T] at this
    rw [dif_pos ⟨pos, le⟩] at this ⊢; exact this
  obtain ⟨k, e⟩ : 2 ∣ j * (D.N - j) := Nat.prime_two.dvd_mul.2 (by have : D.N = _ := J.hp; omega)
  refine Eq.trans ?_ (fits.ι _)
  rw [this, e, pow_mul, ← Complex.ofReal_pow, Real.sq_sqrt (by positivity), coeff_roots]
  simp; ring

theorem m_zero (c : ArtinGalois.Fam.Coef J) (h : IsOfFinOrder χ.μ) : ∀ τ, χ.m τ = 0 := by
  obtain ⟨-, -, -, ex, un, -⟩ := hM.weights J D c
  obtain ⟨ξ, a, b, m, -⟩ := ex _ _ h χ.fδ
  rwa [← un ξ χ a b]

theorem orders (c : ArtinGalois.Fam.Coef J) (h : IsOfFinOrder χ.μ) : ∀ᶠ n : ℕ in NatHyperfilter, χ.μ ^ J.p ^ n = 1 ∧ χ.δ ^ J.p ^ n = 1 := by
  obtain ⟨m, ⟨e⟩⟩ := (hM.weights J D c).1
  exact Nat.hyperfilter_le_atTop (((Fam.Tr.p_order (e.symm.toMulEquiv.toMonoidHom.compHom'.isOfFinOrder h)).and (Fam.Tr.p_order χ.fδ)).mono
    fun n k => ⟨MonoidHom.ext (e.symm.surjective.forall.2 fun g => Units.ext (k.1 g)), MonoidHom.ext fun g => Units.ext (k.2 g)⟩)

end ArtinSoluble.L.PatchedFamilies.PatchedComplexes
