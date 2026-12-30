import Gln.ArtinConjecture.GaloisFields.NumberFields.CompositeTower.CyclicTower
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.CyclicDescent.IndependentDescentStep
import Gln.ArtinConjecture.GaloisFields.NumberFields.AuxiliaryData.QuadraticFieldsExistence

set_option autoImplicit false

open scoped NumberField ComplexConjugate
open DworkFamily.St ArtinGalois.Data

noncomputable section
namespace ArtinGaloisProofs.CyclicTowerSteps

theorem sq_sq (a : ℚ) : ArtinGalois.Data.sq a ^ 2 = algebraMap ℚ Qb a :=
  Classical.choose_spec (IsAlgClosed.exists_pow_nat_eq (algebraMap ℚ Qb a) two_pos)

theorem totallyComplex_sqrtField_of_neg {a : ℚ} (ha : a < 0) : IsTotallyComplexField (sqrtF a) := by
  intro c ⟨φ, hφ⟩
  refine ⟨ArtinGalois.Data.sq a, IntermediateField.mem_adjoin_simple_self ℚ _, fun h => ?_⟩
  have h1 : star (φ (ArtinGalois.Data.sq a)) = φ (ArtinGalois.Data.sq a) := by rw [← hφ, h]
  have h2 : (φ (ArtinGalois.Data.sq a)) ^ 2 = (a : ℂ) := by rw [← map_pow, sq_sq]; simp
  have hz : (φ (ArtinGalois.Data.sq a)).im = 0 := Complex.conj_eq_iff_im.1 h1
  have h3 := congrArg Complex.re h2
  simp only [pow_two, Complex.mul_re, hz, mul_zero, sub_zero, Complex.ratCast_re] at h3
  have : (0 : ℝ) ≤ (φ (ArtinGalois.Data.sq a)).re * (φ (ArtinGalois.Data.sq a)).re := mul_self_nonneg _
  have ha' : ((a : ℝ)) < 0 := by exact_mod_cast ha
  linarith

theorem totallyComplex_k_prime {d1 : I1} (d2 : I2 d1) : IsTotallyComplexField d2.k' := by
  have h1 : d2.E ≤ d2.k' := by
    unfold I2.k' I2.k; exact le_sup_left.trans (le_sup_left.trans le_sup_left)
  have hq : (0 : ℚ) < d2.q1 := by exact_mod_cast d2.prime.1.pos
  have h2 : IsTotallyComplexField (sqrtF (-(d2.q1 : ℚ))) := totallyComplex_sqrtField_of_neg (by linarith)
  exact ArtinGaloisProofs.b1_b91.totallyComplex_mono h1 h2

theorem unr_of_sat {F : Fld} [NumberField F] (f : RamanujanSelberg.Form F) (hs : ArtinGalois.Aut.Sph f.φ) {v : RamanujanSelberg.Pl F}
    {a : Multiset ℂ} (h : RamanujanSelberg.Sat v f.φ a) : ArtinGalois.Aut.Unr v f.φ :=
  ⟨hs, f.φ, Submodule.subset_span ⟨hs, f.cusp, Filter.Eventually.of_forall fun _ _ h => h⟩, f.cusp.ne, a, h⟩

theorem matches_conj {p n : ℕ} [Fact p.Prime] {ι : Ql p ≃+* ℂ} {F : Fld} [NumberField F] {S : RamanujanSelberg.RealIsobaricSum F}
    {P : Ideal Zb} {v : RamanujanSelberg.Pl F} {H : Subgroup AbsGaloisRat} (hH : Gal F ≤ H) {r r' : Rep p n}
    (hX : ∃ X : GL (Fin n) (Ql p), ∀ h ∈ H, r' h = X * r h * X⁻¹)
    (hM : ArtinGalois.Aut.Matches ι S r' P v) : ArtinGalois.Aut.Matches ι S r P v := by
  obtain ⟨X, hX⟩ := hX
  obtain ⟨hU, hP, hv, hunr, a, ha, hfr⟩ := hM
  refine ⟨hU, hP, hv, fun g hg => ?_, a, ha, fun g hg => ?_⟩
  · have e := hX g (hH hg.2)
    rw [hunr g hg] at e
    have : r g = X⁻¹ * (X * r g * X⁻¹) * X := by group
    rw [this, ← e]; group
  · have hg' : g⁻¹ ∈ H := hH (inv_mem hg.1)
    rw [← hfr g hg, hX _ hg', Units.val_mul, Units.val_mul]
    rw [Matrix.coe_units_inv, Matrix.charpoly_units_conj]

theorem matches_cast {p m n : ℕ} [Fact p.Prime] {ι : Ql p ≃+* ℂ} {F : Fld} [NumberField F] {S : RamanujanSelberg.RealIsobaricSum F}
    {P : Ideal Zb} {v : RamanujanSelberg.Pl F} (h : m = n) (r : Rep p n)
    (hM : ArtinGalois.Aut.Matches ι S (ArtinGalois.BMid.castRepDimension h r) P v) : ArtinGalois.Aut.Matches ι S r P v := by
  subst h; exact hM

theorem tower_split {T T' : Finset ℕ} {K : Fld} {m : ℕ} {t : ℕ → Fld} (ht : ArtinGalois.BEnd.CycTower T T' K m t)
    {l : ℕ} (hl : l ∈ T) {P : Ideal Zb} (hP : Over l P) {g : AbsGaloisRat} (hgD : g ∈ DecompositionGroupAt P) (hgK : g ∈ Gal K) :
    ∀ i, i ≤ m → g ∈ Gal (t i)
  | 0, _ => by rw [ht.1]; exact hgK
  | i + 1, hi => by
    obtain ⟨e, -, -, hs, -⟩ := ht.2 i (by omega)
    exact mem_gal.2 (hs l hl P hP g ⟨hgD, tower_split ht hl hP hgD hgK i (by omega)⟩)

theorem bad_finite {p : ℕ} [Fact p.Prime] {d1 : I1} {d2 : I2 d1} {d3 : I3 p d1 d2} (d4 : I4 d3) :
    {l : ℕ | l.Prime ∧ ¬ (UnrIn (d1.L ⊔ d2.k') l ∧ ∀ w : RamanujanSelberg.Pl d2.k, (l : 𝓞 d2.k) ∈ w.asIdeal →
      ArtinGalois.Aut.Unr w d4.f.φ)}.Finite := by
  have := d4.cm
  have hs : ArtinGalois.Aut.Sph d4.f.φ := d4.linked.bel.1
  obtain ⟨B, hB⟩ := ArtinGaloisProofs.b1_b91.ev_off (K := d2.k) hs
  have := d1.fdL
  refine ((ArtinGaloisProofs.FinitelyManyRamified.finite_ramified (d1.L ⊔ d2.k') inferInstance).union B.finite_toSet).subset ?_
  rintro l ⟨hl, hn⟩
  by_cases hu : UnrIn (d1.L ⊔ d2.k') l
  · right
    by_contra hlB
    refine hn ⟨hu, fun w hw => ?_⟩
    obtain ⟨P, hP, rfl⟩ := ArtinGaloisProofs.b1_b91.exists_eq_place w
    have hlP : (l : Zb) ∈ P := by
      have := Ideal.mem_comap.1 hw
      simpa using this
    obtain ⟨a, ha⟩ := hB P hP (ArtinGaloisProofs.b1_b91.over_off hP hl hlP hlB)
    exact unr_of_sat d4.f hs ha
  · exact Or.inl ⟨hl, hu⟩

end ArtinGaloisProofs.CyclicTowerSteps
