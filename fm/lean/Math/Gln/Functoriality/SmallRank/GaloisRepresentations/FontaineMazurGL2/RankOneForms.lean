import Gln.Functoriality.SmallRank.GaloisRepresentations.FontaineMazurGL2.Statement
import Gln.Functoriality.SmallRank.EllipticCurves.TotallyRealModularity.ChebotarevDegreeOne
open NumberField Polynomial
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace TotallyRealModularity.BaseChangeInfinitesimalCharacter
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing
open AutomorphicRepresentationsGL (Cusp Hecke CP pz antiholomorphicExponents rhoB IsGaloisCharacterOfHecke)
open PolarisedDeformation (pt c1 UnramifiedWithFrobeniusCharpoly)
open AutomorphicTensorProduct (cf)
variable {l : ℕ} [Fact l.Prime] {K : Fld} [NumberField K]

def HasIntegralWeightsHalfTwist (π : Cusp K (Fin 1)) : Prop := ∀ τ : K →+* ℂ, ∃ m : ℤ, (π.twAbs (-1 / 2)).inf τ = {-(m : ℂ)}

theorem inf_abs [IsCMField K] {n : ℕ} (π : Cusp K (Fin n)) (z : ℂ) (τ : K →+* ℂ) :
    (π.twAbs z).inf τ = (π.inf τ).map (· + z) := by
  have hr : ¬ (InfinitePlace.mk τ).IsReal := InfinitePlace.not_isReal_iff_isComplex.2 (IsTotallyComplex.isComplex _)
  simp only [Cusp.inf, dif_neg hr]
  split_ifs <;> rw [ChebotarevDegreeOne₃.parC_twAbs₂] <;> simp only [pz, antiholomorphicExponents, Multiset.map_map, Function.comp] <;>
    exact Multiset.map_congr rfl fun a _ => by ring

theorem card_inf [IsCMField K] {n : ℕ} (π : Cusp K (Fin n)) (τ : K →+* ℂ) : Multiset.card (π.inf τ) = n := by
  have hr : ¬ (InfinitePlace.mk τ).IsReal := InfinitePlace.not_isReal_iff_isComplex.2 (IsTotallyComplex.isComplex _)
  simp only [Cusp.inf, dif_neg hr]
  split_ifs <;> simp only [pz, antiholomorphicExponents, Multiset.card_map] <;> exact BaseChangeAndInduction.Ar.card_complexParam LocalCoefficients.locInf π _

theorem hp_of [IsCMField K] {u : ℕ} (hu : Odd u) {π : Cusp K (Fin 1)}
    (h : ∀ τ, ∀ x ∈ π.inf τ, x = (u : ℂ) / 2 ∨ x = -(u : ℂ) / 2) : HasIntegralWeightsHalfTwist π := fun τ => by
  obtain ⟨y, hy⟩ := Multiset.card_eq_one.1 (card_inf π τ)
  obtain ⟨j, rfl⟩ := hu
  rw [inf_abs, hy]
  rcases h τ y (by simp [hy]) with rfl | rfl
  · exact ⟨-j, by simp; ring⟩
  · exact ⟨j + 1, by simp; ring⟩

theorem nuU (ι : Ql l ≃+* ℂ) {χ : Hecke K} (h : HasIntegralWeightsHalfTwist χ.cusp) :
    ∃ (a : (K →+* ℂ) → ℤ) (ν : G → (Ol l)ˣ), LocalCoefficients.IsRChar ι (χ.mul (Hecke.abs K (-1 / 2))) a ν := by
  have eη : χ.cusp.twAbs (-1 / 2) = (χ.mul (Hecke.abs K (-1 / 2))).cusp := by
    rw [Cusp.twAbs_eq, Hecke.cusp_tw]
    exact congrArg Hecke.cusp (Hecke.ext' fun _ => rfl)
  choose a ha using h
  have wt : (χ.mul (Hecke.abs K (-1 / 2))).cusp.Wt fun τ _ => a τ := fun τ => ⟨antitone_const, by
    rw [← eη, ha τ]; simp [rhoB]⟩
  obtain ⟨ν, hν⟩ := LocalCoefficients.rChar (l := l) _ _ (LocalCoefficients.alg_of_wt wt) ι
  exact ⟨_, ν, hν⟩

theorem frob_mu {ι : Ql l ≃+* ℂ} {χ : Hecke K} {μ : G → Ql l} (hc : IsGaloisCharacterOfHecke ι χ μ)
    {P : Ideal Zb} (hP : P.IsMaximal) (hl : (l : Zb) ∉ P) (u : χ.Unr (AutomorphicRepresentationsGL.ptk K P hP).v) {φ : G} (hφ : IsFrob K P φ) :
    ι (μ φ⁻¹) = χ.loc (AutomorphicRepresentationsGL.ptk K P hP).v (SymplecticTransfer.unif _) := by
  obtain ⟨p1, p2⟩ := AutomorphicRepresentationsGL.frob_phi WeilDeligneTheory.weil inferInstance hP hφ
  have mi := hc.1.1
  have a := PolarisedDeformation.quotientKrullDim.reciprocityChar_eq_one_on_inertia hc hP hl u p2
  rw [mi _ hφ.1 _ p1] at a
  have b := mi _ (inv_mem hφ.1) _ hφ.1
  rw [inv_mul_cancel, hc.1.2.1] at b
  have q1 : μ φ⁻¹ = μ (WeilDeligneTheory.Phi K P) :=
    calc μ φ⁻¹ = μ φ⁻¹ * (μ φ * μ (WeilDeligneTheory.Phi K P)) := by rw [a, mul_one]
      _ = _ := by rw [← mul_assoc, ← b, one_mul]
  rw [q1]
  exact PolarisedDeformation.quotientKrullDim.rc_phi hc hP hl u

theorem char_at [IsCMField K] (ι : Ql l ≃+* ℂ) {π : Cusp K (Fin 1)} (h : HasIntegralWeightsHalfTwist π) :
    ∃ (ν : G → (Ol l)ˣ) (B : Finset ℕ), TensorProductLifting.IsCh (Gal K) ν ∧ (∀ P hP, Off B P → (l : Zb) ∉ P ∧ (π.loc (pt K P hP).v).Sph) ∧
      ∀ P hP, (l : Zb) ∉ P → (π.loc (pt K P hP).v).Sph → (∀ g ∈ Ine P ⊓ Gal K, ν g = 1) ∧
        ∃ α, AutomorphicTensorProduct.sat (π.loc (pt K P hP).v) = {α} ∧ ∀ φ, IsFrob K P φ →
          ι ((ν φ⁻¹ : Ol l) : Ql l) = ((√(GaloisComparison.qq K P : ℝ) : ℝ) : ℂ) * α := by
  obtain ⟨χ, hχ⟩ := (AutomorphicRepresentationsGL.gl1.2 K π).exists
  obtain rfl : π = χ.cusp := Subtype.ext hχ
  obtain ⟨a, ν, hν⟩ := nuU ι h
  obtain ⟨B, hB⟩ := (AutomorphicRepresentationsGL.GaloisRepresentationBasics.cof_ae (k := K) inferInstance (LocalCoefficients.BaseChangeRankOne.unr_ae χ)).and (AutomorphicRepresentationsGL.ae_off l Fact.out)
  refine ⟨ν, B, hν.ch, fun P hP o => ?_, fun P hP hl s => ?_⟩
  · obtain ⟨u, hl⟩ := hB P hP o
    exact ⟨hl, (LocalCoefficients.BaseChangeRankOne.One.sph (LocalCoefficients.BaseChangeRankOne.one_loc χ _)).2 (u hP)⟩
  have u : χ.Unr (pt K P hP).v := (LocalCoefficients.BaseChangeRankOne.One.sph (LocalCoefficients.BaseChangeRankOne.one_loc χ _)).1 s
  refine ⟨fun g hg => Units.ext (Subtype.ext (by simpa using PolarisedDeformation.quotientKrullDim.reciprocityChar_eq_one_on_inertia hν.rc hP hl (ChebotarevDegreeOne₃.mul_unr u) hg)), _,
    PolarisedDeformation.quotientKrullDim.satake_heckeChar_eq_singleton χ u, fun φ hφ => ?_⟩
  have q : (SymplecticTransfer.qv (pt K P hP).v : ℝ) = (GaloisComparison.qq K P : ℝ) := by
    have := TameTaylorWilesSystems.SphericalHeckeEigenvalues₂.residueCard_cast_eq_of_over (K := K) (w := (pt K P hP).v) (P := P) ⟨hP, rfl⟩
    exact_mod_cast this.symm
  rw [← q]
  exact (frob_mu hν.rc hP hl (ChebotarevDegreeOne₃.mul_unr u) hφ).trans (ChebotarevDegreeOne₃.mul_unif χ _)

theorem frobH_diagonal_hs {ι : Ql l ≃+* ℂ} {ν₁ ν₂ : G → (Ol l)ˣ} {P : Ideal Zb} {α β : ℂ} {q : ℕ}
    (hi : ∀ g ∈ Ine P ⊓ Gal K, ν₁ g = 1 ∧ ν₂ g = 1)
    (hf : ∀ φ, IsFrob K P φ → ι ((ν₁ φ⁻¹ : Ol l) : Ql l) = ((√(q : ℝ) : ℝ) : ℂ) * α ∧
      ι ((ν₂ φ⁻¹ : Ol l) : Ql l) = ((√(q : ℝ) : ℝ) : ℂ) * β) :
    UnramifiedWithFrobeniusCharpoly ι K P (TensorProductLifting.dg ![ν₁, ν₂]) (hs q {α, β}) := by
  refine ⟨fun g hg => Units.ext ?_, fun φ hφ => ?_⟩
  · obtain ⟨a, b⟩ := hi g hg
    ext i j
    fin_cases i <;> fin_cases j <;> simp [TensorProductLifting.dg, a, b]
  · obtain ⟨a, b⟩ := hf φ hφ
    have e : (gen (TensorProductLifting.dg ![ν₁, ν₂]) φ⁻¹).val = Matrix.diagonal ![((ν₁ φ⁻¹ : Ol l) : Ql l), ((ν₂ φ⁻¹ : Ol l) : Ql l)] := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [gen, TensorProductLifting.dg]
    rw [e, Matrix.charpoly_diagonal]
    simp [hs, Fin.prod_univ_two, a, b]
end TotallyRealModularity.BaseChangeInfinitesimalCharacter
