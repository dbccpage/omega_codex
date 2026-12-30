import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.Places.SeparatingFunction
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf Ac OnK PicardTorsionBasis)

theorem sigma_mk_eq_of_cast_eq {n : ℕ} {T : Fin n → Type} {i' i : Fin n} (h : i' = i) (A : T i') (A' : T i)
    (hA : (h ▸ A : T i) = A') : (⟨i', A⟩ : Σ k, T k) = ⟨i, A'⟩ := by
  subst h; subst hA; rfl

theorem val_cast_iff {n : ℕ} {κ : Type} [Field κ] {T : Fin n → Type} [∀ k, Field (T k)] [∀ k, Algebra κ (T k)]
    (g : ∀ k, T k) {i' i : Fin n} (h : i' = i) (W : HPlace κ (T i')) (c : κ) :
    Val (h ▸ W : HPlace κ (T i)) (g i) c ↔ Val W (g i') c := by
  subst h; rfl

theorem val_value_unique {K L : Type} [Field K] [Field L] [Algebra K L] (V : HPlace K L) {f : L} {c c' : K}
    (h1 : Val V f c) (h2 : Val V f c') : c = c' := by
  by_contra hne
  have v1 : V.1.valuation (f - algebraMap K L c) < 1 := h1
  have v2 : V.1.valuation (f - algebraMap K L c') < 1 := h2
  have v3 : V.1.valuation (algebraMap K L (c' - c)) < 1 := by
    rw [show algebraMap K L (c' - c) = (f - algebraMap K L c) - (f - algebraMap K L c') by rw [map_sub]; ring]
    exact lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt v1 v2)
  rw [place_valuation_algebraMap_eq_one₂ V (sub_ne_zero.2 (Ne.symm hne))] at v3
  exact lt_irrefl _ v3

section DistinctDiscPlaces
variable {l f r : ℕ} [Fact l.Prime] {k : FinitePadicSubfield l} {ρ : ℝ} {R Ω κ F B : Type} [NormedCommRing R] [Field Ω] [Field κ] [Field F] [Algebra Ω F]
  [NormedField B] [Algebra κ B] {P : HeightTwoPeriodRing k ρ f R} {b : ConstantFieldWithResidueMap l Ω κ} {a : κ} {ε : ℤˣ} {E : El P b a ε} {Y : TiltedEllipticCover E B} {M : GaussModel b F}
  {τ : Au l → ConstantPreservingAut₃ Ω F} {S : Sv P r} {X : ModelInDiscsAtInfinity M τ S.C}

theorem exists_j_eq_coeff_of_mem (j : Fin (r + 1)) {x : F} (hx : x ∈ M.V (X.w j).1) (n : ℤ) :
    ∃ c : b.O, b.j c = S.C.co (X.ex x) j n := by
  obtain ⟨k', hk'⟩ := (X.xp.2.2 x).2.1
  have hmem := hk' j n
  haveI : FiniteDimensional ℚ_[l] k'.1 := k'.2
  have halg : IsAlgebraic ℚ_[l] (S.C.co (X.ex x) j n) :=
    IntermediateField.isAlgebraic_iff.1 (Algebra.IsAlgebraic.isAlgebraic (⟨_, hmem⟩ : k'.1))
  obtain ⟨c, hc⟩ := (b.ok.2.2.2 _).2 halg
  have hn : ‖b.j c‖ ≤ 1 := by rw [hc]; exact ((X.xp.2.2 x).2.2.2 j).1.1 hx n
  exact ⟨⟨c, (b.ok.2.2.1 c).2 hn⟩, hc⟩

theorem norm_algebraMap_r_le_one (Y : TiltedEllipticCover E B) (c : b.O) : ‖algebraMap κ B (b.r c)‖ ≤ 1 := by
  have h1 := (Y.tt.1.ul.2.2.2.2 c).1
  have h2 := (Y.tt.1.iv.1 (algebraMap κ B (b.r c))).1
  have h3 : ‖b.j c‖ ≤ 1 := (b.ok.2.2.1 c).1 c.2
  rw [← h2]
  calc ‖Y.sh (algebraMap κ B (b.r c))‖ = ‖(Y.sh (algebraMap κ B (b.r c)) - b.j c) + b.j c‖ := by rw [sub_add_cancel]
    _ ≤ max ‖Y.sh (algebraMap κ B (b.r c)) - b.j c‖ ‖b.j c‖ := IsUltrametricDist.norm_add_le_max _ _
    _ ≤ 1 := max_le h1.le h3
end DistinctDiscPlaces
end PadicSections.G.LocalCurveModels
