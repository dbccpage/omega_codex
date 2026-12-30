import Gln.Functoriality.SmallRank.ModuliSpaces.HeckeCorrespondences.Defs
import Gln.Functoriality.SmallRank.AbelianVarieties.AbelianSchemes.ProductPairingsIsogenyAdjoint
import Gln.Functoriality.SmallRank.ModuliSpaces.PELLocalTheory.PlacesAsIdeals
import Gln.Functoriality.SmallRank.ModuliSpaces.HeckeCorrespondences.FlatClosure
import Gln.Functoriality.SmallRank.ModuliSpaces.HeckeCorrespondences.PositiveMultiplierIsogeny
import Gln.Functoriality.SmallRank.ModuliSpaces.PELModuli.KottwitzConditionDescent
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NumberField
set_option linter.unusedSectionVars false
noncomputable section
namespace MiddleDegreeVanishing.HeckeCorrespondence
open _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.AbS MiddleDegreeVanishing.SG
namespace AdmissibleQuasiInverse
open MiddleDegreeVanishing.AbelianSchemeProduct MiddleDegreeVanishing.IsogenyAtPlaceCancellation
variable {O : Type} [CommRing O] [StarRing O] {W : Type} [Fintype W] (L : SplitPlaceIdempotents₂ O W)

theorem e_idem (w : W) : ∃ b, L.e w - L.e w * L.e w = (L.l : O) * b := by
  classical
  obtain ⟨b, hb⟩ := L.e_sum
  have h1 : (L.l : O) ∣ ∑ u ∈ Finset.univ.erase w, L.e w * L.e u := Finset.dvd_sum fun u hu => by
    obtain ⟨d, hd⟩ := L.e_orth w u (Finset.ne_of_mem_erase hu).symm
    exact ⟨d, hd⟩
  obtain ⟨d, hd⟩ := h1
  have h2 : ∑ u, L.e u = L.e w + ∑ u ∈ Finset.univ.erase w, L.e u :=
    (Finset.add_sum_erase _ _ (Finset.mem_univ w)).symm
  have h3 : L.e w * ∑ u, L.e u = L.e w * (1 + (L.l : O) * b) := by rw [hb]
  rw [h2, mul_add, Finset.mul_sum, hd] at h3
  exact ⟨d - L.e w * b, by linear_combination -h3⟩

theorem unitAt_one_sub_idempotent {u w : W} (h : u ≠ w) : L.IsUnitAtPlace₂ u (1 - L.e w) := fun b' hb' => by
  obtain ⟨b, hb⟩ := L.e_orth w u h.symm
  exact L.e_ne u (b + b') (by linear_combination hb' + hb)

variable {g : ℕ} {T : Type} [CommRing T] [IsNoetherianRing T]

theorem act_mul (X : AbelianSchemeWithAction₂ O T g) (a b : O) :
    Hom.comp (End.h (X.i a)) (End.h (X.i b)) = End.h (X.i (a * b)) := by
  rw [map_mul]; rfl

theorem act_nat (X : AbelianSchemeWithAction₂ O T g) (n : ℕ) (b : O) :
    End.h (X.i ((n : O) * b)) = Hom.comp (End.h (X.i b)) (n • Hom.id X.X) := by
  have h : X.i ((n : O) * b) = X.i b * (n • (1 : End X.X)) := by
    rw [map_mul, map_natCast, nsmul_one, Nat.cast_comm]
  exact h

theorem mul_one' (X : AbelianSchemeWithAction₂ O T g) : L.mul X 1 = L.l • Hom.id X.X := by
  simp only [SplitPlaceIdempotents₂.mul, pow_one]

variable [IsDomain O] [Module.Free ℤ O] [Module.Finite ℤ O] {w : W} {X Y : AbelianSchemeWithAction₂ O T g} {φ : Hom X.X Y.X}

theorem dividesAt_of_kills_torsion (hk : Kills (L.l • Hom.id X.X) (Hom.comp φ (End.h (X.i (1 - L.e w))))) {u : W} (hu : u ≠ w) :
    L.DividesAtPlace₂ u (Y₁ := X) (Y₂ := Y) (L.mul X 1) φ := by
  obtain ⟨ρ, hρ, -⟩ := factor_holds T g g g X.X X.X Y.X (L.l • Hom.id X.X) _ (isog_nsmul L.prime.pos)
    fun A _ _ x hx => hk A x hx
  exact ⟨1 - L.e w, ρ, unitAt_one_sub_idempotent L hu, by rw [mul_one']; exact hρ.symm⟩

theorem q_mul (X : AbelianSchemeWithAction₂ O T g) : IsLinearWithQuasiInverse (X := X) (Y := X) (L.mul X 1) :=
  ⟨mul_lin L X 1, L.mul X 1, _, pow_pos L.prime.pos _, mul_mul' L X 1 1⟩

theorem kills_of (hl : IsOrderLinearHom X.i Y.i φ) (h : ∀ u, u ≠ w → L.DividesAtPlace₂ u (Y₁ := X) (Y₂ := Y) (L.mul X 1) φ) :
    Kills (L.l • Hom.id X.X) (Hom.comp φ (End.h (X.i (1 - L.e w)))) := by
  have lin₂ : IsOrderLinearHom X.i Y.i (Hom.comp φ (End.h (X.i (1 - L.e w)))) := fun b => by
    rw [comp_assoc', act_mul, mul_comm, ← act_mul, ← comp_assoc', hl b, comp_assoc']
  have key : ∀ u, L.DividesAtPlace₂ u (Y₁ := X) (Y₂ := Y) (L.mul X 1) (Hom.comp φ (End.h (X.i (1 - L.e w)))) := fun u => by
    by_cases hu : u = w
    · subst hu
      obtain ⟨b, hb⟩ := e_idem L u
      refine ⟨L.e u, Hom.comp φ (End.h (X.i b)), ((divisibilityAtPlaceCalculus_holds₂ O W L g T).1 u).2.1, ?_⟩
      have e : (1 - L.e u) * L.e u = (L.l : O) * b := by linear_combination hb
      rw [comp_assoc', act_mul, e, act_nat, mul_one', comp_assoc']
    · obtain ⟨b, ρ, hb, e⟩ := h u hu
      refine ⟨b, Hom.comp ρ (End.h (X.i (1 - L.e w))), hb, ?_⟩
      rw [comp_assoc', act_mul, mul_comm, ← act_mul, ← comp_assoc', e, comp_assoc', comp_assoc',
        mul_lin L X 1]
  obtain ⟨ρ, hρ⟩ := ((divisibilityAtPlaceCalculus_holds₂ O W L g T).2.2.2.2.2 w X X Y (L.mul X 1) _ (q_mul L X) lin₂).2.2.2 (1 + 1) (L.mul X 1)
    (mul_mul' L X 1 1) key
  intro A _ _ x hx
  rw [← hρ, mul_one', Hom.comp_app, hx, map_zero]

end AdmissibleQuasiInverse
open AdmissibleQuasiInverse MiddleDegreeVanishing.AbelianSchemeProduct MiddleDegreeVanishing.IsogenyAtPlaceCancellation

theorem qiGeo : MultiplierQuasiInverse := by
  intro k _ _ D i Ω _ _ _ s u u' φ m hd hu hu' hm hM
  obtain ⟨p, hp⟩ := ((MiddleDegreeVanishing.SG.Done.levelStructureCalculus_holds₃ k D Ω s i hd).1 u).1 hu
  obtain ⟨p', hp'⟩ := ((MiddleDegreeVanishing.SG.Done.levelStructureCalculus_holds₃ k D Ω s i hd).1 u').1 hu'
  exact AdmissibleIsogenyQuasiInverse.exists_quasiInverse_of_level isogMult hp hp' hm hM

theorem atwOf : IsogenyAtPlaceIffClosedConditions := by
  intro O _ _ _ _ _ W _ L g T _ _ w t X Y c c' φ ht pX pY
  have e₁ : Hom.comp (L.mul X 1) (L.mul X 1) = L.mul X 2 := mul_mul' L X 1 1
  have m₁ : Mult c c (L.mul X 1) (L.l ^ 2) := mult_mul L X c 1
  refine ⟨fun ψ lin mu e ki => ?_, fun j ty => ?_⟩
  · have A : ∀ u, u ≠ w → L.DividesAtPlace₂ u (Y₁ := X) (Y₂ := Y) (L.mul X 1) φ := fun u hu => dividesAt_of_kills_torsion L ki hu
    have B : ∀ u, u ≠ L.c w → L.DividesAtPlace₂ u (Y₁ := Y) (Y₂ := X) φ (L.mul X 1) := fun u hu => by
      have h := dual divisibilityAtPlaceCalculus_holds₂ adjointCalculus_holds₂ ht pX pY (mul_lin L X 1) lin e₁ e m₁ mu
        (A (L.c u) fun h => hu (by rw [← h, L.cc]))
      rwa [L.cc] at h
    exact ⟨⟨lin, ⟨ψ, e⟩, mu, fun u h1 h2 => ⟨B u h2, A u h1⟩⟩, A _ (L.c_ne w), B w (L.c_ne w).symm⟩
  · obtain ⟨ψ, e⟩ := ty.qi
    have C : L.DividesAtPlace₂ (L.c w) (Y₁ := X) (Y₂ := Y) (L.mul X 1) φ :=
      dual divisibilityAtPlaceCalculus_holds₂ adjointCalculus_holds₂ ht pY pX ty.lin (mul_lin L X 1) e e₁ ty.mult m₁ ty.dv
    refine kills_of L ty.lin fun u hu => ?_
    by_cases h : u = L.c w
    · exact h ▸ C
    · exact (ty.off u hu h).2

end MiddleDegreeVanishing.HeckeCorrespondence
