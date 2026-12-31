import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.ResidueDiscs.GoodReduction
import Gln.AnabelianGeometry.Foundations.Curves.ConstantPlaces.Places
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.BasicProperties
import Gln.AnabelianGeometry.Foundations.Valuations.RingOverPlace.Main

noncomputable section

namespace PadicSections
namespace G
namespace FrobeniusTraceConstantExtension

open PadicSections.B PadicSections.V PadicSections.G.UnramifiedGaloisCover

theorem valuation_constant_eq_one_of_ne_zero {Om F : Type} [Field Om] [Field F] [Algebra Om F] (P : HPlace Om F)
    {x : Om} (hx : x ≠ 0) : P.1.valuation (algebraMap Om F x) = 1 := by
  have h1 : P.1.valuation (algebraMap Om F x) ≤ 1 := (P.1.valuation_le_one_iff _).2 (P.2.1 x)
  have h2 : P.1.valuation (algebraMap Om F x⁻¹) ≤ 1 := (P.1.valuation_le_one_iff _).2 (P.2.1 x⁻¹)
  rw [map_inv₀, map_inv₀] at h2
  have h0 : P.1.valuation (algebraMap Om F x) ≠ 0 :=
    (Valuation.ne_zero_iff _).2 ((map_ne_zero _).2 hx)
  exact le_antisymm h1 (by
    by_contra hc; push Not at hc
    exact absurd h2 (not_le.2 (one_lt_inv_iff₀.2 ⟨zero_lt_iff.2 h0, hc⟩)))

theorem value_at_place_unique₂ {Om F : Type} [Field Om] [Field F] [Algebra Om F] (P : HPlace Om F)
    {f : F} {a b : Om} (ha : P.1.valuation (f - algebraMap Om F a) < 1)
    (hb : P.1.valuation (f - algebraMap Om F b) < 1) : a = b := by
  by_contra hne
  have e : algebraMap Om F (a - b) = (f - algebraMap Om F b) - (f - algebraMap Om F a) := by
    rw [map_sub]; ring
  have hlt : P.1.valuation (algebraMap Om F (a - b)) < 1 := by
    rw [e]; exact lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt hb ha)
  rw [valuation_constant_eq_one_of_ne_zero P (sub_ne_zero.2 hne)] at hlt
  exact lt_irrefl _ hlt

end FrobeniusTraceConstantExtension
end G
end PadicSections

namespace PadicSections
namespace G
namespace FrobeniusTraceConstantExtension

open PadicSections.B PadicSections.V PadicSections.G.UnramifiedGaloisCover

section
variable {k K Om F : Type} [Field k] [Field K] [Algebra k K] [Field Om] [Algebra K Om]
  [Algebra k Om] [IsScalarTower k K Om] [Field F] [Algebra Om F] [Algebra K F]
  {s : ConstantPreservingAut₃ k K} {Q : ℕ} {act : (Om ≃ₐ[K] Om) → ConstantPreservingAut₃ Om F} {eta xP : HPlace Om F}
  {cP : HPlace k K → HPlace Om F} {O : ValuationSubring Om}
  [Algebra (IsLocalRing.ResidueField O) K] {R : GoodReductionWithPlaces Om O F K ∅}

theorem redAt_eta_of_comap_eq (hSet : SetDat k K Om F s Q act eta xP cP)
    (hRD : ConstantReductionData k K Om F O R) {V : HPlace k K}
    (hOV : O.comap (algebraMap K Om) = V.1) {W : HPlace (IsLocalRing.ResidueField O) K}
    (hW : W.1 = V.1) : R.Gr.RedAt eta W :=
  hRD.2.2.2.1 (IsScalarTower.toAlgHom k K Om) eta (fun a => hSet.2.2.2.2.1 a) W
    (by rw [hW, ← hOV]; rfl)

theorem constantPlace_redAt_self (hSet : SetDat k K Om F s Q act eta xP cP)
    (hRD : ConstantReductionData k K Om F O R) (X : HPlace k K)
    {W : HPlace (IsLocalRing.ResidueField O) K} (hW : W.1 = X.1) : R.Gr.RedAt (cP X) W :=
  hRD.2.2.2.2 (cP X) W (by rw [hSet.2.2.2.2.2.2 X, hW])

theorem redAt_unique (hB : IsBaseChangeFunctionField k K Om F) {P : HPlace Om F}
    {W W' : HPlace (IsLocalRing.ResidueField O) K} (h : R.Gr.RedAt P W) (h' : R.Gr.RedAt P W') :
    W = W' := by
  have : IsAlgClosed Om := hB.2.2.1
  obtain ⟨-, -, -, -, -, hdegF, -⟩ := CBaseT_base Om F (isFunField_of_isBaseChangeFunctionField hB)
  exact (R.h P (hdegF P)).2 W W' h h'

end

end FrobeniusTraceConstantExtension
end G
end PadicSections

namespace PadicSections
namespace G
namespace FrobeniusTraceConstantExtension

open PadicSections.B PadicSections.V PadicSections.G.UnramifiedGaloisCover

theorem valuationSubring_pow_mem_iff₅ {K : Type} [Field K] (A : ValuationSubring K) {x : K} {n : ℕ}
    (hn : n ≠ 0) : x ^ n ∈ A ↔ x ∈ A := by
  rw [← A.valuation_le_one_iff, ← A.valuation_le_one_iff, map_pow]
  exact pow_le_one_iff_of_nonneg zero_le hn

section
variable {k K Om F : Type} [Field k] [Field K] [Algebra k K] [Field Om] [Algebra K Om]
  [Algebra k Om] [IsScalarTower k K Om] [Field F] [Algebra Om F] [Algebra K F]
  {s : ConstantPreservingAut₃ k K} {Q : ℕ} {act : (Om ≃ₐ[K] Om) → ConstantPreservingAut₃ Om F} {eta xP : HPlace Om F}
  {cP : HPlace k K → HPlace Om F} {O : ValuationSubring Om}
  [Algebra (IsLocalRing.ResidueField O) K] {R : GoodReductionWithPlaces Om O F K ∅}

theorem xP_redAt_push [IsAlgClosed k] (hs : IsFrobeniusSemilinearFiniteOrbits Q s) (hSet : SetDat k K Om F s Q act eta xP cP)
    (hRD : ConstantReductionData k K Om F O R) {V : HPlace k K}
    (hOV : O.comap (algebraMap K Om) = V.1) {W : HPlace (IsLocalRing.ResidueField O) K}
    (hW : W.1 = (HPlace.push s V).1) : R.Gr.RedAt xP W := by
  have hp := ringChar_prime_of_frobeniusSemilinearFiniteOrbits hs
  obtain ⟨⟨d, hd, hQ⟩, h2, -⟩ := hs
  set p := ringChar k with hpdef
  have : Fact p.Prime := ⟨hp⟩
  have : CharP K p := charP_of_injective_algebraMap (algebraMap k K).injective p
  have hQ0 : 0 < Q := by rw [hQ]; exact pow_pos hp.pos d
  let xi : K →ₐ[k] Om :=
    { toRingHom := (algebraMap K Om).comp ((iterateFrobenius K p d).comp s.σ.symm.toRingHom)
      commutes' := fun c => by
        obtain ⟨e, he⟩ := IsAlgClosed.exists_pow_nat_eq c hQ0
        have h3 : s.σ.symm (algebraMap k K c) = algebraMap k K e := by
          rw [RingEquiv.symm_apply_eq, h2 e, ← map_pow, he]
        simp only [RingHom.toMonoidHom_eq_coe, OneHom.toFun_eq_coe, MonoidHom.toOneHom_coe,
          MonoidHom.coe_coe, RingHom.coe_comp, Function.comp_apply, RingEquiv.toRingHom_eq_coe,
          RingEquiv.coe_toRingHom, h3, iterateFrobenius_def, ← map_pow, ← hQ, he]
        rw [← IsScalarTower.algebraMap_apply] }
  have hxi : ∀ a : K, xi a = algebraMap K Om (s.σ.symm a ^ Q) := fun a => by
    show algebraMap K Om (iterateFrobenius K p d (s.σ.symm a)) = _
    rw [iterateFrobenius_def, ← hQ]
  refine hRD.2.2.2.1 xi xP (fun a => by rw [hxi]; exact hSet.2.2.2.2.2.1 a) W ?_
  rw [hW]; ext a
  show s.σ.symm a ∈ V.1 ↔ xi a ∈ O
  rw [hxi, ← ValuationSubring.mem_comap, hOV, valuationSubring_pow_mem_iff₅ V.1 hQ0.ne']

end

end FrobeniusTraceConstantExtension
end G
end PadicSections

namespace PadicSections
namespace G
namespace FrobeniusTraceConstantExtension

open PadicSections.B PadicSections.V PadicSections.G.UnramifiedGaloisCover

section
variable {k K Om F : Type} [Field k] [Field K] [Algebra k K] [Field Om] [Algebra K Om]
  [Algebra k Om] [IsScalarTower k K Om] [Field F] [Algebra Om F] [Algebra K F]
  {s : ConstantPreservingAut₃ k K} {Q : ℕ} {act : (Om ≃ₐ[K] Om) → ConstantPreservingAut₃ Om F} {eta xP : HPlace Om F}
  {cP : HPlace k K → HPlace Om F} {O : ValuationSubring Om}
  [Algebra (IsLocalRing.ResidueField O) K] {R : GoodReductionWithPlaces Om O F K ∅}

theorem residue_surjective_from_constants (hB : IsBaseChangeFunctionField k K Om F) {V : HPlace k K}
    (hOV : O.comap (algebraMap K Om) = V.1) :
    ∀ b : IsLocalRing.ResidueField O, ∃ c : k, ∃ h : algebraMap k Om c ∈ O,
      IsLocalRing.residue O ⟨_, h⟩ = b :=
  (rank_one_over_place k K Om hB.1 hB.2.1 hB.2.2.1 hB.2.2.2.1 O V hOV).2.2

def PlaceOverResidueField (hRD : ConstantReductionData k K Om F O R)
    (hsurj : ∀ b : IsLocalRing.ResidueField O, ∃ c : k, ∃ h : algebraMap k Om c ∈ O,
      IsLocalRing.residue O ⟨_, h⟩ = b) (X : HPlace k K) :
    HPlace (IsLocalRing.ResidueField O) K :=
  ⟨X.1, fun b => by
    obtain ⟨c, h, rfl⟩ := hsurj b
    rw [hRD.1 c h]; exact X.2.1 c, X.2.2⟩

theorem xP_redAt_iff_push_eq [IsAlgClosed k] (hs : IsFrobeniusSemilinearFiniteOrbits Q s)
    (hSet : SetDat k K Om F s Q act eta xP cP) (hRD : ConstantReductionData k K Om F O R)
    {V X : HPlace k K} (hOV : O.comap (algebraMap K Om) = V.1)
    {W : HPlace (IsLocalRing.ResidueField O) K} (hW : W.1 = X.1) :
    R.Gr.RedAt xP W ↔ HPlace.push s V = X := by
  have hsurj := residue_surjective_from_constants hSet.1 hOV
  constructor
  · intro h
    have h' := xP_redAt_push hs hSet hRD hOV (W := PlaceOverResidueField hRD hsurj (HPlace.push s V)) rfl
    have := redAt_unique hSet.1 h h'
    apply Subtype.ext
    rw [← hW, this]; rfl
  · intro h
    exact xP_redAt_push hs hSet hRD hOV (by rw [hW, h])

theorem constantPlace_redAt_iff_eq (hSet : SetDat k K Om F s Q act eta xP cP)
    (hRD : ConstantReductionData k K Om F O R) {V X Y : HPlace k K}
    (hOV : O.comap (algebraMap K Om) = V.1)
    {W : HPlace (IsLocalRing.ResidueField O) K} (hW : W.1 = Y.1) :
    R.Gr.RedAt (cP X) W ↔ X = Y := by
  have hsurj := residue_surjective_from_constants hSet.1 hOV
  constructor
  · intro h
    have h' := constantPlace_redAt_self hSet hRD X (W := PlaceOverResidueField hRD hsurj X) rfl
    have := redAt_unique hSet.1 h h'
    apply Subtype.ext
    rw [← hW, this]; rfl
  · rintro rfl
    exact constantPlace_redAt_self hSet hRD X hW

end

end FrobeniusTraceConstantExtension
end G
end PadicSections
