import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.ErasingExistence.Tangent.Cocycle
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.ErasingExistence.ContinuityMaps

set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace ArtinAllFieldsProofs.ErasingExistenceDerivation
open ArtinAllFields ArtinAllFields.Gal ArtinAllFields.EF ArtinAllFields.EF.RankInduction₂ ArtinSoluble ArtinSoluble.CA IsLocalRing ArtinAllFieldsProofs.LocalErasingSmoothness ArtinAllFieldsProofs.ErasingSubstitution

variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {n : ℕ} {O : Type} [CommRing O] [IsScal p O]
variable {𝔠 : Cond F} {𝔭 : Ideal (𝕃 O F n)} (hcl : conditionLocalIdeal O 𝔠 ≤ 𝔭) (hp : 𝔭.IsPrime)

include hcl hp in
theorem isLoc_T : IsLoc ((uL O F n).map (Ideal.Quotient.mkₐ O (conditionLocalIdeal O (n := n) 𝔠))) := by
  have : IsCNL (𝕃 O F n ⧸ conditionLocalIdeal O 𝔠) := isCNL_quotient_cloc hcl hp
  have : Fact (conditionLocalIdeal O (n := n) 𝔠 ≠ ⊤) := ⟨ne_top_of_le_ne_top hp.ne_top hcl⟩
  have : IsLocalHom (Ideal.Quotient.mkₐ O (conditionLocalIdeal O (n := n) 𝔠)) :=
    ⟨fun x u => (Rep.localMk (K := conditionLocalIdeal O (n := n) 𝔠)).1 x u⟩
  exact (locs_le_ker_iff_isLoc (Ideal.Quotient.mkₐ O (conditionLocalIdeal O (n := n) 𝔠))).1 fun x hx => by
    rw [RingHom.mem_ker, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem]; exact locs_le_cloc_cond 𝔠 hx

def chi (v : WildPrime F) (j : Fin (n + 1)) (g : Dec v.1) : 𝕃 O F n ⧸ 𝔭 :=
  Ideal.Quotient.factor hcl (Ideal.Quotient.mk (conditionLocalIdeal O 𝔠) (((uL O F n).c v g).y j j))

theorem chi_eq (v : WildPrime F) (j : Fin (n + 1)) (g : Dec v.1) :
    chi hcl v j g = Ideal.Quotient.factor hcl (Ideal.Quotient.mk (conditionLocalIdeal O 𝔠) ((uL O F n).δ v g j)) := by
  unfold chi
  rw [Ideal.Quotient.eq.2 (eqn_mem (Cond.Eqn.chr v g j))]

include hp

theorem chi_mul (v : WildPrime F) (j : Fin (n + 1)) (g h : Dec v.1) : chi hcl v j (g * h) = chi hcl v j g * chi hcl v j h := by
  rw [chi_eq, chi_eq, chi_eq, ← map_mul]
  congr 1
  have := ((isLoc_T hcl hp).chr v j).mul g h
  simpa [Loc.map, Par.map, Ideal.Quotient.mkₐ_eq_mk] using this

theorem chi_one (v : WildPrime F) (j : Fin (n + 1)) : chi hcl v j 1 = 1 := by
  have := congrArg (fun x : El n _ => x.y j j) ((isLoc_T hcl hp).comp v).one
  simp only [Loc.map, El.map, Matrix.map_apply, Ideal.Quotient.mkₐ_eq_mk] at this
  unfold chi
  rw [this]; simp

theorem chi_inv (v : WildPrime F) (j : Fin (n + 1)) (g : Dec v.1) : chi hcl v j g * chi hcl v j g⁻¹ = 1 := by
  rw [← chi_mul hcl hp, mul_inv_cancel, chi_one hcl hp]

theorem chi_tors (v : WildPrime F) (j : Fin (n + 1)) (g : Dec v.1) (hg : ↑g ∈ Tors v.1) : chi hcl v j g = 1 := by
  rw [chi_eq]
  have := ((isLoc_T hcl hp).chr v j).tors g hg
  simp only [Loc.map, Par.map, Ideal.Quotient.mkₐ_eq_mk] at this
  rw [this, map_one]

end ArtinAllFieldsProofs.ErasingExistenceDerivation
