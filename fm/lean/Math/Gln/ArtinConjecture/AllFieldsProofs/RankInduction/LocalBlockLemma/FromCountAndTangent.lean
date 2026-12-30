import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.LocalBlockLemma.ErasingMap
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.ErasingExistence.Main

set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace ArtinAllFieldsProofs.BlockCountTangentBound
open ArtinAllFields ArtinAllFields.Gal ArtinAllFields.EF ArtinAllFields.EF.RankInduction₂ ArtinSoluble ArtinSoluble.CA IsLocalRing ArtinAllFieldsProofs.LocalBlockTriangular ArtinAllFieldsProofs.LocalErasingSmoothness Module
open scoped Classical

section gen
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {n : ℕ}
variable (O : Type) [CommRing O] [IsScal p O]

def TanAtI (L : ∀ v : WildPrime F, LocBasis v.1) (𝔠 : Cond F) (Z : WildPrime F → Set ℕ) (Ib It 𝔭 : Ideal (𝕃 O F n)) [𝔭.IsPrime]
    (hcl : It ≤ 𝔭) (hle : Ib ≤ It.comap ((ArtinAllFieldsProofs.ErasingSubstitution.eraseLoc O n Z).hom O)) : Prop :=
  ∀ (a : ℕ) (var : Fin a ≃ erasedVars (n := n) L 𝔠 Z)
    (π : MvPowerSeries (Fin a) (𝕃 O F n ⧸ Ib) →+* 𝕃 O F n ⧸ It),
    (∀ x, π (MvPowerSeries.C x) = Ideal.quotientMap It ((ArtinAllFieldsProofs.ErasingSubstitution.eraseLoc O n Z).hom O).toRingHom hle x) →
    (∀ i, π (MvPowerSeries.X i) = Ideal.Quotient.mk It (Ser.X O (var i).1)) →
    finrank (FractionRing (𝕃 O F n ⧸ 𝔭))
      (Submodule.span (FractionRing (𝕃 O F n ⧸ 𝔭)) (ArtinAllFieldsProofs.ErasingExistenceDerivation.tanVecs ((Ideal.Quotient.factor hcl).comp π) (RingHom.ker π)))
      + ArtinAllFieldsProofs.ErasingExistenceDerivation.nPos (n := n) 𝔠 Z ≤ a

theorem tanAt_eq (L : ∀ v : WildPrime F, LocBasis v.1) (𝔠 : Cond F) (Z : WildPrime F → Set ℕ) (𝔭 : Ideal (𝕃 O F n)) [𝔭.IsPrime]
    (hcl : conditionLocalIdeal O 𝔠 ≤ 𝔭)
    (hle : conditionLocalIdeal O { 𝔠 with cut := 𝔠.cut ⊔ Z } ≤ (conditionLocalIdeal O 𝔠).comap ((ArtinAllFieldsProofs.ErasingSubstitution.eraseLoc O n Z).hom O)) :
    ArtinAllFieldsProofs.ErasingExistenceDerivation.TanAt O L 𝔠 Z 𝔭 hcl hle = TanAtI O L 𝔠 Z (conditionLocalIdeal O { 𝔠 with cut := 𝔠.cut ⊔ Z }) (conditionLocalIdeal O 𝔠) 𝔭 hcl hle := rfl
end gen

variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsScal p O] {D : Setting p} {n b : ℕ}

def BlockTanGoal : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (O : Type) [CommRing O] [IsScal p O] (D : Setting p) (n b : ℕ), b + 2 * D.b ≤ n →
    ∀ (L : ∀ v : WildPrime D.K, LocBasis v.1) (Zt : Set ℕ) (𝔮 : Ideal (𝕃 O D.K n)) (P : ArtinAllFieldsProofs.LocalBlockTriangular.Pt O D n b Zt 𝔮)
    (hle : ArtinAllFieldsProofs.LocalBlockTriangular.K0 O D n b Zt ≤
        (locs O D.K n ⊔ ArtinAllFieldsProofs.LocalBlockTriangular.blockTriangularLocalIdeal O D n b Zt).comap ((ArtinAllFieldsProofs.ErasingSubstitution.eraseLoc O n (ArtinAllFieldsProofs.LocalBlockTriangular.Zer D b)).hom O)),
    haveI := P.prime
    TanAtI O L (blk D b) (ArtinAllFieldsProofs.LocalBlockTriangular.Zer D b) (ArtinAllFieldsProofs.LocalBlockTriangular.K0 O D n b Zt)
      (locs O D.K n ⊔ ArtinAllFieldsProofs.LocalBlockTriangular.blockTriangularLocalIdeal O D n b Zt) 𝔮 P.le hle

open scoped ArtinAllFields.EF.Smo in
theorem pi_surjective_blk (L : ∀ v : WildPrime D.K, LocBasis v.1) (Zt : Set ℕ) (𝔮 : Ideal (𝕃 O D.K n))
    (P : ArtinAllFieldsProofs.LocalBlockTriangular.Pt O D n b Zt 𝔮)
    (hle : ArtinAllFieldsProofs.LocalBlockTriangular.K0 O D n b Zt ≤
        (locs O D.K n ⊔ ArtinAllFieldsProofs.LocalBlockTriangular.blockTriangularLocalIdeal O D n b Zt).comap ((ArtinAllFieldsProofs.ErasingSubstitution.eraseLoc O n (ArtinAllFieldsProofs.LocalBlockTriangular.Zer D b)).hom O))
    (a : ℕ) (var : Fin a ≃ erasedVars (n := n) L (blk D b) (ArtinAllFieldsProofs.LocalBlockTriangular.Zer D b))
    (π : MvPowerSeries (Fin a) (𝕃 O D.K n ⧸ ArtinAllFieldsProofs.LocalBlockTriangular.K0 O D n b Zt) →+*
      𝕃 O D.K n ⧸ (locs O D.K n ⊔ ArtinAllFieldsProofs.LocalBlockTriangular.blockTriangularLocalIdeal O D n b Zt))
    (hC : ∀ x, π (MvPowerSeries.C x) = Ideal.quotientMap (locs O D.K n ⊔ ArtinAllFieldsProofs.LocalBlockTriangular.blockTriangularLocalIdeal O D n b Zt)
      ((ArtinAllFieldsProofs.ErasingSubstitution.eraseLoc O n (ArtinAllFieldsProofs.LocalBlockTriangular.Zer D b)).hom O).toRingHom hle x)
    (hX : ∀ i, π (MvPowerSeries.X i) = Ideal.Quotient.mk (locs O D.K n ⊔ ArtinAllFieldsProofs.LocalBlockTriangular.blockTriangularLocalIdeal O D n b Zt) (Ser.X O (var i).1)) :
    Function.Surjective π := by
  have : IsCNL (𝕃 O D.K n ⧸ (locs O D.K n ⊔ ArtinAllFieldsProofs.LocalBlockTriangular.blockTriangularLocalIdeal O D n b Zt)) := Smo.isCompleteNoetherianLocal_quotient_of_le le_sup_left P.le P.prime
  have cnl' : IsCNL (𝕃 O D.K n ⧸ (ArtinAllFieldsProofs.LocalBlockTriangular.K0 O D n b Zt)) :=
    Smo.isCompleteNoetherianLocal_quotient_of_le (le_sup_left.trans le_sup_left) (hle.trans (Ideal.comap_mono P.le)) (P.prime.comap ((ArtinAllFieldsProofs.ErasingSubstitution.eraseLoc O n (Zer D b)).hom O))
  have : IsLocalHom (Ideal.Quotient.mk (locs O D.K n ⊔ ArtinAllFieldsProofs.LocalBlockTriangular.blockTriangularLocalIdeal O D n b Zt)) := IsLocalHom.of_surjective _ Ideal.Quotient.mk_surjective
  have : IsLocalHom (Ideal.Quotient.mk (ArtinAllFieldsProofs.LocalBlockTriangular.K0 O D n b Zt)) := IsLocalHom.of_surjective _ Ideal.Quotient.mk_surjective
  have key (a' : {a' : LCo D.K n // ArtinAllFieldsProofs.ErasingSubstitution.IsGen L a'}) : ∃ y ∈ maximalIdeal (Smo.PS a (𝕃 O D.K n ⧸ (ArtinAllFieldsProofs.LocalBlockTriangular.K0 O D n b Zt))),
      π y = Ideal.Quotient.mk (locs O D.K n ⊔ ArtinAllFieldsProofs.LocalBlockTriangular.blockTriangularLocalIdeal O D n b Zt) (Ser.X O a'.1) := by
    rcases gen_cases_blk (O := O) L Zt a'.1 a'.2 with c | c | c
    · refine ⟨MvPowerSeries.X (var.symm ⟨_, c⟩), ps_mem (by rw [MvPowerSeries.constantCoeff_X]; exact zero_mem _), ?_⟩
      rw [hX, Equiv.apply_symm_apply]
    · refine ⟨MvPowerSeries.C (Ideal.Quotient.mk _ (Ser.X O a'.1)),
        ps_mem (by rw [MvPowerSeries.constantCoeff_C]; exact map_nonunit _ _ (Ser.X_mem _)), ?_⟩
      rw [hC]
      show Ideal.Quotient.mk _ (((ArtinAllFieldsProofs.ErasingSubstitution.eraseLoc O n (Zer D b)).hom O) (Ser.X O a'.1)) = _
      rw [ArtinAllFieldsProofs.ErasingSubstitution.erase_X, c]
    · exact ⟨0, zero_mem _, by rw [map_zero, eq_comm, Ideal.Quotient.eq_zero_iff_mem]; exact c⟩
  choose G hG hπG using key
  have := alg_local_ps (O := O) (ArtinAllFieldsProofs.LocalBlockTriangular.K0 O D n b Zt) a
  have := alg_local (O := O) (locs O D.K n ⊔ ArtinAllFieldsProofs.LocalBlockTriangular.blockTriangularLocalIdeal O D n b Zt)
  have com : ∀ r : O, π (algebraMap O (Smo.PS a (𝕃 O D.K n ⧸ (ArtinAllFieldsProofs.LocalBlockTriangular.K0 O D n b Zt))) r) = algebraMap O (𝕃 O D.K n ⧸ (locs O D.K n ⊔ ArtinAllFieldsProofs.LocalBlockTriangular.blockTriangularLocalIdeal O D n b Zt)) r := fun r => by
    rw [MvPowerSeries.algebraMap_apply, hC, ← Ideal.Quotient.mk_algebraMap]
    show Ideal.Quotient.mk (locs O D.K n ⊔ ArtinAllFieldsProofs.LocalBlockTriangular.blockTriangularLocalIdeal O D n b Zt) (((ArtinAllFieldsProofs.ErasingSubstitution.eraseLoc O n (Zer D b)).hom O) (algebraMap O _ r)) = _
    rw [((ArtinAllFieldsProofs.ErasingSubstitution.eraseLoc O n (Zer D b)).hom O).commutes, Ideal.Quotient.mk_algebraMap]
  let π' : Smo.PS a (𝕃 O D.K n ⧸ (ArtinAllFieldsProofs.LocalBlockTriangular.K0 O D n b Zt)) →ₐ[O] 𝕃 O D.K n ⧸ (locs O D.K n ⊔ ArtinAllFieldsProofs.LocalBlockTriangular.blockTriangularLocalIdeal O D n b Zt) := { π with commutes' := com }
  let S := {a' : LCo D.K n | ArtinAllFieldsProofs.ErasingSubstitution.IsGen L a'}
  have : Finite S := (ArtinAllFieldsProofs.ErasingSubstitution.finite_gen L).to_subtype
  have sT := ArtinAllFieldsProofs.ErasingSubstitution.surjective_of_set (O := O) L (le_sup_left : locs O D.K n ≤ (locs O D.K n ⊔ ArtinAllFieldsProofs.LocalBlockTriangular.blockTriangularLocalIdeal O D n b Zt)) S fun a' ha => .inl ha
  have : IsLocalHom (Ideal.Quotient.mkₐ O (locs O D.K n ⊔ ArtinAllFieldsProofs.LocalBlockTriangular.blockTriangularLocalIdeal O D n b Zt)) :=
    ⟨fun x hx => IsLocalHom.map_nonunit (f := Ideal.Quotient.mk (locs O D.K n ⊔ ArtinAllFieldsProofs.LocalBlockTriangular.blockTriangularLocalIdeal O D n b Zt)) x hx⟩
  have : IsLocalHom ((Ideal.Quotient.mkₐ O (locs O D.K n ⊔ ArtinAllFieldsProofs.LocalBlockTriangular.blockTriangularLocalIdeal O D n b Zt)).comp (ArtinAllFieldsProofs.ErasingSubstitution.variableInclusion O S)) := Rep.local_comp _ _
  have eq : (Ideal.Quotient.mkₐ O (locs O D.K n ⊔ ArtinAllFieldsProofs.LocalBlockTriangular.blockTriangularLocalIdeal O D n b Zt)).comp (ArtinAllFieldsProofs.ErasingSubstitution.variableInclusion O S) = π'.comp (Ser.ev O G) := by
    refine Ser.hom_ext _ _ fun a' => ?_
    rw [AlgHom.comp_apply, AlgHom.comp_apply, ArtinAllFieldsProofs.ErasingSubstitution.variableInclusion_X, Ser.ev_X hG]
    exact (hπG a').symm
  intro u
  obtain ⟨x, rfl⟩ := sT u
  exact ⟨Ser.ev O G x, (congrArg (fun φ => φ x) eq).symm⟩

theorem blockGoal_of (hCnt : ArtinAllFieldsProofs.LocalBlockLemma.BlockCountGoal) (hTan : BlockTanGoal) : ArtinAllFieldsProofs.LocalBlockLemma.BlockGoal := by
  intro p _ O _ _ D n b h L Zt 𝔮 P hle a var π hπC hπX
  have hp := P.prime
  have hcl : (locs O D.K n ⊔ ArtinAllFieldsProofs.LocalBlockTriangular.blockTriangularLocalIdeal O D n b Zt) ≤ 𝔮 := P.le
  have : IsCNL (𝕃 O D.K n ⧸ (locs O D.K n ⊔ ArtinAllFieldsProofs.LocalBlockTriangular.blockTriangularLocalIdeal O D n b Zt)) := Smo.isCompleteNoetherianLocal_quotient_of_le le_sup_left hcl hp
  have : IsCNL (𝕃 O D.K n ⧸ 𝔮) := Smo.isCompleteNoetherianLocal_quotient_of_le (le_sup_left.trans hcl) le_rfl hp
  have : IsCNL (𝕃 O D.K n ⧸ ArtinAllFieldsProofs.LocalBlockTriangular.K0 O D n b Zt) :=
    Smo.isCompleteNoetherianLocal_quotient_of_le (le_sup_left.trans le_sup_left) (hle.trans (Ideal.comap_mono hcl)) (hp.comap _)
  let φ : 𝕃 O D.K n ⧸ (locs O D.K n ⊔ ArtinAllFieldsProofs.LocalBlockTriangular.blockTriangularLocalIdeal O D n b Zt) →+* 𝕃 O D.K n ⧸ 𝔮 := Ideal.Quotient.factor hcl
  have sφ : Function.Surjective φ := Ideal.Quotient.factor_surjective hcl
  have hk : RingHom.ker φ = 𝔮.map (Ideal.Quotient.mk (locs O D.K n ⊔ ArtinAllFieldsProofs.LocalBlockTriangular.blockTriangularLocalIdeal O D n b Zt)) := Ideal.Quotient.factor_ker hcl
  have : (𝔮.map (Ideal.Quotient.mk (locs O D.K n ⊔ ArtinAllFieldsProofs.LocalBlockTriangular.blockTriangularLocalIdeal O D n b Zt))).IsPrime := Ideal.isPrime_map_quotientMk_of_isPrime hcl
  have s := pi_surjective_blk L Zt 𝔮 P hle a var π hπC hπX
  obtain ⟨c, e, hc, he, hK⟩ := hCnt p O D n b h L Zt 𝔮 P hle a var π hπC hπX
  have tan := hTan p O D n b h L Zt 𝔮 P hle a var π hπC hπX
  have tan' : Module.finrank (FractionRing (𝕃 O D.K n ⧸ 𝔮))
      (Submodule.span (FractionRing (𝕃 O D.K n ⧸ 𝔮)) (ArtinAllFieldsProofs.ErasingExistenceDerivation.tanVecs (φ.comp π) (RingHom.ker π)))
      + ArtinAllFieldsProofs.ErasingExistenceDerivation.nPos (n := n) (blk D b) (ArtinAllFieldsProofs.LocalBlockTriangular.Zer D b) ≤ a := tan
  refine ArtinAllFieldsProofs.ErasingExistenceDerivation.of_weak_pres (𝔭 := 𝔮.map (Ideal.Quotient.mk (locs O D.K n ⊔ ArtinAllFieldsProofs.LocalBlockTriangular.blockTriangularLocalIdeal O D n b Zt))) sφ hk π s ?_
  intro l hl
  have hs : ∀ x ∈ RingHom.ker π, ∃ v, (φ.comp π) v ≠ 0 ∧ v * x ∈ Ideal.span (Set.range e) := by
    intro x hx
    obtain ⟨v, hv, m⟩ := Smo.sat_iff.1 (hK hx)
    refine ⟨v, fun h0 => hv ?_, m⟩
    rw [Ideal.mem_comap, ← hk]; exact h0
  obtain ⟨u, hu, d, hd, hdC, hdK⟩ := ArtinAllFieldsProofs.ErasingExistenceDerivation.conormal (φ.comp π) (RingHom.ker π)
    (fun x hx => by rw [RingHom.comp_apply, RingHom.mem_ker.1 hx, map_zero]) e (fun j => he j) hs
    (by omega) l hl
  exact ⟨u, hu, d, hd, hdC, fun x hx => hdK x hx⟩

end ArtinAllFieldsProofs.BlockCountTangentBound
