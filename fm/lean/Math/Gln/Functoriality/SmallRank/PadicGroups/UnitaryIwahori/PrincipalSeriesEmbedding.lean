import Gln.Functoriality.SmallRank.PadicGroups.UnitaryIwahori.DominantConeMultiplicativity
import Gln.Functoriality.SmallRank.TraceFormula.EigenspaceSeparation.BlockTraces
import Gln.Functoriality.SmallRank.PadicGroups.UnitaryIwahori.IwasawaDecomposition
import Gln.Functoriality.SmallRank.PadicGroups.UnitaryIwahori.RankOneData
import Gln.Functoriality.SmallRank.PadicGroups.CasselmanShalika.Transfer
section
open NumberField IsDedekindDomain Matrix Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryBaseChange.IwahoriEigenfunctional
open UnitaryLift.UnitaryCasselmanShalika₂ UnitaryLift.UnitaryCasselmanShalika₂.Fr
open SymplecticTransfer AdelicSymplecticBasics SymplecticTransfer.LB LocalHarmonicAnalysis.Jac WhittakerFunctionals SymplecticTransfer.G1 SymplecticTransfer.G2 SymplecticTransfer.G4 LocalHarmonicAnalysis.GelfandKazhdan
open UnitaryLift (mat OddFormMatrix unitaryUnipotentRadical GG OddUnitaryIndex)
variable {n : ℕ} {F : Type} [Field F] [NumberField F] {v : Pl F} [StarRing (Fv F v)] [NormedStarGroup (Fv F v)]
theorem nonneg_of_mem_cone {μ : Fin n → ℤ} (h : CommonEigenvectorCharacter₂.IsInDominantCone μ) (a : Fin n) : 0 ≤ μ a := by
  have hn : 0 < n := Fin.pos a
  have e : lastZ μ = μ ⟨n - 1, by omega⟩ := by
    simp only [lastZ, dotProduct, eA]
    rw [Finset.sum_eq_single ⟨n - 1, by omega⟩ (fun b _ hb => by
      rw [if_neg (fun e => hb (Fin.ext (by simp; omega))), zero_mul]) (by simp)]
    simp; omega
  have := h.1 (show a ≤ ⟨n - 1, by omega⟩ from Fin.mk_le_mk.2 (by omega))
  linarith [h.2]
theorem dominant_of_mem_cone {μ : Fin n → ℤ} (h : CommonEigenvectorCharacter₂.IsInDominantCone μ) : D μ := by
  have A : ∀ a b : Fin n, (b : ℕ) ≤ a → μ a ≤ μ b := fun a b l => h.1 (Fin.mk_le_mk.2 l)
  have N := nonneg_of_mem_cone h
  rintro ((a | a) | u) ((b | b) | w) l <;>
    simp only [UnitaryLift.UnitaryCasselmanShalika₂.pp, UnitaryLift.UnitaryCasselmanShalika₂.Fr.W, UnitaryLift.wG, SymplecticTransfer.wtL, SymplecticTransfer.wtB, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply] at l ⊢
  · exact A a b (by omega)
  · omega
  · omega
  · linarith [N a, N b]
  · linarith [A b a (by omega)]
  · linarith [N a]
  · exact N b
  · omega
  · omega
section rep
variable {V : Type} [AddCommGroup V] [Module ℂ V] {π : Representation ℂ (OddUnitaryAtPlace n v) V} (hs : Smooth π)
def Aμ (μ : Fin n → ℤ) : Module.End ℂ (SymplecticTransfer.LB.fx π (UnitaryIwahori n v)) :=
  LinearMap.codRestrict _ (ej hs I_cpt ∘ₗ π (tU μ) ∘ₗ (SymplecticTransfer.LB.fx π (UnitaryIwahori n v)).subtype) (fun _ => ej_mem_fx hs I_cpt _)
theorem Aμ_val (μ : Fin n → ℤ) (y : SymplecticTransfer.LB.fx π (UnitaryIwahori n v)) : (Aμ hs μ y).1 = ej hs I_cpt (π (tU μ) y.1) := rfl
theorem Aμ_mul {μ ν : Fin n → ℤ} (hμ : CommonEigenvectorCharacter₂.IsInDominantCone μ) (hν : CommonEigenvectorCharacter₂.IsInDominantCone ν) : Aμ hs μ * Aμ hs ν = Aμ hs (μ + ν) :=
  LinearMap.ext fun y => Subtype.ext (by
    rw [Module.End.mul_apply, Aμ_val, Aμ_val, Aμ_val]; exact IwahoriHeckeMultiplicative.mult hs (dominant_of_mem_cone hμ) (dominant_of_mem_cone hν) y.2)
theorem exists_L [FiniteDimensional ℂ (SymplecticTransfer.LB.fx π (UnitaryIwahori n v))] [Nontrivial (SymplecticTransfer.LB.fx π (UnitaryIwahori n v))]
    (hinj : ∀ μ : Fin n → ℤ, ∀ y ∈ SymplecticTransfer.LB.fx π (UnitaryIwahori n v), ej hs I_cpt (π (tU μ) y) = 0 → y = 0) :
    ∃ c : (Fin n → ℤ) → ℂ, (∀ μ ν, c (μ + ν) = c μ * c ν) ∧ (∀ μ, c μ ≠ 0) ∧
      ∃ L : V →ₗ[ℂ] ℂ, L ≠ 0 ∧ (∀ u ∈ UnitaryLift.OddUnitaryBorelRadical n (Fv F v), ∀ z, L (π u z) = L z) ∧
        (∀ μ z, L (π (tU μ) z) = c μ * L z) ∧ ∀ d ∈ OddUnitaryIntegralSubgroup n v, (mat d).IsDiag → ∀ z, L (π d z) = L z := by
  let M := SymplecticTransfer.LB.fx π (UnitaryIwahori n v)
  let f : {μ : Fin n → ℤ // CommonEigenvectorCharacter₂.IsInDominantCone μ} → Module.End ℂ (Module.Dual ℂ M) := fun μ => (Aμ hs μ.1).dualMap
  have hc : ∀ i j, Commute (f i) (f j) := fun i j => by
    show (Aμ hs i.1).dualMap * (Aμ hs j.1).dualMap = (Aμ hs j.1).dualMap * (Aμ hs i.1).dualMap
    ext ℓ y
    simp only [Module.End.mul_apply, LinearMap.dualMap_apply]
    rw [← Module.End.mul_apply (Aμ hs j.1), ← Module.End.mul_apply (Aμ hs i.1), Aμ_mul hs j.2 i.2,
      Aμ_mul hs i.2 j.2, add_comm]
  have : Nontrivial (Module.Dual ℂ M) := by
    obtain ⟨y, hy⟩ := exists_ne (0 : M)
    obtain ⟨ℓ, hℓ⟩ : ∃ ℓ : Module.Dual ℂ M, ℓ y ≠ 0 := by
      by_contra h; push Not at h; exact hy ((Module.forall_dual_apply_eq_zero_iff ℂ y).1 h)
    exact ⟨ℓ, 0, fun e => hℓ (by rw [e]; rfl)⟩
  obtain ⟨ℓ, hℓ0, hℓ⟩ := CommonEigenvectorCharacter₂.common_eig f hc
  choose χ hχ using hℓ
  classical
  let χ' : (Fin n → ℤ) → ℂ := fun μ => if h : CommonEigenvectorCharacter₂.IsInDominantCone μ then χ ⟨μ, h⟩ else 1
  have eig' : ∀ μ, CommonEigenvectorCharacter₂.IsInDominantCone μ → ∀ y, ℓ (Aμ hs μ y) = χ' μ * ℓ y := fun μ h y => by
    have := congrArg (fun m => m y) (hχ ⟨μ, h⟩)
    simp only [f, LinearMap.dualMap_apply, LinearMap.smul_apply, smul_eq_mul] at this
    simp only [χ', dif_pos h]; exact this
  obtain ⟨y0, hy0⟩ : ∃ y0, ℓ y0 ≠ 0 := by
    by_contra h; push Not at h; exact hℓ0 (LinearMap.ext h)
  have mul : ∀ μ ν, CommonEigenvectorCharacter₂.IsInDominantCone μ → CommonEigenvectorCharacter₂.IsInDominantCone ν → χ' (μ + ν) = χ' μ * χ' ν := fun μ ν h h' => by
    have e1 := eig' _ (CommonEigenvectorCharacter₂.isInDominantCone_add h h') y0
    rw [← Aμ_mul hs h h', Module.End.mul_apply, eig' μ h, eig' ν h'] at e1
    exact mul_right_cancel₀ hy0 (by rw [← e1]; ring)
  have ne : ∀ μ, CommonEigenvectorCharacter₂.IsInDominantCone μ → χ' μ ≠ 0 := fun μ h hz => by
    have inj : Function.Injective (Aμ hs μ) := by
      rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      intro y hy
      exact Subtype.ext (hinj μ y.1 y.2 (congrArg Subtype.val hy))
    obtain ⟨y, hy⟩ := LinearMap.surjective_of_injective inj y0
    apply hy0; rw [← hy, eig' μ h, hz, zero_mul]
  refine ⟨CommonEigenvectorCharacter₂.ext χ', CommonEigenvectorCharacter₂.ext_mul mul ne, CommonEigenvectorCharacter₂.ext_ne mul ne, ?_⟩
  obtain ⟨L, hL1, hL2, hL3, hL4⟩ := Fr.frob' hs ℓ (CommonEigenvectorCharacter₂.ext χ') (CommonEigenvectorCharacter₂.ext_mul mul ne) (CommonEigenvectorCharacter₂.ext_ne mul ne)
    (fun μ h1 h2 y => by rw [CommonEigenvectorCharacter₂.ext_eq mul ne ⟨h1, h2⟩]; exact eig' μ ⟨h1, h2⟩ y)
  exact ⟨L, fun h => hy0 (by rw [← hL1, h]; rfl), hL2, hL3, hL4⟩
end rep
end UnitaryBaseChange.IwahoriEigenfunctional
end
end
section
open NumberField IsDedekindDomain Matrix Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryBaseChange.SphericalCriterionAssembly
open SymplecticTransfer AdelicSymplecticBasics
open UnitaryLift (chosenPlaceAbove₂)
theorem δU_mul {F : Type} [Field F] [NumberField F] (v : Pl F) {n : ℕ} (μ ν : Fin n → ℤ) :
    (UnitaryLift.UnitaryCasselmanShalika₂.δU v (μ + ν) : ℂ) = UnitaryLift.UnitaryCasselmanShalika₂.δU v μ * UnitaryLift.UnitaryCasselmanShalika₂.δU v ν := by
  have q := residueCard_pos₃ v
  simp only [UnitaryLift.UnitaryCasselmanShalika₂.δU, Pi.add_apply, mul_add, zpow_add₀ q.ne', Finset.prod_mul_distrib]
  push_cast; ring
theorem δU_ne {F : Type} [Field F] [NumberField F] (v : Pl F) {n : ℕ} (μ : Fin n → ℤ) :
    (UnitaryLift.UnitaryCasselmanShalika₂.δU v μ : ℂ) ≠ 0 := by
  have q := residueCard_pos₃ v
  exact_mod_cast (Finset.prod_pos fun i _ => zpow_pos q _).ne'
theorem inertSatakeSeparation_principalSeries_embedding : UnitaryBaseChange.InertSatakeSeparation.KGa := by
  intro E _ _ n v hU hs hn σ h1 h2 h3 hK
  have h := (UnitaryLift.not_split_iff (chosenPlaceAbove₂ v)).1 hs
  let := UnitaryLift.UnitaryCasselmanShalika₂.T.starOf h
  let : NormedStarGroup (Fv E (chosenPlaceAbove₂ v).1) := ⟨fun x => (UnitaryLift.norm_cL h x).le⟩
  have hc : ∀ x : Fv E (chosenPlaceAbove₂ v).1, star x = UnitaryLift.cL ((UnitaryLift.not_split_iff (chosenPlaceAbove₂ v)).1 hs) x := fun _ => rfl
  let P := UnitaryLift.UnitaryCasselmanShalika₂.T.LocalOddUnitaryEquivAtPlace (n := n) hs hc
  let π : Representation ℂ (UnitaryLift.UnitaryCasselmanShalika₂.OddUnitaryAtPlace n (chosenPlaceAbove₂ v).1) σ.Y := σ.π.comp P.symm.toMonoidHom
  have hπ : ∀ g y, π g y = σ.π (P.symm g) y := fun _ _ => rfl
  have hsπ : Smooth π := fun ξ => (h1 ξ).preimage (UnitaryLift.UnitaryCasselmanShalika₂.T.continuous_Ph_symm hs hc)
  have : FiniteDimensional ℂ (SymplecticTransfer.LB.fx π (UnitaryLift.UnitaryCasselmanShalika₂.UnitaryIwahori n (chosenPlaceAbove₂ v).1)) := by
    obtain ⟨W, hW, hW'⟩ := h3.2 ((UnitaryLift.UnitaryCasselmanShalika₂.UnitaryIwahori n (chosenPlaceAbove₂ v).1).comap P.toMonoidHom)
      (UnitaryLift.UnitaryCasselmanShalika₂.I_open.preimage (UnitaryLift.UnitaryCasselmanShalika₂.T.continuous_nonsplitUnitaryEquiv hs hc))
    exact Submodule.finiteDimensional_of_le (fun y hy => hW' y (fun k hk => by
      have := hy (P k) hk; rwa [hπ, MulEquiv.symm_apply_apply] at this))
  obtain ⟨y0, hy0, hy0K⟩ := hK
  have hy0I : y0 ∈ SymplecticTransfer.LB.fx π (UnitaryLift.UnitaryCasselmanShalika₂.UnitaryIwahori n (chosenPlaceAbove₂ v).1) := fun a ha =>
    hy0K _ (UnitaryLift.UnitaryCasselmanShalika₂.T.Ph_symm_mem_oddIntegralSubgroup hs hc (UnitaryLift.UnitaryCasselmanShalika₂.I_le ha))
  have : Nontrivial (SymplecticTransfer.LB.fx π (UnitaryLift.UnitaryCasselmanShalika₂.UnitaryIwahori n (chosenPlaceAbove₂ v).1)) :=
    ⟨⟨⟨y0, hy0I⟩, 0, fun e => hy0 (congrArg Subtype.val e)⟩⟩
  have hb : ∃ b : Fv E (chosenPlaceAbove₂ v).1, ‖b‖ ≤ 1 ∧ ‖star b - b‖ = 1 := by
    obtain ⟨x, hx, hx1⟩ := InertIwasawaDecomposition.exists_norm_star_sub_eq_one (v := v) hU
    refine ⟨UnitaryLift.evO (chosenPlaceAbove₂ v) x, ?_, ?_⟩
    · rw [← UnitaryLift.semilocalCompletion_norm_eq_of_not_split hs (chosenPlaceAbove₂ v) x]; exact hx
    · rw [← UnitaryLift.UnitaryCasselmanShalika₂.T.ev_star hs hc, ← map_sub]; exact hx1 _ h
  obtain ⟨c, cm, c0, L, hL0, hLN, hLt, hLd⟩ :=
    IwahoriEigenfunctional.exists_L hsπ (fun μ y hy => UnitaryBaseChange.IndexInvolution.unitary_iwahoriHecke_injective _ _ _ _ π hsπ hb μ y hy)
  let z : Fin n → ℂˣ := fun i => Units.mk0 (c (Pi.single i 1) / (UnitaryLift.UnitaryCasselmanShalika₂.δU (chosenPlaceAbove₂ v).1 (Pi.single i 1) : ℂ))
    (div_ne_zero (c0 _) (δU_ne _ _))
  have cz : ∀ μ, c μ = (∏ i, ((z i : ℂˣ) : ℂ) ^ μ i) * (UnitaryLift.UnitaryCasselmanShalika₂.δU (chosenPlaceAbove₂ v).1 μ : ℂ) := by
    intro μ
    rw [CommonEigenvectorCharacter₂.prod_form c cm c0 μ, CommonEigenvectorCharacter₂.prod_form (fun μ => (UnitaryLift.UnitaryCasselmanShalika₂.δU (chosenPlaceAbove₂ v).1 μ : ℂ)) (δU_mul _) (δU_ne _) μ,
      ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← mul_zpow]; congr 1
    simp only [z, Units.val_mk0]
    rw [div_mul_cancel₀ _ (δU_ne _ _)]
  have eig : UnitaryBaseChange.SphericalIntertwinerFunctionals.IsUnramifiedEigenfunctional σ z L := by
    intro u hu μ k hk hd y
    have e : σ.π (UnitaryLift.mG (UnitaryLift.tA μ) * k * u) y = π (UnitaryLift.UnitaryCasselmanShalika₂.tU (μ (chosenPlaceAbove₂ v)) * P k * P u) y := by
      rw [hπ, ← UnitaryLift.UnitaryCasselmanShalika₂.T.Ph_oddLevi_tA hs hc, ← map_mul, ← map_mul, MulEquiv.symm_apply_apply]
    rw [e, map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply, hLt,
      hLd (P k) ((UnitaryLift.UnitaryCasselmanShalika₂.T.Ph_mem_KU_iff hs hc).2 hk) (by rw [UnitaryLift.UnitaryCasselmanShalika₂.T.matrix_nonsplitUnitaryEquiv]; exact hd.map (map_zero _)),
      hLN (P u) (UnitaryLift.UnitaryCasselmanShalika₂.T.Ph_mem_NG hs hc hu), cz, UnitaryLift.UnitaryCasselmanShalika₂.T.modulus_of_not_split hs]
  exact ⟨z, BorelEigenfunctional.emb σ h1 h2 z L eig hL0⟩
theorem unitarySphericalHecke_of_satakeSeparation (h : UnitaryBaseChange.InertHeckeMultiplicativity → UnitaryBaseChange.InertSatakeSeparation.KGc ∧ UnitaryBaseChange.InertSatakeSeparation.KGd ∧ UnitaryBaseChange.InertSatakeSeparation.KGw) : UnitaryBaseChange.InertHeckeMultiplicativity → UnitaryBaseChange.UnitarySphericalHeckeStatement := fun m =>
  let ⟨c, d, w⟩ := h m; UnitaryBaseChange.InertSatakeSeparation.unitarySphericalHecke_of_negativeChamber inertSatakeSeparation_principalSeries_embedding EquivariantSpanVanishing.inertSatakeSeparation_second_condition NegativeChamberSatake.exists_satake_conjugate_negativeChamber c d w
theorem of_asm (asm : UnitaryBaseChange.SphericalIntertwinerFunctionals.SatakeConjugacyReduction) (ev : UnitaryBaseChange.SphericalIntertwinerFunctionals.IwahoriOperatorEigenvalues) (br : UnitaryBaseChange.SphericalIntertwinerFunctionals.IwahoriSemigroupProperties) (fr : UnitaryBaseChange.SphericalIntertwinerFunctionals.FrobeniusEigenfunctional) (c1 : UnitaryBaseChange.SphericalIntertwinerFunctionals.C1) (c2 : UnitaryBaseChange.SphericalIntertwinerFunctionals.C2) :
    UnitaryBaseChange.InertHeckeMultiplicativity → UnitaryBaseChange.UnitarySphericalHeckeStatement := unitarySphericalHecke_of_satakeSeparation fun m => asm m ev br fr c1 c2 NegativeChamberSatake.exists_satake_conjugate_negativeChamber
end UnitaryBaseChange.SphericalCriterionAssembly
end
end
