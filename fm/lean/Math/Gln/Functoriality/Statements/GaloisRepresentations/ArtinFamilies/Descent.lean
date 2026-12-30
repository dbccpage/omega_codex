import Gln.Functoriality.Statements.Statements.Cuspidality.PrimeBaseChange
import Gln.Functoriality.Statements.GaloisRepresentations.ArtinFamilies.CuspidalIffIrreducible
import Gln.Functoriality.Statements.NumberFields.Places.FrobeniusElements
import Gln.Functoriality.SmallRank.LFunctions.ArtinConjecture.IntermediateStatements
section
open NumberField IsDedekindDomain Filter RamanujanSelberg CyclicBaseChange
open scoped Classical Pointwise
noncomputable section
namespace TransferCuspidality.GaloisTypeDescent

theorem conjHom {G H : Type} [Group G] [Group H] (i : H →* G) (hi : Function.Injective i) (hn : i.range.Normal)
    (x : G) : ∃ c : H →* H, ∀ y, i (c y) = x * i y * x⁻¹ := by
  let e := MonoidHom.ofInjective hi
  refine ⟨e.symm.toMonoidHom.comp ((MulAut.conjNormal x).toMonoidHom.comp e.toMonoidHom), fun y => ?_⟩
  have h1 : ∀ z : i.range, i (e.symm z) = z := fun z => by
    rw [← MonoidHom.ofInjective_apply hi]
    exact congrArg Subtype.val (e.apply_symm_apply z)
  simp only [MonoidHom.coe_comp, Function.comp_apply, MulEquiv.coe_toMonoidHom]
  rw [h1, MulAut.conjNormal_apply]
  exact congrArg (x * · * x⁻¹) (MonoidHom.ofInjective_apply hi)

section
variable {F K M : Type} [Field F] [Field K] [Field M] [Algebra F K] [Algebra K M] [Algebra F M]
  [IsScalarTower F K M]

theorem range_eq [Normal F K] : (AlgEquiv.restrictScalarsHom F : Gal(M/K) →* Gal(M/F)).range =
    (AlgEquiv.restrictNormalHom K : Gal(M/F) →* Gal(K/F)).ker := by
  ext g
  simp only [MonoidHom.mem_range, MonoidHom.mem_ker]
  constructor
  · rintro ⟨y, rfl⟩
    ext k
    apply (algebraMap K M).injective
    have := AlgEquiv.restrictNormal_commutes (y.restrictScalarsHom F) K k
    rw [AlgEquiv.restrictNormalHom] 
    simp only [MonoidHom.mk'_apply, AlgEquiv.one_apply]
    rw [this, AlgEquiv.restrictScalarsHom_apply, AlgEquiv.restrictScalars_apply, AlgEquiv.commutes]
  · intro h
    have hc : ∀ k : K, g (algebraMap K M k) = algebraMap K M k := fun k => by
      have := AlgEquiv.restrictNormal_commutes g K k
      have h2 : g.restrictNormal K = 1 := h
      rw [h2] at this
      simpa using this.symm
    refine ⟨{ g.toRingEquiv with commutes' := hc }, ?_⟩
    ext m
    rfl

theorem normal_range [Normal F K] : (AlgEquiv.restrictScalarsHom F : Gal(M/K) →* Gal(M/F)).range.Normal := by
  rw [range_eq]
  exact MonoidHom.normal_ker _

theorem index_range [IsGalois F K] [FiniteDimensional F K] [Normal F M] :
    (AlgEquiv.restrictScalarsHom F : Gal(M/K) →* Gal(M/F)).range.index = Module.finrank F K := by
  rw [range_eq, Subgroup.index_ker, ← IsGalois.card_aut_eq_finrank]
  rw [MonoidHom.range_eq_top.mpr (AlgEquiv.restrictNormalHom_surjective (F := F) (K₁ := K) M)]
  exact Subgroup.card_top

end
end TransferCuspidality.GaloisTypeDescent
end
end
section
open NumberField IsDedekindDomain Filter RamanujanSelberg CyclicBaseChange
open scoped Classical Pointwise
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TransferCuspidality.GaloisTypeDescent

theorem inertia_bot {F M : Type} [Field F] [NumberField F] [Field M] [NumberField M] [Algebra F M] [IsGalois F M]
    (w : Pl M) (he : w.asIdeal.ramificationIdx (𝓞 F) = 1) : w.asIdeal.inertia Gal(M/F) = ⊥ := by
  have := InducedFamilyMackeyFormula.smulComm (F := F) (K := M)
  have := ArtinSatoTate.ProfiniteGaloisAction.inv F M
  let p := (w.under (𝓞 F)).asIdeal
  have := w.isMaximal
  have : p.IsMaximal := (w.under (𝓞 F)).isMaximal
  have : w.asIdeal.LiesOver p := ⟨rfl⟩
  let _ : Field (𝓞 F ⧸ p) := Ideal.Quotient.field _
  have : Finite (𝓞 F ⧸ p) := Ideal.finiteQuotientOfFreeOfNeBot _ (w.under (𝓞 F)).ne_bot
  rw [← Subgroup.card_eq_one, Ideal.card_inertia_eq_ramificationIdxIn p,
    Ideal.ramificationIdxIn_eq_ramificationIdx p w.asIdeal Gal(M/F), he]

theorem par_of {F M : Type} [Field F] [NumberField F] [Field M] [NumberField M] [Algebra F M] [IsGalois F M]
    (hS : StrongArtinSoluble) (hL : FiniteLevelGaloisComparison) (hAd : SolubleTowers.Admissible F) (N : ℕ) (ρ : Gal(M/F) →* GL (Fin N) ℂ)
    (hirr : (∀ W : Submodule ℂ (Fin N → ℂ), (∀ g, ∀ y ∈ W, Matrix.mulVec (ρ g).val y ∈ W) → W = ⊥ ∨ W = ⊤) ∧ 0 < N)
    (hsol : Group.IsSolvable Gal(M/F)) (a : Fam F) (hm : MatchesFrobeniusPowers (trc ρ) a) : ∃ f : Form F, Par f a := by
  obtain ⟨φ⟩ : Nonempty (M →ₐ[F] AlgebraicClosure F) := ⟨IsAlgClosed.lift⟩
  let _ : Algebra M (AlgebraicClosure F) := φ.toRingHom.toAlgebra
  have : IsScalarTower F M (AlgebraicClosure F) := IsScalarTower.of_algebraMap_eq (fun x => (φ.commutes x).symm)
  let ρt : Gal(AlgebraicClosure F/F) →* GL (Fin N) ℂ := ρ.comp (AlgEquiv.restrictNormalHom M)
  obtain ⟨hcont, hrange, hof⟩ := (hL F N).2 M ρt ρ (fun g => rfl)
  have hsurj : Function.Surjective fun g : Gal(AlgebraicClosure F/F) => g.restrictNormal M :=
    AlgEquiv.restrictNormalHom_surjective (F := F) (K₁ := M) (AlgebraicClosure F)
  have hirr' : (ArtinSatoTate.rep ρt).IsIrreducible := by
    rw [IrreducibleIffStableSubspaces.irr_iff ρt (ArtinSatoTate.rep ρt) (fun g y => rfl)]
    refine ⟨fun W hW => hirr.1 W fun g y hy => ?_, hirr.2⟩
    obtain ⟨g', rfl⟩ := hsurj g
    exact hW g' y hy
  have hsol' : Group.IsSolvable ρt.range := by
    rw [hrange]
    exact Group.isSolvable_of_surjective ρ.rangeRestrict_surjective
  obtain ⟨⟨f, -, hsat, -⟩, -⟩ := hS F hAd N ρt hcont hirr' hsol'
  obtain ⟨-, hev⟩ := (hof a).2 hm
  refine ⟨f, ?_⟩
  filter_upwards [hev, (extension_family_identities F M).unr] with v hv hu
  obtain ⟨Φ⟩ := ArtinSatoTate.sanFrob F (AlgebraicClosure F) v
  rw [hv Φ]
  have hPv : Φ.P.under (𝓞 F) = v.asIdeal := Φ.lies.over.symm
  refine hsat v Φ.P Φ.σ Φ.prime hPv (fun s hs => ?_) Φ.frob
  have := Φ.prime
  let Q : Ideal (𝓞 M) := Φ.P.under (𝓞 M)
  have hQv : Q.under (𝓞 F) = v.asIdeal := by
    rw [Ideal.under_under]; exact hPv
  have hQ : Q ≠ ⊥ := by
    intro h
    apply v.ne_bot
    rw [← hQv, h]
    exact Ideal.under_bot (𝓞 F) (𝓞 M)
  let w : Pl M := ⟨Q, Ideal.IsPrime.under _ _, hQ⟩
  have hwv : w.under (𝓞 F) = v := by
    ext1; exact hQv
  have hI := inertia_bot (F := F) w (hu w hwv)
  have hmem : ArtinSatoTate.Inflation₂.res F M (AlgebraicClosure F) s ∈ w.asIdeal.inertia Gal(M/F) := by
    intro y
    show _ ∈ Φ.P.under (𝓞 M)
    rw [Ideal.under_def, Ideal.mem_comap, map_sub, ArtinSatoTate.Inflation₂.res_smul]
    exact hs _
  rw [hI, Subgroup.mem_bot] at hmem
  show ρ (AlgEquiv.restrictNormalHom M s) = 1
  rw [show AlgEquiv.restrictNormalHom M s = ArtinSatoTate.Inflation₂.res F M (AlgebraicClosure F) s from rfl, hmem, map_one]

end TransferCuspidality.GaloisTypeDescent
end
end
section
open NumberField IsDedekindDomain Filter RamanujanSelberg CyclicBaseChange
open scoped Classical Pointwise
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TransferCuspidality

theorem desc : TransferCuspidality.CuspidalityInputs → TransferCuspidality.AdjunctionInExtensions → TransferCuspidality.PrimeCyclicExtensions → TransferCuspidality.StrongArtinSoluble → TransferCuspidality.ClassFunctionMatching → TransferCuspidality.MatchingFunctoriality → TransferCuspidality.ArtinGaloisTypePairing → TransferCuspidality.FiniteGroupCharacterTheory₂ → TransferCuspidality.InvariantIrreducibleExtends →
    TransferCuspidality.SolubleTowerClosure → TransferCuspidality.FiniteLevelGaloisComparison → TransferCuspidality.SolubleGaloisTypeClosure → TransferCuspidality.GaloisTypePrimeDescent := by
  intro Kt hAdj hCyc hS hM0 hM1 hQ hC hE hSol hL hG F K _ _ _ _ _ hAd hGal hpr a hca hcb hgs
  obtain ⟨L, _, _, _, N, ρ0, hGL, hsolL, hmL⟩ := hgs
  have hsK : Group.IsSolvable Gal(K/F) := by
    have : Fact (Module.finrank F K).Prime := ⟨hpr⟩
    have : IsCyclic Gal(K/F) := isCyclic_of_prime_card (IsGalois.card_aut_eq_finrank F K)
    let _ := IsCyclic.commGroup (α := Gal(K/F))
    exact Group.isSolvable_of_comm (fun x y => mul_comm x y)
  obtain ⟨M, _, _, _, _, _, _, _, hGM, hsolM⟩ := hSol F K hGal hsK L hGL hsolL
  have hGMK : IsGalois K M := IsGalois.tower_top_of_isGalois F K M
  let ρ : Gal(M/K) →* GL (Fin N) ℂ := ρ0.comp (AlgEquiv.restrictNormalHom L)
  have hmM : MatchesFrobeniusPowers (trc ρ) (bc K a) := ((hM1 K L M hGMK).2.2.1 (trc ρ0) (bc K a)).1 hmL
  have hAb : Aut (bc K a) := (Kt.dec K).ofCusp _ hcb
  have hbb : homPoleOrder (bc K a) (bc K a) = 1 := ((Kt.pr K).crit _ hAb).1 hcb
  let i : Gal(M/K) →* Gal(M/F) := AlgEquiv.restrictScalarsHom F
  have hinj : Function.Injective i := AlgEquiv.restrictScalarsHom_injective F
  have hnorm : i.range.Normal := GaloisTypeDescent.normal_range
  have hidx : i.range.index.Prime := by
    rw [GaloisTypeDescent.index_range]; exact hpr
  have hcard : (Nat.card Gal(M/K) : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.card_pos (α := Gal(M/K))).ne'
  have hnorm1 : ∀ (N' : ℕ) (σ τ : Gal(M/K) →* GL (Fin N') ℂ), MatchesFrobeniusPowers (trc σ) (bc K a) → MatchesFrobeniusPowers (trc τ) (bc K a) →
      ∑ g, trc σ g * trc τ g⁻¹ = Nat.card Gal(M/K) := by
    intro N' σ τ hσ hτ
    have h := hQ K M hGMK N' N' σ τ (bc K a) (bc K a) hσ hτ hAb hAb
    rw [hbb] at h
    rw [← h]; simp
  have hirr := ((hC Gal(M/K) N ρ ρ).1).2 (hnorm1 N ρ ρ hmM hmM)
  obtain ⟨ρ', hρ'⟩ := hE Gal(M/F) Gal(M/K) i N ρ hinj hnorm hidx hirr.1 (fun x => by
    obtain ⟨c, hc⟩ := GaloisTypeDescent.conjHom i hinj hnorm x
    let ρx : Gal(M/K) →* GL (Fin N) ℂ := ρ.comp c
    have hmx : MatchesFrobeniusPowers (trc ρx) (bc K a) := (hM1 F K M hGM).2.2.2 (trc ρ) (trc ρx) (bc K a) (bc K a) x
      (fun y y' hy => by
        have : y' = c y := hinj (by rw [hc]; exact hy)
        rw [this]; rfl) hmM ((Kt.l2 F K).bcC _ a)
    have h1 := hnorm1 N ρ ρ hmM hmM
    have h2 := hnorm1 N ρx ρx hmx hmx
    have h3 : ∑ g, trc ρ g * trc ρx g⁻¹ ≠ 0 := by
      rw [hnorm1 N ρ ρx hmM hmx]; exact hcard
    obtain ⟨X, hX⟩ := (hC Gal(M/K) N ρ ρx).2 h1 h2 h3
    refine ⟨X, fun y y' hy => ?_⟩
    have : y' = c y := hinj (by rw [hc]; exact hy)
    rw [this, hX y]; rfl)
  have hirr' : (∀ W : Submodule ℂ (Fin N → ℂ), (∀ g, ∀ y ∈ W, Matrix.mulVec (ρ' g).val y ∈ W) → W = ⊥ ∨ W = ⊤) ∧ 0 < N :=
    ⟨fun W hW => hirr.1 W fun g y hy => by rw [← hρ' g]; exact hW _ y hy, hirr.2⟩
  obtain ⟨a', hm'⟩ := (hM0 F M hGM).ex N ρ'
  have hres : MatchesFrobeniusPowers (trc ρ) (bc K a') := by
    have h := (hM1 F K M hGM).1 (trc ρ') a' hm'
    have e : (fun g : Gal(M/K) => trc ρ' (g.restrictScalars F)) = trc ρ := funext fun g => by
      show trc ρ' (i g) = trc ρ g
      simp only [trc, hρ']
    rwa [e] at h
  have hiso : Iso (bc K a) (bc K a') := ((hM0 K M hGMK).uniq (trc ρ) _ _ hmM).1 hres
  obtain ⟨f', hf'⟩ := GaloisTypeDescent.par_of hS hL hAd N ρ' hirr' hsolM a' hm'
  obtain ⟨f, hf⟩ := hca
  obtain ⟨g, hg⟩ := hcb
  have L1 := Kt.l1 F K
  have hbc : SolubleTowers.IsWeakBaseChange f g := by
    filter_upwards [L1.up _ hf, hg] with w h1 h2
    exact ⟨_, h1, h2⟩
  have hbc' : SolubleTowers.IsWeakBaseChange f' g := by
    filter_upwards [L1.up _ hf', hg, hiso] with w h1 h2 h3
    refine ⟨_, h1, ?_⟩
    rw [h3] at h2
    exact h2
  obtain ⟨χ, -, hχbc, hχ⟩ := (hCyc F K hAd hGal hpr).2.2.2 f f' g hbc hbc'
  have hops := (Kt.ops F).2.1
  let c : Pl F → ℂ := fun v => if h : ∃ z, Sat v χ.φ {z} then h.choose else 1
  have hc : ∀ v z, Sat v χ.φ {z} → c v = z := by
    intro v z hz
    have h : ∃ z, Sat v χ.φ {z} := ⟨z, hz⟩
    have e : c v = h.choose := dif_pos h
    rw [e]
    exact Multiset.singleton_inj.1 (hops χ v _ _ h.choose_spec hz)
  have hchr : IsUnitaryHeckeCharacter₂ c := ⟨χ, by
    filter_upwards [hχ] with v hv
    obtain ⟨a0, z, -, hz, -⟩ := hv
    rw [hc v z hz]; exact hz⟩
  have hiso2 : ∀ᶠ v in cofinite, a' v = (a v).map (c v * ·) := by
    filter_upwards [hχ, hf, hf'] with v hv h4 h5
    obtain ⟨a0, z, h1, h2, h3⟩ := hv
    rw [hops f v _ _ h4 h1, hc v z h2]
    exact hops f' v _ _ h5 h3
  have hfin : ∀ᶠ v in cofinite, c v ^ (Module.finrank F K).factorial = 1 := by
    filter_upwards [L1.down _ hχbc] with v hv
    obtain ⟨w, hw⟩ := L1.surj v
    obtain ⟨z, hz, hz1⟩ := hv w hw
    rw [hw] at hz
    rw [hc v z hz]
    obtain ⟨d, hd⟩ := Nat.dvd_factorial (L1.deg w).1 (L1.deg w).2.1
    rw [hd, pow_mul, hz1, one_pow]
  have hchr' : IsUnitaryHeckeCharacter₂ c⁻¹ := ((Kt.dec F).chr c hchr).2.1
  have hfo : FinOrd (sing c⁻¹) := ⟨(Module.finrank F K).factorial, Nat.factorial_pos _, by
    filter_upwards [hfin] with v hv z hz
    rw [sing, Multiset.mem_singleton] at hz
    rw [hz, Pi.inv_apply, inv_pow, hv, inv_one]⟩
  have hga' : GalSol a' := ⟨M, inferInstance, inferInstance, inferInstance, N, ρ', hGM, hsolM, hm'⟩
  have hgt : GalSol (tensorSatake (sing c⁻¹) a') := ((hG.1 F).2.1 _ _ ((hG.1 F).1 _ hchr' hfo) hga')
  refine (hG.1 F).2.2.1 _ _ ?_ hgt
  rw [← (Kt.l0 F).twE]
  filter_upwards [hiso2, hfin] with v h1 h2
  have hne : c v ≠ 0 := by
    intro h0; rw [h0, zero_pow (Nat.factorial_pos _).ne'] at h2; exact zero_ne_one h2
  simp only [tw, h1, Multiset.map_map, Function.comp_def, Pi.inv_apply, ← mul_assoc, inv_mul_cancel₀ hne, one_mul,
    Multiset.map_id']

end TransferCuspidality
end
end
