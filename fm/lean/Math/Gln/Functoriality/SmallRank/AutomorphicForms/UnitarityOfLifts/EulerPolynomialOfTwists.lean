import Gln.Functoriality.SmallRank.AutomorphicForms.UnitarityOfLifts.SplitOrInert
import Gln.Functoriality.SmallRank.GaloisRepresentations.RankOne.LiftingTheorems
import Gln.Functoriality.SmallRank.LFunctions.EulerProductComparison.LocalFactorsOfPairs
section
open NumberField Filter
open scoped Classical
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace BaseChangeAndInduction.UnitarityOfLifts
open AutomorphicRepresentationsGL WeilDeligneTheory CharactersWithLocalConditions AutomorphicTensorProduct
section
variable {K : Type} [Field K] [NumberField K]
theorem hecke_val_pow (η : Hecke K) (n : ℕ) (x) : ((η.pow (n : ℤ)).χ x : ℂ) = (η.χ x : ℂ) ^ n := by
  show ((η.χ ^ (n : ℤ)) x : ℂ) = _; simp
theorem eta_norm {η : Hecke K} {d : ℕ} (hd : 0 < d) (h : ∀ x, (η.χ x : ℂ) ^ d = 1) (x) : ‖(η.χ x : ℂ)‖ = 1 := by
  have := congrArg (fun z : ℂ => ‖z‖) (h x)
  simp only [norm_pow, norm_one] at this
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) hd.ne').1 this
theorem loc_pow (η : Hecke K) (n : ℕ) (v : AdelicSymplecticBasics.Pl K) (b) : ((η.pow (n : ℤ)).loc v b : ℂ) = ((η.loc v b : ℂ)) ^ n := by
  rw [Hecke.loc_apply, Hecke.loc_apply, hecke_val_pow]
end
variable {k k' : Fld} [NumberField k] [NumberField k'] {d : ℕ} {s : G} {σ : k' ≃+* k'} {η : Hecke k}
theorem eta_pow (hPl : AutomorphicTensorProduct.Places) (C : CycExt k k' d s σ η) (hd : d.Prime) (x) : (η.χ x : ℂ) ^ d = 1 := by
  have e : η.pow (d : ℤ) = Hecke.one k := LocalCoefficients.Lift.heckeChar_eq_of_loc_eq ∅ fun v _ y => by
    rw [LocalCoefficients.Lift.pow_loc, Hecke.loc_apply (Hecke.one k)]
    have h1 := (hPl k k' d s σ η C hd v).2.2.2.2.1
    have h2 := DFunLike.congr_fun h1 y
    rw [MonoidHom.pow_apply] at h2
    rw [zpow_natCast]; exact h2.trans rfl
  have := congrArg (fun χ : Hecke k => (χ.χ x : ℂ)) e
  simp only [hecke_val_pow] at this
  exact this.trans rfl
theorem isUnitaryHeckeCharacter_pow_of_cyclic (hPl : AutomorphicTensorProduct.Places) (C : CycExt k k' d s σ η) (hd : d.Prime) (j : ℕ) : UH (η.pow (j : ℤ)) := fun a => by
  show ‖((η.pow (j : ℤ)).χ a : ℂ)‖ = 1
  rw [hecke_val_pow, norm_pow, eta_norm hd.pos (eta_pow hPl C hd), one_pow]
theorem unitary_twist_of_isUnitaryHeckeCharacter (hG : Glob) {n : ℕ} (π : Cusp k (Fin n)) (hn : 0 < n) (χ : Hecke k) (hχ : UH χ) (u : π.Unitary) :
    (π.tw χ).Unitary := by
  obtain ⟨-, -, -, -, -, -, -, h8, -⟩ := hG k n π (Classical.arbitrary _) hn
  exact (h8 χ).2 hχ u
theorem eventually_placeUnder₂ (h : k ≤ k') {P : AutomorphicTensorProduct.Pl k → Prop} (hP : ∀ᶠ v in cofinite, P v) : ∀ᶠ w in cofinite, P (und h w) := by
  have hb := Filter.eventually_cofinite.1 hP
  refine Filter.eventually_cofinite.2 ((hb.biUnion fun v _ => (ov h v).finite_toSet).subset fun w hw => ?_)
  exact Set.mem_iUnion₂.2 ⟨und h w, hw, Finset.mem_coe.2 (mem_placesOver₇.2 rfl)⟩
theorem eventually_forall_placesOver₂ (h : k ≤ k') {Q : AutomorphicTensorProduct.Pl k' → Prop} (hQ : ∀ᶠ w in cofinite, Q w) :
    ∀ᶠ v in cofinite, ∀ w ∈ ov h v, Q w := by
  have hb := Filter.eventually_cofinite.1 hQ
  refine Filter.eventually_cofinite.2 ((hb.image (und h)).subset fun v hv => ?_)
  simp only [Set.mem_setOf_eq, not_forall] at hv
  obtain ⟨w, hw, hq⟩ := hv
  exact ⟨w, hq, mem_placesOver₇.1 hw⟩
end BaseChangeAndInduction.UnitarityOfLifts
end
end
section
open NumberField Filter
open scoped Classical
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace BaseChangeAndInduction.UnitarityOfLifts
open AutomorphicRepresentationsGL WeilDeligneTheory CharactersWithLocalConditions AutomorphicTensorProduct
variable {k k' : Fld} [NumberField k] [NumberField k'] {d : ℕ} {s : G} {σ : k' ≃+* k'} {η : Hecke k}
def DualTwistPow (η : Hecke k) (π : CF k) (j : ℕ) : CF k := cf ((π.f.dual).tw (η.pow (j : ℤ))) π.2
theorem satake_dual_twist_pow (hG : Glob) (hE : LocalExponentBounds) (π : CF k) (u : π.f.Unitary) (j : ℕ) (v : AutomorphicTensorProduct.Pl k) (h1 : (π.f.loc v).Sph)
    (h2 : ((DualTwistPow η π j).f.loc v).Sph) :
    sat ((DualTwistPow η π j).f.loc v) = ((sat (π.f.loc v)).map (starRingEnd ℂ)).map (· * (η.loc v (SymplecticTransfer.unif v) : ℂ) ^ j) := by
  obtain ⟨hd1, hd2⟩ := sat_dual hG hE π.f π.2 u v h1
  have e := SupportCharacterSeparation.sat_tw hG π.f.dual π.2 (η.pow (j : ℤ)) hd1 h2
  show sat ((π.f.dual.tw (η.pow (j : ℤ))).loc v) = _
  rw [e, hd2, ← sat_conj hE π.f π.2 u v h1]
  refine Multiset.map_congr rfl fun a _ => ?_
  rw [loc_pow]
theorem norm_unit (hG : Glob) (hE : LocalExponentBounds) (A : Isob k) (uA : AutomorphicTensorProduct.Unit A) (v : AutomorphicTensorProduct.Pl k) (hs : ∀ π ∈ A, (π.f.loc v).Sph) :
    ‖(satI A v).prod‖ = 1 := by
  rw [satI, Multiset.prod_bind, ← enum_prod A, norm_prod]
  exact Finset.prod_eq_one fun i _ => norm_prod_sat hG hE _ i.1.1.2 (uA _ (Multiset.mem_of_mem_toEnumFinset i.2)) v
    (hs _ (Multiset.mem_of_mem_toEnumFinset i.2))
def dualTwistPairs (hG : Glob) (hPl : AutomorphicTensorProduct.Places) (C : CycExt k k' d s σ η) (hd : d.Prime) (A : Isob k) (uA : AutomorphicTensorProduct.Unit A) :
    (A.toEnumFinset × A.toEnumFinset) × Fin d → UnitaryCuspFormPair k := fun p =>
  prr p.1.1.1.1 (DualTwistPow η p.1.2.1.1 p.2) (uA _ (Multiset.mem_of_mem_toEnumFinset p.1.1.2))
    (unitary_twist_of_isUnitaryHeckeCharacter hG _ p.1.2.1.1.2 _ (isUnitaryHeckeCharacter_pow_of_cyclic hPl C hd p.2) (uA _ (Multiset.mem_of_mem_toEnumFinset p.1.2.2)).dual)
theorem eul_eq_prod_eulerPolynomial_twists (hG : Glob) (hE : LocalExponentBounds) (hPl : AutomorphicTensorProduct.Places) (C : CycExt k k' d s σ η) (hd : d.Prime) (A : Isob k)
    (uA : AutomorphicTensorProduct.Unit A) (v : AutomorphicTensorProduct.Pl k) (h1 : ∀ π ∈ A, (π.f.loc v).Sph) (h2 : ∀ π ∈ A, ∀ j : Fin d, ((DualTwistPow η π j).f.loc v).Sph) :
    ∏ p, (dualTwistPairs hG hPl C hd A uA p).eul v = ∏ j ∈ Finset.range d,
      eulerPolynomial₂ (tens (satI A v) (((satI A v).map (starRingEnd ℂ)).map (· * (η.loc v (SymplecticTransfer.unif v) : ℂ) ^ j))) := by
  rw [Fintype.prod_prod_type, Finset.prod_comm, ← Fin.prod_univ_eq_prod_range]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [satI, Multiset.map_bind, Multiset.map_bind, eulerPoly_tensor_bind, Fintype.prod_prod_type, ← enum_prod A]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← enum_prod A]
  refine Finset.prod_congr rfl fun i' _ => ?_
  have m1 := Multiset.mem_of_mem_toEnumFinset i.2
  have m2 := Multiset.mem_of_mem_toEnumFinset i'.2
  show (prr _ _ _ _).eul v = _
  rw [eulerFactor_pair_eq_eulerPoly_tensor, satake_dual_twist_pow hG hE _ (uA _ m2) j v (h1 _ m2) (h2 _ m2 j)]
end BaseChangeAndInduction.UnitarityOfLifts
end
end
section
open NumberField Filter
open scoped Classical
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace BaseChangeAndInduction.UnitarityOfLifts
open AutomorphicRepresentationsGL WeilDeligneTheory CharactersWithLocalConditions AutomorphicTensorProduct
variable {k k' : Fld} [NumberField k] [NumberField k'] {d : ℕ} {s : G} {σ : k' ≃+* k'} {η : Hecke k}
theorem unitary_weakBaseChange (hP : RankinSelbergTheory.Part) (hG : Glob) (hE : LocalExponentBounds) (hPl : AutomorphicTensorProduct.Places) (C : CycExt k k' d s σ η) (hd : d.Prime)
    (A : Isob k) (A' : Isob k') (uA : AutomorphicTensorProduct.Unit A) (hW : WBC C.le A A') : AutomorphicTensorProduct.Unit A' := by
  have g1 : ∀ᶠ v in cofinite, ∀ π ∈ A, (π.f.loc v).Sph :=
    ((Filter.eventually_all_finset A.toFinset).2 fun π _ => glob_sph hG π).mono fun v hv π hπ =>
      hv π (Multiset.mem_toFinset.2 hπ)
  have g2 : ∀ᶠ v in cofinite, ∀ π ∈ A, ∀ j : Fin d, ((DualTwistPow η π j).f.loc v).Sph :=
    ((Filter.eventually_all_finset A.toFinset).2 fun π _ => Filter.eventually_all.2 fun (j : Fin d) =>
      glob_sph hG (DualTwistPow η π j)).mono fun v hv π hπ => hv π (Multiset.mem_toFinset.2 hπ)
  refine isobaricUnitarityOverExtension_of_bounds hP hG hE k k' C.le A' _ (dualTwistPairs hG hPl C hd A uA) ?_ ?_
  · filter_upwards [g1, g2, LocalCoefficients.BaseChangeRankOne.unr_ae η, eventually_forall_placesOver₂ C.le hW] with v h1 h2 h3 h4
    rw [eul_eq_prod_eulerPolynomial_twists hG hE hPl C hd A uA v h1 h2]
    rcases place_cases hPl C hd v h3 with ⟨-, hζ, hc, hf⟩ | ⟨w, hw, hf, hζ⟩
    · rw [hζ]
      simp only [one_pow, mul_one, Multiset.map_id']
      rw [Finset.prod_const, Finset.card_range]
      rw [Finset.prod_congr rfl fun w hw => by rw [h4 w hw, mem_placesOver₇.1 hw, hf w hw, Polynomial.expand_one]]
      rw [Finset.prod_const, hc]
      simp only [pow_one, Multiset.map_id']
    · have hw' : w ∈ ov C.le v := by rw [hw]; exact Finset.mem_singleton_self w
      rw [hw, Finset.prod_singleton, h4 w hw', mem_placesOver₇.1 hw', hf, Multiset.map_map]
      have e : ((starRingEnd ℂ) ∘ fun x : ℂ => x ^ d) = (fun x : ℂ => x ^ d) ∘ (starRingEnd ℂ) := by
        funext x; simp [map_pow]
      rw [e, ← Multiset.map_map]
      exact inert_id hζ hd.pos _ _
  · filter_upwards [hW, eventually_placeUnder₂ C.le g1] with w hw hs
    rw [hw, Multiset.prod_map_pow, Multiset.map_id', norm_pow, norm_unit hG hE A uA _ hs, one_pow]
end BaseChangeAndInduction.UnitarityOfLifts
end
end
