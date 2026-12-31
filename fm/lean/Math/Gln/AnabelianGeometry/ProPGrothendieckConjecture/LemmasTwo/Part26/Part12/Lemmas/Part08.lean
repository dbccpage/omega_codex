import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Reduction.Part11
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwenty.Section12.Part41

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.T1.L
open ProPGrothendieck.CurveTowers
open ProPGrothendieck.CurveTowers.T.L hiding IsCircleCoordinate ForAllCyclicTowersWithFamily GenusOneLevelParameterLemma D5 D8 GenusOneCoreLemma C2 LocalSheetsToOrbit LocalDiscAuxiliaryLemma TM
open Filter ProPGrothendieck.CurveTowers.G ProPGrothendieck.CurveTowers.F AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
open ProPGrothendieck.CurveTowers.O (primitiveRoot_pow_appr_eq_one_iff exists_pow_dvd_character_pow_iff_pow_dvd)
open AbsoluteGrothendieck.L0 (Qb)
theorem tower_zero_statement_of_powerSeriesLayers (pt : LocalDiscPointsLemma) (sh : LocalSheetsOfOneRadius) (mx : LocalPoleRemovalLemma) (ky : LocalKummerRootsExist) : TM := by
  intro p hp Y T v D x ζ O na vc gd dx vq inn hζ N B n 𝓢 l n2 sq BO ⟨cl, W, s, z, H⟩
  let o : Fin n := ⟨0, by omega⟩
  obtain ⟨d, u, hu, hd⟩ := exists_pow_dvd_character_pow_iff_pow_dvd l (by
    obtain ⟨_, _, κ, _, h⟩ := ((H o).2 ⟨1, n2⟩).2 (by simp [o])
    exact ⟨_, _, h⟩)
  choose γ hγ κ hκ using fun i => ((H i).2 o).1
  have E : ∀ᶠ M : ℕ in atTop, ∀ i k, i ≠ k → ∃ σ ∈ 𝓢, ∃ κ : _ → O.toSubgroup, (∀ j, σ j ∈ LocalTowerAutomorphisms T v N ∧ LocalAutomorphismCondition T v (σ j) ∧ σ j '' LocalDiscRegularFunctions T (W j) = LocalDiscRegularFunctions T (W j) ∧ MovesLocalPointTo T (W j) (σ j) (z j) (z j ∘ T.af (κ j))) ∧
      ¬ (p : ℤ_[p]) ^ M ∣ (l (κ i / κ k)).toAdd := eventually_all.2 fun i => eventually_all.2 fun k => eventually_imp_distrib_left.2 fun ne => by
    obtain ⟨σ, h1, κ, h3, h⟩ := ((H i).2 k).2 ne
    obtain ⟨n, hn⟩ := FiniteMultiplicity.of_not_isUnit (b := (l (κ i / κ k)).toAdd) PadicInt.prime_p.not_isUnit (by simpa [sub_eq_zero] using h)
    exact (eventually_ge_atTop (n + 1)).mono fun M m => ⟨σ, h1, κ, h3, fun q => hn ((pow_dvd_pow _ m).trans q)⟩
  filter_upwards [E, valuation_action_comp_twice_sub_lt_one pt sh mx ky p Y T v D x ζ O na vc gd dx vq inn hζ _ _ l _ d cl (H o).1.2, eventually_gt_atTop u] with M E lc uM y km
  obtain ⟨m, rfl⟩ : ∃ m, M = m + 1 + u := ⟨M - u - 1, by omega⟩
  have hθ := (hζ (m + 1 + u)).1
  obtain ⟨ψ, hψ⟩ : ∃ ψ : O.toSubgroup →* Qb p, ∀ e, ψ e = ζ (m + 1 + u) ^ (l e).toAdd.appr (m + 1 + u) := ⟨⟨⟨fun e => ζ (m + 1 + u) ^ (l e).toAdd.appr (m + 1 + u), by rw [map_one, pow_appr_eq_pow_of_toZModPow_eq (a := 0) hθ.pow_eq_one (by simp), pow_zero]⟩, fun a b => by
    rw [← pow_add]; exact pow_appr_eq_pow_of_toZModPow_eq hθ.pow_eq_one (by rw [map_mul, toAdd_mul, map_add, Nat.cast_add]; rfl)⟩, fun _ => rfl⟩
  have le : ∀ a ∈ IntermediateField.adjoin B {y}, a ∈ fx (Qb p) T.af (ψ.ker.map O.toSubgroup.subtype) := fun a h => mem_fixedField_ker_map_iff.2 fun e o => IntermediateField.adjoin_induction B (s := {y}) (p := fun a _ => T.af e a = a)
    (by rintro _ rfl; rw [km.2, ← hψ, o, one_smul]) (fun b => (section12_lemma19 T _ _).1 (BO b.2) e e.2) (fun _ _ _ _ a b => by rw [map_add, a, b]) (fun _ _ a => by rw [map_inv₀, a]) (fun _ _ _ _ a b => by rw [map_mul, a, b]) h
  have k1 : ∀ e, ψ e = 1 ↔ (p : ℤ_[p]) ^ (m + 1 + u) ∣ (l e).toAdd := fun e => by rw [hψ, primitiveRoot_pow_appr_eq_one_iff hθ]
  have k2 : ∀ j, ψ d ^ j = 1 ↔ p ^ (m + 1) ∣ j := fun j => by rw [← map_pow, k1, hd]
  have pr : IsPrimitiveRoot (ψ d) (p ^ (m + 1)) := ⟨(k2 _).2 dvd_rfl, fun j => (k2 j).1⟩
  have k3 : ∀ e, ψ e ^ p ^ (m + 1) = 1 := fun e => by
    rw [← map_pow, k1, map_pow, toAdd_pow, nsmul_eq_mul, pow_add _ (m + 1), Nat.cast_pow]
    exact mul_dvd_mul_left _ (hu e)
  have : NeZero (p ^ (m + 1)) := ⟨pow_ne_zero _ hp.1.ne_zero⟩
  have k4 : ∀ e, ∃ j : ℕ, ψ e = ψ (d ^ j) := fun e => by
    obtain ⟨j, -, h⟩ := pr.eq_pow_of_pow_eq_one (k3 e)
    exact ⟨j, by rw [map_pow, h]⟩
  obtain ⟨r, mr, w, mw, U, u1, u2, u3, u4, u5, u6, u7⟩ := lc m ψ _ y B km (H o).1.1 (hd _) k1 k4 rfl
  refine ⟨d, m, hψ d ▸ pr, r, ⟨mr, (IntermediateField.adjoin B {y}).algebraMap_mem ⟨r, mr⟩⟩, w, mw, U, u1, u2, u3, u4, u5, fun a h => u6 a (le a h), fun i => ⟨γ i, (hγ i).1.1⟩, fun i k ne => ?_⟩
  obtain ⟨σ, hσ, κ', h1, h2⟩ := E i k ne
  choose a ha using fun j => k4 (κ' j)
  refine ⟨σ * σ, sq σ hσ, fun j => mul_mem (h1 j).1.1.1 (h1 j).1.1.1, fun j => 2 * a j, fun q => h2 ?_, fun j b mb bU => ?_⟩
  · have := q.cancel_left_of_coprime (((Nat.coprime_primes hp.1 Nat.prime_two).2 Y.odd).pow_left _)
    rw [← k1, div_eq_mul_inv, map_mul, ha, map_pow, pow_eq_pow_of_modEq this pr.pow_eq_one, ← map_pow, ← ha, ← map_mul, mul_inv_cancel, map_one]
  replace mb := le b mb
  obtain ⟨c1, c2, c3, c4⟩ := conj_preserves_regularFunctions_and_moves (fun _ => (H j).1.2.1.1.mL) (fun _ => (H o).1.2.1.1.mL) (hγ j) (h1 j).1 (h1 j).2.1 (hκ j).1 (h1 j).2.2.1 (hκ j).2 (h1 j).2.2.2
  have := u7 N _ c1 (κ j * κ' j * (κ j)⁻¹) c2 c3 c4 b mb bU
  rw [← action_apply_comm_of_commute c1.2.1, ← RingAut.mul_apply (T.af _), ← map_mul, ← Subgroup.coe_mul, action_eq_of_mem_fixedField_ker (map_mem_fx_of_commute_af c1.2.1 (map_mem_fx_of_commute_af c1.2.1 mb)) (e' := d ^ (2 * a j)) (by
    have : ψ (κ j * κ' j * (κ j)⁻¹) = ψ (d ^ a j) := by rw [map_mul, map_mul, mul_right_comm, ← map_mul, mul_inv_cancel, map_one, one_mul, ha]
    rw [map_mul, this, ← map_mul, ← pow_add, two_mul])] at this
  convert this using 3
  simp
end ProPGrothendieck.MotivicMarkedExtensions.T1.L
