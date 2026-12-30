import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.Statements.ClassesWithoutForms
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.LargeGroupOfPairs.IntegersModuloPrimePower
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.LargeGroupOfPairs.WildIndex

noncomputable section
namespace ProPGrothendieck.CurvesOverTowers
open Filter ProPGrothendieck.SenTheoryCharts AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal Polynomial Multiplicative
open scoped Topology Classical
theorem tt_cl {p : ℕ} [hp : Fact p.Prime] (p2 : p ≠ 2) (E : IntermediateField ℚ_[p] (SenTheoryCharts.Qb p)) [FiniteDimensional ℚ_[p] E] : ∃ c : E → ZMod 2 × Prop, ∀ w w' : E, w ≠ 0 → w' ≠ 0 → c w = c w' → ∃ t, w = w' * t ^ 2 := by
  obtain ⟨π, m, π0, -, al⟩ := ne_unif E
  obtain ⟨φ, h, -⟩ := lattice_exists_surjective_integers_zmod_prime_pow E 1
  lift π to E using m
  choose! k hk using fun (w : E) (o : w ≠ 0) => al w w.2 (fun e => o (Subtype.ext e))
  have p0 : π ≠ 0 := norm_pos_iff.1 π0
  have n : ∀ w ≠ 0, ‖w / π ^ k w‖ = 1 := fun w b => by rw [norm_div, norm_zpow]; exact (div_eq_one_iff_eq (zpow_pos π0 _).ne').2 (hk w b)
  let O := (NormedField.valuation (K := E)).valuationSubring
  have rs : ∀ x : O, IsLocalRing.residue O x = 0 ↔ ‖x.1‖ < 1 := fun x => (IsLocalRing.residue_eq_zero_iff x).trans (Valuation.mem_maximalIdeal_iff _ _)
  have : Finite (IsLocalRing.ResidueField O) := by
    choose r hr using IsLocalRing.residue_surjective (R := O)
    exact .of_injective (fun a => φ (r a)) fun a b e => by
      rw [← hr a, ← hr b, ← sub_eq_zero, ← map_sub, rs]; exact ((h _ _ (r a).2 (r b).2).1 e).trans_lt (by simpa using norm_p_Qb_lt_one)
  have := Fintype.ofFinite (IsLocalRing.ResidueField O)
  have sq : ∀ u : E, ‖u - 1‖ < 1 → IsSquare u := fun u l => by
    obtain ⟨t, e, o⟩ : ∃ t : SenTheoryCharts.Qb p, u = t * t ∧ ‖t - 1‖ < 1 := (IsAlgClosed.exists_eq_mul_self (u : SenTheoryCharts.Qb p)).elim fun t e => (lt_or_ge ‖t - 1‖ 1).elim (fun o => ⟨t, e, o⟩) fun o => ⟨-t, by simpa using e, not_le.1 fun w =>
      (one_le_mul_of_one_le_of_one_le o w).not_gt (by rw [← norm_mul, ← norm_neg, show -((t - 1) * (-t - 1)) = ((u - 1 : E) : SenTheoryCharts.Qb p) by push_cast; linear_combination -e]; exact l)⟩
    refine ⟨⟨t, mem_of_fixed_by_fixingSubgroup E fun σ s => (mul_self_eq_mul_self_iff.1 (by rw [← map_mul, ← e]; exact s u)).resolve_right fun w => ?_⟩, Subtype.ext e⟩
    have := ne_lt o ((isom_bar σ _).trans_lt o)
    rw [map_sub, w, map_one, show t - 1 + (-t - 1) = -algebraMap ℚ_[p] _ (2 : ℕ) by rw [map_natCast]; push_cast; ring, norm_neg, norm_algebraMap', Padic.norm_natCast_lt_one_iff] at this
    exact p2 ((Nat.prime_dvd_prime_iff_eq hp.1 Nat.prime_two).1 this)
  refine ⟨fun w => (k w, ∀ o, IsSquare (IsLocalRing.residue O ⟨w / π ^ k w, o⟩)), fun w w' b b' e => ?_⟩
  obtain ⟨e, e'⟩ := Prod.mk.inj e
  obtain ⟨j, hj⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 e.symm
  obtain ⟨u, hu⟩ : ∃ u : O, u.1 = w / π ^ k w := ⟨⟨_, (n w b).le⟩, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v : O, v.1 = w' / π ^ k w' := ⟨⟨_, (n w' b').le⟩, rfl⟩
  have u0 := mt (rs u).1 (hu ▸ (n w b).not_lt)
  have v0 := mt (rs v).1 (hv ▸ (n w' b').not_lt)
  simp only [← hu, ← hv, Subtype.coe_eta, SetLike.coe_mem, forall_true_left] at e'
  obtain ⟨r, hr⟩ := IsLocalRing.residue_surjective.exists.1 ((quadraticChar_one_iff_isSquare (mul_ne_zero u0 v0)).1 (by
    rw [map_mul, show quadraticChar _ (IsLocalRing.residue O u) = quadraticChar _ (IsLocalRing.residue O v) by simp only [quadraticChar_apply, quadraticCharFun, u0, v0, e'], ← pow_two, quadraticChar_sq_one v0]))
  have r1 : ‖r.1‖ = 1 := le_antisymm r.2 (not_lt.1 fun l => mul_ne_zero u0 v0 (by rw [hr, (rs r).2 l, zero_mul]))
  have r0 : r.1 ≠ 0 := norm_ne_zero_iff.1 (r1 ▸ one_ne_zero)
  obtain ⟨t, ht⟩ := sq (u * v / (r * r)) (by rw [div_sub_one (mul_ne_zero r0 r0), norm_div, norm_mul, r1, mul_one, div_one]; exact (rs (u * v - r * r)).1 (by rw [map_sub, map_mul, map_mul, hr, sub_self]))
  refine ⟨t * r / v * π ^ j, ?_⟩
  rw [mul_pow, div_pow, mul_pow, pow_two t, ← ht, ← zpow_natCast (π ^ j), ← zpow_mul, mul_comm j, ← hj, zpow_sub₀ p0, hu, hv]
  field_simp
theorem tt_holds : TT := by
  intro p _ p2 U
  have fx := InfiniteGalois.fixingSubgroup_fixedField (⟨U.toSubgroup, U.isClosed⟩ : ClosedSubgroup _)
  have := (InfiniteGalois.isOpen_iff_finite (IntermediateField.fixedField U.toSubgroup)).1 (Subgroup.isOpen_mono fx.ge U.isOpen)
  obtain ⟨c, hc⟩ := tt_cl p2 (IntermediateField.fixedField U.toSubgroup)
  have z : ∀ a b : Multiplicative (ZMod 2), a ≠ 1 → b ≠ 1 → a = b ∧ a * b = 1 := by decide
  choose! y y0 hy using fun (φ : U →* Multiplicative (ZMod 2)) (o : IsOpen (φ.ker : Set U)) => show ∃ y ≠ (0 : SenTheoryCharts.Qb p), ∀ σ : U, σ.1 y = if φ σ = 1 then y else -y by
    by_cases! w : ∀ τ, φ τ = 1
    · exact ⟨1, one_ne_zero, by simp [w]⟩
    obtain ⟨τ, w⟩ := w
    obtain ⟨a, a1, a2⟩ := by simpa only [not_forall] using mt (n2_cl (S := φ.ker.map U.toSubgroup.subtype) (σ := τ) (U.isClosed.isClosedMap_subtype_val _ (Subgroup.isClosed_of_isOpen (G := U.toSubgroup) φ.ker o))) fun ⟨_, m, e⟩ => w (Subtype.ext e ▸ m)
    replace a1 : ∀ σ : U, φ σ = 1 → σ.1 a = a := fun σ m => a1 _ ⟨σ, m, rfl⟩
    refine ⟨a - τ.1 a, sub_ne_zero.2 (Ne.symm a2), fun σ => ?_⟩
    split_ifs with m
    · rw [map_sub, a1 σ m, show σ.1 (τ.1 a) = _ from τ.1.symm_apply_eq.1 (a1 (τ⁻¹ * σ * τ) (by simp [m]))]
    · rw [map_sub, show σ.1 a = _ from τ.1.symm_apply_eq.1 (a1 (τ⁻¹ * σ) (by simp [(z _ _ m w).1])), show σ.1 (τ.1 a) = a from a1 (σ * τ) ((map_mul _ _ _).trans (z _ _ m w).2), neg_sub]
  choose! w hw using fun φ o => show ∃ w : IntermediateField.fixedField U.toSubgroup, w.1 = y φ ^ 2 from ⟨⟨_, fun σ => (map_pow σ.1 _ 2).trans (by rw [hy φ o σ]; split_ifs <;> simp)⟩, rfl⟩
  refine (Set.encard_le_encard_of_injOn (f := c ∘ w) (Set.mapsTo_univ _ _) fun φ o ψ o' e => MonoidHom.ext fun σ => ?_).trans_eq (by simp)
  obtain ⟨t, ht⟩ := hc _ _ (fun v => pow_ne_zero 2 (y0 φ o) (by simp [← hw φ o, v])) (fun v => pow_ne_zero 2 (y0 ψ o') (by simp [← hw ψ o', v])) e
  obtain ⟨t, ht⟩ : ∃ t : IntermediateField.fixedField U.toSubgroup, y φ = y ψ * t := (sq_eq_sq_iff_eq_or_eq_neg.1 (show y φ ^ 2 = (y ψ * t) ^ 2 by rw [mul_pow, ← hw φ o, ← hw ψ o', ht]; rfl)).elim (⟨t, ·⟩) fun v => ⟨-t, by simpa using v⟩
  have := hy φ o σ
  rw [ht, map_mul, hy ψ o' σ, show σ.1 t = t from t.2 σ, ite_mul, neg_mul, ← ht] at this
  split_ifs at this with a b b
  exacts [b.trans a.symm, (y0 φ o (CharZero.eq_neg_self_iff.1 this)).elim, (y0 φ o (CharZero.neg_eq_self_iff.1 this)).elim, (z _ _ b a).1]
end ProPGrothendieck.CurvesOverTowers
