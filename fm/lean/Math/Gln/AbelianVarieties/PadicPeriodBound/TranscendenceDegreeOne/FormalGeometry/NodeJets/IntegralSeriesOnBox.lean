import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Statements.PeriodBound.NodeJets
import Gln.AbelianVarieties.MumfordTate.TateForms.GaloisRepresentations.TorsionTower.ValueHomomorphism
import Gln.AbelianVarieties.MumfordTate.TateForms.Families.TorsionTower.Generic

open Filter Topology Matrix NumberField
noncomputable section
namespace TranscendenceDegreeOne.E
open PeriodBoundConeSystems Classical MumfordTateTateForms.LG MumfordTateTateForms.LG.Raw
open MvPowerSeries (coeff)
variable {n : ℕ}

theorem gm_nat {p m : ℕ} [Fact p.Prime] (h : ¬p ∣ m) : ‖(m : ℂ_[p])‖ = 1 := by
  rw [← map_natCast (algebraMap ℚ_[p] ℂ_[p]), norm_algebraMap']
  exact Padic.norm_natCast_eq_one_iff.2 ((Nat.Prime.coprime_iff_not_dvd Fact.out).2 h)
theorem gm_le {p m : ℕ} [Fact p.Prime] (io : ℂ →+* ℂ_[p]) (h : ¬p ∣ m) {x : ℂ} (k : IsIntegral ℤ (m * x)) : ‖io x‖ ≤ 1 := by
  have := int_norm io (fun r : ℤ => by simpa using IsUltrametricDist.norm_intCast_le_one ℂ_[p] r) k
  rwa [map_mul, map_natCast, norm_mul, gm_nat h, one_mul] at this
def gmBox {S : Type} [CommRing S] (O : Subring S) (n M : ℕ) : Subring (PS n S) where
  carrier := {F | ∀ β : Fin n →₀ ℕ, (∀ i, β i < M) → coeff β F ∈ O}
  mul_mem' a b β h := by
    rw [MvPowerSeries.coeff_mul]
    refine sum_mem fun x k => ?_
    obtain rfl := Finset.HasAntidiagonal.mem_antidiagonal.1 k
    exact mul_mem (a _ fun i => (Nat.le_add_right _ _).trans_lt (h i)) (b _ fun i => (Nat.le_add_left _ _).trans_lt (h i))
  one_mem' β _ := by rw [MvPowerSeries.coeff_one]; split_ifs <;> simp
  add_mem' a b β h := add_mem (a β h) (b β h)
  zero_mem' β _ := zero_mem O
  neg_mem' a β h := neg_mem (a β h)

theorem jets_integral_of_vanishing (V : NodeJetVanishing) : JetsIntegralStatement := by
  intro K₀ n g l _ Φ K hf le fin ze z D δ e'
  have h : Std Φ K l := ⟨hf, le, fin⟩
  obtain ⟨d, H, d0, -, hd⟩ := MumfordTateTateForms.exists_common_denominator_small_family (x := fun t => (e' t : ℂ)) fun t =>
    IntermediateField.isAlgebraic_iff.1 (Algebra.IsAlgebraic.isAlgebraic (e' t))
  obtain ⟨X⟩ := hf.cover K le fin 0
  filter_upwards [eventually_gt_atTop (d + D.N)] with q hq v ev L
  have two := D.two
  have nd : ¬v.p.1 ∣ d := Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
  have nN : ∀ s, ¬v.p.1 ∣ D.N ^ s := fun s k => Nat.not_dvd_of_pos_of_lt (by omega) (by omega) (v.p.2.dvd_of_dvd_pow k)
  have pt : ∀ f : RegK Φ K, ‖L.io (f.1 z)‖ ≤ 1 := fun f => by
    obtain ⟨s, hs⟩ := sz_int h (isIntegral_algebraMap (x := f))
    exact gm_le _ (nN s) (by exact_mod_cast (D.sz _ X s _ (hs _ X (X.le f.2))).1)
  have e : ∀ f : RegK Φ K, regSer hf L.io z f = MvPowerSeries.map L.io (Φ.ser z (ext Φ f)) := fun _ => rfl
  have sr : ∀ f β, coeff β (D.s f) ∈ L.O := fun f β => (L.io_le _).2 (by
    have := map_regular_mem_integralSeries h (regSer hf L.io z) (fun f => by rw [e, MvPowerSeries.constantCoeff_map, MumfordTateTateForms.LG.ser_const hf]; exact pt f)
      (fun c k => ⟨L.io c, by rw [e, ser_cst hf, MvPowerSeries.map_C]⟩)
      (fun i => ⟨L.io (Φ.y z i), by rw [e, chartSeries_coordinate hf, map_add, MvPowerSeries.map_C, MvPowerSeries.map_X]⟩) f β
    rwa [e, ← D.s_eq] at this)
  have inj : Function.Injective (L.up (n := n)) := fun _ _ k => MvPowerSeries.ext fun β => Subtype.ext (congrArg (coeff β) k)
  let s : RegK Φ K → PS n L.O := fun f β => ⟨_, sr f β⟩
  have hs : ∀ f, L.up (s f) = D.s f := fun _ => rfl
  refine ⟨⟨⟨fun i => ⟨D.y i, (L.io_le _).2 (D.y_eq i ▸ pt ⟨_, pol_le (coordinate_mem_polynomialSubring i)⟩)⟩, fun _ => rfl, ⟨⟨⟨s, inj (by simp only [hs, map_one])⟩,
    fun _ _ => inj (by simp only [hs, map_mul])⟩, inj (by simp only [hs, map_zero]), fun _ _ => inj (by simp only [hs, map_add])⟩, hs⟩⟩, fun E M hM => ?_⟩
  have bx : ∀ t, D.f e' t ∈ gmBox L.O n M := fun t => sum_mem fun b _ => mul_mem (prod_mem fun s _ β k => (L.io_le _).2 (gm_le _ (fun q => by
      rcases (v.p.2.dvd_mul).1 q with q | q
      · exact nN _ (pow_mul D.N _ _ ▸ q)
      · obtain ⟨i, -, q⟩ := (v.p.2.prime.dvd_finsetProd_iff _).1 q
        have := (v.p.2.dvd_factorial).1 q
        have := k i
        omega) ((D.hur _ _ _).1 β le_rfl).1)) fun β _ => by
    rw [MvPowerSeries.coeff_C]
    split_ifs
    exacts [(L.io_le _).2 (gm_le _ nd (hd b).1), zero_mem _]
  choose P _ _ hP using fun t => (V n M L.O fun β => if k : ∀ i, β i < M then ⟨_, bx t β k⟩ else 0).2 E.y
  have c : ∀ t β, coeff β (L.up (pat E.y (P t))) = if ∀ i, β i < M then coeff β (D.f e' t) else 0 := fun t β => by
    rw [MvPowerSeries.coeff_map, hP]
    split_ifs with k
    exacts [congrArg L.O.subtype (dif_pos k), rfl]
  exact ⟨P, fun t β k => by rw [map_sub, c, if_pos k, sub_self], c⟩

end TranscendenceDegreeOne.E
