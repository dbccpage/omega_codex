import Gln.Functoriality.SmallRank.PadicGroups.CasselmanShalika.AffineRootBounds
section
open NumberField IsDedekindDomain Matrix Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryLift.UnitaryCasselmanShalika₂.Rb
open SymplecticTransfer AdelicSymplecticBasics SymplecticTransfer.LB LocalHarmonicAnalysis.Jac LocalHarmonicAnalysis.CasselmanShalikaSymplectic WhittakerFunctionals SymplecticTransfer.G1 SymplecticTransfer.G2 SymplecticTransfer.G4 LocalHarmonicAnalysis.GelfandKazhdan
variable {n : ℕ} {F : Type} [Field F] [NumberField F] {v : Pl F} [StarRing (Fv F v)] [NormedStarGroup (Fv F v)]
  {a : SymplecticIndex₂ n}
theorem ent (hw : wtB n a = 1) {u : Fv F v} (hu : u ≠ 0) (u1 : ‖u‖ = 1) {x b : Fv F v} (h)
    (hI : mA a u hu * rankOneRootElement a x b h * (mA a u hu)⁻¹ ∈ UnitaryIwahori n v) : ‖x‖ < 1 ∧ ‖b‖ < 1 := by
  obtain ⟨p0, p1, p2⟩ := positions_of_weight_eq_one hw
  have I2 := (mem_I.1 hI).2
  have E1 := I2 o (l a) (by omega)
  have E2 := I2 (l a.swap) (l a) (by omega)
  rw [mat_reflectionConjRootElem] at E1 E2
  rw [show Φ (f3 a) (RankOneLowerMatrix u x b) o (l a) = x / u from (blockEmbedding_apply_apply (f3_inj a) _ 1 0).trans (by simp [RankOneLowerMatrix]), norm_div, u1,
    div_one] at E1
  rw [show Φ (f3 a) (RankOneLowerMatrix u x b) (l a.swap) (l a) = b / (u * star u) from (blockEmbedding_apply_apply (f3_inj a) _ 2 0).trans (by simp [RankOneLowerMatrix]),
    norm_div, norm_mul, norm_star, u1, mul_one, div_one] at E2
  exact ⟨E1.trans_lt qInv_lt, E2.trans_lt qInv_lt⟩
theorem norm_cornerEntry_le_one (h2 : ‖(2 : Fv F v)‖ = 1) {x d : Fv F v} (hx : ‖x‖ ≤ 1) (hd : ‖d‖ ≤ 1) : ‖bb x d‖ ≤ 1 :=
  norm_add_le_of_le_local (by
    simp only [norm_div, norm_neg, norm_mul, norm_star, h2, div_one]
    exact mul_le_one₀ hx (norm_nonneg _) hx) hd
def rep (a : SymplecticIndex₂ n) (K : SkewResidueRepresentatives v) (p : Rp v × K.κ) : OddUnitaryAtPlace n v := rankOneRootElement a p.1.1 (bb p.1.1 (K.r p.2)) (hbb _ (K.sk _))
theorem Qeq (h2 : ‖(2 : Fv F v)‖ = 1) (hw : wtB n a = 1) {u : Fv F v} (hu : u ≠ 0) (u1 : ‖u‖ = 1) (K : SkewResidueRepresentatives v) :
    ((cj (UnitaryIwahori n v) (mA a u hu)⁻¹).relIndex (UnitaryIwahori n v) : ℝ) = qv v * Nat.card K.κ := by
  have t0 : (2 : Fv F v) ≠ 0 := two_ne_zero
  rw [relIndex_eq _ _ (rep a K) (fun p => xB_mem_iwahori_of_weight_one hw _ (Rp_residue_representatives.2.1 _ p.1.2) (norm_cornerEntry_le_one h2 (Rp_residue_representatives.2.1 _ p.1.2) (K.le _)))
    (fun j hj => ?_) (fun p p' hm => ?_), Nat.card_prod, Nat.cast_mul, card_residueClasses_eq_residueCard]
  · obtain ⟨x, b, h, x1, b1, R⟩ := exists_integral_conj_mul_mem_unitaryIwahori h2 hw hu u1 hj
    obtain ⟨r, rm, rc⟩ := Rp_residue_representatives.2.2.2 (-x) (by simpa using x1)
    have r1 : ‖r‖ ≤ 1 := Rp_residue_representatives.2.1 _ rm
    obtain ⟨t, ht⟩ : ∃ t, t = b + x * star x / 2 := ⟨_, rfl⟩
    have ts : star (-t) = - -t := by
      rw [ht]; simp only [star_add, star_div₀, star_mul', star_star, star_ofNat, star_neg]
      field_simp; linear_combination (-2 : Fv F v) * h
    have t1 : ‖-t‖ ≤ 1 := by
      rw [norm_neg, ht]
      refine norm_add_le_of_le_local b1 ?_
      simp only [norm_div, norm_mul, norm_star, h2, div_one]
      exact mul_le_one₀ x1 (norm_nonneg _) x1
    obtain ⟨i, hi⟩ := K.dec _ ts t1
    refine ⟨(⟨r, rm⟩, i), ?_⟩
    have e1 : ‖r + x‖ < 1 := by
      rw [← norm_neg, show -(r + x) = -x - r by ring]; exact rc
    have e1' : ‖star (r + x)‖ < 1 := by rwa [norm_star]
    have hB : bb r (K.r i) + b - star r * x = -(-t - K.r i) + (r + x) * ((star x - star (r + x)) / 2) +
        star (r + x) * (-x / 2) := by
      rw [ht]; simp only [bb, star_add]; field_simp; ring
    have e2 : ‖bb r (K.r i) + b - star r * x‖ < 1 := by
      rw [hB]
      refine norm_add_lt_of_lt_local (norm_add_lt_of_lt_local (by rwa [norm_neg]) ?_) ?_
      · rw [norm_mul]
        refine mul_lt_one_of_nonneg_of_lt_one_left (norm_nonneg _) e1 ?_
        rw [norm_div, h2, div_one]
        exact completion_norm_sub_le₂ (by rwa [norm_star]) e1'.le
      · rw [norm_mul]
        refine mul_lt_one_of_nonneg_of_lt_one_left (norm_nonneg _) e1' ?_
        rw [norm_div, h2, div_one, norm_neg]; exact x1
    have W := low0 hw hu u1 (heisenberg_relation_add (hbb r (K.sk i)) h) ((norm_lt_one_iff _).1 e1) ((norm_lt_one_iff _).1 e2)
    rw [← heisenbergElement_mul a (hbb r (K.sk i)) h] at W
    have := mul_mem R (inv_mem W)
    refine mem_conjSubgroup_iff₁₀.2 ?_
    rw [inv_inv]
    convert this using 1
    simp only [rep]; group
  · obtain ⟨⟨r, rm⟩, i⟩ := p
    obtain ⟨⟨r', rm'⟩, i'⟩ := p'
    have hm' := mem_conjSubgroup_iff₁₀.1 hm
    rw [inv_inv] at hm'
    simp only [rep, xB_inv_eq_xB_neg_star, heisenbergElement_mul] at hm'
    obtain ⟨f1, f2⟩ := ent hw hu u1 _ hm'
    obtain rfl : r = r' := Rp_residue_representatives.2.2.1 _ rm _ rm' (by rwa [sub_eq_add_neg])
    have hB : bb r (K.r i) + star (bb r (K.r i')) - star r * -r = K.r i - K.r i' := by
      simp only [bb, star_add, star_div₀, star_neg, star_mul', star_star, star_ofNat, K.sk]
      field_simp; ring
    rw [hB] at f2
    rw [K.uniq _ _ f2]
end UnitaryLift.UnitaryCasselmanShalika₂.Rb
end
end
section
open NumberField IsDedekindDomain Matrix Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryLift.UnitaryCasselmanShalika₂
open SymplecticTransfer AdelicSymplecticBasics SymplecticTransfer.LB LocalHarmonicAnalysis.Jac LocalHarmonicAnalysis.CasselmanShalikaSymplectic WhittakerFunctionals SymplecticTransfer.G1 SymplecticTransfer.G2 SymplecticTransfer.G4 LocalHarmonicAnalysis.GelfandKazhdan
namespace Rb
section gen
variable {k : Type} [Field k] [StarRing k]
def RankOneSquareDiagonal (u : k) : Matrix (Fin 3) (Fin 3) k := !![u / star u, 0, 0; 0, 1, 0; 0, 0, u / star u]
theorem sqM {u : k} (hu : u ≠ 0) : Mam u * Mam u = RankOneSquareDiagonal u := by
  have : star u ≠ 0 := by simpa using hu
  ext p q; fin_cases p <;> fin_cases q <;> simp [RankOneSquareDiagonal, Mam, Matrix.mul_apply, Fin.sum_univ_three, hu, this] <;> field_simp
end gen
variable {n : ℕ} {F : Type} [Field F] [NumberField F] {v : Pl F} [StarRing (Fv F v)] [NormedStarGroup (Fv F v)]
  {a : SymplecticIndex₂ n}
theorem mat_reflection_mul_self {u : Fv F v} (hu : u ≠ 0) : mat (mA a u hu * mA a u hu) = Φ (f3 a) (RankOneSquareDiagonal u) := by
  rw [← sqM hu, Φ_mul (f3_inj a)]; rfl
theorem norm_SM_apply_le_one {u : Fv F v} (hu : u ≠ 0) : ∀ p q, ‖RankOneSquareDiagonal u p q‖ ≤ 1 := fun p q => by
  have e : ‖u / star u‖ = 1 := by rw [norm_div, norm_star, div_self (by simpa using hu)]
  fin_cases p <;> fin_cases q <;> first | exact e.le | simp [RankOneSquareDiagonal]
theorem lt_of_b {x b : Fv F v} (h : b + star b + star x * x = 0) (hb : ‖b‖ < 1) : ‖x‖ < 1 := by
  have e : ‖x‖ * ‖x‖ < 1 := by
    have : ‖b + star b‖ < 1 := norm_add_lt_of_lt_local hb (by rwa [norm_star])
    rwa [eq_neg_of_add_eq_zero_left h, norm_neg, norm_mul, norm_star] at this
  by_contra z
  push Not at z
  nlinarith [norm_nonneg x]
def R0 (h2 : ‖(2 : Fv F v)‖ = 1) (hw : wtB n a = 1) {u : Fv F v} (hu : u ≠ 0) (u1 : ‖u‖ = 1) : R1 (UnitaryIwahori n v) where
  s := mA a u hu
  X := {g | ∃ x b h, ‖x‖ ≤ qv v ^ (-(0 : ℤ)) ∧ ‖b‖ ≤ qv v ^ (-(0 : ℤ)) ∧ g = rankOneRootElement a x b h}
  xI := by
    rintro _ ⟨x, b, h, hx, hb, rfl⟩
    exact xB_mem_iwahori_of_weight_one hw h (by simpa using hx) (by simpa using hb)
  dec j hj := by
    obtain ⟨x, b, h, x1, b1, R⟩ := exists_integral_conj_mul_mem_unitaryIwahori h2 hw hu u1 hj
    exact ⟨(rankOneRootElement a x b h)⁻¹, ⟨-x, star b, _, by simpa using x1, by simpa using b1, xB_inv_eq_xB_neg_star a h⟩, by rwa [inv_inv]⟩
  ss := mem_unitaryIwahori_of_lower_entries_small hw (mat_reflection_mul_self hu) (norm_SM_apply_le_one hu) (by simp [RankOneSquareDiagonal, (residueCard_pos₃ v).le]) (by simp [RankOneSquareDiagonal, (residueCard_pos₃ v).le])
    (by simp [RankOneSquareDiagonal, (residueCard_pos₃ v).le])
  un := by
    rintro _ ⟨x, b, h, hx, hb, rfl⟩ hn
    simp only [neg_zero, zpow_zero] at hx hb
    have b1 : ‖b‖ = 1 := hb.eq_or_lt.resolve_right fun z =>
      hn (low0 hw hu u1 h ((norm_lt_one_iff _).1 (lt_of_b h z)) ((norm_lt_one_iff _).1 z))
    have b0 : b ≠ 0 := fun z => by simp [z] at b1
    refine ⟨_, ⟨u * x / star b, u * star u / b, hy b0 h, ?_, ?_, rfl⟩, un0 hw hu u1 b1 hx h b0⟩
    · simpa [norm_div, norm_mul, norm_star, u1, b1] using hx
    · simp [norm_div, norm_mul, norm_star, u1, b1]
  op := I_open
def R2 (h2 : ‖(2 : Fv F v)‖ = 1) (hw : wtB n a = -n) {u : Fv F v} (hu : u ≠ 0) (u1 : ‖u‖ = (qv v)⁻¹) : R1 (UnitaryIwahori n v) where
  s := mA a u hu
  X := {g | ∃ x b h, ‖x‖ ≤ qv v ^ (-(1 : ℤ)) ∧ ‖b‖ ≤ qv v ^ (-(1 : ℤ)) ∧ g = rankOneRootElement a x b h}
  xI := by
    rintro _ ⟨x, b, h, hx, hb, rfl⟩
    exact xB_mem_iwahori_of_weight_neg hw h (by simpa using hx) (by simpa using hb)
  dec j hj := by
    obtain ⟨t, ts, t1, R⟩ := exists_skew_conj_mul_mem_unitaryIwahori h2 hw hu u1 hj
    exact ⟨(rankOneRootElement a 0 t (hz ts))⁻¹, ⟨-0, star t, _, by simp [(residueCard_pos₃ v).le], by simpa using t1, xB_inv_eq_xB_neg_star a _⟩, by rwa [inv_inv]⟩
  ss := mem_unitaryIwahori_of_upper_entries_small hw (mat_reflection_mul_self hu) (norm_SM_apply_le_one hu) (by simp [RankOneSquareDiagonal, (residueCard_pos₃ v).le]) (by simp [RankOneSquareDiagonal, (residueCard_pos₃ v).le])
    (by simp [RankOneSquareDiagonal, (residueCard_pos₃ v).le])
  un := by
    rintro _ ⟨x, b, h, hx, hb, rfl⟩ hn
    have qq := qp (v := v)
    have q' : (qv v)⁻¹ ≠ 0 := by positivity
    rw [_root_.zpow_neg_one] at hx hb
    have b1 : ‖b‖ = (qv v)⁻¹ := hb.eq_or_lt.resolve_right fun z => hn (conj_rankOneUnipotent_mem_unitaryIwahori hw hu u1 h hx (by
      have := (norm_lt_zpow_iff b (-2)).1 (by simpa using z)
      simpa [_root_.zpow_neg, inv_pow] using this))
    have b0 : b ≠ 0 := fun z => q' (by rw [← b1, z, norm_zero])
    refine ⟨_, ⟨u * x / star b, u * star u / b, hy b0 h, ?_, ?_, rfl⟩, un1 hw hu u1 b1 hx h b0⟩
    · rw [_root_.zpow_neg_one, norm_div, norm_mul, norm_star, u1, b1, mul_div_cancel_left₀ _ q']; exact hx
    · rw [_root_.zpow_neg_one, norm_div, norm_mul, norm_star, u1, b1, mul_div_cancel_left₀ _ q']
  op := I_open
end Rb
open Rb
theorem rbc : RankOneDatumShortAndAffineRoot := fun F _ _ v _ _ n a m u hu0 hU hn hc => by
  rcases hc with ⟨rfl, hw⟩ | ⟨rfl, hw⟩
  · have u1 : ‖u‖ = 1 := by simpa using hn
    exact ⟨R0 hU.1 hw hu0 u1, rfl, rfl, fun _ K => Qeq hU.1 hw hu0 u1 K⟩
  · have u1 : ‖u‖ = (qv v)⁻¹ := by simpa using hn
    exact ⟨R2 hU.1 hw hu0 u1, rfl, rfl, fun e => absurd e one_ne_zero⟩
end UnitaryLift.UnitaryCasselmanShalika₂
end
end
