import Gln.Functoriality.SmallRank.PadicGroups.CasselmanShalika.RankOneIndex
import Gln.Functoriality.SmallRank.PadicGroups.CasselmanShalika.RankOneData
import Gln.Functoriality.SmallRank.PadicGroups.CasselmanShalika.AlcoveWalkInjectivity
section
open NumberField IsDedekindDomain Matrix Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryBaseChange.IndexInvolution
open UnitaryLift UnitaryLift.UnitaryCasselmanShalika₂ UnitaryLift.UnitaryCasselmanShalika₂.Rb UnitaryLift.UnitaryCasselmanShalika₂.In SymplecticTransfer AdelicSymplecticBasics SymplecticTransfer.LB LocalHarmonicAnalysis.Jac LocalHarmonicAnalysis.CasselmanShalikaSymplectic WhittakerFunctionals SymplecticTransfer.G1 SymplecticTransfer.G2 SymplecticTransfer.G4 LocalHarmonicAnalysis.GelfandKazhdan
variable {n : ℕ} {F : Type} [Field F] [NumberField F] {v : Pl F} [StarRing (Fv F v)] [NormedStarGroup (Fv F v)]
  {a : SymplecticIndex₂ n}
variable (v) in
def UV : Prop := ∃ b : Fv F v, ‖b‖ ≤ 1 ∧ ‖star b - b‖ = 1
theorem UV.beta (h : UV v) : ∃ β : Fv F v, ‖β‖ ≤ 1 ∧ β + star β = 1 := by
  obtain ⟨b, b1, d⟩ := h
  have d0 : star b - b ≠ 0 := fun z => by simp [z] at d
  have d1 : b - star b ≠ 0 := fun z => d0 (by rw [← neg_sub, z, neg_zero])
  refine ⟨star b / (star b - b), ?_, ?_⟩
  · rw [norm_div, d, div_one, norm_star]; exact b1
  · simp only [star_div₀, star_sub, star_star]
    field_simp
    ring
theorem UV.herm (h : UV v) : ∃ p : Fv F v, ‖p‖ = (qv v)⁻¹ ∧ star p = p := by
  obtain ⟨b, b1, d⟩ := h
  obtain ⟨p, hp⟩ : ∃ p : Fv F v, ‖p‖ = (qv v)⁻¹ := ⟨_, by simpa using norm_unif_zpow v 1⟩
  have hs : ‖star p‖ = (qv v)⁻¹ := by rw [norm_star, hp]
  by_cases e : ‖p + star p‖ = (qv v)⁻¹
  · exact ⟨_, e, by simp [add_comm]⟩
  have l : ‖p + star p‖ < (qv v)⁻¹ := (norm_add_le_of_le_local hp.le hs.le).lt_of_ne e
  have l2 : ‖b * (p + star p)‖ < (qv v)⁻¹ := by
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) b1).trans_lt l
  have l3 : ‖(star b - b) * star p‖ = (qv v)⁻¹ := by rw [norm_mul, d, one_mul, hs]
  refine ⟨b * p + star b * star p, ?_, by simp [add_comm]⟩
  have e2 : b * p + star b * star p = b * (p + star p) + (star b - b) * star p := by ring
  rw [e2]
  refine (norm_add_le_of_le_local l2.le l3.le).eq_or_lt.resolve_right fun z => ?_
  have := UnitaryLift.UnitaryCasselmanShalika₂.completion_norm_sub_lt z l2
  rw [add_sub_cancel_left, l3] at this
  exact this.false
theorem exists_skew_norm_add_mul_le {β : Fv F v} (b1 : ‖β‖ ≤ 1) (hβ : β + star β = 1) {A B : Fv F v} (hA : ‖A‖ = 1) :
    ∃ t, star t = -t ∧ ‖t‖ ≤ ‖B‖ ∧ ‖B + A * t‖ ≤ ‖A * star B + B * star A‖ := by
  have A0 : A ≠ 0 := fun z => by simp [z] at hA
  have A1 : star A ≠ 0 := by simpa using A0
  have sb : ‖star β‖ ≤ 1 := by rwa [norm_star]
  refine ⟨-(β * (B / A) - star β * (star B / star A)), ?_, ?_, ?_⟩
  · simp only [star_div₀, star_neg, star_sub, star_mul', star_star]; ring
  · rw [norm_neg]
    refine UnitaryLift.UnitaryCasselmanShalika₂.completion_norm_sub_le₂ ?_ ?_
    · rw [norm_mul, norm_div, hA, div_one]; exact mul_le_of_le_one_left (norm_nonneg _) b1
    · rw [norm_mul, norm_div, norm_star, norm_star, norm_star, hA, div_one]
      exact mul_le_of_le_one_left (norm_nonneg _) b1
  · have e : B + A * (-(β * (B / A) - star β * (star B / star A))) =
        star β * (A * star B + B * star A) / star A := by
      field_simp
      linear_combination (-(B * star A)) * hβ
    rw [e, norm_div, norm_mul, norm_star, norm_star, hA, div_one]
    exact mul_le_of_le_one_left (norm_nonneg _) b1
def bU (β x d : Fv F v) : Fv F v := -β * (x * star x) + d
theorem hbU {β : Fv F v} (hβ : β + star β = 1) (x : Fv F v) {d : Fv F v} (hd : star d = -d) :
    bU β x d + star (bU β x d) + star x * x = 0 := by
  simp only [bU, star_add, star_neg, star_mul', star_star, hd]
  linear_combination (-(x * star x)) * hβ
theorem exists_skew_conj_mem_iwahori {β : Fv F v} (β1 : ‖β‖ ≤ 1) (hβ : β + star β = 1) (hw : wtB n a = -n) {u : Fv F v} (hu : u ≠ 0)
    (u1 : ‖u‖ = (qv v)⁻¹) {j : OddUnitaryAtPlace n v} (hj : j ∈ UnitaryIwahori n v) : ∃ (t : Fv F v) (ht : star t = -t), ‖t‖ ≤ (qv v)⁻¹ ∧
      mA a u hu * (j * rankOneRootElement a 0 t (hz ht)) * (mA a u hu)⁻¹ ∈ UnitaryIwahori n v := by
  obtain ⟨p0, p1, p2, p3⟩ := pos1 hw
  have I2 := (mem_I.1 hj).2
  obtain ⟨t, ts, tn, te⟩ := exists_skew_norm_add_mul_le β1 hβ (B := mat j (l a) (l a.swap)) (I_diag hj (l a))
  have hi : ‖mat j (l a) (l a) * star (mat j (l a) (l a.swap)) + mat j (l a) (l a.swap) * star (mat j (l a) (l a))‖ ≤
      (qv v)⁻¹ ^ 2 := iso j (l a) (ne3 a).2.2.1 (sq_nonneg _) fun c c1 c2 => by
    have x1 : pp c ≠ -n := fun e => c1 (eq_iff_position_eq.2 (e.trans p0.symm))
    have x2 : pp c ≠ n := fun e => c2 (eq_iff_position_eq.2 (e.trans p2.symm))
    have := neg_le_position_and_le c; have := pp_sw c
    rw [sq]; exact mul_le_mul (I2 _ _ (by omega)) (I2 _ _ (by omega)) (norm_nonneg _) q0
  have tq := tn.trans (I2 (l a) (l a.swap) (by omega))
  refine ⟨t, ts, tq, conj_mem_unitaryIwahori_of_entry_le_inv_sq hw hu u1 (mul_mem hj (xB_mem_iwahori_of_weight_neg hw _ (by simp [(residueCard_pos₃ v).le]) tq)) ?_⟩
  rw [col_s, mul_zero, add_zero]; exact te.trans hi
theorem exists_rootElement_conj_mem_iwahori {β : Fv F v} (β1 : ‖β‖ ≤ 1) (hβ : β + star β = 1) (hw : wtB n a = 1) {u : Fv F v} (hu : u ≠ 0)
    (u1 : ‖u‖ = 1) {j : OddUnitaryAtPlace n v} (hj : j ∈ UnitaryIwahori n v) : ∃ (x b : Fv F v) (h : b + star b + star x * x = 0), ‖x‖ ≤ 1 ∧
      ‖b‖ ≤ 1 ∧ mA a u hu * (j * rankOneRootElement a x b h) * (mA a u hu)⁻¹ ∈ UnitaryIwahori n v := by
  obtain ⟨p0, p1, p2⟩ := positions_of_weight_eq_one hw
  have hA := I_diag hj (l a)
  have A0 : mat j (l a) (l a) ≠ 0 := fun z => by simp [z] at hA
  obtain ⟨x, hx⟩ : ∃ x, x = star (mat j (l a) o / mat j (l a) (l a)) := ⟨_, rfl⟩
  have x1 : ‖x‖ ≤ 1 := by rw [hx, norm_star, norm_div, hA, div_one]; exact (mem_I.1 hj).1 _ _
  have b1 : ‖bU β x 0‖ ≤ 1 := by
    simp only [bU, add_zero, norm_mul, norm_neg, norm_star]
    exact mul_le_one₀ β1 (by positivity) (mul_le_one₀ x1 (norm_nonneg _) x1)
  have y0 := xB_mem_iwahori_of_weight_one hw (hbU hβ x (d := 0) (by simp)) x1 b1
  obtain ⟨k, hk⟩ : ∃ k, k = j * rankOneRootElement a x (bU β x 0) (hbU hβ x (by simp)) := ⟨_, rfl⟩
  have kI : k ∈ UnitaryIwahori n v := hk ▸ mul_mem hj y0
  have ko : mat k (l a) o = 0 := by
    rw [hk, col_o, hx, star_star]; field_simp; ring
  have I1 := (mem_I.1 kI).1; have I2 := (mem_I.1 kI).2
  obtain ⟨t, ts, tn, te⟩ := exists_skew_norm_add_mul_le β1 hβ (B := mat k (l a) (l a.swap)) (I_diag kI (l a))
  have hi : ‖mat k (l a) (l a) * star (mat k (l a) (l a.swap)) + mat k (l a) (l a.swap) * star (mat k (l a) (l a))‖ ≤
      (qv v)⁻¹ := iso k (l a) (ne3 a).2.2.1 q0 fun c c1 c2 => by
    have x1 : pp c ≠ 1 := fun e => c1 (eq_iff_position_eq.2 (e.trans p0.symm))
    have x2 : pp c ≠ -1 := fun e => c2 (eq_iff_position_eq.2 (e.trans p2.symm))
    have := pp_sw c
    by_cases c0 : c = o
    · subst c0; rw [show sw (o : OddUnitaryIndex n) = o from rfl, ko]; simp [(residueCard_pos₃ v).le]
    have x3 : pp c ≠ 0 := fun e => c0 (eq_iff_position_eq.2 (e.trans p1.symm))
    by_cases g : 1 < pp c
    · exact UnitaryLift.UnitaryCasselmanShalika₂.ml1 (I2 _ _ (by omega)) (I1 _ _) (norm_nonneg _)
    · rw [mul_comm]; exact UnitaryLift.UnitaryCasselmanShalika₂.ml1 (I2 _ _ (by omega)) (I1 _ _) (norm_nonneg _)
  have t1 := tn.trans (I1 _ _)
  have y1 := xB_mem_iwahori_of_weight_one hw (hz ts) (by simp) t1
  obtain ⟨k', hk'⟩ : ∃ k', k' = k * rankOneRootElement a 0 t (hz ts) := ⟨_, rfl⟩
  have k'I : k' ∈ UnitaryIwahori n v := hk' ▸ mul_mem kI y1
  have e1 : mat k' (l a) o = 0 := by rw [hk', col_o, ko]; simp
  have e2 : ‖mat k' (l a) (l a.swap)‖ ≤ (qv v)⁻¹ := by
    rw [hk', col_s, mul_zero, add_zero]; exact te.trans hi
  have e3 : ‖mat k' o (l a.swap)‖ ≤ (qv v)⁻¹ := twin k'I (i := l a) (j := o) (by omega) (by simp [e1, (residueCard_pos₃ v).le])
  have R := conj_mem_unitaryIwahori_of_entries_le_inv hw hu u1 k'I (by simp [e1, (residueCard_pos₃ v).le]) e2 e3
  rw [hk', hk, mul_assoc j, heisenbergElement_mul] at R
  refine ⟨_, _, _, ?_, ?_, R⟩
  · simpa using x1
  · rw [mul_zero, sub_zero]; exact norm_add_le_of_le_local b1 t1
def R0U {β : Fv F v} (β1 : ‖β‖ ≤ 1) (hβ : β + star β = 1) (hw : wtB n a = 1) {u : Fv F v} (hu : u ≠ 0) (u1 : ‖u‖ = 1) :
    R1 (UnitaryIwahori n v) where
  s := mA a u hu
  X := {g | ∃ x b h, ‖x‖ ≤ qv v ^ (-(0 : ℤ)) ∧ ‖b‖ ≤ qv v ^ (-(0 : ℤ)) ∧ g = rankOneRootElement a x b h}
  xI := by
    rintro _ ⟨x, b, h, hx, hb, rfl⟩
    exact xB_mem_iwahori_of_weight_one hw h (by simpa using hx) (by simpa using hb)
  dec j hj := by
    obtain ⟨x, b, h, x1, b1, R⟩ := exists_rootElement_conj_mem_iwahori β1 hβ hw hu u1 hj
    exact ⟨(rankOneRootElement a x b h)⁻¹, ⟨-x, star b, _, by simpa using x1, by simpa using b1, xB_inv_eq_xB_neg_star a h⟩, by rwa [inv_inv]⟩
  ss := mem_unitaryIwahori_of_lower_entries_small hw (mat_reflection_mul_self hu) (norm_SM_apply_le_one hu) (by simp [Rb.RankOneSquareDiagonal, (residueCard_pos₃ v).le]) (by simp [Rb.RankOneSquareDiagonal, (residueCard_pos₃ v).le])
    (by simp [Rb.RankOneSquareDiagonal, (residueCard_pos₃ v).le])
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
def R2U {β : Fv F v} (β1 : ‖β‖ ≤ 1) (hβ : β + star β = 1) (hw : wtB n a = -n) {u : Fv F v} (hu : u ≠ 0)
    (u1 : ‖u‖ = (qv v)⁻¹) : R1 (UnitaryIwahori n v) where
  s := mA a u hu
  X := {g | ∃ x b h, ‖x‖ ≤ qv v ^ (-(1 : ℤ)) ∧ ‖b‖ ≤ qv v ^ (-(1 : ℤ)) ∧ g = rankOneRootElement a x b h}
  xI := by
    rintro _ ⟨x, b, h, hx, hb, rfl⟩
    exact xB_mem_iwahori_of_weight_neg hw h (by simpa using hx) (by simpa using hb)
  dec j hj := by
    obtain ⟨t, ts, t1, R⟩ := exists_skew_conj_mem_iwahori β1 hβ hw hu u1 hj
    exact ⟨(rankOneRootElement a 0 t (hz ts))⁻¹, ⟨-0, star t, _, by simp [(residueCard_pos₃ v).le], by simpa using t1, xB_inv_eq_xB_neg_star a _⟩, by rwa [inv_inv]⟩
  ss := mem_unitaryIwahori_of_upper_entries_small hw (mat_reflection_mul_self hu) (norm_SM_apply_le_one hu) (by simp [Rb.RankOneSquareDiagonal, (residueCard_pos₃ v).le]) (by simp [Rb.RankOneSquareDiagonal, (residueCard_pos₃ v).le])
    (by simp [Rb.RankOneSquareDiagonal, (residueCard_pos₃ v).le])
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
theorem exists_rankOneData_unramified (hU : UV v) (a : SymplecticIndex₂ n) (m : ℤ) (u : Fv F v) (hu0 : u ≠ 0) (hn : ‖u‖ = qv v ^ (-m))
    (hc : m = 0 ∧ wtB n a = 1 ∨ m = 1 ∧ wtB n a = -n) : ∃ R : R1 (UnitaryIwahori n v), R.s = mA a u hu0 ∧
    R.X = {g | ∃ x b h, ‖x‖ ≤ qv v ^ (-m) ∧ ‖b‖ ≤ qv v ^ (-m) ∧ g = rankOneRootElement a x b h} := by
  obtain ⟨β, β1, hβ⟩ := hU.beta
  rcases hc with ⟨rfl, hw⟩ | ⟨rfl, hw⟩
  · have u1 : ‖u‖ = 1 := by simpa using hn
    exact ⟨R0U β1 hβ hw hu0 u1, rfl, rfl⟩
  · have u1 : ‖u‖ = (qv v)⁻¹ := by simpa using hn
    exact ⟨R2U β1 hβ hw hu0 u1, rfl, rfl⟩
end UnitaryBaseChange.IndexInvolution
end
end
section
open NumberField IsDedekindDomain Matrix Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryBaseChange.IndexInvolution
open UnitaryLift UnitaryLift.UnitaryCasselmanShalika₂ UnitaryLift.UnitaryCasselmanShalika₂.In SymplecticTransfer AdelicSymplecticBasics SymplecticTransfer.LB LocalHarmonicAnalysis.Jac WhittakerFunctionals SymplecticTransfer.G1 SymplecticTransfer.G2 SymplecticTransfer.G4 LocalHarmonicAnalysis.GelfandKazhdan
variable {n : ℕ} {F : Type} [Field F] [NumberField F] {v : Pl F} [StarRing (Fv F v)] [NormedStarGroup (Fv F v)]
  {a b : SymplecticIndex₂ n} {m : ℤ}
theorem datum_swap_of_unramified (un : UV v) (h : a ≠ a.swap) {u : Fv F v} (hu : u ≠ 0) (e : ‖u‖ = qv v ^ (-m))
    (c : m = 0 ∧ wtB n a = 1 ∨ m = 1 ∧ wtB n a = -n) : Dat a a.swap m h v := by
  obtain ⟨R, hs, hX⟩ := exists_rankOneData_unramified un a m u hu e c
  refine ⟨R, hs ▸ monomial_monomialElement a hu e, ?_, fun P hP p x hx => ?_⟩
  · rw [hs, monomialElement_inv]; exact monomial_monomialElement a _ (by rw [norm_star, e])
  · rw [hX] at hx
    obtain ⟨x, b, h', hx, hb, rfl⟩ := hx
    have s : P (l a.swap) = -P (l a) := hP (l a)
    rw [s] at p
    refine bdB hP h' hx hb ?_ ?_ <;> rcases c with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> omega
theorem rankOneData_of_unramified (un : UV v) (r : IsSimpleAffineRoot₂ a b m) (h : a ≠ b) : Dat a b m h v := by
  rcases r with ⟨rfl, r⟩ | ⟨rfl, rfl, r⟩ | ⟨rfl, rfl, r⟩
  · have f0 : (fun i : OddUnitaryIndex n => (0 : ℤ) * εG a b i) = fun _ => 0 := by funext; simp
    refine ⟨AdjacentPairRankOneDatum v r, ?_, ?_, fun P hP p x hx => ?_⟩
    · rw [f0]; exact mon_sA h (nsw r)
    · rw [f0]; show Mon (sA (hne r) (nsw r))⁻¹ _ _
      rw [sA_inv]; exact mon_sA h (nsw r)
    · obtain ⟨c, hc, rfl⟩ := hx
      exact bdA _ _ hP (by simp only [mul_zero, add_zero] at p; exact p.le) hc
  · exact datum_swap_of_unramified un h one_ne_zero (by simp) (.inl ⟨rfl, r⟩)
  · obtain ⟨p, hp, -⟩ := un.herm
    have p0 : p ≠ 0 := fun z => by
      rw [z, norm_zero] at hp; exact (inv_pos.2 (residueCard_pos₃ v)).ne hp
    exact datum_swap_of_unramified un h p0 (by simpa using hp) (.inr ⟨rfl, r⟩)
theorem iwahoriHecke_injective_of_monomial (un : UV v) {V : Type} [AddCommGroup V] [Module ℂ V] {π : Representation ℂ (OddUnitaryAtPlace n v) V}
    (hs : Smooth π) {g : OddUnitaryAtPlace n v} {σ d} (M : Mon g σ d) : ∀ y ∈ fx π (UnitaryIwahori n v), ej hs I_cpt (π g y) = 0 → y = 0 := by
  generalize hk : (∑ i, (Pg σ d i - pp i) ^ 2).toNat = k
  induction k using Nat.strong_induction_on generalizing g σ d with | _ k ih => ?_
  have sy : ∀ i, Pg σ d (sw i) - pp (sw i) = -(Pg σ d i - pp i) := fun i => by rw [M.sym, pp_sw]; ring
  by_cases Hh : ∃ a b m, IsSimpleAffineRoot₂ a b m ∧ Pg σ d (l a) - Pg σ d (l b) + (2 * n + 1) * m ≤ 0
  · obtain ⟨a, b, m, r, le⟩ := Hh
    generalize hδ : Pg σ d (l a) - Pg σ d (l b) + (2 * n + 1) * m = δ at le
    have := neg_le_position_and_le (σ (l a)); have := neg_le_position_and_le (σ (l b))
    have lt : δ < 0 := le.lt_of_ne fun z => by
      have e : pp (σ (l a)) - pp (σ (l b)) = (2 * n + 1) * (d (l a) - d (l b) + -m) := by
        simp only [Pg] at hδ; linarith
      have : d (l a) - d (l b) + -m = 0 := by
        by_contra y; rcases lt_or_gt_of_ne y with y | y <;> nlinarith
      have e2 : pp (σ (l a)) = pp (σ (l b)) := by rw [this] at e; omega
      exact r.ne (Sum.inl_injective (σ.injective (eq_iff_position_eq.2 e2)))
    obtain ⟨R, -, Mi, Bx⟩ := rankOneData_of_unramified un r r.ne
    have M' := Mi.mul M
    have e : ∀ i, Pg (σ * τG r.ne) (fun i => m * εG a b i + d (τG r.ne i)) i = Pg σ d i - δ * εG a b i := fun i => by
      have := P_τG r.ne M.sym i
      simp only [Pg, Equiv.Perm.mul_apply] at this hδ ⊢; rw [← hδ]; linear_combination this
    have pos : 0 < Pg (σ * τG r.ne) (fun i => m * εG a b i + d (τG r.ne i)) (l a) -
        Pg (σ * τG r.ne) (fun i => m * εG a b i + d (τG r.ne i)) (l b) + (2 * n + 1) * m := by
      rw [e, e, εG_a r.ne, εG_b r.ne]; linarith
    have K := SimpleAffineRootData.K r
    generalize hKK : wtB n a - wtB n b + (2 * n + 1) * m = K' at K
    intro y hy ev
    refine ih _ ?_ M' rfl y hy (R.inj hs I_cpt (ej_mem_fx _ _ _) ?_)
    · rw [← hk, Int.toNat_lt_toNat, ← sub_neg, ← Finset.sum_sub_distrib]
      · let f := fun i => (Pg σ d i - δ * εG a b i - pp i) ^ 2 - (Pg σ d i - pp i) ^ 2
        have s : ∀ i, f i + f (τG r.ne i) = 2 * δ * K' * εG a b i ^ 2 := fun i => by
          have := P_τG r.ne (P := fun i => Pg σ d i - pp i) sy i
          have q : Pg σ d (l a) - pp (l a) - (Pg σ d (l b) - pp (l b)) = δ - K' := by
            simp only [position_isotropic_eq_weight]; linarith
          simp only [q] at this
          simp only [f, εG_τ, show Pg σ d (τG r.ne i) = _ from eq_add_of_sub_eq this]; ring
        have dk : δ * K' < 0 := mul_neg_of_neg_of_pos lt K
        have t : ∑ i, (f i + f (τG r.ne i)) < 0 := by
          simp only [s]
          refine (Finset.sum_lt_sum (g := fun _ => 0)
            (fun i _ => by nlinarith [mul_nonneg (neg_pos.2 dk).le (sq_nonneg (εG a b i))])
            ⟨l a, Finset.mem_univ _, by rw [εG_a r.ne]; linarith⟩).trans_eq (by simp)
        rw [Finset.sum_add_distrib, Equiv.sum_comp (τG r.ne) f] at t
        simp only [e]; linarith
      · refine Finset.sum_pos' (fun i _ => sq_nonneg _) (by_contra fun z => ?_)
        push Not at z
        have z : ∀ i, Pg σ d i = pp i := fun i => by
          nlinarith [z i (Finset.mem_univ i), sq_nonneg (Pg σ d i - pp i)]
        rw [z, z, position_isotropic_eq_weight, position_isotropic_eq_weight] at hδ; linarith
    · have fix : ∀ x ∈ R.X, π x (π (R.s⁻¹ * g) y) = π (R.s⁻¹ * g) y := fun x hx => by
        rw [← pi_mul, show x * (R.s⁻¹ * g) = (R.s⁻¹ * g) * ((R.s⁻¹ * g)⁻¹ * x * (R.s⁻¹ * g)) by group, pi_mul,
          hy _ (M'.bd (Bx _ M'.sym pos x hx))]
      rw [R.step hs I_cpt _ fix, ← pi_mul, mul_inv_cancel_left]; exact ev
  · push Not at Hh
    have hb := base M.sym Hh
    have z : ∀ i, d i = 0 ∧ σ i = i := fun i => by
      have := neg_le_position_and_le i; have := neg_le_position_and_le (σ i)
      have e : pp (σ i) - (2 * n + 1) * d i = pp i := hb i
      have : d i = 0 := by by_contra y; rcases lt_or_gt_of_ne y with y | y <;> nlinarith
      exact ⟨this, eq_iff_position_eq.2 (by simpa [this] using e)⟩
    obtain rfl : σ = 1 := Equiv.ext fun i => (z i).2
    obtain rfl : d = fun _ => 0 := funext fun i => (z i).1
    intro y hy ev
    rwa [hy _ (show g ∈ UnitaryIwahori n v from M.bd0 (fun _ => rfl) pp), ej_eq_self_of_mem_fx _ _ hy] at ev
theorem iwahoriProjection_torus_injective (un : UV v) {V : Type} [AddCommGroup V] [Module ℂ V] (π : Representation ℂ (OddUnitaryAtPlace n v) V)
    (hs : Smooth π) (μ : Fin n → ℤ) : ∀ y ∈ fx π (UnitaryIwahori n v), ej hs I_cpt (π (tU μ) y) = 0 → y = 0 :=
  iwahoriHecke_injective_of_monomial un hs (Fr.mon_t μ)
def StInjU : Prop := ∀ (F : Type) [Field F] [NumberField F] (v : Pl F) [StarRing (Fv F v)]
  [NormedStarGroup (Fv F v)] (n : ℕ) (V : Type) [AddCommGroup V] [Module ℂ V] (π : Representation ℂ (OddUnitaryAtPlace n v) V)
  (hs : Smooth π), (∃ b : Fv F v, ‖b‖ ≤ 1 ∧ ‖star b - b‖ = 1) → ∀ (μ : Fin n → ℤ), ∀ y ∈ fx π (UnitaryIwahori n v),
    ej hs I_cpt (π (tU μ) y) = 0 → y = 0
theorem unitary_iwahoriHecke_injective : StInjU := fun F _ _ v _ _ n V _ _ π hs un μ => iwahoriProjection_torus_injective un π hs μ
end UnitaryBaseChange.IndexInvolution
end
end
