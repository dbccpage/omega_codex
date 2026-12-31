import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.UnitaryGroups.IntegralForms
import Gln.Functoriality.SmallRank.Assembly.TensorProduct.CoreHypotheses
import Gln.Functoriality.SmallRank.TraceFormula.OrbitalIntegrals.TransferInvariance
set_option autoImplicit false
set_option linter.unusedVariables false
open scoped Matrix Classical
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicComparison (Rp GLv)
open UnitaryTraceFormula (PrincipalCongruenceSubgroup₆ Kw)
noncomputable section
namespace ArtinGaloisProofs.UnitaryCountDimensionReduction

section grp
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

theorem fin_cosets {K H : Subgroup G} (hK : IsCompact (K : Set G)) (hH : IsOpen (H : Set G)) :
    ∃ Q : Finset G, (∀ q ∈ Q, q ∈ K) ∧ ∀ x ∈ K, ∃ q ∈ Q, q⁻¹ * x ∈ H := by
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover (fun x : K => {y : G | (x : G)⁻¹ * y ∈ H})
    (fun x => hH.preimage (continuous_const.mul continuous_id))
    (fun y hy => Set.mem_iUnion.2 ⟨⟨y, hy⟩, by simp [H.one_mem]⟩)
  refine ⟨Finset.image (fun x : K => (x : G)) t, fun q hq => ?_, fun x hx => ?_⟩
  · obtain ⟨y, -, rfl⟩ := Finset.mem_image.1 hq; exact y.prop
  · obtain ⟨i, hi, hx'⟩ := Set.mem_iUnion₂.1 (ht hx)
    exact ⟨i, Finset.mem_image_of_mem (fun x : K => (x : G)) hi, hx'⟩

theorem relIndex_ne_zero_of_open {K H : Subgroup G} (hK : IsCompact (K : Set G)) (hH : IsOpen (H : Set G)) :
    H.relIndex K ≠ 0 := by
  obtain ⟨Q, hQK, hQ⟩ := fin_cosets hK hH
  rw [Subgroup.relIndex]
  haveI : Finite (K ⧸ H.subgroupOf K) := by
    refine Finite.of_surjective (fun q : {q // q ∈ Q} => (QuotientGroup.mk ⟨q.1, hQK q.1 q.2⟩ : K ⧸ H.subgroupOf K)) ?_
    intro y
    induction y using QuotientGroup.induction_on with
    | H x =>
      obtain ⟨q, hq, hx⟩ := hQ x x.2
      exact ⟨⟨q, hq⟩, QuotientGroup.eq.2 (by simpa [Subgroup.mem_subgroupOf] using hx)⟩
  exact Subgroup.index_ne_zero_of_finite

theorem reps_ex {K : Subgroup G} (hK : IsCompact (K : Set G)) (hO : IsOpen (K : Set G)) (g : G) :
    ∃ J : Finset G, DefiniteUnitaryGroup.IsReps K g J := by
  let L : Subgroup G := K ⊓ K.map (MulAut.conj g).toMonoidHom
  have hL : IsOpen (L : Set G) := by
    have : (K.map (MulAut.conj g).toMonoidHom : Set G) = (fun y => g⁻¹ * y * g) ⁻¹' (K : Set G) := by
      ext y; constructor
      · rintro ⟨k, hk, rfl⟩; simpa [MulAut.conj_apply, mul_assoc] using hk
      · intro hy; exact ⟨g⁻¹ * y * g, hy, by simp [MulAut.conj_apply, mul_assoc]⟩
    have h2 : IsOpen ((K.map (MulAut.conj g).toMonoidHom : Subgroup G) : Set G) := by
      rw [this]; exact hO.preimage ((continuous_const.mul continuous_id).mul continuous_const)
    exact hO.inter h2
  obtain ⟨Q, hQK, hQ⟩ := fin_cosets hK hL
  let Cs : Finset (G ⧸ K) := Q.image fun q => (QuotientGroup.mk (q * g) : G ⧸ K)
  refine ⟨Cs.image fun c => c.out, ⟨fun j hj => ?_, fun u hu v hv => ?_⟩⟩
  · obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 hj
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hc
    have e : (q * g)⁻¹ * (QuotientGroup.mk (q * g) : G ⧸ K).out ∈ K :=
      QuotientGroup.eq.1 (QuotientGroup.out_eq' _).symm
    exact ⟨q, hQK q hq, (q * g)⁻¹ * (QuotientGroup.mk (q * g) : G ⧸ K).out, e, by group⟩
  · obtain ⟨q, hq, hqu⟩ := hQ u hu
    obtain ⟨hqK, k, hk, hk'⟩ := hqu
    have hx : (q * g)⁻¹ * (u * g * v) ∈ K := by
      have : (q * g)⁻¹ * (u * g * v) = k * v := by
        have hk'' : g * k * g⁻¹ = q⁻¹ * u := by simpa [MulAut.conj_apply] using hk'
        calc (q * g)⁻¹ * (u * g * v) = g⁻¹ * (q⁻¹ * u) * g * v := by group
          _ = g⁻¹ * (g * k * g⁻¹) * g * v := by rw [hk'']
          _ = k * v := by group
      rw [this]; exact K.mul_mem hk hv
    have hc : (QuotientGroup.mk (q * g) : G ⧸ K) ∈ Cs := Finset.mem_image_of_mem _ hq
    refine ⟨(QuotientGroup.mk (q * g) : G ⧸ K).out, ⟨Finset.mem_image_of_mem _ hc, ?_⟩, ?_⟩
    · have e : (QuotientGroup.mk (QuotientGroup.mk (q * g) : G ⧸ K).out : G ⧸ K) = QuotientGroup.mk (u * g * v) := by
        rw [QuotientGroup.out_eq']; exact QuotientGroup.eq.2 hx
      exact QuotientGroup.eq.1 e
    · rintro j ⟨hj, hjx⟩
      obtain ⟨c, -, rfl⟩ := Finset.mem_image.1 hj
      have e1 : (QuotientGroup.mk c.out : G ⧸ K) = QuotientGroup.mk (u * g * v) := QuotientGroup.eq.2 hjx
      have e2 : (QuotientGroup.mk (u * g * v) : G ⧸ K) = QuotientGroup.mk (q * g) := (QuotientGroup.eq.2 hx).symm
      rw [QuotientGroup.out_eq'] at e1
      rw [e1, e2]
end grp

section km
variable {E : Type} [Field E] [NumberField E] (w : Pl E) (N : ℕ)

theorem mem_congruenceSubgroup_iff₆ (m : ℕ) (g : GLv (Fin N) w) :
    g ∈ PrincipalCongruenceSubgroup₆ w N m ↔ g ∈ Kw w N ∧ ∀ i j, ‖(g.val - 1) i j‖ ≤ (SymplecticTransfer.qv w)⁻¹ ^ m :=
  ((UnitaryTraceFormula.os0 E w N).2.2.2.2.2.1 m).2.2.1 g
theorem isOpen_integralSubgroup : IsOpen (Kw w N : Set (GLv (Fin N) w)) := (UnitaryTraceFormula.os0 E w N).2.1
theorem isCompact_integralSubgroup : IsCompact (Kw w N : Set (GLv (Fin N) w)) := (UnitaryTraceFormula.os0 E w N).2.2.1
theorem isOpen_congruenceSubgroup₇ (m : ℕ) : IsOpen (PrincipalCongruenceSubgroup₆ w N m : Set (GLv (Fin N) w)) := ((UnitaryTraceFormula.os0 E w N).2.2.2.2.2.1 m).1
theorem conj_mem_congruenceSubgroup₂ (m : ℕ) : ∀ k ∈ Kw w N, ∀ g ∈ PrincipalCongruenceSubgroup₆ w N m, k * g * k⁻¹ ∈ PrincipalCongruenceSubgroup₆ w N m :=
  ((UnitaryTraceFormula.os0 E w N).2.2.2.2.2.1 m).2.2.2
theorem congruenceSubgroup_antitone₅ : Antitone (PrincipalCongruenceSubgroup₆ w N) :=
  antitone_nat_of_succ_le fun m => ((UnitaryTraceFormula.os0 E w N).2.2.2.2.2.1 m).2.1
theorem Km_le_Kw (m : ℕ) : PrincipalCongruenceSubgroup₆ w N m ≤ Kw w N := fun g hg => ((mem_congruenceSubgroup_iff₆ w N m g).1 hg).1
theorem isCompact_congruenceSubgroup (m : ℕ) : IsCompact (PrincipalCongruenceSubgroup₆ w N m : Set (GLv (Fin N) w)) :=
  (isCompact_integralSubgroup w N).of_isClosed_subset (Subgroup.isClosed_of_isOpen _ (isOpen_congruenceSubgroup₇ w N m)) (Km_le_Kw w N m)

def Bd (r : ℝ) (M : Matrix (Fin N) (Fin N) (Fv E w)) : Prop := ∀ a b, ‖M a b‖ ≤ r

variable {w N}
theorem bd_mul {r s : ℝ} {X Y : Matrix (Fin N) (Fin N) (Fv E w)} (hr : 0 ≤ r) (hs : 0 ≤ s) (hX : Bd w N r X)
    (hY : Bd w N s Y) : Bd w N (r * s) (X * Y) := fun a b => by
  rw [Matrix.mul_apply]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (mul_nonneg hr hs) fun c _ => ?_
  rw [norm_mul]; exact mul_le_mul (hX a c) (hY c b) (norm_nonneg _) hr

theorem bd_pow {r : ℝ} {X : Matrix (Fin N) (Fin N) (Fv E w)} (hr : 0 ≤ r) (hX : Bd w N r X) (k : ℕ) (hk : 1 ≤ k) :
    Bd w N (r ^ k) (X ^ k) := by
  induction k with
  | zero => omega
  | succ n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simpa using hX
    · rw [pow_succ, pow_succ]; exact bd_mul (pow_nonneg hr _) hr (ih hn) hX

theorem bd_mono {r s : ℝ} {X : Matrix (Fin N) (Fin N) (Fv E w)} (h : r ≤ s) (hX : Bd w N r X) : Bd w N s X :=
  fun a b => (hX a b).trans h

theorem norm_nat_le (n : ℕ) : ‖(n : Fv E w)‖ ≤ 1 := by
  have := SymplecticTransfer.norm_toCompletion_integer_le_one (v := w) (n : RingOfIntegers E)
  simpa using this

theorem norm_p_le {p : ℕ} (hp : (p : RingOfIntegers E) ∈ w.asIdeal) : ‖(p : Fv E w)‖ ≤ (SymplecticTransfer.qv w)⁻¹ := by
  rw [← SymplecticTransfer.norm_lt_one_iff]
  simpa using (SymplecticTransfer.norm_toCompletion_lt_one_iff₂ (v := w) (p : RingOfIntegers E)).2 hp

theorem pow_prime_mem_congruenceSubgroup_succ {p : ℕ} [hpp : Fact p.Prime] (hp : (p : RingOfIntegers E) ∈ w.asIdeal) {j : ℕ} (hj : 1 ≤ j)
    {g : GLv (Fin N) w} (hg : g ∈ PrincipalCongruenceSubgroup₆ w N j) : g ^ p ∈ PrincipalCongruenceSubgroup₆ w N (j + 1) := by
  obtain ⟨hgK, hgb⟩ := (mem_congruenceSubgroup_iff₆ w N j g).1 hg
  refine (mem_congruenceSubgroup_iff₆ w N (j + 1) _).2 ⟨(Kw w N).pow_mem hgK p, ?_⟩
  set q := (SymplecticTransfer.qv w)⁻¹ with hq
  have q0 : 0 ≤ q := inv_nonneg.2 (SymplecticTransfer.residueCard_pos₃ w).le
  have q1 : q ≤ 1 := inv_le_one_of_one_le₀ (SymplecticTransfer.one_lt_residueCard₇ w).le
  set r := q ^ j
  have r0 : 0 ≤ r := pow_nonneg q0 _
  have r1 : r ≤ q := by simpa using pow_le_pow_of_le_one q0 q1 hj
  have rr1 : r ≤ 1 := r1.trans q1
  set X := g.val - 1
  have hX : Bd w N r X := hgb
  have e : (g ^ p).val - 1 = ∑ k ∈ Finset.Ico 1 (p + 1), (p.choose k : Fv E w) • X ^ k := by
    have h1 : g.val = X + 1 := by simp [X]
    rw [Units.val_pow_eq_pow_val, h1, (Commute.one_right X).add_pow, Finset.sum_range_eq_add_Ico _ (Nat.succ_pos p)]
    simp only [pow_zero, one_pow, mul_one, Nat.choose_zero_right, Nat.cast_one, add_sub_cancel_left]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← nsmul_eq_mul', Nat.cast_smul_eq_nsmul]
  intro a b
  rw [e, Matrix.sum_apply, pow_succ]
  have pos : 0 ≤ r * q := mul_nonneg r0 q0
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg pos fun k hk => ?_
  obtain ⟨hk1, hk2⟩ := Finset.mem_Ico.1 hk
  rw [Matrix.smul_apply, smul_eq_mul, norm_mul]
  rcases Nat.lt_or_ge k p with hkp | hkp
  · have hc : ‖(p.choose k : Fv E w)‖ ≤ q := by
      obtain ⟨t, ht⟩ := hpp.out.dvd_choose_self (by omega) hkp
      rw [ht, Nat.cast_mul, norm_mul]
      calc ‖(p : Fv E w)‖ * ‖(t : Fv E w)‖ ≤ q * 1 := mul_le_mul (norm_p_le hp) (norm_nat_le t) (norm_nonneg _) q0
        _ = q := mul_one q
    have hx : ‖(X ^ k) a b‖ ≤ r := (bd_pow r0 hX k hk1 a b).trans (pow_le_of_le_one r0 rr1 (by omega))
    calc ‖(p.choose k : Fv E w)‖ * ‖(X ^ k) a b‖ ≤ q * r := mul_le_mul hc hx (norm_nonneg _) q0
      _ = r * q := mul_comm _ _
  · have hkp' : k = p := by omega
    subst hkp'
    have hx : ‖(X ^ k) a b‖ ≤ r * r := by
      have := bd_pow r0 hX k hk1 a b
      have h2 : r ^ k ≤ r ^ 2 := pow_le_pow_of_le_one r0 rr1 hpp.out.two_le
      nlinarith [sq r]
    calc ‖(k.choose k : Fv E w)‖ * ‖(X ^ k) a b‖ ≤ 1 * (r * r) :=
          mul_le_mul (norm_nat_le _) hx (norm_nonneg _) zero_le_one
      _ ≤ r * q := by rw [one_mul]; exact mul_le_mul_of_nonneg_left r1 r0

theorem pow_prime_pow_mem_congruenceSubgroup₂ {p : ℕ} [Fact p.Prime] (hp : (p : RingOfIntegers E) ∈ w.asIdeal) {g : GLv (Fin N) w}
    (hg : g ∈ PrincipalCongruenceSubgroup₆ w N 1) (m : ℕ) : g ^ (p ^ m) ∈ PrincipalCongruenceSubgroup₆ w N (m + 1) := by
  induction m with
  | zero => simpa using hg
  | succ m ih => rw [pow_succ, pow_mul]; exact pow_prime_mem_congruenceSubgroup_succ hp (by omega) ih

theorem congruenceSubgroup_relIndex_eq_prime_pow₂ {p : ℕ} [Fact p.Prime] (hp : (p : RingOfIntegers E) ∈ w.asIdeal) (m' : ℕ) (h : 1 ≤ m') :
    ∃ a, (PrincipalCongruenceSubgroup₆ w N m').relIndex (PrincipalCongruenceSubgroup₆ w N 1) = p ^ a := by
  set H := (PrincipalCongruenceSubgroup₆ w N m').subgroupOf (PrincipalCongruenceSubgroup₆ w N 1)
  haveI : H.Normal := ⟨fun n hn g => by
    rw [Subgroup.mem_subgroupOf] at hn ⊢
    simpa using conj_mem_congruenceSubgroup₂ w N m' g (Km_le_Kw w N 1 g.2) n hn⟩
  have hne : H.index ≠ 0 := relIndex_ne_zero_of_open (isCompact_congruenceSubgroup w N 1) (isOpen_congruenceSubgroup₇ w N m')
  haveI : H.FiniteIndex := ⟨hne⟩
  haveI : Finite (PrincipalCongruenceSubgroup₆ w N 1 ⧸ H) := Subgroup.finite_quotient_of_finiteIndex
  have hP : IsPGroup p (PrincipalCongruenceSubgroup₆ w N 1 ⧸ H) := by
    intro q
    induction q using QuotientGroup.induction_on with
    | H g =>
      refine ⟨m' - 1, ?_⟩
      rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff, Subgroup.mem_subgroupOf]
      have := pow_prime_pow_mem_congruenceSubgroup₂ hp g.2 (m' - 1)
      rw [Nat.sub_add_cancel h] at this
      simpa using this
  obtain ⟨n, hn⟩ := (IsPGroup.iff_card).1 hP
  exact ⟨n, hn⟩
end km

end ArtinGaloisProofs.UnitaryCountDimensionReduction
