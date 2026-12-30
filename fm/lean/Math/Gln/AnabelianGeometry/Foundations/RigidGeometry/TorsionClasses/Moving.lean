import Mathlib
import Gln.AnabelianGeometry.Foundations.RigidGeometry.TorsionClasses.PowersAvoidFiniteSet
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf)

theorem discPointJoinedOffSet_of_modelConstants (hM1 : M1) (hM2 : M2) (hCn : ModelConstantsStatement) : DiscPointJoinedOffSet := by
  intro l _ Ω κ F _ _ _ _ b M k r D K _ τ C X T hT j z hz
  by_cases hzT : z ∉ T
  · refine ⟨z, hzT, hz, ?_⟩
    have : df (X.Q j z) (X.Q j z) = 0 := by unfold df; simp
    rw [this]; exact zero_mem _
  rw [not_not] at hzT
  have hl1 : (1 : ℝ) < l := by exact_mod_cast (Fact.out : l.Prime).one_lt
  have hΩ : IsAlgClosed Ω := b.ok.1.1
  have hc0Ω : CharZero Ω := b.j.charZero
  have hF : IsFunField Ω F := M.ff.1
  obtain ⟨-, hu, hdiv, -, -, hdeg1, -⟩ := PadicSections.V.CBaseT_base Ω F hF
  obtain ⟨Nβ, -, hNβ0, hβT⟩ := exists_prime_pow_not_mem_finite b T hT 0
  set β : Ω := (l : Ω) ^ Nβ with hβdef
  have hβ : ‖b.j β‖ < 1 := norm_embedding_prime_pow_lt_one b hNβ0
  have hzβ : X.Q j z ≠ X.Q j β := by
    intro h; have := (discPoint_injective hM2 X hz hβ h).2; rw [this] at hzT; exact hβT hzT
  obtain ⟨g, -, hsec⟩ := riemannRoch_exists_section_basePointFree hF
  set D0 : HDiv Ω F := Finsupp.single (X.Q j z) 1 + Finsupp.single (X.Q j β) (2 * g : ℤ) with hD0
  have hdeg : 2 * (g : ℤ) ≤ D0.deg := by
    rw [hD0, divisor_deg_add₄, divisor_deg_single₃, divisor_deg_single₃, hdeg1, hdeg1]; push_cast; linarith
  obtain ⟨φ, Eφ, hφ, hEφ, hEz⟩ := hsec D0 hdeg (X.Q j z)
  have hD0P : ∀ P, D0 P = (if X.Q j z = P then 1 else 0) + (if X.Q j β = P then (2 * g : ℤ) else 0) := by
    intro P; rw [hD0, Finsupp.add_apply, Finsupp.single_apply, Finsupp.single_apply]
  have hEφz : Eφ (X.Q j z) = -1 := by
    have h := hEz
    rw [Finsupp.add_apply, hD0P, if_pos rfl, if_neg hzβ.symm] at h
    linarith
  have hEφP : ∀ P, P ≠ X.Q j z → P ≠ X.Q j β → 0 ≤ Eφ P := by
    intro P h1 h2
    have h := hEφ P
    rw [Finsupp.coe_zero, Pi.zero_apply, Finsupp.add_apply, hD0P, if_neg (Ne.symm h1), if_neg (Ne.symm h2)] at h
    linarith
  have hd : ∀ i : Fin M.n, ∃ d : Ω, (M.V i).valuation (algebraMap Ω F d * φ) = 1 :=
    fun i => (hM1 l Ω κ F b M M.t (Or.inl rfl)).2.1 i φ hφ.1
  choose d hdv using hd
  have hd0 : ∀ i, d i ≠ 0 := by
    intro i h0; have h := hdv i; rw [h0, map_zero, zero_mul, map_zero] at h; exact zero_ne_one h
  have hNi : ∀ i, ∃ N : ℕ, ((l : ℝ)⁻¹) ^ N < ‖b.j (d i)‖ := fun i =>
    exists_pow_lt_of_lt_one (norm_pos_iff.2 ((_root_.map_ne_zero _).2 (hd0 i))) (inv_lt_one_of_one_lt₀ hl1)
  choose Ni hNi using hNi
  set N₀ := Finset.univ.sup Ni with hN₀
  have hsmall : ∀ N, N₀ ≤ N → ∀ i, (M.V i).valuation (algebraMap Ω F ((l : Ω) ^ N) * φ) < 1 := by
    intro N hN i
    have hle : Ni i ≤ N := (Finset.le_sup (Finset.mem_univ i)).trans hN
    have hdn : 0 < ‖b.j (d i)‖ := norm_pos_iff.2 ((_root_.map_ne_zero _).2 (hd0 i))
    have he : ‖b.j ((l : Ω) ^ N / d i)‖ < 1 := by
      rw [map_div₀, norm_div, norm_embedding_prime_pow, div_lt_one hdn]
      exact lt_of_le_of_lt (pow_le_pow_of_le_one (by positivity) (inv_le_one_of_one_le₀ hl1.le) hle) (hNi i)
    have e : algebraMap Ω F ((l : Ω) ^ N) * φ = algebraMap Ω F ((l : Ω) ^ N / d i) * (algebraMap Ω F (d i) * φ) := by
      rw [← mul_assoc, ← map_mul, div_mul_cancel₀ _ (hd0 i)]
    rw [e, map_mul, hdv i, mul_one]; exact gauss_valuation_algebraMap_lt_one M i he
  set T' : Set Ω := {t | t ∈ T ∧ ‖b.j t‖ < 1} with hT'def
  have hT' : T'.Finite := hT.subset fun t ht => ht.1
  set B' : Set (HPlace Ω F) := {P | ∃ j' t, t ∈ T' ∧ P = X.Q j' t} with hB'def
  have hB' : B'.Finite := by
    refine ((Set.finite_univ (α := Fin (r + 1))).prod hT').image (fun p => X.Q p.1 p.2) |>.subset ?_
    rintro P ⟨j', t, ht, rfl⟩
    exact ⟨(j', t), ⟨Set.mem_univ _, ht⟩, rfl⟩
  set bad : Set ℕ := ⋃ P ∈ B', {N | P.1.valuation (1 + algebraMap Ω F ((l : Ω) ^ N) * φ) < 1} with hbaddef
  have hbad : bad.Finite := hB'.biUnion fun P _ =>
    Set.Subsingleton.finite fun N hN N' hN' => prime_pow_injective_baseField b (eq_of_valuation_one_add_mul_lt_one P hN hN')
  obtain ⟨Bb, hBb⟩ := hbad.bddAbove
  set N := max N₀ (Bb + 1) with hNdef
  have hNbad : N ∉ bad := fun h => by
    have h1 := hBb h
    have h2 := le_max_right N₀ (Bb + 1)
    omega
  have hNs := hsmall N (le_max_left _ _)
  set c : Ω := (l : Ω) ^ N with hcdef
  have hc0 : c ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : l.Prime).ne_zero)
  set a : F := 1 + algebraMap Ω F c * φ with hadef
  obtain ⟨tz, htz⟩ := hu (X.Q j z)
  have htz0 := valuation_ne_zero_of_isUnif₄ htz
  have hvz : (X.Q j z).1.valuation a = (X.Q j z).1.valuation tz ^ (-1 : ℤ) := by
    have h1 : (X.Q j z).1.valuation (algebraMap Ω F c * φ) = (X.Q j z).1.valuation tz ^ (-1 : ℤ) := by
      rw [map_mul, valuation_constant_eq_one₅ _ hc0, one_mul, hφ.2 _ tz htz, hEφz]
    have h2 : (X.Q j z).1.valuation (1 : F) < (X.Q j z).1.valuation (algebraMap Ω F c * φ) := by
      rw [map_one, h1, zpow_neg_one]
      exact (one_lt_inv₀ (zero_lt_iff.2 htz0)).2 htz.1
    rw [hadef, Valuation.map_add_eq_of_lt_right _ h2, h1]
  have ha0 : a ≠ 0 := by
    intro h0; rw [h0, map_zero] at hvz; exact (zpow_ne_zero _ htz0) hvz.symm
  obtain ⟨Ea, hEa⟩ := hdiv a ha0
  have hEaz : Ea (X.Q j z) = -1 := divisor_eq_of_valuation_eq_zpow htz hEa (-1) hvz
  have hred : ∀ i, M.red i (algebraMap Ω F 1 * a) = 1 := fun i => by
    rw [map_one, one_mul]; exact reduction_one_add_eq_one M i (hNs i)
  have hcn : ∀ w : M.SpecialFibrePlace, (Ea.sum fun Q m => if M.PlaceReducesTo₂ Q w then m else 0) = 0 := by
    intro w
    rw [hCn l Ω κ F b M a Ea (fun _ => 1) (fun _ => 0) w ⟨ha0, hEa⟩ (fun i => by
      rw [hred i]; exact ⟨one_ne_zero, fun V t _ => by simp⟩)]
    simp
  have hEanon : ∀ P, P ≠ X.Q j z → P ≠ X.Q j β → 0 ≤ Ea P := by
    intro P h1 h2
    obtain ⟨t, ht⟩ := hu P
    have hφP : φ ∈ P.1 := mem_place_of_divisor_nonneg ht hφ.2 (hEφP P h1 h2)
    exact divisor_nonneg_of_mem_place ht hEa (add_mem (one_mem _) (mul_mem (P.2.1 c) hφP))
  have hsupp : ∀ P, Ea P ≠ 0 → ∃ j' x, ‖b.j x‖ < 1 ∧ P = X.Q j' x := by
    intro P hP
    obtain ⟨w, hw⟩ := (hM2 l Ω κ F b M).2.1 P
    by_cases hwd : ∃ j', w = X.w j'
    · obtain ⟨j', rfl⟩ := hwd
      obtain ⟨x, hx, hPx⟩ := exists_discPoint_of_lies_over X j' P hw
      exact ⟨j', x, hx, hPx⟩
    · exfalso
      have hwd' : ∀ j', w ≠ X.w j' := fun j' h => hwd ⟨j', h⟩
      have hnn : ∀ Q ∈ Ea.support, 0 ≤ (if M.PlaceReducesTo₂ Q w then Ea Q else 0) := by
        intro Q _
        split_ifs with hQ
        · refine hEanon Q ?_ ?_
          · rintro rfl; exact hwd' j (eq_of_discPoint_lies_over hM2 X j hz w hQ)
          · rintro rfl; exact hwd' j (eq_of_discPoint_lies_over hM2 X j hβ w hQ)
        · exact le_rfl
      have hsum := hcn w
      unfold Finsupp.sum at hsum
      have h := (Finset.sum_eq_zero_iff_of_nonneg hnn).1 hsum P (Finsupp.mem_support_iff.2 hP)
      rw [if_pos hw] at h
      exact hP h
  have hTz : ∀ j' x, x ∈ T → ‖b.j x‖ < 1 → X.Q j' x ≠ X.Q j z → Ea (X.Q j' x) = 0 := by
    intro j' x hxT hx hne
    have hneβ : X.Q j' x ≠ X.Q j β := by
      intro h; have := (discPoint_injective hM2 X hx hβ h).2; rw [this] at hxT; exact hβT hxT
    obtain ⟨t, ht⟩ := hu (X.Q j' x)
    have hφP : φ ∈ (X.Q j' x).1 := mem_place_of_divisor_nonneg ht hφ.2 (hEφP _ hne hneβ)
    have ham : a ∈ (X.Q j' x).1 := add_mem (one_mem _) (mul_mem ((X.Q j' x).2.1 c) hφP)
    have hnot : ¬ (X.Q j' x).1.valuation a < 1 := fun hlt =>
      hNbad (Set.mem_biUnion (show X.Q j' x ∈ B' from ⟨j', x, ⟨hxT, hx⟩, rfl⟩) hlt)
    have hv1 : (X.Q j' x).1.valuation a = 1 :=
      le_antisymm (((X.Q j' x).1.valuation_le_one_iff _).2 ham) (not_lt.1 hnot)
    exact divisor_eq_of_valuation_eq_zpow ht hEa 0 (by rw [hv1, zpow_zero])
  have hprin : (QuotientAddGroup.mk Ea : Pic Ω F) = 0 := (QuotientAddGroup.eq_zero_iff _).2 ⟨a, ha0, hEa⟩
  have hsel : ∀ P, ∃ q : Fin (r + 1) × Ω, Ea P ≠ 0 → ‖b.j q.2‖ < 1 ∧ P = X.Q q.1 q.2 := by
    intro P
    by_cases hP : Ea P ≠ 0
    · obtain ⟨j', x, hx, h⟩ := hsupp P hP
      exact ⟨(j', x), fun _ => ⟨hx, h⟩⟩
    · exact ⟨(j, 0), fun h => absurd h hP⟩
  choose q hq using hsel
  have hovq : ∀ P, Ea P ≠ 0 → M.PlaceReducesTo₂ P (X.w (q P).1) := by
    intro P hP
    obtain ⟨hqx, hqe⟩ := hq P hP
    have h := (discPoint_lies_over_and_value X (q P).1 hqx).1
    rwa [← hqe] at h
  have hovj : ∀ P, Ea P ≠ 0 → ∀ j', M.PlaceReducesTo₂ P (X.w j') → j' = (q P).1 := by
    intro P hP j' hOv
    obtain ⟨hqx, hqe⟩ := hq P hP
    rw [hqe] at hOv
    exact X.pl.2.2.1 (eq_of_discPoint_lies_over hM2 X _ hqx _ hOv)
  have hmkE : (QuotientAddGroup.mk Ea : Pic Ω F) =
      ∑ P ∈ Ea.support, Ea P • (QuotientAddGroup.mk (Finsupp.single P 1) : Pic Ω F) := by
    have e : (QuotientAddGroup.mk Ea : Pic Ω F) = QuotientAddGroup.mk' (Prin Ω F) Ea := rfl
    rw [e]
    conv_lhs => rw [← Finsupp.sum_single Ea]
    rw [map_finsuppSum]
    unfold Finsupp.sum
    refine Finset.sum_congr rfl fun P _ => ?_
    show QuotientAddGroup.mk' (Prin Ω F) (Finsupp.single P (Ea P)) = _
    rw [← Finsupp.smul_single_one P (Ea P), map_zsmul]
    rfl
  have hsplit1 : ∀ P, (QuotientAddGroup.mk (Finsupp.single P 1) : Pic Ω F) =
      df P (X.Q (q P).1 β) + QuotientAddGroup.mk (Finsupp.single (X.Q (q P).1 β) 1) := by
    intro P
    unfold df
    rw [← QuotientAddGroup.mk_add]
    congr 1
    abel
  have hsum2 : ∑ P ∈ Ea.support, Ea P • (QuotientAddGroup.mk (Finsupp.single (X.Q (q P).1 β) 1) : Pic Ω F) = 0 := by
    have exists_place_above₆ : ∀ P ∈ Ea.support, Ea P • (QuotientAddGroup.mk (Finsupp.single (X.Q (q P).1 β) 1) : Pic Ω F) =
        ∑ j' : Fin (r + 1), (if M.PlaceReducesTo₂ P (X.w j') then Ea P else 0) •
          (QuotientAddGroup.mk (Finsupp.single (X.Q j' β) 1) : Pic Ω F) := by
      intro P hP
      have hP0 : Ea P ≠ 0 := Finsupp.mem_support_iff.1 hP
      rw [Finset.sum_eq_single (q P).1]
      · rw [if_pos (hovq P hP0)]
      · intro j' _ hj'
        rw [if_neg (fun hOv => hj' (hovj P hP0 j' hOv)), zero_smul]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [Finset.sum_congr rfl exists_place_above₆, Finset.sum_comm]
    refine Finset.sum_eq_zero fun j' _ => ?_
    rw [← Finset.sum_smul]
    have h := hcn (X.w j')
    unfold Finsupp.sum at h
    rw [h, zero_smul]
  have h0 : ∑ P ∈ Ea.support, Ea P • df P (X.Q (q P).1 β) = 0 := by
    have h := hmkE
    rw [hprin, Finset.sum_congr rfl (fun P _ => by rw [hsplit1 P, smul_add]), Finset.sum_add_distrib, hsum2,
      add_zero] at h
    exact h.symm
  have hzs : X.Q j z ∈ Ea.support := Finsupp.mem_support_iff.2 (by rw [hEaz]; norm_num)
  have hqz : (q (X.Q j z)).1 = j := by
    obtain ⟨hqx, hqe⟩ := hq (X.Q j z) (Finsupp.mem_support_iff.1 hzs)
    exact ((discPoint_injective hM2 X hz hqx hqe).1).symm
  rw [← Finset.add_sum_erase _ _ hzs, hEaz, hqz, neg_one_zsmul, neg_add_eq_zero] at h0
  refine ⟨β, hβT, hβ, ?_⟩
  rw [h0]
  refine AddSubgroup.sum_mem _ fun P hP => AddSubgroup.zsmul_mem _ ?_ _
  have hPne : P ≠ X.Q j z := Finset.ne_of_mem_erase hP
  have hP0 : Ea P ≠ 0 := Finsupp.mem_support_iff.1 (Finset.mem_of_mem_erase hP)
  obtain ⟨hqx, hqe⟩ := hq P hP0
  have hxT : (q P).2 ∉ T := by
    intro hxT
    have hne' : X.Q (q P).1 (q P).2 ≠ X.Q j z := by rw [← hqe]; exact hPne
    have h := hTz _ _ hxT hqx hne'
    rw [← hqe] at h
    exact hP0 h
  exact AddSubgroup.subset_closure ⟨(q P).1, (q P).2, hxT, β, hβT, hqx, hβ, by rw [← hqe]⟩

end PadicSections.G.LocalCurveModels
