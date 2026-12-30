import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.VertexKernelTriviality.FixedLifts.TrivialOperators
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.VertexKernelTriviality.CommonVertexKernel.VertexGroupsCommutativeQuotient
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.VertexKernelTriviality.LevelLemmas

namespace AbsoluteGrothendieck.LeglessGraphSystems.LeglessChains
open AbsoluteGrothendieck.VertexKernelTriviality AbsoluteGrothendieck.ProcyclicUniformWeights
open AbsoluteGrothendieck.ClosedSurfaceTowers (nil)
noncomputable section
variable (p : ℕ) [Fact p.Prime]

omit [Fact p.Prime] in
theorem ch0_prime {F : Type} [Group F] (N : Subgroup F) (s : F) (hs : s ∉ N) : ∀ m : ℕ, 0 < m → s ^ m ∈ N →
    ∃ l : ℕ, l.Prime ∧ l ∣ m ∧ ∃ j : ℕ, s ^ j ∉ N ∧ (s ^ j) ^ l ∈ N := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro hm h
    have h1 : m ≠ 1 := fun h1 => hs (by simpa [h1] using h)
    obtain ⟨l, hl, m', rfl⟩ := Nat.exists_prime_and_dvd h1
    by_cases h2 : s ^ m' ∈ N
    · have hm' : 0 < m' := Nat.pos_of_mul_pos_left hm
      obtain ⟨l', a, b, c⟩ := ih m' (by nlinarith [hl.two_le]) hm' h2
      exact ⟨l', a, Dvd.dvd.mul_left b l, c⟩
    · exact ⟨l, hl, Dvd.intro _ rfl, m', h2, by rw [← pow_mul, mul_comm]; exact h⟩

theorem ch0_val {X : ℕ} (h : X ≠ 0) : ¬ p ^ (X + 1) ∣ X := fun hd =>
  absurd (Nat.le_of_dvd (Nat.pos_of_ne_zero h) hd) (not_le.2 (lt_trans (Nat.lt_succ_self X)
    (Nat.lt_pow_self (Fact.out : p.Prime).one_lt)))

theorem ch0_fs (hU : LeglessGraphSystems.InvariantOpenTripleExists p) (hC : LeglessGraphSystems.Chr_Cut) (h2 : LeglessGraphSystems.VertexKernelSecondStep p) (h3 : LeglessGraphSystems.VertexKernelThirdStep p)
    (h4 : VertexKernelFourthProperty p) : GraphSystemTheoremWithoutLegs p := by
  classical
  intro F _ _ _ _ _ _ g α β S ac σ hg hP hS hE N0 v
  obtain ⟨c1, c2, c3, -⟩ := (hS.1 N0).2.2.2.2.2.1 v
  refine le_antisymm (fun s0 hs0 => ?_) c1
  by_contra hs0N
  have hpos : 0 < (N0 : Subgroup F).relIndex ((S.X N0).K v) := Nat.pos_of_ne_zero fun h0 => by
    rw [h0, Nat.coprime_zero_right] at c3
    exact (Fact.out : p.Prime).one_lt.ne' c3
  obtain ⟨l, hl, hlm, j, hsN, hsl⟩ := ch0_prime _ s0 hs0N _ hpos (pow_relIndex_mem_of_le_normaliser (fun s hs => (c2 hs).1) hs0)
  have hs : s0 ^ j ∈ (S.X N0).K v := Subgroup.pow_mem _ hs0 j
  generalize s0 ^ j = s at hs hsN hsl
  have : Fact l.Prime := ⟨hl⟩
  have hlp : l ≠ p := fun h => by
    subst h
    exact hl.one_lt.ne' (Nat.Coprime.eq_one_of_dvd c3 hlm)
  obtain ⟨T, t1, t2⟩ := hE.edge N0
  have hsm : IsTopologicallyUnipotentAut p (ac.κ σ) := ⟨hE.ok.cont σ, fun N => by
    obtain ⟨j, hj⟩ := hE.small N
    exact ⟨j, fun f => by simpa only [map_pow] using hj.2.2.2 f (Subgroup.mem_top f)⟩⟩
  obtain ⟨j0, N, hN⟩ := hU F g α β (ac.κ σ) N0 T hg hP hsm t1 fun U u1 u2 => (t2 U u1 u2).2.2
  have hl1 : l - 1 ≠ 0 := by have := hl.two_le; omega
  have hX : (l - 1) * ((N : Subgroup F).index * (2 * g - 2)) ≠ 0 :=
    mul_ne_zero hl1 (mul_ne_zero (CommonVertexKernel.openSubgroup_finiteIndex N).index_ne_zero (by omega))
  obtain ⟨A, hs0, hb, a7⟩ := hN ((l - 1) * ((N : Subgroup F).index * (2 * g - 2)) + (l - 1))
  rw [← map_pow] at hs0 hb
  have a1 := hs0.nB
  have a2 := hs0.aB
  have a3 := hs0.aN
  have a4 := hs0.pp
  have a5 := hs0.ab
  have a6 : Out N0 N A T := fun t ht m hm => by
    obtain ⟨i, i1, i2, -⟩ := hb t ht m hm
    exact ⟨i, i1, fun h => i2 (A.toSubgroup.pow_mem h _)⟩
  have hAN : Nle A N := normalIn_of_le_of_le a2 a3 a1.1
  have hp : HasPrimePowerIndex p A N := (Pp_iff_forall_pow_mem hAN.2).2 fun t ht => (Pp_iff_forall_pow_mem a2.2).1 a4 t (a1.1 ht)
  have hfx : ∀ N1 : OpenSubgroup F, Out N0 N N1 T → DartsAndLegsFixed S (nil F) N A N1 := by
    intro N1 ho
    refine ⟨fun a => ?_, fun c => c.elim0⟩
    obtain ⟨t, ht, m, hm, h⟩ := (t2 A a2 a4).1 a
    obtain ⟨i, i1, i2⟩ := ho t ht m hm
    exact ⟨_, i1, i2, dart_fixed_pow _ (a2.2 (N0.toSubgroup.mul_mem (N0.toSubgroup.mul_mem hm (t1 t ht).1)
      (N0.toSubgroup.inv_mem hm))) h i⟩
  have hsm2 : ac.Small p (σ ^ p ^ j0) := fun U => by
    obtain ⟨j, hj⟩ := hE.small U
    refine ⟨j, ?_⟩
    rw [← pow_mul, mul_comm, pow_mul]
    exact FixedLifts.trivialOperator_pow hE.ok hj _
  have htriv := h3 l F g S N A hlp hS hAN hp (hfx A a6) (h2 l F g α β S N A hlp hg hP hS hE.dart hAN hp a5
    fun y hy hyA => by
      obtain ⟨N1, b1, b2, b3, b4, b5⟩ := a7 y hy hyA
      exact ⟨N1, b1, b2, b3, b4, hfx N1 b5⟩)
    (h4 l F g α β S ac (σ ^ p ^ j0) N0 N A T _ _ hlp hg hP hS hE.ok hsm2 (hE.dart A) hE.cy hE.ret hE.primeOrderCount₂ hs0
      (fun t ht => (t1 t ht).1) (t2 A a2 a4).1 (t2 A a2 a4).2.1 hb (ch0_val p hl1) (ch0_val p hX))
  obtain ⟨a, ha⟩ := a4
  have hsn : s ∈ SubgroupNormaliser (N0 : Subgroup F) := (c2 hs).1
  obtain ⟨M, hM, hMs⟩ := hC l F g α β N0 N A s (l * p ^ a) hg hP a1.1 hAN hsn hsN hsl
    (Nat.mul_pos hl.pos (pow_pos (Fact.out : p.Prime).pos a))
  have hfi : (M : Subgroup F).FiniteIndex := by
    have : Finite (F ⧸ (M : Subgroup F)) := Subgroup.quotient_finite_of_isOpen _ M.isOpen
    exact Subgroup.finiteIndex_of_finite_quotient
  let L : OpenSubgroup F := ⟨(M : Subgroup F).normalCore, Subgroup.isOpen_of_isClosed_of_finiteIndex _
    (Subgroup.normalCore_isClosed _ M.isClosed)⟩
  have hLn : ∀ h : F, h ∈ SubgroupNormaliser (L : Subgroup F) := fun h =>
    le_normaliser_of_conj_mem₂ (H := ⊤) (fun g _ u hu => (M : Subgroup F).normalCore_normal.conj_mem u hu g) (Subgroup.mem_top h)
  have hLM : L ≤ M := (M : Subgroup F).normalCore_le
  have hle : ∀ B : OpenSubgroup F, M ≤ B → Nle L B := fun B hB => ⟨le_trans hLM hB, fun h _ => hLn h⟩
  have hMA : M ≤ A := hM.2.1
  have hL0 : Nle L N0 := hle N0 (le_trans hMA a2.1)
  obtain ⟨vL, hvL⟩ := (hS.2.1 L N0 hL0).2.1 v
  obtain ⟨u, hu, hk⟩ := ((hS.2.1 L N0 hL0).2.2.2.2.1 vL v hvL s ⟨hLn s, hsn⟩).1 hs
  obtain ⟨w, hw, -⟩ := (hS.2.2.1 L A N0 (hle A hMA) a2 hL0 vL v).1 hvL
  obtain ⟨u', hu', hu'w⟩ := (hS.2.2.1 L M A (hle M le_rfl) (normalIn_of_le_of_le hM.1 hMA a3) (hle A hMA) vL w).1 hw
  have hkl : ∀ i : ℕ, (u * s) ^ i * (s ^ i)⁻¹ ∈ (N0 : Subgroup F) := by
    intro i
    induction i with
    | zero => simpa using N0.toSubgroup.one_mem
    | succ i ih =>
      have := N0.toSubgroup.mul_mem hu (conj_mem_of_mem_normaliser₃ hsn ih)
      convert this using 1
      rw [pow_succ', pow_succ]
      group
  have hk0 : (u * s) ^ l ∈ (N0 : Subgroup F) := by simpa using N0.toSubgroup.mul_mem (hkl l) hsl
  have hkA : (u * s) ^ (l * p ^ a) ∈ A := by
    rw [pow_mul, ← ha]
    exact pow_relIndex_mem_of_le_normaliser a2.2 hk0
  refine hMs u hu (htriv w M hM u' hu'w _ ?_ (a3 hkA))
  exact ((hS.2.1 L M (hle M le_rfl)).2.2.2.2.1 vL u' hu' _ ⟨hLn _, hM.1.2 (a3 hkA)⟩).2
    ⟨1, M.toSubgroup.one_mem, by rw [one_mul]; exact Subgroup.pow_mem _ hk _⟩


end
end AbsoluteGrothendieck.LeglessGraphSystems.LeglessChains
