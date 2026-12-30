import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.VertexKernelTriviality.CommutativeQuotient

namespace AbsoluteGrothendieck.VertexKernelTriviality
open AbsoluteGrothendieck.ProcyclicUniformWeights
noncomputable section
variable (p : ℕ) [Fact p.Prime]

omit [Fact p.Prime] in
theorem exists_prime_pow_not_mem_pow_mem {F : Type} [Group F] (N : Subgroup F) (s : F) (hs : s ∉ N) : ∀ m : ℕ, 0 < m → s ^ m ∈ N →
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

theorem vertexKernelsTrivial_of_steps (hL : Leg_Cut p) (hU : CharacterKernelSetup p) (hC : Chr_Cut) (h2 : VertexKernelSecondStep p) (h3 : VertexKernelThirdStep p) : VertexKernelsTrivial p := by
  classical
  intro F _ _ _ _ _ _ g n α β x S hn hg hP hS N0 v
  obtain ⟨c1, c2, c3, -⟩ := (hS.1 N0).2.2.2.2.2.1 v
  refine le_antisymm (fun s0 hs0 => ?_) c1
  by_contra hs0N
  have hpos : 0 < (N0 : Subgroup F).relIndex ((S.X N0).K v) := Nat.pos_of_ne_zero fun h0 => by
    rw [h0, Nat.coprime_zero_right] at c3
    exact (Fact.out : p.Prime).one_lt.ne' c3
  obtain ⟨l, hl, hlm, j, hsN, hsl⟩ := exists_prime_pow_not_mem_pow_mem _ s0 hs0N _ hpos (pow_relIndex_mem_of_le_normaliser (fun s hs => (c2 hs).1) hs0)
  have hs : s0 ^ j ∈ (S.X N0).K v := Subgroup.pow_mem _ hs0 j
  generalize s0 ^ j = s at hs hsN hsl
  have : Fact l.Prime := ⟨hl⟩
  have hlp : l ≠ p := fun h => by
    subst h
    exact hl.one_lt.ne' (Nat.Coprime.eq_one_of_dvd c3 hlm)
  obtain ⟨e, he⟩ := tw_free hn hg hP
  obtain ⟨T1, t1, t2⟩ := hS.2.2.2 N0
  obtain ⟨T2, t3, t4⟩ := hL F g n α β x N0 hn hg hP
  obtain ⟨N, A, a1, a2, a3, a4, a5, a6, a7⟩ := hU F _ e N0 (T1 ∪ T2) he fun t ht =>
    (Finset.mem_union.1 ht).elim (t1 t) (t3 t)
  have hAN : Nle A N := normalIn_of_le_of_le a2 a3 a1.1
  have hp : HasPrimePowerIndex p A N := (Pp_iff_forall_pow_mem hAN.2).2 fun t ht => (Pp_iff_forall_pow_mem a2.2).1 a4 t (a1.1 ht)
  have hfx : ∀ N1 : OpenSubgroup F, Out N0 N N1 (T1 ∪ T2) → DartsAndLegsFixed S x N A N1 := by
    intro N1 ho
    refine ⟨fun a => ?_, fun c f => ?_⟩
    · obtain ⟨t, ht, m, hm, h⟩ := t2 A a2 a4 a
      obtain ⟨i, i1, i2⟩ := ho t (Finset.mem_union_left _ ht) m hm
      exact ⟨_, i1, i2, dart_fixed_pow _ (a2.2 (N0.toSubgroup.mul_mem (N0.toSubgroup.mul_mem hm (t1 t ht).1)
        (N0.toSubgroup.inv_mem hm))) h i⟩
    · obtain ⟨t, ht, m, hm, h⟩ := t4 c f
      obtain ⟨i, i1, i2⟩ := ho t (Finset.mem_union_right _ ht) m hm
      exact ⟨_, i1, i2, inc_pow h i⟩
  have htriv := h3 l F g n x S N A hlp hn hS hAN hp (hfx A a6) (h2 l F g n α β x S N A hlp hn hg hP hS hAN hp a5
    fun y hy hyA => by
      obtain ⟨N1, b1, b2, b3, b4, b5⟩ := a7 y hy hyA
      exact ⟨N1, b1, b2, b3, b4, hfx N1 b5⟩)
  obtain ⟨a, ha⟩ := a4
  have hsn : s ∈ SubgroupNormaliser (N0 : Subgroup F) := (c2 hs).1
  obtain ⟨M, hM, hMs⟩ := hC l F _ e N0 N A s (l * p ^ a) he a1.1 hAN hsn hsN hsl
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
end AbsoluteGrothendieck.VertexKernelTriviality
