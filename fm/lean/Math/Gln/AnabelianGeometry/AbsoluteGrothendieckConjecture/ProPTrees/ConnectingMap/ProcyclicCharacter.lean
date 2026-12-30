import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPTrees.ConnectingMap.Defs
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceWeights.OrthogonalProcyclicFiniteness.ProcyclicSubgroups.MaximalExistence

namespace AbsoluteGrothendieck.ProPTreeDecomposition.ConnectingMap
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.ProcyclicUniformWeights.OrthogonalProcyclicFiniteness₂
noncomputable section
variable (p : ℕ) [Fact p.Prime]

section
variable {Q : Type} [Group Q] (K : Subgroup Q) (d : Q) (n : ℕ)

theorem zpow_cast (hn : n ∣ orderOf d) {a b : ℤ} (h : d ^ a = d ^ b) : (a : ZMod n) = b := by
  rw [zpow_eq_zpow_iff_modEq] at h
  rw [ZMod.intCast_eq_intCast_iff]
  exact Int.ModEq.of_dvd (Int.natCast_dvd_natCast.mpr hn) h

def cosetDiscreteLogarithm (q : Q) : ZMod n :=
  ((Classical.choose (Subgroup.mem_zpowers_iff.mp (show
    ((QuotientGroup.mk q : Q ⧸ Subgroup.zpowers d).out)⁻¹ * q ∈ Subgroup.zpowers d by
      rw [← QuotientGroup.eq]; exact (QuotientGroup.out_eq' _)))) : ℤ)

theorem connectingMap_Tq_spec (q : Q) : ∃ a : ℤ, d ^ a = ((QuotientGroup.mk q : Q ⧸ Subgroup.zpowers d).out)⁻¹ * q ∧
    cosetDiscreteLogarithm d n q = a :=
  ⟨_, Classical.choose_spec (Subgroup.mem_zpowers_iff.mp (show
    ((QuotientGroup.mk q : Q ⧸ Subgroup.zpowers d).out)⁻¹ * q ∈ Subgroup.zpowers d by
      rw [← QuotientGroup.eq]; exact (QuotientGroup.out_eq' _))), rfl⟩

theorem connectingMap_Tq_mul (hn : n ∣ orderOf d) (q : Q) (b : ℤ) : cosetDiscreteLogarithm d n (q * d ^ b) = cosetDiscreteLogarithm d n q + b := by
  obtain ⟨a, ha, ha'⟩ := connectingMap_Tq_spec d n q
  obtain ⟨a', hb, hb'⟩ := connectingMap_Tq_spec d n (q * d ^ b)
  have hq : (QuotientGroup.mk (q * d ^ b) : Q ⧸ Subgroup.zpowers d) = QuotientGroup.mk q := by
    rw [QuotientGroup.eq]
    have : (q * d ^ b)⁻¹ * q = d ^ (-b) := by group
    rw [this]; exact Subgroup.zpow_mem_zpowers d _
  rw [hq] at hb
  have : d ^ a' = d ^ (a + b) := by rw [hb, zpow_add, ha]; group
  rw [ha', hb', zpow_cast d n hn this]
  push_cast; ring
end

theorem procyclicCharacterExtension_holds : ProcyclicCharacterExtension p := by
  intro F _ _ _ _ _ _ g a b hP hS c hc m
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have : Subsingleton (ZMod (p ^ 0)) := by rw [pow_zero]; infer_instance
    exact ⟨0, 0, ⊤, isOpen_univ, fun _ _ _ => rfl, Subsingleton.elim _ _, fun _ _ _ => Subsingleton.elim _ _⟩
  have hpow : c ^ (p ^ (m - 1)) ≠ 1 := by
    intro h
    exact hc ((AbsoluteGrothendieck.ProcyclicUniformWeights.MalnormalProcyclic.procyclicSubgroupProperties_holds p).1 F g a b hP hS c _ (pow_pos (Nat.Prime.pos Fact.out) _) h)
  obtain ⟨N, hNo, hNn, hcN⟩ := AbsoluteGrothendieck.ProcyclicUniformWeights.MalnormalProcyclic.exists_open_normal_not_mem_of_ne_one hpow
  let Q := F ⧸ N
  let d : Q := (c : Q)
  have hfin : Finite Q := Subgroup.quotient_finite_of_isOpen N hNo
  obtain ⟨e, he⟩ := hP N hNo hNn
  have hcard : Nat.card Q = p ^ e := by rw [← he]; rfl
  have hord : orderOf d ∣ p ^ e := hcard ▸ orderOf_dvd_natCard d
  obtain ⟨j, -, hj⟩ := (Nat.dvd_prime_pow (Fact.out : p.Prime)).mp hord
  have hdm : p ^ m ∣ orderOf d := by
    rw [hj]
    apply Nat.pow_dvd_pow
    by_contra hjm
    have : orderOf d ∣ p ^ (m - 1) := by rw [hj]; exact Nat.pow_dvd_pow p (by omega)
    apply hcN
    have h1 : d ^ (p ^ (m - 1)) = 1 := orderOf_dvd_iff_pow_eq_one.mp this
    rw [← QuotientGroup.eq_one_iff]
    simpa [d] using h1
  let T : F → ZMod (p ^ m) := fun x => cosetDiscreteLogarithm d (p ^ m) (x : Q)
  refine ⟨T, fun y => T y - T 1, N, hNo, fun x u hu => ?_, ?_, fun x y hy => ?_⟩
  · show cosetDiscreteLogarithm d (p ^ m) ((u * x : F) : Q) = cosetDiscreteLogarithm d (p ^ m) (x : Q)
    rw [QuotientGroup.mk_mul, (QuotientGroup.eq_one_iff u).mpr hu, one_mul]
  · show cosetDiscreteLogarithm d (p ^ m) ((c : F) : Q) - cosetDiscreteLogarithm d (p ^ m) ((1 : F) : Q) = 1
    have := connectingMap_Tq_mul d (p ^ m) hdm 1 1
    rw [zpow_one, one_mul] at this
    rw [QuotientGroup.mk_one, this]; push_cast; ring
  ·
    let K' : Subgroup F := (Subgroup.zpowers d).comap (QuotientGroup.mk' N)
    have hNK : N ≤ K' := fun x hx => by
      show (QuotientGroup.mk' N x) ∈ Subgroup.zpowers d
      rw [QuotientGroup.mk'_apply, (QuotientGroup.eq_one_iff x).mpr hx]; exact Subgroup.one_mem _
    have hK'c : IsClosed (K' : Set F) := Subgroup.isClosed_of_isOpen _ (Subgroup.isOpen_mono hNK hNo)
    have hcK : Subgroup.zpowers c ≤ K' := by
      rw [Subgroup.zpowers_le]; exact Subgroup.mem_zpowers d
    have hyK : y ∈ K' := by
      have : (Cyc c : Set F) ⊆ K' := by
        show closure (Subgroup.zpowers c : Set F) ⊆ K'
        exact closure_minimal hcK hK'c
      exact this hy
    obtain ⟨bb, hbb⟩ := Subgroup.mem_zpowers_iff.mp (show (y : Q) ∈ Subgroup.zpowers d from hyK)
    show cosetDiscreteLogarithm d (p ^ m) ((x * y : F) : Q) = cosetDiscreteLogarithm d (p ^ m) (x : Q) +
      (cosetDiscreteLogarithm d (p ^ m) (y : Q) - cosetDiscreteLogarithm d (p ^ m) ((1 : F) : Q))
    rw [QuotientGroup.mk_mul, ← hbb, connectingMap_Tq_mul d _ hdm, QuotientGroup.mk_one]
    have := connectingMap_Tq_mul d (p ^ m) hdm 1 bb
    rw [one_mul] at this
    rw [this]; ring
end
end AbsoluteGrothendieck.ProPTreeDecomposition.ConnectingMap
