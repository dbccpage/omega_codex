import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.Reductions.Part01
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.KernelLemma.Main
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.PadicSimpson.Homomorphisms.SimplePoleForms

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open Filter ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch Topology
section
variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k] {F : Type} [Field F] [Algebra (RatFunc k) F]
  [FiniteDimensional (RatFunc k) F] [Algebra k F] [IsScalarTower k (RatFunc k) F]
theorem deg_sum_single₅ {ι : Type} (s : Finset ι) (b : ι → Place k F) (ε : ι → ℤ) : deg (∑ i ∈ s, Finsupp.single (b i) (ε i)) = ∑ i ∈ s, ε i := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using deg_zero
  | insert a s h ih => rw [Finset.sum_insert h, deg_add, deg_single, ih, Finset.sum_insert h]
theorem riemannRoch_count_of_root {n : ℕ} (b : Fin (n + 1) → Place k F) (hb : Function.Injective b) (h : F) {q : ℤ} (q0 : 0 < q) (ε : Fin (n + 1) → ℤ) (hε : ∀ i, ε i < q)
    (h1 : ∀ i, q ∣ ε i - ord (b i) h) (h2 : ∀ P ∉ Set.range b, q ∣ ord P h) : ∃ D : Dv k F, (∀ i, q * D (b i) = ε i - ord (b i) h - q) ∧ (∀ P ∉ Set.range b, q * D P = -ord P h) ∧
      q * Module.finrank k (AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch.FormSubspaceOfDivisor D) + ∑ i, ε i = q * (gen k F + n) := by
  classical
  let E : Dv k F := ∑ i, Finsupp.single (b i) (ε i - q) - dv k h
  have e1 : ∀ i, E (b i) = ε i - ord (b i) h - q := fun i => by
    simp only [E, Finsupp.sub_apply, Finsupp.finsetSum_apply, Finsupp.single_apply, hb.eq_iff, principal_divisor_apply_eq_ord]
    simp; ring
  have e2 : ∀ P ∉ Set.range b, E P = -ord P h := fun P n => by
    simp only [E, Finsupp.sub_apply, Finsupp.finsetSum_apply, principal_divisor_apply_eq_ord]
    rw [Finset.sum_eq_zero fun i _ => Finsupp.single_eq_of_ne fun e => n ⟨i, e.symm⟩, zero_sub]
  let D : Dv k F := E.mapRange (· / q) (by simp)
  have e : ∀ P, q * D P = E P := fun P => by
    refine Int.mul_ediv_cancel' ?_
    by_cases n : P ∈ Set.range b
    · obtain ⟨i, rfl⟩ := n
      rw [e1]; exact (h1 i).sub dvd_rfl
    · rw [e2 P n]; exact (h2 P n).neg_right
  have d : q * deg D = ∑ i, ε i - q * (n + 1) := by
    rw [← deg_smul, show q • D = E from Finsupp.ext e, deg_sub, deg_principal_divisor_eq_zero₂, deg_sum_single₅]
    simp [mul_comm]
  have l : ∑ i, ε i < q * (n + 1) := by
    have := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i (_ : i ∈ Finset.univ) => hε i
    simpa [mul_comm] using this
  refine ⟨D, fun i => (e _).trans (e1 i), fun P n => (e _).trans (e2 P n), ?_⟩
  have := riemann_roch₂ D
  rw [dim_riemannRoch_eq_zero_of_deg_neg (by nlinarith), dm_WW_eq_finrank_WS] at this
  linear_combination -q * this - d
end
theorem exists_transversal_perm_action {G : Type} [Group G] (O N : Subgroup G) (fi : (N.subgroupOf O).FiniteIndex) : ∃ (ι : Type) (_ : Fintype ι) (_ : Nonempty ι) (q : ι → G) (σ : G → Equiv.Perm ι),
    (∀ i, q i ∈ O) ∧ σ 1 = 1 ∧ ∀ s ∈ O, ∀ i j, σ s i = j ↔ (q j)⁻¹ * s * q i ∈ N := by
  classical
  let ι := O ⧸ N.subgroupOf O
  refine ⟨ι, Fintype.ofFinite _, inferInstance, fun i => (i.out : O), fun s => if h : s ∈ O then MulAction.toPermHom O ι ⟨s, h⟩ else 1, fun i => (i.out : O).2, ?_, fun s hs i j => ?_⟩
  · beta_reduce
    rw [dif_pos O.one_mem]; exact map_one _
  · beta_reduce
    rw [dif_pos hs]
    change (⟨s, hs⟩ : O) • i = j ↔ _
    conv_lhs => rw [← i.out_eq, ← j.out_eq, eq_comm]
    exact QuotientGroup.eq.trans (by rw [Subgroup.mem_subgroupOf, mul_assoc]; rfl)
section
variable {p : ℕ} [hp : Fact p.Prime] {Q : Type} [Group Q] [TopologicalSpace Q] {O : Subgroup Q}
theorem card_locallyConstant_homs_of_isFreeProPOn {a : ℕ} {x : Fin a → Q} (h : Fr p O x) : Nat.card {t : O →* Multiplicative (ZMod p) // IsLocallyConstant t} = p ^ a := by
  obtain ⟨-, -, z, -, h⟩ := h
  have g : IsPGroup p (Multiplicative (ZMod p)) := IsPGroup.of_card (n := 1) (by simp)
  rw [Nat.card_eq_of_bijective (fun t => t.1 ∘ z) ((Function.bijective_iff_existsUnique _).2 fun a => ?_)]
  · simp
  · obtain ⟨t, ⟨t1, t2⟩, u⟩ := h _ g a
    exact ⟨⟨t, t1⟩, t2, fun t' e => Subtype.ext (u _ ⟨t'.2, e⟩)⟩
theorem isFreeProPOn_rank_unique {a b : ℕ} {x : Fin a → Q} {y : Fin b → Q} (h : Fr p O x) (k : Fr p O y) : a = b :=
  Nat.pow_right_injective hp.out.two_le ((card_locallyConstant_homs_of_isFreeProPOn h).symm.trans (card_locallyConstant_homs_of_isFreeProPOn k))
theorem exists_cocycle_twisted_transfer [IsTopologicalGroup Q] (N : OpenNormalSubgroup Q) {ψ l : Q → ℂ_[p]} (z : NodalCurveWithGroup.IsCharacterCocyclePair O ψ 0) (hN : ∀ u ∈ N, u ∈ O ∧ ψ u = 1) {ι : Type} [Fintype ι] {q : ι → Q} {σ : Q → Equiv.Perm ι}
    (hq : ∀ i, q i ∈ O) (hσ : ∀ s ∈ O, ∀ i j, σ s i = j ↔ (q j)⁻¹ * s * q i ∈ N) (zl : NodalCurveWithGroup.IsCharacterCocyclePair N.toSubgroup 1 l) :
    ∃ c, NodalCurveWithGroup.IsCharacterCocyclePair O ψ c ∧ ∀ u ∈ N, c u = ∑ i, ψ (q i) * l ((q i)⁻¹ * u * q i) := by
  let c : Q → ℂ_[p] := fun s => ∑ i, ψ (q (σ s i)) * l ((q (σ s i))⁻¹ * s * q i)
  have nm : ∀ u ∈ N, ∀ i, (q i)⁻¹ * u * q i ∈ N := fun u hu i => N.isNormal'.conj_mem' u hu (q i)
  have c1 : ∀ u ∈ N, c u = ∑ i, ψ (q i) * l ((q i)⁻¹ * u * q i) := fun u hu =>
    Finset.sum_congr rfl fun i _ => by rw [(hσ u (hN u hu).1 i i).2 (nm u hu i)]
  have c2 : ∀ a ∈ O, ∀ b ∈ O, c (a * b) = c a + ψ a * c b := fun a ha b hb => by
    simp only [c]
    rw [← Equiv.sum_comp (σ b) fun i => ψ (q (σ a i)) * l ((q (σ a i))⁻¹ * a * q i), Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have m1 := (hσ a ha (σ b i) _).1 rfl
    have m2 := (hσ b hb i _).1 rfl
    have e : (q (σ a (σ b i)))⁻¹ * (a * b) * q i = (q (σ a (σ b i)))⁻¹ * a * q (σ b i) * ((q (σ b i))⁻¹ * b * q i) := by group
    have e' := (z.2.2.2 _ (hq (σ a (σ b i))) _ (hN _ m1).1).1
    rw [(hN _ m1).2, ← mul_assoc, ← mul_assoc, mul_inv_cancel, one_mul, (z.2.2.2 _ ha _ (hq _)).1] at e'
    rw [(hσ _ (mul_mem ha hb) i (σ a (σ b i))).2 (e ▸ mul_mem m1 m2), e, (zl.2.2.2 _ m1 _ m2).2, Pi.one_apply]
    linear_combination (-l ((q (σ b i))⁻¹ * b * q i)) * e'
  have c3 : ContinuousOn c N := ContinuousOn.congr (continuousOn_finsetSum _ fun i _ => continuousOn_const.mul
    (zl.2.1.comp (by fun_prop) fun u hu => nm u hu i)) c1
  refine ⟨c, ⟨z.1, fun g hg => ?_, z.2.2.1, fun a ha b hb => ⟨(z.2.2.2 a ha b hb).1, c2 a ha b hb⟩⟩, c1⟩
  have : ContinuousAt (fun a => c g + ψ g * c (g⁻¹ * a)) g := continuousAt_const.add (continuousAt_const.mul
    (ContinuousAt.comp (g := c) (by simpa using c3.continuousAt N.toOpenSubgroup.mem_nhds_one) (by fun_prop)))
  have e : ∀ a ∈ O, c a = c g + ψ g * c (g⁻¹ * a) := fun a ha => by rw [← c2 g hg _ (mul_mem (inv_mem hg) ha), mul_inv_cancel_left]
  exact this.continuousWithinAt.congr e (e g hg)
end
end ProPGrothendieck.HyperbolicCurves
