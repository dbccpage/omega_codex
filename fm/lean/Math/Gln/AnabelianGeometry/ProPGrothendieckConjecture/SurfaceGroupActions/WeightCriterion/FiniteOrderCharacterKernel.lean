import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.Statements.SurfaceGroup

noncomputable section
namespace ProPGrothendieck.SurfaceActionWeightCriterion
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions IntermediateField ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles
open AbsoluteGrothendieck.NodalSurfaceGroup (ActsOnSecondHomologyBy nl)
open scoped Pointwise Matrix

theorem finrank_map_le_finrank_map_of_ker_le {C V A B : Type} [Field C] [AddCommGroup V] [Module C V] [AddCommGroup A] [Module C A] [AddCommGroup B] [Module C B]
    [FiniteDimensional C B] (S : Submodule C V) (f : V →ₗ[C] A) (g : V →ₗ[C] B) (hk : ∀ v ∈ S, g v = 0 → f v = 0) :
    Module.finrank C (S.map f) ≤ Module.finrank C (S.map g) := by
  rw [← LinearMap.range_domRestrict, ← LinearMap.range_domRestrict]
  have hle : LinearMap.ker (g.domRestrict S) ≤ LinearMap.ker (f.domRestrict S) := fun v hv => hk v v.2 hv
  have := (g.domRestrict S).quotKerEquivRange.symm.finiteDimensional
  rw [← (g.domRestrict S).quotKerEquivRange.finrank_eq, ← Submodule.range_liftQ _ _ hle]
  exact LinearMap.finrank_range_le _

def symplecticPairingBilin (C : Type) [Field C] (h : ℕ) : (Ix h → C) →ₗ[C] (Ix h → C) →ₗ[C] C :=
  LinearMap.mk₂ C sy (fun a b c => by simp only [sy, Pi.add_apply, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ => by ring)
    (fun a b c => by simp only [sy, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring)
    (fun a b c => by simp only [sy, Pi.add_apply, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ => by ring)
    (fun a b c => by simp only [sy, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring)

section
variable {p : ℕ} [Fact p.Prime] {Q : Type} [Group Q] [TopologicalSpace Q] {O N : Subgroup Q} {ψ c l : Q → ℂ_[p]}

def characterCocycles (O : Subgroup Q) (ψ : Q → ℂ_[p]) (h : NodalCurveWithGroup.IsCharacterCocyclePair O ψ 0) : Submodule ℂ_[p] (Q → ℂ_[p]) where
  carrier := {c | NodalCurveWithGroup.IsCharacterCocyclePair O ψ c}
  zero_mem' := h
  add_mem' := fun {a b} ha hb => ⟨h.1, ha.2.1.add hb.2.1, h.2.2.1, fun u hu v hv => ⟨(h.2.2.2 u hu v hv).1, by
    simp only [Pi.add_apply, (ha.2.2.2 u hu v hv).2, (hb.2.2.2 u hu v hv).2]; ring⟩⟩
  smul_mem' := fun a b hb => ⟨h.1, hb.2.1.const_smul a, h.2.2.1, fun u hu v hv => ⟨(h.2.2.2 u hu v hv).1, by
    simp only [Pi.smul_apply, smul_eq_mul, (hb.2.2.2 u hu v hv).2]; ring⟩⟩

theorem cocycle_zero_of_cocycle (h : NodalCurveWithGroup.IsCharacterCocyclePair O ψ c) : NodalCurveWithGroup.IsCharacterCocyclePair O ψ 0 :=
  ⟨h.1, continuousOn_const, h.2.2.1, fun u hu v hv => ⟨(h.2.2.2 u hu v hv).1, by simp⟩⟩

theorem cocycle_trivial_character (O : Subgroup Q) : NodalCurveWithGroup.IsCharacterCocyclePair (p := p) O 1 0 :=
  ⟨continuousOn_const, continuousOn_const, rfl, fun u hu v hv => ⟨by simp, by simp⟩⟩

theorem cocycle_restrict_ker_character (h : NodalCurveWithGroup.IsCharacterCocyclePair O ψ c) (hN : ∀ u ∈ N, u ∈ O ∧ ψ u = 1) : NodalCurveWithGroup.IsCharacterCocyclePair N 1 c :=
  ⟨continuousOn_const, h.2.1.mono fun u hu => (hN u hu).1, rfl, fun u hu v hv => ⟨by simp, by
    rw [(h.2.2.2 u (hN u hu).1 v (hN v hv).1).2, (hN u hu).2]; rfl⟩⟩

theorem characterCocycle_apply_one (h : NodalCurveWithGroup.IsCharacterCocyclePair O ψ c) : c 1 = 0 := by
  have := (h.2.2.2 1 O.one_mem 1 O.one_mem).2
  rw [mul_one, h.2.2.1, one_mul] at this
  linear_combination -this

theorem cocycle_apply_inv (h : NodalCurveWithGroup.IsCharacterCocyclePair O ψ c) {u : Q} (hu : u ∈ O) : ψ u * ψ u⁻¹ = 1 ∧ c u + ψ u * c u⁻¹ = 0 := by
  have := h.2.2.2 u hu _ (O.inv_mem hu)
  rw [mul_inv_cancel, h.2.2.1, characterCocycle_apply_one h] at this
  exact ⟨this.1.symm, this.2.symm⟩

theorem cocycle_character_map_pow (h : NodalCurveWithGroup.IsCharacterCocyclePair O ψ c) {u : Q} (hu : u ∈ O) (n : ℕ) : ψ (u ^ n) = ψ u ^ n := by
  induction n with
  | zero => simp [h.2.2.1]
  | succ n ih => rw [pow_succ, (h.2.2.2 _ (O.pow_mem hu n) _ hu).1, ih, pow_succ]

theorem cocycle_one_apply_pow (h : NodalCurveWithGroup.IsCharacterCocyclePair O 1 l) {u : Q} (hu : u ∈ O) (n : ℕ) : l (u ^ n) = n * l u := by
  induction n with
  | zero => simp [characterCocycle_apply_one h]
  | succ n ih => rw [pow_succ, (h.2.2.2 _ (O.pow_mem hu n) _ hu).2, ih]; simp; ring

theorem cocycle_apply_conj_of_character_eq_one (h : NodalCurveWithGroup.IsCharacterCocyclePair O ψ c) {u n : Q} (hu : u ∈ O) (hn : n ∈ O) (h1 : ψ n = 1) :
    ψ (u * n * u⁻¹) = 1 ∧ c (u * n * u⁻¹) = ψ u * c n := by
  have a := h.2.2.2 _ (O.mul_mem hu hn) _ (O.inv_mem hu)
  have b := h.2.2.2 _ hu _ hn
  have d := cocycle_apply_inv h hu
  rw [a.1, a.2, b.1, b.2, h1]
  exact ⟨by linear_combination d.1, by linear_combination d.2⟩

theorem cocycle_character_commutator_eq_one (h : NodalCurveWithGroup.IsCharacterCocyclePair O ψ c) {u o : Q} (hu : u ∈ O) (ho : o ∈ O) :
    u * o * u⁻¹ * o⁻¹ ∈ O ∧ ψ (u * o * u⁻¹ * o⁻¹) = 1 := by
  have m := O.mul_mem (O.mul_mem hu ho) (O.inv_mem hu)
  refine ⟨O.mul_mem m (O.inv_mem ho), ?_⟩
  rw [(h.2.2.2 _ m _ (O.inv_mem ho)).1, (h.2.2.2 _ (O.mul_mem hu ho) _ (O.inv_mem hu)).1, (h.2.2.2 _ hu _ ho).1]
  linear_combination ψ o * ψ o⁻¹ * (cocycle_apply_inv h hu).1 + (cocycle_apply_inv h ho).1

theorem cocycle_eq_zero_of_eqOn_ker_of_generator (h : NodalCurveWithGroup.IsCharacterCocyclePair O ψ c) (hN : ∀ u, u ∈ N ↔ u ∈ O ∧ ψ u = 1) {o : Q} (ho : o ∈ O) (h1 : ψ o ≠ 1)
    (h0 : Set.EqOn c 0 N) (hc : c o = 0) {u : Q} (hu : u ∈ O) : c u = 0 := by
  have m := cocycle_character_commutator_eq_one h hu ho
  have a := (h.2.2.2 _ m.1 _ (O.mul_mem ho hu)).2
  rw [h0 ((hN _).2 m), m.2, (h.2.2.2 _ ho _ hu).2, show u * o * u⁻¹ * o⁻¹ * (o * u) = u * o by group, (h.2.2.2 _ hu _ ho).2, hc] at a
  refine mul_left_cancel₀ (sub_ne_zero.2 h1) ?_
  simp only [Pi.zero_apply] at a
  linear_combination -a

theorem exists_cocycle_extending_eigen_hom [IsTopologicalGroup Q] (h : NodalCurveWithGroup.IsCharacterCocyclePair O ψ 0) (hN : ∀ u, u ∈ N ↔ u ∈ O ∧ ψ u = 1) {o : Q} (ho : o ∈ O) (h1 : ψ o ≠ 1)
    (hg : ∀ u ∈ O, ∃ i : ℕ, ψ u = ψ o ^ i) (hl : NodalCurveWithGroup.IsCharacterCocyclePair N 1 l) (he : ∀ n ∈ N, l (o * n * o⁻¹) = ψ o * l n) :
    ∃ c, NodalCurveWithGroup.IsCharacterCocyclePair O ψ c ∧ Set.EqOn c l N ∧ c o = 0 := by
  have cj : ∀ u ∈ O, ∀ n ∈ N, u * n * u⁻¹ ∈ N := fun u hu n hn =>
    (hN _).2 ⟨O.mul_mem (O.mul_mem hu ((hN _).1 hn).1) (O.inv_mem hu), (cocycle_apply_conj_of_character_eq_one h hu ((hN _).1 hn).1 ((hN _).1 hn).2).1⟩
  have pw : ∀ i : ℕ, ∀ n ∈ N, l (o ^ i * n * (o ^ i)⁻¹) = ψ o ^ i * l n := by
    intro i
    induction i with
    | zero => simp
    | succ i ih =>
      intro n hn
      rw [show o ^ (i + 1) * n * (o ^ (i + 1))⁻¹ = o ^ i * (o * n * o⁻¹) * (o ^ i)⁻¹ by rw [pow_succ]; group, ih _ (cj o ho n hn), he n hn]
      ring
  have all : ∀ u ∈ O, ∀ n ∈ N, l (u * n * u⁻¹) = ψ u * l n := by
    intro u hu n hn
    obtain ⟨i, hi⟩ := hg u hu
    have hoi := O.pow_mem ho i
    have m : (o ^ i)⁻¹ * u ∈ N := (hN _).2 ⟨O.mul_mem (O.inv_mem hoi) hu, by
      rw [(h.2.2.2 _ (O.inv_mem hoi) _ hu).1, hi, ← cocycle_character_map_pow h ho, mul_comm]; exact (cocycle_apply_inv h hoi).1⟩
    have := pw i _ (N.mul_mem (N.mul_mem m hn) (N.inv_mem m))
    rw [(cocycle_apply_conj_of_character_eq_one hl m hn rfl).2, ← hi, Pi.one_apply, one_mul] at this
    rw [← this]; congr 1; group
  have h1' : 1 - ψ o ≠ 0 := sub_ne_zero.2 h1.symm
  refine ⟨fun u => l (u * o * u⁻¹ * o⁻¹) / (1 - ψ o), ⟨h.1, ?_, h.2.2.1, fun u hu v hv => ⟨(h.2.2.2 u hu v hv).1, ?_⟩⟩, fun n hn => ?_, ?_⟩
  · refine ContinuousOn.div_const (hl.2.1.comp (f := fun u : Q => u * o * u⁻¹ * o⁻¹) (by fun_prop) fun u hu => (hN _).2 (cocycle_character_commutator_eq_one h hu ho)) _
  · have mu := (hN _).2 (cocycle_character_commutator_eq_one h hu ho)
    have mv := (hN _).2 (cocycle_character_commutator_eq_one h hv ho)
    simp only
    rw [show u * v * o * (u * v)⁻¹ * o⁻¹ = u * (v * o * v⁻¹ * o⁻¹) * u⁻¹ * (u * o * u⁻¹ * o⁻¹) by group,
      (hl.2.2.2 _ (cj u hu _ mv) _ mu).2, all u hu _ mv, Pi.one_apply]
    ring
  · simp only
    rw [show n * o * n⁻¹ * o⁻¹ = n * (o * n⁻¹ * o⁻¹) by group, (hl.2.2.2 _ hn _ (cj o ho _ (N.inv_mem hn))).2, he _ (N.inv_mem hn), div_eq_iff h1']
    have := (cocycle_apply_inv hl hn).2
    simp only [Pi.one_apply] at this ⊢
    linear_combination ψ o * this
  · simp [characterCocycle_apply_one hl]

theorem zc_inv_zero (h : NodalCurveWithGroup.IsCharacterCocyclePair O ψ 0) : NodalCurveWithGroup.IsCharacterCocyclePair O ψ⁻¹ 0 :=
  ⟨h.1.inv₀ fun u hu => left_ne_zero_of_mul_eq_one (cocycle_apply_inv h hu).1, continuousOn_const, by simp [h.2.2.1],
    fun u hu v hv => ⟨by simp [(h.2.2.2 u hu v hv).1, mul_comm], by simp⟩⟩

theorem cocycle_zero_pow_character (h : NodalCurveWithGroup.IsCharacterCocyclePair O ψ 0) (n : ℕ) : NodalCurveWithGroup.IsCharacterCocyclePair O (ψ ^ n) 0 :=
  ⟨h.1.pow n, continuousOn_const, by simp [h.2.2.1], fun u hu v hv => ⟨by simp [(h.2.2.2 u hu v hv).1, mul_pow], by simp⟩⟩

theorem cocycle_character_sub_one (h : NodalCurveWithGroup.IsCharacterCocyclePair O ψ 0) : NodalCurveWithGroup.IsCharacterCocyclePair O ψ (ψ - 1) :=
  ⟨h.1, h.1.sub continuousOn_const, h.2.2.1, fun u hu v hv => ⟨(h.2.2.2 u hu v hv).1, by
    simp only [Pi.sub_apply, Pi.one_apply, (h.2.2.2 u hu v hv).1]; ring⟩⟩

theorem exists_ker_and_generator_of_finite_order_character (h : NodalCurveWithGroup.IsCharacterCocyclePair O ψ 0) (hO : IsOpen (O : Set Q)) (n : ℕ) (hn : n ≠ 0) (hp : ∀ u ∈ O, ψ u ^ n = 1) :
    (∃ N : OpenSubgroup Q, ∀ u, u ∈ N.toSubgroup ↔ u ∈ O ∧ ψ u = 1) ∧ ∃ o ∈ O, ∀ u ∈ O, ∃ i : ℕ, ψ u = ψ o ^ i := by
  have : NeZero n := ⟨hn⟩
  let φ : O →* ℂ_[p] := { toFun := fun u => ψ u, map_one' := h.2.2.1, map_mul' := fun u v => (h.2.2.2 u u.2 v v.2).1 }
  constructor
  · have mem : ∀ u, u ∈ φ.ker.map O.subtype ↔ u ∈ O ∧ ψ u = 1 := fun u =>
      ⟨by rintro ⟨v, hv, rfl⟩; exact ⟨v.2, hv⟩, fun hu => ⟨⟨u, hu.1⟩, hu.2, rfl⟩⟩
    refine ⟨⟨φ.ker.map O.subtype, ?_⟩, mem⟩
    have hF : ({w : ℂ_[p] | w ^ n = 1} \ {1}).Finite := by
      refine ((Polynomial.nthRoots n (1 : ℂ_[p])).finite_toSet.subset fun w hw => ?_).sdiff
      exact (Polynomial.mem_nthRoots (Nat.pos_of_ne_zero hn)).2 hw
    convert h.1.isOpen_inter_preimage hO hF.isClosed.isOpen_compl using 1
    ext u
    refine (mem u).trans ⟨fun hu => ⟨hu.1, fun hw => hw.2 hu.2⟩, fun hu => ⟨hu.1, ?_⟩⟩
    by_contra hne
    exact hu.2 ⟨hp u hu.1, hne⟩
  · have hle : φ.toHomUnits.range ≤ rootsOfUnity n ℂ_[p] := by
      rintro _ ⟨u, rfl⟩
      rw [mem_rootsOfUnity, Units.ext_iff]
      simpa [φ] using hp u u.2
    have : Finite φ.toHomUnits.range := Finite.of_injective _ (Subgroup.inclusion_injective hle)
    obtain ⟨⟨_, o, rfl⟩, ho⟩ := IsCyclic.exists_monoid_generator (α := φ.toHomUnits.range)
    refine ⟨o, o.2, fun u hu => ?_⟩
    obtain ⟨i, hi⟩ := ho ⟨_, ⟨u, hu⟩, rfl⟩
    have := congrArg (fun t : φ.toHomUnits.range => ((t : ℂ_[p]ˣ) : ℂ_[p])) hi
    exact ⟨i, by simpa [φ] using this.symm⟩
end
end ProPGrothendieck.SurfaceActionWeightCriterion
