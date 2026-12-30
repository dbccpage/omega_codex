import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.Statements.Nodes
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.ScalarCommutant.Commutant

noncomputable section
namespace ProPGrothendieck.SurfaceGroupOuterActions.K.E
open AbsoluteGrothendieck Matrix MvPowerSeries
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open ProPGrothendieck.SurfaceGroupOuterActions.M (cf)
open scoped Classical MvPowerSeries.WithPiTopology
variable {p : ℕ} [Fact p.Prime] {X : Fr p} {V : Subgroup X.Q}
theorem ctG_top_range_z (M : OnePunctureMarking X) : ctG ⊤ (Set.range M.z) := ⟨isOpen_univ, Set.subset_univ _, fun D c a v _ => mem_closed_submonoid_of_generators₂ X.pro X.fr D c (fun i => a ⟨M.e.symm i, by simp⟩) v⟩
variable {M : OnePunctureMarking X} {o : Fin M.C.g}
variable (M o) in
def subgroupGeneratorFamily : Option (ZMod p × M.J o) → X.Q
  | none => M.z (.inl o) ^ p
  | some (j, k) => M.z (.inl o) ^ j.val * M.z k * (M.z (.inl o) ^ j.val)⁻¹
theorem ctG_range_subgroupGeneratorFamily (h : M.O1 V) (z : ∀ i ≠ .inl o, M.z i ∈ V) : ctG V (Set.range (subgroupGeneratorFamily M o)) := by
  obtain ⟨n, i, u, -⟩ := h
  have P : p.Prime := Fact.out
  have s : Set.range (subgroupGeneratorFamily M o) ⊆ V := by
    rintro _ ⟨_ | ⟨j, k⟩, rfl⟩
    exacts [by have := V.pow_index_mem (M.z (.inl o)); rwa [i] at this, n.conj_mem _ (z _ k.2) _]
  refine ⟨u, s, fun D c d v m => ?_⟩
  set a := M.z (.inl o)
  have t : (a : X.Q ⧸ V) ≠ 1 := fun t => P.one_lt.ne' (i ▸ Subgroup.index_eq_one.2 (top_le_iff.1 fun y _ => (ctG_top_range_z M).2.2 V.toSubmonoid (V.isClosed_of_isOpen u) (by
    rintro _ ⟨j, rfl⟩
    exact if c : j = .inl o then c ▸ (QuotientGroup.eq_one_iff _).1 t else z j c) y trivial))
  have t := orderOf_eq_prime (p := p) ((QuotientGroup.eq_one_iff (a ^ p)).2 (s ⟨none, rfl⟩)) t
  obtain ⟨r, b, e⟩ := (ctG_top_range_z M).2.2 ⟨⟨{x | ∀ j : Fin p, ∃ r : Fin p, a ^ j.1 * x * (a ^ r.1)⁻¹ ∈ D ⊓ V.toSubmonoid}, fun {x y} f g j => by
    obtain ⟨r, f⟩ := f j
    obtain ⟨r', g⟩ := g r
    exact ⟨r', by convert mul_mem f g using 1; group⟩⟩, fun j => ⟨j, by simp⟩⟩ (by
      change IsClosed {x | _}
      simp only [Set.ofPred_forall, Set.ofPred_exists]
      exact isClosed_iInter fun j => isClosed_iUnion_of_finite fun r => (c.inter (V.isClosed_of_isOpen u)).preimage (by fun_prop)) (by
      rintro _ ⟨k, rfl⟩ j
      by_cases c : k = .inl o
      · obtain g | g := (Nat.succ_le_of_lt j.2).lt_or_eq
        · exact ⟨⟨_, g⟩, by simp [c, pow_succ, a]⟩
        · refine ⟨⟨0, P.pos⟩, ?_⟩
          rw [c, ← pow_succ, show j.1 + 1 = p from g, pow_zero, inv_one, mul_one]; exact ⟨d ⟨none, rfl⟩, s ⟨none, rfl⟩⟩
      · have : _ ∈ Set.range (subgroupGeneratorFamily M o) := ⟨some (j.1, ⟨k, c⟩), rfl⟩
        rw [subgroupGeneratorFamily, ZMod.val_cast_of_lt j.2] at this
        exact ⟨j, d this, s this⟩) v trivial ⟨0, P.pos⟩
  rw [pow_zero, one_mul] at b e
  have := Nat.eq_zero_of_dvd_of_lt (t.symm.dvd.trans <| orderOf_dvd_of_pow_eq_one ((QuotientGroup.eq_one_iff (a ^ r.1)).2 (inv_mem_iff.1 ((V.mul_mem_cancel_left m).1 e)))) r.2
  simpa [this] using b
theorem eq_zero_of_sum_mul_eq_zero_on_subgroup (h : M.O1 V) (z : ∀ i ≠ .inl o, M.z i ∈ V) {R ι : Type} [CommRing R] [IsDomain R] [Fintype ι] (χ : ι → X.Q →* R) (ψ : X.Q →* R) (i : χ.Injective) (g : Option (ι × M.J o) → X.Q → R)
    (e : ∀ j x y, g j (x * y) = g j x + j.elim ψ (χ ·.1) x * g j y) (v : ∀ k : M.J o, ψ (M.z k) = 1 ∧ g none (M.z k) = 0 ∧ ∀ j, χ j (M.z k) = 1 ∧ ∀ l, g (some (j, k)) (M.z l) = if l = k.1 then 1 else 0)
    (n : g none (M.z (.inl o) ^ p) ≠ 0) (x : _ → R) (s : ∀ v ∈ V, ∑ j, x j * g j v = 0) : x = 0 := by
  have e1 (j) : g j 1 = 0 := by simpa using e j 1 1
  have t (j y) (k : M.J o) : g j (y * M.z k * y⁻¹) = j.elim ψ (χ ·.1) y * g j (M.z k) := by
    have := e j y y⁻¹
    rw [mul_inv_cancel, e1] at this
    rw [e, e, map_mul, show j.elim ψ (χ ·.1) (M.z k) = 1 by cases j; exacts [(v k).1, ((v k).2.2 _).1]]; linear_combination -this
  have a (j k) : x (some (j, k)) = 0 := Fintype.linearIndependent_iff.1 ((linearIndependent_monoidHom _ R).comp χ i) (fun j => x (some (j, k))) (funext fun y => by
    have := s _ (h.1.conj_mem _ (z _ k.2) y)
    simp only [t] at this
    rw [Finset.sum_apply]; change ∑ j, _ * χ j y = 0
    simpa [Fintype.sum_prod_type, (v k).2.1, ((v _).2.2 _).2, Subtype.val_inj, -Function.comp_apply] using this) j
  funext j; rcases j with _ | ⟨j, k⟩
  · simpa [Fintype.sum_prod_type, a, n, subgroupGeneratorFamily, -Function.comp_apply] using s _ ((ctG_range_subgroupGeneratorFamily h z).2.1 ⟨none, rfl⟩)
  · exact a j k
def LineCharacters.cocycleCoeffMatrix (L : LineCharacters M o) (ζ : rootsOfUnity p ℂ_[p]) (w : WordCombination X) : Matrix (M.J o) (M.J o) (PS p Unit) := .of fun l k => SurfaceGroupOuterActions.M.cf (ev w) (L.c ζ k) (M.z l)
section
variable (L : LineCharacters M o)
def LineCharacters.constCoeffCharacter (ζ : rootsOfUnity p ℂ_[p]) : X.Q →* ℂ_[p] := constantCoeff.toMonoidHom.comp (L.ch ζ)
theorem LineCharacters.continuous_ch₃ (ζ) : Continuous (L.ch ζ) := continuous_pi fun I => (L.con ζ I).1
theorem LineCharacters.continuous_lineCocycle (ζ k) : Continuous (L.c ζ k) := continuous_pi fun I => (L.con ζ I).2 k
theorem LineCharacters.continuous_constCoeffCharacter (ζ) : Continuous (L.constCoeffCharacter ζ) := (L.con ζ 0).1
theorem LineCharacters.constCoeffCharacter_generator (ζ i) : L.constCoeffCharacter ζ (M.z i) = if i = .inl o then (ζ.1 : ℂ_[p]) else 1 := by
  change constantCoeff (L.ch ζ _) = _
  rw [(L.val ζ i).1]; split_ifs <;> simp
theorem LineCharacters.lineCharacter_mul_root (ε ζ x) : L.ch (ε * ζ) x = C (L.constCoeffCharacter ε x) * L.ch ζ x := sub_eq_zero.1 ((ctG_top_range_z M).z (F := fun x => L.ch (ε * ζ) x - C (L.constCoeffCharacter ε x) * L.ch ζ x) (α := fun x => C (L.constCoeffCharacter ε x) * L.ch ζ x) (β := L.ch (ε * ζ))
  ((L.continuous_ch₃ _).sub ((WithPiTopology.continuous_C.comp (L.continuous_constCoeffCharacter ε)).mul (L.continuous_ch₃ _))) (by simp) (fun x _ y _ => by simp only [map_mul]; ring) (by
    rintro _ ⟨i, rfl⟩
    simp only [L.constCoeffCharacter_generator, (L.val _ i).1]; split_ifs <;> simp [smul_eq_C_mul, mul_assoc, mul_add]) x trivial)
theorem LineCharacters.constCoeffCharacter_eq_one_of_generators {S} (h : ctG V S) (ζ) (s : ∀ x ∈ S, L.constCoeffCharacter ζ x = 1) (v) (m : v ∈ V) : L.constCoeffCharacter ζ v = 1 := sub_eq_zero.1 (h.c (F := fun x => L.constCoeffCharacter ζ x - 1) (β := L.constCoeffCharacter ζ)
  ((L.continuous_constCoeffCharacter ζ).sub continuous_const) (map_one _) (fun x _ y _ => by simp only [map_mul]; ring) (fun x a => sub_eq_zero.2 (s x a)) v m)
theorem LineCharacters.constCoeffCharacter_one (x) : L.constCoeffCharacter 1 x = 1 := L.constCoeffCharacter_eq_one_of_generators (ctG_top_range_z M) 1 (by rintro _ ⟨i, rfl⟩; simp [L.constCoeffCharacter_generator, -Function.comp_apply]) x trivial
theorem LineCharacters.coeff_one_lineCharacter_generator (ζ) : coeff (.single () 1) (L.ch ζ (M.z (.inl o))) = ζ.1 := by
  rw [(L.val ζ _).1, if_pos rfl, map_smul, map_add, coeff_index_single_self_X]; simp [coeff_one]
theorem LineCharacters.lineCharacter_generator_sub_one_ne_zero (ζ) : L.ch ζ (M.z (.inl o)) - 1 ≠ 0 := fun e => ζ.1.ne_zero (by rw [← L.coeff_one_lineCharacter_generator, sub_eq_zero.1 e]; simp [coeff_one])
theorem LineCharacters.cocycle_expansion_in_generator_values (ζ) {F : X.Q → PS p Unit} (c : Continuous F) (e : ∀ x y, F (x * y) = F x + L.ch ζ x * F y) (x) :
    (L.ch ζ (M.z (.inl o)) - 1) * F x = (L.ch ζ (M.z (.inl o)) - 1) * ∑ i : M.J o, F (M.z i) * L.c ζ i x + F (M.z (.inl o)) * (L.ch ζ x - 1) := by
  have := L.continuous_ch₃ ζ
  have := L.continuous_lineCocycle ζ
  refine sub_eq_zero.1 ((ctG_top_range_z M).c (F := fun x => _ * F x - (_ * ∑ i : M.J o, F (M.z i) * L.c ζ i x + F (M.z (.inl o)) * (L.ch ζ x - 1))) (β := L.ch ζ) (by fun_prop) (map_one _) (fun x _ y _ => ?_) ?_ x trivial)
  · simp only [e, L.cocycleMul, map_mul, mul_add, Finset.sum_add_distrib, mul_left_comm _ (L.ch ζ x), ← Finset.mul_sum]; ring
  rintro _ ⟨i, rfl⟩
  by_cases u : i = .inl o
  · subst u; simp [(L.val ζ _).2, (Subtype.prop (_ : M.J o)).symm, mul_comm, -Function.comp_apply]
  · lift i to M.J o using u
    simp [(L.val ζ i).2, (L.val ζ i).1, i.2, Subtype.val_inj, -Function.comp_apply]
def LineCharacters.constCocycleFamily (ζ : ZMod p → rootsOfUnity p ℂ_[p]) : Option (ZMod p × M.J o) → X.F
  | none => fun x => L.ch 1 x (.single () 1)
  | some (j, k) => fun x => L.c (ζ j) k x 0
theorem LineCharacters.constCocycleFamily_continuous_cocycle (ζ j) : Continuous (L.constCocycleFamily ζ j) ∧ ∀ x y, L.constCocycleFamily ζ j (x * y) = L.constCocycleFamily ζ j x + L.constCoeffCharacter (j.elim 1 (ζ ·.1)) x * L.constCocycleFamily ζ j y := by
  rcases j with _ | ⟨j, k⟩
  · refine ⟨(L.con _ _).1, fun x y => ?_⟩
    have := L.constCoeffCharacter_one x
    have := L.constCoeffCharacter_one y
    simp only [LineCharacters.constCocycleFamily, map_mul]
    refine (PowerSeries.coeff_mul 1 _ _).trans ?_
    rw [Finset.Nat.antidiagonal_succ]
    simp only [Finset.Nat.antidiagonal_zero, Finset.map_singleton, Finset.sum_cons, Finset.sum_singleton]
    change L.ch 1 x (.single () 0) * L.ch 1 y _ + L.ch 1 x _ * L.ch 1 y (.single () 0) = _
    rw [Finsupp.single_zero, show L.ch 1 y 0 = 1 from this, add_comm, mul_one]; rfl
  · exact ⟨(L.con _ _).2 _, fun x y => (congrArg constantCoeff (L.cocycleMul _ k x y)).trans (by rw [map_add, map_mul]; rfl)⟩
theorem LineCharacters.constCocycleFamily_none_pow_ne_zero (ζ) : L.constCocycleFamily ζ none (M.z (.inl o) ^ p) ≠ 0 := by
  have : ∀ n : ℕ, L.constCocycleFamily ζ none (M.z (.inl o) ^ n) = n := fun n => by
    induction n with
    | zero => simpa using (L.constCocycleFamily_continuous_cocycle ζ none).2 1 1
    | succ n i => rw [pow_succ, (L.constCocycleFamily_continuous_cocycle ζ none).2, i, Option.elim, L.constCoeffCharacter_one, show L.constCocycleFamily ζ none _ = _ from L.coeff_one_lineCharacter_generator 1]; simp
  rw [this]; exact Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
theorem LineCharacters.lineCharacter_inj : Function.Injective L.constCoeffCharacter := fun ζ η e => Subtype.ext (Units.ext (by simpa [L.constCoeffCharacter_generator, -Function.comp_apply] using DFunLike.congr_fun e (M.z (.inl o))))
variable (h : M.O1 V) (z : ∀ i ≠ .inl o, M.z i ∈ V)
include h z
theorem LineCharacters.constCoeffCharacter_eq_one_of_mem (ζ) : ∀ v ∈ V, L.constCoeffCharacter ζ v = 1 := L.constCoeffCharacter_eq_one_of_generators (ctG_range_subgroupGeneratorFamily h z) ζ (by
  rintro _ ⟨_ | ⟨j, k⟩, rfl⟩
  · simpa [subgroupGeneratorFamily, L.constCoeffCharacter_generator, -Function.comp_apply] using (mem_rootsOfUnity' _ _).1 ζ.2
  · rw [subgroupGeneratorFamily, map_mul, map_mul, L.constCoeffCharacter_generator, if_neg k.2, mul_one, ← map_mul, mul_inv_cancel, map_one])
theorem LineCharacters.lineCharacter_eq_of_mem (ζ v) (m : v ∈ V) : L.ch ζ v = L.ch 1 v := by simpa [L.constCoeffCharacter_eq_one_of_mem h z ζ v m] using L.lineCharacter_mul_root ζ 1 v
theorem LineCharacters.additive_eq_sum_constCocycleFamily {ζ : ZMod p → rootsOfUnity p ℂ_[p]} (i : ζ.Injective) {f : X.F} (c : Continuous f) (e : ∀ x ∈ V, ∀ y ∈ V, f (x * y) = f x + f y) : ∃ r : _ → ℂ_[p], ∀ v ∈ V, f v = ∑ j, r j * L.constCocycleFamily ζ j v := by
  have t {f : X.F} (c : Continuous f) (e : ∀ x ∈ V, ∀ y ∈ V, f (x * y) = f x + f y) (r : _ → ℂ_[p]) (s : ∀ k, f (subgroupGeneratorFamily M o k) = ∑ j, r j * L.constCocycleFamily ζ j (subgroupGeneratorFamily M o k)) (v) (m : v ∈ V) : f v = ∑ j, r j * L.constCocycleFamily ζ j v := by
    have := fun j => (L.constCocycleFamily_continuous_cocycle ζ j).1
    refine sub_eq_zero.1 ((ctG_range_subgroupGeneratorFamily h z).c (F := fun v => f v - ∑ j, r j * L.constCocycleFamily ζ j v) (β := 1) (c.sub (continuous_finsetSum _ fun j _ => continuous_const.mul (this j))) rfl (fun x a y b => ?_) (by rintro _ ⟨k, rfl⟩; exact sub_eq_zero.2 (s k)) v m)
    simp only [e x a y b, (L.constCocycleFamily_continuous_cocycle ζ _).2, L.constCoeffCharacter_eq_one_of_mem h z _ x a, mul_add, Finset.sum_add_distrib, one_mul, Pi.one_apply]; ring
  obtain ⟨r, s⟩ := (LinearMap.injective_iff_surjective (f := (of fun j k => L.constCocycleFamily ζ j (subgroupGeneratorFamily M o k)).vecMulLinear)).1 ((injective_iff_map_eq_zero _).2 fun r s =>
    eq_zero_of_sum_mul_eq_zero_on_subgroup h z (L.constCoeffCharacter ∘ ζ) (L.constCoeffCharacter 1) (L.lineCharacter_inj.comp i) (L.constCocycleFamily ζ) (fun j => by cases j <;> exact (L.constCocycleFamily_continuous_cocycle ζ _).2) (fun k => ⟨L.constCoeffCharacter_one _, 
      (congrArg (coeff _) ((L.val _ _).1.trans (if_neg k.2))).trans ((coeff_one _).trans (by simp)), fun j => ⟨(L.constCoeffCharacter_generator _ _).trans (if_neg k.2), fun l => 
      (congrArg constantCoeff ((L.val _ _).2 _)).trans ((apply_ite constantCoeff _ _ _).trans (by simp))⟩⟩) (L.constCocycleFamily_none_pow_ne_zero ζ) r fun v m => (t (f := 0) continuous_const (by simp) r (fun k => (congrFun s k).symm) v m).symm) (f ∘ subgroupGeneratorFamily M o)
  exact ⟨r, t c e r fun k => (congrFun s k).symm⟩
theorem LineCharacters.character_and_cocycle_order_two (ζ) : ctP V 2 (L.ch ζ) ∧ ∀ k, ctP V 2 (L.c ζ k) :=
  have u := coeffDegreeBelow_succ_of_invariant h.2.2.1 (H := 1) (σ := Unit) (fun _ _ _ => rfl) 0
  ⟨coeffDegreeBelow_succ_of_cocycle (a := 0) (a' := 0) (fun I => (L.con ζ I).1) u u fun x m => ⟨L.constCoeffCharacter_eq_one_of_mem h z ζ x m, by simp⟩, fun k => coeffDegreeBelow_succ_of_cocycle (a := L.c ζ k) (a' := 0) (fun I => (L.con ζ I).2 k) u u fun x m => ⟨L.constCoeffCharacter_eq_one_of_mem h z ζ x m, by simp [L.cocycleMul]⟩⟩
theorem LineCharacters.mem_operatorKernelSubmodule_of_biderivation (an : LogarithmConvergenceBounds₂) {ζ : ZMod p → rootsOfUnity p ℂ_[p]} (i : ζ.Injective) {w} (m : w ∈ L.W) (g : IsBoundedBiderivation (ev w)) :
    (∀ f, IsZeroExtendedHom V f → ev w f = 0) ∧ ∀ η, ⇑(L.ch η) ∈ evR X Unit (operatorKernelSubmodule g) ∧ ∀ k, (L.c η k · 0) ∈ operatorKernelSubmodule g := by
  have u := h.2.2.1
  have t {ζ} (j) : L.constCocycleFamily ζ j ∈ operatorKernelSubmodule g := ⟨by cases j; exacts [(L.character_and_cocycle_order_two h z _).1.mem an u _, ((L.character_and_cocycle_order_two h z _).2 _).mem an u _], m _ _ (L.constCocycleFamily_continuous_cocycle ζ j).1 (L.constCocycleFamily_continuous_cocycle ζ j).2⟩
  have l {f} (a : IsLocallyConstant f ∧ IsKilledByIteratedDifferences V 1 f) : f ∈ operatorKernelSubmodule g := ⟨mem_evS_of_unipotent an u a.2, (g.2.2.1 _ (mem_evS_of_unipotent an u a.2)).2.2.1 a.1⟩
  refine ⟨fun f a => ?_, fun η => ⟨character_mem_operatorKernelSubmodule (V := ⊤) an g isOpen_univ (fun f a => m 1 f a.1 fun x y => by rw [a.2.2 x trivial y trivial, show L.ch 1 x 0 = 1 from L.constCoeffCharacter_one x, one_mul])
    (L.continuous_ch₃ η) (by simp) (by simp) (by simp) (l (isLocallyConstant_and_degreeBelow_one_of_invariant (f := L.constCoeffCharacter η) u fun x a y => by rw [map_mul, L.constCoeffCharacter_eq_one_of_mem h z η x a, one_mul])), fun k => t (ζ := fun _ => η) (some (0, k))⟩⟩
  obtain ⟨r, s⟩ := L.additive_eq_sum_constCocycleFamily h z i a.1 a.2.2
  rw [show f = ctI V _ * ∑ j, r j • L.constCocycleFamily ζ j from funext fun x => by by_cases b : x ∈ V <;> simp [ctI, b, s, a.2.1, -Fintype.sum_option]]
  exact (operatorKernelSubmodule_mul_mem (l (indicator_isLocallyConstant_and_degreeBelow_one u)) (sum_mem fun j _ => (operatorKernelSubmodule g).smul_mem _ (t j))).2
end
theorem LineCharacters.weighted_cocycle_sum_eq_mul_character_sub_one (L : LineCharacters M o) (h : M.O1 V) (z : ∀ i ≠ .inl o, M.z i ∈ V) (an : LogarithmConvergenceBounds₂) {ε ζ l} {d : M.J o → X.Q → PS p Unit} (s : ∀ k, (∀ I, Continuous fun y => d k y I) ∧ (∀ i, d k (M.z i) = 0) ∧
    ∀ x y, d k (x * y) = d k x + L.ch (ε * ζ) x * d k y + L.c ε l x 0 • (L.ch ζ x * L.c ζ k y)) : (∀ k, d k ∈ seriesValuedFunctionSpace X Unit) ∧ ∀ w (g : IsBoundedBiderivation (ev w)), (∀ η, ⇑(L.ch η) ∈ evR X Unit (operatorKernelSubmodule g) ∧ ∀ k, (L.c η k · 0) ∈ operatorKernelSubmodule g) →
    ∀ k, ∃ β β', ∀ x, (L.ch ζ (M.z (.inl o)) - 1) * cf (ev w) (L.c ζ k) x = (L.ch ζ (M.z (.inl o)) - 1) * ∑ i, L.cocycleCoeffMatrix ζ w i k * L.c ζ i x + β * (L.ch ζ x - 1) ∧
      (L.ch (ε * ζ) (M.z (.inl o)) - 1) * ((L.ch ζ (M.z (.inl o)) - 1) * cf (ev w) (d k) x - (L.ch ζ (M.z (.inl o)) - 1) * ∑ i, L.cocycleCoeffMatrix ζ w i k * d i x - β * (C (L.c ε l x 0) * L.ch ζ x) -
        ∑ i : M.J o, ((L.ch ζ (M.z (.inl o)) - 1) * cf (ev w) (d k) (M.z i) - L.c ε l (M.z i) 0 • cf (ev w) (L.c ζ k) (M.z (.inl o))) * L.c (ε * ζ) i x) = β' * (L.ch (ε * ζ) x - 1) := by
  have u := h.2.2.1
  have a (k) : d k ∈ seriesValuedFunctionSpace X Unit := (coeffDegreeBelow_succ_of_cocycle (a := d k) (a' := fun x => L.c ε l x 0 • L.ch ζ x) (s k).1 (coeffDegreeBelow_succ_of_invariant u (H := 1) (fun _ _ _ => rfl) 1) ((L.character_and_cocycle_order_two h z ζ).2 k)
    fun x m => ⟨L.constCoeffCharacter_eq_one_of_mem h z (ε * ζ) x m, by simp [(s k).2.2]⟩).mem an u
  refine ⟨a, fun w g t k => ?_⟩
  have c := ((L.character_and_cocycle_order_two h z ζ).2 k).mem an u
  have e1 := L.cocycle_expansion_in_generator_values ζ (continuous_coeffwise_operator (ev_ev an w) c) (by simpa using coeffwise_operator_cocycle_eq an g c c (t ζ).1 (zero_mem _) (by simp [L.cocycleMul]))
  have e2 := coeffwise_operator_cocycle_eq (a := fun x => L.c ε l x 0 • L.ch ζ x) an g (a k) c (t (ε * ζ)).1 (fun I => operatorKernelSubmodule_mul_mem ((t ε).2 l) ((t ζ).1 I)) (by simp [(s k).2.2])
  have := continuous_coeffwise_operator (ev_ev an w) (a k)
  have := fun i => continuous_of_mem_seriesValuedFunctionSpace (a i)
  have := L.continuous_ch₃ ζ
  have : Continuous fun x => (C (L.c ε l x 0) : PS p Unit) := WithPiTopology.continuous_C.comp ((L.con ε 0).2 l)
  have e3 := L.cocycle_expansion_in_generator_values (ε * ζ) (F := fun x => (L.ch ζ (M.z (.inl o)) - 1) * cf (ev w) (d k) x - (L.ch ζ (M.z (.inl o)) - 1) * ∑ i, L.cocycleCoeffMatrix ζ w i k * d i x -
    cf (ev w) (L.c ζ k) (M.z (.inl o)) * (C (L.c ε l x 0) * L.ch ζ x)) (by fun_prop) fun x y => by
      have q := (L.constCocycleFamily_continuous_cocycle (fun _ => ε) (some (0, l))).2 x y
      simp only [LineCharacters.constCocycleFamily, Option.elim] at q
      simp only [e2, (s _).2.2, q, map_add, map_mul, mul_add, Finset.sum_add_distrib, smul_eq_C_mul, L.lineCharacter_mul_root, mul_left_comm (L.cocycleCoeffMatrix ζ w _ k), mul_assoc, ← Finset.mul_sum]
      simp only [LineCharacters.cocycleCoeffMatrix, of_apply]
      linear_combination C (L.c ε l x 0) * L.ch ζ x * e1 y
  refine ⟨_, _, fun x => ⟨e1 x, (mul_sub _ _ _).trans (sub_eq_iff_eq_add'.2 ((e3 x).trans (congrArg (_ * · + _) (Finset.sum_congr rfl fun i _ => ?_))))⟩⟩
  simp only [(s _).2.1, (L.val ζ i).1, if_neg i.2, smul_eq_C_mul, mul_zero, Finset.sum_const_zero]; ring
end ProPGrothendieck.SurfaceGroupOuterActions.K.E
