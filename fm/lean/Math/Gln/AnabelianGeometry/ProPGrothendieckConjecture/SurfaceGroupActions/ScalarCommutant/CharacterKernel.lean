import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.ScalarCommutant.Locality
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.ScalarCommutant.SchurLemma

noncomputable section
namespace ProPGrothendieck.SurfaceGroupOuterActions.K
open AbsoluteGrothendieck Matrix MvPowerSeries
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open ProPGrothendieck.SurfaceGroupOuterActions.M (cf)
open scoped Classical MvPowerSeries.WithPiTopology
variable {p : ℕ} [Fact p.Prime] {X : Fr p} {V : Subgroup X.Q} {M : OnePunctureFrame X} {o : Fin M.C.g} (L : CharacterLine M o)
def CharacterLine.ctθ (ζ : rootsOfUnity p ℂ_[p]) : X.Q →* ℂ_[p] := constantCoeff.toMonoidHom.comp (L.ch ζ)
theorem CharacterLine.continuous_rootOfUnity_seriesCharacter (ζ) : Continuous (L.ch ζ) := continuous_pi fun I => (L.con ζ I).1
theorem CharacterLine.continuous_line_cocycle (ζ k) : Continuous (L.c ζ k) := continuous_pi fun I => (L.con ζ I).2 k
theorem CharacterLine.continuous_rootOfUnity_character (ζ) : Continuous (L.ctθ ζ) := (L.con ζ 0).1
theorem CharacterLine.rootOfUnity_character_generator (ζ i) : L.ctθ ζ (M.z i) = if i = .inl o then (ζ.1 : ℂ_[p]) else 1 := by
  change constantCoeff (L.ch ζ _) = _
  rw [(L.val ζ i).1]; split_ifs <;> simp
theorem CharacterLine.line_character_mul_root (ε ζ x) : L.ch (ε * ζ) x = C (L.ctθ ε x) * L.ch ζ x := sub_eq_zero.1 ((ctG_top_range_marking M).z (F := fun x => L.ch (ε * ζ) x - C (L.ctθ ε x) * L.ch ζ x) (α := fun x => C (L.ctθ ε x) * L.ch ζ x) (β := L.ch (ε * ζ))
  ((L.continuous_rootOfUnity_seriesCharacter _).sub ((WithPiTopology.continuous_C.comp (L.continuous_rootOfUnity_character ε)).mul (L.continuous_rootOfUnity_seriesCharacter _))) (by simp) (fun x _ y _ => by simp only [map_mul]; ring) (by
    rintro _ ⟨i, rfl⟩
    simp only [L.rootOfUnity_character_generator, (L.val _ i).1]; split_ifs <;> simp [smul_eq_C_mul, mul_assoc, mul_add]) x trivial)
theorem CharacterLine.rootOfUnity_character_eq_one_of_generators {S} (h : ctG V S) (ζ) (s : ∀ x ∈ S, L.ctθ ζ x = 1) (v) (m : v ∈ V) : L.ctθ ζ v = 1 := sub_eq_zero.1 (h.c (F := fun x => L.ctθ ζ x - 1) (β := L.ctθ ζ)
  ((L.continuous_rootOfUnity_character ζ).sub continuous_const) (map_one _) (fun x _ y _ => by simp only [map_mul]; ring) (fun x a => sub_eq_zero.2 (s x a)) v m)
theorem CharacterLine.rootOfUnity_character_one (x) : L.ctθ 1 x = 1 := L.rootOfUnity_character_eq_one_of_generators (ctG_top_range_marking M) 1 (by rintro _ ⟨i, rfl⟩; simp [L.rootOfUnity_character_generator, -Function.comp_apply]) x trivial
theorem CharacterLine.commutant_a (ζ) : coeff (.single () 1) (L.ch ζ (M.z (.inl o))) = ζ.1 := by
  rw [(L.val ζ _).1, if_pos rfl, map_smul, map_add, coeff_index_single_self_X]; simp [coeff_one]
theorem CharacterLine.line_character_generator_sub_one_ne_zero (ζ) : L.ch ζ (M.z (.inl o)) - 1 ≠ 0 := fun e => ζ.1.ne_zero (by rw [← L.commutant_a, sub_eq_zero.1 e]; simp [coeff_one])
theorem CharacterLine.cocycle_expansion_mul_character_sub_one (ζ) {F : X.Q → PS p Unit} (c : Continuous F) (e : ∀ x y, F (x * y) = F x + L.ch ζ x * F y) (x) :
    (L.ch ζ (M.z (.inl o)) - 1) * F x = (L.ch ζ (M.z (.inl o)) - 1) * ∑ i : M.J o, F (M.z i) * L.c ζ i x + F (M.z (.inl o)) * (L.ch ζ x - 1) := by
  have := L.continuous_rootOfUnity_seriesCharacter ζ
  have := L.continuous_line_cocycle ζ
  refine sub_eq_zero.1 ((ctG_top_range_marking M).c (F := fun x => _ * F x - (_ * ∑ i : M.J o, F (M.z i) * L.c ζ i x + F (M.z (.inl o)) * (L.ch ζ x - 1))) (β := L.ch ζ) (by fun_prop) (map_one _) (fun x _ y _ => ?_) ?_ x trivial)
  · simp only [e, L.cocycleIdentity₂, map_mul, mul_add, Finset.sum_add_distrib, mul_left_comm _ (L.ch ζ x), ← Finset.mul_sum]; ring
  rintro _ ⟨i, rfl⟩
  by_cases u : i = .inl o
  · subst u; simp [(L.val ζ _).2, (Subtype.prop (_ : M.J o)).symm, mul_comm, -Function.comp_apply]
  · lift i to M.J o using u
    simp [(L.val ζ i).2, (L.val ζ i).1, i.2, Subtype.val_inj, -Function.comp_apply]
def CharacterLine.twistedCocycleFamily (ζ : ZMod p → rootsOfUnity p ℂ_[p]) : Option (ZMod p × M.J o) → X.F
  | none => fun x => L.ch 1 x (.single () 1)
  | some (j, k) => fun x => L.c (ζ j) k x 0
theorem CharacterLine.twistedCocycleFamily_cocycle (ζ j) : Continuous (L.twistedCocycleFamily ζ j) ∧ ∀ x y, L.twistedCocycleFamily ζ j (x * y) = L.twistedCocycleFamily ζ j x + L.ctθ (j.elim 1 (ζ ·.1)) x * L.twistedCocycleFamily ζ j y := by
  rcases j with _ | ⟨j, k⟩
  · refine ⟨(L.con _ _).1, fun x y => ?_⟩
    have := L.rootOfUnity_character_one x
    have := L.rootOfUnity_character_one y
    simp only [CharacterLine.twistedCocycleFamily, map_mul]
    refine (PowerSeries.coeff_mul 1 _ _).trans ?_
    rw [Finset.Nat.antidiagonal_succ]
    simp only [Finset.Nat.antidiagonal_zero, Finset.map_singleton, Finset.sum_cons, Finset.sum_singleton]
    change L.ch 1 x (.single () 0) * L.ch 1 y _ + L.ch 1 x _ * L.ch 1 y (.single () 0) = _
    rw [Finsupp.single_zero, show L.ch 1 y 0 = 1 from this, add_comm, mul_one]; rfl
  · exact ⟨(L.con _ _).2 _, fun x y => (congrArg constantCoeff (L.cocycleIdentity₂ _ k x y)).trans (by rw [map_add, map_mul]; rfl)⟩
theorem CharacterLine.twistedCocycleFamily_none_pow_ne_zero (ζ) : L.twistedCocycleFamily ζ none (M.z (.inl o) ^ p) ≠ 0 := by
  have : ∀ n : ℕ, L.twistedCocycleFamily ζ none (M.z (.inl o) ^ n) = n := fun n => by
    induction n with
    | zero => simpa using (L.twistedCocycleFamily_cocycle ζ none).2 1 1
    | succ n i => rw [pow_succ, (L.twistedCocycleFamily_cocycle ζ none).2, i, Option.elim, L.rootOfUnity_character_one, show L.twistedCocycleFamily ζ none _ = _ from L.commutant_a 1]; simp
  rw [this]; exact Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
theorem CharacterLine.root_character_injective : Function.Injective L.ctθ := fun ζ η e => Subtype.ext (Units.ext (by simpa [L.rootOfUnity_character_generator, -Function.comp_apply] using DFunLike.congr_fun e (M.z (.inl o))))
variable (h : M.O1 V) (z : ∀ i ≠ .inl o, M.z i ∈ V)
include h z
theorem CharacterLine.rootOfUnity_character_trivial_on_subgroup (ζ) : ∀ v ∈ V, L.ctθ ζ v = 1 := L.rootOfUnity_character_eq_one_of_generators (ctG_range_indexPrimeSubgroupGenerators h z) ζ (by
  rintro _ ⟨_ | ⟨j, k⟩, rfl⟩
  · simpa [indexPrimeSubgroupGenerators, L.rootOfUnity_character_generator, -Function.comp_apply] using (mem_rootsOfUnity' _ _).1 ζ.2
  · rw [indexPrimeSubgroupGenerators, map_mul, map_mul, L.rootOfUnity_character_generator, if_neg k.2, mul_one, ← map_mul, mul_inv_cancel, map_one])
theorem CharacterLine.line_character_eq_one_root_of_mem (ζ v) (m : v ∈ V) : L.ch ζ v = L.ch 1 v := by simpa [L.rootOfUnity_character_trivial_on_subgroup h z ζ v m] using L.line_character_mul_root ζ 1 v
theorem CharacterLine.exists_eq_sum_twistedCocycleFamily {ζ : ZMod p → rootsOfUnity p ℂ_[p]} (i : ζ.Injective) {f : X.F} (c : Continuous f) (e : ∀ x ∈ V, ∀ y ∈ V, f (x * y) = f x + f y) : ∃ r : _ → ℂ_[p], ∀ v ∈ V, f v = ∑ j, r j * L.twistedCocycleFamily ζ j v := by
  have t {f : X.F} (c : Continuous f) (e : ∀ x ∈ V, ∀ y ∈ V, f (x * y) = f x + f y) (r : _ → ℂ_[p]) (s : ∀ k, f (indexPrimeSubgroupGenerators M o k) = ∑ j, r j * L.twistedCocycleFamily ζ j (indexPrimeSubgroupGenerators M o k)) (v) (m : v ∈ V) : f v = ∑ j, r j * L.twistedCocycleFamily ζ j v := by
    have := fun j => (L.twistedCocycleFamily_cocycle ζ j).1
    refine sub_eq_zero.1 ((ctG_range_indexPrimeSubgroupGenerators h z).c (F := fun v => f v - ∑ j, r j * L.twistedCocycleFamily ζ j v) (β := 1) (c.sub (continuous_finsetSum _ fun j _ => continuous_const.mul (this j))) rfl (fun x a y b => ?_) (by rintro _ ⟨k, rfl⟩; exact sub_eq_zero.2 (s k)) v m)
    simp only [e x a y b, (L.twistedCocycleFamily_cocycle ζ _).2, L.rootOfUnity_character_trivial_on_subgroup h z _ x a, mul_add, Finset.sum_add_distrib, one_mul, Pi.one_apply]; ring
  obtain ⟨r, s⟩ := (LinearMap.injective_iff_surjective (f := (of fun j k => L.twistedCocycleFamily ζ j (indexPrimeSubgroupGenerators M o k)).vecMulLinear)).1 ((injective_iff_map_eq_zero _).2 fun r s =>
    eq_zero_of_sum_mul_eq_zero_on_subgroup₂ h z (L.ctθ ∘ ζ) (L.ctθ 1) (L.root_character_injective.comp i) (L.twistedCocycleFamily ζ) (fun j => by cases j <;> exact (L.twistedCocycleFamily_cocycle ζ _).2) (fun k => ⟨L.rootOfUnity_character_one _, 
      (congrArg (coeff _) ((L.val _ _).1.trans (if_neg k.2))).trans ((coeff_one _).trans (by simp)), fun j => ⟨(L.rootOfUnity_character_generator _ _).trans (if_neg k.2), fun l => 
      (congrArg constantCoeff ((L.val _ _).2 _)).trans ((apply_ite constantCoeff _ _ _).trans (by simp))⟩⟩) (L.twistedCocycleFamily_none_pow_ne_zero ζ) r fun v m => (t (f := 0) continuous_const (by simp) r (fun k => (congrFun s k).symm) v m).symm) (f ∘ indexPrimeSubgroupGenerators M o)
  exact ⟨r, t c e r fun k => (congrFun s k).symm⟩
theorem CharacterLine.coeffDegreeBelow_two_character_and_cocycle (ζ) : ctP V 2 (L.ch ζ) ∧ ∀ k, ctP V 2 (L.c ζ k) :=
  have u := coeffDegreeBelow_succ_of_invariant h.2.2.1 (H := 1) (σ := Unit) (fun _ _ _ => rfl) 0
  ⟨coeffDegreeBelow_succ_of_cocycle (a := 0) (a' := 0) (fun I => (L.con ζ I).1) u u fun x m => ⟨L.rootOfUnity_character_trivial_on_subgroup h z ζ x m, by simp⟩, fun k => coeffDegreeBelow_succ_of_cocycle (a := L.c ζ k) (a' := 0) (fun I => (L.con ζ I).2 k) u u fun x m => ⟨L.rootOfUnity_character_trivial_on_subgroup h z ζ x m, by simp [L.cocycleIdentity₂]⟩⟩
theorem CharacterLine.word_kills_hom_and_mem_operatorKernel (an : LogarithmConvergenceBounds₂) {ζ : ZMod p → rootsOfUnity p ℂ_[p]} (i : ζ.Injective) {w} (m : w ∈ L.W) (g : IsBoundedBiderivation (ev w)) :
    (∀ f, IsZeroExtendedHom V f → ev w f = 0) ∧ ∀ η, ⇑(L.ch η) ∈ evR X Unit (operatorKernelSubmodule g) ∧ ∀ k, (L.c η k · 0) ∈ operatorKernelSubmodule g := by
  have u := h.2.2.1
  have t {ζ} (j) : L.twistedCocycleFamily ζ j ∈ operatorKernelSubmodule g := ⟨by cases j; exacts [(L.coeffDegreeBelow_two_character_and_cocycle h z _).1.mem an u _, ((L.coeffDegreeBelow_two_character_and_cocycle h z _).2 _).mem an u _], m _ _ (L.twistedCocycleFamily_cocycle ζ j).1 (L.twistedCocycleFamily_cocycle ζ j).2⟩
  have l {f} (a : IsLocallyConstant f ∧ IsKilledByIteratedDifferences V 1 f) : f ∈ operatorKernelSubmodule g := ⟨mem_evS_of_unipotent an u a.2, (g.2.2.1 _ (mem_evS_of_unipotent an u a.2)).2.2.1 a.1⟩
  refine ⟨fun f a => ?_, fun η => ⟨character_mem_operatorKernelSubmodule (V := ⊤) an g isOpen_univ (fun f a => m 1 f a.1 fun x y => by rw [a.2.2 x trivial y trivial, show L.ch 1 x 0 = 1 from L.rootOfUnity_character_one x, one_mul])
    (L.continuous_rootOfUnity_seriesCharacter η) (by simp) (by simp) (by simp) (l (isLocallyConstant_and_degreeBelow_one_of_invariant (f := L.ctθ η) u fun x a y => by rw [map_mul, L.rootOfUnity_character_trivial_on_subgroup h z η x a, one_mul])), fun k => t (ζ := fun _ => η) (some (0, k))⟩⟩
  obtain ⟨r, s⟩ := L.exists_eq_sum_twistedCocycleFamily h z i a.1 a.2.2
  rw [show f = ctI V _ * ∑ j, r j • L.twistedCocycleFamily ζ j from funext fun x => by by_cases b : x ∈ V <;> simp [ctI, b, s, a.2.1, -Fintype.sum_option]]
  exact (operatorKernelSubmodule_mul_mem (l (indicator_isLocallyConstant_and_degreeBelow_one u)) (sum_mem fun j _ => (operatorKernelSubmodule g).smul_mem _ (t j))).2
end ProPGrothendieck.SurfaceGroupOuterActions.K
