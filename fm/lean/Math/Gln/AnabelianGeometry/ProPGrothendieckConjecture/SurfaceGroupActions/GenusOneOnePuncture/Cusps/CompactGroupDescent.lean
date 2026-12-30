import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.Statements.Nodes
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.GoodReduction.FreeActionCyclic
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedSurfaceWeights.Double.OneRelatorUniversalProperty
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedSurfaceWeights.ActionOnDouble.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedSurfaceWeights.CuspGroups.ProcyclicSubgroups

noncomputable section
namespace ProPGrothendieck.SurfaceGroupOuterActions.K.E
open AbsoluteGrothendieck Multiplicative
section
variable {Q C : Type} [Group Q] [TopologicalSpace Q] [Field C] [TopologicalSpace C]
def isContinuousCharacterCocycle (ψ : Q →* C) (c : Q → C) : Prop := Continuous ψ ∧ Continuous c ∧ ∀ y z, c (y * z) = c y + ψ y * c z
variable {ψ ψ' : Q →* C} {c c' : Q → C} {y t x : Q}
theorem isContinuousCocycle_apply_one (h : isContinuousCharacterCocycle ψ c) : c 1 = 0 := by simpa using h.2.2 1 1
theorem isContinuousCocycle_apply_inv (h : isContinuousCharacterCocycle ψ c) (z) : c z⁻¹ = -(ψ z⁻¹ * c z) := by have := h.2.2 z⁻¹ z; rw [inv_mul_cancel, isContinuousCocycle_apply_one h] at this; linear_combination -this
omit [TopologicalSpace Q] [TopologicalSpace C] in
theorem commMonoidHom_map_conj (ψ : Q →* C) (t y : Q) : ψ (t * y * t⁻¹) = ψ y := by rw [map_mul, map_mul, mul_right_comm, ← map_mul, mul_inv_cancel, map_one, one_mul]
theorem isContinuousCocycle_mul_add_coboundary [IsTopologicalRing C] (h : isContinuousCharacterCocycle ψ c) (α β : C) : isContinuousCharacterCocycle ψ fun z => α * c z + β * (ψ z - 1) :=
  ⟨h.1, (continuous_const.mul h.2.1).add (continuous_const.mul (h.1.sub continuous_const)), fun y z => by simp only [h.2.2, map_mul]; ring⟩
theorem isContinuousCocycle_zero (h : Continuous ψ) : isContinuousCharacterCocycle ψ 0 := ⟨h, continuous_const, by simp⟩
variable [IsTopologicalGroup Q]
abbrev closedPairSubgroup (y t : Q) : Subgroup Q := (Subgroup.closure {y, t}).topologicalClosure
theorem closedPairSubgroup_le {S : Subgroup Q} (h : IsClosed (S : Set Q)) (a : y ∈ S) (b : t ∈ S) : closedPairSubgroup y t ≤ S :=
  Subgroup.topologicalClosure_minimal _ ((Subgroup.closure_le _).2 (Set.pair_subset a b)) h
variable [T2Space C]
theorem cocycle_eq_on_closedPairSubgroup (h : isContinuousCharacterCocycle ψ c) (h' : isContinuousCharacterCocycle ψ' c') (a : ψ y = ψ' y ∧ c y = c' y) (b : ψ t = ψ' t ∧ c t = c' t) {d} (m : d ∈ closedPairSubgroup y t) : ψ d = ψ' d ∧ c d = c' d :=
  closedPairSubgroup_le (S := ⟨⟨⟨{d | ψ d = ψ' d ∧ c d = c' d}, fun u v => ⟨by rw [map_mul, map_mul, u.1, v.1], by rw [h.2.2, h'.2.2, u.1, u.2, v.2]⟩⟩, by simp [isContinuousCocycle_apply_one h, isContinuousCocycle_apply_one h']⟩,
    fun {z} u => have e : ψ z⁻¹ = ψ' z⁻¹ := by rw [map_inv, map_inv, u.1]
      ⟨e, by rw [isContinuousCocycle_apply_inv h, isContinuousCocycle_apply_inv h', e, u.2]⟩⟩) ((isClosed_eq h.1 h'.1).inter (isClosed_eq h.2.1 h'.2.1)) a b m
theorem cocycle_eq_add_coboundary_two_generators [IsTopologicalRing C] (h : isContinuousCharacterCocycle ψ c) (h' : isContinuousCharacterCocycle ψ' c') (a : ψ y = ψ' y) (b : ψ t = ψ' t) (m : x ∈ closedPairSubgroup y t) (x1 : ψ x = 1) (cx : c x = 1) {w} (mw : w ∈ closedPairSubgroup y t) (nw : ψ w ≠ 1) :
    ∃ β, ∀ d ∈ closedPairSubgroup y t, c' d = c' x * c d + β * (ψ d - 1) := by
  have D : c y * (ψ t - 1) - c t * (ψ y - 1) ≠ 0 := fun D => by
    have u := (cocycle_eq_on_closedPairSubgroup (isContinuousCocycle_mul_add_coboundary h (ψ y - 1) (-c y)) (isContinuousCocycle_zero h.1) ⟨rfl, by simp; ring⟩ ⟨rfl, by simp; linear_combination -D⟩ m).2
    have v := (cocycle_eq_on_closedPairSubgroup (isContinuousCocycle_mul_add_coboundary h (ψ t - 1) (-c t)) (isContinuousCocycle_zero h.1) ⟨rfl, by simp; linear_combination D⟩ ⟨rfl, by simp; ring⟩ m).2
    simp [x1, cx, sub_eq_zero] at u v
    exact nw (cocycle_eq_on_closedPairSubgroup (isContinuousCocycle_zero h.1) (isContinuousCocycle_zero (ψ := 1) continuous_const) ⟨u, rfl⟩ ⟨v, rfl⟩ mw).1
  have k d (m : d ∈ closedPairSubgroup y t) := (cocycle_eq_on_closedPairSubgroup (isContinuousCocycle_mul_add_coboundary h ((c' y * (ψ t - 1) - c' t * (ψ y - 1)) / (c y * (ψ t - 1) - c t * (ψ y - 1))) ((c y * c' t - c t * c' y) / (c y * (ψ t - 1) - c t * (ψ y - 1)))) h'
    ⟨a, by linear_combination c' y * mul_inv_cancel₀ D⟩ ⟨b, by linear_combination c' t * mul_inv_cancel₀ D⟩ m).2
  exact ⟨_, fun d n => by rw [← k d n, ← k x m, x1, cx, sub_self, mul_zero, add_zero, mul_one]⟩
end
variable {p : ℕ} [Fact p.Prime] {Q : Type} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] {y t : Q}
theorem exists_continuous_dual_character_of_pair {a b : Fin 1 → Q} {x} (M : CuspedSurfaceGroupWeights.MarkSys p a b (x : Fin 1 → Q)) (g : closedPairSubgroup y t = ⊤) : ∃ l : Q →* Multiplicative ℤ_[p], Continuous l ∧ (l y).toAdd = 1 ∧ (l t).toAdd = 0 := by
  have L (α β : ℤ_[p]) : ∃ l : Q →* Multiplicative ℤ_[p], Continuous l ∧ (l (a 0)).toAdd = α ∧ (l (b 0)).toAdd = β := by
    obtain ⟨l, c, u, v, -⟩ := CuspedSurfaceGroupWeights.SurfaceGroupDouble.dbl_markLim p a b x M _ (CuspedSurfaceGroupWeights.ActionOnDouble.proP_multiplicative_padicInt p) (fun _ => ofAdd α) (fun _ => ofAdd β) 1 (by simp [CuspedSurfaceGroupWeights.rel])
    exact ⟨l, c, by simp [u], by simp [v]⟩
  obtain ⟨l, cl, la, lb⟩ := L 1 0
  obtain ⟨m, cm, ma, mb⟩ := L 0 1
  let F (α β : ℤ_[p]) : Q →* Multiplicative ℤ_[p] := .mk' (fun z => ofAdd (α * (l z).toAdd + β * (m z).toAdd)) fun u v => by rw [← ofAdd_add]; simp only [map_mul, toAdd_mul]; congr 1; ring
  have cF α β : Continuous (F α β) := continuous_ofAdd.comp ((continuous_const.mul (continuous_toAdd.comp cl)).add (continuous_const.mul (continuous_toAdd.comp cm)))
  let φ := PadicInt.toZModPow (p := p) 1
  have K α β (u : φ (α * (l y).toAdd + β * (m y).toAdd) = 0) (v : φ (α * (l t).toAdd + β * (m t).toAdd) = 0) : φ α = 0 ∧ φ β = 0 := by
    have k z : φ (α * (l z).toAdd + β * (m z).toAdd) = 0 := closedPairSubgroup_le (S := ((AddMonoidHom.toMultiplicative φ.toAddMonoidHom).comp (F α β)).ker)
      ((isClosed_singleton (x := (0 : ZMod (p ^ 1)))).preimage ((CurveFamilyReduction.continuous_padicInt_toZModPow p 1).comp (continuous_toAdd.comp (cF α β)))) u v (g ▸ Subgroup.mem_top z)
    exact ⟨by simpa [la, ma] using k (a 0), by simpa [lb, mb] using k (b 0)⟩
  have U : IsUnit ((m t).toAdd * (l y).toAdd + -(l t).toAdd * (m y).toAdd) := by
    by_contra n
    have n : φ ((m t).toAdd * (l y).toAdd + -(l t).toAdd * (m y).toAdd) = 0 := by
      rw [← RingHom.mem_ker, PadicInt.ker_toZModPow, pow_one, ← PadicInt.maximalIdeal_eq_span_p]; exact n
    have u := (K _ _ n (by rw [← map_zero φ]; congr 1; ring)).2
    have v := (K (-(m y).toAdd) (l y).toAdd (by rw [← map_zero φ]; congr 1; ring) (by rw [← n]; congr 1; ring)).2
    have : Fact (1 < p ^ 1) := ⟨by simpa using (Fact.out : p.Prime).one_lt⟩
    simpa using (K 1 0 (by simpa using v) (by simpa using u)).1
  obtain ⟨d, e⟩ := U.exists_left_inv
  exact ⟨F (d * (m t).toAdd) (d * -(l t).toAdd), cF _ _, by simp only [F, MonoidHom.mk'_apply, toAdd_ofAdd]; linear_combination e, by simp only [F, MonoidHom.mk'_apply, toAdd_ofAdd]; ring⟩
variable {ψ : Q →* ℂ_[p]} {c : Q → ℂ_[p]} {n : ℕ}
theorem torsion_character_comp_eq {a b : Fin 1 → Q} {x} (M : CuspedSurfaceGroupWeights.MarkSys p a b (x : Fin 1 → Q)) (g : closedPairSubgroup y t = ⊤) (h : Continuous ψ) (o : ∀ y, ψ y ^ p ^ n = 1) {e} (T : Tr p e) (z) : ψ (e z) = ψ z := by
  obtain ⟨l, cl, la, lb⟩ := exists_continuous_dual_character_of_pair M g
  obtain ⟨m, cm, ma, mb⟩ := exists_continuous_dual_character_of_pair (y := t) (t := y) M (by rw [← g, closedPairSubgroup, Set.pair_comm])
  have : Fact (1 < p) := ⟨(Fact.out : p.Prime).one_lt⟩
  let φ := PadicInt.toZModPow (p := p) n
  let F (y) (l : Q →* Multiplicative ℤ_[p]) : Q →* ℂ_[p] := ⟨⟨fun z => AddChar.zmodChar _ (o y) (φ (l z).toAdd), by simp⟩, by simp [AddChar.map_add_eq_mul]⟩
  have cF y (l : Q →* Multiplicative ℤ_[p]) (cl : Continuous l) : Continuous (F y l) := (continuous_of_discreteTopology (f := AddChar.zmodChar _ (o y))).comp ((CurveFamilyReduction.continuous_padicInt_toZModPow p n).comp (continuous_toAdd.comp cl))
  have o1 y : AddChar.zmodChar _ (o y) 1 = ψ y := by simpa using AddChar.zmodChar_apply' (o y) 1
  have k z : ψ z = (F y l * F t m) z := (cocycle_eq_on_closedPairSubgroup (isContinuousCocycle_zero h) (isContinuousCocycle_zero ((cF y l cl).mul (cF t m cm))) ⟨by simp [F, la, mb, o1], rfl⟩ ⟨by simp [F, lb, ma, o1], rfl⟩ (g ▸ Subgroup.mem_top z)).1
  rw [k, k]; simp [F, T l cl, T m cm]
theorem finite_prime_pow_roots_of_unity_padicComplex : {ω : ℂ_[p] | ω ^ p ^ n = 1}.Finite :=
  (Polynomial.nthRoots (p ^ n) (1 : ℂ_[p])).finite_toSet.subset fun _ h => (Polynomial.mem_nthRoots (pow_pos (Fact.out : p.Prime).pos n)).2 h
theorem finite_continuous_torsion_characters (g : closedPairSubgroup y t = ⊤) : {ψ : Q →* ℂ_[p] | Continuous ψ ∧ ∀ y, ψ y ^ p ^ n = 1}.Finite :=
  .of_injOn (f := fun ψ => (ψ y, ψ t)) (fun _ h => Set.mk_mem_prod (h.2 y) (h.2 t)) (fun _ u _ v e => MonoidHom.ext fun z =>
    (cocycle_eq_on_closedPairSubgroup (isContinuousCocycle_zero u.1) (isContinuousCocycle_zero v.1) ⟨congrArg Prod.fst e, rfl⟩ ⟨congrArg Prod.snd e, rfl⟩ (g ▸ Subgroup.mem_top z)).1) ((finite_prime_pow_roots_of_unity_padicComplex (n := n)).prod (finite_prime_pow_roots_of_unity_padicComplex (n := n)))
theorem continuous_linear_cocycle_mul (g : closedPairSubgroup y t = ⊤) (h : isContinuousCharacterCocycle ψ c) (o : ∀ y, ψ y ^ p ^ n = 1) (l : ℂ_[p] →ₗ[ℚ_[p]] ℚ_[p]) (w : ℂ_[p]) : Continuous fun z => l (c z * w) := by
  let W := Submodule.span ℚ_[p] (Set.image2 (· * ·) {ω : ℂ_[p] | ω ^ p ^ n = 1} {c y, c t})
  have : FiniteDimensional ℚ_[p] W := .span_of_finite _ (finite_prime_pow_roots_of_unity_padicComplex.image2 _ (Set.toFinite _))
  have k z : ∀ v, ψ v * c z ∈ W := closedPairSubgroup_le (S := ⟨⟨⟨{d | ∀ v, ψ v * c d ∈ W}, fun u v s => by rw [h.2.2, mul_add, ← mul_assoc, ← map_mul]; exact add_mem (u _) (v _)⟩, by simp [isContinuousCocycle_apply_one h]⟩,
    fun {z} u s => by rw [isContinuousCocycle_apply_inv h, mul_neg, ← mul_assoc, ← map_mul]; exact neg_mem (u _)⟩)
    (by show IsClosed {d | ∀ v, ψ v * c d ∈ W}; rw [Set.ofPred_forall]; exact isClosed_iInter fun v => W.closed_of_finiteDimensional.preimage (continuous_const.mul h.2.1))
    (fun v => Submodule.subset_span ⟨_, o v, _, by simp, rfl⟩) (fun v => Submodule.subset_span ⟨_, o v, _, by simp, rfl⟩) (g ▸ Subgroup.mem_top z)
  exact ((l ∘ₗ LinearMap.mulRight _ w).domRestrict W).continuous_of_finiteDimensional.comp (h.2.1.subtype_mk fun z => by simpa using k z 1)
theorem isOpen_fibre_of_pow_prime_pow_eq_one {E : Type} [TopologicalSpace E] {f : E → ℂ_[p]} (h : Continuous f) (o : ∀ e, f e ^ p ^ n = 1) (w) : IsOpen {e | f e = w} := by
  have := ((finite_prime_pow_roots_of_unity_padicComplex (p := p) (n := n)).subset (Set.sdiff_subset (t := {w}))).isClosed.preimage h
  convert this.isOpen_compl using 1; ext; simp [o]
omit [IsTopologicalGroup Q] in
theorem cocycle_comp_padicInt_hom (h : isContinuousCharacterCocycle ψ c) {u : Multiplicative ℤ_[p] →* Q} (cu : Continuous u) (x1 : ψ (u (ofAdd 1)) = 1) (cx : c (u (ofAdd 1)) = 1) (s) :
    ψ (u s) = 1 ∧ c (u s) = algebraMap ℚ_[p] _ s.toAdd := by
  have a s : ψ (u s) = 1 := by
    have := PadicInt.denseRange_natCast.equalizer (g := fun s => ψ (u (ofAdd s))) (h := fun _ => 1) (h.1.comp (cu.comp continuous_ofAdd)) continuous_const
      (funext fun k => show ψ (u (ofAdd (k : ℤ_[p]))) = 1 by rw [← nsmul_one, ofAdd_nsmul, map_pow, map_pow, x1, one_pow])
    exact congrFun this s.toAdd
  have : T2Space (Multiplicative ℂ_[p]) := inferInstanceAs (T2Space ℂ_[p])
  exact ⟨a s, CuspedSurfaceGroupWeights.CuspGroups₂.padicInt_hom_ext_one p (F := Multiplicative ℂ_[p]) (.mk' (fun s => ofAdd (c (u s))) fun r s => by simp [h.2.2, a, ofAdd_add]) (.mk' (fun s => ofAdd (algebraMap ℚ_[p] _ s.toAdd)) fun r s => by simp [ofAdd_add])
    (h.2.1.comp cu) ((continuous_algebraMap ℚ_[p] ℂ_[p]).comp continuous_subtype_val) (by simp [cx]) s⟩
theorem exists_section_continuous_descent {E Γ : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [Group Γ] [TopologicalSpace Γ] [T2Space Γ] {π : E →* Γ} (cπ : Continuous π) (sj : Function.Surjective π)
    (H : Subgroup E) (o : IsOpen (H : Set E)) (k : π.ker ≤ H) : ∃ (U : OpenSubgroup Γ) (r : Γ → E), (∀ e, π e ∈ U ↔ e ∈ H) ∧ (∀ s, π (r s) = s) ∧ ∀ f : E → ℚ_[p], Continuous f →
      (∀ e ∈ H, f (r (π e)) = f e) → Continuous fun s : U => f (r s) := by
  have m e : π e ∈ H.map π ↔ e ∈ H := by rw [← Subgroup.mem_comap, Subgroup.comap_map_eq_self k]
  refine ⟨⟨H.map π, ?_⟩, Function.surjInv sj, m, Function.surjInv_eq sj, fun f cf h => continuous_iff_isClosed.2 fun C cC => ?_⟩
  · rw [← (cπ.isClosedMap.isQuotientMap cπ sj).isOpen_preimage]; convert o using 1; exact Set.ext m
  · convert (cπ.isClosedMap _ ((H.isClosed_of_isOpen o).inter (cC.preimage cf))).preimage continuous_subtype_val using 1
    ext ⟨_, e, he, rfl⟩
    exact ⟨fun u => ⟨e, ⟨he, show f e ∈ C from h e he ▸ u⟩, rfl⟩, fun ⟨d, u, v⟩ => show f (Function.surjInv sj (π e)) ∈ C by rw [← show π d = π e from v, h d u.1]; exact u.2⟩
end ProPGrothendieck.SurfaceGroupOuterActions.K.E
