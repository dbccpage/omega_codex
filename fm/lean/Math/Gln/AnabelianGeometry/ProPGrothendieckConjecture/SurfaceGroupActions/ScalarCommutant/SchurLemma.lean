import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.FirstOrderBlockStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.UnipotentFunctions.OpenSubgroupsFree

noncomputable section
namespace ProPGrothendieck.SurfaceGroupOuterActions.K
open AbsoluteGrothendieck Matrix MvPowerSeries
open scoped Classical
variable {p : ℕ} [Fact p.Prime] {X : Fr p} {σ : Type} {V : Subgroup X.Q}
def ctG (V : Subgroup X.Q) (S : Set X.Q) : Prop := IsOpen (V : Set X.Q) ∧ S ⊆ V ∧ ∀ D : Submonoid X.Q, IsClosed (D : Set X.Q) → S ⊆ D → ∀ v ∈ V, v ∈ D
theorem ctG.z {S} (h : ctG V S) {R : Type} [Ring R] [TopologicalSpace R] [T2Space R] {F α β : X.Q → R} (c : Continuous F) (u : F 1 = 0)
    (e : ∀ x ∈ V, ∀ y ∈ V, F (x * y) = F x * α y + β x * F y) (s : ∀ x ∈ S, F x = 0) : ∀ v ∈ V, F v = 0 := fun v m =>
  (h.2.2 ⟨⟨{x | x ∈ V ∧ F x = 0}, fun {x y} a b => ⟨mul_mem a.1 b.1, by rw [e x a.1 y b.1, a.2, b.2]; simp⟩⟩, one_mem V, u⟩
    ((V.isClosed_of_isOpen h.1).inter (isClosed_eq c continuous_const)) (fun x a => ⟨h.2.1 a, s x a⟩) v m).2
theorem ctG.c {S} (h : ctG V S) {R : Type} [Ring R] [TopologicalSpace R] [T2Space R] {F β : X.Q → R} (c : Continuous F) (u : β 1 = 1)
    (e : ∀ x ∈ V, ∀ y ∈ V, F (x * y) = F x + β x * F y) (s : ∀ x ∈ S, F x = 0) : ∀ v ∈ V, F v = 0 :=
  h.z (α := 1) c (by simpa [u] using e 1 V.one_mem 1 V.one_mem) (by simpa using e) s
theorem ctG_top_range_marking (M : OnePunctureFrame X) : ctG ⊤ (Set.range M.z) := ⟨isOpen_univ, Set.subset_univ _, fun D c a v _ => mem_closed_submonoid_of_generators₂ X.pro X.fr D c (fun i => a ⟨M.e.symm i, by simp⟩) v⟩
theorem ctG_range_of_Fz (o : IsOpen (V : Set X.Q)) {y : σ → V} (f : IsFreeProPOn₄ p y) : ctG V (Set.range fun k => (y k).1) := ⟨o, by rintro _ ⟨k, rfl⟩; exact (y k).2, fun D c a v m =>
  have := OpenImageReduction.compactSpace_open_subgroup o
  mem_closed_submonoid_of_generators₂ (isFreeProPOn_open_subgroup X V o).1 f (D.comap V.subtype) (c.preimage continuous_subtype_val) (fun k => a ⟨k, rfl⟩) ⟨v, m⟩⟩
variable {M : OnePunctureFrame X} {o : Fin M.C.g}
variable (M o) in
def indexPrimeSubgroupGenerators : Option (ZMod p × M.J o) → X.Q
  | none => M.z (.inl o) ^ p
  | some (j, k) => M.z (.inl o) ^ j.val * M.z k * (M.z (.inl o) ^ j.val)⁻¹
theorem ctG_range_indexPrimeSubgroupGenerators (h : M.O1 V) (z : ∀ i ≠ .inl o, M.z i ∈ V) : ctG V (Set.range (indexPrimeSubgroupGenerators M o)) := by
  obtain ⟨n, i, u, -⟩ := h
  have P : p.Prime := Fact.out
  have s : Set.range (indexPrimeSubgroupGenerators M o) ⊆ V := by
    rintro _ ⟨_ | ⟨j, k⟩, rfl⟩
    exacts [by have := V.pow_index_mem (M.z (.inl o)); rwa [i] at this, n.conj_mem _ (z _ k.2) _]
  refine ⟨u, s, fun D c d v m => ?_⟩
  set a := M.z (.inl o)
  have t : (a : X.Q ⧸ V) ≠ 1 := fun t => P.one_lt.ne' (i ▸ Subgroup.index_eq_one.2 (top_le_iff.1 fun y _ => (ctG_top_range_marking M).2.2 V.toSubmonoid (V.isClosed_of_isOpen u) (by
    rintro _ ⟨j, rfl⟩
    exact if c : j = .inl o then c ▸ (QuotientGroup.eq_one_iff _).1 t else z j c) y trivial))
  have t := orderOf_eq_prime (p := p) ((QuotientGroup.eq_one_iff (a ^ p)).2 (s ⟨none, rfl⟩)) t
  obtain ⟨r, b, e⟩ := (ctG_top_range_marking M).2.2 ⟨⟨{x | ∀ j : Fin p, ∃ r : Fin p, a ^ j.1 * x * (a ^ r.1)⁻¹ ∈ D ⊓ V.toSubmonoid}, fun {x y} f g j => by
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
      · have : _ ∈ Set.range (indexPrimeSubgroupGenerators M o) := ⟨some (j.1, ⟨k, c⟩), rfl⟩
        rw [indexPrimeSubgroupGenerators, ZMod.val_cast_of_lt j.2] at this
        exact ⟨j, d this, s this⟩) v trivial ⟨0, P.pos⟩
  rw [pow_zero, one_mul] at b e
  have := Nat.eq_zero_of_dvd_of_lt (t.symm.dvd.trans <| orderOf_dvd_of_pow_eq_one ((QuotientGroup.eq_one_iff (a ^ r.1)).2 (inv_mem_iff.1 ((V.mul_mem_cancel_left m).1 e)))) r.2
  simpa [this] using b
theorem eq_zero_of_sum_mul_eq_zero_on_subgroup₂ (h : M.O1 V) (z : ∀ i ≠ .inl o, M.z i ∈ V) {R ι : Type} [CommRing R] [IsDomain R] [Fintype ι] (χ : ι → X.Q →* R) (ψ : X.Q →* R) (i : χ.Injective) (g : Option (ι × M.J o) → X.Q → R)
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
  · simpa [Fintype.sum_prod_type, a, n, indexPrimeSubgroupGenerators, -Function.comp_apply] using s _ ((ctG_range_indexPrimeSubgroupGenerators h z).2.1 ⟨none, rfl⟩)
  · exact a j k
theorem exists_substitution_coeff_eq_finite_sum [Finite σ] (a : σ → PowerSeries (PS p Unit)) (h : ∀ k, (a k).coeff 0 0 = 0) : ∃ φ : PS p σ →+* PowerSeries (PS p Unit), (∀ k, φ (.X k) = a k) ∧
    ∀ n I, ∃ (S : Finset (σ →₀ ℕ)) (r : _ → ℂ_[p]), ∀ f, (φ f).coeff n I = ∑ J ∈ S, r J * f J := by
  have u : HasSubst fun k => (optionEquivLeft Unit ℂ_[p]).symm (a k) := hasSubst_of_constantCoeff_zero fun k => by
    have := coeff_coeff_optionEquivLeft ((optionEquivLeft Unit ℂ_[p]).symm (a k)) 0 0
    rw [AlgEquiv.apply_symm_apply, show (0 : Unit →₀ ℕ).optionElim 0 = 0 by ext a; cases a <;> simp] at this
    exact this.symm.trans (h k)
  refine ⟨((optionEquivLeft Unit ℂ_[p]).toAlgHom.comp (substAlgHom u)).toRingHom, fun k => by simp [subst_X u], fun n I => ⟨(coeff_subst_finite u (fun _ => (1 : ℂ_[p])) (I.optionElim n)).toFinset, _, fun f =>
    (coeff_coeff_optionEquivLeft _ n I).trans (.trans ?_ (Finset.sum_congr rfl fun J _ => mul_comm (f J) (coeff (I.optionElim n) (J.prod fun s e => (optionEquivLeft Unit ℂ_[p]).symm (a s) ^ e))))⟩⟩
  refine (congrArg _ (congrFun (coe_substAlgHom u) f)).trans ((coeff_subst u _ _).trans ?_)
  exact finsum_eq_sum_of_support_subset _ fun J m => (Set.Finite.mem_toFinset _).2 (mul_ne_zero one_ne_zero (right_ne_zero_of_mul m))
theorem schur_intertwiner_eq_scalar (L : CharacterLine M o) (i : L.ProductsSpanMatrices) (n : L.HasNoIntertwiners) (ζ η) (Z) (h : ∀ w ∈ L.W, Z * L.A ζ w = L.A η w * Z) : ∃ s, Z = scalar _ s ∧ (ζ ≠ η → s = 0) := by
  have := Fin.nontrivial_iff_two_le.2 M.C.sf.1
  obtain ⟨o', u⟩ := exists_ne o
  let l : M.J o := ⟨.inl o', by simpa using u⟩
  have t (k : M.J o) := (i η).2 (single l k 1) fun a b c => single_apply_of_row_ne (by rintro rfl; simp [l] at c) _ _ _
  obtain rfl | e := eq_or_ne ζ η
  · refine ⟨Z l l, Matrix.ext fun k m => ?_, fun e => (e rfl).elim⟩
    obtain ⟨s, a, b⟩ := t k
    have := congrFun₂ (NonUnitalAlgebra.commute_of_mem_adjoin_of_forall_mem_commute (a := Z) b (by rintro _ ⟨w, c, rfl⟩; exact h w c)).eq l m
    apply mul_left_cancel₀ a
    obtain rfl | c := eq_or_ne k m
    · simpa [mul_comm] using this.symm
    · simpa [c, c.symm] using this.symm
  refine ⟨0, Matrix.ext fun k m => ?_, fun _ => rfl⟩
  obtain ⟨s, a, b⟩ := t k
  have : (s • single l k 1) * Z = 0 := by
    generalize s • single l k (1 : PS p Unit) = B at b
    induction b using NonUnitalAlgebra.adjoin_induction with
    | mem x c =>
      obtain ⟨w, c, rfl⟩ := c
      refine (h w c).symm.trans (Matrix.ext fun a b => mul_apply.trans (Finset.sum_eq_zero fun j _ => ?_))
      by_cases d : j.1 = .inr o
      · rw [(i ζ).1 w c _ _ d, mul_zero]
      · rw [n ζ η Z e (fun w c _ _ _ => by rw [h w c]) _ _ d, zero_mul]
    | add => simp [add_mul, *]
    | zero => simp
    | mul => simp [mul_assoc, *]
    | smul => simp [*]
  simpa [a] using congrFun₂ this l m
end ProPGrothendieck.SurfaceGroupOuterActions.K
