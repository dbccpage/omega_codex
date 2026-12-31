import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.SurfaceGroups.ReductionContinuity

noncomputable section
namespace ProPGrothendieck.SurfaceGroupOuterActions.A
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions
section
variable {p : ℕ} [Fact p.Prime] {V : Type} [Group V] [TopologicalSpace V] [IsTopologicalGroup V] [CompactSpace V] [T2Space V]
  [TotallyDisconnectedSpace V] {g : ℕ} {a b : Fin g → V} (l : Fin g ⊕ Fin g → V →* Multiplicative ℤ_[p]) (lc : ∀ i, Continuous (l i))
  (lz : ∀ i k, (l i (Sum.elim a b k)).toAdd = if i = k then 1 else 0)
include lc lz
omit [IsTopologicalGroup V] [T2Space V] [TotallyDisconnectedSpace V] in
theorem exists_coordinates_eq (x : Fin g ⊕ Fin g → ℤ_[p]) : ∃ q, ∀ i, (l i q).toAdd = x i := by
  classical
  let Φ : V → (Fin g ⊕ Fin g → ℤ_[p]) := fun q i => (l i q).toAdd
  have Φc : Continuous Φ := continuous_pi fun i => continuous_toAdd.comp (lc i)
  have Sc : IsClosed (Set.range Φ) := (isCompact_range Φc).isClosed
  have Sa : ∀ u ∈ Set.range Φ, ∀ v ∈ Set.range Φ, u + v ∈ Set.range Φ := by
    rintro _ ⟨q, rfl⟩ _ ⟨q', rfl⟩
    exact ⟨q * q', funext fun i => by simp [Φ]⟩
  have Se : ∀ k, Φ (Sum.elim a b k) = Pi.single k 1 := fun k => funext fun i => by simp [Φ, lz, Pi.single_apply]
  have St : ∀ k (t : ℤ_[p]), ∀ u ∈ Set.range Φ, u + t • Pi.single k 1 ∈ Set.range Φ := by
    intro k t
    have hA : IsClosed {t : ℤ_[p] | ∀ u ∈ Set.range Φ, u + t • Pi.single k 1 ∈ Set.range Φ} := by
      simp only [Set.ofPred_forall]
      exact isClosed_iInter fun u => isClosed_iInter fun _ => Sc.preimage (continuous_const.add (continuous_id.smul continuous_const))
    have hN : ∀ n : ℕ, (n : ℤ_[p]) ∈ {t : ℤ_[p] | ∀ u ∈ Set.range Φ, u + t • Pi.single k 1 ∈ Set.range Φ} := by
      intro n
      induction n with
      | zero => intro u hu; simpa using hu
      | succ n ih =>
        intro u hu
        have := Sa _ (ih u hu) _ ⟨_, Se k⟩
        rwa [Nat.cast_succ, add_smul, one_smul, ← add_assoc]
    have := hA.closure_subset_iff.2 (Set.range_subset_iff.2 hN)
    rw [PadicInt.denseRange_natCast.closure_range] at this
    exact this (Set.mem_univ t)
  have key : ∀ s : Finset (Fin g ⊕ Fin g), (fun i => if i ∈ s then x i else 0) ∈ Set.range Φ := by
    intro s
    refine Finset.induction_on s ⟨1, funext fun i => by simp [Φ]⟩ ?_
    intro k s hk ih
    convert St k (x k) _ ih using 1
    funext i
    by_cases e : i = k
    · subst e; simp [hk]
    · simp [e]
  obtain ⟨q, hq⟩ := key Finset.univ
  exact ⟨q, fun i => by simpa using congrFun hq i⟩
theorem hom_eq_sum_coordinates_mul (hP : ProP p V) (h : IsProPSurfaceGroup p a b) (f : V →* Multiplicative ℤ_[p]) (hf : Continuous f) (q : V) :
    (f q).toAdd = ∑ i, (l i q).toAdd * (f (Sum.elim a b i)).toAdd := by
  refine additive_ext_generators hP h (f := fun q => (f q).toAdd) (f' := fun q => ∑ i, (l i q).toAdd * (f (Sum.elim a b i)).toAdd) (continuous_toAdd.comp hf)
    (continuous_finsetSum _ fun i _ => (continuous_toAdd.comp (lc i)).mul continuous_const) (fun x y => by simp)
    (fun x y => by simp [add_mul, Finset.sum_add_distrib]) (fun k => ?_) q
  show _ = ∑ i, _
  rw [Finset.sum_eq_single k (fun i _ hi => by rw [lz, if_neg hi, zero_mul]) (by simp), lz, if_pos rfl, one_mul]
omit lc lz [IsTopologicalGroup V] [CompactSpace V] [T2Space V] [TotallyDisconnectedSpace V] in
theorem polynomial_two_of_additive {F : V → ℂ_[p]} (hc : Continuous F) (ma : ∀ x y, F (x * y) = F x + F y) : M.IsPolynomialOfDegreeLt 2 F := by
  refine ⟨hc, fun u hu => ?_⟩
  obtain ⟨x, y, rfl⟩ : ∃ x y, u = [x, y] := by
    rcases u with _ | ⟨x, _ | ⟨y, _ | ⟨_, _⟩⟩⟩ <;> simp at hu
    exact ⟨x, y, rfl⟩
  funext w
  simp only [IteratedDifference₂, ma, Pi.zero_apply]
  abel
theorem pv_two_iff_eq_sum_smul_generators (hP : ProP p V) (h : IsProPSurfaceGroup p a b) (f : V → ℂ_[p]) :
    M.IsPolynomialOfDegreeLt 2 f ∧ f 1 = 0 ↔ ∀ q, f q = ∑ i, ((l i q).toAdd : ℚ_[p]) • f (Sum.elim a b i) := by
  have c' : Continuous fun q => ∑ i, ((l i q).toAdd : ℚ_[p]) • f (Sum.elim a b i) :=
    continuous_finsetSum _ fun i _ => (continuous_subtype_val.comp (continuous_toAdd.comp (lc i))).smul continuous_const
  have m' : ∀ x y, (fun q => ∑ i, ((l i q).toAdd : ℚ_[p]) • f (Sum.elim a b i)) (x * y) =
      (fun q => ∑ i, ((l i q).toAdd : ℚ_[p]) • f (Sum.elim a b i)) x + (fun q => ∑ i, ((l i q).toAdd : ℚ_[p]) • f (Sum.elim a b i)) y :=
    fun x y => by simp [add_smul, Finset.sum_add_distrib]
  constructor
  · rintro ⟨⟨fc, fd⟩, f1⟩
    have fa : ∀ x y, f (x * y) = f x + f y := fun x y => by
      have := congrFun (fd [y, x] rfl) 1
      simp only [IteratedDifference₂, mul_one, f1, Pi.zero_apply] at this
      linear_combination this
    refine additive_ext_generators hP h fc c' fa m' fun k => ?_
    show _ = ∑ i, _
    rw [Finset.sum_eq_single k (fun i _ hi => by rw [lz, if_neg hi, PadicInt.coe_zero, zero_smul]) (by simp), lz, if_pos rfl,
      PadicInt.coe_one, one_smul]
  · intro hq
    rw [show f = _ from funext hq]
    exact ⟨polynomial_two_of_additive c' m', by simp⟩
end
end ProPGrothendieck.SurfaceGroupOuterActions.A
