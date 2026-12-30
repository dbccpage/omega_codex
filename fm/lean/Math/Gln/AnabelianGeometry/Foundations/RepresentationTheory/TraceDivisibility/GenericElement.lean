import Gln.AnabelianGeometry.Foundations.RepresentationTheory.TraceDivisibility.TwistRepresentatives
import Gln.AnabelianGeometry.Foundations.LinearAlgebra.Traces.PowerSumsOfRoots
noncomputable section
open Classical
namespace PadicSections.G.FunctionFieldLanglands.TraceDivisibilityCharacters.KOfE
open KOfA KOfC
variable {p : ℕ} [Fact p.Prime] {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {dg : (n : ℕ+) → G →* Multiplicative (ZMod n)} {χ : (PadicAlgCl p)ˣ → G →* (PadicAlgCl p)ˣ}

theorem lim (f f' : G → PadicAlgCl p) (hf : Continuous f) (hf' : Continuous f') (E : IntermediateField ℚ_[p] (PadicAlgCl p))
    (hE : FiniteDimensional ℚ_[p] E) (r : ℕ) {D : Set G} (hD : Dense D)
    (h : ∀ g ∈ D, ∃ A : Multiset (PadicAlgCl p), A.card ≤ r ∧ (∀ y ∈ A, y ∈ E ∧ ‖y‖ = 1) ∧
      ∀ j, 1 ≤ j → f (g ^ j) * (A.map (· ^ j)).sum = f' (g ^ j)) (g : G) :
    ∃ A : Multiset (PadicAlgCl p)ˣ, ∀ j, 1 ≤ j → f (g ^ j) * (A.map fun x => x.1 ^ j).sum = f' (g ^ j) := by
  obtain ⟨y, -, hy⟩ := proj (isCompact_univ_pi fun _ : Fin r => cpt E hE)
    (P := fun g y => ∀ j, 1 ≤ j → f (g ^ j) * ∑ k, y k ^ j = f' (g ^ j)) (by
      simp only [Set.ofPred_forall]
      exact isClosed_iInter fun j => isClosed_iInter fun _ => isClosed_eq (by fun_prop) (by fun_prop)) hD (fun g hg => by
      obtain ⟨⟨l⟩, h1, h2, h3⟩ := h g hg
      refine ⟨fun k => l.getD k 0, fun k _ => ?_, fun j hj => ?_⟩
      · by_cases hk : k.1 < l.length
        · simp only [List.getD_eq_getElem _ _ hk]
          have := h2 l[k.1] (by simp)
          exact ⟨this.1, this.2.le⟩
        · simp only [List.getD_eq_default _ _ (not_lt.mp hk)]
          exact ⟨zero_mem _, by simp⟩
      · rw [TracePowRoots.sum_getD j hj l r h1]; exact h3 j hj) g
  refine ⟨(Finset.univ.filter fun k => y k ≠ 0).val.map fun k => if h : y k ≠ 0 then Units.mk0 _ h else 1, fun j hj => ?_⟩
  rw [← hy j hj, Multiset.map_map]
  congr 1
  change ∑ k ∈ _, _ = _
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases h : y k = 0 <;> simp [h, show j ≠ 0 by omega]

theorem cnt {A : Type} [Group A] (s : Set A) (hs : s.Finite) : Countable (Subgroup.closure s) := by
  have := hs.to_subtype
  rw [FreeGroup.closure_eq_range]
  exact (MonoidHom.rangeRestrict_surjective _).countable

theorem nrm (T : Finset (PadicAlgCl p)ˣ) (hT : ∀ u ∈ T, ‖u.1‖ = 1) (u : Subgroup.closure (T : Set (PadicAlgCl p)ˣ)) : ‖u.1.1‖ = 1 := by
  obtain ⟨u, hu⟩ := u
  induction hu using Subgroup.closure_induction with
  | mem x hx => exact hT x hx
  | one => simp
  | mul x y _ _ a b => simp_all
  | inv x _ a => simp_all

omit [IsTopologicalGroup G] in
theorem generic [CompactSpace G] (h1 : K1) (hχ : IsChi dg χ) (T : Finset (PadicAlgCl p)ˣ) (hT : ∀ u ∈ T, ‖u.1‖ = 1)
    (z : G) (n : ℕ) (hn : 1 ≤ n) (hz : HasProfiniteDegree dg z n) (W : Set G) (hW : IsClosed W) (hzW : ∀ k : ℕ, z ^ k ∈ W) :
    ∃ d, 1 ≤ d ∧ (∀ u : Subgroup.closure (T : Set (PadicAlgCl p)ˣ), IsOfFinOrder u → u ^ d = 1) ∧
      ∀ (g : G) (L : Set (PadicAlgCl p)ˣ), L.Finite → ∃ h ∈ W, ∀ u : Subgroup.closure (T : Set (PadicAlgCl p)ˣ),
      (IsOfFinOrder u → χ u h = 1) ∧ (χ u (g * h) ∈ Subgroup.closure L → IsOfFinOrder u) := by
  obtain ⟨-, d, e, hd, he⟩ := h1 p T hT
  refine ⟨d, hd, fun u => (he u).2.2.2.1, fun g L hL => ?_⟩
  have hk : ∀ u (k : ℕ), e u k = (u.1 ^ d) ^ k := fun u k => by
    induction k with
    | zero =>
      have := (he u).2.1 0 0
      rw [add_zero, left_eq_mul] at this
      simpa using this
    | succ k ih => rw [Nat.cast_succ, (he u).2.1, ih, (he u).2.2.1, pow_succ]
  have := cnt _ T.finite_toSet
  have := cnt _ hL
  have := unc (p := p)
  have hb : (⋃ (u : Subgroup.closure (T : Set (PadicAlgCl p)ˣ)) (l : Subgroup.closure L),
      {t | ¬ IsOfFinOrder u ∧ χ u g * e (u ^ n) t = l}).Countable :=
    Set.countable_iUnion fun u => Set.countable_iUnion fun l => Set.Subsingleton.countable fun s hs t ht =>
      (he (u ^ n)).2.2.2.2 (fun h => hs.1 (h.of_pow (by omega))) (mul_left_cancel (hs.2.trans ht.2.symm))
  obtain ⟨t, ht⟩ := (Set.ne_univ_iff_exists_notMem _).mp (ne_of_apply_ne Set.Countable fun h => Set.not_countable_univ (h.mp hb))
  obtain ⟨h, hw, hh⟩ := proj hW.isCompact
    (P := fun (t : ℤ_[p]) h => ∀ u : Subgroup.closure (T : Set (PadicAlgCl p)ˣ), (χ u h).1 = (e (u ^ n) t).1) (by
      simp only [Set.ofPred_forall]
      exact isClosed_iInter fun u => isClosed_eq ((hχ.mem _ (nrm T hT u)).1.comp continuous_snd) ((he _).1.comp continuous_fst))
    PadicInt.denseRange_natCast (by
      rintro _ ⟨k, rfl⟩
      refine ⟨z ^ (d * k), hzW _, fun u => ?_⟩
      rw [hk, hχ.deg _ (nrm T hT u) _ _ (hz.pow dg _)]
      simp [pow_mul]) t
  refine ⟨h, hw, fun u => ⟨fun hu => Units.ext ?_, fun hu => ?_⟩⟩
  · rw [hh]
    refine congrFun (Continuous.ext_on PadicInt.denseRange_natCast (he _).1 continuous_const ?_) t
    rintro _ ⟨k, rfl⟩
    have := congrArg Subtype.val ((he (u ^ n)).2.2.2.1 hu.pow)
    rw [Subgroup.coe_pow] at this
    simp only [hk, this]; simp
  · by_contra hc
    refine ht (Set.mem_iUnion₂.mpr ⟨u, ⟨_, hu⟩, hc, ?_⟩)
    rw [← Units.ext (hh u)]; exact (map_mul _ _ _).symm
end PadicSections.G.FunctionFieldLanglands.TraceDivisibilityCharacters.KOfE
