import Gln.AnabelianGeometry.ProPReciprocityLaw.Density.InvariantSupport

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Eigenforms.Big
open Filter Topology Density Density.Measures
open Tower (IsFree Iwasawa)

variable {p g : ℕ} [Fact p.Prime]

theorem eval_eq_of_invariant_measure {T : Type} [CommGroup T] [TopologicalSpace T] [IsFree p T] [IsTopologicalGroup T] [T2Space T]
    [CompactSpace T] (hp : p ≠ 2) {β : T →ₜ* T} (hβ : ∀ x, β x / x ∈ powers p T 1) {a : Iwasawa p T} {n : ℕ}
    (hn : n ≠ 0) (ha : a.map p (iterate β n) = a) {χ ψ : T →* PadicAlgCl p} (hχ : IsOpen (χ.ker : Set T))
    (hψ : IsOpen (ψ.ker : Set T)) (h : ∀ x, β x = x → χ x = ψ x) : a.eval p χ hχ = a.eval p ψ hψ := by
  have same : IsOpen (χ.eqLocus ψ : Set T) :=
    Subgroup.isOpen_mono (H₁ := χ.ker ⊓ ψ.ker) (fun _ h => h.1.trans h.2.symm) (hχ.inter hψ)
  have compact := same.isClosed_compl.isCompact.image ((map_continuous β).div' continuous_id)
  obtain ⟨l, hl⟩ := (eventually_powers_subset p (inter_mem ((hχ.inter hψ).mem_nhds ⟨χ.map_one, ψ.map_one⟩)
    (compact.isClosed.compl_mem_nhds fun ⟨x, hx, e⟩ => hx (h x (div_eq_one.1 e))))).exists
  have := Fintype.ofFinite (T ⧸ (powers p T l).toSubgroup)
  rw [Tower.Iwasawa.eval_eq_sum χ _ (powers p T l) fun _ h => (hl h).1.1,
    Tower.Iwasawa.eval_eq_sum ψ _ (powers p T l) fun _ h => (hl h).1.2]
  refine Fintype.sum_congr _ _ fun q => ?_
  by_cases e : χ q.out = ψ q.out
  · rw [e]
  have : reduce p β l q.out ≠ q.out := fun h => (hl (QuotientGroup.eq_iff_div_mem.1 h)).2 ⟨_, e, rfl⟩
  rw [QuotientGroup.out_eq'] at this
  simp [coeff_proj_eq_zero hp hβ hn ha this]

variable {P : Type} [Group P] [TopologicalSpace P] [IsTopologicalGroup P] [CompactSpace P]
  [TotallyDisconnectedSpace P] (hP : IsProSurfaceGroup p g P)
include hP

theorem exists_nhds_apply_eq (hp : p ≠ 2) : ∃ W ∈ 𝓝 (1 : P), ∀ β : MulAut P, Continuous β → (∀ y, β y / y ∈ W) →
    ∀ f : Character p P → PadicAlgCl p, IsIwasawa f → ∀ n ≠ 0,
    (∀ s : Character p P, IsOpen (s.ker : Set P) → f (s.comp (β ^ n).toMonoidHom) = f s) →
    ∀ s t : Character p P, IsOpen (s.ker : Set P) → IsOpen (t.ker : Set P) →
    (∀ y, FixesClass β y → s y = t y) → f s = f t := by
  obtain ⟨π, hπ⟩ := exists_isHomology hP
  refine ⟨_, (map_continuous π).tendsto' 1 1 (map_one π) (powers p _ 1).toOpenSubgroup.mem_nhds_one,
    fun α cont near f hf n hn e s t hs ht h => ?_⟩
  obtain ⟨a, ha⟩ := exists_measure π hf
  obtain ⟨χ, hχ, rfl⟩ := hπ.exists_inflate_eq hs
  obtain ⟨ψ, hψ, rfl⟩ := hπ.exists_inflate_eq ht
  obtain ⟨β, hβ⟩ := hπ.exists_semiconj cont
  rw [← ha χ hχ, ← ha ψ hψ]
  refine eval_eq_of_invariant_measure (β := β) hp (hπ.surjective.forall.2 fun y => ?_) hn (Tower.Iwasawa.ext_eval fun ξ hξ => ?_) hχ hψ
    (hπ.surjective.forall.2 fun y hy => congrArg Units.val (h y (hπ.fixesClass_iff.2 ((hβ y).trans hy))))
  · rw [← hβ y, ← map_div]
    exact near y
  rw [Tower.Iwasawa.eval_map, ha, ha, ← e _ (isOpen_ker_inflate hξ)]
  have := hβ.iterate_right n
  rw [← hom_coe_pow (fun α : MulAut P => ⇑α) rfl fun _ _ => rfl] at this
  exact congrArg f (MonoidHom.ext fun y => Units.ext (congrArg ξ (this y).symm))

theorem eq_of_frequently_pow_eq {f f' : Character p P → PadicAlgCl p} (hf : IsIwasawa f) (hf' : IsIwasawa f')
    (one : f' 1 = f 1) (ne : f 1 ≠ 0) {r : ℕ} (hr : r ≠ 0) (h : ∃ᶠ s in generic p P, f s ^ r = f' s ^ r)
    {t : Character p P} (ht : IsOpen (t.ker : Set P)) : f t = f' t := by
  contrapose! h
  filter_upwards [monsky hP _ t (hf.sub hf') ht (sub_ne_zero.2 h),
    monsky hP _ 1 (.sum (s := Finset.range r) fun i _ => (hf.pow i).mul (hf'.pow (r - 1 - i))) (by simp)
      (by simp [one, geom_sum₂_self, hr, ne])] with s difference sum
  rw [← sub_ne_zero, ← geom_sum₂_mul]
  exact mul_ne_zero sum difference

end MainClauses.AnabelianReciprocity.ProP.Eigenforms.Big
