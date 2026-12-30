import Gln.AnabelianGeometry.ProPReciprocityLaw.Eigenforms.BigImage.Conjugates
import Gln.AnabelianGeometry.ProPReciprocityLaw.PrimeTwo.LocalBigMonodromy.InvariantMeasureSupport

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Dyadic.Big
open Filter Topology Module ProP.Count Density Density.Measures
open Eigenforms.Big (HasBigImage IsSurfaceAction actionMatrix torelliPart)
open Tower (IsFree Iwasawa)

variable {p g : ℕ} [Fact p.Prime]

theorem eval_eq_of_invariant_measure {T : Type} [CommGroup T] [TopologicalSpace T] [IsFree p T] [IsTopologicalGroup T] [T2Space T]
    [CompactSpace T] {β : T →ₜ* T} (hβ : ∀ x, β x / x ∈ powers p T 2) {a : Iwasawa p T} {n : ℕ}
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
  simp [Two.Support.coeff_proj_eq_zero hβ hn ha this]

variable {P : Type} [Group P] [TopologicalSpace P] [IsTopologicalGroup P] [CompactSpace P]
  [TotallyDisconnectedSpace P]

theorem exists_nhds_apply_eq (hP : IsProSurfaceGroup p g P) :
    ∃ W ∈ 𝓝 (1 : P), ∀ β : MulAut P, Continuous β → (∀ y, β y / y ∈ W) →
    ∀ f : Character p P → PadicAlgCl p, IsIwasawa f → ∀ n ≠ 0,
    (∀ s : Character p P, IsOpen (s.ker : Set P) → f (s.comp (β ^ n).toMonoidHom) = f s) →
    ∀ s t : Character p P, IsOpen (s.ker : Set P) → IsOpen (t.ker : Set P) →
    (∀ y, FixesClass β y → s y = t y) → f s = f t := by
  obtain ⟨π, hπ⟩ := exists_isHomology hP
  refine ⟨_, (map_continuous π).tendsto' 1 1 (map_one π) (powers p _ 2).toOpenSubgroup.mem_nhds_one,
    fun α cont near f hf n hn e s t hs ht h => ?_⟩
  obtain ⟨a, ha⟩ := exists_measure π hf
  obtain ⟨χ, hχ, rfl⟩ := hπ.exists_inflate_eq hs
  obtain ⟨ψ, hψ, rfl⟩ := hπ.exists_inflate_eq ht
  obtain ⟨β, hβ⟩ := hπ.exists_semiconj cont
  rw [← ha χ hχ, ← ha ψ hψ]
  refine eval_eq_of_invariant_measure (β := β) (hπ.surjective.forall.2 fun y => ?_) hn (Tower.Iwasawa.ext_eval fun ξ hξ => ?_) hχ hψ
    (hπ.surjective.forall.2 fun y hy => congrArg Units.val (h y (hπ.fixesClass_iff.2 ((hβ y).trans hy))))
  · rw [← hβ y, ← map_div]
    exact near y
  rw [Tower.Iwasawa.eval_map, ha, ha, ← e _ (isOpen_ker_inflate hξ)]
  have := hβ.iterate_right n
  rw [← hom_coe_pow (fun α : MulAut P => ⇑α) rfl fun _ _ => rfl] at this
  exact congrArg f (MonoidHom.ext fun y => Units.ext (congrArg ξ (this y).symm))

theorem eventually_not_isLinked {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    {α : G →* MulAut P} (hα : IsSurfaceAction p g α) (big : HasBigImage p α) (dvd : p ∣ 2 * g - 2) :
    ∀ᶠ a in 𝓝 1, a ∉ torelliPart p α → ∀ i > 0, ∀ᶠ t in generic p P,
    ∀ b : Basis (Fin (2 * g - 2)) (PadicAlgCl p) (Member t),
      ¬IsLinked (𝓝 1) (actionMatrix α b) (shift a i (actionMatrix α b)) := by
  obtain ⟨W, hW, support⟩ := exists_nhds_apply_eq hα.surface
  filter_upwards [isCompact_univ.eventually_forall_of_forall_eventually (x₀ := (1 : G)) (P := fun a y => α a y / y ∈ W)
    fun y _ => (hα.continuous.div' continuous_snd).tendsto' (1, y) 1 (by simp) hW] with a near ha i hi
  contrapose! ha with linked
  intro l
  suffices l.toMonoidHom.comp (α a).toMonoidHom / l.toMonoidHom = 1 from DFunLike.congr_fun (div_eq_one.1 this)
  refine hα.eq_one_of_memberTrace_eq big (((map_continuous l).comp (hα.continuous_apply a)).div' (map_continuous l))
    fun n hn s t hs ht ne ne' same => ?_
  have hg := hα.genus
  obtain ⟨f, hf, one, trace⟩ := magnusTrace hα.surface hg (α n) (hα.continuous_apply n) (hα.fixesClass n)
  obtain ⟨m, hm, period⟩ := hα.exists_period big dvd linked hn hf (one ▸ Nat.cast_ne_zero.2 (by omega)) trace
  rw [← pow_mul, map_pow] at period
  rw [← trace s hs ne, ← trace t ht ne']
  exact support (α a) (hα.continuous_apply a) (fun y => near y trivial) f hf _ (mul_ne_zero hi.ne' hm) period s t hs ht
    fun y hy => same y <| div_eq_one.2 <|
      Torelli.apply_eq_of_fixesClass hy l.toMonoidHom (isClosed_eq (X := ℤ_[p]) l.continuous continuous_const)

end MainClauses.AnabelianReciprocity.ProP.Dyadic.Big
