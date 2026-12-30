import Gln.AnabelianGeometry.ProPReciprocityLaw.Eigenforms.BigImage.Cohomology
import Gln.AnabelianGeometry.ProPReciprocityLaw.Eigenforms.BigImage.InvariantIwasawaFunctions
import Gln.AnabelianGeometry.ProPReciprocityLaw.Density.Magnus

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Eigenforms.Big
open Filter Topology Module ProP.Count Density

variable {p g : ℕ} [Fact p.Prime] {P G : Type} [Group P] [TopologicalSpace P] [IsTopologicalGroup P] [CompactSpace P]
  [TotallyDisconnectedSpace P] [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  {α : G →* MulAut P}

theorem memberTrace_comp (t : Character p P) {β : MulAut P} (hβ : Continuous β) (κ : MulAut P) :
    memberTrace (t.comp β.toMonoidHom) κ = memberTrace t (β * κ * β⁻¹) := by
  rw [memberTrace, memberTrace, ← memberEquiv_conj (t := t.comp β.toMonoidHom) (t' := t) (continuousAut β hβ)
    (fun _ => rfl) (β := κ) (β' := β * κ * β⁻¹) (by simp), LinearMap.trace_conj']

namespace IsSurfaceAction
variable (hα : IsSurfaceAction p g α) (big : HasBigImage p α) (dvd : p ∣ 2 * g - 2)
include hα big dvd

theorem exists_period {a : G} (linked : ∃ᶠ t in generic p P, ∃ b : Basis (Fin (2 * g - 2)) (PadicAlgCl p) (Member t),
      IsLinked (𝓝 1) (actionMatrix α b) fun γ => actionMatrix α b (a⁻¹ * γ * a))
    {n : torelliPart p α} (hn : n ∈ commutator (torelliPart p α)) {f : Character p P → PadicAlgCl p} (hf : IsIwasawa f)
    (one : f 1 ≠ 0) (trace : ∀ t : Character p P, IsOpen (t.ker : Set P) → t ≠ 1 → f t = memberTrace t (α n)) :
    ∃ m ≠ 0, ∀ s : Character p P, IsOpen (s.ker : Set P) → f (s.comp (α (a ^ m)).toMonoidHom) = f s := by
  have normal := hα.normal
  have hg := hα.genus
  have : NeZero (2 * g - 2) := ⟨by omega⟩
  have good := hα.eventually_hasGram big
  generalize 2 * g - 2 = r at *
  have : ∃ᶠ t in generic p P, ∃ i j : Fin ((r * r) ^ r + 1), i < j ∧
      f (t.comp (α (a ^ i.1)).toMonoidHom) ^ r = f (t.comp (α (a ^ j.1)).toMonoidHom) ^ r := by
    refine (linked.and_eventually good).mono fun t ⟨⟨b, link⟩, ht, ne, gram⟩ => ?_
    have value (γ : G) : f (t.comp (α γ).toMonoidHom) = (hα.magnus b ht (MulAut.conjNormal γ n)).trace := by
      rw [trace (t.comp (α γ).toMonoidHom) (ht.preimage (hα.continuous_apply γ))
        fun e => ne (MonoidHom.ext ((α γ).surjective.forall.2 (DFunLike.congr_fun e))),
        memberTrace_comp t (hα.continuous_apply γ)]
      simp [trace_actionMatrix]
    have same (i : ℕ) (m) : adjoint (fun m => (hα.magnus b ht m).trace) (MulAut.conjNormal (a ^ i) m) =
        adjoint (fun m => (hα.magnus b ht m).trace) m := by
      induction i generalizing m with
      | zero => simp
      | succ i ih =>
        rw [pow_succ, map_mul, MulAut.mul_apply, ih]
        simp only [magnus_apply, trace_actionMatrix]
        exact hα.adjoint_conj b ht dvd (NeZero.pos r) gram link m.2
    simp only [value]
    exact exists_trace_pow_eq (hα.magnus b ht) (δ := n)
      (fun i => Subgroup.characteristic_iff_le_comap.1 inferInstance (MulAut.conjNormal (a ^ i.1)) hn)
      fun i m => by rw [← map_pow, same]
  simp only [frequently_exists, frequently_and_distrib_left] at this
  obtain ⟨⟨i, _⟩, ⟨j, _⟩, lt : i < j, h⟩ := this
  refine ⟨j - i, by omega, fun s hs => ?_⟩
  have := eq_of_frequently_pow_eq hα.surface (hf.comp (hα.continuous_apply (a ^ i))) (hf.comp (hα.continuous_apply (a ^ j)))
    rfl one (NeZero.ne r) h (t := s.comp (α (a ^ i)⁻¹).toMonoidHom) (hs.preimage (hα.continuous_apply _))
  convert this.symm using 2 <;> refine MonoidHom.ext fun y => congrArg s ?_
  · rw [← inv_mul_eq_iff_eq_mul.2 (pow_mul_pow_sub a lt.le).symm, map_mul]
    rfl
  · simp

theorem eventually_not_isLinked (hp : p ≠ 2) : ∀ᶠ a in 𝓝 1, a ∉ torelliPart p α → ∀ i > 0, ∀ᶠ t in generic p P,
    ∀ b : Basis (Fin (2 * g - 2)) (PadicAlgCl p) (Member t),
      ¬IsLinked (𝓝 1) (actionMatrix α b) (shift a i (actionMatrix α b)) := by
  obtain ⟨W, hW, support⟩ := exists_nhds_apply_eq hα.surface hp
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

end IsSurfaceAction
end MainClauses.AnabelianReciprocity.ProP.Eigenforms.Big
