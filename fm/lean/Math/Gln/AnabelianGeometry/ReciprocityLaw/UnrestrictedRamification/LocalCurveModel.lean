import Gln.AnabelianGeometry.ReciprocityLaw.Layers.FundamentalGroupComparison
import Gln.AnabelianGeometry.ReciprocityLaw.Layers.RiemannExistence
import Gln.AnabelianGeometry.ReciprocityLaw.HodgeTateWeights.CurvePlaceCompletion
import Gln.AnabelianGeometry.ReciprocityLaw.HodgeTateWeights.FillingExists
import Gln.AnabelianGeometry.ReciprocityLaw.HodgeTateWeights.LocalBasic
import Gln.AnabelianGeometry.ReciprocityLaw.DeRham.Restriction
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.Curves.ConstantExtension

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Strong.LocalCurve
open NumberField IntermediateField Weights Extension

variable {K : Type} [Field K] [NumberField K] {X : Extension K} {p : ℕ} [Fact p.Prime] {v : Place K}

theorem exists_mul_ne (hX : X.IsHyperbolic) (Y : X.Level) :
    ∃ x y : Y.toExtension.Δ, x * y ≠ y * x := by
  obtain ⟨Y', X', hR, ⟨F⟩, hX'⟩ := fillingsExist K X hX Y.R
  obtain ⟨U, -, ⟨x, hx⟩, ⟨y, hy⟩, -, hxy⟩ := exists_noncommutative_quotient hX'.isHyperbolic 2
  obtain ⟨x, rfl⟩ := F.surjective x
  obtain ⟨y, rfl⟩ := F.surjective y
  have mem {x : Y'.R} (hx : F.map x ∈ X'.Δ) : (⟨x, hR x.2⟩ : Y.R) ∈ Y.proj.ker :=
    (Y.mem_ker_proj _).2 ((Y'.mem_ker_proj x).1 ((F.proj_map x).symm.trans hx))
  refine ⟨⟨_, mem hx⟩, ⟨_, mem hy⟩, fun h => hxy (Set.mem_of_eq_of_mem ?_ U.toSubgroup.one_mem)⟩
  have h : Commute x y := Subtype.ext (congrArg (Y.inclusion ·.1) h)
  exact Subtype.ext (h.map F.map).commutator_eq

theorem exists_curvePlace (hX : X.IsHyperbolic) (hv : v ∈ X.curvePlaces) (Y : X.Level)
    (ι : AlgebraicClosure Y.L →+* PadicAlgCl p)
    (hι : ∀ x ∈ v.asIdeal, ‖ι (algebraMap K _ (x : K))‖ < 1) :
    Y.toExtension.IsHyperbolic ∧ ∃ w ∈ Y.toExtension.curvePlaces, Induces ι w := by
  obtain ⟨w, -, hw⟩ := DeRham.exists_place ι
  obtain ⟨M⟩ := Y.mem_curvePlaces (w := w) hX hv
    ⟨v.isMaximal.eq_of_le (Ideal.IsPrime.ne_top inferInstance) fun x hx =>
      (Induces.mem_iff hw _).2 (hι x hx)⟩
  refine ⟨⟨typeOfModel _ _ _ M (exists_mul_ne hX Y), ?_⟩, w, ⟨M⟩, hw⟩
  rintro e x ⟨_, ⟨I, hI, rfl⟩, hx⟩
  obtain ⟨J, hJ, h⟩ := hX.conj_mem (Y.inclusion e) (Y.inclusion x) ⟨I, hI, hx⟩
  exact ⟨_, ⟨J, hJ, rfl⟩, h⟩

omit [NumberField K] in
theorem exists_surjective_of_fixed (hX : X.IsHyperbolic) {ι : AlgebraicClosure K →+* PadicAlgCl p}
    {k : IntermediateField ℚ_[p] (PadicAlgCl p)} [Algebra K k] (M : X.Model k)
    (hk : ∀ x : K, (algebraMap K k x).1 = ι (algebraMap K _ x))
    (fixed : k ≤ fixedField (decomposition ι)) :
    ∃ (M : X.Model k) (j : PadicAlgCl p →ₐ[k] M.C.Ω) (φ : (M.C.Ω ≃ₐ[M.C.F] M.C.Ω) →* localGroup X ι),
      Continuous φ ∧ Function.Surjective φ ∧ (∀ s, (φ s).1.1 = M.f s) ∧
      ∀ s y, j ((φ s).1.2 y) = s (j y) := by
  have : IsAlgClosure k (PadicAlgCl p) := ⟨inferInstance, inferInstance⟩
  obtain ⟨M, j, hj⟩ : ∃ (M : X.Model k) (j : PadicAlgCl p →ₐ[k] M.C.Ω), ∀ y, M.θ y = j (ι y) := by
    have j : PadicAlgCl p →ₐ[k] M.C.Ω := IsAlgClosed.lift
    obtain ⟨e, he⟩ := M.exists_of_embedding hX (j.toRingHom.comp ι)
      fun x => (congrArg j (hk x).symm).trans (j.commutes _)
    exact ⟨M.conj hX e, j, RingHom.congr_fun he⟩
  obtain ⟨r, hc, hr⟩ := ProPGrothendieck.CuspidalExtension.exists_continuous_galois_restriction₂ (L := ℚ_[p]) (L' := M.C.F) j.toRingHom
    fun c => ⟨algebraMap k _ (algebraMap _ k c), (j.commutes (algebraMap _ k c)).symm⟩
  replace hr (s y) : j (r s y) = s (j y) := hr s y
  have inj : Function.Injective j := j.injective
  have mem (s y) : ι (X.proj (M.f s) y) = r s (ι y) := inj (by rw [hr, ← hj, ← hj, M.proj_apply])
  refine ⟨M, j, (M.f.prod r).codRestrict _ mem, (M.continuous.prodMk hc).subtype_mk _, fun z => ?_,
    fun _ => rfl, hr⟩
  obtain ⟨s, hs⟩ := M.C.exists_lift j
    (.ofRingEquiv (f := z.1.2.toRingEquiv) fun c => fixed c.2 (localProj X ι z))
  have : X.proj (M.f s) = X.proj z.1.1 := AlgEquiv.ext fun y => M.θ.injective <| by
    rw [M.proj_apply, hj, hj, z.2 y]
    exact (hs _).symm
  obtain ⟨t, -, ht⟩ := M.map.ge (show (M.f s)⁻¹ * z.1.1 ∈ X.Δ by simp [this])
  exact ⟨s * t, localInclusion_injective X ι (show M.f (s * t) = z.1.1 by simp [ht])⟩

theorem exists_surjective (hX : X.IsHyperbolic) (hv : v ∈ X.curvePlaces)
    {ι : AlgebraicClosure K →+* PadicAlgCl p} (hι : Induces ι v) :
    ∃ (k : IntermediateField ℚ_[p] (PadicAlgCl p)) (_ : FiniteDimensional ℚ_[p] k) (_ : Algebra K k)
      (M : X.Model k) (j : PadicAlgCl p →ₐ[k] M.C.Ω) (φ : (M.C.Ω ≃ₐ[M.C.F] M.C.Ω) →* localGroup X ι),
      Continuous φ ∧ Function.Surjective φ ∧ (∀ s, (φ s).1.1 = M.f s) ∧
      ∀ s y, j ((φ s).1.2 y) = s (j y) := by
  obtain ⟨k, finite, fixed, e, he⟩ : ∃ k : IntermediateField ℚ_[p] (PadicAlgCl p),
      FiniteDimensional ℚ_[p] k ∧ k ≤ fixedField (decomposition ι) ∧
      ∃ e : v.adicCompletion K ≃+* k, ∀ x, (e (algebraMap K _ x)).1 = ι (algebraMap K _ x) :=
    ⟨_, CurvePlace.finiteDimensional_adjoin_range (ι.comp (algebraMap K _)),
      adjoin_le_iff.2 fun x hx s => s.2 ⟨x, hx⟩, CurvePlace.exists_completion_equiv v _ hι⟩
  let _ := e.toRingHom.toAlgebra
  let _ := (e.toRingHom.comp (algebraMap K _)).toAlgebra
  have : IsScalarTower K (v.adicCompletion K) k := .of_algebraMap_eq' rfl
  have : Algebra.IsAlgebraic (v.adicCompletion K) k := ⟨e.surjective.forall.2 isAlgebraic_algebraMap⟩
  obtain ⟨M⟩ := hv.some.nonempty_of_isAlgebraic k
  exact ⟨k, finite, _, exists_surjective_of_fixed hX M he fixed⟩

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Strong.LocalCurve
