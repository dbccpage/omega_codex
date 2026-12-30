import Gln.AnabelianGeometry.TeichmullerForms.Moduli.TowerComponents.CuspForms
import Gln.AnabelianGeometry.TeichmullerForms.Moduli.TowerComponents.Tower

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Moduli
open Transfer Filter GenericCurve Components
open scoped Pointwise

variable {p g : ℕ} [Fact p.Prime] {P : ProfiniteGrp.{0}} [Rigidity.RiemannExistence] (hg : 2 ≤ g)
  (hP : IsProSurfaceGroup p g P) (h : ∀ 𝒳 : GenericCurve g P, 𝒳.HasPrymLevels p)
include hg hP h

theorem formsAreBounded : FormsAreBounded g P := by
  filter_upwards [eventually_gt_atTop 0] with k hk φ hφ
  rw [mem_cuspForms_iff hg hP h] at hφ
  have := compactSpace_aut hP
  obtain ⟨r, 𝒳, cover⟩ := exists_partition hg hP
  have : ∀ᶠ x : ℝ × Finset ℕ in atTop, ∀ i, ∀ ψ ∈ Set.range (pullback · φ),
      (∀ ι : Qbar →+* ℂ, (𝒳 i).supNormOn ι ψ ≤ .ofReal x.1) ∧ ∀ (ℓ : ℕ) [Fact ℓ.Prime] (ι : Qbar →+* ℂ_[ℓ]),
        (𝒳 i).supNormOn ι ψ ≤ .ofReal (if ℓ ∈ x.2 then x.1 else 1) := by
    refine eventually_all.2 fun i => (isLocallyConstant_pullback hP hφ).range_finite.eventually_all.2 ?_
    rintro _ ⟨α, rfl⟩
    obtain ⟨C, hC⟩ := exists_coordinates_mem (𝒳 i) hg hP
    obtain ⟨f, hf, represents⟩ := exists_isCuspidal hg hP h hC hk (isCuspForm_pullback α hφ)
    obtain ⟨c, S, bound⟩ := hf.exists_bound hg hP (h _) hC
    obtain ⟨infinite, finite⟩ := bound _ (isCuspForm_pullback α hφ).1 represents
    filter_upwards [eventually_ge_atTop (max c 1, S)] with x ⟨hc, hS⟩
    obtain ⟨hc, h1⟩ := max_le_iff.1 hc
    refine ⟨fun ι => (infinite ι).trans (by gcongr), fun ℓ _ ι => (finite ℓ ι).trans (ENNReal.ofReal_le_ofReal ?_)⟩
    split_ifs with hℓ hℓ'
    exacts [hc, (hℓ' (hS hℓ)).elim, h1, le_rfl]
  obtain ⟨⟨c, S⟩, bound⟩ := this.exists
  choose i α hX using fun X => (cover X).exists
  exact ⟨c, S, fun ι => iSup_le fun X => (iInf_le_supNormOn (hX X)).trans ((bound _ _ ⟨_, rfl⟩).1 ι),
    fun ℓ _ ι => iSup_le fun X => (iInf_le_supNormOn (hX X)).trans ((bound _ _ ⟨_, rfl⟩).2 ℓ ι)⟩

theorem formsAreNormed : ∀ᶠ k in Filter.atTop, Rigidity.FormsAreNormed g P k := by
  filter_upwards [formsAreBounded hg hP h] with k hk
  refine ⟨fun φ hφ => ⟨(mem_cuspForms_iff hg hP h).1 hφ, fun ℓ _ ι => ?_⟩, isBounded_evaluation hg k⟩
  obtain ⟨c, S, -, bound⟩ := hk φ hφ
  exact (bound ℓ ι).trans_lt ENNReal.ofReal_lt_top

theorem Components.nonempty_description (hK : CanonicalIsAmple p) {𝒳 : GenericCurve g P} (T : Tower p 𝒳.F)
    (N : OpenNormalSubgroup P) (hT : 𝒳.IsCompactLevel N T.X T.t) (hU : T.interior = 𝒳.interior) :
    Nonempty (Description T (orbit 𝒳)) := by
  classical
  obtain ⟨I⟩ := nonempty_transversal 𝒳 hg hP
  obtain ⟨C₀, C, hC₀⟩ := 𝒳.exists_coordinates N hg hP
  have hC (i) : C.x i ∈ 𝒳.val.range := ⟨_, (hC₀ i).2⟩
  choose c hc unique using fun X : orbit 𝒳 => I.existsUnique_smul_mem hg hP X.2
  choose w hw using hc
  have r (X) := (hw X).some
  have liesOver (X) : 𝒳.LiesOver (w X) ((w X).comap 𝒳.val) := fun _ => .rfl
  refine ⟨{
    components := .of I.carrier
    component := c
    point X := (w X).comap 𝒳.val
    coordinates := C₀
    x_mem i := hT.le (hC₀ i).1
    point_mem X := hU ▸ (mem_interior_iff_specialization hg (liesOver X)).2 ⟨_, hw X⟩
    surjective (t : I.carrier) z hz := ?_
    injective X Y (hXY : c X = c Y) same := ?_
    forms j := ?_ }⟩
  · obtain ⟨v, hv⟩ := exists_liesOver z hg
    obtain ⟨Y, ⟨r'⟩⟩ := (mem_interior_iff_specialization hg hv).1 (hU ▸ hz)
    obtain ⟨Y, rfl⟩ := MulAction.surjective t.1⁻¹ Y
    let X : orbit 𝒳 := ⟨Y, _, v, ⟨r'⟩⟩
    have ht := unique X t ⟨v, ⟨r'⟩⟩
    refine ⟨X, ht.symm, (hT.isomorphic_iff hg hP (liesOver X) hv (r X) r').1 ?_⟩
    rw [← ht]
    exact MarkedCurve.Isomorphic.equivalence.refl _
  · have := (hT.isomorphic_iff hg hP (liesOver X) (liesOver Y) (r X) (r Y)).2 same
    rw [hXY] at this
    exact isomorphic_of_smul this
  filter_upwards [eventually_gt_atTop 0, eventually_exists_topForms hg hP (h 𝒳) hK T.toPeriodMap hT C₀ C
    (fun i => ⟨hT.le (hC₀ i).1, (hC₀ i).2⟩) j] with k hk ⟨e, he, hV, free⟩
  refine ⟨e, he, ?_⟩
  generalize C₀.topForms (e * T.t ^ j) = V at hV ⊢
  choose γ hγ hγ0 regular value using fun X => exists_denominator hg hV free (r X)
  obtain ⟨Φ, outside, inside⟩ : ∃ Φ : LocallyConstant I.carrier V →ₗ[Qbar] Rule g P,
      (∀ f, ∀ X ∉ orbit 𝒳, Φ f X = 0) ∧ ∀ f (X : orbit 𝒳) q, Φ f X q = (w X).comap 𝒳.val (f (c X) / γ X q) := by
    let ev (X : orbit 𝒳) (q) : LocallyConstant I.carrier V →ₗ[Qbar] Qbar :=
      { toFun f := (w X).comap 𝒳.val (f (c X) / γ X q)
        map_add' f f' := by rw [← Point.value_add _ (regular X q _) (regular X q _), ← add_div]; rfl
        map_smul' a f := by rw [smul_eq_mul, ← Point.value_smul, ← smul_div_assoc]; rfl }
    exact ⟨.pi fun X => if hX : X ∈ orbit 𝒳 then .pi (ev ⟨X, hX⟩) else 0, fun f X hX => by simp [hX],
      fun f X q => by simp [ev]⟩
  have agree (f : LocallyConstant I.carrier V) (X) {φ} (hφ : IsCuspForm k φ)
      (hf : Represents C k (f (c X)) (pullback (c X) φ)) : Φ f X = φ X :=
    funext fun q => (inside f X q).trans (value X q _ φ hφ.1 hf).symm
  refine ⟨Φ.codRestrict _ fun f => I.mem_cuspForms hg hP h (outside f) fun s => ?_, outside, fun φ hφ => ?_,
    fun X q => ⟨γ X q, hγ X q, hγ0 X q, fun f => ⟨regular X q _, inside f X q⟩⟩⟩
  · obtain ⟨φ, hφ, represents⟩ := exists_isCuspForm s.1 hg hP h hC ((hV _).1 (f s).2)
    refine ⟨φ, hφ, ?_⟩
    filter_upwards [f.isLocallyConstant.eventually_eq s,
      continuousAt_subtype_val.eventually ((isLocallyConstant_pullback hP hφ).eventually_eq s.1)]
      with t (hf : f t = f s) ht X hX
    exact agree f ⟨X, _, hX⟩ hφ (by rwa [← unique ⟨X, _, hX⟩ t hX, hf, ht])
  · rw [mem_cuspForms_iff hg hP h] at hφ
    have (ψ) (hψ : IsCuspForm k ψ) : ∃ f : V, Represents C k f ψ :=
      let ⟨f, hf, represents⟩ := exists_isCuspidal hg hP h hC hk hψ
      ⟨⟨f, (hV f).2 hf⟩, represents⟩
    choose! form hform using this
    exact ⟨⟨_, ((isLocallyConstant_pullback hP hφ).comp form).comp_continuous continuous_subtype_val⟩,
      fun X hX => agree _ ⟨X, hX⟩ hφ (hform _ (isCuspForm_pullback _ hφ))⟩

theorem exists_description (hK : CanonicalIsAmple p) : ∃ (r : ℕ) (part : MarkedCurve g P → Fin r),
    ∀ i, ∃ 𝒳 : GenericCurve g P, ∀ (T : Tower p 𝒳.F) N, 𝒳.IsCompactLevel N T.X T.t → T.interior = 𝒳.interior →
      Nonempty (Description T {X | part X = i}) := by
  obtain ⟨r, 𝒳, cover⟩ := exists_partition hg hP
  choose part mem unique using cover
  refine ⟨r, part, fun i => ⟨𝒳 i, ?_⟩⟩
  have : {X | part X = i} = orbit (𝒳 i) :=
    Set.ext fun X => ⟨fun (hX : _ = _) => hX ▸ mem X, fun hX => (unique X i hX).symm⟩
  exact this ▸ nonempty_description hg hP h hK

end MainClauses.AnabelianReciprocity.Forms.Moduli
