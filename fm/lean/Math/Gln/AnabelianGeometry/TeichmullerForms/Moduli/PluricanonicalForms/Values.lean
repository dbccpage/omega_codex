import Gln.AnabelianGeometry.TeichmullerForms.Moduli.Boundary.Etale
import Gln.AnabelianGeometry.TeichmullerForms.Moduli.KodairaSpencer
import Gln.AnabelianGeometry.TeichmullerForms.Moduli.Points
import Gln.AnabelianGeometry.TeichmullerForms.Moduli.PluricanonicalForms.Frames
import Gln.AnabelianGeometry.TeichmullerForms.Moduli.PluricanonicalForms.RegularFunctions

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Moduli.Rules
open Points GenericCurve
open Transfer (Point Coordinates)

variable {g k : ℕ} {P : ProfiniteGrp.{0}} {N N' : OpenNormalSubgroup P} {𝒳 𝒴 : GenericCurve g P} {w w' : Point 𝒳.K}
  {X : MarkedCurve g P} {q q' : X.Frame} {M : 𝒳.LocalModel N} (C : Coordinates 𝒳.K (3 * g - 3))

def baseReduction (r : 𝒳.Specialization w X) : ConstantReduction w 𝒳.curve.base X.F where
  graph := (r.ring.subtype.prod r.reduce).range.comap ((algebraMap 𝒳.curve.base 𝒳.curve.E).prodMap (algebraMap X.F X.E))
  eq_zero f₀ := fun ⟨f, e⟩ => by
    obtain rfl : f = 0 := Subtype.ext (congrArg Prod.fst e)
    simpa using (congrArg Prod.snd e).symm
  total f := by
    by_cases h : f.1 ∈ r.ring
    · obtain ⟨f₀, e⟩ := X.isGaloisGroup.isInvariant.isInvariant (r.reduce ⟨_, h⟩) fun γ =>
        (r.reduce_smul γ ⟨_, h⟩).2.symm.trans (congrArg _ (Subtype.ext (f.2 γ)))
      exact .inl ⟨f₀, ⟨_, h⟩, Prod.ext rfl e.symm⟩
    · exact .inr ⟨⟨_, (r.ring.mem_or_inv_mem _).resolve_left h⟩, Prod.ext rfl
        (((reduce_eq_zero_iff r.surjective).2 (.inr (by simpa))).trans (map_zero (algebraMap X.F X.E)).symm)⟩
  const a ha := let ⟨h, e⟩ := r.reduce_const a ha; ⟨⟨_, h⟩, Prod.ext rfl e⟩

theorem mapsFrame_baseReduction {r : 𝒳.Specialization w X} (h : r.HasFrame M q) :
    (baseReduction r).MapsFrame q (.id _ _) M.x M.u := by
  have hm {f : 𝒳.curve.base} {s y} (hf : M.HasExpansion f s) (h : r.Reduces M s (algebraMap _ _ y)) :
      (baseReduction r).Maps f y := by
    obtain ⟨a, e, ha⟩ := hf
    obtain ⟨b, h, hb, e'⟩ := h
    obtain rfl := injective_expand M.toSlice _ (ha.trans hb.symm)
    exact ⟨⟨_, h⟩, Prod.ext e e'⟩
  exact ⟨hm M.hasExpansion_x h.1, fun i => hm (M.hasExpansion_u i) (h.2 i)⟩

theorem exists_frameRatio_of_hasFrame (hg : 2 ≤ g) {r : 𝒳.Specialization w X} {M' : 𝒳.LocalModel N'} (h : r.HasFrame M q)
    (h' : r.HasFrame M' q') {f : 𝒳.K} (hf : f / M'.logForm C ^ k ∈ w.ring) : f / M.logForm C ^ k ∈ w.ring ∧
      ∃ d, FrameRatio q q' d ∧ w (f / M.logForm C ^ k) = d ^ k * w (f / M'.logForm C ^ k) := by
  obtain ⟨J, hJ⟩ := M.exists_matrix M'
  have hd := (mapsFrame_baseReduction h).frameRatio hg (mapsFrame_baseReduction h') hJ
  have hm := pow_mem (w.mem_of_value_ne_zero hd.ne_zero) k
  have : f / M.logForm C ^ k = J.det ^ k * (f / M'.logForm C ^ k) := by
    rw [LocalModel.logForm_eq_det_mul C hJ, mul_pow, ← mul_div_assoc,
      mul_div_mul_left _ _ (pow_ne_zero _ (w.ne_zero_of_value_ne_zero hd.ne_zero))]
  rw [this, w.value_mul hm hf, w.value_pow]
  exact ⟨mul_mem hm hf, _, hd, rfl⟩

variable (M) in
abbrev conjugate (σ : 𝒳.K ≃ₐ[Qbar] 𝒴.K) (h : (𝒳.curve.level N).MapsTo (σ : 𝒳.K →+* 𝒴.K) (𝒴.curve.level N)) :
    𝒴.LocalModel N where
  toSlice := M.toSlice
  embed := σ.toAlgHom.comp M.embed
  injective := σ.injective.comp M.injective
  presentation := Classical.choice <| by
    have := h.nonempty_presentation M.presentation
    rwa [Cover.map_map] at this

variable (M) in
theorem map_logForm {σ : 𝒳.K ≃ₐ[Qbar] 𝒳.K} (hσ : ∀ i, σ (C.x i) = C.x i) :
    σ (M.logForm C) = C.jacobian (fun i => σ (M.embed (M.coordinate i))) / σ (M.embed M.boundary) :=
  (map_div₀ σ _ _).trans (congrArg (· / _) (Zariski.map_jacobian (j := σ.toAlgHom) hσ _))

variable (M) in
theorem embed_boundary_ne_zero : M.embed M.boundary ≠ 0 := (map_ne_zero_iff _ M.injective).2 M.boundary_ne_zero

variable (hg : 2 ≤ g)
include hg

theorem exists_conjugate_hasCentre {M' : 𝒴.LocalModel N} {t t'} (ht : M.HasCentre w t) (h : M.HasMarkedFibre t X q)
    (h' : M'.HasMarkedFibre t' X q') : ∃ σ h, (conjugate M' σ h).HasCentre w t' := by
  obtain ⟨v, hv⟩ := M'.exists_hasCentre t'
  obtain ⟨Y, r, _, -, hY⟩ := ht.exists_hasMarkedFibre hg h.1
  obtain ⟨Y', r', _, -, hY'⟩ := hv.exists_hasMarkedFibre hg h'.1
  obtain ⟨_, e, -⟩ := h.exists_keepsLevel hY
  obtain ⟨_, e', -⟩ := hY'.exists_keepsLevel h'
  obtain ⟨σ, h, hσ⟩ := r'.exists_mapsTo hg r (e'.mapsTo.trans e.mapsTo) hv
  exact ⟨σ, h, hσ⟩

theorem isRegularRule_of_value {φ : Rule g P} (c : 𝒳.K)
    (h : ∀ w t X q, M.HasCentre w t → M.HasMarkedFibre t X q → c ∈ w.ring ∧ w c = φ X q) : M.IsRegularRule φ := by
  obtain ⟨a, n, e⟩ := exists_mul_pow_eq_of_value (c := c) M.isAlgebraic (embed_boundary_ne_zero M)
    (fun a ha => by rw [(map_eq_zero_iff _ M.injective).1 ha, mul_zero]) fun t h0 => by
      obtain ⟨X, -, q, -, hq⟩ := (M.exists_hasCentre t).choose_spec.exists_hasMarkedFibre hg h0
      exact ⟨_, fun w hw => h w t X q hw hq⟩
  refine ⟨a, n, fun t X q hq => ?_⟩
  obtain ⟨w, hw⟩ := M.exists_hasCentre t
  rw [← (h w t X q hw hq).2, (IsCentre.value_mul_pow hw e hq.1).2]

variable {C} in
theorem exists_frameRatio_of_hasMarkedFibre (hN : IsRigid g N) {f : 𝒳.F} (hf : GenericCurve.IsRegular C k f)
    (hfN : 𝒳.val f ∈ 𝒳.moduliField N) (hC : ∀ i, C.x i ∈ 𝒳.moduliField N) {M' : 𝒳.LocalModel N} {t t'}
    (ht : M.HasCentre w t) (ht' : M'.HasCentre w' t') (h : M.HasMarkedFibre t X q) (h' : M'.HasMarkedFibre t' X q') :
    ∃ d, FrameRatio q q' d ∧ w (𝒳.val f / M.logForm C ^ k) = d ^ k * w' (𝒳.val f / M'.logForm C ^ k) := by
  obtain ⟨a, n, ha⟩ := exists_mul_pow_eq M'.isAlgebraic (embed_boundary_ne_zero M')
    (fun a ha => by rw [(map_eq_zero_iff _ M'.injective).1 ha, mul_zero]) (c := 𝒳.val f / M'.logForm C ^ k)
    (fun σ hσ => by
      have := (𝒳.mapsTo_iff_fixes N hg σ).1 <| (M'.presentation.mapsTo_iff M'.chart.isStable.pos).2 <| by
        rw [Cover.map_map, show (σ : 𝒳.K →+* 𝒳.K).comp (M'.embed : M'.A →+* 𝒳.K) = M'.embed from RingHom.ext hσ]
        exact ⟨M'.presentation⟩
      rw [map_div₀, map_pow, this _ hfN, map_logForm M' C fun i => this _ (hC i)]
      simp only [hσ]; rfl) (hf N M')
  obtain ⟨σ, hσ, hw⟩ := exists_conjugate_hasCentre hg ht h h'
  have hfix := (𝒳.mapsTo_iff_fixes N hg σ).1 hσ
  have hσa := congrArg σ ha
  rw [map_mul, map_div₀, map_pow, map_pow, hfix _ hfN, map_logForm M' C fun i => hfix _ (hC i)] at hσa
  obtain ⟨hm, hv⟩ := IsCentre.value_mul_pow (c := 𝒳.val f / (conjugate M' σ hσ).logForm C ^ k) hw hσa h'.1
  obtain ⟨Y, r, q₁, hq, hY⟩ := ht.exists_hasMarkedFibre hg h.1
  obtain ⟨q₂, hq', -⟩ := r.exists_frame hg hw
  obtain ⟨e, he, rfl⟩ := hY.exists_keepsLevel h
  obtain rfl := ((hq'.hasMarkedFibre hg hw).map he).unique hN h'
  obtain ⟨-, d, hd, hval⟩ := exists_frameRatio_of_hasFrame C hg hq hq' hm
  refine ⟨d, hd.map e, hval.trans (congrArg _ ?_)⟩
  exact mul_right_cancel₀ (pow_ne_zero n h'.1) (hv.trans (IsCentre.value_mul_pow ht' ha h'.1).2.symm)

end MainClauses.AnabelianReciprocity.Forms.Moduli.Rules
