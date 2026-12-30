import Gln.AnabelianGeometry.TeichmullerForms.Moduli.TowerComponents.Components
import Gln.AnabelianGeometry.TeichmullerForms.Moduli.PluricanonicalForms
import Gln.AnabelianGeometry.TeichmullerForms.Moduli.Bounded
import Gln.AnabelianGeometry.TeichmullerForms.Rigidity.Translates

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Moduli.Components
open Filter Topology Transfer GenericCurve
open HyperbolicCurveLGroup (Aut)

variable {p g k : ℕ} {P : ProfiniteGrp.{0}} {𝒳 : GenericCurve g P} {X : MarkedCurve g P} {α : Aut P}
  {N : OpenNormalSubgroup P} {φ ψ : Rule g P} {𝕜 : Type} [NormedField 𝕜] {ι : Qbar →+* 𝕜}
  {B : Set (MarkedCurve g P)}

def pullback (α : Aut P) (φ : Rule g P) : Rule g P := fun X => φ (α • X)

@[simp] theorem pullback_one : pullback 1 φ = φ := rfl

@[simp] theorem pullback_pullback (β : Aut P) : pullback α (pullback β φ) = pullback (β * α) φ := rfl

theorem pullback_eq_self (h : IsRegularAtLevel N φ) (hα : α ∈ congruenceSubgroup N) : pullback α φ = φ :=
  funext₂ fun X => h.apply_map (induces_smul X α) hα

variable (α) in
theorem isTranslate_pullback (h : IsRegularAtLevel N φ) : IsTranslate (α⁻¹ : Aut P) (.refl Qbar) φ (pullback α φ) :=
  isTranslate_iff.2 fun _ Y _ q he => (h.apply_map (he.trans (induces_smul Y α))
    (show α * α⁻¹ ∈ congruenceSubgroup N by simp) q :)

variable (α) in
theorem isCuspForm_pullback (h : IsCuspForm k φ) : IsCuspForm k (pullback α φ) :=
  (isTranslate_pullback α h.2.1.choose_spec).isCuspForm h

theorem isLocallyConstant_pullback (hP : IsProSurfaceGroup p g P) (h : IsCuspForm k φ) :
    IsLocallyConstant (pullback · φ) :=
  let ⟨N, hN⟩ := h.2.1
  (IsLocallyConstant.iff_eventually_eq _).2 fun α => (hasBasis_nhds α hP).eventually_iff.2
    ⟨N, trivial, fun β hβ => by simpa using congrArg (pullback α) (pullback_eq_self hN hβ)⟩

variable (B) in
def IsUnionOfComponents : Prop := ∃ N, IsRegularAtLevel N fun X _ => B.indicator 1 X

theorem IsUnionOfComponents.preimage (h : IsUnionOfComponents B) (α : Aut P) :
    IsUnionOfComponents ((α • ·) ⁻¹' B) :=
  let ⟨N, hN⟩ := h
  ⟨⟨N.toOpenSubgroup.comap α.hom.1 (map_continuous α), N.isNormal'.comap _⟩,
    (isTranslate_pullback α hN).isRegularAtLevel hN fun γ => (congrArg (· ∈ N) (α.apply_inv_self γ)).to_iff⟩

theorem supNorm_lt_top_iff : supNorm ι φ < ⊤ ↔ ∃ c, ∀ X, ∃ q, q.InUnitBall ι ∧ ‖ι (φ X q)‖ ≤ c := by
  refine ⟨fun h => ?_, fun ⟨c, h⟩ => (iSup_le fun X => ?_).trans_lt (ENNReal.ofReal_lt_top (r := c))⟩
  · obtain ⟨c, hc, -⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 h
    refine ⟨c, fun X => ?_⟩
    obtain ⟨q, hq⟩ := iInf_lt_iff.1 ((le_iSup _ X).trans_lt hc)
    obtain ⟨ball, hq⟩ := iInf_lt_iff.1 hq
    exact ⟨q, ball, enorm_le_coe.1 hq.le⟩
  · obtain ⟨q, ball, hq⟩ := h X
    exact iInf₂_le_of_le q ball ((ofReal_norm _).ge.trans (ENNReal.ofReal_le_ofReal hq))

theorem supNorm_add_lt_top (hφ : HasWeight k φ) (hψ : HasWeight k ψ) (h : supNorm ι φ < ⊤)
    (h' : supNorm ι ψ < ⊤) : supNorm ι (φ + ψ) < ⊤ := by
  obtain ⟨c, h⟩ := supNorm_lt_top_iff.1 h
  obtain ⟨c', h'⟩ := supNorm_lt_top_iff.1 h'
  refine supNorm_lt_top_iff.2 ⟨c + c', fun X => ?_⟩
  obtain ⟨q, hq, h⟩ := h X
  obtain ⟨q', hq', h'⟩ := h' X
  obtain ⟨M, -, hM⟩ := q.exists_matrix q'
  simp only [Pi.add_apply, map_add]
  rcases le_total ‖ι (M.det ^ k)‖ 1 with hdet | hdet
  · refine ⟨q, hq, norm_add_le_of_le h (.trans ?_ h')⟩
    rw [hψ X q q' M hM, map_mul, norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) hdet
  · refine ⟨q', hq', norm_add_le_of_le (.trans ?_ h) h'⟩
    rw [hφ X q q' M hM, map_mul, norm_mul]
    exact le_mul_of_one_le_left (norm_nonneg _) hdet

theorem iInf_le_supNormOn (hX : α • X ∈ curves 𝒳) :
    ⨅ (q : X.Frame) (_ : q.InUnitBall ι), ‖ι (φ X q)‖ₑ ≤ 𝒳.supNormOn ι (pullback α⁻¹ φ) := by
  obtain ⟨w, ⟨r⟩⟩ := hX
  conv_lhs => rw [show φ = pullback α (pullback α⁻¹ φ) by simp]
  exact le_iSup_of_le w (le_iSup₂_of_le (α • X) r le_rfl)

theorem isCuspForm_smul (h : IsCuspForm k φ) (a : Qbar) : IsCuspForm k (a • φ) := by
  refine ⟨fun X q q' M hM => by simp [h.1 X q q' M hM, mul_left_comm],
    h.2.1.imp fun N hN 𝒞 h𝒞 => ?_, fun ι => ?_⟩
  · obtain ⟨b, hb⟩ := hN 𝒞 h𝒞
    exact ⟨a • b, fun t X q ht => by simp [hb t X q ht]⟩
  · obtain ⟨c, hc⟩ := supNorm_lt_top_iff.1 (h.2.2 ι)
    exact supNorm_lt_top_iff.2 ⟨‖ι a‖ * c, fun X => (hc X).imp fun q hq =>
      ⟨hq.1, by simpa using mul_le_mul_of_nonneg_left hq.2 (norm_nonneg (ι a))⟩⟩

variable {C : Coordinates 𝒳.K (3 * g - 3)} {w : Point 𝒳.K} (hg : 2 ≤ g)
include hg

theorem exists_localValue (r : 𝒳.Specialization w X) (q : X.Frame) :
    ∃ (N : _) (M : 𝒳.LocalModel N), M.HasCentre w M.centre ∧ M.centre M.boundary ≠ 0 ∧ ∃ c ≠ 0,
      ∀ C k f φ, HasWeight k φ → Represents C k f φ → φ X q = c ^ k * w (𝒳.val f / M.logForm C ^ k) := by
  obtain ⟨M, hM⟩ := 𝒳.exists_localModel (trivialLevel P) w hg
  obtain ⟨q', hq', smooth, -⟩ := r.exists_frame hg hM
  obtain ⟨A, hdet, hA⟩ := q.exists_matrix q'
  exact ⟨_, M, hM, smooth, _, hdet, fun C k f φ hφ h => by rw [hφ X q q' A hA, h.2 _ M w _ X r q' hM hq']⟩

theorem exists_denominator {V : Submodule Qbar 𝒳.F} (hV : ∀ f, f ∈ V ↔ IsCuspidal C k f)
    (free : ∀ (N) (M : 𝒳.LocalModel N) w u, M.HasCentre w u → u M.boundary ≠ 0 →
      ∃ f, IsCuspidal C k f ∧ w (𝒳.val f / M.logForm C ^ k) ≠ 0)
    (r : 𝒳.Specialization w (α⁻¹ • X)) (q : X.Frame) : ∃ γ ∈ V, γ ≠ 0 ∧ ∀ f : V,
      f / γ ∈ (w.comap 𝒳.val).ring ∧
        ∀ φ, HasWeight k φ → Represents C k f (pullback α φ) → φ X q = w.comap 𝒳.val (f / γ) := by
  obtain ⟨N, M, hM, smooth, c, hc, value⟩ := exists_localValue hg r q
  obtain ⟨γ, hγ, normalised⟩ : ∃ γ ∈ V, w (𝒳.val γ / M.logForm C ^ k) = (c ^ k)⁻¹ := by
    obtain ⟨f, hf, h0⟩ := free N M w _ hM smooth
    exact ⟨((c ^ k)⁻¹ / w (𝒳.val f / M.logForm C ^ k)) • f, V.smul_mem _ ((hV f).2 hf), by
      rw [map_smul, smul_div_assoc, w.value_smul, div_mul_cancel₀ _ h0]⟩
  have unit := normalised.trans_ne (inv_ne_zero (pow_ne_zero k hc))
  obtain ⟨hγ0, h0⟩ := div_ne_zero_iff.1 (w.ne_zero_of_value_ne_zero unit)
  refine ⟨γ, hγ, by simpa using hγ0, fun f => ?_⟩
  have hf := ((hV f).1 f.2 N M w _ hM).1
  rw [Point.mem_comap, Point.value_comap, map_div₀, ← div_div_div_cancel_right₀ h0]
  refine ⟨w.div_mem hf unit, fun φ hφ h => ?_⟩
  have : pullback α⁻¹ (pullback α φ) X q = _ := value C k f (pullback α φ) (fun X => hφ (α • X)) h
  rw [w.value_div hf unit, normalised, div_inv_eq_mul, mul_comm, ← this]
  simp

variable [Fact p.Prime] [Rigidity.RiemannExistence] (hP : IsProSurfaceGroup p g P)
include hP

variable (𝒳) in
theorem exists_coordinates_mem : ∃ C : Coordinates 𝒳.K (3 * g - 3), ∀ i, C.x i ∈ 𝒳.val.range :=
  let ⟨_, C, h⟩ := 𝒳.exists_coordinates (trivialLevel P) hg hP
  ⟨C, fun i => ⟨_, (h i).2⟩⟩

theorem eventually_isRegularAtLevel (hφ : HasWeight k φ) (h : ∃ N, IsRegularAtLevel N φ) :
    ∀ᶠ N in atBot, IsRegularAtLevel N φ :=
  let ⟨N, hN⟩ := h
  (eventually_le_atBot N).mono fun _ => isRegularAtLevel_mono hg hP hφ hN

theorem isCuspForm_add (hφ : IsCuspForm k φ) (hψ : IsCuspForm k ψ) : IsCuspForm k (φ + ψ) := by
  have := hφ.2.1.nonempty
  refine ⟨fun X q q' M hM => by simp [hφ.1 X q q' M hM, hψ.1 X q q' M hM, mul_add],
    Eventually.exists (f := atBot) ?_, fun ι => supNorm_add_lt_top hφ.1 hψ.1 (hφ.2.2 ι) (hψ.2.2 ι)⟩
  filter_upwards [eventually_isRegularAtLevel hg hP hφ.1 hφ.2.1,
    eventually_isRegularAtLevel hg hP hψ.1 hψ.2.1] with N h h' 𝒞 h𝒞
  obtain ⟨⟨a, ha⟩, b, hb⟩ := And.intro (h 𝒞 h𝒞) (h' 𝒞 h𝒞)
  exact ⟨a + b, fun t X q ht => by simp [ha t X q ht, hb t X q ht]⟩

theorem isCuspForm_piecewise [DecidablePred (· ∈ B)] (hB : IsUnionOfComponents B) (hφ : IsCuspForm k φ)
    (hψ : IsCuspForm k ψ) : IsCuspForm k (B.piecewise φ ψ) := by
  have := hφ.2.1.nonempty
  refine ⟨fun X q q' M hM => ?_, Eventually.exists (f := atBot) ?_,
    fun ι => (iSup_le fun X => ?_).trans_lt (max_lt (hφ.2.2 ι) (hψ.2.2 ι))⟩
  · by_cases hX : X ∈ B <;> simp [hX, hφ.1 X q q' M hM, hψ.1 X q q' M hM]
  · filter_upwards [eventually_isRegularAtLevel hg hP hφ.1 hφ.2.1, eventually_isRegularAtLevel hg hP hψ.1 hψ.2.1,
      eventually_isRegularAtLevel (k := 0) hg hP (by simp [HasWeight]) hB] with N h h' hB 𝒞 h𝒞
    obtain ⟨⟨a, ha⟩, b, hb⟩ := And.intro (h 𝒞 h𝒞) (h' 𝒞 h𝒞)
    obtain ⟨e, he⟩ := hB 𝒞 h𝒞
    refine ⟨e * (a - b) + b, fun t X q ht => ?_⟩
    by_cases hX : X ∈ B <;> simp [hX, ha t X q ht, hb t X q ht, ← he t X q ht]
  · by_cases hX : X ∈ B
    · exact le_max_of_le_left (le_iSup_of_le X (by simp only [B.piecewise_eq_of_mem _ _ hX, le_rfl]))
    · exact le_max_of_le_right (le_iSup_of_le X (by simp only [B.piecewise_eq_of_notMem _ _ hX, le_rfl]))

variable (h : ∀ 𝒳 : GenericCurve g P, 𝒳.HasPrymLevels p)
include h

variable (X) in
theorem exists_inUnitBall (ι : Qbar →+* ℂ) : ∃ q : X.Frame, q.InUnitBall ι := by
  obtain ⟨𝒳, hX⟩ := exists_specialization X hg hP
  obtain ⟨C, hC⟩ := exists_coordinates_mem 𝒳 hg hP
  obtain ⟨c, _, hc⟩ := IsCuspidal.exists_bound (k := 1) (f := 0) hg hP (h 𝒳) hC (by simp [IsCuspidal])
  have := (hc 0 (by simp [HasWeight]) (by simp [Represents, GenericCurve.IsRegular])).1 ι
  simpa using ((iInf_le_supNormOn (α := 1) (X := X) (φ := 0) hX).trans this).trans_lt ENNReal.ofReal_lt_top

theorem mem_cuspForms_iff : φ ∈ cuspForms g P k ↔ IsCuspForm k φ := by
  refine ⟨fun hφ => ?_, fun hφ => Submodule.subset_span hφ⟩
  induction hφ using Submodule.span_induction with
  | mem _ hφ => exact hφ
  | zero => exact ⟨by simp [HasWeight], ⟨trivialLevel P, fun _ _ => ⟨0, by simp⟩⟩, fun ι =>
      supNorm_lt_top_iff.2 ⟨0, fun X => by simpa using exists_inUnitBall X hg hP h ι⟩⟩
  | add _ _ _ _ hφ hψ => exact isCuspForm_add hg hP hφ hψ
  | smul a _ _ hφ => exact isCuspForm_smul hφ a

theorem exists_isCuspidal (hC : ∀ i, C.x i ∈ 𝒳.val.range) (hk : 0 < k) (hφ : IsCuspForm k φ) :
    ∃ f, IsCuspidal C k f ∧ Represents C k f φ := by
  obtain ⟨hφ, ⟨N, hN⟩, bounded⟩ := hφ
  obtain ⟨f, hf, -⟩ := exists_represents hg hP (h 𝒳) C hC hφ hN
  have : IsAlgClosure ℚ Qbar := AlgebraicClosure.instIsAlgClosure ℚ
  let ι := (IsAlgClosed.lift : Qbar →ₐ[ℚ] ℂ).toRingHom
  exact ⟨f, hf.isCuspidal hg hP (h 𝒳) hC hφ hk ι
    (lt_of_le_of_lt (iSup_le fun _ => iSup₂_le fun X _ => le_iSup_of_le X le_rfl) (bounded ι)), hf⟩

variable (α) in
theorem exists_isCuspForm (hC : ∀ i, C.x i ∈ 𝒳.val.range) {f : 𝒳.F} (hf : IsCuspidal C k f) :
    ∃ φ, IsCuspForm k φ ∧ Represents C k f (pullback α φ) := by
  obtain ⟨N, hN⟩ := GenericCurve.IsRegular.exists_rule hg hP (h 𝒳) C hC fun N M w t ht _ => (hf N M w t ht).1
  obtain ⟨φ, hφ, regular, represents, support⟩ := hN N le_rfl
  obtain ⟨c, _, hc⟩ := hf.exists_bound hg hP (h 𝒳) hC
  refine ⟨_, isCuspForm_pullback α⁻¹ ⟨hφ, ⟨N, regular⟩, fun ι => ?_⟩, by simpa⟩
  refine ((iSup_le fun Y => ?_).trans ((hc φ hφ represents).1 ι)).trans_lt ENNReal.ofReal_lt_top
  by_cases h0 : φ Y = 0
  · obtain ⟨q, hq⟩ := exists_inUnitBall Y hg hP h ι
    exact iInf₂_le_of_le q hq (by simp [h0])
  · obtain ⟨w, X, e, β, hX, he, hβ⟩ := support Y h0
    exact (iInf_le_supNormOn (inv_smul_mem_curves ⟨w, hX⟩ he)).trans_eq
      (congrArg _ (pullback_eq_self regular hβ))

variable (𝒳) in
theorem exists_isUnionOfComponents (N₀ : OpenNormalSubgroup P) :
    ∃ N ≤ N₀, IsUnionOfComponents {X | ∃ α ∈ congruenceSubgroup N, α • X ∈ curves 𝒳} := by
  obtain ⟨C, hC⟩ := exists_coordinates_mem 𝒳 hg hP
  obtain ⟨N, hN⟩ := GenericCurve.IsRegular.exists_rule (k := 0) (f := 1) hg hP (h 𝒳) C hC
    (by simp [GenericCurve.IsRegular])
  obtain ⟨χ, hχ, regular, represents, support⟩ := hN (N₀ ⊓ N) inf_le_right
  refine ⟨N₀ ⊓ N, inf_le_left, N₀ ⊓ N, ?_⟩
  convert regular using 3 with Y q
  by_cases hY : Y ∈ {X | ∃ α ∈ congruenceSubgroup (N₀ ⊓ N), α • X ∈ curves 𝒳}
  · rw [Set.indicator_of_mem hY]
    obtain ⟨α, hα, w, ⟨r⟩⟩ := hY
    obtain ⟨_, M, -, -, c, -, value⟩ := exists_localValue hg r q
    rw [← pullback_eq_self regular hα]
    exact ((value C 0 1 χ hχ represents).trans (by simp)).symm
  · rw [Set.indicator_of_notMem hY]
    by_contra h0
    obtain ⟨w, X, e, β, hX, he, hβ⟩ := support Y fun h => h0 (congrFun h q).symm
    exact hY ⟨_, (congruenceSubgroup _).inv_mem (x := β) hβ, inv_smul_mem_curves ⟨w, hX⟩ he⟩

theorem Transversal.exists_isUnionOfComponents (T : Transversal 𝒳) {s : T.carrier} {U : Set T.carrier}
    (hU : U ∈ 𝓝 s) : ∃ B, IsUnionOfComponents B ∧ (∀ᶠ t in 𝓝 s, ∀ X, t.1⁻¹ • X ∈ curves 𝒳 → X ∈ B) ∧
      ∀ X ∈ B, ∃ t ∈ U, t.1⁻¹ • X ∈ curves 𝒳 := by
  have := compactSpace_aut hP
  have := isTopologicalGroup_aut hP
  obtain ⟨O, hOU, hO, hs⟩ := mem_nhds_iff.1 hU
  have compact := ((isClosed_stabilizer 𝒳 hg hP).prod hO.isClosed_compl).isCompact.image
    (f := fun x => x.1 * (x.2.1⁻¹ * s.1)) (by fun_prop)
  obtain ⟨N₀, -, hN₀⟩ := (hasBasis_nhds 1 hP).mem_iff.1 <| compact.isClosed.compl_mem_nhds <| by
    rintro ⟨⟨α, t⟩, ⟨hα, ht⟩, e⟩
    obtain rfl : t = s :=
      (T.existsUnique s).unique (inv_eq_of_mul_eq_one_right e ▸ inv_mem hα) (by simp)
    exact ht hs
  obtain ⟨N, hN, hB⟩ := Components.exists_isUnionOfComponents 𝒳 hg hP h N₀
  refine ⟨_, hB.preimage s.1⁻¹, ?_, fun X ⟨α, hα, hX⟩ => ?_⟩
  · filter_upwards [((isOpen_congruenceSubgroup N hP).preimage (f := fun t : T.carrier => t.1⁻¹ * s.1)
      (by fun_prop)).mem_nhds (by simp)] with t ht X hX
    exact ⟨_, ht, by simpa [mul_smul]⟩
  · rw [smul_smul] at hX
    obtain ⟨t, ht, -⟩ := T.existsUnique_smul_mem hg hP ⟨_, hX⟩
    exact ⟨t, hOU <| by_contra fun htO => hN₀ (a := α) (congruenceSubgroup_mono hN hα)
      ⟨(_, t), ⟨(smul_mem_iff_mem_stabilizer hg hP ht).1 hX, htO⟩, by simp [mul_assoc]⟩, ht⟩

theorem Transversal.mem_cuspForms (T : Transversal 𝒳) (support : ∀ X ∉ orbit 𝒳, ψ X = 0)
    (near : ∀ s : T.carrier, ∃ φ, IsCuspForm k φ ∧ ∀ᶠ t in 𝓝 s, ∀ X, t.1⁻¹ • X ∈ curves 𝒳 → ψ X = φ X) :
    ψ ∈ cuspForms g P k := by
  classical
  choose φ hφ near using near
  choose B hB large small using fun s => T.exists_isUnionOfComponents hg hP h (near s)
  have glue (I : Finset T.carrier) : IsCuspForm k fun X => if ∃ s ∈ I, X ∈ B s then ψ X else 0 := by
    induction I using Finset.induction with
    | empty => convert (mem_cuspForms_iff (k := k) hg hP h).1 (zero_mem _); simp
    | insert s I _ hI =>
      convert isCuspForm_piecewise hg hP (hB s) (hφ s) hI using 2 with X
      by_cases hX : X ∈ B s
      · obtain ⟨t, ht, htX⟩ := small s X hX
        simp [-Subtype.exists, hX, ht X htX]
      · simp [-Subtype.exists, hX]
  obtain ⟨I, hI⟩ := CompactSpace.elim_nhds_subcover _ large
  convert (mem_cuspForms_iff hg hP h).2 (glue I) using 2 with X
  refine left_eq_ite_iff.2 fun hX => support X fun hX' => hX ?_
  obtain ⟨t, ht, -⟩ := T.existsUnique_smul_mem hg hP hX'
  obtain ⟨s, hs, hst⟩ := Set.mem_iUnion₂.1 (hI.ge (Set.mem_univ t))
  exact ⟨s, hs, hst X ht⟩

end MainClauses.AnabelianReciprocity.Forms.Moduli.Components
