import Gln.AnabelianGeometry.ReciprocityLaw.Prym.Steps
import Gln.AnabelianGeometry.ReciprocityLaw.Prym.Basic
import Gln.AnabelianGeometry.ReciprocityLaw.Prym.SpecialiseInertia
import Gln.AnabelianGeometry.ReciprocityLaw.Prym.SpecialiseTrivial
import Gln.AnabelianGeometry.ReciprocityLaw.GaloisRepresentations.InductionPlaces
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part05.Lemmas.Part02

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Prym.Specialise
open Filter Topology IntermediateField

section groups
variable {G Q : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [Group Q]
  [TopologicalSpace Q] [IsTopologicalGroup Q]

theorem exists_pow_mem_of_mem_nhds [CompactSpace G] (U : Subgroup G) (hU : (U : Set G) ∈ 𝓝 1) :
    ∃ k : ℕ, k ≠ 0 ∧ ∀ a, a ^ k ∈ U := by
  have := U.quotient_finite_of_isOpen (U.isOpen_of_mem_nhds hU)
  have := Subgroup.finiteIndex_of_finite_quotient (H := U)
  exact ⟨U.normalCore.index, Subgroup.FiniteIndex.index_ne_zero,
    fun a => U.normalCore_le (U.normalCore.pow_index_mem a)⟩

omit [IsTopologicalGroup Q] in
theorem eventually_exists_preimage [CompactSpace G] [T2Space Q] {f : G →* Q} (hf : Continuous f)
    {P : G → Prop} (hP : ∀ᶠ a in 𝓝 1, P a) : ∀ᶠ σ in 𝓝 1, σ ∈ f.range → ∃ a, P a ∧ f a = σ := by
  have hc : Continuous f.rangeRestrict := hf.subtype_mk _
  have := (MonoidHom.isOpenQuotientMap_of_isQuotientMap
    (hc.isClosedMap.isQuotientMap hc f.rangeRestrict_surjective)).isOpenMap.image_mem_nhds hP
  rw [map_one] at this
  obtain ⟨V, hV, hle⟩ := (mem_nhds_subtype _ _ _).1 this
  filter_upwards [hV] with σ hσ hrange
  exact (hle (a := ⟨σ, hrange⟩) hσ).imp fun _ h => ⟨h.1, congrArg Subtype.val h.2⟩

def fixingCosets (ρ : G →* MulAut Q) (S : Set Q) (H : Subgroup Q) : Subgroup G where
  carrier := {a | ∀ z ∈ S, ∀ y, z⁻¹ * ρ a y ∈ H ↔ z⁻¹ * y ∈ H}
  one_mem' := by simp
  mul_mem' ha hb z hz y := by rw [map_mul, MulAut.mul_apply, ha z hz, hb z hz]
  inv_mem' ha z hz y := by rw [← ha z hz]; simp

omit [IsTopologicalGroup G] in
theorem isClosed_fixingCosets {ρ : G →* MulAut Q} (hρ : ∀ y, Continuous (ρ · y)) (S : Set Q)
    {H : Subgroup Q} (hH : IsOpen (H : Set Q)) : IsClosed (fixingCosets ρ S H : Set G) := by
  have : (fixingCosets ρ S H : Set G) = ⋂ z ∈ S, ⋂ y, {a | z⁻¹ * ρ a y ∈ H ↔ z⁻¹ * y ∈ H} := by
    ext a
    simp only [Set.mem_iInter]
    rfl
  refine this ▸ isClosed_biInter fun z _ => isClosed_iInter fun y => ?_
  have hc := (hρ y).const_mul z⁻¹
  by_cases h : z⁻¹ * y ∈ H <;> simp only [h, iff_true, iff_false]
  exacts [(H.isClosed_of_isOpen hH).preimage hc, hH.isClosed_compl.preimage hc]

omit [IsTopologicalGroup G] in
theorem fixingCosets_mem_nhds [CompactSpace Q] {ρ : G →* MulAut Q}
    (hρ : Continuous fun z : G × Q => ρ z.1 z.2) (S : Set Q) {H : Subgroup Q}
    (hH : IsOpen (H : Set Q)) : (fixingCosets ρ S H : Set G) ∈ 𝓝 1 := by
  have : ∀ᶠ a in 𝓝 1, ∀ y ∈ Set.univ, y⁻¹ * ρ a y ∈ H :=
    isCompact_univ.eventually_forall_of_forall_eventually fun y _ =>
      (hH.preimage (continuous_snd.inv.mul hρ)).mem_nhds (by simp)
  filter_upwards [this] with a ha z _ y
  simpa [mul_assoc] using H.mul_mem_cancel_right (y := z⁻¹ * y) (ha y trivial)

end groups

variable {K : Type} [Field K] {X : Extension K} {p : ℕ} [Fact p.Prime] {O : Subgroup X.E} {n : ℕ}

theorem part_eq_zero (hO : X.IsCover O) {θ l : X.E → ℂ_[p]} {k : ℕ} (hθ : IsCharacter O θ)
    (hk : ∀ x ∈ O, θ x ^ n ^ k = 1) (hl : l ∈ part θ) {m : X.Δ}
    (hm : ∀ H, SolvableBelow (n * p) (O.subgroupOf X.Δ) H → m ∈ H) : θ m = 1 ∧ l m = 0 := by
  have : CompactSpace X.Δ := isCompact_iff_compactSpace.1 X.isCover_Δ.isCompact
  let H := hθ.ker.subgroupOf X.Δ
  have hopen : IsOpen (H : Set X.Δ) := (Extension.isCover_iff.1 (hθ.isCover_ker hO)).2
  have : CompactSpace H := isCompact_iff_compactSpace.1 (H.isClosed_of_isOpen hopen).isCompact
  have hH : SolvableBelow (n * p) (O.subgroupOf X.Δ) H := by
    refine .step k .refl (fun _ h => hθ.ker_le h) hopen
      (fun a (ha : a.1 ∈ O) b (hb : b.1 ∈ O) => show θ (a * b * a.1⁻¹ * b.1⁻¹) = 1 from ?_)
      fun a (ha : a.1 ∈ O) => show θ (a.1 ^ _) = 1 from ?_
    · rw [hθ.map_mul_right _ (O.inv_mem hb), hθ.map_conj ha, hθ.map_inv,
        mul_inv_cancel₀ (hθ.ne_zero hb)]
    · rw [hθ.map_pow ha, mul_pow, pow_mul, hk _ ha, one_pow]
  have hadd : IsAdditiveOn (⊤ : Subgroup H) fun a : H => l a :=
    ⟨hl.2.1.continuousOn.comp (by fun_prop) fun a _ => a.2, fun a _ b _ => hl.2.1.map_mul _ a.2 _ b.2⟩
  refine ⟨hm H hH, ProPGrothendieck.AbsoluteGenusZero.eq_zero_of_forall_norm_lt fun ε hε => ?_⟩
  obtain ⟨U, _, hU, ⟨j, hj⟩, hmem⟩ := ProPGrothendieck.AbsoluteGenusZero.exists_open_normal_subgroup_norm_lt (continuousOn_univ.1 hadd.continuousOn)
    (fun a b => hadd.map_mul a trivial b trivial) hε
  have hcomm (a b : H) : a * b * a⁻¹ * b⁻¹ ∈ U := by
    rwa [hmem, hadd.map_mul _ trivial _ trivial, hadd.map_conj trivial trivial,
      hadd.map_inv trivial, add_neg_cancel, norm_zero]
  have hpow (a : H) : a ^ (n * p) ^ j ∈ U := by
    rw [mul_pow, pow_mul, ← hj]
    exact U.pow_index_mem _
  obtain ⟨a, ha, rfl⟩ := hm _ (hH.step j (Subgroup.map_subtype_le U) (hopen.isOpenMap_subtype_val _ hU)
    (fun a ha b hb => ⟨_, hcomm ⟨a, ha⟩ ⟨b, hb⟩, rfl⟩) fun a ha => ⟨_, hpow ⟨a, ha⟩, rfl⟩)
  exact (hmem a).1 ha

theorem isTranscendenceBasis_of_curve {κ Ω : Type} [Field κ] [Field Ω] [Algebra κ Ω]
    {M : IntermediateField κ Ω} (hM : ProPGrothendieck.Cv M ∅) {x : Ω} (hx : Transcendental κ x) :
    IsTranscendenceBasis κ fun _ : Unit => x := by
  have := hM.2.2.2.1
  refine (algebraicIndependent_unique_type_iff.2 hx).isTranscendenceBasis_of_trdeg_le_of_finite ?_
  simp [← trdeg_add_eq κ M (A := Ω), hM.2.1, trdeg_eq_zero]

theorem exists_open_action (Y : LocalCurve X p) (L : Type) [Field L] [Algebra L Y.Ω] [IsGalois L Y.Ω]
    (hL : ∀ γ : Y.Ω ≃ₐ[L] Y.Ω, ∃ g : RingAut (PadicAlgCl p), ∀ c,
      γ (algebraMap _ Y.Ω c) = algebraMap _ Y.Ω (g c)) :
    ∃ (Γ : Subgroup (Y.Ω ≃ₐ[L] Y.Ω)) (ρ : Γ →* MulAut X.Δ), (Γ : Set (Y.Ω ≃ₐ[L] Y.Ω)) ∈ 𝓝 1 ∧
      (Continuous fun z : Γ × X.Δ => ρ z.1 z.2) ∧
      ∀ (a : Γ) c, ProPGrothendieck.CurveTowers.ActsByRelation Y.h a.1.toRingEquiv c ↔ ∀ y, c y (ρ a y) := by
  have hgroup := Y.group
  generalize Y.h = h at hgroup ⊢
  generalize Y.M = M at h hgroup ⊢
  obtain ⟨B, rfl⟩ := hgroup.1.1
  let Γ := _root_.fixingSubgroup (Y.Ω ≃ₐ[L] Y.Ω) (B : Set Y.Ω)
  obtain ⟨-, ρ, -, -, hρ⟩ := ProPGrothendieck.MotivicMarkedExtensions.T1.E.ci_act hgroup
    ((MulSemiringAction.toRingAut _ Y.Ω).comp Γ.subtype) (fun a z hz => a.2 ⟨z, hz⟩)
    (fun a => hL a.1) fun z => (ProPGrothendieck.CurveTowers.e1_gal (A := L) z).comp_continuous continuous_subtype_val
  exact ⟨Γ, ρ, (ProPGrothendieck.mem_nhds_one_galois_iff_exists_finset _).2 ⟨B, fun _ h z => h z.1 z.2⟩, hρ⟩

variable [NumberField K]

theorem exists_closed_subgroup (hdec : DecompositionSurjects) (Y : LocalCurve X p)
    {O : Subgroup X.Δ} (hO : IsOpen (O : Set X.Δ)) (hn : n ≠ 0) :
    ∃ (N : Subgroup (GaloisGroup K)) (k : ℕ), IsClosed (N : Set (GaloisGroup K)) ∧ k ≠ 0 ∧
      (∀ᶠ v : Place K in cofinite, ∀ σ, IsInertia v σ → σ ^ k ∈ N) ∧
      ∀ T : Finset Y.Ω, ∀ᶠ e : X.E in 𝓝 1, X.proj e ∈ N → ∃ (γ : RingAut Y.Ω) (α : X.Δ → X.Δ),
        (∀ z ∈ T, γ z = z) ∧ ProPGrothendieck.CurveTowers.ExtendsImageOnConstants Y.ι X.proj γ e ∧ (∀ c, ProPGrothendieck.CurveTowers.ActsByRelation Y.h γ c → ∀ y, c y (α y)) ∧
        ∀ y ∈ O, ∀ H, SolvableBelow n O H → y⁻¹ * α y ∈ H := by
  classical
  obtain ⟨hM, hh, hsurj, hker, -⟩ := Y.group
  have := hM.2.2.2.1
  have : CompactSpace X.Δ := isCompact_iff_compactSpace.1 X.isCover_Δ.isCompact
  obtain ⟨x, c, hx, hdec⟩ := hdec _ _ _ Y.M Y.h O hM hh hker.ge hO
  replace hx := isTranscendenceBasis_of_curve hM hx
  obtain ⟨L, _, _, _, r, hr, hconst, hlift⟩ := exists_inertia_lifts Y.ι hx
  obtain ⟨Γ, ρ, hΓ, hρ, hact⟩ := exists_open_action Y L hconst
  have : CompactSpace Γ :=
    isCompact_iff_compactSpace.1 (Γ.isClosed_of_isOpen (Γ.isOpen_of_mem_nhds hΓ)).isCompact
  let W : Subgroup Γ := ⨅ H : {H // SolvableBelow n O H}, fixingCosets ρ O H.1
  have : CompactSpace W := isCompact_iff_compactSpace.1 <| IsClosed.isCompact (s := (W : Set Γ)) <| by
    rw [Subgroup.coe_iInf]
    exact isClosed_iInter fun H =>
      isClosed_fixingCosets (fun y => hρ.comp (.prodMk_left y)) _ (H.2.isOpen_of_base hO)
  have hrc : Continuous r := ProPGrothendieck.CurveTowers.e1_cont _ fun γ y =>
    ((ProPGrothendieck.CurveTowers.e1_gal (algebraMap _ Y.Ω (Y.ι y))).eventually_eq γ).mono fun _ h =>
      Y.ι.injective ((algebraMap _ Y.Ω).injective (by rwa [hr, hr]))
  have hval : Continuous fun a : W => a.1.1 := by fun_prop
  let f : W →* GaloisGroup K := r.comp (Γ.subtype.comp W.subtype)
  have hf : Continuous f := hrc.comp hval
  obtain ⟨i, hi₀, hi⟩ := exists_pow_mem_of_mem_nhds Γ hΓ
  obtain ⟨j, hj₀, hj⟩ := exists_pow_mem_of_mem_nhds _ (fixingCosets_mem_nhds hρ {1} hO)
  refine ⟨f.range, i * j, (isCompact_range hf).isClosed, mul_ne_zero hi₀ hj₀, ?_, fun T => ?_⟩
  · filter_upwards [hlift (insert (n : PadicAlgCl p)⁻¹ c)] with v hv σ hσ
    obtain ⟨A, R, τ, hc, hA, hR, hτ, rfl⟩ := hv σ hσ
    rw [Finset.coe_insert, Set.insert_subset_iff] at hc
    have hunit : R.valuation n = 1 := by
      rw [← map_natCast (algebraMap (PadicAlgCl p) Y.Ω), ProPGrothendieck.SurfaceActionWeightCriterion.valuation_map_eq_one_iff hR.1]
      exact (A.valuation_eq_one_iff n).1 (.of_mul_eq_one ⟨_, hc.1⟩ (Subtype.ext (by simp [hn])))
    let a : Γ := ⟨τ ^ i, hi τ⟩ ^ j
    have haO (y) : ρ a y ∈ O ↔ y ∈ O := by simpa only [inv_one, one_mul] using hj _ 1 rfl y
    refine ⟨⟨a, Subgroup.mem_iInf.2 fun ⟨H, hH⟩ z hz => hsurj.forall.2 fun u => ?_⟩,
      by simp [f, a, pow_mul]⟩
    by_cases hu : Y.h u ∈ O
    · simpa [mul_assoc] using H.mul_mem_cancel_right (y := z⁻¹ * Y.h u) <|
        inv_mul_mem_of_inertia hx hR hunit hh hO (hdec A R n · hc.2 hA hR hunit)
          (inertia_pow (inertia_pow hτ i) j) (ρ := (ρ a).toMonoidHom) (hρ.comp (.prodMk_right a))
          (fun y => (haO y).2) ((hact a fun y z => z = ρ a y).2 fun _ => rfl) hH hu
    · have hmem (y) (h : z⁻¹ * y ∈ H) : y ∈ O := (O.mul_mem_cancel_left (O.inv_mem hz)).1 (hH.le_base h)
      exact iff_of_false (fun h => hu ((haO _).1 (hmem _ h))) (hu ∘ hmem _)
  have hT : ∀ᶠ a : W in 𝓝 1, ∀ z ∈ T, a.1.1 z = z := (eventually_all_finset T).2 fun z _ =>
    ((ProPGrothendieck.CurveTowers.e1_gal z).comp_continuous hval).eventually_eq 1
  filter_upwards [(X.continuous.tendsto' 1 1 (map_one _)).eventually
    (eventually_exists_preimage hf hT)] with e he hN
  obtain ⟨a, haT, hae⟩ := he hN
  obtain ⟨g, hg⟩ := hconst a.1.1
  refine ⟨a.1.1.toRingEquiv, ρ a.1, haT, ⟨g, hg, fun y => (algebraMap _ Y.Ω).injective ?_⟩,
    fun c => (hact a.1 c).1, fun y hy H hH => (Subgroup.mem_iInf.1 a.2 ⟨H, hH⟩ y hy y).2 (by simp)⟩
  rw [← hae, ← hg]
  exact hr _ y

theorem specialisation_of (hdec : DecompositionSurjects) : Specialisation := by
  intro K _ _ X p _ Y O n hO hn
  obtain ⟨N, k, hN, hk, hinertia, hlift⟩ := exists_closed_subgroup (n := n * p) hdec Y
    (Extension.isCover_iff.1 hO).2 (mul_ne_zero hn (NeZero.ne p))
  refine ⟨N.normalCore, inferInstance, N.normalCore_isClosed hN,
    hinertia.mono fun v hv σ hσ => ⟨k, hk, fun c => ?_⟩, fun θ j hθ hj ⟨T, hT⟩ => ?_⟩
  · simpa only [inv_inv, conj_pow] using hv _ (Galois.InductionPlaces.isInertia_conj hσ c⁻¹)
  filter_upwards [hT, hlift T, hθ.eventually_conj_eq hO] with e hrigid he hconj hmem l hl
  obtain ⟨γ, α, hγT, hγ, hact, hα⟩ := he (N.normalCore_le hmem)
  rw [conj_eq_self_iff] at hconj ⊢
  intro y
  obtain hy | hy := ne_or_eq (θ y) 1
  · rw [hl.1 y hy, hl.1 _ (by rwa [hconj])]
  lift y to X.Δ using hO.le_Δ (hθ.mem_of_eq_one hy)
  obtain ⟨h₁, h₀⟩ := part_eq_zero hO hθ hj hl (hα y (hθ.mem_of_eq_one hy))
  have := hl.2.1.map_mul y hy _ h₁
  rwa [h₀, add_zero, ← Subgroup.coe_mul, mul_inv_cancel_left,
    hact _ (hrigid γ hγT hγ) y hy l hl] at this

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Prym.Specialise
