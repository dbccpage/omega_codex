import Gln.AnabelianGeometry.ProPReciprocityLaw.Cusps.Defs
import Gln.AnabelianGeometry.ProPReciprocityLaw.Descent.Examples

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Cusps
open Filter Topology Function Forms.Rigidity Descent Descent.Models
open AnabelianReciprocityLaw (Extension surfaceWord)

variable {p g n : ℕ} {K k : Type} [Field K] [Field k] [Algebra K k] {X₀ X : Extension K}

structure ProPQuotient (p : ℕ) (X₀ X : Extension K) where
  hom : X₀.E →* X.E
  continuous : Continuous hom
  proj_apply : ∀ e, X.proj (hom e) = X₀.proj e
  map : X₀.Δ.map hom = X.Δ
  eq_one_iff : ∀ γ : X₀.Δ, hom γ = 1 ↔ ∀ N : OpenNormalSubgroup X₀.Δ, IsPGroup p (X₀.Δ ⧸ N.toSubgroup) → γ ∈ N
  cuspGroups : X.cuspGroups = Subgroup.map hom '' X₀.cuspGroups

variable (p X₀) in
theorem exists_proPQuotient : ∃ X, Nonempty (ProPQuotient p X₀ X) := by
  obtain ⟨R, le, _, closed, hR⟩ := Examples.exists_kernel p X₀.Δ ⊥ (isClosed_singleton.preimage X₀.continuous)
  have := Forms.HyperbolicCurveLGroup.totallyDisconnected_quotient R closed
  exact ⟨{
      E := X₀.E ⧸ R
      proj := QuotientGroup.lift R _ le
      continuous := (QuotientGroup.isQuotientMap_mk R).continuous_iff.2 X₀.continuous
      surjective := QuotientGroup.lift_surjective_of_surjective _ _ X₀.surjective _
      cuspGroups := Subgroup.map (QuotientGroup.mk' R) '' X₀.cuspGroups },
    QuotientGroup.mk' R, QuotientGroup.continuous_mk, fun _ => rfl, (QuotientGroup.ker_lift R _ le).symm,
    fun γ => (QuotientGroup.eq_one_iff γ.1).trans (by simpa using hR γ), rfl⟩

namespace ProPQuotient

section groups
variable {G H : Type} [Group G] [TopologicalSpace G] [CompactSpace G] [Group H] [TopologicalSpace H] [T2Space H]

theorem isProSurfacePresentation_comp {π : G →ₜ* H} (hπ : Surjective π) (hH : IsProPGroup p H)
    (ker : ∀ x, π x = 1 → ∀ N : OpenNormalSubgroup G, IsPGroup p (G ⧸ N.toSubgroup) → x ∈ N)
    {a b : Fin g → G} {c : Fin n → G} (word : surfaceWord a b c = 1)
    (h : ∀ (Q : Type) [Group Q] [Finite Q] (a' b' : Fin g → Q) (c' : Fin n → Q), IsPGroup p Q →
      surfaceWord a' b' c' = 1 → ∃! f : G →* Q, IsLocallyConstant f ∧ f ∘ a = a' ∧ f ∘ b = b' ∧ f ∘ c = c') :
    IsProSurfacePresentation p (π ∘ a) (π ∘ b) (π ∘ c) := by
  refine ⟨hH, ?_, fun Q _ _ a' b' c' hQ hw => ?_⟩
  · rw [← map_one π, ← word]
    simp [surfaceWord, map_list_prod, comp_def]
  obtain ⟨f, ⟨hf, values⟩, unique⟩ := h Q a' b' c' hQ hw
  let _ : TopologicalSpace Q := ⊥
  have : DiscreteTopology Q := ⟨rfl⟩
  obtain ⟨φ, hφ⟩ := exists_factor_of_ker_le hπ ⟨f, hf.continuous⟩ fun x hx =>
    ker x hx ⟨⟨f.ker, hf {1}⟩, f.normal_ker⟩ (hQ.of_injective _ (QuotientGroup.kerLift_injective f))
  have e : ⇑f = φ ∘ π := congrArg DFunLike.coe hφ.symm
  refine ⟨φ.toMonoidHom, ⟨(IsLocallyConstant.iff_continuous _).2 φ.continuous, by rwa [e] at values⟩,
    fun ψ hψ => MonoidHom.ext (hπ.forall.2 fun x => .trans ?_ (congrFun e x))⟩
  exact DFunLike.congr_fun (unique (ψ.comp π.toMonoidHom) ⟨hψ.1.comp_continuous π.continuous, hψ.2⟩) x

theorem map_closure_zpowers [IsTopologicalGroup G] [IsTopologicalGroup H] {f : G →* H} (hf : Continuous f) (x : G) :
    (Subgroup.zpowers x).topologicalClosure.map f = (Subgroup.zpowers (f x)).topologicalClosure := by
  rw [← f.map_zpowers]
  exact SetLike.coe_injective (hf.isClosedMap.closure_image_eq_of_continuous hf _).symm

end groups

variable (q : ProPQuotient p X₀ X)

theorem surjective : Surjective q.hom := fun e => by
  obtain ⟨e₀, h⟩ := X₀.surjective (X.proj e)
  obtain ⟨d, -, hd⟩ := q.map.ge (show e * (q.hom e₀)⁻¹ ∈ X.Δ by simp [q.proj_apply, h])
  exact ⟨d * e₀, by simp [hd]⟩

def geometricHom : X₀.Δ →ₜ* X.Δ :=
  ⟨(q.hom.comp X₀.Δ.subtype).codRestrict _ fun γ => q.map.le ⟨γ, γ.2, rfl⟩,
    (q.continuous.comp continuous_subtype_val).subtype_mk _⟩

@[simp] theorem coe_geometricHom (γ : X₀.Δ) : (q.geometricHom γ : X.E) = q.hom γ := rfl

theorem geometricHom_surjective : Surjective q.geometricHom := fun δ =>
  let ⟨γ, hγ, h⟩ := q.map.ge δ.2
  ⟨⟨γ, hγ⟩, Subtype.ext h⟩

theorem cuspidal_eq : X.cuspidal = q.hom '' X₀.cuspidal := by
  ext x
  simp only [Extension.cuspidal, q.cuspGroups, Set.exists_mem_image]
  exact ⟨fun ⟨I, hI, y, hy, e⟩ => ⟨y, ⟨I, hI, hy⟩, e⟩, fun ⟨y, ⟨I, hI, hy⟩, e⟩ => ⟨I, hI, y, hy, e⟩⟩

include q in
theorem isProPGroup : IsProPGroup p X.Δ := fun U =>
  (isPGroup_quotient_iff _).2 <| q.geometricHom_surjective.forall.2 fun γ => by
    have := compactSpace_Δ X₀
    obtain ⟨t, ht⟩ : ∃ t, MapClusterPt t atTop fun n : ℕ => γ ^ p ^ n := exists_clusterPt_of_compactSpace _
    have one : q.geometricHom t = 1 := Subtype.ext <| (q.eq_one_iff t).2 fun N hN => by
      obtain ⟨n, hn⟩ := (isPGroup_quotient_iff _).1 hN γ
      refine N.isClosed.mem_of_mapClusterPt ht (eventually_atTop.2 ⟨n, fun m h => ?_⟩)
      rw [← Nat.add_sub_cancel' h, pow_add, pow_mul]
      exact N.toSubgroup.pow_mem hn _
    obtain ⟨n, hn⟩ :=
      (ht.frequently (((map_continuous q.geometricHom).tendsto' _ _ one).eventually_mem U.mem_nhds_one)).exists
    exact ⟨n, by rwa [← map_pow]⟩

include q in
theorem hasProType (h : X₀.HasType g n) : HasProType p X g n := by
  obtain ⟨a, b, c, h, cusps⟩ := h
  have := compactSpace_Δ X₀
  refine ⟨_, _, _, isProSurfacePresentation_comp q.geometricHom_surjective q.isProPGroup
    (fun γ hγ => (q.eq_one_iff γ).1 (congrArg Subtype.val hγ)) h.1 fun Q _ _ a' b' c' _ => h.2 Q a' b' c', ?_⟩
  rw [q.cuspGroups, cusps]
  ext I
  constructor
  · rintro ⟨_, ⟨i, d, rfl⟩, rfl⟩
    exact ⟨i, q.geometricHom d, by simp [map_closure_zpowers q.continuous]⟩
  · rintro ⟨i, d, rfl⟩
    obtain ⟨d, rfl⟩ := q.geometricHom_surjective d
    exact ⟨_, ⟨i, d, rfl⟩, by simp [map_closure_zpowers q.continuous]⟩

include q in
theorem isProHyperbolic (h : X₀.IsHyperbolic) : IsProHyperbolic p X where
  type := let ⟨g, n, hgn, ht⟩ := h.type; ⟨g, n, hgn, q.hasProType ht⟩
  conj_mem := by
    rw [q.cuspidal_eq, q.surjective.forall]
    rintro e _ ⟨x, hx, rfl⟩
    exact ⟨_, h.conj_mem e x hx, by simp⟩

theorem forall_eq_one_iff [CharZero k] (M : X₀.Model k) (f : X₀.E →* X.E) :
    (∀ γ : X₀.Δ, f γ = 1 ↔ ∀ N : OpenNormalSubgroup X₀.Δ, IsPGroup p (X₀.Δ ⧸ N.toSubgroup) → γ ∈ N) ↔
    ∀ s : M.C.geometric, f.comp M.f s = 1 ↔ ∀ N : OpenNormalSubgroup M.C.geometric,
      M.C.kernel.subgroupOf M.C.geometric ≤ N.toSubgroup → IsPGroup p (_ ⧸ N.toSubgroup) → s ∈ N := by
  have := compactSpace_geometric M.C
  rw [← M.map]
  have hc : Continuous (M.f.subgroupMap M.C.geometric) := (M.continuous.comp continuous_subtype_val).subtype_mk _
  have hs := M.f.subgroupMap_surjective M.C.geometric
  refine hs.forall.trans (forall_congr' fun s => iff_congr .rfl ?_)
  rw [forall_pQuotient_iff _ (hc.isClosedMap.isQuotientMap hc hs), Subgroup.ker_subgroupMap, ← M.ker,
    Subgroup.inf_subgroupOf_right]

theorem image_cuspGroups (M : X₀.Model k) (f : X₀.E →* X.E) :
    Subgroup.map f '' X₀.cuspGroups = {I : Subgroup X.E | ∃ V ∈ M.C.places,
      V.comap (algebraMap M.C.F M.C.Ω) ∈ M.C.cusps ∧ (I : Set X.E) = f.comp M.f '' M.C.inertia V} := by
  simp only [M.cuspGroups, MonoidHom.coe_comp, Set.image_comp]
  ext I
  constructor
  · rintro ⟨I, ⟨V, hV, cusp, e⟩, rfl⟩
    exact ⟨V, hV, cusp, congrArg (f '' ·) e⟩
  · rintro ⟨V, hV, cusp, e⟩
    exact ⟨(M.C.inertiaGroup V).map M.f, ⟨V, hV, cusp, rfl⟩, SetLike.coe_injective e.symm⟩

def model [CharZero k] (M : X₀.Model k) : PuncturedModel p X k where
  C := M.C
  θ := M.θ
  θ_algebraMap := M.θ_algebraMap
  f := q.hom.comp M.f
  continuous := q.continuous.comp M.continuous
  proj_apply s y := by rw [MonoidHom.comp_apply, q.proj_apply, M.proj_apply]
  map := by rw [← Subgroup.map_map, M.map, q.map]
  eq_one_iff := (forall_eq_one_iff M q.hom).1 q.eq_one_iff
  cuspGroups := q.cuspGroups.trans (image_cuspGroups M q.hom)

end ProPQuotient

open AnabelianReciprocityLaw.Schemes in
theorem PuncturedModel.exists_proPQuotient [CharZero K] (M : PuncturedModel p X K) :
    ∃ (X₀ : Extension K) (q : ProPQuotient p X₀ X) (M₀ : X₀.Model K), q.model M₀ = M := by
  let θ : AlgebraicClosure K →ₐ[K] M.C.Ω := ⟨M.θ, M.θ_algebraMap⟩
  have closed : IsClosed (M.C.kernel : Set (M.C.Ω ≃ₐ[M.C.F] M.C.Ω)) := isClosed_closure
  have := Forms.HyperbolicCurveLGroup.totallyDisconnected_quotient _ closed
  have ker : (Join.restrict θ).ker = M.C.geometric := Subgroup.ext fun _ => Join.restrict_eq_one_iff θ
  have le := M.C.kernel_le_geometric
  let X₀ : Extension K :=
    { E := (M.C.Ω ≃ₐ[M.C.F] M.C.Ω) ⧸ M.C.kernel
      proj := QuotientGroup.lift _ _ (le.trans ker.ge)
      continuous := (QuotientGroup.isQuotientMap_mk _).continuous_iff.2 (Join.continuous_restrict θ)
      surjective := QuotientGroup.lift_surjective_of_surjective _ _ (Join.restrict_surjective θ) _
      cuspGroups := {I | ∃ V ∈ M.C.places, V.comap (algebraMap M.C.F M.C.Ω) ∈ M.C.cusps ∧
        SetLike.coe I = QuotientGroup.mk' M.C.kernel '' M.C.inertia V} }
  let M₀ : X₀.Model K :=
    { C := M.C
      θ := M.θ
      θ_algebraMap := M.θ_algebraMap
      f := QuotientGroup.mk' M.C.kernel
      continuous := QuotientGroup.continuous_mk
      proj_apply := Join.restrict_apply θ
      ker := (congrArg (· ⊓ _) (QuotientGroup.ker_mk' _)).trans (inf_eq_left.2 le)
      map := ((QuotientGroup.ker_lift _ _ (le.trans ker.ge)).trans (congrArg _ ker)).symm
      cuspGroups := rfl }
  let f : X₀.E →* X.E := QuotientGroup.lift M.C.kernel M.f fun s hs =>
    (M.eq_one_iff ⟨s, le hs⟩).2 fun _ h _ => @h ⟨s, le hs⟩ hs
  exact ⟨X₀,
    { hom := f
      continuous := (QuotientGroup.isQuotientMap_mk _).continuous_iff.2 M.continuous
      proj_apply := QuotientGroup.forall_mk.2 fun s =>
        ((Join.restrict_eq_iff θ).2 fun y => (M.proj_apply s y).symm).symm
      map := by rw [← M₀.map, Subgroup.map_map]; exact M.map
      eq_one_iff := (ProPQuotient.forall_eq_one_iff M₀ f).2 M.eq_one_iff
      cuspGroups := M.cuspGroups.trans (ProPQuotient.image_cuspGroups M₀ f).symm }, M₀, rfl⟩

def ProfiniteBaseChange : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (X : Extension K), X.Model K → X.curvePlaces = Set.univ

def ProfiniteExamples : Prop :=
  ∀ g n, 2 < 2 * g + n → ∃ (K : Type) (_ : Field K) (_ : NumberField K) (X : Extension K),
    X.IsHyperbolic ∧ X.HasType g n ∧ Nonempty (X.Model K)

theorem PuncturedModel.nonempty_completion (h : ProfiniteBaseChange) [NumberField K] (M : PuncturedModel p X K)
    (v : AnabelianReciprocityLaw.Place K) : Nonempty (PuncturedModel p X (v.adicCompletion K)) := by
  obtain ⟨X₀, q, M₀, -⟩ := M.exists_proPQuotient
  have := Algebra.charZero_of_charZero K (v.adicCompletion K)
  exact Nonempty.map q.model ((h K X₀ M₀).ge (Set.mem_univ v))

theorem exists_puncturedModel_of_type (h : ProfiniteExamples) (p : ℕ) [Fact p.Prime] (hgn : 2 < 2 * g + n) :
    ∃ (K : Type) (_ : Field K) (_ : NumberField K) (X : Extension K),
      IsProHyperbolic p X ∧ HasProType p X g n ∧ Nonempty (PuncturedModel p X K) := by
  obtain ⟨K, _, _, X₀, hX, ht, ⟨M⟩⟩ := h g n hgn
  obtain ⟨X, ⟨q⟩⟩ := exists_proPQuotient p X₀
  exact ⟨K, ‹_›, ‹_›, X, q.isProHyperbolic hX, q.hasProType ht, ⟨q.model M⟩⟩

theorem exists_inner (ht : HasProType p X g n) (hgn : 2 < 2 * g + n) :
    ∃ X' : Extension K, IsProHyperbolic p X' ∧ HasProType p X' g n ∧
      ∀ e : X'.E, ∃ d ∈ X'.Δ, ∀ x ∈ X'.Δ, e * x * e⁻¹ = d * x * d⁻¹ := by
  obtain ⟨a, b, c, h, -⟩ := ht
  have := compactSpace_Δ X
  have := X.surjective.compactSpace X.continuous
  let X' : Extension K :=
    { E := X.Δ × AnabelianReciprocityLaw.GaloisGroup K
      proj := .snd _ _
      continuous := continuous_snd
      surjective := Prod.snd_surjective
      cuspGroups := {I | ∃ (i : Fin n) (d : X.Δ), I = (Subgroup.zpowers (d * c i * d⁻¹, 1)).topologicalClosure} }
  let π : X.Δ →ₜ* X'.Δ :=
    ⟨.mk' (fun x => ⟨(x, 1), rfl⟩) fun _ _ => rfl, (continuous_id.prodMk continuous_const).subtype_mk _⟩
  have hπ : Surjective π := fun x => ⟨x.1.1, Subtype.ext (Prod.ext rfl (Eq.symm x.2))⟩
  have type : HasProType p X' g n := by
    refine ⟨_, _, _, ProPQuotient.isProSurfacePresentation_comp hπ (.of_surjective h.1 π hπ) (fun x hx N _ => ?_)
      h.2.1 h.2.2, Set.ext fun I => exists_congr fun i => ?_⟩
    · obtain rfl : x = 1 := congrArg (·.1.1) hx
      exact one_mem N
    · rw [hπ.exists]
      rfl
  refine ⟨X', ⟨⟨g, n, hgn, type⟩, ?_⟩, type, fun e => ⟨(e.1, 1), rfl, fun x (hx : x.2 = 1) =>
    Prod.ext rfl (show e.2 * x.2 * e.2⁻¹ = 1 * x.2 * 1⁻¹ by simp [hx])⟩⟩
  rintro (e : X.Δ × AnabelianReciprocityLaw.GaloisGroup K) x ⟨_, ⟨i, d, rfl⟩, hx⟩
  refine ⟨_, ⟨i, e.1 * d, rfl⟩, map_mem_closure (f := (e * · * e⁻¹)) (IsTopologicalGroup.continuous_conj e) hx ?_⟩
  rintro _ ⟨m, rfl⟩
  refine ⟨m, .trans (congrArg (· ^ m) (Prod.ext ?_ ?_)) conj_zpow⟩ <;> simp [mul_assoc]

end MainClauses.AnabelianReciprocity.ProP.Cusps
