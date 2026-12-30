import Gln.Functoriality.SmallRank.TraceFormula.LocalBaseChangeMatching.TwistedConjugationNorms
import Gln.ForMathlib.Compatibility.MemLp
import Gln.Functoriality.SmallRank.Adeles.GeneralLinearGroup.AwayFromFiniteSet
import Gln.Functoriality.SmallRank.TraceFormula.GeometricComparison.Statement
section
open scoped NumberField Topology
open Matrix Filter
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicComparison (GLv)
set_option linter.unusedSectionVars false
noncomputable section
namespace SimpleTraceFormula.Unit
open SimpleTraceFormula.AdelicGroupAwayFromS (mem_awayFromFinset_iff awayFromFinset_ext)
def IntegralSubgroupAwayFromS {K : Type} [Field K] [NumberField K] (n : ℕ) (S : Finset (Pl K)) : Subgroup (FiniteAdelicGLAwayFrom₂ n S) where
  carrier := {g | ∀ w, cp w g.1 ∈ SymplecticTransfer.IntegralGLSubgroup w (Fin n)}
  mul_mem' {a b} ha hb w := by
    have : cp w (a * b).1 = cp w a.1 * cp w b.1 := map_mul _ _ _
    rw [this]; exact mul_mem (ha w) (hb w)
  one_mem' w := by
    have : cp w (1 : FiniteAdelicGLAwayFrom₂ n S).1 = 1 := map_one _
    rw [this]; exact one_mem _
  inv_mem' {a} ha w := by
    have : cp w (a⁻¹).1 = (cp w a.1)⁻¹ := map_inv _ _
    rw [this]; exact inv_mem (ha w)
variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L] {n d : ℕ} {S : Finset (Pl F)}
  {SL : Finset (Pl L)}
structure GluedBaseChangeData (jS : FiniteAdelicGLAwayFrom₂ n S →* FiniteAdelicGLAwayFrom₂ n SL) (θS : FiniteAdelicGLAwayFrom₂ n SL ≃ₜ* FiniteAdelicGLAwayFrom₂ n SL) (d : ℕ) where
  sF : Soft F n
  sL : Soft L n
  pk : ∀ u, u ∉ S → PlacesAboveData n d jS θS u
  up : ∀ y : Pl L, ∃ (u : Pl F) (ι : Fv F u →+* Fv L y), IsExt ι
  un : ∀ (y : Pl L) (u u' : Pl F) (ι : Fv F u →+* Fv L y) (ι' : Fv F u' →+* Fv L y), IsExt ι → IsExt ι' → u = u'
  SLi : ∀ (u : Pl F) (y : Pl L) (ι : Fv F u →+* Fv L y), IsExt ι → (y ∈ SL ↔ u ∈ S)
  jc : ∀ g (u : Pl F) (y : Pl L) (ι : Fv F u →+* Fv L y), IsExt ι → cp y (jS g).1 = GeneralLinearGroup.map ι (cp u g.1)
variable {jS : FiniteAdelicGLAwayFrom₂ n S →* FiniteAdelicGLAwayFrom₂ n SL} {θS : FiniteAdelicGLAwayFrom₂ n SL ≃ₜ* FiniteAdelicGLAwayFrom₂ n SL} (A : GluedBaseChangeData jS θS d)
namespace GluedBaseChangeData
include A
theorem pl_not_mem_SL {u : Pl F} (hu : u ∉ S) (i : (A.pk u hu).I) : (A.pk u hu).pl i ∉ SL := fun h => by
  obtain ⟨ι, hι⟩ := (A.pk u hu).placeExtension₃ i
  exact hu ((A.SLi _ _ _ hι).1 h)
theorem exists_place_below_index {y : Pl L} (hy : y ∉ SL) : ∃ (u : Pl F) (hu : u ∉ S) (i : (A.pk u hu).I), (A.pk u hu).pl i = y := by
  obtain ⟨u, ι, hι⟩ := A.up y
  have hu : u ∉ S := fun h => hy ((A.SLi _ _ _ hι).2 h)
  obtain ⟨i, hi⟩ := (A.pk u hu).placeExhaustive y ι hι
  exact ⟨u, hu, i, hi⟩
theorem mem_integralSubgroupAwayFromS_iff {x : FiniteAdelicGLAwayFrom₂ n SL} : x ∈ IntegralSubgroupAwayFromS n SL ↔ ∀ u (hu : u ∉ S), (A.pk u hu).ρ x ∈ (A.pk u hu).K := by
  refine ⟨fun h u hu => ((A.pk u hu).memK _).2 fun i => ?_, fun h y => ?_⟩
  · rw [(A.pk u hu).ρev]; exact h _
  · by_cases hy : y ∈ SL
    · rw [mem_awayFromFinset_iff.1 x.2 y hy]; exact one_mem _
    obtain ⟨u, hu, i, rfl⟩ := A.exists_place_below_index hy
    have := ((A.pk u hu).memK _).1 (h u hu) i
    rwa [(A.pk u hu).ρev] at this
theorem ext' {x x' : FiniteAdelicGLAwayFrom₂ n SL} (h : ∀ u (hu : u ∉ S), (A.pk u hu).ρ x = (A.pk u hu).ρ x') : x = x' :=
  awayFromFinset_ext A.sL fun y hy => by
    obtain ⟨u, hu, i, rfl⟩ := A.exists_place_below_index hy
    rw [← (A.pk u hu).ρev, ← (A.pk u hu).ρev, h u hu]
theorem ae' (x : FiniteAdelicGLAwayFrom₂ n SL) : ∀ᶠ u in cofinite, ∀ hu : u ∉ S, (A.pk u hu).ρ x ∈ (A.pk u hu).K := by
  choose dn hdn using A.up
  refine eventually_cofinite.2 (((eventually_cofinite.1 (A.sL.ae x.1)).image dn).subset ?_)
  intro u hu
  obtain ⟨hu, hb⟩ := not_forall.1 (show ¬ ∀ hu : u ∉ S, (A.pk u hu).ρ x ∈ (A.pk u hu).K from hu)
  rw [(A.pk u hu).memK] at hb
  obtain ⟨i, hi⟩ := not_forall.1 hb
  rw [(A.pk u hu).ρev] at hi
  refine ⟨_, hi, ?_⟩
  obtain ⟨ι, hι⟩ := (A.pk u hu).placeExtension₃ i
  obtain ⟨ι', hι'⟩ := hdn ((A.pk u hu).pl i)
  exact A.un _ _ _ _ _ hι' hι
theorem glue' (E : ∀ u (hu : u ∉ S), (A.pk u hu).H) (h : ∀ᶠ u in cofinite, ∀ hu : u ∉ S, E u hu ∈ (A.pk u hu).K) :
    ∃ x : FiniteAdelicGLAwayFrom₂ n SL, ∀ u hu, (A.pk u hu).ρ x = E u hu := by
  classical
  have ext_at : ∀ u hu (i : (A.pk u hu).I) (y : Pl L), (A.pk u hu).pl i = y → ∃ ι : Fv F u →+* Fv L y, IsExt ι :=
    fun u hu i y e => by subst e; exact (A.pk u hu).placeExtension₃ i
  have hy : ∀ y : Pl L, ∃ z : GLv (Fin n) y, (y ∈ SL → z = 1) ∧ ∀ u hu (i : (A.pk u hu).I) (e : (A.pk u hu).pl i = y),
      z = e ▸ (A.pk u hu).ev i (E u hu) := fun y => by
    by_cases hys : y ∈ SL
    · exact ⟨1, fun _ => rfl, fun u hu i e => absurd (e ▸ hys) (A.pl_not_mem_SL hu i)⟩
    obtain ⟨u₀, hu₀, i₀, e₀⟩ := A.exists_place_below_index hys
    refine ⟨e₀ ▸ (A.pk u₀ hu₀).ev i₀ (E u₀ hu₀), fun h => (hys h).elim, fun u hu i e => ?_⟩
    obtain ⟨ι, hι⟩ := ext_at _ _ _ _ e
    obtain ⟨ι₀, hι₀⟩ := ext_at _ _ _ _ e₀
    obtain rfl : u = u₀ := A.un _ _ _ _ _ hι hι₀
    obtain rfl := (A.pk u hu).placeInjective (e.trans e₀.symm)
    rfl
  choose Z hZ1 hZ2 using hy
  have hae : ∀ᶠ y in cofinite, Z y ∈ SymplecticTransfer.IntegralGLSubgroup y (Fin n) := by
    have hB := eventually_cofinite.1 h
    refine eventually_cofinite.2 ((hB.biUnion (t := fun u => {y | ∃ hu : u ∉ S, ∃ i, (A.pk u hu).pl i = y}) fun u _ => ?_).subset ?_)
    · by_cases hu : u ∉ S
      · exact (Set.finite_range (A.pk u hu).pl).subset (by rintro y ⟨_, i, rfl⟩; exact ⟨i, rfl⟩)
      · exact Set.finite_empty.subset (by rintro y ⟨h', -⟩; exact hu h')
    intro y hy
    by_cases hys : y ∈ SL
    · exact absurd (by rw [hZ1 y hys]; exact one_mem _) hy
    obtain ⟨u, hu, i, rfl⟩ := A.exists_place_below_index hys
    refine Set.mem_biUnion (x := u) (fun hg => hy ?_) ⟨hu, i, rfl⟩
    rw [hZ2 _ u hu i rfl]
    exact ((A.pk u hu).memK _).1 (hg hu) i
  obtain ⟨x₀, hx₀⟩ := A.sL.glue Z hae
  refine ⟨⟨x₀, mem_awayFromFinset_iff.2 fun v hv => (hx₀ v).trans (hZ1 v hv)⟩, fun u hu => (A.pk u hu).ext _ _ fun i => ?_⟩
  rw [(A.pk u hu).ρev]
  exact (hx₀ _).trans (hZ2 _ u hu i rfl)
theorem exists_glAwayFromS_component_eq (h : ∀ u : Pl F, GLv (Fin n) u) (h1 : ∀ u ∈ S, h u = 1) (h2 : ∀ᶠ u in cofinite, h u ∈ SymplecticTransfer.IntegralGLSubgroup u (Fin n)) :
    ∃ g : FiniteAdelicGLAwayFrom₂ n S, ∀ u, cp u g.1 = h u := by
  obtain ⟨x₀, hx₀⟩ := A.sF.glue h h2
  exact ⟨⟨x₀, mem_awayFromFinset_iff.2 fun v hv => (hx₀ v).trans (h1 v hv)⟩, hx₀⟩
theorem mem_integralSubgroupAwayFromS_iff₂ {g : FiniteAdelicGLAwayFrom₂ n S} : g ∈ IntegralSubgroupAwayFromS n S ↔ ∀ u, u ∉ S → cp u g.1 ∈ SymplecticTransfer.IntegralGLSubgroup u (Fin n) := by
  refine ⟨fun h u _ => h u, fun h u => ?_⟩
  by_cases hu : u ∈ S
  · rw [mem_awayFromFinset_iff.1 g.2 u hu]; exact one_mem _
  · exact h u hu
theorem jS_mem_KS_iff (g : FiniteAdelicGLAwayFrom₂ n S) : jS g ∈ IntegralSubgroupAwayFromS n SL ↔ g ∈ IntegralSubgroupAwayFromS n S := by
  rw [A.mem_integralSubgroupAwayFromS_iff, A.mem_integralSubgroupAwayFromS_iff₂]
  refine forall₂_congr fun u hu => ?_
  rw [(A.pk u hu).ρj, (A.pk u hu).jK]
theorem θd_g (x : FiniteAdelicGLAwayFrom₂ n SL) : (⇑θS)^[d] x = x := A.ext' fun u hu => by
  have : (A.pk u hu).ρ ((⇑θS)^[d] x) = (⇑(A.pk u hu).θ)^[d] ((A.pk u hu).ρ x) :=
    Function.Semiconj.iterate_right (A.pk u hu).ρθ d x
  rw [this, (A.pk u hu).θd]
theorem θj_g (g : FiniteAdelicGLAwayFrom₂ n S) : θS (jS g) = jS g := A.ext' fun u hu => by
  rw [(A.pk u hu).ρθ, (A.pk u hu).ρj, (A.pk u hu).θj]
theorem nrm_ρ {u : Pl F} (hu : u ∉ S) (x : FiniteAdelicGLAwayFrom₂ n SL) : (A.pk u hu).ρ (nrm (⇑θS) d x) = nrm (A.pk u hu).θ d ((A.pk u hu).ρ x) :=
  nrm_hom _ (A.pk u hu).ρθ d x
theorem inclusion_injective₂ : Function.Injective jS := fun a b h => awayFromFinset_ext A.sF fun u hu => (A.pk u hu).embeddingInjective₂ (by
  rw [← (A.pk u hu).ρj, ← (A.pk u hu).ρj, h])
theorem h1k_g (x : FiniteAdelicGLAwayFrom₂ n SL) (hx : (θS x)⁻¹ * x ∈ IntegralSubgroupAwayFromS n SL) : ∃ g : FiniteAdelicGLAwayFrom₂ n S, ∃ κ ∈ IntegralSubgroupAwayFromS n SL, x = jS g * κ := by
  classical
  have hl : ∀ u (hu : u ∉ S), ∃ h, ∃ κ ∈ (A.pk u hu).K, (A.pk u hu).ρ x = (A.pk u hu).j h * κ := fun u hu =>
    (A.pk u hu).h1k _ (by
      have := A.mem_integralSubgroupAwayFromS_iff.1 hx u hu
      rwa [map_mul, map_inv, (A.pk u hu).ρθ] at this)
  choose h κ hκ he using hl
  obtain ⟨g, hg⟩ := A.exists_glAwayFromS_component_eq (fun u => if hu : u ∉ S then h u hu else 1) (fun u hu => dif_neg (not_not.2 hu)) (by
    filter_upwards [A.ae' x] with u hu'
    by_cases hu : u ∉ S
    · simp only [dif_pos hu]
      refine ((A.pk u hu).jK _).1 ?_
      have : (A.pk u hu).j (h u hu) = (A.pk u hu).ρ x * (κ u hu)⁻¹ := by rw [he]; group
      rw [this]; exact mul_mem (hu' hu) (inv_mem (hκ u hu))
    · simp only [dif_neg hu]; exact one_mem _)
  refine ⟨g, (jS g)⁻¹ * x, A.mem_integralSubgroupAwayFromS_iff.2 fun u hu => ?_, by group⟩
  have : (A.pk u hu).ρ ((jS g)⁻¹ * x) = κ u hu := by
    rw [map_mul, map_inv, (A.pk u hu).ρj, hg, dif_pos hu, he]; group
  rw [this]; exact hκ u hu
theorem fix_g (x : FiniteAdelicGLAwayFrom₂ n SL) (hx : θS x = x) : ∃ g : FiniteAdelicGLAwayFrom₂ n S, jS g = x := by
  classical
  have hl : ∀ u (hu : u ∉ S), ∃ h, (A.pk u hu).j h = (A.pk u hu).ρ x := fun u hu =>
    (A.pk u hu).fix _ (by rw [← (A.pk u hu).ρθ, hx])
  choose h he using hl
  obtain ⟨g, hg⟩ := A.exists_glAwayFromS_component_eq (fun u => if hu : u ∉ S then h u hu else 1) (fun u hu => dif_neg (not_not.2 hu)) (by
    filter_upwards [A.ae' x] with u hu'
    by_cases hu : u ∉ S
    · simp only [dif_pos hu]
      exact ((A.pk u hu).jK _).1 (by rw [he]; exact hu' hu)
    · simp only [dif_neg hu]; exact one_mem _)
  refine ⟨g, A.ext' fun u hu => ?_⟩
  rw [(A.pk u hu).ρj, hg, dif_pos hu, he]
theorem conj_g (γ : FiniteAdelicGLAwayFrom₂ n S) (x : FiniteAdelicGLAwayFrom₂ n SL) (hx : x⁻¹ * jS γ * x ∈ IntegralSubgroupAwayFromS n SL) : ∃ g : FiniteAdelicGLAwayFrom₂ n S, g⁻¹ * γ * g ∈ IntegralSubgroupAwayFromS n S := by
  classical
  have hl : ∀ u (hu : u ∉ S), ∃ h, h⁻¹ * cp u γ.1 * h ∈ SymplecticTransfer.IntegralGLSubgroup u (Fin n) := fun u hu =>
    (A.pk u hu).conjK _ ((A.pk u hu).ρ x) (by
      have := A.mem_integralSubgroupAwayFromS_iff.1 hx u hu
      rwa [map_mul, map_mul, map_inv, (A.pk u hu).ρj] at this)
  choose h he using hl
  obtain ⟨g, hg⟩ := A.exists_glAwayFromS_component_eq (fun u => if hu : u ∉ S ∧ cp u γ.1 ∉ SymplecticTransfer.IntegralGLSubgroup u (Fin n) then h u hu.1 else 1)
    (fun u hu => dif_neg fun h' => h'.1 hu) (by
      filter_upwards [A.sF.ae γ.1] with u hu'
      rw [dif_neg fun h' => h'.2 hu']; exact one_mem _)
  refine ⟨g, A.mem_integralSubgroupAwayFromS_iff₂.2 fun u hu => ?_⟩
  have e1 : cp u (g⁻¹ * γ * g).1 = (cp u g.1)⁻¹ * cp u γ.1 * cp u g.1 := by
    change cp u ((g.1)⁻¹ * γ.1 * g.1) = _
    rw [map_mul, map_mul, map_inv]
  rw [e1, hg]
  by_cases hb : cp u γ.1 ∈ SymplecticTransfer.IntegralGLSubgroup u (Fin n)
  · rw [dif_neg fun h' => h'.2 hb]; simpa using hb
  · rw [dif_pos ⟨hu, hb⟩]; exact he u hu
theorem norm_g (γ : FiniteAdelicGLAwayFrom₂ n S) (hγ : γ ∈ IntegralSubgroupAwayFromS n S) : ∃ d₀ : FiniteAdelicGLAwayFrom₂ n SL, Commute d₀ (jS γ) ∧ nrm (⇑θS) d d₀ = jS γ ∧
    ∀ x, x⁻¹ * jS γ * x ∈ IntegralSubgroupAwayFromS n SL → x⁻¹ * d₀ * x ∈ IntegralSubgroupAwayFromS n SL := by
  choose D h1 h2 h3 using fun u (hu : u ∉ S) => (A.pk u hu).norm _ (hγ u)
  have hDK : ∀ u hu, D u hu ∈ (A.pk u hu).K := fun u hu => by
    have := h3 u hu 1 (by simpa using ((A.pk u hu).jK _).2 (hγ u))
    simpa using this
  obtain ⟨d₀, hd⟩ := A.glue' D (Eventually.of_forall fun u hu => hDK u hu)
  refine ⟨d₀, A.ext' fun u hu => ?_, A.ext' fun u hu => ?_, fun x hx => A.mem_integralSubgroupAwayFromS_iff.2 fun u hu => ?_⟩
  · simp only [map_mul, hd, (A.pk u hu).ρj]; exact (h1 u hu).eq
  · rw [A.nrm_ρ, hd, h2, (A.pk u hu).ρj]
  · have := h3 u hu ((A.pk u hu).ρ x) (by
      have := A.mem_integralSubgroupAwayFromS_iff.1 hx u hu
      rwa [map_mul, map_mul, map_inv, (A.pk u hu).ρj] at this)
    rwa [map_mul, map_mul, map_inv, hd]
end GluedBaseChangeData
end SimpleTraceFormula.Unit
end
end
section
open scoped NumberField Topology Classical
open Matrix Filter Polynomial
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicComparison (GLv)
set_option linter.unusedSectionVars false
noncomputable section
namespace SimpleTraceFormula.Unit
open SimpleTraceFormula.AdelicGroupAwayFromS (mem_awayFromFinset_iff awayFromFinset_ext Good)
section one
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
theorem one_iff {S : Finset (Pl K)} {g : FiniteAdelicGLAwayFrom₂ n S} : one S g = 1 ↔ g ∈ IntegralSubgroupAwayFromS n S := by
  unfold one
  constructor
  · intro h
    by_contra h'
    have h'' : ¬ ∀ w, cp w g.1 ∈ SymplecticTransfer.IntegralGLSubgroup w (Fin n) := h'
    rw [if_neg h''] at h
    exact zero_ne_one h
  · intro h
    exact if_pos (show ∀ w, cp w g.1 ∈ SymplecticTransfer.IntegralGLSubgroup w (Fin n) from h)
theorem one_eq {S : Finset (Pl K)} (g : FiniteAdelicGLAwayFrom₂ n S) : one S g = if g ∈ IntegralSubgroupAwayFromS n S then 1 else 0 := rfl
theorem isOpen_integralSubgroupAwayFromS (hs : Soft K n) (S : Finset (Pl K)) : IsOpen (IntegralSubgroupAwayFromS n S : Set (FiniteAdelicGLAwayFrom₂ n S)) := by
  have := (hs.one_locConstCompact S).1.isOpen_fiber 1
  convert this using 1
  exact Set.ext fun g => one_iff.symm
theorem isCompact_integralSubgroupAwayFromS (hs : Soft K n) (S : Finset (Pl K)) : IsCompact (IntegralSubgroupAwayFromS n S : Set (FiniteAdelicGLAwayFrom₂ n S)) := by
  let D : ∀ w : Pl K, Set (GLv (Fin n) w) := fun w => if w ∈ S then {1} else (SymplecticTransfer.IntegralGLSubgroup w (Fin n) : Set (GLv (Fin n) w))
  have hDc : ∀ w, IsCompact (D w) := fun w => by
    simp only [D]; split_ifs
    · exact isCompact_singleton
    · exact SymplecticTransfer.integralGLSubgroup_compact
  have hDK : ∀ w ∉ S, D w ⊆ SymplecticTransfer.IntegralGLSubgroup w (Fin n) := fun w hw => by simp only [D, if_neg hw]; exact subset_rfl
  have h1 := hs.cptS S D hDc hDK
  have hsub : {h : GF K n | ∀ v, cp v h ∈ D v} ⊆ Set.range (Subtype.val : FiniteAdelicGLAwayFrom₂ n S → GF K n) := fun h hh =>
    ⟨⟨h, mem_awayFromFinset_iff.2 fun v hv => by have := hh v; simpa only [D, if_pos hv, Set.mem_singleton_iff] using this⟩, rfl⟩
  have e : (IntegralSubgroupAwayFromS n S : Set (FiniteAdelicGLAwayFrom₂ n S)) = Subtype.val ⁻¹' {h : GF K n | ∀ v, cp v h ∈ D v} := Set.ext fun g => by
    refine ⟨fun h v => ?_, fun h v => ?_⟩
    · by_cases hv : v ∈ S
      · simp only [D, if_pos hv]; exact mem_awayFromFinset_iff.1 g.2 v hv
      · simp only [D, if_neg hv]; exact h v
    · by_cases hv : v ∈ S
      · rw [mem_awayFromFinset_iff.1 g.2 v hv]; exact one_mem _
      · have := h v
        simp only [D, if_neg hv] at this
        exact SetLike.mem_coe.1 this
  rw [e, Subtype.isCompact_iff, Set.image_preimage_eq_of_subset hsub]
  exact h1
end one
variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L] {n d : ℕ} {S : Finset (Pl F)}
  {SL : Finset (Pl L)} {jS : FiniteAdelicGLAwayFrom₂ n S →* FiniteAdelicGLAwayFrom₂ n SL} {θS : FiniteAdelicGLAwayFrom₂ n SL ≃ₜ* FiniteAdelicGLAwayFrom₂ n SL} (A : GluedBaseChangeData jS θS d)
namespace GluedBaseChangeData
include A
theorem cont_j : Continuous jS := by
  have := A.sF.lgF
  have := A.sL.lgF
  have := A.sF.lgS S
  have := A.sL.lgS SL
  let f : FiniteAdelicGLAwayFrom₂ n S →* GF L n := (FiniteAdelicGLAwayFrom₂ n SL).subtype.comp jS
  have hf : Continuous f := by
    refine continuous_of_continuousAt_one f ?_
    intro U hU
    rw [map_one] at hU
    obtain ⟨Sf, V, hV, h⟩ := A.sL.nhd U hU
    have hK : ∀ᶠ g in 𝓝 (1 : FiniteAdelicGLAwayFrom₂ n S), g ∈ IntegralSubgroupAwayFromS n S := (isOpen_integralSubgroupAwayFromS A.sF S).mem_nhds (one_mem _)
    have hS : ∀ᶠ g in 𝓝 (1 : FiniteAdelicGLAwayFrom₂ n S), ∀ v ∈ Sf, cp v (f g) ∈ V v := (Finset.eventually_all Sf).2 fun v hv => by
      by_cases hvs : v ∈ SL
      · exact Eventually.of_forall fun g => by
          have : cp v (f g) = 1 := mem_awayFromFinset_iff.1 (jS g).2 v hvs
          rw [this]; exact mem_of_mem_nhds (hV v)
      obtain ⟨u, ι, hι⟩ := A.up v
      have hc : Continuous fun g : FiniteAdelicGLAwayFrom₂ n S => GeneralLinearGroup.map ι (cp u g.1) :=
        (Continuous.units_map _ (continuous_id.matrix_map hι.1)).comp ((A.sF.continuousLocalComponent u).comp continuous_subtype_val)
      have e1 : GeneralLinearGroup.map ι (cp u (1 : FiniteAdelicGLAwayFrom₂ n S).1) = 1 := by
        change GeneralLinearGroup.map ι (cp u 1) = 1
        rw [map_one, map_one]
      have h1 : Tendsto (fun g : FiniteAdelicGLAwayFrom₂ n S => GeneralLinearGroup.map ι (cp u g.1)) (𝓝 1) (𝓝 1) := by
        have : Tendsto (fun g : FiniteAdelicGLAwayFrom₂ n S => GeneralLinearGroup.map ι (cp u g.1)) (𝓝 (1 : FiniteAdelicGLAwayFrom₂ n S))
            (𝓝 (GeneralLinearGroup.map ι (cp u (1 : FiniteAdelicGLAwayFrom₂ n S).1))) := hc.tendsto 1
        rw [e1] at this
        exact this
      filter_upwards [h1 (hV v)] with g hg
      change cp v (jS g).1 ∈ _
      rw [A.jc g u v ι hι]; exact hg
    refine Filter.mem_map.2 ?_
    filter_upwards [hK, hS] with g h1 h2
    exact h _ h2 fun v _ => ((A.jS_mem_KS_iff g).2 h1) v
  exact hf.subtype_mk _ |>.congr fun g => rfl
theorem inclusion_isClosedEmbedding : Topology.IsClosedEmbedding jS := by
  have := A.sF.lgS S
  have := A.sL.lgS SL
  exact isClosedEmbedding_of_compact_open_subgroups jS A.cont_j A.inclusion_injective₂ (IntegralSubgroupAwayFromS n S) (IntegralSubgroupAwayFromS n SL) (isCompact_integralSubgroupAwayFromS A.sF S) (isOpen_integralSubgroupAwayFromS A.sL SL) fun g h => (A.jS_mem_KS_iff g).1 h
theorem hilbert90_twistedConj_of_norm_eq (hn : 0 < n) (γ : FiniteAdelicGLAwayFrom₂ n S) (hS : ∀ u, u ∉ S → Sep (cp u γ.1))
    (hG : ∀ᶠ u in cofinite, u ∉ S → Good (cp u γ.1).val.charpoly) {δ δ' : FiniteAdelicGLAwayFrom₂ n SL} (h1 : Commute δ (jS γ))
    (h2 : nrm (⇑θS) d δ = jS γ) (h1' : Commute δ' (jS γ)) (h2' : nrm (⇑θS) d δ' = jS γ) :
    ∃ k, Commute k (jS γ) ∧ δ' = (θS k)⁻¹ * δ * k := by
  have hc : ∀ u hu {e : FiniteAdelicGLAwayFrom₂ n SL}, Commute e (jS γ) → Commute ((A.pk u hu).ρ e) ((A.pk u hu).j (cp u γ.1)) := fun u hu e h => by
    have := h.map (A.pk u hu).ρ
    rwa [(A.pk u hu).ρj] at this
  have hnm : ∀ u hu {e : FiniteAdelicGLAwayFrom₂ n SL}, nrm (⇑θS) d e = jS γ → nrm (A.pk u hu).θ d ((A.pk u hu).ρ e) = (A.pk u hu).j (cp u γ.1) :=
    fun u hu e h => by rw [← A.nrm_ρ, h, (A.pk u hu).ρj]
  have hl : ∀ u (hu : u ∉ S), ∃ k, Commute k ((A.pk u hu).j (cp u γ.1)) ∧ (A.pk u hu).ρ δ' = ((A.pk u hu).θ k)⁻¹ * (A.pk u hu).ρ δ * k ∧
      (cp u γ.1 ∈ SymplecticTransfer.IntegralGLSubgroup u (Fin n) → Good (cp u γ.1).val.charpoly → (A.pk u hu).ρ δ ∈ (A.pk u hu).K → (A.pk u hu).ρ δ' ∈ (A.pk u hu).K →
        k ∈ (A.pk u hu).K) := fun u hu => by
    obtain ⟨k, hk1, hk2⟩ := (A.pk u hu).h90 _ (hS u hu) _ _ (hc u hu h1) (hnm u hu h2) (hc u hu h1') (hnm u hu h2')
    by_cases hall : cp u γ.1 ∈ SymplecticTransfer.IntegralGLSubgroup u (Fin n) ∧ Good (cp u γ.1).val.charpoly ∧ (A.pk u hu).ρ δ ∈ (A.pk u hu).K ∧
        (A.pk u hu).ρ δ' ∈ (A.pk u hu).K
    · obtain ⟨a1, a2, a3, a4⟩ := hall
      obtain ⟨k', b1, b2, b3⟩ := (A.pk u hu).good hn a1 (hS u hu) a2 a3 a4 (hc u hu h1) hk1 hk2
      exact ⟨k', b2, b3, fun _ _ _ _ => b1⟩
    · exact ⟨k, hk1, hk2, fun a1 a2 a3 a4 => absurd ⟨a1, a2, a3, a4⟩ hall⟩
  choose k hk1 hk2 hk3 using hl
  obtain ⟨x, hx⟩ := A.glue' k (by
    filter_upwards [A.ae' δ, A.ae' δ', A.sF.ae γ.1, hG] with u a1 a2 a3 a4 hu
    exact hk3 u hu a3 (a4 hu) (a1 hu) (a2 hu))
  refine ⟨x, A.ext' fun u hu => ?_, A.ext' fun u hu => ?_⟩
  · rw [map_mul, map_mul, hx, (A.pk u hu).ρj]; exact (hk1 u hu).eq
  · rw [hk2, map_mul, map_mul, map_inv, (A.pk u hu).ρθ, hx]
end GluedBaseChangeData
end SimpleTraceFormula.Unit
end
end
section
open scoped NumberField Topology Classical
open Matrix Filter Polynomial MeasureTheory NumberField
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicComparison (GLv)
set_option linter.unusedSectionVars false
noncomputable section
namespace SimpleTraceFormula.Unit
open SimpleTraceFormula.AdelicGroupAwayFromS (mem_awayFromFinset_iff awayFromFinset_ext Good)
open SimpleTraceFormula.Desc (nrm_tw nrm_succ nrm_zero)
variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L] {n d : ℕ} {S : Finset (Pl F)}
  {SL : Finset (Pl L)} {jS : FiniteAdelicGLAwayFrom₂ n S →* FiniteAdelicGLAwayFrom₂ n SL} {θS : FiniteAdelicGLAwayFrom₂ n SL ≃ₜ* FiniteAdelicGLAwayFrom₂ n SL} (A : GluedBaseChangeData jS θS d)
namespace GluedBaseChangeData
include A
abbrev θm (_A : GluedBaseChangeData jS θS d) : FiniteAdelicGLAwayFrom₂ n SL →* FiniteAdelicGLAwayFrom₂ n SL := θS.toMulEquiv.toMonoidHom
theorem reg_L {γ : FiniteAdelicGLAwayFrom₂ n S} {P : F[X]} (h : HasCharpolyAwayFrom S γ.1 P) : HasCharpolyAwayFrom SL (jS γ).1 (P.map (algebraMap F L)) := fun w hw => by
  obtain ⟨u, ι, hι⟩ := A.up w
  have hu : u ∉ S := fun h' => hw ((A.SLi _ _ _ hι).2 h')
  rw [A.jc γ u w ι hι]
  have e1 : (GeneralLinearGroup.map ι (cp u γ.1)).val.charpoly = (cp u γ.1).val.charpoly.map ι := Matrix.charpoly_map _ _
  rw [e1, h u hu, Polynomial.map_map, Polynomial.map_map]
  congr 1
  exact RingHom.ext hι.2
theorem θK_g {x : FiniteAdelicGLAwayFrom₂ n SL} (hx : x ∈ IntegralSubgroupAwayFromS n SL) : θS x ∈ IntegralSubgroupAwayFromS n SL := A.mem_integralSubgroupAwayFromS_iff.2 fun u hu => by
  rw [(A.pk u hu).ρθ]; exact (A.pk u hu).θK _ (A.mem_integralSubgroupAwayFromS_iff.1 hx u hu)
theorem norm_mem_integralSubgroupAwayFromS {x : FiniteAdelicGLAwayFrom₂ n SL} (hx : x ∈ IntegralSubgroupAwayFromS n SL) (k : ℕ) : nrm (⇑θS) k x ∈ IntegralSubgroupAwayFromS n SL := by
  have hit : ∀ (i : ℕ) (t : FiniteAdelicGLAwayFrom₂ n SL), t ∈ IntegralSubgroupAwayFromS n SL → (⇑θS)^[i] t ∈ IntegralSubgroupAwayFromS n SL := fun i t ht => by
    induction i generalizing t with
    | zero => exact ht
    | succ i ih => rw [Function.iterate_succ_apply]; exact ih _ (A.θK_g ht)
  induction k with
  | zero => exact one_mem _
  | succ k ih => rw [nrm_succ]; exact mul_mem (hit k x hx) ih
theorem nrm_tw' (x δ : FiniteAdelicGLAwayFrom₂ n SL) : nrm (⇑θS) d ((θS x)⁻¹ * δ * x) = x⁻¹ * nrm (⇑θS) d δ * x := by
  have := nrm_tw A.θm d x δ
  rw [show (⇑A.θm)^[d] x = x from A.θd_g x] at this
  exact this
omit A in
theorem isClosed_Cz_of_t2Space {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G] (g : G) :
    IsClosed (ElementCentralizer g : Set G) := by
  have : (ElementCentralizer g : Set G) = {x | x * g = g * x} := Set.ext fun x => Subgroup.mem_centralizer_singleton_iff
  rw [this]
  exact isClosed_eq (continuous_id.mul continuous_const) (continuous_const.mul continuous_id)
theorem reg (hAP : AdelicToriProperties) (hn : 0 < n) {γ : FiniteAdelicGLAwayFrom₂ n S} (hγ : HasRegularRationalCharpoly _ γ) : (∀ u, u ∉ S → Sep (cp u γ.1)) ∧
    (∀ᶠ u in cofinite, u ∉ S → Good (cp u γ.1).val.charpoly) ∧ IsTwistedConjProperMod (ElementCentralizer (jS γ)).subtype id (jS γ) ∧
    (∀ a ∈ ElementCentralizer (jS γ), ∀ b ∈ ElementCentralizer (jS γ), a * b = b * a) ∧ IsTwistedConjProperMod (ElementCentralizer γ).subtype id γ ∧ (∀ a ∈ ElementCentralizer γ, ∀ b ∈ ElementCentralizer γ, a * b = b * a) := by
  obtain ⟨P, hP, hP0, hcp⟩ := hγ
  have h0L : (P.map (algebraMap F L)).eval 0 ≠ 0 := by
    rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_map, Polynomial.coeff_zero_eq_eval_zero]
    exact (_root_.map_ne_zero _).2 hP0
  obtain ⟨hprp, -, comm, -⟩ := (hAP L n hn).1 SL (P.map (algebraMap F L)) (jS γ) hP.map h0L (A.reg_L hcp)
  obtain ⟨hprp', -, comm', -⟩ := (hAP F n hn).1 S P γ hP hP0 hcp
  refine ⟨fun u hu => SimpleTraceFormula.AdelicGroupAwayFromS.sep_w hP hcp hu, ?_, hprp, comm, hprp', comm'⟩
  filter_upwards [SimpleTraceFormula.AdelicGroupAwayFromS.good_ae hP] with u hg hu
  rw [hcp u hu]; exact hg
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem tp (hAP : AdelicToriProperties) (hn : 0 < n) : TwistedCentraliserProperties jS θS d (HasRegularRationalCharpoly _) := by
  have := A.sF.lgS S
  have := A.sL.lgS SL
  refine ⟨A.inclusion_isClosedEmbedding, fun γ hγ δ h1 h2 => ?_⟩
  obtain ⟨hS, hG, hprp, comm, -, -⟩ := A.reg hAP hn hγ
  have hδ : δ ∈ ElementCentralizer (jS γ) := Subgroup.mem_centralizer_singleton_iff.2 h1.eq
  have hθT : ∀ t ∈ ElementCentralizer (jS γ), A.θm t ∈ ElementCentralizer (jS γ) := fun t ht => Subgroup.mem_centralizer_singleton_iff.2 (by
    have e := congrArg A.θm (Subgroup.mem_centralizer_singleton_iff.1 ht)
    rw [map_mul, map_mul, show A.θm (jS γ) = jS γ from A.θj_g γ] at e
    exact e)
  refine ⟨isTwistedConjProperMod_of_fixed_centralizer jS A.θm θS.continuous d A.θd_g h1 h2 (isClosed_Cz_of_t2Space _) comm hθT hprp (fun c hc hN => ?_) (fun z hz hzθ => ?_),
    fun t ht => ?_, fun δ' a b => A.hilbert90_twistedConj_of_norm_eq hn γ hS hG h1 h2 a b⟩
  · have hm := nrm_mul_T A.θm _ comm hθT d hδ hc
    obtain ⟨k, hk1, hk2⟩ := A.hilbert90_twistedConj_of_norm_eq hn γ hS hG h1 h2 (δ' := δ * c)
      (Commute.mul_left h1 (Subgroup.mem_centralizer_singleton_iff.1 hc)) (by
        have := hm.1
        rw [hN, mul_one] at this
        exact this.trans h2)
    have hkT : k ∈ ElementCentralizer (jS γ) := Subgroup.mem_centralizer_singleton_iff.2 hk1.eq
    refine ⟨k, hkT, ?_⟩
    have e := comm _ hδ _ (inv_mem (hθT k hkT))
    calc (A.θm k)⁻¹ * k = δ⁻¹ * (δ * (A.θm k)⁻¹) * k := by group
      _ = δ⁻¹ * ((A.θm k)⁻¹ * δ * k) := by rw [e]; group
      _ = δ⁻¹ * (δ * c) := by rw [hk2]; rfl
      _ = c := by group
  · obtain ⟨g, hg⟩ := A.fix_g z hzθ
    refine ⟨g, Subgroup.mem_centralizer_singleton_iff.2 (A.inclusion_injective₂ ?_), hg⟩
    rw [map_mul, map_mul, hg]
    exact Subgroup.mem_centralizer_singleton_iff.1 hz
  · exact comm _ hδ _ (Subgroup.mem_centralizer_singleton_iff.2 (by
      rw [← map_mul, ← map_mul, Subgroup.mem_centralizer_singleton_iff.1 ht]))
theorem exist_d {γ g₀ : FiniteAdelicGLAwayFrom₂ n S} (h : g₀⁻¹ * γ * g₀ ∈ IntegralSubgroupAwayFromS n S) : ∃ d' : FiniteAdelicGLAwayFrom₂ n SL, Commute d' (jS γ) ∧ nrm (⇑θS) d d' = jS γ ∧
    ∀ x, x⁻¹ * jS γ * x ∈ IntegralSubgroupAwayFromS n SL → x⁻¹ * d' * x ∈ IntegralSubgroupAwayFromS n SL := by
  obtain ⟨d₀, h1, h2, h3⟩ := A.norm_g _ h
  have hj : jS (g₀⁻¹ * γ * g₀) = (jS g₀)⁻¹ * jS γ * jS g₀ := by rw [map_mul, map_mul, map_inv]
  rw [hj] at h1 h2 h3
  refine ⟨jS g₀ * d₀ * (jS g₀)⁻¹, ?_, ?_, fun x hx => ?_⟩
  · have := h1.eq
    show jS g₀ * d₀ * (jS g₀)⁻¹ * jS γ = jS γ * (jS g₀ * d₀ * (jS g₀)⁻¹)
    calc _ = jS g₀ * (d₀ * ((jS g₀)⁻¹ * jS γ * jS g₀)) * (jS g₀)⁻¹ := by group
      _ = jS g₀ * (((jS g₀)⁻¹ * jS γ * jS g₀) * d₀) * (jS g₀)⁻¹ := by rw [this]
      _ = _ := by group
  · have e1 : jS g₀ * d₀ * (jS g₀)⁻¹ = (θS (jS g₀)⁻¹)⁻¹ * d₀ * (jS g₀)⁻¹ := by
      rw [map_inv, A.θj_g, inv_inv]
    rw [e1, A.nrm_tw', h2]; group
  · have := h3 ((jS g₀)⁻¹ * x) (by
      convert hx using 1
      group)
    convert this using 1
    group
theorem twisted_conj_integral_iff {γ : FiniteAdelicGLAwayFrom₂ n S} {d' : FiniteAdelicGLAwayFrom₂ n SL} (h2 : nrm (⇑θS) d d' = jS γ)
    (h3 : ∀ x, x⁻¹ * jS γ * x ∈ IntegralSubgroupAwayFromS n SL → x⁻¹ * d' * x ∈ IntegralSubgroupAwayFromS n SL) (x : FiniteAdelicGLAwayFrom₂ n SL) :
    (θS x)⁻¹ * d' * x ∈ IntegralSubgroupAwayFromS n SL ↔ ∃ y, y⁻¹ * γ * y ∈ IntegralSubgroupAwayFromS n S ∧ ∃ κ ∈ IntegralSubgroupAwayFromS n SL, x = jS y * κ := by
  constructor
  · intro hq
    have e1 : x⁻¹ * jS γ * x ∈ IntegralSubgroupAwayFromS n SL := by
      have := A.norm_mem_integralSubgroupAwayFromS hq d
      rwa [A.nrm_tw', h2] at this
    have e2 := h3 x e1
    have e3 : (θS x)⁻¹ * x ∈ IntegralSubgroupAwayFromS n SL := by
      have := mul_mem hq (inv_mem e2)
      convert this using 1
      group
    obtain ⟨g, κ, hκ, rfl⟩ := A.h1k_g x e3
    refine ⟨g, (A.jS_mem_KS_iff _).1 ?_, κ, hκ, rfl⟩
    have e4 : jS (g⁻¹ * γ * g) = κ * ((jS g * κ)⁻¹ * jS γ * (jS g * κ)) * κ⁻¹ := by
      rw [map_mul, map_mul, map_inv]; group
    rw [e4]; exact mul_mem (mul_mem hκ e1) (inv_mem hκ)
  · rintro ⟨y, hy, κ, hκ, rfl⟩
    have e1 := h3 (jS y) (by
      have := (A.jS_mem_KS_iff _).2 hy
      rwa [map_mul, map_mul, map_inv] at this)
    have e2 : (θS (jS y * κ))⁻¹ * d' * (jS y * κ) = (θS κ)⁻¹ * ((jS y)⁻¹ * d' * jS y) * κ := by
      rw [map_mul, A.θj_g]; group
    rw [e2]
    exact mul_mem (mul_mem (inv_mem (A.θK_g hκ)) e1) hκ
end GluedBaseChangeData
end SimpleTraceFormula.Unit
end
end
section
open scoped NumberField Topology Classical
open Matrix Filter Polynomial MeasureTheory NumberField
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicComparison (GLv)
set_option linter.unusedSectionVars false
noncomputable section
namespace SimpleTraceFormula.Unit
variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L] {n d : ℕ} {S : Finset (Pl F)}
  {SL : Finset (Pl L)} {jS : FiniteAdelicGLAwayFrom₂ n S →* FiniteAdelicGLAwayFrom₂ n SL} {θS : FiniteAdelicGLAwayFrom₂ n SL ≃ₜ* FiniteAdelicGLAwayFrom₂ n SL} (A : GluedBaseChangeData jS θS d)
namespace GluedBaseChangeData
include A
theorem om (hAP : AdelicToriProperties) (hn : 0 < n) (μ : Measure (FiniteAdelicGLAwayFrom₂ n S)) (μ' : Measure (FiniteAdelicGLAwayFrom₂ n SL)) (hμ : μ.IsHaarMeasure) (hμ' : μ'.IsHaarMeasure) :
    ∃ c : ℝ, 0 < c ∧ OrbitalIntegralsMatch jS θS d μ μ' (HasRegularRationalCharpoly _) c (one SL) (one S) := by
  have := A.sF.lgS S
  have := A.sL.lgS SL
  have := A.sF.uhS S μ hμ
  have := A.sL.uhS SL μ' hμ'
  have hKc := isCompact_integralSubgroupAwayFromS A.sF S
  have hKo := isOpen_integralSubgroupAwayFromS A.sF S
  have hKc' := isCompact_integralSubgroupAwayFromS A.sL SL
  have hKo' := isOpen_integralSubgroupAwayFromS A.sL SL
  have pos : ∀ {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [LG G] (m : Measure G) [m.IsHaarMeasure]
      (K : Subgroup G), IsCompact (K : Set G) → IsOpen (K : Set G) → 0 < m.real K := fun m _ K h1 h2 =>
    ENNReal.toReal_pos (h2.measure_pos m ⟨1, one_mem K⟩).ne' h1.measure_lt_top.ne
  refine ⟨μ'.real (IntegralSubgroupAwayFromS n SL) / μ.real (IntegralSubgroupAwayFromS n S), div_pos (pos μ' _ hKc' hKo') (pos μ _ hKc hKo), fun γ hγ => ⟨fun δ h1 h2 ν hν => ?_, fun ⟨g, hg⟩ => ?_⟩⟩
  · obtain ⟨hS, hG, -, comm, hprp, commF⟩ := A.reg hAP hn hγ
    by_cases hY : ∃ g₀, g₀⁻¹ * γ * g₀ ∈ IntegralSubgroupAwayFromS n S
    · obtain ⟨g₀, hg₀⟩ := hY
      obtain ⟨d', e1, e2, e3⟩ := A.exist_d hg₀
      obtain ⟨-, tp2⟩ := A.tp hAP hn
      obtain ⟨-, cd, -⟩ := tp2 γ hγ d' e1 e2
      obtain ⟨k, hk1, hk2⟩ := A.hilbert90_twistedConj_of_norm_eq hn γ hS hG e1 e2 h1 h2
      have ck : ∀ t ∈ ElementCentralizer γ, Commute k (jS t) := fun t ht => comm _ (Subgroup.mem_centralizer_singleton_iff.2 hk1.eq) _
        (Subgroup.mem_centralizer_singleton_iff.2 (by rw [← map_mul, ← map_mul, Subgroup.mem_centralizer_singleton_iff.1 ht]))
      have hB := SimpleTraceFormula.omB _ _ μ' jS A.θm (one SL) γ d' k ν A.inclusion_isClosedEmbedding θS.continuous A.θj_g (A.sL.one_locConstCompact SL).1.continuous
        (isClosed_Cz_of_t2Space γ) commF hν cd ck
      have hA := SimpleTraceFormula.omA _ _ μ μ' jS A.θm (IntegralSubgroupAwayFromS n S) (IntegralSubgroupAwayFromS n SL) (one S) (one SL) γ d' ν A.inclusion_isClosedEmbedding θS.continuous hKc hKo hKc' hKo' A.jS_mem_KS_iff
        A.θj_g one_eq one_eq (isClosed_Cz_of_t2Space γ) commF hν hprp cd (A.twisted_conj_integral_iff e2 e3)
      rw [hk2]
      exact hB.trans hA
    · have z1 : ∀ x : FiniteAdelicGLAwayFrom₂ n SL, one SL ((θS x)⁻¹ * δ * x) = 0 := fun x => by
        rw [one_eq, if_neg]
        intro hq
        have := A.norm_mem_integralSubgroupAwayFromS hq d
        rw [A.nrm_tw', h2] at this
        exact hY (A.conj_g γ x this)
      have z2 : ∀ x : FiniteAdelicGLAwayFrom₂ n S, one S ((id x)⁻¹ * γ * x) = 0 := fun x => by
        rw [one_eq, if_neg]
        exact fun h => hY ⟨x, h⟩
      simp only [TwistedOrbitalIntegral₂, z1, z2, integral_zero, mul_zero]
  · have hg' : g⁻¹ * γ * g ∈ IntegralSubgroupAwayFromS n S := by
      by_contra h
      exact hg (by rw [one_eq, if_neg h])
    obtain ⟨d', e1, e2, -⟩ := A.exist_d hg'
    exact ⟨d', e1, e2⟩
end GluedBaseChangeData
end SimpleTraceFormula.Unit
open SimpleTraceFormula.Unit in
theorem SimpleTraceFormula.unit : AdelicGroupProperties → AdelicToriProperties → LF → LocalTwistedCentraliserProperties → UnitFundamentalLemma := fun hs hAP hL _ F L _ _ _ _ _ _ _ σ m n hp hd ho hn T N b hU => by
  obtain ⟨h1, h2, -, -, -, -⟩ := hL F L σ m n hp hd ho hn
  let A : GluedBaseChangeData b.jS b.θS (m + 1) :=
    { sF := hs F n
      sL := hs L n
      pk := fun u hu => (nonempty_placesAboveData hL hp hd ho hn b u (hU u hu)).some
      up := h1
      un := h2
      SLi := b.SL_iff
      jc := b.j_S }
  exact ⟨A.tp hAP hn, fun μ μ' hμ hμ' => A.om hAP hn μ μ' hμ hμ'⟩
end
end
