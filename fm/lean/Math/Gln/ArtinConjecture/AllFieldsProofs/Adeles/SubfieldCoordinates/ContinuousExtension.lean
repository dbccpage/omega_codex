import Mathlib
import Gln.ForMathlib.Compatibility.MemLp
import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.KatzMeasure.Coordinates.Defs
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.Adele.StrongApproximation
set_option autoImplicit false

noncomputable section
open NumberField IsDedekindDomain Filter Topology Set
open ArtinSoluble.Z.K (box)
open ArtinGalois.Z (FiniteAdeles₈)
namespace ArtinAllFieldsLemmas.AdelicLinearHomeomorphism
variable {k K : Type} [Field k] [NumberField k] [Field K] [NumberField K] {a b : Type} [Fintype a] [Fintype b]

theorem denom (f : (a → k) →+ (b → K)) :
    ∃ d : ℕ, d ≠ 0 ∧ ∀ x : a → 𝓞 k, ∀ j, ∃ y : 𝓞 K, (y : K) = (d : K) * f (fun i => (x i : k)) j := by
  classical
  let g : (a → 𝓞 k) →+ (b → K) := f.comp ((algebraMap (𝓞 k) k).toAddMonoidHom.compLeft a)
  obtain ⟨s, hs⟩ := (Module.Finite.fg_top : (⊤ : Submodule ℤ (a → 𝓞 k)).FG)
  obtain ⟨z, hz, hint⟩ := exists_integral_multiples ℤ ℚ ((s ×ˢ (Finset.univ : Finset b)).image fun q => g q.1 q.2)
  have key : ∀ x : a → 𝓞 k, ∀ j, IsIntegral ℤ (z • g x j) := by
    intro x
    have hx : x ∈ Submodule.span ℤ (s : Set (a → 𝓞 k)) := hs ▸ Submodule.mem_top
    induction hx using Submodule.span_induction with
    | mem x h => exact fun j => hint _ (Finset.mem_image.2 ⟨(x, j), by simpa using h, rfl⟩)
    | zero => intro j; simpa using isIntegral_zero
    | add x y _ _ hx hy => intro j; simpa [smul_add] using (hx j).add (hy j)
    | smul c x _ hx => intro j; rw [map_zsmul, Pi.smul_apply, smul_comm]; exact (hx j).smul c
  refine ⟨z.natAbs, Int.natAbs_ne_zero.2 hz, fun x j => ⟨⟨_, ?_⟩, rfl⟩⟩
  rw [mem_integralClosure_iff]
  have h := key x j
  rcases Int.natAbs_eq z with e | e <;> rw [e] at h <;> simp only [neg_smul, zsmul_eq_mul, Int.cast_natCast] at h
  · exact h
  · have h2 := h.neg; rw [neg_neg] at h2; exact h2

theorem diag_mem_box {f : (a → k) →+ (b → K)} {d : ℕ} (hd : d ≠ 0)
    (hf : ∀ x : a → 𝓞 k, ∀ j, ∃ y : 𝓞 K, (y : K) = (d : K) * f (fun i => (x i : k)) j) {m : ℕ} (hm : m ≠ 0) {x : a → k}
    (hx : ArtinSoluble.Z.K.Ad.diag x ∈ box univ 0 ((m * d : ℕ) : k)) : ArtinSoluble.Z.K.Ad.diag (f x) ∈ box univ 0 (m : K) := by
  have hmd : ((m * d : ℕ) : k) ≠ 0 := Nat.cast_ne_zero.2 (mul_ne_zero hm hd)
  rw [ArtinSoluble.Z.K.Ad.mem_box_univ (Nat.cast_ne_zero.2 hm)]
  rw [ArtinSoluble.Z.K.Ad.mem_box_univ hmd] at hx
  simp only [Pi.zero_apply, sub_zero, ArtinSoluble.Z.K.Ad.diag_apply, ← map_mul] at hx ⊢
  choose z hz using fun i => ArtinSoluble.Z.K.Ad.of_alg_mem (hx i)
  have e : x = (m * d) • fun i => (z i : k) := funext fun i => by
    rw [Pi.smul_apply, nsmul_eq_mul, hz i, mul_inv_cancel_left₀ hmd]
  intro j
  obtain ⟨y, hy⟩ := hf z j
  have e' : (m : K)⁻¹ * f x j = y := by
    rw [hy, e, map_nsmul, Pi.smul_apply, nsmul_eq_mul, Nat.cast_mul, mul_assoc, inv_mul_cancel_left₀ (Nat.cast_ne_zero.2 hm)]
  rw [e']
  exact ArtinSoluble.Z.K.Ad.alg_mem y

theorem exists_ext (f : (a → k) →+ (b → K)) :
    ∃ F : (a → FiniteAdeles₈ k) →+ (b → FiniteAdeles₈ K), Continuous F ∧ ∀ x, F (ArtinSoluble.Z.K.Ad.diag x) = ArtinSoluble.Z.K.Ad.diag (f x) := by
  obtain ⟨d, hd, hf⟩ := denom f
  let := IsTopologicalAddGroup.rightUniformSpace (a → FiniteAdeles₈ k)
  have : IsUniformAddGroup (a → FiniteAdeles₈ k) := isUniformAddGroup_of_addCommGroup
  let := IsTopologicalAddGroup.rightUniformSpace (b → FiniteAdeles₈ K)
  have : IsUniformAddGroup (b → FiniteAdeles₈ K) := isUniformAddGroup_of_addCommGroup
  have : WeaklyLocallyCompactSpace (b → FiniteAdeles₈ K) := ⟨fun x => ⟨_, ArtinSoluble.Z.K.Ad.isCompact_box x (1 : ℕ),
    (ArtinSoluble.Z.K.Ad.hasBasis_box x).mem_of_mem one_ne_zero⟩⟩
  have : CompleteSpace (b → FiniteAdeles₈ K) := CompatibilityTheory.IsRightUniformAddGroup.completeSpace_of_weaklyLocallyCompactSpace
  let : UniformSpace (a → k) := UniformSpace.comap (ArtinSoluble.Z.K.Ad.diag (k := k) (n := a)) inferInstance
  have : IsUniformAddGroup (a → k) := IsUniformAddGroup.comap (ArtinSoluble.Z.K.Ad.diag (k := k) (n := a))
  have he : IsUniformInducing (ArtinSoluble.Z.K.Ad.diag (k := k) (n := a)) := ⟨rfl⟩
  let g : (a → k) →+ (b → FiniteAdeles₈ K) := (ArtinSoluble.Z.K.Ad.diag (k := K) (n := b)).comp f
  have hg : UniformContinuous g := by
    refine uniformContinuous_of_tendsto_zero ?_
    rw [he.isInducing.nhds_eq_comap, map_zero]
    refine (((ArtinSoluble.Z.K.Ad.hasBasis_box 0).comap _).tendsto_iff (ArtinSoluble.Z.K.Ad.hasBasis_box 0)).2 fun m hm => ?_
    exact ⟨m * d, mul_ne_zero hm hd, fun x hx => diag_mem_box hd hf hm hx⟩
  let de := he.isDenseInducing ArtinSoluble.Z.K.Ad.dense_diag
  have hc : Continuous (de.extend g) :=
    (uniformContinuous_uniformly_extend he ArtinSoluble.Z.K.Ad.dense_diag hg).continuous
  have hh : ∀ x, de.extend g (ArtinSoluble.Z.K.Ad.diag x) = g x := fun x =>
    de.extend_eq hg.continuous x
  refine ⟨AddMonoidHom.mk' (de.extend g) fun u v => ?_, hc, hh⟩
  refine ArtinSoluble.Z.K.Ad.dense_diag.induction_on₂ (p := fun u v => de.extend g (u + v) = de.extend g u + de.extend g v)
    (isClosed_eq (hc.comp (continuous_fst.add continuous_snd)) ((hc.comp continuous_fst).add (hc.comp continuous_snd)))
    (fun x y => ?_) u v
  rw [← map_add, hh, hh, hh, map_add]

end ArtinAllFieldsLemmas.AdelicLinearHomeomorphism
