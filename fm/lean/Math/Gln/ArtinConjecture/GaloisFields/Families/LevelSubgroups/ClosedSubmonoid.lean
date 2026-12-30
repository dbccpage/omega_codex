import Mathlib
import Gln.Functoriality.SmallRank.Adeles.AdelicGroups.LocalField
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Topology
open scoped RestrictedProduct
noncomputable section
namespace ArtinGaloisProofs.LevelSubgroupCompactOpen
variable {K : Type} [Field K] [NumberField K]

theorem int_compact (v : HeightOneSpectrum (𝓞 K)) :
    IsCompact (v.adicCompletionIntegers K : Set (v.adicCompletion K)) := by
  have e : (v.adicCompletionIntegers K : Set (v.adicCompletion K)) = {x | ‖x‖ ≤ 1} := Set.ext fun x => SymplecticTransfer.mem_int_iff x
  rw [e]; exact SymplecticTransfer.isCompact_int v

theorem finiteAdeleRing_t2Space : T2Space (FiniteAdeleRing (𝓞 K) K) := inferInstanceAs <|
  T2Space (Πʳ v : HeightOneSpectrum (𝓞 K), [v.adicCompletion K, v.adicCompletionIntegers K])

theorem finiteAdeleRing_continuous_eval (v : HeightOneSpectrum (𝓞 K)) : Continuous fun x : FiniteAdeleRing (𝓞 K) K => x v :=
  RestrictedProduct.continuous_eval v

theorem integralFiniteAdeles_isOpen_and_isCompact : IsOpen {x : FiniteAdeleRing (𝓞 K) K | ∀ v, x v ∈ v.adicCompletionIntegers K} ∧
    IsCompact {x : FiniteAdeleRing (𝓞 K) K | ∀ v, x v ∈ v.adicCompletionIntegers K} := by
  constructor
  · exact RestrictedProduct.isOpen_forall_mem (R := fun v : HeightOneSpectrum (𝓞 K) => v.adicCompletion K)
      (A := fun v => (v.adicCompletionIntegers K : Set (v.adicCompletion K))) fun v => Valued.isOpen_valuationSubring _
  · have (v : HeightOneSpectrum (𝓞 K)) : CompactSpace (v.adicCompletionIntegers K : Set (v.adicCompletion K)) :=
      isCompact_iff_compactSpace.1 (int_compact v)
    have h := isCompact_range (RestrictedProduct.isEmbedding_structureMap
      (R := fun v : HeightOneSpectrum (𝓞 K) => v.adicCompletion K)
      (A := fun v => (v.adicCompletionIntegers K : Set (v.adicCompletion K))) (𝓕 := cofinite)).continuous
    rw [RestrictedProduct.range_structureMap] at h
    exact h

theorem finiteAdele_pi_isOpen_and_isCompact (C : ∀ v : HeightOneSpectrum (𝓞 K), Set (v.adicCompletion K))
    (hC : ∀ v, IsClopen (C v)) (hs : ∀ v, C v ⊆ v.adicCompletionIntegers K)
    (hf : {v | ¬ (v.adicCompletionIntegers K : Set (v.adicCompletion K)) ⊆ C v}.Finite) :
    IsOpen {x : FiniteAdeleRing (𝓞 K) K | ∀ v, x v ∈ C v} ∧ IsCompact {x : FiniteAdeleRing (𝓞 K) K | ∀ v, x v ∈ C v} := by
  constructor
  · have e : {x : FiniteAdeleRing (𝓞 K) K | ∀ v, x v ∈ C v} =
        {x : FiniteAdeleRing (𝓞 K) K | ∀ v, x v ∈ v.adicCompletionIntegers K} ∩
          ⋂ v ∈ hf.toFinset, (fun x : FiniteAdeleRing (𝓞 K) K => x v) ⁻¹' C v := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_preimage, Set.Finite.mem_toFinset]
      constructor
      · exact fun h => ⟨fun v => hs v (h v), fun v _ => h v⟩
      · intro h v
        by_cases hv : (v.adicCompletionIntegers K : Set (v.adicCompletion K)) ⊆ C v
        · exact hv (h.1 v)
        · exact h.2 v hv
    rw [e]
    exact integralFiniteAdeles_isOpen_and_isCompact.1.inter (isOpen_biInter_finset fun v _ => (hC v).2.preimage (finiteAdeleRing_continuous_eval v))
  · refine integralFiniteAdeles_isOpen_and_isCompact.2.of_isClosed_subset ?_ fun x hx v => hs v (hx v)
    rw [Set.setOf_forall]
    exact isClosed_iInter fun v => (hC v).1.preimage (finiteAdeleRing_continuous_eval v)

variable {N : Type} [Fintype N] [DecidableEq N] {A : Type} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A]

theorem mat_pi (S : N → N → Set A) (ho : ∀ i j, IsOpen (S i j)) (hc : ∀ i j, IsCompact (S i j)) :
    IsOpen {m : Matrix N N A | ∀ i j, m i j ∈ S i j} ∧ IsCompact {m : Matrix N N A | ∀ i j, m i j ∈ S i j} := by
  refine ⟨?_, isCompact_pi_infinite fun i => isCompact_pi_infinite (hc i)⟩
  simp only [Set.setOf_forall]
  exact isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j =>
    (ho i j).preimage (continuous_id.matrix_elem i j)

theorem gl_pair [T2Space A] {X Y : Set (Matrix N N A)} (hX : IsOpen X) (hX' : IsCompact X) (hY : IsOpen Y) (hY' : IsCompact Y) :
    IsOpen {u : GL N A | u.val ∈ X ∧ u⁻¹.val ∈ Y} ∧ IsCompact {u : GL N A | u.val ∈ X ∧ u⁻¹.val ∈ Y} := by
  refine ⟨(hX.preimage Units.continuous_val).inter (hY.preimage Units.continuous_coe_inv), ?_⟩
  rw [Units.isEmbedding_embedProduct.isCompact_iff]
  have e : Units.embedProduct (Matrix N N A) '' {u : GL N A | u.val ∈ X ∧ u⁻¹.val ∈ Y} =
      (X ×ˢ (MulOpposite.op '' Y)) ∩ {p | p.1 * p.2.unop = 1 ∧ p.2.unop * p.1 = 1} := by
    ext p
    constructor
    · rintro ⟨u, hu, rfl⟩
      exact ⟨⟨hu.1, _, hu.2, rfl⟩, u.mul_inv, u.inv_mul⟩
    · rintro ⟨⟨h1, y, h2, h3⟩, h4, h5⟩
      obtain ⟨a, b⟩ := p
      subst h3
      exact ⟨⟨a, y, h4, h5⟩, ⟨h1, h2⟩, rfl⟩
  rw [e]
  refine (hX'.prod (hY'.image MulOpposite.continuous_op)).inter_right (IsClosed.inter ?_ ?_)
  · exact isClosed_eq (continuous_fst.mul (MulOpposite.continuous_unop.comp continuous_snd)) continuous_const
  · exact isClosed_eq ((MulOpposite.continuous_unop.comp continuous_snd).mul continuous_fst) continuous_const

theorem inv_mem_of_compact {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (H : Subgroup G)
    (hH : IsCompact (H : Set G)) (M : Submonoid G) (hM : IsClosed (M : Set G)) (hle : (M : Set G) ⊆ H) {g : G}
    (hg : g ∈ M) : g⁻¹ ∈ M := by
  have : CompactSpace H := isCompact_iff_compactSpace.1 hH
  have h : MapClusterPt (⟨g, hle hg⟩ : H)⁻¹ atTop ((⟨g, hle hg⟩ : H) ^ · : ℕ → H) :=
    mapClusterPt_inv_atTop_pow.2 (mapClusterPt_self_atTop_pow _)
  have h2 : IsClosed ((fun x : H => (x : G)) ⁻¹' (M : Set G)) := hM.preimage continuous_subtype_val
  have := h2.mem_of_mapClusterPt h (.of_forall fun k => by simpa using pow_mem hg k)
  simpa using this

variable {F : Type} [Field F] {Γ₀ : Type} [LinearOrderedCommGroupWithZero Γ₀] [Valued F Γ₀]

theorem clopen_ball (a : F) (P : Γ₀ → Prop) (hmono : ∀ s t, s ≤ t → P t → P s)
    {x : F} (hx : x ≠ 0) (hP : P (Valued.v x)) : IsClopen {y : F | P (Valued.v (y - a))} := by
  have key : ∀ y z : F, Valued.v (z - y) ≤ Valued.v x → P (Valued.v (y - a)) → P (Valued.v (z - a)) := by
    intro y z hz hy
    have h := Valued.v.map_add (z - y) (y - a)
    rw [sub_add_sub_cancel] at h
    rcases le_max_iff.1 h with h | h
    · exact hmono _ _ (h.trans hz) hP
    · exact hmono _ _ h hy
  have nb : ∀ y : F, {z : F | Valued.v (z - y) ≤ Valued.v x} ∈ 𝓝 y := fun y => by
    refine Valued.mem_nhds.2 ⟨Units.mk0 (Valued.v.restrict x) (by simpa using hx), fun z hz => ?_⟩
    exact le_of_lt (show Valued.v (z - y) < Valued.v x by simpa using hz)
  constructor
  · rw [← isOpen_compl_iff]
    exact isOpen_iff_mem_nhds.2 fun y hy => Filter.mem_of_superset (nb y) fun z hz hz' =>
      hy (key z y (by rw [Valuation.map_sub_swap]; exact hz) hz')
  · exact isOpen_iff_mem_nhds.2 fun y hy => Filter.mem_of_superset (nb y) fun z hz => key y z hz hy

end ArtinGaloisProofs.LevelSubgroupCompactOpen
