import Gln.AnabelianGeometry.ProPReciprocityLaw.PrimeTwo.LocalBigMonodromy.LeafMonodromyStatements
import Gln.AnabelianGeometry.ProPReciprocityLaw.PrimeTwo.LocalBigMonodromy.RationalCohomologyFrame.FoxCalculus
import Gln.AnabelianGeometry.ProPReciprocityLaw.PrimeTwo.LocalBigMonodromy.LaplaceTransform.MomentFunctionals
import Gln.AnabelianGeometry.ProPReciprocityLaw.Density.Magnus.Jacobian

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Two
open Filter Topology PowerSeries Laplace Descent Density Module FoxCalculus₂
open scoped PowerSeries.WithPiTopology

theorem FoxCalculus₂.mul_trace_eq {k V : Type} [Field k] [AddCommGroup V] [Module k V] [FiniteDimensional k V] {r : ℕ}
    (dim : finrank k V = r) (e : Fin r → V) (φ : Fin r → Dual k V) {d : k} (hd : d ≠ 0)
    (h : ∀ i j, φ i (e j) = if i = j then d else 0) (T : End k V) : d * T.trace k V = ∑ i, φ i (T (e i)) := by
  have free : LinearIndependent k e :=
    Fintype.linearIndependent_iff.2 fun u hu i => by simpa [h, hd] using congrArg (φ i) hu
  obtain ⟨b, rfl⟩ : ∃ b : Basis (Fin r) k V, ⇑b = e :=
    ⟨_, Basis.coe_mk free (free.span_eq_top_of_card_eq_finrank' (by simp [dim])).ge⟩
  have coord (i) : φ i = d • b.coord i := b.ext fun j => by simp [h, Finsupp.single_apply, eq_comm]
  simp [LinearMap.trace_eq_matrix_trace k b, Matrix.trace, LinearMap.toMatrix_apply, coord, Finset.mul_sum]

variable {p g r : ℕ} [Fact p.Prime] {P : Type} [Group P] [TopologicalSpace P] {Y : Curve p (PadicAlgCl p) P}
  {ψ θ : Character p P}

namespace FoxCalculus₂
variable (L : Leaf Y r)

theorem ω_mul (x y : P) : L.ω (x * y) = L.ω x + L.ω y := by
  simp only [Leaf.ω, L.weight₀.1.2 x trivial y trivial, L.weight₁.1.2 x trivial y trivial, map_add]
  ring

theorem ω_one : L.ω 1 = 0 := by simpa using ω_mul L 1 1

theorem continuous_ω : Continuous L.ω :=
  ((continuous_algebraMap _ _).comp (continuousOn_univ.1 L.weight₁.1.1)).sub
    (continuous_const.mul ((continuous_algebraMap _ _).comp (continuousOn_univ.1 L.weight₀.1.1)))

variable (ψ) in
def universalCharacterHom : P →* L.K⟦X⟧ where
  toFun := L.character ψ
  map_one' := by simp [Leaf.character, ω_one]
  map_mul' x y := by simp [Leaf.character, ω_mul, expSeries_add_eq_mul, mul_mul_mul_comm]

theorem coe_universalCharacterHom : ⇑(universalCharacterHom ψ L) = L.character ψ := rfl

theorem isCocycle_iff {c : P → L.K⟦X⟧} : L.IsCocycle ψ c ↔ Continuous c ∧ IsCrossed (universalCharacterHom ψ L) c := by
  rw [IsCrossed, coe_universalCharacterHom]
  exact ⟨fun h => ⟨h.1, h.2⟩, fun h => ⟨h.1, h.2⟩⟩

theorem character_mem (y : P) : L.character ψ y ∈ L.rational ψ :=
  Subring.le_topologicalClosure _ (Subring.subset_closure ⟨y, rfl⟩)

theorem constantCoeff_character (y : P) : constantCoeff (L.character ψ y) = L.const (ψ y) := by
  simp [Leaf.character]

theorem continuous_character [IsTopologicalGroup P] (hψ : IsOpen (ψ.ker : Set P)) : Continuous (L.character ψ) :=
  ((Character.isLocallyConstant hψ).comp fun u => C (L.const u.val)).continuous.mul
    (continuous_expSeries.comp (continuous_ω L))

theorem const_ne_one {y : P} (hy : ψ y ≠ 1) : L.const (ψ y) ≠ 1 :=
  fun h => hy (Units.ext ((map_eq_one_iff _ L.const.injective).1 h))

theorem tendsto_pow : Tendsto ((p : L.rational ψ) ^ ·) atTop (𝓝 0) := by
  have : ‖(p : L.K)‖ < 1 := by
    rw [← map_natCast (algebraMap ℂ_[p] L.K), norm_algebraMap', ← map_natCast (algebraMap ℚ_[p] ℂ_[p]),
      norm_algebraMap']
    exact Padic.norm_p_lt_one
  simpa [tendsto_subtype_rng, Function.comp_def] using
    (WithPiTopology.continuous_C.tendsto 0).comp (tendsto_pow_atTop_nhds_zero_of_norm_lt_one this)

theorem exists_isDual [IsTopologicalGroup P] (facts : L.IwasawaImageIsCompactMeasureRing₂ ψ) (hψ : IsOpen (ψ.ker : Set P)) {y : P}
    {z : Fin g → P} (h : IsCoordinates p y z) :
    ∃ c, IsDual (universalCharacterHom ψ L) y z c ∧ ∀ k x, c k x ∈ L.rational ψ := by
  have : CompactSpace (L.rational ψ) := isCompact_iff_compactSpace.1 facts.isCompact
  have : TotallyDisconnectedSpace L.K⟦X⟧ := inferInstanceAs (TotallyDisconnectedSpace ((Unit →₀ ℕ) → L.K))
  obtain ⟨c, hc⟩ := h.exists_isDual (χ := (universalCharacterHom ψ L).codRestrict (L.rational ψ) (character_mem L))
    (tendsto_pow L) ((continuous_character L hψ).subtype_mk _)
  exact ⟨_, hc.map (L.rational ψ).subtype continuous_subtype_val fun _ => rfl, fun k x => (c k x).2⟩

end FoxCalculus₂

variable [IsTopologicalGroup P]

theorem Leaf.Contains.isOpen_ker {L : Leaf Y r} (h : L.Contains θ) : IsOpen (θ.ker : Set P) := by
  obtain ⟨ε, hε, h⟩ := h
  exact θ.ker.isOpen_of_mem_nhds
    ((((FoxCalculus₂.continuous_ω L).norm.tendsto 1).eventually_le_const (by simpa [FoxCalculus₂.ω_one] using hε)).mono h)

variable [CompactSpace P] [TotallyDisconnectedSpace P] (hP : IsProSurfaceGroup p g P)
include hP

theorem FoxCalculus₂.mul_memberTrace_eq (hψ : IsOpen (ψ.ker : Set P)) (ne : ψ ≠ 1) {z : Fin (2 * g - 2) → P}
    (hz : ∀ k, ψ (z k) = 1) (c : Fin (2 * g - 2) → crossedHoms ψ) {d : PadicAlgCl p} (hd : d ≠ 0)
    (h : ∀ k l, (c l).1 (z k) = if k = l then d else 0) {n : MulAut P} (hn : FixesCharacter ψ n) :
    d * memberTrace ψ n = ∑ k, (c k).1 (n (z k)) := by
  have := hP.finiteDimensional_cohomology hψ
  rw [memberTrace, memberAction, LinearMap.dualMap_def, LinearMap.trace_transpose',
    mul_trace_eq (hP.finrank_cohomology hψ ne) (fun k => cohomologyClass hψ (c k))
      (fun k => .proj (z k) ∘ₗ (cohomology ψ).subtype) hd
      fun k l => (cohomologyClass_apply hψ _ (hz k)).trans (h k l)]
  exact Finset.sum_congr rfl fun k _ =>
    (pullback_apply hn.1 hn.2 _ _).trans (cohomologyClass_apply hψ _ ((hn.2 _).trans (hz k)))

namespace Leaf

theorem Frame.value_trace {L : Leaf Y (2 * g - 2)} (B : L.Frame ψ) (facts : L.IwasawaImageIsCompactMeasureRing₂ ψ)
    (hψ : IsOpen (ψ.ker : Set P)) (hθ : L.Contains θ) (ne : (ψ * θ) B.y ≠ 1) {n : MulAut P} (hn : n ∈ torelli Y) :
    L.value θ (∑ k, B.c k (n (B.z k))) = L.const ((((ψ * θ) B.y).val - 1) ^ 2 * memberTrace (ψ * θ) n) := by
  have ht : IsOpen ((ψ * θ).ker : Set P) :=
    Subgroup.isOpen_mono (H₁ := ψ.ker ⊓ θ.ker) (fun x => by simp +contextual) (hψ.inter hθ.isOpen_ker)
  have fixes : FixesCharacter (ψ * θ) n := ⟨hn.1.elim fun _ h => h.2 ▸ Y.continuous_aut _,
    fun y => Magnus.apply_eq_of_fixesClass _ (Subgroup.isClosed_of_isOpen _ ht) (hn.2 y)⟩
  obtain ⟨v, cont, hv⟩ := facts.exists_value hθ
  let χ (x) : L.rational ψ := ⟨_, FoxCalculus₂.character_mem L x⟩
  let c (k x) : L.rational ψ := ⟨_, (B.isRational k).mem x⟩
  have hχ (x) : v (χ x) = (ψ * θ) x := L.const.injective ((hv _).trans (facts.value_character x hθ))
  have mem (k) : (fun x => v (c k x)) ∈ crossedHoms (ψ * θ) :=
    ⟨cont.comp ((B.isRational k).continuous.subtype_mk _), fun x y => by
      rw [← hχ, ← map_mul, ← map_add]
      exact congrArg v (Subtype.ext ((B.isRational k).map_mul x y))⟩
  have dual (k l) : v (c l (B.z k)) = if k = l then (((ψ * θ) B.y).val - 1) ^ 2 else 0 := by
    have : c l (B.z k) = if k = l then (χ B.y - 1) ^ 2 else 0 :=
      Subtype.ext ((B.apply_eq k l).trans (by split_ifs <;> rfl))
    rw [this, apply_ite v, map_pow, map_sub, hχ, map_one, map_zero]
  rw [mul_memberTrace_eq hP ht (fun h => ne (h ▸ rfl))
    (fun k => Abelianization.commutator_subset_ker _ (B.mem_commutator k)) (fun k => ⟨_, mem k⟩)
    (pow_ne_zero 2 (sub_ne_zero.2 (mt Units.val_eq_one.1 ne))) dual fixes, ← map_sum v, hv]
  simp [c]

theorem rationalFrameExists (L : Leaf Y (2 * g - 2)) (facts : L.IwasawaImageIsCompactMeasureRing₂ ψ) (hψ : IsOpen (ψ.ker : Set P)) (ne : ψ ≠ 1) :
    L.RationalFrameExists₂ ψ := by
  obtain ⟨y, hy, z, h⟩ := exists_isCoordinates hP hψ ne
  obtain ⟨c, hc, mem⟩ := exists_isDual L facts hψ h
  have : L.character ψ y ≠ 1 := fun e => const_ne_one L hy (by rw [← FoxCalculus₂.constantCoeff_character, e, map_one])
  have cont := FoxCalculus₂.continuous_character L hψ
  rw [← FoxCalculus₂.coe_universalCharacterHom] at this cont
  obtain ⟨B⟩ : Nonempty (L.Frame ψ) := by
    refine ⟨y, hy, z, h.mem_commutator, c, fun k => ⟨(isCocycle_iff L).2 ⟨hc.continuous k, hc.isCrossed k⟩, mem k⟩,
      ?_, fun hf => ?_⟩ <;> rw [← FoxCalculus₂.coe_universalCharacterHom]
    exacts [hc.apply_eq, h.expand hc cont this hf.1 ((isCocycle_iff L).1 hf).2]
  exact ⟨B, fun _ hθ ne _ hn => B.value_trace hP facts hψ hθ ne hn⟩

theorem classesExtend (L : Leaf Y r) (facts : L.IwasawaImageIsCompactMeasureRing₂ ψ) (hψ : IsOpen (ψ.ker : Set P)) (ne : ψ ≠ 1) :
    L.ClassesExtend ψ := by
  intro β hβ eigen
  obtain ⟨y, hy, z, h⟩ := exists_isCoordinates hP hψ ne
  obtain ⟨c, hc, -⟩ := exists_isDual L facts hψ h
  let χ : P →* L.K := L.const.toMonoidHom.comp ((Units.coeHom _).comp ψ)
  let f (x) := algebraMap _ L.K (β (y * x * y⁻¹ * x⁻¹))
  have mem (x) : y * x * y⁻¹ * x⁻¹ ∈ ψ.ker := by simp
  have conj (u) {x} (hx : x ∈ ψ.ker) : algebraMap _ L.K (β (u * x * u⁻¹)) = χ u * algebraMap _ _ (β x) := by
    rw [eigen u x hx, Algebra.smul_def, map_mul]
    rfl
  have crossed : IsCrossed χ f := fun u v => by
    rw [← conj u (mem v), ← map_add, ← hβ.2 _ (mem u) _ (ψ.normal_ker.conj_mem _ (mem v) u)]
    simp [f, mul_assoc]
  have cont : Continuous f := (continuous_algebraMap _ _).comp (hβ.1.comp_continuous (by fun_prop) mem)
  have := hc.continuous
  refine ⟨fun x => ∑ k, C (f (z k) / (χ y - 1) ^ 3) * c k x,
    (isCocycle_iff L).2 ⟨by fun_prop, IsCrossed.sum hc.isCrossed _⟩, fun x hx => ?_⟩
  have expand := h.expand (hc.map (χ' := χ) constantCoeff (WithPiTopology.continuous_constantCoeff _)
    (FoxCalculus₂.constantCoeff_character L)) ((Character.isLocallyConstant hψ).comp (L.const ∘ Units.val)).continuous
    (const_ne_one L hy) cont crossed x
  have one : χ x = 1 := by simp [χ, MonoidHom.mem_ker.1 hx]
  have value : χ y * algebraMap _ _ (β x) = f x + algebraMap _ _ (β x) := by
    rw [← map_add, ← hβ.2 _ (mem x) x hx, inv_mul_cancel_right, conj y hx]
  have hd : χ y - 1 ≠ 0 := sub_ne_zero.2 (const_ne_one L hy)
  simp only [map_sum, map_mul, constantCoeff_C, div_mul_eq_mul_div, ← Finset.sum_div]
  rw [div_eq_iff (pow_ne_zero 3 hd)]
  rw [one] at expand
  linear_combination -expand - (χ y - 1) ^ 2 * value

end Leaf
end MainClauses.AnabelianReciprocity.ProP.Two
