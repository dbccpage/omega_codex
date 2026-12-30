import Gln.AnabelianGeometry.PadicSection.MiddleConvolution.Specialisation
import Gln.AnabelianGeometry.PadicSection.MiddleConvolution.Characters

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.PadicSection.Convolution.Square
open SectionsAndComplements.FunctionField₂ Curve
open scoped Pointwise IntermediateField

variable {p : ℕ} [Fact p.Prime] {X : Curve p}

namespace IsGauss
variable {S : Square X} {η : ValuationSubring X.Ω} {V : ValuationSubring S.Ω} {d g : S.Galois}
  {σ : X.Galois} {A : Type} [AddCommGroup A] (hV : S.IsGauss η V) (c : S.Galois → A)

include hV in
theorem exists_snd_eq (hσ : σ ∈ X.geometric.fixingSubgroup) :
    ∃ d : S.Galois, d • V = V ∧ S.fst d = 1 ∧ S.snd d = σ :=
  hV.exists_lift (one_smul _ _) (mem_fixingSubgroup_geometric.1 hσ)

open Classical in
def restrict (σ : X.Galois) : A :=
  if h : σ ∈ X.geometric.fixingSubgroup then c (hV.exists_snd_eq h).choose else 0

theorem restrict_of_notMem (h : σ ∉ X.geometric.fixingSubgroup) : hV.restrict c σ = 0 := by
  simp only [restrict, h, dite_false]

theorem restrict_snd (hd : d • V = V) (h : S.fst d = 1) : hV.restrict c (S.snd d) = c d := by
  obtain ⟨h₀, h₁, h₂⟩ := (hV.exists_snd_eq (S.snd_mem_geometric h)).choose_spec
  simp only [restrict, S.snd_mem_geometric h, dite_true]
  rw [hV.eq_of_fst_snd h₀ hd (h₁.trans h.symm) h₂]

theorem restrict_conj (hg : g • V = V) (hd : d • V = V) (h : S.fst d = 1) :
    hV.restrict c ((S.snd g)⁻¹ * S.snd d * S.snd g) = c (g⁻¹ * d * g) := by
  rw [← map_inv, ← map_mul, ← map_mul]
  exact hV.restrict_snd c (by rw [mul_smul, mul_smul, hg, hd, inv_smul_eq_iff, hg]) (by simp [h])

variable {c} in
theorem isCharacterOn_restrict [TopologicalSpace A] {Λ : Subgroup S.Galois} {W : X.Cover}
    (hc : IsCharacterOn Λ c) (hW : X.geometric ≤ W)
    (h : ∀ d : S.Galois, d • V = V → S.fst d = 1 → S.snd d ∈ W.fixingSubgroup → d ∈ Λ) :
    IsCharacterOn W.fixingSubgroup (hV.restrict c) := by
  obtain ⟨s, hs, hsV⟩ := hV.exists_section
  let i := Subgroup.inclusion (le_iff_fixingSubgroup_le.1 hW)
  have hi : Continuous i := continuous_inclusion (le_iff_fixingSubgroup_le.1 hW)
  have mem (σ) : s (i σ) ∈ Λ := h _ (hsV _).1 (hsV _).2.1 (by rw [(hsV _).2.2]; exact σ.2)
  have eq (σ : W.fixingSubgroup) : c (s (i σ)) = hV.restrict c σ := by
    rw [← hV.restrict_snd c (hsV _).1 (hsV _).2.1, (hsV _).2.2]; rfl
  refine ⟨continuousOn_iff_continuous_domRestrict.2
    ((hc.continuousOn.comp_continuous (hs.comp hi) mem).congr eq), fun {a b} ha hb => ?_⟩
  rw [← eq ⟨a, ha⟩, ← eq ⟨b, hb⟩, ← hc.map_mul (mem _) (mem _), ← map_mul, ← map_mul, eq]
  rfl

end IsGauss

variable (S : Square X) (l : ℕ) [Fact l.Prime]

abbrev cohomology (Λ : Subgroup S.Galois) : Submodule ℚ_[l] (S.Galois → ℚ_[l]) :=
  characters l Λ (S.fibreKernel ∪ S.diagonalInertia)

structure SpecialisesTo (V : ValuationSubring S.Ω) (Λ : Subgroup S.Galois) (W : X.Cover) : Prop where
  fibreKernel_le : S.fibreKernel ≤ Λ
  le_ker : Λ ≤ S.fst.ker
  geometric_le : X.geometric ≤ W
  mem_iff : ∀ d : S.Galois, d • V = V → S.fst d = 1 → (d ∈ Λ ↔ S.snd d ∈ W.fixingSubgroup)

variable {S l} {η : ValuationSubring X.Ω} {V : ValuationSubring S.Ω} {Λ : Subgroup S.Galois}
  {W : X.Cover}

private theorem eq_of_mem_ker {G : Type} [Group G] [TopologicalSpace G] {H : Subgroup G}
    {c : G → ℚ_[l]} (hc : IsCharacterOn H c) (h0 : ∀ a ∉ H, c a = 0) {a b : G}
    (h : a⁻¹ * b ∈ hc.ker) : c b = c a := by
  rw [← mul_inv_cancel_left a b]
  by_cases ha : a ∈ H
  · rw [hc.map_mul ha h.1, h.2, add_zero]
  · rw [h0 a ha, h0 _ (mt (H.mul_mem_cancel_right h.1).1 ha)]

namespace SpecialisesTo

theorem apply_eq (h : S.SpecialisesTo V Λ W) (c : S.cohomology l Λ) {a b : S.Galois}
    (hab : a⁻¹ * b ∈ S.fibreKernel) : c.1 b = c.1 a :=
  eq_of_mem_ker c.2.1 c.2.2.1 ⟨h.fibreKernel_le hab, c.2.2.2 _ (.inl hab)⟩

theorem mem_iff_snd (h : S.SpecialisesTo V Λ W) {d g : S.Galois} (hd : d • V = V) (h₁ : S.fst d = 1)
    (hg : d⁻¹ * g ∈ S.fibreKernel) : g ∈ Λ ↔ S.snd d ∈ W.fixingSubgroup := by
  rw [← h.mem_iff d hd h₁, ← Λ.mul_mem_cancel_right (y := d) (h.fibreKernel_le hg),
    mul_inv_cancel_left]

variable [CurveTheory] (h : S.SpecialisesTo V Λ W) (hV : S.IsGauss η V)
include h hV

theorem restrict_mem (c : S.cohomology l Λ) : hV.restrict c.1 ∈ X.cohomology l W := by
  have hc := hV.isCharacterOn_restrict c.2.1 h.geometric_le fun d hd h₁ => (h.mem_iff d hd h₁).2
  refine ⟨hc.continuousOn, fun σ hσ => ?_, fun σ hσ τ hτ => hc.map_mul hσ hτ, fun w σ hw hσ => ?_⟩
  · by_cases hg : σ ∈ X.geometric.fixingSubgroup
    · obtain ⟨d, hd, h₁, rfl⟩ := hV.exists_snd_eq hg
      rw [hV.restrict_snd _ hd h₁, c.2.2.1 d (mt (h.mem_iff d hd h₁).1 hσ)]
    · exact hV.restrict_of_notMem _ hg
  · obtain ⟨d, hd, h₁, rfl⟩ := hV.exists_snd_eq ((Curve.inertial_iff hw).1 hσ).2
    rw [hV.restrict_snd _ hd h₁]
    by_cases hη : w ∈ X.fibre X.geometric η
    · obtain ⟨x, hx, hdx⟩ := hV.exists_diagonalInertia hη hd h₁ hσ
      rw [← h.apply_eq c hdx, c.2.2.2 x (.inr hx)]
    · exact c.2.2.2 d (.inl ((hV.mem_fibreKernel_iff hd h₁).2 (mem_puncturedKernel hw hη hσ)))

theorem ext {c c' : S.cohomology l Λ}
    (hc : ∀ d : S.Galois, d • V = V → S.fst d = 1 → c.1 d = c'.1 d) : c = c' := by
  ext g
  by_cases hg : g ∈ Λ
  · obtain ⟨d, hd, h₁, hdg⟩ := hV.exists_decomposition (h.le_ker hg)
    rw [h.apply_eq c hdg, h.apply_eq c' hdg, hc d hd h₁]
  · rw [c.2.2.1 g hg, c'.2.2.1 g hg]

theorem exists_value (c : X.cohomology l W) (g : S.Galois) : ∃ r : ℚ_[l], (g ∉ Λ → r = 0) ∧
    ∀ d : S.Galois, d • V = V → S.fst d = 1 → d⁻¹ * g ∈ S.fibreKernel → r = c.1 (S.snd d) := by
  have hc : IsCharacterOn W.fixingSubgroup c.1 := ⟨c.2.1, fun ha hb => c.2.2.2.1 _ ha _ hb⟩
  have le : puncturedKernel X η ≤ hc.ker := by
    refine (puncturedKernel_le_iff (hc.isClosed_ker (InfiniteGalois.fixingSubgroup_isClosed W))).2
      fun w σ hw hη hσ => ⟨?_, c.2.2.2.2 w σ hw hσ⟩
    obtain ⟨d, hd, h₁, rfl⟩ := hV.exists_snd_eq ((Curve.inertial_iff hw).1 hσ).2
    exact (h.mem_iff d hd h₁).1
      (h.fibreKernel_le ((hV.mem_fibreKernel_iff hd h₁).2 (mem_puncturedKernel hw hη hσ)))
  by_cases hg : g ∈ Λ
  · obtain ⟨d, hd, h₁, hdg⟩ := hV.exists_decomposition (h.le_ker hg)
    refine ⟨c.1 (S.snd d), absurd hg, fun d' hd' h₁' hdg' => eq_of_mem_ker hc c.2.2.1 (le ?_)⟩
    rw [← map_inv, ← map_mul,
      ← hV.mem_fibreKernel_iff (by rw [mul_smul, hd, inv_smul_eq_iff, hd']) (by simp [h₁, h₁'])]
    simpa [mul_assoc] using mul_mem hdg' (inv_mem hdg)
  · exact ⟨0, fun _ => rfl, fun d hd h₁ hdg => (c.2.2.1 _ (mt (h.mem_iff_snd hd h₁ hdg).2 hg)).symm⟩

theorem exists_extension (c : X.cohomology l W) : ∃ f : S.cohomology l Λ,
    ∀ d : S.Galois, d • V = V → S.fst d = 1 → f.1 d = c.1 (S.snd d) := by
  choose f h0 hf using h.exists_value hV c
  refine ⟨⟨f, ⟨continuousOn_iff_isClosed.2 fun t ht => ?_, fun {a b} ha hb => ?_⟩, h0, ?_⟩,
    fun d hd h₁ => hf d d hd h₁ (by simp)⟩
  · have closed := (isClosed_decomposition V).inter <|
      (isClosed_eq S.continuous_fst (continuous_const (y := 1))).inter <|
      (c.2.1.preimage_isClosed_of_isClosed (InfiniteGalois.fixingSubgroup_isClosed W) ht).preimage
        S.continuous_snd
    refine ⟨_, S.isClosed_fibreKernel.mul_left_of_isCompact closed.isCompact,
      Set.ext fun g => and_congr_left fun hg => ⟨fun hgt => ?_, ?_⟩⟩
    · obtain ⟨d, hd, h₁, hdg⟩ := hV.exists_decomposition (h.le_ker hg)
      rw [Set.mem_preimage, hf g d hd h₁ hdg] at hgt
      exact ⟨d, ⟨hd, h₁, (h.mem_iff_snd hd h₁ hdg).1 hg, hgt⟩, _, hdg, mul_inv_cancel_left d g⟩
    · rintro ⟨d, ⟨hd, h₁, -, hdt⟩, k, hk, rfl⟩
      rwa [Set.mem_preimage, hf _ d hd h₁ (by simpa using hk)]
  · obtain ⟨d, hd, h₁, hda⟩ := hV.exists_decomposition (h.le_ker ha)
    obtain ⟨d', hd', h₁', hdb⟩ := hV.exists_decomposition (h.le_ker hb)
    rw [hf a d hd h₁ hda, hf b d' hd' h₁' hdb,
      ← c.2.2.2.1 _ ((h.mem_iff_snd hd h₁ hda).1 ha) _ ((h.mem_iff_snd hd' h₁' hdb).1 hb), ← map_mul]
    refine hf _ _ (by rw [mul_smul, hd', hd]) (by simp [h₁, h₁']) ?_
    simpa [mul_assoc] using mul_mem (S.normal_fibreKernel.conj_mem' _ hda d') hdb
  · rintro g (hg | hg)
    · rw [hf g 1 (one_smul _ _) (map_one _) (by simpa using hg)]
      simpa using c.2.2.2.1 1 (one_mem _) 1 (one_mem _)
    · obtain ⟨w, hw, d, hd, h₁, h₂, hdg⟩ := hV.exists_inertial hg
      rw [hf g d hd h₁ hdg, c.2.2.2.2 w _ (isPlace_of_mem_fibre hV.isPlace hw) h₂]

omit [CurveTheory] in
theorem eq_restrict {c : X.cohomology l W} {f : S.Galois → ℚ_[l]}
    (hf : ∀ d : S.Galois, d • V = V → S.fst d = 1 → c.1 (S.snd d) = f d) : c.1 = hV.restrict f := by
  ext σ
  by_cases hσ : σ ∈ X.geometric.fixingSubgroup
  · obtain ⟨d, hd, h₁, rfl⟩ := hV.exists_snd_eq hσ
    rw [hV.restrict_snd _ hd h₁, hf d hd h₁]
  · rw [hV.restrict_of_notMem _ hσ,
      c.2.2.1 σ fun hW => hσ (le_iff_fixingSubgroup_le.1 h.geometric_le hW)]

variable (l) in
theorem exists_linearEquiv : ∃ e : S.cohomology l Λ ≃ₗ[ℚ_[l]] X.cohomology l W,
    ∀ c (d : S.Galois), d • V = V → S.fst d = 1 → (e c).1 (S.snd d) = c.1 d := by
  let e : S.cohomology l Λ →ₗ[ℚ_[l]] X.cohomology l W :=
    { toFun c := ⟨_, h.restrict_mem hV c⟩
      map_add' c c' := Subtype.ext <| .symm <| h.eq_restrict hV fun d hd h₁ => by
        simp [hV.restrict_snd _ hd h₁]
      map_smul' r c := Subtype.ext <| .symm <| h.eq_restrict hV fun d hd h₁ => by
        simp [hV.restrict_snd _ hd h₁] }
  have he (c) (d : S.Galois) : d • V = V → S.fst d = 1 → (e c).1 (S.snd d) = c.1 d :=
    hV.restrict_snd _
  refine ⟨.ofBijective e ⟨fun c c' hc => h.ext hV fun d hd h₁ => ?_, fun c => ?_⟩, he⟩
  · rw [← he c d hd h₁, hc, he c' d hd h₁]
  · obtain ⟨f, hf⟩ := h.exists_extension hV c
    exact ⟨f, Subtype.ext (h.eq_restrict hV fun d hd h₁ => (hf d hd h₁).symm).symm⟩

theorem hasCharpoly [FiniteDimensional ℚ_[l] (S.cohomology l Λ)] {g : S.Galois}
    (hg : g • V = V) {T : Module.End ℚ_[l] (S.cohomology l Λ)}
    (hT : ∀ c x, (T c).1 x = c.1 (g⁻¹ * x * g)) : X.HasCharpoly l W (S.snd g) T.charpoly := by
  obtain ⟨e, he⟩ := h.exists_linearEquiv l hV
  have := e.finiteDimensional
  refine ⟨this, e.conj T, fun c σ => ?_, e.charpoly_conj T⟩
  obtain ⟨c, rfl⟩ := e.surjective c
  rw [e.conj_apply_apply, e.symm_apply_apply, h.eq_restrict hV (he _), h.eq_restrict hV (he _)]
  by_cases hσ : σ ∈ X.geometric.fixingSubgroup
  · obtain ⟨d, hd, h₁, rfl⟩ := hV.exists_snd_eq hσ
    rw [hV.restrict_snd _ hd h₁, hV.restrict_conj _ hg hd h₁, hT]
  · rw [hV.restrict_of_notMem _ hσ, hV.restrict_of_notMem]
    rwa [(normal_fixingSubgroup X.geometric).mem_comm_iff, mul_inv_cancel_left]

theorem eq_one {g : S.Galois} (hg : Inertial V g)
    {T : Module.End ℚ_[l] (S.cohomology l Λ)} (hT : ∀ c x, (T c).1 x = c.1 (g⁻¹ * x * g)) : T = 1 := by
  obtain ⟨hg, h₂⟩ := hV.inertial_iff.1 hg
  refine LinearMap.ext fun c => h.ext hV fun d hd h₁ => ?_
  rw [hT, ← hV.restrict_conj c.1 hg hd h₁, h₂, inv_one, one_mul, mul_one, hV.restrict_snd _ hd h₁]
  rfl

end SpecialisesTo

end MainClauses.AnabelianReciprocity.PadicSection.Convolution.Square
