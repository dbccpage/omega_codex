import Gln.AnabelianGeometry.CoveringTowers.Exact.Image.Asymmetry
import Gln.AnabelianGeometry.CoveringTowers.Exact.Image.Larsen
import Gln.AnabelianGeometry.CoveringTowers.Exact.Image.Line
import Gln.AnabelianGeometry.CoveringTowers.Exact.Image.Symmetry
import Gln.AnabelianGeometry.CoveringTowers.Exact.Image.Tangent
import Gln.AnabelianGeometry.CoveringTowers.Exact.Image.Unitary

set_option autoImplicit false

noncomputable section

namespace MainClauses.AnabelianReciprocity.Tower.Exact.Image

open First.ScalarLevel

variable {p g : ℕ} [Fact p.Prime] {G : ProfiniteGrp.{0}} {ρ : FullRepresentation p g G}
  {Φ : Extension (SurfaceGroup p g) G}

local notation "Λ" => Iwasawa p (Layer (Extension.kernel Φ))

theorem map_powerMap_one (a : Λ) : Iwasawa.map p (IsFree.powerMap ((1 : ℤ_[p]ˣ) : ℤ_[p])) a = a := by
  rw [Units.val_one, (IsFree.isPowerMap 1).eq_id]
  simp

theorem card_frame_ne_zero (h : Setting ρ Φ) (L : Type) [Field L] [CharP L p] :
    (Fintype.card (Fin (g - 1) ⊕ Fin (g - 1)) : L) ≠ 0 := by
  have := h.genus
  have := h.prime
  rw [Ne, CharP.cast_eq_zero_iff L p, Fintype.card_sum, Fintype.card_fin]
  exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega)

variable (h : Setting ρ Φ) {M : Model Φ} (B : M.Pairing ρ) {C : Subgroup Φ.group}
  (hC : (C : Set Φ.group) ∈ large p Φ.group) (hle : C ≤ torelli Φ)

namespace Line

variable {φ : Iwasawa p (Layer Φ.kernel) →+* PowerSeries (ZMod p)} (V : Line M φ) {c : torelli Φ}

theorem map_eq_zero_of_dvd {a : Λ} (ha : (p : Λ) ∣ a) : φ a = 0 := by
  obtain ⟨a, rfl⟩ := ha
  rw [map_mul, map_natCast, ← map_natCast PowerSeries.C, ZMod.natCast_self, map_zero, zero_mul]

theorem trace_rep_one (c : torelli Φ) :
    (V.rep 1 (Subgroup.inclusion V.torelli_le c)).trace = φ (M.complex.trace (M.magnus c)) := by
  rw [V.trace_rep, map_powerMap_one]

theorem mem_commutator_level (hc : c ∈ commutator (torelli Φ)) :
    Subgroup.inclusion V.torelli_le c ∈ ⁅level (F := ZMod p) (V.rep 1) 1, level (F := ZMod p) (V.rep 1) 1⁆ := by
  have hle : (⊤ : Subgroup (torelli Φ)).map (Subgroup.inclusion V.torelli_le) ≤ level (F := ZMod p) (V.rep 1) 1 :=
    Subgroup.map_le_iff_le_comap.2 fun c _ => V.mem_level c
  exact Subgroup.commutator_mono hle hle ((Subgroup.map_commutator _ _ _).le ⟨c, hc, rfl⟩)

include h hC in
theorem span_adjoint (L : Type) [Field L] [Algebra (PowerSeries (ZMod p)) L]
    [IsFractionRing (PowerSeries (ZMod p)) L] (hc : c ∈ commutator (torelli Φ))
    (hφ : φ (M.complex.trace (M.magnus c) - M.complex.trace (M.magnus c⁻¹)) ≠ 0) :
    Submodule.span L (adjoint (baseChange L (V.rep 1)) '' C.subgroupOf V.group) = ⊤ := by
  have hg := h.genus
  have hp := h.prime
  have : NeZero (g - 1) := ⟨by omega⟩
  have : CompactSpace V.group := isCompact_iff_compactSpace.1 V.isClosed.isCompact
  have hl := card_frame_ne_zero h (ZMod p)
  replace hc := V.mem_commutator_level hc
  rw [map_sub, sub_ne_zero, ← V.trace_rep_one, ← V.trace_rep_one, map_inv] at hφ
  have hV : IsNonscalar (F := ZMod p) (V.rep 1) (level (F := ZMod p) (V.rep 1) 1) := by
    refine ⟨inferInstance, le_rfl, not_forall.1 fun hs => hφ ?_⟩
    have h1 : Subgroup.inclusion V.torelli_le c ∈ (V.rep 1).ker := by
      refine Subgroup.commutator_le.2 (fun x hx y _ => ?_) hc
      obtain ⟨a, ha⟩ := exists_eq_smul_one (F := ZMod p) fun a => hs a hx
      have hxy : V.rep 1 (x * y) = V.rep 1 (y * x) := by
        rw [map_mul, map_mul, ha]
        exact (Commute.one_left _).smul_left a
      rw [MonoidHom.mem_ker, commutatorElement_def, mul_assoc, map_mul, hxy, ← map_mul, ← mul_inv_rev,
        mul_inv_cancel, map_one]
    rw [MonoidHom.mem_ker.1 h1, MonoidHom.mem_ker.1 (inv_mem h1)]
  obtain ⟨D, hD, hDC⟩ := exists_isNonscalar_subset (F := ZMod p) (p := p) (by omega) (V.rep 1) hl V.full
    V.isOpen_level hV (s := Subtype.val ⁻¹' (C : Set Φ.group))
    (Large.tendsto ⟨V.group.subtype, continuous_subtype_val⟩ hC)
  refine eq_top_mono (Submodule.span_mono (Set.image_mono hDC)) ?_
  exact span_adjoint_eq_top (F := ZMod p) (L := L) (σ := V.rep 1) hl V.full
    (adjoint_irreducible (F := ZMod p) (σ := V.rep 1) hl V.full
      ⟨_, Subgroup.commutator_mono le_top le_top hc, hφ⟩) hD

end Line

include h B

theorem exists_not_dvd_trace_inv {m : ℤ_[p]ˣ} (hm : m ≠ -1) : ∃ c ∈ commutator (torelli Φ), ¬(p : Λ) ∣
    Iwasawa.map p (IsFree.powerMap m.1) (M.complex.trace (M.magnus c)) - M.complex.trace (M.magnus c⁻¹) := by
  obtain ⟨c, hc, hd⟩ := exists_not_dvd_trace h M (m := -m) (mt neg_eq_iff_eq_neg.1 hm)
  have : IsPowerMap (-m).1 ((IsFree.powerMap m.1).comp (ContinuousMonoidHom.inv (Layer Φ.kernel))) :=
    fun ξ x => (IsFree.isPowerMap m.1 ξ x⁻¹).trans (by simp)
  exact ⟨c⁻¹, inv_mem hc, by rwa [inv_inv, trace_magnus_inv B h, Iwasawa.map_map, this.eq_powerMap]⟩

theorem exists_not_dvd_trace_sub_inv : ∃ c ∈ commutator (torelli Φ),
    ¬(p : Λ) ∣ M.complex.trace (M.magnus c) - M.complex.trace (M.magnus c⁻¹) := by
  simpa only [map_powerMap_one] using exists_not_dvd_trace_inv h B (units_ne_neg_self 1)

include hC

theorem span_adjoint_generic {L : Type} [Field L] {φ : Λ →+* L} (hφ : ∀ a, φ a = 0 → (p : Λ) ∣ a)
    (F : M.complex.Fibre φ) :
    Submodule.span L
      (Set.range (adjoint (F.matrix.toMonoidHom.comp (M.magnus.comp (Subgroup.inclusion hle))))) = ⊤ := by
  obtain ⟨c, hc, hd⟩ := exists_not_dvd_trace_sub_inv h B
  obtain ⟨ψ, ⟨V⟩, hψ⟩ := exists_line h.liesOver M hd
  obtain ⟨K, _, _, _⟩ : ∃ (K : Type) (_ : Field K) (_ : Algebra (PowerSeries (ZMod p)) K),
    IsFractionRing (PowerSeries (ZMod p)) K :=
      ⟨FractionRing (PowerSeries (ZMod p)), inferInstance, inferInstance, inferInstance⟩
  have : CharP K p := charP_of_injective_ringHom
    ((algebraMap (PowerSeries (ZMod p)) K).comp PowerSeries.C).injective p
  refine span_adjoint_eq_top_of_ker_le (φ := (algebraMap _ K).comp ψ) (φ' := φ)
    (σ := (baseChange K (V.rep 1)).comp (Subgroup.inclusion (hle.trans V.torelli_le))) (fun a ha => ?_)
    (card_frame_ne_zero h K) ?_ (fun e => ⟨_, ?_, F.trace_matrix (M.magnus (Subgroup.inclusion hle e))⟩) ?_
  · rw [RingHom.comp_apply, Line.map_eq_zero_of_dvd (hφ a ha), map_zero]
  · simp only [Fintype.card_sum, Fintype.card_fin, M.rank_eq]
    omega
  · rw [RingHom.comp_apply, ← V.trace_rep_one, AddMonoidHom.map_trace]
    rfl
  · refine eq_top_mono (Submodule.span_mono ?_) (V.span_adjoint h hC K hc hψ)
    rintro _ ⟨e, he, rfl⟩
    exact ⟨⟨e, he⟩, rfl⟩

theorem eq_one_or_eq_neg_one [C.Normal] {m : ℤ_[p]ˣ} (hm : ∀ c : torelli Φ, c.1 ∈ C → (p : Λ) ∣
      Iwasawa.map p (IsFree.powerMap (m : ℤ_[p])) (M.complex.trace (M.magnus c) * M.complex.trace (M.magnus c⁻¹)) -
        M.complex.trace (M.magnus c) * M.complex.trace (M.magnus c⁻¹)) : m = 1 ∨ m = -1 := by
  by_contra! hne
  obtain ⟨c, hc, hd⟩ := exists_not_dvd_trace_sub_inv h B
  obtain ⟨c₁, hc₁, hd₁⟩ := exists_not_dvd_trace h M hne.1
  obtain ⟨c₂, hc₂, hd₂⟩ := exists_not_dvd_trace_inv h B hne.2
  have hp := Iwasawa.prime_p p (Layer Φ.kernel)
  obtain ⟨ψ, ⟨V⟩, hψ⟩ := exists_line h.liesOver M (hp.not_dvd_mul hd (hp.not_dvd_mul hd₁ hd₂))
  rw [ψ.map_mul, ψ.map_mul, mul_ne_zero_iff, mul_ne_zero_iff] at hψ
  have hC' : ((C ⊓ torelli Φ : Subgroup Φ.group) : Set Φ.group) ∈ large p Φ.group :=
    Filter.inter_mem hC (torelli_eq_ker h.liesOver ▸ Large.ker_mem _)
  refine (trace_eq_or_eq_inv (F := ZMod p) (σ := V.rep 1) (σ' := V.rep m) (card_frame_ne_zero h (ZMod p)) V.full
    (V.reduce_rep m) (V.span_adjoint h hC' (FractionRing (PowerSeries (ZMod p))) hc hψ.1) fun e he => ?_).elim
    (fun he => hψ.2.1 ?_) fun he => hψ.2.2 ?_
  · have := Line.map_eq_zero_of_dvd (φ := ψ) (hm ⟨e, he.2⟩ he.1)
    rwa [map_sub, sub_eq_zero, map_mul, map_mul, map_mul, ← V.trace_rep, ← V.trace_rep, ← V.trace_rep_one,
      ← V.trace_rep_one] at this
  · rw [map_sub, sub_eq_zero, ← V.trace_rep, ← V.trace_rep_one]
    exact he _ (V.mem_commutator_level hc₁)
  · rw [map_sub, sub_eq_zero, ← V.trace_rep, ← V.trace_rep_one]
    exact he _ (V.mem_commutator_level hc₂)

end MainClauses.AnabelianReciprocity.Tower.Exact.Image
