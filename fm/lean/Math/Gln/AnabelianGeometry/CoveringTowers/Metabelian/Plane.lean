import Gln.AnabelianGeometry.CoveringTowers.Metabelian.Basic
import Gln.AnabelianGeometry.CoveringTowers.Metabelian.Rouquier

set_option autoImplicit false

noncomputable section

namespace MainClauses.AnabelianReciprocity.Tower.Metabelian

open Matrix

variable {p n : ℕ} [Fact p.Prime] {G : ProfiniteGrp.{0}} {ρ : FullRepresentation p (n + 1) G} {T : Type}
  [CommGroup T] [TopologicalSpace T]

theorem span_eq_top_of_symplectic {H R : Type} [Monoid H] [CommRing R] [IsLocalRing R]
    (r : H →* Matrix (Index n) (Index n) R) (h : ∀ A ∈ symplecticGroup (Fin n) R, ∃ γ, r γ = A) :
    Submodule.span R (Set.range r) = ⊤ := by
  rw [← Burnside.span_map_eq_top_iff (IsLocalRing.residue R)]
  refine (Burnside.adjoin_range_toSubmodule
    ((IsLocalRing.residue R).mapMatrix.toMonoidHom.comp r)).symm.trans ?_
  rw [Algebra.toSubmodule_eq_top, eq_top_iff, ← Symplectic.adjoin_transvection]
  refine Algebra.adjoin_mono ?_
  rintro _ ⟨v, rfl⟩
  obtain ⟨v, rfl⟩ := IsLocalRing.residue_surjective.comp_left v
  obtain ⟨γ, hγ⟩ := h _ (Symplectic.transvection_mem v 1)
  exact ⟨γ, by simp [hγ, Symplectic.transvection_map]⟩

theorem continuous_of_span_eq_top {H R ι : Type} [Monoid H] [TopologicalSpace H] [ContinuousMul H]
    [CommRing R] [TopologicalSpace R] [IsTopologicalRing R] [Fintype ι] [DecidableEq ι]
    {r : H →* Matrix ι ι R} (h : Submodule.span R (Set.range r) = ⊤)
    (ht : Continuous fun γ => (r γ).trace) : Continuous r := by
  have key (M) (hM : M ∈ Submodule.span R (Set.range r)) : Continuous fun γ => (r γ * M).trace := by
    induction hM using Submodule.span_induction with
    | mem M hM =>
      obtain ⟨δ, rfl⟩ := hM
      exact (ht.comp (continuous_mul_const δ)).congr fun γ => by simp
    | zero => simpa using continuous_const
    | add M M' _ _ h h' => exact (h.add h').congr fun γ => by simp [mul_add]
    | smul c M _ h => exact (h.const_mul c).congr fun γ => by simp
  exact continuous_matrix fun i j => by simpa [trace_mul_single] using key (single j i 1) (h ▸ trivial)

variable (ρ) in
def planeCentralizer : Subgroup G where
  carrier := {γ | ∃ A ∈ symplecticGroup (Fin n) ℤ_[p], ρ.hom γ = block 1 A}
  one_mem' := ⟨1, one_mem _, by simp⟩
  mul_mem' := fun ⟨A, hA, h⟩ ⟨A', hA', h'⟩ =>
    ⟨A * A', mul_mem hA hA', by rw [map_mul, h, h', block_mul, one_mul]⟩
  inv_mem' {γ} := fun ⟨A, hA, h⟩ => by
    let a : symplecticGroup (Fin n) ℤ_[p] := ⟨A, hA⟩
    refine ⟨a⁻¹.1, a⁻¹.2, left_inv_eq_right_inv (a := ρ.hom γ) ?_ ?_⟩
    · rw [← map_mul, inv_mul_cancel, map_one]
    · rw [h, block_mul, show A * a⁻¹.1 = 1 from congrArg Subtype.val (mul_inv_cancel a), one_mul,
        block_one]

theorem TraceFamily.nonempty_planeRepresentation (F : TraceFamily ρ T) :
    Nonempty F.PlaneRepresentation := by
  have mem (γ : planeCentralizer ρ) : ∃ A ∈ symplecticGroup (Fin n) ℤ_[p], ρ.hom γ = block 1 A := γ.2
  choose A hA e using mem
  have unique {γ : planeCentralizer ρ} {A'} (h : ρ.hom γ = block 1 A') : A γ = A' :=
    (block_inj.1 ((e γ).symm.trans h)).2
  let σ : planeCentralizer ρ →* Matrix (Index n) (Index n) ℤ_[p] :=
    { toFun := A
      map_one' := unique (by simp)
      map_mul' γ δ := unique (by rw [Subgroup.coe_mul, map_mul, e, e, block_mul, one_mul]) }
  have hσ := span_eq_top_of_symplectic σ fun A' hA' =>
    let ⟨γ, hγ⟩ := ρ.full _ (block_mem det_one hA')
    ⟨⟨γ, A', hA', hγ⟩, unique hγ⟩
  have fix (γ) (h : γ ∈ planeCentralizer ρ) := F.toPlane_act_of_block_one (e ⟨γ, h⟩)
  let π := (Iwasawa.augmentation p (PlaneGroup p)).toRingHom
  have := Iwasawa.isAdicComplete (RingHom.ker_ne_top π)
  have : IsLocalHom π := ⟨fun a => isUnit_of_map_unit (Iwasawa.augmentation p _) a⟩
  obtain ⟨r, hr⟩ := (F.isTrace_map F.toPlane_surjective fix).exists_lift π
    Iwasawa.augmentation_surjective σ hσ fun γ =>
      ((Iwasawa.augmentation_map _ _).trans (F.augmentation_trace_of_block (hA γ) (e γ))).symm
  refine ⟨planeCentralizer ρ, fun _ => .rfl, r, continuous_of_span_eq_top ?_ ?_, fun γ => (hr γ).1,
    fun γ => (congrArg _ (hr γ).2).trans (e γ).symm⟩
  · rw [← Burnside.span_map_eq_top_iff π]
    simpa only [(hr _).2] using hσ
  · exact (F.continuous_map_trace F.toPlane_surjective fix).congr fun γ => (hr γ).1.symm

end MainClauses.AnabelianReciprocity.Tower.Metabelian
