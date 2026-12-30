import Gln.AnabelianGeometry.CoveringTowers.Exact.Basic.MagnusKernel
import Gln.AnabelianGeometry.CoveringTowers.Exact.Basic.Residue
import Gln.AnabelianGeometry.CoveringTowers.Exact.Irreducible.Defs

set_option autoImplicit false

noncomputable section

namespace MainClauses.AnabelianReciprocity.Tower.Exact.Irreducibility

open Matrix

variable {p g n : ℕ} [Fact p.Prime] {G : ProfiniteGrp.{0}} {Φ : Extension (SurfaceGroup p g) G}

theorem exists_eq_sq_mul (hp : p ≠ 2) {ω : PadicAlgCl p} (hω : IsPrimitiveRoot ω p) :
    ∃ a ∈ Algebra.adjoin ℤ {ω}, (p : PadicAlgCl p) = (ω - 1) ^ 2 * a := by
  have hp' : p.Prime := Fact.out
  obtain ⟨w, hw⟩ : ∃ w : Algebra.adjoin ℤ {ω}, w.1 = ω := ⟨⟨ω, Algebra.subset_adjoin rfl⟩, rfl⟩
  have key (m : ℕ) : ∃ a : Algebra.adjoin ℤ {ω},
      ∑ i ∈ Finset.range m, ω ^ i = m + m.choose 2 * (ω - 1) + (ω - 1) ^ 2 * a := by
    induction m with
    | zero => exact ⟨0, by simp⟩
    | succ m ih =>
      obtain ⟨a, ha⟩ := ih
      refine ⟨a * w + m.choose 2, ?_⟩
      rw [geom_sum_succ, ha, Nat.choose_succ_succ' m 1, Nat.choose_one_right]
      push_cast [hw]
      ring
  obtain ⟨a, ha⟩ := key p
  obtain ⟨k, hk⟩ := hp'.dvd_choose_self two_ne_zero (hp'.two_le.lt_of_ne' hp)
  rw [hω.geom_sum_eq_zero hp'.one_lt, hk] at ha
  refine ⟨_, (p * k ^ 2 + (w - 1) * k * a - a).2, ?_⟩
  push_cast [hw] at ha ⊢
  linear_combination ((ω - 1) * k - 1) * ha

section Lattice

variable {X A : Type} [AddCommGroup X] [Module (PadicAlgCl p) X] [TopologicalSpace A]
  {M : Submodule ℤ_[p] (X →ₗ[PadicAlgCl p] Fin n → PadicAlgCl p)}

theorem isClosed_setOf_mem (hM : M.FG) {f : A → X →ₗ[PadicAlgCl p] Fin n → PadicAlgCl p}
    (hf : ∀ z, Continuous fun a => f a z) : IsClosed {a | f a ∈ M} := by
  have : ContinuousSMul ℤ_[p] (PadicAlgCl p) := continuousSMul_of_algebraMap _ _ <| by
    rw [IsScalarTower.algebraMap_eq ℤ_[p] ℚ_[p] (PadicAlgCl p)]
    exact (continuous_algebraMap ℚ_[p] (PadicAlgCl p)).comp continuous_subtype_val
  let ι : (X →ₗ[PadicAlgCl p] Fin n → PadicAlgCl p) →ₗ[ℤ_[p]] X → Fin n → PadicAlgCl p :=
    ⟨⟨fun f => f, fun _ _ => rfl⟩, fun _ _ => rfl⟩
  convert (Submodule.isCompact_of_fg (hM.map ι)).isClosed.preimage (continuous_pi hf) using 1
  exact Set.ext fun a => (DFunLike.coe_injective.mem_set_image (s := (M : Set _)) (a := f a)).symm

theorem continuous_functional (hM : M.FG) {f : A → M} (hf : ∀ z, Continuous fun a => (f a).1 z)
    (ℓ : M →+ ZMod p) : Continuous fun a => ℓ (f a) := by
  let N : Submodule ℤ_[p] M := ⟨ℓ.ker.toAddSubmonoid, fun a m (hm : ℓ m = 0) => by
    obtain ⟨b, hb⟩ := Ideal.mem_span_singleton.1 (PadicInt.appr_spec 1 a)
    change ℓ (a • m) = 0
    rw [sub_eq_iff_eq_add.1 hb, pow_one, add_smul, mul_smul, Nat.cast_smul_eq_nsmul,
      Nat.cast_smul_eq_nsmul, map_add, map_nsmul, map_nsmul]
    simp [hm]⟩
  refine continuous_iff_isClosed.2 fun s _ => ?_
  rw [← Set.preimage_inter_range, ← Set.biUnion_preimage_singleton]
  refine (Set.toFinite _).isClosed_biUnion ?_
  rintro _ ⟨-, a₀, rfl⟩
  convert isClosed_setOf_mem (hM.of_le (M.map_subtype_le N)) (f := fun a => (f a - f a₀).1)
    fun z => (hf z).sub continuous_const using 1
  exact Set.ext fun a => (ℓ.sub_mem_ker_iff).symm.trans
    (Subtype.val_injective.mem_set_image (s := (N : Set M))).symm

end Lattice

def reduction (ψ : derived Φ.kernel 1 →ₜ* Multiplicative ℤ_[p]) : DualModule Φ :=
  ⟨fun x => (ψ x).toAdd.toZMod, continuous_toZMod.comp (continuous_toAdd.comp ψ.continuous),
    fun x y => by simp⟩

variable {V₀ : derived Φ.kernel 1 →* Matrix (Fin n) (Fin n) (PadicAlgCl p)}
  {ψ : derived Φ.kernel 1 →ₜ* Multiplicative ℤ_[p]} {h : ℕ} {D : RootTwist V₀ ψ h}
  {S : Finset (DualModule Φ)} {L : Subgroup Φ.group} {σ : L →* Matrix (Fin n) (Fin n) (PadicAlgCl p)}

theorem natCast_val_toZModPow (x : derived Φ.kernel 1) :
    (((ψ x).toAdd.toZModPow (h + 1)).val : ZMod p) = reduction ψ x := by
  change _ = (ψ x).toAdd.toZMod
  generalize (ψ x).toAdd = a
  have ha : ((a.toZModPow (h + 1)).val - a : ℤ_[p]) ∈ RingHom.ker (PadicInt.toZModPow (h + 1)) := by
    rw [RingHom.mem_ker, map_sub, map_natCast, ZMod.natCast_zmod_val, sub_self]
  obtain ⟨b, hb⟩ := Ideal.mem_span_singleton.1 (PadicInt.ker_toZModPow (p := p) _ ▸ ha)
  rw [← sub_eq_zero, ← map_natCast (PadicInt.toZMod (p := p)), ← map_sub, hb]
  simp

theorem reduction_notMem (hψ : Avoids ψ S) : reduction ψ ∉ S :=
  fun h => (hψ _ h).elim fun _ hx => hx rfl

theorem finite_setOf_ker_le (hV : IsOpen (V₀.ker : Set (derived Φ.kernel 1))) :
    {s : DualModule Φ | ∀ x, V₀ x = 1 → s x = 0}.Finite := by
  refine (Characters.finite_setOf_le_ker (p := p) (IsOpenIn.map_subtype hV)).subset ?_
  rintro s hs _ ⟨x, hx, rfl⟩
  exact s.mem_ker.2 (hs x hx)

theorem isOpen_ker_of_isDeepTwist (hσ : D.IsDeepTwist S σ) : IsOpen (σ.ker : Set L) := by
  obtain ⟨h₁, h₂, η, hη, hσ⟩ := hσ
  refine Subgroup.isOpen_mono (H₁ := D.level.subgroupOf L ⊓ η.ker.subgroupOf L) (fun x hx => ?_)
    ((D.isOpenIn.isOpen_comap (Profinite.subtypeMap L) fun x => hη.isOpenIn.le x.2).inter
      η.isOpenIn_ker.isOpen)
  rw [MonoidHom.mem_ker, hσ, D.rep_level (Subgroup.inclusion h₂ x) hx.1, η.mem_ker.1 hx.2,
    ZMod.val_zero, pow_zero, one_smul]

theorem apply_conj_of_isDeepTwist (hσ : D.IsDeepTwist S σ) {c : Φ.group}
    (hc : c ∈ magnusCentralizer D.level) (x : L) : ∃ hx : c * x * c⁻¹ ∈ L, σ ⟨_, hx⟩ = σ x := by
  obtain ⟨h₁, h₂, η, hη, hσ⟩ := hσ
  have hx := hη.isOpenIn.le x.2
  have hk := (Characters.restrict h₁ η).proPFrattini_le_ker (isClosed_derived_kernel Φ 1)
    (mem_magnusKernel.1 hc.1 x hx)
  have hw := (Characters.restrict h₁ η).isOpenIn_ker.le hk
  have h0 : η ⟨_, h₁ hw⟩ = 0 := (Characters.mem_ker (Characters.restrict h₁ η) (x := ⟨_, hw⟩)).1 hk
  have h1 : σ ⟨_, h₁ hw⟩ = 1 := by
    rw [hσ, D.rep_level _ (mem_centralizerModulo.1 hc.2 x hx), h0, ZMod.val_zero, pow_zero, one_smul]
  refine ⟨by simpa using L.mul_mem (h₁ hw) x.2, ?_⟩
  rw [← one_mul (σ x), ← h1, ← map_mul]
  exact congrArg σ (Subtype.ext (by simp))

end MainClauses.AnabelianReciprocity.Tower.Exact.Irreducibility
