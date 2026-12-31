import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Blocks.VolumeForm.Defs
open Filter Topology Function
noncomputable section
namespace ArtinSoluble.L.Blk.BlockVolumeForm
variable {p : ℕ} [Fact p.Prime] {K : PField p} [FiniteDimensional ℚ_[p] K] {R S : Type} [NormedCommRing R] [NormedCommRing S]

def mkChar (f : Kˣ →* R) (h : Continuous f) : Kˣ →ₜ* Rˣ := ⟨f.toHomUnits, Units.continuous_iff.2 ⟨h, h.comp continuous_inv⟩⟩

structure Ord (ϖ : Kˣ) where
  ord : Kˣ → ℤ
  iff : ∀ (u : Kˣ) n, ord u = n ↔ ‖(u : K)‖ = ‖(ϖ : K)‖ ^ n

theorem nonempty_ord {ϖ : Kˣ} (hϖ : ‖(ϖ : K)‖ ≠ 1) (gen : ∀ u : Kˣ, ∃ n : ℤ, ‖(u : K)‖ = ‖(ϖ : K)‖ ^ n) : Nonempty (Ord ϖ) := by
  choose o h using gen
  exact ⟨o, fun u n => by rw [h u, zpow_right_inj₀ (norm_pos_iff.2 ϖ.ne_zero) hϖ]⟩

namespace Ord
variable {ϖ u : Kˣ} (O : Ord ϖ) (δ : Kˣ →ₜ* Rˣ) (α : Rˣ)

theorem norm (u : Kˣ) : ‖(u : K)‖ = ‖(ϖ : K)‖ ^ O.ord u := (O.iff _ _).1 rfl
theorem self : O.ord ϖ = 1 := (O.iff _ _).2 (zpow_one _).symm
theorem zero (h : ‖(u : K)‖ = 1) : O.ord u = 0 := (O.iff _ _).2 (h.trans (zpow_zero _).symm)

def unr {G : Type} [Group G] [TopologicalSpace G] (α : G) : Kˣ →ₜ* G :=
  ⟨.mk' (α ^ O.ord ·) fun u v => by
    rw [← zpow_add, (O.iff (u * v) _).2]; rw [zpow_add₀ (norm_ne_zero_iff.2 ϖ.ne_zero), ← O.norm, ← O.norm, Units.val_mul, norm_mul],
   ((IsLocallyConstant.iff_isOpen_fiber (f := O.ord)).2 fun n => by
    rw [show O.ord ⁻¹' {n} = Units.val ⁻¹' Metric.sphere (0 : K) _ from Set.ext fun u => (O.iff u n).trans mem_sphere_zero_iff_norm.symm]
    exact (IsUltrametricDist.isOpen_sphere _ (zpow_ne_zero _ (norm_ne_zero_iff.2 ϖ.ne_zero))).preimage Units.continuous_val).comp (α ^ ·) |>.continuous⟩

def un : Kˣ →ₜ* Kˣ := .id _ * O.unr ϖ⁻¹

theorem un_eq_div_uniformiser_zpow (u) : O.un u = u / ϖ ^ O.ord u := by rw [div_eq_mul_inv, ← inv_zpow]; rfl
theorem norm_unitPart (u) : ‖(O.un u : K)‖ = 1 := by
  rw [un_eq_div_uniformiser_zpow, Units.val_div_eq_div_val, Units.val_zpow_eq_zpow_val, norm_div, norm_zpow, ← O.norm, div_self (norm_ne_zero_iff.2 u.ne_zero)]
theorem un_eq_self_of_norm_eq_one (h : ‖(u : K)‖ = 1) : O.un u = u := by rw [un_eq_div_uniformiser_zpow, O.zero h, zpow_zero, div_one]
theorem un_uniformiser_eq_one : O.un ϖ = 1 := by rw [un_eq_div_uniformiser_zpow, O.self, zpow_one, div_self']

def reset : Kˣ →ₜ* Rˣ := δ.comp O.un * O.unr α

theorem reset_apply (u) : O.reset δ α u = δ (O.un u) * α ^ O.ord u := rfl
theorem reset_unit (h : ‖(u : K)‖ = 1) : O.reset δ α u = δ u := by rw [reset_apply, O.un_eq_self_of_norm_eq_one h, O.zero h, zpow_zero, mul_one]
theorem reset_unif : O.reset δ α ϖ = α := by rw [reset_apply, un_uniformiser_eq_one, map_one, O.self, zpow_one, one_mul]
theorem reset_self : O.reset δ (δ ϖ) = δ := ContinuousMonoidHom.ext fun u => by rw [reset_apply, un_eq_div_uniformiser_zpow, map_div, map_zpow, div_mul_cancel]

include O in
theorem ext (f : R →+* S) {δ : Kˣ →ₜ* Rˣ} {η : Kˣ →ₜ* Sˣ} (h : ∀ u : Kˣ, ‖(u : K)‖ = 1 → f (δ u) = η u) (e : f (δ ϖ) = η ϖ) (u) : f (δ u) = η u := by
  rw [← O.reset_self δ, ← O.reset_self η, reset_apply, reset_apply, ← show Units.map f.toMonoidHom (δ ϖ) = η ϖ from Units.ext e,
    ← map_zpow (Units.map f.toMonoidHom), Units.val_mul, map_mul, h _ (O.norm_unitPart u)]; rfl

end Ord

def Hom.alg {A B : Fam K} (k : Hom A B) : A.R →ₐ[PadicAlgCl p] B.R := ⟨k.f, k.lin⟩

theorem exists_sub (A B : Fam K) (S : Subalgebra (PadicAlgCl p) (A.R × B.R)) (c : IsClosed (S : Set (A.R × B.R)))
    (h : ∀ u, ((A.δ u).1, (B.δ u).1) ∈ S) : ∃ (E : Fam K) (a : Hom E A) (b : Hom E B), (∀ x, (a.f x, b.f x) ∈ S) ∧
      (∀ x, ‖x‖ = max ‖a.f x‖ ‖b.f x‖) ∧ (∀ y z, (y, z) ∈ S → ∃ x, a.f x = y ∧ b.f x = z) ∧
      ∀ (R : Type) [NormedCommRing R] (f : R →+* A.R) (g : R →+* B.R), Continuous f → Continuous g → (∀ x, (f x, g x) ∈ S) →
        ∃ e : R →+* E.R, Continuous e ∧ (∀ x, a.f (e x) = f x) ∧ ∀ x, b.f (e x) = g x := by
  have : CompleteSpace S := c.completeSpace_coe
  have : NormOneClass S := ⟨norm_one (α := A.R × B.R)⟩
  have : IsUltrametricDist S := ⟨fun x y z =>
    (max_le_max (dist_triangle_max x.1.1 y.1.1 z.1.1) (dist_triangle_max x.1.2 y.1.2 z.1.2)).trans (max_max_max_comm ..).le⟩
  exact ⟨⟨mkChar (R := S) ((((Units.coeHom _).comp A.δ.1).prod ((Units.coeHom _).comp B.δ.1)).codRestrict S h)
    (((Units.continuous_val.comp A.δ.2).prodMk (Units.continuous_val.comp B.δ.2)).subtype_mk _)⟩,
    ⟨(RingHom.fst _ _).comp S.val.toRingHom, continuous_subtype_val.fst, fun _ => rfl, fun _ => rfl⟩,
    ⟨(RingHom.snd _ _).comp S.val.toRingHom, continuous_subtype_val.snd, fun _ => rfl, fun _ => rfl⟩, fun x => x.2, fun _ => rfl,
    fun _ _ h => ⟨⟨_, h⟩, rfl, rfl⟩, fun R _ f g hf hg h => ⟨(f.prod g).codRestrict S h, (hf.prodMk hg).subtype_mk _, fun _ => rfl, fun _ => rfl⟩⟩

theorem exists_fibre {A B C : Fam K} (k : Hom A C) (l : Hom B C) : ∃ (E : Fam K) (a : Hom E A) (b : Hom E B), ∀ x, k.f (a.f x) = l.f (b.f x) :=
  have ⟨E, a, b, h, _⟩ := exists_sub A B (AlgHom.equalizer (k.alg.comp (.fst _ _ _)) (l.alg.comp (.snd _ _ _))) (isClosed_eq k.cont.fst' l.cont.snd')
    fun u => (k.eq u).trans (l.eq u).symm
  ⟨E, a, b, h⟩

end ArtinSoluble.L.Blk.BlockVolumeForm
