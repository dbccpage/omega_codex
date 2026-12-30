import Gln.GaussianModel.ArthurParameters.BaseChange.HilbertUnitaryRepresentations
import Mathlib.RepresentationTheory.Basic

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace ArthurParameters.Change.KatoIdentity
open MulAction
variable {Γ Δ X Y Z V V' H : Type} [Group Γ] [Group Δ] [MulAction Γ X] [MulAction Γ Y] [MulAction Δ Z] [AddCommGroup V] [Module ℂ V] [AddCommGroup V']
  [Module ℂ V'] (L I : Subgroup Γ) {M : Subgroup Δ}

variable (X) in
class Finitary : Prop where out (p : X) : (orbit L p).Finite

theorem finitary_of_compact [TopologicalSpace Γ] [IsTopologicalGroup Γ] {S : Set Γ} (c : IsCompact S) (le : ↑L ⊆ S) (o : IsOpen (I : Set Γ)) :
    Finitary (Γ ⧸ I) L := ⟨fun p => by
  have := QuotientGroup.discreteTopology o
  exact (c.image (continuous_id.smul (continuous_const (y := p)))).finite_of_discrete.subset (Set.range_subset_iff.2 fun k => ⟨k, le k.2, rfl⟩)⟩

section
variable [Finitary X L] [Finitary Y L] [Finitary Z M]

instance : Finitary (X × Y) L := ⟨fun p => ((Finitary.out (L := L) p.1).prod (Finitary.out (L := L) p.2)).subset
  (Set.range_subset_iff.2 fun k => ⟨⟨k, rfl⟩, k, rfl⟩)⟩

instance {S : Type} [Finite S] : Finitary (S → X) L :=
  ⟨fun p => (Set.Finite.pi' fun s => Finitary.out (L := L) (p s)).subset (Set.range_subset_iff.2 fun k _ => ⟨k, rfl⟩)⟩

def orb (p : X) : Finset X := (Finitary.out (L := L) p).toFinset

def mean (p : X) : (X → V) →ₗ[ℂ] V := ((orb L p).card : ℂ)⁻¹ • ∑ y ∈ orb L p, .proj y

variable {L} {p : X} {F : X → V}

theorem mem_orb {y} : y ∈ orb L p ↔ ∃ k ∈ L, k • p = y := by simp [orb, mem_orbit_iff]
theorem card_orb_ne : ((orb L p).card : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Finset.card_ne_zero_of_mem (mem_orb.2 ⟨1, one_mem _, rfl⟩))
theorem mean_apply : mean L p F = ((orb L p).card : ℂ)⁻¹ • ∑ y ∈ orb L p, F y := by simp [mean]
theorem map_mean (T : V →ₗ[ℂ] V') : T (mean L p F) = mean L p fun y => T (F y) := by simp [mean_apply]

theorem mean_mem (S : Submodule ℂ V) (h : ∀ k ∈ L, F (k • p) ∈ S) : mean L p F ∈ S := by
  rw [mean_apply]
  exact S.smul_mem _ (sum_mem fun y l => by obtain ⟨k, m, rfl⟩ := mem_orb.1 l; exact h k m)

theorem mean_const {c} (h : ∀ k ∈ L, F (k • p) = c) : mean L p F = c := by
  rw [mean_apply, Finset.sum_eq_card_nsmul (b := c) fun y l => by obtain ⟨k, m, rfl⟩ := mem_orb.1 l; exact h k m, ← Nat.cast_smul_eq_nsmul ℂ,
    inv_smul_smul₀ card_orb_ne]

theorem mean_image {z : Z} {F : Z → V} (f : X → Z) (inj : f.Injective) (h : ∀ y, (∃ k ∈ M, k • z = y) ↔ ∃ k ∈ L, f (k • p) = y) :
    mean M z F = mean L p fun y => F (f y) := by
  have : orb M z = (orb L p).map ⟨f, inj⟩ := by ext; simp [mem_orb, h]
  simp [mean_apply, this]

theorem mean_smul {k} (m : k ∈ L) : (mean L p fun y => F (k • y)) = mean L p F :=
  (mean_image _ (MulAction.injective k) fun _ => ⟨fun ⟨l, h, e⟩ => ⟨k⁻¹ * l, mul_mem (inv_mem m) h, by simpa [mul_smul] using e⟩,
    fun ⟨l, h, e⟩ => ⟨k * l, mul_mem m h, by rwa [mul_smul]⟩⟩).symm

theorem mean_map {F : Y → V} (f : X → Y) (e : ∀ (k : Γ) x, f (k • x) = k • f x) : (mean L p fun x => F (f x)) = mean L (f p) F := by
  classical
  have card : ∀ y ∈ orb L (f p), {x ∈ orb L p | f x = f p}.card = {x ∈ orb L p | f x = y}.card := fun y l => by
    obtain ⟨k, m, rfl⟩ := mem_orb.1 l
    refine Finset.card_bijective _ (MulAction.bijective k) fun x => ?_
    simp only [Finset.mem_filter, e, smul_left_cancel_iff, orb, Set.Finite.mem_toFinset, ← orbit_eq_iff]
    rw [← orbit_smul (⟨k, m⟩ : L) x]; rfl
  have key {V : Type} [AddCommGroup V] [Module ℂ V] (F : Y → V) : ∑ x ∈ orb L p, F (f x) = ({x ∈ orb L p | f x = f p}.card : ℂ) • ∑ y ∈ orb L (f p), F y := by
    rw [← Finset.sum_fiberwise_of_maps_to' (t := orb L (f p)) fun x m => mem_orb.2 ((mem_orb.1 m).imp fun k h => ⟨h.1, by rw [← e, h.2]⟩), Finset.smul_sum]
    exact Finset.sum_congr rfl fun y m => by simp [card y m, Nat.cast_smul_eq_nsmul]
  rw [mean_apply, mean_apply, key, inv_smul_eq_iff₀ card_orb_ne, smul_smul]
  exact congrArg (· • _) ((eq_mul_inv_iff_mul_eq₀ card_orb_ne).2 (by simpa using (key fun _ => (1 : ℂ)).symm))

theorem mean_congr {y : Y} {F' : Y → V} (h : ∀ k ∈ L, F (k • p) = F' (k • y)) : mean L p F = mean L y F' := by
  rw [← mean_map (p := (p, y)) Prod.fst fun _ _ => rfl, ← mean_map (p := (p, y)) Prod.snd fun _ _ => rfl, ← sub_eq_zero, ← map_sub]
  exact mean_const fun k m => sub_eq_zero.2 (h k m)

theorem mean_comm {z : Z} (y : Z → Y) (F' : Z → Y → V) (h : ∀ k ∈ L, F (k • p) = mean M z fun s => F' s (k • y s)) :
    mean L p F = mean M z fun s => mean L (y s) (F' s) := by
  rw [mean_congr (y := fun s : orb M z => y s) (F' := ((orb M z).card : ℂ)⁻¹ • ∑ s : orb M z, fun y => F' s (y s)) fun k m => by
    rw [h k m, mean_apply, ← Finset.sum_coe_sort]; simp, map_smul, map_sum, mean_apply (p := z), ← Finset.sum_coe_sort (orb M z)]
  exact congrArg _ (Finset.sum_congr rfl fun s _ => mean_congr fun _ _ => rfl)

end

variable (ρ : Representation ℂ Γ V) [Finitary (Γ ⧸ I) L]

def Fixes (ξ : V) : Prop := ∀ k ∈ I, ρ k ξ = ξ

def avg (x : Γ) : V →ₗ[ℂ] V := mean L (x : Γ ⧸ I) fun p => ρ p.out

variable {L I ρ} {ξ : V}

theorem avg_apply (x) : avg L I ρ x ξ = mean L (x : Γ ⧸ I) fun p => ρ p.out ξ := map_mean (LinearMap.applyₗ ξ)

theorem Fixes.out (h : Fixes I ρ ξ) (x : Γ) : ρ (x : Γ ⧸ I).out ξ = ρ x ξ := by
  obtain ⟨k, e⟩ := QuotientGroup.mk_out_eq_mul I x
  simp [e, h k k.2]

theorem Fixes.smul (h : Fixes I ρ ξ) (x : Γ) (p : Γ ⧸ I) : ρ (x • p).out ξ = ρ x (ρ p.out ξ) := by
  rw [← Quotient.mk_smul_out, h.out]; simp

theorem Fixes.avg (h : Fixes I ρ ξ) (x) : Fixes L ρ (avg L I ρ x ξ) := fun k m => by
  simp only [avg_apply, map_mean, ← h.smul]
  exact mean_smul (F := fun p : Γ ⧸ I => ρ p.out ξ) m

theorem map_avg {σ : Representation ℂ Γ V'} (T : V →ₗ[ℂ] V') (h : ∀ x, T (ρ x ξ) = σ x (T ξ)) (x) : T (avg L I ρ x ξ) = avg L I σ x (T ξ) := by
  simp only [avg_apply, map_mean, h]

variable [NormedAddCommGroup H] [InnerProductSpace ℂ H]

def rep (π : Γ →* H ≃ₗᵢ[ℂ] H) : Representation ℂ Γ H := ContinuousLinearMap.toLinearMapRingHom.toMonoidHom.comp (op π)

variable {π : Γ →* H ≃ₗᵢ[ℂ] H} {y : H}

@[simp] theorem rep_apply (x) : rep π x y = π x y := rfl

theorem rep_out (h : y ∈ fixed π I) (x : Γ) : π (x : Γ ⧸ I).out y = π x y := Fixes.out (ρ := rep π) h x

variable [CompleteSpace H]

theorem proj_eq_avg (h : y ∈ fixed π I) (x) : proj π L (π x y) = avg L I (rep π) x y := by
  refine .trans (.symm ?_) ((proj_eq_self (π := π) (I := L)).2 (Fixes.avg (ρ := rep π) h x))
  rw [avg_apply]
  exact (map_mean (proj π L).toLinearMap).trans (mean_const fun k m => by simp [rep_out h, proj_rep m])

theorem apply_proj (T : H →ₗ[ℂ] V) (h : y ∈ fixed π I) {x c} (e : ∀ k ∈ L, T (π (k * x) y) = c) : T (proj π L (π x y)) = c := by
  rw [proj_eq_avg h, avg_apply, map_mean]
  exact mean_const fun k m => (congrArg T (rep_out h (k * x))).trans (e k m)

end ArthurParameters.Change.KatoIdentity
