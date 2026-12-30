import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part23.Part32
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedGroups.GraphsOfGroups.VertexGroups

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.W
open Multiplicative Filter Topology Function AbsoluteGrothendieck AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions
open ProPGrothendieck.MeasureValuedCocycles (Pf)
open AbsoluteGrothendieck.ProcyclicUniformWeights (Cyc)
open scoped Pointwise
variable {p : ℕ} [Fact p.Prime] {P E : Type} [Group P] [TopologicalSpace P] [Pf P] [Group E] [TopologicalSpace E] [Pf E] {j : P →* E} {κ : E →* MulAut P} {r : E →* padicAbsGaloisGroup p}
def conjOneParameterGroup (c : Multiplicative ℤ_[p] →ₜ* P) (q : P) : Multiplicative ℤ_[p] →ₜ* P :=
  ⟨(MulAut.conj q).toMonoidHom.comp c.toMonoidHom, show Continuous fun t => q * c t * q⁻¹ by fun_prop⟩
theorem mem_Cyc_iff_exists_padicInt (y : Multiplicative ℤ_[p] →ₜ* P) (s : Multiplicative ℤ_[p]) (x : P) : x ∈ Cyc (y s) ↔ ∃ z : ℤ_[p], x = y (ofAdd (toAdd s * z)) := by
  simpa using mem_procyclic_conj_iff_exists_padicInt y 1 s x
theorem ker_profinite_of_continuous {G : Type} [Group G] [TopologicalSpace G] [T1Space G] (h : E →* G) (c : Continuous h) : Pf h.ker := by
  have : CompactSpace h.ker := isCompact_iff_compactSpace.1 (IsClosed.isCompact (isClosed_singleton.preimage c))
  exact {}
variable (ax : IsFiniteIndexLocalAction j κ r)
include ax
theorem continuous_action_apply (e : E) : Continuous (κ e) := by
  obtain ⟨-, -, cj, ij, -, -, -, kj, -⟩ := ax
  rw [(cj.isClosedEmbedding ij).isEmbedding.continuous_iff, show (j ∘ κ e) = fun q => e * j q * e⁻¹ from funext fun q => kj e q]
  fun_prop
omit [Pf E] in
theorem mem_normalizer_of_scales_by_unit (y : Multiplicative ℤ_[p] →ₜ* P) (e : E) (u : ℤ_[p]ˣ) (h : ∀ t : ℤ_[p], κ e (y (ofAdd t)) = y (ofAdd (u * t))) (s) : e ∈ AssociatedSubgroup j (y s) := by
  obtain ⟨-, -, cj, ij, -, -, -, kj, -⟩ := ax
  refine Subgroup.mem_normalizer_iff.2 fun x => ⟨?_, ?_⟩
  · rintro ⟨d, hd, rfl⟩
    obtain ⟨z, rfl⟩ := (mem_Cyc_iff_exists_padicInt y s d).1 hd
    exact ⟨_, (mem_Cyc_iff_exists_padicInt y s _).2 ⟨u * z, rfl⟩, by rw [← kj, h, mul_left_comm]⟩
  · rintro ⟨d, hd, hx⟩
    obtain ⟨z, rfl⟩ := (mem_Cyc_iff_exists_padicInt y s d).1 hd
    refine ⟨_, (mem_Cyc_iff_exists_padicInt y s _).2 ⟨(u⁻¹ : ℤ_[p]ˣ) * z, rfl⟩, ?_⟩
    have := kj e (y (ofAdd (toAdd s * ((u⁻¹ : ℤ_[p]ˣ) * z))))
    rw [h, mul_left_comm, Units.mul_inv_cancel_left, hx] at this
    exact mul_left_cancel (mul_right_cancel this).symm
theorem eventually_action_conj_cyclotomic_pow {g n : ℕ} {S : CuspidalExtension.ProPSurfaceGroup p g (n + 1) P} (mn : SurfaceGroupCondition κ r S) (i : Fin (n + 1)) (q : P) : ∀ᶠ e in 𝓝 1, ∃ v, ∀ t : ℤ_[p],
    κ e (conjOneParameterGroup (S.c i) q (ofAdd t)) = v * conjOneParameterGroup (S.c i) q (ofAdd ((padicCyclotomicChar (r e) : ℤ_[p]ˣ) * t)) * v⁻¹ := by
  filter_upwards [mn.2] with e h
  obtain ⟨w, hw⟩ := isConj_iff.1 (h i)
  refine ⟨κ e q * w * q⁻¹, fun t => ?_⟩
  have := MeasureValuedCocycles.map_apply_ofAdd_eq_conj_of_one (S.c i) (S.c i) (κ e).toMonoidHom (continuous_action_apply ax e) _ w hw.symm t
  change κ e (q * S.c i (ofAdd t) * q⁻¹) = _ * (q * S.c i (ofAdd ((padicCyclotomicChar (r e) : ℤ_[p]ˣ) * t)) * q⁻¹) * _
  rw [map_mul, map_mul, map_inv, show κ e (S.c i (ofAdd t)) = _ from this]
  group
variable (y : Multiplicative ℤ_[p] →ₜ* P) (hm : ∀ᶠ e in 𝓝 1, ∃ v, ∀ t : ℤ_[p], κ e (y (ofAdd t)) = v * y (ofAdd ((padicCyclotomicChar (r e) : ℤ_[p]ˣ) * t)) * v⁻¹)
include hm
omit [Pf E] in
theorem range_mul_Nz_mem_nhds_one (s) : (j.range : Set E) * (AssociatedSubgroup j (y s) : Set E) ∈ 𝓝 1 := by
  filter_upwards [hm] with e ⟨v, hv⟩
  refine ⟨j v, ⟨v, rfl⟩, (j v)⁻¹ * e, mem_normalizer_of_scales_by_unit ax y _ (padicCyclotomicChar (r e)) (fun t => ?_) s, by group⟩
  obtain ⟨-, -, cj, ij, -, -, -, kj, -⟩ := ax
  refine ij ?_
  rw [kj, mul_inv_rev, inv_inv, show (j v)⁻¹ * e * j (y (ofAdd t)) * (e⁻¹ * j v) = (j v)⁻¹ * (e * j (y (ofAdd t)) * e⁻¹) * j v by group, ← kj, hv, ← map_inv, ← map_mul, ← map_mul]
  exact congrArg j (by group)
omit [Pf E] in
theorem eventually_normalizer_scales_by_cyclotomicChar {g n : ℕ} (S : CuspidalExtension.ProPSurfaceGroup p g n P) (hy : 2 < 2 * g + n) {s s' : Multiplicative ℤ_[p]} (hs : s ≠ 1) (o : y s' ≠ 1) : ∀ᶠ e in 𝓝 1, e ∈ AssociatedSubgroup j (y s) →
    ∀ t : ℤ_[p], κ e (y (ofAdd t)) = y (ofAdd ((padicCyclotomicChar (r e) : ℤ_[p]ˣ) * t)) := by
  filter_upwards [hm] with e ⟨v, hv⟩ m t
  obtain ⟨-, -, cj, ij, -, -, -, kj, -⟩ := ax
  obtain ⟨d, hd, e1⟩ := (Subgroup.mem_normalizer_iff.1 m (j (y s))).1 ⟨y s, (mem_Cyc_iff_exists_padicInt y s _).2 ⟨1, by simp⟩, rfl⟩
  obtain ⟨z, rfl⟩ := (mem_Cyc_iff_exists_padicInt y s d).1 hd
  have e2 := (ij (e1.trans (kj e _).symm)).trans (hv (toAdd s))
  obtain ⟨x, xi, xc, xn⟩ := CuspidalExtension.finiteOrderExponent_CZ_holds p g n P S (y s') hy o
  have cm : ∀ a, ∃ b, y a = x b := fun a => (xc _).1 (show y a * y s' = y s' * y a by rw [← map_mul, ← map_mul, mul_comm])
  obtain ⟨b1, h1⟩ := cm (ofAdd ((padicCyclotomicChar (r e) : ℤ_[p]ˣ) * toAdd s))
  obtain ⟨b2, h2⟩ := cm (ofAdd (toAdd s * z))
  have n1 : b1 ≠ 1 := fun k => by
    rw [k, map_one] at h1
    exact hs ((Units.mul_right_eq_zero _).1 (show ((padicCyclotomicChar (r e) : ℤ_[p]ˣ) : ℤ_[p]) * toAdd s = 0 from padicInt_hom_eq_one_of_nontrivial S hy y o h1))
  obtain ⟨b3, h3⟩ := xn v b1 b2 n1 (by rw [← h1, ← h2, e2])
  obtain ⟨b4, h4⟩ := cm (ofAdd ((padicCyclotomicChar (r e) : ℤ_[p]ˣ) * t))
  rw [hv t, h3, h4, ← map_inv, ← map_mul, ← map_mul, mul_inv_cancel_comm]
end ProPGrothendieck.MotivicMarkedExtensions.W
