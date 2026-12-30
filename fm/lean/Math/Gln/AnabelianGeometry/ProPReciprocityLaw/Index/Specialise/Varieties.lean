import Gln.AnabelianGeometry.ProPReciprocityLaw.Index.Specialise.Density
import Gln.AnabelianGeometry.ProPReciprocityLaw.Index.Specialise.Torsion
import Gln.AnabelianGeometry.ProPReciprocityLaw.Index.Specialise.Endomorphisms
import Gln.AnabelianGeometry.ProPReciprocityLaw.Family.Varieties.Tate

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Index
open Filter Topology Matrix Family Family.Varieties ProP.Count

namespace Specialise
variable {g : ℕ} {Ω Ω' : Mat g ℂ} {G : Set ℂ} {ψ : ℂ → ℂ} {U : Ultrafilter (ℂ ≃+* ℂ)}
  {u : ℂ ≃+* ℂ → Mat g ℂ} {β₀ : Quarter g}

structure Converges (U : Ultrafilter (ℂ ≃+* ℂ)) (Ω : Mat g ℂ) (u : ℂ ≃+* ℂ → Mat g ℂ) (Ω' : Mat g ℂ) :
    Prop where
  source : IsPeriodMatrix Ω
  target : IsPeriodMatrix Ω'
  period : ∀ σ, IsPeriodMatrix (u σ)
  tendsto : Tendsto u U (𝓝 Ω')
  conjugate : ∀ᶠ σ in U, IsConjugate σ Ω (u σ)

theorem eventually_apply_eq {c : ℂ} (hc : IsAlgebraic ℚ c) (h : Tendsto (fun σ : ℂ ≃+* ℂ => σ c) U (𝓝 c)) :
    ∀ᶠ σ : ℂ ≃+* ℂ in U, σ c = c := by
  obtain ⟨z, hz⟩ := exists_eventually_eq U (f := (· c)) (finite_range_apply hc.isIntegral)
    (.of_forall fun σ => ⟨.ofRingEquiv (f := σ) (map_ratCast σ), rfl⟩)
  rwa [tendsto_nhds_unique (tendsto_nhds_of_eventually_eq hz) h] at hz

theorem exists_converges (h : IsPeriodMatrix Ω) (hG : moduli Ω ⊆ G) (hψ : IsSpecialisation G ψ)
    (hU : ∀ c ∈ hull G, Tendsto (fun σ : ℂ ≃+* ℂ => σ c) U (𝓝 (ψ c))) :
    ∃ u Ω', Converges U Ω u Ω' ∧ ∀ β β', null Ω' β / null Ω' β' = ψ (null Ω β / null Ω β') := by
  obtain ⟨β₀, h₀⟩ : ∃ β, null Ω β ≠ 0 := Function.ne_iff.1 (null_ne_zero h)
  have mem (β β') : null Ω β / null Ω β' ∈ hull G := subset_hull (hG ⟨β, β', rfl⟩)
  have roots : ∀ᶠ σ : ℂ ≃+* ℂ in U, ∀ ζ : ℂ, ζ ^ 32 = 1 → σ ζ = ζ := by
    have a : IsAlgebraic ℚ zeta32 := (isPrimitiveRoot_zeta32.isIntegral (by norm_num)).tower_top.isAlgebraic
    filter_upwards [eventually_apply_eq a (by simpa only [hψ.1 _ a] using hU _ (mem_hull_of_isAlgebraic a))]
      with σ k ζ hζ
    obtain ⟨i, -, rfl⟩ := isPrimitiveRoot_zeta32.eq_pow_of_pow_eq_one hζ
    rw [map_pow, k]
  let x (β) := ψ (null Ω β / null Ω β₀)
  have lim : Tendsto (fun (σ : ℂ ≃+* ℂ) β => σ (null Ω β / null Ω β₀)) U (𝓝 x) :=
    tendsto_pi_nhds.2 fun β => hU _ (mem β β₀)
  have cone : ∀ᶠ σ : ℂ ≃+* ℂ in U, (fun β => σ (null Ω β / null Ω β₀)) ∈ nullCone g := roots.mono fun σ k => by
    obtain ⟨Ω', h', -, k⟩ := exists_isConjugate h k
    exact ⟨Ω', h', (null Ω' β₀)⁻¹, funext fun β => (map_ratio (null_ne_zero h) k ..).trans (div_eq_inv_mul ..)⟩
  have mul (β) {β'} (k : null Ω β' ≠ 0) : x β = ψ (null Ω β / null Ω β') * x β' := by
    rw [← hψ.map_mul _ (mem ..) _ (mem ..), div_mul_div_cancel₀ k]
  have one : x β₀ = 1 := by simp only [x, div_self h₀, hψ.1 _ isAlgebraic_one]
  have ne {β} (k : null Ω β ≠ 0) : x β ≠ 0 := right_ne_zero_of_mul_eq_one ((mul β₀ k).symm.trans one)
  obtain ⟨Ω', h', c, e⟩ := mem_nullCone_of_closure (mem_closure_of_tendsto lim cone) fun β =>
    (exists_coord_ne_zero h 0 β).imp fun _ => ne
  have hc : c ≠ 0 := by rintro rfl; simp [e] at one
  obtain ⟨u, hu, H⟩ := exists_tendsto_period h' hc (e ▸ lim)
  refine ⟨u, Ω', ⟨h, h', fun σ => (H σ).1, hu, ?_⟩, fun β β' => ?_⟩
  · filter_upwards [roots, cone] with σ k cone
    obtain ⟨a, ha⟩ := (H σ).2 cone
    refine ⟨k, σ (null Ω β₀) * a, ?_⟩
    rw [mul_smul, ← ha]
    exact funext fun β => by simp only [Pi.smul_apply, smul_eq_mul, ← map_mul, mul_div_cancel₀ _ h₀]; rfl
  trans x β / x β'
  · rw [e]
    exact (mul_div_mul_left _ _ hc).symm
  by_cases k : null Ω β' = 0
  · simp [x, k, hψ.1 _ isAlgebraic_zero]
  · exact div_eq_of_eq_mul (ne k) (mul β k)

namespace Converges
variable (C : Converges U Ω u Ω')
include C

theorem exists_tendsto_torsionPoint (h₀ : null Ω' β₀ ≠ 0) {N : ℕ} (hN : N ≠ 0) {m m' : Fin (g + g) → ℤ}
    (H : ∀ᶠ σ : ℂ ≃+* ℂ in U, ∃ c : ℂ, σ ∘ torsionPoint Ω N m = c • torsionPoint (u σ) N m') :
    ∃ c ≠ 0, ∀ β, Tendsto (fun σ : ℂ ≃+* ℂ => σ (torsionPoint Ω N m β / null Ω β₀)) U
      (𝓝 (c * torsionPoint Ω' N m' β)) := by
  obtain ⟨s, fin, hs⟩ := exists_finite_labels g hN
  obtain ⟨r, -, hr⟩ : ∃ r ∈ s, ∀ᶠ σ : ℂ ≃+* ℂ in U, ∃ c : ℂ, σ ∘ null Ω = c • null (u σ) ∧
      σ ∘ torsionPoint Ω N m = c • coord (u σ) fun i => r i / N := by
    rw [← U.eventually_exists_mem_iff fin]
    filter_upwards [C.conjugate] with σ k
    obtain ⟨c, hc⟩ := exists_matrix_level C.source (C.period σ) k
    obtain ⟨M, hM, -⟩ := hc N hN
    obtain ⟨r, hr, e⟩ := hs (M *ᵥ (8 * m ·))
    refine ⟨r, hr, c, ?_, ?_⟩
    · have := hM 0
      simp only [mulVec_zero, Pi.zero_apply, Int.cast_zero, zero_div] at this
      exact this
    · rw [← e _ (C.period σ), ← hM]
      simp [torsionPoint]
  obtain ⟨d, hd⟩ : ∃ d : ℂ, coord Ω' (fun i => r i / N) = d • torsionPoint Ω' N m' := by
    obtain ⟨σ, ⟨b, hb⟩, c, hc, e⟩ := (H.and hr).exists
    refine (coord_eq_smul_iff C.target _ _).2 ((coord_eq_smul_iff (C.period σ) _ _).1 ⟨c⁻¹ * b, ?_⟩)
    rw [mul_smul, eq_inv_smul_iff₀ (ne_zero_of_comp_eq_smul (null_ne_zero C.source) hc)]
    exact e.symm.trans hb
  refine ⟨d / null Ω' β₀, div_ne_zero (left_ne_zero_of_smul (hd ▸ coord_ne_zero C.target _)) h₀, fun β => ?_⟩
  rw [div_mul_eq_mul_div, ← smul_eq_mul, ← Pi.smul_apply, ← hd]
  refine ((tendsto_coord C.target C.tendsto _ β).div (tendsto_coord C.target C.tendsto 0 β₀) h₀).congr' ?_
  filter_upwards [hr] with σ ⟨c, hc, e⟩
  rw [map_div₀]
  exact ((congrArg₂ (· β / · β₀) e hc).trans
    (mul_div_mul_left _ _ (ne_zero_of_comp_eq_smul (null_ne_zero C.source) hc))).symm

theorem exists_tendsto_tate {l : ℕ} [Fact l.Prime] (hl : l ≠ 2) :
    ∃ (δ : ℂ ≃+* ℂ → Mat (g + g) ℤ_[l]) (γ : Mat (g + g) ℤ_[l]), IsUnit γ ∧ Tendsto δ U (𝓝 γ) ∧
      ∀ᶠ σ in U, IsTateMatrix σ Ω (u σ) (δ σ) := by
  obtain ⟨δ, hδ⟩ := (C.conjugate.mono fun σ => exists_isTateMatrix l C.source (C.period σ)).choice
  have : CompactSpace (Mat (g + g) ℤ_[l]) := inferInstanceAs (CompactSpace (_ → _ → ℤ_[l]))
  have lim : Tendsto δ U (𝓝 _) := (U.map δ).le_nhds_lim
  have closed : IsClosed {γ : Mat (g + g) ℤ_[l] | IsUnit γ} := by
    simp only [isUnit_iff_isUnit_det, PadicInt.isUnit_iff]
    exact isClosed_eq continuous_id.matrix_det.norm continuous_const
  exact ⟨δ, _, closed.mem_of_tendsto lim (hδ.mono fun σ => isUnit_of_isTateMatrix hl C.source (C.period σ)),
    lim, hδ⟩

end Converges

variable {l : ℕ} [hp : Fact l.Prime]

theorem eventually_map_toZModPow_eq {n : ℕ} (γ : Mat n ℤ_[l]) (a : ℕ) :
    ∀ᶠ δ in 𝓝 γ, δ.map (PadicInt.toZModPow a) = γ.map (PadicInt.toZModPow a) := by
  simp only [← Matrix.ext_iff, eventually_all, map_apply]
  intro i j
  filter_upwards [(continuous_id.matrix_elem i j).tendsto γ
    (Metric.closedBall_mem_nhds _ (zpow_pos (Nat.cast_pos.2 hp.out.pos) (-a)))] with δ H
  rw [← RingHom.sub_mem_ker_iff, PadicInt.ker_toZModPow, ← PadicInt.norm_le_pow_iff_mem_span_pow]
  exact mem_closedBall_iff_norm.1 H

theorem apply_mem_hull {σ : ℂ ≃+* ℂ} (k : ∀ c ∈ G, σ c = c) {c : ℂ} (h : c ∈ hull G) : σ c ∈ hull G :=
  IsIntegral.map (AlgEquiv.ofRingEquiv (R := Algebra.adjoin ℚ G) (f := σ) fun r =>
    AlgHom.adjoin_le_equalizer σ.toRingHom.toRatAlgHom (.id ℚ ℂ) k r.2) h

def Specialises {κ : Type} (G : Set ℂ) (ψ : ℂ → ℂ) (v v' : κ → ℂ) : Prop :=
  ∃ b, ∃ c ≠ 0, ∀ β, v β / b ∈ hull G ∧ ψ (v β / b) = c * v' β

theorem Specialises.proportional {κ : Type} {v v' w w' : κ → ℂ} (hv : Specialises G ψ v v')
    (hw : Specialises G ψ w w') (ne : w' ≠ 0) (hψ : IsSpecialisation G ψ) {σ σ' : ℂ ≃+* ℂ}
    (L : Lifts G ψ σ σ') (h : ∃ d : ℂ, σ ∘ v = d • w) : ∃ d : ℂ, σ' ∘ v' = d • w' := by
  obtain ⟨⟨⟨b, c, hc, hv⟩, b', c', hc', hw⟩, d, hd⟩ := And.intro (And.intro hv hw) h
  obtain ⟨j, hj⟩ : ∃ j, w' j ≠ 0 := Function.ne_iff.1 ne
  have H (i j) : σ' c * c' * (σ' (v' i) * w' j) = ψ (d / σ b / b' * (w i * w j)) := by
    rw [mul_mul_mul_comm, ← map_mul, ← (hv i).2, ← (hw j).2, ← L.2 _ (hv i).1,
      ← hψ.map_mul _ (apply_mem_hull L.1 (hv i).1) _ (hw j).1, map_div₀,
      show σ (v i) = d * w i from congrFun hd i]
    ring_nf
  refine ⟨σ' (v' j) / w' j, funext fun i => ?_⟩
  rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff hj, Function.comp_apply,
    ← mul_right_inj' (mul_ne_zero ((map_ne_zero σ').2 hc) hc'), H, H, mul_comm (w i)]

end Specialise

open Specialise in
theorem varietiesSpecialise : VarietiesSpecialise := by
  intro g Ω G ψ h hG hψ
  obtain ⟨U, hU⟩ := exists_ultrafilter G.finite_toSet hψ
  obtain ⟨u, Ω', C, ratio⟩ := exists_converges h hG hψ hU
  choose! f hom hf using fun φ =>
    exists_eventually_isConjugateHom (φ := φ) h C.target C.period C.tendsto C.conjugate
  refine ⟨Ω', f, C.target, ratio, hom, fun l _ hl => ?_⟩
  obtain ⟨δ, _, ⟨γ, rfl⟩, lim, hδ⟩ := C.exists_tendsto_tate hl
  refine ⟨γ, γ.isUnit, fun φ hφ => tendsto_nhds_unique_of_eventuallyEq (lim.mul_const _) (lim.const_mul _) <|
    ((hf φ hφ).and hδ).mono fun σ k => k.1.tate hl h (C.period σ) k.2 k.2, fun σ σ' L roots => ?_⟩
  obtain ⟨β₀, h₀⟩ : ∃ β, null Ω β ≠ 0 := Function.ne_iff.1 (null_ne_zero h)
  have h₀' : null Ω' β₀ ≠ 0 := fun e => by simpa [e, h₀, hψ.1 _ isAlgebraic_one] using ratio β₀ β₀
  have points (a : ℕ) (m m' : Fin (g + g) → ℤ) (e : (fun i => (m' i : ZMod (l ^ a))) =
      γ.val.map (PadicInt.toZModPow a) *ᵥ fun i => (m i : ZMod (l ^ a))) :
      Specialises G ψ (torsionPoint Ω (l ^ a) m) (torsionPoint Ω' (l ^ a) m') := by
    obtain ⟨c, hc, H⟩ := C.exists_tendsto_torsionPoint h₀' (NeZero.ne (l ^ a)) <|
      (hδ.and (lim.eventually (eventually_map_toZModPow_eq _ a))).mono fun σ k => k.1 a m m' (k.2 ▸ e)
    have mem := torsionPoint_div_mem_hull h hG (NeZero.ne (l ^ a)) h₀ m
    exact ⟨_, c, hc, fun β => ⟨mem β, tendsto_nhds_unique (hU _ (mem β)) (H β)⟩⟩
  have hσ := isTateMatrix_tate l h
    ⟨roots, proportional_of_map_ratio (null_ne_zero h) fun β β' => L.1 _ (hG ⟨β, β', rfl⟩)⟩
  refine (Units.mul_inv_eq_iff_eq_mul _).1 (tate_eq hl C.target fun a m' n' e => ?_).symm
  obtain ⟨m, hm⟩ := exists_intCast_eq (γ⁻¹.val.map (PadicInt.toZModPow a) *ᵥ fun i => (m' i : ZMod (l ^ a)))
  obtain ⟨n, hn⟩ := exists_intCast_eq ((tate l Ω σ).map (PadicInt.toZModPow a) *ᵥ fun i => (m i : ZMod (l ^ a)))
  refine (points a m m' ?_).proportional (points a n n' ?_) (coord_ne_zero C.target _) hψ L (hσ a m n hn)
  · rw [hm, mulVec_mulVec, ← Matrix.map_mul, Units.mul_inv]
    simp
  · simp only [e, hn, hm, Matrix.map_mul, ← mulVec_mulVec]

end MainClauses.AnabelianReciprocity.ProP.Index
