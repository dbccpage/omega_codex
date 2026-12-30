import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.SimpleZeroFunction.TraceInvariance
noncomputable section
open Classical
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open PadicSections.G.ArtinSchreierPicard (Ac IsPrincipalDivisorOf)
namespace GaloisActionOnValues
variable {Ω F : Type} [Field Ω] [Field F] [Algebra Ω F]

theorem vlt {Γ : Type} [LinearOrderedCommGroupWithZero Γ] {x y : Γ} (hx : x ≠ 0) (hy : y < 1) :
    x * y < x := by
  simpa using mul_lt_mul_of_pos_left hy (zero_lt_iff.2 hx)

theorem valuation_const_eq_one (Q : HPlace Ω F) {c : Ω} (hc : c ≠ 0) : Q.1.valuation (algebraMap Ω F c) = 1 := by
  have h1 : Q.1.valuation (algebraMap Ω F c) ≤ 1 := (Q.1.valuation_le_one_iff _).2 (Q.2.1 c)
  have h2 : Q.1.valuation (algebraMap Ω F c⁻¹) ≤ 1 := (Q.1.valuation_le_one_iff _).2 (Q.2.1 c⁻¹)
  have h3 : Q.1.valuation (algebraMap Ω F c) * Q.1.valuation (algebraMap Ω F c⁻¹) = 1 := by
    rw [← map_mul, ← map_mul, mul_inv_cancel₀ hc, map_one, map_one]
  refine le_antisymm h1 ?_
  calc (1 : _) = _ := h3.symm
    _ ≤ Q.1.valuation (algebraMap Ω F c) * 1 := by gcongr
    _ = _ := mul_one _

end GaloisActionOnValues

open GaloisActionOnValues in
theorem galoisFixedSimpleZeroExists_holds : GaloisFixedSimpleZeroExists := by
  intro l _ Ω κ F _ _ _ _ b k τ Q hA
  have := hA.ff.1
  have hF := hA.ff.2.1
  obtain ⟨-, hu, -, -, -, -, -⟩ := PadicSections.V.CBaseT_base Ω F hF
  have hOrb := orb_fin hA Q
  obtain ⟨f, Ef, hf, hfQ, hfO⟩ := mkf hF Q (hOrb.toFinset.erase Q) (Finset.notMem_erase Q _)
  obtain ⟨k1, hkk1, hk1⟩ := stab_ex hA Q
  obtain ⟨kf, hkf⟩ := hA.smooth₅ f
  obtain ⟨k', hk1k', hkfk'⟩ := sup_ex k1 kf
  have hkk' : k.1 ≤ k'.1 := hkk1.trans hk1k'
  obtain ⟨π, hπ⟩ := hu Q
  have hπ0 : Q.1.valuation π ≠ 0 := valuation_ne_zero_of_isUnif₄ hπ
  have hπne : π ≠ 0 := fun h => hπ0 (by rw [h, map_zero])
  set S := (RestrictedEmbeddings k k').filter (fun e => HPlace.push (τ (rep k k' e)).inv Q = Q) with hS
  have hone : ∀ e ∈ S, Q.1.valuation ((τ (rep k k' e)).σ f) = Q.1.valuation π := by
    intro e he
    have hV := (Finset.mem_filter.1 he).2
    have hπ' : IsUnif (HPlace.push (τ (rep k k' e)) (HPlace.push (τ (rep k k' e)).inv Q)) π := by
      rw [HPlace.push_inv]; exact hπ
    have h1 := term_one (τ (rep k k' e)) hf (by rw [hV]; exact hfQ) hπ'
    rwa [HPlace.push_inv] at h1
  have htwo : ∀ e ∈ RestrictedEmbeddings k k', e ∉ S →
      Q.1.valuation ((τ (rep k k' e)).σ f) ≤ Q.1.valuation (π ^ 2) := by
    intro e he hnS
    have hV : HPlace.push (τ (rep k k' e)).inv Q ≠ Q := fun h => hnS (Finset.mem_filter.2 ⟨he, h⟩)
    have hr := (rep_spec (mem_restrictedEmbeddings.1 he)).1
    have hmem : HPlace.push (τ (rep k k' e)).inv Q ∈ hOrb.toFinset.erase Q := by
      refine Finset.mem_erase.2 ⟨hV, hOrb.mem_toFinset.2 ⟨_, fixesField_inv hr, ?_⟩⟩
      exact push_congr (fun x => tau_inv hA hr x) Q
    have hπ' : IsUnif (HPlace.push (τ (rep k k' e)) (HPlace.push (τ (rep k k' e)).inv Q)) π := by
      rw [HPlace.push_inv]; exact hπ
    have h1 := term_two (τ (rep k k' e)) hf (hfO _ hmem) hπ'
    rwa [HPlace.push_inv] at h1
  have ha : ∀ e ∈ S, ∃ a : Ω, a ≠ 0 ∧
      Q.1.valuation ((τ (rep k k' e)).σ f / π - algebraMap Ω F a) < 1 := by
    intro e he
    have hv : Q.1.valuation ((τ (rep k k' e)).σ f / π) = 1 := by
      rw [map_div₀, hone e he, div_self hπ0]
    obtain ⟨a, ha⟩ := PadicSections.V.CPDeg1_value hF Q ((Q.1.valuation_le_one_iff _).1 hv.le)
    refine ⟨a, fun h0 => ?_, ha⟩
    rw [h0, map_zero, sub_zero, hv] at ha
    exact lt_irrefl _ ha
  choose! a ha0 hav using ha
  have h1E : rs k' 1 ∈ RestrictedEmbeddings k k' := mem_restrictedEmbeddings.2 ⟨1, fixesField_one k, rfl⟩
  have h1S : rs k' 1 ∈ S := by
    refine Finset.mem_filter.2 ⟨h1E, ?_⟩
    obtain ⟨hρ, hρs⟩ := rep_spec (mem_restrictedEmbeddings.1 h1E)
    have h2 := fixesField_inv_mul_of_restrictEmbedding_eq (fixesField_one k) hρ hρs.symm
    rw [inv_one, one_mul] at h2
    have h3 := hk1 _ (fixesField_mono hk1k' h2)
    conv_lhs => rw [← h3]
    exact HPlace.inv_push _ Q
  obtain ⟨x, hx⟩ := exists_sum_embedding_ne_zero k' S (fun e => b.j (a e)) (fun e he => (map_ne_zero b.j).2 (ha0 e he)) ⟨_, h1S⟩
  have hxalg : IsAlgebraic ℚ_[l] (x : ℂ_[l]) := by
    have := k'.2
    exact (IntermediateField.isAlgebraic_iff).1 (Algebra.IsAlgebraic.isAlgebraic x)
  obtain ⟨c, hc⟩ := RingHom.mem_range.1 ((b.ok.2.2.2 _).2 hxalg)
  set z := algebraMap Ω F c * f with hzdef
  have hz : ∀ σ, IsIsometryFixingField k' σ → (τ σ).σ z = z := by
    intro σ hσ
    obtain ⟨c', h1, h2⟩ := hA.cst σ (fixesField_mono hkk' hσ) c
    have hc' : c' = c := by
      apply b.j.injective
      rw [h2, hc]; exact hσ.2 _ x.2
    rw [hzdef, map_mul, h1, hc', hkf σ (fixesField_mono hkfk' hσ)]
  refine ⟨∑ e ∈ RestrictedEmbeddings k k', (τ (rep k k' e)).σ z, fun σ hσ => inv_T hA hkk' hz hσ, π, hπ, ?_⟩
  have hcc : ∀ e ∈ RestrictedEmbeddings k k', ∃ c' : Ω, (τ (rep k k' e)).σ (algebraMap Ω F c) = algebraMap Ω F c' ∧
      b.j c' = e x := by
    intro e he
    obtain ⟨hr, hrs⟩ := rep_spec (mem_restrictedEmbeddings.1 he)
    obtain ⟨c', h1, h2⟩ := hA.cst _ hr c
    refine ⟨c', h1, ?_⟩
    rw [h2, hc, ← restrictEmbedding_apply k' hr x, hrs]
  choose! cc hcc1 hcc2 using hcc
  have hC : ∑ e ∈ S, cc e * a e ≠ 0 := by
    intro h0
    apply hx
    have h4 : b.j (∑ e ∈ S, cc e * a e) = 0 := by rw [h0, map_zero]
    rw [map_sum] at h4
    rw [← h4]
    refine Finset.sum_congr rfl fun e he => ?_
    rw [map_mul, hcc2 e (Finset.mem_filter.1 he).1]
    ring
  have hvC : Q.1.valuation (π * algebraMap Ω F (∑ e ∈ S, cc e * a e)) = Q.1.valuation π := by
    rw [map_mul, valuation_const_eq_one Q hC, mul_one]
  rw [← hvC]
  apply Valuation.map_eq_of_sub_lt
  rw [hvC, map_sum, Finset.mul_sum, hS, Finset.sum_filter, ← Finset.sum_sub_distrib]
  refine Valuation.map_sum_lt _ hπ0 fun e he => ?_
  have hAe : (τ (rep k k' e)).σ z = algebraMap Ω F (cc e) * (τ (rep k k' e)).σ f := by
    rw [hzdef, map_mul, hcc1 e he]
  rw [hAe]
  split_ifs with hp
  · have heS : e ∈ S := Finset.mem_filter.2 ⟨he, hp⟩
    have e1 : algebraMap Ω F (cc e) * (τ (rep k k' e)).σ f - π * algebraMap Ω F (cc e * a e) =
        π * (algebraMap Ω F (cc e) * ((τ (rep k k' e)).σ f / π - algebraMap Ω F (a e))) := by
      rw [map_mul]; field_simp
    rw [e1, map_mul]
    refine vlt hπ0 (lt_of_le_of_lt ?_ (hav e heS))
    rw [map_mul]
    exact mul_le_of_le_one_left' ((Q.1.valuation_le_one_iff _).2 (Q.2.1 _))
  · rw [sub_zero, map_mul]
    have hnS : e ∉ S := fun h => hp (Finset.mem_filter.1 h).2
    refine lt_of_le_of_lt (mul_le_of_le_one_left' ((Q.1.valuation_le_one_iff _).2 (Q.2.1 _))) ?_
    refine lt_of_le_of_lt (htwo e he hnS) ?_
    rw [map_pow, pow_two]
    exact vlt hπ0 hπ.1

end PadicSections.G.LocalCurveModels
