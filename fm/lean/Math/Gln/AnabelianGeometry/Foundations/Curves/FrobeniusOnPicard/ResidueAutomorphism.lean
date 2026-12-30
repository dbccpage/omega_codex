import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.FrobeniusOnPicard.SubgroupInclusion
import Gln.AnabelianGeometry.Foundations.Valuations.TransportOfStructure.Part01
import Gln.AnabelianGeometry.Foundations.Valuations.TransportOfStructure.PicardPushforward
noncomputable section
open Classical
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf Ac OnK PicardTorsionBasis)

section R
variable {l : ℕ} [Fact l.Prime] {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F] {b : ConstantFieldWithResidueMap l Ω κ}
  (M : GaussModel b F) {k : FinitePadicSubfield l} {τ : Au l → ConstantPreservingAut₃ Ω F}

theorem preservesIntegralConstants_of_ra (hRa : M.IsRationalAction k τ) (σ : Au l) (hσ : IsIsometryFixingField k σ) : PreservesIntegralConstants b M.t (τ σ).σ :=
  preservesIntegralConstants_of_kAut b M.t (τ σ) (galois_preserves_integral_constants b k τ hRa.1 σ hσ) (hRa.2 σ hσ).1

theorem mem_part_iff_symm_mem_part (hRa : M.IsRationalAction k τ) (σ : Au l) (hσ : IsIsometryFixingField k σ) (i : Fin M.n) :
    ∀ z, z ∈ M.V i ↔ (τ σ).σ.symm z ∈ M.V i := by
  intro z
  have := (hRa.2 σ hσ).2.1 i ((τ σ).σ.symm z)
  rw [RingEquiv.apply_symm_apply] at this
  exact this

def InducedResidueAutomorphism (hRa : M.IsRationalAction k τ) (σ : Au l) (hσ : IsIsometryFixingField k σ) (i : Fin M.n) : ConstantPreservingAut₃ κ (M.Fb i) where
  σ := ComponentResidueFieldEquiv M (τ σ).σ i i (mem_part_iff_symm_mem_part M hRa σ hσ i)
  keep := by
    intro c
    obtain ⟨c0, rfl⟩ := b.ok.2.1 c
    obtain ⟨c', h1, h2⟩ := galois_preserves_integral_constants b k τ hRa.1 σ hσ c0.1
    exact ⟨b.r ⟨c', h2.1 c0.2⟩, componentResidueFieldEquiv_algebraMap_r M _ i i _ c0 ⟨c', h2.1 c0.2⟩ h1⟩
  keep_symm := exists_componentResidueFieldEquiv_symm_algebraMap M (preservesIntegralConstants_of_ra M hRa σ hσ) i i (mem_part_iff_symm_mem_part M hRa σ hσ i)

theorem red_galois_eq_inducedResidueAutomorphism (hRa : M.IsRationalAction k τ) (σ : Au l) (hσ : IsIsometryFixingField k σ) (i : Fin M.n) (a : F) :
    M.red i ((τ σ).σ a) = (InducedResidueAutomorphism M hRa σ hσ i).σ (M.red i a) :=
  red_map_eq_componentResidueFieldEquiv M _ i i _ a

theorem discTransport_eq_push_inducedResidueAutomorphism (hRa : M.IsRationalAction k τ) (σ : Au l) (hσ : IsIsometryFixingField k σ) (i : Fin M.n) (W : HPlace κ (M.Fb i)) :
    DiscTransport M (preservesIntegralConstants_of_ra M hRa σ hσ) ⟨i, W⟩ i (mem_part_iff_symm_mem_part M hRa σ hσ i) =
      ⟨i, HPlace.push (InducedResidueAutomorphism M hRa σ hσ i) W⟩ := rfl

theorem push_galois_mem_reducibleClasses (hRa : M.IsRationalAction k τ) (σ : Au l) (hσ : IsIsometryFixingField k σ) : ∀ x ∈ M.SameComponentClasses, Pic.push (τ σ) x ∈ M.SameComponentClasses :=
  push_mem_Pm b M (τ σ) (galois_preserves_integral_constants b k τ hRa.1 σ hσ) (hRa.2 σ hσ).1

theorem reductionMap_push_placeDifference (hRa : M.IsRationalAction k τ) (σ : Au l) (hσ : IsIsometryFixingField k σ) (φ : M.SameComponentClasses →+ ∀ i, Pic κ (M.Fb i))
    (hφ : ∀ Q Q' i W W' h, M.Gd ⟨i, W⟩ → M.Gd ⟨i, W'⟩ → M.PlaceReducesTo₂ Q ⟨i, W⟩ → M.PlaceReducesTo₂ Q' ⟨i, W'⟩ → φ ⟨df Q Q', h⟩ = Pi.single i (df W W'))
    (Q Q' : HPlace Ω F) (i : Fin M.n) (W W' : HPlace κ (M.Fb i)) (hw : M.Gd ⟨i, W⟩) (hw' : M.Gd ⟨i, W'⟩)
    (hQ : M.PlaceReducesTo₂ Q ⟨i, W⟩) (hQ' : M.PlaceReducesTo₂ Q' ⟨i, W'⟩) (hm : df Q Q' ∈ M.SameComponentClasses) :
    φ ⟨Pic.push (τ σ) (df Q Q'), push_galois_mem_reducibleClasses M hRa σ hσ _ hm⟩ = fun i' => Pic.push (InducedResidueAutomorphism M hRa σ hσ i') (φ ⟨df Q Q', hm⟩ i') := by
  have hok := preservesIntegralConstants_of_ra M hRa σ hσ
  have hV := mem_part_iff_symm_mem_part M hRa σ hσ
  have hQp := ov_push_discTransport M (τ σ) hok ⟨i, W⟩ i (hV i) Q hQ
  have hQ'p := ov_push_discTransport M (τ σ) hok ⟨i, W'⟩ i (hV i) Q' hQ'
  have hwp := gd_discTransport M hok ⟨i, W⟩ i (hV i) hw
  have hw'p := gd_discTransport M hok ⟨i, W'⟩ i (hV i) hw'
  rw [discTransport_eq_push_inducedResidueAutomorphism M hRa σ hσ i W] at hQp hwp
  rw [discTransport_eq_push_inducedResidueAutomorphism M hRa σ hσ i W'] at hQ'p hw'p
  have hm' : df (HPlace.push (τ σ) Q) (HPlace.push (τ σ) Q') ∈ M.SameComponentClasses :=
    AddSubgroup.subset_closure ⟨_, _, _, _, hwp, hw'p, hQp, hQ'p, rfl, rfl⟩
  have e1 : (⟨Pic.push (τ σ) (df Q Q'), push_galois_mem_reducibleClasses M hRa σ hσ _ hm⟩ : M.SameComponentClasses) =
      ⟨df (HPlace.push (τ σ) Q) (HPlace.push (τ σ) Q'), hm'⟩ := Subtype.ext (push_df _ Q Q')
  rw [e1, hφ _ _ i _ _ hm' hwp hw'p hQp hQ'p, hφ Q Q' i W W' hm hw hw' hQ hQ']
  funext i'
  by_cases h : i' = i
  · subst h; simp only [Pi.single_eq_same]; rw [push_df]
  · rw [Pi.single_eq_of_ne h, Pi.single_eq_of_ne h, map_zero]


theorem reductionMap_push_galois (hRa : M.IsRationalAction k τ) (σ : Au l) (hσ : IsIsometryFixingField k σ) (φ : M.SameComponentClasses →+ ∀ i, Pic κ (M.Fb i))
    (hφ : ∀ Q Q' i W W' h, M.Gd ⟨i, W⟩ → M.Gd ⟨i, W'⟩ → M.PlaceReducesTo₂ Q ⟨i, W⟩ → M.PlaceReducesTo₂ Q' ⟨i, W'⟩ → φ ⟨df Q Q', h⟩ = Pi.single i (df W W'))
    (x : Pic Ω F) (hx : x ∈ M.SameComponentClasses) :
    φ ⟨Pic.push (τ σ) x, push_galois_mem_reducibleClasses M hRa σ hσ x hx⟩ = fun i => Pic.push (InducedResidueAutomorphism M hRa σ hσ i) (φ ⟨x, hx⟩ i) := by
  have hok := preservesIntegralConstants_of_ra M hRa σ hσ
  have hV := mem_part_iff_symm_mem_part M hRa σ hσ
  induction hx using AddSubgroup.closure_induction with
  | mem x hx =>
    obtain ⟨Q, Q', ⟨i, W⟩, ⟨i', W'⟩, hw, hw', hQ, hQ', hii, rfl⟩ := hx
    change i = i' at hii
    subst hii
    exact reductionMap_push_placeDifference M hRa σ hσ φ hφ Q Q' i W W' hw hw' hQ hQ' _
  | zero =>
    have e1 : (⟨Pic.push (τ σ) 0, push_galois_mem_reducibleClasses M hRa σ hσ 0 (zero_mem _)⟩ : M.SameComponentClasses) = 0 := Subtype.ext (map_zero _)
    rw [e1, map_zero]
    funext i
    have e2 : (⟨0, zero_mem _⟩ : M.SameComponentClasses) = 0 := rfl
    rw [e2, map_zero]; simp
  | add x y hx hy ihx ihy =>
    have e1 : (⟨Pic.push (τ σ) (x + y), push_galois_mem_reducibleClasses M hRa σ hσ _ (add_mem hx hy)⟩ : M.SameComponentClasses) =
        ⟨Pic.push (τ σ) x, push_galois_mem_reducibleClasses M hRa σ hσ _ hx⟩ + ⟨Pic.push (τ σ) y, push_galois_mem_reducibleClasses M hRa σ hσ _ hy⟩ :=
      Subtype.ext (map_add _ _ _)
    have e2 : (⟨x + y, add_mem hx hy⟩ : M.SameComponentClasses) = ⟨x, hx⟩ + ⟨y, hy⟩ := rfl
    rw [e1, map_add, ihx, ihy, e2, map_add]
    funext i; simp [map_add]
  | neg x hx ihx =>
    have e1 : (⟨Pic.push (τ σ) (-x), push_galois_mem_reducibleClasses M hRa σ hσ _ (neg_mem hx)⟩ : M.SameComponentClasses) =
        -⟨Pic.push (τ σ) x, push_galois_mem_reducibleClasses M hRa σ hσ _ hx⟩ := Subtype.ext (map_neg _ _)
    have e2 : (⟨-x, neg_mem hx⟩ : M.SameComponentClasses) = -⟨x, hx⟩ := rfl
    rw [e1, map_neg, ihx, e2, map_neg]
    funext i; simp [map_neg]

theorem inducedResidueAutomorphism_frobenius (hRa : M.IsRationalAction k τ) (σ : Au l) (hσ : IsIsometryFixingField k σ) (e : ℕ)
    (hfr : ∀ c : ℂ_[l], ‖c‖ ≤ 1 → ‖σ c - c ^ l ^ e‖ < 1) (i : Fin M.n) :
    IsFrobeniusWithFiniteOrbits (F := M.Fb i) (l ^ e) (InducedResidueAutomorphism M hRa σ hσ i) := by
  have hA := hRa.1
  obtain ⟨-, hsurj, hO, -⟩ := b.ok
  refine ⟨fun c => ?_, fun z => ?_⟩
  · obtain ⟨c0, rfl⟩ := hsurj c
    obtain ⟨c', hc'φ, hc'j⟩ := hA.cst σ hσ c0
    have hc'O : c' ∈ b.O := (hO c').2 (by rw [hc'j, hσ.1]; exact (hO c0).1 c0.2)
    have h2 : b.r ⟨c', hc'O⟩ = b.r c0 ^ l ^ e := by
      have hz := residue_eq_zero_of_norm_lt_one₄ b (⟨c', hc'O⟩ - c0 ^ l ^ e) (by
        have : b.j ((⟨c', hc'O⟩ - c0 ^ l ^ e : b.O) : Ω) = σ (b.j c0) - b.j c0 ^ l ^ e := by
          push_cast; rw [map_sub, map_pow, hc'j]
        rw [this]; exact hfr _ ((hO c0).1 c0.2))
      rwa [map_sub, map_pow, sub_eq_zero] at hz
    change ComponentResidueFieldEquiv M (τ σ).σ i i _ (algebraMap κ (M.Fb i) (b.r c0)) = _
    rw [componentResidueFieldEquiv_algebraMap_r M _ i i _ c0 ⟨c', hc'O⟩ hc'φ, h2]
  · refine ⟨⟨(InducedResidueAutomorphism M hRa σ hσ i).σ z, rfl⟩, ?_⟩
    obtain ⟨⟨x, hx⟩, rfl⟩ := (M.rd i).2.2.1 z
    have hz : M.R i ⟨x, hx⟩ = M.red i x := by unfold GaussModel.red; rw [dif_pos hx]
    obtain ⟨k'', hk''⟩ := hA.smooth₅ x
    have hQl : ∀ q : ℚ_[l], σ (algebraMap ℚ_[l] ℂ_[l] q) = algebraMap ℚ_[l] ℂ_[l] q :=
      fun q => hσ.2 _ (k.1.algebraMap_mem q)
    obtain ⟨N, hN, hGN⟩ := exists_pow_mem_fixingGroup k'' σ hσ.1 hQl
    have hfx : ((τ σ).σ ^ N) x = x := by rw [← action_map_pow hA hσ N]; exact hk'' _ hGN
    have hit : ∀ n : ℕ, ∀ x, ((InducedResidueAutomorphism M hRa σ hσ i).σ ^ n) (M.red i x) = M.red i (((τ σ).σ ^ n) x) := by
      intro n
      induction n with
      | zero => intro x; rfl
      | succ n ih => intro x; rw [pow_succ', RingAut.mul_apply, ih, ← red_galois_eq_inducedResidueAutomorphism, pow_succ', RingAut.mul_apply]
    refine ⟨N, hN, ?_⟩
    change ((InducedResidueAutomorphism M hRa σ hσ i).σ ^ N) (M.R i ⟨x, hx⟩) = M.R i ⟨x, hx⟩
    rw [hz, hit, hfx]
end R

theorem map_aeval_toIntLinearMap_of_semiconj {G H : Type} [AddCommGroup G] [AddCommGroup H] (A : G →+ G) (B : H →+ H) (Φ : G →+ H)
    (h : ∀ x, Φ (A x) = B (Φ x)) (c : Polynomial ℤ) (x : G) :
    Φ (Polynomial.aeval (A.toIntLinearMap : Module.End ℤ G) c x) = Polynomial.aeval (B.toIntLinearMap : Module.End ℤ H) c (Φ x) := by
  have hpow : ∀ n : ℕ, ∀ x, Φ (((A.toIntLinearMap : Module.End ℤ G) ^ n) x) = ((B.toIntLinearMap : Module.End ℤ H) ^ n) (Φ x) := by
    intro n; induction n with
    | zero => intro x; rfl
    | succ n ih => intro x; rw [pow_succ', Module.End.mul_apply, pow_succ', Module.End.mul_apply, ← ih]; exact h _
  induction c using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, map_add, hp, hq]
  | monomial n a =>
    rw [Polynomial.aeval_monomial, Polynomial.aeval_monomial]
    simp only [Module.End.mul_apply, Module.algebraMap_end_apply, map_zsmul, hpow]
end PadicSections.G.LocalCurveModels
