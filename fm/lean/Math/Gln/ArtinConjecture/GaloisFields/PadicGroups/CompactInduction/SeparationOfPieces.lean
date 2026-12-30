import Gln.ArtinConjecture.GaloisFields.PadicGroups.CompactInduction.DeterminantClasses
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.a5e_indep
open LocalCorrespondence LocalCorrespondence.LF ArtinGalois.EllipticWhittakerLocal

variable {x : LocalCorrespondence.LF} {n : ℕ}

def IsIrreducibleCompactInduction (M : Lam x n) : Prop := ∀ S : Set (x.G n → M.V), S ⊆ cIndSet M → (∃ f ∈ S, f ≠ 0) →
  (∀ f ∈ S, ∀ f' ∈ S, f + f' ∈ S) → (∀ (c : ℂ), ∀ f ∈ S, c • f ∈ S) →
  (∀ f ∈ S, ∀ h : x.G n, (fun g => f (g * h)) ∈ S) → S = cIndSet M

theorem irr_piece (M : Lam x n) (hI : IsIrreducibleCompactInduction M) (i : ℤ) (S : Submodule ℂ (x.G n → M.V))
    (hS : ∀ f ∈ S, f ∈ cIndSet M ∧ OnCls i f) (hst : ∀ g, InCls 0 g → ∀ f ∈ S, tr g f ∈ S)
    (hne : ∃ f ∈ S, f ≠ 0) {f : x.G n → M.V} (hf : f ∈ cIndSet M) (hfi : OnCls i f) : f ∈ S := by
  let S' : Set (x.G n → M.V) := {f | f ∈ cIndSet M ∧ ∀ g, cut i (tr g f) ∈ S}
  have hsub : ∀ u ∈ S, u ∈ S' := fun u hu => ⟨(hS u hu).1, fun g => by
    by_cases hg : InCls 0 g
    · rw [cut_tr hg, cut_onCls (hS u hu).2]; exact hst g hg u hu
    · have e : cut i (tr g u) = 0 := funext fun y => by
        rw [cut_apply, tr_apply]
        by_cases hy : InCls i y
        · rw [if_pos hy]; by_contra h2
          exact hg (by simpa using cls_mul (cls_inv hy) ((hS u hu).2 _ h2))
        · rw [if_neg hy]; rfl
      rw [e]; exact zero_mem _⟩
  obtain ⟨u, hu, hu0⟩ := hne
  have e : S' = cIndSet M := by
    refine hI S' (fun v hv => hv.1) ⟨u, hsub u hu, hu0⟩ ?_ ?_ ?_
    · obtain ⟨ϖ, m, h, -⟩ := M.smooth
      refine fun v hv v' hv' => ⟨(ArtinGaloisProofs.a5_e1b.CompactInducedSubmodule M h).add_mem hv.1 hv'.1, fun g => ?_⟩
      rw [map_add, map_add]; exact add_mem (hv.2 g) (hv'.2 g)
    · obtain ⟨ϖ, m, h, -⟩ := M.smooth
      refine fun c v hv => ⟨(ArtinGaloisProofs.a5_e1b.CompactInducedSubmodule M h).smul_mem c hv.1, fun g => ?_⟩
      rw [map_smul, map_smul]; exact S.smul_mem c (hv.2 g)
    · refine fun v hv h => ⟨tr_ci M hv.1 h, fun g => ?_⟩
      have e : tr g (fun y => v (y * h)) = tr (g * h) v := funext fun y => by simp [tr_apply, mul_assoc]
      rw [e]; exact hv.2 _
  have h1 : f ∈ S' := e.symm ▸ hf
  have h2 := h1.2 1
  rw [cut_tr cls_one, cut_onCls hfi] at h2
  have e2 : tr 1 f = f := funext fun y => by simp [tr_apply]
  rwa [e2] at h2

theorem separate (M : Lam x n) (hE1a : OnlyCenterCompactIntertwines) (hI : IsIrreducibleCompactInduction M) {ϖ : x.Kˣ} (h : RamanujanSelberg.Unif x.v ϖ) {e : ℕ} (he : 2 ≤ e)
    {ψ₀ : AddChar (ArtinGalois.EllipticPrimeRank.LocalResidueField₂ x) ℂ} (hψ : ψ₀ ≠ 1) {β : Matrix (Fin n) (Fin n) (ArtinGalois.EllipticPrimeRank.LocalResidueField₂ x)}
    (hβ : Irreducible β.charpoly) (hM : M.Has e ϖ ψ₀ β)
    (W : Submodule ℂ (x.G n → M.V)) (hW : ∀ f ∈ W, f ∈ cIndSet M) (hst : ∀ g, InCls 0 g → ∀ f ∈ W, tr g f ∈ W)
    (J : Finset (Fin n)) : ∀ f ∈ W, f ∈ supp J → ∀ i ∈ J, cut (i : ℤ) f ∈ W := by
  induction J using Finset.strongInduction with
  | H J IH =>
  intro f hf hfJ i hi
  by_cases hall : ∀ k ∈ J, k = i
  · rw [cut_onCls fun y hy => ?_]
    · exact hf
    · obtain ⟨k, hk, hc⟩ := hfJ y hy
      rwa [hall k hk] at hc
  push Not at hall
  obtain ⟨k, hk, hki⟩ := hall
  let Q : Submodule ℂ (x.G n → M.V) := W ⊓ supp J
  have hQt : ∀ g, InCls 0 g → ∀ u ∈ Q, tr g u ∈ Q := fun g hg u hu => ⟨hst g hg u hu.1, supp_tr hg hu.2⟩
  let P : ℤ → ℤ → Submodule ℂ (x.G n → M.V) := fun a b => (Q ⊓ LinearMap.ker (cut a)).map (cut b)
  have hP : ∀ a b, ∀ u ∈ P a b, u ∈ cIndSet M ∧ OnCls b u := by
    rintro a b _ ⟨u, hu, rfl⟩
    exact ⟨cut_ci M b (hW u hu.1.1), onCls_cut b u⟩
  have hPt : ∀ a b, ∀ g, InCls 0 g → ∀ u ∈ P a b, tr g u ∈ P a b := by
    rintro a b g hg _ ⟨u, hu, rfl⟩
    refine ⟨tr g u, ⟨hQt g hg u hu.1, ?_⟩, cut_tr hg u⟩
    have h0 : cut a u = 0 := hu.2
    show cut a (tr g u) = 0
    rw [cut_tr hg, h0, map_zero]
  suffices ∃ w ∈ Q, cut (k : ℤ) w = 0 ∧ cut (i : ℤ) w = cut (i : ℤ) f by
    obtain ⟨w, hw, hwk, hwi⟩ := this
    rw [← hwi]
    refine IH (J.erase k) (Finset.erase_ssubset hk) w hw.1 (fun y hy => ?_) i (Finset.mem_erase.2 ⟨Ne.symm hki, hi⟩)
    obtain ⟨l, hl, hc⟩ := hw.2 y hy
    refine ⟨l, Finset.mem_erase.2 ⟨?_, hl⟩, hc⟩
    rintro rfl
    have := congrFun hwk y
    rw [cut_apply, if_pos hc] at this
    exact hy this
  have hfQ : f ∈ Q := ⟨hf, hfJ⟩
  by_cases hA : ∃ u ∈ P k i, u ≠ 0
  · obtain ⟨w, hw, hwe⟩ := irr_piece M hI i (P k i) (hP _ _) (hPt _ _) hA (cut_ci M i (hW f hf)) (onCls_cut _ f)
    exact ⟨w, hw.1, hw.2, hwe⟩
  push Not at hA
  by_cases hfk : cut (k : ℤ) f = 0
  · exact ⟨f, hfQ, hfk, rfl⟩
  obtain ⟨γ, hγ⟩ : ∃ γ, cut (k : ℤ) f γ ≠ 0 := by
    by_contra hN
    push Not at hN
    exact hfk (funext hN)
  have hγk : InCls (k : ℤ) γ := onCls_cut _ f γ hγ
  obtain ⟨a, ha0, ha⟩ := hM
  let p : x.G n → M.V := tr γ⁻¹ (ArtinGaloisProofs.a5_e1b.CosetSupportedFunction M a)
  have hp : p ∈ cIndSet M := tr_ci M (ArtinGaloisProofs.a5_e1b.Fa_mem_cIndSet M a) _
  have hpγ : p γ = a := by
    show ArtinGaloisProofs.a5_e1b.CosetSupportedFunction M a (γ * γ⁻¹) = a
    unfold ArtinGaloisProofs.a5_e1b.CosetSupportedFunction
    rw [mul_inv_cancel, if_pos (ArtinGaloisProofs.a5_e1b.mem_centreCompact_of_mem_integralGL (one_mem _)), M.one, LinearMap.id_apply]
  have hpk : OnCls (k : ℤ) p := fun y hy => by
    have h1 : y * γ⁻¹ ∈ CenterMulIntegralPoints x n := by
      by_contra h2
      exact hy (if_neg h2)
    simpa using cls_mul (centerCompact_cls h1) hγk
  have hC : p ∈ Q.map (cut (k : ℤ)) := by
    refine irr_piece M hI k (Q.map (cut (k : ℤ))) ?_ ?_ ⟨_, Submodule.mem_map_of_mem hfQ, hfk⟩ hp hpk
    · rintro _ ⟨u, hu, rfl⟩
      exact ⟨cut_ci M _ (hW u hu.1), onCls_cut _ u⟩
    · rintro g hg _ ⟨u, hu, rfl⟩
      exact ⟨tr g u, hQt g hg u hu, cut_tr hg u⟩
  obtain ⟨w, hw, hwp⟩ := hC
  have hwi : cut (i : ℤ) w = 0 := by
    have hiso : ∀ (X : IntegralLocalMatrix x n) (g' : x.G n), InCongruenceSubgroup₂ ϖ (e - 1) X g' → ∀ y,
        tr γ (cut (i : ℤ) w) (y * g') = thetaV ψ₀ β X • tr γ (cut (i : ℤ) w) y := by
      intro X g' hg' y
      have hz : g' ∈ CenterMulIntegralPoints x n := ArtinGaloisProofs.a5_e1b.mem_ZK_of_inKm h (by omega) hg'
      let g : x.G n := γ⁻¹ * g' * γ
      have hg : InCls 0 g := by simpa using cls_mul (cls_mul (cls_inv hγk) (centerCompact_cls hz)) hγk
      have hpe : tr g p = thetaV ψ₀ β X • p := funext fun z => by
        show ArtinGaloisProofs.a5_e1b.CosetSupportedFunction M a (z * (γ⁻¹ * g' * γ) * γ⁻¹) = thetaV ψ₀ β X • ArtinGaloisProofs.a5_e1b.CosetSupportedFunction M a (z * γ⁻¹)
        rw [show z * (γ⁻¹ * g' * γ) * γ⁻¹ = z * γ⁻¹ * g' by group]
        unfold ArtinGaloisProofs.a5_e1b.CosetSupportedFunction
        by_cases hy : z * γ⁻¹ ∈ CenterMulIntegralPoints x n
        · rw [if_pos (ArtinGaloisProofs.a5_e1b.centreCompact_mul_mem hy hz), if_pos hy, ArtinGaloisProofs.a5_e1b.rho_mul M hy hz, ha X g' hg', map_smul]
        · rw [if_neg hy, if_neg (fun h2 => hy (by simpa using ArtinGaloisProofs.a5_e1b.centreCompact_mul_mem h2 (ArtinGaloisProofs.a5_e1b.centreCompact_inv_mem hz))), smul_zero]
      have hm : tr g w - thetaV ψ₀ β X • w ∈ Q ⊓ LinearMap.ker (cut (k : ℤ)) :=
        ⟨sub_mem (hQt g hg w hw) (Q.smul_mem _ hw), show cut (k : ℤ) _ = 0 by
          rw [map_sub, map_smul, cut_tr hg, hwp, hpe, sub_self]⟩
      have h0 := hA _ (Submodule.mem_map_of_mem (f := cut (i : ℤ)) hm)
      rw [map_sub, map_smul, cut_tr hg, sub_eq_zero] at h0
      have h1 := congrFun h0 (y * γ)
      simp only [tr_apply, Pi.smul_apply] at h1 ⊢
      rw [show y * γ * g = y * g' * γ by simp only [g]; group] at h1
      exact h1
    have heq : ∀ z ∈ CenterMulIntegralPoints x n, ∀ y, tr γ (cut (i : ℤ) w) (z * y) = M.ρ z (tr γ (cut (i : ℤ) w) y) :=
      (tr_ci M (cut_ci M _ (hW w hw.1)) γ).1
    refine funext fun y => ?_
    by_cases hy : y * γ⁻¹ ∈ CenterMulIntegralPoints x n
    · have hyk : InCls (k : ℤ) y := by simpa using cls_mul (centerCompact_cls hy) hγk
      rw [cut_apply, if_neg fun h2 => hki (cls_uniq hyk h2)]; rfl
    · have := ArtinGaloisProofs.a5_e1b.vanish M hE1a h he hψ hβ ha0 ha _ heq hiso (y * γ⁻¹) hy
      rw [tr_apply, inv_mul_cancel_right] at this
      exact this
  obtain ⟨w2, hw2, hw2e⟩ := irr_piece M hI k (P i k) (hP _ _) (hPt _ _)
    ⟨p, ⟨w, ⟨hw, hwi⟩, hwp⟩, fun h0 => ha0 (by rw [← hpγ, h0]; rfl)⟩ (cut_ci M k (hW f hf)) (onCls_cut _ f)
  have hw2i : cut (i : ℤ) w2 = 0 := hw2.2
  exact ⟨f - w2, sub_mem hfQ hw2.1, by rw [map_sub, hw2e, sub_self], by rw [map_sub, hw2i, sub_zero]⟩

end ArtinGaloisProofs.a5e_indep
