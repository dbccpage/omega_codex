import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.AffineTower.ArtinSystemsStatement
import Gln.AnabelianGeometry.Foundations.Curves.ConverseTheorem.Main
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.AffineTower.GaloisStabilizerFixedField
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.ProSigmaTower.FrobeniusPower
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.ConverseFromCharacters.OpenSubgroups

noncomputable section

namespace PadicSections
namespace G
namespace ArtinFrobeniusInertia

open B HR SecGH ConstantCurveSections SecGh RepresentationTraceConjugacy ProfiniteSystemConjugacy GeometricGaloisSubgroup Cap CapF

variable {K : Type} [Field K] {p : ℕ}

theorem inert_of_fr {g g' : HE.GK K} {u : ValuationSubring (HE.Cl K)} {m : ℕ} (hg : HE.Fr p g u m)
    (hg' : HE.Fr p g' u m) : HE.InertAt (g⁻¹ * g') u := by
  have hinv : ∀ a, g⁻¹ a ∈ u ↔ a ∈ u := fun a => by
    rw [← hg.2.1 (g⁻¹ a), AlgEquiv.aut_inv, AlgEquiv.apply_symm_apply]
  have hmem : ∀ a, (g⁻¹ * g') a ∈ u ↔ a ∈ u := fun a => by
    rw [AlgEquiv.mul_apply, hinv, hg'.2.1]
  refine ⟨hmem, fun a ha => ?_⟩
  set b := (g⁻¹ * g') a - a with hbdef
  have hbu : b ∈ u := u.sub_mem ((hmem a).2 ha) ha
  have hgb : u.valuation (g b) < 1 := by
    have e : g b = (g' a - a ^ (p ^ m)) - (g a - a ^ (p ^ m)) := by
      rw [hbdef, map_sub, AlgEquiv.mul_apply, AlgEquiv.aut_inv, AlgEquiv.apply_symm_apply]
      ring
    rw [e]
    exact lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt (hg'.2.2 a ha) (hg.2.2 a ha))
  by_contra hlt
  have hb1 : u.valuation b = 1 := le_antisymm ((u.valuation_le_one_iff b).2 hbu) (not_lt.1 hlt)
  have hb0 : b ≠ 0 := by
    intro h
    rw [h, map_zero] at hb1
    exact zero_ne_one hb1
  have hbinv : b⁻¹ ∈ u := (u.valuation_le_one_iff _).1 (by rw [map_inv₀, hb1, inv_one])
  have hgbinv : u.valuation (g b⁻¹) ≤ 1 := (u.valuation_le_one_iff _).2 ((hg.2.1 _).2 hbinv)
  have h1 : u.valuation (g b) * u.valuation (g b⁻¹) = 1 := by
    rw [← map_mul, ← map_mul, mul_inv_cancel₀ hb0, map_one, map_one]
  have h2 : u.valuation (g b) * u.valuation (g b⁻¹) < 1 :=
    (mul_le_of_le_one_right' hgbinv).trans_lt hgb
  rw [h1] at h2
  exact lt_irrefl _ h2

end ArtinFrobeniusInertia

open B HR SecGH ConstantCurveSections SecGh RepresentationTraceConjugacy ProfiniteSystemConjugacy GeometricGaloisSubgroup Cap CapF ArtinFrobeniusInertia

theorem artin_system_of_open_map : ArtinSystemOfOpenMap := by
  intro p l g ka K _ _ _ _ _ L A _ _ _ _ L0 _ _ _ _ n S T hS hn hRt om F0 S0 hO
  have : Fact p.Prime := ⟨hS.pPrime⟩
  have : CharP K p := charP_of_injective_algebraMap (algebraMap ka K).injective p
  have : CharP (HE.Cl K) p := charP_of_injective_algebraMap (algebraMap K (HE.Cl K)).injective p
  have := hS.gal
  have := hS.gal0
  obtain ⟨hcont, hLf, hF0, hF0o, -, hin⟩ := hO
  have hkey : ∀ u ∈ GenusZeroPrimeToP.closurePlacesOffSet S0, ∀ (g g' : HE.GK K) (m : ℕ), HE.Fr p g u m → HE.Fr p g' u m →
      om g = om g' := by
    intro u hu g g' m hg hg'
    have h1 := hin u hu _ (inert_of_fr hg hg')
    rw [map_mul, map_inv] at h1
    exact (inv_mul_eq_one.1 h1)
  have hconj : ∀ u ∈ GenusZeroPrimeToP.closurePlacesOffSet S0, ∀ (g : HE.GK K) (m : ℕ) (x : TowerAutomorphismGroup L0 T), HE.Fr p g u m →
      x ∈ Add.EOf p om u m → IsConjBySubgroup (ConstantFixingSubgroup₂ (K := K) (p := p) L0 T) (om g) x := by
    rintro u hu g m x hg ⟨g', hg', f, hf, rfl⟩
    exact ⟨f, hf, by rw [hkey u hu g g' m hg hg']⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro u hu g m hg
    refine ⟨⟨om g, g, hg, 1, Subgroup.one_mem _, by simp⟩, fun x hx => ?_⟩
    obtain ⟨f, hf, rfl⟩ := hconj u hu g m x hg hx
    have hfi : f⁻¹ ∈ ConstantFixingSubgroup₂ (K := K) (p := p) L0 T := Subgroup.inv_mem _ hf
    exact CapConvA.lf_mul_right (CapConvA.lf_mul_left (hLf g) hf) hfi
  · rintro u hu m a x ha ⟨g, hg, f, hf, rfl⟩
    refine ⟨g ^ a, ?_, f, hf, ?_⟩
    · have := ProSigmaTower.FrobeniusPowerAtPlace.fr_pow p g u m a hg ha
      rwa [mul_comm] at this
    · rw [map_pow, conj_pow]
  · rintro u hu m x ⟨g, hg, f, hf, rfl⟩ ga s hga
    refine ⟨s * g * s⁻¹, FrobeniusConjugationOpen.fr_conj hg s, ga * f * (om s)⁻¹, ?_, ?_⟩
    · intro c0
      have hc1 : (s⁻¹ : HE.GK K) (c0 : HE.Cl K) ∈ kF (K := K) p := CapConvA.kF_mem_map_galois s⁻¹ c0.2
      have e1 := hLf s⁻¹ c0 ⟨_, hc1⟩ rfl
      rw [map_inv] at e1
      show ga (f ((om s)⁻¹ (constantsToIntermediateField (K := K) (p := p) T c0))) = _
      rw [e1, hf]
      apply hga
      show (c0 : HE.Cl K) = s ((s⁻¹ : HE.GK K) (c0 : HE.Cl K))
      rw [AlgEquiv.aut_inv, AlgEquiv.apply_symm_apply]
    · rw [map_mul, map_mul, map_inv]
      group
  · have hF0F : F0 ≤ ConstantFixingSubgroup₂ (K := K) (p := p) L0 T := by
      intro z hz
      obtain ⟨g, hg, rfl⟩ := hF0 hz
      intro c
      refine hLf g c c ?_
      have hle : kF (K := K) p ≤ RingHom.eqLocusField (g : HE.Cl K →+* HE.Cl K) (RingHom.id _) :=
        Subfield.closure_le.2 (fun x hx => hg x hx)
      exact (hle c.2).symm
    obtain ⟨Φ, hΦf, -, hΦ⟩ := GaloisStabilizerFixedFiniteLayer.finE (K := K) (p := p) T F0 hF0o 1
    have := hΦf
    obtain ⟨F1, h1, h2, h3, h4⟩ := CapConvD.exists_F0 (K := K) (p := p) hS.gen F0 Φ
      (fun t ht => hΦ t (fun h hh _ => ht h hh))
    refine ⟨F1, ConverseTheoremConjugation.artin_of_continuous_lift om hcont hLf F1 h1 h2 h3
      (fun U hU hU' => h4 U hU (hF0.trans hU')) _ ?_⟩
    rintro ⟨g0, x⟩ ⟨u, hu, m, hg0, hx⟩
    exact hconj u hu g0 m x hg0 hx

end G
end PadicSections
