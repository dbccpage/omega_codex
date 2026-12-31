import Mathlib
import Gln.ArtinConjecture.GaloisFields.Families.FrobeniusRoots.Defs

set_option autoImplicit false

open scoped Classical NumberField Polynomial
open Polynomial CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing ArtinGalois.Loc ArtinGalois.Lift ArtinGalois.Newton ArtinGalois.Data ArtinGalois.B8 ArtinGalois.BImp ArtinGalois.BNodes
noncomputable section
namespace ArtinGaloisProofs.FrobeniusEigenvalueRoots₂
open ArtinGaloisProofs.TameLinkPieces

theorem prod_roots {p : ℕ} [Fact p.Prime] {n : ℕ} (M : Matrix (Fin n) (Fin n) (AutomorphyLiftingStatement.Ql p)) :
    (M.charpoly.roots.map fun z => X - C z).prod = M.charpoly :=
  prod_multiset_X_sub_C_of_monic_of_roots_card_eq M.charpoly_monic IsAlgClosed.card_roots_eq_natDegree

theorem map_prod_iota {p : ℕ} [Fact p.Prime] (ι : AutomorphyLiftingStatement.Ql p ≃+* ℂ) (a : Multiset ℂ) :
    ((a.map fun z => X - C z).prod).map ι.symm.toRingHom = ((a.map ι.symm).map fun z => X - C z).prod := by
  rw [Polynomial.map_multiset_prod, Multiset.map_map, Multiset.map_map]
  congr 1
  refine Multiset.map_congr rfl fun z _ => ?_
  simp

set_option maxHeartbeats 800000 in
theorem rootsStep_of_pieces (hE : EigPow) (hI : PrincipalUnitPowInjective) (hU : UnitAt) (hR : R1Facts) (hY : RootsAtY)
    (hF : FrobUp) (hT : TemperedFrobeniusEigenvaluesNormOne) : RootsStep := by
  intro p _ d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 S x₀ x₁ r₀ r₁ hAt hTe ιt Gm K0 _ hQ hSol T1 Sr _ _ _ _ sT sO u o t H1
    hF2 y hy hyp
  have hFr := hF p d1 d2 d3 d4 d5 d6 d7 d8 d9 K0 hQ hSol
  obtain ⟨Sm, hSm⟩ := hF2.2.2.2.2.2.2 y hy
  have core : ∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∉ P → ∀ a : Multiset ℂ,
      (H1 P).map y = ((a.map fun z => X - C z).prod).map d3.ι.symm.toRingHom →
      ∀ f : ℕ, DworkFamily.St.qN (K0 ⊔ d2.k ⊔ d9.F ⊔ d6.Mt) P = DworkFamily.St.qN (K0 ⊔ d2.k ⊔ d9.F) P ^ f →
        ∀ g, DworkFamily.St.IsFrob (K0 ⊔ d2.k ⊔ d9.F ⊔ d6.Mt) P g →
          (LocalLiftingRing.push (toPadicAlgClosure S.E) r₁ g⁻¹).val.charpoly.roots = (a.map d3.ι.symm).map (· ^ f) := by
    intro P hP hp a ha f hf g hg
    obtain ⟨f1, f2, h1, h2, hp2, -, hq, -, hup⟩ := hFr P hP hp
    have hff : f = f1 := Nat.pow_right_injective hq (hf.symm.trans h1)
    subst hff
    have hroots : ((H1 P).map y).roots = a.map d3.ι.symm := by
      rw [ha, map_prod_iota, roots_multiset_prod_X_sub_C]
    obtain ⟨n, M, hM1, hM2⟩ := hyp P hP hp (f * f2) (by rw [h2, h1, ← pow_mul]) (g ^ f2) (hup g hg)
    have hgG : g ∈ DworkFamily.St.Gal (K0 ⊔ d2.k ⊔ d9.F ⊔ d6.Mt) := hg.1
    obtain ⟨hmul, hprin⟩ := hR p d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 S x₀ x₁ r₀ r₁ hAt K0 hQ hSol g hgG
    have eB : (LocalLiftingRing.push (toPadicAlgClosure S.E) r₁ g⁻¹).val.charpoly.roots.map (· ^ f2) =
        ((a.map d3.ι.symm).map (· ^ f)).map (· ^ f2) := by
      rw [← hE p _ (LocalLiftingRing.push (toPadicAlgClosure S.E) r₁ g⁻¹).val f2, ← hmul f2, ← hM2, hE p n M (f * f2), hM1, hroots]
      simp only [Multiset.map_map, Function.comp_def, pow_mul]
    refine hI p _ _ f2 hp2 hprin ?_ eB
    intro z hz
    obtain ⟨w, hw, rfl⟩ := Multiset.mem_map.1 hz
    exact hY p d1 d2 d3 d4 d5 d6 d7 d8 d9 S.E Gm K0 hQ hSol T1 Sr sT sO u o t H1 hF2 y hy P hP hp f h1 w
      (by rw [hroots]; exact hw)
  have plOf : ∀ P : Ideal Zb, P.IsMaximal →
      ∃ v : RamanujanSelberg.Pl ↥(K0 ⊔ d2.k ⊔ d9.F), v.asIdeal = P.under (𝓞 ↥(K0 ⊔ d2.k ⊔ d9.F)) := by
    intro P hP
    have hm : (P.under (𝓞 ↥(K0 ⊔ d2.k ⊔ d9.F))).IsMaximal := Ideal.IsMaximal.under _ P
    exact ⟨⟨_, hm.isPrime, Ring.ne_bot_of_isMaximal_of_not_isField hm (NumberField.RingOfIntegers.not_isField _)⟩, rfl⟩
  obtain ⟨P₀, hP₀, hp₀, hT₀⟩ := hT p d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 S x₀ x₁ r₀ r₁ hAt hTe K0 hQ hSol
  obtain ⟨v₀, hv₀⟩ := plOf P₀ hP₀
  obtain ⟨a₀, hsat₀, hH₀⟩ := hSm P₀ v₀ hP₀ hp₀ hv₀
  obtain ⟨f1, f2, h1, -, -, hf1, -, ⟨g₀, hg₀⟩, -⟩ := hFr P₀ hP₀ hp₀
  have hc := core P₀ hP₀ hp₀ a₀ hH₀ f1 h1 g₀ hg₀
  have habs : ∀ z ∈ a₀, ‖z‖ = 1 := by
    intro z hz
    have hm : (d3.ι.symm z) ^ f1 ∈ (LocalLiftingRing.push (toPadicAlgClosure S.E) r₁ g₀⁻¹).val.charpoly.roots := by
      rw [hc]; exact Multiset.mem_map_of_mem _ (Multiset.mem_map_of_mem _ hz)
    have h := hT₀ g₀ hg₀ _ hm
    rw [map_pow, RingEquiv.apply_symm_apply, norm_pow] at h
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg z) hf1.ne').1 h
  obtain ⟨hUn, hSph⟩ := hU _ Sm v₀ a₀ hsat₀ habs
  refine ⟨Sm, hSph, hUn, fun P hP hp => ?_⟩
  obtain ⟨v, hv⟩ := plOf P hP
  obtain ⟨a, hsat, hH⟩ := hSm P v hP hp hv
  refine ⟨a, fun w hw => ?_, fun f hf g hg => ?_⟩
  · have : w = v := IsDedekindDomain.HeightOneSpectrum.ext (hw.trans hv.symm)
    rw [this]; exact hsat
  · rw [← prod_roots (LocalLiftingRing.push (toPadicAlgClosure S.E) r₁ g⁻¹).val, core P hP hp a hH f hf g hg, map_prod_iota]
    congr 1
    simp [Multiset.map_map, map_pow]

end ArtinGaloisProofs.FrobeniusEigenvalueRoots₂
