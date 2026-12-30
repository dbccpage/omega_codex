import Gln.ArtinConjecture.GaloisFields.Statements.AuxiliaryFamily.ClassicalForms
import Gln.ArtinConjecture.GaloisFields.Families.ClassicalForms.InfinitesimalCharacter
set_option autoImplicit false
open NumberField Filter
noncomputable section
namespace ArtinGaloisProofs.FiniteOrderCharacterForm

theorem spherical_of_mem_space {F : Type} [Field F] [NumberField F] {n : ℕ} {φ ψ : RamanujanSelberg.G F n → ℂ}
    (h : ψ ∈ ArtinGalois.Aut.SatakeSpan φ) (h0 : ψ ≠ 0) : ArtinGalois.Aut.Sph φ := by
  by_contra hs
  apply h0
  have hle : ArtinGalois.Aut.SatakeSpan φ ≤ ⊥ := Submodule.span_le.2 fun x hx => absurd hx.1 hs
  exact (Submodule.mem_bot ℂ).1 (hle h)

theorem basic_weights_val (b κ N : ℕ) (hκ : 2 ≤ κ) :
    (Finset.univ.image fun i : Fin N => (κ : ℤ) * ((b : ℤ) - i.val)).val.map
      (fun k : ℤ => (k : ℂ) - ((0 : ℝ) : ℂ)) = ArtinGaloisProofs.BasicWeightAtInfinity.bw b κ N := by
  have hinj : Function.Injective fun i : Fin N => (κ : ℤ) * ((b : ℤ) - i.val) := by
    intro i j h
    have hk : (κ : ℤ) ≠ 0 := by omega
    have := mul_left_cancel₀ hk h
    exact Fin.ext (by omega)
  rw [Finset.image_val, Multiset.Nodup.dedup (Multiset.Nodup.map hinj Finset.univ.nodup), Multiset.map_map]
  unfold ArtinGaloisProofs.BasicWeightAtInfinity.bw
  refine Multiset.map_congr rfl fun i _ => ?_
  simp

end ArtinGaloisProofs.FiniteOrderCharacterForm

theorem ArtinGalois.ZZ1.formExN_holds : ArtinGalois.ZZ1.FormExN := by
  unfold ArtinGalois.ZZ1.FormExN ArtinGalois.ZZ1.FormEx
  intro hFIn hM J D n χ φ hF hfo
  have hm := hM J D χ hfo
  have hn : 0 < D.N := J.fp.out.pos
  obtain ⟨ψ0, hψ0, hne, -⟩ := hF.2.2.2.2.1
  have hs : ArtinGalois.Aut.Sph φ := ArtinGaloisProofs.FiniteOrderCharacterForm.spherical_of_mem_space hψ0 hne
  obtain ⟨P, hU, hL⟩ := RamanujanSelberg.down D.K ⟨D.N, hn, φ, hF.1⟩
  obtain ⟨ψ, hc, hsat, hinf, -⟩ := ArtinGaloisProofs.CuspFormFixedVector.good_vec P hn hU
  have hloc : ∀ v a, RamanujanSelberg.Sat v φ a → RamanujanSelberg.Sat v ψ a := fun v a ha => by
    obtain ⟨h1, h2⟩ := (RamanujanSelberg.linkedFormLocalComparison_holds RamanujanSelberg.hkL RamanujanSelberg.satakeLocalComponentProperties_holds _ _ φ P v hL).1 a ha
    exact h2 ▸ hsat v h1
  have hodd : Odd D.N := ⟨J.b, J.hp⟩
  let wts : (D.K →+* ℂ) → Finset ℤ := fun _ => Finset.univ.image fun i : Fin D.N => (J.κ : ℤ) * ((J.b : ℤ) - i.val)
  have hI : ∀ σ : D.K →+* ℂ, RamanujanSelberg.HasInfinitesimalCharacter σ ψ ((wts σ).val.map fun k : ℤ => (k : ℂ) - ((0 : ℝ) : ℂ)) := fun σ => by
    have h := hinf σ
    rw [ArtinGaloisProofs.BasicWeightAtInfinity.infinitesimalCharacter_eq_basicWeight hFIn.2.1 χ hm n hF hs P hU hL σ] at h
    rw [ArtinGaloisProofs.FiniteOrderCharacterForm.basic_weights_val J.b J.κ D.N J.hκ]
    exact h
  exact ⟨⟨D.K, ⟨D.N, hn, φ, hF.1⟩, 0, hodd, hs, wts, fun σ => ⟨ψ, hc, Eventually.of_forall hloc, hI σ⟩⟩,
    hn, hF.1, hodd, hs, wts, _, rfl⟩
