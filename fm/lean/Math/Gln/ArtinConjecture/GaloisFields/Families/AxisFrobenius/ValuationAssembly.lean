import Gln.ArtinConjecture.GaloisFields.Families.AxisFrobenius.FrobeniusPowerStatements
import Gln.ArtinConjecture.GaloisFields.Families.AxisValues.PairValuation
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Polynomial
open scoped Classical Pointwise
noncomputable section
namespace ArtinGaloisProofs.FrobeniusPowerAction
open ArtinGalois.Fam ArtinGalois.Fam.InertHeckePolyShape ArtinGalois.Fam.BlockValuations ArtinGalois.Fam.FrobeniusPowerValuation ArtinGaloisProofs.FrobeniusPowerValuation
open DworkFamily.St (Fld Qb Zb Ql AbsGaloisRat Gal IsFrob)

theorem characterValuation_of_frobeniusPower (h1 : FrobPow2) (h2 : HeckeFrob) (h3 : PrimesApart) (h4 : OrdAt2) : CharacterValuationAtAlmostAllPlaces := by
  unfold CharacterValuationAtAlmostAllPlaces
  intro _ hIns hWt B D A c hH hO hS hF0 hV η τ0 E hAri hSh hE hVIn
  obtain ⟨σ, hσ⟩ := h2 hIns hWt B D A c hH hO hS hF0 hV η τ0 hAri hSh
  obtain ⟨S, hS0, hS4⟩ := h4 B.p σ E hE (D.kF ⊔ A.M) (ArtinGaloisProofs.InertiaFiniteIndex.fd_G A) A.c0
  have hN0 : B.p * ∏ l ∈ S, l ≠ 0 :=
    mul_ne_zero B.fp.out.ne_zero (Finset.prod_ne_zero_iff.2 fun l hl h => hS0 (h ▸ hl))
  filter_upwards [h1 B D A, h3 B D A, eventually_natCast_notMem_asIdeal (K := D.K) _ hN0] with w hw1 hw3 hwN
  intro P f hP hf hω bl i hinj
  obtain ⟨d, hd, hφ⟩ := hw1 P f hP hf hω bl hinj
  obtain ⟨hpr1, hpr2⟩ := hw3 P f hP hf hω bl hinj
  have hPN : ((B.p * ∏ l ∈ S, l : ℕ) : Zb) ∉ P := by
    intro h; apply hwN
    rw [← hP.2, Ideal.under_def, Ideal.mem_comap, map_natCast]; exact h
  have hPp : (B.p : Zb) ∉ P := natCast_notMem_of_dvd (dvd_mul_right _ _) hPN
  have hQm : ∀ j, ((A.t j)⁻¹ • P).IsMaximal := fun j => smul_max hP.1 _
  have hQN : ∀ j, ((B.p * ∏ l ∈ S, l : ℕ) : Zb) ∉ (A.t j)⁻¹ • P := fun j => natCast_notMem_smul₂ hPN _
  have hQp : ∀ j, (B.p : Zb) ∉ (A.t j)⁻¹ • P := fun j => natCast_notMem_of_dvd (dvd_mul_right _ _) (hQN j)
  have hQS : ∀ j, ∀ l ∈ S, (l : Zb) ∉ (A.t j)⁻¹ • P := fun j l hl =>
    natCast_notMem_of_dvd (dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ hl) _) (hQN j)
  obtain ⟨L, v, hEL, hkL, hv, hval⟩ := hS4 ((A.t (bl.x i))⁻¹ • P) (hQm _) (hQS _)
  have key : ∀ k, ∃ e : ℤ, (e = 1 ∨ e = -1) ∧
      v (η (A.xi ((A.t (bl.x k))⁻¹ * f ^ (-2 : ℤ) * A.t (bl.x k))) : Ql B.p) =
        -(d * e) * (if ((A.t (bl.x k))⁻¹ • P).under (𝓞 (CompositumField₂ A)) = ((A.t (bl.x i))⁻¹ • P).under (𝓞 (CompositumField₂ A))
          then 1 else 0) +
        d * e * (if ((A.t (bl.x k))⁻¹ • P).under (𝓞 (CompositumField₂ A)) = (A.c0⁻¹ • (A.t (bl.x i))⁻¹ • P).under (𝓞 (CompositumField₂ A))
          then 1 else 0) := by
    intro k
    obtain ⟨φ, hφF, hxi⟩ := hφ k
    obtain ⟨h, α, ζ, e, hh, hα0, hspan, hζ, he, heq⟩ := hσ _ (hQm (bl.x k)) (hQp _) φ hφF
    obtain ⟨hva, hvc⟩ := hval α h _ (hQm (bl.x k)) hspan
    have hmem : (A.t (bl.x k))⁻¹ * f ^ (-2 : ℤ) * A.t (bl.x k) ∈ Gal (D.kF ⊔ A.M) := by
      have := mul_mem (bl.hxy k) (bl.hyx k)
      convert this using 1; group
    have hxE := (hVIn.2 P f (-2) (bl.x k) hP.1 hPp hf hmem).2
    have hα1 : ((α : CompositumField₂ A) : Qb) ≠ 0 := by
      intro h0; apply hα0
      have : (α : CompositumField₂ A) = 0 := by exact_mod_cast h0
      exact_mod_cast this
    have ha0 : σ ((α : CompositumField₂ A) : Qb) ≠ 0 := (map_ne_zero σ).2 hα1
    have hb0 : σ (A.c0 ((α : CompositumField₂ A) : Qb)) ≠ 0 := (map_ne_zero σ).2 ((map_ne_zero A.c0).2 hα1)
    have hxy : (η (A.xi ((A.t (bl.x k))⁻¹ * f ^ (-2 : ℤ) * A.t (bl.x k))) : Ql B.p) =
        (η (A.xi φ) : Ql B.p) ^ (-(d : ℤ)) := by
      rw [hxi, map_zpow, Units.val_zpow_eq_zpow_val]
    have st := step L v hv hh (hEL hxE) (Units.ne_zero _) (hkL α).1 ha0 (hkL α).2 hb0 hζ hxy heq
    refine ⟨e, he, ?_⟩
    have hh' : (h : ℤ) ≠ 0 := by exact_mod_cast hh.ne'
    apply mul_left_cancel₀ hh'
    rw [st, hva, hvc]
    split_ifs <;> ring
  refine ⟨v, fun a ha b hb => hv a (hEL ha) b (hEL hb), ?_, fun k hk => ?_⟩
  · have hdZ : Odd (d : ℤ) := (Int.odd_coe_nat d).2 hd
    have n1 : ¬ ((A.t (bl.x i))⁻¹ • P).under (𝓞 (CompositumField₂ A)) = (A.c0⁻¹ • (A.t (bl.x i))⁻¹ • P).under (𝓞 (CompositumField₂ A)) :=
      fun h => hpr2 i i h.symm
    obtain ⟨e, he, hv'⟩ := key i
    rw [hv']
    simp only [n1, ↓reduceIte]
    rcases he with rfl | rfl
    · simpa using hdZ
    · simpa using hdZ
  · have n1 : ¬ ((A.t (bl.x i))⁻¹ • P).under (𝓞 (CompositumField₂ A)) = (A.c0⁻¹ • (A.t (bl.x i))⁻¹ • P).under (𝓞 (CompositumField₂ A)) :=
      fun h => hpr2 i i h.symm
    have n2 : ¬ ((A.t (bl.x k))⁻¹ • P).under (𝓞 (CompositumField₂ A)) = ((A.t (bl.x i))⁻¹ • P).under (𝓞 (CompositumField₂ A)) :=
      hpr1 k i hk
    have n3 : ¬ ((A.t (bl.x k))⁻¹ • P).under (𝓞 (CompositumField₂ A)) = (A.c0⁻¹ • (A.t (bl.x i))⁻¹ • P).under (𝓞 (CompositumField₂ A)) :=
      fun h => hpr2 i k h.symm
    obtain ⟨e, he, hv'⟩ := key k
    obtain ⟨e', he', hv''⟩ := key i
    rw [hv', hv'']
    simp only [n1, n2, n3, ↓reduceIte]
    have := hd.pos
    rcases he' with rfl | rfl
    · simp; omega
    · simp; omega


end ArtinGaloisProofs.FrobeniusPowerAction
