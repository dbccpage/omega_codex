import Mathlib
import Gln.AnabelianGeometry.Foundations.Assembly.KummerClasses.Gluing
import Gln.AnabelianGeometry.Foundations.GaloisCohomology.KummerNorm.FixedElements
import Gln.AnabelianGeometry.Foundations.GaloisCohomology.KummerNorm.CosetRepresentatives
import Gln.AnabelianGeometry.Foundations.GaloisCohomology.KummerNorm.KummerCharacter
import Gln.AnabelianGeometry.Foundations.GaloisCohomology.KummerNorm.Transfer

noncomputable section

namespace PadicSections
namespace G
namespace KummerReductionSourceData

open HE

theorem conclusionNormDescent_proof : ConclusionNormDescent := by
  intro p hp F _ _ _ c hc ka K' _ _ _ _ _ hK th j hI K'' hfd hC
  obtain ⟨j', N, f, hj', hN, hf0, hfmem, hrel⟩ := hC
  have hcomm := hI.2.2.2.1
  have hjc := hI.2.1
  have : CharP K' p := charP_of_injective_algebraMap (algebraMap F K').injective p
  have hfin := finite_constantsFixingSubgroup_quotient (p := p) K''
  obtain ⟨m, t, hm, ht, hperm⟩ := exists_coset_representatives_perm (constantsFixingSubgroup (K := K') p) (geometricFixingSubgroup₂ (p := p) K'')
  have hHf : ∀ {h : GK K'}, h ∈ geometricFixingSubgroup₂ (p := p) K'' → h f = f :=
    fun hh => geometricFixingSubgroup₂_fix K'' hh hfmem
  have htf : ∀ i, t i f ≠ 0 := fun i => (map_ne_zero_iff _ (t i).injective).2 hf0
  have hf'0 : (∏ i, t i f) ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => htf i
  have hf'fix : ∀ g : GK K', (∀ x ∈ kSet (K := K') p, g x = x) →
      g (∏ i, t i f) = ∏ i, t i f := by
    intro g hg
    obtain ⟨σ, hσ⟩ := hperm g hg
    have key : ∀ i, g (t i f) = t (σ i) f := by
      intro i
      rw [← AlgEquiv.mul_apply, ← mul_inv_mul_mul_cancel_left (t (σ i)) g (t i), AlgEquiv.mul_apply,
        hHf (hσ i)]
    rw [map_prod, Finset.prod_congr rfl (fun i _ => key i), Equiv.prod_comp σ (fun i => t i f)]
  obtain ⟨e, he⟩ := pow_mem_of_fixed_by_constantsFixing hp hf'fix
  refine ⟨j', N * m * p ^ e, (∏ i, t i f) ^ (p ^ e), hj', ?_, pow_ne_zero _ hf'0, he, ?_⟩
  · exact Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (Nat.mul_ne_zero (by omega) (by omega))
      (pow_ne_zero _ hp.ne_zero))
  intro n hn y hy W hW g hg
  have hgS : g ∈ constantsFixingSubgroup (K := K') p := mem_barPart_iff.1 hg
  obtain ⟨σ, hσ⟩ := hperm g hgS
  have hn0 : n ≠ 0 := by rintro rfl; exact hn (dvd_zero p)
  obtain ⟨w, hw⟩ := IsAlgClosed.exists_pow_nat_eq f (Nat.pos_of_ne_zero hn0)
  have hw'n : (∏ i, t i w) ^ n = ∏ i, t i f := by
    rw [← Finset.prod_pow]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← map_pow, hw]
  have hw'0 : (∏ i, t i w) ≠ 0 := fun h => hf'0 (by rw [← hw'n, h, zero_pow hn0])
  have hq0 : (∏ i, t i w) ^ p ^ e ≠ 0 := pow_ne_zero _ hw'0
  have hζ : (W / (∏ i, t i w) ^ p ^ e) ^ n = 1 := by
    rw [div_pow, hW, ← pow_mul, mul_comm, pow_mul, hw'n, div_self (pow_ne_zero _ hf'0)]
  have hζk := rootOfUnity_mem_constants₃ hp hn hζ
  have hζ0 : W / (∏ i, t i w) ^ p ^ e ≠ 0 := by
    intro h0; rw [h0, zero_pow hn0] at hζ; exact zero_ne_one hζ
  have hgW : g W / W = (g (∏ i, t i w) / ∏ i, t i w) ^ p ^ e := by
    rw [← div_mul_cancel₀ W hq0, map_mul, hgS _ hζk, map_pow, mul_div_mul_left _ _ hζ0, div_pow]
  have hψ := normDescent_psi hp hn hw hf0 t σ g ht (fun i => hHf (hσ i))
  have hq : g (∏ i, t i w) / ∏ i, t i w =
      ∏ i, (((t (σ i))⁻¹ * g * t i) w / w) := by
    rw [hψ, mul_div_cancel_right₀ _ hw'0]
  have hrel_i : ∀ i, j' (actionRatioClosure th y ((t (σ i))⁻¹ * g * t i)) ^ N =
      ((t (σ i))⁻¹ * g * t i) w / w := fun i =>
    hrel n hn y hy w hw _ (mem_barPart_iff.2 (hσ i).1) (hσ i).2
  have hchi := kummerCharacter_transfer_prod th hp hjc hcomm hn hy t σ hgS ht
  have hmem : ∀ i ∈ (Finset.univ : Finset (Fin m)),
      actionRatioClosure th y ((t (σ i))⁻¹ * g * t i) ∈ kSet (K := RatFunc F) p :=
    fun i _ => actionRatioClosure_mem th hp hn hy _
  change j' (actionRatioClosure th y g) ^ (N * m * p ^ e) = _
  rw [hgW, hq, ← (Finset.prod_congr rfl (fun i (_ : i ∈ Finset.univ) => hrel_i i)),
    Finset.prod_pow, ← constIso_map_prod hj' Finset.univ _ hmem, hchi,
    constIso_map_pow hj' (actionRatioClosure_mem th hp hn hy g) m, ← pow_mul, ← pow_mul]
  ring_nf

end KummerReductionSourceData
end G
end PadicSections
