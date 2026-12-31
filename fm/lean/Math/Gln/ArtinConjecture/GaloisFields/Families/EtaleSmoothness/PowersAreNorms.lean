import Gln.ArtinConjecture.GaloisFields.Families.EtaleSmoothness.PlaceAbove
import Gln.ArtinConjecture.GaloisFields.Families.DatumTransport.NormUniqueness
set_option autoImplicit false
set_option linter.style.haveILetI false
open NumberField IsDedekindDomain
noncomputable section
namespace ArtinGaloisProofs.rk_l2
open ArtinGalois.Fam (WeightGroup Dg atv)

variable {B : ArtinGalois.Fam.Base} {D D' : ArtinGalois.Fam.Datum B}

set_option maxHeartbeats 800000 in
theorem exists_pow_mem_range_norm (L : ArtinGalois.Fam.DatumLiesOver D D') : ∃ N : ℕ, N ≠ 0 ∧ ∀ w : WeightGroup D, ∃ g', L.ν g' = (w ^ N, 1) := by
  classical
  choose v' e he hdeg hx using fun v : D.P => partner L v
  let N : ℕ := ∏ v : D.P, (e v).deg
  have hN : N ≠ 0 := Finset.prod_ne_zero_iff.2 fun v _ => hdeg v
  refine ⟨N, hN, ?_⟩
  have ha : ∀ v (y : (v.1.adicCompletionIntegers D.F)ˣ),
      ((QuotientGroup.mk (atv v (y ^ (e v).deg)) : WeightGroup D), (1 : Dg D)) ∈ L.ν.range := by
    intro v y
    obtain ⟨x', hx'⟩ := hx v y
    exact ⟨_, L.νW (v' v) v (e v) (he v) x' (y ^ (e v).deg) hx'⟩
  have hb : ∀ v (y : (v.1.adicCompletionIntegers D.F)ˣ),
      MonoidHom.inl (WeightGroup D) (Dg D) ((QuotientGroup.mk (atv v y) : WeightGroup D) ^ N) ∈ L.ν.range := by
    intro v y
    obtain ⟨c, hc⟩ : (e v).deg ∣ N := Finset.dvd_prod_of_mem _ (Finset.mem_univ v)
    have : ((QuotientGroup.mk (atv v y) : WeightGroup D) ^ N) = QuotientGroup.mk (atv v ((y ^ c) ^ (e v).deg)) := by
      rw [← pow_mul, mul_comm, ← hc]
      unfold atv
      rw [Pi.mulSingle_pow, QuotientGroup.mk_pow]
    rw [MonoidHom.inl_apply, this]
    exact ha v _
  intro w
  obtain ⟨u, rfl⟩ := QuotientGroup.mk_surjective w
  have hu : u = ∏ v : D.P, atv v (u v) := (Finset.univ_prod_mulSingle u).symm
  have : MonoidHom.inl (WeightGroup D) (Dg D) ((QuotientGroup.mk u : WeightGroup D) ^ N) ∈ L.ν.range := by
    rw [hu, QuotientGroup.mk_prod, ← Finset.prod_pow, map_prod]
    exact Subgroup.prod_mem _ fun v _ => hb v (u v)
  obtain ⟨g', hg'⟩ := this
  exact ⟨g', hg'⟩

end ArtinGaloisProofs.rk_l2
