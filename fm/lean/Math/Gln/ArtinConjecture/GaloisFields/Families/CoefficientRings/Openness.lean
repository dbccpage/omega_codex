import Gln.ArtinConjecture.GaloisFields.Statements.FreeQuotients.RetractData
import Gln.ArtinConjecture.GaloisFields.Families.CoefficientRings.GroupRingAugmentation
import Gln.ArtinConjecture.GaloisFields.Families.InverseLimits.KrullIntersection
import Gln.ArtinConjecture.GaloisFields.Families.Bases.WeightGroup
set_option autoImplicit false
set_option maxHeartbeats 800000
open ArtinGalois.Fam
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.UnipotentKernelOpen

theorem unip {R : Type*} [CommRing R] {p : ℕ} (hp : p.Prime) (hn : IsNilpotent (p : R)) {y : R} {j : ℕ}
    (hy : y ^ p ^ j = 1) : IsNilpotent (y - 1) := by
  obtain ⟨r, hr⟩ := exists_add_pow_prime_pow_eq hp (y - 1) 1 j
  rw [sub_add_cancel, hy, one_pow] at hr
  have e : (y - 1) ^ p ^ j = -((p : R) * (y - 1) * 1 * r) := by linear_combination -hr
  refine IsNilpotent.of_pow (m := p ^ j) ?_
  rw [e, mul_one, mul_assoc]
  exact ((Commute.all _ _).isNilpotent_mul_right hn).neg

theorem unip_rad {R : Type*} [CommRing R] {p : ℕ} (hp : p.Prime) {I : Ideal R} {k : ℕ} (hk : (p : R) ^ k ∈ I)
    {y : R} {j : ℕ} (hy : y ^ p ^ j - 1 ∈ I) : y - 1 ∈ I.radical := by
  have hn : IsNilpotent (p : R ⧸ I) := ⟨k, by
    rw [← map_natCast (Ideal.Quotient.mk I), ← map_pow]; exact Ideal.Quotient.eq_zero_iff_mem.2 hk⟩
  have hy' : (Ideal.Quotient.mk I y) ^ p ^ j = 1 := by
    rw [← map_pow, ← map_one (Ideal.Quotient.mk I)]; exact Ideal.Quotient.eq.2 hy
  obtain ⟨N, hN⟩ := unip hp hn hy'
  exact ⟨N, Ideal.Quotient.eq_zero_iff_mem.1 (by rw [map_pow, map_sub, map_one, hN])⟩

theorem ker_le {S O Δ : Type} [CommRing S] [CommRing O] [CommGroup Δ] (ε : S →+* O) (ι : O →+* S)
    (hι : ∀ o, ε (ι o) = o) (ρ : MonoidAlgebra S Δ →+* O) (hρ : ∀ d a, ρ (MonoidAlgebra.single d a) = ε a)
    (J : Ideal (MonoidAlgebra S Δ)) (hd : ∀ d, MonoidAlgebra.single d (1 : S) - 1 ∈ J)
    (hε : ∀ s, ε s = 0 → algebraMap S (MonoidAlgebra S Δ) s ∈ J) : RingHom.ker ρ ≤ J := by
  have key : ∀ x, x - algebraMap S (MonoidAlgebra S Δ) (ι (ρ x)) ∈ J := by
    intro x
    induction x using MonoidAlgebra.induction_linear with
    | zero => simp
    | add x y hx hy =>
      have := J.add_mem hx hy
      rw [map_add, map_add, map_add]
      convert this using 1
      abel
    | single d a =>
      have e : MonoidAlgebra.single d a = algebraMap S (MonoidAlgebra S Δ) a * MonoidAlgebra.single d 1 := by
        simp
      have h2 := hε (a - ι (ε a)) (by rw [map_sub, hι, sub_self])
      rw [map_sub] at h2
      have := J.add_mem (J.mul_mem_left (algebraMap S (MonoidAlgebra S Δ) a) (hd d)) h2
      rw [hρ]
      convert this using 1
      rw [mul_sub, mul_one, ← e]
      abel
  intro x hx
  have := key x
  rwa [RingHom.mem_ker.1 hx, map_zero, map_zero, sub_zero] at this

variable {B : Base} (D : Datum B) (c : Coef B) (n j k : ℕ)

theorem ker_rho_le :
    RingHom.ker (ArtinGaloisProofs.GroupRingAugmentation₂.rho D c n) ≤
      Ideal.radical (show Ideal (MonoidAlgebra (WeightIwasawaAlgebra D c) (DiamondGroupModPow D n)) from aK D c n j k) := by
  obtain ⟨hzp, -⟩ := ArtinGaloisProofs.f6_65.weightGroup_isFiniteZpModule_and_torsionFree (D := D)
  obtain ⟨-, -, hpc⟩ := ArtinGaloisProofs.f6_65.coefficientRing_noetherian_normal_complete c
  have hk : (B.p : MonoidAlgebra (WeightIwasawaAlgebra D c) (DiamondGroupModPow D n)) ^ k ∈
      (show Ideal (MonoidAlgebra (WeightIwasawaAlgebra D c) (DiamondGroupModPow D n)) from aK D c n j k) :=
    (le_sup_right : _ ≤ aK D c n j k) (Ideal.subset_span rfl)
  refine ker_le (ArtinSoluble.Iwasawa.aug c.O (WeightGroup D)).toRingHom (algebraMap c.O (WeightIwasawaAlgebra D c)) (fun o => AlgHom.commutes _ o)
    (ArtinGaloisProofs.GroupRingAugmentation₂.rho D c n) (ArtinGaloisProofs.GroupRingAugmentation₂.rho_single D c n) _ (fun d => ?_) (fun s hs => ?_)
  · refine unip_rad B.fp.out hk (j := j) ?_
    have h : (LevelWeightDiamondAlgebra.of D c (d ^ B.p ^ j) : LevelWeightDiamondAlgebra D c n) - 1 ∈ aK D c n j k :=
      (le_sup_left : _ ≤ aK D c n j k) (Ideal.subset_span (Or.inr ⟨d, rfl⟩))
    rw [← MonoidAlgebra.of_apply, ← map_pow]
    exact h
  · have h1 : s ∈ ArtinSoluble.Iwasawa.augIdeal c.O (Set.univ : Set (WeightGroup D)) := by
      rw [← ArtinSoluble.Iwasawa.ker_aug (p := B.p)]; exact hs
    refine (ArtinSoluble.Iwasawa.augIdeal_le (I := (Ideal.radical _).comap
      (algebraMap (WeightIwasawaAlgebra D c) (MonoidAlgebra (WeightIwasawaAlgebra D c) (DiamondGroupModPow D n))))).2 (fun g _ => ?_) h1
    rw [Ideal.mem_comap, map_sub, map_one]
    refine unip_rad B.fp.out hk (j := j) ?_
    have h : algebraMap (WeightIwasawaAlgebra D c) (LevelWeightDiamondAlgebra D c n) (ArtinSoluble.Iwasawa.of c.O (g ^ (B.p ^ j))) - 1 ∈ aK D c n j k :=
      (le_sup_left : _ ≤ aK D c n j k) (Ideal.subset_span (Or.inl ⟨g, rfl⟩))
    rw [← map_pow, ← map_pow]
    exact h

theorem exists_pow_le :
    ∃ m, RingHom.ker (ArtinGaloisProofs.GroupRingAugmentation₂.rho D c n) ^ m ≤ (show Ideal (MonoidAlgebra (WeightIwasawaAlgebra D c) (DiamondGroupModPow D n)) from aK D c n j k) := by
  have : IsNoetherianRing (MonoidAlgebra (WeightIwasawaAlgebra D c) (DiamondGroupModPow D n)) := (ArtinGaloisProofs.KrullIntersection.noeth_jac D c n).1
  exact Ideal.exists_pow_le_of_le_radical_of_fg (ker_rho_le D c n j k) (IsNoetherian.noetherian _)

end ArtinGaloisProofs.UnipotentKernelOpen

theorem ArtinGalois.Fam.aKOpen_holds : ArtinGalois.Fam.AugmentedPowerIdealsOpen := by
  unfold ArtinGalois.Fam.AugmentedPowerIdealsOpen
  intro B D c n j k
  exact (ArtinGaloisProofs.GroupRingAugmentation₂.open_iff D c n _).2
    ⟨⟨k, (le_sup_right : _ ≤ aK D c n j k) (Ideal.subset_span rfl)⟩, ArtinGaloisProofs.UnipotentKernelOpen.exists_pow_le D c n j k⟩
