import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Ultrapowers.CompletedUltrapower
set_option autoImplicit false

namespace ArtinAllFieldsProofs.InducedTowerSupport.Ultra
open Filter IsLocalRing ArtinSoluble

variable (A : Type) [CommRing A] [IsLocalRing A] [IsNoetherianRing A]

theorem finite_quot [Finite (ResidueField A)] (n : ℕ) : Finite (A ⧸ maximalIdeal A ^ n) := by
  have : Finite (A ⧸ maximalIdeal A) := inferInstanceAs (Finite (ResidueField A))
  exact Ideal.finite_quotient_pow (IsNoetherian.noetherian _) n

theorem exists_lim [Finite (ResidueField A)] [IsAdicComplete (maximalIdeal A) A] (a : ℕ → A) :
    ∃ L : A, ∀ n : ℕ, ∀ᶠ m in NatHyperfilter, a m - L ∈ maximalIdeal A ^ n := by
  have h : ∀ n : ℕ, ∃ c : A, ∀ᶠ m in NatHyperfilter, a m - c ∈ maximalIdeal A ^ n := fun n => by
    have := finite_quot A n
    obtain ⟨c, hc⟩ := Ultrafilter.eq_pure_of_finite (Ultrafilter.map (fun m => Ideal.Quotient.mk (maximalIdeal A ^ n) (a m)) NatHyperfilter)
    obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective c
    refine ⟨c, ?_⟩
    have : {x | x = Ideal.Quotient.mk (maximalIdeal A ^ n) c} ∈
        Ultrafilter.map (fun m => Ideal.Quotient.mk (maximalIdeal A ^ n) (a m)) NatHyperfilter := by
      rw [hc]; exact rfl
    exact Filter.Eventually.mono (Ultrafilter.mem_map.1 this) fun m hm => Ideal.Quotient.eq.1 hm
  choose c hc using h
  obtain ⟨L, hL⟩ := IsPrecomplete.prec (inferInstance : IsPrecomplete (maximalIdeal A) A) (f := c) (by
    intro i j hij
    rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top]
    obtain ⟨m, hi, hj⟩ := ((hc i).and (hc j)).exists
    simpa using sub_mem (Ideal.pow_le_pow_right hij hj) hi)
  refine ⟨L, fun n => (hc n).mono fun m hm => ?_⟩
  have h2 := hL n
  rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top] at h2
  simpa using add_mem hm h2

theorem bijective_algebraMap [Finite (ResidueField A)] [IsAdicComplete (maximalIdeal A) A] :
    Function.Bijective (algebraMap A (UltraRing A)) := by
  refine ⟨FaithfulSMul.algebraMap_injective A _, fun x => ?_⟩
  obtain ⟨a, rfl⟩ := UltraRing.mk_surjective x
  obtain ⟨L, hL⟩ := exists_lim A a
  refine ⟨L, (sub_eq_zero.1 ?_).symm⟩
  rw [UltraRing.algebraMap_eq, ← map_sub]
  exact UltraRing.mk_eq_zero.2 hL

theorem finite_residueField [Finite (ResidueField A)] [IsAdicComplete (maximalIdeal A) A] :
    Finite (ResidueField (UltraRing A)) := by
  refine Finite.of_surjective (ResidueField.map (algebraMap A (UltraRing A))) fun y => ?_
  obtain ⟨y, rfl⟩ := residue_surjective y
  obtain ⟨x, rfl⟩ := (bijective_algebraMap A).2 y
  exact ⟨residue A x, rfl⟩

theorem isNoetherianRing [Finite (ResidueField A)] [IsAdicComplete (maximalIdeal A) A] : IsNoetherianRing (UltraRing A) :=
  isNoetherianRing_of_surjective A _ _ (bijective_algebraMap A).2

theorem bijective_twice [Finite (ResidueField A)] [IsAdicComplete (maximalIdeal A) A] :
    Function.Bijective fun a : A => algebraMap (UltraRing A) (UltraRing (UltraRing A)) (algebraMap A (UltraRing A) a) := by
  have := isNoetherianRing A
  have := finite_residueField A
  exact (bijective_algebraMap (UltraRing A)).comp (bijective_algebraMap A)

end ArtinAllFieldsProofs.InducedTowerSupport.Ultra
