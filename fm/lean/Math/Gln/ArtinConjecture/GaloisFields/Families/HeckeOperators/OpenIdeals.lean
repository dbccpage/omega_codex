import Gln.ArtinConjecture.GaloisFields.Statements.FamilyComplexes.GaloisStableLevels
import Gln.ArtinConjecture.GaloisFields.Families.IwasawaAlgebra.LimitMap
import Gln.ArtinConjecture.GaloisFields.Families.IwasawaAlgebra.ArithmeticCharacterExt
import Gln.ArtinConjecture.GaloisFields.LocalFields.CoefficientRings.Main
set_option autoImplicit false
open ArtinGalois.Fam
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.OpenIdealsIwasawaAlgebra

theorem pow_eq_one {R : Type} [CommRing R] {p : ℕ} (hp : p.Prime) {k j : ℕ} (hk : (p : R) ^ k = 0)
    {u : R} (hu : (u - 1) ^ j = 0) : u ^ p ^ (j + k) = 1 := by
  obtain ⟨r, hr⟩ := exists_add_pow_prime_pow_eq hp (u - 1) 1 j
  have h0 : (u - 1) ^ p ^ j = 0 := pow_eq_zero_of_le (Nat.lt_pow_self hp.one_lt).le hu
  rw [sub_add_cancel, h0, one_pow, zero_add] at hr
  have h1 : (p : R) ∣ u ^ p ^ j - 1 := ⟨(u - 1) * 1 * r, by rw [hr]; ring⟩
  have h2 := dvd_sub_pow_of_dvd_sub h1 k
  rw [one_pow, ← pow_mul, ← pow_add] at h2
  obtain ⟨t, ht⟩ := h2
  rw [pow_succ, hk, zero_mul, zero_mul] at ht
  exact sub_eq_zero.1 ht

section general
variable {p : ℕ} {O G R : Type} [CommRing O] [CommGroup G] [TopologicalSpace G] [CommRing R] [ArtinSoluble.IsFiniteZpModule p G]

theorem proj_kills [ArtinSoluble.PComplete p O] (hp : p.Prime) (f : ArtinSoluble.Iwasawa O G →+* R) {k j : ℕ} (hk : (p : R) ^ k = 0)
    (hj : ∀ g, (f (ArtinSoluble.Iwasawa.of O g) - 1) ^ j = 0) (U : OpenSubgroup G)
    (hU : ∀ g ∈ U, ∃ g', g = g' ^ p ^ (j + k)) (x : ArtinSoluble.Iwasawa O G) (hx : ArtinSoluble.Iwasawa.proj U x = 0) : f x = 0 := by
  have hle : ArtinSoluble.Iwasawa.augIdeal O (U : Set G) ≤ RingHom.ker f := ArtinSoluble.Iwasawa.augIdeal_le.2 fun g hg => by
    obtain ⟨g', rfl⟩ := hU g hg
    rw [RingHom.mem_ker, map_sub, map_one, map_pow, map_pow, sub_eq_zero]
    exact pow_eq_one hp hk (hj g')
  exact hle (ArtinSoluble.Iwasawa.mem_augIdeal_iff.2 fun V hV => by
    rw [← ArtinSoluble.Iwasawa.transition_proj (show U ≤ V from hV) x, hx, map_zero])

theorem eq_sum (f : ArtinSoluble.Iwasawa O G →+* R) (U : OpenSubgroup G) [Fintype (G ⧸ U.toSubgroup)]
    (hU : ∀ x, ArtinSoluble.Iwasawa.proj U x = 0 → f x = 0) (x : ArtinSoluble.Iwasawa O G) :
    f x = ∑ q : G ⧸ U.toSubgroup, f (algebraMap O (ArtinSoluble.Iwasawa O G) ((ArtinSoluble.Iwasawa.proj U x).coeff q)) *
      f (ArtinSoluble.Iwasawa.of O q.out) := by
  simp only [← map_mul, ← map_sum]
  rw [← sub_eq_zero, ← map_sub]
  refine hU _ ?_
  rw [map_sub, map_sum, sub_eq_zero]
  simp only [map_mul, ArtinSoluble.Iwasawa.proj_of, AlgHom.commutes, QuotientGroup.out_eq']
  ext q
  simp [MonoidAlgebra.coe_algebraMap]

theorem finite_gen {Δ : Type} [Fintype Δ] {k : ℕ} (hf : Finite (O ⧸ Ideal.span {(p : O) ^ k})) (f : ArtinSoluble.Iwasawa O G →+* R)
    (ε : Δ → R) (hk : (p : R) ^ k = 0) (U : OpenSubgroup G) (hU : ∀ x, ArtinSoluble.Iwasawa.proj U x = 0 → f x = 0)
    (hgen : ∀ z : R, ∃ a : Δ → ArtinSoluble.Iwasawa O G, z = ∑ d, f (a d) * ε d) : Finite R := by
  have : CompactSpace G := ArtinSoluble.IsFiniteZpModule.compactSpace (p := p)
  have : IsTopologicalGroup G := ArtinSoluble.IsFiniteZpModule.isTopologicalGroup (p := p)
  have : Finite (G ⧸ U.toSubgroup) := Subgroup.quotient_finite_of_isOpen _ U.isOpen'
  let _ := Fintype.ofFinite (G ⧸ U.toSubgroup)
  let h : O ⧸ Ideal.span {(p : O) ^ k} →+* R :=
    Ideal.Quotient.lift _ (f.comp (algebraMap O (ArtinSoluble.Iwasawa O G))) (by
      have : Ideal.span {(p : O) ^ k} ≤ RingHom.ker (f.comp (algebraMap O (ArtinSoluble.Iwasawa O G))) := by
        rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, RingHom.mem_ker, map_pow, map_natCast]
        exact hk
      exact fun a ha => this ha)
  let F : (Δ → (G ⧸ U.toSubgroup) → O ⧸ Ideal.span {(p : O) ^ k}) → R := fun a =>
    ∑ d, ∑ q, h (a d q) * f (ArtinSoluble.Iwasawa.of O q.out) * ε d
  refine Finite.of_surjective F fun z => ?_
  obtain ⟨a, rfl⟩ := hgen z
  refine ⟨fun d q => Ideal.Quotient.mk _ ((ArtinSoluble.Iwasawa.proj U (a d)).coeff q), Finset.sum_congr rfl fun d _ => ?_⟩
  rw [← Finset.sum_mul, eq_sum f U hU (a d)]
  rfl

theorem aug_one {Δ : Type} [CommGroup Δ] (g : G) :
    ((MonoidAlgebra.liftNCRingHom (RingHom.id O) (1 : (G ⧸ (⊤ : OpenSubgroup G).toSubgroup) →* O)
      fun _ _ => Commute.one_right _).comp (ArtinSoluble.Iwasawa.proj (⊤ : OpenSubgroup G)).toRingHom).comp
      (MonoidAlgebra.liftNCRingHom (RingHom.id _) (1 : Δ →* ArtinSoluble.Iwasawa O G) fun _ _ => Commute.one_right _)
      (algebraMap (ArtinSoluble.Iwasawa O G) (MonoidAlgebra (ArtinSoluble.Iwasawa O G) Δ) (ArtinSoluble.Iwasawa.of O g)) = 1 := by
  simp [MonoidAlgebra.coe_algebraMap]

end general

variable {B : Base} {D : Datum B} {c : Coef B} {n : ℕ}
set_option maxHeartbeats 800000

theorem exists_open_pow {m : ℕ} (e : WeightGroup D ≃ₜ* Multiplicative (Fin m → ℤ_[B.p])) (t : ℕ) :
    ∃ U : OpenSubgroup (WeightGroup D), ∀ g ∈ U, ∃ g', g = g' ^ B.p ^ t := by
  let q : Multiplicative (Fin m → ℤ_[B.p]) →* Multiplicative (Fin m → ZMod (B.p ^ t)) :=
    ((PadicInt.toZModPow t).toAddMonoidHom.compLeft (Fin m)).toMultiplicative
  have hq : IsOpen (q.ker : Set (Multiplicative (Fin m → ℤ_[B.p]))) := by
    have : (q.ker : Set (Multiplicative (Fin m → ℤ_[B.p]))) =
        Multiplicative.toAdd ⁻¹' ⋂ i : Fin m, (fun x : Fin m → ℤ_[B.p] => x i) ⁻¹' Metric.closedBall 0 ((B.p : ℝ) ^ (-(t : ℤ))) := by
      ext g
      simp only [SetLike.mem_coe, MonoidHom.mem_ker, Set.mem_preimage, Set.mem_iInter, mem_closedBall_zero_iff,
        PadicInt.norm_le_pow_iff_mem_span_pow, ← PadicInt.ker_toZModPow]
      exact ⟨fun h i => congrFun (congrArg Multiplicative.toAdd h) i, fun h => Multiplicative.toAdd.injective (funext h)⟩
    rw [this]
    refine (isOpen_iInter_of_finite fun i => ?_).preimage continuous_toAdd
    exact (IsUltrametricDist.isOpen_closedBall _ (zpow_pos (by exact_mod_cast B.fp.out.pos) _).ne').preimage (continuous_apply i)
  refine ⟨(⟨q.ker, hq⟩ : OpenSubgroup _).comap (e.toMulEquiv.toMonoidHom) e.continuous, fun g hg => ?_⟩
  have hg' : q (e g) = 1 := hg
  have h' : ∀ i, ∃ z, Multiplicative.toAdd (e g) i = (B.p : ℤ_[B.p]) ^ t * z := fun i => by
    have : Multiplicative.toAdd (e g) i ∈ RingHom.ker (PadicInt.toZModPow t) :=
      congrFun (congrArg Multiplicative.toAdd hg') i
    rwa [PadicInt.ker_toZModPow, Ideal.mem_span_singleton] at this
  choose z hz using h'
  refine ⟨e.symm (Multiplicative.ofAdd z), e.injective ?_⟩
  rw [map_pow, e.apply_symm_apply]
  apply Multiplicative.toAdd.injective
  ext i
  rw [toAdd_pow, Pi.smul_apply, hz]
  simp

theorem iwasawa_of_sub_one_mem_ker_residue (g : WeightGroup D) :
    algebraMap (WeightIwasawaAlgebra D c) (LevelWeightDiamondAlgebra D c n) (ArtinSoluble.Iwasawa.of c.O g) - 1 ∈ RingHom.ker (levelAlgebraAugmentation D c n) := by
  rw [RingHom.mem_ker, map_sub, map_one, sub_eq_zero]
  exact aug_one (O := c.O) (G := WeightGroup D) (Δ := DiamondGroupModPow D n) g

theorem gen (z : LevelWeightDiamondAlgebra D c n) : ∃ a : DiamondGroupModPow D n → WeightIwasawaAlgebra D c, ∀ [Fintype (DiamondGroupModPow D n)],
    z = ∑ d, algebraMap (WeightIwasawaAlgebra D c) (LevelWeightDiamondAlgebra D c n) (a d) * LevelWeightDiamondAlgebra.of D c d := by
  revert z
  show ∀ z : MonoidAlgebra (WeightIwasawaAlgebra D c) (DiamondGroupModPow D n), ∃ a : DiamondGroupModPow D n → WeightIwasawaAlgebra D c, ∀ [Fintype (DiamondGroupModPow D n)],
    z = ∑ d, algebraMap (WeightIwasawaAlgebra D c) (MonoidAlgebra (WeightIwasawaAlgebra D c) (DiamondGroupModPow D n)) (a d) * MonoidAlgebra.of (WeightIwasawaAlgebra D c) (DiamondGroupModPow D n) d
  intro z
  refine ⟨fun d => z.coeff d, fun {_} => ?_⟩
  ext d
  simp [MonoidAlgebra.coe_algebraMap, MonoidAlgebra.single_mul_single]

end ArtinGaloisProofs.OpenIdealsIwasawaAlgebra

theorem ArtinGalois.Fam.openFin_holds : ArtinGalois.Fam.OpenFin := by
  unfold ArtinGalois.Fam.OpenFin
  rintro B D c n 𝔞 ⟨⟨k, hk⟩, j, hj⟩
  obtain ⟨-, m, ⟨e⟩⟩ := ArtinGaloisProofs.F8R_S.exists_weightGroup_equiv_padicInt_pi D
  have : ArtinSoluble.IsFiniteZpModule B.p (WeightGroup D) := by
    have : T2Space (WeightGroup D) := e.toHomeomorph.symm.t2Space
    exact ArtinSoluble.IsFiniteZpModule.of_surjective (e.symm : Multiplicative (Fin m → ℤ_[B.p]) →ₜ* WeightGroup D) e.symm.surjective
  obtain ⟨hc, hf⟩ := (ArtinGaloisProofs.F8R_S.ok_of_coefficientRingProperties ArtinGalois.Fam.coefficientRingProperties_holds c).fin
  obtain ⟨U, hU⟩ := ArtinGaloisProofs.OpenIdealsIwasawaAlgebra.exists_open_pow e (j + k)
  have hk0 : (B.p : LevelWeightDiamondAlgebra D c n ⧸ 𝔞) ^ k = 0 := by
    rw [← map_natCast (Ideal.Quotient.mk 𝔞), ← map_pow, Ideal.Quotient.eq_zero_iff_mem]; exact hk
  let f : WeightIwasawaAlgebra D c →+* LevelWeightDiamondAlgebra D c n ⧸ 𝔞 := (Ideal.Quotient.mk 𝔞).comp (algebraMap _ _)
  have hkill : ∀ x, ArtinSoluble.Iwasawa.proj U x = 0 → f x = 0 :=
    ArtinGaloisProofs.OpenIdealsIwasawaAlgebra.proj_kills B.fp.out f hk0 (fun g => by
      rw [RingHom.comp_apply, ← map_one (Ideal.Quotient.mk 𝔞), ← map_sub, ← map_pow, Ideal.Quotient.eq_zero_iff_mem]
      exact hj (Ideal.pow_mem_pow (ArtinGaloisProofs.OpenIdealsIwasawaAlgebra.iwasawa_of_sub_one_mem_ker_residue g) j)) U hU
  refine ⟨⟨k, U, hk, fun x hx => Ideal.Quotient.eq_zero_iff_mem.1 (hkill x hx)⟩, ?_⟩
  have : NeZero (B.p ^ n) := ⟨pow_ne_zero _ B.fp.out.ne_zero⟩
  refine ArtinGaloisProofs.OpenIdealsIwasawaAlgebra.finite_gen (Δ := DiamondGroupModPow D n) (hf k) f (fun d => Ideal.Quotient.mk 𝔞 (LevelWeightDiamondAlgebra.of D c d)) hk0 U hkill fun z => ?_
  obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective z
  obtain ⟨a, ha⟩ := ArtinGaloisProofs.OpenIdealsIwasawaAlgebra.gen z
  exact ⟨a, by simp only [f, RingHom.comp_apply, ← map_mul, ← map_sum]; exact congrArg _ ha⟩
