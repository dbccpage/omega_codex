import Gln.ArtinConjecture.SolubleLayers.LinearMethod.FixedPrimes.FamilyExistence
import Gln.ArtinConjecture.SolubleLayers.Main.BoundaryData.Fields
import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.BasicData.GoodPrimes
namespace ArtinSoluble.L.Fix
open Main
variable {J : ArtinGalois.Fam.Base} {Δ : Main.Data J} {c : ArtinGalois.Fam.Coef J} {G : Ground Δ c} {S : R.Setting J.p}

namespace Refl
open ArtinSoluble.R.Construct hiding Ground
open FrobeniusInertiaGalois₂ (mem_Gal)
open DworkFamily.St (Gal)

theorem alg {A Γ F F' : Type} [Group A] [CommGroup Γ] [FunLike F A Γ] [MonoidHomClass F A Γ] [FunLike F' A A] [MonoidHomClass F' A A] (f : F) (σ : F') (x) {y}
    (a : f y = 1) (b : f (σ y) = 1) : f (σ (x * x / y) * (x * x / y)) = f ((σ x * x) ^ 2) := by simp [a, b, ← pow_two, mul_pow]

variable (hB : PartB2 Δ) (h : G.Fits S)
include hB h

theorem mem_K {x} : x ∈ S.K ↔ toAbsoluteGalois J.p x ∈ Gal G.D.F ∧ toAbsoluteGalois J.p x ∈ Gal Δ.d9.K := by
  have H : InOmega Δ.d10 Δ.d9.F := ⟨hB.c1, hB.c9, BoundaryDataConstruction.fd_F _, le_rfl, Δ.d10.hΩ.1⟩
  rw [h.K, G.datumOf.2.1]
  exact (hB.inOmega G).mem_K.trans (and_congr_right fun k => (H.mem_K.trans (and_iff_right (IntermediateField.fixingSubgroup_antitone (hB.inOmega G).ge k))).symm)

theorem isC {c} (hc : Δ.d9.IsAdaptedConjugation c) : c⁻¹ * toAbsoluteGalois J.p S.c ∈ Gal Δ.d9.K := by
  obtain ⟨hF, hL, ⟨c', cc, e⟩, -⟩ := hc
  obtain ⟨hk, hcyc⟩ := mem_sup.1 (R.Construct.agree e)
  have h1 := quadChar_eq_one.2 (mem_sup.1 (mem_sup.1 hk).1).1
  have h2 := mem_cyc_one.1 hcyc
  rw [map_mul, map_inv, inv_mul_eq_one] at h1 h2
  have H : InOmega Δ.d10 Δ.d9.F := ⟨hB.c1, hB.c9, BoundaryDataConstruction.fd_F _, le_rfl, Δ.d10.hΩ.1⟩
  refine H.mem_K.2 ⟨mul_mem (inv_mem hF) (IntermediateField.fixingSubgroup_antitone (hB.inOmega G).ge ((h.F _).1 S.c_mem_F)),
    mul_mem (inv_mem (mem_sup.1 (mem_sup.1 (mem_Gal.2 hL)).1).1) h.c_L, ?_, ?_⟩ <;> rw [map_mul, map_inv, inv_mul_eq_one]
  · rw [← h1, ((hB.inOmega G).cx cc).2.2.1, eq_comm]
    exact (Int.units_eq_one_or _).resolve_left fun e => S.c_notMem_E ((h.E _).2 (by rw [Δ.base.2.2.2.2]; exact quadChar_eq_one.1 e))
  obtain ⟨ι, hι⟩ := cc
  obtain ⟨t, rfl⟩ := NumberField.ComplexEmbedding.exists_comp_symm_eq_of_comp_eq (k := ℚ) Qb.toC ι (Subsingleton.elim _ _)
  have : c' = t * toAbsoluteGalois J.p (complexConjugation J.p) * t⁻¹ := by
    rw [complexConjugation, toAbsGaloisRat_ofAbsGaloisRat]
    exact AlgEquiv.ext fun x => t.symm_apply_eq.1 (Qb.toC.injective ((hι x).trans (Qb.toComplex_conj _).symm))
  rw [← h2, this, map_mul, map_mul, map_inv, mul_inv_cancel_comm]
  exact Units.ext (congrArg (fun u : ℤ_[J.p]ˣ => PadicInt.toZMod u.1) (eps_complexConjugation.trans S.eps_c.symm))

theorem goodElt {x} (xK : x ∈ S.K) {c} (hc : Δ.d9.IsAdaptedConjugation c) (hg : ArtinGalois.Data.Good (p := J.p) Δ.d9.K c (toAbsoluteGalois J.p x)) : S.IsNontrivialInGamma x := by
  obtain ⟨hx, l, mul, cont, anti, ne⟩ := hg
  have m := fun g : S.GK => ((mem_K hB h).1 g.2).2
  have l1 : l 1 = 0 := by simpa using mul 1 (one_mem _) 1 (one_mem _)
  have cont' : Continuous fun g : S.GK => l (toAbsoluteGalois J.p g) := cont.comp_continuous (by fun_prop) m
  have mul' : ∀ a b : S.GK, l (toAbsoluteGalois J.p (a * b : S.GK)) = l (toAbsoluteGalois J.p a) + l (toAbsoluteGalois J.p b) := fun a b => by
    simpa using mul _ (m a) _ (m b)
  refine ⟨xK, fun e => ne (Subgroup.mem_iInf.1 (Subgroup.mem_iInf.1 ((QuotientGroup.eq_one_iff
    (N := torKer S.K.toSubgroup S.c (pPlaces J.p)) _).1 e)
    fun g : S.GK => l (toAbsoluteGalois J.p g)) ⟨cont', mul', fun w hw g hg => ?_, fun a b e => ?_⟩)⟩
  · by_cases hd : w.IsDeep S.K
    · rw [Cheb.toAbsoluteGalois_eq_one_of_isMoving hd.1 hg, l1]
    exact C.Lev.IsHom.unram (T := Set.univ) ⟨mul', cont', by simp⟩ hw hd g hg
  obtain ⟨k, hk, ek⟩ : ∃ k ∈ Gal Δ.d9.K, toAbsoluteGalois J.p S.c = c * k := ⟨_, isC hB h hc, by simp⟩
  have hm := mul_mem (mul_mem hk (m a)) (inv_mem hk)
  have := mul _ hm k hk
  rw [inv_mul_cancel_right, mul _ hk _ (m a), add_comm, add_left_inj] at this
  rw [this, ← anti _ hm]; simp [e, ek, mul_assoc]

theorem exists_good : ∃ x : S.GK, (complexConjugation J.p * x) ^ 2 ∈ S.K → S.IsNontrivialInGamma ((complexConjugation J.p * x) ^ 2) := by
  obtain ⟨⟨c, hc⟩, ax⟩ := b2_exists Δ
  let v : QPlace := ⟨_, Δ.d8.hPv.1.1⟩
  have sm : ArtinGalois.Data.SmallV Δ.d8 Δ.d8.Pv := ⟨Δ.d8.hPv.1, ((samePl_iff (A := Δ.d2.k) (w := v) (v := ⟨_, Δ.d7.hfv.1.1⟩)).2 (((samePl_iff (w := v) (v := ⟨_, Δ.d7.hfv.1.1⟩)).1
    Δ.d8.hPv.2.1).imp fun _ h => ⟨(mem_sup.1 h.1).1, h.2⟩)).trans Δ.d7.hfv.2, Δ.d8.hPv.2.2⟩
  obtain ⟨⟨d, a, hW⟩, t, ht⟩ := ax c hc _ sm
  obtain ⟨r, -, e, good, -⟩ := (hB.b2_4 c hc _ sm d a hW t ht).2.2 Qb.conj ⟨Qb.toC, Qb.toComplex_conj⟩
  obtain ⟨rK, rΩ⟩ := mem_sup.1 (agree e)
  refine ⟨⟨ofAbsGaloisRat J.p (Qb.conj⁻¹ * r), (mem_K hB h).2 ?_⟩, fun m => goodElt hB h m hc ?_⟩
  · rw [toAbsGaloisRat_ofAbsGaloisRat]; exact ⟨IntermediateField.fixingSubgroup_antitone (hB.inOmega G).le rΩ, rK⟩
  · rwa [map_pow, map_mul, complexConjugation, toAbsGaloisRat_ofAbsGaloisRat, toAbsGaloisRat_ofAbsGaloisRat, mul_inv_cancel_left]

end Refl

theorem exists_refl (h2 : PartB2 Δ) (h : G.Fits S) : ∃ g ∈ S.F, (complexConjugation J.p)⁻¹ * g ∈ S.K ∧ S.IsNontrivialInGamma (g ^ 2) ∧ eps J.p (g ^ 2) = 1 := by
  obtain ⟨x, hx⟩ := Refl.exists_good h2 h
  have cF : complexConjugation J.p ∈ S.F := (h.F _).2 (by rw [complexConjugation, toAbsGaloisRat_ofAbsGaloisRat]; exact ((h2.inOmega G).cx R.Setting.Aux.isComplexConjugation_conj₇).1)
  have inv : (complexConjugation J.p)⁻¹ = complexConjugation J.p := (map_inv (ofAbsGaloisRat J.p) _).symm.trans (congrArg _ (inv_eq_of_mul_eq_one_left
    (AlgEquiv.ext fun x => Qb.toC.injective (by simp [Qb.toComplex_conj]))))
  have sq : ∀ y : S.GK, (complexConjugation J.p * y) ^ 2 = (S.conjGaloisGroupK _ cF y * y : S.GK) := fun y => show _ = complexConjugation J.p * y * (complexConjugation J.p)⁻¹ * y by
    rw [inv, pow_two, ← mul_assoc]
  obtain ⟨y, y1, ey⟩ : ∃ y : S.GK, S.toΓ y = 1 ∧ y.1 = S.c * x * S.c⁻¹ * x := ⟨S.conjGaloisGroupK _ S.c_mem_F x * x,
    (QuotientGroup.eq_one_iff (N := torKer S.K.toSubgroup S.c (pPlaces J.p)) _).2 (Subgroup.mem_iInf.2 fun l => Subgroup.mem_iInf.2
      fun ⟨_, m, _, a⟩ => show l _ = 0 by rw [m, a x (S.conjGaloisGroupK _ S.c_mem_F x) rfl, neg_add_cancel]), rfl⟩
  refine ⟨complexConjugation J.p * (x * x / y : S.GK), mul_mem cF (S.K_le_F (Subtype.prop _)), by rw [inv_mul_cancel_left]; exact (x * x / y).2, ?_, ?_⟩
  · rw [sq] at hx ⊢
    have := (S.goodElt_pow (S.conjGaloisGroupK _ cF x * x).2 two_ne_zero).2 (hx (S.conjGaloisGroupK _ cF x * x).2)
    rw [← Subgroup.coe_pow, R.Setting.Aux.goodElt_coe] at this
    rw [R.Setting.Aux.goodElt_coe]
    exact (Refl.alg S.toΓ (S.conjGaloisGroupK _ cF) x y1 (S.toGamma_conjK_eq_one cF y1)).trans_ne this
  · simp only [Subgroup.coe_div, Subgroup.coe_mul, ey, map_pow, map_mul, map_div, map_inv, mul_inv_cancel_comm, div_self', mul_one, eps_complexConjugation, neg_one_sq]

end ArtinSoluble.L.Fix
