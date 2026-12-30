import Gln.ArtinConjecture.GaloisFields.Statements.FamilyAssembly.Implications
import Gln.ArtinConjecture.SolubleLayers.Algebra.IwasawaAlgebra.PowerSeries
import Gln.ArtinConjecture.GaloisFields.Families.CompletedUltrapower.FiniteOrderCharacters
import Gln.ArtinConjecture.GaloisFields.Families.CompletedUltrapower.TensorProducts
import Gln.ArtinConjecture.GaloisFields.Families.CompletedUltrapower.ExtensionOfPoints
import Gln.ArtinConjecture.GaloisFields.Families.CompletedUltrapower.FamilyRing
set_option autoImplicit false
set_option maxHeartbeats 800000
open Filter ArtinSoluble
open scoped TensorProduct
open DworkFamily.St (Ql)
noncomputable section
namespace ArtinGaloisProofs.F8_zero
open ArtinGalois.Fam
variable {B : Base} {D : Datum B}

theorem exists_torusEquiv {m r : ℕ} {W : Type} [CommGroup W] [TopologicalSpace W] {p : ℕ} [Fact p.Prime]
    (e : W ≃ₜ* Multiplicative (Fin m → ℤ_[p])) :
    Nonempty ((W × Multiplicative (Fin r → ℤ_[p])) ≃ₜ* Multiplicative (Fin (m + r) → ℤ_[p])) := by
  refine ⟨{
    toFun := fun g => Multiplicative.ofAdd (Fin.append (Multiplicative.toAdd (e g.1)) (Multiplicative.toAdd g.2))
    invFun := fun x => (e.symm (Multiplicative.ofAdd fun i => Multiplicative.toAdd x (Fin.castAdd r i)),
      Multiplicative.ofAdd fun i => Multiplicative.toAdd x (Fin.natAdd m i))
    left_inv := fun g => by simp
    right_inv := fun x => by
      apply Multiplicative.toAdd.injective
      ext i
      refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp
    map_mul' := fun g h => by
      apply Multiplicative.toAdd.injective
      ext i
      refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp
    continuous_toFun := ?_
    continuous_invFun := ?_ }⟩
  · refine continuous_ofAdd.comp (continuous_pi fun i => ?_)
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simp only [Fin.append_left]
      exact (continuous_apply j).comp (continuous_toAdd.comp (e.continuous.comp continuous_fst))
    · simp only [Fin.append_right]
      exact (continuous_apply j).comp (continuous_toAdd.comp continuous_snd)
  · refine (e.symm.continuous.comp (continuous_ofAdd.comp (continuous_pi fun i => ?_))).prodMk
      (continuous_ofAdd.comp (continuous_pi fun i => ?_))
    · exact (continuous_apply (A := fun _ : Fin (m + r) => ℤ_[p]) (Fin.castAdd r i)).comp continuous_toAdd
    · exact (continuous_apply (A := fun _ : Fin (m + r) => ℤ_[p]) (Fin.natAdd m i)).comp continuous_toAdd

theorem norm_p_lt (c : Coef B) : ‖((B.p : c.O) : Ql B.p)‖ < 1 := by
  have : ((B.p : c.O) : Ql B.p) = algebraMap ℚ_[B.p] (Ql B.p) (B.p : ℚ_[B.p]) := by simp
  rw [this, norm_algebraMap']
  exact Padic.norm_p_lt_one

theorem coefficientToUltrapower_injective (c : Coef B) : Function.Injective (oW c) := fun a b h =>
  Subtype.ext ((cstQ B.p).injective (congrArg Subtype.val h))

end ArtinGaloisProofs.F8_zero

open ArtinGalois.Fam ArtinGaloisProofs.F8_zero in
theorem ArtinGalois.Fam.ultrapowerFamilyRingProperties_holds : ArtinGalois.Fam.N_F8_0 := by
  unfold ArtinGalois.Fam.N_F8_0
  intro _ hUp hO hS hD hF hN
  unfold ArtinGalois.Fam.UltrapowerFamilyRingProperties ArtinGalois.Fam.AllF
  intro B D c 𝔊 φ0 𝓕
  obtain ⟨H, C, rfl, h0, -⟩ := hUp.spec B D c 𝔊 𝓕.ok.1 𝓕.can
  obtain ⟨hP, hFk, -, -, -, hfinT, hnorT, hlocT, -⟩ := (hF B D c H C 𝓕.can h0).2 φ0 𝓕
  obtain ⟨⟨_, _, hcO, hfO, huO, -, ⟨_, _, hcW, hmW, -, huW⟩⟩, -⟩ := hO B c
  have : IsAdicComplete (IsLocalRing.maximalIdeal c.O) c.O := hcO
  have : IsAdicComplete (IsLocalRing.maximalIdeal c.WW) c.WW := hcW
  have : Finite (IsLocalRing.ResidueField c.O) := hfO
  have : CharZero c.O := ⟨fun a b h => by simpa using congrArg Subtype.val h⟩
  have : Module.Finite (WeightDiamondIwasawaAlgebra D c) 𝓕.TT := hfinT
  have : IsIntegrallyClosed 𝓕.TT := hnorT
  have : IsLocalRing 𝓕.TT := hlocT
  have hp : ¬ IsUnit (B.p : c.O) := fun hu => (norm_p_lt c).ne ((huO _).1 hu)
  have hpW : (B.p : c.WW) ∈ IsLocalRing.maximalIdeal c.WW := by
    rw [← hmW, show (B.p : c.WW) = oW c (B.p : c.O) from (map_natCast _ _).symm]
    exact Ideal.mem_map_of_mem _ ((IsLocalRing.mem_maximalIdeal _).2 hp)
  have : PComplete B.p c.O := PComplete.of_mem (IsLocalRing.maximalIdeal c.O) ((IsLocalRing.mem_maximalIdeal _).2 hp)
  have : PComplete B.p c.WW := PComplete.of_mem (IsLocalRing.maximalIdeal c.WW) hpW
  obtain ⟨m, ⟨eW⟩⟩ := (hS B D c).1
  obtain ⟨e⟩ := exists_torusEquiv (r := D.r) eW
  have : IsFiniteZpModule B.p (WeightGroup D × Dg D) := zpFinite e
  obtain ⟨-, 𝔪, h𝔪, -, -, hd⟩ := hFk.1
  obtain ⟨hTWd, hTWi, hTWl, hTWn⟩ := ultrapowerFamilyRing_normal_local_noetherian 𝓕 hN hmW e (TT_residue 𝓕 ⟨𝔪, h𝔪, hd⟩)
  refine ⟨hTWd, hTWi, hTWl, hTWn, existsUnique_ext 𝓕 e, fun f hf => ?_⟩
  obtain ⟨-, -, -, -, x0, -, ⟨J, -, ⟨a, haJ, ha0⟩, hJ, -⟩, -⟩ := hP
  obtain ⟨h, hh0, ah, hah⟩ := exists_mul_eq (algebraMap (WeightDiamondIwasawaAlgebra D c) 𝓕.A)
    (RingHom.finite_algebraMap.2 𝓕.fin) a fun ha => ha0 ((congrArg x0 ha).trans (map_zero x0))
  have hh : h ≠ 0 := fun hz => hh0 (by rw [hz, map_zero])
  have hgood : ∀ x : 𝓕.TT →+* Ql B.p, x (algebraMap (WeightDiamondIwasawaAlgebra D c) 𝓕.TT h) ≠ 0 → 𝓕.Good x := fun x hx =>
    (hJ (Ql B.p) (x.comp (algebraMap 𝓕.A 𝓕.TT))).2 ⟨a, haJ, fun hxa => hx (by
      show x (algebraMap 𝓕.A 𝓕.TT (algebraMap (WeightDiamondIwasawaAlgebra D c) 𝓕.A h)) = 0
      rw [← hah, map_mul, map_mul, show x (algebraMap 𝓕.A 𝓕.TT a) = 0 from hxa, zero_mul])⟩
  by_contra hf0
  obtain ⟨s, hs, b, hb⟩ := exists_mul_eq 𝓕.sW (finite_sW_of_module_finite 𝓕) f hf0
  have : IsDomain (SrW D c) := (ArtinSoluble.Iwasawa.coords c.WW e).toRingEquiv.toMulEquiv.isDomain _
  have hq : s * ArtinSoluble.Iwasawa.mapCoeff _ (oW c) h ≠ 0 := mul_ne_zero (fun hz => hs (by rw [hz, map_zero]))
    fun hz => hh (ArtinSoluble.Iwasawa.mapCoeff_injective (coefficientToUltrapower_injective c) (hz.trans (map_zero _).symm))
  let P := ArtinSoluble.Iwasawa.pushEquiv (A := c.WW) e
  refine Exists.elim ((hD B c (m + D.r)).2 (P _) ((map_ne_zero_iff _ P.injective).2 hq)) fun ev hev => ?_
  have hFG : ∀ g, IsOfFinOrder ((ev.comp P.toRingEquiv.toRingHom) (ArtinSoluble.Iwasawa.of c.WW g)) := fun g => by
    have : P (ArtinSoluble.Iwasawa.of c.WW g) = ArtinSoluble.Iwasawa.of c.WW (e g) := ArtinSoluble.Iwasawa.push_of _ g
    show IsOfFinOrder (ev (P _))
    rw [this]; exact hev.2.1 _
  refine Exists.elim (exists_point 𝓕 e hS (exists_lift_TT 𝓕 (TT_inj 𝓕) hfinT) h hgood s
    (ev.comp P.toRingEquiv.toRingHom) (fun w => (congrArg ev (P.commutes w)).trans (hev.1 w)) hFG hev.2.2)
    fun X hX => hX.2 ?_
  rw [← hb, map_mul, hf X hX.1, zero_mul]
