import Gln.ArtinConjecture.GaloisFields.Families.AxisValues.CharacterExtension
import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.CharacterWeights.PlacesAboveP
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Polynomial
open scoped Classical Pointwise
noncomputable section
set_option linter.style.haveILetI false
namespace ArtinGaloisProofs.ArithmeticCharacterExtension
open ArtinGalois.Fam ArtinGalois.Fam.ArithmeticCharacterExtension
open DworkFamily.St (Fld Qb Zb Ql AbsGaloisRat Gal)
open ArtinGalois.Data (LieOverSamePlace)

variable {B : Base} {D : Datum B}

theorem exists_embedding_inducing_prime₂ (A : F0 D) : ∃ σ : Qb →+* Ql B.p, DworkFamily.St.Ind σ A.Pv ∧ ∀ x ∈ B.E, σ x = B.jp x := by
  obtain ⟨P0, h1, h2, h0⟩ := (PadicHodge.trans B.p).ind B.jp
  have a : LieOverSamePlace B.E A.Pv P0 := A.vp A.Pv P0 A.hPv h0
  haveI := A.hPv.1.isPrime
  haveI : P0.IsPrime := h1.isPrime
  obtain ⟨g, hg, hgP⟩ := CharactersWithLocalConditions.trans_primes B.E P0 A.Pv a.symm
  refine ⟨B.jp.comp (g⁻¹ : AbsGaloisRat), fun x => ?_, fun x hx => ?_⟩
  · rw [hgP, Ideal.mem_pointwise_smul_iff_inv_smul_mem, h0]
    rfl
  · have hg' : g⁻¹ ∈ DworkFamily.St.Gal B.E := inv_mem hg
    show B.jp ((g⁻¹ : AbsGaloisRat) x) = B.jp x
    rw [(IntermediateField.mem_fixingSubgroup_iff B.E _).1 hg' x hx]

theorem exists_place_under_of_isMaximal₃ (k : Fld) {P : Ideal Zb} (hP : P.IsMaximal) (hp : (B.p : Zb) ∈ P) :
    ∃ w : RamanujanSelberg.Pl k, P.under (𝓞 k) = w.asIdeal := by
  haveI := hP.isPrime
  refine ⟨⟨P.under (𝓞 k), Ideal.IsPrime.under _ _, fun h => ?_⟩, rfl⟩
  have h1 : (B.p : 𝓞 k) ∈ P.under (𝓞 k) := by
    rw [Ideal.under_def, Ideal.mem_comap, map_natCast]; exact hp
  rw [h, Ideal.mem_bot] at h1
  have hp0 : (B.p : ℕ) ≠ 0 := (Fact.out : B.p.Prime).ne_zero
  exact hp0 (by exact_mod_cast h1)

theorem exists_v0 (A : F0 D) {σ : Qb →+* Ql B.p} (hσ : DworkFamily.St.Ind σ A.Pv) (hE : ∀ x ∈ B.E, σ x = B.jp x) :
    ∃ v0 : RamanujanSelberg.Pl D.F, v0 ∈ D.P ∧ Ind (σ.comp (algebraMap D.F Qb)) v0 := by
  have hpv := ArtinGaloisProofs.CharacterHodgeTateWeights.chosenPlace_over_p A
  obtain ⟨v0, hv0⟩ := exists_place_under_of_isMaximal₃ (B := B) D.F hpv.1 hpv.2
  obtain ⟨w, hw⟩ := exists_place_under_of_isMaximal₃ (B := B) D.kF hpv.1 hpv.2
  obtain ⟨e, he⟩ := exists_place_under_of_isMaximal₃ (B := B) B.E hpv.1 hpv.2
  refine ⟨v0, ?_, fun x => ?_⟩
  · unfold Datum.P
    rw [if_pos A.usesPlaceSet]
    refine ⟨w, ⟨A.Pv, hpv.1, hw, hv0⟩, ⟨e, ⟨A.Pv, hpv.1, hw, he⟩, fun x => ?_⟩, ⟨A.Pv, hpv.1, hw, A.hPv.2⟩⟩
    rw [← he, Ideal.under_def, Ideal.mem_comap, hσ]
    show ‖σ ((x : B.E) : Qb)‖ < 1 ↔ ‖B.jp ((x : B.E) : Qb)‖ < 1
    rw [hE _ (x : B.E).2]
  · rw [← hv0, Ideal.under_def, Ideal.mem_comap, hσ]
    rfl

theorem pow_cont {G : Type} [Monoid G] [TopologicalSpace G] {η : G →* (Ql B.p)ˣ}
    (h : Continuous fun g => (η g : Ql B.p)) (n : ℕ) : Continuous fun g => ((η ^ n) g : Ql B.p) := by
  have e : (fun g => ((η ^ n) g : Ql B.p)) = fun g => (η g : Ql B.p) ^ n := by
    funext g; rw [MonoidHom.pow_apply, Units.val_pow_eq_pow_val]
  rw [e]; exact h.pow n

theorem join (hX : WeightCharacterExtends) (hL : CharacterWithExponentExists) (hV : PEv) : ArtinGalois.Fam.BlockValuations.WeightMinusOneCharacterExists := by
  unfold ArtinGalois.Fam.BlockValuations.WeightMinusOneCharacterExists
  intro _ _ _ B D A c _ hO _ h0 _
  obtain ⟨σ, hσ, hσE⟩ := exists_embedding_inducing_prime₂ A
  obtain ⟨v0, hv0P, hv0⟩ := exists_v0 A hσ hσE
  obtain ⟨μ, hμ⟩ := hL B D _ v0 hv0P hv0
  obtain ⟨j, hj, -⟩ := (h0 B D A).1
  obtain ⟨hinj, hfi⟩ := (h0 B D A).2 j hj
  obtain ⟨χ1, hχ1μ, hχ1m⟩ := hμ 1
  have hone : μ ^ 1 = μ := MonoidHom.ext fun x => by rw [MonoidHom.pow_apply, pow_one]
  rw [hone] at hχ1μ
  have hμc : Continuous fun x => (μ x : Ql B.p) := by
    have := χ1.cμ; rw [hχ1μ] at this; exact this
  obtain ⟨η, hηc, hηj⟩ := hX B D A j hj.1 hinj hfi μ hμc
  have hpow : ∀ n : ℕ, (η ^ n).comp j = μ ^ n := fun n => by
    refine MonoidHom.ext fun x => ?_
    rw [MonoidHom.comp_apply, MonoidHom.pow_apply, MonoidHom.pow_apply, ← hηj, MonoidHom.comp_apply]
  refine ⟨η, σ.comp (algebraMap D.F Qb), fun n => ⟨⟨pow_cont hηc n, ?_⟩, hV B D A c hO _ (pow_cont hηc n)⟩, ?_⟩
  · obtain ⟨χ, hχμ, -⟩ := hμ n
    exact ⟨j, χ, hj, by rw [hχμ, hpow]⟩
  · refine ⟨⟨j, χ1, hj, by rw [hχ1μ, hηj], hχ1m⟩,
      σ, A.Pv, hσ, rfl, hσE, rfl⟩

end ArtinGaloisProofs.ArithmeticCharacterExtension
