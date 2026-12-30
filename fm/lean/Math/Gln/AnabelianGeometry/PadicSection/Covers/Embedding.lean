import Gln.AnabelianGeometry.PadicSection.Covers.Statements
import Gln.AnabelianGeometry.PadicSection.Covers.Basic
import Gln.AnabelianGeometry.PadicSection.Covers.EmbeddingCocycle
import Gln.AnabelianGeometry.PadicSection.Basic.Places

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.PadicSection.Covers
open SectionsAndComplements.FunctionField₂ IsLocalRing Forms Curve
open scoped Pointwise

namespace Embedding
variable {p : ℕ} [Fact p.Prime] {Q : Type} [Group Q]

theorem exists_isEtaleClass (hco : CoordinateStep) (has : ArtinSchreierStep) [Finite Q] {κ R : Type}
    [Field κ] [IsAlgClosed κ] [CharP κ p] [Field R] [Algebra κ R] [CharP R p] (hR : IsCurve κ R)
    {act : Q →* R ≃ₐ[κ] R} (free : ActsFreely act) {c : Q → Q → ZMod p} (hc : IsCocycle c) :
    ∃ (a : R) (b : Q → R), IsEtaleClass p κ a ∧ (∀ σ, act σ a - a = b σ ^ p - b σ) ∧
      ∀ σ τ, ofPrimeField p R (c σ τ) = b σ + act σ (b τ) - b (σ * τ) := by
  classical
  obtain ⟨_, _, _, -⟩ := hco κ R hR
  let _ := Fintype.ofFinite Q
  let _ : MulSemiringAction Q R := .compHom R act
  have mem (σ : Q) (P : ValuationSubring R) (a : R) : a ∈ σ⁻¹ • P ↔ σ • a ∈ P :=
    ValuationSubring.mem_inv_pointwise_smul_iff
  have inj {P : ValuationSubring R} (hP : IsPlace κ P) {σ τ : Q} (h : σ⁻¹ • P = τ⁻¹ • P) : σ = τ :=
    mul_inv_eq_one.1 <| free _ P hP fun a => by
      change (σ * τ⁻¹) • a ∈ P ↔ _
      rw [mul_smul, ← mem, h, mem, smul_inv_smul]
  have : FaithfulSMul Q R := ⟨fun h => by
    obtain ⟨P⟩ := (AbsoluteGrothendieck.ClassGroupPTorsion.C.infinite_places (k := κ) (F := R)).nonempty
    exact inj (P := P.1) ⟨P.2.2, P.2.1⟩ (SetLike.ext fun a => by rw [mem, mem, h])⟩
  obtain ⟨a, b, hab, hb⟩ := hc.exists_coboundary R
  obtain ⟨rep, hrep, hinv⟩ : ∃ rep : ValuationSubring R → ValuationSubring R,
      (∀ P, ∃ σ : Q, σ • P = rep P) ∧ ∀ (σ : Q) P, rep (σ • P) = rep P :=
    ⟨fun P => (Quotient.mk (MulAction.orbitRel Q _) P).out,
      Quotient.mk_out (s := MulAction.orbitRel Q _),
      fun σ P => congrArg Quotient.out (Quotient.sound ⟨σ, rfl⟩)⟩
  obtain ⟨f, hf⟩ := has p κ R (fun P => if P = rep P then a else 0) hR <|
    ((AbsoluteGrothendieck.ClassGroupPTorsion.C.finite_setOf_poles₃ (k := κ) a).image (·.1)).subset fun P ⟨hP, h⟩ =>
      ⟨⟨P, hP.mem, hP.ne⟩, fun ha => h (by split_ifs; exacts [ha, zero_mem _]), rfl⟩
  refine ⟨a - ∑ σ : Q, σ • f, b, fun P hP => ?_, fun σ => ?_, hb⟩
  · have place (σ : Q) : IsPlace κ (σ⁻¹ • P) :=
      ⟨fun h => hP.ne (top_unique fun x _ => by
        simpa using (mem σ P (σ⁻¹ • x)).1 (h ▸ ValuationSubring.mem_top _)),
        fun x => (mem _ _ _).2 (((act σ).commutes x).symm ▸ hP.mem x : act σ _ ∈ P)⟩
    choose h hh using fun σ : Q => hf _ (place σ)
    obtain ⟨τ, hτ⟩ := hrep P
    have unique (σ : Q) : σ⁻¹ • P = rep (σ⁻¹ • P) ↔ σ = τ⁻¹ := by
      rw [hinv, ← hτ]
      exact ⟨fun e => inj hP (by rwa [inv_inv]), fun e => by rw [e, inv_inv]⟩
    refine ⟨∑ σ : Q, σ • h σ - b τ⁻¹, ?_⟩
    convert sum_mem (t := Finset.univ) fun σ _ => (mem _ _ _).1 (hh σ) using 1
    simp only [unique, smul_sub, smul_ite, smul_zero, smul_pow', Finset.sum_sub_distrib,
      Finset.sum_ite_eq', Finset.mem_univ, if_true, sub_pow_char, sum_pow_char]
    linear_combination -hab τ⁻¹
  · change σ • (a - ∑ σ : Q, σ • f) - _ = _
    rw [smul_sub, smul_trace, ← hab, sub_sub_sub_cancel_right]

variable {X : Curve p} {v : ValuationSubring X.Ω} {B Y Y' : X.Cover} {ρ : geometricGroup X B →* Q}

theorem exists_fibreMap (h : Y ⊔ X.geometric ≤ Y' ⊔ X.geometric) :
    ∃ j : SpecialFibre X Y v →+* SpecialFibre X Y' v,
      ∀ f ∈ Y ⊔ X.geometric, j (reduce X Y v f) = reduce X Y' v f := by
  let i : integers X Y v →+* integers X Y' v :=
    (IntermediateField.inclusion h).toRingHom.restrict _ _ fun _ hf => hf
  refine ⟨Ideal.Quotient.lift _ ((residue _).comp i) fun f hf => ?_, fun f hf => ?_⟩
  · rw [← residue_eq_zero_iff, ← reduce_coe, reduce_eq_zero_iff f.1.2 f.2] at hf
    exact (reduce_coe (i f)).symm.trans ((reduce_eq_zero_iff (h f.1.2) f.2).2 hf)
  by_cases hv : f ∈ v
  · rw [reduce_eq hf hv, reduce_eq (h hf) hv]
    rfl
  · simp only [reduce, hv, and_false, dite_false]
    exact map_zero _

theorem exists_galoisClosure {Q' : Type} [Group Q'] {χ : geometricGroup X Y →* Q'}
    (hρ : IsUnramified v ρ) (hY : IsCoverOf ρ Y) (hχ : IsUnramified v χ)
    (unique : ∀ σ : X.Galois, σ • v ∈ X.fibre (Y ⊔ X.geometric) v) :
    ∃ (Q₁ : Type) (_ : Group Q₁) (ρ₁ : geometricGroup X B →* Q₁), Function.Surjective ρ₁ ∧
      IsUnramified v ρ₁ ∧ ∀ σ, ρ₁ σ = 1 → ∃ τ, χ τ = 1 ∧ τ.1 = σ.1 := by
  let N := ((χ.ker.map (geometricGroup X Y).subtype).subgroupOf (geometricGroup X B)).normalCore
  refine ⟨_, inferInstance, QuotientGroup.mk' N, QuotientGroup.mk'_surjective N, ⟨?_, fun σ hσ => ?_⟩,
    fun σ hσ => Subgroup.normalCore_le _ ((QuotientGroup.eq_one_iff σ).1 hσ)⟩
  · obtain ⟨Z, hZ, hk⟩ := hχ.etale
    obtain ⟨M, hle, hM, _⟩ := (hZ.sup hY.isEtale).exists_isGalois
    refine ⟨M, hM, fun σ hσ => (QuotientGroup.eq_one_iff σ).2 fun τ => ?_⟩
    have := mem_fixingSubgroup_sup.1
      (le_iff_fixingSubgroup_le.1 hle ((normal_fixingSubgroup M).conj_mem _ hσ τ.1))
    exact ⟨⟨_, mem_geometricGroup.2 ⟨this.2, (mem_geometricGroup.1 (τ * σ * τ⁻¹).2).2⟩⟩,
      hk _ this.1, rfl⟩
  · refine (QuotientGroup.eq_one_iff σ).2 fun τ => ?_
    obtain ⟨μ, hμ, e⟩ := mem_fibre_iff_smul.1 (mem_fibre_comm.1 (unique τ.1))
    lift μ to geometricGroup X Y using hμ
    obtain ⟨ν, hν⟩ : ∃ ν : geometricGroup X Y, ν.1 = (τ * σ * τ⁻¹).1 :=
      ⟨⟨_, (hY.mem_geometricGroup_iff (τ * σ * τ⁻¹)).2 (by simp [hρ.inertia σ hσ])⟩, rfl⟩
    have := hχ.inertia (μ * ν * μ⁻¹) <| by
      simpa only [Subgroup.coe_mul, Subgroup.coe_inv, hν, e] using
        inertial_conj (inertial_conj hσ τ.1) μ.1
    rw [χ.map_mul, χ.map_mul, χ.map_inv, conj_eq_one_iff] at this
    exact ⟨ν, this, hν⟩

theorem charP_specialFibre (hgood : GoodAtStep) (h : IsSmoothAt X v Y) :
    CharP (SpecialFibre X Y v) p :=
  have := (hgood p X v Y h).2.1
  charP_of_injective_algebraMap (algebraMap (primeClosure (SpecialFibre X Y v)) _).injective p

theorem exists_unramified_splitting (hco : CoordinateStep) (has : ArtinSchreierStep)
    (hgood : GoodAtStep) (hdeck : DeckActionStep) (hlift : LiftStep) [Finite Q] (hB : IsSmoothAt X v B)
    (hρ : IsUnramified v ρ) (onto : Function.Surjective ρ) {c : Q → Q → ZMod p} (hc : IsCocycle c) :
    ∃ (Q₁ : Type) (_ : Group Q₁) (ρ₁ : geometricGroup X B →* Q₁) (f : geometricGroup X B → ZMod p),
      IsUnramified v ρ₁ ∧ (∀ σ, ρ₁ σ = 1 → f σ = f 1) ∧
      ∀ σ τ, c (ρ σ) (ρ τ) = f σ + f τ - f (σ * τ) := by
  have etale : X.IsEtale B := let ⟨_, _, h⟩ := hB; h.isEtale
  obtain ⟨Y, hY⟩ := hρ.exists_isCoverOf etale
  obtain ⟨smooth, act, free, hact, -⟩ := hdeck p X v B Y Q ρ hB hρ hY onto
  obtain ⟨_, _, g, -, good⟩ := hgood p X v Y smooth
  have := charP_specialFibre hgood smooth
  obtain ⟨a, b, ha, hab, hb⟩ := exists_isEtaleClass hco has good.isCurve free hc
  obtain ⟨a, haY, hav, rfl⟩ := reduce_surjective a
  obtain ⟨χ, y, hχ, hyv, hya, hy, -⟩ := hlift p X v Y a smooth haY hav ha
  obtain ⟨Q₁, _, ρ₁, onto₁, hρ₁, hker⟩ := exists_galoisClosure hρ hY hχ good.unique
  obtain ⟨Y₁, hY₁⟩ := hρ₁.exists_isCoverOf etale
  obtain ⟨smooth₁, act₁, -, hact₁, -⟩ := hdeck p X v B Y₁ Q₁ ρ₁ hB hρ₁ hY₁ onto₁
  have := charP_specialFibre hgood smooth₁
  have ker_le (σ : geometricGroup X B) (h : ρ₁ σ = 1) : ρ σ = 1 :=
    let ⟨τ, _, e⟩ := hker σ h
    (hY.mem_geometricGroup_iff σ).1 (e ▸ τ.2)
  have le : Y ⊔ X.geometric ≤ Y₁ ⊔ X.geometric := fun f hf =>
    hY₁.mem_sup_iff.2 fun σ h => hY.mem_sup_iff.1 hf σ (ker_le σ h)
  have hyY : y ∈ Y₁ ⊔ X.geometric := hY₁.mem_sup_iff.2 fun σ h =>
    let ⟨τ, hτ, e⟩ := hker σ h
    e ▸ hy τ hτ
  obtain ⟨j, hj⟩ := exists_fibreMap (v := v) le
  have root : reduce X Y₁ v y ^ p - reduce X Y₁ v y = j (reduce X Y v a) := by
    rwa [hj a haY, ← reduce_pow hyY hyv, ← reduce_sub (pow_mem hyY p) (pow_mem hyv p) hyY hyv,
      reduce_eq_iff (sub_mem (pow_mem hyY p) hyY) (sub_mem (pow_mem hyv p) hyv) (le haY) hav]
  have equivariant (σ : geometricGroup X B) (x) : act₁ (ρ₁ σ) (j x) = j (act (ρ σ) x) := by
    obtain ⟨f, hf, -, rfl⟩ := reduce_surjective x
    rw [hj f hf, hact₁, hact, hj _ (hY.apply_mem σ hf)]
  obtain ⟨f, hf⟩ := exists_splitting act act₁ ker_le j equivariant root hab hb
  exact ⟨Q₁, _, ρ₁, f, hρ₁, hf⟩

end Embedding

theorem embeddingStep_of (hco : CoordinateStep) (has : ArtinSchreierStep) (hgood : GoodAtStep)
    (hdeck : DeckActionStep) (hlift : LiftStep) : EmbeddingStep := by
  intro p _ X v B E Q _ _ _ π ρ hB hπ central card hρ
  have : Finite Q := .of_surjective π hπ
  obtain ⟨c, hc, lift⟩ := Embedding.exists_cocycle π hπ central card
  obtain ⟨Q₁, _, ρ₁, f, hρ₁, hker, hf⟩ := Embedding.exists_unramified_splitting hco has hgood hdeck hlift
    hB (hρ.mono (ρ' := ρ.rangeRestrict) fun _ h => Subtype.ext h) ρ.rangeRestrict_surjective
    (c := fun σ τ => c σ τ) fun σ τ υ => hc σ τ υ
  obtain ⟨ρ', e, h⟩ := lift _ ρ f hf
  exact ⟨ρ', e, (hρ.prod hρ₁).mono fun σ hσ =>
    h σ (congrArg Prod.fst hσ) (hker σ (congrArg Prod.snd hσ))⟩

end MainClauses.AnabelianReciprocity.PadicSection.Covers
