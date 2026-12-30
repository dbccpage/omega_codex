import Gln.ArtinConjecture.AllFieldsProofs.EveryField.Automorphy.SatakeParameters.FrobeniusStatement
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.EfAuto
open NumberField
open scoped Pointwise

namespace FrobAux
variable {K : DworkFamily.St.Fld}

lemma gal_fix {g : DworkFamily.St.AbsGaloisRat} (hg : g ∈ DworkFamily.St.Gal K) {x : DworkFamily.St.Qb} (hx : x ∈ K) : g x = x :=
  (IntermediateField.mem_fixingSubgroup_iff K g).1 hg x hx

lemma trans_primes (P Q : Ideal DworkFamily.St.Zb) [P.IsPrime] [Q.IsPrime]
    (h : P.under (𝓞 K) = Q.under (𝓞 K)) : ∃ g ∈ DworkFamily.St.Gal K, Q = g • P := by
  let G := DworkFamily.St.Gal K
  let : TopologicalSpace DworkFamily.St.Zb := ⊥
  have : DiscreteTopology DworkFamily.St.Zb := ⟨rfl⟩
  have : SMulCommClass G (𝓞 K) DworkFamily.St.Zb := ⟨fun g a x => by
    have ha : (g : DworkFamily.St.AbsGaloisRat) • algebraMap (𝓞 K) DworkFamily.St.Zb a = algebraMap (𝓞 K) DworkFamily.St.Zb a :=
      NumberField.RingOfIntegers.ext (gal_fix g.2 (a : K).2)
    rw [Algebra.smul_def, Algebra.smul_def, Subgroup.smul_def, Subgroup.smul_def, smul_mul', ha]⟩
  have : Algebra.IsInvariant (𝓞 K) DworkFamily.St.Zb G := ⟨fun x hx => by
    have hm : (x : DworkFamily.St.Qb) ∈ K := by
      rw [← InfiniteGalois.fixedField_fixingSubgroup K, IntermediateField.mem_fixedField_iff]
      exact fun g hg => congrArg (fun y : DworkFamily.St.Zb => (y : DworkFamily.St.Qb)) (hx ⟨g, hg⟩)
    have hi : IsIntegral ℤ (⟨(x : DworkFamily.St.Qb), hm⟩ : K) :=
      (isIntegral_algHom_iff (K.val.restrictScalars ℤ) K.val.injective).1 x.2
    exact ⟨⟨⟨_, hm⟩, hi⟩, NumberField.RingOfIntegers.ext rfl⟩⟩
  have : CompactSpace G :=
    isCompact_iff_compactSpace.1 (InfiniteGalois.fixingSubgroup_isClosed K).isCompact
  have : ContinuousSMul G DworkFamily.St.Zb := by
    rw [continuousSMul_iff_stabilizer_isOpen]
    intro x
    have h := (stabilizer_isOpen_of_isIntegral (K := ℚ) (L := DworkFamily.St.Qb) (x : DworkFamily.St.Qb)).preimage
      (continuous_subtype_val (p := fun g => g ∈ DworkFamily.St.Gal K))
    convert h using 1
    ext g
    simp only [SetLike.mem_coe, MulAction.mem_stabilizer_iff, Set.mem_preimage]
    exact ⟨fun h => congrArg (fun y : DworkFamily.St.Zb => (y : DworkFamily.St.Qb)) h, fun h => NumberField.RingOfIntegers.ext h⟩
  obtain ⟨g, hg⟩ := Algebra.IsInvariant.exists_smul_of_under_eq_of_profinite (G := G) P Q h
  exact ⟨g, g.2, hg⟩

lemma under_smul_of_mem_galoisGroup {σ : DworkFamily.St.AbsGaloisRat} (hσ : σ ∈ DworkFamily.St.Gal K) (P : Ideal DworkFamily.St.Zb) :
    (σ • P).under (𝓞 K) = P.under (𝓞 K) := by
  ext a
  have ha : σ⁻¹ • algebraMap (𝓞 K) DworkFamily.St.Zb a = algebraMap (𝓞 K) DworkFamily.St.Zb a :=
    NumberField.RingOfIntegers.ext (gal_fix ((DworkFamily.St.Gal K).inv_mem hσ) (a : K).2)
  simp only [Ideal.under, Ideal.mem_comap, Ideal.mem_pointwise_smul_iff_inv_smul_mem, ha]

lemma isFrob_conj {σ g : DworkFamily.St.AbsGaloisRat} {P : Ideal DworkFamily.St.Zb} (hσ : σ ∈ DworkFamily.St.Gal K) (hg : DworkFamily.St.IsFrob K P g) :
    DworkFamily.St.IsFrob K (σ • P) (σ * g * σ⁻¹) := by
  refine ⟨(DworkFamily.St.Gal K).mul_mem ((DworkFamily.St.Gal K).mul_mem hσ hg.1) ((DworkFamily.St.Gal K).inv_mem hσ), fun x => ?_⟩
  have hq : DworkFamily.St.qN K (σ • P) = DworkFamily.St.qN K P := by rw [DworkFamily.St.qN, DworkFamily.St.qN, under_smul_of_mem_galoisGroup hσ]
  have h := Ideal.smul_mem_pointwise_smul σ _ P (hg.2 (σ⁻¹ • x))
  rwa [smul_sub, smul_pow', smul_inv_smul, smul_smul, smul_smul, ← hq] at h

lemma frob_fix {g : DworkFamily.St.AbsGaloisRat} {P : Ideal DworkFamily.St.Zb} (hP : P.IsMaximal) (hg : DworkFamily.St.IsFrob K P g) : g • P = P := by
  have hq : DworkFamily.St.qN K P ≠ 0 := fun h0 => by
    have h := hg.2 0
    rw [smul_zero, h0, pow_zero, zero_sub, neg_mem_iff] at h
    exact hP.ne_top ((Ideal.eq_top_iff_one P).2 h)
  have hle : ∀ x ∈ P, g • x ∈ P := fun x hx => by
    simpa using P.add_mem (hg.2 x) (Ideal.pow_mem_of_mem P hx _ (Nat.pos_of_ne_zero hq))
  have h1 : P ≤ g⁻¹ • P := fun x hx => Ideal.mem_inv_pointwise_smul_iff.2 (hle x hx)
  have h2 : g⁻¹ • P ≠ ⊤ := fun ht => by
    have h := Ideal.mem_inv_pointwise_smul_iff.1 (ht ▸ Submodule.mem_top : (1 : DworkFamily.St.Zb) ∈ g⁻¹ • P)
    rw [smul_one] at h
    exact hP.ne_top ((Ideal.eq_top_iff_one P).2 h)
  have h3 : g⁻¹ • P = P := (hP.eq_of_le h2 h1).symm
  conv_lhs => rw [← h3, smul_inv_smul]

lemma frob_diff {g g' : DworkFamily.St.AbsGaloisRat} {P : Ideal DworkFamily.St.Zb} (hP : P.IsMaximal) (hg : DworkFamily.St.IsFrob K P g)
    (hg' : DworkFamily.St.IsFrob K P g') : g'⁻¹ * g ∈ DworkFamily.St.Ine P ⊓ DworkFamily.St.Gal K := by
  refine ⟨fun x => ?_, (DworkFamily.St.Gal K).mul_mem ((DworkFamily.St.Gal K).inv_mem hg'.1) hg.1⟩
  have h : g • x - g' • x ∈ P := by simpa using P.sub_mem (hg.2 x) (hg'.2 x)
  have hfix : g'⁻¹ • P = P := by
    conv_lhs => rw [← frob_fix hP hg', inv_smul_smul]
  have h' := Ideal.smul_mem_pointwise_smul g'⁻¹ _ P h
  rw [hfix, smul_sub, inv_smul_smul, smul_smul] at h'
  exact h'

end FrobAux

theorem s5Frob_core {p : ℕ} [Fact p.Prime] {K : DworkFamily.St.Fld} {m : ℕ} {r : DworkFamily.St.Rep p m}
    {P P' : Ideal DworkFamily.St.Zb} {g g' : DworkFamily.St.AbsGaloisRat} (hr : DworkFamily.St.IsRep K r) (hP : P.IsMaximal) (hP' : P'.IsMaximal)
    (hu : P.under (𝓞 K) = P'.under (𝓞 K)) (hU' : RegularReciprocity.St.UnrAt K P' r) (hg : DworkFamily.St.IsFrob K P g)
    (hg' : DworkFamily.St.IsFrob K P' g') : (r g⁻¹).val.charpoly = (r g'⁻¹).val.charpoly := by
  have := hP.isPrime
  have := hP'.isPrime
  obtain ⟨σ, hσ, hPP⟩ := FrobAux.trans_primes P P' hu
  have hc : DworkFamily.St.IsFrob K P' (σ * g * σ⁻¹) := hPP ▸ FrobAux.isFrob_conj hσ hg
  have hi := FrobAux.frob_diff hP' hc hg'
  have hmul := hr.1
  have hσ' := (DworkFamily.St.Gal K).inv_mem hσ
  have hgi := (DworkFamily.St.Gal K).inv_mem hg.1
  have hgi' := (DworkFamily.St.Gal K).inv_mem hg'.1
  have h1 : r 1 = 1 := by
    have h := hmul 1 (DworkFamily.St.Gal K).one_mem 1 (DworkFamily.St.Gal K).one_mem
    rw [mul_one] at h
    exact mul_eq_left.1 h.symm
  have hinv : r σ⁻¹ = (r σ)⁻¹ := eq_inv_of_mul_eq_one_right (by rw [← hmul σ hσ _ hσ', mul_inv_cancel, h1])
  have e : r g'⁻¹ = r σ * r g⁻¹ * (r σ)⁻¹ := calc
    r g'⁻¹ = r (g'⁻¹ * (σ * g * σ⁻¹))⁻¹ * r g'⁻¹ := by
      rw [hU' _ ((DworkFamily.St.Ine P' ⊓ DworkFamily.St.Gal K).inv_mem hi), one_mul]
    _ = r (σ * g⁻¹ * σ⁻¹) := by
      rw [← hmul _ ((DworkFamily.St.Gal K).inv_mem hi.2) _ hgi']
      exact congrArg r (by group)
    _ = r σ * r g⁻¹ * (r σ)⁻¹ := by
      rw [hmul _ ((DworkFamily.St.Gal K).mul_mem hσ hgi) _ hσ', hmul _ hσ _ hgi, hinv]
  rw [e]
  simp

theorem s5Frob_holds : S5Frob :=
  fun _ _ _ _ _ _ _ _ _ _ hP hP' hr hu _ hU' hg hg' => s5Frob_core hr hP hP' hu hU' hg hg'

end ArtinAllFieldsProofs.EfAuto
