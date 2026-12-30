import Gln.ArtinConjecture.GaloisFields.NumberFields.ProsolubleField.FromCharacters
import Gln.ArtinConjecture.GaloisFields.NumberFields.ProsolubleField.ComplexEmbeddings

set_option autoImplicit false

open DworkFamily.St ArtinGalois.Data NumberField
open scoped Pointwise Classical

noncomputable section
namespace ArtinGaloisProofs.b1_omega

theorem prime_under {P : Ideal Zb} (hP : P.IsMaximal) : ∃ p : ℕ, p.Prime ∧ (p : Zb) ∈ P := by
  have hM : (P.under ℤ).IsMaximal := Ideal.IsMaximal.under ℤ P
  set m := Submodule.IsPrincipal.generator (P.under ℤ)
  have hm : P.under ℤ = Ideal.span {m} := (Ideal.span_singleton_generator (P.under ℤ)).symm
  have hm0 : m ≠ 0 := by
    intro h0
    rw [h0, Ideal.span_singleton_eq_bot.mpr rfl] at hm
    rw [hm] at hM
    have h2 := hM.eq_of_le (J := Ideal.span {(2 : ℤ)}) (by
      rw [Ne, Ideal.span_singleton_eq_top, Int.isUnit_iff]; omega) bot_le
    have h3 : (2 : ℤ) ∈ (⊥ : Ideal ℤ) := h2 ▸ Ideal.mem_span_singleton_self 2
    simp at h3
  have hpr : Prime m := by
    have := hM.isPrime
    rw [hm] at this
    exact (Ideal.span_singleton_prime hm0).mp this
  refine ⟨m.natAbs, Int.prime_iff_natAbs_prime.mp hpr, ?_⟩
  have hmem : (m.natAbs : ℤ) ∈ P.under ℤ := by
    rw [hm, Ideal.mem_span_singleton]
    exact Int.dvd_natAbs.mpr dvd_rfl
  rw [Ideal.mem_comap] at hmem
  simpa using hmem

theorem not_samePl {F' : Fld} {P Q : Ideal Zb} {p : ℕ} (hP : (p : Zb) ∈ P) (hQ : (p : Zb) ∉ Q) : ¬ LieOverSamePlace F' P Q := by
  intro h
  apply hQ
  have : ((p : 𝓞 F')) ∈ P.under (𝓞 F') := by rw [Ideal.mem_comap]; simpa using hP
  rw [h, Ideal.mem_comap] at this
  simpa using this

theorem natCast_notMem_smul {P : Ideal Zb} {p : ℕ} (hP : (p : Zb) ∉ P) (g : AbsGaloisRat) : (p : Zb) ∉ g • P := by
  rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem]
  have : g⁻¹ • (p : Zb) = p := map_natCast (MulSemiringAction.toRingHom AbsGaloisRat Zb g⁻¹) p
  rw [this]; exact hP

theorem smul_isMaximal {P : Ideal Zb} (hP : P.IsMaximal) (g : AbsGaloisRat) : (g • P).IsMaximal := by
  rw [Ideal.pointwise_smul_eq_comap]
  exact Ideal.comap_isMaximal_of_surjective _ (MulSemiringAction.toRingEquiv _ _ g⁻¹).surjective

theorem frob_dec' {P : Ideal Zb} (hP : P.IsMaximal) {φ : AbsGaloisRat} {q : ℕ} (hf : ∀ x : Zb, φ • x - x ^ q ∈ P) :
    φ ∈ DecompositionGroupAt P := by
  have hq : q ≠ 0 := by
    intro h0
    have := hf 0
    rw [h0, pow_zero, smul_zero, zero_sub, neg_mem_iff] at this
    exact hP.ne_top ((Ideal.eq_top_iff_one P).mpr this)
  have hle : φ • P ≤ P := by
    intro y hy
    rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem] at hy
    have h1 := hf (φ⁻¹ • y)
    rw [smul_inv_smul] at h1
    have h2 : (φ⁻¹ • y) ^ q ∈ P := Ideal.pow_mem_of_mem P hy _ (Nat.pos_of_ne_zero hq)
    have := P.add_mem h1 h2
    rwa [sub_add_cancel] at this
  exact (smul_isMaximal hP φ).eq_of_le hP.ne_top hle

theorem exists_reps (F N : Fld) [FiniteDimensional ℚ N] :
    ∃ gs : Finset AbsGaloisRat, (∀ g ∈ gs, g ∈ Gal F) ∧ ∀ g ∈ Gal F, ∃ g' ∈ gs, g'⁻¹ * g ∈ Gal N := by
  let res : AbsGaloisRat → (N →ₐ[ℚ] Qb) := fun g => ((g : Qb →ₐ[ℚ] Qb).comp N.val)
  let pick : (N →ₐ[ℚ] Qb) → AbsGaloisRat := fun σ => if h : ∃ g ∈ Gal F, res g = σ then Classical.choose h else 1
  refine ⟨Finset.univ.image pick, ?_, ?_⟩
  · intro g hg
    obtain ⟨σ, -, rfl⟩ := Finset.mem_image.mp hg
    simp only [pick]
    split_ifs with h
    · exact (Classical.choose_spec h).1
    · exact one_mem _
  · intro g hg
    have h : ∃ g' ∈ Gal F, res g' = res g := ⟨g, hg, rfl⟩
    refine ⟨pick (res g), Finset.mem_image_of_mem _ (Finset.mem_univ _), mem_Gal.mpr fun x hx => ?_⟩
    have hs := (Classical.choose_spec h).2
    have hx' : (pick (res g)) x = g x := by
      simp only [pick, dif_pos h]
      have := congrArg (fun f : N →ₐ[ℚ] Qb => f ⟨x, hx⟩) hs
      exact this
    rw [AlgEquiv.mul_apply, ← hx']
    simp

def placeReps (F' : Fld) (S : Finset (Ideal Zb)) : Finset (Ideal Zb) :=
  (S.image fun Q => Q.under (𝓞 F')).image fun v => if h : ∃ Q ∈ S, Q.under (𝓞 F') = v then Classical.choose h else ⊥

theorem placeReps_spec (F' : Fld) (S : Finset (Ideal Zb)) :
    (∀ R ∈ placeReps F' S, R ∈ S) ∧ (∀ R ∈ placeReps F' S, ∀ R' ∈ placeReps F' S, LieOverSamePlace F' R R' → R = R') ∧
    ∀ Q ∈ S, ∃ R ∈ placeReps F' S, LieOverSamePlace F' Q R := by
  have key : ∀ v, (∃ Q ∈ S, Q.under (𝓞 F') = v) →
      (if h : ∃ Q ∈ S, Q.under (𝓞 F') = v then Classical.choose h else ⊥) ∈ S ∧
      (if h : ∃ Q ∈ S, Q.under (𝓞 F') = v then Classical.choose h else ⊥).under (𝓞 F') = v := by
    intro v h
    rw [dif_pos h]
    exact Classical.choose_spec h
  refine ⟨?_, ?_, ?_⟩
  · intro R hR
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hR
    obtain ⟨Q, hQ, rfl⟩ := Finset.mem_image.mp hv
    exact (key _ ⟨Q, hQ, rfl⟩).1
  · intro R hR R' hR' h
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hR
    obtain ⟨Q, hQ, rfl⟩ := Finset.mem_image.mp hv
    obtain ⟨v', hv', rfl⟩ := Finset.mem_image.mp hR'
    obtain ⟨Q', hQ', rfl⟩ := Finset.mem_image.mp hv'
    have h1 := (key _ ⟨Q, hQ, rfl⟩).2
    have h2 := (key _ ⟨Q', hQ', rfl⟩).2
    unfold LieOverSamePlace at h
    rw [h1, h2] at h
    rw [h]
  · intro Q hQ
    refine ⟨_, Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ hQ), ?_⟩
    exact ((key _ ⟨Q, hQ, rfl⟩).2).symm

end ArtinGaloisProofs.b1_omega
