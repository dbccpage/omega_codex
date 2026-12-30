import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.KuriharaDefs
import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.ParallelSolutions.Basic
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.MeasureSystem
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.TwistDerivativesAtP.IntegralPushforward
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.TwistDerivativesAtP.MinorPadicPowers
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.TwistDerivativesAtP.AdicMembership
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.KuranishiAtP
open ArtinAllFields.EF.LocalAtP ArtinAllFields.EF ArtinAllFields ArtinSoluble ArtinSoluble.CA ArtinAllFields.Gal Filter IsLocalRing
open scoped TensorProduct
variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsScal p O] {D : Setting p} {S : D.K.Lev} {k : Kind O D}
variable {B : Type} [CommRing B] [IsCNL B] [Algebra O B] [PComplete p B]

theorem minor_twist (τ : Line k S) {χ : τ.T.LevelClassGroup →* Oˣ} (sm : Line.IsSmall χ) {Q : Polynomial B}
    (d : Q.IsDistinguishedAt (maximalIdeal B)) :
    ∃ Ψ : τ.T'.LevelClassGroup →* AdjoinRoot Q,
      (∀ (j : Fin (AdjoinRoot.powerBasis' d.monic).dim) (e : ℕ) (t : τ.T'.LevelClassGroup), ∀ᶠ t' in nhds t,
        (AdjoinRoot.powerBasis' d.monic).basis.repr (Ψ t') j - (AdjoinRoot.powerBasis' d.monic).basis.repr (Ψ t) j ∈ maximalIdeal B ^ e) ∧
      (∀ g, τ.lam (τ.T'.toCl g) = 1 → Ψ (τ.T'.toCl g) = algebraMap O _ (χ (τ.T.toCl g))) ∧
      Ψ (τ.T'.toCl (if k.dual then frob τ.q.1 else (frob τ.q.1)⁻¹)) = 1 + AdjoinRoot.root Q := by
  classical
  have hp : p.Prime := Fact.out
  have hpB : (p : B) ∈ maximalIdeal B := tw_p_mem p B PComplete.out
  have hloc : ∀ x ∈ maximalIdeal O, algebraMap O B x ∈ maximalIdeal B := fun x hx => tw_local hp hpB hx
  have h0 : τ.lam (τ.T'.toCl (frob τ.q.1)) = Multiplicative.ofAdd 1 := by
    apply Multiplicative.toAdd.injective
    rw [τ.lam_frob]
    rfl
  let lamM : τ.T'.LevelClassGroup →* Multiplicative ℤ_[p] := if k.dual then τ.lam.toMonoidHom else τ.lam.toMonoidHom⁻¹
  have hlamM : ∀ c, lamM c = if k.dual then τ.lam c else (τ.lam c)⁻¹ := by
    intro c
    by_cases hd : k.dual <;> simp [lamM, hd]
  have hfr : lamM (τ.T'.toCl (if k.dual then frob τ.q.1 else (frob τ.q.1)⁻¹)) = Multiplicative.ofAdd 1 := by
    rw [hlamM]
    by_cases hd : k.dual <;> simp [hd, h0]
  have hlamc : Continuous lamM := by
    by_cases hd : k.dual
    · have e : lamM = τ.lam.toMonoidHom := by simp [lamM, hd]
      rw [e]
      exact τ.lam.continuous
    · have e : lamM = τ.lam.toMonoidHom⁻¹ := by simp [lamM, hd]
      rw [e]
      exact τ.lam.continuous.inv
  have lT : τ.T ≤ τ.T' := τ.le'.le
  let res : τ.T'.LevelClassGroup →ₜ* τ.T.LevelClassGroup := Cl.map le_rfl lT
  have hres : ∀ g, res (τ.T'.toCl g) = τ.T.toCl g := fun g => congrArg τ.T.toCl (Subtype.ext (by simp))
  set fr := τ.T'.toCl (if k.dual then frob τ.q.1 else (frob τ.q.1)⁻¹) with hfr_def
  set c0 : O := (((χ (res fr))⁻¹ : Oˣ) : O) with hc0_def
  set u : AdjoinRoot Q := (1 + AdjoinRoot.root Q) * algebraMap O (AdjoinRoot Q) c0 with hu_def
  have hu : u - 1 ∈ Ideal.span {AdjoinRoot.root Q} ⊔ (maximalIdeal B).map (algebraMap B (AdjoinRoot Q)) := by
    have hc : c0 - 1 ∈ maximalIdeal O := by
      have h1 := sm (res fr)⁻¹
      rwa [map_inv] at h1
    have e : u - 1 = AdjoinRoot.root Q * algebraMap O (AdjoinRoot Q) c0 +
        algebraMap B (AdjoinRoot Q) (algebraMap O B (c0 - 1)) := by
      rw [hu_def, ← IsScalarTower.algebraMap_apply, map_sub, map_one]
      ring
    rw [e]
    exact Ideal.add_mem _ (Ideal.mem_sup_left (Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)))
      (Ideal.mem_sup_right (Ideal.mem_map_of_mem _ (hloc _ hc)))
  obtain ⟨P, hP1, hPc⟩ := minor_zpow (p := p) d u hu
  set Mi : Ideal (AdjoinRoot Q) := (maximalIdeal B).map (algebraMap B (AdjoinRoot Q)) with hMi
  have hcoord := tw_mem_map_pow_iff (AdjoinRoot.powerBasis' d.monic).basis (maximalIdeal B)
  let χB : τ.T.LevelClassGroup →* Bˣ := (Units.map (algebraMap O B).toMonoidHom).comp χ
  have hχB : ∀ g, ((χB g : Bˣ) : B) - 1 ∈ maximalIdeal B := by
    intro g
    have h1 := hloc _ (sm g)
    rwa [map_sub, map_one] at h1
  have hA := Iwasawa.AdicCont.of_sub_one_mem (p := p) hpB hχB
  let χA : τ.T'.LevelClassGroup →* AdjoinRoot Q :=
    ((algebraMap O (AdjoinRoot Q)).toMonoidHom.comp (Units.coeHom O)).comp (χ.comp res.toMonoidHom)
  have hχA : ∀ t, χA t = algebraMap B (AdjoinRoot Q) ((χB (res t) : Bˣ) : B) := by
    intro t
    simp [χA, χB, IsScalarTower.algebraMap_apply O B (AdjoinRoot Q)]
  refine ⟨χA * P.comp lamM, ?_, ?_, ?_⟩
  · intro j e t
    have hPe : ∀ᶠ t' in nhds t, P (lamM t') - P (lamM t) ∈ Mi ^ e := by
      have h1 : ∀ᶠ s in nhds (lamM t), ∀ i, (AdjoinRoot.powerBasis' d.monic).basis.repr (P s) i -
          (AdjoinRoot.powerBasis' d.monic).basis.repr (P (lamM t)) i ∈ maximalIdeal B ^ e :=
        Filter.eventually_all.mpr fun i => hPc i e (lamM t)
      filter_upwards [(hlamc.tendsto t).eventually h1] with t' ht'
      rw [hcoord]
      intro i
      simpa using ht' i
    have hχe : ∀ᶠ t' in nhds t, χA t' - χA t ∈ Mi ^ e := by
      obtain ⟨U, hU⟩ := hA e
      have hopen : IsOpen {c' : τ.T'.LevelClassGroup | res c' * (res t)⁻¹ ∈ (U : Set τ.T.LevelClassGroup)} :=
        U.isOpen.preimage (res.continuous.mul continuous_const)
      filter_upwards [hopen.mem_nhds (by simp)] with t' ht'
      have e1 : ((χB (res t') : Bˣ) : B) - χB (res t) =
          (χB (res t) : B) * ((χB (res t' * (res t)⁻¹) : B) - 1) := by
        rw [map_mul, map_inv, Units.val_mul]
        linear_combination (-((χB (res t') : Bˣ) : B)) * Units.mul_inv (χB (res t))
      rw [hχA, hχA, ← map_sub, e1, ← Ideal.map_pow]
      exact Ideal.mem_map_of_mem _ (Ideal.mul_mem_left _ _ (hU _ ht'))
    filter_upwards [hPe, hχe] with t' h1 h2
    have h3 : (χA * P.comp lamM) t' - (χA * P.comp lamM) t ∈ Mi ^ e := by
      simp only [MonoidHom.mul_apply, MonoidHom.comp_apply]
      have e2 : χA t' * P (lamM t') - χA t * P (lamM t) =
          χA t' * (P (lamM t') - P (lamM t)) + (χA t' - χA t) * P (lamM t) := by ring
      rw [e2]
      exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ h1) (Ideal.mul_mem_right _ _ h2)
    rw [hcoord] at h3
    simpa using h3 j
  · intro g hg
    have e : lamM (τ.T'.toCl g) = 1 := by
      rw [hlamM, hg]
      simp
    simp [χA, e, hres]
  · show χA fr * P (lamM fr) = 1 + AdjoinRoot.root Q
    rw [hfr, hP1, hu_def, hc0_def]
    simp only [χA, MonoidHom.comp_apply, Units.coeHom_apply,
      RingHom.toMonoidHom_eq_coe, MonoidHom.coe_coe, ContinuousMonoidHom.coe_toMonoidHom]
    rw [mul_left_comm, ← map_mul, Units.mul_inv, map_one, mul_one]

end ArtinAllFieldsProofs.KuranishiAtP
