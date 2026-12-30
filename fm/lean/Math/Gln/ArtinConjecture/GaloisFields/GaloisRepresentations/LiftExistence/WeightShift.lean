import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.PolarisedLifts.ComplexConjugation
import Gln.ArtinConjecture.GaloisFields.Statements.Automorphy.FormsCorrespondence
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.BasePoint.WeightStep
import Gln.Functoriality.SmallRank.AutomorphicForms.DworkAutomorphy.InducedCharacter
import Gln.Functoriality.SmallRank.PadicHodgeTheory.PotentialDiagonalisability.Main02
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.LiftExistence.ShiftRelation
set_option autoImplicit false
open scoped Matrix Classical Pointwise
open DworkFamily.St ArtinGalois.Data ArtinGalois.Lift

noncomputable section
namespace ArtinGaloisProofs.B3pre1

section data
variable {p : ℕ} [Fact p.Prime] {d1 : I1} {d2 : I2 d1} {d3 : I3 p d1 d2} {d4 : I4 d3} {d5 : I5 d4} {d6 : I6 d5}
  {d7 : I7 d6} {d8 : I8 d7}

def eIdx (d8 : I8 d7) : ZMod p ≃ Fin p :=
  (Equiv.ofBijective _ (idx_bij (d6 := d6) (d7 := d7) (d8 := d8))).symm

theorem eIdx_spec (a : ZMod p) : d6.c (d8.s (eIdx d8 a)) = a := by
  unfold eIdx
  exact (Equiv.ofBijective (fun x : Fin p => d6.c (d8.s x)) idx_bij).apply_symm_apply a

theorem eIdx_c (z : Fin p) : eIdx d8 (d6.c (d8.s z)) = z := by
  unfold eIdx
  exact (Equiv.ofBijective _ _).symm_apply_apply z

theorem one_comp' (f : Qb →+* Ql p) : ((1 : Γ p) : Ql p →+* Ql p).comp f = f := RingHom.ext fun _ => rfl

theorem sigma0_ex : ∃ σ0 : Qb →+* Ql p, Ind σ0 d3.v0 ∧ ∀ z ∈ d2.E, σ0 z = d3.j z := by
  haveI := d3.o0.1.isPrime
  haveI := (RegularReciprocity.PadicHodgeComparison.ind_max (RegularReciprocity.PadicHodgeComparison.ctx p) d3.hP).1.isPrime
  obtain ⟨g, hg, hPg⟩ := CharactersWithLocalConditions.trans_primes d2.E d3.v0 d3.P d3.e0
  refine ⟨d3.j.comp (g : Qb →+* Qb), ?_, fun z hz => ?_⟩
  · have h := DworkFamily.CyclotomicCyclicStep.ind_comp d3.hP g
    rw [hPg, inv_smul_smul] at h
    exact h
  · show d3.j (g z) = d3.j z
    rw [CharactersWithLocalConditions.mem_Gal.1 hg z hz]

theorem dist_inj {τ : Qb →+* Ql p} (hτ : Ind τ d3.v0) :
    Function.Injective fun a : Fin p => d8.w (τ.comp (d8.s a : Qb →+* Qb)) := by
  have h := d8.dist d3.v0 d3.o0 (Or.inl rfl) τ hτ
  have hnd : (stepWeights d3.b d4.κ).Nodup := by
    unfold stepWeights
    exact (Finset.nodup _).map (mul_left_injective₀ (Nat.cast_ne_zero.2 d4.pos.ne'))
  rw [← h] at hnd
  intro a b hab
  exact Multiset.inj_on_of_nodup_map hnd a (by simp) b (by simp) hab

variable (d9 : I9 d8)

theorem w_eq_of {σ : Qb →+* Ql p} {Q : Ideal Zb} (hσ : Ind σ Q) (hE : ∀ z ∈ d2.E, σ z = d3.j z) {x y : Fin p}
    (hall : ∀ g ∈ H0 d9, vertexCharacter d8 x g = vertexCharacter d8 y g) :
    d8.w (σ.comp (d8.s x : Qb →+* Qb)) = d8.w (σ.comp (d8.s y : Qb →+* Qb)) := by
  have e := ht_eq (ht_v d9 hσ hE x) (ht_v d9 hσ hE y) (isOpen_localGaloisSubgroup₂ hσ (fd_H0 d9)) (fun γ hγ => by
    have hg : res σ γ ∈ H0 d9 := ((RegularReciprocity.PadicHodgeComparison.mem_locR).1 hγ).2
    apply Units.ext
    ext i j
    rw [Fin.fin_one_eq_zero i, Fin.fin_one_eq_zero j]
    exact (hall _ hg).symm)
  simp only [one_comp', Multiset.singleton_inj, neg_inj] at e
  exact e

theorem w_rel_of {σ : Qb →+* Ql p} {Q : Ideal Zb} (hσ : Ind σ Q) (hE : ∀ z ∈ d2.E, σ z = d3.j z)
    {x y x' y' : Fin p} (hall : ∀ g ∈ H0 d9, vertexCharacter d8 x g * vertexCharacter d8 y' g = vertexCharacter d8 x' g * vertexCharacter d8 y g) :
    d8.w (σ.comp (d8.s x : Qb →+* Qb)) + d8.w (σ.comp (d8.s y' : Qb →+* Qb)) =
      d8.w (σ.comp (d8.s x' : Qb →+* Qb)) + d8.w (σ.comp (d8.s y : Qb →+* Qb)) := by
  have h1 := ht_mul (ht_v d9 hσ hE x) (ht_v d9 hσ hE y')
  have h2 := ht_mul (ht_v d9 hσ hE x') (ht_v d9 hσ hE y)
  have e := ht_eq h1 h2 (isOpen_localGaloisSubgroup₂ hσ (fd_H0 d9)) (fun γ hγ => by
    have hg : res σ γ ∈ H0 d9 := ((RegularReciprocity.PadicHodgeComparison.mem_locR).1 hγ).2
    apply Units.ext
    ext i j
    rw [Fin.fin_one_eq_zero i, Fin.fin_one_eq_zero j]
    simp only [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_one]
    exact (hall _ hg).symm)
  simp only [one_comp', Multiset.singleton_bind, Multiset.map_singleton, Multiset.singleton_inj] at e
  linarith

theorem c_pow_mul {t g : AbsGaloisRat} (ht : t ∈ Gal d2.kp) (hct : d6.c t = 1) (hωt : d2.ω t = 1) (hg : g ∈ Gal d2.kp)
    (k : ℕ) : d6.c (t ^ k * g) = k + d6.c g := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_assoc, d6.cocyc t ht _ (mul_mem (pow_mem ht k) hg), ih, hωt, hct]
    push_cast
    ring

theorem shift_w {t : AbsGaloisRat} (htk : t ∈ Gal d7.kk) (hct : d6.c t = 1) (hωt : d2.ω t = 1) (σ0 : Qb →+* Ql p)
    (k : ℕ) (z : Fin p) :
    d8.w ((σ0.comp ((t ^ k : AbsGaloisRat) : Qb →+* Qb)).comp (d8.s z : Qb →+* Qb)) =
      d8.w (σ0.comp (d8.s (eIdx d8 (d6.c (d8.s z) + k)) : Qb →+* Qb)) := by
  have htp : t ∈ Gal d2.kp := CharactersWithLocalConditions.Gal_anti (realSubfield_le_cmField.trans le_sup_left) htk
  set y := eIdx d8 (d6.c (d8.s z) + k)
  have hz := cosetRep_mem_gal_realSubfield (d8 := d8) z
  have hy := cosetRep_mem_gal_realSubfield (d8 := d8) y
  have hh : (d8.s y)⁻¹ * (t ^ k * d8.s z) ∈ Gal d7.frakKCompositumM := by
    show _ ∈ Gal (d7.kk ⊔ d6.M)
    refine gal_sup_iff.2 ⟨mul_mem (inv_mem (d8.cos.1 y)) (mul_mem (pow_mem htk k) (d8.cos.1 z)), ?_⟩
    rw [mem_gal_iff_cocycle_eq_zero d6 (mul_mem (inv_mem hy) (mul_mem (pow_mem htp k) hz)),
      c_inv_mul d6 hy (mul_mem (pow_mem htp k) hz), c_pow_mul htp hct hωt hz, eIdx_spec]
    ring
  apply d8.weightEqOfRestrictEq
  intro z' hz'
  have e1 : (t ^ k * d8.s z) z' = d8.s y z' := by
    have e2 : t ^ k * d8.s z = d8.s y * ((d8.s y)⁻¹ * (t ^ k * d8.s z)) := by group
    rw [e2, AlgEquiv.mul_apply, CharactersWithLocalConditions.mem_Gal.1 hh z' hz']
  show σ0 ((t ^ k) (d8.s z z')) = σ0 (d8.s y z')
  rw [← e1]
  rfl

end data
end ArtinGaloisProofs.B3pre1
