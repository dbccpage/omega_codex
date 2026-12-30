import Gln.ArtinConjecture.GaloisFields.Statements.AutomorphyLifting.Part02
import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.FrobeniusFixedPeriods.AinfToBmax
import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.FrobeniusFixedPeriods.TeichmullerVandermonde
set_option autoImplicit false
open scoped TensorProduct
namespace ArtinGaloisProofs.FrobeniusFixedPeriods₂
open PadicHodge PadicHodge.G PadicHodge.W PadicHodge.Z
noncomputable section

theorem iterate_frobenius_embedding {p : ℕ} [Fact p.Prime] (i : ℕ) (a : Ainf p) : (algClosureTensorMap φT)^[i] (e a) = e (φA^[i] a) := by
  induction i with
  | zero => rfl
  | succ i ih => rw [Function.iterate_succ_apply', ih, e_φ, Function.iterate_succ_apply']

theorem iterate_frobenius_mul {p : ℕ} [Fact p.Prime] (i : ℕ) (a b : PadicHodge.Z.TT p) :
    (algClosureTensorMap φT)^[i] (a * b) = (algClosureTensorMap φT)^[i] a * (algClosureTensorMap φT)^[i] b := by
  induction i with
  | zero => rfl
  | succ i ih => rw [Function.iterate_succ_apply', ih, map_mul, Function.iterate_succ_apply',
      Function.iterate_succ_apply']

theorem frobenius_teichmuller₆ {p : ℕ} [Fact p.Prime] (z : Fl p) : φA (WittVector.teichmuller p z) = WittVector.teichmuller p z ^ p := by
  change WittVector.map (frobenius (Fl p) p) (WittVector.teichmuller p z) = _
  rw [WittVector.map_teichmuller, frobenius_def, map_pow]

theorem iterate_frobenius_teichmuller₂ {p : ℕ} [Fact p.Prime] (z : Fl p) (i : ℕ) :
    φA^[i] (WittVector.teichmuller p z) = WittVector.teichmuller p z ^ p ^ i := by
  induction i with
  | zero => simp
  | succ i ih => rw [Function.iterate_succ_apply', ih, map_pow, frobenius_teichmuller₆, ← pow_mul, pow_succ, mul_comm]

theorem iterate_teichmuller_pow {p : ℕ} [Fact p.Prime] (z : Fl p) (i j : ℕ) :
    φA^[i] (WittVector.teichmuller p z ^ j) = (WittVector.teichmuller p z ^ p ^ i) ^ j := by
  rw [← iterate_frobenius_teichmuller₂]
  induction i generalizing j with
  | zero => simp
  | succ i ih => rw [Function.iterate_succ_apply', ih, map_pow, Function.iterate_succ_apply']

theorem cyc_sum {M : Type} [AddCommMonoid M] (F : ℕ → M) (n : ℕ) (h : F n = F 0) :
    ∑ i ∈ Finset.range n, F (i + 1) = ∑ i ∈ Finset.range n, F i := by
  cases n with
  | zero => simp
  | succ n => rw [Finset.sum_range_succ, Finset.sum_range_succ' F, h]

theorem main (p : ℕ) [Fact p.Prime] (f : ℕ) (x : PadicHodge.Z.TT p) (hf : 0 < f)
    (hx : (algClosureTensorMap φT)^[f] x = x) (hF : ∀ i, (algClosureTensorMap φT)^[i] x ∈ F0 p) (g : Γ p) (hg : Deg g 0 0) :
    algClosureTensorMap (σT ℤ_[p] g) x = x := by
  obtain ⟨z, hzf, hdet⟩ := ex_z (p := p) f hf
  have hzb : IsFrobeniusPeriodic z := ⟨f, hf, hzf⟩
  set ζ : Ainf p := WittVector.teichmuller p z with hζ
  have hσζ : σA g ζ = ζ := by
    change WittVector.map (σF g) (WittVector.teichmuller p z) = _
    rw [WittVector.map_teichmuller, PeriodModule.UnramifiedAdditiveCharacter.fix_in hg hzb]
  have hζf : ζ ^ p ^ f = ζ := by rw [hζ, ← map_pow, hzf]
  set V : Matrix (Fin f) (Fin f) (Ainf p) := Matrix.vandermonde (fun i : Fin f => ζ ^ p ^ (i : ℕ)) with hV
  set Ve : Matrix (Fin f) (Fin f) (PadicHodge.Z.TT p) := (e (p := p)).mapMatrix V with hVe
  have hVu : IsUnit Ve.det := by rw [hVe, ← RingHom.map_det]; exact hdet.map _
  set y : Fin f → PadicHodge.Z.TT p := fun j => ∑ i ∈ Finset.range f, (algClosureTensorMap φT)^[i] (e (ζ ^ (j : ℕ)) * x) with hy
  have hyV : ∀ j, y j = ∑ i : Fin f, (algClosureTensorMap φT)^[i] x * Ve i j := by
    intro j
    rw [hy]
    simp only
    rw [← Fin.sum_univ_eq_sum_range (fun i => (algClosureTensorMap φT)^[i] (e (ζ ^ (j : ℕ)) * x))]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [iterate_frobenius_mul, iterate_frobenius_embedding, iterate_teichmuller_pow, mul_comm]
    rfl
  have hyφ : ∀ j, algClosureTensorMap φT (y j) = y j := by
    intro j
    rw [hy]
    simp only
    rw [map_sum]
    have e1 : ∀ i, algClosureTensorMap φT ((algClosureTensorMap φT)^[i] (e (ζ ^ (j : ℕ)) * x)) = (algClosureTensorMap φT)^[i + 1] (e (ζ ^ (j : ℕ)) * x) :=
      fun i => (Function.iterate_succ_apply' _ _ _).symm
    simp only [e1]
    refine cyc_sum (fun i => (algClosureTensorMap φT)^[i] (e (ζ ^ (j : ℕ)) * x)) f ?_
    rw [iterate_frobenius_mul, iterate_frobenius_embedding, hx, iterate_teichmuller_pow, hζf, Function.iterate_zero_apply]
  have hyF : ∀ j, y j ∈ F0 p := fun j => Subring.sum_mem _ fun i _ => by
    rw [iterate_frobenius_mul, iterate_frobenius_embedding]; exact Subring.mul_mem _ (e_F0 _) (hF i)
  have hys : ∀ j, algClosureTensorMap (σT ℤ_[p] g) (y j) = y j := fun j => by
    obtain ⟨a, ha⟩ := F0_fs (y j) (hyF j) (hyφ j)
    rw [ha, AlgHom.commutes]
  have hVs : ∀ i j, algClosureTensorMap (σT ℤ_[p] g) (Ve i j) = Ve i j := fun i j => by
    simp only [hVe, RingHom.mapMatrix_apply, Matrix.map_apply, hV, Matrix.vandermonde_apply]
    rw [e_σ]
    simp only [map_pow, hσζ]
  set d : Fin f → PadicHodge.Z.TT p := fun i => algClosureTensorMap (σT ℤ_[p] g) ((algClosureTensorMap φT)^[i] x) - (algClosureTensorMap φT)^[i] x with hd
  have hd0 : Matrix.vecMul d Ve = 0 := by
    funext j
    have h1 := congrArg (algClosureTensorMap (σT ℤ_[p] g)) (hyV j)
    rw [hys, map_sum, hyV] at h1
    simp only [map_mul, hVs] at h1
    simp only [Matrix.vecMul, dotProduct, hd, sub_mul, Finset.sum_sub_distrib, Pi.zero_apply]
    rw [← h1, sub_self]
  have hdz : d = 0 := by
    have := congrArg (fun v => Matrix.vecMul v Ve⁻¹) hd0
    simp only [Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv _ hVu, Matrix.vecMul_one, Matrix.zero_vecMul] at this
    exact this
  have := congrFun hdz ⟨0, hf⟩
  simp only [hd, Function.iterate_zero_apply, Pi.zero_apply] at this
  exact sub_eq_zero.1 this

end
end ArtinGaloisProofs.FrobeniusFixedPeriods₂

theorem ArtinGalois.AutomorphyLiftingGlobalData.fixFS_holds : ArtinGalois.AutomorphyLiftingGlobalData.FrobeniusPeriodicElements₂ := by
  unfold ArtinGalois.AutomorphyLiftingGlobalData.FrobeniusPeriodicElements₂
  intro p _ f x hf hx hF g hg
  exact ArtinGaloisProofs.FrobeniusFixedPeriods₂.main p f x hf hx hF g hg
