import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.Comparison.LatticeAtGaussPoint
import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.Comparison.FreeModels

namespace ArtinSoluble.R.ModelComparison₂
open Matrix Function Bundle

variable {p : ℕ} [Fact p.Prime] {D : Setting p} {B : D.Layer} {Q : Finset D.Probe}
  {A S R M a b c : Type} [CommRing A] [CommRing S] [IsDomain S] [CommRing R] [Algebra R S] [Fintype a] [Fintype b] [Fintype c]
  [AddCommGroup M] [Module A M] [Module S M] [Module R M] [IsScalarTower R S M]

theorem mem_iff_image (r : Reduction A S) (hA : ∀ a (x : M), r.π a • x = a • x) (W : Bundle r.u D.Probe D.GK) (j : Relabel D)
    {Γ : Submonoid S} (hM : ∀ t ∈ Γ, Bijective fun x : M => t • x) (N : Matrix b a R) (E : Matrix c b R)
    (C : Matrix (B.Places Q ⊕ B.Places Q) b R)
    (h0 : ∀ (M : Type) [AddCommGroup M] [Module R M] (x : a → M), mvec (fromRows E C) (mvec N x) = 0)
    (ex : ∀ y : PrimeSpectrum S, Γ ≤ y.asIdeal.primeCompl → ∀ x : b → y.asIdeal.ResidueField,
      mvec (fromRows E C) x = 0 → ∃ z, mvec N z = x)
    {d : Type} [Fintype d] (E' : Matrix d c R) (h1 : ∀ x : b → R, mvec E' (mvec E x) = 0)
    (su : ∀ y : PrimeSpectrum S, Γ ≤ y.asIdeal.primeCompl → ∀ x : c → y.asIdeal.ResidueField, mvec E' x = 0 → ∃ z, mvec E z = x)
    (gauss : Γ ≤ (⊥ : PrimeSpectrum S).asIdeal.primeCompl → ∀ y, j.un y ∈ W.lat Q 1 ↔
      ∃ x : b → (⊥ : PrimeSpectrum S).asIdeal.ResidueField, mvec E x = 0 ∧ mvec C x = algebraMap S _ ∘ r.π ∘ y)
    (v : D.Probe ⊕ D.Probe → D.GK → M) : W.Mem B.sub Q v ↔ ∃ x, mvec E x = 0 ∧ j.un (mvec C x) = v := by
  classical
  by_cases z : (0 : S) ∈ Γ
  · have : Subsingleton M := ⟨fun x y => (hM 0 z).1 (by simp)⟩
    exact iff_of_true (Subsingleton.elim 0 v ▸ Mem.zero) ⟨0, Subsingleton.elim _ _, Subsingleton.elim _ _⟩
  replace gauss := gauss fun t ht (e : t = 0) => z (e ▸ ht)
  have inj : Injective (algebraMap S (⊥ : PrimeSpectrum S).asIdeal.ResidueField) :=
    (injective_iff_map_eq_zero _).2 fun _ h => Ideal.algebraMap_residueField_eq_zero.1 h
  have al : ∀ {d : Type} (Y : Matrix d b R) (x : b → S), mvec Y (algebraMap S (⊥ : PrimeSpectrum S).asIdeal.ResidueField ∘ x) =
      algebraMap S _ ∘ mvec Y x := fun Y x => 
    mulVec_comp₂ (IsScalarTower.toAlgHom R S (⊥ : PrimeSpectrum S).asIdeal.ResidueField).toLinearMap Y x
  have te : ∀ {d : Type} (Y : Matrix d b R) (x : b → S) (m : M), mvec Y (fun k => x k • m) = fun k => mvec Y x k • m :=
    fun Y x m => mulVec_comp₂ ((LinearMap.toSpanSingleton S M m).restrictScalars R) Y x
  have un : ∀ (y : B.Places Q ⊕ B.Places Q → A) (m : M), tens (j.un y) m = j.un fun k => r.π (y k) • m := fun y m => by
    simp only [hA]; exact j.push_inverse (LinearMap.toSpanSingleton A M m) y
  let Φ := j.jInverseLinear B Q M R ∘ₗ matVecLin M C
  constructor
  · intro hv
    change v ∈ (LinearMap.ker (matVecLin M E)).map Φ
    induction hv with
    | zero => exact zero_mem _
    | add _ _ a b => exact add_mem a b
    | @tens k w m h1 h2 h3 =>
      rcases k with _ | k
      · convert Submodule.zero_mem _; ext; simp [show m = 0 by simpa using h3]
      obtain ⟨y, rfl⟩ : ∃ y : B.Places Q ⊕ B.Places Q → A, j.un y = w := ⟨_, j.inverse_fn h2⟩
      obtain ⟨x, x1, x2⟩ := (gauss y).1 (W.anti Q (Nat.le_add_left 1 k) h1)
      obtain ⟨t, ht, P, L, e⟩ := exists_split (h0 R) ex
      obtain ⟨m, rfl⟩ := (hM t ht).2 m
      set Y := Sum.elim (0 : c → S) (r.π ∘ y) with hY
      have x3 : mvec (fromRows E C) x = algebraMap S _ ∘ Y := by
        rw [mv_fromRows, x1, x2]; funext k; cases k <;> simp [hY]
      have key : mvec (fromRows E C) (mvec P Y) = t • Y := inj.comp_left (by
        have := congrArg (fun Z => mvec (fromRows E C) (mvec Z x)) e
        simp only [add_mv, matVec_mul, matVec_map_algebraMap, mv_add, h0, add_zero, x3] at this
        refine (al _ _).symm.trans ((congrArg (mvec (fromRows E C))
          (mulVec_comp₂ (Algebra.linearMap S (⊥ : PrimeSpectrum S).asIdeal.ResidueField) P Y).symm).trans (this.trans ?_))
        rw [show mvec (t • (1 : Matrix b b S)) x = DistribSMul.toLinearMap R _ t ∘ x from by ext; simp [mvec, one_apply]]
        refine (mulVec_comp₂ _ _ _).trans ?_
        rw [x3]; ext; simp [Algebra.smul_def])
      refine ⟨fun k => mvec P Y k • m, (te E _ m).trans (funext fun k => ?_), ?_⟩
      · rw [show mvec E (mvec P Y) k = t * 0 from congrFun key (.inl k)]; simp
      · rw [un]
        refine congrArg j.un ((te C _ m).trans (funext fun k => ?_))
        rw [show mvec C (mvec P Y) k = t * r.π (y k) from congrFun key (.inr k), mul_comm, mul_smul]
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨t, ht, P, L, e⟩ := exists_split h1 su
    replace h1 : E' * E = 0 := by
      ext i k; simpa [mvec, Pi.single_apply, Matrix.mul_apply] using congrFun (h1 (Pi.single k 1)) i
    replace e := congr($e * E.map (algebraMap R S))
    rw [Matrix.add_mul, Matrix.mul_assoc, ← Matrix.map_mul, h1, Matrix.map_zero _ (map_zero _), Matrix.mul_zero, zero_add] at e
    obtain ⟨Z, z1, z2⟩ : ∃ Z : Matrix b b S, E.map (algebraMap R S) * Z = 0 ∧ mvec Z x = t • x :=
      ⟨t • 1 - L * E.map (algebraMap R S), by rw [Matrix.mul_sub, ← Matrix.mul_assoc, e]; simp, by
        rw [sub_mv, matVec_mul, matVec_map_algebraMap, hx, mv_zero]; ext; simp [mvec, one_apply]⟩
    choose m hm using fun k => (hM t ht).2 (x k)
    have : x = ∑ k, fun i => Z i k • m k := funext fun i => (hM t ht).1 (by
      beta_reduce at hm ⊢
      simp only [Finset.sum_apply, Finset.smul_sum, smul_comm t, hm]
      exact (congrFun z2 i).symm)
    change Φ x ∈ W.sec A B.sub Q M
    rw [this, map_sum]
    refine sum_mem fun k _ => ?_
    obtain ⟨y, hy⟩ := r.surj.comp_left (mvec C fun i => Z i k)
    change W.Mem _ _ (j.un (mvec C _))
    rw [te, ← hy]
    refine un y (m k) ▸ Mem.tens ((gauss y).2 ⟨algebraMap S _ ∘ fun i => Z i k, ?_, by rw [al, ← hy]⟩) (j.isFn_inverse y)
      (by rw [pow_one, ← hA, r.π_u, zero_smul])
    rw [al, ← mv_alg]
    exact funext fun i => (congrArg _ (congrFun₂ z1 i k)).trans (map_zero _)

end ArtinSoluble.R.ModelComparison₂
