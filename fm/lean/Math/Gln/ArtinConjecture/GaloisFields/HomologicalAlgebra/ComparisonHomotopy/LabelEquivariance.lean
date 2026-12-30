import Gln.ArtinConjecture.GaloisFields.HomologicalAlgebra.ComparisonHomotopy.EilenbergZilber
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.ThetaPullback.ThetaSummand
set_option autoImplicit false
open NumberField Matrix MeasureTheory Finset
open scoped Classical ComplexOrder
noncomputable section
namespace ArtinGaloisProofs.ComparisonHomotopy
open ArtinGalois.Z ArtinSoluble ArtinGalois.FundamentalChainEigenclass ArtinGalois.GaussianPrismHomotopy

variable {K : Type} [Field K] [NumberField K] {N : ℕ}

structure Hy (X : Setup K N) (P : ∀ σ, Matrix (Fin N) (Fin N) ℂ → Matrix (Fin (X.d σ)) (Fin (X.d σ)) ℂ)
    (φ : Setup.Test (K := K) (N := N)) : Prop where
  pull : Pull
  gc : GaussCob
  ge : GaussEqv
  pol : X.IsPol P
  testElement : X.IsTest φ
  sing : ∀ x, x.det = 0 → φ x = 0

def ShuffleSummandOnPairs (X : Setup K N) (o : X.ι ≃ Fin (X.q + X.q' + 1))
    (P : ∀ σ, Matrix (Fin N) (Fin N) ℂ → Matrix (Fin (X.d σ)) (Fin (X.d σ)) ℂ)
    (φ : Setup.Test (K := K) (N := N)) (a' a : FiniteAdelicGeneralLinear₂ K N) (v' v : X.δ → ℂ) (w : ℕ → X.H × X.H) : ℂ :=
  ArtinSoluble.Z.K.gauss (fun i => X.form (w (o i).val).1 (w (o i).val).2) (X.frac P φ a' a v' v)

def Gd (X : Setup K N) (w : ℕ → X.H × X.H) : Prop :=
  ∀ n < X.q + X.q' + 1, (w n).1 ∈ X.cone ∧ (w n).2 ∈ X.cone

def lab (X : Setup K N) (L : X.Z → GL (Fin N) K) (a : FiniteAdelicGeneralLinear₂ K N) {n : ℕ} (y : Fin n → X.H) : Fin n → X.H :=
  fun j => ptγ X (L (y j, (QuotientGroup.mk a : FiniteAdelicGeneralLinear₂ K N ⧸ X.U)))

section
variable (X : Setup K N) (o : X.ι ≃ Fin (X.q + X.q' + 1))
  (P : ∀ σ, Matrix (Fin N) (Fin N) ℂ → Matrix (Fin (X.d σ)) (Fin (X.d σ)) ℂ) (φ : Setup.Test (K := K) (N := N))

theorem comparisonCochain_congr_vertices (a' a : FiniteAdelicGeneralLinear₂ K N) (v' v : X.δ → ℂ) (w w' : ℕ → X.H × X.H)
    (h : ∀ n < X.q + X.q' + 1, w n = w' n) : ShuffleSummandOnPairs X o P φ a' a v' v w = ShuffleSummandOnPairs X o P φ a' a v' v w' := by
  have e : (fun i => X.form (w (o i).val).1 (w (o i).val).2) = (fun i => X.form (w' (o i).val).1 (w' (o i).val).2) := by
    funext i; rw [h _ (o i).isLt]
  unfold ShuffleSummandOnPairs; rw [e]

theorem dot_l {ι : Type} [Fintype ι] [DecidableEq ι] (m w : ι → ℂ) : m ⬝ᵥ w = ∑ s, m s * (Pi.single s 1 ⬝ᵥ w) := by
  simp [dotProduct, Pi.single_apply]

theorem dot_r {ι : Type} [Fintype ι] [DecidableEq ι] (m w : ι → ℂ) : m ⬝ᵥ w = ∑ s, w s * (m ⬝ᵥ Pi.single s 1) := by
  simp [dotProduct, Pi.single_apply, mul_comm]

theorem frac_eq_sum_single_left (a' a : FiniteAdelicGeneralLinear₂ K N) (v' v : X.δ → ℂ) (l u : X.ι → ℂ) :
    X.frac P φ a' a v' v l u = ∑ s, v' s * X.frac P φ a' a (Pi.single s 1) v l u := by
  by_cases hl : l ∈ Set.range (ArtinGaloisProofs.z6pull.emb X)
  · obtain ⟨k, rfl⟩ := hl
    simp only [ArtinGaloisProofs.z6pull.frac_emb]
    rw [dot_l v', Finset.mul_sum]
    exact Finset.sum_congr rfl fun s _ => by ring
  · simp only [ArtinGaloisProofs.z6pull.frac_off X P φ _ _ _ _ l u hl, mul_zero, Finset.sum_const_zero]

theorem frac_eq_sum_single_right (a' a : FiniteAdelicGeneralLinear₂ K N) (v' v : X.δ → ℂ) (l u : X.ι → ℂ) :
    X.frac P φ a' a v' v l u = ∑ s, v s * X.frac P φ a' a v' (Pi.single s 1) l u := by
  by_cases hl : l ∈ Set.range (ArtinGaloisProofs.z6pull.emb X)
  · obtain ⟨k, rfl⟩ := hl
    simp only [ArtinGaloisProofs.z6pull.frac_emb, Matrix.dotProduct_mulVec]
    rw [dot_r _ v, Finset.mul_sum]
    exact Finset.sum_congr rfl fun s _ => by ring
  · simp only [ArtinGaloisProofs.z6pull.frac_off X P φ _ _ _ _ l u hl, mul_zero, Finset.sum_const_zero]
end

theorem gauss_lin {J : Type} [Fintype J] [DecidableEq J] {σ : Type} [Fintype σ] (H : J → Matrix J J ℂ)
    (α : ArtinSoluble.Z.K.Frac J) (β : σ → ArtinSoluble.Z.K.Frac J) (c : σ → ℂ) (hα : ∀ l u, α l u = ∑ s, c s * β s l u)
    (hs : ∀ s, ∀ t : J → ℝ, (∀ i, 0 < t i) → Summable fun l : J → ℂ => β s l ((∑ i, (t i : ℂ) • H i) *ᵥ star l) *
      Complex.exp (-ArtinSoluble.Z.K.herm (∑ i, (t i : ℂ) • H i) l l) * (Matrix.of fun i => H i *ᵥ star l).det)
    (hi : ∀ s, IntegrableOn (ArtinSoluble.Z.K.gaussAt H (β s)) {t : J → ℝ | ∀ i, 0 < t i}) :
    ArtinSoluble.Z.K.gauss H α = ∑ s, c s * ArtinSoluble.Z.K.gauss H (β s) := by
  have hmeas : MeasurableSet {t : J → ℝ | ∀ i, 0 < t i} := by
    have e : {t : J → ℝ | ∀ i, 0 < t i} = Set.pi Set.univ (fun _ => Set.Ioi 0) := by ext; simp
    rw [e]; exact MeasurableSet.univ_pi (fun _ => measurableSet_Ioi)
  have hpt : Set.EqOn (ArtinSoluble.Z.K.gaussAt H α) (fun t => ∑ s, c s * ArtinSoluble.Z.K.gaussAt H (β s) t)
      {t : J → ℝ | ∀ i, 0 < t i} := by
    intro t ht
    unfold ArtinSoluble.Z.K.gaussAt
    simp only [hα, Finset.sum_mul]
    rw [Summable.tsum_finsetSum (fun s _ => ((hs s t ht).mul_left (c s)).congr fun l => by ring)]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [← tsum_mul_left]
    exact tsum_congr fun l => by ring
  unfold ArtinSoluble.Z.K.gauss
  rw [setIntegral_congr_fun hmeas hpt, integral_finsetSum _ (fun s _ => (hi s).const_mul (c s))]
  exact Finset.sum_congr rfl fun s _ => integral_const_mul _ _

section
variable {X : Setup K N} {P : ∀ σ, Matrix (Fin N) (Fin N) ℂ → Matrix (Fin (X.d σ)) (Fin (X.d σ)) ℂ}
  {φ : Setup.Test (K := K) (N := N)}

theorem comparisonCochain_eq_sum_single_left (hy : Hy X P φ) (o : X.ι ≃ Fin (X.q + X.q' + 1)) (a' a : FiniteAdelicGeneralLinear₂ K N) (v' v : X.δ → ℂ)
    (w : ℕ → X.H × X.H) (hw : Gd X w) :
    ShuffleSummandOnPairs X o P φ a' a v' v w = ∑ s, v' s * ShuffleSummandOnPairs X o P φ a' a (Pi.single s 1) v w := by
  haveI : Nonempty X.ι := ⟨o.symm 0⟩
  have hD : ∀ i, (X.form (w (o i).val).1 (w (o i).val).2 : X.ι → X.ι → ℂ) ∈ Dom X.ι := fun i =>
    (((hy.pull K N X).2 P φ a' a v' v hy.pol hy.testElement).2 _ (hw _ (o i).isLt).1 _ (hw _ (o i).isLt).2).1
  have hg : ∀ s, Good (X.frac P φ a' a (Pi.single s 1) v) := fun s =>
    ((hy.pull K N X).2 P φ a' a (Pi.single s 1) v hy.pol hy.testElement).1
  unfold ShuffleSummandOnPairs
  exact gauss_lin _ _ _ _ (fun l u => frac_eq_sum_single_left X P φ a' a v' v l u)
    (fun s => ((hy.gc X.ι _ (hg s)).1 _ hD).1) (fun s => ((hy.gc X.ι _ (hg s)).1 _ hD).2)

theorem comparisonCochain_eq_sum_single_right (hy : Hy X P φ) (o : X.ι ≃ Fin (X.q + X.q' + 1)) (a' a : FiniteAdelicGeneralLinear₂ K N) (v' v : X.δ → ℂ)
    (w : ℕ → X.H × X.H) (hw : Gd X w) :
    ShuffleSummandOnPairs X o P φ a' a v' v w = ∑ s, v s * ShuffleSummandOnPairs X o P φ a' a v' (Pi.single s 1) w := by
  haveI : Nonempty X.ι := ⟨o.symm 0⟩
  have hD : ∀ i, (X.form (w (o i).val).1 (w (o i).val).2 : X.ι → X.ι → ℂ) ∈ Dom X.ι := fun i =>
    (((hy.pull K N X).2 P φ a' a v' v hy.pol hy.testElement).2 _ (hw _ (o i).isLt).1 _ (hw _ (o i).isLt).2).1
  have hg : ∀ s, Good (X.frac P φ a' a v' (Pi.single s 1)) := fun s =>
    ((hy.pull K N X).2 P φ a' a v' (Pi.single s 1) hy.pol hy.testElement).1
  unfold ShuffleSummandOnPairs
  exact gauss_lin _ _ _ _ (fun l u => frac_eq_sum_single_right X P φ a' a v' v l u)
    (fun s => ((hy.gc X.ι _ (hg s)).1 _ hD).1) (fun s => ((hy.gc X.ι _ (hg s)).1 _ hD).2)

theorem comparisonCochain_act_left (hy : Hy X P φ) (o : X.ι ≃ Fin (X.q + X.q' + 1)) (g : GL (Fin N) K) (u : FiniteAdelicGeneralLinear₂ K N) (hu : u ∈ X.U)
    (a' a : FiniteAdelicGeneralLinear₂ K N) (v' v : X.δ → ℂ) (w : ℕ → X.H × X.H) (hw : Gd X w) :
    ShuffleSummandOnPairs X o P φ (iK K N g * a' * u) a v' v (fun n => (X.act g (w n).1, (w n).2)) =
      ShuffleSummandOnPairs X o P φ a' a ((X.ρ false g)ᵀ *ᵥ v') v w :=
  (hy.ge K N X P φ hy.pol hy.testElement hy.sing g u hu a' a (fun i => (w (o i).val).1) (fun i => (w (o i).val).2)
    (fun i => (hw _ (o i).isLt).1) (fun i => (hw _ (o i).isLt).2) v' v).1

theorem comparisonCochain_act_right (hy : Hy X P φ) (o : X.ι ≃ Fin (X.q + X.q' + 1)) (g : GL (Fin N) K) (u : FiniteAdelicGeneralLinear₂ K N) (hu : u ∈ X.U)
    (a' a : FiniteAdelicGeneralLinear₂ K N) (v' v : X.δ → ℂ) (w : ℕ → X.H × X.H) (hw : Gd X w) :
    ShuffleSummandOnPairs X o P φ a' (iK K N g * a * u) v' v (fun n => ((w n).1, X.act g (w n).2)) =
      ShuffleSummandOnPairs X o P φ a' a v' ((X.ρ true g)ᵀ *ᵥ v) w :=
  (hy.ge K N X P φ hy.pol hy.testElement hy.sing g u hu a' a (fun i => (w (o i).val).1) (fun i => (w (o i).val).2)
    (fun i => (hw _ (o i).isLt).1) (fun i => (hw _ (o i).isLt).2) v' v).2

theorem comparisonCochain_cocycle (hy : Hy X P φ) (o : X.ι ≃ Fin (X.q + X.q' + 1)) (a' a : FiniteAdelicGeneralLinear₂ K N) (v' v : X.δ → ℂ) :
    Coc X.cone (X.q + X.q' + 1) (ShuffleSummandOnPairs X o P φ a' a v' v) := by
  refine ⟨fun w w' h => comparisonCochain_congr_vertices X o P φ a' a v' v w w' h, fun w hw => ?_⟩
  haveI : Nonempty X.ι := ⟨o.symm 0⟩
  have hG := (hy.pull K N X).2 P φ a' a v' v hy.pol hy.testElement
  have h := (hy.gc X.ι _ hG.1).2 (X.q + X.q' + 1) o (fun k => X.form (w k.val).1 (w k.val).2)
    (fun k => (hG.2 _ (hw k.val (by have := k.isLt; omega)).1 _ (hw k.val (by have := k.isLt; omega)).2).1)
  rw [Finset.sum_range (fun m => (-1 : ℂ) ^ m * ShuffleSummandOnPairs X o P φ a' a v' v (w ∘ sk m)), ← h]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [ShuffleSummandOnPairs, Function.comp, succAbove_val]
end

theorem hm_un_eq_of_isHermitian {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) (hM : M.IsHermitian) : hm (un M) = M := by
  ext a b
  have h := congrFun (congrFun hM a) b
  rw [Matrix.conjTranspose_apply] at h
  have hr : (M b a).re = (M a b).re := by rw [← h]; simp
  have hi : (M b a).im = -(M a b).im := by rw [← h]; simp
  apply Complex.ext <;> simp [hm, un, hr, hi] <;> ring

theorem ptγ_mul (X : Setup K N) (g γ : GL (Fin N) K) : ptγ X (g * γ) = X.act g (ptγ X γ) := by
  funext σ
  simp only [ptγ, Setup.act]
  rw [hm_un_eq_of_isHermitian _ (Matrix.isHermitian_mul_conjTranspose_self _), Units.val_mul, Matrix.map_mul,
    Matrix.conjTranspose_mul]
  simp only [Matrix.mul_assoc]

theorem ptγ_cone (X : Setup K N) (γ : GL (Fin N) K) : ptγ X γ ∈ X.cone := by
  simp only [Setup.cone, Set.mem_setOf_eq]
  intro σ
  show (hm (un _)).PosDef
  rw [hm_un_eq_of_isHermitian _ (Matrix.isHermitian_mul_conjTranspose_self _)]
  apply Matrix.PosDef.mul_conjTranspose_self
  apply Matrix.vecMul_injective_of_isUnit
  rw [Matrix.isUnit_iff_isUnit_det]
  have e : (γ.val.map σ.1).det = σ.1 γ.val.det := by rw [RingHom.map_det]; rfl
  rw [e]
  exact (γ.isUnit.map Matrix.detMonoidHom).map σ.1

theorem act_zero (X : Setup K N) (g : GL (Fin N) K) : X.act g 0 = 0 := by
  funext σ a b
  have h0 : hm ((0 : X.H) σ) = 0 := by ext; simp [hm]
  simp only [Setup.act, h0, Matrix.mul_zero, Matrix.zero_mul]
  simp [un]

theorem lab_equivariant (X : Setup K N) (L : X.Z → GL (Fin N) K) (hL : IsLabelling₂ X L) (g : GL (Fin N) K) (a u : FiniteAdelicGeneralLinear₂ K N)
    (hu : u ∈ X.U) {n : ℕ} (y : Fin n → X.H) (hy : ∀ j, y j ∈ X.cone) :
    lab X L (iK K N g * a * u) (fun j => X.act g (y j)) = fun j => X.act g (lab X L a y j) := by
  funext j
  simp only [lab]
  rw [QuotientGroup.mk_mul_of_mem _ hu]
  have h := hL.1 g (y j, (QuotientGroup.mk a : FiniteAdelicGeneralLinear₂ K N ⧸ X.U)) (hy j)
  unfold Setup.vertexAction₂ at h
  rw [show (QuotientGroup.mk (iK K N g * a) : FiniteAdelicGeneralLinear₂ K N ⧸ X.U) = iK K N g • (QuotientGroup.mk a) from rfl, h,
    ptγ_mul]

end ArtinGaloisProofs.ComparisonHomotopy
