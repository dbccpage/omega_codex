import Gln.ArtinConjecture.GaloisFields.Statements.FundamentalChain.TriangulationAndUnfolding
set_option autoImplicit false
open NumberField Matrix MeasureTheory
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.RelativeCycle
open ArtinGalois.Z ArtinGalois.FundamentalChainSplit
variable {K : Type} [Field K] [NumberField K] {N : ℕ}

theorem isHermitian_hm (x : Fin N → Fin N → ℝ) : (hm x).IsHermitian := by
  ext a b
  apply Complex.ext <;> simp [hm, Matrix.conjTranspose_apply] <;> ring

theorem hermitianCoords_hermitianMatrix_cancel (x : Fin N → Fin N → ℝ) : un (hm x) = x := by
  funext a b
  simp [un, hm]
  ring

theorem hermitianMatrix_hermitianCoords_cancel (M : Matrix (Fin N) (Fin N) ℂ) (hM : M.IsHermitian) : hm (un M) = M := by
  ext a b
  have h := congrFun (congrFun hM a) b
  rw [Matrix.conjTranspose_apply] at h
  have hr : (M b a).re = (M a b).re := by rw [← h]; simp
  have hi : (M b a).im = -(M a b).im := by rw [← h]; simp
  apply Complex.ext <;> simp [hm, un, hr, hi] <;> ring

theorem act_one (X : Setup K N) (x : X.H) : X.act 1 x = x := by
  funext σ
  simp [Setup.act, hermitianCoords_hermitianMatrix_cancel]

theorem act_mul (X : Setup K N) (g h : GL (Fin N) K) (x : X.H) : X.act (g * h) x = X.act g (X.act h x) := by
  funext σ
  simp only [Setup.act]
  rw [hermitianMatrix_hermitianCoords_cancel _ (Matrix.isHermitian_mul_mul_conjTranspose _ (isHermitian_hm (x σ)))]
  congr 1
  simp [Units.val_mul, Matrix.map_mul, Matrix.conjTranspose_mul, Matrix.mul_assoc]

theorem vertexAction_one (X : Setup K N) (z : X.Z) : X.vertexAction₂ 1 z = z := by
  simp [Setup.vertexAction₂, act_one]

theorem vertexAction_mul₂ (X : Setup K N) (g h : GL (Fin N) K) (z : X.Z) :
    X.vertexAction₂ (g * h) z = X.vertexAction₂ g (X.vertexAction₂ h z) := by
  simp [Setup.vertexAction₂, act_mul, mul_smul]

def rel (X : Setup K N) (n : ℕ) : Setoid (Fin n → X.Z) where
  r s t := ∃ g, s = fun a => X.vertexAction₂ g (t a)
  iseqv := ⟨fun s => ⟨1, by funext a; rw [vertexAction_one]⟩,
    fun {s t} ⟨g, hg⟩ => ⟨g⁻¹, by subst hg; funext a; rw [← vertexAction_mul₂]; simp [vertexAction_one]⟩,
    fun {s t u} ⟨g, hg⟩ ⟨g', hg'⟩ => ⟨g * g', by subst hg hg'; funext a; rw [vertexAction_mul₂]⟩⟩

theorem regroup {α β : Type} (S : Setoid β) (P : Finset α) (w : α → ℤ) (φ : α → β) (f : β → ℤ)
    (hf : ∀ s t, S.r s t → f s = f t)
    (hc : ∀ t, f t ≠ 0 → ∑ x ∈ P, (if S.r (φ x) t then w x else 0) = 0) :
    ∑ x ∈ P, w x * f (φ x) = 0 := by
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun x => Quotient.mk S (φ x))
    (fun x hx => Finset.mem_image_of_mem (fun x => Quotient.mk S (φ x)) hx)]
  refine Finset.sum_eq_zero fun Q _ => ?_
  have h1 : ∀ x ∈ P.filter (fun x => Quotient.mk S (φ x) = Q), w x * f (φ x) = w x * f Q.out := by
    intro x hx
    rw [Finset.mem_filter] at hx
    congr 1
    exact hf _ _ (Quotient.exact (hx.2.trans (Quotient.out_eq Q).symm))
  rw [Finset.sum_congr rfl h1, ← Finset.sum_mul]
  by_cases h0 : f Q.out = 0
  · simp [h0]
  have h2 := hc _ h0
  rw [← Finset.sum_filter] at h2
  have h3 : P.filter (fun x => Quotient.mk S (φ x) = Q) = P.filter (fun x => S.r (φ x) Q.out) := by
    apply Finset.filter_congr
    intro x _
    exact ⟨fun h => Quotient.exact (h.trans (Quotient.out_eq Q).symm),
      fun h => (Quotient.sound h).trans (Quotient.out_eq Q)⟩
  rw [h3, h2, zero_mul]

theorem relCycle : ArtinGalois.FundamentalChainSplit.RelCycle := by
  intro K _ _ N X c ch hF e f hinv hbd
  have key := regroup (rel X (Fintype.card X.ι - 1)) (ch.support ×ˢ Finset.univ)
    (fun x : (Fin (Fintype.card X.ι) → X.Z) × Fin (Fintype.card X.ι - 1 + 1) => ch x.1 * (-1) ^ x.2.val)
    (fun x : (Fin (Fintype.card X.ι) → X.Z) × Fin (Fintype.card X.ι - 1 + 1) => fun a => x.1 (e ▸ x.2.succAbove a)) f
    (fun s t ⟨g, hg⟩ => by rw [hg, hinv])
    (fun t ht => by
      have hb : ¬ X.Bdc c (Finset.univ.image t) := fun h => ht (hbd t h)
      have h := hF e t hb
      rw [Finset.sum_product]
      refine Eq.trans ?_ h
      refine Finset.sum_congr rfl fun σ _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      dsimp only
      split_ifs with h1 h2 <;> first | exact absurd h1 h2 | exact absurd h2 h1 | exact (h1 ‹_›).elim | exact (h2 ‹_›).elim | simp)
  rw [Finset.sum_product] at key
  rw [← key]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

end ArtinGaloisProofs.RelativeCycle

theorem ArtinGalois.FundamentalChainSplit.relCycle_holds : ArtinGalois.FundamentalChainSplit.RelCycle := ArtinGaloisProofs.RelativeCycle.relCycle
