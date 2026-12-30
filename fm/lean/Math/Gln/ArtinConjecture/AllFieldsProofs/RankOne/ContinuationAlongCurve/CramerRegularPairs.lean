import Gln.ArtinConjecture.AllFieldsProofs.RankOne.ContinuationAlongCurve.CramerOneRelation
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.RankOneLaplace
open ArtinSoluble Matrix
variable {A S G ι : Type} [CommRing A] [CommRing S] [Fintype ι] [DecidableEq ι]

def RegPair (a b : A) : Prop := a ∈ nonZeroDivisors A ∧ ∀ x y, a * x = b * y → a ∣ y

theorem app_elim_val (c : ι → G →₀ S) (g₀ : G) (y : Option ι → G → S) (h0 : ∀ i, C.Gal.val (c i) (y none) = 0) :
    (Matrix.of fun i b => C.Gal.val ((Option.elim' (.single g₀ 1) c : Option ι → G →₀ S) i) (y b)).det =
      y none g₀ * (Matrix.of fun i b => C.Gal.val (c i) (y (some b))).det := by
  rw [← det_submatrix_equiv_self (Equiv.optionEquivSumPUnit.{0} ι).symm]
  rw [show (Matrix.of fun i b => C.Gal.val ((Option.elim' (.single g₀ 1) c : Option ι → G →₀ S) i) (y b)).submatrix
      (Equiv.optionEquivSumPUnit.{0} ι).symm (Equiv.optionEquivSumPUnit.{0} ι).symm =
    fromBlocks (.of fun i b => C.Gal.val (c i) (y (some b))) 0 (.of fun (_ : PUnit.{1}) b => y (some b) g₀) (.of fun (_ _ : PUnit.{1}) => y none g₀) from by
      ext (i | i) (b | b) <;> simp [h0, C.Gal.val]]
  rw [det_fromBlocks_zero₁₂, det_unique (Matrix.of fun _ _ : PUnit.{1} => y none g₀), mul_comm]
  rfl

theorem cramer_core {d : (Option ι → G) → A} {r : Unit ⊕ Option ι → A} {u : G → Unit ⊕ Option ι → A}
    (hd : ∀ g, d g = (fromRows (.of fun _ : Unit => r) (.of fun i => u (g i))).det)
    (hr : ∀ j, ∃ (g : Option ι → G) (w : A), r j = w * d g)
    (Y : Option ι → Unit ⊕ Option ι → A) (hY : ∀ b, r ⬝ᵥ Y b = 0) (f : ι → G →₀ A)
    (hf : ∀ i, C.Gal.val (f i) (fun g => u g ⬝ᵥ Y none) = 0) (φ : A →+* S) (c : ι → G →₀ S)
    (hc0 : ∀ i, C.Gal.val (c i) (fun g => φ (u g ⬝ᵥ Y none)) = 0) {e : A}
    (he : ∀ g, C.Gal.app (φ ∘ d) (Option.elim' (.single g 1) c) = φ (e * (u g ⬝ᵥ Y none)))
    {g₁ g₂ : G} (pT : RegPair (u g₁ ⬝ᵥ Y none) (u g₂ ⬝ᵥ Y none)) (uT : IsUnit (φ (u g₁ ⬝ᵥ Y none)))
    {a₁ a₂ : Unit ⊕ Option ι → A} (pM : RegPair (r ⬝ᵥ a₁) (r ⬝ᵥ a₂)) (uM : IsUnit (φ (r ⬝ᵥ a₁))) :
    ∃ x β, (Matrix.of fun i b => C.Gal.val (c i) fun g => φ (u g ⬝ᵥ Y (some b))).det = φ (e * x) ∧
      (Matrix.of fun i b => C.Gal.val (f i) fun g => u g ⬝ᵥ Y (some b)).det = x * β := by
  let q : (Unit ⊕ Option ι → A) → A := fun a =>
    (Matrix.of fun j k => Sum.elim (fun _ => a j) (fun b => Y b j) k : Matrix (Unit ⊕ Option ι) (Unit ⊕ Option ι) A).det
  have hA := fun a (c : Option ι → G →₀ A) => row_cramer hd Y hY a c
  have hdS : ∀ g, (φ ∘ d) g = (fromRows (.of fun _ : Unit => φ ∘ r) (.of fun i => φ ∘ u (g i))).det := fun g => by
    rw [Function.comp_apply, hd, φ.map_det]; congr 1; ext (i | i) j <;> rfl
  have dot : ∀ v w : Unit ⊕ Option ι → A, (φ ∘ v) ⬝ᵥ (φ ∘ w) = φ (v ⬝ᵥ w) := fun v w => (RingHom.map_dotProduct φ v w).symm
  have hS : ∀ a g, φ (r ⬝ᵥ a) * (φ (u g ⬝ᵥ Y none) * (Matrix.of fun i b => C.Gal.val (c i) fun g => φ (u g ⬝ᵥ Y (some b))).det) =
      φ (e * (u g ⬝ᵥ Y none)) * φ (q a) := fun a g => by
    have h := row_cramer (u := fun g => φ ∘ u g) hdS (fun b => φ ∘ Y b) (fun b => by rw [dot, hY, map_zero]) (φ ∘ a) (Option.elim' (.single g 1) c)
    simp only [dot] at h
    rw [app_elim_val c g (fun b g => φ (u g ⬝ᵥ Y b)) hc0, he] at h
    rw [h]; congr 1
    rw [φ.map_det]; congr 1; ext j (k | k) <;> rfl
  set P := (Matrix.of fun i b => C.Gal.val (c i) fun g => φ (u g ⬝ᵥ Y (some b))).det
  obtain ⟨x, hx⟩ : (r ⬝ᵥ a₁) ∣ q a₁ := by
    refine pM.2 (q a₂) (q a₁) (sub_eq_zero.1 ((mem_nonZeroDivisors_iff.1 pM.1).1 _ ?_))
    have k : ∀ g, d g * ((r ⬝ᵥ a₁) * q a₂ - (r ⬝ᵥ a₂) * q a₁) = 0 := fun g => by
      have e1 := hA a₁ fun i => Finsupp.single (g i) 1
      have e2 := hA a₂ fun i => Finsupp.single (g i) 1
      rw [C.Gal.app_single] at e1 e2
      linear_combination (r ⬝ᵥ a₂) * e1 - (r ⬝ᵥ a₁) * e2
    simp only [dotProduct, Finset.sum_mul] at k ⊢
    refine Finset.sum_eq_zero fun j _ => ?_
    obtain ⟨g, w, hj⟩ := hr j
    rw [hj]; linear_combination (w * a₁ j) * k g
  have hP : P = φ (e * x) := (uT.mul_left_cancel (uM.mul_left_cancel (a := φ (r ⬝ᵥ a₁)) (b := φ (u g₁ ⬝ᵥ Y none) * P)
    (c := φ (u g₁ ⬝ᵥ Y none) * φ (e * x)) (by rw [hS, hx]; simp only [map_mul]; ring)))
  set F := (Matrix.of fun i b => C.Gal.val (f i) fun g => u g ⬝ᵥ Y (some b)).det
  have hF : ∀ g, (u g ⬝ᵥ Y none) * F = C.Gal.app d (Option.elim' (.single g 1) f) * x := fun g => by
    have h := hA a₁ (Option.elim' (.single g 1) f)
    rw [app_elim_val f g (fun b g => u g ⬝ᵥ Y b) hf] at h
    change _ = _ * q a₁ at h
    rw [hx, mul_left_comm _ (r ⬝ᵥ a₁)] at h
    exact (mul_cancel_left_mem_nonZeroDivisors pM.1).1 h
  obtain ⟨β, hβ⟩ := pT.2 _ _ (row_cross hd (Y none) (hY none) f hf pT.1 g₁ g₂)
  exact ⟨x, β, hP, (mul_cancel_left_mem_nonZeroDivisors pT.1).1 (by rw [hF, hβ]; ring)⟩

end ArtinAllFieldsProofs.RankOneLaplace
