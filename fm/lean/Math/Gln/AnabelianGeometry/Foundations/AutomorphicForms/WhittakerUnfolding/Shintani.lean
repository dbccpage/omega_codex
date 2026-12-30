import Gln.AnabelianGeometry.Foundations.Statements.FunctionFieldLanglands.Matrices
import Gln.AnabelianGeometry.Foundations.Statements.FunctionFieldLanglands.Hypotheses
noncomputable section
open Classical Matrix
namespace PadicSections.G.FunctionFieldLanglands.Cv.WhittakerUnfolding
variable {R : Type} [Field R] {n : ℕ}

theorem esymm_inv' {I : Type} [Fintype I] (f : I → R) (h0 : ∀ i, f i ≠ 0) {j : ℕ} (hj : j ≤ Fintype.card I) :
    ((Finset.univ.val.map f).map (·⁻¹)).esymm j * (Finset.univ.val.map f).prod = (Finset.univ.val.map f).esymm (Fintype.card I - j) := by
  rw [Multiset.map_map, Finset.esymm_map_val, Finset.esymm_map_val, Finset.sum_mul]
  refine Finset.sum_bij' (fun I _ => Iᶜ) (fun I _ => Iᶜ) ?_ ?_ (by simp) (by simp) ?_
  · intro I hI; simp only [Finset.mem_powersetCard_univ] at *; rw [Finset.card_compl, hI]
  · intro I hI; simp only [Finset.mem_powersetCard_univ] at *; rw [Finset.card_compl, hI]; omega
  · intro J _
    change _ * ∏ i, f i = _
    rw [← Finset.prod_mul_prod_compl J f, ← mul_assoc, ← Finset.prod_mul_distrib, Finset.prod_eq_one (fun i _ => by simp [h0 i]), one_mul]
theorem esymm_inv (A : Multiset R) (h0 : 0 ∉ A) {j : ℕ} (hj : j ≤ A.card) :
    (A.map (·⁻¹)).esymm j * A.prod = A.esymm (A.card - j) := by
  have := esymm_inv' (fun x : A.ToType => (x : R)) (fun x e => h0 (e ▸ Multiset.coe_mem)) (j := j) (by rwa [Multiset.card_coe])
  rwa [A.map_univ_coe, Multiset.card_coe] at this
theorem esymm_card (A : Multiset R) : A.esymm A.card = A.prod := by
  simp [Multiset.esymm]
theorem schur_add_one_eq_prod_mul {A : Multiset R} (hA : A.card = n) {s : (Fin n → ℤ) → R} (hs : SymmetricFunctionAlgebra.IsSch A s) (a : Fin n → ℤ) :
    s (a + 1) = A.prod * s a := by
  by_cases ha : SymmetricFunctionAlgebra.Dom a
  · have := hs.2.2 a ha n
    have e : Finset.powersetCard n (Finset.univ : Finset (Fin n)) = {Finset.univ} := by
      simpa using Finset.powersetCard_self (Finset.univ : Finset (Fin n))
    rw [e, Finset.sum_singleton] at this
    rw [← esymm_card, hA, ← this]; congr 2; funext i; simp
  · rw [hs.2.1 a ha, hs.2.1, mul_zero]
    exact fun h => ha fun i j hij => by have := h hij; simp only [Pi.add_apply, Pi.one_apply] at this; omega
def ng (a : Fin n → ℤ) : Fin n → ℤ := fun i => -a i.rev
theorem dominant_ng {a : Fin n → ℤ} (h : SymmetricFunctionAlgebra.Dom a) : SymmetricFunctionAlgebra.Dom (ng a) := fun _ _ hij => neg_le_neg (h (Fin.rev_le_rev.2 hij))
theorem dual_weight_involutive (a : Fin n → ℤ) : ng (ng a) = a := by funext i; simp [ng]
theorem isSch_map_inv_comp_ng {A : Multiset R} (hA : A.card = n) (h0 : 0 ∉ A) {s : (Fin n → ℤ) → R} (hs : SymmetricFunctionAlgebra.IsSch A s) :
    SymmetricFunctionAlgebra.IsSch (A.map (·⁻¹)) fun a => s (ng a) := by
  refine ⟨by rw [← hs.1]; rfl, fun a ha => hs.2.1 _ fun h => ha (dual_weight_involutive a ▸ dominant_ng h), fun a ha j => ?_⟩
  by_cases hj : j ≤ n
  · have hd : SymmetricFunctionAlgebra.Dom (ng a - 1) := fun i j hij => by have := dominant_ng ha hij; simp only [Pi.sub_apply, Pi.one_apply]; omega
    have h1 := schur_add_one_eq_prod_mul hA hs (ng a - 1)
    rw [sub_add_cancel] at h1
    show _ = _ * s (ng a)
    rw [h1, ← mul_assoc, esymm_inv A h0 (hA ▸ hj), hA, ← hs.2.2 _ hd]
    refine Finset.sum_bij' (fun I _ => (I.map Fin.revPerm.toEmbedding)ᶜ) (fun I _ => (I.map Fin.revPerm.toEmbedding)ᶜ) ?_ ?_ ?_ ?_ ?_
    · intro I hI; simp only [Finset.mem_powersetCard_univ] at *; simp [Finset.card_compl, hI]
    · intro I hI; simp only [Finset.mem_powersetCard_univ] at *; simp [Finset.card_compl, hI]; omega
    · intro I _; ext i; simp [Finset.mem_map_equiv]
    · intro I _; ext i; simp [Finset.mem_map_equiv]
    · intro I _; refine congrArg s ?_; funext i
      by_cases h : i.rev ∈ I <;> simp [ng, Finset.mem_map_equiv, h]; ring
  · rw [Finset.powersetCard_eq_empty.2 (by simpa using hj), Multiset.esymm, Multiset.powersetCard_eq_empty _ (by simpa [hA] using hj)]
    simp
theorem modulus_exponent_add {k : ℕ} (a b : Fin (k + 1) → ℤ) : dl (a + b) = dl a + dl b := by
  simp [dl, mul_add, Finset.sum_add_distrib]
theorem dl_ng_eq_dl {k : ℕ} (a : Fin (k + 1) → ℤ) : dl (ng a) = dl a := by
  unfold dl ng
  refine Fintype.sum_equiv Fin.revPerm _ _ fun i => ?_
  have : ((i.rev : ℕ) : ℤ) = k - (i : ℕ) := by have := i.2; rw [Fin.val_rev]; omega
  simp only [Fin.revPerm_apply, this]; ring
theorem modulus_exponent_one (k : ℕ) : dl (1 : Fin (k + 1) → ℤ) = 0 := by
  have h := modulus_exponent_add (1 : Fin (k + 1) → ℤ) (ng 1)
  have e : (1 : Fin (k + 1) → ℤ) + ng 1 = 0 := by funext i; simp [ng]
  rw [dl_ng_eq_dl, e] at h
  have : dl (0 : Fin (k + 1) → ℤ) = 0 := by simp [dl]
  omega
theorem dl_snoc_zero {k : ℕ} (a : Fin (k + 1) → ℤ) : dl (Fin.snoc a 0 : Fin (k + 2) → ℤ) = dl a + ∑ i, a i := by
  unfold dl
  rw [Fin.sum_univ_castSucc, ← Finset.sum_add_distrib]
  simp only [Fin.snoc_castSucc, Fin.snoc_last, mul_zero, add_zero, Fin.val_castSucc]
  refine Finset.sum_congr rfl fun i _ => ?_
  push_cast; ring
theorem dl_indicator_add_eq_two_mul_card {k : ℕ} (I : Finset (Fin (k + 1))) : dl (fun i => if i ∈ I then 1 else 0) + (I.card * (k + 1 - I.card) : ℕ) =
    2 * (Finset.univ.filter fun x : Fin (k + 1) × Fin (k + 1) => x.1 < x.2 ∧ x.1 ∈ I ∧ x.2 ∉ I).card := by
  let sg : Fin (k + 1) → Fin (k + 1) → ℤ := fun x y => (if x < y then 1 else 0) - if y < x then 1 else 0
  have h1 : ∀ i : Fin (k + 1), ∑ y, sg i y = (k : ℤ) - 2 * (i : ℕ) := fun i => by
    have a1 : (Finset.univ.filter fun y => i < y) = Finset.Ioi i := by ext; simp
    have a2 : (Finset.univ.filter fun y => y < i) = Finset.Iio i := by ext; simp
    simp only [sg, Finset.sum_sub_distrib, Finset.sum_boole, a1, a2, Fin.card_Ioi, Fin.card_Iio]
    have := i.2; omega
  have h2 : ∑ x ∈ I, ∑ y ∈ I, sg x y = 0 := by
    simp only [sg, Finset.sum_sub_distrib]; rw [Finset.sum_comm, sub_self]
  have h3 : dl (fun i => if i ∈ I then 1 else 0) = ∑ x ∈ I, ∑ y ∈ Iᶜ, sg x y := by
    refine Eq.trans ?_ ((congrArg (· + _) h2).trans (zero_add _))
    rw [← Finset.sum_add_distrib]
    simp only [Finset.sum_add_sum_compl, h1, dl, mul_ite, mul_one, mul_zero]
    simp
  have h4 : ((I.card * (k + 1 - I.card) : ℕ) : ℤ) = ∑ x ∈ I, ∑ y ∈ Iᶜ, 1 := by
    simp [Finset.card_compl]
  have h5 : (Finset.univ.filter fun x : Fin (k + 1) × Fin (k + 1) => x.1 < x.2 ∧ x.1 ∈ I ∧ x.2 ∉ I) =
      (I ×ˢ Iᶜ).filter fun x => x.1 < x.2 := by ext; simp; tauto
  rw [h3, h4, h5, ← Finset.sum_boole, Finset.sum_product, ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y hy => ?_
  have : x ≠ y := fun e => (Finset.mem_compl.1 hy) (e ▸ hx)
  rcases lt_or_gt_of_ne this with h | h <;> simp [sg, h, h.not_gt]
theorem shintani (zt : B2.LocalZetaHeckeIdentity) (pi : Lo.Pieri) (se : SymmetricFunctionAlgebra.SchurFunctionExistsUnique) {K : Type} [Field K] {O : ValuationSubring K} {π : Kˣ} {ψ : AddChar K R} {k : ℕ}
    (fr : Lo.Fr O π ψ) {W : GL (Fin (k + 1)) K → R} {A : Multiset R} {r : R} (lw : Lo.IsLeftWhittakerEquivariant ψ W) (rk : Lo.IsRightIntegralInvariant₄ O W) (hA : A.card = k + 1) (h0 : 0 ∉ A)
    (hr : r ^ 2 = Nat.card (Lo.κ O)) (hz : ∀ n g, Lo.Zn O π n W g = r ^ (k * n) * FunctionFieldLFunctionRoots.hC A n * W g) {s} (hs : SymmetricFunctionAlgebra.IsSch A s) (a : Fin (k + 1) → ℤ) :
    W (Lo.pw π a) = r ^ (-dl a) * s a * W 1 := by
  have hT := (zt K O π R ψ (k + 1) fr W A r rk hA hr).1.1 hz
  have hP := pi K O π R ψ k fr W lw rk
  have r0 : r ≠ 0 := by
    have := fr.1; have := fr.2.2.2.1
    rintro rfl
    exact (Nat.cast_ne_zero.2 (Nat.card_pos (α := Lo.κ O)).ne') (by rw [← hr]; simp : ((Nat.card (Lo.κ O) : ℕ) : R) = 0)
  have p0 : Lo.pw π (0 : Fin (k + 1) → ℤ) = 1 := Units.ext (by simp [Lo.pw])
  have : SymmetricFunctionAlgebra.IsSch A fun a => s a + r ^ dl a * W (Lo.pw π a) - W 1 * s a := by
    refine ⟨by simp [hs.1, dl, p0], fun a ha => by simp [hs.2.1 a ha, (hP a).1 ha], fun a ha j => ?_⟩
    have e : ∑ I ∈ Finset.powersetCard j Finset.univ, r ^ dl (a + fun i => if i ∈ I then 1 else 0) * W (Lo.pw π (a + fun i => if i ∈ I then 1 else 0)) =
        A.esymm j * (r ^ dl a * W (Lo.pw π a)) := by
      apply mul_left_cancel₀ (pow_ne_zero (j * (k + 1 - j)) r0)
      have := (hP a).2 ha j
      rw [hT] at this
      calc _ = r ^ dl a * (r ^ (j * (k + 1 - j)) * A.esymm j * W (Lo.pw π a)) := ?_
        _ = _ := by ring
      rw [this, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun I hI => ?_
      rw [← Finset.mem_powersetCard_univ.1 hI, ← hr, ← pow_mul, ← mul_assoc, ← mul_assoc, ← zpow_natCast, ← zpow_natCast, ← zpow_add₀ r0, ← zpow_add₀ r0, modulus_exponent_add]
      have := dl_indicator_add_eq_two_mul_card I
      congr 2; push_cast at *; omega
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, e, hs.2.2 a ha j]; ring
  have := congrFun ((se R _ A hA h0).unique this hs) a
  rw [_root_.zpow_neg]; field_simp; linear_combination this
end PadicSections.G.FunctionFieldLanglands.Cv.WhittakerUnfolding
