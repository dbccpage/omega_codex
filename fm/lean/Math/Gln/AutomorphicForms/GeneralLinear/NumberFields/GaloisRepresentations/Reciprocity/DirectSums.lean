import Gln.AutomorphicForms.GeneralLinear.NumberFields.GaloisRepresentations.Reciprocity.BrauerNesbitt

open NumberField Filter RamanujanSelberg Matrix
noncomputable section
namespace GeneralLinearForms.Reciprocity
open FiniteCoverTheory.Statement (GaloisGroup HasPolynomial)
namespace BlockSum

section
variable {G k : Type} [Group G] [Field k] {d e : ℕ} (u : G →* GL (Fin d) k) (w : G →* GL (Fin e) k)
def add : G →* GL (Fin (d + e)) k := MonoidHom.toHomUnits
  { toFun g := reindex finSumFinEquiv finSumFinEquiv (fromBlocks (u g).val 0 0 (w g).val)
    map_one' := by simp
    map_mul' g h := by simp [submatrix_mul_equiv, fromBlocks_multiply] }
theorem val (g : G) : (add u w g).val = reindex finSumFinEquiv finSumFinEquiv (fromBlocks (u g).val 0 0 (w g).val) := rfl
theorem trace (g : G) : (add u w g).val.trace = (u g).val.trace + (w g).val.trace := by
  simp [val, Matrix.trace, Fin.sum_univ_add]
theorem charpoly (g : G) : (add u w g).val.charpoly = (u g).val.charpoly * (w g).val.charpoly := by
  rw [val, charpoly_reindex, charpoly_fromBlocks_zero₁₂]
theorem semisimple (hu : Semisimple u) (hw : Semisimple w) : Semisimple (add u w) := by
  rw [BrauerNesbitt₃.semisimple_iff] at *
  have := BrauerNesbitt₃.prod (A := MonoidAlgebra k G) (M := BrauerNesbitt₃.Mod u) (N := BrauerNesbitt₃.Mod w)
  let f : ((Fin d → k) × (Fin e → k)) ≃ₗ[k] (Fin (d + e) → k) :=
    (LinearEquiv.sumArrowLequivProdArrow _ _ k k).symm.trans (LinearEquiv.funCongrLeft k k finSumFinEquiv.symm)
  have key (g : G) (x y) : f ((u g).val *ᵥ x, (w g).val *ᵥ y) = (add u w g).val *ᵥ f (x, y) := by
    have : ∀ x y, f (x, y) = Sum.elim x y ∘ finSumFinEquiv.symm := fun _ _ => rfl
    simp [this, val, submatrix_mulVec_equiv, Function.comp_assoc, fromBlocks_mulVec]
  let f' : (BrauerNesbitt₃.Mod u × BrauerNesbitt₃.Mod w) →ₗ[k] BrauerNesbitt₃.Mod (add u w) := f.toLinearMap
  refine .of_surjective (MonoidAlgebra.equivariantOfLinearOfComm f' fun g ⟨x, y⟩ => ?_) f.surjective
  rw [Prod.smul_mk, BrauerNesbitt₃.act, BrauerNesbitt₃.act, BrauerNesbitt₃.act]
  exact key g x y
end

variable {K k : Type} [Field K] [NumberField K] [Field k] [TopologicalSpace k] {d e : ℕ}
def continuousDirectSum (u : Rep K k d) (w : Rep K k e) : Rep K k (d + e) where
  toMonoidHom := add u.toMonoidHom w.toMonoidHom
  continuous_toFun := by
    have : Continuous fun g => (add u.toMonoidHom w.toMonoidHom g).val :=
      ((Units.continuous_val.comp u.continuous).matrix_fromBlocks continuous_const continuous_const (Units.continuous_val.comp w.continuous)).matrix_reindex _ _
    exact Units.continuous_iff.2 ⟨this, this.comp continuous_inv⟩
variable {u : Rep K k d} {w : Rep K k e}
theorem poly {v P Q} (hu : HasPolynomial u v P) (hw : HasPolynomial w v Q) : HasPolynomial (continuousDirectSum u w) v (P * Q) := fun 𝔓 h1 h2 σ =>
  ⟨fun h => Units.ext <| (val _ _ σ).trans <| by simp [(hu 𝔓 h1 h2 σ).1 h, (hw 𝔓 h1 h2 σ).1 h],
    fun h => (charpoly _ _ σ).trans <| congrArg₂ _ ((hu 𝔓 h1 h2 σ).2 h) ((hw 𝔓 h1 h2 σ).2 h)⟩
theorem unramified (hu : Unramified u) (hw : Unramified w) : Unramified (continuousDirectSum u w) :=
  (hu.and hw).mono fun _ ⟨⟨_, h⟩, _, h'⟩ => ⟨_, poly h h'⟩
theorem trace_continuousDirectSum (σ) : (continuousDirectSum u w σ).val.trace = (u σ).val.trace + (w σ).val.trace := trace _ _ σ
theorem hasPolynomial_one_of_dim_zero (u : Rep K k 0) (v) : HasPolynomial u v 1 := fun _ _ _ _ => ⟨fun _ => Units.ext (Subsingleton.elim _ _), fun _ => det_isEmpty⟩

variable {ℓ : ℕ} [Fact ℓ.Prime]
theorem integral {m m'} {V : Rep K ℚ_[ℓ] d} {W : Rep K ℚ_[ℓ] e} (hV : IntegralTraces m V) (hW : IntegralTraces m' W) : IntegralTraces (m + m') (continuousDirectSum V W) := by
  obtain ⟨h1, b, hb⟩ := hV
  obtain ⟨h2, c, hc⟩ := hW
  refine ⟨unramified h1 h2, m + m' + b + c + 1, (hb.and hc).mono fun v ⟨hb, hc⟩ σ hσ => ?_⟩
  obtain ⟨x, hx, hx'⟩ := hb σ hσ
  obtain ⟨y, hy, hy'⟩ := hc σ hσ
  have hN : 2 ≤ (v.asIdeal.absNorm : ℤ) := mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm v
  generalize v.asIdeal.absNorm = N at *
  refine ⟨N ^ m' * x + N ^ m * y, by push_cast; rw [trace_continuousDirectSum, ← hx, ← hy]; ring, ?_⟩
  have p (i) : (0 : ℤ) ≤ N ^ i := by positivity
  have e1 : |(N : ℤ) ^ m' * x| ≤ N ^ (m + m' + b + c) := by
    rw [abs_mul, abs_of_nonneg (p _)]
    exact (mul_le_mul_of_nonneg_left hx' (p _)).trans (pow_add (N : ℤ) m' b ▸ pow_le_pow_right₀ (by omega) (by omega))
  have e2 : |(N : ℤ) ^ m * y| ≤ N ^ (m + m' + b + c) := by
    rw [abs_mul, abs_of_nonneg (p _)]
    exact (mul_le_mul_of_nonneg_left hy' (p _)).trans (pow_add (N : ℤ) m c ▸ pow_le_pow_right₀ (by omega) (by omega))
  have := mul_le_mul_of_nonneg_left hN (p (m + m' + b + c))
  rw [pow_succ]
  linarith [abs_add_le ((N : ℤ) ^ m' * x) (N ^ m * y)]
theorem arithmetic {u : Rep K (PadicAlgCl ℓ) d} {w : Rep K (PadicAlgCl ℓ) e} (hu : Arithmetic u) (hw : Arithmetic w) : Arithmetic (continuousDirectSum u w) := by
  obtain ⟨h1, m, n, V, hV, d', u', hu⟩ := hu
  obtain ⟨h2, m', n', W, hW, e', w', hw⟩ := hw
  exact ⟨unramified h1 h2, _, _, _, integral hV hW, _, add u' w', fun σ => by rw [trace_continuousDirectSum, trace_continuousDirectSum, trace, map_add, hu, hw]; ring⟩
def nil : Rep K k 0 := ⟨1, continuous_const⟩
end BlockSum
open BlockSum

theorem s_sum (K : Type) [Field K] [NumberField K] (ℓ : ℕ) [Fact ℓ.Prime] : St_sum K ℓ := by
  intro s
  induction s with
  | zero =>
    intro n u
    rw [Fin.sum_univ_zero]
    exact ⟨nil, fun _ V hV => ⟨V, hV, .of_eq (Subsingleton.elim _ _) (Subsingleton.elim _ _)⟩,
      fun _ => ⟨.of_forall fun v => ⟨_, hasPolynomial_one_of_dim_zero _ v⟩, 0, 0, nil, ⟨.of_forall fun v => ⟨_, hasPolynomial_one_of_dim_zero _ v⟩, 0, .of_forall fun v σ _ => ⟨0, by simp, by simp⟩⟩, 0, 1, fun σ => by simp⟩,
      fun σ => by simp, fun v P _ => by simpa using hasPolynomial_one_of_dim_zero _ v⟩
  | succ s ih =>
    intro n u
    obtain ⟨r, h1, h2, h3, h4⟩ := ih (fun i => n i.succ) fun i => u i.succ
    rw [Fin.sum_univ_succ]
    exact ⟨continuousDirectSum (u 0) r, fun h => semisimple _ _ (h 0) (h1 fun i => h _), fun h => arithmetic (h 0) (h2 fun i => h _),
      fun σ => by rw [trace_continuousDirectSum, h3, Fin.sum_univ_succ], fun v P h => by rw [Fin.prod_univ_succ]; exact poly (h 0) (h4 v _ fun i => h _)⟩

end GeneralLinearForms.Reciprocity
