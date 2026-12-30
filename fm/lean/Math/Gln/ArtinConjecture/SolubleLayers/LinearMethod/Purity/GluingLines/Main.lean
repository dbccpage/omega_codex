import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Purity.GluingLines.Merging
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Purity.GluingLines.ConjugateLines
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Purity.GluingLines.UniqueLift
namespace ArtinSoluble.L.Purity₂.GluingLines
open Matrix Lin
set_option linter.unusedSectionVars false
variable {k σ ι m n : Type} [Field k] [CharZero k] [IsAlgClosed k] [Fintype σ] [Fintype ι] [DecidableEq ι] [Fintype m] [DecidableEq m]
  [Fintype n] [DecidableEq n] {r : m → σ} {c : n → σ} {f ζ ζ' : Matrix m n k → (ι → k) → k}

theorem Auto.span (γ : Auto r c f) {P : Matrix m m k} {Q : Matrix n n k} (e : ∀ w : Matrix m n k, Blk r c w → P * w * Q = γ.P * w * γ.Q) (w : γ.fix) :
    w ∈ AddSubmonoid.closure {d : γ.fix | ∃ (N : ℕ) (φ : m → k) (e : n → k), d.1 = ∑ i ∈ .range N, P ^ i * vecMulVec φ e * Q ^ i} := by
  obtain ⟨N, pos, p, q⟩ := γ.order
  have suc : ∀ (P : Matrix m m k) (Q : Matrix n n k) (X : Matrix m n k) (l : ℕ), P ^ (l + 1) * X * Q ^ (l + 1) = P * (P ^ l * X * Q ^ l) * Q :=
    fun P Q X l => by simp only [pow_succ' P, pow_succ Q, Matrix.mul_assoc]
  let X (a : m × n) : Matrix m n k := vecMulVec (Pi.single a.1 ((N : k)⁻¹ * w.1 a.1 a.2)) (Pi.single a.2 1)
  have b : ∀ a (l : ℕ), Blk r c (γ.P ^ l * X a * γ.Q ^ l) ∧ γ.P ^ l * X a * γ.Q ^ l = P ^ l * X a * Q ^ l := fun a l => by
    induction l with
    | zero => exact ⟨fun i j ne => by have := w.2.1 i j ne; simp [X, vecMulVec_apply, Pi.single_apply]; grind, by simp⟩
    | succ l ih => rw [suc, suc, ← ih.2]; exact ⟨γ.blk _ ih.1, (e _ ih.1).symm⟩
  let d (a) : γ.fix := ⟨∑ l ∈ .range N, γ.P ^ l * X a * γ.Q ^ l, fun i j ne => by simp [Matrix.sum_apply, (b a _).1 i j ne], by
    simpa [Matrix.mul_sum, Matrix.sum_mul, suc, Finset.sum_range_succ, p, q] using (Finset.sum_range_succ' (fun l => γ.P ^ l * X a * γ.Q ^ l) N).symm⟩
  have fx : ∀ l : ℕ, γ.P ^ l * w.1 * γ.Q ^ l = w.1 := fun l => by
    induction l with
    | zero => simp
    | succ l ih => rw [suc, ih, w.2.2]
  have s : ∑ a, X a = (N : k)⁻¹ • w.1 := by ext; simp [X, Matrix.sum_apply, vecMulVec_apply, Pi.single_apply, Fintype.sum_prod_type]
  have : ∑ a, d a = w := Subtype.ext (by
    rw [Submodule.coe_sum]
    simp only [d]; rw [Finset.sum_comm]
    simp [← Matrix.sum_mul, ← Matrix.mul_sum, s, fx, ← Nat.cast_smul_eq_nsmul k, pos.ne'])
  exact this ▸ sum_mem fun a _ => AddSubmonoid.subset_closure ⟨N, Pi.single a.1 ((N : k)⁻¹ * w.1 a.1 a.2), Pi.single a.2 1,
    by simp only [d]; exact Finset.sum_congr rfl fun l _ => (b a l).2⟩

theorem Mergeable.exists_unique [Nontrivial ι] (h : Mergeable r c f)
    (live : ∀ q, ∃ w w' t, Blk r c w ∧ Blk r c w' ∧ f w t * f w' (t + Pi.single q 1) ≠ f w' t * f w (t + Pi.single q 1))
    (sep : ∀ q q', q ≠ q' → ∃ γ : Auto r c f, (γ.τ q = q' ∨ γ.τ q' = q') ∧ γ.Splits q ∨ γ.τ q = q ∧ γ.Splits q') :
    ∃ G, IsLift r c f G ∧ ∀ G', IsLift r c f G' → ∃ d : σ ⊕ ι → k, (∀ s, d s ≠ 0) ∧
      ∀ j i, G' j i = d (Sum.map c id j) / d (Sum.map r id i) * G j i := by
  obtain ⟨ζ, M, e⟩ := h.exists_merged
  have e₀ := e 0 fun _ _ _ => rfl
  have l : HasNonzeroJacobians ζ := fun q => by
    obtain ⟨w, w', t, b, b', ne⟩ := live q
    rw [← e w b, ← e w' b'] at ne
    have lp := fun w w' => (M.lp w).mul ((M.lp w').shift (Pi.single q 1))
    obtain ⟨t, ne, x, y⟩ := (((lp w w').ev_ne (lp w' w) ne).and (M.ev.and
      (((M.lp 0).shift (Pi.single q 1)).ev (x := -Pi.single q 1) (by simpa using M.ne)))).exists
    obtain ⟨G, g⟩ := M.pure _ x; obtain ⟨G', g'⟩ := M.pure _ y
    by_contra! z
    obtain rfl : G' = G := ext_bil fun α β => mul_left_cancel₀ (mul_ne_zero x y) (by
      have := z t α β
      simp only [J, g (vecMulVec _ _), g' (vecMulVec _ _), GluingLines.det_one] at this
      linear_combination this)
    exact ne (by rw [g w, g w', g' w, g' w']; ring)
  let ζT (W : Matrix n m k) := ζ Wᵀ
  have MT : Merged ζT := ⟨fun W => M.ma _, M.ne, fun t ne => let ⟨G, g⟩ := M.pure t ne; ⟨Gᵀ, fun W => (g _).trans (by
    rw [det_one_add_mul_comm, ← det_transpose]; simp [ζT])⟩⟩
  have JT : ∀ y t α β, J ζT y t β α = J ζ y t α β := by simp [J, ζT]
  have lT : HasNonzeroJacobians ζT := fun q => let ⟨t, α, β, x⟩ := l q; ⟨t, β, α, by rwa [JT]⟩
  have key : ∀ (T : ι → ι → Prop), (∀ {a b}, T a b → T b a) → (∀ {a b c}, T a b → T b c → T a c) →
      (∀ (γ : Auto r c f) P Q, Sym ζ P Q γ.τ → (∀ w : Matrix m n k, Blk r c w → P * w * Q = γ.P * w * γ.Q) →
        (∀ a b, T a b → T (γ.τ a) (γ.τ b)) ∧ ∀ q, γ.Splits q → ¬ T q (γ.τ q)) → ∀ a b, a ≠ b → ¬ T a b := fun T sy tr H a b ne w => by
    obtain ⟨γ, s⟩ := sep a b ne
    obtain ⟨d, nz, g⟩ := h.unique (ζ' := fun W t => ζ (γ.P * W * γ.Q) (t ∘ γ.τ)) M ⟨fun W => (M.ma _).perm _, by simpa using M.ne, fun t ne => by
      obtain ⟨G, g⟩ := M.pure (t ∘ γ.τ) (by simpa using ne)
      exact ⟨γ.Q * G * γ.P, fun W => by rw [g]; simp [Matrix.mul_assoc, det_one_add_mul_comm γ.P]⟩⟩ e
      fun w b => funext fun t => by rw [e _ (γ.blk w b), γ.eq w t b]
    obtain ⟨mp, no⟩ := H γ (γ.P * diagonal (d ∘ r)) (diagonal (d ∘ c)⁻¹ * γ.Q) (fun W t => by simp only [g W, Matrix.mul_assoc]) fun w b => by
      have : diagonal (d ∘ r) * w * diagonal (d ∘ c)⁻¹ = w := by
        ext i j; by_cases x : r i = c j
        · simp [x]; field_simp [nz (c j)]
        · simp [b i j x]
      conv_rhs => rw [← this]
      simp only [Matrix.mul_assoc]
    have w' := mp _ _ w
    rcases s with ⟨x | x, s⟩ | ⟨x, s⟩
    exacts [no _ s (x ▸ w), no _ s (tr w (sy (by rwa [x] at w'))), no _ s (tr (sy w) (by rwa [x] at w'))]
  have n₁ := key (Twin ζ) Par.symm (fun a b => Par.trans a b (l _)) fun γ P Q s g => ⟨fun a b w => w.map M s,
    fun q ⟨t, y, a, b, ht, hy, sup, ne, mv, fac⟩ => M.no_twin l s γ.fix.subtype (fun w => (g _ w.2.1).trans w.2.2) (γ.span g) ht hy sup (e₀ ▸ ne) mv
      fun u => (fac u).imp fun H x => ⟨x.1, fun w => (congrFun (e _ w.2.1) _).trans (x.2 w)⟩⟩
  have n₂ := key (Twin ζT) Par.symm (fun a b => Par.trans a b (lT _)) fun γ P Q s g =>
    have s : Sym ζT Qᵀ Pᵀ γ.τ := fun W t => by simpa [ζT, Matrix.mul_assoc] using s Wᵀ t
    ⟨fun a b w => w.map MT s, fun q ⟨t, y, a, b, ht, hy, sup, ne, mv, fac⟩ =>
      MT.no_twin lT s ((transposeLinearEquiv m n k k).toLinearMap ∘ₗ γ.fix.subtype)
      (fun w => by simpa [Matrix.mul_assoc] using congrArg transpose ((g _ w.2.1).trans w.2.2))
      (fun w => AddSubmonoid.closure_mono (by
        rintro d ⟨N, φ, e, x⟩
        exact ⟨N, e, φ, by simpa [transpose_sum, Matrix.mul_assoc] using congrArg transpose x⟩) (γ.span g w)) ht hy sup (show ζ 0 t ≠ 0 from e₀ ▸ ne) mv
      fun u => (fac u).imp fun H x => ⟨x.1, fun w => (congrFun (e _ w.2.1) _).trans (x.2 w)⟩⟩
  have ind : ∀ᶠ t in zariskiGeneralPointFilter k _, Indep ζ t := by
    simp only [Indep, Filter.eventually_all]
    exact fun a b ne => (M.ev_of_not_twin (n₁ a b ne)).and (by simpa only [JT] using MT.ev_of_not_twin (n₂ a b ne))
  obtain ⟨t, ne, ind⟩ := (M.ev.and ind).exists
  obtain ⟨G, g⟩ := M.exists_eq_mul_blockDet_of_merged ne ind
  rw [e₀] at g
  refine ⟨G, fun w t b => e w b ▸ g w t, fun G' g' => ?_⟩
  obtain ⟨d, nz, x⟩ := h.unique (ζ' := fun W t => f 0 0 * gs G' W t) M ⟨fun W => ((merged_blockDet G').ma W).const_mul _, by simpa using h.ne,
    fun t z => ((merged_blockDet G').pure t (right_ne_zero_of_mul z)).imp fun H e W => by rw [e, mul_assoc]⟩ e fun w b => funext fun t => (g' w t b).symm
  obtain ⟨d', nz', y⟩ := lineGauge_of_gs_eq_of_indep (G' := diagonal (Sum.elim (d ∘ c)⁻¹ (1 : ι → k)) * G' * diagonal (Sum.elim (d ∘ r) (1 : ι → k))) g ne ind
    (funext₂ fun W s => mul_left_cancel₀ h.ne (by
      rw [← g, x, gs, ← Matrix.mul_assoc, det_one_add_mul_comm]
      simp [gs, ← Matrix.mul_assoc, ← fromBlocks_diagonal, fromBlocks_multiply]))
  refine ⟨Sum.elim d d', Sum.rec nz nz', fun j i => ?_⟩
  have := congrFun₂ y j i
  simp only [mul_diagonal, diagonal_mul] at this
  clear * - this nz nz'
  rcases j with j | j <;> rcases i with i | i <;> simp at this ⊢ <;> grind

end ArtinSoluble.L.Purity₂.GluingLines
