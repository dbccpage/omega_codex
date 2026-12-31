import Gln.AbelianVarieties.PadicPeriodBound.SiegelFamilies.Parts.Rows
import Gln.AbelianVarieties.MumfordTate.TateForms.Analysis.TaylorSeries.Recursion

open Complex Matrix
noncomputable section
namespace MumfordTateTateForms.LG.LevelRing.A
variable {r : ℕ} {α α' β β' γ γ' X S : Type}

def sl (e : Fin r × α ≃ α') (a : Fin r) (x : α' → X) : α → X := fun i => x (e (a, i))
def gl (e : Fin r × α ≃ α') (f : Fin r → α → X) : α' → X := fun s => f (e.symm s).1 (e.symm s).2
variable (e : Fin r × α ≃ α') (e' : Fin r × β ≃ β') (e'' : Fin r × γ ≃ γ')
@[simp] theorem gl_ap (f : Fin r → α → X) (a i) : gl e f (e (a, i)) = f a i := by simp [gl]
@[simp] theorem sl_gl (f : Fin r → α → X) (a) : sl e a (gl e f) = f a := funext (gl_ap e f a)
theorem sl_ext {x y : α' → X} (h : ∀ a, sl e a x = sl e a y) : x = y := funext fun s => by
  obtain ⟨⟨a, i⟩, rfl⟩ := e.surjective s
  exact congrFun (h a) i
@[simp] theorem gl_sl (x : α' → X) : gl e (fun a => sl e a x) = x := sl_ext e fun a => sl_gl ..

variable [CommRing S]
def bk (M : Fin r → Matrix α β S) : Matrix α' β' S := of fun s t =>
  if (e.symm s).1 = (e'.symm t).1 then M (e.symm s).1 (e.symm s).2 (e'.symm t).2 else 0
theorem blockDiagonalMatrix_apply_equiv (M : Fin r → Matrix α β S) (s t) : bk e e' M (e s) (e' t) = if s.1 = t.1 then M s.1 s.2 t.2 else 0 := by
  simp [bk]
theorem matrix_ext_blocks {M N : Matrix α' β' S} (h : ∀ a i b j, M (e (a, i)) (e' (b, j)) = N (e (a, i)) (e' (b, j))) : M = N := by
  ext s t
  obtain ⟨⟨a, i⟩, rfl⟩ := e.surjective s
  obtain ⟨⟨b, j⟩, rfl⟩ := e'.surjective t
  exact h ..
theorem reindexedBlockDiagonal_transpose (M : Fin r → Matrix α β S) : (bk e e' M)ᵀ = bk e' e fun a => (M a)ᵀ := matrix_ext_blocks e' e fun a i b j => by
  rw [transpose_apply, blockDiagonalMatrix_apply_equiv, blockDiagonalMatrix_apply_equiv]
  by_cases h : a = b
  · subst h; simp
  · simp [h, Ne.symm h]
theorem reindexedBlockDiagonal_smul (c : S) (M : Fin r → Matrix α β S) : c • bk e e' M = bk e e' fun a => c • M a := matrix_ext_blocks e e' fun a i b j => by
  simp [blockDiagonalMatrix_apply_equiv]
theorem reindexedBlockDiagonal_map₂ {S' : Type} [CommRing S'] (f : S → S') (h : f 0 = 0) (M : Fin r → Matrix α β S) :
    (bk e e' M).map f = bk e e' fun a => (M a).map f := matrix_ext_blocks e e' fun a i b j => by
  simp [blockDiagonalMatrix_apply_equiv, apply_ite f, h]
theorem reindexedBlockDiagonal_one₃ [DecidableEq α] [DecidableEq α'] : bk e e (fun _ => (1 : Matrix α α S)) = 1 := matrix_ext_blocks e e fun a i b j => by
  simp [blockDiagonalMatrix_apply_equiv, one_apply, ite_and]
variable [Fintype α] [Fintype α'] [Fintype β] [Fintype β']
theorem sum_sl (f : α' → S) : ∑ s, f s = ∑ a, ∑ i, f (e (a, i)) := by
  rw [← e.sum_comp, Fintype.sum_prod_type]
theorem dot_sl (x y : α' → S) : x ⬝ᵥ y = ∑ a, sl e a x ⬝ᵥ sl e a y := sum_sl e _
omit [Fintype α] [Fintype α'] in
theorem sl_mv (M : Fin r → Matrix α β S) (x a) : sl e a (bk e e' M *ᵥ x) = M a *ᵥ sl e' a x := funext fun i => by
  simp [sl, mulVec, dotProduct, sum_sl e', blockDiagonalMatrix_apply_equiv]
omit [Fintype α] [Fintype α'] in
theorem reindexedBlockDiagonal_mul₃ (M : Fin r → Matrix α β S) (N : Fin r → Matrix β γ S) :
    bk e e' M * bk e' e'' N = bk e e'' fun a => M a * N a := matrix_ext_blocks e e'' fun a i b j => by
  by_cases h : a = b <;> simp [mul_apply, sum_sl e', blockDiagonalMatrix_apply_equiv, h]

def slL (a : Fin r) : (α' → ℂ) →L[ℂ] α → ℂ := ContinuousLinearMap.pi fun i => .proj (e (a, i))
theorem analyticAt_blockSlice (a z) : AnalyticAt ℂ (sl (X := ℂ) e a) z := (slL e a).analyticAt z
variable [DecidableEq α] [DecidableEq α']
theorem partialDeriv_comp_blockSlice {f : (α → ℂ) → ℂ} {b z} (h : DifferentiableAt ℂ f (sl e b z)) (a k) :
    partialDerivAt (e (a, k)) (fun x => f (sl e b x)) z = if a = b then partialDerivAt k f (sl e b z) else 0 := by
  have := (h.hasFDerivAt.comp z (slL e b).hasFDerivAt).fderiv
  refine (congrArg (· (Pi.single (e (a, k)) 1)) this).trans ?_
  have q : slL e b (Pi.single (e (a, k)) 1) = if a = b then Pi.single k 1 else 0 := by
    funext i
    by_cases h : a = b
    · simp [slL, h, Pi.single_apply]
    · simp [slL, h, Pi.single_apply, Ne.symm h]
  simp only [ContinuousLinearMap.comp_apply, q]
  split_ifs
  · rfl
  · exact map_zero _
def BlockProductFunction (F : Fin r → (α → ℂ) → ℂ) (z : α' → ℂ) : ℂ := ∏ a, F a (sl e a z)
omit [Fintype α] [Fintype α'] [DecidableEq α] [DecidableEq α'] in
theorem blockProduct_update (F : Fin r → (α → ℂ) → ℂ) (a f z) :
    BlockProductFunction e (Function.update F a f) z = f (sl e a z) * ∏ b ∈ Finset.univ.erase a, F b (sl e b z) := by
  rw [BlockProductFunction, ← Finset.mul_prod_erase _ _ (Finset.mem_univ a), Function.update_self]
  exact congrArg _ (Finset.prod_congr rfl fun b hb => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hb)])
theorem partialDeriv_blockProduct_of_differentiableAt {F : Fin r → (α → ℂ) → ℂ} {z} (h : ∀ b, DifferentiableAt ℂ (F b) (sl e b z)) (a k) :
    partialDerivAt (e (a, k)) (BlockProductFunction e F) z = BlockProductFunction e (Function.update F a (partialDerivAt k (F a))) z := by
  have := fderiv_finset_prod (𝕜 := ℂ) (u := Finset.univ) (g := fun b x => F b (sl e b x)) (x := z)
    fun b _ => (h b).comp z (analyticAt_blockSlice e b z).differentiableAt
  refine (congrArg (· (Pi.single (e (a, k)) 1)) this).trans ?_
  simp only [ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply, ← partialDeriv_eq_fderiv_single, partialDeriv_comp_blockSlice e (h _)]
  simp [blockProduct_update, mul_comm]

open MvPowerSeries in
theorem coeff_taylorSeries_comp_blockSlice (a) (d : α' →₀ ℕ) : ∀ f : (α → ℂ) → ℂ, AnalyticAt ℂ f 0 → coeff d (tc fun x => f (sl e a x)) =
    if ∀ b i, b ≠ a → d (e (b, i)) = 0 then coeff (Finsupp.equivFunOnFinite.symm (sl e a d)) (tc f) else 0 := by
  induction' hn : d.degree with m ih generalizing d
  · obtain rfl := (Finsupp.degree_eq_zero_iff d).1 hn
    intro f _
    rw [if_pos (by simp), show Finsupp.equivFunOnFinite.symm (sl e a ⇑(0 : α' →₀ ℕ)) = 0 from Finsupp.ext fun _ => rfl, taylorCoeff_zero₄, taylorCoeff_zero₄]
    rfl
  intro f hf
  obtain ⟨s, hs⟩ : ∃ s, d s ≠ 0 := by
    by_contra! q
    rw [show d = 0 from Finsupp.ext q] at hn
    simp at hn
  obtain ⟨d, rfl⟩ : ∃ d', d = d' + Finsupp.single s 1 :=
    ⟨d - Finsupp.single s 1, (tsub_add_cancel_of_le (Finsupp.single_le_iff.2 (Nat.pos_of_ne_zero hs))).symm⟩
  obtain ⟨⟨b, k⟩, rfl⟩ := e.surjective s
  have h0 : ((d (e (b, k)) : ℂ) + 1) ≠ 0 := Nat.cast_add_one_ne_zero _
  have an : AnalyticAt ℂ (fun x => f (sl e a x)) 0 := hf.comp_of_eq (analyticAt_blockSlice e a 0) rfl
  have ev : partialDerivAt (e (b, k)) (fun x => f (sl e a x)) =ᶠ[nhds 0] fun x => (if b = a then 1 else 0) * partialDerivAt k f (sl e a x) :=
    ((analyticAt_blockSlice e a 0).continuousAt.eventually hf.eventually_analyticAt).mono fun x hx => by
      rw [partialDeriv_comp_blockSlice e hx.differentiableAt]; simp
  refine mul_left_cancel₀ h0 ?_
  rw [← coeff_taylorSeries_partialDeriv an, taylorSeries_congr₂ ev, coeff_taylorSeries_const_mul, ih d (by simpa using hn) _ (partialDeriv_analyticAt hf k)]
  by_cases hb : b = a
  · subst hb
    have : Finsupp.equivFunOnFinite.symm (sl e b ⇑(d + Finsupp.single (e (b, k)) 1 : α' →₀ ℕ)) =
        Finsupp.equivFunOnFinite.symm (sl e b d) + Finsupp.single k 1 := Finsupp.ext fun i => by
      simp [sl, Finsupp.single_apply]
    rw [if_pos rfl, one_mul, this, coeff_taylorSeries_partialDeriv hf, mul_ite, mul_zero]
    refine if_congr (forall₃_congr fun c i hc => by simp [Finsupp.single_apply, hc.symm]) rfl rfl
  · rw [if_neg hb, zero_mul, if_neg (fun q => hs (q b k hb)), mul_zero]

abbrev fp {r n : ℕ} : Fin r × Fin n ≃ Fin (r * n) := finProdFinEquiv
variable {g : ℕ}
def ix (r g : ℕ) : Fin r × Fin (g + g) ≃ Fin (r * g + r * g) :=
  (((Equiv.prodCongr (.refl _) finSumFinEquiv.symm).trans (Equiv.prodSumDistrib _ _ _)).trans (Equiv.sumCongr fp fp)).trans finSumFinEquiv
theorem powerIndex_castAdd (a i) : ix r g (a, Fin.castAdd g i) = Fin.castAdd _ (fp (a, i)) := by simp [ix]
theorem powerIndex_natAdd (a i) : ix r g (a, Fin.natAdd g i) = Fin.natAdd _ (fp (a, i)) := by simp [ix, -Fin.natAdd_eq_addNat]
theorem fs_sl (a) (x : Fin (r * g + r * g) → X) : fs (sl (ix r g) a x) = sl fp a (fs x) := funext fun i => congrArg x (powerIndex_castAdd a i)
theorem secondHalf_blockSlice (a) (x : Fin (r * g + r * g) → X) : sn (sl (ix r g) a x) = sl fp a (sn x) := funext fun i => congrArg x (powerIndex_natAdd a i)
theorem symplecticMatrix_eq_blockDiagonal : StandardAlternatingMatrix₂ S (r * g) = bk (ix r g) (ix r g) fun _ => StandardAlternatingMatrix₂ S g := matrix_ext_blocks (ix r g) (ix r g) fun a i b j => by
  rw [blockDiagonalMatrix_apply_equiv]
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> refine Fin.addCases (fun j => ?_) (fun j => ?_) j <;>
    simp [powerIndex_castAdd, powerIndex_natAdd, StandardAlternatingMatrix₂, one_apply, ite_and, apply_ite (Neg.neg : S → S), -Fin.natAdd_eq_addNat]
theorem periodMatrix_blockDiagonal (Ω : Fin r → Mat ℂ g) : NormalizedPeriodMatrix (bk fp fp Ω) = bk fp (ix r g) fun a => NormalizedPeriodMatrix (Ω a) := matrix_ext_blocks fp (ix r g) fun a i b j => by
  rw [blockDiagonalMatrix_apply_equiv]
  refine Fin.addCases (fun j => ?_) (fun j => ?_) j
  · simp [powerIndex_castAdd, NormalizedPeriodMatrix, blockDiagonalMatrix_apply_equiv]
  · simp [powerIndex_natAdd, NormalizedPeriodMatrix, Pi.single_apply, ite_and, eq_comm, -Fin.natAdd_eq_addNat]

end MumfordTateTateForms.LG.LevelRing.A
