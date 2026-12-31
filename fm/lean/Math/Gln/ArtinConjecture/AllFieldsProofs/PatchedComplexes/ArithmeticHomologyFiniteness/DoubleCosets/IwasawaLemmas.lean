import Gln.ArtinConjecture.AllFieldsProofs.PatchedComplexes.ArithmeticHomologyFiniteness.Parabolic.Defs
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Classical

namespace ArtinAllFieldsProofs.NeatLevelResolution.ParabolicIwasawaDecomposition
open ArtinAllFields.EF.Sh ArtinAllFields.Cx ArtinAllFields.Ch

section Loc
variable {F : Type} [Field F] (O : ValuationSubring F) {ι : Type} [Fintype ι] [DecidableEq ι]

def IntInv (k : Matrix ι ι F) : Prop :=
  ∃ k' : Matrix ι ι F, k * k' = 1 ∧ k' * k = 1 ∧ (∀ i j, k i j ∈ O) ∧ ∀ i j, k' i j ∈ O

theorem one_mem_O (i j : ι) : (1 : Matrix ι ι F) i j ∈ O := by
  rw [Matrix.one_apply]; split_ifs
  · exact one_mem _
  · exact zero_mem _

theorem intInv_one : IntInv O (1 : Matrix ι ι F) :=
  ⟨1, mul_one _, mul_one _, one_mem_O O, one_mem_O O⟩

theorem mul_mem_O {A B : Matrix ι ι F} (hA : ∀ i j, A i j ∈ O) (hB : ∀ i j, B i j ∈ O) (i j : ι) :
    (A * B) i j ∈ O := by
  rw [Matrix.mul_apply]; exact sum_mem fun l _ => mul_mem (hA i l) (hB l j)

theorem IntInv.mul {A B : Matrix ι ι F} (hA : IntInv O A) (hB : IntInv O B) : IntInv O (A * B) := by
  obtain ⟨A', h1, h2, h3, h4⟩ := hA
  obtain ⟨B', g1, g2, g3, g4⟩ := hB
  refine ⟨B' * A', ?_, ?_, mul_mem_O O h3 g3, mul_mem_O O g4 h4⟩
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc B, g1, Matrix.one_mul, h1]
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc A', h2, Matrix.one_mul, g2]

theorem mul_swap_apply (M : Matrix ι ι F) (a b x y : ι) :
    (M * (1 : Matrix ι ι F).submatrix (Equiv.swap a b) id) x y = M x (Equiv.swap a b y) := by
  rw [Matrix.mul_submatrix_one]; simp [Equiv.symm_swap]

theorem intInv_swap (a b : ι) : IntInv O ((1 : Matrix ι ι F).submatrix (Equiv.swap a b) id) := by
  have e : ((1 : Matrix ι ι F).submatrix (Equiv.swap a b) id) * ((1 : Matrix ι ι F).submatrix (Equiv.swap a b) id) = 1 := by
    ext x y; rw [mul_swap_apply]; simp [Matrix.one_apply]
  have m : ∀ i j, ((1 : Matrix ι ι F).submatrix (Equiv.swap a b) id) i j ∈ O := fun i j => by
    rw [Matrix.submatrix_apply]; exact one_mem_O O _ _
  exact ⟨_, e, e, m, m⟩

theorem val_zero_of_le {x y : F} (h : O.valuation x ≤ O.valuation y) (hy : y = 0) : x = 0 := by
  rw [hy, map_zero, le_zero_iff] at h
  exact (Valuation.zero_iff _).1 h

theorem div_mem_of_le {x y : F} (h : O.valuation x ≤ O.valuation y) : x / y ∈ O := by
  by_cases hy : y = 0
  · simp [hy]
  · rw [← ValuationSubring.valuation_le_one_iff, map_div₀]
    exact (div_le_one₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hy))).2 h

theorem clear_row [LinearOrder ι] (M : Matrix ι ι F) (i0 : ι) (s : Finset ι) (hs : ∀ x ∈ s, i0 < x)
    (hrow : ∀ i ∈ s, ∀ j < i, M i j = 0) (hpiv : ∀ j < i0, O.valuation (M i0 j) ≤ O.valuation (M i0 i0)) :
    ∃ k : Matrix ι ι F, IntInv O k ∧ ∀ i ∈ insert i0 s, ∀ j < i, (M * k) i j = 0 := by
  set c : ι → F := fun j => if j < i0 then -(M i0 j / M i0 i0) else 0 with hc
  have ci : c i0 = 0 := by simp [hc]
  have cm : ∀ j, c j ∈ O := fun j => by
    simp only [hc]; split_ifs with h
    · exact neg_mem (div_mem_of_le O (hpiv j h))
    · exact zero_mem _
  set V := Matrix.vecMulVec (Pi.single i0 (1 : F)) c with hV
  have VV : V * V = 0 := by
    rw [hV, Matrix.vecMulVec_mul_vecMulVec, dotProduct_single, ci]; simp
  have mV : ∀ i j, V i j ∈ O := fun i j => by
    rw [hV, Matrix.vecMulVec_apply, Pi.single_apply]; split_ifs
    · rw [one_mul]; exact cm j
    · rw [zero_mul]; exact zero_mem _
  refine ⟨1 + V, ⟨1 - V, ?_, ?_, fun i j => ?_, fun i j => ?_⟩, ?_⟩
  · rw [Matrix.add_mul, Matrix.mul_sub, Matrix.mul_sub, VV, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul]; abel
  · rw [Matrix.sub_mul, Matrix.mul_add, Matrix.mul_add, VV, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul]; abel
  · rw [Matrix.add_apply]; exact add_mem (one_mem_O O i j) (mV i j)
  · rw [Matrix.sub_apply]; exact sub_mem (one_mem_O O i j) (mV i j)
  · have key : ∀ i j, (M * (1 + V)) i j = M i j + M i i0 * c j := by
      intro i j
      rw [Matrix.mul_add, Matrix.mul_one, Matrix.add_apply, hV, Matrix.mul_apply]
      simp [Matrix.vecMulVec_apply, Pi.single_apply]
    intro i hi j hj
    rw [key]
    rcases Finset.mem_insert.1 hi with h | hi
    · subst h
      simp only [hc, if_pos hj]
      by_cases hz : M i i = 0
      · rw [val_zero_of_le O (hpiv j hj) hz, hz]; simp
      · rw [mul_neg, mul_div_cancel₀ _ hz, add_neg_cancel]
    · rw [hrow i hi j hj, hrow i hi i0 (hs i hi)]; simp

theorem loc_tri [LinearOrder ι] (a : Matrix ι ι F) : ∃ k : Matrix ι ι F, IntInv O k ∧ ∀ i j, j < i → (a * k) i j = 0 := by
  suffices h : ∀ s : Finset ι, ∃ k : Matrix ι ι F, IntInv O k ∧ ∀ i ∈ s, ∀ j < i, (a * k) i j = 0 by
    obtain ⟨k, hk, h⟩ := h Finset.univ
    exact ⟨k, hk, fun i j hj => h i (Finset.mem_univ _) j hj⟩
  intro s
  induction s using Finset.induction_on_min with
  | empty => exact ⟨1, intInv_one O, by simp⟩
  | insert i0 s hs ih =>
    obtain ⟨k, hk, hrow⟩ := ih
    obtain ⟨j0, hj0, hmax⟩ := Finset.exists_max_image (Finset.univ.filter (· ≤ i0))
      (fun j => O.valuation ((a * k) i0 j)) ⟨i0, by simp⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj0 hmax
    obtain ⟨k2, hk2, h2⟩ := clear_row O (a * k * (1 : Matrix ι ι F).submatrix (Equiv.swap j0 i0) id) i0 s hs
      (fun i hi j hj => by
        rw [mul_swap_apply]; apply hrow i hi
        rw [Equiv.swap_apply_def]; split_ifs
        · exact hs i hi
        · exact lt_of_le_of_lt hj0 (hs i hi)
        · exact hj)
      (fun j hj => by
        rw [mul_swap_apply, mul_swap_apply, Equiv.swap_apply_right]; apply hmax
        rw [Equiv.swap_apply_def]; split_ifs
        · exact le_rfl
        · exact hj0
        · exact hj.le)
    refine ⟨k * (1 : Matrix ι ι F).submatrix (Equiv.swap j0 i0) id * k2, (hk.mul O (intInv_swap O j0 i0)).mul O hk2, ?_⟩
    intro i hi j hj
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc]; exact h2 i hi j hj
end Loc

section Loc2
variable {F : Type} [Field F] (O : ValuationSubring F) {ι : Type} [Fintype ι] [DecidableEq ι]

theorem loc_tri' {β : Type} [LinearOrder β] (f : ι → β) (hf : Function.Injective f) (a : Matrix ι ι F) :
    ∃ k : Matrix ι ι F, IntInv O k ∧ ∀ i j, f j < f i → (a * k) i j = 0 := by
  let _ : LinearOrder ι := LinearOrder.lift' f hf
  exact loc_tri O a
end Loc2

section Glob
variable {K : Type} [Field K] [NumberField K]

theorem glob_tri {ι β : Type} [Fintype ι] [DecidableEq ι] [LinearOrder β] (f : ι → β) (hf : Function.Injective f)
    (a : Matrix ι ι (Af K)) : ∃ u : GL ι (ArtinSoluble.Z.K.Ad.integralFiniteAdeles₈ K),
      ∀ i j, f j < f i → (a * (u : Matrix ι ι (ArtinSoluble.Z.K.Ad.integralFiniteAdeles₈ K)).map (ArtinSoluble.Z.K.Ad.integralFiniteAdeles₈ K).subtype) i j = 0 := by
  have loc := fun w : Pl K => loc_tri' (w.adicCompletionIntegers K) f hf (a.map (ArtinSoluble.Z.K.Ad.ev w))
  choose kw hkw htri using loc
  choose kw' h1 h2 h3 h4 using hkw
  let A1 : Matrix ι ι (ArtinSoluble.Z.K.Ad.integralFiniteAdeles₈ K) := fun i j =>
    ⟨ArtinSoluble.Z.K.Ad.str fun w => ⟨kw w i j, h3 w i j⟩, fun w =>
      (IsDedekindDomain.HeightOneSpectrum.mem_adicCompletionIntegers ..).1 (h3 w i j)⟩
  let A2 : Matrix ι ι (ArtinSoluble.Z.K.Ad.integralFiniteAdeles₈ K) := fun i j =>
    ⟨ArtinSoluble.Z.K.Ad.str fun w => ⟨kw' w i j, h4 w i j⟩, fun w =>
      (IsDedekindDomain.HeightOneSpectrum.mem_adicCompletionIntegers ..).1 (h4 w i j)⟩
  have ev1 : ∀ w, (A1.map (ArtinSoluble.Z.K.Ad.integralFiniteAdeles₈ K).subtype).map (ArtinSoluble.Z.K.Ad.ev w) = kw w := fun w => by ext i j; rfl
  have ev2 : ∀ w, (A2.map (ArtinSoluble.Z.K.Ad.integralFiniteAdeles₈ K).subtype).map (ArtinSoluble.Z.K.Ad.ev w) = kw' w := fun w => by ext i j; rfl
  have inj : ∀ X Y : Matrix ι ι (ArtinSoluble.Z.K.Ad.integralFiniteAdeles₈ K), X.map (ArtinSoluble.Z.K.Ad.integralFiniteAdeles₈ K).subtype = Y.map (ArtinSoluble.Z.K.Ad.integralFiniteAdeles₈ K).subtype → X = Y :=
    fun X Y h => Matrix.map_injective Subtype.val_injective h
  have e12 : A1 * A2 = 1 := by
    apply inj
    rw [Matrix.map_mul, Matrix.map_one _ (map_zero _) (map_one _)]
    refine Matrix.ext fun i j => ?_
    apply ArtinSoluble.Z.K.Ad.ev_ext; intro w
    have : ((A1.map (ArtinSoluble.Z.K.Ad.integralFiniteAdeles₈ K).subtype) * (A2.map (ArtinSoluble.Z.K.Ad.integralFiniteAdeles₈ K).subtype)).map (ArtinSoluble.Z.K.Ad.ev w) =
        (1 : Matrix ι ι (Af K)).map (ArtinSoluble.Z.K.Ad.ev w) := by
      rw [Matrix.map_mul, ev1, ev2, h1, Matrix.map_one _ (map_zero _) (map_one _)]
    exact congrFun (congrFun this i) j
  have e21 : A2 * A1 = 1 := by
    apply inj
    rw [Matrix.map_mul, Matrix.map_one _ (map_zero _) (map_one _)]
    refine Matrix.ext fun i j => ?_
    apply ArtinSoluble.Z.K.Ad.ev_ext; intro w
    have : ((A2.map (ArtinSoluble.Z.K.Ad.integralFiniteAdeles₈ K).subtype) * (A1.map (ArtinSoluble.Z.K.Ad.integralFiniteAdeles₈ K).subtype)).map (ArtinSoluble.Z.K.Ad.ev w) =
        (1 : Matrix ι ι (Af K)).map (ArtinSoluble.Z.K.Ad.ev w) := by
      rw [Matrix.map_mul, ev1, ev2, h2, Matrix.map_one _ (map_zero _) (map_one _)]
    exact congrFun (congrFun this i) j
  refine ⟨⟨A1, A2, e12, e21⟩, fun i j hij => ?_⟩
  apply ArtinSoluble.Z.K.Ad.ev_ext; intro w
  have : (a * A1.map (ArtinSoluble.Z.K.Ad.integralFiniteAdeles₈ K).subtype).map (ArtinSoluble.Z.K.Ad.ev w) = a.map (ArtinSoluble.Z.K.Ad.ev w) * kw w := by
    rw [Matrix.map_mul, ev1]
  rw [map_zero, ← htri w i j hij]
  exact congrFun (congrFun this i) j
end Glob

section Adapted
variable {K : Type} [Field K] {N : ℕ}

theorem chain_finite {σ : Set (CoordSubspace K N)} (ch : IsChain (· ≤ ·) σ) : σ.Finite := by
  apply Set.Finite.of_finite_image (f := fun F : CoordSubspace K N => Module.finrank K F)
  · apply (Set.finite_Iic N).subset
    rintro _ ⟨F, -, rfl⟩
    have := Submodule.finrank_le F
    rw [Module.finrank_fin_fun] at this
    exact this
  · intro F hF G hG e
    rcases ch.total hF hG with h | h
    · exact Submodule.eq_of_le_of_finrank_eq h e
    · exact (Submodule.eq_of_le_of_finrank_eq h e.symm).symm

theorem exists_adapted_set {σ : Set (CoordSubspace K N)} (ch : IsChain (· ≤ ·) σ) :
    ∃ B : Set (Fin N → K), LinearIndepOn K id B ∧ Submodule.span K B = ⊤ ∧
      ∀ F ∈ σ, Submodule.span K (B ∩ F) = F := by
  have key : ∀ s : Finset (CoordSubspace K N), ↑s ⊆ σ → ∃ B : Set (Fin N → K), LinearIndepOn K id B ∧
      B ⊆ ((s.sup id : CoordSubspace K N) : Set (Fin N → K)) ∧ ∀ F ∈ s, Submodule.span K (B ∩ F) = F := by
    intro s
    induction s using Finset.strongInduction with
    | H s ih =>
      intro hs
      rcases s.eq_empty_or_nonempty with rfl | hne
      · exact ⟨∅, linearIndepOn_empty K id, by simp, by simp⟩
      obtain ⟨F, hF, hmax⟩ := s.exists_max_image (fun F : CoordSubspace K N => Module.finrank K F) hne
      have le : ∀ G ∈ s, G ≤ F := fun G hG => by
        rcases ch.total (hs hG) (hs hF) with h | h
        · exact h
        · exact (Submodule.eq_of_le_of_finrank_eq h (le_antisymm (Submodule.finrank_mono h) (hmax G hG))).ge
      obtain ⟨B, hB, hBs, hBF⟩ := ih (s.erase F) (Finset.erase_ssubset hF)
        (fun G hG => hs (Finset.mem_of_mem_erase hG))
      have hBF' : B ⊆ (F : Set (Fin N → K)) :=
        hBs.trans (SetLike.coe_subset_coe.2 (Finset.sup_le fun G hG => le G (Finset.mem_of_mem_erase hG)))
      refine ⟨hB.extend hBF', hB.linearIndepOn_extend hBF', ?_, ?_⟩
      · exact (hB.extend_subset hBF').trans (SetLike.coe_subset_coe.2 (Finset.le_sup (f := id) hF))
      · intro G hG
        apply le_antisymm (Submodule.span_le.2 Set.inter_subset_right)
        by_cases e : G = F
        · subst e
          rw [Set.inter_eq_left.2 (hB.extend_subset hBF'), hB.span_extend_eq_span, Submodule.span_eq]
        · exact (hBF G (Finset.mem_erase.2 ⟨e, hG⟩)).ge.trans
            (Submodule.span_mono (Set.inter_subset_inter_left _ (hB.subset_extend hBF')))
  obtain ⟨B, hB, -, hBF⟩ := key (chain_finite ch).toFinset (by simp)
  refine ⟨hB.extend (Set.subset_univ B), hB.linearIndepOn_extend _, ?_, ?_⟩
  · rw [hB.span_extend_eq_span, Submodule.span_univ]
  · intro F hF
    apply le_antisymm (Submodule.span_le.2 Set.inter_subset_right)
    exact (hBF F (by simpa using hF)).ge.trans
      (Submodule.span_mono (Set.inter_subset_inter_left _ (hB.subset_extend _)))

theorem exists_adapted {σ : Set (CoordSubspace K N)} (ch : IsChain (· ≤ ·) σ) :
    ∃ b : Fin N → (Fin N → K), LinearIndependent K b ∧
      ∀ F ∈ σ, F = Submodule.span K (b '' {j | b j ∈ F}) := by
  obtain ⟨B, hB, hsp, hBF⟩ := exists_adapted_set ch
  let bas : Module.Basis B K (Fin N → K) := Module.Basis.mk (v := fun x : B => (x : Fin N → K)) hB
    (by rw [Subtype.range_coe, hsp])
  have : Finite B := Module.Finite.finite_basis bas
  have : Fintype B := Fintype.ofFinite B
  have card : Fintype.card B = N := by
    rw [← Module.finrank_eq_card_basis bas, Module.finrank_fin_fun]
  let e : B ≃ Fin N := Fintype.equivFinOfCardEq card
  refine ⟨fun j => (e.symm j : Fin N → K), ?_, fun F hF => ?_⟩
  · exact (show LinearIndependent K (fun x : B => (x : Fin N → K)) from hB).comp e.symm e.symm.injective
  · conv_lhs => rw [← hBF F hF]
    congr 1
    ext x
    constructor
    · rintro ⟨hx, hxF⟩
      exact ⟨e ⟨x, hx⟩, by simpa using hxF, by simp⟩
    · rintro ⟨j, hj, rfl⟩
      exact ⟨(e.symm j).2, hj⟩
end Adapted

section Asm
variable {N : ℕ} {K : Type} [Field K] [NumberField K]

def StandardBasisSpan (T : Set (Fin N)) : CoordSubspace K N := Submodule.span K ((fun j => Pi.single j (1 : K)) '' T)

theorem adelicSpan_standardBasisSpan (T : Set (Fin N)) :
    adelicSpan (StandardBasisSpan (K := K) T) = Submodule.pi Tᶜ (fun _ => (⊥ : Submodule (Af K) (Af K))) := by
  apply le_antisymm
  · rw [adelicSpan, Submodule.span_le]
    rintro _ ⟨x, hx, rfl⟩
    have hx' : x ∈ Submodule.pi Tᶜ (fun _ => (⊥ : Submodule K K)) := by
      refine (Submodule.span_le.2 ?_) hx
      rintro _ ⟨j, hj, rfl⟩
      simp only [SetLike.mem_coe, Submodule.mem_pi, Submodule.mem_bot]
      intro i hi
      rw [Pi.single_apply, if_neg]
      rintro rfl; exact hi hj
    simp only [SetLike.mem_coe, Submodule.mem_pi, Submodule.mem_bot] at hx' ⊢
    intro i hi
    rw [hx' i hi, map_zero]
  · intro y hy
    rw [← Finset.univ_sum_single y]
    refine sum_mem fun j _ => ?_
    by_cases hj : j ∈ T
    · have e : Pi.single j (y j) = y j • (fun i => algebraMap K (Af K) ((Pi.single j (1 : K) : Fin N → K) i)) := by
        ext i; rw [Pi.single_apply, Pi.smul_apply, Pi.single_apply]; split_ifs <;> simp
      rw [e]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, Submodule.subset_span ⟨j, hj, rfl⟩, rfl⟩)
    · rw [(Submodule.mem_pi.1 hy) j hj, Pi.single_zero]; exact zero_mem _

theorem adelicSpan_map (W : CoordSubspace K N) (g : GeneralLinearOver K N) :
    adelicSpan (W.map (g : Matrix (Fin N) (Fin N) K).mulVecLin) =
      (adelicSpan W).map ((rat g : GA K N) : Matrix (Fin N) (Fin N) (Af K)).mulVecLin := by
  rw [adelicSpan, adelicSpan, Submodule.map_span, Submodule.map_coe, Set.image_image, Set.image_image]
  congr 1
  refine Set.image_congr fun x _ => ?_
  funext i
  rw [Matrix.mulVecLin_apply, Matrix.mulVecLin_apply, RingHom.map_mulVec]
  rfl

theorem pi_le (T : Set (Fin N)) (M : Matrix (Fin N) (Fin N) (Af K)) (hM : ∀ i j, i ∉ T → j ∈ T → M i j = 0) :
    (Submodule.pi Tᶜ (fun _ => (⊥ : Submodule (Af K) (Af K)))).map M.mulVecLin ≤
      Submodule.pi Tᶜ (fun _ => (⊥ : Submodule (Af K) (Af K))) := by
  rintro _ ⟨y, hy, rfl⟩
  simp only [SetLike.mem_coe, Submodule.mem_pi, Submodule.mem_bot] at hy ⊢
  intro i hi
  rw [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct]
  refine Finset.sum_eq_zero fun j _ => ?_
  by_cases hj : j ∈ T
  · rw [hM i j hi hj, zero_mul]
  · rw [hy j hj, mul_zero]

theorem van_pres (T : Set (Fin N)) (ρ : Fin N → ℕ) (hT : ∀ i j, i ∉ T → j ∈ T → ρ j < ρ i) (p : GA K N)
    (hp : (p : Matrix (Fin N) (Fin N) (Af K)).BlockTriangular ρ) :
    (adelicSpan (StandardBasisSpan (K := K) T)).map (p : Matrix (Fin N) (Fin N) (Af K)).mulVecLin = adelicSpan (StandardBasisSpan (K := K) T) := by
  rw [adelicSpan_standardBasisSpan]
  have : Invertible (p : Matrix (Fin N) (Fin N) (Af K)) := Units.invertible p
  have hp' := Matrix.blockTriangular_inv_of_blockTriangular hp
  rw [← Matrix.coe_units_inv] at hp'
  apply le_antisymm (pi_le T _ fun i j hi hj => hp (hT i j hi hj))
  conv_lhs => rw [← Submodule.map_id (Submodule.pi Tᶜ (fun _ => (⊥ : Submodule (Af K) (Af K)))),
    ← Matrix.mulVecLin_one, ← Units.mul_inv p, Matrix.mulVecLin_mul, Submodule.map_comp]
  exact Submodule.map_mono (pi_le T _ fun i j hi hj => hp' (hT i j hi hj))

theorem borel (ρ : Fin N → ℕ) (a : GA K N) : ∃ p : GA K N, ∃ k ∈ integralAdelicGL, a = p * k ∧
    (p : Matrix (Fin N) (Fin N) (Af K)).BlockTriangular ρ := by
  obtain ⟨u, hu⟩ := glob_tri (fun j : Fin N => toLex (ρ j, j))
    (fun i j e => (Prod.ext_iff.1 (ofLex_inj.2 e)).2) (a : Matrix (Fin N) (Fin N) (Af K))
  let k0 : GA K N := Matrix.GeneralLinearGroup.map (ArtinSoluble.Z.K.Ad.integralFiniteAdeles₈ K).subtype u
  refine ⟨a * k0, k0⁻¹, inv_mem ⟨u, rfl⟩, by group, fun i j h => ?_⟩
  rw [Units.val_mul]
  exact hu i j (Prod.Lex.lt_iff.2 (Or.inl h))

theorem conj_par {σ σ' : Set (CoordSubspace K N)} (g : GeneralLinearOver K N)
    (hσ : ∀ F ∈ σ, ∃ F' ∈ σ', F = F'.map (g : Matrix (Fin N) (Fin N) K).mulVecLin) {p : GA K N} (hp : p ∈ adelicFlagStabilizer σ') :
    rat g * p * (rat g)⁻¹ ∈ adelicFlagStabilizer σ := by
  intro F hF
  obtain ⟨F', hF', rfl⟩ := hσ F hF
  rw [adelicSpan_map, ← Submodule.map_comp, ← Matrix.mulVecLin_mul, ← Units.val_mul,
    show rat g * p * (rat g)⁻¹ * rat g = rat g * p by group, Units.val_mul, Matrix.mulVecLin_mul,
    Submodule.map_comp, hp F' hF']
end Asm

section Final
variable {N : ℕ} {K : Type} [Field K] [NumberField K]

theorem iwasawa_aux {σ : Set (CoordSubspace K N)} (ch : IsChain (· ≤ ·) σ) (a : GA K N) :
    ∃ q ∈ adelicFlagStabilizer σ, ∃ k ∈ integralAdelicGL, a = q * k := by
  obtain ⟨b, hli, hb⟩ := exists_adapted ch
  have fin := chain_finite ch
  let T : CoordSubspace K N → Set (Fin N) := fun F => {j | b j ∈ F}
  let ρ : Fin N → ℕ := fun j => {F | F ∈ σ ∧ b j ∉ F}.ncard
  have hρ : ∀ F ∈ σ, ∀ i j, i ∉ T F → j ∈ T F → ρ j < ρ i := by
    intro F hF i j hi hj
    apply Set.ncard_lt_ncard _ (fin.subset fun _ h => h.1)
    refine (Set.ssubset_iff_of_subset ?_).2 ⟨F, ⟨hF, hi⟩, fun h => h.2 hj⟩
    rintro F' ⟨hF', hjF'⟩
    refine ⟨hF', fun hiF' => ?_⟩
    rcases ch.total hF hF' with h | h
    · exact hjF' (h hj)
    · exact hi (h hiF')
  let M : Matrix (Fin N) (Fin N) K := Matrix.of fun i j => b j i
  have hM : IsUnit M := Matrix.linearIndependent_cols_iff_isUnit.1 hli
  let g : GeneralLinearOver K N := hM.unit
  have hg : ∀ j, (g : Matrix (Fin N) (Fin N) K).mulVecLin (Pi.single j 1) = b j := fun j => by
    funext i
    rw [Matrix.mulVecLin_apply, Matrix.mulVec_single_one]
    rfl
  let σ' : Set (CoordSubspace K N) := (fun F => StandardBasisSpan (K := K) (T F)) '' σ
  have hσ : ∀ F ∈ σ, ∃ F' ∈ σ', F = F'.map (g : Matrix (Fin N) (Fin N) K).mulVecLin := by
    intro F hF
    refine ⟨StandardBasisSpan (T F), ⟨F, hF, rfl⟩, ?_⟩
    rw [StandardBasisSpan, Submodule.map_span, Set.image_image]
    conv_lhs => rw [hb F hF]
    congr 1
    exact (Set.image_congr fun j _ => hg j).symm
  have par' : ∀ p : GA K N, (p : Matrix (Fin N) (Fin N) (Af K)).BlockTriangular ρ → p ∈ adelicFlagStabilizer σ' := by
    rintro p hp _ ⟨F, hF, rfl⟩
    exact van_pres (T F) ρ (hρ F hF) p hp
  obtain ⟨p1, k1, hk1, e1, t1⟩ := borel ρ (rat g)⁻¹
  obtain ⟨p2, k2, hk2, e2, t2⟩ := borel ρ ((rat g)⁻¹ * a)
  refine ⟨rat g * (p2 * p1⁻¹) * (rat g)⁻¹, conj_par g hσ (mul_mem (par' p2 t2) (inv_mem (par' p1 t1))),
    k1⁻¹ * k2, mul_mem (inv_mem hk1) hk2, ?_⟩
  calc a = rat g * ((rat g)⁻¹ * a) := by group
    _ = rat g * (p2 * k2) := by rw [e2]
    _ = rat g * (p2 * p1⁻¹) * (p1 * k1) * (k1⁻¹ * k2) := by group
    _ = rat g * (p2 * p1⁻¹) * (rat g)⁻¹ * (k1⁻¹ * k2) := by rw [← e1]
end Final

end ArtinAllFieldsProofs.NeatLevelResolution.ParabolicIwasawaDecomposition
