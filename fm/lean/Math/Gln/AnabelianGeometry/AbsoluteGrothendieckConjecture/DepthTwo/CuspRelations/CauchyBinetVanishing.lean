import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DepthTwo.CuspRelations.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DepthTwo.Minors.Main

namespace AbsoluteGrothendieck.SenOperatorDepthTwo.Core

open Matrix Finset TrivSqZeroExt AbsoluteGrothendieck.SenOperatorDepthTwo.D

noncomputable section

def rowMinorSorted {S : Type*} [CommRing S] {R m : ℕ} (N : Matrix (Fin R) (Fin m) S)
    (I : Finset (Fin R)) : S :=
  if h : I.card = m then (Matrix.of fun a b => N (I.orderEmbOfFin h a) b).det else 0

def colMinorSorted {S : Type*} [CommRing S] {R m : ℕ} (Y : Matrix (Fin m) (Fin R) S)
    (I : Finset (Fin R)) : S :=
  if h : I.card = m then (Matrix.of fun a b => Y a (I.orderEmbOfFin h b)).det else 0

theorem cauchy_binet_single_rows {S : Type*} [CommRing S] {R m : ℕ} (N : Matrix (Fin R) (Fin m) S)
    (v : Fin m → Fin R) (hv : Function.Injective v) :
    (N.submatrix v id).det =
      ∑ I : Finset (Fin R), colMinorSorted (Matrix.of fun a => (Pi.single (v a) (1 : S) : Fin R → S)) I *
        rowMinorSorted N I := by
  classical
  set J : Finset (Fin R) := Finset.univ.image v with hJdef
  have hJ : J.card = m := by
    rw [hJdef, Finset.card_image_of_injective _ hv, Finset.card_univ, Fintype.card_fin]
  have hmem : ∀ a, v a ∈ J := fun a => Finset.mem_image_of_mem v (Finset.mem_univ a)
  let s : Fin m → Fin m := fun a => (J.orderIsoOfFin hJ).symm ⟨v a, hmem a⟩
  have hs : ∀ a, J.orderEmbOfFin hJ (s a) = v a := by
    intro a
    rw [← Finset.coe_orderIsoOfFin_apply, OrderIso.apply_symm_apply]
  have hsinj : Function.Injective s := by
    intro a b hab
    apply hv
    rw [← hs a, ← hs b, hab]
  let σ : Equiv.Perm (Fin m) := Equiv.ofBijective s (Finite.injective_iff_bijective.mp hsinj)
  have hσ : ∀ a, σ a = s a := fun a => rfl
  have hzero : ∀ I ∈ (Finset.univ : Finset (Finset (Fin R))), I ≠ J →
      colMinorSorted (Matrix.of fun a => (Pi.single (v a) (1 : S) : Fin R → S)) I *
        rowMinorSorted N I = 0 := by
    intro I _ hIJ
    rw [colMinorSorted]
    by_cases hI : I.card = m
    · rw [dif_pos hI]
      have hns : ¬ I ⊆ J := fun hsub =>
        hIJ (Finset.eq_of_subset_of_card_le hsub (hJ.trans hI.symm).le)
      obtain ⟨x, hxI, hxJ⟩ := Finset.not_subset.mp hns
      have hx : x ∈ Set.range (I.orderEmbOfFin hI) := by
        rw [Finset.range_orderEmbOfFin]; exact Finset.mem_coe.mpr hxI
      obtain ⟨b, hb⟩ := hx
      rw [Matrix.det_eq_zero_of_column_eq_zero b, zero_mul]
      intro a
      simp only [Matrix.of_apply, hb]
      rw [Pi.single_apply, if_neg]
      intro hxa
      exact hxJ (by rw [hxa]; exact hmem a)
    · rw [dif_neg hI, zero_mul]
  rw [Finset.sum_eq_single J hzero (fun h => absurd (Finset.mem_univ J) h)]
  rw [colMinorSorted, rowMinorSorted, dif_pos hJ, dif_pos hJ]
  have h2 : N.submatrix v id = (Matrix.of fun a b => N (J.orderEmbOfFin hJ a) b).submatrix σ id := by
    ext a b
    simp only [Matrix.submatrix_apply, Matrix.of_apply, id_eq, hσ, hs]
  have h1 : ∀ X : Matrix (Fin m) (Fin m) S, X = (1 : Matrix (Fin m) (Fin m) S).submatrix σ id →
      X.det = Equiv.Perm.sign σ := by
    intro X hX
    rw [hX, Matrix.det_permute, Matrix.det_one, mul_one]
  rw [h2, Matrix.det_permute]
  congr 1
  refine (h1 _ ?_).symm
  ext a b
  simp only [Matrix.of_apply, Matrix.submatrix_apply, id_eq, Matrix.one_apply, Pi.single_apply, hσ]
  by_cases hb : b = s a
  · subst hb; simp [hs a]
  · have h3 : J.orderEmbOfFin hJ b ≠ v a := fun h =>
      hb ((J.orderEmbOfFin hJ).injective (h.trans (hs a).symm))
    have h4 : s a ≠ b := fun h => hb h.symm
    simp [h3, h4]

theorem alternatingMap_finset_sum_apply {S : Type*} [CommRing S] {m R : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → (Fin R → S) [⋀^Fin m]→ₗ[S] S) (x : Fin m → Fin R → S) :
    (∑ i ∈ s, f i) x = ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert k s hk ih =>
    rw [Finset.sum_insert hk, Finset.sum_insert hk, AlternatingMap.add_apply, ih]

theorem det_mul_eq_sum_colMinor_mul_rowMinor {S : Type*} [CommRing S] {R m : ℕ} (Y : Matrix (Fin m) (Fin R) S)
    (N : Matrix (Fin R) (Fin m) S) :
    (Y * N).det = ∑ I : Finset (Fin R), colMinorSorted Y I * rowMinorSorted N I := by
  classical
  let F1 : (Fin R → S) [⋀^Fin m]→ₗ[S] S :=
    (Matrix.detRowAlternating : (Fin m → S) [⋀^Fin m]→ₗ[S] S).compLinearMap (Matrix.mulVecLin Nᵀ)
  let G : Finset (Fin R) → (Fin R → S) [⋀^Fin m]→ₗ[S] S := fun I =>
    if h : I.card = m then
      rowMinorSorted N I • (Matrix.detRowAlternating : (Fin m → S) [⋀^Fin m]→ₗ[S] S).compLinearMap
        (LinearMap.funLeft S S (I.orderEmbOfFin h))
    else 0
  have hF1 : ∀ Y' : Fin m → Fin R → S, F1 Y' = (Matrix.of Y' * N).det := by
    intro Y'
    have h : (Matrix.of fun i => Matrix.mulVecLin Nᵀ (Y' i)) = Matrix.of Y' * N := by
      ext a b
      simp [Matrix.vecMul, dotProduct, Matrix.mul_apply]
    simp only [F1, AlternatingMap.compLinearMap_apply]
    rw [← h]
    rfl
  have hG : ∀ (I : Finset (Fin R)) (Y' : Fin m → Fin R → S),
      G I Y' = colMinorSorted (Matrix.of Y') I * rowMinorSorted N I := by
    intro I Y'
    by_cases h : I.card = m
    · simp only [G, dif_pos h, colMinorSorted]
      rw [AlternatingMap.smul_apply, AlternatingMap.compLinearMap_apply, smul_eq_mul, mul_comm]
      rfl
    · simp only [G, dif_neg h, colMinorSorted, AlternatingMap.zero_apply, zero_mul]
  have hext : F1 = ∑ I : Finset (Fin R), G I := by
    refine (Pi.basisFun S (Fin R)).ext_alternating fun v hv => ?_
    rw [alternatingMap_finset_sum_apply, hF1]
    simp only [hG, Pi.basisFun_apply]
    have hsub : (Matrix.of fun i => (Pi.single (v i) (1 : S) : Fin R → S)) * N = N.submatrix v id := by
      ext a b
      simp [Matrix.mul_apply, Pi.single_apply]
    rw [hsub]
    exact cauchy_binet_single_rows N v hv
  have key := congrArg (fun F : (Fin R → S) [⋀^Fin m]→ₗ[S] S => F (fun a r => Y a r)) hext
  rw [hF1, alternatingMap_finset_sum_apply] at key
  simp only [hG] at key
  exact key

theorem cauchy_binet_two_sided {S : Type*} [CommRing S] {R m : ℕ} (Y : Matrix (Fin m) (Fin R) S)
    (M : Matrix (Fin R) (Fin R) S) (W : Matrix (Fin R) (Fin m) S) :
    (Y * M * W).det = ∑ I : Finset (Fin R), ∑ J : Finset (Fin R),
      colMinorSorted Y I * (sortedMinor m M I J * rowMinorSorted W J) := by
  classical
  rw [Matrix.mul_assoc, det_mul_eq_sum_colMinor_mul_rowMinor]
  refine Finset.sum_congr rfl fun I _ => ?_
  rw [← Finset.mul_sum]
  congr 1
  rw [rowMinorSorted]
  by_cases hI : I.card = m
  · rw [dif_pos hI]
    have h1 : (Matrix.of fun a b => (M * W) (I.orderEmbOfFin hI a) b) =
        (Matrix.of fun a r => M (I.orderEmbOfFin hI a) r) * W := by
      ext a b
      simp [Matrix.mul_apply]
    rw [h1, det_mul_eq_sum_colMinor_mul_rowMinor]
    refine Finset.sum_congr rfl fun J _ => ?_
    congr 1
    rw [colMinorSorted, sortedMinor]
    by_cases hJ : J.card = m
    · rw [dif_pos hJ, dif_pos ⟨hI, hJ⟩]
      rfl
    · rw [dif_neg hJ, dif_neg (fun h => hJ h.2)]
  · rw [dif_neg hI]
    symm
    refine Finset.sum_eq_zero fun J _ => ?_
    rw [sortedMinor, dif_neg (fun h => hI h.1), zero_mul]

theorem snd_det_dualNumberMatrix_eq_zero {K : Type*} [CommRing K] {R m : ℕ} (B0 B1 : Matrix (Fin R) (Fin R) K)
    (hδ : ∀ I J : Finset (Fin R), I.card = m → J.card = m → minorEpsCoeff m B0 B1 I J = 0)
    (Y : Matrix (Fin m) (Fin R) K) (W : Matrix (Fin R) (Fin m) K) :
    ((Y.map (inlHom K K)) * dualNumberMatrix B0 B1 * (W.map (inlHom K K))).det.snd = 0 := by
  classical
  have hc : ∀ I, colMinorSorted (Y.map (inlHom K K)) I = inlHom K K (colMinorSorted Y I) := by
    intro I
    rw [colMinorSorted, colMinorSorted]
    by_cases h : I.card = m
    · rw [dif_pos h, dif_pos h, RingHom.map_det]; rfl
    · rw [dif_neg h, dif_neg h, map_zero]
  have hr : ∀ J, rowMinorSorted (W.map (inlHom K K)) J = inlHom K K (rowMinorSorted W J) := by
    intro J
    rw [rowMinorSorted, rowMinorSorted]
    by_cases h : J.card = m
    · rw [dif_pos h, dif_pos h, RingHom.map_det]; rfl
    · rw [dif_neg h, dif_neg h, map_zero]
  rw [cauchy_binet_two_sided, TrivSqZeroExt.snd_sum]
  refine Finset.sum_eq_zero fun I _ => ?_
  rw [TrivSqZeroExt.snd_sum]
  refine Finset.sum_eq_zero fun J _ => ?_
  have hm : (sortedMinor m (dualNumberMatrix B0 B1) I J).snd = 0 := by
    by_cases h : I.card = m ∧ J.card = m
    · exact hδ I J h.1 h.2
    · rw [sortedMinor, dif_neg h]; rfl
  rw [hc, hr]
  simp [hm]

theorem exists_kernel_vectors_with_dual {K : Type*} [Field K] {R g : ℕ} (P : Matrix (Fin R) (Fin R) K)
    (hdim : g ≤ Module.finrank K (LinearMap.ker (Matrix.mulVecLin P))) :
    ∃ (w y : Fin g → Fin R → K), (∀ l, P *ᵥ w l = 0) ∧
      ∀ k l, y k ⬝ᵥ w l = if k = l then 1 else 0 := by
  classical
  let bs := Module.finBasis K (LinearMap.ker (Matrix.mulVecLin P))
  obtain ⟨ψ, hψ⟩ := LinearMap.exists_leftInverse_of_injective
    (LinearMap.ker (Matrix.mulVecLin P)).subtype (Submodule.ker_subtype _)
  refine ⟨fun l => (bs (Fin.castLE hdim l) : Fin R → K),
    fun k r => ((bs.coord (Fin.castLE hdim k)).comp ψ) (fun j => if r = j then 1 else 0), ?_, ?_⟩
  · intro l
    have h := (bs (Fin.castLE hdim l)).2
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at h
    exact h
  · intro k l
    have e3 : ∀ x : Fin R → K, ∑ r, ((bs.coord (Fin.castLE hdim k)).comp ψ)
        (fun j => if r = j then 1 else 0) * x r = ((bs.coord (Fin.castLE hdim k)).comp ψ) x := by
      intro x
      rw [LinearMap.pi_apply_eq_sum_univ _ x]
      exact Finset.sum_congr rfl fun r _ => by rw [smul_eq_mul, mul_comm]
    have e2 : ψ (bs (Fin.castLE hdim l) : Fin R → K) = bs (Fin.castLE hdim l) := by
      have := LinearMap.congr_fun hψ (bs (Fin.castLE hdim l))
      simpa using this
    simp only [dotProduct]
    rw [e3, LinearMap.comp_apply, e2, Module.Basis.coord_apply, Module.Basis.repr_self,
      Finsupp.single_apply]
    by_cases hkl : k = l
    · subst hkl; simp
    · rw [if_neg hkl, if_neg]
      intro h
      exact hkl (Fin.castLE_injective hdim h).symm

theorem proj_mul_mul_proj_eq_zero_of_minors : projSandwichZeroOfMinors := by
  intro K _ g P D hPP hrk hδ
  classical
  have hdim : g ≤ Module.finrank K (LinearMap.ker (Matrix.mulVecLin P)) := by
    have h1 := LinearMap.finrank_range_add_finrank_ker (Matrix.mulVecLin P)
    rw [Module.finrank_fin_fun] at h1
    have h2 : Module.finrank K (LinearMap.range (Matrix.mulVecLin P)) = P.rank := rfl
    rw [h2] at h1
    omega
  obtain ⟨w, y, hw, hyw⟩ := exists_kernel_vectors_with_dual P hdim
  have hPQ : P * (1 - P) = 0 := by rw [Matrix.mul_sub, Matrix.mul_one, hPP, sub_self]
  have hQP : (1 - P) * P = 0 := by rw [Matrix.sub_mul, Matrix.one_mul, hPP, sub_self]
  ext a c
  obtain ⟨Y0, hY0, hY0'⟩ : ∃ Y0 : Matrix (Fin (g + 1)) (Fin (g * 2)) K,
      (∀ r, Y0 0 r = P a r) ∧ ∀ k r, Y0 k.succ r = y k r :=
    ⟨Matrix.of (Fin.cons (fun r => P a r) y : Fin (g + 1) → Fin (g * 2) → K),
      fun r => by simp, fun k r => by simp⟩
  obtain ⟨W0, hW0, hW0'⟩ : ∃ W0 : Matrix (Fin (g * 2)) (Fin (g + 1)) K,
      (∀ s, W0 s 0 = P s c) ∧ ∀ s l, W0 s l.succ = w l s :=
    ⟨Matrix.of fun s j => (Fin.cons (fun r => P r c) w : Fin (g + 1) → Fin (g * 2) → K) j s,
      fun s => by simp, fun s l => by simp⟩
  have hrow : ∀ s, (Y0 * (1 - P) : Matrix (Fin (g + 1)) (Fin (g * 2)) K) 0 s = 0 := by
    intro s
    have : (Y0 * (1 - P) : Matrix (Fin (g + 1)) (Fin (g * 2)) K) 0 s = (P * (1 - P) : Matrix (Fin (g * 2)) (Fin (g * 2)) K) a s := by simp only [Matrix.mul_apply, hY0]
    rw [this, hPQ, Matrix.zero_apply]
  have hcol0 : ∀ r, ((1 - P) * W0 : Matrix (Fin (g * 2)) (Fin (g + 1)) K) r 0 = 0 := by
    intro r
    have : ((1 - P) * W0 : Matrix (Fin (g * 2)) (Fin (g + 1)) K) r 0 = ((1 - P) * P : Matrix (Fin (g * 2)) (Fin (g * 2)) K) r c := by simp only [Matrix.mul_apply, hW0]
    rw [this, hQP, Matrix.zero_apply]
  have hcolw : ∀ l r, ((1 - P) * W0 : Matrix (Fin (g * 2)) (Fin (g + 1)) K) r l.succ = w l r := by
    intro l r
    have : ((1 - P) * W0 : Matrix (Fin (g * 2)) (Fin (g + 1)) K) r l.succ = ((1 - P) *ᵥ w l) r := by
      simp only [Matrix.mul_apply, Matrix.mulVec, dotProduct, hW0']
    rw [this, Matrix.sub_mulVec, Matrix.one_mulVec, hw l, sub_zero]
  have hA0r : ∀ j, (Y0 * (1 - P) * W0 : Matrix (Fin (g + 1)) (Fin (g + 1)) K) 0 j = 0 := by
    intro j
    rw [Matrix.mul_apply]
    simp only [hrow, zero_mul, Finset.sum_const_zero]
  have hA0c : ∀ i, (Y0 * (1 - P) * W0 : Matrix (Fin (g + 1)) (Fin (g + 1)) K) i 0 = 0 := by
    intro i
    rw [Matrix.mul_assoc, Matrix.mul_apply]
    simp only [hcol0, mul_zero, Finset.sum_const_zero]
  have hA0s : ∀ k l : Fin g, (Y0 * (1 - P) * W0 : Matrix (Fin (g + 1)) (Fin (g + 1)) K) k.succ l.succ = if k = l then 1 else 0 := by
    intro k l
    rw [Matrix.mul_assoc, Matrix.mul_apply]
    simp only [hcolw, hY0']
    rw [← hyw k l]
    rfl
  have hA1 : (Y0 * (-D) * W0 : Matrix (Fin (g + 1)) (Fin (g + 1)) K) 0 0 = -(P * D * P : Matrix (Fin (g * 2)) (Fin (g * 2)) K) a c := by
    simp only [Matrix.mul_apply, hY0, hW0, Matrix.neg_apply]
    simp [mul_neg, neg_mul, Finset.sum_neg_distrib]
  have hmat : Y0.map (inlHom K K) * dualNumberMatrix (1 - P) (-D) * W0.map (inlHom K K) =
      Matrix.of fun i j => (inl ((Y0 * (1 - P) * W0 : Matrix (Fin (g + 1)) (Fin (g + 1)) K) i j) +
        DualNumber.eps * inl ((Y0 * (-D) * W0 : Matrix (Fin (g + 1)) (Fin (g + 1)) K) i j) : DualNumber K) := by
    have hd : dualNumberMatrix (1 - P) (-D) =
        Matrix.map (1 - P : Matrix (Fin (g * 2)) (Fin (g * 2)) K) (inlHom K K) + (DualNumber.eps : DualNumber K) • Matrix.map (-D) (inlHom K K) := by
      refine Matrix.ext fun i j => ?_
      simp [dualNumberMatrix]
    rw [hd, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
    have e1 : Y0.map (inlHom K K) * Matrix.map (1 - P : Matrix (Fin (g * 2)) (Fin (g * 2)) K) (inlHom K K) *
        W0.map (inlHom K K) = (Y0 * (1 - P) * W0 : Matrix (Fin (g + 1)) (Fin (g + 1)) K).map (inlHom K K) := by
      rw [Matrix.map_mul, Matrix.map_mul]
    have e2 : Y0.map (inlHom K K) * Matrix.map (-D) (inlHom K K) *
        W0.map (inlHom K K) = (Y0 * (-D) * W0 : Matrix (Fin (g + 1)) (Fin (g + 1)) K).map (inlHom K K) := by
      rw [Matrix.map_mul, Matrix.map_mul]
    rw [e1, e2]
    refine Matrix.ext fun i j => ?_
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.map_apply, Matrix.of_apply, smul_eq_mul,
      TrivSqZeroExt.inlHom_apply]
  have hZ := snd_det_dualNumberMatrix_eq_zero (m := g + 1) (1 - P) (-D) hδ Y0 W0
  rw [hmat, snd_det (Y0 * (1 - P) * W0 : Matrix (Fin (g + 1)) (Fin (g + 1)) K) (Y0 * (-D) * W0 : Matrix (Fin (g + 1)) (Fin (g + 1)) K), Fin.sum_univ_succ] at hZ
  have hrest : ∀ c' : Fin g, ((Matrix.of (Y0 * (1 - P) * W0 : Matrix (Fin (g + 1)) (Fin (g + 1)) K)).updateCol c'.succ
      (fun i => (Y0 * (-D) * W0 : Matrix (Fin (g + 1)) (Fin (g + 1)) K) i c'.succ)).det = 0 := by
    intro c'
    apply Matrix.det_eq_zero_of_column_eq_zero 0
    intro i
    rw [Matrix.updateCol_ne (Fin.succ_ne_zero c').symm]
    exact hA0c i
  have h0 : ((Matrix.of (Y0 * (1 - P) * W0 : Matrix (Fin (g + 1)) (Fin (g + 1)) K)).updateCol 0
      (fun i => (Y0 * (-D) * W0 : Matrix (Fin (g + 1)) (Fin (g + 1)) K) i 0)).det = (Y0 * (-D) * W0 : Matrix (Fin (g + 1)) (Fin (g + 1)) K) 0 0 := by
    rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ]
    have hz : ∀ j : Fin g, (Matrix.of (Y0 * (1 - P) * W0 : Matrix (Fin (g + 1)) (Fin (g + 1)) K)).updateCol 0
        (fun i => (Y0 * (-D) * W0 : Matrix (Fin (g + 1)) (Fin (g + 1)) K) i 0) 0 j.succ = 0 := by
      intro j
      rw [Matrix.updateCol_ne (Fin.succ_ne_zero j)]
      exact hA0r _
    simp only [hz, mul_zero, zero_mul, Finset.sum_const_zero, add_zero]
    have hsub : ((Matrix.of (Y0 * (1 - P) * W0 : Matrix (Fin (g + 1)) (Fin (g + 1)) K)).updateCol 0
        (fun i => (Y0 * (-D) * W0 : Matrix (Fin (g + 1)) (Fin (g + 1)) K) i 0)).submatrix Fin.succ (Fin.succAbove 0) = 1 := by
      ext k l
      rw [Matrix.submatrix_apply, Fin.succAbove_zero, Matrix.updateCol_ne (Fin.succ_ne_zero l),
        Matrix.one_apply]
      exact hA0s k l
    rw [hsub, Matrix.det_one, Matrix.updateCol_self]
    simp
  rw [h0, Finset.sum_congr rfl (fun c' _ => hrest c'), Finset.sum_const_zero, add_zero, hA1] at hZ
  rw [Matrix.zero_apply]
  exact neg_eq_zero.mp hZ

end

end AbsoluteGrothendieck.SenOperatorDepthTwo.Core
