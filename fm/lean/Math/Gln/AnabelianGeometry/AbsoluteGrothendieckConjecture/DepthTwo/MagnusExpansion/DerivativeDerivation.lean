import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DepthTwo.MagnusExpansion.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DepthTwo.MagnusExpansion.DerivativeExists

namespace AbsoluteGrothendieck.SenOperatorDepthTwo.Top

open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.FreeProPHodgeTateWeights.B AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.PadicPeriodAnalysis.BoundedMatrices AbsoluteGrothendieck.SenOperatorDepthTwo
  Filter Topology

noncomputable section

variable (p : ℕ) [Fact p.Prime]

section Leib

variable {I : Type} [Fintype I]

def intStructureBilinear (c : I → I → I → ℤ) (x y : I → ℂ_[p]) : I → ℂ_[p] :=
  fun k => ∑ i, ∑ j, (c k i j : ℂ_[p]) * (x i * y j)

theorem infiniteMatrixMulVec_eq_sum (A : I → I → ℂ_[p]) (v : I → ℂ_[p]) :
    infiniteMatrixMulVec p A v = fun i => ∑ j, A i j * v j := by
  funext i
  exact tsum_fintype _

theorem infiniteMatrixMulVec_add (A : I → I → ℂ_[p]) (v v' : I → ℂ_[p]) :
    infiniteMatrixMulVec p A (v + v') = infiniteMatrixMulVec p A v + infiniteMatrixMulVec p A v' := by
  simp only [infiniteMatrixMulVec_eq_sum]
  funext i
  simp [mul_add, Finset.sum_add_distrib]

theorem infiniteMatrixMulVec_smul (A : I → I → ℂ_[p]) (a : ℂ_[p]) (v : I → ℂ_[p]) :
    infiniteMatrixMulVec p A (a • v) = a • infiniteMatrixMulVec p A v := by
  simp only [infiniteMatrixMulVec_eq_sum]
  funext i
  simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

theorem intStructureBilinear_add_left (c : I → I → I → ℤ) (x x' y : I → ℂ_[p]) :
    intStructureBilinear p c (x + x') y = intStructureBilinear p c x y + intStructureBilinear p c x' y := by
  funext k
  simp only [intStructureBilinear, Pi.add_apply, add_mul, mul_add, Finset.sum_add_distrib]

theorem intStructureBilinear_add_right (c : I → I → I → ℤ) (x y y' : I → ℂ_[p]) :
    intStructureBilinear p c x (y + y') = intStructureBilinear p c x y + intStructureBilinear p c x y' := by
  funext k
  simp only [intStructureBilinear, Pi.add_apply, mul_add, Finset.sum_add_distrib]

theorem intStructureBilinear_smul_left (c : I → I → I → ℤ) (a : ℂ_[p]) (x y : I → ℂ_[p]) :
    intStructureBilinear p c (a • x) y = a • intStructureBilinear p c x y := by
  funext k
  simp only [intStructureBilinear, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

theorem intStructureBilinear_smul_right (c : I → I → I → ℤ) (a : ℂ_[p]) (x y : I → ℂ_[p]) :
    intStructureBilinear p c x (a • y) = a • intStructureBilinear p c x y := by
  funext k
  simp only [intStructureBilinear, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

theorem vnorm_eq (v : I → ℂ_[p]) : vectorSupNorm p v = ‖v‖ := by
  unfold vectorSupNorm
  apply le_antisymm
  · exact Real.iSup_le (fun i => norm_le_pi_norm v i) (norm_nonneg _)
  · refine (pi_norm_le_iff_of_nonneg (Real.iSup_nonneg fun i => norm_nonneg _)).2 fun i => ?_
    exact le_ciSup (Set.finite_range fun i => ‖v i‖).bddAbove i

theorem tendsto_vectorSupNorm_sub_iff {α : Type} {l : Filter α} (X : α → I → ℂ_[p]) (w : I → ℂ_[p]) :
    Tendsto (fun σ => vectorSupNorm p (fun i => X σ i - w i)) l (𝓝 0) ↔ Tendsto X l (𝓝 w) := by
  have e : ∀ σ, (fun i => X σ i - w i) = X σ - w := fun σ => rfl
  simp only [e, vnorm_eq]
  exact tendsto_iff_norm_sub_tendsto_zero.symm

theorem chiC_tendsto (S : Set (padicInertiaSubgroup p)) :
    Tendsto (fun σ => cyclotomicCharCp p σ) (𝓝[S] 1) (𝓝 1) := by
  have hι : Continuous (algebraMap ℚ_[p] ℂ_[p]) :=
    AddMonoidHomClass.continuous_of_bound (algebraMap ℚ_[p] ℂ_[p]) 1 fun x => by
      rw [one_mul, padicComplex_norm_algebraMap]
  have hc : Continuous fun σ : padicInertiaSubgroup p => cyclotomicCharCp p σ :=
    hι.comp (continuous_subtype_val.comp (inertiaCyclotomicChar_cont (p := p)))
  have h1 : cyclotomicCharCp p 1 = 1 := by simp [cyclotomicCharCp]
  rw [← h1]
  exact (hc.tendsto 1).mono_left nhdsWithin_le_nhds

theorem cyclotomicCharCp_sub_one_ne_zero {σ : padicInertiaSubgroup p} (h : inertiaCyclotomicChar p σ ≠ 1) : cyclotomicCharCp p σ - 1 ≠ 0 := by
  intro h0
  apply h
  have h1 : algebraMap ℚ_[p] ℂ_[p] (((inertiaCyclotomicChar p σ : ℤ_[p]ˣ) : ℤ_[p]) : ℚ_[p]) =
      algebraMap ℚ_[p] ℂ_[p] 1 := by
    rw [map_one]
    exact sub_eq_zero.1 h0
  have h2 := (algebraMap ℚ_[p] ℂ_[p]).injective h1
  exact Units.ext (PadicInt.ext (by rw [h2, Units.val_one, PadicInt.coe_one]))

theorem smul_bil (σ : padicInertiaSubgroup p) (c : I → I → I → ℤ) (x y : I → ℂ_[p]) :
    (fun k => σ • intStructureBilinear p c x y k) =
      intStructureBilinear p c (fun i => σ • x i) (fun j => σ • y j) := by
  funext k
  show (MulSemiringAction.toRingHom (padicInertiaSubgroup p) ℂ_[p] σ) (∑ i, ∑ j, (c k i j : ℂ_[p]) * (x i * y j)) = _
  simp only [map_sum, map_mul, map_intCast]
  rfl

theorem hasSenDerivAt_intStructureBilinear (H : Subgroup (padicInertiaSubgroup p)) (V : padicInertiaSubgroup p → I → I → ℂ_[p]) (c : I → I → I → ℤ)
    (hM : ∀ σ ∈ H, ∀ x y, infiniteMatrixMulVec p (V σ) (intStructureBilinear p c x y) =
      intStructureBilinear p c (infiniteMatrixMulVec p (V σ) x) (infiniteMatrixMulVec p (V σ) y))
    {x wx y wy : I → ℂ_[p]} (hx : hasSenDerivAt p H V x wx) (hy : hasSenDerivAt p H V y wy) :
    hasSenDerivAt p H V (intStructureBilinear p c x y) (intStructureBilinear p c wx y + intStructureBilinear p c x wy) := by
  obtain ⟨-, Hx, hxo, hxH, hxf, hxt⟩ := hx
  obtain ⟨-, Hy, hyo, hyH, hyf, hyt⟩ := hy
  have hr : ∀ σ ∈ H, ∀ x y, semilinearMatrixAction p V σ (intStructureBilinear p c x y) =
      intStructureBilinear p c (semilinearMatrixAction p V σ x) (semilinearMatrixAction p V σ y) := by
    intro σ hσ x y
    show infiniteMatrixMulVec p (V σ) (fun k => σ • intStructureBilinear p c x y k) = _
    rw [smul_bil, hM σ hσ]
    rfl
  refine ⟨tendsto_cofinite_zero_of_finite p _, Hx ⊓ Hy, ?_, inf_le_left.trans hxH, fun σ hσ h1 => ?_, ?_⟩
  · rw [Subgroup.coe_inf]
    exact hxo.inter hyo
  · obtain ⟨hσx, hσy⟩ := Subgroup.mem_inf.1 hσ
    rw [hr σ (hxH hσx) x y, hxf σ hσx h1, hyf σ hσy h1]
  · set S : Set (padicInertiaSubgroup p) := {σ | σ ∈ Hx ⊓ Hy ∧ inertiaCyclotomicChar p σ ≠ 1} with hS
    have tx : Tendsto (fun σ => fun i => (cyclotomicCharCp p σ - 1)⁻¹ * (semilinearMatrixAction p V σ x i - x i))
        (𝓝[S] 1) (𝓝 wx) :=
      (tendsto_vectorSupNorm_sub_iff p _ _).1
        (hxt.mono_left (nhdsWithin_mono _ fun σ h => ⟨(Subgroup.mem_inf.1 h.1).1, h.2⟩))
    have ty : Tendsto (fun σ => fun i => (cyclotomicCharCp p σ - 1)⁻¹ * (semilinearMatrixAction p V σ y i - y i))
        (𝓝[S] 1) (𝓝 wy) :=
      (tendsto_vectorSupNorm_sub_iff p _ _).1
        (hyt.mono_left (nhdsWithin_mono _ fun σ h => ⟨(Subgroup.mem_inf.1 h.1).2, h.2⟩))
    have tr : Tendsto (fun σ => semilinearMatrixAction p V σ y) (𝓝[S] 1) (𝓝 y) := by
      have t0 : Tendsto (fun σ => y + (cyclotomicCharCp p σ - 1) •
          fun i => (cyclotomicCharCp p σ - 1)⁻¹ * (semilinearMatrixAction p V σ y i - y i))
          (𝓝[S] 1) (𝓝 (y + ((1 : ℂ_[p]) - 1) • wy)) :=
        tendsto_const_nhds.add (((chiC_tendsto p S).sub_const 1).smul ty)
      rw [sub_self, zero_smul, add_zero] at t0
      refine t0.congr' (eventually_nhdsWithin_of_forall fun σ hσ => ?_)
      funext i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rw [← mul_assoc, mul_inv_cancel₀ (cyclotomicCharCp_sub_one_ne_zero p hσ.2), one_mul]
      ring
    have hB : Continuous fun q : (I → ℂ_[p]) × (I → ℂ_[p]) => intStructureBilinear p c q.1 q.2 := by
      unfold intStructureBilinear
      fun_prop
    have t1 := (hB.tendsto (wx, y)).comp (tx.prodMk_nhds tr)
    have t2 := (hB.tendsto (x, wy)).comp ((tendsto_const_nhds (x := x)).prodMk_nhds ty)
    refine (tendsto_vectorSupNorm_sub_iff p _ _).2
      ((t1.add t2).congr' (eventually_nhdsWithin_of_forall fun σ hσ => ?_))
    funext k
    simp only [Function.comp, Pi.add_apply]
    rw [hr σ (hxH (Subgroup.mem_inf.1 hσ.1).1)]
    simp only [intStructureBilinear, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring

theorem linearMap_eq_zero_of_dense_span (P : (I → ℂ_[p]) → Prop)
    (hd : ∀ v : I → ℂ_[p], ∀ ε : ℝ, 0 < ε → ∃ (k : ℕ) (a : Fin k → ℂ_[p])
      (u : Fin k → I → ℂ_[p]), (∀ l, P (u l)) ∧ vectorSupNorm p (v - ∑ l, a l • u l) < ε)
    (L : (I → ℂ_[p]) →ₗ[ℂ_[p]] ℂ_[p]) (hL : ∀ u, P u → L u = 0) (v : I → ℂ_[p]) : L v = 0 := by
  have hc : Continuous L := LinearMap.continuous_of_finiteDimensional L
  choose k a u hu hlt using fun n : ℕ => hd v (1 / ((n : ℝ) + 1)) Nat.one_div_pos_of_nat
  have hr : Tendsto (fun n => v - ∑ l, a n l • u n l) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (fun n => norm_nonneg _) (fun n => ?_)
      tendsto_one_div_add_atTop_nhds_zero_nat
    rw [← vnorm_eq]
    exact (hlt n).le
  have hLr : ∀ n, L (v - ∑ l, a n l • u n l) = L v := by
    intro n
    have h0 : ∀ l, L (u n l) = 0 := fun l => hL _ (hu n l)
    simp only [map_sub, map_sum, map_smul, h0, smul_zero, Finset.sum_const_zero, sub_zero]
  have t := (hc.tendsto 0).comp hr
  rw [map_zero] at t
  simp only [Function.comp_def, hLr] at t
  exact tendsto_nhds_unique tendsto_const_nhds t

theorem senDeriv_leibniz_intStructureBilinear (H : Subgroup (padicInertiaSubgroup p)) (V : padicInertiaSubgroup p → I → I → ℂ_[p])
    (Θ : I → I → ℂ_[p]) (c : I → I → I → ℤ) (hD : isSenDerivMatrix p H V Θ)
    (hM : ∀ σ ∈ H, ∀ x y, infiniteMatrixMulVec p (V σ) (intStructureBilinear p c x y) =
      intStructureBilinear p c (infiniteMatrixMulVec p (V σ) x) (infiniteMatrixMulVec p (V σ) y)) (x y : I → ℂ_[p]) :
    infiniteMatrixMulVec p Θ (intStructureBilinear p c x y) =
      intStructureBilinear p c (infiniteMatrixMulVec p Θ x) y + intStructureBilinear p c x (infiniteMatrixMulVec p Θ y) := by
  let P : (I → ℂ_[p]) → Prop := fun u => ∃ w, hasSenDerivAt p H V u w
  have hd : ∀ v : I → ℂ_[p], ∀ ε : ℝ, 0 < ε → ∃ (k : ℕ) (a : Fin k → ℂ_[p])
      (u : Fin k → I → ℂ_[p]), (∀ l, P (u l)) ∧ vectorSupNorm p (v - ∑ l, a l • u l) < ε := by
    intro v ε hε
    obtain ⟨k, a, u, hu, hlt⟩ := hD.2 v (tendsto_cofinite_zero_of_finite p v) ε hε
    exact ⟨k, a, u, fun l => (hu l).2, hlt⟩
  have hP : ∀ u w, hasSenDerivAt p H V u w → w = infiniteMatrixMulVec p Θ u :=
    fun u w h => hD.1 u w (tendsto_cofinite_zero_of_finite p u) h
  let F : (I → ℂ_[p]) → (I → ℂ_[p]) → I → ℂ_[p] := fun x y =>
    infiniteMatrixMulVec p Θ (intStructureBilinear p c x y) -
      (intStructureBilinear p c (infiniteMatrixMulVec p Θ x) y + intStructureBilinear p c x (infiniteMatrixMulVec p Θ y))
  have h0 : ∀ x y, P x → P y → F x y = 0 := by
    rintro x y ⟨wx, hx⟩ ⟨wy, hy⟩
    have e := hP _ _ (hasSenDerivAt_intStructureBilinear p H V c hM hx hy)
    simp only [F]
    rw [← e, ← hP _ _ hx, ← hP _ _ hy, sub_self]
  let Lx : (I → ℂ_[p]) → I → (I → ℂ_[p]) →ₗ[ℂ_[p]] ℂ_[p] := fun y k =>
    { toFun := fun x => F x y k
      map_add' := fun x x' => by
        simp only [F, intStructureBilinear_add_left, infiniteMatrixMulVec_add, Pi.add_apply, Pi.sub_apply]
        abel
      map_smul' := fun a x => by
        simp only [F, intStructureBilinear_smul_left, infiniteMatrixMulVec_smul, Pi.add_apply, Pi.sub_apply,
          Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        ring }
  let Ly : (I → ℂ_[p]) → I → (I → ℂ_[p]) →ₗ[ℂ_[p]] ℂ_[p] := fun x k =>
    { toFun := fun y => F x y k
      map_add' := fun y y' => by
        simp only [F, intStructureBilinear_add_right, infiniteMatrixMulVec_add, Pi.add_apply, Pi.sub_apply]
        abel
      map_smul' := fun a y => by
        simp only [F, intStructureBilinear_smul_right, infiniteMatrixMulVec_smul, Pi.add_apply, Pi.sub_apply,
          Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        ring }
  have hA : ∀ y, P y → ∀ x, F x y = 0 := by
    intro y hy x
    funext k
    exact linearMap_eq_zero_of_dense_span p P hd (Lx y k) (fun u hu => congrFun (h0 u y hu hy) k) x
  have hB : F x y = 0 := by
    funext k
    exact linearMap_eq_zero_of_dense_span p P hd (Ly x k) (fun u hu => congrFun (hA u hu x) k) y
  exact sub_eq_zero.1 hB

end Leib

section Words

def concatStructureConst (h n : ℕ) (w u v : nonemptyWordLe h n) : ℤ := if u.1 ++ v.1 = w.1 then 1 else 0

theorem senDeriv_leibniz_concatStructureConst {h n : ℕ} (H : Subgroup (padicInertiaSubgroup p))
    (V : padicInertiaSubgroup p → nonemptyWordLe h n → nonemptyWordLe h n → ℂ_[p]) (Θ : nonemptyWordLe h n → nonemptyWordLe h n → ℂ_[p])
    (hD : isSenDerivMatrix p H V Θ)
    (hM : ∀ σ ∈ H, ∀ x y, infiniteMatrixMulVec p (V σ) (intStructureBilinear p (concatStructureConst h n) x y) =
      intStructureBilinear p (concatStructureConst h n) (infiniteMatrixMulVec p (V σ) x) (infiniteMatrixMulVec p (V σ) y))
    (x y : nonemptyWordLe h n → ℂ_[p]) :
    infiniteMatrixMulVec p Θ (intStructureBilinear p (concatStructureConst h n) x y) =
      intStructureBilinear p (concatStructureConst h n) (infiniteMatrixMulVec p Θ x) y +
        intStructureBilinear p (concatStructureConst h n) x (infiniteMatrixMulVec p Θ y) :=
  senDeriv_leibniz_intStructureBilinear p H V Θ (concatStructureConst h n) hD hM x y

variable {h : ℕ}

theorem nonemptyWordLe_two_cases (w : nonemptyWordLe h 2) : (∃ i, w = wordOfLetter i) ∨ ∃ i l, w = wordOfPair i l := by
  obtain ⟨w, h1, h2⟩ := w
  rcases w with _ | ⟨i, _ | ⟨l, _ | ⟨m, t⟩⟩⟩
  · simp at h1
  · exact Or.inl ⟨i, rfl⟩
  · exact Or.inr ⟨i, l, rfl⟩
  · simp at h2

theorem wordOfLetter_inj (i j : Fin h) : wordOfLetter i = wordOfLetter j ↔ i = j := by
  simp [wordOfLetter, Subtype.ext_iff]

theorem w2_inj (i l j m : Fin h) : wordOfPair i l = wordOfPair j m ↔ i = j ∧ l = m := by
  simp [wordOfPair, Subtype.ext_iff]

theorem wordOfLetter_ne_wordOfPair (i j m : Fin h) : wordOfLetter i ≠ wordOfPair j m := by
  simp [wordOfLetter, wordOfPair, Subtype.ext_iff]

theorem sum_nonemptyWordLe_two {M : Type} [AddCommMonoid M] (f : nonemptyWordLe h 2 → M) :
    ∑ w, f w = ∑ i, f (wordOfLetter i) + ∑ i, ∑ l, f (wordOfPair i l) := by
  let e0 : Fin h ⊕ (Fin h × Fin h) → nonemptyWordLe h 2 :=
    Sum.elim (fun i => wordOfLetter i) fun q => wordOfPair q.1 q.2
  have hinj : Function.Injective e0 := by
    rintro (i | ⟨i, l⟩) (j | ⟨j, m⟩) e
    · simp only [e0, Sum.elim_inl, wordOfLetter_inj] at e
      rw [e]
    · exact absurd e (wordOfLetter_ne_wordOfPair i j m)
    · exact absurd e.symm (wordOfLetter_ne_wordOfPair j i l)
    · simp only [e0, Sum.elim_inr, w2_inj] at e
      rw [e.1, e.2]
  have hsurj : Function.Surjective e0 := by
    intro w
    rcases nonemptyWordLe_two_cases w with ⟨i, rfl⟩ | ⟨i, l, rfl⟩
    · exact ⟨Sum.inl i, rfl⟩
    · exact ⟨Sum.inr (i, l), rfl⟩
  refine ((Equiv.ofBijective e0 ⟨hinj, hsurj⟩).sum_comp f).symm.trans ?_
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
  rfl

theorem concatStructureConst_w1 (x y : nonemptyWordLe h 2 → ℂ_[p]) (i : Fin h) :
    intStructureBilinear p (concatStructureConst h 2) x y (wordOfLetter i) = 0 := by
  refine Finset.sum_eq_zero fun u _ => Finset.sum_eq_zero fun v _ => ?_
  rw [concatStructureConst, if_neg, Int.cast_zero, zero_mul]
  intro e
  have hl := congrArg List.length e
  have hu := u.2.1
  have hv := v.2.1
  simp [wordOfLetter] at hl
  omega

theorem concatStructureConst_w2 (x y : nonemptyWordLe h 2 → ℂ_[p]) (i l : Fin h) :
    intStructureBilinear p (concatStructureConst h 2) x y (wordOfPair i l) = x (wordOfLetter i) * y (wordOfLetter l) := by
  simp [intStructureBilinear, sum_nonemptyWordLe_two, concatStructureConst, wordOfLetter, wordOfPair]
  rw [Finset.sum_eq_single i (fun a _ ha => Finset.sum_eq_zero fun b _ => if_neg fun hh => ha hh.1)
    (by simp)]
  rw [Finset.sum_eq_single l (fun b _ hb => if_neg fun hh => hb hh.2) (by simp)]
  simp

theorem wordOfLetter_val (i : Fin h) : (wordOfLetter i).1 = [i] := rfl

theorem wordOfPair_val (i l : Fin h) : (wordOfPair i l).1 = [i, l] := rfl

end Words

section Magnus

variable {H0 : Subgroup (padicInertiaSubgroup p)} {V : Type} [Group V] [TopologicalSpace V] {g : ℕ}
  {gen : Fin g × Fin 2 → V} {ρ : H0 →* MulAut V} {μ : V → List (Fin (g * 2)) → ℤ_[p]}
  {A : padicInertiaSubgroup p → Matrix (nonemptyWordLe (g * 2) 2) (nonemptyWordLe (g * 2) 2) ℤ_[p]}

theorem magnus_action_basis_eq_matrix_entry (hμ : isMagnusSeries p gen μ) (hA : isMagnusCoordAction p ρ μ 2 A) (σ : H0)
    (b : Fin (g * 2)) (w : nonemptyWordLe (g * 2) 2) :
    μ (ρ σ (surfaceBasisTop gen b : V)) w.1 = A σ w (wordOfLetter b) := by
  rw [hA.1 σ _ w, hμ.2.2.2 b, sum_nonemptyWordLe_two]
  simp [wordSeriesOnePlusX, wordOfLetter_val, wordOfPair_val]

theorem lengthTwo_block_eq_tensor_key (hμ : isMagnusSeries p gen μ) (hA : isMagnusCoordAction p ρ μ 2 A) (σ : H0)
    (i l j m : Fin (g * 2)) :
    A σ (wordOfPair i l) (wordOfPair j m) = A σ (wordOfLetter i) (wordOfLetter j) * A σ (wordOfLetter l) (wordOfLetter m) := by
  have ev1 : ∀ b a, μ (ρ σ (surfaceBasisTop gen b : V)) [a] = A σ (wordOfLetter a) (wordOfLetter b) :=
    fun b a => magnus_action_basis_eq_matrix_entry p hμ hA σ b (wordOfLetter a)
  have ev2 : ∀ b a a', μ (ρ σ (surfaceBasisTop gen b : V)) [a, a'] = A σ (wordOfPair a a') (wordOfLetter b) :=
    fun b a a' => magnus_action_basis_eq_matrix_entry p hμ hA σ b (wordOfPair a a')
  have e1 := hA.1 σ ((surfaceBasisTop gen j : V) * (surfaceBasisTop gen m : V)) (wordOfPair i l)
  rw [map_mul, hμ.2.2.1, hμ.2.2.1, sum_nonemptyWordLe_two] at e1
  simp only [hμ.2.2.2] at e1
  simp [wordSeriesMul, Finset.sum_range_succ, wordSeriesOnePlusX, wordOfLetter_val, wordOfPair_val, hμ.2.1, ev1, ev2,
    mul_add, Finset.sum_add_distrib] at e1
  linear_combination -e1

theorem magnus_action_multiplicative_length_two (hμ : isMagnusSeries p gen μ) (hA : isMagnusCoordAction p ρ μ 2 A) :
    ∀ σ ∈ H0, ∀ x y, infiniteMatrixMulVec p (repMatrixComplexPadic p A σ) (intStructureBilinear p (concatStructureConst (g * 2) 2) x y) =
      intStructureBilinear p (concatStructureConst (g * 2) 2) (infiniteMatrixMulVec p (repMatrixComplexPadic p A σ) x)
        (infiniteMatrixMulVec p (repMatrixComplexPadic p A σ) y) := by
  intro σ hσ x y
  have hK : ∀ i l j m, A σ (wordOfPair i l) (wordOfPair j m) =
      A σ (wordOfLetter i) (wordOfLetter j) * A σ (wordOfLetter l) (wordOfLetter m) :=
    lengthTwo_block_eq_tensor_key p hμ hA ⟨σ, hσ⟩
  have hT : ∀ i j m, A σ (wordOfLetter i) (wordOfPair j m) = 0 := fun i j m =>
    hA.2.1 σ _ _ (by simp [wordOfLetter_val, wordOfPair_val])
  funext w
  rcases nonemptyWordLe_two_cases w with ⟨i, rfl⟩ | ⟨i, l, rfl⟩
  · rw [concatStructureConst_w1]
    simp only [infiniteMatrixMulVec_eq_sum, sum_nonemptyWordLe_two, concatStructureConst_w1, concatStructureConst_w2, repMatrixComplexPadic, padicIntToComplexPadic, hT,
      map_zero, zero_mul, mul_zero, Finset.sum_const_zero, add_zero]
  · rw [concatStructureConst_w2]
    simp only [infiniteMatrixMulVec_eq_sum, sum_nonemptyWordLe_two, concatStructureConst_w1, concatStructureConst_w2, repMatrixComplexPadic, padicIntToComplexPadic, hT, hK,
      map_zero, map_mul, zero_mul, mul_zero, Finset.sum_const_zero, add_zero, zero_add]
    rw [Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring

end Magnus

theorem deriv_lengthTwo_block_eq_tensor_sum : derivLengthTwoTensorSum p := by
  intro H0 V _ _ _ _ _ _ g gen ρ e μ A Θ hG
  obtain ⟨-, -, hμ, hA, hD⟩ := hG
  have hL := senDeriv_leibniz_concatStructureConst p H0 (repMatrixComplexPadic p A) Θ hD (magnus_action_multiplicative_length_two p hμ hA)
  have hs : ∀ (j : Fin (g * 2)) (w : nonemptyWordLe (g * 2) 2),
      infiniteMatrixMulVec p Θ (Pi.single (wordOfLetter j) 1) w = Θ w (wordOfLetter j) := by
    intro j w
    simp [infiniteMatrixMulVec_eq_sum, Pi.single_apply]
  have hE : ∀ j m w, Θ w (wordOfPair j m) =
      intStructureBilinear p (concatStructureConst (g * 2) 2) (infiniteMatrixMulVec p Θ (Pi.single (wordOfLetter j) 1))
          (Pi.single (wordOfLetter m) 1) w +
        intStructureBilinear p (concatStructureConst (g * 2) 2) (Pi.single (wordOfLetter j) 1)
          (infiniteMatrixMulVec p Θ (Pi.single (wordOfLetter m) 1)) w := by
    intro j m w
    rw [← Pi.add_apply, ← hL]
    simp [infiniteMatrixMulVec_eq_sum, sum_nonemptyWordLe_two, concatStructureConst_w1, concatStructureConst_w2, Pi.single_apply, wordOfLetter_inj]
  refine ⟨fun i j m => ?_, fun i l j m => ?_⟩
  · rw [hE, concatStructureConst_w1, concatStructureConst_w1, add_zero]
  · rw [hE, concatStructureConst_w2, concatStructureConst_w2, hs, hs]
    simp [lengthOneBlock, Pi.single_apply, wordOfLetter_inj]

end

end AbsoluteGrothendieck.SenOperatorDepthTwo.Top
