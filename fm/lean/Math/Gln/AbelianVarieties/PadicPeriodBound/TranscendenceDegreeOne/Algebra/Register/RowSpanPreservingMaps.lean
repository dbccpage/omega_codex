import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Algebra.Register.AffineMapsAndJets

open Filter Topology Matrix Fintype NumberField
open scoped NNReal Kronecker
noncomputable section
namespace TranscendenceDegreeOne.E
open AbcFoundations HCone HeightLimitLattices PeriodBoundConeSystems Classical JetModuleSystems JetModuleSystems.S
open JetTheory (NameSampleSpace Ren coord iv nm FZ finsetBoxSum sN Loc)
open MumfordTateTateForms.N (mx)
open PeriodBoundJetGap (Fld)
open MvPolynomial hiding funext
open Vl
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid
open Lg BoxFamily MumfordTateTateForms.AW
open scoped TensorProduct
section
variable {K R R' σ : Type} [Field K] [CommRing R] [CommRing R'] [Algebra K R] [Algebra K R'] [Fintype σ] {L N : Type} [Fintype L] [Fintype N] {w r : ℕ}
abbrev RowVariables (w : ℕ) (L N σ : Type) := Fin w × L × (L ⊕ N) ⊕ σ × σ
variable (Z : σ → Prop) (E : Matrix σ (L) K) (ε : Matrix (L) σ K) (z : RowVariables w L N σ → R)
def RowSpanSquareMatrix : Matrix σ σ R := 1 + 2 • Matrix.of fun α γ => if Z γ then z (.inr (α, γ)) else 0
def RowSpanLevelMatrix (l : ℕ) : Matrix (L) (L ⊕ N) R := fun y y' => if h : l < w then z (.inl (⟨l, h⟩, y, y')) else 0
variable (r) in
def UzR (l : ℕ) : Matrix (L) (L ⊕ N) R :=
  if l = r then ε.map (algebraMap K R) * (RowSpanSquareMatrix Z z * (fromCols E 0).map (algebraMap K R) - E.map (algebraMap K R) * RowSpanLevelMatrix z l) + RowSpanLevelMatrix z l else RowSpanLevelMatrix z l
variable (r) in
def gz (l : ℕ) : Aff L N R := ⟨(UzR r Z E ε z l).toCols₁, (UzR r Z E ε z l).toCols₂⟩
theorem rowMatrix_map (φ : R →+* R') : (RowSpanSquareMatrix Z z).map φ = RowSpanSquareMatrix Z fun u => φ (z u) := by ext; simp [RowSpanSquareMatrix, one_apply, apply_ite φ, map_ofNat]
theorem gz_map (φ : R →ₐ[K] R') (l) : Aff.map φ.toRingHom (gz r Z E ε z l) = gz r Z E ε (fun u => φ (z u)) l := by
  have h : ∀ y y', φ (RowSpanLevelMatrix z l y y') = RowSpanLevelMatrix (fun u => φ (z u)) l y y' := fun y y' => by simp [RowSpanLevelMatrix, apply_dite φ]
  have m : ∀ y y', φ (RowSpanSquareMatrix Z z y y') = _ := congrFun₂ (rowMatrix_map Z z φ.toRingHom)
  have : ∀ y y', φ (UzR r Z E ε z l y y') = UzR r Z E ε (fun u => φ (z u)) l y y' := fun y y' => by
    unfold UzR; split_ifs
    exacts [by simp [mul_apply, h, m], h _ _]
  exact Aff.ext (Matrix.ext fun _ _ => this _ _) (Matrix.ext fun _ _ => this _ _)
theorem rowPreservingMap_entry_mem {D : Submodule K R} (o : 1 ∈ D) (h : ∀ u, z u ∈ D) (l y y') : UzR r Z E ε z l y y' ∈ D := by
  have a : ∀ a x, x ∈ D → algebraMap K R a * x ∈ D := fun a x m => Algebra.smul_def a x ▸ D.smul_mem a m
  have H : ∀ y y', RowSpanLevelMatrix z l y y' ∈ D := fun y y' => by unfold RowSpanLevelMatrix; split_ifs; exacts [h _, zero_mem _]
  have M : ∀ y y', RowSpanSquareMatrix Z z y y' ∈ D := fun y y' => add_mem (by rw [one_apply]; split_ifs; exacts [o, zero_mem _])
    (nsmul_mem (by rw [of_apply]; split_ifs; exacts [h _, zero_mem _]) 2)
  unfold UzR; split_ifs
  exacts [add_mem (sum_mem fun _ _ => a _ _ (sub_mem (sum_mem fun _ _ => (mul_comm _ _).subst (motive := (· ∈ D)) (a _ _ (M _ _))) (sum_mem fun _ _ => a _ _ (H _ _)))) (H _ _), H _ _]
theorem det_rowMatrix_ne_zero (z : RowVariables w L N σ → ℤ) : (RowSpanSquareMatrix Z z).det ≠ 0 := fun h => by
  have := (Int.castRingHom (ZMod 2)).map_det (RowSpanSquareMatrix Z z)
  rw [h, map_zero, RingHom.mapMatrix_apply, rowMatrix_map, RowSpanSquareMatrix, ← Nat.cast_smul_eq_nsmul (ZMod 2), show ((2 : ℕ) : ZMod 2) = 0 from rfl, zero_smul, add_zero, det_one] at this
  exact zero_ne_one this
theorem span_ite {e : σ → L → R} {x} (h : x ∈ Submodule.span R (e '' {γ | Z γ})) [DecidablePred Z] : ∃ t : σ → R, x = ∑ γ, (if Z γ then t γ else 0) • e γ := by
  obtain ⟨t, a, b⟩ := (Finsupp.mem_span_image_iff_linearCombination _).1 h
  refine ⟨t, b.symm.trans ((Finsupp.linearCombination_apply _ _).trans ((Finsupp.sum_fintype _ _ (by simp)).trans (Finset.sum_congr rfl fun γ _ => congr_left_arg HSMul.hSMul ?_)))⟩
  split_ifs with z
  exacts [rfl, (Finsupp.mem_supported' _ _).1 a γ z]
theorem mul_rowPreservingMap_eq_fromCols [DecidableEq L] (u : E * ε = 1) (z : RowVariables w L N σ → ℕ) :
    E * UzR r Z E ε (fun u => (z u : K)) r = (RowSpanSquareMatrix Z fun u => (z u : ℤ)).map (Int.castRingHom K) * fromCols E 0 := by
  simp [UzR, Matrix.mul_add, ← Matrix.mul_assoc, u, -Int.coe_castRingHom, rowMatrix_map]
theorem exists_genericMap_eq [CharZero K] [DecidableEq L] {𝔞 : Type} [CommRing 𝔞] (i : 𝔞 →+* R) (g : ℕ → Aff L N 𝔞) {e : σ → L → ℤ} {t : σ → σ → 𝔞}
    (h : ∀ α, (fun y => (e α y : 𝔞)) ᵥ* ((g r).a - 1) = ∑ γ, (if Z γ then t α γ else 0) • fun y => (e γ y : 𝔞)) (h' : ∀ α, (fun y => (e α y : 𝔞)) ᵥ* (g r).b = 0) :
    ∃ z : RowVariables w L N σ → R, ∀ l < w, gz r Z (of fun α y => (e α y : K)) ε z l = Aff.map i (g l) := by
  let z : RowVariables w L N σ → R := Sum.elim (fun y => i (fromCols (g y.1).a (g y.1).b y.2.1 y.2.2)) fun y => (2⁻¹ : K) • i (t y.1 y.2)
  refine ⟨z, fun l p => ?_⟩
  have a : RowSpanLevelMatrix z l = (fromCols (g l).a (g l).b).map i := Matrix.ext fun _ _ => dif_pos p
  have M : ∀ α γ, RowSpanSquareMatrix Z z α γ = (if α = γ then 1 else 0) + i (if Z γ then t α γ else 0) := fun α γ => by
    simp only [RowSpanSquareMatrix, Matrix.add_apply, Matrix.smul_apply, of_apply, one_apply, z, Sum.elim_inr]
    split_ifs <;> simp [two_mul, ← add_smul, show (2⁻¹ + 2⁻¹ : K) = 1 by norm_num]
  have b : UzR r Z (of fun α y => (e α y : K)) ε z l = RowSpanLevelMatrix z l := ite_eq_right_iff.2 fun e' => add_eq_right.2 ((congrArg (HMul.hMul _) (sub_eq_zero.2 (by
    subst e'
    rw [a]
    ext α (y | y)
    · have := congrArg i (congrFun (h α) y)
      rw [vecMul_sub, vecMul_one, Pi.sub_apply, map_sub, sub_eq_iff_eq_add'] at this
      simp only [vecMul, dotProduct, map_sum, map_mul, map_intCast, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at this
      simp only [mul_apply, M, Matrix.map_apply, fromCols_apply_inl, of_apply, map_intCast, this, add_mul, Finset.sum_add_distrib]
      simp
    · simpa [mul_apply, vecMul, dotProduct] using (congrArg i (congrFun (h' α) y)).symm))).trans (Matrix.mul_zero _))
  rw [gz, b, a]; rfl
theorem evalAtModule_comp_aeval {V ι ν : Type} [Fintype ι] [Fintype ν] [DecidableEq ν] (ℓ : R →ₐ[K] Matrix ν ν K) (z : V → R) (θ : Matrix ι ι (MvPolynomial V K)) :
    atM (ℓ.comp (aeval z)) θ = thr ℓ.toRingHom (θ.map (aeval z)) := rfl
theorem exists_right_inverse_of_linearIndependent [CharZero K] [DecidableEq L] {e : σ → L → ℤ} (h : LinearIndependent ℤ e) : ∃ ε : Matrix L σ K, (of fun α y => (e α y : K)) * ε = 1 := by
  have i : LinearIndependent K fun α y => (e α y : K) := (linearIndependent_algebraMap_comp_iff (R := ℤ) (S := K) (v := e)).2 h
  obtain ⟨p, a⟩ := (of fun α y => (e α y : K))ᵀ.toLin'.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 (mulVec_injective_iff.2 i))
  exact ⟨(LinearMap.toMatrix' p)ᵀ, by simpa [LinearMap.toMatrix'_comp] using congrArg (fun t => (LinearMap.toMatrix' t)ᵀ) a⟩
end
variable {k : ℕ} {ℛ 𝒞 : Type} [Fintype ℛ] [DecidableEq ℛ] [Fintype 𝒞] [DecidableEq 𝒞] {A : Arith} {𝕂 : Fld}
namespace Rc
variable {c : Rc A 𝕂 k ℛ 𝒞} {v : Win c.F} {r : ℕ} {σ : Type} [Fintype σ] {e : c.Fm σ} {f : ℕ → σ → NameSampleSpace → ℤ}
theorem affM_fil {j} {R : Type} [CommRing R] {d : ℕ → AddSubgroup R} (F : MumfordTateTateForms.AW.Fil d) {g : ℕ → c.LevelAffineMap j R} (h : ∀ l y, (∀ y', (g l).a y y' ∈ d 1) ∧ ∀ y', (g l).b y y' ∈ d 1)
    (y z) : affM v j g y z ∈ d (c.wt (fun j => (v j).p.1) j) := by
  have G := isFiltration_coeffFiltrationSubgroup (c.LevelEntryIndex j × Fin (2 * k)) F
  rw [affM, matP, aff, aeval_monomial, map_one, one_mul]
  refine F.1 ((one_mul _).trans_le (weight_monomialIndex_le z)) (G.mono _ (MumfordTateTateForms.AW.wt _ _) 1 (fun u => G.1 (Nat.mul_pos one_pos (pow_pos (v j).p.2.pos _))
    (add_mem (sum_mem fun u' _ => G.2.2 1 0 _ (monomial_mem_coeffFiltrationSubgroup ?_ 0) _ (monomial_mem_coeffFiltrationSubgroup F.2.1 _)) (monomial_mem_coeffFiltrationSubgroup ((h _ _).2 _) 0))) _ _)
  exact F.2.2 1 0 _ ((h _ _).1 _) _ (by rw [one_apply]; split_ifs; exacts [F.2.1, zero_mem _])
section
variable {j : ℕ} {K : Type} [Field K] (Z : σ → Prop) (E : Matrix σ (c.LevelRowIndex j) K) (ε : Matrix (c.LevelRowIndex j) σ K)
theorem affineMatrix_generic_map_aeval {R : Type} [CommRing R] [Algebra K R] (z : RowVariables (2 * k) (c.LevelRowIndex j) (c.Co j) σ → R) :
    (affM v j (gz r Z E ε (X : _ → MvPolynomial (RowVariables (2 * k) (c.LevelRowIndex j) (c.Co j) σ) K))).map (aeval z) = affM v j (gz r Z E ε z) :=
  (affM_map v j (aeval z : MvPolynomial _ K →ₐ[K] R).toRingHom _).trans (congrArg (affM v j) (funext fun l =>
    (gz_map Z E ε X (aeval z) l).trans (congrArg (gz r Z E ε · l) (funext (aeval_X z)))))
theorem degreeOf_affineMatrix_generic_le (y y' u) : (affM v j (gz r Z E ε (X : _ → MvPolynomial (RowVariables (2 * k) (c.LevelRowIndex j) (c.Co j) σ) K)) y y').degreeOf u ≤ c.wt (fun j => (v j).p.1) j := by
  have := fun l y y' => mem_weightedDegreeSubgroup.2 ((weightedTotalDegree_one _).trans_le ((mem_restrictTotalDegree _ _ _).1 (rowPreservingMap_entry_mem (r := r) Z E ε
    (X : RowVariables (2 * k) (c.LevelRowIndex j) (c.Co j) σ → MvPolynomial _ K) (D := restrictTotalDegree _ _ 1) (by simp [mem_restrictTotalDegree]) (by simp [mem_restrictTotalDegree]) l y y')))
  exact (degreeOf_le_totalDegree _ _).trans ((weightedTotalDegree_one _).ge.trans (mem_weightedDegreeSubgroup.1
    (affM_fil (isFiltration_weightedDegreeSubgroup _) (g := gz r Z E ε X) (fun l y => ⟨fun y' => this l y (.inl y'), fun y' => this l y (.inr y')⟩) y y')))
end
theorem aff₁ (h : c.WindowInRange v) (hr : r < 2 * k) (κ : c.Kit) (S : StarS κ) (H : c.AllK fun v _ _ r e f => PartsDef9 v r e f) (s : c.Sm' e f) {e'} (s' : c.Sm' e' f)
    (g : ∀ j, ℕ → c.LevelAffineMap j (c.F.L j)) {t : Mat c.F.L (WindowMonomialIndex v) (WindowMonomialIndex v)} (q : IsQuasiIsomorphism₂ t) (m : ∀ j, t j = affM v j (g j))
    (N : ∀ᶠ j in c.UU, ∀ α y, ((fun y => (e j α y : c.F.L j)) ᵥ* fromCols (g j r).a (g j r).b) y = (Sum.elim (e' j α) 0 y : ℤ)) :
    c.K.S.op t (hon v r e f) = hon v r e' f := by
  obtain rfl := funext m
  refine (o₁_op q).2 _ _ (aff' h hr κ S H s c.o₁ g 0 e' f s' (o₁_op q).1 ?_)
  filter_upwards [N, c.Q_top.eventually_gt_atTop 0, D₁_pos] with j N o o' α
  exact ⟨by ext; simp [lin], fun y => (congr_left_arg HPow.hPow (sub_eq_zero.2 (N α y))).trans (zero_pow (Nat.mul_pos (pow_pos o _) o').ne')⟩
theorem span' (h : c.WindowInRange v) (hr : r < 2 * k) (κ : c.Kit) (S : StarS κ) (H : c.AllK fun v _ _ r e f => PartsDef9 v r e f) (s : c.Sm' e f)
    (o : c.CommutativeCoefficients₂ c.K.K) (g : ∀ j, ℕ → c.LevelAffineMap j (o.𝔞 j)) (q : IsQuasiIsomorphism₂ (o.on (M := WindowMonomialIndex v) fun j => affM v j (g j)))
    (N : ∀ᶠ j in c.UU, ∀ α, (∀ y, |e j α y| ≤ c.Q j ^ c.lam) ∧ (fun y => (e j α y : o.𝔞 j)) ᵥ* (g j r).b = 0 ∧ (fun y => (e j α y : o.𝔞 j)) ᵥ* ((g j r).a - 1) ∈
      Submodule.span (o.𝔞 j) ((fun α y => (e j α y : o.𝔞 j)) '' {γ | f j γ = 0})) :
    c.K.S.op (o.on (M := WindowMonomialIndex v) fun j => affM v j (g j)) (c.K.S.cp 1 (hon v r e f)) = c.K.S.cp 1 (hon v r e f) := by
  let E : ∀ j, Matrix σ (c.LevelRowIndex j) (c.F.L j) := fun j => of fun α y => e j α y
  obtain ⟨ε, u⟩ := eventually_dependent_choice (s.2.mono (q := fun j => ∃ ε : Matrix (c.LevelRowIndex j) σ (c.F.L j), E j * ε = 1) fun j s => exists_right_inverse_of_linearIndependent s.1)
  obtain ⟨t, ht⟩ := eventually_dependent_choice (N.mono (q := fun j => ∃ t : σ → σ → o.𝔞 j, ∀ α, (fun y => (e j α y : o.𝔞 j)) ᵥ* ((g j r).a - 1) =
      ∑ γ, (if f j γ = 0 then t α γ else 0) • fun y => (e j γ y : o.𝔞 j)) fun j N => Classical.skolem.1 fun α => span_ite (f j · = 0) (N α).2.2)
  let ℓ : ∀ j, c.F.L j ⊗[ℤ] o.𝔞 j →ₐ[c.F.L j] Matrix (o.ν.ι j) (o.ν.ι j) (c.F.L j) := fun j =>
    Algebra.TensorProduct.lift (Algebra.ofId _ _) (o.r j).toIntAlgHom fun a b => Algebra.commutes a _
  let i : ∀ j, o.𝔞 j →+* c.F.L j ⊗[ℤ] o.𝔞 j := fun j => Algebra.TensorProduct.includeRight.toRingHom
  obtain ⟨z, hz⟩ := eventually_dependent_choice ((ht.and N).mono fun j a => exists_genericMap_eq (w := 2 * k) (f j · = 0) (ε j) (i j) (g j) a.1 fun α => (a.2 α).2.1)
  refine grid (V := fun j => RowVariables (2 * k) (c.LevelRowIndex j) (c.Co j) σ) (d := c.wt fun j => (v j).p.1) (i := 2 * k + 1)
    ((((c.J_τ' 2).const (2 * k * card ℛ * (card ℛ + card 𝒞))).add ((c.J_τ' 0).const (card σ ^ 2))).mono (.of_forall fun j => le_of_eq (by simp; ring)) (.of_forall fun _ => le_rfl))
    ((h.wt.and (h.wt_lt 1)).mono fun j a => by simpa only [a.1.1, a.1.2, pow_one] using a.2) (fun j => affM v j (gz r (f j · = 0) (E j) (ε j) X))
    (fun j => degreeOf_affineMatrix_generic_le _ _ _) (fun z b q => ?_) (fun j => (ℓ j).comp (aeval (z j))) q ?_
  · let M := fun j => RowSpanSquareMatrix (f j · = 0) fun u => (z j u : ℤ)
    have s' : c.Sm' (fun j α => ∑ γ, M j α γ • e j γ) f := ⟨s.1, by
      filter_upwards [s.2, N, b, scalePower_mul_lt (card σ * 3) 0 (show 2 < 3 by omega), c.Q_top.eventually_gt_atTop 0] with j s N b p o
      refine ⟨by simpa [Function.comp_def, Fintype.linearCombination_apply] using ((linearIndependent_rows_of_det_ne_zero (A := M j) (det_rowMatrix_ne_zero (f j · = 0) _)).map'
        (Fintype.linearCombination ℤ (e j)) (LinearMap.ker_eq_bot.2 s.1.fintypeLinearCombination_injective)), fun α => ⟨fun y => ?_, (s.2 α).2⟩⟩
      have B : ∀ γ, |M j α γ| ≤ 3 * c.Q j ^ c.lam := fun γ => by
        have : (z j (.inr (α, γ)) : ℤ) < c.Q j ^ c.lam := by exact_mod_cast (b _).trans_le (Nat.pow_le_pow_right o (by first | omega | (have := c.lam_ge; omega)))
        have m : M j α γ = (if α = γ then 1 else 0) + 2 • if f j γ = 0 then (z j (.inr (α, γ)) : ℤ) else 0 := rfl
        rw [m, two_smul, abs_le]
        split_ifs <;> omega
      rw [Finset.sum_apply]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ _ fun γ _ => (abs_mul _ _).trans_le
        (mul_le_mul (B γ) ((N γ).1 y) (abs_nonneg _) (by positivity))).trans ?_)
      rw [nsmul_eq_mul]
      exact_mod_cast le_trans (le_of_eq (by simp only [LP, Finset.card_univ]; ring)) p.le⟩
    refine (aff₁ h hr κ S H s s' _ q (fun j => affineMatrix_generic_map_aeval (f j · = 0) (E j) (ε j) fun u => (z j u : c.F.L j)) ?_).trans ((H v h σ r hr e f s).gl M _ _ s' (.of_forall fun j α => ⟨rfl, ?_⟩))
    · filter_upwards [u] with j u α y
      have := mul_rowPreservingMap_eq_fromCols (r := r) (f j · = 0) (E j) (ε j) u (z j)
      simp only [gz, fromCols_toCols]
      refine (congrFun₂ this α y).trans ?_
      cases y <;> simp [mul_apply, E, M]
    · simp only [M, RowSpanSquareMatrix, Matrix.add_apply, add_smul, Finset.sum_add_distrib, one_apply, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ, if_true, left_eq_add]
      exact Finset.sum_eq_zero fun γ _ => by by_cases a : f j γ = 0 <;> simp [a]
  filter_upwards [hz] with j hz
  rw [evalAtModule_comp_aeval, affineMatrix_generic_map_aeval, affM_congr v j hz, ← affM_map, blockSubst_map]
  exact congr_left_arg thr (RingHom.ext fun a => by simp [ℓ, i])
end Rc
open Rc
theorem rAff (S : PartsDef32) (H : PartsDef30) : PartsDef25 := fun c κ _ h _ _ _ hr _ _ s =>
  ⟨aff' h hr κ (S c κ) (H c κ) s, span' h hr κ (S c κ) (H c κ) s, spl' h hr κ (S c κ) (H c κ) s, jet' h hr κ (S c κ) (H c κ) s⟩

end TranscendenceDegreeOne.E
