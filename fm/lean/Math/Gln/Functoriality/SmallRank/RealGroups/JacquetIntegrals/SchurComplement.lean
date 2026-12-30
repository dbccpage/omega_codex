import Gln.Functoriality.SmallRank.RealGroups.JacquetIntegrals.UnipotentCoordinates
import Gln.Functoriality.SmallRank.RealGroups.JacquetIntegrals.FourierInjectivity
import Gln.Functoriality.SmallRank.RealGroups.ArchimedeanWhittaker.RealComplexStatement
section
open Matrix MeasureTheory Filter Topology Set
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryWhittaker.BlockSchurComplement
variable {𝕜 : Type} [RCLike 𝕜] {N s : ℕ}

def iT (a : Fin s) : Fin (N + s) := ⟨a.val, by have := a.2; omega⟩
def iB (k : Fin N) : Fin (N + s) := ⟨k.val + s, by have := k.2; omega⟩
def iL (l : Fin N) : Fin (N + s) := ⟨l.val, by have := l.2; omega⟩
def iR (a : Fin s) : Fin (N + s) := ⟨N + a.val, by have := a.2; omega⟩
theorem iT_injective : Function.Injective (iT : Fin s → Fin (N + s)) := fun a b h => Fin.ext (by simpa [iT] using h)
theorem iB_injective₂ : Function.Injective (iB : Fin N → Fin (N + s)) := fun a b h => Fin.ext (by simpa [iB] using h)
theorem sum_LR {M : Type} [AddCommMonoid M] (F : Fin (N + s) → M) : ∑ i, F i = ∑ l, F (iL l) + ∑ a, F (iR a) := by
  rw [Fin.sum_univ_add]; rfl
theorem sum_eq_sum_iT_add_sum_iB {M : Type} [AddCommMonoid M] (F : Fin (N + s) → M) : ∑ i, F i = ∑ a, F (iT a) + ∑ k, F (iB k) := by
  have e := Fin.sum_univ_add (fun i : Fin (s + N) => F (Fin.cast (add_comm s N) i))
  have e2 : ∑ i : Fin (s + N), F (Fin.cast (add_comm s N) i) = ∑ i, F i := Equiv.sum_comp (finCongr (add_comm s N)) F
  rw [← e2, e]
  congr 1
  exact Finset.sum_congr rfl fun k _ => congrArg F (Fin.ext (by simp [iB, add_comm]))
theorem col_cases (j : Fin (N + s)) : (∃ l, j = iL l) ∨ ∃ a, j = iR a := by
  by_cases h : j.val < N
  · exact Or.inl ⟨⟨j, h⟩, Fin.ext rfl⟩
  · exact Or.inr ⟨⟨j - N, by have := j.2; omega⟩, Fin.ext (by simp [iR]; omega)⟩

section blocks
variable (M b : Matrix (Fin (N + s)) (Fin (N + s)) 𝕜)
def pM : Matrix (Fin N) (Fin N) 𝕜 := of fun k l => M (iB k) (iL l)
def bottomRightBlock₃ : Matrix (Fin N) (Fin s) 𝕜 := of fun k a => M (iB k) (iR a)
def aM : Matrix (Fin s) (Fin N) 𝕜 := of fun a l => M (iT a) (iL l)
def topRightBlock : Matrix (Fin s) (Fin s) 𝕜 := of fun a c => M (iT a) (iR c)
def vM : Matrix (Fin N) (Fin s) 𝕜 := (pM M)⁻¹ * bottomRightBlock₃ M
def zM : Matrix (Fin s) (Fin s) 𝕜 := topRightBlock M - aM M * vM M
def tt : Matrix (Fin s) (Fin s) 𝕜 := of fun a c => b (iT a) (iT c)
def tb : Matrix (Fin s) (Fin N) 𝕜 := of fun a k => b (iT a) (iB k)
def bt : Matrix (Fin N) (Fin s) 𝕜 := of fun k a => b (iB k) (iT a)
def bb : Matrix (Fin N) (Fin N) 𝕜 := of fun k l => b (iB k) (iB l)
end blocks

variable {M b : Matrix (Fin (N + s)) (Fin (N + s)) 𝕜}
theorem row_B (h : bt b = 0) (k j) : (b * M) (iB k) j = ∑ l, bb b k l * M (iB l) j := by
  rw [Matrix.mul_apply, sum_eq_sum_iT_add_sum_iB, Finset.sum_eq_zero, zero_add]
  · rfl
  · intro a _
    have : b (iB k) (iT a) = 0 := congrFun (congrFun h k) a
    rw [this, zero_mul]
theorem row_T (a j) : (b * M) (iT a) j = ∑ c, tt b a c * M (iT c) j + ∑ l, tb b a l * M (iB l) j := by
  rw [Matrix.mul_apply, sum_eq_sum_iT_add_sum_iB]; rfl
theorem bottomLeftBlock_mul (h : bt b = 0) : pM (b * M) = bb b * pM M := by
  ext k l; simp only [pM, of_apply, row_B h, Matrix.mul_apply]
theorem qM_mul_eq_bb_mul_of_bt_eq_zero (h : bt b = 0) : bottomRightBlock₃ (b * M) = bb b * bottomRightBlock₃ M := by
  ext k l; simp only [bottomRightBlock₃, of_apply, row_B h, Matrix.mul_apply]
theorem aM_mul : aM (b * M) = tt b * aM M + tb b * pM M := by
  ext k l; show (b * M) (iT k) (iL l) = _; rw [row_T]; rfl
theorem topRightBlock_mul₂ : topRightBlock (b * M) = tt b * topRightBlock M + tb b * bottomRightBlock₃ M := by
  ext k l; show (b * M) (iT k) (iR l) = _; rw [row_T]; rfl
theorem pv (h : (pM M).det ≠ 0) : pM M * vM M = bottomRightBlock₃ M := by
  rw [vM, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ (Ne.isUnit h), Matrix.one_mul]
theorem vM_mul_left_invariant_of_bt_eq_zero (hb : (bb b).det ≠ 0) (h : bt b = 0) (hp : (pM M).det ≠ 0) : vM (b * M) = vM M := by
  rw [vM, bottomLeftBlock_mul h, qM_mul_eq_bb_mul_of_bt_eq_zero h, Matrix.mul_inv_rev, Matrix.mul_assoc, ← Matrix.mul_assoc (bb b)⁻¹,
    Matrix.nonsing_inv_mul _ (Ne.isUnit hb), Matrix.one_mul, vM]
theorem schurComplement_mul (hb : (bb b).det ≠ 0) (h : bt b = 0) (hp : (pM M).det ≠ 0) : zM (b * M) = tt b * zM M := by
  rw [zM, vM_mul_left_invariant_of_bt_eq_zero hb h hp, topRightBlock_mul₂, aM_mul, zM, Matrix.add_mul, Matrix.mul_assoc (tb b), pv hp, Matrix.mul_sub,
    Matrix.mul_assoc]
  abel
theorem bb_mul_of_bt_eq_zero {b c : Matrix (Fin (N + s)) (Fin (N + s)) 𝕜} (h : bt b = 0) : bb (b * c) = bb b * bb c := by
  ext k l; simp only [bb, of_apply, row_B h, Matrix.mul_apply]
theorem tt_mul {b c : Matrix (Fin (N + s)) (Fin (N + s)) 𝕜} (h : bt c = 0) : tt (b * c) = tt b * tt c := by
  ext a d
  show (b * c) (iT a) (iT d) = _
  rw [row_T, Finset.sum_eq_zero (s := Finset.univ) (f := fun l => tb b a l * c (iB l) (iT d)), add_zero]
  · rfl
  · intro l _
    have : c (iB l) (iT d) = 0 := congrFun (congrFun h l) d
    rw [this, mul_zero]
theorem bb_one_eq_one : bb (1 : Matrix (Fin (N + s)) (Fin (N + s)) 𝕜) = 1 := by
  ext k l; simp [bb, Matrix.one_apply, iB_injective₂.eq_iff]
theorem tt_one : tt (1 : Matrix (Fin (N + s)) (Fin (N + s)) 𝕜) = 1 := by
  ext k l; simp [tt, Matrix.one_apply, iT_injective.eq_iff]
theorem det_bb_ne_zero (g : GL (Fin (N + s)) 𝕜) (h : bt g.val = 0) : (bb g.val).det ≠ 0 := by
  have : bb g.val * bb g⁻¹.val = 1 := by rw [← bb_mul_of_bt_eq_zero h, ← Units.val_mul, mul_inv_cancel, Units.val_one, bb_one_eq_one]
  exact Matrix.det_ne_zero_of_right_inverse this
theorem tt_det (g : GL (Fin (N + s)) 𝕜) (h : bt g.val = 0) : (tt g.val).det ≠ 0 := by
  have : tt g⁻¹.val * tt g.val = 1 := by rw [← tt_mul h, ← Units.val_mul, inv_mul_cancel, Units.val_one, tt_one]
  exact Matrix.det_ne_zero_of_left_inverse this

theorem p_det (hM : M.det ≠ 0) {V : Matrix (Fin N) (Fin s) 𝕜} (h : bottomRightBlock₃ M = pM M * V) : (pM M).det ≠ 0 := by
  intro h0
  obtain ⟨a, ha, e⟩ := Matrix.exists_vecMul_eq_zero_iff.2 h0
  let A : Fin (N + s) → 𝕜 := fun i => if h : s ≤ i.val then a ⟨i - s, by have := i.2; omega⟩ else 0
  have hB : ∀ k, A (iB k) = a k := fun k => by
    simp only [A, iB]; rw [dif_pos (by omega)]; congr 1; exact Fin.ext (by simp)
  have hT : ∀ c, A (iT c) = 0 := fun c => by
    simp only [A, iT]; rw [dif_neg (by have := c.2; omega)]
  have hr : ∀ j, (A ᵥ* M) j = ∑ k, a k * M (iB k) j := fun j => by
    simp only [Matrix.vecMul, dotProduct]
    rw [sum_eq_sum_iT_add_sum_iB, Finset.sum_eq_zero fun c _ => by rw [hT, zero_mul], zero_add]
    exact Finset.sum_congr rfl fun k _ => by rw [hB]
  have z : A ᵥ* M = 0 := by
    funext j
    obtain ⟨l, rfl⟩ | ⟨c, rfl⟩ := col_cases j
    · rw [hr]; exact congrFun e l
    · rw [hr]
      have := congrFun (congrArg (fun B => a ᵥ* B) h) c
      simp only [← Matrix.vecMul_vecMul, e, Matrix.zero_vecMul] at this
      exact this
  refine hM (Matrix.exists_vecMul_eq_zero_iff.1 ⟨A, fun h1 => ha ?_, z⟩)
  funext k; rw [← hB, h1]; rfl
theorem z_det (hM : M.det ≠ 0) (hp : (pM M).det ≠ 0) : (zM M).det ≠ 0 := by
  intro h0
  obtain ⟨x, hx, e⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
  let U : Fin (N + s) → 𝕜 := fun j => if h : j.val < N then -(vM M *ᵥ x) ⟨j, h⟩ else x ⟨j - N, by have := j.2; omega⟩
  have hL : ∀ l, U (iL l) = -(vM M *ᵥ x) l := fun l => by
    simp only [U, iL]; rw [dif_pos l.2]
  have hR : ∀ c, U (iR c) = x c := fun c => by
    simp only [U, iR]; rw [dif_neg (by omega)]; congr 1; exact Fin.ext (by simp)
  have hr : ∀ i, (M *ᵥ U) i = -∑ l, M i (iL l) * (vM M *ᵥ x) l + ∑ c, M i (iR c) * x c := fun i => by
    simp only [Matrix.mulVec, dotProduct]
    rw [sum_LR]; simp only [hL, hR, mul_neg, Finset.sum_neg_distrib]
    simp only [Matrix.mulVec, dotProduct]
  have z : M *ᵥ U = 0 := by
    funext i
    rw [hr]
    by_cases h : s ≤ i.val
    · obtain ⟨k, rfl⟩ : ∃ k : Fin N, i = iB k := ⟨⟨i - s, by have := i.2; omega⟩, Fin.ext (by simp [iB]; omega)⟩
      have e1 := congrFun (congrArg (fun B => B *ᵥ x) (pv hp)) k
      simp only [← Matrix.mulVec_mulVec] at e1
      simp only [Matrix.mulVec, dotProduct, pM, bottomRightBlock₃, of_apply] at e1
      simp only [Matrix.mulVec, dotProduct, Pi.zero_apply]
      rw [e1]; simp
    · obtain ⟨a, rfl⟩ : ∃ a : Fin s, i = iT a := ⟨⟨i, by omega⟩, Fin.ext rfl⟩
      have e1 := congrFun e a
      simp only [zM, Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, Pi.sub_apply] at e1
      simp only [Matrix.mulVec, dotProduct, aM, topRightBlock, of_apply, Pi.zero_apply] at e1
      simp only [Matrix.mulVec, dotProduct, Pi.zero_apply]
      rw [← e1]; ring
  refine hM (Matrix.exists_mulVec_eq_zero_iff.1 ⟨U, fun h1 => hx ?_, z⟩)
  funext c; rw [← hR, h1]; rfl
end UnitaryWhittaker.BlockSchurComplement
end
end
section
open Matrix MeasureTheory Filter Topology Set
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryWhittaker.BlockSchurComplement
variable {𝕜 : Type} [RCLike 𝕜] {N s n : ℕ}

def gm (A : Matrix (Fin n) (Fin n) 𝕜) : GL (Fin n) 𝕜 :=
  if h : A.det ≠ 0 then Matrix.GeneralLinearGroup.mkOfDetNeZero A h else 1
theorem gm_val {A : Matrix (Fin n) (Fin n) 𝕜} (h : A.det ≠ 0) : (gm A).val = A := by rw [gm, dif_pos h]; rfl
theorem gl_det (g : GL (Fin n) 𝕜) : g.val.det ≠ 0 := (Matrix.isUnits_det_units g).ne_zero
theorem gm_coe (g : GL (Fin n) 𝕜) : gm g.val = g := Units.ext (gm_val (gl_det g))
theorem gm_mul {A B : Matrix (Fin n) (Fin n) 𝕜} (hA : A.det ≠ 0) (hB : B.det ≠ 0) : gm (A * B) = gm A * gm B :=
  Units.ext (by rw [Units.val_mul, gm_val (by rw [Matrix.det_mul]; exact mul_ne_zero hA hB), gm_val hA, gm_val hB])
theorem inv_cont {X : Type} [TopologicalSpace X] {F : X → Matrix (Fin n) (Fin n) 𝕜} (hF : Continuous F)
    (h : ∀ x, (F x).det ≠ 0) : Continuous fun x => (F x)⁻¹ := by
  have e : (fun x => (F x)⁻¹) = fun x => ((F x).det)⁻¹ • (F x).adjugate := funext fun x => by
    rw [Matrix.inv_def, Ring.inverse_eq_inv']
  rw [e]
  exact (hF.matrix_det.inv₀ h).smul hF.matrix_adjugate
theorem gm_cont {X : Type} [TopologicalSpace X] {F : X → Matrix (Fin n) (Fin n) 𝕜} (hF : Continuous F)
    (h : ∀ x, (F x).det ≠ 0) : Continuous fun x => gm (F x) := by
  refine Units.continuous_iff.2 ⟨?_, ?_⟩
  · have : (Units.val ∘ fun x => gm (F x)) = F := funext fun x => gm_val (h x)
    rw [this]; exact hF
  · have : (fun x => ((gm (F x))⁻¹ : GL (Fin n) 𝕜).val) = fun x => (F x)⁻¹ := funext fun x => by
      rw [Matrix.coe_units_inv, gm_val (h x)]
    exact this ▸ inv_cont hF h

theorem continuous_pM : Continuous fun g : GL (Fin (N + s)) 𝕜 => pM g.val :=
  continuous_matrix fun k l => Units.continuous_val.matrix_elem _ _
theorem continuous_qM : Continuous fun g : GL (Fin (N + s)) 𝕜 => bottomRightBlock₃ g.val :=
  continuous_matrix fun k l => Units.continuous_val.matrix_elem _ _
theorem aM_cont : Continuous fun g : GL (Fin (N + s)) 𝕜 => aM g.val :=
  continuous_matrix fun k l => Units.continuous_val.matrix_elem _ _
theorem continuous_dM : Continuous fun g : GL (Fin (N + s)) 𝕜 => topRightBlock g.val :=
  continuous_matrix fun k l => Units.continuous_val.matrix_elem _ _

def prodF (fs : GL (Fin s) 𝕜 → ℂ) (fN : GL (Fin N) 𝕜 → ℂ) (ρ : Matrix (Fin N) (Fin s) 𝕜 → ℂ)
    (g : GL (Fin (N + s)) 𝕜) : ℂ :=
  if (pM g.val).det ≠ 0 then fs (gm (zM g.val)) * fN (gm (pM g.val)) * ρ (vM g.val) else 0

theorem prodF_cont {fs : GL (Fin s) 𝕜 → ℂ} {fN : GL (Fin N) 𝕜 → ℂ} {ρ : Matrix (Fin N) (Fin s) 𝕜 → ℂ}
    (hs : Continuous fs) (hN : Continuous fN) (hρ : Continuous ρ) (hc : HasCompactSupport ρ) :
    Continuous (prodF fs fN ρ) := by
  let O : Set (GL (Fin (N + s)) 𝕜) := {g | (pM g.val).det ≠ 0}
  have hO : IsOpen O := isOpen_ne_fun continuous_pM.matrix_det continuous_const
  let S : Set (GL (Fin (N + s)) 𝕜) := {g | ∃ V ∈ tsupport ρ, bottomRightBlock₃ g.val = pM g.val * V}
  have hS : IsClosed S := by
    have : CompactSpace (tsupport ρ) := isCompact_iff_compactSpace.1 hc
    let T : Set (tsupport ρ × GL (Fin (N + s)) 𝕜) := {x | bottomRightBlock₃ x.2.val = pM x.2.val * x.1.1}
    have hT : IsClosed T := isClosed_eq (continuous_qM.comp continuous_snd)
      ((continuous_pM.comp continuous_snd).matrix_mul (continuous_subtype_val.comp continuous_fst))
    have e : S = Prod.snd '' T := by
      ext g; constructor
      · rintro ⟨V, hV, e⟩; exact ⟨(⟨V, hV⟩, g), e, rfl⟩
      · rintro ⟨⟨V, g'⟩, e, rfl⟩; exact ⟨V.1, V.2, e⟩
    rw [e]; exact isClosedMap_snd_of_compactSpace _ hT
  have zero : ∀ g, g ∉ S → prodF fs fN ρ g = 0 := fun g hg => by
    rw [prodF]
    split_ifs with h
    · have : ρ (vM g.val) = 0 := by
        by_contra h0
        exact hg ⟨_, subset_tsupport _ h0, (pv h).symm⟩
      rw [this, mul_zero]
    · rfl
  have sub : S ⊆ O := fun g ⟨V, _, e⟩ => p_det (gl_det g) e
  refine continuous_iff_continuousAt.2 fun x => ?_
  by_cases hx : x ∈ O
  · have c1 : ContinuousOn (prodF fs fN ρ) O := by
      rw [continuousOn_iff_continuous_domRestrict]
      have cp : Continuous fun g : O => pM g.1.val := continuous_pM.comp continuous_subtype_val
      have hp : ∀ g : O, (pM g.1.val).det ≠ 0 := fun g => g.2
      have cv : Continuous fun g : O => vM g.1.val := (inv_cont cp hp).matrix_mul (continuous_qM.comp continuous_subtype_val)
      have cz : Continuous fun g : O => zM g.1.val :=
        (continuous_dM.comp continuous_subtype_val).sub ((aM_cont.comp continuous_subtype_val).matrix_mul cv)
      have e : O.domRestrict (prodF fs fN ρ) = fun g : O => fs (gm (zM g.1.val)) * fN (gm (pM g.1.val)) * ρ (vM g.1.val) :=
        funext fun g => if_pos g.2
      rw [e]
      exact ((hs.comp (gm_cont cz fun g => z_det (gl_det _) g.2)).mul (hN.comp (gm_cont cp hp))).mul (hρ.comp cv)
    exact c1.continuousAt (hO.mem_nhds hx)
  · have h1 : ∀ᶠ g in 𝓝 x, g ∈ Sᶜ := hS.isOpen_compl.mem_nhds fun h => hx (sub h)
    have : ∀ᶠ g in 𝓝 x, prodF fs fN ρ g = 0 := h1.mono fun g hg => zero g hg
    exact (continuousAt_const (y := (0 : ℂ))).congr (this.mono fun g h => h.symm)

theorem prodF_left (fs : GL (Fin s) 𝕜 → ℂ) (fN : GL (Fin N) 𝕜 → ℂ) (ρ : Matrix (Fin N) (Fin s) 𝕜 → ℂ)
    (b g : GL (Fin (N + s)) 𝕜) (h : bt b.val = 0) : prodF fs fN ρ (b * g) = if (pM g.val).det ≠ 0 then
      fs (gm (tt b.val) * gm (zM g.val)) * fN (gm (bb b.val) * gm (pM g.val)) * ρ (vM g.val) else 0 := by
  have hb := det_bb_ne_zero b h
  have ht := tt_det b h
  rw [prodF, Units.val_mul, bottomLeftBlock_mul h, Matrix.det_mul]
  by_cases hp : (pM g.val).det ≠ 0
  · rw [if_pos (mul_ne_zero hb hp), if_pos hp, ← bottomLeftBlock_mul h, ← gm_mul hb hp, ← bottomLeftBlock_mul h, schurComplement_mul hb h hp, vM_mul_left_invariant_of_bt_eq_zero hb h hp,
      gm_mul ht (z_det (gl_det g) hp)]
  · rw [if_neg (fun c => hp (right_ne_zero_of_mul c)), if_neg hp]

theorem prod_eq_prod_iT_mul_prod_iB {M : Type} [CommMonoid M] (F : Fin (N + s) → M) : ∏ i, F i = (∏ a, F (iT a)) * ∏ k, F (iB k) := by
  have e := Fin.prod_univ_add (fun i : Fin (s + N) => F (Fin.cast (add_comm s N) i))
  have e2 : ∏ i : Fin (s + N), F (Fin.cast (add_comm s N) i) = ∏ i, F i := Equiv.prod_comp (finCongr (add_comm s N)) F
  rw [← e2, e]
  congr 1
  exact Finset.prod_congr rfl fun k _ => congrArg F (Fin.ext (by simp [iB, add_comm]))

theorem bt_eq_zero_of_blockTriangular {b : GL (Fin (N + s)) 𝕜} (h : b.val.BlockTriangular id) : bt b.val = 0 := by
  ext k a
  exact h (show iT a < iB k by simp only [iT, iB, Fin.lt_def]; have := a.2; omega)
theorem up_tt {b : GL (Fin (N + s)) 𝕜} (h : b.val.BlockTriangular id) : (gm (tt b.val)).val.BlockTriangular id := by
  rw [gm_val (tt_det b (bt_eq_zero_of_blockTriangular h))]
  intro a c hac
  exact h (show iT c < iT a from (hac : c.val < a.val))
theorem blockTriangular_bb {b : GL (Fin (N + s)) 𝕜} (h : b.val.BlockTriangular id) : (gm (bb b.val)).val.BlockTriangular id := by
  rw [gm_val (det_bb_ne_zero b (bt_eq_zero_of_blockTriangular h))]
  intro a c hac
  exact h (show iB c < iB a from Nat.add_lt_add_right (hac : c.val < a.val) s)

theorem borelCharacter_eq_mul_blocks (χ : Fin (N + s) → 𝕜 → ℂ) (χs : Fin s → 𝕜 → ℂ) (χN : Fin N → 𝕜 → ℂ)
    (h1 : ∀ a x, x ≠ 0 → χs a x = χ (iT a) x * (‖x‖ : ℂ) ^ ((Module.finrank ℝ 𝕜 : ℂ) * N / 2))
    (h2 : ∀ k x, x ≠ 0 → χN k x = χ (iB k) x * (‖x‖ : ℂ) ^ (-(Module.finrank ℝ 𝕜 : ℂ) * s / 2))
    {b : GL (Fin (N + s)) 𝕜} (hb : b.val.BlockTriangular id) :
    AutomorphicRepresentationsGL.BadulescuRenardClassification.cB χ b = AutomorphicRepresentationsGL.BadulescuRenardClassification.cB χs (gm (tt b.val)) * AutomorphicRepresentationsGL.BadulescuRenardClassification.cB χN (gm (bb b.val)) := by
  rw [AutomorphicRepresentationsGL.BadulescuRenardClassification.cB, AutomorphicRepresentationsGL.BadulescuRenardClassification.cB, AutomorphicRepresentationsGL.BadulescuRenardClassification.cB, prod_eq_prod_iT_mul_prod_iB]
  congr 1
  · refine Finset.prod_congr rfl fun a _ => ?_
    have e : (gm (tt b.val)).val a a = b.val (iT a) (iT a) := by rw [gm_val (tt_det b (bt_eq_zero_of_blockTriangular hb))]; rfl
    have hx := ArchimedeanWhittakerTheory.JacquetIntegralInjectivity.tri_diag hb (iT a)
    have hn : (‖b.val (iT a) (iT a)‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hx)
    rw [e, h1 _ _ hx, mul_assoc, ← Complex.cpow_add _ _ hn]
    congr 2
    simp only [AutomorphicRepresentationsGL.rhoB, iT]; push_cast; ring
  · refine Finset.prod_congr rfl fun a _ => ?_
    have e : (gm (bb b.val)).val a a = b.val (iB a) (iB a) := by rw [gm_val (det_bb_ne_zero b (bt_eq_zero_of_blockTriangular hb))]; rfl
    have hx := ArchimedeanWhittakerTheory.JacquetIntegralInjectivity.tri_diag hb (iB a)
    have hn : (‖b.val (iB a) (iB a)‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hx)
    rw [e, h2 _ _ hx, mul_assoc, ← Complex.cpow_add _ _ hn]
    congr 2
    simp only [AutomorphicRepresentationsGL.rhoB, iB]; push_cast; ring
end UnitaryWhittaker.BlockSchurComplement
end
end
section
open Matrix MeasureTheory Filter Topology Set
open scoped NNReal
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryWhittaker.BlockSchurComplement
open ArchimedeanWhittakerTheory.Jac
variable {𝕜 : Type} [RCLike 𝕜] {N s : ℕ}

theorem iLL {a b : Fin N} (h : a < b) : (iL a : Fin (N + s)) < iL b := h
theorem iLR (a : Fin N) (c : Fin s) : (iL a : Fin (N + s)) < iR c := by
  show a.val < N + c.val
  have := a.2; omega
theorem iRR {a b : Fin s} (h : a < b) : (iR a : Fin (N + s)) < iR b := Nat.add_lt_add_left h N

def dF (p : (AboveDiagonalIndex₃ N → 𝕜) × (Fin N → Fin s → 𝕜) × (AboveDiagonalIndex₃ s → 𝕜)) (t : AboveDiagonalIndex₃ (N + s)) : 𝕜 :=
  if hb : t.1.2.val < N then p.1 ⟨(⟨t.1.1.val, lt_trans t.2 hb⟩, ⟨t.1.2.val, hb⟩), t.2⟩
  else if ha : t.1.1.val < N then p.2.1 ⟨t.1.1.val, ha⟩ ⟨t.1.2.val - N, by have := t.1.2.2; omega⟩
  else p.2.2 ⟨(⟨t.1.1.val - N, by have := t.1.1.2; omega⟩, ⟨t.1.2.val - N, by have := t.1.2.2; omega⟩),
    show t.1.1.val - N < t.1.2.val - N by have : t.1.1.val < t.1.2.val := t.2; omega⟩
theorem dF_left_left (p) {a b : Fin N} (h : a < b) :
    dF (𝕜 := 𝕜) p ⟨((iL a : Fin (N + s)), iL b), iLL h⟩ = p.1 ⟨(a, b), h⟩ := by
  simp only [dF]; rw [dif_pos (show (iL b : Fin (N + s)).val < N from b.2)]; rfl
theorem dF_left_right (p) (a : Fin N) (c : Fin s) :
    dF (𝕜 := 𝕜) p ⟨(iL a, iR c), iLR a c⟩ = p.2.1 a c := by
  simp only [dF]
  rw [dif_neg (show ¬ (iR c : Fin (N + s)).val < N by simp only [iR]; omega),
    dif_pos (show (iL a : Fin (N + s)).val < N from a.2)]
  exact congrArg (p.2.1 a) (Fin.ext (show N + c.val - N = c.val by omega))
theorem dF_right_right (p) {c d : Fin s} (h : c < d) :
    dF (𝕜 := 𝕜) p ⟨((iR c : Fin (N + s)), iR d), iRR h⟩ = p.2.2 ⟨(c, d), h⟩ := by
  simp only [dF]
  rw [dif_neg (show ¬ (iR d : Fin (N + s)).val < N by simp only [iR]; omega),
    dif_neg (show ¬ (iR c : Fin (N + s)).val < N by simp only [iR]; omega)]
  exact congrArg p.2.2 (Subtype.ext (Prod.ext (Fin.ext (show N + c.val - N = c.val by omega))
    (Fin.ext (show N + d.val - N = d.val by omega))))

def dE : ((AboveDiagonalIndex₃ N → 𝕜) × (Fin N → Fin s → 𝕜) × (AboveDiagonalIndex₃ s → 𝕜)) ≃ₗ[ℝ] (AboveDiagonalIndex₃ (N + s) → 𝕜) where
  toFun := dF
  invFun Y := (fun t => Y ⟨(iL t.1.1, iL t.1.2), iLL t.2⟩, fun a c => Y ⟨(iL a, iR c), iLR a c⟩,
    fun t => Y ⟨(iR t.1.1, iR t.1.2), iRR t.2⟩)
  map_add' p q := funext fun t => by
    simp only [dF, Pi.add_apply, Prod.fst_add, Prod.snd_add]; split_ifs <;> rfl
  map_smul' c p := funext fun t => by
    simp only [dF, Pi.smul_apply, Prod.smul_fst, Prod.smul_snd, RingHom.id_apply]; split_ifs <;> rfl
  left_inv p := Prod.ext (funext fun t => dF_left_left p t.2) (Prod.ext (funext fun a => funext fun c => dF_left_right p a c)
    (funext fun t => dF_right_right p t.2))
  right_inv Y := funext fun t => by
    simp only [dF]
    split_ifs with hb ha
    · exact congrArg Y (Subtype.ext (Prod.ext (Fin.ext rfl) (Fin.ext rfl)))
    · exact congrArg Y (Subtype.ext (Prod.ext (Fin.ext rfl) (Fin.ext (by show N + (t.1.2.val - N) = t.1.2.val; omega))))
    · exact congrArg Y (Subtype.ext (Prod.ext (Fin.ext (by show N + (t.1.1.val - N) = t.1.1.val; omega))
        (Fin.ext (by show N + (t.1.2.val - N) = t.1.2.val; have : t.1.1.val < t.1.2.val := t.2; omega))))
theorem blockEquiv_apply₂ (p) : dE (𝕜 := 𝕜) (N := N) (s := s) p = dF p := rfl

section ent
variable (y : AboveDiagonalIndex₃ N → 𝕜) (T : Matrix (Fin N) (Fin s) 𝕜) (x : AboveDiagonalIndex₃ s → 𝕜)
theorem uG_dF_iL_iL (a b : Fin N) : (uG (dF (y, T, x))).val (iL a) (iL b) = (uG y).val a b := by
  simp only [unitriangularOf_val, Matrix.add_apply, sU]
  have e : (1 : Matrix (Fin (N + s)) (Fin (N + s)) 𝕜) (iL a) (iL b) = (1 : Matrix (Fin N) (Fin N) 𝕜) a b := by
    by_cases h : a = b
    · subst h; simp
    · rw [Matrix.one_apply_ne h, Matrix.one_apply_ne fun c => h (Fin.ext (by simpa [iL] using c))]
  rw [e]; congr 1
  by_cases h : a < b
  · rw [dif_pos (iLL h), dif_pos h, dF_left_left]
  · rw [dif_neg h, dif_neg (show ¬ (iL a : Fin (N + s)) < iL b from h)]
theorem u_LR (a : Fin N) (c : Fin s) : (uG (dF (y, T, x))).val (iL a) (iR c) = T a c := by
  simp only [unitriangularOf_val, Matrix.add_apply, sU]
  rw [dif_pos (iLR a c), dF_left_right, Matrix.one_apply_ne (ne_of_lt (iLR a c)), zero_add]
theorem uG_dF_iR_iL (a : Fin N) (c : Fin s) : (uG (dF (y, T, x))).val (iR c) (iL a) = 0 := by
  simp only [unitriangularOf_val, Matrix.add_apply, sU]
  rw [dif_neg (not_lt.2 (iLR a c).le), Matrix.one_apply_ne (ne_of_gt (iLR a c)), add_zero]
theorem uG_dF_iR_iR (c d : Fin s) : (uG (dF (y, T, x))).val (iR c) (iR d) = (uG x).val c d := by
  simp only [unitriangularOf_val, Matrix.add_apply, sU]
  have e : (1 : Matrix (Fin (N + s)) (Fin (N + s)) 𝕜) (iR c) (iR d) = (1 : Matrix (Fin s) (Fin s) 𝕜) c d := by
    by_cases h : c = d
    · subst h; simp
    · rw [Matrix.one_apply_ne h, Matrix.one_apply_ne fun e => h (Fin.ext (by simpa [iR] using e))]
  rw [e]; congr 1
  by_cases h : c < d
  · rw [dif_pos (iRR h), dif_pos h, dF_right_right]
  · rw [dif_neg h, dif_neg (show ¬ (iR c : Fin (N + s)) < iR d from fun e => h (Nat.lt_of_add_lt_add_left e))]

theorem J_mul {m : ℕ} (M : Matrix (Fin m) (Fin m) 𝕜) (i j) : ((SymplecticTransfer.Jn m 𝕜).val * M) i j = M i.rev j := by
  rw [Matrix.mul_apply, Finset.sum_eq_single i.rev]
  · rw [SymplecticTransfer.Jn_val, if_pos rfl, one_mul]
  · intro b _ hb; rw [SymplecticTransfer.Jn_val, if_neg hb, zero_mul]
  · simp
theorem rev_B (k : Fin N) : (iB k : Fin (N + s)).rev = iL k.rev := by
  apply Fin.ext; simp only [Fin.val_rev, iB, iL]; have := k.2; omega
theorem rev_T (a : Fin s) : (iT a : Fin (N + s)).rev = iR a.rev := by
  apply Fin.ext; simp only [Fin.val_rev, iT, iR]; have := a.2; omega
def AntidiagonalMulUnipotent (y : AboveDiagonalIndex₃ N → 𝕜) (T : Matrix (Fin N) (Fin s) 𝕜) (x : AboveDiagonalIndex₃ s → 𝕜) : Matrix (Fin (N + s)) (Fin (N + s)) 𝕜 :=
  (SymplecticTransfer.Jn (N + s) 𝕜).val * (uG (dF (y, T, x))).val
theorem pM_antidiagonalMulUnipotent : pM (AntidiagonalMulUnipotent y T x) = (SymplecticTransfer.Jn N 𝕜).val * (uG y).val := by
  ext k l; simp only [pM, AntidiagonalMulUnipotent, of_apply, J_mul, rev_B, uG_dF_iL_iL]
theorem qM_antidiagonalMulUnipotent : bottomRightBlock₃ (AntidiagonalMulUnipotent y T x) = (SymplecticTransfer.Jn N 𝕜).val * T := by
  ext k l
  simp only [bottomRightBlock₃, AntidiagonalMulUnipotent, of_apply, J_mul, rev_B, u_LR]
  rw [Matrix.mul_apply, Finset.sum_eq_single k.rev]
  · rw [SymplecticTransfer.Jn_val, if_pos rfl, one_mul]
  · intro b _ hb; rw [SymplecticTransfer.Jn_val, if_neg hb, zero_mul]
  · simp
theorem aM_antidiagonalMulUnipotent : aM (AntidiagonalMulUnipotent y T x) = 0 := by
  ext k l; simp only [aM, AntidiagonalMulUnipotent, of_apply, J_mul, rev_T, uG_dF_iR_iL]; rfl
theorem dM_antidiagonalMulUnipotent : topRightBlock (AntidiagonalMulUnipotent y T x) = (SymplecticTransfer.Jn s 𝕜).val * (uG x).val := by
  ext k l; simp only [topRightBlock, AntidiagonalMulUnipotent, of_apply, J_mul, rev_T, uG_dF_iR_iR]
theorem det_pM_antidiagonalMulUnipotent_ne_zero : (pM (AntidiagonalMulUnipotent y T x)).det ≠ 0 := by
  rw [pM_antidiagonalMulUnipotent, ← Units.val_mul]; exact gl_det _
theorem vM_antidiagonalMulUnipotent : vM (AntidiagonalMulUnipotent y T x) = (uG y)⁻¹.val * T := by
  rw [vM, pM_antidiagonalMulUnipotent, qM_antidiagonalMulUnipotent, Matrix.mul_inv_rev, Matrix.mul_assoc, ← Matrix.mul_assoc _ _ T,
    ← Matrix.coe_units_inv (SymplecticTransfer.Jn N 𝕜), ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mul,
    Matrix.coe_units_inv]
theorem zM_antidiagonalMulUnipotent : zM (AntidiagonalMulUnipotent y T x) = (SymplecticTransfer.Jn s 𝕜).val * (uG x).val := by
  rw [zM, aM_antidiagonalMulUnipotent, dM_antidiagonalMulUnipotent, Matrix.zero_mul, sub_zero]
end ent

def br (T : Matrix (Fin N) (Fin s) 𝕜) : 𝕜 := if h : 0 < N ∧ 0 < s then T ⟨N - 1, by omega⟩ ⟨0, h.2⟩ else 0
theorem continuous_br : Continuous (br : Matrix (Fin N) (Fin s) 𝕜 → 𝕜) := by
  unfold br
  split_ifs with h
  · exact continuous_id.matrix_elem _ _
  · exact continuous_const
theorem br_unipotent_mul₂ {u : GL (Fin N) 𝕜} (h : SymplecticTransfer.UniT u) (T : Matrix (Fin N) (Fin s) 𝕜) : br (u.val * T) = br T := by
  unfold br
  split_ifs with h0
  · rw [Matrix.mul_apply, Finset.sum_eq_single (⟨N - 1, by omega⟩ : Fin N)]
    · rw [h _ _ le_rfl, Matrix.one_apply_eq, one_mul]
    · intro b _ hb
      rw [h _ _ (show b.val ≤ N - 1 by have := b.2; omega), Matrix.one_apply_ne hb.symm, zero_mul]
    · simp
  · rfl
theorem sup_split (y : AboveDiagonalIndex₃ N → 𝕜) (T : Matrix (Fin N) (Fin s) 𝕜) (x : AboveDiagonalIndex₃ s → 𝕜) :
    SymplecticTransfer.supA (uG (dF (y, T, x))).val = SymplecticTransfer.supA (uG y).val + br T + SymplecticTransfer.supA (uG x).val := by
  simp only [LocalHarmonicAnalysis.MirabolicRankinSelberg.superdiagonalSum_eq_sum]
  rw [sum_LR]
  congr 1
  · have key : ∀ l : Fin N, (if h : (iL l : Fin (N + s)).val + 1 < N + s then
        (uG (dF (y, T, x))).val (iL l) ⟨(iL l : Fin (N + s)).val + 1, h⟩ else 0) =
        (if h : l.val + 1 < N then (uG y).val l ⟨l.val + 1, h⟩ else 0) +
        (if h : l.val + 1 = N ∧ 0 < s then T l ⟨0, h.2⟩ else 0) := fun l => by
      by_cases h1 : l.val + 1 < N
      · rw [dif_pos (show (iL l : Fin (N + s)).val + 1 < N + s by show l.val + 1 < N + s; omega), dif_pos h1,
          dif_neg (by omega), add_zero]
        exact uG_dF_iL_iL y T x l ⟨l.val + 1, h1⟩
      · by_cases h2 : 0 < s
        · have e : l.val + 1 = N := by have := l.2; omega
          rw [dif_pos (show (iL l : Fin (N + s)).val + 1 < N + s by show l.val + 1 < N + s; omega), dif_neg h1,
            dif_pos ⟨e, h2⟩, zero_add,
            show (⟨(iL l : Fin (N + s)).val + 1, by show l.val + 1 < N + s; omega⟩ : Fin (N + s)) = iR ⟨0, h2⟩ from
              Fin.ext (show l.val + 1 = N + 0 by omega), u_LR]
        · rw [dif_neg (show ¬ (iL l : Fin (N + s)).val + 1 < N + s by show ¬ l.val + 1 < N + s; omega), dif_neg h1,
            dif_neg (by omega), add_zero]
    simp only [key]
    rw [Finset.sum_add_distrib]
    congr 1
    unfold br
    split_ifs with h
    · rw [Finset.sum_eq_single (⟨N - 1, by omega⟩ : Fin N)]
      · rw [dif_pos ⟨by show N - 1 + 1 = N; omega, h.2⟩]
      · intro b _ hb
        rw [dif_neg fun c => hb (Fin.ext (show b.val = N - 1 by omega))]
      · simp
    · exact Finset.sum_eq_zero fun l _ => dif_neg fun c => h ⟨by have := l.2; omega, c.2⟩
  · refine Finset.sum_congr rfl fun c _ => ?_
    by_cases h : c.val + 1 < s
    · rw [dif_pos h, dif_pos (show (iR c : Fin (N + s)).val + 1 < N + s by simp only [iR]; omega)]
      rw [← uG_dF_iR_iR y T x]; rfl
    · rw [dif_neg h, dif_neg (show ¬ (iR c : Fin (N + s)).val + 1 < N + s by simp only [iR]; omega)]
end UnitaryWhittaker.BlockSchurComplement
end
end
section
open Matrix MeasureTheory Filter Topology Set
open scoped NNReal
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryWhittaker.BlockSchurComplement
open ArchimedeanWhittakerTheory.Jac
variable {𝕜 : Type} [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] [SecondCountableTopology 𝕜] {N s m : ℕ}

def eT (x : 𝕜) : ℂ := (Circle.exp (2 * Real.pi * ((Module.finrank ℝ 𝕜 : ℝ) * RCLike.re x)) : ℂ)
theorem eT_add (x y : 𝕜) : eT (x + y) = eT x * eT y := by
  simp only [eT, map_add, mul_add, Circle.exp_add, Circle.coe_mul]
theorem eT_zero : eT (0 : 𝕜) = 1 := by simp [eT]
theorem eT_cont : Continuous (eT : 𝕜 → ℂ) := by
  have e : (eT : 𝕜 → ℂ) = fun x => Complex.exp (((2 * Real.pi * ((Module.finrank ℝ 𝕜 : ℝ) * RCLike.re x) : ℝ) : ℂ) * Complex.I) :=
    funext fun x => Circle.coe_exp _
  rw [e]
  exact Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp (continuous_const.mul (continuous_const.mul RCLike.continuous_re))).mul continuous_const)
theorem eT_neg (x : 𝕜) : eT (-x) * eT x = 1 := by rw [← eT_add, neg_add_cancel, eT_zero]

def JacquetIntegralAtOne (μ : Measure (AboveDiagonalIndex₃ m → 𝕜)) (f : GL (Fin m) 𝕜 → ℂ) : ℂ :=
  ∫ y, f (SymplecticTransfer.Jn m 𝕜 * uG y) * eT (SymplecticTransfer.supA (uG y).val) ∂μ
structure IsNonvanishingJacquetSection (χ : Fin m → 𝕜 → ℂ) (f : GL (Fin m) 𝕜 → ℂ) : Prop where
  cont : Continuous f
  eqv : ∀ b g, b.val.BlockTriangular id → f (b * g) = AutomorphicRepresentationsGL.BadulescuRenardClassification.cB χ b * f g
  nz : ∀ μ : Measure (AboveDiagonalIndex₃ m → 𝕜), μ.IsAddHaarMeasure → JacquetIntegralAtOne μ f ≠ 0

def matrixTentBump (T : Fin N → Fin s → 𝕜) : ℝ := max 0 (1 - ‖T‖)
theorem continuous_matrixTentBump : Continuous (matrixTentBump : (Fin N → Fin s → 𝕜) → ℝ) := continuous_const.max (continuous_const.sub continuous_norm)
theorem hasCompactSupport_matrixTentBump : HasCompactSupport (matrixTentBump : (Fin N → Fin s → 𝕜) → ℝ) :=
  HasCompactSupport.intro (isCompact_closedBall (0 : Fin N → Fin s → 𝕜) 1) fun T hT => by
    have : 1 < ‖T‖ := by simpa using hT
    exact max_eq_left (by linarith)
def twistedMatrixBump (V : Matrix (Fin N) (Fin s) 𝕜) : ℂ := (matrixTentBump V : ℝ) * eT (-br V)
theorem continuous_twistedMatrixBump : Continuous (twistedMatrixBump : Matrix (Fin N) (Fin s) 𝕜 → ℂ) :=
  (Complex.continuous_ofReal.comp continuous_matrixTentBump).mul (eT_cont.comp continuous_br.neg)
theorem hasCompactSupport_twistedMatrixBump : HasCompactSupport (twistedMatrixBump : Matrix (Fin N) (Fin s) 𝕜 → ℂ) :=
  HasCompactSupport.mul_right (f := fun V : Matrix (Fin N) (Fin s) 𝕜 => ((matrixTentBump V : ℝ) : ℂ))
    (HasCompactSupport.comp_left (g := Complex.ofReal) (hasCompactSupport_matrixTentBump (𝕜 := 𝕜) (N := N) (s := s)) (by simp))

def matrixMulLeftRealLinear (A : Matrix (Fin N) (Fin N) 𝕜) : (Fin N → Fin s → 𝕜) →ₗ[ℝ] (Fin N → Fin s → 𝕜) where
  toFun T := A * Matrix.of T
  map_add' S T := Matrix.mul_add A (Matrix.of S) (Matrix.of T)
  map_smul' c T := by
    show A * (c • Matrix.of T) = c • (A * Matrix.of T)
    ext i j
    simp only [Matrix.mul_apply, Matrix.smul_apply, Finset.smul_sum, mul_smul_comm]
theorem matrixMulLeftRealLinear_apply (A : Matrix (Fin N) (Fin N) 𝕜) (T) : matrixMulLeftRealLinear (s := s) A T = A * Matrix.of T := rfl
theorem matrixMulLeftRealLinear_pow (Z : Matrix (Fin N) (Fin N) 𝕜) (k : ℕ) : matrixMulLeftRealLinear (s := s) Z ^ k = matrixMulLeftRealLinear (Z ^ k) := by
  induction k with
  | zero => rw [pow_zero, pow_zero]; exact LinearMap.ext fun T => (Matrix.one_mul (Matrix.of T)).symm
  | succ k ih =>
    rw [pow_succ, ih, pow_succ]
    exact LinearMap.ext fun T => (Matrix.mul_assoc (Z ^ k) Z (Matrix.of T)).symm
theorem isNilpotent_matrixMulLeftRealLinear (y : AboveDiagonalIndex₃ N → 𝕜) : IsNilpotent (matrixMulLeftRealLinear (s := s) (uG y).val - 1) := by
  refine ⟨N, ?_⟩
  have e : matrixMulLeftRealLinear (s := s) (uG y).val - 1 = matrixMulLeftRealLinear (sU y) := LinearMap.ext fun T => by
    show ((1 + sU y) * Matrix.of T : Matrix _ _ _) - Matrix.of T = sU y * Matrix.of T
    rw [Matrix.add_mul, Matrix.one_mul]; abel
  rw [e, matrixMulLeftRealLinear_pow, st_nil (St_sU y)]
  exact LinearMap.ext fun T => Matrix.zero_mul (Matrix.of T)
def sk : ((AboveDiagonalIndex₃ N → 𝕜) × (Fin N → Fin s → 𝕜) × (AboveDiagonalIndex₃ s → 𝕜)) ≃ₜ ((AboveDiagonalIndex₃ N → 𝕜) × (Fin N → Fin s → 𝕜) × (AboveDiagonalIndex₃ s → 𝕜)) where
  toFun p := (p.1, matrixMulLeftRealLinear (uG p.1).val p.2.1, p.2.2)
  invFun p := (p.1, matrixMulLeftRealLinear (uG p.1)⁻¹.val p.2.1, p.2.2)
  left_inv p := Prod.ext rfl (Prod.ext (by
    show (uG p.1)⁻¹.val * ((uG p.1).val * Matrix.of p.2.1) = Matrix.of p.2.1
    rw [← Matrix.mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mul]) rfl)
  right_inv p := Prod.ext rfl (Prod.ext (by
    show (uG p.1).val * ((uG p.1)⁻¹.val * Matrix.of p.2.1) = Matrix.of p.2.1
    rw [← Matrix.mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.one_mul]) rfl)
  continuous_toFun := continuous_fst.prodMk ((Continuous.matrix_mul (Units.continuous_val.comp (continuous_unitriangularOf.comp continuous_fst))
    (continuous_fst.comp continuous_snd)).prodMk (continuous_snd.comp continuous_snd))
  continuous_invFun := continuous_fst.prodMk ((Continuous.matrix_mul (Units.continuous_val.comp (continuous_unitriangularOf.comp continuous_fst).inv)
    (continuous_fst.comp continuous_snd)).prodMk (continuous_snd.comp continuous_snd))
instance tB : BorelSpace ((Fin N → Fin s → 𝕜) × (AboveDiagonalIndex₃ s → 𝕜)) := Prod.borelSpace
instance tB3 : BorelSpace ((AboveDiagonalIndex₃ N → 𝕜) × (Fin N → Fin s → 𝕜) × (AboveDiagonalIndex₃ s → 𝕜)) := Prod.borelSpace
section meas
variable (μ1 : Measure (AboveDiagonalIndex₃ N → 𝕜)) (μ2 : Measure (Fin N → Fin s → 𝕜)) (μ3 : Measure (AboveDiagonalIndex₃ s → 𝕜))
  [μ1.IsAddHaarMeasure] [μ2.IsAddHaarMeasure] [μ3.IsAddHaarMeasure]
theorem sk_mp : MeasurePreserving (sk (𝕜 := 𝕜) (N := N) (s := s)) (μ1.prod (μ2.prod μ3)) (μ1.prod (μ2.prod μ3)) :=
  (MeasurePreserving.id μ1).skew_product (g := fun y (p : (Fin N → Fin s → 𝕜) × (AboveDiagonalIndex₃ s → 𝕜)) => (matrixMulLeftRealLinear (uG y).val p.1, p.2))
    (continuous_snd.comp (sk (𝕜 := 𝕜) (N := N) (s := s)).continuous).measurable
    (ae_of_all _ fun y => ((unip_mp μ2 (matrixMulLeftRealLinear (uG y).val) (isNilpotent_matrixMulLeftRealLinear y)).prod (MeasurePreserving.id μ3)).map_eq)
theorem addHaarMeasure_eq_smul_map_dE_prod (μ : Measure (AboveDiagonalIndex₃ (N + s) → 𝕜)) [μ.IsAddHaarMeasure] :
    ∃ c : ℝ≥0, c ≠ 0 ∧ μ = c • (μ1.prod (μ2.prod μ3)).map (dE (𝕜 := 𝕜) (N := N) (s := s)) := by
  have h23 : (μ2.prod μ3).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
  have hP : (μ1.prod (μ2.prod μ3)).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
  let M : Measure (AboveDiagonalIndex₃ (N + s) → 𝕜) := (μ1.prod (μ2.prod μ3)).map (dE (𝕜 := 𝕜) (N := N) (s := s))
  have : M.IsAddHaarMeasure := AddEquiv.isAddHaarMeasure_map _ (dE (𝕜 := 𝕜) (N := N) (s := s)).toAddEquiv
    (dE (𝕜 := 𝕜) (N := N) (s := s)).toContinuousLinearEquiv.continuous
    (dE (𝕜 := 𝕜) (N := N) (s := s)).toContinuousLinearEquiv.symm.continuous
  have e := Measure.isAddLeftInvariant_eq_smul μ M
  refine ⟨_, fun h0 => ?_, e⟩
  rw [h0, zero_smul] at e
  have := isOpen_univ.measure_pos μ (univ_nonempty (α := AboveDiagonalIndex₃ (N + s) → 𝕜))
  simp [e] at this
end meas
end UnitaryWhittaker.BlockSchurComplement
end
end
section
open Matrix MeasureTheory Filter Topology Set
open scoped NNReal
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryWhittaker.BlockSchurComplement
open ArchimedeanWhittakerTheory.Jac
variable {𝕜 : Type} [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] [SecondCountableTopology 𝕜] {N s m : ℕ}

theorem prodF_Jn_mul_uG_dF (fs : GL (Fin s) 𝕜 → ℂ) (fN : GL (Fin N) 𝕜 → ℂ) (y : AboveDiagonalIndex₃ N → 𝕜) (T : Matrix (Fin N) (Fin s) 𝕜) (x : AboveDiagonalIndex₃ s → 𝕜) :
    prodF fs fN twistedMatrixBump (SymplecticTransfer.Jn (N + s) 𝕜 * uG (dF (y, T, x))) =
      fs (SymplecticTransfer.Jn s 𝕜 * uG x) * fN (SymplecticTransfer.Jn N 𝕜 * uG y) * twistedMatrixBump ((uG y)⁻¹.val * T) := by
  have e : (SymplecticTransfer.Jn (N + s) 𝕜 * uG (dF (y, T, x))).val = AntidiagonalMulUnipotent y T x := rfl
  rw [prodF, e, if_pos (det_pM_antidiagonalMulUnipotent_ne_zero y T x), zM_antidiagonalMulUnipotent, pM_antidiagonalMulUnipotent, vM_antidiagonalMulUnipotent, ← Units.val_mul, ← Units.val_mul, gm_coe, gm_coe]
theorem jacquet_integrand_dF_eq_mul (fs : GL (Fin s) 𝕜 → ℂ) (fN : GL (Fin N) 𝕜 → ℂ) (y : AboveDiagonalIndex₃ N → 𝕜) (T : Matrix (Fin N) (Fin s) 𝕜) (x : AboveDiagonalIndex₃ s → 𝕜) :
    prodF fs fN twistedMatrixBump (SymplecticTransfer.Jn (N + s) 𝕜 * uG (dF (y, T, x))) * eT (SymplecticTransfer.supA (uG (dF (y, T, x))).val) =
      (fN (SymplecticTransfer.Jn N 𝕜 * uG y) * eT (SymplecticTransfer.supA (uG y).val)) * (((matrixTentBump ((uG y)⁻¹.val * T) : ℝ) : ℂ) *
        (fs (SymplecticTransfer.Jn s 𝕜 * uG x) * eT (SymplecticTransfer.supA (uG x).val))) := by
  have hb : br T = br ((uG y)⁻¹.val * T) := by
    rw [← br_unipotent_mul₂ (unitriangularOf_unipotent y) ((uG y)⁻¹.val * T), ← Matrix.mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one,
      Matrix.one_mul]
  have hX := eT_neg (br T)
  rw [prodF_Jn_mul_uG_dF, sup_split, eT_add, eT_add, twistedMatrixBump, ← hb]
  linear_combination (fs (SymplecticTransfer.Jn s 𝕜 * uG x) * fN (SymplecticTransfer.Jn N 𝕜 * uG y) * ((matrixTentBump ((uG y)⁻¹.val * T) : ℝ) : ℂ) *
    eT (SymplecticTransfer.supA (uG y).val) * eT (SymplecticTransfer.supA (uG x).val)) * hX

theorem bump_int (μ : Measure (Fin N → Fin s → 𝕜)) [μ.IsAddHaarMeasure] : ∫ T, ((matrixTentBump T : ℝ) : ℂ) ∂μ ≠ 0 := by
  rw [integral_complex_ofReal]
  have : 0 < ∫ T, matrixTentBump T ∂μ := continuous_matrixTentBump.integral_pos_of_hasCompactSupport_nonneg_nonzero hasCompactSupport_matrixTentBump
    (fun T => le_max_left _ _) (x := 0) (by simp [matrixTentBump])
  exact Complex.ofReal_ne_zero.2 this.ne'

theorem exists_Iw_prodF_eq_const_mul_prod (fs : GL (Fin s) 𝕜 → ℂ) (fN : GL (Fin N) 𝕜 → ℂ) (μ : Measure (AboveDiagonalIndex₃ (N + s) → 𝕜)) [μ.IsAddHaarMeasure]
    (μ1 : Measure (AboveDiagonalIndex₃ N → 𝕜)) (μ2 : Measure (Fin N → Fin s → 𝕜)) (μ3 : Measure (AboveDiagonalIndex₃ s → 𝕜))
    [μ1.IsAddHaarMeasure] [μ2.IsAddHaarMeasure] [μ3.IsAddHaarMeasure] :
    ∃ c : ℝ≥0, c ≠ 0 ∧ JacquetIntegralAtOne μ (prodF fs fN twistedMatrixBump) = (c : ℂ) * (JacquetIntegralAtOne μ1 fN * ((∫ T, ((matrixTentBump T : ℝ) : ℂ) ∂μ2) * JacquetIntegralAtOne μ3 fs)) := by
  obtain ⟨c, hc, e⟩ := addHaarMeasure_eq_smul_map_dE_prod μ1 μ2 μ3 μ
  refine ⟨c, hc, ?_⟩
  have emb : MeasurableEmbedding (dE (𝕜 := 𝕜) (N := N) (s := s)) :=
    (dE (𝕜 := 𝕜) (N := N) (s := s)).toContinuousLinearEquiv.toHomeomorph.measurableEmbedding
  have h3 : ∀ p : (AboveDiagonalIndex₃ N → 𝕜) × (Fin N → Fin s → 𝕜) × (AboveDiagonalIndex₃ s → 𝕜),
      prodF fs fN twistedMatrixBump (SymplecticTransfer.Jn (N + s) 𝕜 * uG (dE (sk p))) * eT (SymplecticTransfer.supA (uG (dE (sk p))).val) =
      (fN (SymplecticTransfer.Jn N 𝕜 * uG p.1) * eT (SymplecticTransfer.supA (uG p.1).val)) * (((matrixTentBump p.2.1 : ℝ) : ℂ) *
        (fs (SymplecticTransfer.Jn s 𝕜 * uG p.2.2) * eT (SymplecticTransfer.supA (uG p.2.2).val))) := fun p => by
    have e1 : (uG p.1)⁻¹.val * ((uG p.1).val * Matrix.of p.2.1) = Matrix.of p.2.1 := by
      rw [← Matrix.mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mul]
    have := jacquet_integrand_dF_eq_mul fs fN p.1 ((uG p.1).val * Matrix.of p.2.1) p.2.2
    rw [e1] at this
    exact this
  rw [JacquetIntegralAtOne, e, integral_smul_nnreal_measure, emb.integral_map,
    ← (sk_mp μ1 μ2 μ3).integral_comp (sk (𝕜 := 𝕜) (N := N) (s := s)).measurableEmbedding]
  simp only [h3]
  have a1 := integral_prod_mul (μ := μ1) (ν := μ2.prod μ3) (fun y => fN (SymplecticTransfer.Jn N 𝕜 * uG y) * eT (SymplecticTransfer.supA (uG y).val))
    (fun q : (Fin N → Fin s → 𝕜) × (AboveDiagonalIndex₃ s → 𝕜) => ((matrixTentBump q.1 : ℝ) : ℂ) * (fs (SymplecticTransfer.Jn s 𝕜 * uG q.2) * eT (SymplecticTransfer.supA (uG q.2).val)))
  have a2 := integral_prod_mul (μ := μ2) (ν := μ3) (fun T : Fin N → Fin s → 𝕜 => ((matrixTentBump T : ℝ) : ℂ))
    (fun x => fs (SymplecticTransfer.Jn s 𝕜 * uG x) * eT (SymplecticTransfer.supA (uG x).val))
  rw [a1, a2]
  rfl

theorem isNonvanishingJacquetSection_prodF {χ : Fin (N + s) → 𝕜 → ℂ} {χs : Fin s → 𝕜 → ℂ} {χN : Fin N → 𝕜 → ℂ} {fs fN}
    (h1 : ∀ a x, x ≠ 0 → χs a x = χ (iT a) x * (‖x‖ : ℂ) ^ ((Module.finrank ℝ 𝕜 : ℂ) * N / 2))
    (h2 : ∀ k x, x ≠ 0 → χN k x = χ (iB k) x * (‖x‖ : ℂ) ^ (-(Module.finrank ℝ 𝕜 : ℂ) * s / 2))
    (Ws : IsNonvanishingJacquetSection χs fs) (WN : IsNonvanishingJacquetSection χN fN) : IsNonvanishingJacquetSection χ (prodF fs fN twistedMatrixBump) where
  cont := prodF_cont Ws.cont WN.cont continuous_twistedMatrixBump hasCompactSupport_twistedMatrixBump
  eqv b g hb := by
    rw [prodF_left _ _ _ b g (bt_eq_zero_of_blockTriangular hb), borelCharacter_eq_mul_blocks χ χs χN h1 h2 hb, prodF]
    by_cases hp : (pM g.val).det ≠ 0
    · rw [if_pos hp, if_pos hp, Ws.eqv _ _ (up_tt hb), WN.eqv _ _ (blockTriangular_bb hb)]; ring
    · rw [if_neg hp, if_neg hp, mul_zero]
  nz μ hμ := by
    obtain ⟨c, hc, e⟩ := exists_Iw_prodF_eq_const_mul_prod fs fN μ (Measure.addHaar : Measure (AboveDiagonalIndex₃ N → 𝕜)) (Measure.addHaar : Measure (Fin N → Fin s → 𝕜))
      (Measure.addHaar : Measure (AboveDiagonalIndex₃ s → 𝕜))
    rw [e]
    exact mul_ne_zero (by exact_mod_cast hc) (mul_ne_zero (WN.nz _ inferInstance) (mul_ne_zero (bump_int _) (Ws.nz _ inferInstance)))

def IsQuasicharacter (c : 𝕜 → ℂ) : Prop := ContinuousOn c {x | x ≠ 0} ∧ (∀ x y, x ≠ 0 → y ≠ 0 → c (x * y) = c x * c y) ∧ c 1 = 1
theorem IsQuasicharacter.tw {c : 𝕜 → ℂ} (h : IsQuasicharacter c) (t : ℂ) : IsQuasicharacter fun x => c x * (‖x‖ : ℂ) ^ t := by
  refine ⟨h.1.mul ?_, fun x y hx hy => ?_, ?_⟩
  · refine ContinuousOn.cpow_const (Complex.continuous_ofReal.comp continuous_norm).continuousOn fun x hx => ?_
    exact Or.inl (by simpa using norm_pos_iff.2 hx)
  · beta_reduce
    rw [h.2.1 x y hx hy, norm_mul, Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg (norm_nonneg _) (norm_nonneg _)]
    ring
  · simp [h.2.2]

theorem Iw_ne_zero_of_apply_Jn_ne_zero (hm : IsEmpty (AboveDiagonalIndex₃ m)) (f : GL (Fin m) 𝕜 → ℂ) (μ : Measure (AboveDiagonalIndex₃ m → 𝕜)) [μ.IsAddHaarMeasure]
    (h : f (SymplecticTransfer.Jn m 𝕜) ≠ 0) (h2 : SymplecticTransfer.supA (1 : Matrix (Fin m) (Fin m) 𝕜) = 0) : JacquetIntegralAtOne μ f ≠ 0 := by
  have e1 : ∀ y : AboveDiagonalIndex₃ m → 𝕜, uG y = 1 := fun y => Units.ext (by
    rw [unitriangularOf_val]
    have : sU y = 0 := by
      ext a b
      simp only [sU]
      split_ifs with c
      · exact (hm.false ⟨(a, b), c⟩).elim
      · rfl
    rw [this, add_zero]; rfl)
  have e2 : JacquetIntegralAtOne μ f = (μ.real univ : ℂ) * f (SymplecticTransfer.Jn m 𝕜) := by
    simp only [JacquetIntegralAtOne, e1, mul_one, Units.val_one, h2, eT_zero]
    rw [integral_const]; simp
  rw [e2]
  have : Subsingleton (AboveDiagonalIndex₃ m → 𝕜) := inferInstance
  have hf : μ univ ≠ ⊤ := (isCompact_univ (X := AboveDiagonalIndex₃ m → 𝕜)).measure_lt_top.ne
  have hp : μ univ ≠ 0 := (isOpen_univ.measure_pos μ (univ_nonempty (α := AboveDiagonalIndex₃ m → 𝕜))).ne'
  exact mul_ne_zero (Complex.ofReal_ne_zero.2 (ENNReal.toReal_ne_zero.2 ⟨hp, hf⟩)) h

theorem wit_rank_zero_const_one (χ : Fin 0 → 𝕜 → ℂ) : IsNonvanishingJacquetSection χ fun _ => 1 where
  cont := continuous_const
  eqv b g hb := by simp [AutomorphicRepresentationsGL.BadulescuRenardClassification.cB]
  nz μ hμ := Iw_ne_zero_of_apply_Jn_ne_zero ⟨fun t => t.1.1.elim0⟩ _ μ one_ne_zero (by simp)
theorem witness_rank_one {χ : Fin 1 → 𝕜 → ℂ} (h : IsQuasicharacter (χ 0)) : IsNonvanishingJacquetSection χ fun g => χ 0 (g.val 0 0) where
  cont := by
    have h0 : ∀ g : GL (Fin 1) 𝕜, g.val 0 0 ≠ 0 := fun g c => by
      have := gl_det g
      rw [Matrix.det_fin_one] at this; exact this c
    exact h.1.comp_continuous (Units.continuous_val.matrix_elem 0 0) h0
  eqv b g hb := by
    have h0 : ∀ g : GL (Fin 1) 𝕜, g.val 0 0 ≠ 0 := fun g c => by
      have := gl_det g
      rw [Matrix.det_fin_one] at this; exact this c
    simp only [AutomorphicRepresentationsGL.BadulescuRenardClassification.cB, Units.val_mul, Matrix.mul_apply, Finset.univ_unique, Finset.sum_singleton, Finset.prod_singleton,
      Fin.default_eq_zero, AutomorphicRepresentationsGL.rhoB]
    rw [h.2.1 _ _ (h0 b) (h0 g)]
    simp
  nz μ hμ := Iw_ne_zero_of_apply_Jn_ne_zero ⟨fun t => absurd t.2 (by simp [Subsingleton.elim t.1.1 t.1.2])⟩ _ μ (by
    have : (SymplecticTransfer.Jn 1 𝕜).val 0 0 = 1 := by rw [SymplecticTransfer.Jn_val]; simp
    rw [this, h.2.2]; exact one_ne_zero) (by simp)

theorem exists_isNonvanishingJacquetSection (m : ℕ) : ∀ χ : Fin m → 𝕜 → ℂ, (∀ i, IsQuasicharacter (χ i)) → ∃ f, IsNonvanishingJacquetSection χ f := by
  induction m with
  | zero => exact fun χ _ => ⟨_, wit_rank_zero_const_one χ⟩
  | succ N ih =>
    intro χ h
    obtain ⟨fN, hN⟩ := ih (fun k x => χ (iB (s := 1) k) x * (‖x‖ : ℂ) ^ (-(Module.finrank ℝ 𝕜 : ℂ) * (1 : ℕ) / 2))
      fun k => (h _).tw _
    let χs : Fin 1 → 𝕜 → ℂ := fun a x => χ (iT (N := N) a) x * (‖x‖ : ℂ) ^ ((Module.finrank ℝ 𝕜 : ℂ) * N / 2)
    exact ⟨_, isNonvanishingJacquetSection_prodF (s := 1) (χs := χs) (fun _ _ _ => rfl) (fun _ _ _ => rfl) (witness_rank_one ((h _).tw _)) hN⟩
end UnitaryWhittaker.BlockSchurComplement
end
end
section
open Matrix MeasureTheory Filter Topology Set
open scoped Real
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryWhittaker.BlockSchurComplement
open Complex in
theorem integral_inv_pow_mode_eq_zero {P Q : ℂ} (h : ‖P‖ < ‖Q‖) (n : ℕ) (p : ℤ) (hp : p < n) :
    ∫ θ in (0 : ℝ)..2 * π, ((P * exp (θ * I) + Q * exp (-(θ * I))) ^ n)⁻¹ * exp (-(p * θ * I)) = 0 := by
  obtain ⟨b, hb⟩ : ∃ b : ℕ, (n : ℤ) - p = b + 1 := ⟨((n : ℤ) - p - 1).toNat, by omega⟩
  let G : ℂ → ℂ := fun z => z ^ b * ((Q + P * z ^ 2) ^ n)⁻¹
  have hne : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, Q + P * z ^ 2 ≠ 0 := fun z hz e => by
    have h1 : ‖z‖ ≤ 1 := by simpa using hz
    have h2 : ‖Q‖ = ‖P * z ^ 2‖ := by rw [eq_neg_of_add_eq_zero_left e, norm_neg]
    have h3 : ‖P * z ^ 2‖ ≤ ‖P‖ := by
      rw [norm_mul, norm_pow]
      exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) h1)
    linarith
  have h0 : (∮ z in C(0, 1), G z) = 0 := by
    refine Complex.circleIntegral_eq_zero_of_differentiable_on_off_countable zero_le_one countable_empty ?_ ?_
    · exact (continuousOn_id.pow b).mul (((continuousOn_const.add (continuousOn_const.mul (continuousOn_id.pow 2))).pow n).inv₀
        fun z hz => pow_ne_zero _ (hne z hz))
    · intro z hz
      have hz' : Q + P * z ^ 2 ≠ 0 := hne z (Metric.ball_subset_closedBall hz.1)
      exact (differentiableAt_id.pow b).mul (((differentiableAt_const _).add
        ((differentiableAt_const _).mul (differentiableAt_id.pow 2))).pow n |>.inv (pow_ne_zero _ hz'))
  have key : ∀ θ : ℝ, ((P * exp (θ * I) + Q * exp (-(θ * I))) ^ n)⁻¹ * exp (-(p * θ * I)) =
      (-I) * (deriv (circleMap 0 1) θ • G (circleMap 0 1 θ)) := fun θ => by
    rw [deriv_circleMap, circleMap_zero]
    simp only [Complex.ofReal_one, one_mul, smul_eq_mul, G]
    have hz : exp (θ * I) ≠ 0 := exp_ne_zero _
    have e1 : exp (-(p * θ * I)) = exp (θ * I) ^ (-p) := by
      rw [← Complex.exp_int_mul]; congr 1; push_cast; ring
    have e2 : P * exp (θ * I) + Q * exp (-(θ * I)) = (Q + P * exp (θ * I) ^ 2) * (exp (θ * I))⁻¹ := by
      rw [Complex.exp_neg]; field_simp; ring
    have e3 : exp (θ * I) ^ (n : ℤ) * exp (θ * I) ^ (-p) = exp (θ * I) ^ b * exp (θ * I) := by
      rw [← zpow_add₀ hz, ← sub_eq_add_neg, hb, zpow_add₀ hz, zpow_one, zpow_natCast]
    rw [e1, e2, mul_pow, inv_pow, mul_inv, inv_inv, mul_assoc]
    rw [zpow_natCast] at e3
    rw [e3]
    linear_combination ((exp (θ * I) ^ b * exp (θ * I)) * ((Q + P * exp (θ * I) ^ 2) ^ n)⁻¹) * Complex.I_sq
  simp only [key]
  rw [intervalIntegral.integral_const_mul]
  have : (∫ θ in (0 : ℝ)..2 * π, deriv (circleMap 0 1) θ • G (circleMap 0 1 θ)) = 0 := h0
  rw [this, mul_zero]
open Complex in
theorem cos_sin (A B : ℂ) (θ : ℝ) : (Real.cos θ : ℂ) * A - (Real.sin θ : ℂ) * B =
    (A + I * B) / 2 * exp (θ * I) + (A - I * B) / 2 * exp (-(θ * I)) := by
  have e1 := Complex.two_cos (θ : ℂ)
  have e2 := Complex.two_sin (θ : ℂ)
  rw [neg_mul] at e1 e2
  push_cast
  linear_combination (A / 2) * e1 - (B / 2) * e2
open Complex in
theorem mode {A B : ℂ} (h : ‖A - I * B‖ ≠ ‖A + I * B‖) (k : ℕ) (p : ℤ) (hp : |p| ≤ k) :
    ∫ θ in (0 : ℝ)..2 * π, (((Real.cos θ : ℂ) * A - (Real.sin θ : ℂ) * B) ^ (k + 1))⁻¹ * exp (-(p * θ * I)) = 0 := by
  have hp1 := abs_le.1 hp
  rcases lt_or_gt_of_ne h with h1 | h1
  · have e := integral_inv_pow_mode_eq_zero (P := (A - I * B) / 2) (Q := (A + I * B) / 2) (by
      simp only [norm_div]; exact div_lt_div_of_pos_right h1 (by simp)) (k + 1) (-p) (by push_cast; omega)
    have hG : ∀ θ : ℝ, (((Real.cos (2 * π - θ) : ℂ) * A - (Real.sin (2 * π - θ) : ℂ) * B) ^ (k + 1))⁻¹ *
        exp (-(p * (2 * π - θ : ℝ) * I)) = (((A - I * B) / 2 * exp (θ * I) + (A + I * B) / 2 * exp (-(θ * I))) ^ (k + 1))⁻¹ *
        exp (-(((-p : ℤ) : ℂ) * θ * I)) := fun θ => by
      have c1 := cos_sin A (-B) θ
      rw [Real.cos_two_pi_sub, Real.sin_two_pi_sub]
      have e2 : exp (-(p * (2 * π - θ : ℝ) * I)) = exp (-(((-p : ℤ) : ℂ) * θ * I)) := by
        have : -(p * (2 * π - θ : ℝ) * I) = -(((-p : ℤ) : ℂ) * θ * I) + ((-p : ℤ) : ℂ) * (2 * π * I) := by
          push_cast; ring
        rw [this, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
      rw [e2]
      congr 3
      push_cast at c1 ⊢
      linear_combination c1
    have := intervalIntegral.integral_comp_sub_left (a := 0) (b := 2 * π) (fun θ : ℝ =>
      (((Real.cos θ : ℂ) * A - (Real.sin θ : ℂ) * B) ^ (k + 1))⁻¹ * exp (-(p * θ * I))) (2 * π)
    simp only [sub_self, sub_zero] at this
    rw [← this]
    simp only [hG]
    exact e
  · have e := integral_inv_pow_mode_eq_zero (P := (A + I * B) / 2) (Q := (A - I * B) / 2) (by
      simp only [norm_div]; exact div_lt_div_of_pos_right h1 (by simp)) (k + 1) p (by push_cast; omega)
    simp only [cos_sin]; exact e
end UnitaryWhittaker.BlockSchurComplement
end
end
section
open MeasureTheory Filter Topology Set Complex
open scoped Real FourierTransform Nat
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryWhittaker.BlockSchurComplement

theorem lap_int (k : ℕ) : IntegrableOn (fun t : ℝ => t ^ k * Real.exp (-t)) (Ioi 0) := by
  have h := Real.GammaIntegral_convergent (s := (k : ℝ) + 1) (by positivity)
  refine h.congr_fun (fun t ht => ?_) measurableSet_Ioi
  simp only [add_sub_cancel_right, Real.rpow_natCast]; ring
theorem lap_norm {r : ℂ} (hr : r.re = 1) (k : ℕ) {t : ℝ} (ht : 0 < t) :
    ‖(t : ℂ) ^ k * cexp (-(r * t))‖ = t ^ k * Real.exp (-t) := by
  rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht, Complex.norm_exp]
  simp [hr]
theorem integrableOn_pow_mul_cexp_neg {r : ℂ} (hr : r.re = 1) (k : ℕ) : IntegrableOn (fun t : ℝ => (t : ℂ) ^ k * cexp (-(r * t))) (Ioi 0) := by
  refine Integrable.mono' (lap_int k) ?_ ((ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun t ht => (lap_norm hr k ht).le))
  exact (by fun_prop : Continuous fun t : ℝ => (t : ℂ) ^ k * cexp (-(r * t))).aestronglyMeasurable
theorem lap {r : ℂ} (hr : r.re = 1) (k : ℕ) : ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ k * cexp (-(r * t)) = k ! / r ^ (k + 1) := by
  have hr0 : r ≠ 0 := fun h => by simp [h] at hr
  induction k with
  | zero =>
    have := integral_exp_mul_complex_Ioi (a := -r) (by simp [hr]) 0
    simp only [pow_zero, one_mul, Nat.factorial_zero, Nat.cast_one, zero_add, pow_one]
    simp only [neg_mul] at this
    rw [this]; simp [neg_div_neg_eq]
  | succ k ih =>
    have hd : ∀ t ∈ Ici (0 : ℝ), HasDerivAt (fun t : ℝ => (t : ℂ) ^ (k + 1) * cexp (-(r * t)))
        (((k + 1 : ℕ) : ℂ) * ((t : ℂ) ^ k * cexp (-(r * t))) - r * ((t : ℂ) ^ (k + 1) * cexp (-(r * t)))) t := fun t _ => by
      have hp : HasDerivAt (fun z : ℂ => z ^ (k + 1)) (((k + 1 : ℕ) : ℂ) * (t : ℂ) ^ k) (t : ℂ) := by
        simpa using hasDerivAt_pow (k + 1) (t : ℂ)
      have hq : HasDerivAt (fun z : ℂ => -(r * z)) (-(r * 1)) (t : ℂ) := ((hasDerivAt_id' (t : ℂ)).const_mul r).fun_neg
      exact ((hp.fun_mul hq.cexp).comp_ofReal).congr_deriv (by ring)
    have hi : IntegrableOn (fun t : ℝ => ((k + 1 : ℕ) : ℂ) * ((t : ℂ) ^ k * cexp (-(r * t))) -
        r * ((t : ℂ) ^ (k + 1) * cexp (-(r * t)))) (Ioi 0) :=
      ((integrableOn_pow_mul_cexp_neg hr k).const_mul _).sub ((integrableOn_pow_mul_cexp_neg hr (k + 1)).const_mul _)
    have ht : Tendsto (fun t : ℝ => (t : ℂ) ^ (k + 1) * cexp (-(r * t))) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      refine (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero (k + 1)).congr' ?_
      filter_upwards [eventually_gt_atTop 0] with t h0
      exact (lap_norm hr _ h0).symm
    have e := integral_Ioi_of_hasDerivAt_of_tendsto' hd hi ht
    rw [integral_sub ((integrableOn_pow_mul_cexp_neg hr k).const_mul _) ((integrableOn_pow_mul_cexp_neg hr (k + 1)).const_mul _), integral_const_mul, integral_const_mul, ih] at e
    have e0 : ((0 : ℝ) : ℂ) ^ (k + 1) = 0 := by simp
    rw [e0, zero_mul, sub_zero, sub_eq_zero] at e
    have hL : (∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (k + 1) * cexp (-(r * t))) = ((k + 1 : ℕ) : ℂ) * (k ! / r ^ (k + 1)) / r :=
      eq_div_of_mul_eq hr0 (by rw [mul_comm]; exact e.symm)
    rw [hL, Nat.factorial_succ]
    push_cast
    field_simp
    ring

def phi (k : ℕ) (t : ℝ) : ℂ := ((max t 0 : ℝ) : ℂ) ^ k * cexp (-((max t 0 : ℝ) : ℂ))
theorem phi_cont (k : ℕ) : Continuous (phi k) := by unfold phi; fun_prop
theorem phi_ind (k : ℕ) (hk : 1 ≤ k) : phi k = (Ioi (0 : ℝ)).indicator fun t : ℝ => (t : ℂ) ^ k * cexp (-((1 : ℂ) * t)) := by
  funext t
  by_cases h : 0 < t
  · rw [indicator_of_mem (show t ∈ Ioi (0 : ℝ) from h), phi, max_eq_left h.le, one_mul]
  · rw [indicator_of_notMem (show t ∉ Ioi (0 : ℝ) from h), phi, max_eq_right (not_lt.1 h)]
    simp [show k ≠ 0 by omega]
theorem phi_integrable (k : ℕ) (hk : 1 ≤ k) : Integrable (phi k) := by
  rw [phi_ind k hk]
  exact (integrable_indicator_iff measurableSet_Ioi).2 (integrableOn_pow_mul_cexp_neg (by simp) k)
theorem r_re (x : ℝ) : (1 + 2 * π * I * x : ℂ).re = 1 := by simp
theorem four_eq (k : ℕ) (hk : 1 ≤ k) (x : ℝ) : 𝓕 (phi k) x = k ! * ((1 + 2 * π * I * x : ℂ) ^ (k + 1))⁻¹ := by
  rw [Real.fourier_real_eq_integral_exp_smul]
  have : (fun v : ℝ => cexp (((-2 * π * v * x : ℝ) : ℂ) * I) • phi k v) =
      (Ioi (0 : ℝ)).indicator fun t : ℝ => (t : ℂ) ^ k * cexp (-((1 + 2 * π * I * x : ℂ) * t)) := by
    funext v
    rw [phi_ind k hk]
    by_cases h : 0 < v
    · rw [indicator_of_mem (show v ∈ Ioi (0 : ℝ) from h), indicator_of_mem (show v ∈ Ioi (0 : ℝ) from h), smul_eq_mul,
        mul_left_comm, ← Complex.exp_add]
      congr 2; push_cast; ring
    · rw [indicator_of_notMem (show v ∉ Ioi (0 : ℝ) from h), indicator_of_notMem (show v ∉ Ioi (0 : ℝ) from h), smul_zero]
  rw [this, integral_indicator measurableSet_Ioi, lap (r_re x), div_eq_mul_inv]
theorem four_int (k : ℕ) (hk : 1 ≤ k) : Integrable (𝓕 (phi k)) := by
  have e : 𝓕 (phi k) = fun x : ℝ => (k ! : ℂ) * ((1 + 2 * π * I * x : ℂ) ^ (k + 1))⁻¹ := funext (four_eq k hk)
  rw [e]
  have hc : Continuous fun x : ℝ => (k ! : ℂ) * ((1 + 2 * π * I * x : ℂ) ^ (k + 1))⁻¹ := by
    refine continuous_const.mul (Continuous.inv₀ (by fun_prop) fun x => pow_ne_zero _ fun h => ?_)
    have := r_re x; rw [h] at this; simp at this
  refine Integrable.mono' (integrable_inv_one_add_sq.const_mul (k ! : ℝ)) hc.aestronglyMeasurable (ae_of_all _ fun x => ?_)
  rw [norm_mul, norm_inv, norm_pow, Complex.norm_natCast]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have h2 : 1 + x ^ 2 ≤ ‖(1 + 2 * π * I * x : ℂ)‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    have hp := Real.pi_gt_three
    simp
    have hp2 : 1 ≤ 4 * π ^ 2 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_right hp2 (sq_nonneg x)]
  have h1 : 1 ≤ ‖(1 + 2 * π * I * x : ℂ)‖ := by
    by_contra c
    have : ‖(1 + 2 * π * I * x : ℂ)‖ ^ 2 < 1 := by
      have := norm_nonneg (1 + 2 * π * I * x : ℂ); nlinarith
    nlinarith [sq_nonneg x]
  exact inv_anti₀ (by positivity) (h2.trans (pow_le_pow_right₀ h1 (by omega)))
theorem four_ne (k : ℕ) (hk : 1 ≤ k) : ∫ x : ℝ, ((1 + 2 * π * I * x : ℂ) ^ (k + 1))⁻¹ * cexp (((2 * π * x : ℝ) : ℂ) * I) ≠ 0 := by
  intro h0
  have e := congrFun ((phi_cont k).fourierInv_fourier_eq (phi_integrable k hk) (four_int k hk)) 1
  rw [Real.fourierInv_eq'] at e
  have e2 : (fun v : ℝ => cexp (((2 * π * (inner ℝ v (1 : ℝ)) : ℝ) : ℂ) * I) • 𝓕 (phi k) v) =
      fun v : ℝ => (k ! : ℂ) * (((1 + 2 * π * I * v : ℂ) ^ (k + 1))⁻¹ * cexp (((2 * π * v : ℝ) : ℂ) * I)) := by
    funext v
    rw [four_eq k hk, smul_eq_mul]
    simp only [RCLike.inner_apply, conj_trivial, one_mul]
    ring
  rw [e2, integral_const_mul, h0, mul_zero] at e
  have : phi k 1 ≠ 0 := by simp [phi]
  exact this e.symm
end UnitaryWhittaker.BlockSchurComplement
end
end
section
open Matrix MeasureTheory Filter Topology Set
open scoped Real NNReal
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryWhittaker.BlockSchurComplement
open ArchimedeanWhittakerTheory.Jac

def HasVanishingLowModes {m : ℕ} (k : Fin m → ℕ) (f : GL (Fin m) ℝ → ℂ) : Prop := ∀ (i j : Fin m), 0 < k i → j.val = i.val + 1 →
  ∀ r : ℝ → GL (Fin m) ℝ, (∀ θ, AutomorphicRepresentationsGL.IsRot i j θ (r θ)) → ∀ (p : ℤ) g, |p| ≤ k i →
    ∫ θ in (0 : ℝ)..2 * π, f (r θ * g) * Complex.exp (-(p * θ * Complex.I)) = 0

def BottomRowLinearForm (g : GL (Fin 2) ℝ) : ℂ := (g.val 1 0 : ℂ) + 2 * π * Complex.I * (g.val 1 1 : ℂ)
theorem Lg_ne_zero (g : GL (Fin 2) ℝ) : BottomRowLinearForm g ≠ 0 := fun h => by
  have h1 : (BottomRowLinearForm g).re = g.val 1 0 := by simp [BottomRowLinearForm]
  have h2 : (BottomRowLinearForm g).im = 2 * π * g.val 1 1 := by simp [BottomRowLinearForm]
  rw [h] at h1 h2
  have a : g.val 1 0 = 0 := by simpa using h1.symm
  have b : g.val 1 1 = 0 := by
    have : 2 * π * g.val 1 1 = 0 := by simpa using h2.symm
    have hp := Real.pi_pos
    simpa [hp.ne'] using this
  exact gl_det g (by rw [Matrix.det_fin_two, a, b]; ring)
theorem continuous_Lg : Continuous BottomRowLinearForm := by
  unfold BottomRowLinearForm
  exact (Complex.continuous_ofReal.comp (Units.continuous_val.matrix_elem 1 0)).add
    (continuous_const.mul (Complex.continuous_ofReal.comp (Units.continuous_val.matrix_elem 1 1)))
def f2 (k : ℕ) (D : ℝ → ℂ) (g : GL (Fin 2) ℝ) : ℂ := D g.val.det * ((BottomRowLinearForm g) ^ (k + 1))⁻¹
theorem f2_cont (k : ℕ) {D : ℝ → ℂ} (h : IsQuasicharacter D) : Continuous (f2 k D) :=
  (h.1.comp_continuous (Units.continuous_val.matrix_det) gl_det).mul ((continuous_Lg.pow _).inv₀ fun g => pow_ne_zero _ (Lg_ne_zero g))
theorem half {x : ℝ} (hx : x ≠ 0) {χ0 χ1 : ℝ → ℂ} (k : ℕ) (H : χ0 x = χ1 x * ((x : ℂ) ^ k * ((x / |x| : ℝ) : ℂ))) :
    χ0 x * (‖x‖ : ℂ) ^ ((1 : ℂ) / 2) * ((x : ℂ) ^ (k + 1))⁻¹ = χ1 x * (‖x‖ : ℂ) ^ (-(1 : ℂ) / 2) := by
  have hn : ((‖x‖ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hx)
  set a : ℂ := (‖x‖ : ℂ) ^ ((1 : ℂ) / 2) with ha
  have a0 : a ≠ 0 := by rw [ha]; exact (Complex.cpow_ne_zero_iff_of_exponent_ne_zero (by norm_num)).2 hn
  have e1 : (‖x‖ : ℂ) ^ (-(1 : ℂ) / 2) = a⁻¹ := by
    rw [ha, ← Complex.cpow_neg]; congr 1; ring
  have e2 : a * a = (‖x‖ : ℂ) := by
    rw [ha, ← Complex.cpow_add _ _ hn]; norm_num
  have e3 : ((x / |x| : ℝ) : ℂ) = (x : ℂ) / (a * a) := by
    rw [e2]; push_cast; rfl
  have hx' : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hx
  rw [H, e1, e3]
  field_simp
  ring
theorem f2_eqv {χ : Fin 2 → ℝ → ℂ} (k : ℕ) (h0 : IsQuasicharacter (χ 0))
    (H : ∀ x, x ≠ 0 → χ 0 x = χ 1 x * ((x : ℂ) ^ k * ((x / |x| : ℝ) : ℂ))) (b g : GL (Fin 2) ℝ) (hb : b.val.BlockTriangular id) :
    f2 k (fun x => χ 0 x * (‖x‖ : ℂ) ^ ((1 : ℂ) / 2)) (b * g) = AutomorphicRepresentationsGL.BadulescuRenardClassification.cB χ b *
      f2 k (fun x => χ 0 x * (‖x‖ : ℂ) ^ ((1 : ℂ) / 2)) g := by
  have hq := h0.tw ((1 : ℂ) / 2)
  have b10 : b.val 1 0 = 0 := hb (show (0 : Fin 2) < 1 by decide)
  have n0 := ArchimedeanWhittakerTheory.JacquetIntegralInjectivity.tri_diag hb 0
  have n1 := ArchimedeanWhittakerTheory.JacquetIntegralInjectivity.tri_diag hb 1
  have ed : b.val.det = b.val 0 0 * b.val 1 1 := by rw [Matrix.det_fin_two, b10]; ring
  have eL : BottomRowLinearForm (b * g) = (b.val 1 1 : ℂ) * BottomRowLinearForm g := by
    simp only [BottomRowLinearForm, Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, b10]
    push_cast; ring
  have hc : AutomorphicRepresentationsGL.BadulescuRenardClassification.cB χ b = (χ 0 (b.val 0 0) * (‖b.val 0 0‖ : ℂ) ^ ((1 : ℂ) / 2)) *
      (χ 1 (b.val 1 1) * (‖b.val 1 1‖ : ℂ) ^ (-(1 : ℂ) / 2)) := by
    rw [AutomorphicRepresentationsGL.BadulescuRenardClassification.cB, Fin.prod_univ_two]
    congr 3
    · simp [AutomorphicRepresentationsGL.rhoB]; norm_num
    · simp [AutomorphicRepresentationsGL.rhoB]; norm_num
  have hg := gl_det g
  generalize hD : (fun x => χ 0 x * (‖x‖ : ℂ) ^ ((1 : ℂ) / 2)) = D at hq ⊢
  have e0 : D (b.val 0 0) = χ 0 (b.val 0 0) * (‖b.val 0 0‖ : ℂ) ^ ((1 : ℂ) / 2) := by rw [← hD]
  have e1 : D (b.val 1 1) = χ 0 (b.val 1 1) * (‖b.val 1 1‖ : ℂ) ^ ((1 : ℂ) / 2) := by rw [← hD]
  rw [f2, Units.val_mul, Matrix.det_mul, ed, hq.2.1 _ _ (mul_ne_zero n0 n1) hg, hq.2.1 _ _ n0 n1, eL, mul_pow, mul_inv, hc, f2,
    e0, e1, ← half n1 k (H _ n1)]
  ring
instance ti2 : Unique (AboveDiagonalIndex₃ 2) where
  default := ⟨(0, 1), by decide⟩
  uniq t := by
    obtain ⟨⟨a, b⟩, h⟩ := t
    have h' : a < b := h
    refine Subtype.ext (Prod.ext (Fin.ext ?_) (Fin.ext ?_))
    · show a.val = 0
      have : a.val < b.val := h'; have := b.2; omega
    · show b.val = 1
      have : a.val < b.val := h'; have := b.2; omega
def ev : (AboveDiagonalIndex₃ 2 → ℝ) ≃ₗ[ℝ] ℝ := LinearEquiv.funUnique (AboveDiagonalIndex₃ 2) ℝ ℝ
theorem ev_haar (μ : Measure (AboveDiagonalIndex₃ 2 → ℝ)) [μ.IsAddHaarMeasure] : ∃ c : ℝ≥0, c ≠ 0 ∧ μ.map ev = c • (volume : Measure ℝ) := by
  have : (μ.map ev).IsAddHaarMeasure := AddEquiv.isAddHaarMeasure_map _ ev.toAddEquiv ev.toContinuousLinearEquiv.continuous
    ev.toContinuousLinearEquiv.symm.continuous
  have e := Measure.isAddLeftInvariant_eq_smul (μ.map ev) (volume : Measure ℝ)
  refine ⟨_, fun h0 => ?_, e⟩
  rw [h0, zero_smul] at e
  have := isOpen_univ.measure_pos (μ.map ev) (univ_nonempty (α := ℝ))
  simp [e] at this
section Ju2
variable (y : AboveDiagonalIndex₃ 2 → ℝ)
theorem u01 : (uG y).val 0 1 = ev y := by
  simp only [unitriangularOf_val, Matrix.add_apply, sU]
  rw [dif_pos (show (0 : Fin 2) < 1 by decide), Matrix.one_apply_ne (by decide), zero_add]; rfl
theorem u00 : (uG y).val 0 0 = 1 := by simp [unitriangularOf_val, sU]
theorem u11 : (uG y).val 1 1 = 1 := by simp [unitriangularOf_val, sU]
theorem u10 : (uG y).val 1 0 = 0 := by simp [unitriangularOf_val, sU]
theorem antidiagonal_mul_unipotent_apply_zero_zero : (SymplecticTransfer.Jn 2 ℝ * uG y).val 0 0 = 0 := by
  rw [Units.val_mul, J_mul, show (0 : Fin 2).rev = 1 from rfl, u10]
theorem antidiagonal_mul_unipotent_apply_zero_one : (SymplecticTransfer.Jn 2 ℝ * uG y).val 0 1 = 1 := by
  rw [Units.val_mul, J_mul, show (0 : Fin 2).rev = 1 from rfl, u11]
theorem antidiagonal_mul_unipotent_apply_one_zero : (SymplecticTransfer.Jn 2 ℝ * uG y).val 1 0 = 1 := by
  rw [Units.val_mul, J_mul, show (1 : Fin 2).rev = 0 from rfl, u00]
theorem antidiagonal_mul_unipotent_apply_one_one : (SymplecticTransfer.Jn 2 ℝ * uG y).val 1 1 = ev y := by
  rw [Units.val_mul, J_mul, show (1 : Fin 2).rev = 0 from rfl, u01]
theorem supA_uG_eq_ev : SymplecticTransfer.supA (uG y).val = ev y := by
  rw [LocalHarmonicAnalysis.MirabolicRankinSelberg.superdiagonalSum_eq_sum, Fin.sum_univ_two]
  simp only [Fin.val_zero, Fin.val_one]
  rw [dif_pos (by norm_num), dif_neg (by norm_num), add_zero]
  exact u01 y
end Ju2
theorem eT_real (x : ℝ) : eT x = Complex.exp (((2 * π * x : ℝ) : ℂ) * Complex.I) := by
  simp only [eT, Module.finrank_self, Nat.cast_one, one_mul, RCLike.re_to_real]
  exact Circle.coe_exp _
theorem f2_nz (k : ℕ) (hk : 1 ≤ k) {D : ℝ → ℂ} (h : IsQuasicharacter D) (μ : Measure (AboveDiagonalIndex₃ 2 → ℝ)) [μ.IsAddHaarMeasure] : JacquetIntegralAtOne μ (f2 k D) ≠ 0 := by
  obtain ⟨c, hc, e⟩ := ev_haar μ
  have hd : D (-1) ≠ 0 := fun h0 => by
    have := h.2.1 (-1) (-1) (by norm_num) (by norm_num)
    rw [h0, zero_mul, show (-1 : ℝ) * (-1) = 1 by norm_num, h.2.2] at this
    exact one_ne_zero this
  have key : ∀ y : AboveDiagonalIndex₃ 2 → ℝ, f2 k D (SymplecticTransfer.Jn 2 ℝ * uG y) * eT (SymplecticTransfer.supA (uG y).val) =
      D (-1) * (((1 + 2 * π * Complex.I * (ev y : ℝ) : ℂ) ^ (k + 1))⁻¹ * Complex.exp (((2 * π * (ev y : ℝ) : ℝ) : ℂ) * Complex.I)) := fun y => by
    have e1 : (SymplecticTransfer.Jn 2 ℝ * uG y).val.det = -1 := by rw [Matrix.det_fin_two, antidiagonal_mul_unipotent_apply_zero_zero, antidiagonal_mul_unipotent_apply_zero_one, antidiagonal_mul_unipotent_apply_one_zero]; ring
    have e2 : BottomRowLinearForm (SymplecticTransfer.Jn 2 ℝ * uG y) = 1 + 2 * π * Complex.I * (ev y : ℝ) := by rw [BottomRowLinearForm, antidiagonal_mul_unipotent_apply_one_zero, antidiagonal_mul_unipotent_apply_one_one]; simp
    rw [f2, e1, e2, supA_uG_eq_ev, eT_real]; ring
  have emb : MeasurableEmbedding (ev : (AboveDiagonalIndex₃ 2 → ℝ) → ℝ) := ev.toContinuousLinearEquiv.toHomeomorph.measurableEmbedding
  have e2 : JacquetIntegralAtOne μ (f2 k D) = D (-1) * ((c : ℝ) • ∫ x : ℝ, ((1 + 2 * π * Complex.I * x : ℂ) ^ (k + 1))⁻¹ *
      Complex.exp (((2 * π * x : ℝ) : ℂ) * Complex.I)) := by
    simp only [JacquetIntegralAtOne, key]
    rw [integral_const_mul, ← emb.integral_map (fun x : ℝ => ((1 + 2 * π * Complex.I * x : ℂ) ^ (k + 1))⁻¹ *
      Complex.exp (((2 * π * x : ℝ) : ℂ) * Complex.I)), e, integral_smul_nnreal_measure]
    rfl
  rw [e2]
  exact mul_ne_zero hd (smul_ne_zero (by exact_mod_cast hc) (four_ne k hk))
theorem wit_rank_two_f2 {χ : Fin 2 → ℝ → ℂ} (k : ℕ) (hk : 1 ≤ k) (h0 : IsQuasicharacter (χ 0))
    (H : ∀ x, x ≠ 0 → χ 0 x = χ 1 x * ((x : ℂ) ^ k * ((x / |x| : ℝ) : ℂ))) :
    IsNonvanishingJacquetSection χ (f2 k fun x => χ 0 x * (‖x‖ : ℂ) ^ ((1 : ℂ) / 2)) where
  cont := f2_cont k (h0.tw _)
  eqv := f2_eqv k h0 H
  nz μ hμ := f2_nz k hk (h0.tw _) μ
open Complex in
theorem norm_Lg_sub_ne_norm_Lg_add (g : GL (Fin 2) ℝ) : ‖BottomRowLinearForm g - I * ((g.val 0 0 : ℂ) + 2 * π * I * (g.val 0 1 : ℂ))‖ ≠
    ‖BottomRowLinearForm g + I * ((g.val 0 0 : ℂ) + 2 * π * I * (g.val 0 1 : ℂ))‖ := fun h => by
  have h2 := congrArg (· ^ 2) h
  simp only [Complex.sq_norm, Complex.normSq_apply, BottomRowLinearForm] at h2
  simp at h2
  have hd := gl_det g
  rw [Matrix.det_fin_two] at hd
  have hp := Real.pi_pos
  refine hd (mul_left_cancel₀ (show 8 * π ≠ 0 by positivity) ?_)
  linear_combination -h2
theorem f2_blk (k2 : Fin 2 → ℕ) (h1 : k2 1 = 0) {D : ℝ → ℂ} : HasVanishingLowModes k2 (f2 (k2 0) D) := by
  intro i j hi hj r hr p g hp
  obtain rfl : i = 0 := by
    by_contra c
    have e : i = 1 := by omega
    rw [e, h1] at hi; exact lt_irrefl _ hi
  obtain rfl : j = 1 := Fin.ext (by rw [hj]; rfl)
  have key : ∀ θ : ℝ, f2 (k2 0) D (r θ * g) * Complex.exp (-(p * θ * Complex.I)) = D g.val.det *
      ((((Real.cos θ : ℂ) * BottomRowLinearForm g - (Real.sin θ : ℂ) * ((g.val 0 0 : ℂ) + 2 * π * Complex.I * (g.val 0 1 : ℂ))) ^ (k2 0 + 1))⁻¹ *
        Complex.exp (-(p * θ * Complex.I))) := fun θ => by
    have e00 := hr θ 0 0
    have e01 := hr θ 0 1
    have e10 := hr θ 1 0
    have e11 := hr θ 1 1
    simp at e00 e01 e10 e11
    have ed : (r θ).val.det = 1 := by
      rw [Matrix.det_fin_two, e00, e01, e10, e11]
      nlinarith [Real.sin_sq_add_cos_sq θ]
    have eL : BottomRowLinearForm (r θ * g) = (Real.cos θ : ℂ) * BottomRowLinearForm g - (Real.sin θ : ℂ) * ((g.val 0 0 : ℂ) + 2 * π * Complex.I * (g.val 0 1 : ℂ)) := by
      simp only [BottomRowLinearForm, Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, e10, e11]
      push_cast; ring
    rw [f2, Units.val_mul, Matrix.det_mul, ed, one_mul, eL, mul_assoc]
  simp only [key]
  rw [intervalIntegral.integral_const_mul, mode (norm_Lg_sub_ne_norm_Lg_add g) (k2 0) p hp, mul_zero]
end UnitaryWhittaker.BlockSchurComplement
end
end
section
open Matrix MeasureTheory Filter Topology Set
open scoped Real
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryWhittaker.BlockSchurComplement
open ArchimedeanWhittakerTheory.Jac
variable {N s m : ℕ}

theorem iT_ne_iB_blockIndex (a : Fin s) (k : Fin N) : (iT a : Fin (N + s)) ≠ iB k := fun h => by
  have := congrArg Fin.val h
  simp only [iT, iB] at this
  have := a.2; omega
theorem gm_one {n : ℕ} : gm (1 : Matrix (Fin n) (Fin n) ℝ) = 1 := gm_coe (1 : GL (Fin n) ℝ)
section rot
variable {R : GL (Fin (N + s)) ℝ} {θ : ℝ}
theorem bt_of_isRot_iB {a c : Fin N} (h : AutomorphicRepresentationsGL.IsRot (iB a) (iB c) θ R) : bt R.val = 0 := by
  ext k b
  have e := h (iB k) (iT b)
  have n1 := iT_ne_iB_blockIndex (N := N) b
  simpa [bt, n1, (n1 _).symm] using e
theorem tt_of_isRot_iB {a c : Fin N} (h : AutomorphicRepresentationsGL.IsRot (iB a) (iB c) θ R) : tt R.val = 1 := by
  ext x y
  have e := h (iT x) (iT y)
  have n1 := iT_ne_iB_blockIndex (N := N) x
  have n2 := iT_ne_iB_blockIndex (N := N) y
  simp only [n1, n2, false_and, if_false, false_or, iT_injective.eq_iff] at e
  simp only [tt, of_apply, e, Matrix.one_apply]
theorem isRot_bb_of_isRot_iB {a c : Fin N} (h : AutomorphicRepresentationsGL.IsRot (iB a) (iB c) θ R) : AutomorphicRepresentationsGL.IsRot a c θ (gm (bb R.val)) := by
  intro x y
  rw [gm_val (det_bb_ne_zero R (bt_of_isRot_iB h))]
  have e := h (iB x) (iB y)
  simp only [iB_injective₂.eq_iff] at e
  exact e
theorem bt_of_isRot_iT {a c : Fin s} (h : AutomorphicRepresentationsGL.IsRot (iT a) (iT c) θ R) : bt R.val = 0 := by
  ext k b
  have e := h (iB k) (iT b)
  have n1 := iT_ne_iB_blockIndex (N := N) (s := s)
  simpa [bt, (n1 _ k).symm, n1 b] using e
theorem bb_of_isRot_iT {a c : Fin s} (h : AutomorphicRepresentationsGL.IsRot (iT a) (iT c) θ R) : bb R.val = 1 := by
  ext x y
  have e := h (iB x) (iB y)
  have n1 := iT_ne_iB_blockIndex (N := N) (s := s)
  simp only [(n1 _ x).symm, (n1 _ y).symm, false_and, if_false, false_or, iB_injective₂.eq_iff] at e
  simp only [bb, of_apply, e, Matrix.one_apply]
theorem isRot_tt_of_isRot_iT {a c : Fin s} (h : AutomorphicRepresentationsGL.IsRot (iT a) (iT c) θ R) : AutomorphicRepresentationsGL.IsRot a c θ (gm (tt R.val)) := by
  intro x y
  rw [gm_val (tt_det R (bt_of_isRot_iT h))]
  have e := h (iT x) (iT y)
  simp only [iT_injective.eq_iff] at e
  exact e
end rot

theorem hasVanishingLowModes_prodF {k : Fin (N + s) → ℕ} {ks : Fin s → ℕ} {kN : Fin N → ℕ} {fs : GL (Fin s) ℝ → ℂ} {fN : GL (Fin N) ℝ → ℂ}
    {ρ : Matrix (Fin N) (Fin s) ℝ → ℂ} (hT : ∀ a, k (iT a) = ks a) (hB : ∀ c, k (iB c) = kN c)
    (hs : ∀ a : Fin s, 0 < ks a → a.val + 1 < s) (Bs : HasVanishingLowModes ks fs) (BN : HasVanishingLowModes kN fN) : HasVanishingLowModes k (prodF fs fN ρ) := by
  intro i j hi hj r hr p g hp
  by_cases h : i.val < s
  · obtain ⟨a, rfl⟩ : ∃ a : Fin s, i = iT a := ⟨⟨i, h⟩, Fin.ext rfl⟩
    have h1 : a.val + 1 < s := hs a (by rw [← hT]; exact hi)
    obtain ⟨c, rfl⟩ : ∃ c : Fin s, j = iT c := ⟨⟨a.val + 1, h1⟩, Fin.ext hj⟩
    by_cases hd : (pM g.val).det ≠ 0
    · have key : ∀ θ : ℝ, prodF fs fN ρ (r θ * g) * Complex.exp (-(p * θ * Complex.I)) = (fN (gm (pM g.val)) * ρ (vM g.val)) *
          (fs (gm (tt (r θ).val) * gm (zM g.val)) * Complex.exp (-(p * θ * Complex.I))) := fun θ => by
        rw [prodF_left _ _ _ _ _ (bt_of_isRot_iT (hr θ)), if_pos hd, bb_of_isRot_iT (hr θ), gm_one, one_mul]; ring
      simp only [key]
      rw [intervalIntegral.integral_const_mul, Bs a c (by rw [← hT]; exact hi) (show c.val = a.val + 1 from hj) _
        (fun θ => isRot_tt_of_isRot_iT (hr θ)) p _ (by rw [← hT]; exact hp), mul_zero]
    · have : ∀ θ : ℝ, prodF fs fN ρ (r θ * g) * Complex.exp (-(p * θ * Complex.I)) = 0 := fun θ => by
        rw [prodF_left _ _ _ _ _ (bt_of_isRot_iT (hr θ)), if_neg hd, zero_mul]
      simp only [this]; simp
  · obtain ⟨a, rfl⟩ : ∃ a : Fin N, i = iB a := ⟨⟨i - s, by have := i.2; omega⟩, Fin.ext (by simp [iB]; omega)⟩
    have hj' : j.val = a.val + s + 1 := hj
    obtain ⟨c, rfl⟩ : ∃ c : Fin N, j = iB c := ⟨⟨a.val + 1, by have := j.2; omega⟩, Fin.ext (by simp only [iB]; omega)⟩
    by_cases hd : (pM g.val).det ≠ 0
    · have key : ∀ θ : ℝ, prodF fs fN ρ (r θ * g) * Complex.exp (-(p * θ * Complex.I)) = (fs (gm (zM g.val)) * ρ (vM g.val)) *
          (fN (gm (bb (r θ).val) * gm (pM g.val)) * Complex.exp (-(p * θ * Complex.I))) := fun θ => by
        rw [prodF_left _ _ _ _ _ (bt_of_isRot_iB (hr θ)), if_pos hd, tt_of_isRot_iB (hr θ), gm_one, one_mul]; ring
      simp only [key]
      rw [intervalIntegral.integral_const_mul, BN a c (by rw [← hB]; exact hi) (by have : (iB c : Fin (N + s)).val = c.val + s := rfl; omega) _
        (fun θ => isRot_bb_of_isRot_iB (hr θ)) p _ (by rw [← hB]; exact hp), mul_zero]
    · have : ∀ θ : ℝ, prodF fs fN ρ (r θ * g) * Complex.exp (-(p * θ * Complex.I)) = 0 := fun θ => by
        rw [prodF_left _ _ _ _ _ (bt_of_isRot_iB (hr θ)), if_neg hd, zero_mul]
      simp only [this]; simp

def BDl (k : Fin m → ℕ) : Prop := ∀ i, 0 < k i → ∃ j : Fin m, j.val = i.val + 1 ∧ k j = 0
def AreBlockCharacters (k : Fin m → ℕ) (χ : Fin m → ℝ → ℂ) : Prop := ∀ i j : Fin m, 0 < k i → j.val = i.val + 1 → ∀ x, x ≠ 0 →
  χ i x = χ j x * ((x : ℂ) ^ k i * ((x / |x| : ℝ) : ℂ))

theorem rec_step {k : Fin (N + s) → ℕ} {χ : Fin (N + s) → ℝ → ℂ} (hb : BDl k) (hq : ∀ i, IsQuasicharacter (χ i)) (hc : AreBlockCharacters k χ)
    (IH : ∀ (kN : Fin N → ℕ) (χN : Fin N → ℝ → ℂ), BDl kN → (∀ i, IsQuasicharacter (χN i)) → AreBlockCharacters kN χN → ∃ f, IsNonvanishingJacquetSection χN f ∧ HasVanishingLowModes kN f)
    (S : ∀ χs : Fin s → ℝ → ℂ, (∀ a, IsQuasicharacter (χs a)) → AreBlockCharacters (fun a => k (iT a)) χs → ∃ f, IsNonvanishingJacquetSection χs f ∧ HasVanishingLowModes (fun a => k (iT a)) f)
    (hs : ∀ a : Fin s, 0 < k (iT a) → a.val + 1 < s) : ∃ f, IsNonvanishingJacquetSection χ f ∧ HasVanishingLowModes k f := by
  have b1 : BDl fun c => k (iB c) := fun c hc0 => by
    obtain ⟨j, hj, h0⟩ := hb _ hc0
    have hj' : j.val = c.val + s + 1 := hj
    exact ⟨⟨c.val + 1, by have := j.2; omega⟩, rfl, by
      rw [← h0]; exact congrArg k (Fin.ext (by simp only [iB]; omega))⟩
  obtain ⟨fN, WN, BN⟩ := IH (fun c => k (iB c))
    (fun c x => χ (iB c) x * (‖x‖ : ℂ) ^ (-(Module.finrank ℝ ℝ : ℂ) * s / 2)) b1 (fun c => (hq _).tw _)
    (fun i j hi hj x hx => by
      beta_reduce
      rw [hc (iB i) (iB j) hi (by show j.val + s = i.val + s + 1; omega) x hx]; ring)
  obtain ⟨fs, Ws, Bs⟩ := S (fun a x => χ (iT a) x * (‖x‖ : ℂ) ^ ((Module.finrank ℝ ℝ : ℂ) * N / 2)) (fun a => (hq _).tw _)
    (fun i j hi hj x hx => by
      beta_reduce
      rw [hc (iT i) (iT j) hi hj x hx]; ring)
  exact ⟨prodF fs fN twistedMatrixBump, isNonvanishingJacquetSection_prodF (fun _ _ _ => rfl) (fun _ _ _ => rfl) Ws WN, hasVanishingLowModes_prodF (fun _ => rfl) (fun _ => rfl) hs Bs BN⟩

theorem exists_jacquetSection_hasVanishingLowModes (m : ℕ) : ∀ (k : Fin m → ℕ) (χ : Fin m → ℝ → ℂ), BDl k → (∀ i, IsQuasicharacter (χ i)) → AreBlockCharacters k χ → ∃ f, IsNonvanishingJacquetSection χ f ∧ HasVanishingLowModes k f := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro k χ hb hq hc
    rcases m with _ | m'
    · exact ⟨_, wit_rank_zero_const_one χ, fun i => i.elim0⟩
    by_cases h0 : k 0 = 0
    · refine rec_step (s := 1) (N := m') hb hq hc (ih m' (by omega)) (fun χs h _ => ⟨_, witness_rank_one (h 0), fun i j _ hj => ?_⟩)
        fun a h => ?_
      · have := j.2; have := i.2; omega
      · have : a = 0 := Subsingleton.elim _ _
        subst this
        exact absurd h0 h.ne'
    · obtain ⟨j, hj, hj0⟩ := hb 0 (Nat.pos_of_ne_zero h0)
      have h1 : 1 ≤ m' := by have := j.2; simp at hj; omega
      obtain ⟨N, rfl⟩ : ∃ N, m' = N + 1 := ⟨m' - 1, by omega⟩
      refine rec_step (s := 2) (N := N) hb hq hc (ih N (by omega)) (fun χs h hcs => ?_) fun a h => ?_
      · have e1 : k (iT (N := N) (1 : Fin 2)) = 0 := by
          rw [← hj0]; exact congrArg k (Fin.ext (by simp [iT, hj]))
        have hk : 1 ≤ k (iT (N := N) (0 : Fin 2)) := Nat.pos_of_ne_zero h0
        exact ⟨_, wit_rank_two_f2 (k (iT (N := N) (0 : Fin 2))) hk (h 0) (fun x hx => hcs 0 1 hk rfl x hx),
          f2_blk (fun a => k (iT (N := N) a)) e1⟩
      · have : a ≠ 1 := fun e => by
          subst e
          have e1 : k (iT (N := N) (1 : Fin 2)) = 0 := by
            rw [← hj0]; exact congrArg k (Fin.ext (by simp [iT, hj]))
          omega
        have : a = 0 := by omega
        subst this; norm_num
end UnitaryWhittaker.BlockSchurComplement
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Real
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryWhittaker.BlockSchurComplement
open AutomorphicRepresentationsGL RankinSelbergTheory ArchimedeanWhittakerTheory ArchimedeanWhittakerTheory.R
open AutomorphicRepresentationsGL.Loc (contDiffOn_realCharHom realCharHom realCharHom_apply contDiffOn_complexCharHom complexCharHom)
variable {m : ℕ}

theorem isQuasicharacter_chR (e : ℕ) (u : ℂ) : IsQuasicharacter (chR e u) := by
  refine ⟨?_, fun x y _ _ => ?_, by simp [chR]⟩
  · have := (contDiffOn_realCharHom e u).continuousOn
    exact this.congr fun x _ => (realCharHom_apply e u x).symm
  · rw [← realCharHom_apply, ← realCharHom_apply, ← realCharHom_apply, map_mul]
theorem isQuasicharacter_chC (k : ℤ) (u : ℂ) : IsQuasicharacter (chC k u) := by
  refine ⟨?_, fun x y _ _ => ?_, by simp [chC]⟩
  · exact (contDiffOn_complexCharHom k u).continuousOn
  · exact map_mul (complexCharHom k u) x y
theorem chR_eq_mul_pow_mul_sign {e e' k : ℕ} {u u' : ℂ} (hp : (e + e' + k + 1) % 2 = 0) (hu : u - u' = k) {x : ℝ} (hx : x ≠ 0) :
    chR e u x = chR e' u' x * ((x : ℂ) ^ k * ((x / |x| : ℝ) : ℂ)) := by
  have hu' : u = u' + k := by rw [← hu]; ring
  rcases lt_or_gt_of_ne hx with h | h
  · have ha : |x| = -x := abs_of_neg h
    have hp0 : (0 : ℝ) < -x := by linarith
    have hn : (((-x : ℝ)) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hp0.ne'
    have e1 : ((-1 : ℂ)) ^ e = (-1) ^ (e' + k + 1) := by
      rw [neg_one_pow_eq_pow_mod_two, neg_one_pow_eq_pow_mod_two (n := e' + k + 1),
        show e % 2 = (e' + k + 1) % 2 by omega]
    have e2 : ((x / (-x) : ℝ) : ℂ) = -1 := by
      rw [div_neg, div_self hx]; simp
    have e3 : (x : ℂ) = -(((-x : ℝ)) : ℂ) := by push_cast; ring
    simp only [chR, sign_neg h, ha]
    rw [e2, hu', Complex.cpow_add _ _ hn, Complex.cpow_natCast, e3, neg_pow]
    simp only [SignType.coe_neg_one, Complex.ofReal_neg, Complex.ofReal_one]
    rw [e1]
    ring
  · have ha : |x| = x := abs_of_pos h
    have hn : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hx
    have e2 : ((x / x : ℝ) : ℂ) = 1 := by rw [div_self hx]; simp
    simp only [chR, sign_pos h, ha]
    rw [e2, hu', Complex.cpow_add _ _ hn, Complex.cpow_natCast]
    simp

theorem st_cases (κ : Fin m → ℕ) (i : Fin m) : st κ i = i ∨ ((st κ i).val + 1 = i.val ∧ 0 < κ (st κ i)) := by
  unfold st
  split_ifs with h
  · exact Or.inr h.choose_spec
  · exact Or.inl rfl
theorem st_succ {κ : Fin m → ℕ} {i j : Fin m} (hi : 0 < κ i) (hj : j.val = i.val + 1) : st κ j = i := by
  have h : ∃ a : Fin m, a.val + 1 = j.val ∧ 0 < κ a := ⟨i, hj.symm, hi⟩
  unfold st
  rw [dif_pos h]
  exact Fin.ext (by have := h.choose_spec.1; omega)
theorem st_self {κ : Fin m → ℕ} (hb : BDl κ) {i : Fin m} (hi : 0 < κ i) : st κ i = i := by
  rcases st_cases κ i with h | ⟨h1, h2⟩
  · exact h
  · obtain ⟨j, hj, h0⟩ := hb _ h2
    have : j = i := Fin.ext (by omega)
    rw [this] at h0; omega
theorem st_zero (i : Fin m) : st (0 : Fin m → ℕ) i = i := by
  rcases st_cases 0 i with h | ⟨_, h⟩
  · exact h
  · simp at h
theorem off_diff {κ : Fin m → ℕ} (hb : BDl κ) (c : Fin m → ℂ) {i j : Fin m} (hi : 0 < κ i) (hj : j.val = i.val + 1) :
    (c (st κ i) + off κ i) - (c (st κ j) + off κ j) = κ i := by
  have h1 := st_self hb hi
  have h2 := st_succ hi hj
  have ne : i ≠ j := fun e => by rw [e] at hj; omega
  simp only [off]
  rw [if_pos h1, if_neg (by rw [h2]; exact ne), h1, h2]
  ring
theorem off_re (κ : Fin m → ℕ) (i : Fin m) : (off κ i).re = if st κ i = i then (κ i : ℝ) / 2 else -(κ (st κ i) : ℝ) / 2 := by
  simp only [off]
  split_ifs
  · simp
  · simp
theorem off_abs {κ : Fin m → ℕ} {B : ℝ} (hB : ∀ i, (κ i : ℝ) ≤ B) (i : Fin m) : |(off κ i).re| ≤ B / 2 := by
  rw [off_re]
  split_ifs
  · rw [abs_of_nonneg (by positivity)]; linarith [hB i]
  · rw [abs_le]; constructor
    · linarith [hB (st κ i)]
    · have : (0 : ℝ) ≤ κ (st κ i) := by positivity
      have := hB (st κ i); linarith
theorem cone_loc {κ : Fin m → ℕ} {B : ℝ} (hB : ∀ i, (κ i : ℝ) ≤ B) (hB0 : 0 ≤ B) {i j : Fin m} (hij : i < j) :
    (B + 1) * ((m : ℝ) - (st κ j).val) + (off κ j).re < (B + 1) * ((m : ℝ) - (st κ i).val) + (off κ i).re := by
  have hij' : i.val < j.val := hij
  have a1 := abs_le.1 (off_abs hB i)
  have a2 := abs_le.1 (off_abs hB j)
  by_cases h : (st κ i).val < (st κ j).val
  · have h' : ((st κ i).val : ℝ) + 1 ≤ (st κ j).val := by exact_mod_cast h
    nlinarith
  · have c1 := st_cases κ i
    have c2 := st_cases κ j
    have e1 : st κ i = i := by
      rcases c1 with c | ⟨c, _⟩
      · exact c
      · rcases c2 with d | ⟨d, _⟩
        · rw [d] at h; omega
        · exfalso; omega
    have e2 : (st κ j).val + 1 = j.val ∧ 0 < κ (st κ j) := by
      rcases c2 with d | d
      · rw [d, e1] at h; omega
      · exact d
    have e3 : st κ j = i := Fin.ext (by rw [e1] at h; omega)
    have ne : st κ j ≠ j := fun c => by rw [c] at e2; omega
    rw [off_re, off_re, if_pos e1, if_neg ne, e1, e3]
    have := e2.2
    rw [e3] at this
    have h0 : (0 : ℝ) < κ i := by exact_mod_cast this
    linarith
def descendingCentreParameter (K : Type) [Field K] [NumberField K] (m : ℕ) (B : ℝ) : Par K m :=
  (fun w i => (((B + 1) * ((m : ℝ) - i.val) : ℝ) : ℂ), fun w i => (((m : ℝ) - i.val : ℝ) : ℂ))
theorem bp_cP_mem_BCone {K : Type} [Field K] [NumberField K] {k : RP K → Fin m → ℕ} {B : ℝ} (hB : ∀ w i, (k w i : ℝ) ≤ B) (hB0 : 0 ≤ B) :
    bp k (descendingCentreParameter K m B) ∈ BlockParameterCone₂ (0 : RP K → Fin m → ℕ) := by
  intro i j hij
  refine ⟨fun w _ => ?_, fun w => ?_⟩
  · have e : ∀ a, ((cn 0 (bp k (descendingCentreParameter K m B))).1 w a).re = (B + 1) * ((m : ℝ) - (st (k w) a).val) + (off (k w) a).re := fun a => by
      simp only [cn, Pi.zero_apply]
      rw [st_zero a]
      simp [bp, descendingCentreParameter]
    rw [e, e]
    exact cone_loc (hB w) hB0 hij
  · have hij' : (i.val : ℝ) < j.val := by exact_mod_cast hij
    simp only [bp, descendingCentreParameter, Complex.ofReal_re]
    linarith
end UnitaryWhittaker.BlockSchurComplement
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Real ComplexConjugate Classical
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryWhittaker.BlockSchurComplement
open AutomorphicRepresentationsGL RankinSelbergTheory ArchimedeanWhittakerTheory ArchimedeanWhittakerTheory.R ArchimedeanWhittakerTheory.Jac
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (IsArchimedeanUnitriangular genericUnipotentCharacter)
variable {K : Type} [Field K] [NumberField K] {m : ℕ}

def prI (F1 : RP K → GL (Fin m) ℝ → ℂ) (F2 : CP K → GL (Fin m) ℂ → ℂ) (g : ArchimedeanGL₃ K m) : ℂ :=
  (∏ w, F1 w (g.1 w)) * ∏ w, F2 w (g.2 w)
theorem sect_prI {e : RP K → Fin m → ℕ} {l : CP K → Fin m → ℤ} {μ : Par K m} {F1 : RP K → GL (Fin m) ℝ → ℂ}
    {F2 : CP K → GL (Fin m) ℂ → ℂ} (W1 : ∀ w, IsNonvanishingJacquetSection (fun i => chR (e w i) (μ.1 w i)) (F1 w))
    (W2 : ∀ w, IsNonvanishingJacquetSection (fun i => chC (l w i) (μ.2 w i)) (F2 w)) : Sect e l μ (prI F1 F2) := by
  refine ⟨(continuous_finsetProd _ fun w _ => (W1 w).cont.comp ((continuous_apply w).comp continuous_fst)).mul
    (continuous_finsetProd _ fun w _ => (W2 w).cont.comp ((continuous_apply w).comp continuous_snd)), fun b g hb => ?_⟩
  simp only [prI, cBI, Prod.fst_mul, Prod.snd_mul, Pi.mul_apply]
  rw [Finset.prod_congr rfl fun w _ => (W1 w).eqv (b.1 w) (g.1 w) (hb.1 w),
    Finset.prod_congr rfl fun w _ => (W2 w).eqv (b.2 w) (g.2 w) (hb.2 w), Finset.prod_mul_distrib, Finset.prod_mul_distrib]
  ring
theorem blk_prI {k : RP K → Fin m → ℕ} {F1 : RP K → GL (Fin m) ℝ → ℂ} {F2 : CP K → GL (Fin m) ℂ → ℂ}
    (B1 : ∀ w, HasVanishingLowModes (k w) (F1 w)) : Blk k (prI F1 F2) := by
  intro w i j hi hj r hr p g hp
  have key : ∀ θ : ℝ, prI F1 F2 ((jR w (r θ)).1 * g) * Complex.exp (-(p * θ * Complex.I)) =
      ((∏ v ∈ Finset.univ.erase w, F1 v (g.1 v)) * ∏ v, F2 v (g.2 v)) *
      (F1 w (r θ * g.1 w) * Complex.exp (-(p * θ * Complex.I))) := fun θ => by
    have e1 : ∀ v, ((jR w (r θ)).1 * g).1 v = (Pi.mulSingle w (r θ) : RP K → GL (Fin m) ℝ) v * g.1 v := fun v => rfl
    have e2 : ((jR w (r θ)).1 * g).2 = g.2 := by
      show (1 : CP K → GL (Fin m) ℂ) * g.2 = g.2
      exact one_mul _
    simp only [prI, e1, e2]
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ w), Pi.mulSingle_eq_same,
      Finset.prod_congr rfl fun v hv => by
        rw [Pi.mulSingle_eq_of_ne (Finset.ne_of_mem_erase hv), one_mul]]
    ring
  simp only [key]
  rw [intervalIntegral.integral_const_mul, B1 w i j hi hj r hr p _ hp, mul_zero]

theorem eT_cplx (z : ℂ) : eT z = Complex.exp (((2 * π * (2 * z.re) : ℝ) : ℂ) * Complex.I) := by
  simp only [eT, Complex.finrank_real_complex, Nat.cast_ofNat, RCLike.re_to_complex]
  exact Circle.coe_exp _
theorem conj_cb_uY (Y : ArchimedeanUnipotentCoordinates K m) : conj (cb false (unipotentOfCoordinates₃ Y)) =
    (∏ w, eT (SymplecticTransfer.supA (uG (Y.1 w)).val)) * ∏ w, eT (SymplecticTransfer.supA (uG (Y.2 w)).val) := by
  simp only [cb, Bool.false_eq_true, if_false, Complex.conj_conj, genericUnipotentCharacter, eT_real, eT_cplx]
  rw [Circle.coe_exp, ← Complex.exp_sum, ← Complex.exp_sum, ← Complex.exp_add]
  congr 1
  simp only [← Finset.sum_mul, ← Complex.ofReal_sum, ← Finset.mul_sum, unipotentOfCoordinates₃]
  push_cast; ring
theorem jac_prI_ne_zero {F1 : RP K → GL (Fin m) ℝ → ℂ} {F2 : CP K → GL (Fin m) ℂ → ℂ} (lN : Measure (ArchUnipotent K m)) [lN.IsHaarMeasure]
    (h1 : ∀ w, JacquetIntegralAtOne volume (F1 w) ≠ 0) (h2 : ∀ w, JacquetIntegralAtOne volume (F2 w) ≠ 0) : Jac lN (prI F1 F2) ≠ 0 := by
  intro h0
  have e1 := congrFun h0 1
  obtain ⟨c, hc, e⟩ := haar_eq lN
  have key : ∀ Y : ArchimedeanUnipotentCoordinates K m, prI F1 F2 (ArchimedeanAntidiagonal K m * (eY Y).1 * 1) * conj (cb false (eY Y).1) =
      (∏ w, F1 w (SymplecticTransfer.Jn m ℝ * uG (Y.1 w)) * eT (SymplecticTransfer.supA (uG (Y.1 w)).val)) *
      ∏ w, F2 w (SymplecticTransfer.Jn m ℂ * uG (Y.2 w)) * eT (SymplecticTransfer.supA (uG (Y.2 w)).val) := fun Y => by
    have a1 : ∀ w, (ArchimedeanAntidiagonal K m * (eY Y).1 * 1).1 w = SymplecticTransfer.Jn m ℝ * uG (Y.1 w) := fun w => by
      have j1 : (ArchimedeanAntidiagonal K m).1 w = SymplecticTransfer.Jn m ℝ := SymplecticTransfer.map_antidiagonalMatrix _
      rw [mul_one]; simp only [Prod.fst_mul, Pi.mul_apply, j1]; rfl
    have a2 : ∀ w, (ArchimedeanAntidiagonal K m * (eY Y).1 * 1).2 w = SymplecticTransfer.Jn m ℂ * uG (Y.2 w) := fun w => by
      have j2 : (ArchimedeanAntidiagonal K m).2 w = SymplecticTransfer.Jn m ℂ := SymplecticTransfer.map_antidiagonalMatrix _
      rw [mul_one]; simp only [Prod.snd_mul, Pi.mul_apply, j2]; rfl
    rw [eY_val_eq_uY, conj_cb_uY, ← eY_val_eq_uY, prI]
    simp only [a1, a2, Finset.prod_mul_distrib]
    ring
  rw [Jac, e, integral_smul_nnreal_measure, integral_unipotentCoordinateMeasure] at e1
  simp only [key, Pi.zero_apply] at e1
  have e2 : (∫ Y : ArchimedeanUnipotentCoordinates K m, (∏ w, F1 w (SymplecticTransfer.Jn m ℝ * uG (Y.1 w)) * eT (SymplecticTransfer.supA (uG (Y.1 w)).val)) *
      ∏ w, F2 w (SymplecticTransfer.Jn m ℂ * uG (Y.2 w)) * eT (SymplecticTransfer.supA (uG (Y.2 w)).val)) = (∏ w, JacquetIntegralAtOne volume (F1 w)) * ∏ w, JacquetIntegralAtOne volume (F2 w) := by
    rw [Measure.volume_eq_prod, integral_prod_mul (μ := volume) (ν := volume)
      (fun y : RP K → AboveDiagonalIndex₃ m → ℝ => ∏ w, F1 w (SymplecticTransfer.Jn m ℝ * uG (y w)) * eT (SymplecticTransfer.supA (uG (y w)).val))
      (fun y : CP K → AboveDiagonalIndex₃ m → ℂ => ∏ w, F2 w (SymplecticTransfer.Jn m ℂ * uG (y w)) * eT (SymplecticTransfer.supA (uG (y w)).val))]
    congr 1
    · exact integral_fintype_prod_volume_eq_prod (fun w (y : AboveDiagonalIndex₃ m → ℝ) => F1 w (SymplecticTransfer.Jn m ℝ * uG y) * eT (SymplecticTransfer.supA (uG y).val))
    · exact integral_fintype_prod_volume_eq_prod (fun w (y : AboveDiagonalIndex₃ m → ℂ) => F2 w (SymplecticTransfer.Jn m ℂ * uG y) * eT (SymplecticTransfer.supA (uG y).val))
  rw [e2] at e1
  exact smul_ne_zero (by exact_mod_cast hc) (mul_ne_zero (Finset.prod_ne_zero_iff.2 fun w _ => h1 w)
    (Finset.prod_ne_zero_iff.2 fun w _ => h2 w)) e1
end UnitaryWhittaker.BlockSchurComplement
namespace UnitaryWhittaker
open AutomorphicRepresentationsGL RankinSelbergTheory ArchimedeanWhittakerTheory ArchimedeanWhittakerTheory.R BlockSchurComplement
theorem nzb : ArchimedeanWhittakerTheory.R.NzB := by
  intro K _ _ m lN e l k hl hBD hpar
  let B : ℝ := ∑ w, ∑ i, (k w i : ℝ)
  have hB : ∀ w i, (k w i : ℝ) ≤ B := fun w i => by
    have a : (k w i : ℝ) ≤ ∑ i, (k w i : ℝ) := Finset.single_le_sum (f := fun i => (k w i : ℝ)) (fun _ _ => by positivity) (Finset.mem_univ i)
    have b : ∑ i, (k w i : ℝ) ≤ B := Finset.single_le_sum (f := fun w => ∑ i, (k w i : ℝ))
      (fun _ _ => Finset.sum_nonneg fun _ _ => by positivity) (Finset.mem_univ w)
    exact a.trans b
  have hB0 : 0 ≤ B := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity
  let c : Par K m := descendingCentreParameter K m B
  let μ : Par K m := bp k c
  have hb : ∀ w, BDl (k w) := fun w i hi => hBD w i hi
  have hcb : ∀ w, AreBlockCharacters (k w) (fun i => chR (e w i) (μ.1 w i)) := fun w i j hi hj x hx =>
    chR_eq_mul_pow_mul_sign (hpar w i j hi hj) (off_diff (hb w) (c.1 w) hi hj) hx
  choose F1 W1 B1 using fun w => exists_jacquetSection_hasVanishingLowModes m (k w) (fun i => chR (e w i) (μ.1 w i)) (hb w) (fun i => isQuasicharacter_chR _ _) (hcb w)
  choose F2 W2 using fun w => exists_isNonvanishingJacquetSection m (fun i => chC (l w i) (μ.2 w i)) (fun i => isQuasicharacter_chC _ _)
  exact ⟨c, prI F1 F2, bp_cP_mem_BCone hB hB0, sect_prI W1 W2, blk_prI B1,
    jac_prI_ne_zero lN (fun w => (W1 w).nz _ inferInstance) (fun w => (W2 w).nz _ inferInstance)⟩
end UnitaryWhittaker
end
end
