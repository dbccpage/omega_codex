import Gln.ArtinConjecture.GaloisFields.PadicGroups.LocalIdentity.InertMean
import Gln.ArtinConjecture.GaloisFields.PadicGroups.WhittakerInversion.MeasureTransport
import Gln.ArtinConjecture.GaloisFields.PadicGroups.DeepLevelTestFunctions.ColumnSupport
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Matrix Filter Metric
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.a5x_one
open ArtinGalois.EllipticWhittakerLocal ArtinGaloisProofs.SplitInversionFormula ArtinGaloisProofs.WhittakerUnipotentIntegral₂
variable {x : LocalCorrespondence.LF} {n m r : ℕ}
local instance instBorelSpaceK_artinConjecture_1 : BorelSpace x.K := ⟨rfl⟩

theorem mirab_eq (h : Matrix (Fin m) (Fin m) x.K) (c : Fin m → x.K) : mirabolicMatrix h c = B4 h c 0 1 := by
  refine Matrix.ext fun i j => ?_
  refine Fin.lastCases ?_ (fun i' => ?_) i <;> refine Fin.lastCases ?_ (fun j' => ?_) j <;>
    simp [mirabolicMatrix, Fin.ext_iff]
  omega

theorem det_mirabolicBlock (h : Matrix (Fin m) (Fin m) x.K) (c : Fin m → x.K) : (B4 h c 0 1).det = h.det := by
  rw [Matrix.det_succ_row _ (Fin.last m), Fin.sum_univ_castSucc]
  have e : (B4 h c 0 1).submatrix Fin.castSucc Fin.castSucc = h := Matrix.ext fun i j => by simp
  simp [Fin.succAbove_last, e]

def MirabolicElement₂ (h : x.G m) (c : Fin m → x.K) : x.G (m + 1) :=
  GeneralLinearGroup.mkOfDetNeZero (B4 h.val c 0 1) (by rw [det_mirabolicBlock]; exact GeneralLinearGroup.det_ne_zero h)

theorem Mb_val_eq_B4 (h : x.G m) (c : Fin m → x.K) : (MirabolicElement₂ h c).val = B4 h.val c 0 1 := rfl

theorem mirabolicElement_mul (h h' : x.G m) (c c' : Fin m → x.K) : MirabolicElement₂ h c * MirabolicElement₂ h' c' = MirabolicElement₂ (h * h') (h.val *ᵥ c' + c) := by
  refine Units.ext ?_
  show B4 h.val c 0 1 * B4 h'.val c' 0 1 = B4 (h.val * h'.val) (h.val *ᵥ c' + c) 0 1
  rw [borderedMatrix_mul]
  refine Matrix.ext fun i j => ?_
  refine Fin.lastCases ?_ (fun i' => ?_) i <;> refine Fin.lastCases ?_ (fun j' => ?_) j <;> simp

theorem Mb_eq_Mb_one_mul_Mb_zero (h : x.G m) (c : Fin m → x.K) : MirabolicElement₂ h c = MirabolicElement₂ 1 c * MirabolicElement₂ h 0 := by
  rw [mirabolicElement_mul, one_mul, Matrix.mulVec_zero, zero_add]

theorem mirabolicElement_one : MirabolicElement₂ (1 : x.G m) 0 = 1 := Units.ext borderedMatrix_one

theorem cornerEmbed_eq_mirabolicElement (h : x.G m) : QL.d1 h.val = (MirabolicElement₂ h 0).val := d1_eq _

theorem ev_d1_eq_apply_Mb (W : x.G (m + 1) → ℂ) (h : x.G m) : LocalCorrespondence.ev W (QL.d1 h.val) = W (MirabolicElement₂ h 0) := by
  rw [cornerEmbed_eq_mirabolicElement, ev_val]

theorem continuous_Mb_zero : Continuous fun h : x.G m => MirabolicElement₂ h 0 := by
  refine (a5_avg.emb).continuous_iff.2 ?_
  exact continuous_borderedMatrix Units.continuous_val continuous_const continuous_const continuous_const

def IsUnitriangularElement (u : x.G n) : Prop := u.val.BlockTriangular id ∧ ∀ i, u.val i i = 1

theorem IsUnitriangularElement.ut {u : x.G n} (h : IsUnitriangularElement u) : IsUpperUnitriangularMatrix₄ u.val := fun i j hij => by
  rcases hij.eq_or_lt with e | hlt
  · subst e; rw [h.2, one_apply_eq]
  · rw [h.1 hlt, one_apply_ne hlt.ne']

theorem UU_of_UT_val {u : x.G n} (h : IsUpperUnitriangularMatrix₄ u.val) : IsUnitriangularElement u :=
  ⟨fun i j hij => (h i j (le_of_lt (show j < i from hij))).trans (one_apply_ne (ne_of_gt (show j < i from hij))), fun i => by rw [h i i le_rfl, one_apply_eq]⟩

theorem Good.left {ψ : AddChar x.K Circle} {W : x.G n → ℂ} (hW : Good ψ W) {u : x.G n} (h : IsUnitriangularElement u) (g : x.G n) :
    W (u * g) = (ψ (su u.val) : ℂ) * W g := hW.1 u h.1 h.2 g

theorem UU_Mb_of_UU {u : x.G m} (h : IsUnitriangularElement u) (c : Fin m → x.K) : IsUnitriangularElement (MirabolicElement₂ u c) :=
  UU_of_UT_val (UT_B4_iff.2 ⟨h.ut, rfl, rfl⟩)

theorem isUnitriangularElement_one : IsUnitriangularElement (1 : x.G n) := UU_of_UT_val (by rw [Units.val_one]; exact IsUpperUnitriangularMatrix₄.one)

theorem Au_map_mul (h : r ≤ n) (a b : x.G r) : UpperLeftBlockUnit h (a * b) = UpperLeftBlockUnit h a * UpperLeftBlockUnit h b :=
  Units.ext (upperLeftBlockEmbed_mul₂ h a.val b.val).symm

theorem Au_map_one (h : r ≤ n) : UpperLeftBlockUnit h (1 : x.G r) = 1 := Units.ext upperLeftBlockEmbed_one₂

theorem Au_val_eq_ulG (h : r ≤ n) (a : x.G r) : (UpperLeftBlockUnit h a).val = upperLeftBlockEmbed n a.val := rfl

theorem UU_Au_of_UU (h : r ≤ n) {u : x.G r} (hu : IsUnitriangularElement u) : IsUnitriangularElement (UpperLeftBlockUnit h u) := by
  refine ⟨fun i j hij => ?_, fun i => ?_⟩
  · have : j < i := hij
    simp only [Au_val_eq_ulG, upperLeftBlockEmbed, Matrix.of_apply]
    split_ifs with h1 h2
    · exact hu.1 (show (⟨j.val, h1.2⟩ : Fin r) < ⟨i.val, h1.1⟩ from this)
    · exact absurd h2 this.ne'
    · rfl
  · simp only [Au_val_eq_ulG, upperLeftBlockEmbed, Matrix.of_apply]
    split_ifs with h1
    · exact hu.2 _
    · rfl

theorem su_ulG_eq (h : r ≤ n) (a : Matrix (Fin r) (Fin r) x.K) : su (upperLeftBlockEmbed n a) = su a := by
  unfold su
  refine (Fintype.sum_of_injective (Fin.castLE h) (Fin.castLE_injective h) _ _ (fun i hi => ?_) fun i => ?_).symm
  · refine Finset.sum_eq_zero fun j _ => ?_
    have h1 : ¬ i.val < r := fun h' => hi ⟨⟨i.val, h'⟩, rfl⟩
    split_ifs with e
    · have : i ≠ j := fun e' => by rw [e'] at e; omega
      simp [upperLeftBlockEmbed, h1, this]
    · rfl
  · refine Fintype.sum_of_injective (Fin.castLE h) (Fin.castLE_injective h) _ _ (fun j hj => ?_) fun j => ?_
    · have h1 : ¬ j.val < r := fun h' => hj ⟨⟨j.val, h'⟩, rfl⟩
      split_ifs with e
      · have : Fin.castLE h i ≠ j := fun e' => by rw [← e'] at e; simp at e
        simp [upperLeftBlockEmbed, h1, this]
      · rfl
    · simp [upperLeftBlockEmbed]

theorem apply_embed_unitriangular_mul {ψ : AddChar x.K Circle} {W : x.G n → ℂ} (hW : Good ψ W) (h : r ≤ n) {u : x.G r} (hu : IsUnitriangularElement u)
    (g : x.G r) : W (UpperLeftBlockUnit h (u * g)) = (ψ (su u.val) : ℂ) * W (UpperLeftBlockUnit h g) := by
  rw [Au_map_mul, Good.left hW (UU_Au_of_UU h hu), Au_val_eq_ulG, su_ulG_eq h]

theorem inv_chi (ψ : AddChar x.K Circle) (a : x.K) : ((ψ⁻¹) a : ℂ) = conj (ψ a : ℂ) := by
  rw [AddChar.inv_apply, conj_chi]

theorem chi_conj (ψ : AddChar x.K Circle) (a : x.K) : (ψ a : ℂ) * conj (ψ a : ℂ) = 1 := by
  rw [conj_chi, ← chi_add, add_neg_cancel, AddChar.map_zero_eq_one, Circle.coe_one]

theorem pair_left {ψ : AddChar x.K Circle} {W : x.G n → ℂ} {W' : x.G r → ℂ} (hW : Good ψ W) (hW' : Good ψ⁻¹ W')
    (h : r ≤ n) {u : x.G r} (hu : IsUnitriangularElement u) (g : x.G r) :
    W (UpperLeftBlockUnit h (u * g)) * W' (u * g) = W (UpperLeftBlockUnit h g) * W' g := by
  rw [apply_embed_unitriangular_mul hW h hu, Good.left hW' hu, inv_chi]
  linear_combination W (UpperLeftBlockUnit h g) * W' g * chi_conj ψ (su u.val)

theorem Au_mul_Cu_refl_eq_Cu_mulVec_mul_Au (hq : r ≤ n) (a : x.G r) (z : Fin r → x.K) :
    UpperLeftBlockUnit hq a * ColumnBlockUnipotent n (le_refl r) z = ColumnBlockUnipotent n (le_refl r) (a.val *ᵥ z) * UpperLeftBlockUnit hq a := by
  refine Units.ext ?_
  rw [Units.val_mul, Units.val_mul, Cu_val_eq_one_add_Ym, Cu_val_eq_one_add_Ym, Au_val_eq_ulG, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one,
    Matrix.one_mul, ulG_mul_Ym_eq_mulVec hq, Ym_mul_ulG_eq_self le_rfl]

theorem UU_Cu_refl (z : Fin (m + 1) → x.K) : IsUnitriangularElement (ColumnBlockUnipotent n (le_refl (m + 1)) z) := by
  refine ⟨fun i j hij => ?_, fun i => ?_⟩
  · have : j < i := hij
    simp only [Cu_val_eq_one_add_Ym, Matrix.add_apply, ColumnBlockMatrix₂, Matrix.of_apply]
    rw [one_apply_ne this.ne', dif_neg (fun e => by have : j.val < i.val := this; omega), zero_add]
  · simp only [Cu_val_eq_one_add_Ym, Matrix.add_apply, ColumnBlockMatrix₂, Matrix.of_apply]
    rw [one_apply_eq, dif_neg (fun e => by omega), add_zero]

theorem su_Cu_eq_last (hn : m + 1 < n) (z : Fin (m + 1) → x.K) : su (ColumnBlockUnipotent n (le_refl (m + 1)) z).val = z (Fin.last m) := by
  unfold su
  rw [Finset.sum_eq_single (⟨m, by omega⟩ : Fin n), Finset.sum_eq_single (⟨m + 1, hn⟩ : Fin n)]
  · simp [Cu_val_eq_one_add_Ym, ColumnBlockMatrix₂, Fin.ext_iff, Fin.last]
  · intro j _ hj
    rw [if_neg]; exact fun e => hj (Fin.ext e.symm)
  · simp
  · intro i _ hi
    refine Finset.sum_eq_zero fun j _ => ?_
    split_ifs with e
    · simp only [Cu_val_eq_one_add_Ym, Matrix.add_apply, ColumnBlockMatrix₂, Matrix.of_apply]
      rw [one_apply_ne (fun e' => by rw [e'] at e; omega), dif_neg, add_zero]
      rintro ⟨e1, e2⟩
      exact hi (Fin.ext (show i.val = m by omega))
    · rfl
  · simp

theorem box_int (D : LocalCorrespondence.Ms x) (s : x.K) (b : Fin r → x.K) :
    ∫ z in {z : Fin r → x.K | ∀ i, ‖z i‖ ≤ ‖s‖}, ∏ i, (D.ψ (b i * z i) : ℂ) ∂Measure.pi (fun _ => D.dx) =
      if ∀ i, b i ∈ Ann D.ψ s then ((D.dx.real (closedBall (0 : x.K) ‖s‖) : ℂ)) ^ r else 0 := by
  have := D.haar
  have e : {z : Fin r → x.K | ∀ i, ‖z i‖ ≤ ‖s‖} = Set.univ.pi fun _ => closedBall (0 : x.K) ‖s‖ := by
    ext z; simp [Set.mem_pi]
  rw [e, Measure.restrict_pi_pi, integral_fintype_prod_eq_prod (𝕜 := ℂ) (fun i c => (D.ψ (b i * c) : ℂ))]
  simp only [ball_int D.cont D.dx]
  split_ifs with h
  · rw [Finset.prod_congr rfl fun i _ => Set.indicator_of_mem (h i) _, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  · push Not at h
    obtain ⟨i, hi⟩ := h
    exact Finset.prod_eq_zero (Finset.mem_univ i) (Set.indicator_of_notMem hi _)

theorem flat_eq (D : LocalCorrespondence.Ms x) (hn : m + 1 < n) {W : x.G n → ℂ} (hW : Good D.ψ W) (L : ℕ) (s : x.K)
    (hs : ‖s‖ = (x.q : ℝ) ^ L) (a : x.G (m + 1)) :
    twistedColumnAverage D n m L W (UpperLeftBlockUnit hn.le a) = W (UpperLeftBlockUnit hn.le a) *
      if ∀ j, a.val (Fin.last m) j - (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) x.K) (Fin.last m) j ∈ Ann D.ψ s
      then ((D.dx.real (closedBall (0 : x.K) ‖s‖) : ℂ)) ^ (m + 1) else 0 := by
  rw [twistedColumnAverage, ← hs, ← box_int D s _, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  simp only
  rw [nCol_eq le_rfl, ← Units.val_mul, ev_val, Au_mul_Cu_refl_eq_Cu_mulVec_mul_Au hn.le, Good.left hW (UU_Cu_refl _), su_Cu_eq_last hn, ← chi_sum,
    ← mul_assoc, ← chi_add, mul_comm]
  congr 2
  simp only [sub_mul, Finset.sum_sub_distrib, one_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, if_true, mulVec, dotProduct]
  ring_nf

theorem whittakerUnipotentIntegral_self_eq (D : LocalCorrespondence.Ms x) (n r : ℕ) (W : x.G n → ℂ) : WhittakerUnipotentIntegral D n r r W = W 1 := by
  have := D.haar
  have : IsEmpty (Fin (r - r) × Fin r) := ⟨fun p => absurd p.1.isLt (by omega)⟩
  rw [WhittakerUnipotentIntegral, Measure.pi_of_empty, integral_dirac]
  rw [show ∀ X, lowerUnipotentBlock₂ (x := x) n r (r - r) X = ((1 : x.G n)).val from fun X => Matrix.ext fun i c => ?_, ev_val]
  simp only [lowerUnipotentBlock₂, Matrix.of_apply, Units.val_one, one_apply]
  split_ifs <;> first | rfl | omega

end ArtinGaloisProofs.a5x_one
