import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.CharacteristicPolynomial.GaussField.Basic

namespace AbsoluteGrothendieck.PadicPeriodAnalysis.CharacteristicPolynomial

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm MvPowerSeries

noncomputable section

variable {C' : Type*} [NontriviallyNormedField C'] [IsUltrametricDist C'] {g : ℕ}
  (ρ : Fin g → ℝ) [hρ : Fact (∀ i, 0 < ρ i)]

def gaussValuationSubring : ValuationSubring (tateGaussField C' g ρ) where
  toSubring := AbsoluteGrothendieck.ultrametricUnitBallSubring (tateGaussField C' g ρ)
  mem_or_inv_mem' x := by
    rcases le_or_gt ‖x‖ 1 with h | h
    · exact Or.inl h
    · right
      change ‖x⁻¹‖ ≤ 1
      rw [norm_inv]
      exact inv_le_one_of_one_le₀ h.le

theorem mem_gaussValuationSubring {x : tateGaussField C' g ρ} : x ∈ gaussValuationSubring (C' := C') ρ ↔ ‖x‖ ≤ 1 := Iff.rfl

structure gaussPointOperatorData (n m : ℕ) where
  e : Matrix (Fin n) (Fin n) (polyradiusTateAlgebra C' g ρ)
  e_idem : e * e = e
  e_tr : e.trace = (m : polyradiusTateAlgebra C' g ρ)
  D : polyradiusTateAlgebra C' g ρ →+ polyradiusTateAlgebra C' g ρ
  D_leib : ∀ a b, D (a * b) = D a * b + a * D b
  ε0 : ℝ
  ε0_nn : 0 ≤ ε0
  ε0_le : ε0 ≤ 1
  D_le : ∀ a : polyradiusTateAlgebra C' g ρ, polyradiusGaussNorm ρ (D a : MvPowerSeries (Fin g) C') ≤
    ε0 * polyradiusGaussNorm ρ (a : MvPowerSeries (Fin g) C')
  U : (Fin n → polyradiusTateAlgebra C' g ρ) →+ (Fin n → polyradiusTateAlgebra C' g ρ)
  U_mem : ∀ w, e.mulVec w = w → e.mulVec (U w) = U w
  U_leib : ∀ (f : polyradiusTateAlgebra C' g ρ) w, e.mulVec w = w → U (f • w) = D f • w + f • U w
  n0 : ℕ
  decay : ∀ j i, polyradiusGaussNorm ρ ((U^[n0 + 1] (fun l => e l j)) i : MvPowerSeries (Fin g) C') ≤ 1

variable {ρ} {n m : ℕ} (X : gaussPointOperatorData (C' := C') ρ n m)

namespace gaussPointOperatorData

@[nolint unusedArguments]
def ι (_X : gaussPointOperatorData (C' := C') ρ n m) (w : Fin n → polyradiusTateAlgebra C' g ρ) : Fin n → tateGaussField C' g ρ :=
  fun i => algebraMap _ _ (w i)

def eK : Matrix (Fin n) (Fin n) (tateGaussField C' g ρ) := X.e.map (algebraMap _ _)

def col (j : Fin n) : Fin n → polyradiusTateAlgebra C' g ρ := fun l => X.e l j

def δ : tateGaussField C' g ρ →+ tateGaussField C' g ρ := gaussFieldDerivation X.D X.D_leib

def GaussFieldExtendedOperator : (Fin n → tateGaussField C' g ρ) →+ (Fin n → tateGaussField C' g ρ) where
  toFun v := X.eK.mulVec (fun i => X.δ (v i)) + ∑ j, v j • X.ι (X.U (X.col j))
  map_zero' := by
    change X.eK.mulVec (fun i => X.δ ((0 : Fin n → tateGaussField C' g ρ) i)) +
      ∑ j, (0 : Fin n → tateGaussField C' g ρ) j • X.ι (X.U (X.col j)) = 0
    simp only [Pi.zero_apply, map_zero, zero_smul, Finset.sum_const_zero, add_zero]
    exact Matrix.mulVec_zero _
  map_add' v w := by
    change X.eK.mulVec (fun i => X.δ ((v + w) i)) + ∑ j, (v + w) j • X.ι (X.U (X.col j)) =
      (X.eK.mulVec (fun i => X.δ (v i)) + ∑ j, v j • X.ι (X.U (X.col j))) +
      (X.eK.mulVec (fun i => X.δ (w i)) + ∑ j, w j • X.ι (X.U (X.col j)))
    have h : (fun i => X.δ ((v + w) i)) = (fun i => X.δ (v i)) + (fun i => X.δ (w i)) := by
      funext i; simp [map_add]
    rw [h, Matrix.mulVec_add]
    simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
    abel

def V : Submodule (tateGaussField C' g ρ) (Fin n → tateGaussField C' g ρ) := LinearMap.range X.eK.mulVecLin

theorem ι_add (v w : Fin n → polyradiusTateAlgebra C' g ρ) : X.ι (v + w) = X.ι v + X.ι w := by
  funext i; simp [ι]

theorem ι_smul (f : polyradiusTateAlgebra C' g ρ) (v : Fin n → polyradiusTateAlgebra C' g ρ) :
    X.ι (f • v) = algebraMap (polyradiusTateAlgebra C' g ρ) (tateGaussField C' g ρ) f • X.ι v := by
  funext i; simp [ι]

theorem ι_mulVec (v : Fin n → polyradiusTateAlgebra C' g ρ) : X.ι (X.e.mulVec v) = X.eK.mulVec (X.ι v) := by
  funext i
  simp [ι, eK, Matrix.mulVec, dotProduct, map_sum]

theorem eK_mul_self : X.eK * X.eK = X.eK := by
  rw [eK, ← Matrix.map_mul, X.e_idem]

theorem mem_V {v : Fin n → tateGaussField C' g ρ} : v ∈ X.V ↔ X.eK.mulVec v = v := by
  constructor
  · rintro ⟨w, rfl⟩
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, eK_mul_self]
  · intro h; exact ⟨v, h⟩

theorem ι_col (j : Fin n) : X.ι (X.col j) = fun l => X.eK l j := by
  funext l; simp [ι, col, eK]

theorem eK_mulVec_eq_sum_col (v : Fin n → tateGaussField C' g ρ) :
    X.eK.mulVec v = ∑ j, v j • X.ι (X.col j) := by
  funext l
  simp [Matrix.mulVec, dotProduct, ι_col, Finset.sum_apply, mul_comm]

theorem sum_col_of_mem {v : Fin n → tateGaussField C' g ρ} (hv : v ∈ X.V) :
    v = ∑ j, v j • X.ι (X.col j) := by
  rw [← X.eK_mulVec_eq_sum_col, (X.mem_V).mp hv]

theorem col_mem (j : Fin n) : X.e.mulVec (X.col j) = X.col j := by
  funext l
  have := congrFun (congrFun X.e_idem l) j
  simpa [Matrix.mulVec, dotProduct, col, Matrix.mul_apply] using this

theorem ι_mem {w : Fin n → polyradiusTateAlgebra C' g ρ} (hw : X.e.mulVec w = w) : X.ι w ∈ X.V := by
  rw [mem_V, ← ι_mulVec, hw]

theorem Ut_mem_V {v : Fin n → tateGaussField C' g ρ} : X.GaussFieldExtendedOperator v ∈ X.V := by
  rw [mem_V]
  change X.eK.mulVec (X.eK.mulVec (fun i => X.δ (v i)) + ∑ j, v j • X.ι (X.U (X.col j))) = _
  rw [Matrix.mulVec_add, Matrix.mulVec_mulVec, eK_mul_self, Matrix.mulVec_sum]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.mulVec_smul, ← ι_mulVec, X.U_mem _ (X.col_mem j)]

theorem Ut_smul_leibniz (f : tateGaussField C' g ρ) {v : Fin n → tateGaussField C' g ρ} (hv : v ∈ X.V) :
    X.GaussFieldExtendedOperator (f • v) = X.δ f • v + f • X.GaussFieldExtendedOperator v := by
  change X.eK.mulVec (fun i => X.δ ((f • v) i)) + ∑ j, (f • v) j • X.ι (X.U (X.col j)) =
    X.δ f • v + f • (X.eK.mulVec (fun i => X.δ (v i)) + ∑ j, v j • X.ι (X.U (X.col j)))
  have h1 : (fun i => X.δ ((f • v) i)) = X.δ f • v + f • (fun i => X.δ (v i)) := by
    funext i
    simp only [Pi.smul_apply, smul_eq_mul, Pi.add_apply, δ]
    rw [gaussFieldDerivation_mul]
  rw [h1, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, (X.mem_V).mp hv, smul_add,
    Finset.smul_sum]
  simp only [Pi.smul_apply, smul_eq_mul, mul_smul]
  abel

theorem Ut_iota_eq_iota_U {w : Fin n → polyradiusTateAlgebra C' g ρ} (hw : X.e.mulVec w = w) :
    X.GaussFieldExtendedOperator (X.ι w) = X.ι (X.U w) := by
  have hw' : w = ∑ j, w j • X.col j := by
    conv_lhs => rw [← hw]
    funext l
    simp [Matrix.mulVec, dotProduct, col, Finset.sum_apply, mul_comm]
  have hU : X.U w = ∑ j, (X.D (w j) • X.col j + w j • X.U (X.col j)) := by
    conv_lhs => rw [hw']
    rw [map_sum]
    exact Finset.sum_congr rfl fun j _ => X.U_leib _ _ (X.col_mem j)
  change X.eK.mulVec (fun i => X.δ (X.ι w i)) + ∑ j, X.ι w j • X.ι (X.U (X.col j)) = _
  have h1 : (fun i => X.δ (X.ι w i)) = X.ι (fun i => X.D (w i)) := by
    funext i; simp [ι, δ, gaussFieldDerivation_alg]
  rw [h1, X.eK_mulVec_eq_sum_col, hU]
  have hsum : ∀ (s : Finset (Fin n)) (F : Fin n → Fin n → polyradiusTateAlgebra C' g ρ),
      X.ι (∑ j ∈ s, F j) = ∑ j ∈ s, X.ι (F j) := by
    intro s F
    induction s using Finset.induction_on with
    | empty => funext i; simp [ι]
    | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, ι_add, ih]
  rw [hsum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [ι_add, ι_smul, ι_smul]
  rfl


theorem gaussValuationSubring_smul (a : gaussValuationSubring (C' := C') ρ) (v : Fin n → tateGaussField C' g ρ) : a • v = a.1 • v := rfl

theorem U_iter_mem (k : ℕ) (j : Fin n) : X.e.mulVec (X.U^[k] (X.col j)) = X.U^[k] (X.col j) := by
  induction k with
  | zero => exact X.col_mem j
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact X.U_mem _ ih

def gen (kj : Fin (X.n0 + 1) × Fin n) : Fin n → tateGaussField C' g ρ :=
  X.ι (X.U^[kj.1] (X.col kj.2))

def LL : Submodule (gaussValuationSubring (C' := C') ρ) (Fin n → tateGaussField C' g ρ) :=
  Submodule.span (gaussValuationSubring (C' := C') ρ) (Set.range X.gen)

theorem gen_mem_V (kj) : X.gen kj ∈ X.V := X.ι_mem (X.U_iter_mem _ _)

theorem mem_V_of_mem_lattice {x : Fin n → tateGaussField C' g ρ} (hx : x ∈ X.LL) : x ∈ X.V := by
  induction hx using Submodule.span_induction with
  | mem x h =>
    obtain ⟨kj, rfl⟩ := h
    exact X.gen_mem_V kj
  | zero => exact X.V.zero_mem
  | add x y _ _ hx hy => exact X.V.add_mem hx hy
  | smul a x _ hx => rw [gaussValuationSubring_smul]; exact X.V.smul_mem _ hx

theorem gen_mem_stableLattice (kj) : X.gen kj ∈ X.LL := Submodule.subset_span ⟨kj, rfl⟩

theorem ball_le {v : Fin n → tateGaussField C' g ρ} (hv : v ∈ X.V) (h1 : ∀ i, ‖v i‖ ≤ 1) : v ∈ X.LL := by
  rw [X.sum_col_of_mem hv]
  refine X.LL.sum_mem fun j _ => ?_
  have : v j • X.ι (X.col j) = (⟨v j, h1 j⟩ : gaussValuationSubring (C' := C') ρ) • X.gen (0, j) := rfl
  rw [this]
  exact X.LL.smul_mem _ (X.gen_mem_stableLattice _)

theorem δ_le (x : tateGaussField C' g ρ) : ‖X.δ x‖ ≤ X.ε0 * ‖x‖ :=
  gaussFieldDerivation_le X.D X.D_leib X.ε0 X.ε0_nn X.D_le x

theorem derivation_gaussValuationSubring (a : gaussValuationSubring (C' := C') ρ) : X.δ a.1 ∈ gaussValuationSubring (C' := C') ρ := by
  rw [mem_gaussValuationSubring]
  exact (X.δ_le _).trans (mul_le_one₀ X.ε0_le (norm_nonneg _) a.2)

theorem Ut_gen_mem_lattice (kj) : X.GaussFieldExtendedOperator (X.gen kj) ∈ X.LL := by
  obtain ⟨k, j⟩ := kj
  rw [gen, X.Ut_iota_eq_iota_U (X.U_iter_mem _ _), ← Function.iterate_succ_apply' X.U]
  rcases Nat.lt_or_ge (k : ℕ) X.n0 with hk | hk
  · exact X.gen_mem_stableLattice (⟨k + 1, by omega⟩, j)
  · have hk' : (k : ℕ) = X.n0 := le_antisymm (Nat.lt_succ_iff.mp k.2) hk
    rw [hk']
    refine X.ball_le (X.ι_mem (X.U_iter_mem _ _)) fun i => ?_
    change ‖algebraMap (polyradiusTateAlgebra C' g ρ) (tateGaussField C' g ρ) _‖ ≤ 1
    rw [norm_algebraMap_tateGaussField_eq_gaussNorm]
    exact X.decay j i

theorem Ut_mem_lattice {x : Fin n → tateGaussField C' g ρ} (hx : x ∈ X.LL) : X.GaussFieldExtendedOperator x ∈ X.LL := by
  induction hx using Submodule.span_induction with
  | mem x h =>
    obtain ⟨kj, rfl⟩ := h
    exact X.Ut_gen_mem_lattice kj
  | zero => rw [map_zero]; exact X.LL.zero_mem
  | add x y _ _ hx hy => rw [map_add]; exact X.LL.add_mem hx hy
  | smul a x hx' hx =>
    rw [gaussValuationSubring_smul, X.Ut_smul_leibniz _ (X.mem_V_of_mem_lattice hx')]
    refine X.LL.add_mem ?_ ?_
    · exact X.LL.smul_mem (⟨X.δ a.1, X.derivation_gaussValuationSubring a⟩ : gaussValuationSubring (C' := C') ρ) hx'
    · exact X.LL.smul_mem a hx

theorem lattice_coord_norm_bounded : ∃ Cb : ℝ, 0 ≤ Cb ∧ ∀ x ∈ X.LL, ∀ i, ‖x i‖ ≤ Cb := by
  refine ⟨∑ kj, ∑ i, ‖X.gen kj i‖, by positivity, fun x hx => ?_⟩
  induction hx using Submodule.span_induction with
  | mem x h =>
    obtain ⟨kj, rfl⟩ := h
    intro i
    exact (Finset.single_le_sum (f := fun i => ‖X.gen kj i‖) (fun _ _ => norm_nonneg _)
      (Finset.mem_univ i)).trans (Finset.single_le_sum (f := fun kj => ∑ i, ‖X.gen kj i‖)
      (fun _ _ => by positivity) (Finset.mem_univ kj))
  | zero => intro i; simp; positivity
  | add x y _ _ hx hy =>
    intro i
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hx i) (hy i))
  | smul a x _ hx =>
    intro i
    rw [gaussValuationSubring_smul, Pi.smul_apply, smul_eq_mul, norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) a.2).trans (hx i)

instance InstFiniteStableLattice : Module.Finite (gaussValuationSubring (C' := C') ρ) X.LL :=
  Module.Finite.span_of_finite _ (Set.finite_range _)

theorem stableLattice_torsion : Submodule.torsion (gaussValuationSubring (C' := C') ρ) X.LL = ⊥ := by
  rw [eq_bot_iff]
  intro x hx
  rw [Submodule.mem_torsion_iff] at hx
  obtain ⟨a, ha⟩ := hx
  rw [Submodule.mem_bot]
  have ha0 : (a : gaussValuationSubring (C' := C') ρ) ≠ 0 := nonZeroDivisors.ne_zero a.2
  have ha0' : (a : gaussValuationSubring (C' := C') ρ).1 ≠ 0 := fun h => ha0 (Subtype.ext h)
  have h2 : (a : gaussValuationSubring (C' := C') ρ).1 • (x : Fin n → tateGaussField C' g ρ) = 0 := by
    have := congrArg Subtype.val ha
    exact this
  exact Subtype.ext ((smul_eq_zero.mp h2).resolve_left ha0')

instance InstFlatStableLattice : Module.Flat (gaussValuationSubring (C' := C') ρ) X.LL :=
  (Module.Flat.flat_iff_torsion_eq_bot_of_isBezout).mpr X.stableLattice_torsion

instance InstFreeStableLattice : Module.Free (gaussValuationSubring (C' := C') ρ) X.LL := Module.free_of_flat_of_isLocalRing

theorem V_eq_span_col : X.V ≤ Submodule.span (tateGaussField C' g ρ) (Set.range fun j => X.ι (X.col j)) := by
  intro v hv
  rw [X.sum_col_of_mem hv]
  exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)

theorem finrank_V [CharZero C'] : Module.finrank (tateGaussField C' g ρ) X.V = m := by
  have hid : IsIdempotentElem X.eK.mulVecLin := by
    change X.eK.mulVecLin * X.eK.mulVecLin = X.eK.mulVecLin
    rw [Module.End.mul_eq_comp, ← Matrix.mulVecLin_mul, X.eK_mul_self]
  have htr := (LinearMap.IsIdempotentElem.isProj_range _ hid).trace
  rw [← Matrix.toLin'_apply', Matrix.trace_toLin'_eq] at htr
  have he : X.eK.trace = (m : tateGaussField C' g ρ) := by
    rw [eK, Matrix.trace, ← map_natCast (algebraMap (polyradiusTateAlgebra C' g ρ) (tateGaussField C' g ρ)), ← X.e_tr,
      Matrix.trace, map_sum]
    rfl
  rw [he, Matrix.toLin'_apply'] at htr
  have hinj : ∀ k : ℕ, (k : tateGaussField C' g ρ) = 0 → k = 0 := by
    intro k hk
    have h1 : (k : tateGaussField C' g ρ) = algebraMap (polyradiusTateAlgebra C' g ρ) (tateGaussField C' g ρ) (tateConst ρ (k : C')) := by
      rw [← map_natCast (algebraMap (polyradiusTateAlgebra C' g ρ) (tateGaussField C' g ρ))]
      congr 1
    have h2 := norm_algebraMap_tateConst ρ (k : C')
    rw [← h1, hk, norm_zero] at h2
    exact_mod_cast (norm_eq_zero.mp h2.symm)
  have : CharZero (tateGaussField C' g ρ) := charZero_of_inj_zero hinj
  exact_mod_cast htr.symm

theorem exists_basis [CharZero C'] : ∃ b : Fin m → (Fin n → tateGaussField C' g ρ),
    LinearIndependent (tateGaussField C' g ρ) b ∧ Submodule.span (tateGaussField C' g ρ) (Set.range b) = X.V ∧
      Submodule.span (gaussValuationSubring (C' := C') ρ) (Set.range b) = X.LL := by
  classical
  set B := Module.Free.chooseBasis (gaussValuationSubring (C' := C') ρ) X.LL
  set bb : Module.Free.ChooseBasisIndex (gaussValuationSubring (C' := C') ρ) X.LL → (Fin n → tateGaussField C' g ρ) :=
    fun i => (B i : Fin n → tateGaussField C' g ρ)
  have hliO : LinearIndependent (gaussValuationSubring (C' := C') ρ) bb :=
    B.linearIndependent.map' X.LL.subtype (Submodule.ker_subtype _)
  have hli : LinearIndependent (tateGaussField C' g ρ) bb :=
    (LinearIndependent.iff_fractionRing (gaussValuationSubring (C' := C') ρ) (tateGaussField C' g ρ)).mp hliO
  have hspO : Submodule.span (gaussValuationSubring (C' := C') ρ) (Set.range bb) = X.LL := by
    have : Set.range bb = X.LL.subtype '' Set.range B := by
      rw [← Set.range_comp]; rfl
    rw [this, Submodule.span_image, B.span_eq, Submodule.map_top, Submodule.range_subtype]
  have hsp : Submodule.span (tateGaussField C' g ρ) (Set.range bb) = X.V := by
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      exact X.mem_V_of_mem_lattice (B i).2
    · refine X.V_eq_span_col.trans ?_
      rw [Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      have h1 : X.ι (X.col j) ∈ Submodule.span (gaussValuationSubring (C' := C') ρ) (Set.range bb) := by
        rw [hspO]; exact X.gen_mem_stableLattice (0, j)
      exact Submodule.span_le_restrictScalars (gaussValuationSubring (C' := C') ρ) (tateGaussField C' g ρ) _ h1
  have hcard : Fintype.card (Module.Free.ChooseBasisIndex (gaussValuationSubring (C' := C') ρ) X.LL) = m := by
    have h1 := finrank_span_eq_card hli
    rw [hsp, X.finrank_V] at h1
    exact h1.symm
  set φ := Fintype.equivFinOfCardEq hcard
  refine ⟨bb ∘ φ.symm, hli.comp _ φ.symm.injective, ?_, ?_⟩
  · rw [Set.range_comp, Equiv.range_eq_univ, Set.image_univ, hsp]
  · rw [Set.range_comp, Equiv.range_eq_univ, Set.image_univ, hspO]

end gaussPointOperatorData

end

end AbsoluteGrothendieck.PadicPeriodAnalysis.CharacteristicPolynomial
