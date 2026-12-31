import Gln.ArtinConjecture.GaloisFields.Families.OccurrenceLocus.Main
set_option autoImplicit false
open Matrix TensorProduct
noncomputable section
namespace ArtinGaloisProofs.f6_64
open ArtinGalois.Fam ArtinGaloisProofs.f6_61

section gen
variable {T : Type} [CommRing T] {n m l : ℕ} (d : Matrix (Fin l) (Fin n) T) (e : Matrix (Fin n) (Fin m) T)

def NullHomotopicMatrices : Submodule T (Matrix (Fin n) (Fin n) T) where
  carrier := {U | ∃ (h0 : Matrix (Fin m) (Fin n) T) (h1 : Matrix (Fin n) (Fin l) T), U = e * h0 + h1 * d}
  add_mem' := fun {U V} ⟨a, b, h⟩ ⟨a', b', h'⟩ => ⟨a + a', b + b', by rw [h, h', Matrix.mul_add, Matrix.add_mul]; abel⟩
  zero_mem' := ⟨0, 0, by simp⟩
  smul_mem' := fun r U ⟨a, b, h⟩ => ⟨r • a, r • b, by rw [h, smul_add, Matrix.mul_smul, Matrix.smul_mul]⟩

theorem sub_mem_nullHomotopicMatrices_iff {U V : Matrix (Fin n) (Fin n) T} : U - V ∈ NullHomotopicMatrices d e ↔ Hom2 d e U V := Iff.rfl

end gen

variable {B : Base} {D : Datum B} {c : Coef B} (b : Bse D c) {n m l : ℕ} (G : Deg (bT D c) (bT D c) n m l)

theorem incl_levelwiseAlgebraMap_eq_algebraMap (s : bS D c) : b.incl (levelwiseAlgebraMap D c s) = algebraMap b.A b.T (b.s s) := by
  show (1 : b.A) ⊗ₜ[bS D c] (levelwiseAlgebraMap D c s) = (b.s s) ⊗ₜ[bS D c] (1 : bT D c)
  rw [show b.s s = s • (1 : b.A) from (mul_one (b.s s)).symm, smul_tmul,
    show (s • (1 : bT D c)) = levelwiseAlgebraMap D c s from mul_one (levelwiseAlgebraMap D c s)]

theorem tmul_eq (a : b.A) (t : bT D c) : a ⊗ₜ[bS D c] t = algebraMap b.A b.T a * b.incl t := by
  show a ⊗ₜ[bS D c] t = (a ⊗ₜ[bS D c] (1 : bT D c)) * ((1 : b.A) ⊗ₜ[bS D c] t)
  rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]

theorem smul_T (s : bS D c) (x : b.T) : s • x = b.incl (levelwiseAlgebraMap D c s) * x := by
  rw [Algebra.smul_def, incl_levelwiseAlgebraMap_eq_algebraMap]; rfl

abbrev MatricesModNullHomotopic : Type := Matrix (Fin n) (Fin n) b.T ⧸ NullHomotopicMatrices (G.d.map b.incl) (G.e.map b.incl)

theorem map_sub_mem_nullHomotopicMatrices {u v : Matrix (Fin n) (Fin n) (bT D c)} (h : Hom2 G.d G.e u v) :
    u.map b.incl - v.map b.incl ∈ NullHomotopicMatrices (G.d.map b.incl) (G.e.map b.incl) := by
  obtain ⟨h0, h1, h⟩ := h
  exact ⟨h0.map b.incl, h1.map b.incl, by
    rw [← Matrix.map_sub _ (map_sub b.incl), h, Matrix.map_add _ (map_add b.incl), Matrix.map_mul, Matrix.map_mul]⟩

def heckeOperatorModNullHomotopic (hs : ∀ s, Hom2 G.d G.e (G.op (levelwiseAlgebraMap D c s)) (levelwiseAlgebraMap D c s • G.P)) : bT D c →ₗ[bS D c] MatricesModNullHomotopic b G where
  toFun t := Submodule.Quotient.mk ((G.op t).map b.incl)
  map_add' t t' := by
    rw [← Submodule.Quotient.mk_add, Submodule.Quotient.eq, ← Matrix.map_add _ (map_add b.incl)]
    exact map_sub_mem_nullHomotopicMatrices b G (G.opAdd₂ t t')
  map_smul' s t := by
    rw [RingHom.id_apply, ← Submodule.Quotient.mk_smul, Submodule.Quotient.eq]
    have e1 : s • (G.op t).map b.incl = (levelwiseAlgebraMap D c s • G.op t).map b.incl := by
      ext i j; simp [smul_T, map_mul]
    rw [e1]
    refine map_sub_mem_nullHomotopicMatrices b G ?_
    obtain ⟨a, a', ha⟩ := G.opMul (levelwiseAlgebraMap D c s) t
    obtain ⟨k, k', hk⟩ := hs s
    obtain ⟨X, hX⟩ := G.operator_differential_compat t
    refine ⟨a + k * G.op t, a' + k' * X, ?_⟩
    have : G.op (s • t) - levelwiseAlgebraMap D c s • G.op t =
        (G.op (levelwiseAlgebraMap D c s * t) - G.op (levelwiseAlgebraMap D c s) * G.op t) + (G.op (levelwiseAlgebraMap D c s) - levelwiseAlgebraMap D c s • G.P) * G.op t := by
      rw [Matrix.sub_mul, Matrix.smul_mul, G.Pop, show s • t = levelwiseAlgebraMap D c s * t from rfl]; abel
    rw [this, ha, hk, Matrix.add_mul, Matrix.mul_assoc, Matrix.mul_assoc k', hX, ← Matrix.mul_assoc k',
      Matrix.mul_add, Matrix.add_mul]
    abel

def phi (hs : ∀ s, Hom2 G.d G.e (G.op (levelwiseAlgebraMap D c s)) (levelwiseAlgebraMap D c s • G.P)) : b.T →ₗ[b.A] MatricesModNullHomotopic b G :=
  LinearMap.liftBaseChange b.A (heckeOperatorModNullHomotopic b G hs)

theorem phi_fin [IsNoetherianRing b.A] (hs : ∀ s, Hom2 G.d G.e (G.op (levelwiseAlgebraMap D c s)) (levelwiseAlgebraMap D c s • G.P))
    (hop : ∀ t i j, ∃ s, levelwiseAlgebraMap D c s = G.op t i j) : Module.Finite b.A (LinearMap.range (phi b G hs)) := by
  let μ : Matrix (Fin n) (Fin n) b.A →ₗ[b.A] MatricesModNullHomotopic b G :=
    ((NullHomotopicMatrices (G.d.map b.incl) (G.e.map b.incl)).mkQ.restrictScalars b.A).comp (Algebra.linearMap b.A b.T).mapMatrix
  have hle : LinearMap.range (phi b G hs) ≤ LinearMap.range μ := by
    rintro _ ⟨z, rfl⟩
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add u v hu hv => rw [map_add]; exact add_mem hu hv
    | tmul a t =>
      rw [phi, LinearMap.liftBaseChange_tmul]
      refine Submodule.smul_mem _ _ ?_
      choose s hs' using hop t
      refine ⟨Matrix.of fun i j => b.s (s i j), ?_⟩
      show Submodule.Quotient.mk _ = Submodule.Quotient.mk _
      congr 1
      ext i j
      simp [← hs', incl_levelwiseAlgebraMap_eq_algebraMap]
  exact Module.Finite.of_injective (Submodule.inclusion hle) (Submodule.inclusion_injective hle)

variable {L : Type} [Field L] (y : b.T →+* L)

theorem phi_pt (hs : ∀ s, Hom2 G.d G.e (G.op (levelwiseAlgebraMap D c s)) (levelwiseAlgebraMap D c s • G.P))
    (hfac : G.Fac (y.comp b.incl) (RingHom.id _)) {z : b.T} (hz : phi b G hs z = 0) : y z = 0 := by
  set f := y.comp b.incl with hf
  let R (U : Matrix (Fin n) (Fin n) L) (a : Module.End L (G.OneDegreeCohomology f)) : Prop :=
    ∀ x : G.FixedCycles f, ∃ h : U *ᵥ x.1 ∈ G.FixedCycles f, a (Submodule.Quotient.mk x) = Submodule.Quotient.mk ⟨U *ᵥ x.1, h⟩
  have key : ∀ z, ∃ (U : Matrix (Fin n) (Fin n) b.T) (a : Module.End L (G.OneDegreeCohomology f)),
      Submodule.Quotient.mk U = phi b G hs z ∧ a - y z • 1 ∈ EigenDifferenceSpan (G.rho f) f ∧ R (U.map y) a := by
    intro z
    induction z using TensorProduct.induction_on with
    | zero => exact ⟨0, 0, by simp, by simp, fun x => ⟨by simp, by
        rw [LinearMap.zero_apply, eq_comm, Submodule.Quotient.mk_eq_zero]; simp⟩⟩
    | add u v hu hv =>
      obtain ⟨U, a, e, ha, hU⟩ := hu
      obtain ⟨V, a', e', ha', hV⟩ := hv
      refine ⟨U + V, a + a', by rw [Submodule.Quotient.mk_add, e, e', map_add], ?_, fun x => ?_⟩
      · rw [map_add, add_smul, add_sub_add_comm]; exact add_mem ha ha'
      · obtain ⟨h, hu⟩ := hU x
        obtain ⟨h', hv⟩ := hV x
        have he : (U + V).map y *ᵥ x.1 = U.map y *ᵥ x.1 + V.map y *ᵥ x.1 := by
          rw [Matrix.map_add _ (map_add y), add_mulVec]
        refine ⟨he ▸ add_mem h h', ?_⟩
        rw [LinearMap.add_apply, hu, hv, ← Submodule.Quotient.mk_add]
        exact congrArg _ (Subtype.ext he.symm)
    | tmul a t =>
      refine ⟨algebraMap b.A b.T a • (G.op t).map b.incl, y (algebraMap b.A b.T a) • G.rho f t, ?_, ?_, fun x => ?_⟩
      · rw [phi, LinearMap.liftBaseChange_tmul, Submodule.Quotient.mk_smul, algebraMap_smul]; rfl
      · rw [tmul_eq, map_mul, mul_smul]
        have := Submodule.smul_mem (EigenDifferenceSpan (G.rho f) f) (y (algebraMap b.A b.T a))
          (Submodule.subset_span (Set.mem_range_self t) : G.rho f t - f t • 1 ∈ EigenDifferenceSpan (G.rho f) f)
        convert this using 1
        exact (smul_sub _ _ _).symm
      · have he : (algebraMap b.A b.T a • (G.op t).map b.incl).map y *ᵥ x.1 =
            y (algebraMap b.A b.T a) • ((G.op t).map f *ᵥ x.1) := by
          rw [← smul_mulVec]; congr 1; ext i j; simp [map_mul, f]
        obtain ⟨h, e⟩ := G.rep_op f t x
        refine ⟨he ▸ Submodule.smul_mem _ _ h, ?_⟩
        rw [LinearMap.smul_apply, e, ← Submodule.Quotient.mk_smul]
        exact congrArg _ (Subtype.ext he.symm)
  obtain ⟨U, a, e, ha, hU⟩ := key z
  rw [hz, Submodule.Quotient.mk_eq_zero] at e
  obtain ⟨h0, h1, e⟩ := e
  have ha0 : a = 0 := LinearMap.ext fun q => by
    induction q using Submodule.Quotient.induction_on with | _ x =>
    obtain ⟨h, hx⟩ := hU x
    rw [hx, LinearMap.zero_apply, Submodule.Quotient.mk_eq_zero]
    refine ⟨h0.map y *ᵥ x.1, ?_⟩
    show _ = U.map y *ᵥ x.1
    have hd : (G.d.map b.incl).map y *ᵥ x.1 = 0 := by
      rw [Matrix.map_map]; exact ((G.mem_fixedCycles_iff f).1 x.2).1
    rw [e, Matrix.map_add _ (map_add y), Matrix.map_mul, Matrix.map_mul, add_mulVec, ← mulVec_mulVec, ← mulVec_mulVec,
      hd, mulVec_zero, add_zero, Matrix.map_map]
    rfl
  rw [ha0, zero_sub] at ha
  obtain ⟨q, hq, hq0⟩ := (G.fac_iff f (RingHom.id _)).1 hfac
  by_contra hμ
  refine hq0 (crit_conv (G.rho f) f ha (fun w hw => ?_) hq)
  rw [LinearMap.neg_apply, LinearMap.smul_apply, Module.End.one_apply, neg_eq_zero, smul_eq_zero] at hw
  exact hw.resolve_left hμ

variable {H : Type} (C : Cx D c H)

theorem exists_genEigenvector_of_occ (R : ℕ → ℕ) (hR : ∀ n i, C.rk n i ≤ R i) (hb : ∃ m, ∀ i, m < i → R i = 0) (f : bT D c →+* L)
    (i : ℕ) (h : C.OccursInDegree i f) : ∃ v : Fin (R i) → L,
      (paddedMatrixFamily (R i) (R i) fun n => (1 : Matrix (Fin (C.rk n i)) (Fin (C.rk n i)) (LevelWeightDiamondAlgebra D c n))).map f *ᵥ v = v ∧
      (paddedMatrixFamily (R i) (R (i + 1)) fun n => C.d n i).map f *ᵥ v = 0 ∧
      (∀ t : bT D c, ∃ k : ℕ, ((paddedMatrixFamily (R i) (R i) fun n => C.opT n (t.at n) i).map f -
        f t • (1 : Matrix (Fin (R i)) (Fin (R i)) L)) ^ k *ᵥ v ∈ (toM C R hR hb).Bd f i) ∧ v ∉ (toM C R hR hb).Bd f i := by
  obtain ⟨x, ⟨hd, hk⟩, hx⟩ := h
  refine ⟨ev0 (R i) x, ?_, ?_, fun t => ?_, fun h => hx ((bd_iff C R hR hb f i x).1 h)⟩
  · refine (pad_one f (hR · i) _).trans (congrArg _ (funext fun a => ?_))
    exact extendByZero_castLE (y_ind f (hR · i)).2 x a
  · refine (pad_mv f (hR · i) (hR · (i + 1)) _ x).trans ?_
    rw [show (matrixFamilyAtPoint f fun n => C.d n i) *ᵥ x = 0 from hd]
    funext a; simp [ev0]
  · obtain ⟨k, hk⟩ := hk t
    exact ⟨k, (op_mv C R hR f i t k x).symm ▸ (bd_iff C R hR hb f i _).2 hk⟩

def sAt (s : bS D c) (n : ℕ) : LevelWeightDiamondAlgebra D c n := (show ∀ n, LevelWeightDiamondAlgebra D c n from s) n

theorem pad_smul {rk : ℕ → ℕ} (a : ℕ) (s : bS D c) :
    paddedMatrixFamily a a (fun n => sAt s n • (1 : Matrix (Fin (rk n)) (Fin (rk n)) (LevelWeightDiamondAlgebra D c n))) =
      levelwiseAlgebraMap D c s • paddedMatrixFamily a a (fun n => (1 : Matrix (Fin (rk n)) (Fin (rk n)) (LevelWeightDiamondAlgebra D c n))) := by
  refine mat_ext fun n => ?_
  ext i j
  show dite _ _ _ = algebraMap (LevelWeightDiamondAlgebra D c n) (AbstractLevelHeckeAlgebra D c n) (sAt s n) * dite _ _ _
  split_ifs <;> simp

theorem op_image (R : ℕ → ℕ) (hR : ∀ n i, C.rk n i ≤ R i) (hb : ∃ m, ∀ i, m < i → R i = 0) (t : bT D c) (i : ℕ)
    (a a' : Fin (R i)) : ∃ s, levelwiseAlgebraMap D c s = (toM C R hR hb).op t i a a' := by
  refine ⟨show ∀ n, LevelWeightDiamondAlgebra D c n from fun n => f6_61.ext (RingHom.id _) (R i) (R i) (C.opT n (t.at n) i) a a', ext_of_forall_eval_eq fun n => ?_⟩
  show algebraMap (LevelWeightDiamondAlgebra D c n) (AbstractLevelHeckeAlgebra D c n) (dite _ _ _) = dite _ _ _
  split_ifs <;> simp

theorem chainHomotopic_op_smul_P (R : ℕ → ℕ) (hR : ∀ n i, C.rk n i ≤ R i) (hb : ∃ m, ∀ i, m < i → R i = 0) (s : bS D c) :
    ChainHomotopic (toM C R hR hb).d ((toM C R hR hb).op (levelwiseAlgebraMap D c s)) (fun i => levelwiseAlgebraMap D c s • (toM C R hR hb).P i) := by
  have := chainHomotopic_padM C R hR (fun n => C.opT n ((levelwiseAlgebraMap D c s).at n)) (fun n i => sAt s n • 1) fun n => C.opT_algebraMap n (sAt s n)
  simp only [pad_smul] at this
  exact this

theorem x_finite (hC : C.FamilyComplexHypotheses) [IsNoetherianRing b.A] : Module.Finite b.A (b.X C) := by
  obtain ⟨R0, hR0⟩ := hC.rankBounded
  obtain ⟨m, hm⟩ := C.bnd
  let R : ℕ → ℕ := fun j => if j ≤ m then R0 j else 0
  have hR : ∀ n j, C.rk n j ≤ R j := fun n j => by
    simp only [R]; split_ifs with hj
    · exact hR0 n j
    · exact (hm n j (by omega)).le
  have hb : ∃ m, ∀ i, m < i → R i = 0 := ⟨m, fun i hi => if_neg (by omega)⟩
  suffices h : ∃ I : Submodule b.A b.T, I ≤ (b.OccurringPointsIdeal C).restrictScalars b.A ∧ Module.Finite b.A (b.T ⧸ I) by
    obtain ⟨I, hI, hf⟩ := h
    exact Module.Finite.of_surjective (I.mapQ ((b.OccurringPointsIdeal C).restrictScalars b.A) LinearMap.id hI)
      (fun q => by induction q using Submodule.Quotient.induction_on with | _ x => exact ⟨Submodule.Quotient.mk x, rfl⟩)
  rcases hβ : D.β with _ | j
  · refine ⟨LinearMap.ker (phi b (deg0 (toM C R hR hb)) fun s => hom0 _ (chainHomotopic_op_smul_P C R hR hb s)), fun z hz => ?_, ?_⟩
    · refine Submodule.mem_sInf.2 ?_
      rintro P ⟨L, hL, y, rfl, hy⟩
      refine phi_pt b _ y _ ?_ hz
      rw [hβ] at hy
      obtain ⟨v, h1, h2, h3, h4⟩ := exists_genEigenvector_of_occ C R hR hb _ 0 hy
      have hB : (deg0 (toM C R hR hb)).OneDegreeBoundaries (y.comp b.incl) = (toM C R hR hb).Bd (y.comp b.incl) 0 := by
        show LinearMap.range ((0 : Matrix (Fin (R 0)) (Fin 0) (bT D c)).map (y.comp b.incl)).mulVecLin = ⊥
        rw [Matrix.map_zero _ (map_zero _), Matrix.mulVecLin_zero, LinearMap.range_zero]
      exact ⟨v, h1, h2, fun t => hB ▸ h3 t, hB ▸ h4⟩
    · have := phi_fin b (deg0 (toM C R hR hb)) (fun s => hom0 _ (chainHomotopic_op_smul_P C R hR hb s)) fun t i k => op_image C R hR hb t 0 i k
      exact Module.Finite.equiv (LinearMap.quotKerEquivRange _).symm
  · refine ⟨LinearMap.ker (phi b (degreeDatumSucc (toM C R hR hb) j) fun s => homotopic_degree_succ_of_chainHomotopic _ (chainHomotopic_op_smul_P C R hR hb s) j), fun z hz => ?_, ?_⟩
    · refine Submodule.mem_sInf.2 ?_
      rintro P ⟨L, hL, y, rfl, hy⟩
      refine phi_pt b _ y _ ?_ hz
      rw [hβ] at hy
      exact exists_genEigenvector_of_occ C R hR hb _ (j + 1) hy
    · have := phi_fin b (degreeDatumSucc (toM C R hR hb) j) (fun s => homotopic_degree_succ_of_chainHomotopic _ (chainHomotopic_op_smul_P C R hR hb s) j) fun t i k => op_image C R hR hb t (j + 1) i k
      exact Module.Finite.equiv (LinearMap.quotKerEquivRange _).symm

end ArtinGaloisProofs.f6_64
