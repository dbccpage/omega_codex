import Gln.AutomorphicForms.GeneralLinear.SpinorGroup.Statement

open Matrix Topology
open scoped Classical Matrix

noncomputable section
namespace GeneralLinearForms.Proofs₂.SpinorParabolicCoordinates
open RamanujanSelberg GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.SpinorDefinitions GeneralLinearForms.SpinorGroup

variable {R : Type} [CommRing R] [TopologicalSpace R] [IsTopologicalRing R] {n : ℕ} {d : Bool}

theorem continuous_orderedProduct {X : Type} [TopologicalSpace X] {γ : X → Fin n → SpinorMatrix R n} (hγ : ∀ i, Continuous fun x => γ x i)
    (I : Finset (Fin n)) : Continuous fun x => pr (γ x) I := by
  unfold pr
  exact continuous_list_prod _ fun i _ => hγ i

theorem continuous_rowMatrix {X : Type} [TopologicalSpace X] {γ : X → Fin n → SpinorMatrix R n} (hγ : ∀ i, Continuous fun x => γ x i) :
    Continuous fun x => cliffordProductRowMatrix (γ x) :=
  continuous_matrix fun A B => by
    simp only [cliffordProductRowMatrix, of_apply]
    exact (continuous_orderedProduct hγ _).matrix_elem _ _

theorem c_lc {X : Type} [TopologicalSpace X] (γ : Fin n → SpinorMatrix R n) {v : X → Fin n → R}
    (hv : ∀ i, Continuous fun x => v x i) : Continuous fun x => lc γ (v x) := by
  unfold lc
  exact continuous_finsetSum _ fun i _ => (hv i).smul continuous_const

theorem continuous_shortPart_apply (i : Fin n) : Continuous fun y : RadicalRoot d n → R => sh y i := by
  by_cases h : d = true
  · have e : (fun y : RadicalRoot d n → R => sh y i) = fun y => y ⟨(i, i), .inr ⟨rfl, h⟩⟩ := funext fun y => dif_pos h
    rw [e]; exact continuous_apply _
  · have e : (fun y : RadicalRoot d n → R => sh y i) = fun _ => 0 := funext fun y => dif_neg h
    rw [e]; exact continuous_const

theorem c_sh : Continuous fun y : RadicalRoot d n → R => sh y := continuous_pi fun i => continuous_shortPart_apply i

theorem c_sk : Continuous fun y : RadicalRoot d n → R => sk y := by
  refine continuous_matrix fun i j => ?_
  by_cases h1 : i < j
  · have e : (fun y : RadicalRoot d n → R => sk y i j) = fun y => y ⟨(i, j), .inl h1⟩ := funext fun y => by simp [sk, h1]
    rw [e]; exact continuous_apply _
  · by_cases h2 : j < i
    · have e : (fun y : RadicalRoot d n → R => sk y i j) = fun y => -y ⟨(j, i), .inl h2⟩ := funext fun y => by simp [sk, h1, h2]
      rw [e]; exact (continuous_apply _).neg
    · have e : (fun y : RadicalRoot d n → R => sk y i j) = fun _ => 0 := funext fun y => by simp [sk, h1, h2]
      rw [e]; exact continuous_const

theorem continuous_unipotentMatrix : Continuous fun x : RadicalRoot d n → R => nM x := by
  unfold nM
  refine Continuous.mul ?_ ?_
  · exact continuous_const.add ((c_lc (eM R) fun i => continuous_shortPart_apply i).mul continuous_const)
  · exact continuous_list_prod (f := fun α (x : RadicalRoot d n → R) => 1 + x α • (eM R α.1.1 * eM R α.1.2)) _
      fun α _ => continuous_const.add ((continuous_apply α).smul continuous_const)

theorem transposeInv_val {m : ℕ} (g : GL (Fin m) R) : (transposeInverse₃ g).val = ((g⁻¹).val)ᵀ := rfl

theorem lv_inv_val_eq_transpose_rowM (hmt : AllLeviEmbeddingProperties) (h : GL (Fin n) R) :
    ((lv h)⁻¹).val = (cliffordProductRowMatrix fun i => lc (fM R) ((transposeInverse₃ h).val i))ᵀ := by
  rw [← (hmt R n).val (transposeInverse₃ h), (hmt R n).tr h, transposeInv_val, transpose_transpose]

theorem continuous_leviEmbedding (hmt : AllLeviEmbeddingProperties) : Continuous (lv : GL (Fin n) R → SpinorGL R n) := by
  refine Units.continuous_iff.2 ⟨?_, ?_⟩
  · have e : (Units.val ∘ (lv : GL (Fin n) R → SpinorGL R n)) = fun h => cliffordProductRowMatrix fun i => lc (fM R) (h.val i) :=
      funext fun h => (hmt R n).val h
    rw [e]; exact continuous_rowMatrix fun i => c_lc _ fun j => Units.continuous_val.matrix_elem i j
  · have e : (fun h : GL (Fin n) R => ((lv h)⁻¹).val) = fun h => (cliffordProductRowMatrix fun i => lc (fM R) ((transposeInverse₃ h).val i))ᵀ :=
      funext fun h => lv_inv_val_eq_transpose_rowM hmt h
    rw [e]
    exact (continuous_rowMatrix fun i => c_lc _ fun j => (Units.continuous_coe_inv.matrix_transpose).matrix_elem i j).matrix_transpose

theorem c_nn (hnn : St_nn) : Continuous (nn : (RadicalRoot d n → R) → SpinorGL R n) := by
  refine Units.continuous_iff.2 ⟨?_, ?_⟩
  · have e : (Units.val ∘ (nn : (RadicalRoot d n → R) → SpinorGL R n)) = fun x => nM x := funext fun x => ((hnn R n d).val x).1
    rw [e]; exact continuous_unipotentMatrix
  · have e : (fun x : RadicalRoot d n → R => ((nn x)⁻¹).val) = fun x => nM (-x) :=
      funext fun x => by rw [((hnn R n d).val x).2, ((hnn R n d).val (-x)).1]
    rw [e]; exact continuous_unipotentMatrix.comp continuous_neg

theorem spinScalar_inv_val (hmt : AllLeviEmbeddingProperties) (z : Rˣ) : (((blockScalarDiagonal (2 ^ n) z : SpinorGL R n))⁻¹).val = (z⁻¹).val • 1 := by
  have h1 := ((hmt R n).mem false 1 z⁻¹).2.2.1
  have h2 := ((hmt R n).mem false 1 z).2.2.2.2 z⁻¹
  have h3 := ((hmt R n).mem false 1 1).2.2.1
  have h4 : (blockScalarDiagonal (2 ^ n) (1 : Rˣ) : SpinorGL R n) = 1 := Units.ext (by rw [h3]; simp)
  rw [mul_inv_cancel, h4] at h2
  rw [← h1, inv_eq_of_mul_eq_one_right h2.symm]

theorem continuous_spinScalar (hmt : AllLeviEmbeddingProperties) : Continuous fun t : Rˣ => (blockScalarDiagonal (2 ^ n) t : SpinorGL R n) := by
  refine Units.continuous_iff.2 ⟨?_, ?_⟩
  · have e : (Units.val ∘ fun t : Rˣ => (blockScalarDiagonal (2 ^ n) t : SpinorGL R n)) = fun t => t.val • (1 : SpinorMatrix R n) :=
      funext fun t => ((hmt R n).mem false 1 t).2.2.1
    rw [e]; exact Units.continuous_val.smul continuous_const
  · have e : (fun t : Rˣ => (((blockScalarDiagonal (2 ^ n) t : SpinorGL R n))⁻¹).val) = fun t => (t⁻¹).val • (1 : SpinorMatrix R n) :=
      funext fun t => spinScalar_inv_val hmt t
    rw [e]; exact Units.continuous_coe_inv.smul continuous_const

theorem c_act : Continuous fun p : GL (Fin n) R × (RadicalRoot d n → R) => act p.1 p.2 := by
  refine continuous_pi fun α => ?_
  have cv : Continuous fun p : GL (Fin n) R × (RadicalRoot d n → R) => p.1.val := Units.continuous_val.comp continuous_fst
  by_cases h : α.1.1 = α.1.2
  · have e : (fun p : GL (Fin n) R × (RadicalRoot d n → R) => act p.1 p.2 α) = fun p => (p.1.val *ᵥ sh p.2) α.1.1 :=
      funext fun p => if_pos h
    rw [e]
    exact (continuous_apply α.1.1).comp (cv.matrix_mulVec (c_sh.comp continuous_snd))
  · have e : (fun p : GL (Fin n) R × (RadicalRoot d n → R) => act p.1 p.2 α) =
        fun p => (p.1.val * sk p.2 * p.1.valᵀ) α.1.1 α.1.2 := funext fun p => if_neg h
    rw [e]
    exact ((cv.mul (c_sk.comp continuous_snd)).mul cv.matrix_transpose).matrix_elem _ _

theorem continuous_bracket {X : Type} [TopologicalSpace X] {x y : X → RadicalRoot d n → R} (hx : Continuous x) (hy : Continuous y) :
    Continuous fun p => br (x p) (y p) := by
  refine continuous_pi fun α => ?_
  show Continuous fun p => sh (x p) α.1.2 * sh (y p) α.1.1 - sh (x p) α.1.1 * sh (y p) α.1.2
  exact (((continuous_shortPart_apply _).comp hx).mul ((continuous_shortPart_apply _).comp hy)).sub (((continuous_shortPart_apply _).comp hx).mul ((continuous_shortPart_apply _).comp hy))

theorem continuous_parabolicCoordinates_mul : Continuous fun p : ParabolicCoordinates d n R × ParabolicCoordinates d n R => parabolicCoordinatesMul p.1 p.2 := by
  have ca : Continuous fun p : ParabolicCoordinates d n R × ParabolicCoordinates d n R => act p.1.2.2 p.2.1 :=
    c_act.comp ((continuous_snd.comp (continuous_snd.comp continuous_fst)).prodMk (continuous_fst.comp continuous_snd))
  have c1 : Continuous fun p : ParabolicCoordinates d n R × ParabolicCoordinates d n R => p.1.1 := continuous_fst.comp continuous_fst
  show Continuous fun p : ParabolicCoordinates d n R × ParabolicCoordinates d n R =>
    (p.1.1 + act p.1.2.2 p.2.1 + br p.1.1 (act p.1.2.2 p.2.1), p.1.2.1 * p.2.2.1, p.1.2.2 * p.2.2.2)
  exact ((c1.add ca).add (continuous_bracket c1 ca)).prodMk
    (((continuous_fst.comp (continuous_snd.comp continuous_fst)).mul
      (continuous_fst.comp (continuous_snd.comp continuous_snd))).prodMk
     ((continuous_snd.comp (continuous_snd.comp continuous_fst)).mul
      (continuous_snd.comp (continuous_snd.comp continuous_snd))))

theorem continuous_parabolicElement (hmt : AllLeviEmbeddingProperties) (hnn : St_nn) : Continuous (pp : ParabolicCoordinates d n R → SpinorGL R n) := by
  have : Continuous fun a : ParabolicCoordinates d n R => nn a.1 * blockScalarDiagonal (2 ^ n) a.2.1 * lv a.2.2 :=
    (((c_nn hnn).comp continuous_fst).mul ((continuous_spinScalar hmt).comp (continuous_fst.comp continuous_snd))).mul
      ((continuous_leviEmbedding hmt).comp (continuous_snd.comp continuous_snd))
  exact this

def rb (d : Bool) (A : SpinorMatrix R n) : SpinorMatrix R n := lc (eM R) (fun i => A (ix n {i}) (oo n)) +
  lc (fM R) (fun i => A (oo n) (ix n {i})) + (if d then A (oo n) (oo n) else 0) • pM R n

omit [TopologicalSpace R] [IsTopologicalRing R] in
theorem inV_iff_eq_rb (hrel : St_rel) (A : SpinorMatrix R n) : InV d A ↔ A = rb d A := by
  constructor
  · rintro ⟨x, y, t, hA, ht⟩
    obtain ⟨h1, h2⟩ := (hrel R n).co x y t A hA
    have ex : (fun i => A (ix n {i}) (oo n)) = x := funext fun i => (h2 i).2
    have ey : (fun i => A (oo n) (ix n {i})) = y := funext fun i => (h2 i).1
    have et : (if d then A (oo n) (oo n) else 0) = t := by cases d <;> simp [h1, ht]
    rw [rb, ex, ey, et]; exact hA
  · intro h
    exact ⟨_, _, if d then A (oo n) (oo n) else 0, h, fun hd => by simp [hd]⟩

theorem continuous_rb (d : Bool) : Continuous (rb (R := R) (n := n) d) := by
  unfold rb
  refine ((c_lc _ fun i => continuous_id.matrix_elem _ _).add (c_lc _ fun i => continuous_id.matrix_elem _ _)).add ?_
  cases d
  · simpa using continuous_const
  · exact (continuous_id.matrix_elem (oo n) (oo n)).smul continuous_const

omit [TopologicalSpace R] [IsTopologicalRing R] in
theorem inV_add {A B : SpinorMatrix R n} (hA : InV d A) (hB : InV d B) : InV d (A + B) := by
  obtain ⟨x, y, t, rfl, ht⟩ := hA
  obtain ⟨x', y', t', rfl, ht'⟩ := hB
  refine ⟨x + x', y + y', t + t', ?_, fun hd => by rw [ht hd, ht' hd, add_zero]⟩
  simp only [lc, Pi.add_apply, add_smul, Finset.sum_add_distrib]; abel

omit [TopologicalSpace R] [IsTopologicalRing R] in
theorem inV_smul (c : R) {A : SpinorMatrix R n} (hA : InV d A) : InV d (c • A) := by
  obtain ⟨x, y, t, rfl, ht⟩ := hA
  refine ⟨c • x, c • y, c * t, ?_, fun hd => by rw [ht hd, mul_zero]⟩
  simp only [lc, Pi.smul_apply, smul_eq_mul, mul_smul, smul_add, Finset.smul_sum]

omit [TopologicalSpace R] [IsTopologicalRing R] in
theorem inV_zero : InV d (0 : SpinorMatrix R n) := ⟨0, 0, 0, by simp [lc], fun _ => rfl⟩

omit [TopologicalSpace R] [IsTopologicalRing R] in
theorem inV_sum (s : Finset (Fin n)) {F : Fin n → SpinorMatrix R n} (h : ∀ i, InV d (F i)) : InV d (∑ i ∈ s, F i) :=
  Finset.sum_induction _ (InV d) (fun _ _ => inV_add) inV_zero fun i _ => h i

omit [TopologicalSpace R] [IsTopologicalRing R] in
theorem inV_mul_mul_of_generators (P Q : SpinorMatrix R n) (he : ∀ i, InV d (P * eM R i * Q)) (hf : ∀ i, InV d (P * fM R i * Q))
    (hp : InV d (P * (if d then pM R n else 0) * Q)) {A : SpinorMatrix R n} (hA : InV d A) : InV d (P * A * Q) := by
  obtain ⟨x, y, t, rfl, ht⟩ := hA
  have e : t • pM R n = t • (if d then pM R n else 0) := by cases d <;> simp [ht]
  rw [e]
  simp only [lc, mul_add, add_mul, Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc]
  exact inV_add (inV_add (inV_sum _ fun i => inV_smul _ (he i)) (inV_sum _ fun i => inV_smul _ (hf i))) (inV_smul _ hp)

def GeneratorsMapIntoSpan (d : Bool) (P Q : SpinorMatrix R n) : Prop :=
  (∀ i, InV d (P * eM R i * Q) ∧ InV d (P * fM R i * Q)) ∧ InV d (P * (if d then pM R n else 0) * Q)

omit [TopologicalSpace R] [IsTopologicalRing R] in
theorem generators_inV : (∀ i, InV d (eM R i : SpinorMatrix R n) ∧ InV d (fM R i)) ∧ InV d (if d then pM R n else (0 : SpinorMatrix R n)) := by
  refine ⟨fun i => ⟨⟨Pi.single i 1, 0, 0, ?_, fun _ => rfl⟩, ⟨0, Pi.single i 1, 0, ?_, fun _ => rfl⟩⟩, ?_⟩
  · simp [lc, Pi.single_apply]
  · simp [lc, Pi.single_apply]
  · cases d
    · simpa using (inV_zero (d := false) (R := R) (n := n))
    · exact ⟨0, 0, 1, by simp [lc], fun h => by simp at h⟩

omit [TopologicalSpace R] [IsTopologicalRing R] in
theorem mem_spinorGroup_iff_generatorsMapIntoSpan (g : SpinorGL R n) : g ∈ SpinorNormaliser R n d ↔ GeneratorsMapIntoSpan d (g⁻¹).val g.val ∧ GeneratorsMapIntoSpan d g.val (g⁻¹).val := by
  have hG := generators_inV (R := R) (n := n) (d := d)
  constructor
  · intro hg
    have hg' : ∀ A, InV d A ↔ InV d ((g⁻¹).val * A * g.val) := hg
    have h1 : ∀ A, InV d A → InV d ((g⁻¹).val * A * g.val) := fun A hA => (hg' A).1 hA
    have h2 : ∀ A, InV d A → InV d (g.val * A * (g⁻¹).val) := fun A hA =>
      (hg' _).2 (by simpa [mul_assoc] using hA)
    exact ⟨⟨fun i => ⟨h1 _ (hG.1 i).1, h1 _ (hG.1 i).2⟩, h1 _ hG.2⟩,
      ⟨fun i => ⟨h2 _ (hG.1 i).1, h2 _ (hG.1 i).2⟩, h2 _ hG.2⟩⟩
  · rintro ⟨⟨a1, a2⟩, ⟨b1, b2⟩⟩
    show ∀ A, InV d A ↔ InV d ((g⁻¹).val * A * g.val)
    intro A
    constructor
    · exact inV_mul_mul_of_generators _ _ (fun i => (a1 i).1) (fun i => (a1 i).2) a2
    · intro hA
      have := inV_mul_mul_of_generators _ _ (fun i => (b1 i).1) (fun i => (b1 i).2) b2 hA
      simpa [mul_assoc] using this

theorem isClosed_setOf_inV [T2Space R] {X : Type} [TopologicalSpace X] (hrel : St_rel) {F : X → SpinorMatrix R n}
    (hF : Continuous F) : IsClosed {x | InV d (F x)} := by
  have e : {x | InV d (F x)} = {x | F x = rb d (F x)} := Set.ext fun x => inV_iff_eq_rb hrel (F x)
  rw [e]; exact isClosed_eq hF ((continuous_rb d).comp hF)

theorem isClosed_spinorGroup [T2Space R] (hrel : St_rel) : IsClosed (SpinorNormaliser R n d : Set (SpinorGL R n)) := by
  have e : (SpinorNormaliser R n d : Set (SpinorGL R n)) = {g | GeneratorsMapIntoSpan d (g⁻¹).val g.val ∧ GeneratorsMapIntoSpan d g.val (g⁻¹).val} :=
    Set.ext fun g => mem_spinorGroup_iff_generatorsMapIntoSpan g
  rw [e]
  have cv : Continuous fun g : SpinorGL R n => g.val := Units.continuous_val
  have ci : Continuous fun g : SpinorGL R n => (g⁻¹).val := Units.continuous_coe_inv
  simp only [GeneratorsMapIntoSpan, Set.ofPred_and, Set.ofPred_forall]
  exact ((isClosed_iInter fun i => (isClosed_setOf_inV hrel ((ci.mul continuous_const).mul cv)).inter
      (isClosed_setOf_inV hrel ((ci.mul continuous_const).mul cv))).inter (isClosed_setOf_inV hrel ((ci.mul continuous_const).mul cv))).inter
    ((isClosed_iInter fun i => (isClosed_setOf_inV hrel ((cv.mul continuous_const).mul ci)).inter
      (isClosed_setOf_inV hrel ((cv.mul continuous_const).mul ci))).inter (isClosed_setOf_inV hrel ((cv.mul continuous_const).mul ci)))

end GeneralLinearForms.Proofs₂.SpinorParabolicCoordinates
