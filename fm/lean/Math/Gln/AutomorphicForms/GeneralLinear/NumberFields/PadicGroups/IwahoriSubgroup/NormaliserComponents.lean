import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.SteinbergParameters.Steps

open NumberField IsDedekindDomain Filter RamanujanSelberg Matrix MeasureTheory Topology
open scoped Classical

noncomputable section
namespace GeneralLinearForms.JacquetLanglandsSteinberg.IwahoriNormaliser
open GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.Steinberg GeneralLinearForms.Main.Top
variable {k : Type} [Field k] [NumberField k] {n : ℕ} (S : Finset (Pl k))

lemma infiniteComponent_cut (x : Ad k) : pinf (cut S x) = pinf x := rfl
lemma finiteComponent_cut (v : Pl k) (x : Ad k) : pv v (cut S x) = if v ∈ S then 0 else pv v x := rfl
lemma cut_eq (x : Ad k) : cut S x = cut S 1 * x :=
  (adelic_analysis_basis_statement k).ext _ _ (by simp [infiniteComponent_cut]) fun v => by simp [finiteComponent_cut]
lemma off_val (g : G k n) (a b) : (off S g).val a b = (1 : Matrix _ _ _) a b + cut S (g.val a b - (1 : Matrix _ _ _) a b) := rfl
lemma infinitePart_off (g : G k n) : glInfiniteComponent (off S g) = glInfiniteComponent g := by
  ext a b : 2; simp [glInfiniteComponent, off_val, infiniteComponent_cut, -map_sub, pinf.map_sub]
lemma localPart_off (v : Pl k) (g : G k n) : gv v (off S g) = if v ∈ S then 1 else gv v g := by
  ext a b : 2; split_ifs with h <;> simp [gv, off_val, finiteComponent_cut, h, one_apply, -map_sub, (pv v).map_sub, apply_ite (pv v)]
lemma off_eq {g : G k n} (h : ∀ v ∈ S, gv v g = 1) : off S g = g :=
  (adelicAnalysis_aux_three_holds k n).ext _ _ (infinitePart_off S g) fun v => by rw [localPart_off]; split_ifs with e; exacts [(h v e).symm, rfl]
lemma mem_range (g : G k n) : g ∈ (off S).range ↔ ∀ v ∈ S, gv v g = 1 :=
  ⟨fun ⟨x, e⟩ v h => by simp [← e, localPart_off, h], fun h => ⟨g, off_eq S h⟩⟩
lemma det_localPart (v : Pl k) (g : G k n) : (gv v g).val.det = pv v g.val.det := ((pv v).map_det g.val).symm
lemma det_ne (v : Pl k) (g : AdicGeneralLinear v n) : g.val.det ≠ 0 := (GeneralLinearGroup.det g).ne_zero
lemma ord (g : G k n) (v : S) (j : ℤ) : (nu n S g).2.toAdd v = j ↔ ‖(gv v.1 g).val.det‖ = q v.1 ^ (-j) := by
  rw [← ((adelic_analysis_basis_statement k).nrm v.1 _).2.1]
  have h : Valued.v (gv v.1 g).val.det ≠ 0 := (Valuation.ne_zero_iff _).2 (det_ne _ _)
  change -WithZero.log (Valued.v (pv v.1 g.val.det)) = j ↔ _
  rw [← det_localPart, neg_eq_iff_eq_neg]
  exact ⟨fun e => by rw [← e, WithZero.exp_log h], fun e => by rw [e, WithZero.log_exp]⟩
lemma nu_ext {g h : G k n} (e : glInfiniteComponent g = glInfiniteComponent h) (e' : ∀ v ∉ S, gv v g = gv v h) (e'' : ∀ v ∈ S, ‖(gv v g).val.det‖ = ‖(gv v h).val.det‖) :
    nu n S g = nu n S h := by
  refine Prod.ext (Subtype.ext ((adelicAnalysis_aux_three_holds k n).ext (off S g) (off S h) (by simp [infinitePart_off, e]) fun v => ?_)) (funext fun v => ?_)
  · simp only [localPart_off]; split_ifs with c; exacts [rfl, e' v c]
  · exact (ord S g v _).2 ((e'' v v.2).trans ((ord S h v _).1 rfl))

lemma cont_emb {A B : Type} [CommRing A] [CommRing B] [TopologicalSpace A] [TopologicalSpace B] [IsTopologicalRing A] [IsTopologicalRing B]
    (ι : A →ₙ+* B) (h : Continuous ι) : Continuous (emb (n := n) ι) :=
  Continuous.units_map _ (continuous_const.add ((continuous_id.sub continuous_const).matrix_map h))
lemma cont_off : Continuous (off (n := n) S) := cont_emb _ ((continuous_const_mul _).congr fun x => (cut_eq S x).symm)
lemma open_norm (v : Pl k) {r : ℝ} (hr : r ≠ 0) : IsOpen {x : v.adicCompletion k | ‖x‖ = r} := by
  have : IsUltrametricDist (v.adicCompletion k) := IsUltrametricDist.isUltrametricDist_of_forall_norm_add_le_max_norm
    fun x y => (((adelic_analysis_basis_statement k).nrm v x).2.2 y).2
  simpa [Metric.sphere] using IsUltrametricDist.isOpen_sphere (0 : v.adicCompletion k) hr
lemma q_pos (v : Pl k) : 0 < q v := Nat.cast_pos.2 (Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.2 v.ne_bot))
lemma cont_nu : Continuous (nu n S) := by
  refine ((cont_off S).subtype_mk _).prodMk (continuous_ofAdd.comp (continuous_pi fun v => continuous_discrete_rng.2 fun j => ?_))
  convert (open_norm v.1 (zpow_ne_zero (-j) (q_pos v.1).ne')).preimage
    (Units.continuous_val.comp ((adelicAnalysis_aux_three_holds k n).cont.2.2 v.1)).matrix_det using 1
  ext g; exact ord S g v j

lemma sec : ∃ σ : (∀ v : Pl k, AdicGeneralLinear v n) → G k n, Continuous σ ∧ ∀ f, glInfiniteComponent (σ f) = 1 ∧ ∀ v, gv v (σ f) = if v ∈ S then f v else 1 := by
  induction S using Finset.induction_on with
  | empty => exact ⟨1, continuous_const, by simp⟩
  | insert u S hu ih =>
    obtain ⟨σ, c, h⟩ := ih
    have J := (adelicAnalysis_aux_three_holds k n).jF u
    refine ⟨fun f => finitePlaceEmbedding u (f u) * σ f, ((cont_emb _ ((adelic_analysis_basis_statement k).cont.2.2 u).2).comp (continuous_apply u)).mul c, fun f => ⟨by simp [h, J], fun v => ?_⟩⟩
    by_cases e : v = u
    · subst e; simp [h, J, hu]
    · simp [h, (J _).2.2 v e, e]

lemma scalarUnit_val_eq_smul_one_commRing {R : Type} [CommRing R] (z : Rˣ) : (blockScalarDiagonal n z : GL (Fin n) R).val = z.val • 1 := by
  ext a b; simp [blockScalarDiagonal, diagonal_apply, one_apply]
lemma scalarMatrix_map_mul₂ {R : Type} [CommRing R] (a b : Rˣ) : (blockScalarDiagonal n (a * b) : GL (Fin n) R) = blockScalarDiagonal n a * blockScalarDiagonal n b := by
  ext1; simp [scalarUnit_val_eq_smul_one_commRing, smul_smul, mul_comm]
lemma continuous_scalarMatrix₂ : Continuous (blockScalarDiagonal n : (Ad k)ˣ → G k n) := Units.continuous_iff.2 ⟨by simp only [Function.comp_def, scalarUnit_val_eq_smul_one_commRing]; fun_prop, by
  have : ∀ z : (Ad k)ˣ, (blockScalarDiagonal n z : G k n)⁻¹.val = (z⁻¹).val • 1 := fun z => scalarUnit_val_eq_smul_one_commRing z⁻¹
  simp only [this]; exact Units.continuous_coe_inv.smul continuous_const⟩
lemma localPart_scalarMatrix (v : Pl k) (z : (Ad k)ˣ) : (gv v (blockScalarDiagonal n z : G k n)).val = pv v z.val • 1 := by
  ext a b; simp [gv, scalarUnit_val_eq_smul_one_commRing, one_apply, apply_ite (pv v)]
lemma infinitePart_scalarMatrix (z : (Ad k)ˣ) : (glInfiniteComponent (blockScalarDiagonal n z : G k n)).val = pinf z.val • 1 := by
  ext a b : 1; simp [glInfiniteComponent, scalarUnit_val_eq_smul_one_commRing, one_apply, apply_ite pinf]

end GeneralLinearForms.JacquetLanglandsSteinberg.IwahoriNormaliser
