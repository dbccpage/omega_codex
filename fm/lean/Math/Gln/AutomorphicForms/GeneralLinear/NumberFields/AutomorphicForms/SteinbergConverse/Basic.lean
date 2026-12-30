import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.SteinbergConverse.StatementPart02
import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.CircleMethodZetaIntegrals.CuspFormComparison

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Topology
open scoped Classical ComplexConjugate Pointwise ENNReal NNReal ContDiff

noncomputable section
namespace GeneralLinearForms.Steinberg
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions
open GeneralLinearForms.AdelicAnalysis (ra)
open GeneralLinearForms.WhittakerRays (act IsUnramifiedCharacterOff)
open GeneralLinearForms.GodementJacquet (hh HasModerateGrowthOfOrder)
open GeneralLinearForms.ConverseTheoremPreliminaries (HasAddCharConductorMaximalIdeal Eqv InJ chi IsTrivialOffPlaces Cong)
open GeneralLinearForms.Main.Top
open scoped Matrix.Norms.Operator
namespace Base
variable {k : Type} [Field k] [NumberField k] {n : ℕ} (S : Finset (Pl k))

lemma infinitePart_cut (x : Ad k) : pinf (cut S x) = pinf x := rfl
lemma localPart_cut (v : Pl k) (x : Ad k) : pv v (cut S x) = if v ∈ S then 0 else pv v x := rfl
lemma cut_eq (x : Ad k) : cut S x = cut S 1 * x :=
  (adelic_analysis_basis_statement k).ext _ _ (by simp [infinitePart_cut]) fun v => by simp [localPart_cut]
lemma off_val (g : G k n) (a b) : (off S g).val a b = (1 : Matrix _ _ _) a b + cut S (g.val a b - (1 : Matrix _ _ _) a b) := rfl
lemma infiniteComponent_off (g : G k n) : glInfiniteComponent (off S g) = glInfiniteComponent g := by
  ext a b : 2; simp [glInfiniteComponent, off_val, infinitePart_cut, -map_sub, pinf.map_sub]
lemma localComponent_off (v : Pl k) (g : G k n) : gv v (off S g) = if v ∈ S then 1 else gv v g := by
  ext a b : 2; split_ifs with h <;> simp [gv, off_val, localPart_cut, h, one_apply, -map_sub, (pv v).map_sub, apply_ite (pv v)]
lemma off_eq {g : G k n} (h : ∀ v ∈ S, gv v g = 1) : off S g = g :=
  (adelicAnalysis_aux_three_holds k n).ext _ _ (infiniteComponent_off S g) fun v => by rw [localComponent_off]; split_ifs with e; exacts [(h v e).symm, rfl]
lemma det_localComponent (v : Pl k) (g : G k n) : (gv v g).val.det = pv v g.val.det := ((pv v).map_det g.val).symm
lemma det_ne (v : Pl k) (g : AdicGeneralLinear v n) : g.val.det ≠ 0 := (GeneralLinearGroup.det g).ne_zero
lemma cont_emb {A B : Type} [CommRing A] [CommRing B] [TopologicalSpace A] [TopologicalSpace B] [IsTopologicalRing A] [IsTopologicalRing B]
    (ι : A →ₙ+* B) (h : Continuous ι) : Continuous (emb (n := n) ι) :=
  Continuous.units_map _ (continuous_const.add ((continuous_id.sub continuous_const).matrix_map h))
lemma cont_off : Continuous (off (m := n) S) := cont_emb _ ((continuous_const_mul _).congr fun x => (cut_eq S x).symm)
lemma open_norm (v : Pl k) {r : ℝ} (hr : r ≠ 0) : IsOpen {x : v.adicCompletion k | ‖x‖ = r} := by
  have : IsUltrametricDist (v.adicCompletion k) := IsUltrametricDist.isUltrametricDist_of_forall_norm_add_le_max_norm
    fun x y => (((adelic_analysis_basis_statement k).nrm v x).2.2 y).2
  simpa [Metric.sphere] using IsUltrametricDist.isOpen_sphere (0 : v.adicCompletion k) hr
lemma q_pos (v : Pl k) : 0 < q v := Nat.cast_pos.2 (Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.2 v.ne_bot))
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

lemma scalarMatrix_val₃ {R : Type} [CommRing R] (z : Rˣ) : (blockScalarDiagonal n z : GL (Fin n) R).val = z.val • 1 := by
  ext a b; simp [blockScalarDiagonal, diagonal_apply, one_apply]
lemma scalarMatrix_mul₅ {R : Type} [CommRing R] (a b : Rˣ) : (blockScalarDiagonal n (a * b) : GL (Fin n) R) = blockScalarDiagonal n a * blockScalarDiagonal n b := by
  ext1; simp [scalarMatrix_val₃, smul_smul, mul_comm]
lemma continuous_scalarMatrix₃ : Continuous (blockScalarDiagonal n : (Ad k)ˣ → G k n) := Units.continuous_iff.2 ⟨by simp only [Function.comp_def, scalarMatrix_val₃]; fun_prop, by
  have : ∀ z : (Ad k)ˣ, (blockScalarDiagonal n z : G k n)⁻¹.val = (z⁻¹).val • 1 := fun z => scalarMatrix_val₃ z⁻¹
  simp only [this]; exact Units.continuous_coe_inv.smul continuous_const⟩
lemma localComponent_scalarMatrix (v : Pl k) (z : (Ad k)ˣ) : (gv v (blockScalarDiagonal n z : G k n)).val = pv v z.val • 1 := by
  ext a b; simp [gv, scalarMatrix_val₃, one_apply, apply_ite (pv v)]
lemma infiniteComponent_scalarMatrix (z : (Ad k)ˣ) : (glInfiniteComponent (blockScalarDiagonal n z : G k n)).val = pinf z.val • 1 := by
  ext a b : 1; simp [glInfiniteComponent, scalarMatrix_val₃, one_apply, apply_ite pinf]

lemma cont_jFin (v : Pl k) : Continuous (finitePlaceEmbedding v : AdicGeneralLinear v n → G k n) := cont_emb _ ((adelic_analysis_basis_statement k).cont.2.2 v).2
lemma scalarMatrix_commute₃ {R : Type} [CommRing R] (z : Rˣ) (g : GL (Fin n) R) : Commute (blockScalarDiagonal n z) g := Units.ext (by simp [scalarMatrix_val₃])
lemma detPos_eq (g : G k n) : RamanujanBound.Change.detPos g = -lnd g := by rw [RamanujanBound.Change.detPos, GaussianFoundations.Ideles.pos_mk, GaussianFoundations.Ideles.inorm_eq]; rfl
lemma off_off (g : G k n) : off S (off S g) = off S g := off_eq S fun v h => by simp [localComponent_off, h]
lemma off_on {T : Finset (Pl k)} (hT : T ⊆ S) {x : G k n} (h : IsTrivialOffPlaces T x) : off S x = 1 :=
  (adelicAnalysis_aux_three_holds k n).ext _ _ (by simp [infiniteComponent_off, h.1]) fun v => by
    rw [localComponent_off, map_one]; split_ifs with e; exacts [rfl, h.2 v fun c => e (hT c)]
lemma on_jFin {v : Pl k} (hv : v ∈ S) (x : AdicGeneralLinear v n) : IsTrivialOffPlaces S (finitePlaceEmbedding v x : G k n) :=
  ⟨((adelicAnalysis_aux_three_holds k n).jF v x).1, fun w hw => ((adelicAnalysis_aux_three_holds k n).jF v x).2.2 w fun e => hw (e ▸ hv)⟩
lemma off_jFin {v : Pl k} (hv : v ∉ S) (x : AdicGeneralLinear v n) : off S (finitePlaceEmbedding v x : G k n) = finitePlaceEmbedding v x :=
  off_eq S fun w hw => ((adelicAnalysis_aux_three_holds k n).jF v x).2.2 w fun e => hv (e ▸ hw)
lemma comm_off {T : Finset (Pl k)} (hT : T ⊆ S) {x : G k n} (h : IsTrivialOffPlaces T x) (y : G k n) : Commute x (off S y) :=
  (adelicAnalysis_aux_three_holds k n).ext _ _ (by simp [h.1]) fun v => by
    by_cases e : v ∈ S
    · simp [localComponent_off, e]
    · simp [h.2 v fun c => e (hT c)]
lemma comm_jFin {v : Pl k} {g : G k n} (h : gv v g = 1) (x : AdicGeneralLinear v n) : Commute g (finitePlaceEmbedding v x) := by
  have := comm_off {v} subset_rfl (on_jFin {v} (Finset.mem_singleton_self v) x) g
  rw [off_eq _ (by simpa using h)] at this; exact this.symm
lemma on_part (g : G k n) : IsTrivialOffPlaces S (g * (off S g)⁻¹) ∧ ∀ v ∈ S, gv v (g * (off S g)⁻¹) = gv v g :=
  ⟨⟨by simp [infiniteComponent_off], fun v h => by simp [localComponent_off, show v ∉ S from h]⟩, fun v h => by simp [localComponent_off, h]⟩
lemma uni_off {y : G k n} (h : Uni y) : Uni (off S y) := fun a b e => by
  rw [off_val, h a b e, one_apply, sub_self, map_zero, add_zero]
lemma exists_off_dia_eq_dia (z : (Ad k)ˣ) : ∃ w, off S (blockScalarDiagonal n z : G k n) = blockScalarDiagonal n w := by
  refine ⟨GeneralLinearGroup.det (off S (blockScalarDiagonal 1 z : G k 1)), Units.ext ?_⟩
  ext a b : 2
  by_cases e : a = b <;> simp [off_val, scalarMatrix_val₃, one_apply, e, -map_sub]
lemma near_off {ε : ℝ} {M : (Ad k)ˣ} {y : G k n} (h : Near Set.univ ε M y) : Near Set.univ ε M (off S y) :=
  ⟨infiniteComponent_off S y ▸ h.1, fun _ c => (c trivial).elim, fun v => by
    rw [localComponent_off]; split_ifs; exacts [⟨one_mem _, by simp⟩, h.2.2 v]⟩
lemma near_one {ε : ℝ} {y : G k n} : Near Set.univ ε 1 y ↔ ‖(glInfiniteComponent y).val - 1‖ ≤ ε ∧ ∀ v, gv v y ∈ KO v n := by
  refine ⟨fun h => ⟨h.1, fun v => (h.2.2 v).1⟩, fun h => ⟨h.1, fun _ c => (c trivial).elim, fun v => ⟨h.2 v, fun a b => ?_⟩⟩⟩
  rw [Matrix.sub_apply, sub_eq_add_neg]
  refine (((adelic_analysis_basis_statement k).nrm v _).2.2 _).2.trans (max_le ?_ ?_)
  · simpa using (((adelicAnalysis_aux_three_holds k n).ko v _).1 (h.2 v) a b).1
  · rw [one_apply]; split_ifs <;> simp
lemma fix_on {α : Type} (φ : G k n → α) {y : G k n} (h : IsTrivialOffPlaces S y) (hf : ∀ v ∈ S, ∀ g, φ (g * finitePlaceEmbedding v (gv v y)) = φ g) (g : G k n) : φ (g * y) = φ g := by
  induction S using Finset.induction_on generalizing y with
  | empty => rw [(off_eq ∅ (by simp)).symm.trans (off_on ∅ subset_rfl h), mul_one]
  | insert u S hu ih =>
    have J := (adelicAnalysis_aux_three_holds k n).jF u (gv u y)
    have e (v) (c : v ≠ u) : gv v (y * (finitePlaceEmbedding u (gv u y))⁻¹) = gv v y := by simp [J.2.2 v c]
    rw [← ih (y := y * (finitePlaceEmbedding u (gv u y))⁻¹) ⟨by simp [h.1, J.1], fun v c => ?_⟩ fun v c g => ?_, ← hf u (by simp) (g * (y * _))]
    · simp [mul_assoc]
    · by_cases d : v = u
      · subst d; simp [J.2.1]
      · rw [e v d]; exact h.2 v (by simpa [d] using c)
    · rw [e v (fun d => hu (d ▸ c))]; exact hf v (by simp [c]) g
lemma exists_mod (U : ∀ v : Pl k, Set (AdicGeneralLinear v n)) (hU : ∀ v ∈ S, U v ∈ 𝓝 1) :
    ∃ M, IsModulus₂ S M ∧ ∀ v ∈ S, ∀ x ∈ KO v n, (∀ a b, ‖(x.val - 1) a b‖ ≤ ‖pv v M.val‖) → x ∈ U v := by
  have C := adelicAnalysis_aux_three_holds k n
  obtain ⟨ε, M, hε, hM, h⟩ := C.nhd (⋂ v ∈ S, gv v ⁻¹' U v)
    ((biInter_finset_mem S).2 fun v hv => (C.cont.2.2 v).continuousAt.preimage_mem_nhds (by rw [map_one]; exact hU v hv)) S
  refine ⟨M, hM, fun v hv x hx e => ?_⟩
  have J := C.jF v x
  have := Set.mem_iInter₂.1 (h (finitePlaceEmbedding v x) ⟨by simp [J.1, hε.le], (on_jFin S hv x).2, fun w => ?_⟩) v hv
  · simpa [J.2.1] using this
  · by_cases d : w = v
    · subst d; rw [J.2.1]; exact ⟨hx, e⟩
    · rw [J.2.2 w d]; exact ⟨one_mem _, by simp⟩

variable (n) in
def IntegralAtPlacesSubgroup : Subgroup (G k n) := ⨅ v ∈ S, (KO v n).comap (gv v)
lemma mem_integralAtPlacesSubgroup {y : G k n} : y ∈ IntegralAtPlacesSubgroup n S ↔ ∀ v ∈ S, gv v y ∈ KO v n := by simp [IntegralAtPlacesSubgroup, Subgroup.mem_iInf]
lemma near_of_on {x : G k n} (h : IsTrivialOffPlaces S x) (hx : x ∈ IntegralAtPlacesSubgroup n S) : Near Set.univ 0 1 x :=
  near_one.2 ⟨by simp [h.1], fun v => by
    by_cases e : v ∈ S
    exacts [(mem_integralAtPlacesSubgroup S).1 hx v e, h.2 v e ▸ one_mem _]⟩
theorem idx [AdeleTopologyProperties k] (U : Subgroup (G k n)) (ho : IsOpen (U : Set (G k n))) (hU : ∀ y, off S y ∈ U) (hle : U ≤ IntegralAtPlacesSubgroup n S) :
    U.relIndex (IntegralAtPlacesSubgroup n S) ≠ 0 ∧ ∀ (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] (H : G k n → V), Integrable H .haar → (∀ y, H y ≠ 0 → y ∈ IntegralAtPlacesSubgroup n S) →
      (∀ x y, IsTrivialOffPlaces S x → x ∈ IntegralAtPlacesSubgroup n S → H (x * y) = H y) → ∫ y, H y ∂.haar = (U.relIndex (IntegralAtPlacesSubgroup n S) : ℝ) • ∫ y in U, H y ∂.haar := by
  let ι := IntegralAtPlacesSubgroup n S ⧸ U.subgroupOf (IntegralAtPlacesSubgroup n S)
  let x (c : ι) : G k n := c.out.1 * (off S c.out.1)⁻¹
  have hx (c) : IsTrivialOffPlaces S (x c) ∧ x c ∈ IntegralAtPlacesSubgroup n S := ⟨(on_part S _).1, mul_mem c.out.2 (inv_mem (hle (hU _)))⟩
  have key (c : ι) (y : IntegralAtPlacesSubgroup n S) : (x c)⁻¹ * y.1 ∈ U ↔ c = (y : ι) := by
    conv_rhs => rw [← c.out_eq', QuotientGroup.eq, Subgroup.mem_subgroupOf]
    simp only [x, _root_.mul_inv_rev, inv_inv, mul_assoc]
    exact U.mul_mem_cancel_left (hU _)
  have : DiscreteTopology (G k n ⧸ U) := QuotientGroup.discreteTopology ho
  have fin : Finite ι := by
    have f := (((reduction_theory_aux_two k n).cpt 1).image (QuotientGroup.continuous_mk (N := U))).finite_of_discrete
    refine Set.finite_univ_iff.1 (.of_injOn (f := fun c => (x c : G k n ⧸ U)) (fun c _ => Set.mem_image_of_mem _ fun a b => ?_) (fun c _ d _ e => ?_) f)
    · have K v := ((adelicAnalysis_aux_three_holds k n).ko v _).1 ((near_one.1 (near_of_on S (hx c).1 (hx c).2)).2 v) a b
      have e1 : pinf ((x c).val a b) = (1 : Matrix _ _ _) a b := congrArg (·.val a b) (hx c).1.1
      have e2 : pinf ((x c).inv a b) = (1 : Matrix _ _ _) a b := congrArg (·.inv a b) (hx c).1.1
      have l : ‖(1 : Matrix (Fin n) (Fin n) (EE k)) a b‖ ≤ 1 := by rw [one_apply]; split_ifs <;> simp
      exact ⟨⟨e1 ▸ l, fun v => (K v).1⟩, e2 ▸ l, fun v => (K v).2⟩
    · exact ((key c ⟨_, (hx d).2⟩).1 (QuotientGroup.eq.1 e)).trans ((key d ⟨_, (hx d).2⟩).1 (by simp)).symm
  refine ⟨Nat.card_pos.ne', fun V _ _ H hi hs hl => ?_⟩
  have := Fintype.ofFinite ι
  have mU : MeasurableSet (U : Set (G k n)) := ho.measurableSet
  have e : H = fun y => ∑ c : ι, (U : Set (G k n)).indicator H ((x c)⁻¹ * y) := funext fun y => by
    have t c : H ((x c)⁻¹ * y) = H y := by rw [← hl (x c) _ (hx c).1 (hx c).2, mul_inv_cancel_left]
    by_cases h : H y = 0
    · simp [Set.indicator, t, h]
    · have kk c : (x c)⁻¹ * y ∈ U ↔ _ := key c ⟨y, hs y h⟩
      simp only [Set.indicator, t, SetLike.mem_coe, kk]
      rw [Finset.sum_eq_single _ (fun c _ d => if_neg d) (by simp), if_pos rfl]
  rw [e, integral_finsetSum _ fun c _ => (hi.indicator mU).comp_mul_left _, ← e]
  simp only [integral_mul_left_eq_self, integral_indicator mU, Finset.sum_const, Finset.card_univ]
  rw [Nat.cast_smul_eq_nsmul, ← Nat.card_eq_fintype_card]; rfl

end Base
end GeneralLinearForms.Steinberg
