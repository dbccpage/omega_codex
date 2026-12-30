import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.SteinbergParameters.Steps
import Gln.AutomorphicForms.GeneralLinear.NumberFields.TraceFormula.LatticeComparison.CentralCyclicEnlargement

open NumberField IsDedekindDomain Filter RamanujanSelberg Matrix Topology Polynomial
open scoped Classical

noncomputable section
namespace GeneralLinearForms.JacquetLanglandsSteinberg
open GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.Steinberg GeneralLinearForms.Main.Top
open SteinbergRankThree.Statement (Adeles)
variable {k : Type} [Field k] [NumberField k] [AdeleTopologyProperties k] {n : ℕ} {S : Finset (Pl k)} (N : IwahoriNormaliserMapRules n S)
include N

lemma mem_one_iff (u : G k n) : u ∈ G1 n S ∧ nu n S u ∈ U1 n S ↔ ∀ v ∈ S, gv v u ∈ piI v n 1 := by
  rw [N.mem]
  refine ⟨fun ⟨h, e⟩ v hv => ?_, fun h => ⟨fun v hv => ⟨1, h v hv⟩, funext fun v => (N.ord u v 1).2 (h v v.2).1⟩⟩
  obtain ⟨j, hj⟩ := h v hv
  rwa [← show j = 1 from ((N.ord u ⟨v, hv⟩ j).2 hj.1).symm.trans (congrFun e _)]

omit N in
lemma U1_conj (u x : AwayPartTimesOrders n S) : x⁻¹ * u * x ∈ U1 n S ↔ u ∈ U1 n S := by simp [U1]

lemma ell_iff (I : ∀ v : Pl k, IwahoriCosetRules v n) (γ : GL (Fin n) k) : Ell rat (nu n S) (G1 n S) (U1 n S) γ ↔ IsEisensteinOnPlaces n S γ := by
  have e : ∀ v : Pl k, (gv v (rat γ)).val.charpoly = γ.val.charpoly.map (algebraMap k _) := fun v => by rw [← charpoly_map]; rfl
  refine ⟨fun ⟨h, x, hx⟩ v hv => ?_, fun h => ?_⟩
  · have := (I v).eis _ ((mem_one_iff N _).1 ⟨hx, by simpa [U1_conj] using h⟩ v hv)
    simpa [charpoly_units_conj', e] using this
  · choose! g hg using fun v hv => (I v).into _ (e v ▸ h v hv)
    obtain ⟨x, -, hx⟩ := (adelicAnalysis_aux_three_holds k n).ex 1 (fun v => if v ∈ S then g v else 1)
      (S.eventually_cofinite_notMem.mono fun v hv => by simp [hv])
    have := (mem_one_iff N (x⁻¹ * rat γ * x)).2 fun v hv => by simpa [hx, hv] using hg v hv
    exact ⟨by simpa [U1_conj] using this.2, x, this.1⟩

lemma infinitePart_off_rat (γ : GL (Fin n) k) : (off S (rat γ)).val.map pinf = γ.val.map (mixedEmbedding k) :=
  (congrArg Units.val (N.off (rat γ)).1).trans (Matrix.ext fun _ _ => ((adelic_analysis_basis_statement k).alg _).1)

lemma charpoly_eq {γ γ₁ : GL (Fin n) k} (h : IsConj (nu n S (rat γ)) (nu n S (rat γ₁))) : γ₁.val.charpoly = γ.val.charpoly := by
  obtain ⟨x, hx⟩ := isConj_iff.1 h
  have : (off S (rat γ₁)).val = x.1.1.val * (off S (rat γ)).val * (x.1.1⁻¹).val := congrArg (fun y : AwayPartTimesOrders n S => y.1.1.val) hx.symm
  apply Polynomial.map_injective _ (mixedEmbedding_injective k)
  rw [← charpoly_map, ← charpoly_map, ← infinitePart_off_rat N, ← infinitePart_off_rat N, charpoly_map, charpoly_map, this, coe_units_inv, charpoly_units_conj]

lemma snd_eq {γ γ₁ : GL (Fin n) k} (h : (off S (rat γ)).val.det = (off S (rat γ₁)).val.det) : (nu n S (rat γ)).2 = (nu n S (rat γ₁)).2 := by
  have : γ.val.det = γ₁.val.det := mixedEmbedding_injective k (by
    simpa only [RingHom.map_det, RingHom.mapMatrix_apply, infinitePart_off_rat N] using congrArg pinf h)
  refine congrArg (ordersOn₂ S) (Units.ext ?_)
  exact ((RingHom.map_det _ _).symm.trans (congrArg (algebraMap k (Ad k)) this)).trans (RingHom.map_det _ _)

lemma off_val (g : G k n) : (off S g).val = 1 + cut S 1 • (g.val - 1) := congrArg (1 + ·) (Matrix.ext fun _ _ => (N.cut _).2.2)

variable {D : Type} [DivisionRing D] [Algebra k D] (X : Model n S D)
def offConj (S : Finset (Pl k)) (y : G k n) (m : Matrix (Fin n) (Fin n) k) : Matrix (Fin n) (Fin n) (Ad k) :=
  cut S 1 • ((y⁻¹).val * (algebraMap k (Ad k)).mapMatrix m * y.val)

omit N in
lemma offConj_mul (y : G k n) (a b : Matrix (Fin n) (Fin n) k) : offConj S y (a * b) = offConj S y a * offConj S y b := by
  simp only [offConj, smul_mul_smul_comm, ← map_mul (cut S), map_mul (RingHom.mapMatrix _), mul_assoc, Units.mul_inv_cancel_left, mul_one]

omit N in
lemma offConj_aeval {y : G k n} {m : Matrix (Fin n) (Fin n) k} {δ : D} (h : offConj S y m = X.θ (Adeles.of k D δ)) (f : k[X]) :
    offConj S y (aeval m f) = X.θ (Adeles.of k D (aeval δ f)) := by
  induction f using Polynomial.induction_on with
  | C a =>
    have : Adeles.of k D (algebraMap k D a) = algebraMap k (Ad k) a • 1 := by
      rw [← Algebra.algebraMap_eq_smul_one]
      exact (Algebra.TensorProduct.includeRight (R := k) (A := Ad k) (B := D)).commutes a
    have e : (algebraMap k (Ad k)).mapMatrix (algebraMap k (Matrix (Fin n) (Fin n) k) a) = algebraMap k (Ad k) a • 1 := by
      ext i j; by_cases e : i = j <;> simp [algebraMap_matrix_apply, e]
    rw [aeval_C, aeval_C, this, map_smul, X.one.1, offConj, e, mul_smul_comm, smul_mul_assoc, mul_one, Units.inv_mul, smul_comm]
  | add _ _ h1 h2 => simp only [map_add, ← h1, ← h2, offConj, mul_add, add_mul, smul_add]
  | monomial i a h1 => simp only [pow_succ, ← mul_assoc, map_mul _ _ Polynomial.X, aeval_X]; rw [offConj_mul, h1, h, ← X.mul.1, ← map_mul]

lemma conj_eq_iff (x : AwayPartTimesOrders n S) (c : GL (Fin n) k) (d : Dˣ) :
    x⁻¹ * nu n S (rat c) * x = X.r (ofD k D d) ↔ offConj S x.1.1 c.val = X.θ (Adeles.of k D d.val) := by
  have e1 : (x⁻¹ * nu n S (rat c) * x).1.1.val = (x.1.1⁻¹).val * (off S (rat c)).val * x.1.1.val := rfl
  have e2 : (x⁻¹ * nu n S (rat c) * x).1.1.val = 1 + (offConj S x.1.1 c.val - cut S 1 • 1) := by
    rw [e1, off_val N]
    simp only [offConj, mul_add, add_mul, mul_one, Units.inv_mul, mul_smul_comm, smul_mul_assoc, mul_sub, sub_mul, smul_sub]; rfl
  have e3 : (X.r (ofD k D d)).1.1.val = 1 + (X.θ (Adeles.of k D d.val) - cut S 1 • 1) := by rw [X.fst, map_sub, X.one.1]; rfl
  refine ⟨fun h => by simpa [h, e3] using e2.symm, fun h => ?_⟩
  rw [h, ← e3] at e2
  obtain ⟨γ, h1, h2⟩ := X.reducedNorm₂ d
  rw [← e2, e1, det_units_conj'] at h1
  exact Prod.ext (Subtype.ext (Units.ext e2)) (by simp [h2, snd_eq N h1])

lemma cut_ne (hn : 1 ≤ n) : cut S 1 • (1 : Matrix (Fin n) (Fin n) (Ad k)) ≠ 0 := fun h => by
  simpa [(N.cut 1).1] using congrArg (fun m => pinf (m ⟨0, hn⟩ ⟨0, hn⟩)) h

lemma θ_ne (hn : 1 ≤ n) {d : D} (hd : d ≠ 0) : X.θ (Adeles.of k D d) ≠ 0 := fun h =>
  cut_ne N hn (by rw [← X.one.1, ← map_one (Adeles.of k D), ← mul_inv_cancel₀ hd, map_mul, X.mul.1, h, zero_mul])

lemma match_rat (I : ∀ v : Pl k, IwahoriCosetRules v n) (hn : 1 ≤ n) (hS : S.Nonempty) : Match rat (X.r.comp (ofD k D)) (nu n S) (G1 n S) (U1 n S) := by
  obtain ⟨v, hv⟩ := hS
  have irr : ∀ γ, IsEisensteinOnPlaces n S γ → Irreducible γ.val.charpoly := fun γ h =>
    γ.val.charpoly_monic.irreducible_of_irreducible_map _ _ ((I v).irr _ (h v hv))
  refine ⟨fun u hu x => (U1_conj u x).2 hu, fun u hu h g hg => (N.mem g).2 fun v hv => ?_, fun γ h => ?_, ?_, ?_, ?_, X.cls, ?_⟩
  · refine (I v).rigid _ ((mem_one_iff N u).1 ⟨hu, h⟩ v hv) _ ?_
    simpa using (mem_one_iff N _).1 ⟨hg, by simpa [U1_conj] using h⟩ v hv
  · have : off S (rat γ) = 1 := congrArg (fun y : AwayPartTimesOrders n S => y.1.1) h
    refine Units.ext (Matrix.map_injective (mixedEmbedding_injective k) ?_)
    simp [← infinitePart_off_rat N, this]
  all_goals simp only [ell_iff N I, MonoidHom.comp_apply]
  · exact X.fwd
  · exact X.bwd
  · exact fun γ γ₁ h _ e => isConj_of_charpoly (irr γ h) (charpoly_eq N e)
  intro γ δ x h e
  have hδ := e ▸ (U1_conj _ x).2 ((ell_iff N I γ).2 h).1
  simp only [conj_eq_iff N] at e ⊢
  refine ⟨fun c hc => ?_, fun d hd => ?_⟩
  · obtain ⟨f, hf⟩ := exists_aeval_of_commute (irr γ h) hc.units_val
    have := offConj_aeval X e f
    rw [← hf] at this
    refine ⟨.mk0 _ fun h0 => cut_ne N hn ?_, this⟩
    have k1 := offConj_mul (S := S) x.1.1 c.val (c⁻¹).val
    rw [this, h0, map_zero, map_zero, zero_mul, Units.mul_inv, offConj, RingHom.map_one, mul_one, Units.inv_mul] at k1
    exact k1
  · obtain ⟨f, hf⟩ := X.existsPolynomialOfCommute δ d hδ hd
    have := offConj_aeval X e f
    rw [← hf] at this
    refine ⟨(isUnit_aeval (irr γ h) fun h0 => θ_ne N X hn d.ne_zero ?_).unit, this⟩
    simp [← this, h0, offConj]

omit N
variable (k) in
theorem s_match : IwahoriCosetRulesAllPlaces k → St_nu k → St_match k := by
  intro I N n hn S D _ _ X j j' hS hj hj'
  replace N := N n hn S
  replace I := fun v => I v n hn
  obtain ⟨l, hl, hν⟩ := N.lnd
  have L := adelic_analysis_logarithm_statement k
  have on : Function.Surjective (nu n S) := fun y => (N.ovr.onto y).imp fun _ h => h.2
  have mul : ∀ x y, l (x * y) = l x + l y := on.forall₂.2 fun x y => by rw [← map_mul, hν, hν, hν, lnd, map_mul, L.mul]; rfl
  have l0 : ∀ γ, l (nu n S (rat γ)) = 0 := fun γ => by
    rw [hν, ← L.rat (GeneralLinearGroup.det γ)]; exact congrArg ln (Units.ext (RingHom.map_det _ _).symm)
  have z1 : ∀ v t, gv v (realScalarOfLogDet k n t) = 1 := fun v t => Units.ext (Matrix.ext fun a b => by
    by_cases e : a = b <;> simp [gv, realScalarOfLogDet, blockScalarDiagonal, e, (L.zr _).2.2])
  have z2 : ∀ t, (nu n S (realScalarOfLogDet k n t)).2 = 1 := fun t => funext fun v => (N.ord _ v 0).2 (by simp [z1])
  have h : Line rat (X.r.comp (ofD k D)) j j' (nu n S) (G1 n S) (U1 n S) (realScalarOfLogDet k n) l := by
    refine ⟨hj, hj', N.zz.2.1, fun t => N.zz.2.2.2 _, fun t => on.forall.2 fun g => (N.zz.2.2.2 _ g).map _,
      fun t => (N.mem _).2 fun v _ => ⟨0, by rw [z1, (I v).zero]; exact (I v).one⟩, fun t u => by simp [U1, z2], mul,
      fun t => (hν _).trans (N.zz.1 t), l0, fun δ => ?_⟩
    obtain ⟨γ, h1, h2⟩ := X.reducedNorm₂ δ
    set y := X.r (ofD k D δ) * (nu n S (rat γ))⁻¹ with hy
    have d : GeneralLinearGroup.det y.1.1 = 1 := by
      change GeneralLinearGroup.det (_ * (off S (rat γ))⁻¹) = 1
      rw [map_mul, map_inv, mul_inv_eq_one]; exact Units.ext h1
    have e : nu n S y.1.1 = y := Prod.ext (Subtype.ext ((adelicAnalysis_aux_three_holds k n).ext _ _ (N.off _).1 fun v => ((N.off _).2.1 v).trans
      (ite_eq_right_iff.2 fun hv => ((N.off _).2.2.1 y.1.2 v hv).symm))) (((congrArg (ordersOn₂ S) d).trans (map_one _)).trans (by simp [hy, h2]))
    have := mul y (nu n S (rat γ))
    rw [l0, ← e, hν, lnd, d, e, hy, inv_mul_cancel_right] at this
    simpa using this.trans (by simpa using L.rat 1)
  obtain ⟨K, hK, hc⟩ := X.cpt
  refine ⟨h.match (match_rat N X I hn hS), h.inj fun δ e => Units.ext (sub_eq_zero.1 (by_contra fun hd => θ_ne N X hn hd ?_)),
    h.disc hl X.disc, h.cocompact (N.ovr.cont.comp N.zz.2.2.1) hK hc⟩
  have := X.fst (ofD k D δ)
  rw [show X.r (ofD k D δ) = 1 from e] at this
  rw [map_sub, Units.val_one, map_one]; exact left_eq_add.1 this

end GeneralLinearForms.JacquetLanglandsSteinberg
