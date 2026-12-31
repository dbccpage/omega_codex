import Gln.AutomorphicForms.GeneralLinear.NumberFields.PadicGroups.IwahoriSubgroup.NormaliserComponents

open NumberField IsDedekindDomain Filter RamanujanSelberg Matrix MeasureTheory Topology
open scoped Classical

noncomputable section
namespace GeneralLinearForms.JacquetLanglandsSteinberg
open GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.Steinberg GeneralLinearForms.Main.Top
namespace IwahoriNormaliser
variable {k : Type} [Field k] [NumberField k] {n : ℕ} (S : Finset (Pl k))

lemma mem (I : ∀ v : Pl k, IwahoriCosetRules v n) (g : G k n) : g ∈ G1 n S ↔ ∀ v ∈ S, ∃ j, gv v g ∈ piI v n j := by
  refine ⟨fun h v hv => ?_, fun h => Subgroup.subset_closure h⟩
  induction h using Subgroup.closure_induction with
  | mem x hx => exact hx v hv
  | one => exact ⟨0, by rw [(I v).zero, map_one]; exact (I v).one⟩
  | mul x y _ _ hx hy => exact hx.elim fun i a => hy.elim fun j b => ⟨_, map_mul (gv v) x y ▸ (I v).mul i j _ a _ b⟩
  | inv x _ hx => exact hx.elim fun i a => ⟨_, map_inv (gv v) x ▸ (I v).inv i _ a⟩
lemma iwahoriCoset_nonempty {v : Pl k} (I : IwahoriCosetRules v n) (j : ℤ) : ∃ x, x ∈ piI v n j := by
  obtain ⟨ϖ, h⟩ := v.valuedAdicCompletion_surjective k (WithZero.exp (-1 : ℤ))
  obtain ⟨P, hP, -⟩ := I.ex (Units.mk0 ϖ (by rintro rfl; exact WithZero.exp_ne_zero (h.symm.trans (map_zero _)))) h
  induction j with
  | zero => exact ⟨1, I.zero ▸ I.one⟩
  | succ i ih => exact ih.elim fun x hx => ⟨_, I.mul _ _ _ hx _ hP⟩
  | pred i ih => exact ih.elim fun x hx => ⟨_, I.mul _ _ _ hx _ (I.inv _ _ hP)⟩

lemma ovr [AdeleTopologyProperties k] (I : ∀ v : Pl k, IwahoriCosetRules v n) : Over (nu n S) (G1 n S) := by
  have C := adelicAnalysis_aux_three_holds k n
  obtain ⟨σ, cσ, hσ⟩ := sec (n := n) S
  have op : IsOpen (G1 n S : Set (G k n)) := by
    convert isOpen_biInter_finset (s := S) fun v _ => (isOpen_iUnion fun j => ((I v).top j).2).preimage (C.cont.2.2 v) using 1
    ext g; simp [mem S I]
  refine ⟨cont_nu S, op, fun y => ?_, fun K hK => ?_⟩
  · choose f hf using fun v => iwahoriCoset_nonempty (I v) (if h : v ∈ S then y.2.toAdd ⟨v, h⟩ else 0)
    have hy := (mem_range S _).1 y.1.2
    have e : ∀ v ∈ S, gv v (y.1.1 * σ f) = f v := fun v h => by simp [hσ, hy v h, h]
    refine ⟨y.1.1 * σ f, (mem S I _).2 fun v h => ⟨_, e v h ▸ hf v⟩, Prod.ext (Subtype.ext (C.ext (off S _) _ (by simp [infinitePart_off, hσ]) fun v => ?_))
      (funext fun v => (ord S _ v _).2 ?_)⟩
    · rw [localPart_off]; split_ifs with h
      exacts [(hy v h).symm, by simp [hσ, h]]
    · rw [e v v.2, (hf v).1, dite_eq_left v.2]; rfl
  · let L : ∀ v : Pl k, Set (AdicGeneralLinear v n) := fun v => if h : v ∈ S then ⋃ j ∈ (fun y : AwayPartTimesOrders n S => y.2.toAdd ⟨v, h⟩) '' K, piI v n j else {1}
    have hL : ∀ v, IsCompact (L v) := fun v => by
      simp only [L]; split_ifs with h
      exacts [(hK.image (by fun_prop)).finite_of_discrete.isCompact_biUnion fun j _ => ((I v).top j).1, isCompact_singleton]
    refine ((hK.prod (isCompact_univ_pi hL)).image (f := fun p => p.1.1.1 * σ p.2) (by fun_prop)).of_isClosed_subset
      ((Subgroup.isClosed_of_isOpen _ op).inter (hK.isClosed.preimage (cont_nu S))) fun x ⟨h1, h2⟩ => ?_
    refine ⟨(nu n S x, fun v => if v ∈ S then gv v x else 1), ⟨h2, fun v _ => ?_⟩, C.ext (off S x * σ _) _ (by simp [infinitePart_off, hσ]) fun v => ?_⟩
    · simp only [L]; split_ifs with h
      · obtain ⟨j, hj⟩ := (mem S I x).1 h1 v h
        exact Set.mem_biUnion ⟨_, h2, (ord S x ⟨v, h⟩ j).2 hj.1⟩ hj
      · rfl
    · by_cases h : v ∈ S <;> simp [localPart_off, hσ, h]

lemma locallyCompactBorelGroups [AdeleTopologyProperties k] : LocallyCompactBorelGroup (G k n) ∧ LocallyCompactBorelGroup (AwayPartTimesOrders n S) := by
  have : IsClosed ((off (n := n) S).range : Set (G k n)) := by
    convert isClosed_eq (cont_off (n := n) S) continuous_id using 1
    ext g; exact ⟨fun h => off_eq S ((mem_range S g).1 h), fun h => ⟨g, h⟩⟩
  have : LocallyCompactSpace (off (n := n) S).range := this.locallyCompactSpace
  have : SecondCountableTopology (Multiplicative (S → ℤ)) := inferInstanceAs (SecondCountableTopology (S → ℤ))
  have : SecondCountableTopology (off (n := n) S).range := IsEmbedding.subtypeVal.secondCountableTopology
  exact ⟨⟨inferInstance, inferInstance, inferInstance, inferInstance, inferInstance⟩, ⟨inferInstance, inferInstance, inferInstance, inferInstance, ⟨rfl⟩⟩⟩

lemma logNormDet_factors_through_nu : ∃ l : AwayPartTimesOrders n S → ℝ, Continuous l ∧ ∀ g, l (nu n S g) = lnd g := by
  have L := adelic_analysis_logarithm_statement k
  refine ⟨fun y => lnd y.1.1 + ∑ v : S, Real.log (q v.1 ^ (-y.2.toAdd v)), .add (L.cont.comp (GeneralLinearGroup.continuous_det.comp (by fun_prop)))
    ((continuous_of_discreteTopology (f := fun a : S → ℤ => ∑ v : S, Real.log (q v.1 ^ (-a v)))).comp (by fun_prop)), fun g => ?_⟩
  have e : lnd g = lnd (off S g) + lnd ((off S g)⁻¹ * g) := by rw [lnd, lnd, lnd, ← L.mul, ← map_mul, mul_inv_cancel_left]
  have d : ∀ v, pv v (GeneralLinearGroup.det ((off S g)⁻¹ * g)).val = (gv v ((off S g)⁻¹ * g)).val.det := fun v => (det_localPart v _).symm
  rw [e, lnd.eq_1 (_ * _), L.fin _ S, ← Finset.sum_coe_sort]
  · refine congrArg _ (Finset.sum_congr rfl fun v _ => ?_)
    rw [← (ord S g v _).1 rfl, d, map_mul, map_inv, localPart_off, ite_eq_left v.2, inv_one, one_mul]
  · refine (pinf.map_det _).trans (?_ : (glInfiniteComponent ((off S g)⁻¹ * g)).val.det = 1)
    rw [map_mul, map_inv, infinitePart_off, inv_mul_cancel, Units.val_one, det_one]
  · intro v h
    rw [d, map_mul, map_inv, localPart_off, ite_eq_right h, inv_mul_cancel, Units.val_one, det_one, norm_one]

lemma logNormDet_scalarMatrix (z : (Ad k)ˣ) : lnd (blockScalarDiagonal n z : G k n) = n * ln z := by
  have e : GeneralLinearGroup.det (blockScalarDiagonal n z : G k n) = z ^ n := by ext1; simp [scalarUnit_val_eq_smul_one_commRing]
  have := map_pow (MonoidHom.mk' (fun a : (Ad k)ˣ => Multiplicative.ofAdd (ln a)) (adelic_analysis_logarithm_statement k).mul) z n
  rw [lnd, e]; exact (congrArg Multiplicative.toAdd this).trans (nsmul_eq_mul _ _)

lemma weak (z : (Ad k)ˣ) : ∃ ξ : kˣ, ∀ v ∈ S, ‖pv v (algebraMap k (Ad k) ξ)‖ = ‖pv v z.val‖ := by
  have B := adelic_analysis_basis_statement k
  have ne : ∀ v, ‖pv v z.val‖ ≠ 0 := fun v => norm_ne_zero_iff.2 (z.isUnit.map (pv v)).ne_zero
  obtain ⟨⟨ξ, x⟩, h⟩ := (adelic_analysis_strong_approximation k).2.2.2.2.1.exists_mem_open
    (isOpen_biInter_finset (s := S) fun v _ => (open_norm v (ne v)).preimage (B.cont.2.2 v).1) ⟨z.val, by simp⟩
  have h : ∀ v ∈ S, ‖pv v (algebraMap k (Ad k) ξ)‖ = ‖pv v z.val‖ := by simpa [B.infiniteEmbeddingComponents] using h
  by_cases e : ξ = 0
  · exact ⟨1, fun v hv => absurd (h v hv).symm (by simpa [e] using ne v)⟩
  · exact ⟨.mk0 ξ e, h⟩

lemma approx (z : (Ad k)ˣ) : ∃ (ξ : kˣ) (y : (Ad k)ˣ), (∀ v ∈ S, pv v y.val = 1) ∧
    nu n S (blockScalarDiagonal n z) = nu n S (blockScalarDiagonal n (Units.map (algebraMap k (Ad k)).toMonoidHom ξ)) * nu n S (blockScalarDiagonal n y) := by
  obtain ⟨ξ, h⟩ := weak S z
  obtain ⟨w, rfl⟩ : ∃ w, z = Units.map (algebraMap k (Ad k)).toMonoidHom ξ * w := ⟨_, (mul_inv_cancel_left _ z).symm⟩
  have a : ∀ x, pinf (1 + cut S (x - 1)) = pinf x := fun x => by rw [map_add, infiniteComponent_cut]; simp
  have b : ∀ v x, pv v (1 + cut S (x - 1)) = if v ∈ S then 1 else pv v x := fun v x => by rw [map_add, finiteComponent_cut]; split_ifs <;> simp
  refine ⟨ξ, .mkOfMulEqOne (1 + cut S (w.val - 1)) (1 + cut S (w⁻¹.val - 1)) ((adelic_analysis_basis_statement k).ext _ _ ?_ fun v => ?_), fun v hv => (b _ _).trans (ite_eq_left hv), ?_⟩
  · rw [map_mul, a, a, ← map_mul, Units.mul_inv]
  · rw [map_mul, b, b]; split_ifs; exacts [by simp, by rw [← map_mul, Units.mul_inv]]
  rw [← map_mul, ← scalarMatrix_map_mul₂]
  refine nu_ext S (Units.ext ?_) (fun v hv => Units.ext ?_) fun v hv => ?_
  · simp only [infinitePart_scalarMatrix, Units.val_mul, map_mul, Units.val_mkOfMulEqOne, a]
  · simp only [localPart_scalarMatrix, Units.val_mul, map_mul, Units.val_mkOfMulEqOne, b, hv, ite_false]
  · simp only [localPart_scalarMatrix, det_smul, det_one, mul_one, norm_pow, ← h v hv]
    simp only [Units.val_mul, map_mul, Units.val_mkOfMulEqOne, b, hv, ite_true, mul_one]; rfl
end IwahoriNormaliser
open IwahoriNormaliser

theorem s_nu (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] (I : IwahoriCosetRulesAllPlaces k) : St_nu k := fun n hn S =>
  have L := adelic_analysis_logarithm_statement k
  { cut := fun x => ⟨rfl, fun _ => rfl, cut_eq S x⟩
    off := fun g => ⟨infinitePart_off S g, fun v => localPart_off S v g, mem_range S g⟩
    ord := ord S
    mem := mem S fun v => I v n hn
    locallyCompactBorelGroups := locallyCompactBorelGroups S
    ovr := ovr S fun v => I v n hn
    lnd := logNormDet_factors_through_nu S
    zz := ⟨fun t => by rw [realScalarOfLogDet, logNormDet_scalarMatrix, (L.zr _).1, mul_div_cancel₀ _ (by positivity)], fun s t => by rw [realScalarOfLogDet, add_div, L.zr'.2, scalarMatrix_map_mul₂]; rfl,
      continuous_scalarMatrix₂.comp (L.zr'.1.comp (continuous_id.div_const _)), fun z g => Units.ext (by simp [scalarUnit_val_eq_smul_one_commRing])⟩
    approx := approx S }

end GeneralLinearForms.JacquetLanglandsSteinberg
