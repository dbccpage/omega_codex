import Gln.GaussianModel.FormsAsCovers.FibrePowers.JointVariety.GenericCount
import Gln.GaussianModel.FormsAsCovers.FibrePowers.Points.Density

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Powers.Canonical
open GaussianFoundations GaussianFoundations.Galois Maass Grand Filter Topology
open Grand.Far Grand.𝔸 Matrix Points Shtuka Joint
open GaussianFoundations.Integers (constants)
open RamanujanBound.Cusp (GA global)
open FormsAsCovers.Graph (base)

variable {L : Lin} [World L] [Arith L] {n : ℕ} [HasField n] [NeZero n] {B : Base}

theorem detGL_congr {A A' : GA (frank n) (Fld n)} (e : A.det = A'.det) : detGL n A = detGL n A' := by
  rw [detGL_eq, detGL_eq]; exact congrArg _ (congrArg (GeneralLinearGroup.scalar (Fin 1)) e)

theorem exists_stretch {g α} {S : Split n (base n)} (fit : S.Fits g α) (lin : g ∈ linearGL n) {h} (mem : h ∈ linearGL (base n)) : ∃ A, resGL n A = S.gl h ∧ detGL n A = h := by
  obtain ⟨e : _ ≃ₗ[ℚ] Fld n, -, mul⟩ := exists_coord (m := base n) rfl
  have ⟨proj, sect⟩ := And.intro fit.proj fit.sect
  rw [multAt_of_mem lin] at proj sect
  obtain ⟨p, hp⟩ : ∃ p : Fin (frank n) → Fld n, ∀ x, e (S.P *ᵥ restrictionCoordinates n x) = p ⬝ᵥ x := by
    let f : (Fin (frank n) → Fld n) →ₗ[Fld n] Fld n := ⟨⟨fun x => e (S.P *ᵥ restrictionCoordinates n x), by simp [mulVec_add]⟩, fun c x => by
      dsimp only; rw [← mult_restrictionCoordinates, mulVec_mulVec, proj, ← mulVec_mulVec]; exact mul ..⟩
    exact ⟨_, fun x => (f.pi_apply_eq_sum_univ x).trans (dotProduct_comm ..)⟩
  obtain ⟨q, hq⟩ := (restrictionCoordinates n).surjective (S.Q *ᵥ e.symm 1)
  have one : p ⬝ᵥ q = 1 := by rw [← hp, hq, S.cancel, e.apply_symm_apply]
  have outer : resMatQ n (vecMulVec q p) = S.Q * S.P := ext_iff_mulVec.2 <| (restrictionCoordinates n).surjective.forall.2 fun x => by
    rw [resMatQ_restrictionCoordinates, show vecMulVec q p *ᵥ x = (p ⬝ᵥ x) • q by simp [vecMulVec_mulVec], ← mult_restrictionCoordinates, hq, mulVec_mulVec, sect, ← mulVec_mulVec, ← mulVec_mulVec]
    exact congrArg _ (e.injective ((mul ..).trans ((congrArg _ (e.apply_symm_apply _)).trans ((mul_one _).trans (hp x).symm))))
  obtain ⟨H, rfl⟩ := exists_restrictScalarsGL_eq mem
  obtain ⟨z, hz⟩ : ∃ z : GaussianFoundations.Ideles.Adele (Fld n), ∀ i j, H.1 i j = z := ⟨H.1 default default, fun _ _ => congrArg₂ _ (Subsingleton.elim ..) (Subsingleton.elim ..)⟩
  have comm (z : GaussianFoundations.Ideles.Adele (Fld n)) : S.Q.map (algebraMap ℚ 𝔸) * adeleMulMatrix (base n) z = adeleMulMatrix n z * S.Q.map (algebraMap ℚ 𝔸) := by
    obtain ⟨u, rfl⟩ := (adeleCoordEquiv n).symm.surjective z
    rw [adeleCoordEquiv_symm, map_sum, map_sum, Matrix.mul_sum, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    have b : adeleMulMatrix (base n) (adeleInclusion n (u a)) = _ := Eq.trans (by unfold adeleInclusion; rfl) (adeleMulMatrix_adeleInclusion (base n) (u a))
    rw [map_mul, map_mul, b, show adeleMulMatrix (base n) (algebraMap (Fld n) (GaussianFoundations.Ideles.Adele (Fld n)) (fieldBasis n a)) = _ from
      adeleMulMatrix_algebraMap (base n) (fieldBasis n a), adeleMulMatrix_adeleInclusion, adeleMulMatrix_algebraMap]
    simp only [scalar_apply, ← smul_eq_diagonal_mul, Matrix.mul_smul, Matrix.smul_mul, multIn_eq, ← Matrix.map_mul, sect]
  let A := 1 + (z - 1) • (vecMulVec q p).map (algebraMap (Fld n) (GaussianFoundations.Ideles.Adele (Fld n)))
  have det : A.det = z := by
    convert det_one_add_replicateCol_mul_replicateRow (ι := Unit) ((z - 1) • algebraMap (Fld n) _ ∘ q) (algebraMap (Fld n) (GaussianFoundations.Ideles.Adele (Fld n)) ∘ p) using 1
    · exact congrArg (1 + · |> Matrix.det) (Matrix.ext fun _ _ => by simp [vecMulVec_apply, Matrix.mul_apply, mul_assoc])
    · rw [dotProduct_smul, ← RingHom.map_dotProduct, one]; simp
  refine ⟨.mk'' A (det ▸ hz default default ▸ det_unique H.1 ▸ H.det.isUnit), Units.ext ?_, ?_⟩
  · have : (resGL (base n) H).1 - 1 = adeleMulMatrix (base n) (z - 1) := by
      rw [map_sub, map_one, adeleMulMatrix_eq, val_restrictScalarsGL]; congr 2; ext1 i j
      rw [hz, Subsingleton.elim i j]; exact (diagonal_apply_eq (fun _ => z) j).symm
    rw [S.val_gl, this, comm, Matrix.mul_assoc, ← Matrix.map_mul, ← outer, ← resMat_rat, adeleMulMatrix_eq, ← map_mul, ← map_one (resMat n), ← map_add, scalar_apply,
      ← smul_eq_diagonal_mul, val_restrictScalarsGL]; rfl
  · exact (detGL_eq _).trans (congrArg _ (Units.ext (Matrix.ext fun i j => (val_detOne ..).trans (det.trans (hz i j).symm))))

omit [NeZero n] in
theorem resGL_ray (t : ℝ) : resGL n (Refine.ray t) = shrink n (-t).exp := Units.ext (by simp [Refine.restrictScalarsGL_torus, val_torus, shrink, Real.exp_neg])

variable (n B) in
def lattice (i : ℕ) : GA (frank n) (Fld n) := Refine.ray (-B.ξ i / base n / frank n)

theorem detGL_lattice (i) : detGL n (lattice n B i) = standard n B i := by
  rw [lattice, detGL_eq, detOne_ray, resGL_ray, mul_div_cancel₀ _ (Nat.cast_ne_zero.2 (fieldRank_pos n).ne'), neg_div, neg_neg, standard]

theorem tendsto_lattice_both : Tendsto (lattice n B) B.𝒰 (both n) := Joint.tendsto_ray.comp <|
  ((tendsto_neg_atTop_atBot.comp B.tendsto).atBot_div_const (Nat.cast_pos.2 (NeZero.pos _))).atBot_div_const (Nat.cast_pos.2 (fieldRank_pos n))

structure IsExact (x : B.Point L n) : Prop where
  lattice (i) : (x.pt i).g = resGL n (lattice n B i)
  pair : IsPair (matrices L) x.generic.const x.generic.model (rankOne L n B).generic.model

variable (L n) in
theorem exists_isExact : ∃ (B : Base) (x : B.Point L n), IsExact x := by
  have : Countable (NumberField.RingOfIntegers (Fld n)) := Finsupp.Countable.of_moduleFinite (R := ℤ)
  let B₀ : Base := ⟨hyperfilter ℕ, _, tendsto_natCast_atTop_atTop.mono_left Nat.hyperfilter_le_atTop⟩
  obtain ⟨𝒲, i, α, all⟩ : ∃ (𝒲 : Ultrafilter ℕ) (i : ℕ → ℕ) (α : ℕ → Fin n → Motives.Qbar), ∀ {P : ℕ → _ → Prop},
      (∀ᶠ i in B₀.𝒰, ∀ᶠ α in directions (resGL n (lattice n B₀ i)), P i α) → ∀ᶠ ω in 𝒲, P (i ω) (α ω) := by
    obtain ⟨e, onto⟩ := exists_surjective_nat (ℕ × (Fin n → NumberField.RingOfIntegers (Fld n)))
    have : ((B₀.𝒰.toFilter.bind fun i => (directions (resGL n (lattice n B₀ i))).map (i, ·)).comap fun ω => ((e ω).1, intDir (e ω).2)).NeBot := comap_neBot fun U u => by
      obtain ⟨i, h⟩ := Eventually.exists (show ∀ᶠ i in B₀.𝒰, ∀ᶠ α in directions (resGL n (lattice n B₀ i)), (i, α) ∈ U from u)
      obtain ⟨α, h⟩ := Far.exists_int h
      exact (onto (i, α)).imp fun _ e => by rwa [e]
    obtain ⟨𝒲, le⟩ := @exists_ultrafilter_le _ _ this
    exact ⟨𝒲, (e · |>.1), (intDir <| e · |>.2), fun {P} h => (tendsto_iff_comap.2 le).eventually (p := fun p : ℕ × _ => P p.1 p.2) (eventually_bind.2 h)⟩
  let B : Base := ⟨𝒲, _, B₀.tendsto.comp (f := i) fun U u => all (P := fun i _ => i ∈ U) (Eventually.mono u fun _ h => .of_forall fun _ => h)⟩
  have far := tendsto_stableRecedingFilter.2 ⟨(tendsto_comap_iff.1 (tendsto_lattice_both (n := n) (B := B₀))).fst, .of_forall fun _ => isStable_of_mem (restrictScalarsGL_mem ..)⟩
  let x : B.Point L n := ⟨fun ω => ⟨resGL n (lattice n B ω), α ω⟩, fun U u => all (far.eventually (eventually_most _ u)),
    by simp [← density_detGL, detGL_lattice, density_standard]⟩
  refine ⟨B, x, fun _ => rfl, fun t => tendsto_nhds_unique (tendsto_jointCount x (rankOne L n B) t)
    (((tendsto_leastJoint _ t).comp (tendsto_lattice_both (B := B))).congr_dist (Metric.tendsto_nhds.2 fun ε p => ?_))⟩
  filter_upwards [all (.of_forall fun i => (directions_mem _).and <| (exists_lt_of_ciInf_lt (lt_add_of_pos_right (leastJoint (matrices L) t (lattice n B₀ i)) p)).elim
    fun α => (lineOpen_jointCount _ t _ _ _).eventually ((linearAt_of_mem (restrictScalarsGL_mem n (lattice n B₀ i))).ge α.2))] with ω ⟨mem, lt⟩
  have le := leastJoint_le (matrices L) t (lattice n B₀ (i ω)) ((linearAt_of_mem (restrictScalarsGL_mem ..)).le mem)
  rw [detGL_lattice] at lt le
  rw [Real.dist_0_eq_abs, abs_dist]
  exact abs_sub_lt_iff.2 ⟨(sub_nonpos.2 le).trans_lt p, sub_lt_iff_lt_add'.2 lt⟩

theorem exists_classes (x : B.Point L n) : ∃ (δ : ℕ → GL (Fin n) ℚ) (A : ℕ → GA (frank n) (Fld n)) (u : ℕ → GL (Fin (base n)) 𝔸), ∃ v ∈ linearGL (base n),
    Tendsto u B.𝒰 (𝓝 v) ∧ ∀ᶠ i in B.𝒰, resGL n (A i) = (x.pt i).g * ratGL (δ i) ∧ detGL n (A i) = (u i)⁻¹ * standard n B i := by
  obtain ⟨C, compact, reduce⟩ := RamanujanBound.Cusp.reduction (frank n) (Fld n)
  have : ∀ᶠ i in B.𝒰, ∃ δ A s c, c ∈ C ∧ resGL n A = (x.pt i).g * ratGL δ ∧ detGL n (Refine.ray s * c * A) = standard n B i := x.generic.isLinear.mono fun i lin => by
    obtain ⟨δ, mem⟩ := lin.stable.exists_linear
    obtain ⟨A, e⟩ := exists_restrictScalarsGL_eq mem
    obtain ⟨γ, t, -, c, m, eq⟩ := reduce (A⁻¹ * lattice n B i)
    refine ⟨δ * restrictScalarsRat₂ n γ, A * global γ, (∑ j, t j) / frank n, c, m, by simp [e, restrictScalarsGL_global, mul_assoc], (detGL_congr ?_).trans (detGL_lattice i)⟩
    rw [inv_mul_eq_iff_eq_mul.1 eq]
    simp only [map_mul, RamanujanBound.Cusp.det_torus, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_div_cancel₀ _ (Nat.cast_ne_zero (R := ℝ) |>.2 (fieldRank_pos n).ne')]
    ac_rfl
  obtain ⟨δ, this⟩ := skolem.1 this
  obtain ⟨A, this⟩ := skolem.1 this
  obtain ⟨s, this⟩ := skolem.1 this
  obtain ⟨c, all⟩ := skolem.1 this
  obtain ⟨c₀, -, lim : Tendsto c _ _⟩ := compact.ultrafilter_le_nhds' (B.𝒰.map c) (all.mono fun _ h => h.1)
  have scale : Tendsto s B.𝒰 _ := (((((continuous_density.comp (continuous_restrictScalarsGL n)).tendsto _).comp lim).log (density_pos _).ne').add x.density).div_const n |>.congr' <|
    all.mono fun i ⟨_, a, b⟩ => by
      replace b := congrArg (density · |>.log) b
      simp only [density_detGL] at b
      simp [density_standard, density_mul, a, resGL_ray, density_shrink (Real.exp_pos _), Real.log_mul, (density_pos _).ne',
        show density (ratGL (δ i)) = 1 by simp [density]] at b
      exact div_eq_of_eq_mul (NeZero.ne _) (by simp only [Function.comp]; linarith)
  exact ⟨δ, A, fun i => detGL n (Refine.ray (s i) * c i), _, detGL_mem _,
    (continuous_detGL.tendsto _).comp (((RamanujanBound.Cusp.continuous_torus.tendsto _).comp (tendsto_pi_nhds.2 fun _ => scale)).mul lim),
    all.mono fun i h => ⟨h.2.1, eq_inv_mul_of_mul_eq ((map_mul ..).symm.trans h.2.2)⟩⟩

omit [NeZero n] in
theorem tendsto_jointCount_act {m} [HasField m] (x : B.Point L n) (y : B.Point L m) (t v) :
    Tendsto (fun i => jointCount (matrices L) t (x.pt i) ⟨v⁻¹ * (y.pt i).g, (y.pt i).α⟩) B.𝒰 (𝓝 (t.value x.generic.const (joint x.generic.model (y.generic.model.act v)))) := by
  have e {Ω : Lin} [Sited Ω] (j : SitedFieldEmbedding (Const L) Ω) (T : FarModel Ω n) (S : FarModel Ω m) :
      (t.relabel (Sum.map id (Pos.det v * ·)) fun _ => Prod.map id (Cond.move v)).value j (joint T S) = t.value j (joint T (S.act v)) :=
    (t.value_relabel ..).trans (congrArg _ (funext fun b => by cases b <;> rfl))
  simpa only [jointCount, e, FarPoint.model_act] using tendsto_jointCount x y (t.relabel (Sum.map id (Pos.det v * ·)) fun _ => Prod.map id (Cond.move v))

theorem exists_twist (x : B.Point L n) : ∃ c ∈ linearGL (base n), ∀ t,
    genericJoint (matrices L) t ≤ t.value x.generic.const (joint x.generic.model ((rankOne L n B).generic.model.act c)) := by
  obtain ⟨δ, A, u, v, mem, lim, all⟩ := exists_classes x
  have first := (Far.tendsto_lattice _).comp x.tendsto
  have second := (tendsto_distant.1 (tendsto_standard (n := n) (B := B))).1
  have far : Tendsto A B.𝒰 (both n) := by
    obtain ⟨K, k, m⟩ := exists_compact_mem_nhds v⁻¹
    refine tendsto_comap_iff.2 (.prodMk (tendsto_iff_eventually.2 fun U o => ?_) (tendsto_iff_eventually.2 fun U o => ?_))
    · filter_upwards [all, first.eventually o.recedingFilter_rat] with i a b using a.1 ▸ b _
    · filter_upwards [all, lim.inv.eventually_mem m, second.eventually (o.recedingFilter_compact k)] with i a b h using a.2 ▸ h _ b
  refine ⟨v, mem, fun t => le_of_forall_pos_le_add fun ε p => ?_⟩
  have count := tendsto_jointCount_act x (rankOne L n B) t v
  refine le_of_tendsto_of_tendsto ((tendsto_leastJoint _ t).comp far) (count.add_const ε) ?_
  filter_upwards [all, x.generic.isLinear, (((tendsto_const_nhds (x := 1)).prodMk first).prodMk
    (Tendsto.prodMk (inv_mul_cancel v ▸ lim.const_mul v⁻¹) ((tendsto_mul_recedingFilter v⁻¹).comp second))).eventually (eventually_jointCount_near (matrices L) t p)] 
    with i ⟨a, b⟩ lin near
  refine (leastJoint_le _ t _ ((linearAt_of_mem (restrictScalarsGL_mem n (A i))).le (a ▸ (lin.mul_rat (δ i)).2))).trans (le_of_eq_of_le ?_ (near (x.pt i).α (embeddingInAlgebraicClosure₂ _ <| unitDir (base n) ·)))
  rw [jointCount, a, b, FarPoint.model_mul_rat]
  simp only [jointCount, Function.comp, inv_one, one_mul, _root_.mul_inv_rev, inv_inv, mul_assoc, mul_inv_cancel_left]

end FormsAsCovers.Powers.Canonical
