import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.Statement
import Gln.ForMathlib.Compatibility.MemLp
import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.Blocks.CyclotomicCharacter
import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.GoodPosition.OrdinaryTangentSpace
noncomputable section
namespace ArtinAllFields.EF.LocalAtP.LocalBlocks₂
open ArtinSoluble ArtinSoluble.CA Gal RankInduction₂ Filter IsLocalRing
open scoped Matrix
variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsScal p O] {D : Setting p} {A : D.Cls} {n : ℕ} {S T : D.K.Lev}
open ArtinSoluble.L.Blk (weilToGalois weil)
open scoped TensorProduct
variable {C : Type} [NormedField C] [NormedAlgebra (PadicAlgCl p) C] [IsUltrametricDist C] [CompleteSpace C] [CharZero C] [IsAlgClosed C]
  [Algebra O C] {N : Num O C}
  {u : DistinguishedWildPrimes D} {R R' : ArtinLocalAlgebra C}

theorem exists_pin {g} (h : D.B.place g = u.1.1.place) : ∃ π : LocalGroupEmbedding u, π.g = g := by
  let f : (D.𝒦 g).fixingSubgroup →* Dec u.1.1 := .mk' (fun s => ⟨⟨D.B.dec g s, D.dec_mem_K g (D.mem_𝒦.1 s.2)⟩,
    show _ ∈ u.1.1.place.D from h ▸ D.B.mem_D.2 ⟨_, rfl⟩⟩) fun _ _ => Subtype.ext (Subtype.ext (map_mul (D.B.dec g) _ _))
  have b : Function.Bijective f := ⟨fun a b e => Subtype.ext (D.B.dec_injective g (congrArg (·.1.1) e)), fun x => by
    obtain ⟨s, e⟩ := D.B.mem_D.1 (show x.1.1 ∈ (D.B.place g).D from h ▸ x.2)
    exact ⟨⟨s, D.mem_𝒦.2 (e ▸ D.K_le_F x.1.2)⟩, Subtype.ext (Subtype.ext e)⟩⟩
  have c : Continuous f := (((D.B.dec g).continuous.comp continuous_subtype_val).subtype_mk _).subtype_mk _
  have : CompactSpace (D.𝒦 g).fixingSubgroup := isCompact_iff_compactSpace.1 (IntermediateField.fixingSubgroup_isClosed _).isCompact
  exact ⟨⟨g, ⟨.ofBijective f b, c, c.continuous_symm_of_equiv_compact_to_t2 (f := .ofBijective f b)⟩, h, fun _ => rfl⟩, rfl⟩

instance : Nonempty (LocalGroupEmbedding u) := let ⟨_, _, e⟩ := D.B.exists_place u.1.2; (exists_pin e).nonempty

theorem U_eq {B : Type} [CommRing B] (π : LocalGroupEmbedding u) (P : Blk D B) (s) : π.U P s = sd (up u.1.1) (P.c u) (π.e s) := by rw [LocalGroupEmbedding.U, sd, map_inv]

theorem dec_mul (g a s) : D.B.dec (g * a) s = a⁻¹ * D.B.dec g s * a := by
  show (g * a)⁻¹ * D.B.dec₀ s * (g * a) = a⁻¹ * (g⁻¹ * D.B.dec₀ s * g) * a
  simp only [mul_inv_rev, mul_assoc]

theorem periods_base {P : Blk D R} (e : pr P = P) (h : ∀ π : LocalGroupEmbedding (bs u), π.Periods C P) (π : LocalGroupEmbedding u) : π.Periods C P := by
  obtain ⟨ϖ, hg⟩ := exists_pin (u := bs u) (g := π.g * carry D u) (by rw [D.B.place_mul, π.place, inv_smul_eq_iff, (Lo.carry_spec u.1).2])
  have F := (Lo.carry_spec u.1).1
  have K : D.𝒦 ϖ.g = D.𝒦 π.g := congrArg IntermediateField.fixedField (Subgroup.ext fun s => by
    show D.B.dec _ s ∈ D.F ↔ D.B.dec _ s ∈ D.F
    rw [hg, dec_mul, mul_mem_cancel_right F, mul_mem_cancel_left (inv_mem F)])
  have cast {K K' : L.PField p} [FiniteDimensional ℚ_[p] K] [FiniteDimensional ℚ_[p] K'] (e : K = K') {W : K.fixingSubgroup → Mat (2 * D.b) R}
      {W' : K'.fixingSubgroup → _} (h : HasPeriod C W) (k : ∀ s s', s.1 = s'.1 → W s = W' s') : HasPeriod C W' := by
    subst e; rwa [← funext fun s => k s s rfl]
  refine fun i hi => cast K (h ϖ i hi) fun s s' eq => ?_
  have k : Lo.pull u.1 (π.e s') = ϖ.e s := Subtype.ext (Subtype.ext (by rw [Lo.pull_val, π.eq, ϖ.eq, eq, hg, dec_mul]))
  conv_rhs => rw [← e]
  simp only [U_eq, pr, sd_sd, LocalGroupEmbedding.δ, Lo.up_base, sd_true, map_inv, k, if_true]
  cases up u.1.1 <;> simp [sg, k]

theorem r_eq (r : R →ₐ[C] C) : r = R.r := AlgHom.ext fun a => by
  simpa [sub_eq_zero] using ((Form.nil_of_r (a := a - algebraMap C R (R.r a)) (by simp)).map r).eq_zero

open L.Crys.CrystallineLifts (co) in
theorem period_map {K : L.PField p} [FiniteDimensional ℚ_[p] K] {W : K.fixingSubgroup → Mat n R} {W' : K.fixingSubgroup → Mat n R'} (h : HasPeriod C W)
    (f : R →ₐ[C] R') {M : Mat n R'} (one : M.map R'.r = 1) (e : ∀ g, W' g * M = M * (W g).map f) : HasPeriod C W' := by
  obtain ⟨k, X, H, r, i, ne⟩ := h
  obtain ⟨F, hF⟩ : ∃ F : R ⊗[C] L.Blk.Per p C →ₗ[C] R' ⊗[C] L.Blk.Per p C, ∀ a x, F (a ⊗ₜ x) = f a ⊗ₜ x := ⟨f.toLinearMap.rTensor _, fun _ _ => rfl⟩
  have a (s : R) (w x) : F (s • periodTensorAction C R w x) = f s • periodTensorAction C R' w (F x) := by
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul a x => simp [periodTensorAction, TensorProduct.smul_tmul', hF]
    | add x y a b => simp only [map_add, smul_add, a, b]
  have b (s : R') (x) : co R'.r.toLinearMap (s • F x) = R'.r s • co r.toLinearMap x := by
    rw [r_eq r, ← r_eq (R'.r.comp f)]
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul a x => simp [TensorProduct.smul_tmul', hF, mul_smul]
    | add x y a b => simp only [map_add, smul_add, a, b]
  have mul (A B : Mat n R') (Y : _ → R' ⊗[C] L.Blk.Per p C) (i) : ∑ j, A i j • ∑ l, B j l • Y l = ∑ l, (A * B) i l • Y l := by
    simp only [Finset.smul_sum, Matrix.mul_apply, Finset.sum_smul, mul_smul]; exact Finset.sum_comm
  refine ⟨k, fun i => ∑ j, M i j • F (X j), fun w i => ?_, R'.r, i, ?_⟩
  · simp only [map_sum, map_smul]
    rw [mul, e, ← mul, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [smul_comm (nrm C w ^ k), ← F.map_smul, ← H]; simp only [map_sum, a, Matrix.map_apply]
  · have o (j) : R'.r (M i j) = if i = j then 1 else 0 := congrFun₂ one i j
    simpa [b, o] using ne

theorem periods_map {π : LocalGroupEmbedding u} (hu : up u.1.1) {P : Blk D R} {Q : Blk D R'} (h : π.Periods C P) (f : R →ₐ[C] R') (δ : Q.δ = (P.map f).δ)
    {M : Mat (2 * D.b) R'} (one : M.map R'.r = 1) (e : ∀ g, (P.c u g).map f * M = M * Q.c u g) : π.Periods C Q := fun i hi =>
  period_map (h i hi) f (M := Mᵀ) (by rw [Matrix.transpose_map, one, Matrix.transpose_one]) fun g => by
    simp only [LocalGroupEmbedding.U, LocalGroupEmbedding.δ, hu, if_true, δ]
    rw [Matrix.map_smul' _ _ _ (map_mul f), Matrix.smul_mul, Matrix.mul_smul, ← Matrix.transpose_mul, ← e, Matrix.transpose_mul]; rfl

theorem num_local {U : Type} [CommRing U] [IsLocalRing U] [Algebra O U] (z : U →ₐ[O] N.Λ) : IsLocalHom z := by
  have i : z.toRingHom.IsIntegral := .tower_top (algebraMap O U) _ (by
    rw [show z.toRingHom.comp _ = _ from z.comp_algebraMap]; exact fun a => Algebra.IsIntegral.isIntegral a)
  have := eq_maximalIdeal (Ideal.isMaximal_comap_of_isIntegral_of_isMaximal' _ i (maximalIdeal N.Λ))
  exact ⟨fun a u => by_contra fun h => this.ge h u⟩

variable (bd : ∀ a : O, ‖algebraMap O C a‖ ≤ 1)
include bd

variable (p) in
include p in
theorem continuous_of {X Λ : Type} [CommRing Λ] [IsCNL Λ] [Algebra O Λ] [Algebra Λ C] [IsScalarTower O Λ C] [Module.Finite O Λ]
    [TopologicalSpace X] {f : X → C} (h : IsCont Λ f) : Continuous f := by
  obtain ⟨M, fg, -, c⟩ := h
  obtain ⟨b, pos, hb⟩ : ∃ b > 0, ∀ x ∈ M, ‖x‖ ≤ b := by
    obtain ⟨s, e⟩ := fg.restrictScalars (R := O)
    obtain ⟨b, pos, hb⟩ := s.finite_toSet.isBounded.exists_pos_norm_le
    refine ⟨b, pos, fun x m => Submodule.span_induction (p := fun x _ => ‖x‖ ≤ b) hb (by simpa using pos.le)
      (fun x y _ _ a c => (IsUltrametricDist.norm_add_le_max x y).trans (max_le a c)) (fun a x _ h => ?_) (e.ge m)⟩
    rw [Algebra.smul_def, norm_mul]; exact (mul_le_of_le_one_left (norm_nonneg _) (bd a)).trans h
  have rad : maximalIdeal Λ ≤ (Ideal.span {(p : Λ)}).radical := by
    rw [Ideal.radical_eq_sInf]
    refine le_sInf fun Q ⟨l, q⟩ => (eq_maximalIdeal (CompatibilityTheory.Ideal.isMaximal_of_isIntegral_of_isMaximal_comap (R := O) Q ((q.comap _).isMaximal ?_))).ge
    intro e
    have : (p : O) = 0 := e.le (by simpa using l)
    simpa [NeZero.ne p] using congrArg (algebraMap O C) this
  obtain ⟨e, le⟩ := Ideal.exists_pow_le_of_le_radical_of_fg rad (IsNoetherian.noetherian _)
  have lt : ‖(p : C)‖ < 1 := by
    rw [← map_natCast (algebraMap (PadicAlgCl p) C), norm_algebraMap', ← map_natCast (algebraMap ℚ_[p] (PadicAlgCl p)), norm_algebraMap']
    exact Padic.norm_p_lt_one
  refine Metric.continuous_iff'.2 fun x ε h => ?_
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (div_pos h pos) lt
  filter_upwards [c (e * k) x] with y m
  rw [ringJacobson_eq_maximalIdeal, pow_mul] at m
  have m := Submodule.smul_mono_left (Ideal.pow_right_mono le k) m
  rw [Ideal.span_singleton_pow, Submodule.ideal_span_singleton_smul] at m
  obtain ⟨z, m, eq⟩ := m
  rw [dist_eq_norm, ← eq]
  refine lt_of_le_of_lt ?_ ((lt_div_iff₀ pos).1 hk)
  show ‖(p : Λ) ^ k • z‖ ≤ _
  rw [Algebra.smul_def, map_pow, map_natCast, norm_mul, norm_pow]; gcongr; exact hb z m

variable (π : LocalGroupEmbedding u) {y : Tay N.E (𝔹 O D) R} (bl : blks O D ≤ y.ker) (t : ordinaryBlockIdeal O D ≤ y.prime)
include bl t

theorem exists_def : ∃ (Δ : Def (D.𝒦 π.g) C R (Fin D.N)) (δ : Fin D.N → (D.𝒦 π.g).fixingSubgroup →* Rˣ), Δ.r = R.r ∧
    (∀ s, Δ.U s = π.U ((uB O D).map y.f) s) ∧ (∀ i s, (δ i s).1 = π.δ ((uB O D).map y.f) s i) ∧ (∀ i s, R.r (δ i s) = Δ.V s i i) ∧ IsOrd Δ.V D.h := by
  have J := jet_blk y (num_local _) bl
  have T := tri_res y t
  have k := cont_lin y (num_local _) bl u
  generalize (uB O D).map y.f = P at J T k
  have r (i s) : R.r (π.δ P s i) = R.r (π.U P s i i) := by unfold LocalGroupEmbedding.δ LocalGroupEmbedding.U; cases up u.1.1 <;> exact (T.diag ..).symm
  refine ⟨⟨⟨⟨π.U P, by simp [LocalGroupEmbedding.U, J.one]⟩, fun a b => ?_⟩, fun i j l => ?_, R.r⟩,
    fun i => MonoidHom.toHomUnits ⟨⟨(π.δ P · i), by simp [LocalGroupEmbedding.δ, J.δ_one]⟩, fun a b => ?_⟩, rfl, fun _ => rfl, fun _ _ => rfl, r, ?_, ?_, ?_, ?_⟩
  · simp only [LocalGroupEmbedding.U]; cases up u.1.1 <;> simp [J.mul]
  · exact ((continuous_of (Λ := N.Λ) p bd (k l (up u.1.1) i j)).comp π.e.continuous).congr fun s => congrArg (fun M => l (M i j)) (U_eq π P s).symm
  · simp only [LocalGroupEmbedding.δ]; cases up u.1.1 <;> simp only [J.δ_mul, mul_inv_rev, map_mul, if_true, Bool.false_eq_true, if_false]
    exact mul_comm _ _
  · exact continuous_matrix fun i j => ((continuous_of (Λ := N.Λ) p bd (k R.r.toLinearMap (up u.1.1) i j)).comp π.e.continuous).congr fun s =>
      congrArg (fun M => R.r (M i j)) (U_eq π P s).symm
  · intro i j ne
    have : 1 ≤ |(j.1 - i.1 : ℤ)| := Int.one_le_abs (by omega)
    rw [show D.h i - D.h j = D.κ * (j.1 - i.1 : ℤ) by simp only [h_eq]; ring, abs_mul, Nat.abs_cast]
    nlinarith [D.two_le_κ]
  · intro g i j lt
    have := (h_anti D).lt_iff_gt.1 lt
    show R.r (π.U P g i j) = 0
    unfold LocalGroupEmbedding.U
    cases e : up u.1.1 <;> exact T.tri u _ _ _ (by simpa [out_iff, e])
  · intro w d i
    have I : (π.e (weilToGalois w)).1.1 ∈ u.1.1.place.I := by
      rw [π.eq, ← π.place]; exact D.B.dec_mem_I.2 ((L.Blk.exists_weil_iff _ 0).1 ⟨w.1, rfl, d⟩)
    have ε : D.K.ε (π.e (weilToGalois w)).1 = L.Blk.cyc w.1 := (congrArg (eps p) (π.eq _)).trans (D.B.eps_dec ..)
    have z : ⇑((algebraMap O C).comp (padicIntHom p O)) = fun a : ℤ_[p] => algebraMap (PadicAlgCl p) C (algebraMap ℚ_[p] _ a) := by
      refine PadicInt.denseRange_natCast.equalizer (AddMonoidHomClass.continuous_of_bound _ 1 fun x => ?_) (by fun_prop) (by ext; simp)
      obtain rfl | ne := eq_or_ne x 0; · simp
      rw [PadicInt.unitCoeff_spec ne]
      have : ‖(p : C)‖ = ‖(p : ℤ_[p])‖ := by
        rw [← map_natCast (algebraMap (PadicAlgCl p) C), norm_algebraMap', ← map_natCast (algebraMap ℚ_[p] (PadicAlgCl p)), norm_algebraMap']; rfl
      simp only [map_mul, map_pow, map_natCast, norm_mul, norm_pow, this, PadicInt.norm_units, one_mul]
      exact mul_le_of_le_one_left (by positivity) (bd _)
    have nr : nrm C w = algebraMap O C (padicIntHom p O (L.Blk.cyc w.1)) := by
      refine Eq.trans (congrArg (algebraMap (PadicAlgCl p) C) ?_) (congrFun z _).symm
      have := L.Blk.algNorm_recip w
      rw [d, zpow_zero, mul_one] at this
      rw [← this, Algebra.norm_eq_prod_embeddings]; simp [L.Blk.mono]
    refine (r i _).symm.trans ?_
    rw [nr, ← ε, show π.δ P (weilToGalois w) i = P.δ u (sg (up u.1.1) (π.e (weilToGalois w))) i by simp only [LocalGroupEmbedding.δ, sg, apply_ite π.e, map_inv]]
    exact J.wt u _ i I

theorem unique {y' : Tay N.E (𝔹 O D) R} (bl' : blks O D ≤ y'.ker) (pt : y'.pt = y.pt) (v : HasLocalConditionAtP ((uB O D).map (N.Λ.val.comp y.pt)))
    {ϑ : R} (ne : ϑ ≠ 0) (so : SocleIdeal (.span {ϑ})) (sub : ∀ r, y'.f r - y.f r ∈ Ideal.span {ϑ}) :
    letI P := (uB O D).map y.f; letI P' := (uB O D).map y'.f
    P'.δ = P.δ → (∀ g, (P'.c u g).det = (P.c u g).det) → π.Periods C P → π.Periods C P' →
      Cob (.span {ϑ}) (sd (up u.1.1) (P.c u)) (sd (up u.1.1) (P'.c u)) := by
  intro eδ det per per'
  obtain ⟨Δ, δ, r, U, d, res, o⟩ := exists_def bd π bl t
  obtain ⟨Δ', -, -, U', -⟩ := exists_def bd π bl' (by rwa [Tay.prime, pt])
  have ex (g i j) : ∃ c : C, Δ'.U g i j = Δ.U g i j + c • ϑ := by
    obtain ⟨a, e⟩ := Ideal.mem_span_singleton'.1 (show Δ'.U g i j - Δ.U g i j ∈ Ideal.span {ϑ} by
      rw [U, U']; unfold LocalGroupEmbedding.U; cases up u.1.1 <;> exact sub _)
    exact ⟨R.r a, by rw [← so.mul _ _ (Ideal.subset_span rfl), e, add_sub_cancel]⟩
  choose c hc using ex
  have V : ⇑Δ.V = π.U ((uB O D).map (N.Λ.val.comp y.pt)) := by
    ext g i j
    show Δ.r (Δ.U g i j) = _
    rw [r, U]; unfold LocalGroupEmbedding.U; cases up u.1.1 <;> exact y.res _
  have tr (X : Def (D.𝒦 π.g) C R (Fin D.N)) (P : Blk D R) (U : ∀ s, X.U s = π.U P s) (d : ∀ i s, (δ i s).1 = π.δ P s i) (per : π.Periods C P)
      (det : ∀ g, (X.U g).det = (Δ.U g).det) : IsTrue C X.U δ fun g => (Δ.U g).det * ↑(∏ i, δ i g)⁻¹ :=
    ⟨fun g => by rw [det, ← Units.coe_prod, Units.inv_mul_cancel_right], fun i hi => by have := per i hi; simp only [← U, ← d] at this; exact this⟩
  obtain ⟨Z, H⟩ := IsTrue.unique (by have := D.B.seven_le; omega) o (h_anti D).antitone (V ▸ v u π) (tr Δ _ U d per fun _ => rfl)
    (tr Δ' _ U' (by simpa only [LocalGroupEmbedding.δ, eδ] using d) per' fun g => by
      rw [U, U']; unfold LocalGroupEmbedding.U; split_ifs <;> simp only [Matrix.det_transpose, det])
    (r ▸ res) ne (r ▸ so.r _ (Ideal.subset_span rfl)) (fun s => r ▸ so.mul s _ (Ideal.subset_span rfl)) hc
  refine ⟨Z.map (· • ϑ), fun i j => Submodule.smul_of_tower_mem _ _ (Ideal.subset_span rfl), π.e.surjective.forall.2 fun g i j l => ?_⟩
  have hV (i j) : Δ.V g i j = R.r (Δ.U g i j) := r ▸ rfl
  rw [← U_eq, ← U_eq, ← U, ← U', hc, H g i j l]
  simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.map_apply, sub_smul, Finset.sum_smul, hV, mul_smul_comm, smul_mul_assoc, mul_comm ϑ,
    so.mul _ ϑ (Ideal.subset_span rfl), smul_smul, mul_comm (Z _ _)]

end ArtinAllFields.EF.LocalAtP.LocalBlocks₂
