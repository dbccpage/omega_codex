import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Families.LocalValues.JetsOfGeneratorsEnv
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Analysis.Carriers.ProjectionsInCone

open Filter Topology Matrix Fintype NumberField
open scoped NNReal Kronecker
noncomputable section
namespace TranscendenceDegreeOne.E
open AbcFoundations HCone HeightLimitLattices HeightLimitLattices.Gr HeightLimitLattices.WF FiniteLengthSystem PeriodBoundConeSystems JetModuleSystems JetModuleSystems.Vl JetModuleSystems.UltrafilterModuleSystem PP Classical
open MumfordTateTateForms.N (mx Tri)
open MumfordTateTateForms.LU (PadicSubfieldElementCondition)
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid
open JetModuleSystems.S MumfordTateTateForms.LG TranscendenceDegreeOne.E.Cx TranscendenceDegreeOne.E.Cx.Pt
open MumfordTateTateForms.LU (ExtendsOnConstants RelatedPadicPoints ExtendsTaylorMap exists_extendsTaylorMap_X_eq vlift exists_algebraic_approximation_coeff exists_separated_branches exists_left_inverse_up_to_prime_pow exists_lagrange_interpolation_mod_ideal exists_mul_factorial_eq_p_pow)
open MvPowerSeries (coeff constantCoeff)
variable {K₀ : IntermediateField ℚ ℂ} {n g : ℕ} {Φ : Raw K₀ n g} {K : IntermediateField ℚ ℂ} [NumberField K]
  {A : Arith} {l k δ : ℕ} {Ax : Type} [Fintype Ax] [DecidableEq Ax] {p : ℕ} [Fact p.Prime] {c : Cx A Φ K l k δ Ax} {π : c.Pt p}
variable {ι κ μ : ExponentialSizeIndexSets c.b} {e e' : BoxSides c.b c.V} {m : ℕ → ℕ} {u u₁ : c.S.X ((ι.mul c.β).mul e.ix)} {u' : c.S.X ((ι.mul c.β).mul e'.ix)} {Λ Λ' : π.Loc} {z z' : π.w.S.X (Λ.I ι)}
theorem map_cg {R ι κ : Type} [CommRing R] [Fintype ι] [Fintype κ] {M : FiniteLengthSystem.{0} R} {t t' : Matrix κ ι R} (h : ∀ y x, t y x = t' y x) (S : M.Sub ι) : S.map t ≤ (S.map t' : M.Sub κ) :=
  (congrArg (Sub.map · _) (Matrix.ext h)).le
theorem mul_kroneckerOne_vector_apply {R ι σ ν : Type} [CommRing R] [Fintype σ] [Fintype ν] [DecidableEq σ] (t : Matrix ι (σ × ν) R) (d : Matrix ν Unit R) (y s) :
    (t * oneKronecker σ d) y (s, ()) = ∑ x, t y (s, x) * d x () := by simp [Matrix.mul_apply, sum_prod_type, one_apply]
namespace Cx.Pt.Loc
theorem chi_generator_apply {j m} {e : c.V → ℕ} {ι : Type} [DecidableEq ι] (q) (i : ι) (s) : Λ.χ Λ.ph j q (gn p c j m e ι i s) =
    if i = s.1.1 then (p : ℂ_[p]) ^ m • Λ.χ Λ.ph j q (c.cov.fr j s.1.2 * c.cov.y j (.monomial (mon s.2) 1)) else 0 := by
  rw [gn, Matrix.smul_apply, Cov.gen, rowS, smul_eq_mul, ← Nat.cast_pow, ← nsmul_eq_mul, map_nsmul, ← Nat.cast_pow, Nat.cast_smul_eq_nsmul]; split_ifs <;> simp
theorem chi_local_value {j} (q f y) : π.o.rd j (Λ.χ Λ.ph j q f y fun i => ⟨0, Λ.o.pos j i⟩) = coeff (mon y) (π.o.rs j (π.TT (Λ.ph j q.1) (sf (Λ.w j) q.2) f)) :=
  (Pw.residue_jetMatrix _ _).trans (mon_z (Λ.o.pos j) _ _)
theorem localCopies_injective (h : π.w.S.cp (ν := μ) 1 z = π.w.S.cp 1 z') : z = z' := ((moduleSystemLawsStatement_holds _ _ _ π.w.S).cp_iso 1).1.injective h
theorem Val.uniq (h : Λ.Val u z) (h' : Λ.Val u z') : z = z' := localCopies_injective ((h'.2 ι _).1 ((h.2 ι _).2 rfl))
theorem V.up (h : Λ.V u z) (L : IsLinked₂ u u') : Λ.V u' z := fun t => let ⟨v, _, _, g, a⟩ := h t; ⟨v.trans (L.val t).symm, _, _, L.gd t _ g, a⟩
variable (R : Le' (c := c) 4 1 (π.r ·))
include R
omit R in
theorem eventually_integral_generator (X : Λ.LocalJetData e) : ∀ᶠ j in c.UU, ∀ q i s, π.o.PadicMatrixCondition j (Λ.χ Λ.ph j q (gn p c j ((Λ.N j + 1) * ∑ u, Λ.a.e j u) (e.e j) (ι.ι j) i s)) := by
  filter_upwards [Λ.gp, Λ.tm.1, X.le, Λ.iw] with j G T l i q _ _ using Pw.jetMatrix_integral ((G _).generator_mem_integralSeries (i.sf _) l T _ _)
theorem V.ge (h : Λ.V u z) (X : Λ.LocalJetData e) (f : Fam e u) {z'} (a : π.w.S.Into (Λ.ev ι μ e) (π.w.D.red u) z') (t) : (π.w.S.cp 1 z).step t ≤ z'.step t := by
  have L := IsLinked₂.refl f
  have T := Λ.tm
  have I := eventually_integral_generator (ι := ι) X
  obtain ⟨s, s', a, a', d⟩ := (into_iff.1 a t).eq
  refine (class_copy_eq_step (h.im R X T L t _ ((cl_e s).trans a))).ge.trans ((UltrafilterModuleSystem.cl_mono ?_).trans ((cl_e s').trans a').le)
  filter_upwards [d, I, Λ.psi] with j d I ps
  refine (Sub.map_one _).ge.trans (pi_map_le fun q => ?_)
  rw [Sub.map_map]
  refine le_trans (Sub.map_mono _ ((π.w.S.a j).one _ _).ge) (d (1, _) ⟨rfl, fun q' y => if q' = q ∧ y.1 = fun i => ⟨0, Λ.o.pos j i⟩ then p ^ ((Λ.N j + 1) * ∑ u, Λ.a.e j u) else 0,
    fun _ _ => by beta_reduce; split_ifs; exacts [pow_mem (natCast_mem _ _) _, zero_mem _], fun y s => ?_⟩)
  have A : (if y.1.1.1 = s.1.1 then (Λ.ψ j (c.cov.fr j s.1.2 * c.cov.y j (.monomial (mon s.2) 1)) *ᵥ fun x => if y.2 = q ∧ x.1 = fun i => ⟨0, Λ.o.pos j i⟩ then
      (p : ℂ_[p]) ^ ((Λ.N j + 1) * ∑ u, Λ.a.e j u) else 0) (y.1.1.2, y.1.2) else 0) =
      if y.2 = q then Λ.χ Λ.ph j y.1.2 (gn p c j ((Λ.N j + 1) * ∑ u, Λ.a.e j u) (e.e j) _ y.1.1.1 s) y.1.1.2 fun i => ⟨0, Λ.o.pos j i⟩ else 0 := by
    rw [chi_generator_apply, ps]; split_ifs <;> simp [mulVec, dotProduct, sum_prod_type (α₂ := Λ.B.ι j), blockDiagonal_apply, mul_comm, *]
  refine ⟨by beta_reduce; rw [A]; split_ifs; exacts [I _ _ _ _ _, zero_mem _], ?_⟩
  rw [← Pw.placeReduction_eq_projection]; beta_reduce
  rw [A, apply_ite (π.o.rd j), Pw.placeReduction_zero, chi_local_value]
  by_cases n : y.2 = q <;> simp [Matrix.mul_apply, one_apply, Prod.ext_iff (x := y), n, cM]
omit R in
theorem V.into (h : Λ.V u z) (X : Λ.LocalJetData e) (f : Fam e u) : π.w.S.Into (Λ.ev ι μ e) (π.w.D.red u) (π.w.S.cp 1 z) := into_iff.2 fun t => by
  have L := IsLinked₂.refl f
  have T := Λ.tm
  have I := eventually_integral_generator (ι := ι) X
  obtain ⟨F, g⟩ := L.cg t
  obtain ⟨x, _, a, _, b⟩ := id g
  obtain ⟨y, d, d'⟩ := rep_ge (h.max L.nice g le_rfl (nearModuleBound_of_has_generators Λ.gp T X.le (b.mono fun _ b => b.1)))
  let Y : π.w.S.SubobjectSequence ((Λ.I ι).mul μ) := fun j => (cpS (μ.ι j) (y j)).comap ((p : π.o.O j) ^ ((Λ.N j + 1) * ∑ u, Λ.a.e j u) • (1 : Matrix (((Λ.I ι).mul μ).ι j) (((Λ.I ι).mul μ).ι j) _))
  refine ⟨_, fun j => π.w.S.e.symm (Y j), (cl_red a).ge, (cl_pow T.2 (.of_forall fun j => Sub.map_le_iff.2 le_rfl)).trans (class_copy_eq_step d).le, ?_⟩
  filter_upwards [I, Λ.psi] with j I ps
  rintro ⟨_, θ⟩ ⟨rfl, v, iv, rd⟩
  rw [OrderIso.apply_symm_apply, OrderIso.apply_symm_apply, rnR, (π.w.S.a j).one]
  refine Sub.map_le_iff.1 ((Sub.map_map _ _ _).trans_le (map_le_pi fun q' => le_trans (map_le_pi fun q => ?_) (d' j)))
  refine (map_cg (fun y s => ?_) _).trans ((le_pi_map (S := fun _ => _) _ ()).trans ((Sub.map_map _ _ _).ge.trans
    (Sub.map_mono _ (copy_map_oneKronecker_le (.of fun x (_ : Unit) => π.o.rd j (v q' (x, q)))))))
  obtain ⟨i, rd⟩ := rd ((y, q), q') s
  have A : ∑ x, Λ.χ Λ.ph j q (gn p c j ((Λ.N j + 1) * ∑ u, Λ.a.e j u) (e.e j) _ y.1 s) y.2 x * v q' (x, q) = (p : ℂ_[p]) ^ ((Λ.N j + 1) * ∑ u, Λ.a.e j u) *
      if y.1 = s.1.1 then (Λ.ψ j (c.cov.fr j s.1.2 * c.cov.y j (.monomial (mon s.2) 1)) *ᵥ v q') (y.2, q) else 0 := by
    rw [chi_generator_apply, ps]; split_ifs <;> simp [mulVec, dotProduct, sum_prod_type (α₂ := Λ.B.ι j), blockDiagonal_apply, Finset.mul_sum, mul_assoc]
  rw [of_apply, of_apply, Matrix.smul_mul, Matrix.one_mul, Matrix.smul_apply, smul_eq_mul, rd, ← Pw.placeReduction_eq_projection, ← Pw.placeReduction_prime_pow, ← Pw.placeReduction_mul (pow_mem (natCast_mem _ _) _) i,
    ← A, Pw.placeReduction_sum fun x => mul_mem (I _ _ _ _ _) (iv _ _)]
  rw [of_apply, mul_kroneckerOne_vector_apply]
  exact Finset.sum_congr rfl fun x _ => Pw.placeReduction_mul (I _ _ _ _ _) (iv _ _)
theorem V.val (h : Λ.V u z) (X : Λ.LocalJetData e) (f : Fam e u) : Λ.Val u z := by
  have mn : ∀ μ, (π.w.S.cp (ν := μ) 1 z).mean = u.mean := fun μ => (mean_map_filtration _ _).trans (congrArg (fun μ => ∫ a, a ∂μ) (law_eq fun t => (h t).1))
  exact ⟨law_eq fun t => (h t).1, fun μ z' => ⟨fun a => (Fil.eq_of_le_of_mean (h.ge R X f a.1) (a.2.trans (mn μ).ge)).symm, fun a => a ▸ ⟨h.into X f, (mn μ).le⟩⟩⟩
theorem V.grd (h : Λ.V u z) (W : WholeJets Λ e) : Λ.Grd u z := fun Λ' t f d e' u' z' U X' v _ H => by
  have L' := IsLinked₂.up U
  obtain ⟨z', h', -⟩ := ex_V R X' Λ'.tm L'
  obtain rfl := ((h'.up L').val R X' (up_fam U X'.1)).uniq v
  obtain ⟨e₁, u₁, U₁, X⟩ := W.up U.1
  have q := UltrafilterModuleSystem.AsymptoticMatrixCondition.equiv (S := π.w.S) (ι := Λ'.I ι) (κ := (Λ.I ι).mul t.ix) fun j => ⟨fun x => (((x.1.1, (d j x.1.2).1), f j x.2), (d j x.1.2).2),
    fun x => ((x.1.1.1, (d j).symm (x.1.1.2, x.2)), (f j).symm x.1.2), fun _ => by simp, fun _ => by simp⟩
  refine (ext_le fun s => ⟨?_, ((LengthPreservingMonotoneMap.hv _ _).trans ((val_op q).trans ((h' s).1.trans ((UltrafilterModuleSystem.value_step_copy _).trans (h s).1).symm))).le⟩).symm
  obtain ⟨F, g⟩ := L'.cg s
  obtain ⟨x, _, a, _, b⟩ := (IsLinked₂.up U₁).gd s F g
  obtain ⟨m, T, T'⟩ : ∃ m, Λ.Tm m ∧ Λ'.Tm m := ⟨_, Λ.tm.add Λ'.tm.2, by rw [add_comm (G := ℕ → ℕ)]; exact Λ'.tm.add Λ.tm.2⟩
  obtain ⟨y, i, i'⟩ := rep_ge (h'.max L'.nice g le_rfl (nearModuleBound_of_has_generators Λ'.gp T' ((X.le.and H).mono fun j a u => (a.1 u).trans (Nat.le_of_pred_lt (by
    have := (a.2.1 ((f j).symm (Classical.arbitrary _, fun u => ⟨_, Nat.pred_lt (Λ.a.pos j u).ne'⟩))).2 u
    rw [Equiv.apply_symm_apply] at this
    exact this.trans_lt (Fin.isLt _)))) (b.mono fun _ b => b.1)))
  refine (class_copy_eq_step (h.im R X T (IsLinked₂.up U₁) s _ (cl_red a))).ge.trans ((UltrafilterModuleSystem.cl_mono ?_).trans (cl_gr (fun _ _ _ _ => rfl) (cl_op q i)).le)
  filter_upwards [H, Λ'.gp] with j H G
  refine (Sub.pi_mono fun _ => cM_le x j).trans ((tri_le _ (f j) (d j) H.2.1 _ (fun q i s => π.o.rs j (π.TT (Λ'.ph j q.1) (sf (Λ'.w j) q.2) (gn p c j (m j) (e₁.e j) (ι.ι j) i s)))
    (Θ' := fun q => (via (Λ'.χ Λ'.ph j q) (gn p c j (m j) (e₁.e j) (ι.ι j))).map (π.o.rd j)) (fun q y x => ?_) fun _ _ _ => Pw.residue_jetMatrix _ _).trans (gradedTranslateSubmodule_mono (Sub.map_mono _ (i' j))))
  refine Eq.trans (congrArg (π.o.rd j) ?_) (Pw.residue_jetMatrix _ _)
  change jm _ (π.TT (sg _ (Λ.sh j (f j q).1)) (sf (Λ.w j) (f j q).2) (gn p c j (m j) (e₁.e j) _ y.1 x.1)) y.2 x.2 = _
  rw [(H.1 q).1]
  exact congrFun₂ ((G q.1).jetMatrix_generator_congr (fun u => by rw [sf, (H.1 q).2]; exact (((jH _).map_add _ _).trans (congrArg (· + _) (H.2.2 u).symm)).trans ((jH _).map_add _ _).symm) y.1 x.1) y.2 x.2
theorem bar_V (W : WholeJets Λ e) (f : Fam e u) : Λ.V u (Λ.bar u) := by
  obtain ⟨e₁, u₁, U, X⟩ := W.up f
  obtain ⟨z, h, -⟩ := ex_V R X Λ.tm (IsLinked₂.up U)
  have : ∀ z', Λ.Grd u z' → _ = π.w.S.cp 1 z' := fun z' g => g Λ (Sd1 _ _) (fun _ => .refl _) (fun _ => ⟨fun x => (x, fun _ => ⟨0, one_pos⟩), Prod.fst, fun _ => rfl,
    fun x => Prod.ext rfl (funext fun i => Fin.ext (Nat.lt_one_iff.1 (x.2 i).2).symm)⟩) e₁ u₁ z U X ((h.up (IsLinked₂.up U)).val R X (up_fam U X.1)) (.inl W)
    (.of_forall fun _ => ⟨fun _ => ⟨rfl, fun _ => rfl⟩, fun _ _ => rfl, fun _ => rfl⟩)
  exact (show z = Λ.bar u from localCopies_injective ((this _ (h.grd R W)).symm.trans (this _ (epsilon_spec ⟨z, h.grd R W⟩)))) ▸ h
theorem V.bar (h : Λ.V u z) (W : WholeJets Λ e) (f : Fam e u) : Λ.bar u = z := (bar_V R W f).uniq (IsLinked₂.refl f).nice h
theorem exists_value_of_wholeJets (W : WholeJets Λ e) (f : Fam e u) : ∃ (e' : BoxSides c.b c.V) (u' : c.S.X ((ι.mul c.β).mul e'.ix)), Cx.Up u u' ∧ Λ.SidesAgreeExceptOrderOne e' (fun _ => False) ∧ Λ.Val u' (Λ.bar u) :=
  let ⟨_, _, s, t⟩ := W.up f; ⟨_, _, s, t, ((bar_V R W f).up (IsLinked₂.up s)).val R t (up_fam s t.1)⟩
theorem whole_and_eq_bar_of_value (U : Cx.Up u u') (X : Λ.LocalJetData e') (h : Λ.Val u' z) : WholeJets Λ e ∧ z = Λ.bar u :=
  ⟨whole_of_up U X, h.uniq (((bar_V R (whole_of_up U X) U.1).up (IsLinked₂.up U)).val R X (up_fam U X.1))⟩
theorem bar_cst (W : WholeJets Λ e) (x : c.S.X ι) : Λ.bar (e := e) (c.S.cp 1 (c.S.cp 1 x)) = π.w.S.cp 1 (π.w.S.cp 1 (π.w.D.red x)) := by
  have f := (family_copy_and_op W.1 ι).1 x
  obtain ⟨e₁, _, U, X⟩ := W.up f
  have h := bar_V R W f
  refine ext_le fun t => ⟨?_, ((h t).1.trans (((UltrafilterModuleSystem.value_step_copy _).trans (UltrafilterModuleSystem.value_step_copy _)).trans
    (((UltrafilterModuleSystem.value_step_copy _).trans (UltrafilterModuleSystem.value_step_copy _)).trans (show val ((π.w.D.red x).step t) = val (x.step t) from LengthPreservingMonotoneMap.hv _ _)).symm)).ge⟩
  obtain ⟨y, a⟩ := cl_surj (x.step t)
  have i := h.im R X Λ.tm (IsLinked₂.up U) t
  obtain ⟨-, r, q, rfl⟩ := U
  refine (i _ (cl_red (cl_op q (class_copy_eq_step (class_copy_eq_step (class_copy_eq_step a)))))).ge.trans ((UltrafilterModuleSystem.cl_mono (Λ.gp.mono fun j G => ?_)).trans (class_copy_eq_step (class_copy_eq_step (cl_red a))).le)
  refine (Sub.map_mono _ (((π.w.D.r j _).monotone (b := cpS (e₁.ix.ι j) (cpS (c.β.ι j) (y j))) (JetModuleSystems.pi_map_le (t := bM _ (ι.mul c.β) e₁ e r j) fun s => pi_map_pi fun v' v => scal_le
    (if JetModuleSystems.mon v' = Vl.sm (e.e j) (JetModuleSystems.mon s) + JetModuleSystems.mon v then 1 else 0) fun a' a =>
      (blockMatrix_apply_ite (ι := ι.mul c.β) j (a', v') ((a, v), s)).trans (by by_cases h : a' = a <;> simp [h]))).trans_eq
      ((π.w.D.r_pi _).trans (congrArg Sub.pi (funext fun _ => π.w.D.r_pi _))))).trans (pi_map_pi fun q s => pi_map_pi fun v i => scal_le (coeff (JetModuleSystems.mon v) (π.o.rs j
        (FrameSeries ((Λ.N j + 1) * ∑ u, Λ.a.e j u) (Λ.ph j q.1) (sf (Λ.w j) q.2) i (fun u => s (Sum.inr u)) * ∏ i, (.C (π.x i) + .X i) ^ (s (Sum.inl i) : ℕ)))) fun _ _ => by
        rw [of_apply, of_apply, cM, (G _).eval_generator_eq_ite, apply_ite (π.o.rs j), apply_ite (coeff _)]; exact if_congr .rfl rfl (congrArg _ (π.o.rsH j n).map_zero))
theorem bar_iso (W : WholeJets Λ e) {H : ℕ → ℕ} (l : Lil c.b (fun j => max (c.b.H₀ j ^ 2) (H j)) (π.r ·)) : IsoOn (Lw e H ι) Λ.bar := See.isoOn
  ⟨(c.bk.cn ι e W.1).2.inter (c.isClosed_boundCone H _), (c.bk.cn ι e W.1).1.inter (c.isCone_boundCone H _), fun u a => have h := bar_V R W a.1
    (norm_le_of_val_step_eq (π.w.S.mass_N.trans c.S.mass_N.symm) fun t => (h t).1).antisymm (norm_le_of_val_step_eq (c.S.mass_N.trans π.w.S.mass_N.symm) fun t => (h t).1.symm), fun u a u' a' => by
    obtain ⟨-, e₁, r, X, -, q⟩ := id W
    obtain ⟨Ψ, f, T⟩ := ex_tot π
    obtain ⟨C, s⟩ := Λ.exists_card_index_le_const_mul
    have E := (χ_emb (Λ := Λ) T).mono fun _ => Eq.symm
    have L := IsLinked₂.up ⟨a.1, r, q _, rfl⟩
    refine (stepwiseImage_jets_of_generators R X T Λ.tm L).iso (Λ.emb f) s L.nice (stepwiseImage_jets_of_generators R X T Λ.tm (IsLinked₂.up ⟨a'.1, r, q _, rfl⟩)) ((bar_V R W a.1).congr E) ((bar_V R W a'.1).congr E) ?_
    rw [((moduleSystemLawsStatement_holds _ _ _ π.w.S).op_iso _ (quasiInvertible_cyclicMatrix R X T Λ.tm)).1.dist_eq, ((π.w.red_iso _ _ (c.heightBound_admissible H) l).2 _ (low_up a.2 (q _)) _ (low_up a'.2 (q _))).1]
    exact (((moduleSystemLawsStatement_holds _ _ _ c.S).op_iso _ (q _)).1.dist_eq _ _).trans (((moduleSystemLawsStatement_holds _ _ _ c.S).cp_iso 1).dist_eq _ _)⟩
end Cx.Pt.Loc

end TranscendenceDegreeOne.E
