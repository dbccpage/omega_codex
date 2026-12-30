import Gln.AutomorphicForms.GeneralLinear.NumberFields.Statements.LanglandsGroup.DataAndLifts
import Gln.AutomorphicForms.GeneralLinear.NumberFields.Parts.Footing

open NumberField Filter RamanujanSelberg Matrix Complex
open GeneralLinearForms.SatakeSystemBackground (Sys)
open GeneralLinearForms.LanglandsGroupStatements (IsWeaklyAutomorphic FunctorialLifts₂.sat FunctorialLifts₂.ps)
open GeneralLinearForms.Local (Has lr LocalRootRules CompletionLanglandsSubgroup LG)
open GeneralLinearForms.ExactTransfers (HasIsobaricInfinitesimalCharacter₂)
open Automorphic (IsChar isChar_iff)
open Automorphic.Curve (extend)
open scoped Classical ComplexConjugate

noncomputable section
namespace GeneralLinearForms.MainStatements₂.Group.CorrespondenceLemmas
open ModelCorollaries.Statement (Corresponds HasSharpMean)
open GeneralLinearForms.Link
variable {K N : Type} [Field K] [NumberField K] [Field N] [NumberField N] [Algebra K N] [IsGalois K N] {W : CommonWitness} {ε : K →+* Qbar}

theorem trace_pow {d : ℕ} (U : ComplexUnitaryGroup₂ d) (j : ℕ) : powerSum j (unitaryMatrixEigenvalues U) = (U ^ j).val.trace := LanglandsGroupStatements.uni_pow U j

theorem release (π : CuspidalRep K) : ∃ f : FormsOfAllRanks.Statement.Eigenform π.n K, f.φ = π.form.φ ∧ ∀ᶠ v in cofinite, Finset.univ.val.map (f.α v) = π.roots v := by
  let S := (eventually_cofinite.1 (ae₁ π)).toFinset
  have h (v) (hv : v ∉ S) : Sat v π.form.φ (π.roots v) := by simpa [S] using hv
  have : ∀ v, ∃ α : Fin π.n → ℂ, v ∉ S → Finset.univ.val.map α = π.roots v := fun v => by
    by_cases hv : v ∈ S
    · exact ⟨0, fun h' => absurd hv h'⟩
    · exact (LanglandsGroupStatements.exists_list _ (h v hv).1).imp fun _ e _ => e
  choose α hα using this
  exact ⟨⟨π.form.φ, S, α, isCuspK_iff.1 (LanglandsGroupStatements.isCuspK_of_isCuspForm π.form.cusp), fun v hv => Main.SatakeParameterComparison.hasSatake (hα v hv ▸ h v hv)⟩, rfl,
    S.eventually_cofinite_notMem.mono hα⟩

theorem normalised {π : CuspidalRep K} {f : FormsOfAllRanks.Statement.Eigenform π.n K} (e : f.φ = π.form.φ) : Normalised π ↔ ModelCorollaries.Statement.CuspFormAnyRank.IsNormalised ⟨π.n, π.pos, f⟩ := by
  have d (z : (Ad K)ˣ) : GeneralLinearGroup.scalar (Fin π.n) z = blockScalarDiagonal π.n z := Units.ext (by
    show Matrix.scalar _ _ = diagonal _
    rw [Matrix.scalar_apply]
    congr 1
    funext a
    simp)
  have m : π.form.φ ∈ π.vectors := (Level.mem (s_form K) π).1
  refine ⟨fun h z t a b c g => ?_, fun h φ hφ z t a b c g => ?_⟩
  · show f.φ _ = f.φ _
    rw [e, d]; exact h _ m z t a b c g
  · have k (g) : π.form.φ (blockScalarDiagonal π.n z * g) = 1 * π.form.φ g := by rw [one_mul, ← e, ← d]; exact h z t a b c g
    exact (((π.generates _ m).ge hφ).2.1 z 1 k g).trans (one_mul _)

theorem gal_real (W : CommonWitness) (t : ℝ) : W.M.gal (W.M.Z.real t) = 1 := AlgEquiv.ext fun a =>
  RayClassTheory.real_mem (S := (MulAction.stabilizer _ a).comap W.M.gal.toMonoidHom) ((stabilizer_isOpen_of_isIntegral (K := ℚ) a).preimage W.M.gal.continuous) t

theorem isLine (W : CommonWitness) : IsLine W.L W.M.Z.pos W.M.Z.real := by
  obtain ⟨_, _, _, _, _, _, -, -, -, -, a, b, -⟩ := W.built
  exact ⟨⟨W.M.Z.continuous_pos, (Isometry.of_dist_eq fun s t => (W.M.Z.dist_real s t).trans (Real.dist_eq s t).symm).continuous⟩, ⟨W.M.Z.pos_mul, W.M.Z.real_add⟩,
    W.M.Z.real_comm, fun t => ⟨W.M.Z.pos_real t, gal_real W t⟩, fun p _ g => a ⟨p, Fact.out⟩ g, b⟩

variable (g : Good K)
include g

variable (W ε) in
theorem labels : ∃ (L : GaussianFoundations.Lin) (_ : GaussianFoundations.World L) (_ : GaussianFoundations.Integers.Large L) (Θ : GaussianFoundations.Integers.Theta L) (C : GaussianFoundations.Integers.Cover Θ W.M.Z) (Λ : LanglandsGroupTheory.Labels C K)
    (J : Λ.group →ₜ* W.L.sub ε), LFunctionPoles₂.PoleHypotheses Λ ∧ Function.Surjective J ∧ (∀ w, W.M.Z.pos (J w).val = W.M.Z.pos w) ∧ (∀ w t, (J w).val = W.M.Z.real t ↔ w.val = W.M.Z.real t) ∧
      ∀ P d (ρ : UnitaryRep (W.L.sub ε) d), W.L.IsParameter ε P ρ → Corresponds Λ (ρ.comp J) P.roots := by
  obtain ⟨L, _, _, _, _, S, -, -, -, lab, -⟩ := W.built
  obtain ⟨Λ, c, cv, hc⟩ := lab K
  obtain ⟨x, h⟩ := GoodField₂.Group.ex W.toScene ε
  let J : Λ.group →ₜ* W.L.sub ε := (c.trans (GoodField₂.Group.iso h).symm : Λ.group ≃ₜ* W.L.sub ε)
  have e (w) : (J w).val = x * w.val * x⁻¹ := by rw [← cv]; rfl
  refine ⟨L, _, ‹_›, _, _, Λ, J, LFunctionPoles₂.poleHypothesesForAll K L _ _ _ Λ S.absolute, (c.trans (GoodField₂.Group.iso h).symm).surjective, fun w => ?_, fun w t => ?_, fun P d ρ k => ?_⟩
  · have := W.M.Z.pos_mul (x * w.val * x⁻¹) x
    rw [inv_mul_cancel_right, W.M.Z.pos_mul] at this
    rw [e]; linarith
  · rw [e, mul_inv_eq_iff_eq_mul, W.M.Z.real_comm, mul_right_inj]
  · obtain ⟨φ, t⟩ := tr W (P := P) (.inl g)
    refine LFunctionPoles₂.corresponds_iff.2 (t.2.1.mono fun v a w f j => ?_)
    rw [← a _ ((hc v w).1 f), (param h t ρ).1 k, ← map_pow]; rfl

theorem pole [Footing] {P : Isobaric K} {d} {ρ : UnitaryRep (W.L.sub ε) d} (k : W.L.IsParameter ε P ρ) (u : ℝ) :
    P.isobaricPoleOrder u = Set.finrank ℂ {x : Fin d → ℂ | ∀ z, (ρ z).val *ᵥ x = expImaginaryMul₂ u (W.M.Z.pos z.val) • x} := by
  obtain ⟨L, _, _, Θ, C, Λ, J, kit, on, po, -, co⟩ := labels W ε g
  obtain ⟨T, p, n⟩ := kit.part d _ _ (co P d ρ k)
  obtain ⟨μ, T', Λ', c, s⟩ := (MainStatements₂.goodOf.fields K g).riemann.completion P
  rw [← c.poles, kit.sums.unique _ _ _ s p.primes, (n u).2]
  refine congrArg _ (Set.ext fun x => ?_)
  simp only [Set.mem_ofPred_eq, on.forall, po]
  rfl

theorem normal {π : CuspidalRep K} {d} {ρ : UnitaryRep (W.L.sub ε) d} (k : W.L.IsParameter ε {π} ρ) (e : d = π.n) : Normalised π ↔ ∀ (z : W.L.sub ε) t, z.val = W.M.Z.real t → ρ z = 1 := by
  subst e
  obtain ⟨L, _, _, Θ, C, Λ, J, -, on, -, re, co⟩ := labels W ε g
  obtain ⟨f, e, a⟩ := release π
  have s := (((W.laws K g).bijection ε).cuspidal _ _ ρ k).1 rfl
  rw [normalised e, ModelCorollaries.Statement.Corresponds.normalised_iff (π := ⟨π.n, π.pos, f⟩) ((co _ _ ρ k).congr (Sum.roots_single π ▸ a.mono fun _ h => h.symm))
    ⟨s.1, fun V h => s.2 V (on.forall.2 h)⟩, on.forall]
  simp only [re]
  rfl

omit g in
theorem line [Footing] (W : CommonWitness) : ∃ pos real, IsLine W.L pos real ∧ ∀ (F : Type) [Field F] [NumberField F] (ε : F →+* Qbar), Good F →
    (∀ (π : CuspidalRep F) (ρ : UnitaryRep (W.L.sub ε) π.n), W.L.IsParameter ε {π} ρ → (Normalised π ↔ ∀ (z : W.L.sub ε) t, z.val = real t → ρ z = 1)) ∧
    ∀ (P : Isobaric F) (d : ℕ) (ρ : UnitaryRep (W.L.sub ε) d) (u : ℝ), W.L.IsParameter ε P ρ → P.isobaricPoleOrder u = Set.finrank ℂ {x : Fin d → ℂ | ∀ z, (ρ z).val *ᵥ x = expImaginaryMul₂ u (pos z.val) • x} :=
  ⟨_, _, isLine W, fun _ _ _ _ g => ⟨fun _ _ k => normal g k rfl, fun _ _ _ u k => pole g k u⟩⟩

theorem satoTate (π : CuspidalRep K) (ρ : UnitaryRep (W.L.sub ε) π.n) (k : W.L.IsParameter ε {π} ρ) (n : Normalised π) : IsSatoTate π ρ.range := by
  have n' := (normal g k rfl).1 n
  obtain ⟨L, _, _, Θ, C, Λ, J, -, on, -, re, co⟩ := labels W ε g
  obtain ⟨f, e, a⟩ := release π
  have s := ModelCorollaries.Statement.Corresponds.isSatoTate (π := ⟨π.n, π.pos, f⟩) ((co _ _ ρ k).congr (Sum.roots_single π ▸ a.mono fun _ h => h.symm)) fun u t h => n' _ t ((re u t).2 h)
  rw [show ρ.range = (ρ.comp J).range from Subgroup.ext fun y => on.exists]
  exact ⟨s.1, fun μ _ _ Φ c => ModelCorollaries.Statement.SatoTateLaw₂.mean_congr (s.2 μ Φ c) (a.mono fun v h => congrArg Φ h),
    fun j l => ModelCorollaries.Statement.SatoTateLaw₂.sharp_congr (s.3 j l) (a.mono fun v h => congrArg (fun b : Multiset ℂ => b.sum ^ j * conj b.sum ^ l) h)⟩

theorem frob_eig {P : Isobaric K} {d} {ρ : UnitaryRep (W.L.sub ε) d} (k : W.L.IsParameter ε P ρ) {v a z} (s : Satake P v a) (f : IsFrobenius W.L ε v z) : unitaryMatrixEigenvalues (ρ z) = a := by
  obtain ⟨p, _, x, γ, pl, dg, e⟩ := f
  refine Local.Mod.ps_inj fun j => (trace_pow _ j).trans ?_
  have e' : x * (z ^ j).val * x⁻¹ = W.L.fin p (γ ^ j) := by rw [map_pow, ← e, conj_pow, SubgroupClass.coe_pow]
  rw [← map_pow, ← k, ← moved W ε (.inl g) x, e']
  refine ((((W.laws K g).finite _ p v P pl).unramified a).1 s) _ j ?_ ?_
  · refine e' ▸ (MainStatements₂.Transfers.mem _ _ _).2 fun b => ?_
    simpa [move] using (MainStatements₂.Transfers.mem _ _ _).1 (z ^ j).2 b
  · unfold HasDegree at dg ⊢
    rw [pow_one] at dg
    rw [← dg, ← _root_.zpow_natCast (_ : ℝ), ← _root_.zpow_mul, mul_comm]
    simp

theorem poles [Footing] (W : CommonWitness) (D : Datum K N) (o : ∀ i, Allowed Good (D.P i)) : ∃ Γ z c, D.Poles Γ z c := by
  obtain ⟨⟨l, cl, cl', v⟩, ex⟩ := character_lift_eq_trace W g D (W.M.ε N) o
  obtain ⟨L, _, _, Θ, C, Λ, J, kit, on, po, -, co⟩ := labels W ((W.M.ε N).comp (algebraMap K N)) g
  obtain ⟨F, pos, -, fr⟩ := kit.flow
  let P : Λ.group →* D.L := l.comp J.toMonoidHom
  have rep (m) (r : D.L →* ComplexUnitaryGroup₂ m) (Y) (cr : IsContinuous r) (k : D.IsLift r Y) : ∃ ρ : UnitaryRep _ m, (∀ z, ρ z = r (l z)) ∧ W.L.IsParameter _ Y ρ := by
    obtain ⟨σ, hσ⟩ := parameter W ((W.M.ε N).comp (algebraMap K N)) (P := Y) (.inl g)
    exact ⟨⟨r.comp l, LFunctionPoles₂.Gal.continuous_of_trace _ ((continuous_subtype_val.comp σ.continuous).matrix_trace.congr fun z => (hσ z).symm.trans (ex m r Y _ _ cr k (v z)))⟩,
      fun _ => rfl, fun z => ex m r Y _ _ cr k (v z)⟩
  refine ⟨(P.comp (LFunctionPoles₂.Gal.ph F).toMonoidHom).range, fun y => P (F.z y), fun v => ⟨_, F.Fr v, rfl⟩, ⟨fun y y' => (congrArg P (F.z_add y y')).trans (map_mul ..),
    fun y _ ⟨w, e⟩ => e ▸ (F.comm y _).map P⟩, ⟨?_, (cl.prodMk cl').comp (J.continuous.comp F.z.continuous)⟩, fun m r cr => ?_, fun m r Y cr k => ?_⟩
  · have cs : IsClosed (W.L.sub ((W.M.ε N).comp (algebraMap K N)) : Set W.L.Z) := by
      have e : (W.L.sub ((W.M.ε N).comp (algebraMap K N)) : Set W.L.Z) = ⋂ b, W.L.gal ⁻¹' MulAction.stabilizer (Qbar ≃ₐ[ℚ] Qbar) ((W.M.ε N).comp (algebraMap K N) b) :=
        Set.ext fun z => by rw [Set.mem_iInter]; exact MainStatements₂.Transfers.mem _ _ _
      exact e ▸ isClosed_iInter fun b => (Subgroup.isClosed_of_isOpen _ (stabilizer_isOpen_of_isIntegral (K := ℚ) _)).preimage W.L.gal.continuous
    have ck : IsCompact (W.M.Z.ker : Set W.M.Z) := isCompact_iff_compactSpace.2 (inferInstanceAs (CompactSpace W.M.Z.ker))
    convert (cs.isClosedEmbedding_subtypeVal.isCompact_preimage ck).image (cl.prodMk cl') using 1
    refine Set.ext fun y => ⟨?_, ?_⟩
    · rintro ⟨_, ⟨w, rfl⟩, rfl⟩
      exact ⟨J (LFunctionPoles₂.Gal.ph F w), (po _).trans ((pos _).symm.trans (LFunctionPoles₂.Gal.pos_normOnePart F w)), rfl⟩
    · rintro ⟨z, k, rfl⟩
      obtain ⟨w, rfl⟩ := on z
      have : LFunctionPoles₂.Gal.ph F w = w := by rw [LFunctionPoles₂.Gal.normOnePart_apply, pos, ← po, show W.M.Z.pos (J w).val = 0 from k, neg_zero, LFunctionPoles₂.Gal.z_zero, one_mul]
      exact ⟨_, ⟨w, congrArg P this⟩, rfl⟩
  · obtain ⟨Y, k, -⟩ := (lift W g D m r o cr).1
    obtain ⟨ρ, e, -⟩ := rep m r Y cr k
    have := F.sharp m ((ρ.comp J).comp (LFunctionPoles₂.Gal.ph F)) fun y => (congrArg (ρ.comp J) (LFunctionPoles₂.Gal.normOnePart_central F y)).trans (map_one _)
    have e' (w) : ((ρ.comp J).comp (LFunctionPoles₂.Gal.ph F)) w = r (P.comp (LFunctionPoles₂.Gal.ph F).toMonoidHom w) := e _
    simp only [e'] at this
    rw [← LFunctionPoles₂.Gal.fixed_range] at this
    exact this
  · obtain ⟨ρ, e, k⟩ := rep m r Y cr k
    refine ⟨(fr.and (co _ _ ρ k)).mono fun v a => ?_, fun u => ?_⟩
    · rw [← a.2.2 _ a.1, show Real.log (q v) = F.pos (F.Fr v) from (F.pos_Fr v).symm]
      exact congrArg (fun U : ComplexUnitaryGroup₂ m => U.1.charpoly.roots) ((congrArg r ((map_mul ..).symm.trans (congrArg P (LFunctionPoles₂.Gal.central_mul_normOnePart F _)))).trans (e _).symm)
    · refine (pole g k u).trans (Eq.trans ?_ (LFunctionPoles₂.Gal.weight_eq F P r u))
      refine congrArg _ (Set.ext fun x => ?_)
      simp only [Set.mem_ofPred_eq, on.forall, po, pos, e]
      rfl

end GeneralLinearForms.MainStatements₂.Group.CorrespondenceLemmas
