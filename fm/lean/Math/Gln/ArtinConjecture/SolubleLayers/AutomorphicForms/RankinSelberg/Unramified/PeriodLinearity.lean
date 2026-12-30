import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.RankinSelberg.Periods.KirillovConvergence
import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.RankinSelberg.Periods.LocalPeriod
import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.AutomorphicFamilies.KirillovProduct.Local
import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.AutomorphicFamilies.InertNorm
import Gln.ArtinConjecture.GaloisFields.Assembly.MainTheorems.LocalUniquenessLemmas
import Gln.ArtinConjecture.GaloisFields.PadicGroups.UnramifiedTestFunctions.InertLocalField
import Gln.ArtinConjecture.GaloisFields.Statements.UnramifiedComputations.PeriodKirillovLinearity
open NumberField MeasureTheory
open scoped Classical
namespace ArtinSoluble.X.A12.Per.LocalPeriod₂
open AutomorphicRepresentationsGL hiding SC
open RankinSelbergTheory hiding nd
open SymplecticTransfer LocalHarmonicAnalysis.MirabolicRankinSelberg
open AutomorphicComparison (GLv)
variable {n : ℕ}

theorem dec_cusp {k : CharactersWithLocalConditions.Fld} [NumberField k] {π : AutomorphicRepresentationsGL.Cusp k (Fin (n + 1))} (u : π.Unitary) {w ψ Λ} (S : WhittakerFunctionalData (π.loc w).π ψ Λ) (y) :
    Dec 1 fun g => Wf (π.loc w).π Λ y (LocalHarmonicAnalysis.MirabolicRankinSelberg.emb n.le_succ g) := by
  have sh : ∀ W ∈ Wh (π.loc w) ψ, Sharp W := by
    obtain ⟨a, rfl⟩ := RankinSelbergTheory.LocalZetaIntegrals₂.exists_shift (LocalHarmonicAnalysis.StrongMultiplicityOne₂.psi_cont w) (LocalHarmonicAnalysis.StrongMultiplicityOne₂.psi_ne w) S.c S.c1
    have sha (π : Cusp k (Fin (n + 1))) v := RankinSelbergTheory.Main.sha k _ π v _ n.succ_pos (LocalHarmonicAnalysis.StrongMultiplicityOne₂.psi_cont v) (LocalHarmonicAnalysis.StrongMultiplicityOne₂.psi_ne v)
    choose P Pd ε le using fun v => LocalHarmonicAnalysis.MirabolicRankinSelberg.exists_LE _ _ _ n.succ_pos n.succ_pos (sha π v).1 (sha (HeckeEigenvalueBound.bar π) v).1 (LocalHarmonicAnalysis.StrongMultiplicityOne₂.psi_cont v) (LocalHarmonicAnalysis.StrongMultiplicityOne₂.psi_ne v)
      (sha π v).2 (sha _ v).2
    obtain ⟨σ, lt, nz⟩ := KirillovConvergence.exists_room (RankinSelbergTheory.Main.localFactorsHaveNoPoles_holds k _ _ π _ P Pd ε n.succ_pos n.succ_pos u (HeckeEigenvalueBound.bar_unitary u) (fun v => by rw [RankinSelbergTheory.standard_characters_eq]; exact le v) w)
    obtain ⟨_, le⟩ := ((le w).resolve_left (·.1.false)).resolve_left (·.1.false)
    obtain ⟨Λ, S⟩ := LocalHarmonicAnalysis.MirabolicRankinSelberg.exists_whittakerFunctionalData_of_generic (LocalHarmonicAnalysis.StrongMultiplicityOne₂.psi_cont w) (LocalHarmonicAnalysis.StrongMultiplicityOne₂.psi_ne w) (sha π w).1 (sha π w).2
    have c : Continuous ⇑(LocalHarmonicAnalysis.StrongMultiplicityOne₂.psi w)⁻¹ := S.c.comp continuous_neg
    obtain ⟨Λ', S'⟩ := LocalHarmonicAnalysis.MirabolicRankinSelberg.exists_whittakerFunctionalData_of_generic c (inv_ne_one.2 S.c1) (sha (HeckeEigenvalueBound.bar π) w).1 (RankinSelbergTheory.Main.sha k _ _ w _ n.succ_pos c (inv_ne_one.2 S.c1)).2
    exact fun W h => KirillovConvergence.of_torus S.s (ε := (1 - σ) / 4) (by linarith)
      (fun W h => KirillovConvergence.bound S.s h (KirillovConvergence.integrable (HeckeEigenvalueBound.isConjugate_loc_bar π w) S S' le nz (by linarith) h)) a h
  have s : Sharp (Wf (π.loc w).π Λ y) := sh _ ⟨Λ, S.5, y, rfl⟩
  obtain ⟨c, _, _, -, a⟩ := S.gauge y
  obtain ⟨ε, C, e0, s⟩ := s
  refine ⟨_, mul_pos e0 (Real.log_pos (one_lt_residueCard₇ w)), |C|, abs_nonneg _, -(c * n : ℕ), fun μ k hk => ⟨fun z i => ?_, (s μ k hk).trans ?_⟩⟩
  · have := LocalHarmonicAnalysis.MirabolicRankinSelberg.chain ((a (LocalHarmonicAnalysis.MirabolicRankinSelberg.ext _ μ) _ (emb_K n.le_succ hk)).1 (by rw [← emb_t n.le_succ, ← map_mul]; exact z))
      (n - i) (i.castLE n.le_succ) ⟨n, n.lt_succ_self⟩ (by simp)
    have l : c * (n - i) ≤ c * n := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
    simp only [LocalHarmonicAnalysis.MirabolicRankinSelberg.ext, lt_irrefl, dif_neg, not_false_eq_true, Fin.val_castLE, i.2, dif_pos, ← Nat.cast_mul] at this
    exact le_trans (by omega) this
  · have := δ_pos w μ
    rw [det_pow, pow_one]; gcongr; exact le_abs_self C

theorem dec_inert {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k] {v : Pl F} {w : Pl k} (j : AdelicSymplecticBasics.Fv F v →+* AdelicSymplecticBasics.Fv k w)
    (nm : ∀ x, ‖j x‖ = ‖x‖ ^ 2) (q : qv w = qv v ^ 2) {f : GLv (Fin n) w → ℂ} (h : Dec 1 f) : Dec (v := v) 2 fun g => f (Matrix.GeneralLinearGroup.map j g) := by
  obtain ⟨ε, e0, C, C0, M, h⟩ := h
  refine ⟨ε, e0, C, C0, M, fun μ x hx => ?_⟩
  obtain ⟨κ, m, e⟩ := _root_.CMBaseChange.map_t j (by rw [nm, q, norm_unif, inv_pow]) μ
  have d : δnh w μ = δnh v μ ^ 2 := by simp only [δnh, q, ← Finset.prod_pow, Real.rpow_pow_comm (residueCard_pos₃ v).le]
  have := h μ _ (mul_mem m (_root_.CMBaseChange.map_K j (fun x h => (nm x).trans_le (pow_le_one₀ (norm_nonneg _) h)) hx))
  rwa [← mul_assoc, ← e, ← map_mul, pow_one, d] at this

end ArtinSoluble.X.A12.Per.LocalPeriod₂
namespace ArtinSoluble.X.A12.Unr
open Per.LocalPeriod₂
variable {n : ℕ} {k : DworkFamily.St.Fld} [NumberField k] {φ : RamanujanSelberg.G k (n + 1) → ℂ}

theorem dec_of_loc {v σ} (h : ArtinGalois.Aut.Loc v φ σ) (D : LocalCorrespondence.Ms (LocalCorrespondence.lf v)) {W} (m : W ∈ σ.Wh D.ψ) :
    Continuous W ∧ Dec (v := v) 1 fun g => W (LocalHarmonicAnalysis.MirabolicRankinSelberg.emb n.le_succ g) := by
  obtain rfl | W0 := eq_or_ne W 0
  · exact ⟨continuous_const, 1, one_pos, 0, le_rfl, 0, fun _ _ _ => ⟨fun h => (h rfl).elim, by simp⟩⟩
  have tr {K : Type} [Field K] [NumberField K] {φ : RamanujanSelberg.G K (n + 1) → ℂ} {v σ} (h : ArtinGalois.Aut.Loc v φ σ) {W ψ} (m : W ∈ σ.Wh ψ) :
      ∃ π : AutomorphicRepresentationsGL.Cusp K (Fin (n + 1)), π.Unitary ∧ W ∈ AutomorphicRepresentationsGL.Wh (π.loc v) ψ := by
    obtain ⟨-, T, T0, eq, cu⟩ := h
    obtain ⟨y₀, ne⟩ := DFunLike.ne_iff.1 T0
    obtain ⟨π, u, l⟩ := RamanujanSelberg.down K ⟨n + 1, n.succ_pos, T y₀, (cu y₀ ne).1⟩
    obtain ⟨y, y0, ann⟩ := l.1 v (ArtinGaloisProofs.LocalComponentUniqueness.open_fix T eq y₀)
    obtain ⟨e, he⟩ := RegularReciprocity.WeilDeligneComparison₂.schur σ.π (π.loc v).π (RegularReciprocity.WeilDeligneComparison₂.irred_of σ) (RamanujanSelberg.satakeLocalComponentProperties_holds K _ π v).1.2 y₀ y y0
      fun ι _ c g z => ann ι c g fun x => by simpa [map_sum, Finset.sum_apply, eq] using congrArg (T · x) z
    have he' (g y) : e.symm ((π.loc v).π g y) = σ.π g (e.symm y) := e.injective (by simp [he])
    obtain ⟨Λ, y, h, rfl⟩ := m
    exact ⟨π, u, Λ ∘ₗ e.symm.toLinearMap, fun u k y => (congrArg Λ (he' u y)).trans (Schur.isWhittakerFunctional_transfer h u k _), e y, by simp [he']⟩
  obtain ⟨π, u, Λ, w, y, rfl⟩ := tr h m
  have g := (RamanujanSelberg.satakeLocalComponentProperties_holds k _ π v).1
  have S : LocalHarmonicAnalysis.MirabolicRankinSelberg.WhittakerFunctionalData (π.loc v).π D.ψ Λ := ⟨D.cont, D.ne, g.1, g.2, w, by rintro rfl; exact W0 rfl⟩
  exact ⟨S.cont y, dec_cusp u S y⟩

theorem per_eq_tsum {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k] {G : ArtinGalois.EllipticWhittakerLocal.Glob F k} (Q : ArtinGalois.EllipticWhittakerLocal.QL G) (n : ℕ) :
    ∃ κ ≠ 0, ∀ W : Q.x.G (n + 1) → ℂ, Q.per W = κ * ∑' μ, coef (v := Q.v) (fun g => W (LocalHarmonicAnalysis.MirabolicRankinSelberg.emb n.le_succ (Matrix.GeneralLinearGroup.map Q.e.f g))) μ := by
  obtain ⟨κ, ne, h⟩ := LocalCorrespondence.jacquet_piatetski_shapiro_shalika_first_property _ Q.Dy n
  have e (f : AutomorphicComparison.GLv (Fin n) Q.v → ℂ) : ∑' μ, coef f μ = AutomorphicRepresentationsGL.intN f := rfl
  replace h (f : AutomorphicComparison.GLv (Fin n) Q.v → ℂ) : LocalCorrespondence.iwasawaIntegral₂ Q.Dy f = κ * AutomorphicRepresentationsGL.intN f := h f
  refine ⟨κ, ne, fun W => ?_⟩
  rw [e, ← h, ArtinGalois.EllipticWhittakerLocal.QL.per]
  refine congrArg (LocalCorrespondence.iwasawaIntegral₂ (m := n) Q.Dy) (funext fun g => ?_)
  have ev (g) : LocalCorrespondence.ev W (Units.val g) = W g := (dif_pos (Matrix.GeneralLinearGroup.det_ne_zero g)).trans (congrArg W (Units.ext rfl))
  exact (congrArg (LocalCorrespondence.ev W) (Norm.d1_eq (Matrix.GeneralLinearGroup.map Q.e.f g))).trans (ev _)

theorem per_lin_of_loc {F : Type} [Field F] [NumberField F] [Algebra F k] {G : ArtinGalois.EllipticWhittakerLocal.Glob F k} (Q : ArtinGalois.EllipticWhittakerLocal.QL G) {σ} (h : ArtinGalois.Aut.Loc Q.w φ σ) :
    ∀ X ∈ σ.Wh Q.Dx.ψ, ∀ Y ∈ σ.Wh Q.Dx.ψ, ∀ c : ℂ, Q.per (X + c • Y) = Q.per X + c * Q.per Y := fun X a Y b c => by
  have lin {f g : AutomorphicComparison.GLv (Fin n) Q.v → ℂ} (a : Continuous f ∧ Dec 2 f) (b : Continuous g ∧ Dec 2 g) (κ) :
      κ * ∑' μ, coef (fun x => f x + c * g x) μ = κ * ∑' μ, coef f μ + c * (κ * ∑' μ, coef g μ) := by
    rw [a.2.hasSum.tsum_eq, b.2.hasSum.tsum_eq, mul_left_comm, ← mul_add]
    refine congrArg _ ((a.2.hasSum.add (b.2.hasSum.mul_left c)).congr_fun fun μ => ?_).tsum_eq
    simp only [coef, integral_add (integ a.1 μ) ((integ b.1 μ).const_mul c), integral_const_mul]; ring
  have ok {W} (m : W ∈ σ.Wh Q.Dx.ψ) : let f (g : AutomorphicComparison.GLv (Fin n) Q.v) := W (LocalHarmonicAnalysis.MirabolicRankinSelberg.emb n.le_succ (Matrix.GeneralLinearGroup.map Q.e.f g)); Continuous f ∧ Dec 2 f :=
    have d := dec_of_loc h Q.Dx m
    ⟨d.1.comp ((LocalHarmonicAnalysis.MirabolicRankinSelberg.emb_cont n.le_succ).comp (.units_map _ (continuous_id.matrix_map Q.e.cont))),
      dec_inert Q.e.f (ArtinGaloisProofs.InertUnramifiedVector.norm_e Q) (by unfold SymplecticTransfer.qv; exact_mod_cast Q.inert) d.2⟩
  obtain ⟨κ, -, e⟩ := per_eq_tsum Q n
  rw [e, e, e]
  exact lin (ok a) (ok b) κ

theorem PerLinI_holds : ArtinGalois.AutomorphicHeckeAnalysis.InertPeriodKirillovAdditivity.PerLinI := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ g _ _ _ =>
  ⟨0, fun _ _ _ _ _ _ v _ h _ _ _ _ _ _ _ => per_lin_of_loc (g.Qi v h)⟩

end ArtinSoluble.X.A12.Unr
