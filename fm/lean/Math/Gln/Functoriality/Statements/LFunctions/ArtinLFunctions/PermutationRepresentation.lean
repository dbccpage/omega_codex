import Gln.Functoriality.Statements.Statements.CompletedLFunctions.RootNumberStatements
import Gln.Functoriality.Statements.AutomorphicForms.AdjointLift.LocalLifts
import Gln.Functoriality.SmallRank.AutomorphicForms.CMFields.GlobalInduction
import Gln.Functoriality.Statements.ArchimedeanExactness.MackeyInducedCharacter
import Gln.Functoriality.Statements.AutomorphicForms.ModelComparison.FormalSumsMain
section
open NumberField Complex Filter Matrix
open scoped Classical Pointwise
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace CompletedLFunctionTheory
namespace PermutationRepresentation
open AutomorphicRepresentationsGL.CM (TransportedLocalInvariant Tg_eq_Z_conj Z_indFin exists_pt reps_gal)
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory SymmetricPowerDeduction.Loc
variable {f k : Fld} [NumberField f] [NumberField k]
theorem Z_oneV (x : Pt) (t g) : Z x {((locOf x).one, 0)} t g = if g ∈ x.W then 1 else 0 := by
  refine (Z_apply x _ t g).trans ((Multiset.sum_singleton _).trans ?_)
  change (trivialIrreducibleWeilCharacter x.k x.P).1 g * nrm x.k x.P (0 : ℝ) g * sg 0 t = _
  split_ifs with h
  · simp [trivialIrreducibleWeilCharacter_apply h]
  · simp [BoundedIrreducibleWeilCharacter.not_mem _ h]
theorem exR {T : Type} [Fintype T] {r : T → G} (H : Reps (Gal f) (Gal k) r) :
    ∃ σ : Gal f →* Mat (Fintype.card T) ℂ, SolubleTowers.HasFiniteLevel₅ σ ∧ ∀ g : Gal f, (σ g).trace = ∑ t, if (r t)⁻¹ * g * r t ∈ Gal k then 1 else 0 := by
  obtain ⟨N, m1, m2, m3, -⟩ := exists_normal_gal_le_gal (inferInstance : FiniteDimensional ℚ k) (inferInstance : FiniteDimensional ℚ k)
  obtain ⟨σ, e, h1, h2, h3⟩ := exists_fin (inducedMatrixRep₃ H (1 : Gal k →* Mat 1 ℂ)) (m := Fintype.card T) (by simp)
  have tr : ∀ g : Gal f, (σ g).trace = ∑ t, if (r t)⁻¹ * g * r t ∈ Gal k then 1 else 0 := fun g => by
    rw [h3, trace_inducedMatrixRep₂]
    exact Finset.sum_congr rfl fun t _ => by simp [ch, subgroupExtendByZero₃]
  refine ⟨σ, ⟨N, m1, fun g v => h2 g ?_⟩, tr⟩
  rw [← map_one (inducedMatrixRep₃ H (1 : Gal k →* Mat 1 ℂ))]
  ext p q
  have k1 : (r p.1)⁻¹ * g * r p.1 ∈ Gal N := by simpa using m2.conj_mem _ v (r p.1)⁻¹
  have := subgroupExtendByZero_coe_mul (1 : Gal k →* Mat 1 ℂ) ⟨_, m3 k1⟩ ((r p.1)⁻¹ * r q.1)
  rw [MonoidHom.one_apply, one_mul] at this
  simp only [inducedMatrixRep₃, MonoidHom.coe_mk, OneHom.coe_mk, Matrix.of_apply, OneMemClass.coe_one, mul_one, ← this]
  simp [mul_assoc]
end PermutationRepresentation
end CompletedLFunctionTheory
end
end
section
open NumberField Complex Filter Matrix
open scoped Classical Pointwise
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace CompletedLFunctionTheory
namespace PermutationRepresentation
open AutomorphicRepresentationsGL.CM (TransportedLocalInvariant Tg_eq_Z_conj Z_indFin exists_pt reps_gal)
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory SymmetricPowerDeduction.Loc
open AdmissibleField.In (IndFin IndInf)
open AutomorphicRepComparison (IsArtinFamily)
variable {f k : Fld} [NumberField f] [NumberField k]
theorem fin (h : f ≤ k) {T : Type} [Fintype T] {r : T → G} (H : Reps (Gal f) (Gal k) r)
    (σ : Gal f →* Mat (Fintype.card T) ℂ) (fl : SolubleTowers.HasFiniteLevel₅ σ)
    (tr : ∀ g : Gal f, (σ g).trace = ∑ t, if (r t)⁻¹ * g * r t ∈ Gal k then 1 else 0) (i : TotallyRealAndCMFunctoriality.Fam f)
    (hi : IndFin h (LocalAdjointLifts.oneF k) i) : IsArtinFamily σ i := fun v => by
  obtain ⟨N, m1, sm⟩ := fl
  have lw : (ptV f v).W ≤ Gal f := fun g hg => ((weil.le _).2 hg).2
  have smo : Smooth (σ.comp (Subgroup.inclusion lw)) := ⟨N, m1, fun g _ b => sm _ b⟩
  refine ⟨P.ofRep _ smo, rfl, fun w g e => ?_, ?_⟩
  · change σ _ = σ g
    congr 1
    exact Subtype.ext e.symm
  rw [hi v, P.par_N0 _ rfl]
  refine Z_inj weil (ptV f v) (funext fun t => funext fun g => ?_)
  refine (Z_indFin h _ t v H g).trans (Eq.trans ?_ (invariant_parameterOfCharacter weil (ptV f v) (b := False) ⟨_, smo, False.elim, rfl⟩ t g).symm)
  have key : ∀ τ, TransportedLocalInvariant (LocalAdjointLifts.oneF k).fin t ((r τ)⁻¹ • (ptV f v).P) ((r τ)⁻¹ * g * r τ) =
      if g ∈ (ptV f v).W ∧ (r τ)⁻¹ * g * r τ ∈ Gal k then 1 else 0 := fun τ => by
    have mx := max_smul (r τ)⁻¹ (ptV f v).max
    obtain ⟨w, u, hu, e⟩ := exists_pt k mx
    rw [Tg_eq_Z_conj _ t hu e]
    refine (Z_oneV _ t _).trans (if_congr ?_ rfl rfl)
    rw [← (weil.conj (ptV k w) u _ hu).1, ← e]
    refine (SetLike.ext_iff.1 (weil.sub (ptP f inferInstance _ mx) (ptP k inferInstance _ mx) ⟨h, rfl⟩).1 _).trans
      (and_congr_left' ((weil.conj (ptV f v) _ _ (inv_mem (H.mem τ))).1.trans ?_))
    simp [mul_assoc]
  simp only [key]
  by_cases hg : g ∈ (ptV f v).W
  · rw [ch, subgroupExtendByZero_of_mem₂ _ hg]
    simp only [hg, true_and]
    exact (tr ⟨g, lw hg⟩).symm
  · rw [ch, subgroupExtendByZero_of_not_mem _ hg]
    simp [hg]
end PermutationRepresentation
end CompletedLFunctionTheory
end
end
section
open NumberField Complex Filter Matrix
open scoped Classical Pointwise
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace CompletedLFunctionTheory
namespace PermutationRepresentation
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory SymmetricPowerDeduction.Loc
open AutomorphicRepresentationsGL (RP CP weilInductionComplexReal restrictRealParameterToComplex incl)
open AdmissibleField.In (IndFin IndInf IsArtinInfiniteComponent atEm cjC)
variable {f k : Fld} [NumberField f] [NumberField k]
theorem atOne (τ : k →+* ℂ) : atEm (LocalAdjointLifts.oneF k) τ = {(0, 0)} := by
  unfold atEm
  split_ifs
  · change restrictRealParameterToComplex {(.inl (false, 0), 0)} = _
    simp [restrictRealParameterToComplex]
  · rfl
  · change cjC {(0, 0)} = _
    simp [cjC]
theorem indOne : weilInductionComplexReal ({(0, 0)} : Multiset (ℤ × ℂ)) =
    {((.inl (false, 0) : SymmetricPowerDeduction.RI), (0 : ℝ))} + {((.inl (true, 0) : SymmetricPowerDeduction.RI), (0 : ℝ))} := by
  simp [weilInductionComplexReal, SymmetricPowerDeduction.RI.D]
theorem inf (h : f ≤ k) {T : Type} [Fintype T] {r : T → G} (H : Reps (Gal f) (Gal k) r)
    (σ : Gal f →* Mat (Fintype.card T) ℂ)
    (tr : ∀ g : Gal f, (σ g).trace = ∑ t, if (r t)⁻¹ * g * r t ∈ Gal k then 1 else 0) (i : TotallyRealAndCMFunctoriality.Fam f)
    (hi : IndInf h (LocalAdjointLifts.oneF k) i) : IsArtinInfiniteComponent σ i := by
  obtain ⟨M1, M2, M3, M4⟩ := ArchimedeanWeilGroup.mackeyInducedCharacter_holds f k h 1
  have θe : ∀ x, subgroupExtendByZero₃ (fun g : Gal k => (((1 : Gal k →* ℂˣ) g : ℂˣ) : ℂ)) x = if x ∈ Gal k then 1 else 0 := fun x => by
    by_cases hx : x ∈ Gal k
    · rw [subgroupExtendByZero_of_mem₂ _ hx, if_pos hx]; simp
    · rw [subgroupExtendByZero_of_not_mem _ hx, if_neg hx]
  have e0 : ∀ g : Gal f, induceCharacter (Gal f) (Gal k) (subgroupExtendByZero₃ fun g => (((1 : Gal k →* ℂˣ) g : ℂˣ) : ℂ)) g = (σ g).trace := fun g => by
    rw [induceCharacter_eq_sum H _ (fun u _ hu x => ?_) g.2, tr]
    · exact Finset.sum_congr rfl fun t _ => θe _
    · rw [θe, θe]
      refine if_congr ⟨fun a => ?_, fun a => mul_mem (mul_mem (inv_mem hu) a) hu⟩ rfl rfl
      simpa [mul_assoc] using mul_mem (mul_mem hu a) (inv_mem hu)
  have e1 : ∀ τ : f →+* ℂ, (Finset.univ.filter fun t : k →+* ℂ => t.comp (incl h) = τ).card = Fintype.card T := fun τ => by
    have := (M1 τ).symm.trans (e0 1)
    simpa using this
  refine ⟨fun w c hc => ?_, fun w => ?_⟩
  · choose cw hcw using M3
    have e2 := M2 w
    rw [e1] at e2
    have e3 := (e0 c).symm.trans (M4 w c cw hc hcw)
    set R := (Finset.univ.filter fun x : RP k => x.1.comap (incl h) = w.1).card with hR
    set C := (Finset.univ.filter fun x : CP k => x.1.comap (incl h) = w.1).card with hC
    refine ⟨R + C, C, by omega, ?_, ?_⟩
    · rw [e3, Nat.cast_add, add_sub_cancel_right]
      simp [hR]
    · rw [hi.1 w]
      change (∑ x : RP k with x.1.comap (incl h) = w.1, {((.inl (false, 0) : SymmetricPowerDeduction.RI), (0 : ℝ))}) +
        ∑ x : CP k with x.1.comap (incl h) = w.1, weilInductionComplexReal {(0, 0)} = _
      rw [Finset.sum_const, Finset.sum_const, indOne, Multiset.replicate_add, nsmul_add,
        Multiset.nsmul_singleton, Multiset.nsmul_singleton, Multiset.nsmul_singleton, add_assoc]
  · rw [hi.2 w]
    simp only [atOne]
    rw [Finset.sum_const, Multiset.nsmul_singleton, e1]
    rfl
end PermutationRepresentation
end CompletedLFunctionTheory
end
end
section
open NumberField Complex Filter Matrix
open scoped Classical Pointwise
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace CompletedLFunctionTheory
namespace PermutationRepresentation
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory SymmetricPowerDeduction.Loc
open AutomorphicRepresentationsGL (RP CP weilInductionComplexReal restrictRealParameterToComplex incl)
open AdmissibleField.In (IndFin IndInf IsArtinInfiniteComponent atEm cjC)
open AutomorphicRepComparison (IsArtinFamily)
variable {k : Fld} [NumberField k] {N : ℕ}
theorem exists_trace_eq_sub_of_mul_self_eq_one {n : ℕ} (A : Mat n ℂ) (h : A * A = 1) : ∃ a b : ℕ, a + b = n ∧ A.trace = a - b := by
  have e : (1 + A) * (1 + A) = (2 : ℂ) • (1 + A) := by
    simp only [mul_add, add_mul, one_mul, mul_one, h]
    rw [two_smul]; abel
  set P : Mat n ℂ := (1 / 2 : ℂ) • (1 + A) with hP
  have idem : P * P = P := by
    rw [hP, Matrix.smul_mul, Matrix.mul_smul, e, smul_smul, smul_smul]
    norm_num
  have fid : IsIdempotentElem (Matrix.toLin' P) := by
    change Matrix.toLin' P * Matrix.toLin' P = _
    rw [Module.End.mul_eq_comp, ← Matrix.toLin'_mul, idem]
  have t := ((LinearMap.isProj_range_iff_isIdempotentElem _).2 fid).trace
  rw [Matrix.trace_toLin'_eq] at t
  set a := Module.finrank ℂ (LinearMap.range (Matrix.toLin' P)) with ha
  have le : a ≤ n := by
    simpa using Submodule.finrank_le (LinearMap.range (Matrix.toLin' P))
  refine ⟨a, n - a, by omega, ?_⟩
  have t2 : P.trace = (1 / 2 : ℂ) * (n + A.trace) := by
    rw [hP, Matrix.trace_smul, Matrix.trace_add, Matrix.trace_one, Fintype.card_fin, smul_eq_mul]
  rw [Nat.cast_sub le]
  rw [t] at t2
  linear_combination (-2 : ℂ) * t2
theorem sq1 {v : InfinitePlace k} {y : Gal k} (hy : IsConjAt k v y) : y * y = 1 := by
  obtain ⟨φ, -, c⟩ := hy
  refine Subtype.ext (AlgEquiv.ext fun z => φ.injective ?_)
  show φ ((y : G) ((y : G) z)) = φ z
  rw [c, c, Complex.conj_conj]
theorem trace_eq_of_isConjAt (ρ : Gal k →* Mat N ℂ) (w : RP k) {y y' : Gal k} (hy : IsConjAt k w.1 y)
    (hy' : IsConjAt k w.1 y') : (ρ y).trace = (ρ y').trace := by
  obtain ⟨φ, m1, c1⟩ := hy
  obtain ⟨ψ, m2, c2⟩ := hy'
  have r1 : (InfinitePlace.mk (φ.comp (algebraMap k Qb))).IsReal := m1 ▸ w.2
  have r2 : (InfinitePlace.mk (ψ.comp (algebraMap k Qb))).IsReal := m2 ▸ w.2
  have e : ψ.comp (algebraMap k Qb) = φ.comp (algebraMap k Qb) := by
    rw [← ArchimedeanWeilGroup.MackeyInducedCharacter₂.emb_real r1, ← ArchimedeanWeilGroup.MackeyInducedCharacter₂.emb_real r2, m1, m2]
  obtain ⟨g, hg⟩ := emb_rel φ ψ
  have gm : g ∈ Gal k := mem_Gal.2 fun z hz => φ.injective ((hg z).trans (RingHom.congr_fun e ⟨z, hz⟩))
  have rel : (⟨g, gm⟩ : Gal k) * y' = y * ⟨g, gm⟩ := by
    refine Subtype.ext (AlgEquiv.ext fun z => φ.injective ?_)
    show φ (g ((y' : G) z)) = φ ((y : G) (g z))
    rw [hg, c2, c1, hg]
  have e2 : y = (⟨g, gm⟩ : Gal k) * (y' * (⟨g, gm⟩ : Gal k)⁻¹) := by
    rw [← mul_assoc, rel]; simp
  rw [e2, map_mul, Matrix.trace_mul_comm, ← map_mul]
  simp
theorem exA (ρ : Gal k →* Mat N ℂ) (fl : SolubleTowers.HasFiniteLevel₅ ρ) : ∃ φ₀ : TotallyRealAndCMFunctoriality.Fam k, IsArtinFamily ρ φ₀ ∧ IsArtinInfiniteComponent ρ φ₀ := by
  obtain ⟨M, m1, sm⟩ := fl
  have lw : ∀ v, (ptV k v).W ≤ Gal k := fun v g hg => ((weil.le _).2 hg).2
  have smo : ∀ v, Smooth (ρ.comp (Subgroup.inclusion (lw v))) := fun v => ⟨M, m1, fun g _ b => sm _ b⟩
  have ex : ∀ w : RP k, ∃ a b : ℕ, a + b = N ∧ ∀ c : Gal k, IsConjAt k w.1 c → (ρ c).trace = a - b := fun w => by
    obtain ⟨c, hc⟩ := (ArchimedeanWeilGroup.mackeyInducedCharacter_holds k k le_rfl 1).2.2.1 w
    have c2 := sq1 hc
    obtain ⟨a, b, h1, h2⟩ := exists_trace_eq_sub_of_mul_self_eq_one (ρ c) (by rw [← map_mul, c2, map_one])
    exact ⟨a, b, h1, fun c' hc' => (trace_eq_of_isConjAt ρ w hc' hc).trans h2⟩
  choose a b hab ht using ex
  refine ⟨⟨fun v => (P.ofRep _ (smo v)).par, fun w => Multiset.replicate (a w) (.inl (false, 0), 0) +
    Multiset.replicate (b w) (.inl (true, 0), 0), fun _ => Multiset.replicate N 0⟩, fun v => ?_,
    fun w c hc => ⟨a w, b w, hab w, ht w c hc, rfl⟩, fun w => rfl⟩
  refine ⟨P.ofRep _ (smo v), rfl, fun w g e => ?_, rfl⟩
  change ρ _ = ρ g
  congr 1
  exact Subtype.ext e.symm
theorem cardA {ρ : Gal k →* Mat N ℂ} {φ : TotallyRealAndCMFunctoriality.Fam k} (h : IsArtinInfiniteComponent ρ φ) (t : k →+* ℂ) : (atEm φ t).card = N := by
  unfold atEm
  split_ifs with h1 h2
  · obtain ⟨c, hc⟩ := (ArchimedeanWeilGroup.mackeyInducedCharacter_holds k k le_rfl 1).2.2.1 ⟨_, h1⟩
    obtain ⟨a, b, e, -, e2⟩ := h.1 _ c hc
    rw [e2, ← e]
    simp [restrictRealParameterToComplex]
  · rw [h.2]; simp
  · rw [h.2]; simp [cjC]
theorem dim_parameter_artinFamily {ρ : Gal k →* Mat N ℂ} {φ : TotallyRealAndCMFunctoriality.Fam k} (h : IsArtinFamily ρ φ) (v) : parameterDim (l := locOf (ptV k v)) (φ.fin v) = N := by
  obtain ⟨V, -, -, e⟩ := h v
  rw [e]
  exact P.par_dim (x := ptV k v) V
end PermutationRepresentation
end CompletedLFunctionTheory
end
end
section
open NumberField Complex Filter Matrix
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace CompletedLFunctionTheory
open AutomorphicRepresentation (Fam)
open WeilDeligneDictionary (FinPar)
open AutomorphicRepComparison (InfPar FamPar)
open AutomorphicRepresentationsGL (plE)
theorem permutationRepresentationFamily_holds : PermutationRepresentationFamily := by
  intro f k _ _ h
  obtain ⟨T, _, r, H⟩ := AutomorphicRepresentationsGL.CM.reps_gal f k
  obtain ⟨σ, fl, tr⟩ := PermutationRepresentation.exR H
  refine ⟨_, σ, fl, fun o i ho h1 h2 => ?_⟩
  obtain rfl := LocalAdjointLifts.isOne_eq ho
  exact ⟨PermutationRepresentation.fin h H σ fl tr i h1, PermutationRepresentation.inf h H σ tr i h2⟩
theorem galP : GalP := by
  intro hk gu dd k _ K _ _ σ N r hc
  obtain ⟨j, ρ, hG, hρc, ⟨E, _, hkE, hE⟩, up, -, -, -⟩ := hk.df.galEx k K σ N r hc
  have fl : SolubleTowers.HasFiniteLevel₅ ρ := ⟨E, inferInstance, fun g hg => (hE g).1 hg⟩
  obtain ⟨φ₀, hF, hI⟩ := PermutationRepresentation.exA ρ fl
  have d1 : ∀ v, ∃ V : LocalCorrespondence.WD (LocalCorrespondence.lf v) N, FinPar σ v V (φ₀.fin (plE σ v)) := fun v =>
    (hk.df.ex k K σ v N).1 _ (PermutationRepresentation.dim_parameter_artinFamily hF _)
  choose V hV using d1
  have d2 : ∀ τ : K →+* ℂ, ∃ a : Representation ℂ (ArchimedeanLanglandsParameter.W τ) (Fin N → ℂ), InfPar (τ.comp σ.toRingHom) a φ₀ := fun τ =>
    (hk.di.ex k K τ (τ.comp σ.toRingHom) N φ₀ (AutomorphicRepComparison.ArtinRepresentationModel.real_comp σ τ)).1 (PermutationRepresentation.cardA hI _)
  choose A hA using d2
  let φ₁ : Fam K N := ⟨V, A⟩
  have p1 : FamPar σ φ₁ φ₀ := ⟨hV, hA⟩
  have g1 : φ₁.Gal r := by
    refine ⟨fun v ι h₀ => ?_, hk.di.gal k K σ N r j ρ φ₁ φ₀ hG p1 hI⟩
    obtain ⟨U, hU, hw, hp⟩ := hF (plE σ v)
    have hf : FinPar σ v (φ₁.fin v) U.par := by
      have := p1.1 v
      rwa [hp] at this
    exact hk.df.gal k K σ N r j ρ v (φ₁.fin v) U hG hρc hU hw hf ι h₀
  exact ⟨ρ, φ₀, fl, hF, hI, ⟨φ₁, g1⟩, fun φ hφ => ((dd k K σ N φ₁ φ₀ p1).2.1 φ).1 (gu K N r φ₁ φ g1 hφ)⟩
end CompletedLFunctionTheory
end
end
