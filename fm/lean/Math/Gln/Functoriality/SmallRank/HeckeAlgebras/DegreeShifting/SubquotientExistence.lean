import Gln.Functoriality.SmallRank.HeckeAlgebras.DegreeShifting.SatakePolynomialIdentity
import Gln.Functoriality.SmallRank.AutomorphicForms.PGL2Cohomology.IwahoriCharacter
import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitaryGroups.AbstractDatum
section
open NumberField MvPolynomial Matrix
open scoped Classical
open UnitaryLift (cP)
open AdelicSymplecticBasics (Pl)
open TameTaylorWilesSystems (Fv)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace ArithmeticGroupCohomology
namespace SubquotientLocalLevels
variable {F : Type} [Field F] [NumberField F]
theorem scal_par {a : ℕ} (b : Fin a → ℕ) (w : Pl F) (d : (Fv w)ˣ) (hd : Valued.v (d : Fv w) = 1) :
    GeneralLinearGroup.scalar (Fin a) d ∈ TameTaylorWilesSystems.Par w b := by
  apply Subgroup.subset_closure
  have hi : Valued.v ((d⁻¹ : (Fv w)ˣ) : Fv w) = 1 := by simp [hd]
  have e : (GeneralLinearGroup.scalar (Fin a) d)⁻¹ = GeneralLinearGroup.scalar (Fin a) d⁻¹ := (map_inv _ _).symm
  refine ⟨fun i j => ?_, fun i j hij => ?_⟩
  · rw [e]
    by_cases h : i = j
    · subst h; simp [GeneralLinearGroup.scalar, hd]
    · simp [GeneralLinearGroup.scalar, h]
  · have h : i ≠ j := by rintro rfl; exact lt_irrefl _ hij
    simp [GeneralLinearGroup.scalar, h]
theorem valued_det_eq_one_of_mem_maximalCompact {w : Pl F} {g : TameTaylorWilesSystems.Gv w 2} (h : g ∈ TameTaylorWilesSystems.Kx w 2) : Valued.v g.val.det = 1 :=
  ((DerivedPatching.UOperatorInvertibility.mem_maximal_compact_iff g).1 h).2
theorem cmp_scal (w : Pl F) (g : GL (Fin 2) (AutomorphicRepresentationsGL.FiniteAdeles₄ F)) : localComponentGL w (GeneralLinearGroup.scalar (Fin 2) (GeneralLinearGroup.det g)) =
    GeneralLinearGroup.scalar (Fin 2) (GeneralLinearGroup.det (localComponentGL w g)) := by
  apply Units.ext
  have e : ((GeneralLinearGroup.det (localComponentGL w g) : (Fv w)ˣ) : Fv w) = AutomorphicRepresentationsGL.ev w g.val.det := by
    show ((localComponentGL w g).val).det = _
    exact (RingHom.map_det (AutomorphicRepresentationsGL.ev w) g.val).symm
  have e' : (g.val.map (AutomorphicRepresentationsGL.ev w)).det = AutomorphicRepresentationsGL.ev w g.val.det := (RingHom.map_det (AutomorphicRepresentationsGL.ev w) g.val).symm
  ext i j
  by_cases h : i = j
  · subst h; simp [localComponentGL, GeneralLinearGroup.scalar, e']
  · simp [localComponentGL, GeneralLinearGroup.scalar, h]
theorem scal_d1 {w : Pl F} {J : Subgroup (TameTaylorWilesSystems.Gv w 2)} (hJ : IsDet1 w J) {k : TameTaylorWilesSystems.Gv w 2} (hk : k ∈ J) :
    GeneralLinearGroup.scalar (Fin 2) (GeneralLinearGroup.det k) ∈ J := by
  obtain ⟨h1, h2⟩ := (hJ k).1 hk
  have hv := valued_det_eq_one_of_mem_maximalCompact h1
  refine (hJ _).2 ⟨scal_par _ w _ hv, ?_⟩
  have e : (GeneralLinearGroup.scalar (Fin 2) (GeneralLinearGroup.det k)).val.det - 1 =
      (k.val.det - 1) * (k.val.det + 1) := by
    have : (GeneralLinearGroup.scalar (Fin 2) (GeneralLinearGroup.det k)).val = Matrix.scalar (Fin 2) k.val.det := rfl
    rw [this, Matrix.det_fin_two]
    simp
    ring
  rw [e, map_mul]
  have h3 : Valued.v (k.val.det + 1) ≤ 1 := Valuation.map_add_le _ hv.le (by simp)
  calc _ ≤ Valued.v (k.val.det - 1) * 1 := by gcongr
    _ < 1 := by simpa using h2
theorem scalar_det_mem_iwahoriCongruence {w : Pl F} {J : Subgroup (TameTaylorWilesSystems.Gv w 2)} {s : ℕ} (hJ : IsIwahoriCongruenceSubgroup w s J) {k : TameTaylorWilesSystems.Gv w 2} (hk : k ∈ J) :
    GeneralLinearGroup.scalar (Fin 2) (GeneralLinearGroup.det k) ∈ J := by
  obtain ⟨h1, h2⟩ := (hJ k).1 hk
  set e : WithZero (Multiplicative ℤ) := WithZero.exp (-(s : ℤ)) with he
  have e1 : e ≤ 1 := by
    rw [he, ← WithZero.exp_zero, WithZero.exp_le_exp]; omega
  have b00 : Valued.v (k.val 0 0 - 1) ≤ e := by simpa using h1 0 0
  have b11 : Valued.v (k.val 1 1 - 1) ≤ e := by simpa using h1 1 1
  have b01 : Valued.v (k.val 0 1) ≤ e := by simpa using h1 0 1
  have b10 : Valued.v (k.val 1 0) ≤ e := by simpa using h1 1 0
  have hd : Valued.v (k.val.det - 1) ≤ e := by
    have : k.val.det - 1 = (k.val 0 0 - 1) + (k.val 1 1 - 1) + (k.val 0 0 - 1) * (k.val 1 1 - 1) - k.val 0 1 * k.val 1 0 := by
      rw [Matrix.det_fin_two]; ring
    rw [this]
    have p : ∀ x y : Fv w, Valued.v x ≤ e → Valued.v y ≤ e → Valued.v (x * y) ≤ e := fun x y hx hy => by
      rw [map_mul]
      calc _ ≤ e * e := by gcongr
        _ ≤ e * 1 := by gcongr
        _ = e := mul_one e
    exact Valuation.map_sub_le _ (Valuation.map_add_le _ (Valuation.map_add_le _ b00 b11) (p _ _ b00 b11)) (p _ _ b01 b10)
  refine (hJ _).2 ⟨fun i j => ?_, ?_⟩
  · by_cases h : i = j
    · subst h
      have : ((GeneralLinearGroup.scalar (Fin 2) (GeneralLinearGroup.det k)).val - 1) i i = k.val.det - 1 := by
        simp [GeneralLinearGroup.scalar]
      rw [this]; exact hd
    · simp [GeneralLinearGroup.scalar, h]
  · simp [GeneralLinearGroup.scalar]
theorem low0 {R : Type} [CommRing R] {g : Matrix (Fin 4) (Fin 4) R} (h1 : ulB g = 1) (h2 : lowerRightBlock₂ g = 1) (h3 : lowerLeftBlock g = 0)
    (i j : Fin 4) (hij : j < i) : g i j = 0 := by
  have a : g 1 0 = 0 := congrFun (congrFun h1 1) 0
  have b : g 3 2 = 0 := congrFun (congrFun h2 1) 0
  have c : ∀ x y : Fin 2, g (Fin.natAdd 2 x) (Fin.castAdd 2 y) = 0 := fun x y => congrFun (congrFun h3 x) y
  have c0 : g 2 0 = 0 := c 0 0
  have c1 : g 2 1 = 0 := c 0 1
  have c2 : g 3 0 = 0 := c 1 0
  have c3 : g 3 1 = 0 := c 1 1
  fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | assumption
theorem unip_par {w : Pl F} (b : Fin 4 → ℕ) (hb : ∀ i j, b j < b i → j < i) {g : TameTaylorWilesSystems.Gv w 4} (hg : g ∈ TameTaylorWilesSystems.Kx w 4)
    (h1 : ulB g.val = 1) (h2 : lowerRightBlock₂ g.val = 1) (h3 : lowerLeftBlock g.val = 0) : g ∈ TameTaylorWilesSystems.Par w b := by
  apply Subgroup.subset_closure
  have hI := TameTaylorWilesSystems.SphericalHeckeEigenvalues₂.par_int hg
  refine ⟨fun i j => ⟨hI.1 i j, hI.2 i j⟩, fun i j hij => ?_⟩
  rw [low0 h1 h2 h3 i j (hb i j hij)]
  simp
end SubquotientLocalLevels
end ArithmeticGroupCohomology
end
end
section
open CharactersWithLocalConditions LocalLiftingRing IsLocalRing NumberField MvPolynomial Matrix
open AutomorphyLiftingStatement hiding Pl
open scoped Classical
open UnitaryLift (cP)
open TameTaylorWilesSystems (Pl Fv)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace ArithmeticGroupCohomology
namespace SubquotientLocalLevels
variable {l : ℕ} [Fact l.Prime] {F : Fld} [NumberField F] [IsCMField F] {E : Cf l} {q N m : ℕ}
variable {Λ : Type} [CommRing Λ] [Algebra (Aco E q N m) Λ]
theorem lam_pow (U : PGLCohomologyData F E q N m Λ) (h : U.Ok) : (l : Λ) ^ m = 0 := by
  have h0 : (∑ i ∈ Finset.range (l ^ m), (AdjoinRoot.root _ : Aco E q N m) ^ i) = 0 := by
    have := AdjoinRoot.eval₂_root (∑ i ∈ Finset.range (l ^ m), Polynomial.X ^ i : Polynomial (PolarisedDeformation.DiamondGroupRing E q N))
    simpa [Polynomial.eval₂_finsetSum] using this
  have := congrArg (algebraMap (Aco E q N m) Λ) h0
  simp only [map_sum, map_pow, h.root, one_pow, map_zero, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at this
  exact_mod_cast this
theorem two_unit (U : PGLCohomologyData F E q N m Λ) (h : U.Ok) : IsUnit (2 : Λ) := by
  have h5 := h.pos.2
  have hl : l.Prime := Fact.out
  have hc : Nat.Coprime 2 (l ^ m) := Nat.Coprime.pow_right _ ((Nat.coprime_primes Nat.prime_two hl).2 (by omega))
  obtain ⟨a, b, hab⟩ := Nat.isCoprime_iff_coprime.2 hc
  have := congrArg (Int.cast : ℤ → Λ) hab
  push_cast at this
  rw [lam_pow U h, mul_zero, add_zero] at this
  exact isUnit_iff_exists_inv.2 ⟨a, by rw [mul_comm]; exact this⟩
theorem scal_at (U : PGLCohomologyData F E q N m Λ) (h : U.Ok) (w : Pl F) : ∀ k ∈ U.J w,
    GeneralLinearGroup.scalar (Fin 2) (GeneralLinearGroup.det k) ∈ U.J w := by
  intro k hk
  by_cases hx : w ∈ U.Xs
  · exact scal_d1 (h.lev.2.1 w hx) hk
  by_cases h0 : w = U.w₀
  · subst h0; exact scalar_det_mem_iwahoriCongruence h.w0.2.1 hk
  by_cases h1 : w = cP (E := F) U.w₀
  · subst h1; exact scalar_det_mem_iwahoriCongruence h.w0.2.2 hk
  have e := h.lev.2.2 w hx h0 h1
  rw [e] at hk ⊢
  unfold DerivedPatching.IwahoriLevelOn at hk ⊢
  split_ifs at hk ⊢
  · exact scal_par _ w _ (valued_det_eq_one_of_mem_maximalCompact (TameTaylorWilesSystems.UnitaryFormTowers.parahoric_le_integral _ hk))
  · exact scal_par _ w _ (valued_det_eq_one_of_mem_maximalCompact hk)
theorem scal_lev (U : PGLCohomologyData F E q N m Λ) (h : U.Ok) (g) (hg : g ∈ prodGL U.J) :
    GeneralLinearGroup.scalar (Fin 2) (GeneralLinearGroup.det g) ∈ prodGL U.J := by
  simp only [prodGL, Subgroup.mem_iInf, Subgroup.mem_comap] at hg ⊢
  intro w
  rw [cmp_scal]
  exact scal_at U h w _ (hg w)
theorem lev_unip (U : PGLCohomologyData F E q N m Λ) {J : ∀ w : Pl F, Subgroup (TameTaylorWilesSystems.Gv w 4)} (hL : U.Lev J) (w : Pl F) (hw : w ≠ U.w₀)
    (g : TameTaylorWilesSystems.Gv w 4) (hg : g ∈ TameTaylorWilesSystems.Kx w 4) (h1 : ulB g.val = 1) (h2 : lowerRightBlock₂ g.val = 1) (h3 : lowerLeftBlock g.val = 0) : g ∈ J w := by
  by_cases y : w ∈ U.Y
  · rw [hL.y w y]; exact unip_par _ (fun i j h => h) hg h1 h2 h3
  by_cases r : w ∈ U.Rs
  · rw [hL.r w (Finset.mem_sdiff.2 ⟨r, y⟩)]; exact unip_par _ (by decide) hg h1 h2 h3
  by_cases x : w ∈ U.Xs
  · refine (hL.x w x g).2 ⟨unip_par _ (by decide) hg h1 h2 h3, ?_, ?_⟩
    · rw [h1]; simp
    · rw [h2]; simp
  by_cases c : w = cP (E := F) U.w₀
  · subst c; rw [hL.c0]; exact hg
  rw [hL.o w (by simp [PGLCohomologyData.Zs, y, r, x, hw, c])]; exact hg
theorem lev_l (U : PGLCohomologyData F E q N m Λ) (hU : U.Ok) {J : ∀ w : Pl F, Subgroup (TameTaylorWilesSystems.Gv w 4)} (hL : U.Lev J) (w : Pl F)
    (hl : (l : 𝓞 F) ∈ w.asIdeal) (hw : w ≠ U.w₀) :
    J w = TameTaylorWilesSystems.Kx w 4 ∧ (w ≠ cP (E := F) U.w₀ → U.J w = TameTaylorWilesSystems.Kx w 2) := by
  have y : w ∉ U.Y := fun y => (hU.cj U.Y (by simp) w y).2.2 hl
  have x : w ∉ U.Xs := fun y => (hU.cj U.Xs (by simp) w y).2.2 hl
  have r : w ∉ U.Rs := fun y => (hU.cj U.Rs (by simp) w y).2.2 hl
  refine ⟨?_, fun c => ?_⟩
  · by_cases c : w = cP (E := F) U.w₀
    · subst c; exact hL.c0
    · exact hL.o w (by simp [PGLCohomologyData.Zs, y, r, x, hw, c])
  · rw [hU.lev.2.2 w x hw c]; exact if_neg y
theorem lev_D {D : Shape F} (hD : D.Ok) : IsLev D.J :=
  ⟨fun w => ⟨(hD.op w).1, (hD.op w).2.trans TameTaylorWilesSystems.UnitaryFormTowers.maximalCompact_eq_integralGL₃.le⟩,
    Set.Finite.subset (D.Y ∪ D.Z).finite_toSet fun w hw => by_contra fun h => hw ((hD.mx w (by simpa using h)).trans TameTaylorWilesSystems.UnitaryFormTowers.maximalCompact_eq_integralGL₃)⟩
def siegelTrivialOverPrime (F : Fld) [NumberField F] [IsCMField F] (l : ℕ) : Subgroup (siegel (AutomorphicRepresentationsGL.FiniteAdeles₄ F)) where
  carrier := {h | IsTrivialAbovePrime l h.1}
  mul_mem' := fun {a b} ha hb w hw => by
    show unitaryComponent w (a.1 * b.1) = 1
    rw [map_mul, ha w hw, hb w hw, one_mul]
  one_mem' := fun w hw => map_one _
  inv_mem' := fun {a} ha w hw => by
    show unitaryComponent w (a.1)⁻¹ = 1
    rw [map_inv, ha w hw, inv_one]
end SubquotientLocalLevels
end ArithmeticGroupCohomology
end
end
section
open CharactersWithLocalConditions LocalLiftingRing IsLocalRing NumberField MvPolynomial Matrix
open AutomorphyLiftingStatement hiding Pl
open scoped Classical
open UnitaryLift (cP)
open TameTaylorWilesSystems (Pl Fv)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace ArithmeticGroupCohomology
open SubquotientLocalLevels in
theorem subEx_of (hB : Beta) (hE : SiegelStratumEmbedding₂) (hR : ResLev2) (hA : ActMk) : SubEx := by
  intro l _ F _ _ E q N m Λ _ _ U D κ Y lam Sa ιP LM χ₀ aM o sat b n σ hU hD hL hF hO hC hX hb hd
  letI : Module (MvPolynomial D.I (Aco E q N m)) (coh U.Z.a Λ (rationalToAdelicPGL F) n) := Module.compHom _ σ
  have hsm : ∀ (t : MvPolynomial D.I (Aco E q N m)) (y : coh U.Z.a Λ (rationalToAdelicPGL F) n), t • y = σ t • y := fun _ _ => rfl
  obtain ⟨⟨β, hβ, hβt⟩, hβ2⟩ := hB F (Aco E q N m) Λ (MvPolynomial D.I (Aco E q N m)) (MvPolynomial (LocalGlobalTorsion.opI U.Yu U.B) Λ)
    U.J U.Z.L U.Z.a LM aM (U.ψ.η * ((Units.map ((groupRingToCoefficients E q N m Λ).comp (algebraMap (OE E) _)).toMonoidHom).comp U.θ.η)) n
    hU.lev.1 U.Z.hK hO.lvM (two_unit U hU) (fun x => by simp [U.ψ.triv, U.θ.triv])
    (fun g hg => by rw [hO.lvM] at hg ⊢; exact scal_lev U hU g hg) hO.twistAux₂
  have hc := tw_all aM U.Z.a (detTwistFunction (U.ψ.η * ((Units.map ((groupRingToCoefficients E q N m Λ).comp (algebraMap (OE E) _)).toMonoidHom).comp U.θ.η)))
    σ (fun f hf => (hβ2 f hf).1) (fun f g => funext fun x => by simp [detTwistFunction, mul_add])
    (fun c f => funext fun x => by simp [detTwistFunction, mul_left_comm]) hC (fun x f hf => by rw [hX x]; exact hO.twX x f hf)
  let β' : coh U.Z.a Λ (rationalToAdelicPGL F) n →ₗ[MvPolynomial D.I (Aco E q N m)] coh aM Λ (rationalToAdelicGL₅ F 2) n :=
    { toFun := β, map_add' := map_add β, map_smul' := fun t x => hβt t (σ t) (hc t) x }
  have c4 := (hA (Aco E q N m) (siegel (AutomorphicRepresentationsGL.FiniteAdeles₄ F)) D.I (Y.L.res (siegel (AutomorphicRepresentationsGL.FiniteAdeles₄ F)).subtype)).2.2.2.1
  have c3 := (hA (Aco E q N m) (siegel (AutomorphicRepresentationsGL.FiniteAdeles₄ F)) D.I (Y.L.res (siegel (AutomorphicRepresentationsGL.FiniteAdeles₄ F)).subtype)).2.2.1
  obtain ⟨aP, haP, hf⟩ := hR (Aco E q N m) (MvPolynomial D.I (Aco E q N m)) (siegel F) (UUa F) (siegel (AutomorphicRepresentationsGL.FiniteAdeles₄ F)) Y.L Y.a
    (siegel (AutomorphicRepresentationsGL.FiniteAdeles₄ F)).subtype ιP (polyOp o) Subtype.val_injective (fun t => by
      rw [c4]; exact op_poly hA Y.L Y.a _ hO.opU t)
  obtain ⟨α, hα⟩ := hE F l m (PolarisedDeformation.DiamondGroupRing E q N) Λ (MvPolynomial D.I (Aco E q N m)) D.J U.J Y.L LM Sa ιP U.w₀ lam χ₀ U.Js aP aM b n
    Fact.out hU.pos.2 hU.pos.1 (fun w h => hU.spl w h) hU.root hU.onto hO.rat (lev_D hD) Y.hK hO.lvM hU.w0.1 hF hU.w0.2.1
    hU.w0.2.2 (fun w h h' => lev_l U hU hL w h h') hO.lk hO.ls (fun w h g hg => lev_unip U hL w h g hg)
    (fun k h h' hk => hO.ch₀ k h h' lam hF hk) hU.js hO.chr
    (fun t => by rw [haP, c4]; exact op_poly hA LM aM _ hO.opM t)
    (fun t => by rw [haP]; exact c3 o (siegelTrivialOverPrime F l) (fun i h hh => hO.supportTrivialAbovePrime i h hh) t) hb
  obtain ⟨f, s, hs⟩ := hf (RingHom.ker (algebraMap (Aco E q N m) Λ)) (2 * U.Js.card + b + n + 1)
  have hι : (siegel (AutomorphicRepresentationsGL.FiniteAdeles₄ F)).subtype.comp ιP = (unitaryRationalToAdelic F).comp (siegel F).subtype := MonoidHom.ext fun γ => hO.rat γ
  rw [← hι, ← hd]
  refine SubquotientLocalLevels.isTorsionSubquotient_of_section _ (α.comp β') (hα.comp hβ) f s hs m (l ^ m) (by push_cast; rfl) fun y => ?_
  have h0 : σ ((l : MvPolynomial D.I (Aco E q N m)) ^ m) = 0 := by
    rw [map_pow, map_natCast, ← map_natCast (C : Λ →+* MvPolynomial (LocalGlobalTorsion.opI U.Yu U.B) Λ), ← map_pow, lam_pow U hU, map_zero]
  rw [hsm, h0, zero_smul]
end ArithmeticGroupCohomology
end
end
