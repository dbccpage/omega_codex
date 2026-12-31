import Gln.Functoriality.SmallRank.TraceFormula.JacquetLanglands.LocalMatching
import Gln.Functoriality.SmallRank.Statements.SimpleTraceFormula.SpectralIdentities
section
open scoped NumberField TensorProduct Topology Classical
open MeasureTheory Filter Matrix
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicRepresentationsGL (GA rationalToAdelicGL₄)
open DefiniteUnitaryGroup (LocalAlgebraAt Spl)
open scoped DefiniteUnitaryGroup
open WeilDeligneTheory (Mat)
noncomputable section
namespace SimpleTraceFormula.GlobalJacquetLanglandsLemmas
def UnramifiedFactorsThroughNorm : Prop := ForAllLocalDivisionAlgebras fun _ _ _ v n D _ _ _ _ _ => ∀ (d : ℕ) (r : Dˣ →* Mat d ℂ), IsIrreducibleSmoothDivisionRep r →
  (∀ x : Dˣ, ‖Algebra.norm (Fv _ v) x.val‖ = 1 → r x = 1) → IsReducedNormCharacter v n fun g => (r g).trace
def ProductFormulaGL : Prop := ∀ (K : Type) [Field K] [NumberField K] (n : ℕ) (S : Finset (Pl K))
  (e : GA K (Fin n) ≃ₜ* (ArchimedeanGL₄ K n × FiniteAdelicGLAwayFrom₂ n S) × ∀ w : S, GLv (Fin n) w.1), IsSplA S e → ∀ γ : GL (Fin n) K,
  (∀ w : S, ‖((e (rationalToAdelicGL₄ K _ γ)).2 w).val.det‖ = 1) →
  AutomorphicRepresentationsGL.abI (AutomorphicRepresentationsGL.adelicDet (((e (rationalToAdelicGL₄ K _ γ)).1.1, (e (rationalToAdelicGL₄ K _ γ)).1.2.1) : GA K (Fin n))) = 1
def ReducedNormProductFormula : Prop := GlB fun n E _ _ B _ _ _ A S => ∀ (fr : Fr A S) (b : Bˣ),
  (∀ w : S, ‖Algebra.norm (Fv E w.1) ((fr.e (rationalUnits A b)).2 w).val‖ = 1) →
  AutomorphicRepresentationsGL.abI (AutomorphicRepresentationsGL.adelicDet (((fr.e (rationalUnits A b)).1.1, (fr.e (rationalUnits A b)).1.2.1) : GA E (Fin n))) = 1
def CentralElementsMatch : Prop := AdelicGroupProperties → GlB fun n E _ _ B _ _ _ A S => ∀ (fr : Fr A S)
  (e : GA E (Fin n) ≃ₜ* (ArchimedeanGL₄ E n × FiniteAdelicGLAwayFrom₂ n S) × ∀ w : S, GLv (Fin n) w.1), IsSplA S e → ∀ w : S,
  ∃ (l : Filter Eˣ) (γ : Eˣ → DivisionAlgebraAdelicUnits A) (γ' : Eˣ → GA E (Fin n)), l.NeBot ∧
    (∀ a, γ a ∈ RationalUnitsLattice A ∧ γ' a ∈ Gam E n (Real.log 2) ∧ (∀ x, γ a * x = x * γ a) ∧ (∀ x, γ' a * x = x * γ' a) ∧
      (fr.e (γ a)).1 = (e (γ' a)).1) ∧
    Tendsto (fun a => (fr.e (γ a)).2) l (𝓝 (Pi.mulSingle w (LocalJacquetLanglandsExistence.zD w.1 (LocalAlgebraAt B w.1)))) ∧
    Tendsto (fun a => (e (γ' a)).2) l (𝓝 (Pi.mulSingle w (LocalJacquetLanglandsExistence.uniformizerScalar₂ w.1 n)))
def AdelicSplittingAtS : Prop := AdelicGroupProperties → ∀ (K : Type) [Field K] [NumberField K] (n : ℕ) (S : Finset (Pl K)),
  ∃ e : GA K (Fin n) ≃ₜ* (ArchimedeanGL₄ K n × FiniteAdelicGLAwayFrom₂ n S) × ∀ w : S, GLv (Fin n) w.1, IsSplA S e
end SimpleTraceFormula.GlobalJacquetLanglandsLemmas
end
end
section
open scoped NumberField TensorProduct Topology Classical
open MeasureTheory Filter Matrix
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicRepresentationsGL (GA rationalToAdelicGL₄)
noncomputable section
namespace SimpleTraceFormula.GlobalJacquetLanglandsLemmas
theorem adelicSplittingAtS_holds : AdelicSplittingAtS := fun hS K _ _ n S => by
  obtain ⟨e₀, h⟩ := (hS K n).spl S
  refine ⟨{ toFun := fun g => ((g.1, (e₀ g.2).1), (e₀ g.2).2)
            invFun := fun p => (p.1.1, e₀.symm (p.1.2, p.2))
            left_inv := fun g => by simp
            right_inv := fun p => by simp
            map_mul' := fun a b => by simp
            continuous_toFun := by fun_prop
            continuous_invFun := by fun_prop }, fun g => ⟨rfl, fun w hw => (h g.2).2 w hw, fun w => (h g.2).1 w⟩⟩
end SimpleTraceFormula.GlobalJacquetLanglandsLemmas
end
end
section
open scoped NumberField TensorProduct Topology Classical
open MeasureTheory Filter Matrix
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Pl Fv)
open DefiniteUnitaryGroup (reducedNorm₂)
open WeilDeligneTheory (Mat)
noncomputable section
namespace SimpleTraceFormula.JacquetLanglandsAuxiliary
theorem irr_cyc {G : Type} [Group G] {d : ℕ} (r : G →* Mat d ℂ) (hi : WeilDeligneTheory.Irred r) (p : G) (k : G → ℤ)
    (hk : ∀ g, r g = r (p ^ k g)) : ∃ c : ℂ, c ≠ 0 ∧ ∀ g, (r g).trace = c ^ k g := by
  obtain ⟨d0, hV⟩ := hi
  have : Nonempty (Fin d) := ⟨⟨0, d0⟩⟩
  obtain ⟨c, hc⟩ := Module.End.exists_eigenvalue (Matrix.mulVecLin (r p))
  obtain ⟨y, hy⟩ := hc.exists_hasEigenvector
  have e1 : r p *ᵥ y = c • y := by simpa using hy.apply_eq_smul
  have y0 : y ≠ 0 := hy.2
  have mv : ∀ a b : G, r (a * b) *ᵥ y = r a *ᵥ (r b *ᵥ y) := fun a b => by
    rw [map_mul, Matrix.mulVec_mulVec]
  have one : r 1 *ᵥ y = y := by rw [map_one, Matrix.one_mulVec]
  have e0 : y = c • (r p⁻¹ *ᵥ y) := by
    rw [← Matrix.mulVec_smul, ← e1, ← mv, inv_mul_cancel, one]
  have c0 : c ≠ 0 := fun h => y0 (by rw [e0, h, zero_smul])
  have ei : r p⁻¹ *ᵥ y = c⁻¹ • y := by
    conv_rhs => rw [e0]
    rw [smul_smul, inv_mul_cancel₀ c0, one_smul]
  have pw : ∀ (q : G) (b : ℂ), r q *ᵥ y = b • y → ∀ j : ℕ, r (q ^ j) *ᵥ y = b ^ j • y := fun q b h j => by
    induction j with
    | zero => simp
    | succ j ih => rw [pow_succ, mv, h, Matrix.mulVec_smul, ih, smul_smul, pow_succ, mul_comm]
  have e2 : ∀ j : ℤ, r (p ^ j) *ᵥ y = c ^ j • y := fun j => by
    obtain ⟨j, rfl | rfl⟩ := j.eq_nat_or_neg
    · simpa using pw p c e1 j
    · simpa using pw p⁻¹ c⁻¹ ei j
  have e3 : ∀ g, r g *ᵥ y = c ^ k g • y := fun g => by rw [hk g, e2]
  have inv : ∀ g, ∀ x ∈ Submodule.span ℂ {y}, r g *ᵥ x ∈ Submodule.span ℂ {y} := fun g x hx => by
    obtain ⟨s, rfl⟩ := Submodule.mem_span_singleton.1 hx
    rw [Matrix.mulVec_smul, e3]
    exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self y))
  have top : Submodule.span ℂ {y} = ⊤ := (hV _ inv).resolve_left fun h => y0 (by simpa using h)
  have d1 : d = 1 := by
    have := finrank_span_singleton (K := ℂ) y0
    rw [top, finrank_top, Module.finrank_fin_fun] at this
    exact this
  subst d1
  refine ⟨c, c0, fun g => ?_⟩
  have y1 : y 0 ≠ 0 := fun h => y0 (funext fun i => by rw [Subsingleton.elim i 0, h]; rfl)
  have := congrFun (e3 g) 0
  simp only [Matrix.mulVec, dotProduct, Finset.univ_unique, Finset.sum_singleton, Pi.smul_apply, smul_eq_mul] at this
  rw [Matrix.trace_fin_one]
  simpa using mul_right_cancel₀ y1 this
section val
variable {F : Type} [Field F] [NumberField F] {v : Pl F}
def vF (z : (Fv F v)ˣ) : ℤ := (SymplecticTransfer.exists_norm_zpow z.ne_zero).choose
theorem norm_eq_qv_zpow_vF (z : (Fv F v)ˣ) : ‖z.val‖ = SymplecticTransfer.qv v ^ vF z := (SymplecticTransfer.exists_norm_zpow z.ne_zero).choose_spec
theorem valuation_eq_iff_norm_eq_zpow {z : (Fv F v)ˣ} {k : ℤ} : vF z = k ↔ ‖z.val‖ = SymplecticTransfer.qv v ^ k := by
  rw [norm_eq_qv_zpow_vF, zpow_right_inj₀ (SymplecticTransfer.residueCard_pos₃ v) (SymplecticTransfer.one_lt_residueCard₇ v).ne']
theorem vF_mul_eq_add (a b : (Fv F v)ˣ) : vF (a * b) = vF a + vF b := valuation_eq_iff_norm_eq_zpow.2 (by
  rw [Units.val_mul, norm_mul, norm_eq_qv_zpow_vF, norm_eq_qv_zpow_vF, ← zpow_add₀ (SymplecticTransfer.residueCard_pos₃ v).ne'])
theorem vF_zpow_eq_mul (a : (Fv F v)ˣ) (k : ℤ) : vF (a ^ k) = k * vF a := valuation_eq_iff_norm_eq_zpow.2 (by
  rw [Units.val_zpow_eq_zpow_val, norm_zpow, norm_eq_qv_zpow_vF, mul_comm, _root_.zpow_mul])
theorem isLocallyConstant_vF : IsLocallyConstant (vF : (Fv F v)ˣ → ℤ) := IsLocallyConstant.iff_isOpen_fiber.2 fun k => by
  have : vF ⁻¹' {k} = (fun g : (Fv F v)ˣ => g.val) ⁻¹' Metric.sphere 0 (SymplecticTransfer.qv v ^ k) := by
    ext; simp [valuation_eq_iff_norm_eq_zpow]
  rw [this]
  exact (IsUltrametricDist.isOpen_sphere _ (zpow_pos (SymplecticTransfer.residueCard_pos₃ v) _).ne').preimage Units.continuous_val
def chi (u : ℂˣ) : (Fv F v)ˣ →* ℂˣ := MonoidHom.mk' (fun z => u ^ vF z) fun a b => by
  rw [vF_mul_eq_add, _root_.zpow_add]
theorem chi_cont (u : ℂˣ) : Continuous (chi (F := F) (v := v) u) :=
  (isLocallyConstant_vF.comp fun k => u ^ k : IsLocallyConstant _).continuous
end val
end SimpleTraceFormula.JacquetLanglandsAuxiliary
namespace SimpleTraceFormula.GlobalJacquetLanglandsLemmas
open JacquetLanglandsAuxiliary
theorem normCharacter₂ : UnramifiedFactorsThroughNorm := by
  intro F _ _ v n D _ _ _ _ _ hn hu hc hf d r ⟨_, hi⟩ hr
  have h : LocalJacquetLanglandsExistence.DivisionAlgebraHypotheses v n D := ⟨hn, hu, hc, hf⟩
  let N : Dˣ →* (Fv F v)ˣ := Units.map (Algebra.norm (Fv F v) : D →* Fv F v)
  have Nv : ∀ g, (N g).val = Algebra.norm (Fv F v) g.val := fun _ => rfl
  let H : AddSubgroup ℤ :=
    { carrier := Set.range fun g => vF (N g)
      add_mem' := by
        rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
        exact ⟨a * b, by simp only [map_mul, vF_mul_eq_add]⟩
      zero_mem' := ⟨1, by simp [valuation_eq_iff_norm_eq_zpow]⟩
      neg_mem' := by
        rintro _ ⟨a, rfl⟩
        refine ⟨a⁻¹, ?_⟩
        have := vF_zpow_eq_mul (N a) (-1)
        simpa using this }
  obtain ⟨a, ha⟩ := Int.subgroup_cyclic H
  obtain ⟨p, hp⟩ : a ∈ H := ha ▸ AddSubgroup.subset_closure rfl
  replace hp : vF (N p) = a := hp
  have a0 : a ≠ 0 := by
    rintro rfl
    have m : vF (N (LocalJacquetLanglandsExistence.zD v D)) ∈ H := ⟨_, rfl⟩
    rw [ha, AddSubgroup.closure_singleton_zero, AddSubgroup.mem_bot, valuation_eq_iff_norm_eq_zpow, Nv] at m
    simp only [LocalJacquetLanglandsExistence.zD, Units.coe_map, MonoidHom.coe_coe, RingHom.toMonoidHom_eq_coe, Algebra.norm_algebraMap, hf,
      norm_pow, SymplecticTransfer.norm_unif, zpow_zero] at m
    exact (pow_lt_one₀ (inv_nonneg.2 (SymplecticTransfer.residueCard_pos₃ v).le) (SymplecticTransfer.inv_residueCard_lt_one₂ v) (pow_pos hn 2).ne').ne m
  have hk : ∀ g, ∃ k : ℤ, vF (N g) = k * a := fun g => by
    have m : vF (N g) ∈ H := ⟨_, rfl⟩
    rw [ha] at m
    obtain ⟨k, e⟩ := AddSubgroup.mem_closure_singleton.1 m
    exact ⟨k, by rw [← e]; simp⟩
  choose k hk using hk
  have R : ∀ g, r g = r (p ^ k g) := fun g => by
    have e : vF (N (g * (p ^ k g)⁻¹)) = 0 := by
      rw [map_mul, map_inv, map_zpow, vF_mul_eq_add, ← _root_.zpow_neg, vF_zpow_eq_mul, hk, hp]; ring
    have := hr (g * (p ^ k g)⁻¹) (by rw [← Nv, norm_eq_qv_zpow_vF, e, zpow_zero])
    calc r g = r (g * (p ^ k g)⁻¹) * r (p ^ k g) := by rw [← map_mul, inv_mul_cancel_right]
      _ = _ := by rw [this, one_mul]
  obtain ⟨c, c0, hc'⟩ := irr_cyc r hi p k R
  have n0 : ∀ x : Dˣ, reducedNorm₂ n (Fv F v) x.val ≠ 0 := fun x e => (x.isUnit.map (Algebra.norm (Fv F v))).ne_zero (by
    rw [← h.pw, e, zero_pow h.hn.ne'])
  have hm : ∀ (g : Dˣ) (z : (Fv F v)ˣ), z.val = reducedNorm₂ n (Fv F v) g.val → n * vF z = vF (N g) := fun g z e => by
    symm
    refine valuation_eq_iff_norm_eq_zpow.2 ?_
    rw [Nv, ← h.pw, norm_pow, ← e, norm_eq_qv_zpow_vF, mul_comm, _root_.zpow_mul, zpow_natCast]
  set m := vF (Units.mk0 _ (n0 p)) with hmd
  have nm : (n : ℤ) * m = a := (hm p _ rfl).trans hp
  have m0 : m ≠ 0 := fun e => a0 (by rw [← nm, e, mul_zero])
  have cm : Complex.exp (Complex.log c / m) ^ m = c := by
    rw [← Complex.exp_int_mul, mul_div_cancel₀ _ (by exact_mod_cast m0), Complex.exp_log c0]
  refine ⟨chi (Units.mk0 _ (Complex.exp_ne_zero (Complex.log c / m))), chi_cont _, fun g z e => ?_⟩
  have hz : vF z = k g * m := by
    have hn' : (n : ℤ) ≠ 0 := by exact_mod_cast hn.ne'
    refine mul_left_cancel₀ hn' ?_
    rw [hm g z e, hk, ← nm]; ring
  show (r g).trace = _
  rw [hc']
  simp only [chi, MonoidHom.mk'_apply, hz, Units.val_zpow_eq_zpow_val, Units.val_mk0]
  rw [mul_comm, _root_.zpow_mul, cm]
end SimpleTraceFormula.GlobalJacquetLanglandsLemmas
end
end
