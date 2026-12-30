import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Families.Lift.IntegralCoordinates
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.LinearAlgebra.MonomialMoves.ShearsAndPermutations
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Families.Lift.ValuesOnModules

open Filter Topology Matrix Fintype NumberField MvPolynomial
open scoped NNReal Kronecker
noncomputable section
namespace TranscendenceDegreeOne.E.Lf
open AbcFoundations HCone HeightLimitLattices HeightLimitLattices.Gr HeightLimitLattices.WF FiniteLengthSystem PeriodBoundConeSystems JetModuleSystems JetModuleSystems.UltrafilterModuleSystem Classical
open JetModuleSystems.Vl hiding ex
open MumfordTateTateForms.N (mx Tri)
open JetModuleSystems.S.Kv (le_one)
open JetModuleSystems.S (one deg_map mulCoeffMatrix_map quasiIso_for_most_places)
open MumfordTateTateForms.LU MumfordTateTateForms.LG TranscendenceDegreeOne.E.Cx Rc
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid
variable {K₀ : IntermediateField ℚ ℂ} {n g : ℕ} {Φ : Raw K₀ n g} {K : IntermediateField ℚ ℂ} [NumberField K] {A : Arith} {l k δ : ℕ} {Ax : Type} [Fintype Ax]
  [DecidableEq Ax] {c : Cx A Φ K l k δ Ax} {ι κ ν μ M : ExponentialSizeIndexSets c.b} {e a a₀ q : BoxSides c.b c.V} {v : Win c.F}

section
variable {R : ℕ → Type} [∀ j, CommRing (R j)] {S : UltrafilterModuleSystem c.b R CoverAuxTypeFamily}
theorem matrixOfMap_kronecker_one {k α β γ : Type} [CommRing k] [Fintype α] [Fintype β] [Fintype γ] [DecidableEq γ] (f : α → β) : mx k f ⊗ₖ (1 : Matrix γ γ k) = mx k (Prod.map f id) := by
  rw [← MumfordTateTateForms.N.functionMatrix_id, MumfordTateTateForms.N.functionMatrix_kronecker]
theorem quasiIso_swap : S.AsymptoticMatrixCondition (ι := ι.mul κ) (κ := κ.mul ι) fun _ => mx _ Prod.swap := UltrafilterModuleSystem.AsymptoticMatrixCondition.equiv (ι := ι.mul κ) (κ := κ.mul ι) fun _ => Equiv.prodComm _ _
variable (S) in
abbrev wz (y : S.X (M.mul e.ix)) : S.X ((c.Fx.mul M).mul e.ix) :=
  S.op (k1 (ι := M.mul c.Fx) (κ := c.Fx.mul M) (fun _ => mx _ Prod.swap) e.ix) (WideningByCopies S (fun j x => c.π j (c.eF j x)) y)
theorem widen_eq₂ (y : S.X (M.mul e.ix)) : wid S e y = WideningByCopies S 1 (wz S y) := by
  have p := (qi1 (quasiIso_swap (S := S) (ι := M) (κ := c.Fx)) e.ix).mul quasiIso_swap₂
  rw [wid, ind, WideningByCopies, wz, WideningByCopies, ← (lw S).op_mul _ _ (qi1 quasiIso_swap _) quasiIso_swap₂, ← cp1 quasiIso_swap, ← cp1 p]
  exact op_sq (UltrafilterModuleSystem.AsymptoticMatrixCondition.equiv (ι := (c.Fx.mul (M.mul e.ix)).mul c.β) (κ := c.SideAuxiliaryType M e) fun _ => ((Equiv.prodAssoc _ _ _).symm.prodCongr (.refl _)).trans (asE _ _ _))
    (qi1 quasiIso_swap _) quasiIso_swap₂ (qi1 p _) (.of_eq (.of_forall fun j => by simp only [k1, swM, matrixOfMap_kronecker_one, functionMatrix_mul₂]; rfl)) _
theorem isModule_inducedPoint {y : S.X (M.mul e.ix)} (m : S.Mod e y) : S.Mod e (wz S y) := (modular_op_kroneckerOne_iff (HT c) quasiIso_swap).2 (modular_copies (HT c) m _)
def exE (α β γ μ : Type) : (((α × Unit) × β) × γ) × μ ≃ ((α × μ) × β) × γ :=
  ⟨fun x => (((x.1.1.1.1, x.2), x.1.1.2), x.1.2), fun x => ((((x.1.1.1, ()), x.1.2), x.2), x.1.1.2), fun _ => rfl, fun _ => rfl⟩
theorem ex_op {ψ : PolynomialModuleFamily R c.V e.ix} {θ : PM R c.V c.β c.β} (p : S.AsymptoticMatrixCondition (aM ψ θ)) (y) : Cx.ex S e M (S.op (aM ψ (oneKroneckerPolynomialMatrix _ θ)) y) = S.op (aM ψ (oneKroneckerPolynomialMatrix _ θ)) (Cx.ex S e M y) := by
  have E := UltrafilterModuleSystem.AsymptoticMatrixCondition.equiv (S := S) (ι := (c.SideAuxiliaryType (one c.b) e).mul M) (κ := c.SideAuxiliaryType M e) fun _ => exE _ _ _ _
  rw [Cx.ex, ← cp1 (quasiIso_evalModule_oneKronecker p _)]
  refine (op_sq (quasiIso_evalModule_oneKronecker p _) E E (qi1 (quasiIso_evalModule_oneKronecker p _) M) (.of_eq (.of_forall fun j => ?_)) _).symm
  rw [MumfordTateTateForms.N.indexMatrix_equiv_mul_eq_submatrix, MumfordTateTateForms.N.mul_functionMatrix]; ext y x
  by_cases z : y.1.1.1 = x.1.1.1.1 <;> by_cases z' : y.1.1.2 = x.2 <;> simp [atM, exE, one_apply, Prod.ext_iff, z, z']
theorem renaming_copy_lift (r) (y : S.X ι) : S.ren r (S.cp (ν := ν) 1 y) = S.cp 1 (S.ren r y) := by
  have a := (lw S).rename_copies_rename₂ (ν := ν) 1 r 1 y
  have a' := (lw S).rename_copies_rename₂ (ν := ν) 1 1 r y
  rw [(lw S).rename_one₂ 1 (.of_forall fun _ => rfl)] at a a'
  rw [a, a']; simp
end
theorem keeps_reduction {𝒜 𝒜'} {y : c.S.X ι} (h : IsStableUnderMatrixSets c.S 𝒜 y) (s : ∀ᶠ j in c.UU, ∀ t ∈ 𝒜' j, ∃ θ : Matrix _ _ (𝓞 K), θ.map (algebraMap _ K) ∈ 𝒜 j ∧ t = θ.map (ρq v j)) :
    IsStableUnderMatrixSets (NodeModuleSystem v) 𝒜' (c.red v y) := ((c.g.r.hD v).into _ _ _ _ _ h).sp (s.mono fun _ s p m => let ⟨θ, a, e⟩ := s _ m.2
      Submodule.subset_span ⟨1, θ, ⟨rfl, a⟩, Prod.ext m.1 e⟩)
theorem red_st (Γ : ∀ j, Subgroup (c.AffineMapsAtLevel j)ˣ) {y : c.S.X (c.SideAuxiliaryType M e)} (f : Fam e y)
    (h : ∀ h : ∀ j, Γ j, o₂ c.S e (ι := c.Fx.mul M) (κ := c.Fx.mul M) (fun j => c.pm K (h j).1.1 ⊗ₖ (1 : Matrix (M.ι j) (M.ι j) K)) y = y) :
    St (NodeModuleSystem v) (ρq v) e (pmM M fun j h => ∃ x ∈ Γ j, h = x.1) (c.red v y) := by
  let F : ∀ j, (c.AffineMapsAtLevel j)ˣ →* Matrix ((c.SideAuxiliaryType M e).ι j) ((c.SideAuxiliaryType M e).ι j) K := fun j =>
    { toFun := fun x => ((c.pm K x⁻¹.1 ⊗ₖ 1) ⊗ₖ 1) ⊗ₖ 1
      map_one' := by simp [pm_one]
      map_mul' := fun x x' => by simp only [← mul_kronecker_mul, mul_one, _root_.mul_inv_rev, Units.val_mul, permutationMatrix_mul_of_isUnit (Units.isUnit _) (Units.isUnit _)] }
  have k := into_stab (S := c.S) (x := y) (fun j => (Γ j).map ((1 : _ →* CoverAuxTypeFamily j).prod (F j).toHomUnits)) fun γ => by
    choose x m e using fun j => (γ j).2
    rw [(lw _).rename_one₂ _ (.of_forall fun j => by rw [← e]; rfl), funext fun j => (congrArg (·.2.1) (e j)).symm]
    exact h fun j => ⟨_, inv_mem (m j)⟩
  refine ⟨mod_of (HT c) fun u d b _ => keeps_reduction (le_sc (c := b) (HT c) f.2.1 fun j => .X u ^ d j) (.of_forall fun j t m => ⟨oneKronecker _ (md _ _ b (.X u ^ d j)), ?_, m.trans ?_⟩),
    keeps_reduction f.2.2 (.of_forall fun j => ?_), keeps_reduction (𝒜 := fun j => F j '' Γ j) (k.sp (.of_forall fun j p ⟨m, x, a, e⟩ =>
      Submodule.subset_span ⟨_, ⟨x, a, rfl⟩, Prod.ext m e.symm⟩)) (.of_forall fun j => ?_)⟩
  · rw [oneKronecker_map, cutOrCyclicModule_map, map_pow, map_X]; rfl
  · rw [oneKronecker_map, cutOrCyclicModule_map, map_pow, map_X]
  · rintro _ ⟨i, θ, o, rfl⟩
    exact ⟨truncatedMulMatrix _ _ (oneKronecker _ θ), ⟨some i, by rw [← mulCoeffMatrix_map, oneKronecker_map, o]⟩, by rw [← mulCoeffMatrix_map, oneKronecker_map]⟩
  · rintro _ ⟨_, ⟨_, -, ⟨x, a, rfl⟩, rfl⟩, rfl⟩
    refine ⟨((c.pm _ x.1 ⊗ₖ 1) ⊗ₖ 1) ⊗ₖ 1, ⟨x⁻¹, inv_mem a, ?_⟩, ?_⟩
    · change ((c.pm K x⁻¹⁻¹.1 ⊗ₖ 1) ⊗ₖ 1) ⊗ₖ 1 = _
      simp only [inv_inv, pm, matrixOfMap_kronecker_one, MumfordTateTateForms.N.map_functionMatrix]
    · simp only [pm, matrixOfMap_kronecker_one, MumfordTateTateForms.N.map_functionMatrix]
theorem int_X {k V ν ν' : Type} [CommRing k] [Fintype ν] [DecidableEq ν] [Fintype ν'] [DecidableEq ν'] {ψ : PolynomialModuleStructure V k ν} {ψ' : PolynomialModuleStructure V k ν'} {i : Matrix ν' ν k}
    (h : ∀ u, i * ψ (.X u) = ψ' (.X u) * i) (p) : i * ψ p = ψ' p * i := by
  induction p using MvPolynomial.induction_on with
  | C r => simp [algHom_C, Algebra.algebraMap_eq_smul_one]
  | add p q a a' => rw [map_add, map_add, Matrix.mul_add, Matrix.add_mul, a, a']
  | mul_X p u a => rw [map_mul, map_mul, ← Matrix.mul_assoc, a, Matrix.mul_assoc, h, Matrix.mul_assoc]
theorem amplifiedModule_eq_kronecker {k V ν μ : Type} [CommRing k] [Fintype V] [DecidableEq V] [Fintype ν] [DecidableEq ν] [Fintype μ] [DecidableEq μ] (ψ : PolynomialModuleStructure V k ν) (p) : T0 μ ψ p = oneKronecker μ (ψ p) := by
  ext; simp [T0_apply, one_apply]
variable (c) in
abbrev Dat := Bool × (ℕ → MvPolynomial c.V (𝓞 K)) × ∀ j, c.β.ι j → 𝓞 K
def lc {O V β : Type} [CommRing O] [Fintype β] [DecidableEq β] (p : MvPolynomial V O) (r : β → O) (t : β → Matrix β β (MvPolynomial V O)) : Matrix β β (MvPolynomial V O) :=
  p • 1 + ∑ i, r i • t i
theorem lc_map {O L V β : Type} [CommRing O] [CommRing L] [Fintype β] [DecidableEq β] (f : O →+* L) (p : MvPolynomial V O) (r : β → O) (t) :
    (lc p r t).map (MvPolynomial.map f) = p.map f • 1 + ∑ i, f (r i) • (t i).map (MvPolynomial.map f) := by
  ext1; simp [lc, Matrix.sum_apply, one_apply, smul_eq_C_mul, apply_ite (MvPolynomial.map f)]
theorem lc_add {O V β : Type} [CommRing O] [Fintype β] [DecidableEq β] (m : ℕ) (p : MvPolynomial V O) (r : β → O) (t) : lc ((m : MvPolynomial V O) + p) r t = m • 1 + lc p r t := by
  rw [lc, lc, add_smul, Nat.cast_smul_eq_nsmul, add_assoc]
theorem lc_mem {O V β : Type} [CommRing O] [Fintype β] [DecidableEq β] (p : MvPolynomial V O) (r : β → O) (t) :
    lc p r t ∈ Submodule.span (MvPolynomial V O) (insert 1 (Set.range t)) := add_mem (Submodule.smul_mem _ _ (Submodule.subset_span (.inl rfl)))
  (sum_mem fun i _ => Submodule.smul_of_tower_mem _ _ (Submodule.subset_span (.inr ⟨i, rfl⟩)))
def Dat.θ (d : Dat c) : PM (fun _ => 𝓞 K) c.V c.β c.β := fun j => lc (d.2.1 j) (d.2.2 j) fun i => ai c j (some i)
section
variable {R : ℕ → Type} [∀ j, CommRing (R j)] (ρ : ∀ j, 𝓞 K →+* R j) (d : Dat c)
abbrev Dat.θ' : PM R c.V c.β c.β := fun j => (d.θ j).map (MvPolynomial.map (ρ j))
theorem Dat.eq (j) : d.θ' ρ j = (d.2.1 j).map (ρ j) • 1 + ∑ i, ρ j (d.2.2 j i) • (ai c j (some i)).map (MvPolynomial.map (ρ j)) := lc_map _ _ _ _
theorem at_map (b) (θ : PM (fun _ => 𝓞 K) c.V κ ι) : (fun j => (aM (cutOrCyclicModuleFamily _ e b) θ j).map (ρ j)) = aM (cutOrCyclicModuleFamily R e b) fun j => (θ j).map (MvPolynomial.map (ρ j)) :=
  funext fun j => Matrix.ext fun _ _ => congrFun₂ (cutOrCyclicModule_map (ρ j) b _) _ _
theorem Dat.map (ι : ExponentialSizeIndexSets c.b) : (fun j => (aM (cutOrCyclicModuleFamily _ e d.1) (oneKroneckerPolynomialMatrix ι d.θ) j).map (ρ j)) = aM (cutOrCyclicModuleFamily R e d.1) (oneKroneckerPolynomialMatrix ι (d.θ' ρ)) :=
  (at_map ρ _ _).trans (congrArg _ (funext fun _ => oneKronecker_map _ _))
end
abbrev ρK (K : IntermediateField ℚ ℂ) (_ : ℕ) : 𝓞 K →+* K := algebraMap _ _
def Dat.Low (e : BoxSides c.b c.V) (d : Dat c) : Prop := ∃ C : ℕ, ∀ᶠ j in c.UU, HasEntriesOfHouseLe (C * c.b.H₀ j ^ 2) (aM (cutOrCyclicModuleFamily _ e d.1) d.θ j)
def Dat.IsAdmissibleLowDatum (e : BoxSides c.b c.V) (d : Dat c) : Prop := d.Low e ∧ c.S.AsymptoticMatrixCondition (aM (cutOrCyclicModuleFamily _ e d.1) (d.θ' (ρK K)))
abbrev Dat.m (d : Dat c) (ι : ExponentialSizeIndexSets c.b) (e : BoxSides c.b c.V) := aM (cutOrCyclicModuleFamily _ e d.1) (oneKroneckerPolynomialMatrix ι (d.θ' (ρK K)))
theorem card_le (ι : ExponentialSizeIndexSets c.b) : ∃ C : ℕ, ∀ᶠ j in c.UU, (card (ι.ι j) : ℝ) ≤ Real.exp (C * c.b.H₀ j ^ 2) := ι.small.elim fun B h =>
  ⟨⌈B⌉₊, h.mono fun j h => (Real.log_le_iff_le_exp (ι.pos j)).1 (h.trans (by
    have := c.b.ge j; exact mul_le_mul (Nat.le_ceil _) (by nlinarith) (by linarith) (Nat.cast_nonneg _)))⟩
theorem exp_add {a a' h : ℝ} (p : 0 ≤ a) (p' : 0 ≤ a') (o : 1 ≤ h) : Real.exp (a * h) + Real.exp (a' * h) ≤ Real.exp ((a + a' + 1) * h) := by
  have := Real.one_le_exp (mul_nonneg p (zero_le_one.trans o))
  have := Real.one_le_exp (mul_nonneg p' (zero_le_one.trans o))
  have : 2 ≤ Real.exp h := by linarith [Real.add_one_le_exp h]
  rw [add_mul, add_mul, one_mul, Real.exp_add, Real.exp_add]
  nlinarith [mul_le_mul_of_nonneg_left this (by positivity : 0 ≤ Real.exp (a * h) * Real.exp (a' * h))]
theorem at_add {k V α ν : Type} [CommRing k] [Fintype V] [DecidableEq V] [Fintype α] [DecidableEq α] [Fintype ν] [DecidableEq ν] (ψ : PolynomialModuleStructure V k ν) (m : ℕ) (θ : Matrix α α (MvPolynomial V k)) :
    atM ψ (m • 1 + θ) = m • 1 + atM ψ θ := ((atL ψ).map_add _ _).trans (congrArg (· + _) ((map_nsmul (atL ψ) _ _).trans (congrArg _ (atM_one ψ))))
theorem Dat.ok {d : Dat c} (h : d.Low e) : ∃ (m : ℕ → ℕ) (d' : Dat c), d'.IsAdmissibleLowDatum e ∧ ∀ j, d'.m ι e j = m j • 1 + d.m ι e j := by
  choose m l r using fun j => rank_line 1 (aM (cutOrCyclicModuleFamily _ e d.1) (d.θ' (ρK K)) j)
  obtain ⟨⟨C, h⟩, C', h'⟩ := And.intro h (card_le (c.β.mul e.ix))
  have z : ∀ j, Dat.θ (d.1, fun j => (m j : MvPolynomial c.V (𝓞 K)) + d.2.1 j, d.2.2) j = m j • 1 + d.θ j := fun j => lc_add _ _ _ _
  have z' : ∀ j, Dat.θ' (ρK K) (d.1, fun j => (m j : MvPolynomial c.V (𝓞 K)) + d.2.1 j, d.2.2) j = m j • 1 + d.θ' (ρK K) j := fun j => by
    rw [Dat.eq, Dat.eq, map_add, map_natCast, add_smul, Nat.cast_smul_eq_nsmul, add_assoc]
  refine ⟨m, (d.1, fun j => (m j : MvPolynomial c.V (𝓞 K)) + d.2.1 j, d.2.2), ⟨⟨C' + C + 1, (h.and h').mono fun j ⟨h, h'⟩ y x σ => ?_⟩, UltrafilterModuleSystem.AsymptoticMatrixCondition.one.of_rk (.of_forall fun j => Nat.cast_le.2 ?_)⟩, fun j => ?_⟩
  · rw [aM, z, at_add, Matrix.add_apply]; push_cast
    refine le_trans ?_ ((add_le_add ((Nat.cast_le.2 (l j)).trans h') (h y x σ)).trans (exp_add C'.cast_nonneg C.cast_nonneg (one_le_pow₀ (c.b.ge j))))
    refine (congrArg norm (map_add (σ.comp (algebraMap _ _)) _ _)).trans_le ((norm_add_le _ _).trans (add_le_add ?_ le_rfl))
    rw [Matrix.smul_apply, one_apply]; split_ifs <;> simp
  · rw [aM, z', at_add]; exact r j
  · rw [Dat.m, aM, oneKroneckerPolynomialMatrix, z', oneKronecker, kronecker_add, kronecker_smul, one_kronecker_one, at_add]
theorem θK (d : Dat c) : ∀ᶠ j in c.UU, d.θ' (ρK K) j = lc (oK c (d.2.1 j)) (fun i => ρK K j (d.2.2 j i)) fun i => c.cov.a j (some i) := (integralCoordinate_map_eq_and_height c).mono fun j z =>
  (lc_map _ _ _ _).trans (congrArg (lc _ _) (funext fun i => (z (some i)).1))
theorem det_ne (j x) : (c.cov.a j (some x)).det ≠ 0 := fun z => by
  obtain ⟨u, n, z⟩ := exists_mulVec_eq_zero_iff.2 z
  obtain ⟨_, G⟩ := c.ex_good
  obtain ⟨_, h, -⟩ := G.2 j
  have f : c.cov.fr j x ≠ 0 := fun o => one_ne_zero (α := MvPolynomial c.V K) ((Pi.single_eq_same (M := fun _ => MvPolynomial c.V K) x 1).symm.trans (congrFun (ind' c j (Pi.single x 1) (by
    rw [Finset.sum_eq_single x (fun i _ n => by rw [Pi.single_eq_of_ne n, map_zero, zero_mul]) (by simp), o, mul_zero])) x))
  refine n (ind' c j u ((mul_eq_zero_iff_left (mul_ne_zero h f)).1 ?_))
  have : ∀ i, c.cov.h j * c.cov.fr j x * c.cov.fr j i = _ := c.cov.a_eq j (some x)
  rw [Finset.mul_sum, Finset.sum_congr rfl fun i _ => ((mul_left_comm _ _ _).trans (congrArg _ (this i))).trans (Finset.mul_sum _ _ _), Finset.sum_comm]
  refine Finset.sum_eq_zero fun i _ => Eq.trans (b := c.cov.y j ((c.cov.a j (some x) *ᵥ u) i) * c.cov.fr j i) ?_ (by rw [z, Pi.zero_apply, map_zero, zero_mul])
  rw [mulVec, dotProduct, map_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => by rw [map_mul]; ring
theorem sizeBound_of_sq_baseHeight {C : ℕ} {j} (H) {α β : Type} {t : Matrix α β (𝓞 K)} (h : HasEntriesOfHouseLe (C * c.b.H₀ j ^ 2) t) : HasEntriesOfHouseLe (C * c.hb H j) t := fun y x σ =>
  (h y x σ).trans (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (le_max_left _ _) C.cast_nonneg))

end TranscendenceDegreeOne.E.Lf
