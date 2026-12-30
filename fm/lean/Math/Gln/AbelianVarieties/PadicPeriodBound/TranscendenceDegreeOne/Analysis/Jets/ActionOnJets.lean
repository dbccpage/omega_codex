import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Analysis.Jets.TwistedProducts
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.LinearAlgebra.MonomialMoves.FramesAndShears

open Filter Topology Matrix Fintype NumberField
open scoped NNReal Kronecker
noncomputable section
namespace TranscendenceDegreeOne.E
open AbcFoundations HCone HeightLimitLattices HeightLimitLattices.Gr HeightLimitLattices.WF FiniteLengthSystem PeriodBoundConeSystems JetModuleSystems Classical
open PeriodBoundJetGap (Fld)
open MumfordTateTateForms.N (Up Lo mx Tri)
open JetModuleSystems.S MumfordTateTateForms.LG MumfordTateTateForms.LG.Raw
open UltrafilterModuleSystem
variable {K₀ : IntermediateField ℚ ℂ} {n g : ℕ} {Φ : Raw K₀ n g} {K : IntermediateField ℚ ℂ} [NumberField K] {A : Arith} {l k δ : ℕ} {Ax : Type} [Fintype Ax]
  [DecidableEq Ax] {c : Cx A Φ K l k δ Ax} {ι κ ν μ : ExponentialSizeIndexSets c.b}
namespace Cx
variable {z : Φ.T} {o : BoxSides c.b (Fin n)} {m : ℕ → ℕ} {et r : ℕ → ℝ} {v : Win c.F} (E : ScalePairCondition (c := c) et r)
theorem kron_map {ι κ ν R R' : Type} [DecidableEq ν] [CommRing R] [CommRing R'] (f : R →+* R') (θ : Matrix κ ι R) :
    (θ ⊗ₖ (1 : Matrix ν ν R)).map f = θ.map f ⊗ₖ (1 : Matrix ν ν R') := by ext; simp [one_apply, apply_ite f]
theorem map_one_kronecker_single {ι ν R R' : Type} [DecidableEq ι] [DecidableEq ν] [CommRing R] [CommRing R'] (f : R →+* R') (p q : ν) :
    ((1 : Matrix ι ι R) ⊗ₖ single p q (1 : R)).map f = (1 : Matrix ι ι R') ⊗ₖ single p q (1 : R') := by ext; simp [one_apply, single_apply, apply_ite f]
theorem off_eq {t t' : ComplexMatrixFamily κ ι} (h : ∀ᶠ j in c.UU, t j = t' j) : Off et r t t' := .of_up (h.mono fun j a => by simpa [a] using MumfordTateTateForms.N.Rel.of_rank (0 : Matrix (κ.ι j) (ι.ι j) ℂ) 1 (-r j))
theorem act_congr {t t' : ComplexMatrixFamily κ ι} (a : Tame et t) (h : ∀ᶠ j in c.UU, t j = t' j) : E.act t = E.act t' := (E.act_off _ _ a (off_eq h)).2.symm
theorem rename_one_eq_self (x : c.S.X ι) : c.S.ren 1 x = x := (moduleSystemLawsStatement_holds _ _ _ c.S).rename_one₂ _ (.of_forall fun _ => rfl) x
theorem act_one_kronecker_of_tame {s : ComplexMatrixFamily ν ν} (a : Tame (ι := ι.mul ν) (κ := ι.mul ν) et fun j => (1 : Matrix (ι.ι j) (ι.ι j) ℂ) ⊗ₖ s j) (x : c.S.X ι) :
    E.act (ι := ι.mul ν) (κ := ι.mul ν) (fun j => (1 : Matrix (ι.ι j) (ι.ι j) ℂ) ⊗ₖ s j) (E.red (c.S.cp 1 x)) = E.red (c.S.cp 1 x) := by
  have i := into_one (S := c.S) 1 (UltrafilterModuleSystem.AsymptoticMatrixCondition.one (ι := ι)) x
  rw [(moduleSystemLawsStatement_holds _ _ _ c.S).op_one, rename_one_eq_self] at i
  refine (congrArg _ (E.rename_one₂ _).symm).trans (E.alg _ _ _ 1 _ (i.tn (ν := ν) (ν' := ν) 1 1) le_rfl a (.of_forall fun j => ?_))
  induction s j using Matrix.induction_on' with
  | h_zero => exact kronecker_zero (1 : Matrix (ι.ι j) (ι.ι j) ℂ) ▸ zero_mem _
  | h_add p q a b => exact kronecker_add (1 : Matrix (ι.ι j) (ι.ι j) ℂ) p q ▸ add_mem a b
  | h_std_basis p q a =>
    rw [show single p q a = a • single p q (1 : ℂ) by simp, kronecker_smul]
    refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨(1 : Matrix (ι.ι j) (ι.ι j) K) ⊗ₖ single p q 1, ⟨rfl, fun q' q'' => ?_⟩, (map_one_kronecker_single _ p q).symm⟩)
    have : (of fun a' a => ((1 : Matrix (ι.ι j) (ι.ι j) K) ⊗ₖ single p q (1 : K)) (a', q') (a, q'')) = single p q (1 : K) q' q'' • (1 : Matrix (ι.ι j) (ι.ι j) K) :=
      Matrix.ext fun _ _ => mul_comm _ _
    refine (congrArg (· ∈ Submodule.span K _) this).mpr (Submodule.smul_mem _ _ (Submodule.subset_span ?_))
    exact Prod.ext (inv_mul_cancel _) rfl
theorem pieces_copy_one (x : c.S.X ι) : c.S.IsDirectSumOfPieces (c.S.cp (ν := ν) 1 x) fun _ => x := by simpa only [show ∀ q : ∀ j, ν.ι j, c.S.ren (fun j => (1 : Rg CoverAuxTypeFamily ν) j (q j)) x = x from fun _ => rename_one_eq_self x] using (piecesStatement_holds _ _ _ c.S).cp (ν := ν) 1 x
theorem eq_of_same_pieces {x x' : c.S.X (ι.mul ν)} {y} (h : c.S.IsDirectSumOfPieces x y) (h' : c.S.IsDirectSumOfPieces x' y) : x = x' :=
  dist_le_zero.1 (((piecesStatement_holds _ _ _ c.S).le _ _ _ _ 0 h h').1 (.of_forall fun _ => (dist_self _).le))
theorem ind_op {w : c.S.X ι} {τ : Mat (fun _ => K) (ι.mul ν) (ι.mul ν)} {τ' : Mat (fun _ => K) ((c.Fx.mul ι).mul ν) ((c.Fx.mul ι).mul ν)} (q : c.S.AsymptoticMatrixCondition τ) (q' : c.S.AsymptoticMatrixCondition τ')
    (e : ∀ᶠ j in c.UU, ∀ y x, τ' j y x = if y.1.1 = x.1.1 then τ j (y.1.2, y.2) (x.1.2, x.2) else 0) (f : c.S.op τ (c.S.cp 1 w) = c.S.cp 1 w) :
    c.S.op τ' (c.S.cp 1 (ind c.S w)) = c.S.cp 1 (ind c.S w) := by
  have s : c.S.AsymptoticMatrixCondition (ι := ι.mul c.Fx) (κ := c.Fx.mul ι) fun _ => mx _ Prod.swap := UltrafilterModuleSystem.AsymptoticMatrixCondition.equiv (ι := ι.mul c.Fx) (κ := c.Fx.mul ι) fun _ => Equiv.prodComm ..
  have o : ∀ {ν : ExponentialSizeIndexSets c.b} (ρ : Rg CoverAuxTypeFamily ν), ∀ᶠ j in c.UU, ∀ q' q, (1 : Matrix (ν.ι j) (ν.ι j) K) q' q ≠ 0 → ρ j q' = ρ j q := fun ρ => .of_forall fun j q' q h =>
    congrArg _ (by_contra fun n => h (one_apply_ne n))
  have k := (moduleSystemLawsStatement_holds _ _ _ c.S).quasiIso_kronecker _ _ s (UltrafilterModuleSystem.AsymptoticMatrixCondition.one (ι := ν))
  have p := k.mul (quasiIso_swap₂ (ι := ι) (ν := ν) (μ := c.Fx))
  have t := (moduleSystemLawsStatement_holds _ _ _ c.S).quasiIso_kronecker _ _ q (UltrafilterModuleSystem.AsymptoticMatrixCondition.one (ι := c.Fx))
  rw [ind, ← (moduleSystemLawsStatement_holds _ _ _ c.S).copies_operator_compat 1 1 _ _ s UltrafilterModuleSystem.AsymptoticMatrixCondition.one (o 1), ← eq_of_same_pieces ((piecesStatement_holds _ _ _ c.S).swap _ _ _ (pieces_copy_one w)) (pieces_copy_one _)]
  change c.S.op _ (c.S.op _ (c.S.op (swM _ ι ν c.Fx) _)) = c.S.op _ (c.S.op (swM _ ι ν c.Fx) _)
  rw [← (moduleSystemLawsStatement_holds _ _ _ c.S).op_mul _ _ k quasiIso_swap₂, ← (moduleSystemLawsStatement_holds _ _ _ c.S).op_mul _ _ q' p, (moduleSystemLawsStatement_holds _ _ _ c.S).op_nr _ _ (p.mul t) (UltrafilterModuleSystem.AreNearMatrices.of_eq (e.mono fun j e => ?_)), (moduleSystemLawsStatement_holds _ _ _ c.S).op_mul _ _ p t,
    (moduleSystemLawsStatement_holds _ _ _ c.S).copies_operator_compat _ _ _ _ q UltrafilterModuleSystem.AsymptoticMatrixCondition.one (o _), f]
  rw [swM, ← MumfordTateTateForms.N.functionMatrix_id (ι := ν.ι j), MumfordTateTateForms.N.functionMatrix_kronecker, MumfordTateTateForms.N.functionMatrix_mul_functionMatrix, MumfordTateTateForms.N.mul_functionMatrix]
  refine (MumfordTateTateForms.N.indexMatrix_equiv_mul_eq_submatrix (((Equiv.prodComm ..).trans (Equiv.prodAssoc ..).symm)) _).trans (Matrix.ext fun y x => ?_)
  simp [e, one_apply]
def jA (G : Type) [Fintype G] [DecidableEq G] (e : Fin n → ℕ) (S : Type) [CommRing S] : PS n S →ₐ[S] Matrix (G × ExponentBox₅ e) (G × ExponentBox₅ e) S where
  toRingHom := (blockMatrixHom (jH e) G).comp (Matrix.scalar G)
  commutes' r := by
    change via (jH (S := S) e) (diagonal fun _ : G => (MvPowerSeries.C r : PS n S)) = _
    rw [← smul_one_eq_diagonal, via_smul, jetHom_C, kronecker_smul, one_kronecker_one, Algebra.algebraMap_eq_smul_one]
theorem blockJetMatrix_apply {G S : Type} [Fintype G] [DecidableEq G] [CommRing S] (e : Fin n → ℕ) (F : PS n S) (y x) : jA G e S F y x = if y.1 = x.1 then jm e F y.2 x.2 else 0 := by
  change via (jH (S := S) e) (diagonal fun _ : G => F) y x = _
  by_cases h : y.1 = x.1 <;> simp [via, diagonal_apply, h, jH, jm]
theorem jet_mem_span_map_algebraMap {G : Type} [Fintype G] [DecidableEq G] (e : Fin n → ℕ) (F : PS n ℂ) :
    jA G e ℂ F ∈ Submodule.span ℂ {s | ∃ a ∈ (jA G e K).range, s = a.map (algebraMap K ℂ)} := by
  have : jA G e ℂ F = ∑ x : ExponentBox₅ e, MvPowerSeries.coeff (mon x) F • (jA G e K (.monomial (mon x) 1)).map (algebraMap K ℂ) := by
    ext y x
    simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.map_apply, blockJetMatrix_apply]
    split_ifs
    · rw [jm, mul_comm, cut_ser e]
      exact Finset.sum_congr rfl fun a _ => by rw [jm, ← MvPowerSeries.coeff_map, map_mul (MvPowerSeries.map _), MvPowerSeries.map_monomial, MvPowerSeries.map_monomial, map_one (algebraMap K ℂ), smul_eq_mul, mul_comm, mul_comm (MvPowerSeries.monomial _ _)]
    · simp
  exact this ▸ sum_mem fun x _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, ⟨_, rfl⟩, rfl⟩)
theorem unit_sub {G : Type} [Fintype G] [DecidableEq G] (𝒜 : Subalgebra K (Matrix G G K)) (x : 𝒜) (u : IsUnit x.1) : ∃ y, x * y = 1 :=
  LinearMap.injective_iff_surjective (f := LinearMap.mulLeft K x).1 (fun _ _ h => Subtype.ext (u.mul_left_cancel (congrArg Subtype.val h))) 1
theorem ex_quot {G R : Type} [Fintype G] [DecidableEq G] [CommRing R] [Algebra K R] (ψ : R →ₐ[K] Matrix G G K) :
    ∃ (𝔞 : Type) (_ : CommRing 𝔞) (f : R →+* 𝔞) (ρ : 𝔞 →+* Matrix G G K), (∀ x, ρ (f x) = ψ x) ∧ ∀ x, IsUnit (ψ x) → IsUnit (f x) :=
  ⟨_, _, Ideal.Quotient.mk (RingHom.ker ψ.toRingHom), RingHom.kerLift ψ.toRingHom, fun _ => rfl, fun x u => by
    obtain ⟨⟨_, y, rfl⟩, e⟩ := unit_sub ψ.range ⟨_, x, rfl⟩ u
    exact .of_mul_eq_one (Ideal.Quotient.mk _ y) (RingHom.kerLift_injective ψ.toRingHom (by rw [map_mul, map_one]; exact congrArg Subtype.val e))⟩
theorem via_left {ι G S S' : Type} [Fintype ι] [DecidableEq ι] [Fintype G] [DecidableEq G] [CommRing S] [CommRing S'] (ρ : S' →+* Matrix G G S) {t : Matrix ι ι S'}
    (u : IsUnit t) : ∃ φ : Matrix (ι × G) (ι × G) S, φ * via ρ t = 1 := (u.map (blockMatrixHom ρ ι)).exists_left_inv
theorem tens_unit {J : ℕ} [NeZero J] {C S : Type} [CommRing S] (t : (Mx g S)ˣ) (u : Sˣ) : IsUnit (tens t.1 u.1 : Aff (LetterRow g δ × Fin J) C S) :=
  isUnit_iff_exists.2 ⟨tens t⁻¹.1 u⁻¹.1, by rw [← tens_mul, ← tens_mul, Units.mul_inv, Units.mul_inv, Units.inv_mul, Units.inv_mul, tens_one]; exact ⟨rfl, rfl⟩⟩
variable {w : c.S.X (P v)}
theorem I_mem (c : Cx A Φ K l k δ Ax) : Complex.I ∈ (algebraMap K ℂ).range := ⟨⟨_, pow_mem c.std.2.2.2.1 (4 * l)⟩, by
  have : (l : ℂ) ≠ 0 := Nat.cast_ne_zero.2 c.std.1.ne_zero
  change Complex.exp _ ^ _ = _
  rw [← Complex.exp_nat_mul]; refine Eq.trans (congrArg _ ?_) Complex.exp_pi_div_two_mul_I; push_cast; field_simp; ring⟩
theorem act_Ω {Ω : Mx g (PS n ℂ)} {u : PS n ℂ} (U : IsUnit Ω) (U' : IsUnit u) {t} (e : t = shM (ι := FrameProductIndex v) (κ := FrameProductIndex v) o fun j _ => c.pm _ (1 : c.AffineMapsAtLevel j) ⊗ₖ tq v j (tens Ω u)) (a : Tame et t)
    (h : ∀ (o : c.CommutativeCoefficients₂ fun _ => K) (t : ∀ j, (Mx g (o.𝔞 j))ˣ × (o.𝔞 j)ˣ), c.S.op (o.on (M := P v) fun j => tq v j (tens (t j).1.1 (t j).2.1)) (c.S.cp 1 w) = c.S.cp 1 w) :
    E.act t (E.red (c.S.cp 1 (ind c.S w))) = E.red (c.S.cp 1 (ind c.S w)) := by
  let V := Option (Fin (g + g) × Fin (g + g))
  let X : Mx g (MvPolynomial V K) := fun a a' => .X (some (a, a'))
  let ev : MvPolynomial V ℂ →ₐ[ℂ] PS n ℂ := MvPolynomial.aeval fun x => x.elim u fun x => Ω x.1 x.2
  let φ := ev.toRingHom.comp (MvPolynomial.map (algebraMap K ℂ))
  have x₀ : ∀ x, φ (.X x) = x.elim u fun x => Ω x.1 x.2 := fun x => (congrArg ev (MvPolynomial.map_X _ _)).trans (MvPolynomial.aeval_X _ _)
  have x₁ : X.map φ = Ω := Matrix.ext fun _ _ => x₀ _
  have x₂ : φ (.X none) = u := x₀ _
  let θ : Mat (fun _ => MvPolynomial V K) (FrameProductIndex v) (FrameProductIndex v) := fun j => c.pm _ (1 : c.AffineMapsAtLevel j) ⊗ₖ tq v j (tens X (.X none))
  have m : ∀ j {R : Type} [CommRing R] (f : MvPolynomial V K →+* R) y x, f (θ j y x) = (c.pm R (1 : c.AffineMapsAtLevel j) ⊗ₖ tq v j (tens (X.map f) (f (.X none)))) y x :=
    fun j R _ f y x => by rw [← tens_map, ← affineActionMatrix_map, ← permutationMatrix_map f]; exact map_mul f _ _
  have e' : ∀ j, t j = atM ((jA _ (o.e j) ℂ).comp ev) ((θ j).map (MvPolynomial.map (algebraMap K ℂ))) := fun j => Matrix.ext fun y x => by
    rw [e, shM, ← x₁, ← x₂, ← m]; exact (blockJetMatrix_apply _ _ _ _).symm
  obtain ⟨ψ, τ, τ', d, k, ⟨q, b⟩, -⟩ := E.near c.I_mem (ν := c.Gx.mul o.ix) (V := fun _ => V) (fun j => (jA _ (o.e j) ℂ).comp ev) θ θ (fun _ => X.det * .X none)
    (.of_forall fun j => ⟨⟨_, by rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩; exact ((Commute.all x y).map _).eq, fun _ => jet_mem_span_map_algebraMap _ _⟩, IsUnit.map (jA _ _ ℂ) (x := φ _) (by
      rw [map_mul, RingHom.map_det, RingHom.mapMatrix_apply, x₁, x₂]; exact ((isUnit_iff_isUnit_det _).1 U).mul U'), e' j, e' j⟩) a a
  choose 𝔞 _ f ρ e₁ e₂ using fun j => ex_quot (ψ j)
  let T := fun j => (PeriodBoundGradedLattices.unitOrOne₂ (X.map (f j)), PeriodBoundGradedLattices.unitOrOne₂ (f j (.X none)))
  refine (b _).trans (congrArg _ (ind_op (UltrafilterModuleSystem.AsymptoticMatrixCondition.left (.refl _) (.of_forall fun j => via_left (ρ j) (isUnit_affineActionMatrix (tens_unit (T j).1 (T j).2))))
    q (d.mono fun j d y x => ?_) (h ⟨c.Gx.mul o.ix, 𝔞, ρ⟩ T)))
  have d := IsUnit.mul_iff.1 (map_mul (f j) _ _ ▸ e₂ j _ d)
  rw [(k j).1, coe_toUnit_of_isUnit d.2, coe_toUnit_of_isUnit ((isUnit_iff_isUnit_det _).2 (RingHom.map_det (f j) X ▸ d.1)), atM, ← e₁, m, pm_one, kroneckerMap_apply, one_apply]
  split_ifs
  · rw [one_mul]; rfl
  · rw [zero_mul, map_zero]; rfl
theorem act_θ {t} (e : t = shM (ι := FrameProductIndex v) (κ := FrameProductIndex v) o fun j σ => c.pm _ (θ j σ) ⊗ₖ tq v j (.lin 1)) (a : Tame et t) {x : c.S.X (FrameProductIndex v)}
    (h : ∀ σ : ∀ j, c.Gx.ι j, o₁ c.S (ι := c.Fx) (κ := c.Fx) (P v) (fun j => c.pm K (θ j (σ j))) x = x) : E.act t (E.red (c.S.cp 1 x)) = E.red (c.S.cp 1 x) := by
  obtain ⟨q, b⟩ := E.act_red (θ := blockDiagonalFamily (ι := FrameProductIndex v) (κ := FrameProductIndex v) (ν := c.Gx.mul o.ix) fun j q => c.pm K (θ j q.1) ⊗ₖ 1) a (off_eq (.of_forall fun j => Matrix.ext fun y x => by
    rw [e, shM, map_one, affineActionMatrix_one, ← permutationMatrix_map (MvPowerSeries.C.comp (algebraMap K ℂ)), ← kron_map, map_apply, RingHom.comp_apply, show jm _ _ = _ from jetHom_C _ _,
      Matrix.smul_apply, one_apply, map_apply, blockDiagonalFamily, blockDiagonal_apply, apply_ite (algebraMap K ℂ), map_zero, smul_ite, _root_.smul_zero, smul_eq_mul, mul_one, ← ite_and]
    exact if_congr Prod.ext_iff.symm rfl rfl))
  refine (b _).trans (congrArg _ (eq_of_same_pieces ?_ (pieces_copy_one x)))
  exact ((piecesStatement_holds _ _ _ c.S).congr _ _ _ ((piecesStatement_holds _ _ _ c.S).op (ι := FrameProductIndex v) (κ := FrameProductIndex v) (ν := c.Gx.mul o.ix) _ _ _ (pieces_copy_one x) q)).2 (.of_forall fun q => h fun j => (q j).1)
end Cx

end TranscendenceDegreeOne.E
