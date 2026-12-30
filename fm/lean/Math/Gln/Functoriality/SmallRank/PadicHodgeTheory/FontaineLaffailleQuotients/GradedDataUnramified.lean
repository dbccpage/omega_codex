import Gln.Functoriality.SmallRank.PadicHodgeTheory.FontaineLaffailleRankTwo.PeriodMatrixCongruences
import Gln.ForMathlib.Compatibility.MemLp
import Gln.Functoriality.SmallRank.PadicHodgeTheory.FontaineLaffailleRankTwo.UnramifiedGradedModules
import Gln.Functoriality.SmallRank.PadicHodgeTheory.FontaineLaffailleQuotients.FilteredComplement
import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalGlobalTorsion.Statements
import Gln.Functoriality.SmallRank.PadicHodgeTheory.FontaineLaffailleRankTwo.FrobeniusDegreeKernel
import Gln.Functoriality.SmallRank.PadicHodgeTheory.FontaineLaffailleQuotients.Subquotients
import Gln.Functoriality.SmallRank.PadicHodgeTheory.FontaineLaffailleQuotients.LocalTheorem
import Gln.Functoriality.SmallRank.PadicHodgeTheory.FontaineLaffailleQuotients.TraceCriterion
import Gln.Functoriality.SmallRank.PadicHodgeTheory.AinfModules.Spanning
import Gln.Functoriality.SmallRank.PadicHodgeTheory.FontaineLaffailleQuotients.LatticeSubmoduleEnlargement
import Gln.Functoriality.SmallRank.PadicHodgeTheory.FontaineLaffailleQuotients.FiniteFieldQuotient
import Gln.Functoriality.SmallRank.PadicHodgeTheory.FontaineLaffailleQuotients.DualNumbers
section
open Matrix PadicHodge TameTaylorWilesSystems TameTaylorWilesSystems.AinfFrobeniusEquations TotallyRealModularity.FontaineLaffaille TotallyRealModularity.FontaineLaffaille.g
open scoped Kronecker
noncomputable section
namespace LocalGlobalTorsion.U.GradedBasisChange
variable {p : ℕ} [Fact p.Prime] {f : ℕ} [NeZero f] {A : Type} [CommRing A] [Algebra ℤ_[p] A] {N h : ℕ}

omit [Fact p.Prime] in
theorem det_phi {B : Type} [CommRing B] {μ : Fin N → ℕ} {U : Matrix (Fin N) (Fin N) B} (fU : Fil μ μ U) :
    (weightScaledMatrix p μ μ U).det = U.det := by
  rw [det_apply', det_apply']
  refine Finset.sum_congr rfl fun σ _ => ?_
  congr 1
  by_cases c : ∃ i, μ (σ i) < μ i
  · obtain ⟨i, hi⟩ := c
    rw [Finset.prod_eq_zero (f := fun i => weightScaledMatrix p μ μ U (σ i) i) (Finset.mem_univ i) (by simp [weightScaledMatrix, fU _ _ hi]),
      Finset.prod_eq_zero (f := fun i => U (σ i) i) (Finset.mem_univ i) (fU _ _ hi)]
  · push Not at c
    have s : ∑ j, μ j = ∑ j, μ (σ j) := (Equiv.sum_comp σ μ).symm
    have q := (Finset.sum_eq_sum_iff_of_le fun j _ => c j).1 s
    refine Finset.prod_congr rfl fun i _ => ?_
    simp [weightScaledMatrix, q i (Finset.mem_univ _)]

theorem ex_U (hA : IsFiniteLocalPadicAlgebra p A) (h0 : (p : A) = 0) (hp : 4 * h + 7 ≤ p) {d : Γ p → ZMod f}
    {ε : ZMod f → AinfWithCoefficients p A} (P : Per d ε) {gr : Fin N → ZMod f} {X : GL (Fin N) A} {μ W Y}
    (F : IsFontaineLaffaille h X μ W Y) (w : GrW d gr W) : ∃ U : ZMod f → Matrix (Fin N) (Fin N) A, ∀ m, Fil μ μ (U m) ∧
      U (m + 1) * X.val = X.val * weightScaledMatrix p μ μ (U m) ∧ PeriodMatrixCongruent Y (Tm ε gr m * Y) (U m) := by
  let e := (Fintype.equivFin (ZMod f × Fin N)).symm
  let c : Matrix (Fin N) (ZMod f × Fin N) A := of fun i x => if x = (gr i, i) then 1 else 0
  have cm : ∀ {B : Type} [CommRing B] (x : A →+* B) (Z : Matrix (ZMod f × Fin N) (ZMod f × Fin N) B) i y,
      ((c.submatrix id e).map x * Z.submatrix e e) i y = Z (gr i, i) (e y) := fun x Z i y => by
    rw [← submatrix_map, submatrix_mul_equiv, submatrix_apply, mul_apply, Finset.sum_eq_single (gr i, i)]
    · simp [c]
    · intro b _ hb; simp [c, hb]
    · simp
  obtain ⟨U, V, fU, hX, hY⟩ := TameTaylorWilesSystems.fontaineLaffailleFullyFaithful_holds p _ _ h A X _ μ _ W _ Y _ (c.submatrix id e) hA h0 hp F (big e P F) fun g => by
    ext1 i y
    have := cm (RingHom.id _) (Sh _ (d g) ⊗ₖ (W g).val) i y
    refine Eq.trans ?_ this.symm
    rw [mul_apply, Finset.sum_eq_single (e y).2]
    · by_cases z : (e y).1 = gr (e y).2
      · by_cases z' : gr i = gr (e y).2 + d g
        · simp [c, Sh, kroneckerMap_apply, Prod.ext_iff, z, z']
        · simp [w g _ _ z', kroneckerMap_apply]
      · by_cases z' : gr i = gr (e y).2 + d g
        · simp [c, Sh, kroneckerMap_apply, Prod.ext_iff, z, z', Ne.symm z]
        · simp [w g _ _ z', kroneckerMap_apply]
    · intro b _ hb; simp [c, Prod.ext_iff, hb.symm]
    · simp
  refine ⟨fun m => U.submatrix id fun j => e.symm (m, j), fun m => ⟨fun i j z => fU _ _ (by simpa using z), ?_,
    V.submatrix id fun j => e.symm (m, j), ?_⟩⟩
  · ext1 i j
    have := congrFun (congrFun hX i) (e.symm (m, j))
    rw [mul_apply, mul_apply, ← Equiv.sum_comp e.symm, Fintype.sum_prod_type, Finset.sum_eq_single (m + 1)] at this
    · simpa [mul_apply, krG, kr, Sh, weightScaledMatrix, kroneckerMap_apply] using this
    · intro b _ hb; simp [krG, kr, Sh, kroneckerMap_apply, hb]
    · simp
  · ext1 i j
    have := congrFun (congrFun hY i) (e.symm (m, j))
    rw [kr, cm, mul_apply] at this
    rw [Tm, diagonal_mul, mul_apply]
    simpa [kroneckerMap_apply] using this

theorem cb (hA : IsFiniteLocalPadicAlgebra p A) (hh : h + 2 ≤ p) {X : GL (Fin N) A} {μ W Y}
    (F : IsFontaineLaffaille (p := p) h X μ W Y) {V : Matrix (Fin N) (Fin N) A} (fV : Fil μ μ V) (uV : IsUnit V.det) :
    ∃ (X' : GL (Fin N) A) (Y' : _), V * X'.val = X.val * weightScaledMatrix p μ μ V ∧ IsFontaineLaffaille (p := p) h X' μ W Y' ∧ PeriodMatrixCongruent Y Y' V := by
  have := hA.1
  have := hA.2
  have u := (isUnit_iff_isUnit_det V).2 uV
  have u' := (isUnit_iff_isUnit_det _).2 (det_phi fV ▸ uV : IsUnit (weightScaledMatrix p μ μ V).det)
  have hX : V * (u.unit⁻¹ * X * u'.unit).val = X.val * weightScaledMatrix p μ μ V := by
    rw [Units.val_mul, Units.val_mul, ← Matrix.mul_assoc, ← Matrix.mul_assoc, u.mul_val_inv, Matrix.one_mul]; rfl
  obtain ⟨ρ, Z, G⟩ := exists_isFontaineLaffaille₂ (p := p) (X := u.unit⁻¹ * X * u'.unit) hh F.le
  obtain ⟨c, R, e1, e2⟩ := fLmor p N N h A X _ μ μ W ρ Y Z V hA hh F G fV hX
  have a : PeriodMatrixCongruent Y (c.map (aR p _) * Z) V := ⟨R, e1⟩
  refine ⟨_, _, hX, ⟨F.le, ?_, a.dv F.inv u, fun g => (G.gal g).imp fun T hT => ?_⟩, a⟩
  · rw [Matrix.map_mul, f_aM, G.phi, Matrix.mul_assoc]
  · rw [Matrix.map_mul, g_aM, ← Matrix.mul_assoc, ← Matrix.map_mul, e2, Matrix.map_mul, Matrix.mul_assoc, hT,
      Matrix.mul_assoc]
end LocalGlobalTorsion.U.GradedBasisChange
end
end
section

open PadicHodge PadicHodge.Z TameTaylorWilesSystems IsLocalRing CharactersWithLocalConditions LocalLiftingRing
open AutomorphyLiftingStatement hiding Pl
open scoped Matrix

noncomputable section
namespace LocalGlobalTorsion.U
open TotallyRealModularity.FontaineLaffaille
variable (p : ℕ) [Fact p.Prime]
def GradedFontaineLaffailleData : Prop := ∀ (f N h : ℕ) [NeZero f] (A : Type) [CommRing A] [Algebra ℤ_[p] A] (d : Γ p → ZMod f)
  (ε : ZMod f → AinfWithCoefficients p A) (gr : Fin N → ZMod f) (X : GL (Fin N) A) μ W Y, IsFiniteLocalPadicAlgebra p A → (p : A) = 0 → 4 * h + 7 ≤ p →
  Per d ε → IsFontaineLaffaille h X μ W Y → GrW d gr W → ∃ γ X' μ' Y', IsGradedFontaineLaffaille h d ε gr γ X' μ' W Y'
def GradedSubquotientFontaineLaffaille : Prop := ∀ (h N f : ℕ) [NeZero f] (E : PadicHodge.PadicCoeffField p) (B : Type) [CommRing B] [Algebra ℤ_[p] B] [Algebra (PadicHodge.OE E) B]
  [IsScalarTower ℤ_[p] (PadicHodge.OE E) B] (ρ : Γ p → GL (Fin N) B) (d : Γ p → ZMod f) (ε : ZMod f → AinfWithCoefficients p B)
  (gr : Fin N → ZMod f), FiniteDimensional ℚ_[p] E → 4 * h + 7 ≤ p → LocalGlobalTorsion.FontaineLaffailleDualNumbers₂.IsFiniteLocalResidueAlgebra E B → Per d ε → GrW d gr ρ →
  LocalGlobalTorsion.FontaineLaffailleDualNumbers₂.IsFontaineLaffailleSubquotient h E (Fin N → B) (LocalGlobalTorsion.FontaineLaffailleDualNumbers₂.colAct ρ) → ∃ γ X μ Y, IsGradedFontaineLaffaille h d ε gr γ X μ ρ Y
end LocalGlobalTorsion.U

namespace LocalGlobalTorsion.T
def CrystallineLiftsWeightsIn (a h : ℕ) (k : Fld) (P : Ideal Zb) (S : Set ℤ) {l : ℕ} [Fact l.Prime] (s : Rep a (Ol l)) : Prop :=
  TameTaylorWilesSystems.Box a h k P s ∧ ∃ M, PadicHodge.D.dR a l k P s M ∧ ∀ j, Induces j P → ∀ x ∈ M j, x ∈ S
def TorsionFontaineLaffailleUnramified : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : LocalLiftingRing.Cf l) (k : Fld) (T : CompleteNoetherianLocalAlgebra E) (n a h : ℕ) (J : Type) [Finite J]
  (r : J → Rep n (Ol l)) (P : Ideal Zb) (ρb : Rep a (kl l)) (ρ : Rep a T.R) (s₀ : Rep a (Ol l)) (S : Set ℤ), Std k T →
  4 * h + 7 ≤ l → At l k P → Ine P ≤ Gal k → (∀ j, IsRep (loc k P) (r j) ∧ TameTaylorWilesSystems.Box n h k P (r j)) →
  IsLift E (loc k P) ρb (maximalIdeal T.R) ρ → Quo (loc k P) T (Empty.elim : Empty → T.R) r (fun _ => Empty.elim) ρ →
  s₀ ∈ Lifts (loc k P) ρb → CrystallineLiftsWeightsIn a h k P S s₀ → Cov (loc k P) ρb (CrystallineLiftsWeightsIn a h k P S) T ρ
end LocalGlobalTorsion.T
end
end
section
open Matrix PadicHodge TameTaylorWilesSystems TameTaylorWilesSystems.AinfFrobeniusEquations TotallyRealModularity.FontaineLaffaille TotallyRealModularity.FontaineLaffaille.g
noncomputable section
namespace LocalGlobalTorsion.U
theorem gradedFontaineLaffailleData_holds (p : ℕ) [Fact p.Prime] : GradedFontaineLaffailleData p := by
  intro f N k _ A _ _ d ε gr X μ W Y hA h0 hp P F w
  have := hA.1
  have := hA.2
  have hh : k + 2 ≤ p := by omega
  obtain ⟨U, hU⟩ := GradedBasisChange.ex_U hA h0 hp P F w
  have c := fun m => (hU m).2.2
  have s1 : ∑ m, U m = 1 := by
    refine (PeriodMatrixCongruent.sum c).uq hh F.inv ?_
    have : ∑ m, Tm ε gr m = 1 := by
      ext i j
      rw [Matrix.sum_apply, one_apply]
      simp only [Tm, diagonal_apply]
      split_ifs
      · rw [← P.idem.complete, ← Equiv.sum_comp (Equiv.addLeft (gr i)) ε]; rfl
      · simp
    rw [← Matrix.sum_mul, this, Matrix.one_mul]
    exact ⟨0, by simp⟩
  have o : ∀ m m', U m * U m' = if m = m' then U m else 0 := fun m m' => by
    refine ((c m).trans ((c m').left _)).uq hh F.inv ?_
    rw [← Matrix.mul_assoc, Tm, Tm, diagonal_mul_diagonal]
    simp only [P.idem.toOrthogonalIdempotents.mul_eq, add_right_inj]
    split_ifs
    · exact c m
    · exact ⟨0, by simp⟩
  obtain ⟨γ, uV⟩ := ex_col U s1
  set V := Matrix.of fun i j => U (γ j) i j
  have fV : Fil μ μ V := fun i j z => (hU _).1 i j z
  have hD : ∀ m, U m * V = V * g.DegreeProjector _ γ m := fun m => by
    ext1 i j
    have := congrFun (congrFun (o m (γ j)) i) j
    rw [g.DegreeProjector, mul_diagonal]
    refine Eq.trans this ?_
    by_cases z : γ j = m
    · simp [V, z]
    · simp [z, Ne.symm z]
  obtain ⟨X', Y', hX, F', a⟩ := GradedBasisChange.cb hA hh F fV uV
  have x : GrX γ X' := Dm_mul_comm_iff_entry_eq_zero.1 fun m => by
    have e : weightScaledMatrix p μ μ (V * g.DegreeProjector _ γ m) = weightScaledMatrix p μ μ V * g.DegreeProjector _ γ m := by
      ext1 i j; simp only [weightScaledMatrix, g.DegreeProjector, mul_diagonal, of_apply, mul_assoc]
    rw [← ((isUnit_iff_isUnit_det V).2 uV).mul_right_inj, ← Matrix.mul_assoc, ← hD, Matrix.mul_assoc, hX,
      ← Matrix.mul_assoc, (hU m).2.1, Matrix.mul_assoc, ← dividedFrobeniusMatrix_mul (hU m).1 fV, hD, e, ← Matrix.mul_assoc, ← hX,
      Matrix.mul_assoc]
  exact ⟨γ, X', μ, Y', P, F', x, w, grY hh P F' x fun m => ((c m).trans (a.left _)).sub (hD m ▸ a.right _)⟩
end LocalGlobalTorsion.U
end
end
section

open Matrix PadicHodge PadicHodge.Z TameTaylorWilesSystems TameTaylorWilesSystems.AinfFrobeniusEquations TameTaylorWilesSystems.FontaineLaffailleLifts IsLocalRing TotallyRealModularity.FontaineLaffaille TotallyRealModularity.FontaineLaffaille.g LocalGlobalTorsion.FontaineLaffailleDualNumbers₂.FiniteRingSubquotient

noncomputable section
namespace LocalGlobalTorsion.U.GradedRebase
variable {p : ℕ} [Fact p.Prime] {f : ℕ} [NeZero f] {N h : ℕ}

theorem gradedPeriodMatrix_of_congr_unit {A : Type} [CommRing A] [Algebra ℤ_[p] A] [Module.Finite ℤ_[p] A] (hh : h + 2 ≤ p)
    {d : Γ p → ZMod f} {ε : ZMod f → AinfWithCoefficients p A} (P : Per d ε) {gr γ : Fin N → ZMod f} {X : GL (Fin N) A} {μ W}
    {Z Y : Matrix (Fin N) (Fin N) (AinfWithCoefficients p A)} {U : Matrix (Fin N) (Fin N) A} (F : IsFontaineLaffaille h X μ W Z) (x : GrX γ X)
    (y : GrY ε gr γ Y) (a : PeriodMatrixCongruent Z Y U) (uU : IsUnit U) (g0 : ∀ i j, γ i ≠ γ j + 0 → U i j = 0) : GrY ε gr γ Z := by
  refine grY hh P F x fun m => ?_
  obtain ⟨R, rfl⟩ := a
  obtain ⟨u, rfl⟩ := uU
  have t := mul_eq_mul_degreeProjector_of_graded P.idem y m
  set D := (DegreeProjector A γ m).map (aR p A) with hD
  have e : u.val.map (aR p A) + μR p A ^ (p - 1) • R =
      u.val.map (aR p A) * (1 + μR p A ^ (p - 1) • (u⁻¹.val.map (aR p A) * R)) := by
    rw [Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul, ← Matrix.mul_assoc, ← Matrix.map_mul, Units.mul_inv, matrix_one_map_ringHom,
      Matrix.one_mul]
  have uS : IsUnit (u.val.map (aR p A) + μR p A ^ (p - 1) • R) := e ▸ (a_unit u).mul (G_unit _)
  set S := u.val.map (aR p A) + μR p A ^ (p - 1) • R with hS
  obtain ⟨T, hT⟩ := uS.exists_right_inv
  have c0 := Dm_mul_comm_iff_entry_eq_zero.2 g0 m
  rw [add_zero] at c0
  have c1 : u.val.map (aR p A) * D = D * u.val.map (aR p A) := by
    rw [hD, ← Matrix.map_mul, ← Matrix.map_mul, c0]
  have c2 : S * D - D * S = μR p A ^ (p - 1) • (R * D - D * R) := by
    simp only [hS, Matrix.add_mul, Matrix.mul_add, c1, Matrix.smul_mul, Matrix.mul_smul, smul_sub]
    abel
  refine ⟨Z * (R * D - D * R) * T, ?_⟩
  calc Tm ε gr m * Z - Z * D = (Tm ε gr m * Z - Z * D) * (S * T) := by rw [hT, Matrix.mul_one]
    _ = (Tm ε gr m * (Z * S) - Z * (D * S)) * T := by
      simp only [Matrix.sub_mul, Matrix.mul_assoc]
    _ = Z * (S * D - D * S) * T := by
      rw [t, Matrix.mul_sub, Matrix.mul_assoc]
    _ = _ := by rw [c2, Matrix.mul_smul, Matrix.smul_mul]

theorem graded_rebase_of_basis_change {A K : Type} [CommRing A] [Algebra ℤ_[p] A] [Field K] [Algebra ℤ_[p] K]
    (q : A →ₐ[ℤ_[p]] K) {d : Γ p → ZMod f} {ε : ZMod f → AinfWithCoefficients p A} {gr γ : Fin N → ZMod f}
    {ρ : Γ p → GL (Fin N) A} {X₀ : GL (Fin N) K} {μ : Fin N → ℕ}
    {Y₀ : Matrix (Fin N) (Fin N) (AinfWithCoefficients p K)} {X'' : GL (Fin N) A} {Y'' : Matrix (Fin N) (Fin N) (AinfWithCoefficients p A)}
    (hA : IsFiniteLocalPadicAlgebra p A) (hK : Finite K) (hp : 4 * h + 7 ≤ p) (hq : Function.Surjective q)
    (G : IsGradedFontaineLaffaille h d ε gr γ X'' μ ρ Y'')
    (G0 : IsGradedFontaineLaffaille h d (fun a => (mx q).R (ε a)) gr γ X₀ μ (BreuilKisin.psh q.toRingHom ρ) Y₀)
    {U0 : Matrix (Fin N) (Fin N) K} (f0 : Fil μ μ U0) (g0 : ∀ i j, γ i ≠ γ j + 0 → U0 i j = 0) (d0 : U0.det ≠ 0)
    (r0 : U0 * (GeneralLinearGroup.map q.toRingHom X'').val = X₀.val * weightScaledMatrix p μ μ U0)
    (e0 : PeriodMatrixCongruent Y₀ (Y''.map (mx q).R) U0) :
    ∃ X Y, IsGradedFontaineLaffaille h d ε gr γ X μ ρ Y ∧ GeneralLinearGroup.map q.toRingHom X = X₀ ∧ Y.map (mx q).R = Y₀ := by
  classical
  have := hA.1
  have := hA.2
  have : Module.Finite ℤ_[p] K := Module.Finite.of_finite
  have h0 : (p : K) = 0 := FB.p_zero
  have hh : h + 2 ≤ p := by omega
  have F'' := G.fl
  have F0 := G0.fl
  have F2 := AinfFrobeniusEquations.IsFontaineLaffaille.map q F''
  obtain ⟨W0, e0⟩ := e0
  choose s hs using fun x : K => hq x
  let U : Matrix (Fin N) (Fin N) A := Matrix.of fun i j => if U0 i j = 0 then 0 else s (U0 i j)
  have fU : Fil μ μ U := fun i j hij => by simp [U, f0 i j hij]
  have gU : ∀ i j, γ i ≠ γ j + 0 → U i j = 0 := fun i j hij => by simp [U, g0 i j hij]
  have mU : U.map q = U0 := Matrix.ext fun i j => by
    by_cases hij : U0 i j = 0
    · simp [U, hij]
    · simp only [Matrix.map_apply, U, Matrix.of_apply, if_neg hij]; exact hs _
  have uU0 : IsUnit U0 := (isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 d0)
  have uU : IsUnit U := unit_lift q.toRingHom hq U (by change IsUnit (U.map q); rw [mU]; exact uU0)
  have up0 : IsUnit (weightScaledMatrix p μ μ U0) := by
    have e : weightScaledMatrix p μ μ U0 = (X₀⁻¹).val * (U0 * (GeneralLinearGroup.map q.toRingHom X'').val) := by
      rw [r0, ← Matrix.mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mul]
    rw [e]
    exact (Units.isUnit _).mul (uU0.mul (Units.isUnit _))
  have uP : IsUnit (weightScaledMatrix p μ μ U) := unit_lift q.toRingHom hq _ (by
    change IsUnit ((weightScaledMatrix p μ μ U).map q); rw [frobeniusMatrix_map, mU]; exact up0)
  let Ug : GL (Fin N) A := uU.unit
  let Pg : GL (Fin N) A := uP.unit
  let X : GL (Fin N) A := Ug * X'' * Pg⁻¹
  have hXU : U * X''.val = X.val * weightScaledMatrix p μ μ U := by
    change U * X''.val = (Ug * X'' * Pg⁻¹).val * Pg.val
    rw [Units.val_mul, Matrix.mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.mul_one,
      Units.val_mul]; rfl
  have hX0 : GeneralLinearGroup.map q.toRingHom X = X₀ := Units.ext <| by
    have e1 := congrArg (Matrix.map · q) hXU
    simp only [Matrix.map_mul, frobeniusMatrix_map q, mU] at e1
    exact (up0.mul_left_inj).1 (e1.symm.trans r0)
  have x : GrX γ X := graded_of_mul_eq_mul_degree_zero G.x gU (fun i j z => by simp [weightScaledMatrix, gU i j z]) uP hXU
  obtain ⟨-, -, lift⟩ := fLex p N h A X μ hA hh F0.le
  obtain ⟨-, l2⟩ := lift K q
  obtain ⟨ρs, Ys, Fs, -, ys⟩ := l2 hq inferInstance (BreuilKisin.psh q.toRingHom ρ) Y₀ (hX0 ▸ F0)
  obtain ⟨c, W, e1, e2⟩ := fLmor p N N h A X X'' μ μ ρs ρ Ys Y'' U hA hh Fs F'' fU hXU
  obtain ⟨Q, hQ⟩ := F2.inv
  have Kp := pkF h0
  have e3 := congrArg (Matrix.map · (mx q).R) e1
  have hm : (mx q).f (mu p) = mu p := rfl
  simp only [Matrix.map_mul, Matrix.map_add _ (map_add _), FB.map_smul_ringHom, map_pow, Mor.morphism_map_ainf, hm, map_periodAlgebraMap_map, mU, ys] at e3
  have key : ((c.map q) - 1).map (aR p K) * Y''.map (mx q).R =
      iR p K (mu p) ^ (h + 1) •
      (iR p K (mu p) ^ (p - 1 - (h + 1)) • (Y₀ * (W.map (mx q).R - W0))) := by
    rw [map_sub_one_mul, smul_smul, ← pow_add, show h + 1 + (p - 1 - (h + 1)) = p - 1 by omega, e3]
    conv_lhs => rw [e0]
    rw [← Matrix.mul_sub, add_sub_add_left_eq_sub, ← smul_sub, Matrix.mul_smul]
  have c1 : c.map q = 1 := sub_eq_zero.1 (zero_of_dvd' Kp.nzd Kp.am hQ key)
  have uc : IsUnit c := unit_lift q.toRingHom hq c (by change IsUnit (c.map q); rw [c1]; exact isUnit_one)
  let cg : GL (Fin N) A := uc.unit
  have F3 := AinfFrobeniusEquations.IsFontaineLaffaille.conj Fs cg⁻¹
  have hρ : (fun g => cg⁻¹ * ρs g * cg⁻¹⁻¹) = ρ := funext fun g => by
    have : ρs g * cg = cg * ρ g := Units.ext (e2 g)
    rw [inv_inv, mul_assoc, this, inv_mul_cancel_left]
  rw [hρ] at F3
  have cgY : PeriodMatrixCongruent ((cg⁻¹).val.map (aR p A) * Ys) Y'' U := ⟨W, by
    rw [Matrix.mul_assoc, ← e1, ← Matrix.mul_assoc, ← Matrix.map_mul]
    have : (cg⁻¹).val * c = 1 := by
      have e : (cg⁻¹).val * cg.val = 1 := by rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
      exact e
    rw [this, matrix_one_map_ringHom, Matrix.one_mul]⟩
  refine ⟨X, _, ⟨G.per, F3, x, G.w, gradedPeriodMatrix_of_congr_unit hh G.per F3 x G.y cgY uU gU⟩, hX0, ?_⟩
  have mc : (cg⁻¹).val.map q = 1 := by
    have e : cg.val * (cg⁻¹).val = 1 := by rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
    have e' := congrArg (Matrix.map · q) e
    simp only [Matrix.map_mul, Matrix.map_one _ (map_zero q) (map_one q)] at e'
    rwa [show cg.val.map q = 1 from c1, Matrix.one_mul] at e'
  rw [Matrix.map_mul, map_periodAlgebraMap_map, mc, Matrix.map_one _ (map_zero _) (map_one _), Matrix.one_mul, ys]

theorem graded_rebase (g1 : GradedDataPushAndLift p) {A K : Type} [CommRing A] [Algebra ℤ_[p] A] [Field K] [Algebra ℤ_[p] K]
    (q : A →ₐ[ℤ_[p]] K) {d : Γ p → ZMod f} {ε : ZMod f → AinfWithCoefficients p A} {gr γ γ' : Fin N → ZMod f}
    {ρ : Γ p → GL (Fin N) A} {X₀ : GL (Fin N) K} {μ μ' : Fin N → ℕ}
    {Y₀ : Matrix (Fin N) (Fin N) (AinfWithCoefficients p K)} {X1 : GL (Fin N) A} {Y1 : Matrix (Fin N) (Fin N) (AinfWithCoefficients p A)}
    (hA : IsFiniteLocalPadicAlgebra p A) (hK : Finite K) (hp : 4 * h + 7 ≤ p) (hq : Function.Surjective q)
    (G : IsGradedFontaineLaffaille h d ε gr γ' X1 μ' ρ Y1)
    (G0 : IsGradedFontaineLaffaille h d (fun a => (mx q).R (ε a)) gr γ X₀ μ (BreuilKisin.psh q.toRingHom ρ) Y₀) :
    ∃ X Y, IsGradedFontaineLaffaille h d ε gr γ X μ ρ Y ∧ GeneralLinearGroup.map q.toRingHom X = X₀ ∧ Y.map (mx q).R = Y₀ := by
  have : Module.Finite ℤ_[p] K := Module.Finite.of_finite
  have h0 : (p : K) = 0 := FB.p_zero
  have hh : h + 2 ≤ p := by omega
  have R := (g1 f N h A K q d ε gr γ' X1 μ' hA hh).1 ρ Y1 G
  obtain ⟨π, rfl, rfl⟩ := (cmp h0 hp G0 R).1
  have G' := IsGradedFontaineLaffaille₂.perm G π
  have R' := (g1 f N h A K q d ε gr _ _ _ hA hh).1 ρ _ G'
  obtain ⟨V, f3, q3, dV, r0, b⟩ := (cmp h0 hp G0 R').2
  exact graded_rebase_of_basis_change q hA hK hp hq G' G0 f3 q3 dV r0 b
end LocalGlobalTorsion.U.GradedRebase
end
end
section

open Matrix PadicHodge PadicHodge.Z TameTaylorWilesSystems TameTaylorWilesSystems.AinfFrobeniusEquations TameTaylorWilesSystems.FontaineLaffailleLifts IsLocalRing TotallyRealModularity.FontaineLaffaille TotallyRealModularity.FontaineLaffaille.g LocalGlobalTorsion.FontaineLaffailleDualNumbers₂ LocalGlobalTorsion.FontaineLaffailleDualNumbers₂.FontaineLaffailleFiniteAlgebras

noncomputable section
namespace LocalGlobalTorsion.U.GradedRebase
variable {p : ℕ} [Fact p.Prime] {f : ℕ} [NeZero f] {N h : ℕ}

theorem cDeg {A : Type} [CommRing A] [Algebra ℤ_[p] A] [Module.Finite ℤ_[p] A] {ε : ZMod f → AinfWithCoefficients p A}
    (hε : CompleteOrthogonalIdempotents ε) {gr γ : Fin N → ZMod f} {Y Y' : Matrix (Fin N) (Fin N) (AinfWithCoefficients p A)}
    {c : Matrix (Fin N) (Fin N) A} (H : HasScaledRightInverse (μR p A ^ h) Y) (y : GrY ε gr γ Y) (y' : GrY ε gr γ Y')
    (e : Y' = c.map (aR p A) * Y) : ∀ i j, gr i ≠ gr j → c i j = 0 := by
  have cm : ∀ m, Tm ε gr m * c.map (aR p A) = c.map (aR p A) * Tm ε gr m := fun m => by
    obtain ⟨Q, hQ⟩ := H
    have a := mul_eq_mul_degreeProjector_of_graded hε y m
    have b := mul_eq_mul_degreeProjector_of_graded hε y' m
    have t : (Tm ε gr m * c.map (aR p A)) * Y = (c.map (aR p A) * Tm ε gr m) * Y := by
      rw [Matrix.mul_assoc, ← e, b, e, Matrix.mul_assoc, Matrix.mul_assoc, a]
    have t2 := congrArg (· * Q) t
    simp only [Matrix.mul_assoc _ Y Q, hQ, Matrix.mul_smul, Matrix.mul_one] at t2
    ext i j
    have t3 := congrFun (congrFun t2 i) j
    simp only [Matrix.smul_apply, smul_eq_mul] at t3
    exact (mul_cancel_left_mem_nonZeroDivisors (pow_mem nz h)).1 t3
  intro i j hij
  have z : ∀ m, ε (gr i + m) * aR p A (c i j) = 0 := fun m => by
    have t := congrFun (congrFun (cm m) i) j
    rw [Tm, diagonal_mul, mul_diagonal, map_apply] at t
    have o : ε (gr i + m) * ε (gr j + m) = 0 := by
      rw [hε.toOrthogonalIdempotents.mul_eq, if_neg fun q => hij (add_right_cancel q)]
    have o' : ε (gr i + m) * ε (gr i + m) = ε (gr i + m) := by
      rw [hε.toOrthogonalIdempotents.mul_eq, if_pos rfl]
    calc ε (gr i + m) * aR p A (c i j) = ε (gr i + m) * (ε (gr i + m) * aR p A (c i j)) := by
          rw [← mul_assoc, o']
      _ = 0 := by rw [t]; linear_combination aR p A (c i j) * o
  have s : aR p A (c i j) = 0 := by
    have e1 : ∑ m, ε (gr i + m) = 1 := by
      rw [← hε.complete, ← Equiv.sum_comp (Equiv.addLeft (gr i)) ε]; rfl
    rw [← one_mul (aR p A (c i j)), ← e1, Finset.sum_mul]
    exact Finset.sum_eq_zero fun m _ => z m
  exact am _ ⟨0, by rw [s, mul_zero]⟩

omit [NeZero f] in
theorem gradedPeriodMatrix_map_mul {A : Type} [CommRing A] [Algebra ℤ_[p] A] {ε : ZMod f → AinfWithCoefficients p A} {gr γ : Fin N → ZMod f}
    {Y : Matrix (Fin N) (Fin N) (AinfWithCoefficients p A)} {c : Matrix (Fin N) (Fin N) A} (y : GrY ε gr γ Y)
    (hc : ∀ i j, gr i ≠ gr j → c i j = 0) : GrY ε gr γ (c.map (aR p A) * Y) := fun i j => by
  rw [Matrix.mul_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_apply]
  by_cases z : gr i = gr k
  · rw [z, mul_left_comm, y k j]
  · simp [hc i k z]

theorem gGlue (g1 : GradedDataPushAndLift p) {B K D : Type} [CommRing B] [Algebra ℤ_[p] B] [Nontrivial B] [Field K]
    [Algebra ℤ_[p] K] [CommRing D] [Algebra ℤ_[p] D] (hp : 4 * h + 7 ≤ p) (fin : Finite K) (hB : IsFiniteLocalPadicAlgebra p B)
    (hD : IsFiniteLocalPadicAlgebra p D) (r : B →ₐ[ℤ_[p]] K) (x : D →ₐ[ℤ_[p]] B) (g : D →ₐ[ℤ_[p]] DualNumber K)
    (comm : ∀ d, TrivSqZeroExt.fst (g d) = r (x d)) (fsur : Function.Surjective x)
    (inj : ∀ d d', x d = x d' → g d = g d' → d = d')
    (lift : ∀ (a : GL (Fin N) B) (b : GL (Fin N) (DualNumber K)),
      (∀ i j, r (a.val i j) = TrivSqZeroExt.fst (b.val i j)) →
      ∃ z : GL (Fin N) D, Matrix.GeneralLinearGroup.map x.toRingHom z = a ∧
        Matrix.GeneralLinearGroup.map g.toRingHom z = b)
    {d : Γ p → ZMod f} {ε : ZMod f → AinfWithCoefficients p D} (P : Per d ε) {gr γ : Fin N → ZMod f}
    (ρD : Γ p → GL (Fin N) D) (wD : GrW d gr ρD) {X' : GL (Fin N) B} {μ : Fin N → ℕ}
    {Y' : Matrix (Fin N) (Fin N) (AinfWithCoefficients p B)}
    (G : IsGradedFontaineLaffaille h d (fun a => (mx x).R (ε a)) gr γ X' μ (BreuilKisin.psh x.toRingHom ρD) Y')
    (HV : ∃ γ X μ Y, IsGradedFontaineLaffaille h d (fun a => (mx g).R (ε a)) gr γ X μ (BreuilKisin.psh g.toRingHom ρD) Y) :
    ∃ γ X μ Y, IsGradedFontaineLaffaille h d ε gr γ X μ ρD Y := by
  have : Finite (DualNumber K) := inferInstanceAs (Finite (K × K))
  have : Module.Finite ℤ_[p] (DualNumber K) := Module.Finite.of_finite
  have : Module.Finite ℤ_[p] K := Module.Finite.of_finite
  have := hD.1
  have hh : h + 2 ≤ p := by omega
  let φ : DualNumber K →ₐ[ℤ_[p]] K := TrivSqZeroExt.fstHom ℤ_[p] K K
  have cm : φ.comp g = r.comp x := AlgHom.ext comm
  have G0 := (g1 f N h B K r d _ gr γ X' μ hB hh).1 _ _ G
  have e1 : BreuilKisin.psh φ.toRingHom (BreuilKisin.psh g.toRingHom ρD) = BreuilKisin.psh r.toRingHom (BreuilKisin.psh x.toRingHom ρD) :=
    funext fun a => Units.ext (Matrix.ext fun i j => comm _)
  have e0 : (fun a => (mx φ).R ((mx g).R (ε a))) = fun a => (mx r).R ((mx x).R (ε a)) := funext fun a => by
    rw [mx_R_mx_R_eq_comp, mx_R_mx_R_eq_comp, cm]
  rw [← e1, ← e0] at G0
  obtain ⟨γe, Xe0, μe, Ye0, GE⟩ := HV
  obtain ⟨Xe, Ye, Ge, eX, eY⟩ := graded_rebase g1 φ ⟨inferInstance, inferInstance⟩ fin hp
    (fun k => ⟨TrivSqZeroExt.inl k, rfl⟩) GE G0
  obtain ⟨XD, hX1, hX2⟩ := lift X' Xe fun i j => (congrArg (fun z => z.val i j) eX).symm
  have gx : GrX γ XD := fun i j c => inj _ _
    (by
      have := G.x i j c
      rw [← hX1] at this
      rw [map_zero]; exact this)
    (by
      have := Ge.x i j c
      rw [← hX2] at this
      rw [map_zero]; exact this)
  have G' : IsGradedFontaineLaffaille h d (fun a => (mx x).R (ε a)) gr γ (Matrix.GeneralLinearGroup.map x.toRingHom XD) μ
      (BreuilKisin.psh x.toRingHom ρD) Y' := by
    rw [hX1]; exact G
  obtain ⟨ρ1, Y1, G1, e2, e3⟩ := (g1 f N h D B x d ε gr γ XD μ hD hh).2 fsur inferInstance P gx _ Y' G'
  have F2 := (g1 f N h D _ g d ε gr γ XD μ hD hh).1 _ _ G1
  rw [hX2] at F2
  obtain ⟨c, hc1, hc2⟩ := IsFontaineLaffaille.uq hh F2.fl Ge.fl
  have y1 : (Y1.map (mx g).R).map (mx φ).R = Y'.map (mx r).R := by
    rw [mapRc, cm, ← mapRc, e3]
  have y2 : (c.val.map φ.toRingHom).map (aR p K) * Y'.map (mx r).R = Y'.map (mx r).R := by
    have := congrArg (fun M => M.map (mx φ).R) hc1
    beta_reduce at this
    rw [eY, Matrix.map_mul, y1] at this
    have a1 : (c.val.map (aR p (DualNumber K))).map (mx φ).R = (c.val.map φ.toRingHom).map (aR p K) :=
      Matrix.ext fun _ _ => Mor.morphism_map_coeff (mx φ) _
    rw [← a1]
    exact this.symm
  obtain ⟨Q, hQ⟩ := (G0.fl).inv
  have c1 : c.val.map φ.toRingHom = 1 := FontaineLaffailleLifts.eq_one_of (FB.p_zero (p := p)) hQ y2
  have cdeg := cDeg F2.per.idem F2.fl.inv F2.y Ge.y hc1
  obtain ⟨cD, hc3, hc4⟩ := lift 1 c fun i j => by
    have := congrFun (congrFun c1 i) j
    rw [Units.val_one, Matrix.one_apply]
    rw [Matrix.one_apply] at this
    refine Eq.trans ?_ this.symm
    split_ifs <;> simp
  have hinj : ∀ a b : GL (Fin N) D, Matrix.GeneralLinearGroup.map x.toRingHom a =
      Matrix.GeneralLinearGroup.map x.toRingHom b → Matrix.GeneralLinearGroup.map g.toRingHom a =
      Matrix.GeneralLinearGroup.map g.toRingHom b → a = b := fun a b u v =>
    Units.ext (Matrix.ext fun i j => inj _ _ (congrArg (fun z => z.val i j) u) (congrArg (fun z => z.val i j) v))
  have e4 : (fun a => cD * ρ1 a * cD⁻¹) = ρD := funext fun a => by
    refine hinj _ _ ?_ ?_
    · rw [map_mul, map_mul, map_inv, hc3, one_mul, inv_one, mul_one]
      exact congrFun e2 a
    · rw [map_mul, map_mul, map_inv, hc4]
      exact (hc2 a).symm
  have F3 := IsFontaineLaffaille.conj G1.fl cD
  rw [e4] at F3
  have dD : ∀ i j, gr i ≠ gr j → cD.val i j = 0 := fun i j c0 => inj _ _
    (by
      have t := congrArg (fun z => z.val i j) hc3
      have ij : i ≠ j := fun q => c0 (by rw [q])
      simp only [Units.val_one, Matrix.one_apply, if_neg ij] at t
      rw [map_zero]; exact t)
    (by
      have t := congrArg (fun z => z.val i j) hc4
      rw [map_zero]
      exact t.trans (cdeg i j c0))
  exact ⟨γ, XD, μ, _, P, F3, gx, wD, gradedPeriodMatrix_map_mul G1.y dD⟩
end LocalGlobalTorsion.U.GradedRebase
end
end
section

open Matrix PadicHodge PadicHodge.Z TameTaylorWilesSystems TameTaylorWilesSystems.AinfFrobeniusEquations TameTaylorWilesSystems.FontaineLaffailleLifts IsLocalRing TotallyRealModularity.FontaineLaffaille TotallyRealModularity.FontaineLaffaille.g LocalGlobalTorsion.FontaineLaffailleDualNumbers₂ LocalGlobalTorsion.FontaineLaffailleDualNumbers₂.FontaineLaffailleFiniteAlgebras

noncomputable section
namespace LocalGlobalTorsion.U.GradedRebase
variable {p : ℕ} [Fact p.Prime] {f : ℕ} [NeZero f] {N h : ℕ} {E : PadicCoeffField p} {B K : Type} [CommRing B] [Algebra ℤ_[p] B]
  [Algebra (OE E) B] [IsScalarTower ℤ_[p] (OE E) B] [Field K] [Algebra ℤ_[p] K] [Algebra (OE E) K]
  [IsScalarTower ℤ_[p] (OE E) K]

def dualFibreProductSection (r : B →ₐ[OE E] K) : B →ₐ[OE E] DD r :=
  ((AlgHom.id (OE E) B).prod ((TrivSqZeroExt.inlAlgHom (OE E) K K).comp r)).codRestrict (DD r)
    (fun b => by simp [mem_dualFibreProduct])

theorem dualFibreProductSection_fst (r : B →ₐ[OE E] K) (b : B) : (dualFibreProductSection r b).1.1 = b := rfl
theorem dualFibreProductSection_snd (r : B →ₐ[OE E] K) (b : B) : (dualFibreProductSection r b).1.2 = TrivSqZeroExt.inl (r b) := rfl

def dualFibreProductPeriods (r : B →ₐ[OE E] K) (ε : ZMod f → AinfWithCoefficients p B) (a : ZMod f) : AinfWithCoefficients p (DD r) :=
  (mx ((dualFibreProductSection r).restrictScalars ℤ_[p])).R (ε a)

omit [NeZero f] in
theorem map_dualFibreProductPeriods_of_retraction (r : B →ₐ[OE E] K) (ε : ZMod f → AinfWithCoefficients p B) (ψ : DD r →ₐ[ℤ_[p]] B)
    (e : ∀ b, ψ ((dualFibreProductSection r).restrictScalars ℤ_[p] b) = b) (a : ZMod f) : (mx ψ).R (dualFibreProductPeriods r ε a) = ε a := by
  rw [dualFibreProductPeriods, mx_R_mx_R_eq_comp, show ψ.comp ((dualFibreProductSection r).restrictScalars ℤ_[p]) = AlgHom.id ℤ_[p] B from AlgHom.ext e, mx_id_R_apply]

set_option maxSynthPendingDepth 3 in
set_option synthInstance.maxSize 512 in
set_option synthInstance.maxHeartbeats 200000 in
set_option maxHeartbeats 4000000 in
theorem gAssemble (g1 : GradedDataPushAndLift p) (pe : UnramifiedPeriods p) (hg : GradedFontaineLaffailleData p) (h1 : SubquotientClosure p) (h2 : FiniteSubquotientIsQuotient p) (h3 : FontaineLaffailleFiniteFieldQuotient p) (h4 : FontaineLaffailleDualNumbers p)
    (fd : FiniteDimensional ℚ_[p] E) (hp : 4 * h + 7 ≤ p) (hB : IsFiniteLocalResidueAlgebra E B) (r : B →ₐ[OE E] K)
    (rs : Function.Surjective r) (ι : K →+ B) (i1 : ∀ a k, ι (r a * k) = a * ι k) (i2 : ∀ k l, ι k * ι l = 0)
    (i3 : Function.Injective ι) {ρ ρ' : Γ p → GL (Fin N) B}
    (dif : ∀ g i j, ∃ k, ι k = (ρ g).val i j - (ρ' g).val i j) {d : Γ p → ZMod f} {ε : ZMod f → AinfWithCoefficients p B}
    {gr γ : Fin N → ZMod f} (w : GrW d gr ρ) {X' : GL (Fin N) B} {μ : Fin N → ℕ}
    {Y' : Matrix (Fin N) (Fin N) (AinfWithCoefficients p B)} (G : IsGradedFontaineLaffaille h d ε gr γ X' μ ρ' Y')
    (H : IsFontaineLaffailleSubquotient h E (Fin N → B) (colAct ρ)) (H' : IsFontaineLaffailleSubquotient h E (Fin N → B) (colAct ρ')) :
    ∃ γ X μ Y, IsGradedFontaineLaffaille h d ε gr γ X μ ρ Y := by
  obtain ⟨finB, locB, -⟩ := hB
  have finK : Finite K := Finite.of_surjective r rs
  have finE : Finite (DualNumber K) := inferInstanceAs (Finite (K × K))
  have locD := isLocalRing_dualFibreProduct locB r
  have finD : Finite (DD r) := inferInstance
  have : Module.Finite ℤ_[p] (DualNumber K) := Module.Finite.of_finite
  have : Module.Finite ℤ_[p] K := Module.Finite.of_finite
  have hL : IsFiniteLocalPadicAlgebra p B := ⟨Module.Finite.of_finite, locB⟩
  have hDL : IsFiniteLocalPadicAlgebra p (DD r) := ⟨Module.Finite.of_finite, locD⟩
  have hh : h + 2 ≤ p := by omega
  have nB : Nontrivial B := inferInstance
  let ψ := dP r ι i1 i2
  choose k hk using dif
  have ex : ∀ g, ∃ z : GL (Fin N) (DD r), Matrix.GeneralLinearGroup.map (dF r).toRingHom z = ρ' g ∧
      Matrix.GeneralLinearGroup.map ψ.toRingHom z = ρ g := fun g => by
    obtain ⟨z, hz⟩ := gl_of (dF r).toRingHom (Matrix.of fun i j => (⟨((ρ' g).val i j,
      TrivSqZeroExt.inl (r ((ρ' g).val i j)) + TrivSqZeroExt.inr (k g i j)), by simp [mem_dualFibreProduct]⟩ : DD r)) (ρ' g) rfl
    refine ⟨z, Units.ext (Matrix.ext fun i j => ?_), Units.ext (Matrix.ext fun i j => ?_)⟩
    · show dF r (z.val i j) = _
      rw [hz]
      rfl
    · show ψ (z.val i j) = _
      rw [hz, dP_apply]
      simp [hk]
  choose ρD e1 e2 using ex
  let a : Bool → Γ p → (Fin N → B) → Fin N → B := fun i => colAct (cond i ρ' ρ)
  have Hpi := (h1 h E).2.2 Bool (fun _ => Fin N → B) a (by rintro (_ | _); exacts [H, H'])
  let L : (Fin N → DD r) →ₗ[OE E] (Bool → Fin N → B) :=
    LinearMap.pi fun i => (cond i (dF r) ψ).toLinearMap.compLeft (Fin N)
  have Lc : ∀ g v, L ((ρD g).val *ᵥ v) = fun i => a i g (L v i) := fun g v => by
    funext i
    cases i
    · show ψ.toLinearMap.compLeft _ _ = (ρ g).val *ᵥ _
      rw [compLeft_mulVec_eq_map_mulVec, ← e2 g]
      rfl
    · show (dF r).toLinearMap.compLeft _ _ = (ρ' g).val *ᵥ _
      rw [compLeft_mulVec_eq_map_mulVec, ← e1 g]
      rfl
  have eqD : ∀ v w : DD r, v.1.1 = w.1.1 → ψ v = ψ w → v = w := fun v w a1 a2 => by
    rw [dP_apply, dP_apply, a1] at a2
    have a3 := i3 (add_left_cancel a2)
    have a4 : TrivSqZeroExt.fst v.1.2 = TrivSqZeroExt.fst w.1.2 := by
      rw [← (mem_dualFibreProduct r).1 v.2, ← (mem_dualFibreProduct r).1 w.2, a1]
    exact Subtype.ext (Prod.ext a1 (TrivSqZeroExt.ext a4 a3))
  have Linj : Function.Injective L := fun v w e => funext fun j =>
    eqD _ _ (congrFun (congrFun e true) j) (congrFun (congrFun e false) j)
  have HD : IsFontaineLaffailleSubquotient h E (Fin N → DD r) (colAct ρD) := ((h1 h E).2.1 _ _ _ _ L Lc).1 Linj Hpi
  have Gs : Function.Surjective ((dG r).toLinearMap.compLeft (Fin N)) := fun w => by
    choose b hb using fun j => rs (TrivSqZeroExt.fst (w j))
    exact ⟨fun j => ⟨(b j, w j), hb j⟩, rfl⟩
  have HV : IsFontaineLaffailleSubquotient h E (Fin N → DualNumber K) (colAct (BreuilKisin.psh (dG r).toRingHom ρD)) :=
    ((h1 h E).2.1 _ _ _ (colAct ρD) ((dG r).toLinearMap.compLeft (Fin N)) (fun g v => compLeft_mulVec_eq_map_mulVec _ _ _)).2 Gs HD
  obtain ⟨Xe, μe, Ye, Fe⟩ := isFontaineLaffailleRep_dualNumber_of_subquotient h1 h2 h3 h4 _ fd hp finK HV
  have PD : Per d (dualFibreProductPeriods r ε) := pe.2 f B (DD r) ((dualFibreProductSection r).restrictScalars ℤ_[p]) d ε G.per
  have wD : GrW d gr ρD := fun g i j c => eqD _ _
    (by
      have t : ((ρD g).val i j).1.1 = (ρ' g).val i j := congrArg (fun z => z.val i j) (e1 g)
      rw [t, G.w g i j c]
      rfl)
    (by
      have t : ψ ((ρD g).val i j) = (ρ g).val i j := congrArg (fun z => z.val i j) (e2 g)
      rw [t, w g i j c, map_zero])
  let x' := (dF r).restrictScalars ℤ_[p]
  let g' := (dG r).restrictScalars ℤ_[p]
  let ψ' := ψ.restrictScalars ℤ_[p]
  have p0 : ((p : ℕ) : DualNumber K) = 0 := by
    rw [← TrivSqZeroExt.inl_natCast, FB.p_zero, TrivSqZeroExt.inl_zero]
  have HG := hg f N h (DualNumber K) d (fun a => (mx g').R (dualFibreProductPeriods r ε a)) gr Xe μe (BreuilKisin.psh g'.toRingHom ρD) Ye
    ⟨inferInstance, inferInstance⟩ p0 hp (pe.2 f (DD r) (DualNumber K) g' d _ PD) Fe
    (fun g i j c => by
      show g' _ = 0
      rw [wD g i j c, map_zero])
  have G' : IsGradedFontaineLaffaille h d (fun a => (mx x').R (dualFibreProductPeriods r ε a)) gr γ X' μ (BreuilKisin.psh x'.toRingHom ρD) Y' := by
    have e5 : BreuilKisin.psh x'.toRingHom ρD = ρ' := funext e1
    have e6 : (fun a => (mx x').R (dualFibreProductPeriods r ε a)) = ε := funext (map_dualFibreProductPeriods_of_retraction r ε x' fun b => rfl)
    rw [e5, e6]
    exact G
  obtain ⟨γ2, X2, μ2, Y2, G2⟩ := gGlue g1 hp finK hL hDL (r.restrictScalars ℤ_[p]) x' g' (fun d => d.2.symm)
    (fun b => ⟨⟨(b, TrivSqZeroExt.inl (r b)), by simp [mem_dualFibreProduct]⟩, rfl⟩)
    (fun d d' a b => Subtype.ext (Prod.ext a b)) (fun x y e => exists_generalLinear_dualFibreProduct_lift r x y e) PD ρD wD G' HG
  have G3 := (g1 f N h (DD r) B ψ' d _ gr γ2 X2 μ2 hDL hh).1 _ _ G2
  have e3 : BreuilKisin.psh ψ'.toRingHom ρD = ρ := funext e2
  have e7 : (fun a => (mx ψ').R (dualFibreProductPeriods r ε a)) = ε := funext (map_dualFibreProductPeriods_of_retraction r ε ψ' fun b => by
    show b + ι (TrivSqZeroExt.snd (TrivSqZeroExt.inl (r b))) = b
    simp)
  rw [e3, e7] at G3
  exact ⟨_, _, _, _, G3⟩

set_option maxSynthPendingDepth 3 in
set_option synthInstance.maxSize 512 in
theorem gStep (g1 : GradedDataPushAndLift p) (pe : UnramifiedPeriods p) (hg : GradedFontaineLaffailleData p) (h1 : SubquotientClosure p) (h2 : FiniteSubquotientIsQuotient p) (h3 : FontaineLaffailleFiniteFieldQuotient p) (h4 : FontaineLaffailleDualNumbers p)
    (h6 : FiniteFontaineLaffailleIsSubquotient p) (fd : FiniteDimensional ℚ_[p] E) (hp : 4 * h + 7 ≤ p) (hB : IsFiniteLocalResidueAlgebra E B) (r : B →ₐ[OE E] K)
    (rs : Function.Surjective r) (rk : ∀ x, r x = 0 ↔ ¬ IsUnit x) (t : B) (t0 : t ≠ 0) (tm : ¬ IsUnit t)
    (ann : ∀ u, ¬ IsUnit u → u * t = 0) (ρ : Γ p → GL (Fin N) B) {d : Γ p → ZMod f} {ε : ZMod f → AinfWithCoefficients p B}
    {gr : Fin N → ZMod f} (P : Per d ε) (w : GrW d gr ρ)
    (IH : ∃ γ X μ Y, IsGradedFontaineLaffaille h d (fun a => (mx (Ideal.Quotient.mkₐ ℤ_[p] (Ideal.span {t}))).R (ε a)) gr γ X μ
      (BreuilKisin.psh (Ideal.Quotient.mkₐ ℤ_[p] (Ideal.span {t})).toRingHom ρ) Y)
    (H : IsFontaineLaffailleSubquotient h E (Fin N → B) (colAct ρ)) : ∃ γ X μ Y, IsGradedFontaineLaffaille h d ε gr γ X μ ρ Y := by
  have loc := hB.2.1
  have fin := hB.1
  have hh : h + 2 ≤ p := by omega
  obtain ⟨γ, X₀, μ, Y₀, G₀⟩ := IH
  have nt : Nontrivial (B ⧸ Ideal.span {t}) :=
    Ideal.Quotient.nontrivial_iff.2 fun e => tm (Ideal.span_singleton_eq_top.1 e)
  let q := Ideal.Quotient.mkₐ ℤ_[p] (Ideal.span {t})
  have qs : Function.Surjective q := Ideal.Quotient.mkₐ_surjective _ _
  obtain ⟨Xa, eX⟩ := lift_GL q.toRingHom qs X₀
  have : IsLocalHom q.toRingHom := IsLocalHom.of_surjective q.toRingHom qs
  let M : Matrix (Fin N) (Fin N) B := Matrix.of fun i j => if γ i = γ j + 1 then Xa.val i j else 0
  have mM : M.map q.toRingHom = X₀.val := Matrix.ext fun i j => by
    by_cases c : γ i = γ j + 1
    · simp only [Matrix.map_apply, M, Matrix.of_apply, if_pos c]
      exact congrArg (fun z => z.val i j) eX
    · simp only [Matrix.map_apply, M, Matrix.of_apply, if_neg c]
      rw [G₀.x i j c, map_zero]
  obtain ⟨X', hX'⟩ := gl_of q.toRingHom M X₀ mM
  have x : GrX γ X' := fun i j c => by rw [hX']; simp [M, c]
  have eX' : Matrix.GeneralLinearGroup.map q.toRingHom X' = X₀ := Units.ext (by
    show X'.val.map q.toRingHom = _
    rw [hX', mM])
  have hL : IsFiniteLocalPadicAlgebra p B := ⟨Module.Finite.of_finite, loc⟩
  have G₀' : IsGradedFontaineLaffaille h d (fun a => (mx q).R (ε a)) gr γ (Matrix.GeneralLinearGroup.map q.toRingHom X') μ
      (BreuilKisin.psh q.toRingHom ρ) Y₀ := by
    rw [eX']
    exact G₀
  obtain ⟨ρ', Y', G, e2, -⟩ := (g1 f N h B _ q d ε gr γ X' μ hL hh).2 qs nt P x _ Y₀ G₀'
  have H' := h6 h N E B ρ' fd hh hB ⟨_, _, _, G.fl⟩
  have key : ∀ x y, r x = r y → x * t = y * t := fun x y e => by
    have := ann (x - y) ((rk _).1 (by rw [map_sub, e, sub_self]))
    rwa [sub_mul, sub_eq_zero] at this
  let s := Function.surjInv rs
  have hs : ∀ k, r (s k) = k := Function.surjInv_eq rs
  let ι : K →+ B :=
    { toFun := fun k => s k * t
      map_zero' := (key _ 0 (by rw [hs, map_zero])).trans (zero_mul _)
      map_add' := fun k l => (key _ (s k + s l) (by rw [hs, map_add, hs, hs])).trans (add_mul _ _ _) }
  have ιv : ∀ k, ι k = s k * t := fun _ => rfl
  have ιr : ∀ a, ι (r a) = a * t := fun a => key _ _ (hs _)
  have tt : t * t = 0 := ann t tm
  refine gAssemble g1 pe hg h1 h2 h3 h4 fd hp hB r rs ι (fun a k => ?_) (fun k l => ?_) (fun k l e => ?_)
    (fun g i j => ?_) w G H H'
  · rw [ιv, ιv, key _ (a * s k) (by rw [hs, map_mul, hs]), mul_assoc]
  · rw [ιv, ιv]
    linear_combination s k * s l * tt
  · have : (s k - s l) * t = 0 := by rw [sub_mul]; exact sub_eq_zero.2 e
    have v : r (s k - s l) = 0 := by
      refine (rk _).2 fun u => t0 ?_
      exact (u.mul_right_eq_zero).1 this
    rw [map_sub, hs, hs] at v
    exact sub_eq_zero.1 v
  · have a := congrArg (fun z => z.val i j) (congrFun e2 g)
    have b : (ρ g).val i j - (ρ' g).val i j ∈ Ideal.span {t} := by
      refine Ideal.Quotient.eq.1 (a.symm)
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.1 b
    exact ⟨r c, by rw [ιr, hc]⟩
end LocalGlobalTorsion.U.GradedRebase
end
end
section

open PadicHodge CharactersWithLocalConditions AutomorphyLiftingStatement IsLocalRing LocalGlobalTorsion.FontaineLaffailleDualNumbers₂ TotallyRealModularity.FontaineLaffaille TotallyRealModularity.FontaineLaffaille.i LocalGlobalTorsion.T.FontaineLaffailleCoverFactor

namespace LocalGlobalTorsion.T.GradedFontaineLaffailleUnramified
noncomputable section
variable {l : ℕ} [Fact l.Prime] {f n a N N' : ℕ} [NeZero f] {H : Subgroup (Γ l)} {d : Γ l → ZMod f}
  {s : ZMod f → Γ l}

def yPart (O : Type) [CommRing O] (d : Γ l → ZMod f) (s : ZMod f → Γ l) (y : Γ l →₀ O) (a c : ZMod f) : Γ l →₀ O :=
  Finsupp.mapDomain (fun g => (s a)⁻¹ * g * s c) (y.filter fun g => a = c + d g)

theorem yPart_supp {O : Type} [CommRing O] (hS : Sec H d s) (y : Γ l →₀ O) (a c : ZMod f) :
    ∀ g ∈ (yPart O d s y a c).support, g ∈ H := fun g hg => by
  classical
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support hg)
  rw [Finsupp.support_filter, Finset.mem_filter] at hx
  exact hS.mem hx.2

theorem repLinearCombination_induced_apply {O B : Type} [CommRing O] [CommRing B] [Algebra O B] {σ : Γ l → GL (Fin n) B}
    (e : Fin N ≃ InducedIndex f n) (hS : Sec H d s) (hom : BreuilKisin.Hom H σ) (y : Γ l →₀ O) (a c : ZMod f) (i k : Fin n) :
    lcM O (InducedGradedRep e hS hom) y (e.symm (a, i)) (e.symm (c, k)) = lcM O σ (yPart O d s y a c) i k := by
  classical
  induction y using Finsupp.induction_linear with
  | zero =>
    have : yPart O d s (0 : Γ l →₀ O) a c = 0 := by
      simp only [yPart]
      rw [Finsupp.filter_zero, Finsupp.mapDomain_zero]
    rw [this]; simp
  | add x y hx hy =>
    have : yPart O d s (x + y) a c = yPart O d s x a c + yPart O d s y a c := by
      simp only [yPart, Finsupp.filter_add, Finsupp.mapDomain_add]
    rw [map_add, Matrix.add_apply, hx, hy, this, map_add, Matrix.add_apply]
  | single g o =>
    by_cases h : a = c + d g
    · have : yPart O d s (Finsupp.single g o) a c = Finsupp.single ((s a)⁻¹ * g * s c) o := by
        simp only [yPart]
        rw [Finsupp.filter_single_of_pos (fun g => a = c + d g) h, Finsupp.mapDomain_single]
      rw [this]
      simp only [lcM, Finsupp.linearCombination_single, Matrix.smul_apply, inducedGradedRep_val, Matrix.submatrix_apply,
        Equiv.apply_symm_apply, InducedBlockMatrix₃, if_pos h]
    · have : yPart O d s (Finsupp.single g o) a c = 0 := by
        simp only [yPart]
        rw [Finsupp.filter_single_of_neg (fun g => a = c + d g) h, Finsupp.mapDomain_zero]
      rw [this]
      simp only [lcM, Finsupp.linearCombination_single, Matrix.smul_apply, inducedGradedRep_val, Matrix.submatrix_apply,
        Equiv.apply_symm_apply, InducedBlockMatrix₃, if_neg h, map_zero, Matrix.zero_apply, smul_zero]

theorem repLinearCombination_induced_eq_zero {O B C J : Type} [CommRing O] [CommRing B] [Algebra O B] [CommRing C] [Algebra O C]
    {τ : J → Γ l → GL (Fin n) C} {σ : Γ l → GL (Fin a) B} (e : Fin N ≃ InducedIndex f n) (e' : Fin N' ≃ InducedIndex f a)
    (hS : Sec H d s) (hτ : ∀ j, BreuilKisin.Hom H (τ j)) (hσ : BreuilKisin.Hom H σ)
    (rel : ∀ y : Γ l →₀ O, (∀ g ∈ y.support, g ∈ H) → (∀ j, lcM O (τ j) y = 0) → lcM O σ y = 0)
    (y : Γ l →₀ O) (hy : ∀ j, lcM O (InducedGradedRep e hS (hτ j)) y = 0) : lcM O (InducedGradedRep e' hS hσ) y = 0 := by
  refine Matrix.ext fun x z => ?_
  obtain ⟨⟨a', i⟩, rfl⟩ := e'.symm.surjective x
  obtain ⟨⟨c, k⟩, rfl⟩ := e'.symm.surjective z
  rw [repLinearCombination_induced_apply, rel _ (yPart_supp hS y a' c) fun j => Matrix.ext fun i' k' => ?_]
  · rfl
  · rw [← repLinearCombination_induced_apply e hS (hτ j), hy]; rfl

omit [NeZero f] in
theorem lift_gr {A A' : Type} [CommRing A] [IsLocalRing A] [CommRing A'] [Nontrivial A'] (φ : A →+* A')
    (hφ : Function.Surjective φ) {γ : Fin N → ZMod f} (X : GL (Fin N) A') (hX : GrX γ X) :
    ∃ X₀ : GL (Fin N) A, GrX γ X₀ ∧ Matrix.GeneralLinearGroup.map φ X₀ = X := by
  classical
  choose c hc using fun i j => hφ (X.val i j)
  let D : Matrix (Fin N) (Fin N) A := Matrix.of fun i j => if γ i = γ j + 1 then c i j else 0
  have e : D.map φ = X.val := Matrix.ext fun i j => by
    by_cases h : γ i = γ j + 1
    · simp [D, h, hc]
    · simp [D, h, hX i j h]
  have := IsLocalHom.of_surjective φ hφ
  have hu : IsUnit D := by
    rw [Matrix.isUnit_iff_isUnit_det, ← isUnit_map_iff φ, RingHom.map_det, RingHom.mapMatrix_apply, e,
      ← Matrix.isUnit_iff_isUnit_det]
    exact X.isUnit
  exact ⟨hu.unit, fun i j h => by simp [D, h], Units.ext e⟩

theorem relH {E : LocalLiftingRing.Cf l} (T : LocalLiftingRing.CompleteNoetherianLocalAlgebra E) {E' : PadicHodge.PadicCoeffField l} {J : Type} {n a : ℕ} (r : J → Rep n (Ol l))
    (r' : J → Γ l → GL (Fin n) (PadicHodge.OE E')) {k : Fld} {P : Ideal Zb} {jj : Qb →+* Ql l}
    (hr' : ∀ i, ∀ γ ∈ localGaloisComap jj k P, ∀ x x', (((r' i γ).val x x' : PadicHodge.OE E') : Ql l) = ((r i (res jj γ)).val x x' : Ql l))
    {ρ : Rep a T.R} (hQ : LocalGlobalTorsion.Quo (loc k P) T (Empty.elim : Empty → T.R) r (fun _ => Empty.elim) ρ)
    {D : Type} [CommRing D] (u : Ol l →+* D) (v : T.R →+* D) (c : LocalGlobalTorsion.Cmp T u v) {B : Type} [CommRing B]
    [Algebra (PadicHodge.OE E') B] (w : B →+* D) (hw : Function.Injective w) (v' : T.R →+* B)
    (hwv : ∀ t, w (v' t) = v t) (hwu : ∀ o, w (algebraMap _ B o) = u (iO E' o)) (y : Γ l →₀ PadicHodge.OE E')
    (hs : ∀ g ∈ y.support, g ∈ localGaloisComap jj k P) (hy : ∀ i, lcM (PadicHodge.OE E') (r' i) y = 0) :
    lcM (PadicHodge.OE E') (fun γ => Matrix.GeneralLinearGroup.map v' (ρ (res jj γ))) y = 0 := by
  classical
  let y2 : G →₀ MvPolynomial Empty (Ol l) :=
    Finsupp.mapDomain (res jj) (y.mapRange (fun o => MvPolynomial.C (iO E' o)) (by simp))
  have key : ∀ {M : Type} [AddCommMonoid M] (F : G → MvPolynomial Empty (Ol l) → M), (∀ g, F g 0 = 0) →
      (∀ g Q₁ Q₂, F g (Q₁ + Q₂) = F g Q₁ + F g Q₂) →
      y2.sum F = y.sum (fun γ o => F (res jj γ) (MvPolynomial.C (iO E' o))) := fun F h0 hadd => by
    rw [Finsupp.sum_mapDomain_index h0 hadd, Finsupp.sum_mapRange_index (fun γ => h0 _)]
  have eq0 := hQ D u v c y2 (fun g hg => by
      obtain ⟨γ, h1, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support hg)
      exact hs γ (Finsupp.support_mapRange h1)) (fun i => by
      rw [key _ (fun g => by simp) (fun g Q₁ Q₂ => by simp [add_smul])]
      refine Matrix.ext fun x x' => Subtype.ext ?_
      have := congrArg (fun M : Matrix (Fin n) (Fin n) (PadicHodge.OE E') => ((M x x' : PadicHodge.OE E') : Ql l)) (hy i)
      simp only [lcM, Finsupp.linearCombination_apply, Finsupp.sum] at this
      simp only [Finsupp.sum, MvPolynomial.eval_C]
      have e : ∀ γ ∈ y.support, ((((y γ • (r' i γ).val) x x' : PadicHodge.OE E')) : Ql l) =
          (((iO E' (y γ) • (r i (res jj γ)).val) x x' : Ol l) : Ql l) := fun γ hγ => by
        simp [hr' i γ (hs γ hγ), coe_iO_eq]
      simp only [Matrix.sum_apply] at this
      simp only [Matrix.sum_apply]
      rw [AddSubmonoidClass.coe_finsetSum] at this ⊢
      exact (Finset.sum_congr rfl fun γ hγ => (e γ hγ).symm).trans this)
  rw [key _ (fun g => by simp) (fun g Q₁ Q₂ => by simp [add_smul])] at eq0
  refine Matrix.ext fun x x' => hw ?_
  have := congrArg (fun M : Matrix (Fin a) (Fin a) D => M x x') eq0
  simp only [Finsupp.sum, MvPolynomial.eval₂_C, Matrix.sum_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul] at this
  simp only [lcM, Finsupp.linearCombination_apply, Finsupp.sum, Matrix.sum_apply, map_sum, Matrix.zero_apply, map_zero]
  simpa [Matrix.sum_apply, Algebra.smul_def, hwu, hwv] using this
end
end LocalGlobalTorsion.T.GradedFontaineLaffailleUnramified
end
section

open PadicHodge CharactersWithLocalConditions AutomorphyLiftingStatement IsLocalRing LocalGlobalTorsion.FontaineLaffailleDualNumbers₂ TotallyRealModularity.FontaineLaffaille TotallyRealModularity.FontaineLaffaille.i LocalGlobalTorsion.T.FontaineLaffailleCoverFactor PerfectRingCohomology
open scoped Matrix

namespace LocalGlobalTorsion.T.GradedFontaineLaffailleUnramified
noncomputable section
variable {l : ℕ} [Fact l.Prime] {f n N : ℕ} [NeZero f] {H : Subgroup (Γ l)} {d : Γ l → ZMod f}
  {s : ZMod f → Γ l}

theorem finrank_le_sum_finrank_blocks {K T : Type} [Field K] [AddCommGroup T] [Module K T] (e : Fin N ≃ InducedIndex f n)
    (S : Submodule K (Fin N → T)) (V : ZMod f → Submodule K (Fin n → T))
    (mem : ∀ x, x ∈ S ↔ ∀ a, (fun b => x (e.symm (a, b))) ∈ V a) :
    Module.finrank K S ≤ ∑ a, Module.finrank K (V a) := by
  let E : S ≃ₗ[K] ∀ a, V a :=
    { toFun := fun x a => ⟨_, (mem x).1 x.2 a⟩
      invFun := fun y => ⟨fun q => (y (e q).1).1 (e q).2, (mem _).2 fun a => by
        have : (fun b => (y (e (e.symm (a, b))).1).1 (e (e.symm (a, b))).2) = (y a).1 :=
          funext fun b => by rw [e.apply_symm_apply]
        rw [this]
        exact (y a).2⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun x => Subtype.ext (funext fun q => by simp)
      right_inv := fun y => funext fun a => Subtype.ext (funext fun b => by
        show (y (e (e.symm (a, b))).1).1 (e (e.symm (a, b))).2 = _
        rw [e.apply_symm_apply]) }
  refine E.finrank_eq.trans_le ?_
  by_cases fi : Module.Finite K (∀ a, V a)
  · have := fun a => Module.Finite.of_surjective (LinearMap.proj (R := K) (φ := fun a => V a) a)
      (Function.surjective_eval a)
    exact (Module.finrank_pi_fintype K).le
  · rw [Module.finrank_of_not_finite fi]; exact Nat.zero_le _

omit [NeZero f] in
theorem hodgeTate_of_fontaineLaffaille {E : PadicHodge.PadicCoeffField l} {h : ℕ} {X : GL (Fin N) (OE E)} {μ : Fin N → ℕ} {W : Γ l → GL (Fin N) (OE E)} {Y}
    (fd : FiniteDimensional ℚ_[l] E) (hh : h + 2 ≤ l) (F : TameTaylorWilesSystems.IsFontaineLaffaille (p := l) h X μ W Y) {K : Subgroup (Γ l)}
    (o : IsOpen (K : Set (Γ l))) : Crys K (toL W) ∧ ∀ γ i, Module.finrank (Qp l) (HodgeTateSpace K (toL W) γ i) =
      (Finset.univ.val.map fun a => (μ a : ℤ)).count i := by
  obtain ⟨c, dr, ht⟩ := TameTaylorWilesSystems.fontaineLaffailleCrystalline_holds l N h E X μ W Y fd hh F
  have r := local_properties_restrict_iso (local_admissibility_laws l) (H := ⊤) (ρ := toL W) (ρ' := toL W) (X := 1) o le_top (by simp)
  have htl := (local_admissibility_laws l).hodgeTateOfDeRham _ _ _ dr
  refine ⟨r.1 c, fun γ i => ?_⟩
  have h1 : HasHT ⊤ (toL W) γ (Finset.univ.val.map fun a => (μ a : ℤ)) := fun i => by
    have := (local_admissibility_laws l).dep N ⊤ (toL W) 1 γ trivial
    rw [one_mul] at this
    rw [ht i, this]
  exact (((r.2.2.2.1 htl).2 γ _).1 h1 i).symm

omit [NeZero f] in
theorem wt_blk {gr : Fin N → ZMod f} {b : Fin n → Fin N} (en : Enu gr b) (hH : ∀ g, g ∈ H ↔ d g = 0)
    (ho : IsOpen (H : Set (Γ l))) {E : PadicHodge.PadicCoeffField l} {h : ℕ} {X : GL (Fin N) (OE E)} {μ : Fin N → ℕ}
    {W : Γ l → GL (Fin N) (OE E)} {σ : Γ l → GL (Fin n) (OE E)} {Y} (fd : FiniteDimensional ℚ_[l] E) (hh : h + 2 ≤ l)
    (F : TameTaylorWilesSystems.IsFontaineLaffaille (p := l) h X μ W Y) (w : GrW d gr W) (bl : TotallyRealModularity.FontaineLaffaille.Blk d b W σ) :
    IsCrystallineWithWeights H (toL σ) {x | ∃ a, (μ a : ℤ) = x} := by
  classical
  obtain ⟨c, ht⟩ := hodgeTate_of_fontaineLaffaille fd hh F ho
  have c0 : IsCrystallineWithWeights H (toL W) {x | ∃ a, (μ a : ℤ) = x} := ⟨c, fun γ i hi => by
    rw [ht, Multiset.count_ne_zero] at hi
    simpa using hi⟩
  let ι : Matrix (Fin N) (Fin n) (Qp l) := Matrix.of fun i j => if i = b j then 1 else 0
  refine PhiModuleAlgebra.isCrystallineWithWeights_subrep (ι := ι) (l := ι.transpose) ?_ (fun g hg => ?_) c0
  · ext i j
    simp [ι, Matrix.mul_apply, Matrix.one_apply, en.1.eq_iff, eq_comm]
  · have h0 := (hH g).1 hg
    ext i j
    have e1 : ((toL W g).val * ι) i j = (toL W g).val i (b j) := by
      simp [ι, Matrix.mul_apply]
    rw [e1]
    by_cases hi : gr i = 0
    · obtain ⟨i', rfl⟩ := (en.2 i).1 hi
      have e2 : (ι * (toL σ g).val) (b i') j = (toL σ g).val i' j := by
        simp [ι, Matrix.mul_apply, en.1.eq_iff]
      rw [e2]
      show _ = ((OE E).val.toRingHom ((σ g).val i' j))
      rw [bl g h0]
      rfl
    · have e2 : (ι * (toL σ g).val) i j = 0 := by
        rw [Matrix.mul_apply]
        refine Finset.sum_eq_zero fun k _ => ?_
        have : i ≠ b k := fun h => hi ((en.2 i).2 ⟨k, h.symm⟩)
        simp [ι, this]
      rw [e2]
      show ((OE E).val.toRingHom ((W g).val i (b j))) = 0
      rw [w g i (b j) (by rw [h0, add_zero, (en.2 (b j)).2 ⟨j, rfl⟩]; exact hi)]
      simp

theorem induced_entry_eq_ite (hS : Sec H d s) (e : Fin N ≃ InducedIndex f n) {E : PadicHodge.PadicCoeffField l} {ρ0 : Γ l → GL (Fin n) (OE E)}
    (hom : BreuilKisin.Hom H ρ0) (g : Γ l) (a c : ZMod f) (i k : Fin n) :
    (toL (InducedGradedRep e hS hom) g).val (e.symm (a, i)) (e.symm (c, k)) =
      if a = c + d g then (toL ρ0 ((s a)⁻¹ * g * s c)).val i k else 0 := by
  show ((OE E).val.toRingHom ((InducedGradedRep e hS hom g).val _ _)) = _
  rw [inducedGradedRep_val]
  simp only [Matrix.submatrix_apply, Equiv.apply_symm_apply, InducedBlockMatrix₃]
  split_ifs <;> simp [toL]

theorem induced_mulVec_apply (hS : Sec H d s) (e : Fin N ≃ InducedIndex f n) {E : PadicHodge.PadicCoeffField l} {ρ0 : Γ l → GL (Fin n) (OE E)}
    (hom : BreuilKisin.Hom H ρ0) {g : Γ l} (hg : g ∈ H) {T : Type} [CommRing T] [Algebra (Qp l) T] (t : Fin N → T)
    (a : ZMod f) (b : Fin n) :
    ((toL (InducedGradedRep e hS hom) g).val.map (algebraMap _ T) *ᵥ t) (e.symm (a, b)) =
      ((toL ρ0 ((s a)⁻¹ * g * s a)).val.map (algebraMap _ T) *ᵥ fun k => t (e.symm (a, k))) b := by
  have h0 := (hS.ker g).1 hg
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply]
  rw [← e.symm.sum_comp, Fintype.sum_prod_type, Finset.sum_eq_single a]
  · simp only [induced_entry_eq_ite, h0, add_zero, if_true]
  · intro c _ hc
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [induced_entry_eq_ite, if_neg (by rw [h0, add_zero]; exact fun h => hc h.symm)]
    simp
  · simp

theorem wt_ind (hS : Sec H d s) (e : Fin N ≃ InducedIndex f n) {E : PadicHodge.PadicCoeffField l} {ρ0 : Γ l → GL (Fin n) (OE E)}
    (hom : BreuilKisin.Hom H ρ0) (ho : IsOpen (H : Set (Γ l))) (ht : IsHodgeTateLocal H (toL ρ0)) {h : ℕ} {X : GL (Fin N) (OE E)}
    {μ : Fin N → ℕ} {Y} (fd : FiniteDimensional ℚ_[l] E) (hh : h + 2 ≤ l)
    (F : TameTaylorWilesSystems.IsFontaineLaffaille (p := l) h X μ (InducedGradedRep e hS hom) Y) {S : Set ℤ} (wS : Wt H (toL ρ0) S) (i : Fin N) : (μ i : ℤ) ∈ S := by
  have h1 := (hodgeTate_of_fontaineLaffaille fd hh F ho).2 1 (μ i)
  have h2 : (Finset.univ.val.map fun a => (μ a : ℤ)).count (μ i : ℤ) ≠ 0 :=
    Multiset.count_ne_zero.2 (Multiset.mem_map.2 ⟨i, Finset.mem_univ_val i, rfl⟩)
  rw [← h1] at h2
  let σa : ZMod f → LRep l n := fun a g => toL ρ0 ((s a)⁻¹ * g * s a)
  have le := finrank_le_sum_finrank_blocks e (HodgeTateSpace H (toL (InducedGradedRep e hS hom)) 1 (μ i)) (fun a => HodgeTateSpace H (σa a) 1 (μ i)) fun x => by
    constructor
    · intro hx a
      refine ⟨fun g hg => funext fun b => ?_, fun c hc k => hx.2 c hc _⟩
      have := congrFun (hx.1 g hg) (e.symm (a, b))
      rw [Pi.smul_apply, induced_mulVec_apply hS e hom hg] at this
      exact this
    · intro hx
      refine ⟨fun g hg => funext fun q => ?_, fun c hc q => ?_⟩
      · obtain ⟨⟨a, b⟩, rfl⟩ := e.symm.surjective q
        rw [Pi.smul_apply, induced_mulVec_apply hS e hom hg]
        exact congrFun ((hx a).1 g hg) b
      · obtain ⟨⟨a, b⟩, rfl⟩ := e.symm.surjective q
        exact (hx a).2 c hc b
  obtain ⟨a, ha⟩ : ∃ a, Module.finrank (Qp l) (HodgeTateSpace H (σa a) 1 (μ i : ℤ)) ≠ 0 := by
    by_contra hn
    have hn' : ∀ a, Module.finrank (Qp l) (HodgeTateSpace H (σa a) 1 (μ i : ℤ)) = 0 := fun a => by_contra fun h => hn ⟨a, h⟩
    simp only [hn', Finset.sum_const_zero] at le
    omega
  have m : ∀ g ∈ H, (s a)⁻¹ * g * s a ∈ H := fun g hg => hS.mem (by rw [(hS.ker g).1 hg, add_zero])
  have r := (local_admissibility_laws l).res n H H (toL ρ0) (σa a) 1 (s a) ho m (fun g _ => by simp [σa])
  obtain ⟨M, -, hM⟩ := ht.2 (1 * s a)
  have := ((r.2.2.2.1 ht).2 1 M).1 hM (μ i)
  exact wS (1 * s a) (μ i) (by rw [← hM (μ i), this]; exact ha)
end
end LocalGlobalTorsion.T.GradedFontaineLaffailleUnramified
end
section

open PadicHodge CharactersWithLocalConditions AutomorphyLiftingStatement IsLocalRing LocalGlobalTorsion.T.FontaineLaffailleCoverFactor TotallyRealModularity.FontaineLaffaille TotallyRealModularity.FontaineLaffaille.i

namespace LocalGlobalTorsion.T.GradedFontaineLaffailleUnramified
noncomputable section
variable {l : ℕ} [Fact l.Prime] {E : LocalLiftingRing.Cf l}

theorem covH (fd : FiniteDimensional ℚ_[l] E) (T : LocalLiftingRing.CompleteNoetherianLocalAlgebra E) [Finite T.R] {n : ℕ} {k : Fld} {P : Ideal Zb}
    {j : Qb →+* Ql l} (a : LocalLiftingRing.At l k P) (hj : Ind j P) {ρb : Rep n (kl l)} {ρ : Rep n T.R}
    (hL : LocalLiftingRing.IsLift E (loc k P) ρb (maximalIdeal T.R) ρ) {Sp : Rep n (Ol l) → Prop}
    {A B S : Type} [CommRing A] [Algebra ℤ_[l] A] (hA : TameTaylorWilesSystems.IsFiniteLocalPadicAlgebra l A) [CommRing B] [Finite S] [Nonempty S]
    (ι : A →+* (S → Ql l)) (hι : Function.Injective ι) (aO : LocalLiftingRing.OE E →+* A)
    (hz : ∀ z : ℤ_[l], ∃ o : LocalLiftingRing.OE E, algebraMap ℤ_[l] A z = aO o ∧ (o : Ql l) = algebraMap ℤ_[l] (Ql l) z)
    (hιa : ∀ o s, ι (aO o) s = o) (f : A →+* B) (v : T.R →+* B) (hv : Function.Injective v)
    (hfv : ∀ t, ∃ c, f c = v t) (hfa : ∀ o, f (aO o) = v (algebraMap _ _ o))
    (hnil : ∀ c, IsNilpotent (f c) → ∀ s, ‖ι c s‖ < 1) (σt : Γ l → GL (Fin n) A)
    (hom : BreuilKisin.Hom (localGaloisComap j k P) σt) (cts : BreuilKisin.IsPadicContinuousAtOne (localGaloisComap j k P) σt)
    (hσ : ∀ γ ∈ localGaloisComap j k P, Matrix.GeneralLinearGroup.map f (σt γ) = Matrix.GeneralLinearGroup.map v (ρ (res j γ)))
    (pt : ∀ (E'' : PadicHodge.PadicCoeffField l) (y : A →ₐ[ℤ_[l]] PadicHodge.OE E'') (s : Rep n (Ol l)), FiniteDimensional ℚ_[l] E'' →
      (∀ γ ∈ localGaloisComap j k P, toL (BreuilKisin.psh y.toRingHom σt) γ = localPullbackRep j s γ) → Sp s) :
    LocalGlobalTorsion.Cov (loc k P) ρb Sp T ρ := by
  have := hA.1
  have hT : IsNilpotent (maximalIdeal T.R) := by
    obtain ⟨N, hN⟩ := IsArtinianRing.isNilpotent_jacobson_bot (R := T.R)
    rw [IsLocalRing.jacobson_eq_maximalIdeal _ bot_ne_top] at hN
    exact ⟨N, hN⟩
  obtain ⟨e, he⟩ := nil_max T (l_max T)
  obtain ⟨C, κ, φ, κi, φs, fC, hφ, κC, κa, red0, κint⟩ :=
    mkC fd T ι hι aO (fun z => (hz z).imp fun _ h => h.1) hιa f v hv hfv hfa hnil hT
  have rg : ∀ x ∈ loc k P, res j (Function.invFun (res j) x) = x := fun x hx =>
    Function.invFun_eq (by
      have : x ∈ (res j).range := by rw [(trans l).range P j hj]; exact hx.1
      exact this)
  have m : ∀ g ∈ loc k P, Function.invFun (res j) g ∈ localGaloisComap j k P := fun g hg => by
    change res j _ ∈ loc k P
    rwa [rg g hg]
  have ent : ∀ γ, ∃ M : GL (Fin n) C.R, γ ∈ localGaloisComap j k P → Matrix.GeneralLinearGroup.map κ M = σt γ := fun γ => by
    by_cases hγ : γ ∈ localGaloisComap j k P
    · obtain ⟨M, hM⟩ := fac_GL κ κi (σt γ) (fun i i' => κC _ ⟨(ρ (res j γ)).val i i', by
        simpa using congrArg (fun M : GL (Fin n) B => M.val i i') (hσ γ hγ)⟩) (fun i i' => κC _ ⟨(ρ (res j γ))⁻¹.val i i', by
        have := congrArg (fun M : GL (Fin n) B => M⁻¹.val i i') (hσ γ hγ)
        simpa [← map_inv] using this⟩)
      exact ⟨M, fun _ => hM⟩
    · exact ⟨1, fun h => (hγ h).elim⟩
  choose σ' hσ' using ent
  let σ : Rep n C.R := fun g => σ' (Function.invFun (res j) g)
  have ev : ∀ g ∈ loc k P, ∀ i i', φ ((σ g).val i i') = (ρ g).val i i' := fun g hg i i' => hv (by
    rw [hφ, show κ ((σ g).val i i') = (σt (Function.invFun (res j) g)).val i i' from
      congrArg (fun M : GL (Fin n) A => M.val i i') (hσ' _ (m g hg))]
    have := congrArg (fun M : GL (Fin n) B => M.val i i') (hσ (Function.invFun (res j) g) (m g hg))
    simp only [Matrix.GeneralLinearGroup.map_apply, RingHom.mapMatrix_apply, Matrix.map_apply] at this
    rw [this, rg g hg])
  refine ⟨C, φ, σ, φs, fC, ⟨fun x hx y hy => ?_, fun N => ?_, fun g hg i i' => ?_⟩, fun g hg => ?_, fun c hc => red0 c hc,
    fun y s hy => ?_⟩
  · refine inj_GL κ κi ?_
    show Matrix.GeneralLinearGroup.map κ (σ' (Function.invFun (res j) (x * y))) =
      Matrix.GeneralLinearGroup.map κ (σ' (Function.invFun (res j) x) * σ' (Function.invFun (res j) y))
    rw [TameTaylorWilesSystems.FontaineLaffailleLifts.invFun_mul hj hx hy, map_mul, hσ' _ (mul_mem (m x hx) (m y hy)), hσ' _ (m x hx), hσ' _ (m y hy),
      hom _ (m x hx) _ (m y hy)]
  · obtain ⟨U, hU, hU'⟩ := cts (N + e)
    obtain ⟨k', -, fk', hk'⟩ := ((trans l).op P j k hj a.1).2.2 U hU
    refine ⟨Gal k', (IntermediateField.fixingSubgroup_isOpen k').mem_nhds (one_mem _), fun g hg hH i i' => ?_⟩
    have hγ : Function.invFun (res j) g ∈ U := hk' (show res j _ ∈ loc k' P by
      rw [rg g hH]; exact ⟨hH.1, hg⟩)
    obtain ⟨d, hd'⟩ := hU' _ hγ (m g hH) i i'
    obtain ⟨r, hr⟩ := κC ((l : A) ^ e * d) ⟨0, by
      rw [map_zero, map_mul, map_pow, map_natCast, ← map_natCast v, ← map_pow, he, map_zero, zero_mul]⟩
    have : ((σ g).val - 1) i i' = (l : C.R) ^ N * r := κi (by
      rw [map_mul, map_pow, map_natCast, hr, ← mul_assoc, ← pow_add, ← hd']
      have := congrArg (fun M : GL (Fin n) A => M.val i i') (hσ' (Function.invFun (res j) g) (m g hH))
      simp only [Matrix.GeneralLinearGroup.map_apply, RingHom.mapMatrix_apply, Matrix.map_apply] at this
      simp [Matrix.sub_apply, Matrix.one_apply, ← this, apply_ite κ, σ])
    rw [this]
    exact Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow (l_max C) N)
  · obtain ⟨o, h1, h2⟩ := hL.red g hg i i'
    refine ⟨o, ?_, h2⟩
    by_contra hn
    have hu := (IsLocalRing.notMem_maximalIdeal.1 hn).map φ
    rw [map_sub, AlgHom.commutes, ev g hg] at hu
    exact (IsLocalRing.mem_maximalIdeal _).1 h1 hu
  · exact Units.ext (Matrix.ext fun i i' => ev g hg i i')
  · obtain ⟨z, hzκ⟩ := ext_pt κ κi κint (y : C.R →+* Ql l)
    have yc : ∀ z0 : ℤ_[l], z (algebraMap ℤ_[l] A z0) = algebraMap ℤ_[l] (Qp l) z0 := fun z0 => by
      obtain ⟨o, ho, ho'⟩ := hz z0
      rw [ho, ← κa, hzκ]
      simp only [RingHom.coe_coe, AlgHom.commutes]
      exact ho'
    let yt : A →ₐ[ℤ_[l]] Qp l := ⟨z, yc⟩
    obtain ⟨E'', y', fd'', hy'⟩ := pt_fin yt
    refine pt E'' y' s fd'' fun γ hγ => Units.ext (Matrix.ext fun i i' => ?_)
    have hres : res j γ ∈ loc k P := hγ
    have h1 := congrArg (fun M : GL (Fin n) (Ql l) => M.val i i') (hy (res j γ) hres)
    have h2 := congrArg (fun M : GL (Fin n) A => M.val i i') (hσ' γ hγ)
    simp only [Matrix.GeneralLinearGroup.map_apply, RingHom.mapMatrix_apply, Matrix.map_apply] at h2
    change ((y' ((σt γ).val i i') : PadicHodge.OE E'') : Qp l) = (gen s (res j γ)).val i i'
    have h3 : σ (res j γ) = σ' γ := by simp only [σ, TameTaylorWilesSystems.FontaineLaffailleLifts.invFun_res]
    rw [hy', ← h1, ← h2]
    show z (κ _) = y ((σ (res j γ)).val i i')
    rw [h3]
    exact hzκ _

variable {f n N : ℕ} [NeZero f] {H : Subgroup (Γ l)} {d : Γ l → ZMod f}

omit [NeZero f] in
theorem block_hom_and_continuous {A : Type} [CommRing A] [Algebra ℤ_[l] A] {gr : Fin N → ZMod f} {b : Fin n → Fin N}
    (en : Enu gr b) (hH : ∀ g, g ∈ H ↔ d g = 0) {W : Γ l → GL (Fin N) A} {τ : Γ l → GL (Fin n) A}
    (wh : BreuilKisin.Hom ⊤ W) (wc : BreuilKisin.IsPadicContinuousAtOne ⊤ W) (w : GrW d gr W) (bl : TotallyRealModularity.FontaineLaffaille.Blk d b W τ) : BreuilKisin.Hom H τ ∧ BreuilKisin.IsPadicContinuousAtOne H τ := by
  refine ⟨fun x hx y hy => Units.ext ?_, fun M => ?_⟩
  · rw [Units.val_mul, bl _ ((hH _).1 (mul_mem hx hy)), bl _ ((hH _).1 hx), bl _ ((hH _).1 hy),
      wh x trivial y trivial, Units.val_mul, TotallyRealModularity.FontaineLaffaille.m.sub_mul en _ _ (.inl (TotallyRealModularity.FontaineLaffaille.m.deg0 w ((hH _).1 hx)))]
  · obtain ⟨U, hU, c⟩ := wc M
    refine ⟨U, hU, fun g hg hg' i j => ?_⟩
    rw [bl g ((hH _).1 hg'), ← Matrix.submatrix_one _ en.1]
    exact c g hg trivial _ _
end
end LocalGlobalTorsion.T.GradedFontaineLaffailleUnramified
end
section

open PadicHodge CharactersWithLocalConditions AutomorphyLiftingStatement IsLocalRing LocalGlobalTorsion.FontaineLaffailleDualNumbers₂ LocalGlobalTorsion.T.FontaineLaffailleCoverFactor TotallyRealModularity.FontaineLaffaille TotallyRealModularity.FontaineLaffaille.i

namespace LocalGlobalTorsion.T.GradedFontaineLaffailleUnramified
noncomputable section
variable {l : ℕ} [Fact l.Prime] {f a N : ℕ} [NeZero f] {H : Subgroup (Γ l)} {d : Γ l → ZMod f}
  {s : ZMod f → Γ l}

theorem mu_of (hS : Sec H d s) (e : Fin N ≃ InducedIndex f a) {E' : PadicHodge.PadicCoeffField l} [FiniteDimensional ℚ_[l] E'] {h : ℕ} (hl : 4 * h + 7 ≤ l) {B : Type}
    [CommRing B] [Algebra ℤ_[l] B] [IsLocalRing B] [Finite B] (oB : OE E' →ₐ[ℤ_[l]] B)
    (hos : ∀ b, ∃ o, ¬ IsUnit (b - oB o)) {ρ0 : Γ l → GL (Fin a) (OE E')} (h0 : BreuilKisin.Hom H ρ0)
    {σB : Γ l → GL (Fin a) B} (hB : BreuilKisin.Hom H σB)
    (hred : ∀ t ∈ H, ∀ i k, ¬ IsUnit ((σB t).val i k - oB ((ρ0 t).val i k))) {X : GL (Fin N) B} {μ : Fin N → ℕ} {Y}
    (FB : TameTaylorWilesSystems.IsFontaineLaffaille (p := l) h X μ (InducedGradedRep e hS hB) Y) (hF : IsFontaineLaffailleRep (p := l) h (InducedGradedRep e hS h0)) :
    ∃ X' Y', TameTaylorWilesSystems.IsFontaineLaffaille (p := l) h X' μ (InducedGradedRep e hS h0) Y' := by
  let K := ResidueField B
  have finK : Finite K := Finite.of_surjective (residue B) residue_surjective
  let qB : B →ₐ[ℤ_[l]] K := IsScalarTower.toAlgHom ℤ_[l] B K
  let q : OE E' →ₐ[ℤ_[l]] K := qB.comp oB
  have qz : ∀ b, ¬ IsUnit b → qB b = 0 := fun b hb => (residue_eq_zero_iff b).2 hb
  have hs : Function.Surjective q := fun x => by
    obtain ⟨b, rfl⟩ := residue_surjective x
    obtain ⟨o, ho⟩ := hos b
    refine ⟨o, ?_⟩
    have := qz _ ho
    rw [map_sub, sub_eq_zero] at this
    exact this.symm
  have eq : BreuilKisin.psh qB.toRingHom (InducedGradedRep e hS hB) = BreuilKisin.psh q.toRingHom (InducedGradedRep e hS h0) :=
    funext fun g => Units.ext (Matrix.ext fun x z => by
      show qB ((InducedGradedRep e hS hB g).val x z) = q ((InducedGradedRep e hS h0 g).val x z)
      rw [inducedGradedRep_val, inducedGradedRep_val]
      simp only [Matrix.submatrix_apply, InducedBlockMatrix₃]
      split_ifs with hc
      · have := qz _ (hred _ (hS.mem hc) (e x).2 (e z).2)
        rw [map_sub, sub_eq_zero] at this
        exact this
      · simp)
  have F0 := TameTaylorWilesSystems.AinfFrobeniusEquations.IsFontaineLaffaille.map qB FB
  rw [eq] at F0
  obtain ⟨X', Y', F', -, -⟩ := rebase_holds l h N (OE E') K q (InducedGradedRep e hS h0) _ μ _ ⟨W.fin_OE E', TameTaylorWilesSystems.FontaineLaffailleLifts.locO E'⟩ finK hl hs hF F0
  exact ⟨X', Y', F'⟩

theorem adm_inc {E E' : PadicHodge.PadicCoeffField l} (le : E ≤ E') (fd : FiniteDimensional ℚ_[l] E) (fd' : FiniteDimensional ℚ_[l] E')
    {n : ℕ} {ρ : Γ l → GL (Fin n) (OE E)} {K : Subgroup (Γ l)} {h : ℕ} (r : IsRepL K (toL ρ)) (ad : BreuilKisin.IsCrystallineWithBasis K ρ h) :
    IsRepL K (toL (BreuilKisin.psh (inc le).toRingHom ρ)) ∧ BreuilKisin.IsCrystallineWithBasis K (BreuilKisin.psh (inc le).toRingHom ρ) h := by
  have e : toL (BreuilKisin.psh (inc le).toRingHom ρ) = toL ρ := funext fun g => Units.ext (Matrix.ext fun _ _ => rfl)
  have r' : IsRepL K (toL (BreuilKisin.psh (inc le).toRingHom ρ)) := e ▸ r
  exact ⟨r', (BreuilKisin.int' l E' n h _ _ fd' r').2 (e ▸ (BreuilKisin.int' l E n h _ ρ fd r).1 ad)⟩

theorem not_isUnit_entry_sub_algebraMap {E : LocalLiftingRing.Cf l} (T : LocalLiftingRing.CompleteNoetherianLocalAlgebra E) [Finite T.R] {E' : PadicHodge.PadicCoeffField l} (hle : E ≤ E') {D : Type} [CommRing D]
    (u : Ol l →+* D) (v : T.R →+* D) (c : LocalGlobalTorsion.Cmp T u v) {B : Type} [CommRing B] [Nontrivial B] [Algebra (PadicHodge.OE E') B]
    (w : B →+* D) (hw : Function.Injective w) (v' : T.R →+* B) (hwv : ∀ t, w (v' t) = v t)
    (hwu : ∀ o, w (algebraMap _ B o) = u (iO E' o)) {a : ℕ} {ρ : Rep a T.R} {ρb : Rep a (kl l)} {k : Fld}
    {P : Ideal Zb} {jj : Qb →+* Ql l} {s₀ : Rep a (Ol l)}
    (hL : LocalLiftingRing.IsLift E (loc k P) ρb (maximalIdeal T.R) ρ) (hs0 : s₀ ∈ LocalLiftingRing.Lifts (loc k P) ρb)
    {ρ0 : Γ l → GL (Fin a) (OE E')} (e0 : ∀ γ ∈ localGaloisComap jj k P, toL ρ0 γ = localPullbackRep jj s₀ γ)
    {t : Γ l} (ht : t ∈ localGaloisComap jj k P) (i i' : Fin a) :
    ¬ IsUnit ((Matrix.GeneralLinearGroup.map v' (ρ (res jj t))).val i i' - algebraMap _ B ((ρ0 t).val i i')) := by
  have ht' : res jj t ∈ loc k P := ht
  obtain ⟨o, h1, h2⟩ := hL.red _ ht' i i'
  have hl : IsNilpotent (l : D) := by simpa using (nil_max T (l_max T)).map v
  have e1 : v' (algebraMap _ _ o) = algebraMap _ B (dO hle o) := hw (by rw [hwu, hwv]; exact (c o).symm)
  have n1 : IsNilpotent (v' ((ρ (res jj t)).val i i' - algebraMap _ _ o)) := (nil_max T h1).map v'
  have hn : ‖((dO hle o - (ρ0 t).val i i' : PadicHodge.OE E') : Ql l)‖ < 1 := by
    have h3 : (((ρ0 t).val i i' : OE E') : Ql l) = ((s₀ (res jj t)).val i i' : Ol l) :=
      congrArg (fun M : GL (Fin a) (Ql l) => M.val i i') (e0 t ht)
    show ‖(o : Ql l) - (((ρ0 t).val i i' : OE E') : Ql l)‖ < 1
    rw [h3]
    exact TameTaylorWilesSystems.FontaineLaffailleLifts.norm_red (x := Subring.inclusion (show LocalLiftingRing.OE E ≤ (Ol l).toSubring from inf_le_right) o)
      (h2.trans (congrArg (fun M : GL (Fin a) (kl l) => M.val i i') (hs0.2 _ ht')).symm)
  have n2 : IsNilpotent (algebraMap _ B (dO hle o - (ρ0 t).val i i')) :=
    (IsNilpotent.map_iff hw).1 (by rw [hwu]; exact nil_u u hl hn)
  have e2 : (Matrix.GeneralLinearGroup.map v' (ρ (res jj t))).val i i' - algebraMap _ B ((ρ0 t).val i i') =
      v' ((ρ (res jj t)).val i i' - algebraMap _ _ o) + algebraMap _ B (dO hle o - (ρ0 t).val i i') := by
    rw [map_sub, map_sub, e1]
    simp
  rw [e2]
  exact fun hu => hu.not_isNilpotent ((Commute.all _ _).isNilpotent_add n1 n2)
end
end LocalGlobalTorsion.T.GradedFontaineLaffailleUnramified
end
section

open PadicHodge CharactersWithLocalConditions AutomorphyLiftingStatement IsLocalRing LocalGlobalTorsion.FontaineLaffailleDualNumbers₂ LocalGlobalTorsion.T.FontaineLaffailleCoverFactor TotallyRealModularity.FontaineLaffaille TotallyRealModularity.FontaineLaffaille.i

namespace LocalGlobalTorsion.T.GradedFontaineLaffailleUnramified
noncomputable section
variable {l : ℕ} [Fact l.Prime] {f n a N : ℕ} [NeZero f] {H : Subgroup (Γ l)} {d : Γ l → ZMod f}
  {s : ZMod f → Γ l}

omit [NeZero f] in
theorem ex_sec (hadd : ∀ a b, d (a * b) = d a + d b) (hs : Function.Surjective d) (hk : ∀ g, g ∈ H ↔ d g = 0) :
    ∃ s, Sec H d s := by
  classical
  choose s0 hs0 using hs
  refine ⟨fun a => if a = 0 then 1 else s0 a, hadd, hk, fun a => ?_, if_pos rfl⟩
  have d1 : d 1 = 0 := by
    have := hadd 1 1
    rw [mul_one] at this
    exact left_eq_add.1 this
  by_cases h : a = 0
  · simp [h, d1]
  · simp [h, hs0]

theorem enu_of_equiv_Ix (e : Fin N ≃ InducedIndex f n) : Enu (fun i => (e i).1) (fun i => e.symm (0, i)) :=
  ⟨fun i j h => by simpa using h, fun i => ⟨fun h => ⟨(e i).2, by rw [← h]; simp⟩, by rintro ⟨j, rfl⟩; simp⟩⟩

theorem cov_G {E : LocalLiftingRing.Cf l} {k : Fld} (T : LocalLiftingRing.CompleteNoetherianLocalAlgebra E) [Finite T.R] (fd : FiniteDimensional ℚ_[l] E)
    {h : ℕ} {P : Ideal Zb} {ρb : Rep a (kl l)} {ρ : Rep a T.R} {jj : Qb →+* Ql l} (hjj : Ind jj P)
    (hl : 4 * h + 7 ≤ l) (hA : LocalLiftingRing.At l k P) (hL : LocalLiftingRing.IsLift E (loc k P) ρb (maximalIdeal T.R) ρ)
    (hH : ∀ g, g ∈ localGaloisComap jj k P ↔ d g = 0) (ho : IsOpen (localGaloisComap jj k P : Set (Γ l))) (hS : Sec (localGaloisComap jj k P) d s)
    (e : Fin N ≃ InducedIndex f a) {E' : PadicHodge.PadicCoeffField l} [FiniteDimensional ℚ_[l] E'] (hle : E ≤ E')
    {D : Type} [CommRing D] (u : Ol l →+* D) (v : T.R →+* D) (c : LocalGlobalTorsion.Cmp T u v)
    {B : Type} [CommRing B] [Algebra (PadicHodge.OE E') B] [Algebra ℤ_[l] B] [IsScalarTower ℤ_[l] (PadicHodge.OE E') B]
    (hB : IsFiniteLocalResidueAlgebra E' B) (w : B →+* D) (hw : Function.Injective w) (v' : T.R →+* B) (hv' : Function.Injective v')
    (hwv : ∀ t, w (v' t) = v t) (hwu : ∀ o, w (algebraMap _ B o) = u (iO E' o))
    (homB : BreuilKisin.Hom (localGaloisComap jj k P) fun γ => Matrix.GeneralLinearGroup.map v' (ρ (res jj γ)))
    {ε' : ZMod f → AinfWithCoefficients l (OE E')} (pe : Per d ε') {γ : Fin N → ZMod f} {XB : GL (Fin N) B}
    {μ : Fin N → ℕ} {YB : Matrix (Fin N) (Fin N) (AinfWithCoefficients l B)}
    (FB : IsGradedFontaineLaffaille h d (fun a => (mx (IsScalarTower.toAlgHom ℤ_[l] (PadicHodge.OE E') B)).R (ε' a)) (fun i => (e i).1) γ XB μ
      (InducedGradedRep e hS homB) YB) {S : Set ℤ} (hμ : ∀ i, (μ i : ℤ) ∈ S) :
    LocalGlobalTorsion.Cov (loc k P) ρb (LocalGlobalTorsion.T.CrystallineLiftsWeightsIn a h k P S) T ρ := by
  have := hB.2.1
  have hh : h + 2 ≤ l := by omega
  obtain ⟨Sx, _, Ct, fC, _, fs, _, hres⟩ := grid_property_holds l E' B inferInstance hB
  let _ : Algebra ℤ_[l] Ct := ((algebraMap (PadicHodge.OE E') Ct).comp (algebraMap ℤ_[l] (PadicHodge.OE E'))).toAlgebra
  have : IsScalarTower ℤ_[l] (PadicHodge.OE E') Ct := .of_algebraMap_eq fun _ => rfl
  have : IsNoetherianRing (PadicHodge.OE E') := isNoetherian_of_tower ℤ_[l] inferInstance
  have : Module.Finite (PadicHodge.OE E') Ct := Module.Finite.iff_fg.2 (IsNoetherian.noetherian (Subalgebra.toSubmodule Ct))
  have finC : TameTaylorWilesSystems.IsFiniteLocalPadicAlgebra l Ct := ⟨Module.Finite.trans (PadicHodge.OE E') Ct, ‹_›⟩
  let fZ : Ct →ₐ[ℤ_[l]] B := fC.restrictScalars ℤ_[l]
  let oC : OE E' →ₐ[ℤ_[l]] Ct := IsScalarTower.toAlgHom ℤ_[l] (PadicHodge.OE E') Ct
  have pC : Per d fun a => (mx oC).R (ε' a) := (TotallyRealModularity.FontaineLaffaille.eps l).2 f _ _ oC d ε' pe
  have eo : fZ.comp oC = IsScalarTower.toAlgHom ℤ_[l] (PadicHodge.OE E') B := AlgHom.ext fun o => fC.commutes o
  have eC : (fun a => (mx fZ).R ((mx oC).R (ε' a))) = fun a => (mx (IsScalarTower.toAlgHom ℤ_[l] (PadicHodge.OE E') B)).R (ε' a) :=
    funext fun a => by rw [mx_R_mx_R_eq_comp, eo]
  obtain ⟨Xt, gXt, hXt⟩ := lift_gr (fZ : Ct →+* B) fs XB FB.x
  have eX : Matrix.GeneralLinearGroup.map fZ.toRingHom Xt = XB := hXt
  subst eX
  obtain ⟨Wt, Yt, Gt, hW, -⟩ := ((TotallyRealModularity.FontaineLaffaille.gr1 l) f N h Ct B fZ d _ (fun i => (e i).1) γ Xt μ finC hh).2 fs
    inferInstance pC gXt _ YB (by rw [eC]; exact FB)
  obtain ⟨wh, wc, -⟩ := (TameTaylorWilesSystems.fLex l N h Ct Xt μ finC hh Gt.fl.le).2.1 Wt Yt Gt.fl
  have en := enu_of_equiv_Ix (f := f) e
  obtain ⟨τ, bτ⟩ := TotallyRealModularity.FontaineLaffaille.m.ex_blk en wh Gt.w
  obtain ⟨th, tc⟩ := block_hom_and_continuous en hH wh wc Gt.w bτ
  let aO : LocalLiftingRing.OE E →+* Ct := (algebraMap (PadicHodge.OE E') Ct).comp (dO hle)
  let ι : Ct →+* (Sx → Ql l) :=
    (RingHom.pi fun s => (PadicHodge.OE E').val.toRingHom.comp (Pi.evalRingHom _ s)).comp Ct.val.toRingHom
  have hι : Function.Injective ι := fun x y e => Subtype.ext (funext fun s => Subtype.ext (congrFun e s))
  have hfa : ∀ o, fC (aO o) = v' (algebraMap _ _ o) := fun o => hw (by
    rw [show fC (aO o) = algebraMap _ B (dO hle o) from fC.commutes _, hwu, hwv]
    exact c o)
  refine covH fd T hA hjj hL finC ι hι aO (exists_algebraMap_padicInt_eq_comp_dO hle Ct) (fun o s => rfl) fC v' hv'
    (fun t => fs (v' t)) hfa (fun c hc s => norm_lt_one_of_isNilpotent_map Ct (fC : Ct →+* B) hres c hc s) τ th tc ?_ ?_
  · intro g hg
    refine Units.ext (Matrix.ext fun i i' => ?_)
    have h0 := (hH g).1 hg
    have h1 := congrArg (fun M : GL (Fin N) B => M.val (e.symm (0, i)) (e.symm (0, i'))) (congrFun hW g)
    have h2 : (τ g).val i i' = (Wt g).val (e.symm (0, i)) (e.symm (0, i')) := congrFun (congrFun (bτ g h0) i) i'
    show fC ((τ g).val i i') = v' ((ρ (res jj g)).val i i')
    rw [h2]
    refine h1.trans ?_
    show (InducedGradedRep e hS homB g).val _ _ = _
    rw [inducedGradedRep_val]
    simp only [Matrix.submatrix_apply, Equiv.apply_symm_apply, InducedBlockMatrix₃, h0, add_zero, if_true, hS.one, inv_one, one_mul, mul_one]
    rfl
  · intro E'' y s₁ fd'' hs₁
    have F'' := TameTaylorWilesSystems.AinfFrobeniusEquations.IsFontaineLaffaille.map y Gt.fl
    have gw : GrW d (fun i => (e i).1) (BreuilKisin.psh y.toRingHom Wt) := fun g i j hij =>
      (congrArg y (Gt.w g i j hij)).trans (map_zero y)
    have bw : TotallyRealModularity.FontaineLaffaille.Blk d (fun i => e.symm (0, i)) (BreuilKisin.psh y.toRingHom Wt) (BreuilKisin.psh y.toRingHom τ) := fun g hg =>
      Matrix.ext fun i j => congrArg y (congrFun (congrFun (bτ g hg) i) j)
    obtain ⟨r, ad⟩ := block_lemma_of_isFontaineLaffaille hS ho en fd'' hh F'' gw bw
    have box : TameTaylorWilesSystems.Box a h k P s₁ := TotallyRealModularity.FontaineLaffaille.m.ofAd hA hjj fd'' r ad 1 fun g hg => by rw [hs₁ g hg]; simp
    have wt := wt_blk en hH ho fd'' hh F'' gw bw
    refine ⟨box, ?_⟩
    obtain ⟨cr, M, hM, -⟩ := box
    refine ⟨M, hM, fun j' hj' x hx => ?_⟩
    obtain ⟨g, eg⟩ := LarsenPink.exists_gal hjj.max hjj hj'
    obtain rfl : (g : Qp l →+* Qp l).comp jj = j' := RingHom.ext eg
    have hr := local_properties_restrict_iso (local_admissibility_laws l) (H := localGaloisComap jj k P) (ρ := localPullbackRep jj s₁) (ρ' := toL (BreuilKisin.psh y.toRingHom τ)) (X := 1) ho le_rfl
      (fun g hg => by rw [hs₁ g hg]; simp)
    have w' := ((hr.2.2.2.1 ((local_admissibility_laws l).hodgeTateOfDeRham _ _ _ (hM.2 jj hjj).1)).2 _ _).1 (hM.ht hjj g)
    obtain ⟨i, rfl⟩ := wt.2 g x (by rw [← w' x]; exact Multiset.count_ne_zero.2 hx)
    exact hμ i
end
end LocalGlobalTorsion.T.GradedFontaineLaffailleUnramified
end
section

open PadicHodge CharactersWithLocalConditions AutomorphyLiftingStatement IsLocalRing LocalGlobalTorsion.FontaineLaffailleDualNumbers₂ LocalGlobalTorsion.T.FontaineLaffailleCoverFactor TotallyRealModularity.FontaineLaffaille TotallyRealModularity.FontaineLaffaille.i

namespace LocalGlobalTorsion.T.GradedFontaineLaffailleUnramified
noncomputable section
variable {l : ℕ} [Fact l.Prime]

theorem covered_crystallineLiftsWeightsIn (hg : LocalGlobalTorsion.U.GradedSubquotientFontaineLaffaille l) {E : LocalLiftingRing.Cf l} {k : Fld} (T : LocalLiftingRing.CompleteNoetherianLocalAlgebra E) {n a h : ℕ} {J : Type} [Finite J]
    (r : J → Rep n (Ol l)) {P : Ideal Zb} {ρb : Rep a (kl l)} {ρ : Rep a T.R} {s₀ : Rep a (Ol l)} {S : Set ℤ}
    (hS : LocalGlobalTorsion.Std k T) (hl : 4 * h + 7 ≤ l) (hA : LocalLiftingRing.At l k P) (hi : Ine P ≤ Gal k)
    (hr : ∀ j, IsRep (loc k P) (r j) ∧ TameTaylorWilesSystems.Box n h k P (r j)) (hL : LocalLiftingRing.IsLift E (loc k P) ρb (maximalIdeal T.R) ρ)
    (hQ : LocalGlobalTorsion.Quo (loc k P) T (Empty.elim : Empty → T.R) r (fun _ => Empty.elim) ρ)
    (hs0 : s₀ ∈ LocalLiftingRing.Lifts (loc k P) ρb) (hB0 : LocalGlobalTorsion.T.CrystallineLiftsWeightsIn a h k P S s₀) :
    LocalGlobalTorsion.Cov (loc k P) ρb (LocalGlobalTorsion.T.CrystallineLiftsWeightsIn a h k P S) T ρ := by
  obtain ⟨-, fd, fT, -⟩ := hS
  have hh : h + 2 ≤ l := by omega
  obtain ⟨jj, hjj⟩ := TameTaylorWilesSystems.FontaineLaffailleLifts.ex_j hA
  have ho : IsOpen (localGaloisComap jj k P : Set (Γ l)) := ((trans l).op P jj k hjj hA.1).1
  have ine : ∀ g, Deg g 0 0 → g ∈ localGaloisComap jj k P := fun g hg => ⟨by
    have : res jj g ∈ (res jj).range := ⟨g, rfl⟩
    rwa [(trans l).range P jj hjj] at this, hi (((trans l).ine P jj g hjj).2 hg)⟩
  obtain ⟨f, _, d, E1, ε1, fd1, p1, sd, hH⟩ := (TotallyRealModularity.FontaineLaffaille.eps l).1 _ ho ine
  obtain ⟨s, hs⟩ := ex_sec p1.add sd hH
  choose Ei ρi lei fdi ei ri ai using fun i => TotallyRealModularity.FontaineLaffaille.m.toAd hjj (hr i).2 E1 fd1
  obtain ⟨Es, ρs, les, fds, es, rs, as⟩ := TotallyRealModularity.FontaineLaffaille.m.toAd hjj hB0.1 E1 fd1
  have : ∀ i, FiniteDimensional ℚ_[l] (Ei i) := fdi
  have := fds
  have := fd
  let E' : PadicHodge.PadicCoeffField l := (E ⊔ Es) ⊔ ⨆ i, Ei i
  have : FiniteDimensional ℚ_[l] (E ⊔ Es : PadicHodge.PadicCoeffField l) := IntermediateField.finiteDimensional_sup _ _
  have fd' : FiniteDimensional ℚ_[l] E' := IntermediateField.finiteDimensional_sup _ _
  have hle : E ≤ E' := le_sup_left.trans le_sup_left
  have hls : Es ≤ E' := le_sup_right.trans le_sup_left
  have hli : ∀ i, Ei i ≤ E' := fun i => (le_iSup Ei i).trans le_sup_right
  let r' : J → Γ l → GL (Fin n) (PadicHodge.OE E') := fun i => BreuilKisin.psh (PadicHodge.inc (hli i)).toRingHom (ρi i)
  have rep := fun i => adm_inc (hli i) (fdi i) fd' (ri i) (ai i)
  have hr' : ∀ i, ∀ γ ∈ localGaloisComap jj k P, ∀ x x', (((r' i γ).val x x' : PadicHodge.OE E') : Ql l) = ((r i (res jj γ)).val x x' : Ql l) :=
    fun i γ hγ x x' => congrArg (fun M : GL (Fin n) (Ql l) => M.val x x') (ei i γ hγ)
  let ρ0 : Γ l → GL (Fin a) (PadicHodge.OE E') := BreuilKisin.psh (PadicHodge.inc hls).toRingHom ρs
  have rep0 := adm_inc hls fds fd' rs as
  have e0 : ∀ γ ∈ localGaloisComap jj k P, toL ρ0 γ = localPullbackRep jj s₀ γ := fun γ hγ =>
    (Units.ext (Matrix.ext fun _ _ => rfl) : toL ρ0 γ = toL ρs γ).trans (es γ hγ)
  obtain ⟨ε', pe⟩ : ∃ ε' : ZMod f → AinfWithCoefficients l (OE E'), Per d ε' := ⟨_, (TotallyRealModularity.FontaineLaffaille.eps l).2 f _ _ (inc (les.trans hls)) d ε1 p1⟩
  let en : Fin (Fintype.card (InducedIndex f n)) ≃ InducedIndex f n := (Fintype.equivFin _).symm
  let ea : Fin (Fintype.card (InducedIndex f a)) ≃ InducedIndex f a := (Fintype.equivFin _).symm
  have homr := fun i => hom_of (rep i).1
  have hFL : ∀ i, IsFontaineLaffailleRep h (InducedGradedRep en hs (homr i)) := fun i =>
    TameTaylorWilesSystems.fLess' l _ h E' _ fd' hl (isRepL_top_toL_Wi _ hs (rep i).1 (homr i)) (AdmS_top_Wi _ hs (homr i) pe (rep i).2)
  have hom0 := hom_of rep0.1
  have hFL0 : IsFontaineLaffailleRep h (InducedGradedRep ea hs hom0) :=
    TameTaylorWilesSystems.fLess' l _ h E' _ fd' hl (isRepL_top_toL_Wi _ hs rep0.1 hom0) (AdmS_top_Wi _ hs hom0 pe rep0.2)
  obtain ⟨D, _, u, v, c, hv⟩ := LocalGlobalTorsion.T.exists_inj T fd
  have := fT
  obtain ⟨B, _, _, w, v', hw, hB, hwv, hwu⟩ := ex_B T hle u v c hv
  have := hB.1
  have := hB.2.1
  let : Algebra ℤ_[l] B := ((algebraMap (PadicHodge.OE E') B).comp (algebraMap ℤ_[l] (PadicHodge.OE E'))).toAlgebra
  have : IsScalarTower ℤ_[l] (PadicHodge.OE E') B := .of_algebraMap_eq fun _ => rfl
  have hv' : Function.Injective v' := fun x y e => hv (by rw [← hwv, ← hwv, e])
  let ρB : Γ l → GL (Fin a) B := fun γ => Matrix.GeneralLinearGroup.map v' (ρ (res jj γ))
  have homB : BreuilKisin.Hom (localGaloisComap jj k P) ρB := fun x hx y hy => by
    simp only [ρB, map_mul, hL.hom _ hx _ hy]
  have hsq := sq_B (LocalGlobalTorsion.FontaineLaffailleDualNumbers₂.subquotientClosure_holds l) (fun i => InducedGradedRep en hs (homr i)) (InducedGradedRep ea hs homB) hFL
    (fun i x y => inducedGradedRep_mul _ hs (homr i) x y) (fun x y => inducedGradedRep_mul _ hs homB x y)
    (fun y hy => repLinearCombination_induced_eq_zero en ea hs homr homB (fun y hs' hy' => relH T r r' hr' hQ u v c w hw v' hwv hwu y hs' hy') y hy)
  let oB : OE E' →ₐ[ℤ_[l]] B := IsScalarTower.toAlgHom ℤ_[l] (PadicHodge.OE E') B
  have pB : Per d fun a => (mx oB).R (ε' a) := (TotallyRealModularity.FontaineLaffaille.eps l).2 f _ _ oB d ε' pe
  have gB : GrW d (fun i => (ea i).1) (InducedGradedRep ea hs homB) := fun g i j hij => by
    rw [inducedGradedRep_val]
    exact if_neg hij
  obtain ⟨γ, XB, μ, YB, FB⟩ := hg h _ f E' B (InducedGradedRep ea hs homB) d _ (fun i => (ea i).1) fd' hl hB pB gB hsq
  have hred := fun t ht i i' => not_isUnit_entry_sub_algebraMap T hle u v c w hw v' hwv hwu hL hs0 e0 (t := t) ht i i'
  obtain ⟨X', Y', F'⟩ := mu_of hs ea hl oB (fun b => (hB.2.2 b)) hom0 homB hred FB.fl hFL0
  obtain ⟨cr, -⟩ := (BreuilKisin.int' l E' a h _ _ fd' rep0.1).1 rep0.2
  have ht0 := (local_admissibility_laws l).hodgeTateOfDeRham _ _ _ ((local_admissibility_laws l).cris_dR _ _ _ cr)
  obtain ⟨M, hM, hMS⟩ := hB0.2
  have wS : PerfectRingCohomology.Wt (localGaloisComap jj k P) (toL ρ0) S := fun g x hx => by
    have hq := local_properties_restrict_iso (local_admissibility_laws l) (H := localGaloisComap jj k P) (ρ := toL ρ0) (ρ' := localPullbackRep jj s₀) (X := 1) ho le_rfl
      (fun g hg => by rw [e0 g hg]; simp)
    have w' := ((hq.2.2.2.1 ht0).2 _ _).2 (hM.ht hjj g)
    exact hMS _ (LarsenPink.Ind.gal hjj g) x (Multiset.count_ne_zero.1 (by rw [w' x]; exact hx))
  have hμ : ∀ i, (μ i : ℤ) ∈ S := fun i => wt_ind hs ea hom0 ho ht0 fd' hh F' wS i
  exact cov_G T fd hjj hl hA hL hH ho hs ea hle u v c hB w hw v' hv' hwv hwu homB pe FB hμ
end
end LocalGlobalTorsion.T.GradedFontaineLaffailleUnramified
end
section

open Matrix PadicHodge PadicHodge.Z TameTaylorWilesSystems TameTaylorWilesSystems.AinfFrobeniusEquations TameTaylorWilesSystems.FontaineLaffailleLifts IsLocalRing TotallyRealModularity.FontaineLaffaille TotallyRealModularity.FontaineLaffaille.g LocalGlobalTorsion.FontaineLaffailleDualNumbers₂ LocalGlobalTorsion.FontaineLaffailleDualNumbers₂.FontaineLaffailleFiniteAlgebras

noncomputable section
namespace LocalGlobalTorsion.U.GradedRebase
variable {p : ℕ} [Fact p.Prime] {f : ℕ} [NeZero f] {N h : ℕ} {E : PadicCoeffField p}

theorem gMain (g1 : GradedDataPushAndLift p) (pe : UnramifiedPeriods p) (hg : GradedFontaineLaffailleData p) (h1 : SubquotientClosure p) (h2 : FiniteSubquotientIsQuotient p) (h3 : FontaineLaffailleFiniteFieldQuotient p) (h4 : FontaineLaffailleDualNumbers p)
    (h6 : FiniteFontaineLaffailleIsSubquotient p) (fd : FiniteDimensional ℚ_[p] E) (hp : 4 * h + 7 ≤ p) {d : Γ p → ZMod f} {gr : Fin N → ZMod f} :
    ∀ (C : ℕ) (B : Type) [CommRing B] [Algebra ℤ_[p] B] [Algebra (OE E) B] [IsScalarTower ℤ_[p] (OE E) B]
    (ρ : Γ p → GL (Fin N) B) (ε : ZMod f → AinfWithCoefficients p B), Nat.card B = C → IsFiniteLocalResidueAlgebra E B → Per d ε → GrW d gr ρ →
    IsFontaineLaffailleSubquotient h E (Fin N → B) (colAct ρ) → ∃ γ X μ Y, IsGradedFontaineLaffaille h d ε gr γ X μ ρ Y := by
  intro C
  induction C using Nat.strong_induction_on with
  | _ C ih =>
  intro B _ _ _ _ ρ ε hc hB P w H
  have fin := hB.1
  have loc := hB.2.1
  by_cases hm : maximalIdeal B = ⊥
  · have hF : IsField B := (IsLocalRing.isField_iff_maximalIdeal_eq).2 hm
    letI := hF.toField
    obtain ⟨X, μ, Y, F⟩ := fieldQ h2 h3 ρ fd hp fin H
    exact hg f N h B d ε gr X μ ρ Y ⟨Module.Finite.of_finite, loc⟩ FB.p_zero hp P F w
  · obtain ⟨t, t0, tm, ann⟩ := socle hm
    have hI : Ideal.span {t} ≠ ⊤ := fun e => tm (Ideal.span_singleton_eq_top.1 e)
    refine gStep g1 pe hg h1 h2 h3 h4 h6 fd hp hB (IsScalarTower.toAlgHom (OE E) B (ResidueField B))
      (residue_surjective) (fun x => ?_) t t0 tm ann ρ P w ?_ H
    · show residue B x = 0 ↔ _
      rw [residue_eq_zero_iff, mem_maximalIdeal]
      rfl
    · have s := Ideal.Quotient.mk_surjective (I := Ideal.span {t})
      refine ih _ ?_ (B ⧸ Ideal.span {t}) _ _ rfl (isFiniteLocalResidueAlgebra_quotient hB _ hI) (pe.2 f _ _ _ d ε P)
        (fun g i j c => ?_) ?_
      · by_contra hl
        have bj := Function.Surjective.bijective_of_nat_card_le s (by omega)
        exact t0 (bj.1 (by
          rw [map_zero]
          exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self t)))
      · show Ideal.Quotient.mkₐ ℤ_[p] (Ideal.span {t}) _ = 0
        rw [w g i j c, map_zero]
      · refine ((h1 h E).2.1 _ _ _ _ ((Ideal.Quotient.mkₐ (OE E) (Ideal.span {t})).toLinearMap.compLeft (Fin N))
          (fun g v => funext fun i => RingHom.map_mulVec (Ideal.Quotient.mk (Ideal.span {t})) (ρ g).val v i)).2
          (fun w => ?_) H
        choose b hb using fun j => s (w j)
        exact ⟨b, funext hb⟩
end LocalGlobalTorsion.U.GradedRebase

namespace LocalGlobalTorsion.U
theorem gradedSubquotientFontaineLaffaille_of_data (p : ℕ) [Fact p.Prime] (hg : GradedFontaineLaffailleData p) : GradedSubquotientFontaineLaffaille p := fun _ _ _ _ _ B _ _ _ _ ρ _ ε _ fd hp hB P w H =>
  GradedRebase.gMain (TotallyRealModularity.FontaineLaffaille.gr1 p) (TotallyRealModularity.FontaineLaffaille.eps p) hg (LocalGlobalTorsion.FontaineLaffailleDualNumbers₂.subquotientClosure_holds p) (LocalGlobalTorsion.FontaineLaffailleDualNumbers₂.finiteSubquotientIsQuotient_holds p) (LocalGlobalTorsion.FontaineLaffailleDualNumbers₂.quoK_holds p) (LocalGlobalTorsion.FontaineLaffailleDualNumbers₂.epsK_holds p)
    (LocalGlobalTorsion.FontaineLaffailleDualNumbers₂.finiteFontaineLaffailleIsSubquotient_of_closure₂ p (LocalGlobalTorsion.FontaineLaffailleDualNumbers₂.subquotientClosure_holds p)) fd hp _ B ρ ε rfl hB P w H
end LocalGlobalTorsion.U
end

end
section

namespace LocalGlobalTorsion.T

theorem torsionFontaineLaffailleUnramified_of_graded (hg : ∀ (p : ℕ) [Fact p.Prime], LocalGlobalTorsion.U.GradedSubquotientFontaineLaffaille p) : LocalGlobalTorsion.T.TorsionFontaineLaffailleUnramified :=
  fun l _ _ _ T _ _ _ _ _ r _ _ _ _ _ hS hl hA hi hr hL hQ hs0 hB =>
    GradedFontaineLaffailleUnramified.covered_crystallineLiftsWeightsIn (hg l) T r hS hl hA hi hr hL hQ hs0 hB

theorem fLtU_holds : LocalGlobalTorsion.T.TorsionFontaineLaffailleUnramified := torsionFontaineLaffailleUnramified_of_graded fun p _ => LocalGlobalTorsion.U.gradedSubquotientFontaineLaffaille_of_data p (LocalGlobalTorsion.U.gradedFontaineLaffailleData_holds p)

end LocalGlobalTorsion.T

end
