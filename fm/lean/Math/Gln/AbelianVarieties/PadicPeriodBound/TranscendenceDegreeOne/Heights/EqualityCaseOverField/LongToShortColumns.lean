import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Heights.EqualityCaseOverField.InducedPoints
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Heights.EqualityCaseOverField.ColumnAdditionCarry
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Analysis.Jets.ConstantMatrices

open Filter Topology Matrix Fintype NumberField
open scoped NNReal Kronecker
noncomputable section
namespace TranscendenceDegreeOne.E.ER
open AbcFoundations HCone HeightLimitLattices HeightLimitLattices.Gr HeightLimitLattices.WF FiniteLengthSystem PeriodBoundConeSystems JetModuleSystems Classical Lf FK
open MumfordTateTateForms.N (mx)
open JetModuleSystems.S MumfordTateTateForms.LG MumfordTateTateForms.LG.Raw Rc Cx TN
open JetTheory (NameSampleSpace Ren coord iv nm variableMap₂)
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid
section
variable {R I J B : Type} [CommRing R] [Fintype I] [Fintype J] [Fintype B] [DecidableEq B]
def bl (B : Type) [DecidableEq B] (t : Matrix (I × J) (I × J) R) : Matrix (I × J × B) (I × J × B) R := fun a b => if a.2.2 = b.2.2 then t (a.1, a.2.1) (b.1, b.2.1) else 0
theorem blockMatrix_mul_blockMatrix (t t' : Matrix (I × J) (I × J) R) : bl B t * bl B t' = bl B (t * t') := by
  ext a b
  simp only [bl, Matrix.mul_apply, Fintype.sum_prod_type, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  split_ifs <;> simp
theorem block_mapMatrix_prodMap_id (f : I → I) : bl B (mx R (Prod.map f (id : J → J))) = mx R (Prod.map f id) := by
  ext ⟨a, a', a''⟩ ⟨b, b', b''⟩
  by_cases a'' = b'' <;> simp [bl, mx, *]
theorem mk1 (f : I → J) : mx R f ⊗ₖ (1 : Matrix B B R) = mx R (Prod.map f id) := by rw [← MumfordTateTateForms.N.functionMatrix_id, MumfordTateTateForms.N.functionMatrix_kronecker]
theorem isUnit_functionMatrix_of_injective [DecidableEq I] {f : I → I} (h : f.Injective) : IsUnit (mx R f) := by
  obtain ⟨g, a, b⟩ := Function.bijective_iff_has_inverse.1 h.bijective_of_finite
  exact ⟨⟨mx R f, mx R g, by rw [MumfordTateTateForms.N.functionMatrix_mul_functionMatrix, b.comp_eq_id, MumfordTateTateForms.N.functionMatrix_id], by rw [MumfordTateTateForms.N.functionMatrix_mul_functionMatrix, a.comp_eq_id, MumfordTateTateForms.N.functionMatrix_id]⟩, rfl⟩
theorem alg {M M' : Type} [Monoid M] [Monoid M'] (f : M →* M') {t p : M} {s d d' : M'} (a : IsUnit t) (b : IsUnit p) (u : IsUnit d) (e : s * f t = d * s)
    (c : s * f p = f p * s) (h : f p * d = d * d' * f p) : ∃ t', IsUnit t' ∧ p * t = t * (t' * p) ∧ s * f t' = d' * s := by
  obtain ⟨t, rfl⟩ := a
  obtain ⟨p, rfl⟩ := b
  have q : (p * t : M) = t * ((t⁻¹ * p * t * p⁻¹ : Mˣ) * p) := by norm_cast; group
  refine ⟨_, Units.isUnit _, q, u.mul_left_cancel ((p.isUnit.map f).mul_right_cancel ?_)⟩
  rw [← mul_assoc d, ← e, mul_assoc s, mul_assoc s, ← map_mul, ← map_mul, mul_assoc, ← q, map_mul, ← mul_assoc, c, mul_assoc, e, ← mul_assoc, h]
  simp only [mul_assoc, c]
end
variable {K₀ : IntermediateField ℚ ℂ} {n g : ℕ} {Φ : Raw K₀ n g} {K : IntermediateField ℚ ℂ} [NumberField K]
  {A : Arith} {l k δ : ℕ} [Fact l.Prime] {Ax : Type} [Fintype Ax] [DecidableEq Ax] {c : Cx A Φ K l k δ Ax} {e : BoxSides c.b c.V}
theorem toUnit_val_eq_self {T : Type} [Monoid T] (u : Tˣ) : PeriodBoundGradedLattices.unitOrOne₂ u.1 = u := Units.ext (by rw [PeriodBoundGradedLattices.unitOrOne₂, dif_pos u.isUnit]; rfl)
abbrev F1 (c : Cx A Φ K l k δ Ax) := c.Fx.mul (one c.b)
def pF {j : ℕ} (f : (c.AffineMapsAtLevel j)ˣ ≃ (c.AffineMapsAtLevel j)ˣ) : c.Fx.ι j ≃ c.Fx.ι j := (c.eF j).trans (f.trans (c.eF j).symm)
def p1 {j : ℕ} (f : (c.AffineMapsAtLevel j)ˣ ≃ (c.AffineMapsAtLevel j)ˣ) : (F1 c).ι j ≃ (F1 c).ι j := (pF f).prodCongr (.refl _)
variable (e) in
def pA {j : ℕ} (f : (c.AffineMapsAtLevel j)ˣ ≃ (c.AffineMapsAtLevel j)ˣ) : (c.SideAuxiliaryType (one c.b) e).ι j ≃ (c.SideAuxiliaryType (one c.b) e).ι j := ((p1 f).prodCongr (.refl _)).prodCongr (.refl _)
variable (e) in
def ColumnIndexEquivalence : Eqv ((((one c.b).mul c.β).mul e.ix).mul c.Fx) (c.SideAuxiliaryType (one c.b) e) := fun _ =>
  ⟨fun x => (((x.2, x.1.1.1), x.1.1.2), x.1.2), fun x => (((x.1.1.2, x.1.2), x.2), x.1.1.1), fun _ => rfl, fun _ => rfl⟩
theorem operator_mapMatrix_of_equiv (f : ∀ j, (c.AffineMapsAtLevel j)ˣ ≃ (c.AffineMapsAtLevel j)ˣ) (u : X₁ e) : o₂ c.S e (ι := F1 c) (κ := F1 c) (fun j => mx K (p1 (f j))) u = c.S.op (fun j => mx K (pA e (f j))) u :=
  congrArg (c.S.op · u) (funext fun j => (congrArg (· ⊗ₖ _) (mk1 _)).trans (mk1 _))
theorem permMatrix_eq_mulRight {R : Type} [CommRing R] {j} (h : (c.AffineMapsAtLevel j)ˣ) : c.pm R h.1 = mx R (pF (.mulRight h)) := by rw [pm, toUnit_val_eq_self]; rfl
variable {N : c.PartialDegreeName c.V c.σU} {N' : ℕ → ℕ} {u : X₁ e} {r r' : ℕ → Ren} {D D' : ℕ → NameSampleSpace → ℤ} {i : ℕ} {μ : ℕ → ℕ}
abbrev fo (c : Cx A Φ K l k δ Ax) (j i : ℕ) : Fin (c.J j) := Fin.ofNat _ i
def ph (c : Cx A Φ K l k δ Ax) (i : ℕ) (μ : ℕ → ℕ) (j : ℕ) : (c.AffineMapsAtLevel j)ˣ ≃* (c.AffineMapsAtLevel j)ˣ := phi (x := (true, fo c j 0)) (y := (false, fo c j i)) (by simp) (μ j)
theorem fix_u (s : Spl c.S e u) (L : Lft N u) (dj : c.DisjointNames N.I (Base (c := c)))
    (kk : ∀ h, IsIdentityModOnWeightZero N' h → o₂ c.S e (ι := F1 c) (κ := F1 c) (fun j => c.pm K (h j).1 ⊗ₖ (1 : Matrix Unit Unit K)) u = u)
    (h : ∀ᶠ j in c.UU, (N' j ∣ c.μ () j ∧ 2 ≤ l ^ c.ν j ∧ l ^ c.ν j ∣ c.μ () j ^ 2) ∧
      Shf (r j) (fo c j 0) (fun ω => μ j * cz c j (false, fo c j i) ω) (D j) (ColumnNameSet c j) ∧ Shf (r' j) (fo c j 1) (D j) (D' j) (ColumnNameSet c j)) :
    o₂ c.S e (ι := F1 c) (κ := F1 c) (fun j => mx K (p1 (ph c i μ j).toEquiv)) (c.S.ren r u) = u := by
  obtain ⟨y, rfl, hy⟩ := ex_cm (S := c.S) (ColumnIndexEquivalence e) c.eF c.π (fun _ x => x.1.1.1) (fun _ _ _ => rfl) (fun _ h => pA e (.mulLeft h)) (fun _ _ _ _ => rfl) u s
    fun h => (operator_mapMatrix_of_equiv (fun j => .mulLeft (h j)) _).symm.trans (L.1 h)
  have W := lw c.S
  have R : ∀ (r : ℕ → Ren) (x : ℕ), (∀ᶠ j in c.UU, ∀ ω a, a ≠ cn' c j (true, fo c j x) → (r j).1 ω a = ω a) → c.S.ren r y = y := fun r x a => by
    have := L.2 (x + 1) r ((a.and dj).mono fun j a ω m q => a.1 ω m fun z => Finset.disjoint_left.1 a.2 q (columnNames_subset_base (z ▸ columnName_mem_columnNameSet _))) (a.mono fun j a =>
      ⟨fun α => funext fun ω => co_eq (a _ _ (column_name_ne_letter_name _ _).symm), fun s q => funext fun ω => columnValue_congr (s := (true, s.2)) (a _ _ (registerIndexMap_injective.ne fun z => by
        have : (s.2 : ℕ) = x % c.J j := congrArg (·.2.1) z
        have := Nat.mod_le x (c.J j)
        omega))⟩)
    rw [unt, hy, rename_induced_one_comm] at this
    exact cm_inj _ _ this
  have I : ∀ r : ℕ → Ren, c.S.ren r y = y → c.S.ren r⁻¹ y = y := fun r a => by rw [← congrArg (c.S.ren _) a, ← W.ren_mul, inv_mul_cancel, rename_one_eq_self₂]
  have P : ∀ h, IsIdentityModOnWeightZero N' h → c.S.ren (fun j => c.π j (h j)) y = y := fun h a => by
    have q := kk h a
    have o := op_cm (S := c.S) (ColumnIndexEquivalence e) (fun j => pA e (.mulRight (h j))) (fun j => pF (.mulRight (h j))) (fun _ _ _ => rfl) (fun j q => c.π j (c.eF j q)) y
    rw [show (fun j => c.pm K (h j).1 ⊗ₖ (1 : Matrix Unit Unit K)) = fun j => mx K (p1 (.mulRight (h j))) from funext fun j => by
      rw [permMatrix_eq_mulRight]; exact mk1 _, operator_mapMatrix_of_equiv] at q
    have t := rename_induced_rename (S := c.S) (ColumnIndexEquivalence e) (fun j q => c.π j (c.eF j q)) 1 (fun j => c.π j (h j)) y
    rw [rename_one_eq_self₂] at t
    refine cm_inj (ColumnIndexEquivalence e) _ (t.trans (Eq.trans ?_ (op_inj (UltrafilterModuleSystem.AsymptoticMatrixCondition.equiv _) (o.trans q.symm))))
    congr 1; funext j q; simp [pF]
  have t := rename_induced_rename (S := c.S) (ColumnIndexEquivalence e) (fun j q => c.π j (c.eF j q)) r 1 y
  rw [rename_one_eq_self₂] at t
  rw [operator_mapMatrix_of_equiv, t]
  refine Eq.trans (congrArg _ (cm_eq _ fun q => ?_)) (op_cm (ColumnIndexEquivalence e) _ (fun j => pF (ph c i μ j).toEquiv) (fun _ _ _ => rfl) _ y)
  have a := P (fun j => tw (fo c j 0) (fo c j 1) (c.eF j (q j))) (h.mono fun j h α => ⟨fun x => by simp [tw, Aff.tr], fun x =>
    (Nat.cast_dvd_cast h.1.1).mul_right _⟩)
  have a' := R r' 1 (h.mono fun _ h => h.2.2.off)
  rw [rename_congr_of_eventually_eq (g' := (fun j => c.π j (c.eF j (pF (ph c i μ j).toEquiv (q j)))) * (r' * (fun j => c.π j (tw (fo c j 0) (fo c j 1) (c.eF j (q j)))) * r'⁻¹ *
    (fun j => c.π j (tw (fo c j 0) (fo c j 1) (c.eF j (q j))))⁻¹) * r) (h.mono fun j h => ?_)]
  · rw [W.ren_mul, R r 0 (h.mono fun _ h => h.2.1.off), W.ren_mul, W.ren_mul, I _ a, W.ren_mul, I _ a', W.ren_mul, a, a']
  · simpa [pF, ph] using mul_inv_eq_iff_eq_mul.1 (conj_pi h.1.2.1 h.1.2.2 h.2.1 h.2.2 (by simp) (c.eF j (q j)))
variable (s : c.NodeClassWithJet)
def tu (x : Src) (j : ℕ) (σ : c.Gx.ι j) : (c.AffineMapsAtLevel j)ˣ := Aff.tr (s.tr x j σ).b
def dm (o : BoxSides c.b (Fin n)) (x : Src) (j : ℕ) (a : (JetIndexSet (one c.b) o).ι j) : (JetIndexSet (one c.b) o).ι j := (p1 (.mulRight (tu s x j a.2.1)) a.1, a.2)
theorem jet_one_matrix_eq_matrix (o x j) : (Matrix.of fun a b : (JetIndexSet (one c.b) o).ι j => if a.2.1 = b.2.1 then c.pm ℂ (s.tr x j a.2.1) a.1.1 b.1.1 *
    (jm (o.e j) ((1 : Mat (fun _ => MvPowerSeries (Fin n) K) (one c.b) (one c.b)) j a.1.2 b.1.2) a.2.2 b.2.2 : K) else 0) = mx ℂ (dm s o x j) := by
  ext ⟨⟨a, _⟩, σ, y⟩ ⟨⟨b, _⟩, σ', y'⟩
  have : ∀ σ, c.pm ℂ (s.tr x j σ) = _ := fun σ => permMatrix_eq_mulRight (tu s x j σ)
  by_cases p : σ = σ' <;> by_cases q : y = y' <;> simp [this, jm, mx, dm, p1, MvPowerSeries.coeff_monomial, Vl.mon_inj, Prod.ext_iff, p, q]
theorem long_short_column_map_eq_mul (j σ) : ph c i μ j (tu s (true, 0, 1) j σ) = tu s (false, i, μ) j σ * tu s (true, 0, 1) j σ := Units.ext (Aff.ext (mul_one _).symm (by
  show (_ * _) * _ = 1 * (_ * _) + _ * _
  rw [Matrix.one_mul, Matrix.mul_add, Matrix.mul_one, Matrix.mul_assoc, Matrix.sum_mul]
  simp [single_mul_single_same, mul_comm]))
theorem is_short {o t} (h : s.IsSheetwiseShift o (true, 0, 1) (M := one c.b) 1 t) : ∃ t', s.IsSheetwiseShift o (false, i, μ) (M := one c.b) 1 t' ∧ ∀ᶠ j in c.UU,
    mx K (Prod.map (p1 (ph c i μ j).toEquiv) id) * t j = t j * (t' j * mx K (Prod.map (p1 (ph c i μ j).toEquiv) id)) := by
  have m : ∀ {I : Type} (f : I → I), (mx K f).map (algebraMap K ℂ) = mx ℂ f := fun f => by ext; simp [mx, apply_ite]
  have : ∀ j, Nonempty (Matrix ((JetIndexSet (one c.b) o).ι j) ((JetIndexSet (one c.b) o).ι j) K) := fun _ => ⟨0⟩
  obtain ⟨t', a⟩ := (Filter.skolem (α := fun j => Matrix ((JetIndexSet (one c.b) o).ι j) ((JetIndexSet (one c.b) o).ι j) K)).1 (h.mono fun j h => alg (algebraMap K ℂ).mapMatrix.toMonoidHom (d' := mx ℂ (dm s o (false, i, μ) j)) h.1
    (isUnit_functionMatrix_of_injective ((p1 (ph c i μ j).toEquiv).injective.prodMap Function.injective_id)) (isUnit_functionMatrix_of_injective (f := dm s o (true, 0, 1) j) fun a b z => by
      obtain ⟨p, q⟩ := Prod.ext_iff.1 z
      exact Prod.ext ((p1 _).injective (p.trans (by rw [show a.2 = b.2 from q]; rfl))) q) (jet_one_matrix_eq_matrix s o _ j ▸ h.2) (by
      show _ * Matrix.map _ _ = Matrix.map _ _ * _
      rw [m, ← mk1, ← mul_kronecker_mul, ← mul_kronecker_mul]; simp) (by
      show Matrix.map _ _ * _ = _ * Matrix.map _ _
      rw [m, MumfordTateTateForms.N.functionMatrix_mul_functionMatrix, MumfordTateTateForms.N.functionMatrix_mul_functionMatrix, MumfordTateTateForms.N.functionMatrix_mul_functionMatrix]
      exact congrArg _ (funext fun a => by simp [dm, p1, pF, long_short_column_map_eq_mul, mul_assoc, Prod.map])))
  exact ⟨t', a.mono fun j a => ⟨a.1, (jet_one_matrix_eq_matrix s o _ j).symm ▸ a.2.2⟩, a.mono fun _ a => a.2.1⟩
variable {s} {W m m' h} (R : s.JetGridPresentation W m m' h)
abbrev dg (j : ℕ) (a : R.I.ι j) : ℕ := equivFin _ a.2.2
theorem fb (ρ : ∀ j, R.a.ix.ι j → Ren) : IsConstantOnFibres (dg R) fun j a => ρ j a.2.2 := fun _ _ _ z => congrArg _ ((equivFin _).injective (Fin.ext z))
theorem spl {z} (V : c.bk.Val R.Ψ u z) : c.S.gr (dg R) 1 z = z :=
  ((mapsIntoStatement_holds _ _ _ c.S).split _ _).2 ((c.bk.hom _ _ u z z V V).sp (.of_forall fun j _ ⟨a₁, w₁, q₁⟩ => Submodule.subset_span ⟨a₁, diagonal fun x => w₁ (equivFin _ x.2), fun f => by
    ext ⟨x, p⟩ ⟨x', p'⟩
    have := (R.blk (Function.update (fun j => (R.a.ix.ne j).some) j p)).2 j f x x' p'
    rw [Function.update_self] at this
    rw [diagonal_mul, mul_diagonal, this]
    split_ifs with z <;> simp [z, mul_comm], by rw [← q₁, ← diagonal_one, diagonal_kronecker_diagonal]; simp [Function.comp_def]⟩))
def bI (t : Mat (fun _ => K) (JetIndexSet (one c.b) R.o) (JetIndexSet (one c.b) R.o)) : Mat (fun _ => K) R.I R.I := fun j => bl _ (t j)
theorem bk {t} (h : ∀ᶠ j in c.UU, IsUnit (t j)) : GradedBlockCondition (dg R) c.S (bI R t) :=
  have o : ∀ j, bI R 1 j = 1 := fun j => by
    have := block_mapMatrix_prodMap_id (R := K) (J := (c.Gx.mul R.o.ix).ι j) (B := R.a.ix.ι j) (id : (F1 c).ι j → _)
    rwa [Prod.map_id, Prod.map_id, MumfordTateTateForms.N.functionMatrix_id, MumfordTateTateForms.N.functionMatrix_id] at this
  ⟨(Lf.lw _).quasiIso_of_unit _ (bI R fun j => Ring.inverse (t j)) (h.mono fun j h => ⟨(blockMatrix_mul_blockMatrix _ _).trans ((congrArg _ (Ring.mul_inverse_cancel _ h)).trans (o j)),
    (blockMatrix_mul_blockMatrix _ _).trans ((congrArg _ (Ring.inverse_mul_cancel _ h)).trans (o j))⟩), fun _ _ _ z => if_neg fun p => z (by rw [dg, p])⟩
theorem num (a : ∀ᶠ j in c.UU, c.μ () j ∣ l ^ c.ν j) : ∀ᶠ j in c.UU, 2 ≤ c.μ () j ∧ 2 ≤ l ^ c.ν j ∧ l ^ c.ν j ∣ c.μ () j ^ 2 := by
  filter_upwards [a, c.ν_eq, c.num, c.Q_top.eventually_ge_atTop 2] with j a b q Q
  have p := (q.2.2.2.2.2 ()).1
  have t : 2 ≤ c.μ () j := Q.trans ((Nat.le_self_pow (by have := c.CE.2.2.2; omega) _).trans p)
  refine ⟨t, t.trans (Nat.le_of_dvd (NeZero.pos _) a), ?_⟩
  obtain ⟨x, -, z⟩ := (Nat.dvd_prime_pow c.std.1).1 a
  have : l ^ c.ν j ≤ c.μ () j ^ 2 := b.2.1.trans (le_trans (by rw [← pow_mul]; exact Nat.pow_le_pow_right (by omega) (by omega)) (Nat.pow_le_pow_left p 2))
  rw [z, ← pow_mul] at this ⊢
  exact pow_dvd_pow _ ((Nat.pow_le_pow_iff_right c.std.1.one_lt).1 this)
theorem uq {z z'} (V : c.bk.Val R.Ψ u z) (v : c.bk.Val R.Ψ u z') : z' = z := dist_le_zero.1 ((c.bk.lip _ _ _ _ _ v V).1.trans_eq (dist_self _))
theorem long_short_column_grading_lemma (wr : ∀ R, c.Fr N.I R → c.AlmostEverywhereEqual R 0 → c.S.ren (N.add R) u = u) {z} (V : c.bk.Val R.Ψ u z) (G : ∀ᶠ j in c.UU, Gd N j ∧ DependsOn (D j) (ColumnNameSet c j : Set Name))
    (t : ∀ ε > (0 : ℝ), ∀ᶠ j in c.UU, JetTheory.pr (D j · ≠ 0) ≤ ε) (F : ∀ j, R.a.ix.ι j → c.σU → PolynomialsIn c.V) : c.S.gr (dg R) (fun j a => ad N j (D j) (F j a.2.2)) z = z := by
  refine c.S.gr_fix (fun j => if z : Gd N j ∧ DependsOn (D j) (ColumnNameSet c j : Set Name) then (z.1.hom z.2).range else ⊥) (fb R fun j b => ad N j (D j) (F j b)) (spl R V)
    (fun γ => ?_) (G.mono fun j G b => by rw [dif_pos G]; exact ⟨.ofAdd (F j b.2.2), rfl⟩)
  obtain ⟨P, hP⟩ := (Filter.skolem (P := fun j P => (γ j).1 = ad N j (D j) P)).1 (G.mono fun j G => by
    obtain ⟨P, q⟩ : (γ j).1 ∈ (G.1.hom G.2).range := by simpa only [dif_pos G] using (γ j).2
    exact ⟨_, q.symm⟩)
  have fr : c.Fr N.I fun j ω α => D j ω • P j α := G.mono fun j G => ⟨_, fun _ _ z => by simp only [G.2 z], (G.1.2.mono_right columnNames_subset_base).symm⟩
  have := (c.bk.ren _ _ _ (N.add fun j ω α => D j ω • P j α) 1 V).1
  rw [wr _ fr fun ε p => (fr.and (t ε p)).mono fun j h => ⟨h.1.imp fun _ h => h.1, ⟨∅, fun _ _ _ => rfl⟩,
    (JetTheory.Vars.prob_mono₄ fun ω => mt fun z => funext fun α => by simp [z]).trans h.2⟩] at this
  exact (rename_congr_of_eventually_eq hP z).trans (uq R V this)
theorem ad_eq (Y : ℕ → NameSampleSpace → ℤ) (P : ℕ → c.σU → PolynomialsIn c.V) (j) : N.add (fun j ω α => Y j ω • P j α) j = ad N j (Y j) (P j) := rfl
def ColumnAuxiliaryFamily (j : ℕ) (b : R.a.ix.ι j) (j' : ℕ) (α : c.σU) : PolynomialsIn c.V := MvPolynomial.aeval (R := ℤ) (fun u : c.V =>
  (.X u - Sum.elim (fun _ : Fin n => (0 : PolynomialsIn c.V)) (fun u : Ax => ((b u : ℕ) : PolynomialsIn c.V)) u : PolynomialsIn c.V)) (R.F j' α)
theorem mv_iff (x η) : R.ShiftMovesValuesAtMost N x u η ↔ ∃ t z, s.IsSheetwiseShift R.o x (M := one c.b) 1 t ∧ c.bk.Val R.Ψ u z ∧
    dist (c.S.op (bI R t) (c.S.gr (dg R) (fun j a => ad N j (col (c := c) x j) (ColumnAuxiliaryFamily R j a.2.2 j)) z)) z ≤ η := by
  rw [← funext₂ fun j (a : R.I.ι j) => ad_eq (N := N) (col (c := c) x) (ColumnAuxiliaryFamily R j a.2.2) j]; rfl
theorem src (dj : c.DisjointNames N.I (Base (c := c))) (a : ∀ᶠ j in c.UU, c.μ () j ∣ l ^ c.ν j) (M : Nm' (c := c) N') (f : Fam e u) (sp : Spl c.S e u) (L : Lft N u)
    (kk : ∀ h, IsIdentityModOnWeightZero N' h → o₂ c.S e (ι := F1 c) (κ := F1 c) (fun j => c.pm K (h j).1 ⊗ₖ (1 : Matrix Unit Unit K)) u = u)
    (wr : ∀ R, c.Fr N.I R → c.AlmostEverywhereEqual R 0 → c.S.ren (N.add R) u = u) {η} (dv : ∀ᶠ j in c.UU, μ j * c.μ' j ∣ N' j) (mv : R.ShiftMovesValuesAtMost N (true, 0, 1) u η) :
    R.ShiftMovesValuesAtMost N (false, i, μ) u (2 * η) := by
  obtain ⟨t, z, I, V, le⟩ := (mv_iff R _ _).1 mv
  obtain ⟨t', I', e'⟩ := is_short (i := i) (μ := μ) s I
  obtain ⟨x, hx⟩ := (Filter.skolem (P := fun j (x : (Ren × Ren) × (NameSampleSpace → ℤ) × (NameSampleSpace → ℤ)) =>
      Shf x.1.1 (fo c j 0) (fun ω => μ j * cz c j (false, fo c j i) ω) x.2.1 (ColumnNameSet c j) ∧ Shf x.1.2 (fo c j 1) x.2.1 x.2.2 (ColumnNameSet c j))).1 (by
    filter_upwards [num a, c.J_top.eventually_ge_atTop 2] with j a J
    obtain ⟨r, D, p⟩ := exists_shift_of_dependsOn a.1 (fo c j 0) (Y := fun ω => μ j * cz c j (false, fo c j i) ω) (J := {cn' c j (false, fo c j i)})
      (fun _ _ z => congrArg _ (columnValue_congr (z _ (by simp)))) (by simp [registerIndexMap_injective.eq_iff])
    obtain ⟨r', D', p'⟩ := exists_shift_of_dependsOn a.1 (fo c j 1) p.dep (by simp [registerIndexMap_injective.eq_iff, Fin.ext_iff, Nat.mod_eq_of_lt (show 1 < c.J j from J)])
    exact ⟨((r, r'), D, D'), p.mono (by simp [Finset.insert_subset_iff, columnName_mem_columnNameSet]), p'.mono (by simp [Finset.insert_subset_iff, columnName_mem_columnNameSet])⟩)
  have U := fix_u sp L dj kk ((hx.and (M.and (num a))).mono fun _ h => ⟨⟨h.2.1.1, h.2.2.2⟩, h.1⟩)
  have G : ∀ᶠ j in c.UU, Gd N j ∧ DependsOn (x j).2.1 (ColumnNameSet c j : Set Name) := (hx.and ((N.big 0).and dj)).mono fun _ h => ⟨⟨⟨h.2.1.1, h.2.1.2.2.2.2⟩, h.2.2⟩, h.1.1.dep⟩
  refine (mv_iff R _ _).2 ⟨t', z, I', V, le_trans (two (S := c.S) (r := fun j => (x j).1.1) (bk R (I.mono fun _ h => h.1)) (bk R (I'.mono fun _ h => h.1))
    (bk R (t := fun j => mx K (Prod.map (p1 (ph c i μ j).toEquiv) id)) (.of_forall fun j => isUnit_functionMatrix_of_injective ((p1 _).injective.prodMap Function.injective_id)))
    (fb R fun j b => ad N j (col (c := c) (true, 0, 1) j) (ColumnAuxiliaryFamily R j b j)) (fb R fun j b => ad N j (col (c := c) (false, i, μ) j) (ColumnAuxiliaryFamily R j b j))
    (fb R fun j b => ad N j (x j).2.1 ((c.μ () j : ℤ) • ColumnAuxiliaryFamily R j b j)) ?_ (spl R V) ?_ (uq R V ?_)) (mul_le_mul_of_nonneg_left le two_pos.le)⟩
  · filter_upwards [e', G, hx] with j e' G h
    refine ⟨by simp only [bI, blockMatrix_mul_blockMatrix, e'], fun b => mul_inv_eq_iff_eq_mul.1 ?_⟩
    have d : ∀ y : Src, DependsOn (col (c := c) y j) (ColumnNameSet c j : Set Name) := fun y _ _ z => congrArg ((y.2.2 j : ℤ) * ·) (carry_dependsOn_column_names (y.1, fo c j y.2.1) z)
    have d' : DependsOn (fun ω => col (c := c) (false, i, μ) j ω + c.μ () j * (x j).2.1 ω) (ColumnNameSet c j : Set Name) := fun _ _ z => by simp only [d _ z, G.2 z]
    rw [G.1.conj (d _) h.1.rn, ← G.1.mul (d _) G.2 d' (P'' := ColumnAuxiliaryFamily R j b.2.2 j) fun ω α => by rw [add_smul, Pi.smul_apply, smul_smul, mul_comm ((x j).2.1 ω)]]
    refine G.1.mul (d _) d' (dependsOn_columnNames_rename h.1.rn (d _)) fun ω α => ?_
    have := h.1.eq (true, fo c j 0) ω
    rw [if_pos rfl] at this
    rw [← add_smul]
    exact congrArg (· • _) ((one_mul _).trans (this.trans (congrArg (· + _) (one_mul _).symm)))
  · refine long_short_column_grading_lemma (D := fun j => (x j).2.1) R wr V G (fun ε p => ?_) fun j b => (c.μ () j : ℤ) • ColumnAuxiliaryFamily R j b j
    filter_upwards [hx, M, dv, c.τ_pos, (tendsto_natCast_atTop_atTop.comp c.τ_top).eventually_ge_atTop (2 / ε : ℝ)] with j h M dv τ b
    have N0 : 0 < N' j := Nat.pos_of_dvd_of_pos M.1 (c.μ_pos _ _)
    refine (h.1.pr _ τ fun ω => ?_).trans ((div_le_comm₀ (by exact_mod_cast τ) p).2 b)
    have := abs_intValue_coord_le (l := c.nl j (.inr (fo c j i))) (Nat.pos_of_dvd_of_pos (dvd_of_mul_left_dvd dv) N0) ω
    rw [abs_mul, Nat.abs_cast]
    calc _ ≤ (μ j * c.μ' j : ℤ) * c.τ j := by gcongr; exact this
      _ ≤ _ := by exact_mod_cast (Nat.mul_le_mul_right _ (Nat.le_of_dvd N0 dv)).trans M.2.1
  · have := (cst' R.Ψ _ _ f.1 (UltrafilterModuleSystem.AsymptoticMatrixCondition.equiv (ι := F1 c) (κ := F1 c) fun j => p1 (ph c i μ j).toEquiv)).2 _ (c.bk.ren _ _ _ (fun j => (x j).1.1) 1 V).1
    rw [U] at this
    convert this using 1
    exact congrArg (c.S.op · _) (funext fun j => (block_mapMatrix_prodMap_id _).trans (mk1 _).symm)
end ER
theorem long_to_short_columns : TieOverFieldSourceStatement := fun _ _ _ _ _ => .of_forall fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ o _ a _ _ M f sp L kk wr _ _ _ _ _ R _ _ _ dv mv =>
  ER.src R o.1 (a.mono fun _ a => a.1.1) M f sp L kk wr dv (mv 0)

end TranscendenceDegreeOne.E
