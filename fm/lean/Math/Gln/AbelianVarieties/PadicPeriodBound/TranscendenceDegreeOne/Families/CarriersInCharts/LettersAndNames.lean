import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Families.CarriersInCharts.LawsOnAllModules
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Analysis.Carriers.ConjugateMoves

open Filter Topology Matrix Fintype NumberField
open MvPolynomial hiding funext
open scoped NNReal Kronecker
noncomputable section
namespace TranscendenceDegreeOne.E.De
open AbcFoundations HCone HeightLimitLattices PeriodBoundConeSystems Classical JetModuleSystems JetModuleSystems.S MumfordTateTateForms.LG
open Rc hiding C J
open TranscendenceDegreeOne.E.Cx hiding X
open MumfordTateTateForms.N (mx Tri)
open JetTheory (NameSampleSpace Ren coord iv nm)
attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid
set_option backward.isDefEq.respectTransparency false
variable {K₀ : IntermediateField ℚ ℂ} {n g : ℕ} {Φ : Raw K₀ n g} {K : IntermediateField ℚ ℂ} [NumberField K]
  {A : Arith} {l k δ : ℕ} {Ax : Type} [Fintype Ax] [DecidableEq Ax] {c : Cx A Φ K l k δ Ax}
  {v : Win c.F} {e e' : BoxSides c.b c.V} {ι κ ν μ : ExponentialSizeIndexSets c.b} {y : Lt} {w : c.S.X (P v)} {x : c.S.X (c.SideAuxiliaryType (P v) e)} {j : ℕ} {R : Type} [CommRing R] {N s M : ℕ → ℕ}
section
variable {C : Type} {h h' : Aff (c.LevelRowIndex j) C R}
theorem keeps_mul (a : Keeps y h) (α : y.σ g δ) : (h * h').a (y.at _ α) = h'.a (y.at _ α) ∧ (h * h').b (y.at _ α) = h'.b (y.at _ α) := by
  constructor <;> funext z <;> simp [mul_apply, a α, Pi.single_apply]
theorem keeps_iff : Keeps y h ↔ ∀ z : Lg.Zz _ _, yR c y j z.1 → dl h z ∈ (⊥ : Ideal R) := by
  refine ⟨fun a ⟨_, z⟩ m => ?_, fun a α => ⟨funext fun z => (sub_eq_zero.1 (a (_, .inl z) (blockRelation_at α))).trans (by rw [one_apply, Pi.single_apply]; simp only [eq_comm]; congr),
    funext fun z => a (_, .inr z) (blockRelation_at α)⟩⟩
  obtain ⟨α, rfl⟩ := m.ex
  cases z <;> simp [dl, a α, one_apply, Pi.single_apply, eq_comm]
theorem keeps_one : Keeps y (1 : Aff (c.LevelRowIndex j) C R) := keeps_iff.2 fun ⟨_, z⟩ _ => by cases z <;> simp [dl]
end
variable (c y j) in
def ΓK : Subgroup (c.AffineMapsAtLevel j)ˣ where
  carrier := {u | Keeps y u.1}
  one_mem' := keeps_one
  mul_mem' a b α := ⟨(keeps_mul a α).1.trans (b α).1, (keeps_mul a α).2.trans (b α).2⟩
  inv_mem' {u} a α := by rw [← (keeps_mul a α).1, ← (keeps_mul a α).2, u.mul_inv]; exact keeps_one α
theorem toUnit_val₂ {T : Type} [Monoid T] (u : Tˣ) : PeriodBoundGradedLattices.unitOrOne₂ u.1 = u := Units.ext (coe_toUnit_of_isUnit u.isUnit)
theorem θ_conj (σ) {u} (a : u ∈ ΓK c y j) : (PeriodBoundGradedLattices.unitOrOne₂ (θ j σ))⁻¹ * u * PeriodBoundGradedLattices.unitOrOne₂ (θ j σ) ∈ ΓK c y j := by
  by_cases h : IsUnit (θ j σ)
  · obtain ⟨G, b⟩ : IsUnit (θ j σ).a := .of_mul_eq_one _ (congrArg Aff.a h.mul_val_inv)
    rw [show PeriodBoundGradedLattices.unitOrOne₂ (θ j σ) = Units.map Aff.lin G from Units.ext ((coe_toUnit_of_isUnit h).trans (Aff.ext b.symm rfl))]
    exact keeps_iff.2 ((AffineBlockCondition.inv (b ▸ block_tensor_matrix _ _)).conj G.inv_mul (keeps_iff.1 a))
  · simpa [PeriodBoundGradedLattices.unitOrOne₂, h] using a
theorem exists_diagonal_eq_conj_diagonal (h : c.AffineMapsAtLevel j) (f : c.Fx.ι j → R) : ∃ f', diagonal f' = c.pm R h * diagonal f * c.pm R (PeriodBoundGradedLattices.unitOrOne₂ h)⁻¹.1 := by
  refine ⟨fun y => f ((c.eF j).symm (c.eF j y * (PeriodBoundGradedLattices.unitOrOne₂ h)⁻¹)), ?_⟩
  refine (Matrix.mul_one _).symm.trans ((congrArg (_ * ·) (mul_eq_one_comm.1 (permMatrix_inv_mul (R := R) h)).symm).trans ((Matrix.mul_assoc _ _ _).symm.trans (congrArg (· * _) ?_)))
  ext y x
  rw [diagonal_mul, mul_diagonal, pm, mx]; split_ifs with a <;> simp [a]
theorem k1_one {R : ℕ → Type} [∀ j, CommRing (R j)] : k1 (ι := ι) (κ := ι) ν (fun _ => 1 : Mat R ι ι) = fun _ => 1 := funext fun _ => one_kronecker_one
theorem ci_one {R : ℕ → Type} [∀ j, CommRing (R j)] : ci (ι := ι) (κ := ι) R (fun _ => 1) = fun _ => 1 := funext fun _ => Matrix.map_one _ (map_zero _) (map_one _)
theorem o₂_one {R : ℕ → Type} [∀ j, CommRing (R j)] {S : UltrafilterModuleSystem c.b R CoverAuxTypeFamily} (x : S.X ((ι.mul c.β).mul e.ix)) : o₂ S e (fun _ => 1) x = x := by
  simp only [o₂, o₁, one_kronecker_one, lw.op_one]
def cK (m : ∀ j, c.Gx.ι j → Matrix (c.Fx.ι j) (c.Fx.ι j) K) : Mat (TwistAuxType c K) c.Fx c.Fx := fun j y x σ => .C (m j σ y x)
theorem int_matrix_mul_perm_comm (a : IntegerMatrixFamily c.Fx c.Fx) (j) : ci (TwistAuxType c K) a j * pA K j = pA K j * cK (fun j σ => c.pm K (θ j σ) * ci (ConstantFieldFamily K) a j * c.pm K (PeriodBoundGradedLattices.unitOrOne₂ (θ j σ))⁻¹.1) j := pi_mat fun σ => by
  rw [Matrix.map_mul, Matrix.map_mul, ci_map]
  change _ * c.pm (PS n K) (PeriodBoundGradedLattices.unitOrOne₂ (θ j σ))⁻¹.1 = c.pm (PS n K) (PeriodBoundGradedLattices.unitOrOne₂ (θ j σ))⁻¹.1 * Matrix.map (c.pm K (θ j σ) * ci (ConstantFieldFamily K) a j * c.pm K (PeriodBoundGradedLattices.unitOrOne₂ (θ j σ))⁻¹.1) (MvPowerSeries.C (σ := Fin n) (R := K))
  rw [Matrix.map_mul, Matrix.map_mul, permutationMatrix_map, permutationMatrix_map, ci_map, ← Matrix.mul_assoc, ← Matrix.mul_assoc, permMatrix_inv_mul, Matrix.one_mul]
theorem conjugate_matrix_block (m) (o : BoxSides c.b (Fin n)) (j q' q) : (Matrix.of fun y x => vi (rS K o) (k1 κ (cK (c := c) m)) j (y, q') (x, q)) =
    (1 : Matrix _ _ K) q' q • m j q'.1 ⊗ₖ (1 : Matrix (κ.ι j) (κ.ι j) K) := Matrix.ext fun y x => by
  refine (jetBlockDiagonal_apply _ _ _ _).trans ?_
  rw [show k1 κ (cK m) j y x q'.1 = .C ((m j q'.1 ⊗ₖ (1 : Matrix (κ.ι j) _ K)) y x) by
    by_cases b : y.2 = x.2 <;> simp [cK, one_apply, b], show jm (o.e j) = jH (o.e j) from rfl, jetHom_C]
  simp only [Matrix.smul_apply, one_apply (i := q'), one_apply (i := q'.2), Prod.ext_iff, smul_eq_mul]
  by_cases b : q'.1 = q.1 <;> simp [b]
theorem fixed_of_into_matrixSets {m} {o : BoxSides c.b (Fin n)} {𝒢 : ∀ j, Set (Matrix (c.Fx.ι j) (c.Fx.ι j) K)} {z : c.S.X (c.Fx.mul κ)}
    (i : c.S.Into (RenamingMatrixPairSets.of (ι := c.Fx.mul κ) (κ := c.Fx.mul κ) fun j => (· ⊗ₖ (1 : Matrix (κ.ι j) _ K)) '' 𝒢 j) z z) (h : ∀ j σ, m j σ ∈ 𝒢 j)
    (q : c.S.AsymptoticMatrixCondition (vi (rS K o) (k1 κ (cK m)))) : c.S.op (vi (rS K o) (k1 κ (cK m))) (c.S.cp 1 z) = c.S.cp 1 z :=
  fix_of (il.tn _ _ _ 1 1 i) q (.of_forall fun j => ⟨rfl, fun q' q => by
    rw [RenamingMatrixPairSets.sp, Set.mem_setOf_eq]; dsimp only; rw [conjugate_matrix_block]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨inv_mul_cancel _, _, h j _, rfl⟩)⟩)
theorem kronecker_intertwine {𝔞 : ℕ → Type} [∀ j, CommRing (𝔞 j)] {a p a' : Mat 𝔞 ι ι} (t : Mat 𝔞 κ κ) (h : ∀ j, a j * p j = p j * a' j) :
    ml (ι := ι.mul κ) (k1 κ a) (fun j => p j ⊗ₖ t j) = ml (μ := ι.mul κ) (fun j => p j ⊗ₖ t j) (k1 κ a') := funext fun j => by
  rw [ml, ml, ← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, h]
theorem op_fixed_of_intertwine {𝔞 : ℕ → Type} [∀ j, CommRing (𝔞 j)] {r : MatrixRingHomFamily 𝔞 (ConstantFieldFamily K) ν} {a t a' : Mat 𝔞 ι ι} (E : ml a t = ml t a') (p : c.S.AsymptoticMatrixCondition (vi r a)) (q : c.S.AsymptoticMatrixCondition (vi r t)) {z}
    (h : c.S.AsymptoticMatrixCondition (vi r a') → c.S.op (vi r a') z = z) : c.S.op (vi r a) (c.S.op (vi r t) z) = c.S.op (vi r t) z := by
  obtain ⟨u, f⟩ := quasiInvertible_via_mul p q
  rw [← f, E, (quasiInvertible_via_mul q (quasiIsometry_factors_of_mul (E ▸ u)).2).2, h (quasiIsometry_factors_of_mul (E ▸ u)).2]
theorem TwistedInducedPointData.fx (τ : TwistedInducedPointData v y w x) {a : IntegerMatrixFamily c.Fx c.Fx} (p : IsLowQuasiInvertible v a) {𝒢 : ∀ j, Set (Matrix (c.Fx.ι j) (c.Fx.ι j) K)}
    (i : c.S.Into (RenamingMatrixPairSets.of (ι := FrameProductIndex v) (κ := FrameProductIndex v) fun j => (· ⊗ₖ (1 : Matrix ((P v).ι j) _ K)) '' 𝒢 j) (ind c.S w) (ind c.S w))
    (h : ∀ j σ, c.pm K (θ j σ) * ci (ConstantFieldFamily K) a j * c.pm K (PeriodBoundGradedLattices.unitOrOne₂ (θ j σ))⁻¹.1 ∈ 𝒢 j) : o₂ c.S e (k1 (P v) (ci _ a)) x = x := by
  have E : vi (rS K τ.o) (k1 (P v) (ci (TwistAuxType c K) a)) = k1 _ (ci (ConstantFieldFamily K) (k1 (P v) a)) := by rw [← intCast_kroneckerOne, viaRepresentation_int_matrix]
  have := op_fixed_of_intertwine (r := rS K τ.o) (kronecker_intertwine (fun j => tq v j (.lin (τ.u j).1)) (int_matrix_mul_perm_comm a)) (E ▸ qk p.k1.2) τ.q (fixed_of_into_matrixSets i h)
  rw [E, ← τ.z_eq] at this
  have := τ.one _ _ p.k1 lq_one (this.trans (by rw [ci_one, k1_one, lw.op_one]))
  rwa [ci_one, o₂_one, intCast_kroneckerOne] at this
abbrev dF (c : Cx A Φ K l k δ Ax) (j : ℕ) (y : c.Fx.ι j) : ℕ := equivFin _ y
theorem intCast_signMatrix {R : ℕ → Type} [∀ j, CommRing (R j)] (d : ∀ j, ι.ι j → ℕ) (s) : ci R (De.sg _ d s) = De.sg R d s := funext fun _ => diagonal_map (map_zero _)
theorem quasiIso_signMatrix {d : ∀ j, ι.ι j → ℕ} {s} : c.S.AsymptoticMatrixCondition (De.sg _ d s) := qU (.of_forall fun _ => isUnit_diagonal_signs _)
theorem kroneckerOne_signMatrix {R : ℕ → Type} [∀ j, CommRing (R j)] (d : ∀ j, ι.ι j → ℕ) (s) : k1 ν (De.sg R d s) = De.sg (ι := ι.mul ν) R (fun j y => d j y.1) s :=
  funext fun _ => by rw [k1, ← diagonal_one, diagonal_kronecker_diagonal]; simp only [mul_one]
theorem into_matrix_family_all_points (w : c.S.X κ) : c.S.Into (RenamingMatrixPairSets.of (ι := c.Fx.mul κ) (κ := c.Fx.mul κ) fun j => (· ⊗ₖ (1 : Matrix (κ.ι j) _ K)) '' Set.range diagonal) (ind c.S w) (ind c.S w) :=
  il.mono _ _ _ _ ((il.split _ _).1 (gr_ind w (dF c))) (.of_forall fun j _ ⟨a, _, ⟨f, b⟩, d⟩ => Submodule.subset_span ⟨a, Function.extend (dF c j) f 0, by
    rw [← d, ← b, ← diagonal_one]
    dsimp only
    rw [diagonal_kronecker_diagonal]
    exact congrArg _ (funext fun y => ((Fin.val_injective.comp (equivFin _).injective).extend_apply f 0 y.1).trans (mul_one _).symm)⟩)
theorem TwistedInducedPointData.sg (τ : TwistedInducedPointData v y w x) (s) : o₂ c.S e (k1 (P v) (De.sg _ (dF c) s)) x = x := intCast_signMatrix (R := ConstantFieldFamily K) (dF c) s ▸ τ.fx (𝒢 := fun _ => Set.range diagonal)
  ⟨low_of_abs_le_one fun j y x => by rw [De.sg, diagonal_apply]; split_ifs <;> simp [Int.isUnit_iff_abs_eq.1 (Units.isUnit _)], intCast_signMatrix (R := ConstantFieldFamily K) (dF c) s ▸ quasiIso_signMatrix⟩
  (into_matrix_family_all_points w) fun j σ => by rw [intCast_signMatrix]; exact exists_diagonal_eq_conj_diagonal _ _
abbrev pK (h : ∀ j, ΓK c y j) : Mat (ConstantFieldFamily K) c.Fx c.Fx := fun j => c.pm K (h j).1.1
theorem quasiIsometry_group_matrix (h : ∀ j, ΓK c y j) : c.S.AsymptoticMatrixCondition (pK h) := qU (.of_forall fun _ => isUnit_permutationMatrix _)
theorem into_of_rename_invariant {w : c.S.X κ} (f : ∀ h : ∀ j, ΓK c y j, c.S.ren (fun j => c.π j (h j)) w = w) : c.S.Into (RenamingMatrixPairSets.of (ι := c.Fx.mul κ) (κ := c.Fx.mul κ)
    fun j => (· ⊗ₖ (1 : Matrix (κ.ι j) _ K)) '' Set.range fun u : ΓK c y j => c.pm K u.1⁻¹.1) (ind c.S w) (ind c.S w) := by
  let F : ∀ j, ΓK c y j →* Matrix ((c.Fx.mul κ).ι j) ((c.Fx.mul κ).ι j) K := fun j => ⟨⟨fun u => c.pm K u.1⁻¹.1 ⊗ₖ (1 : Matrix (κ.ι j) _ K), by simp [pm_one]⟩, fun u u' => by
    dsimp only
    rw [(ΓK c y j).coe_mul u u', _root_.mul_inv_rev, Units.val_mul, permutationMatrix_mul_of_isUnit u'.1⁻¹.isUnit u.1⁻¹.isUnit]
    exact (congrArg _ (Matrix.one_mul (1 : Matrix (κ.ι j) (κ.ι j) K)).symm).trans (mul_kronecker_mul _ _ _ _)⟩
  refine il.mono _ _ _ _ (into_hom F fun u => (Ca.op_ind (fun j => (u j).1⁻¹.1) q1 w).trans ?_) (.of_forall fun j _ ⟨a, _, ⟨u, b⟩, d⟩ => Submodule.subset_span ⟨a, u, (congrArg (· ⊗ₖ _) b).trans d⟩)
  simp only [toUnit_val₂, inv_inv]; rw [lw.op_one, f]
theorem TwistedInducedPointData.pm (τ : TwistedInducedPointData v y w x) (f : ∀ h : ∀ j, ΓK c y j, c.S.ren (fun j => c.π j (h j)) w = w) (h : ∀ j, ΓK c y j) : o₂ c.S e (k1 (P v) (pK h)) x = x := by
  have E : ci (ι := c.Fx) (κ := c.Fx) (ConstantFieldFamily K) (fun j => c.pm ℤ (h j).1.1) = pK h := funext fun _ => permutationMatrix_map _ _
  refine E ▸ τ.fx (𝒢 := fun j => Set.range fun u : ΓK c y j => c.pm K u.1⁻¹.1) ⟨low_of_abs_le_one fun j y x => by rw [Cx.pm, mx]; split_ifs <;> simp, E ▸ quasiIsometry_group_matrix h⟩
    (into_of_rename_invariant f) fun j σ => ⟨⟨_, θ_conj σ (h j).2⟩⁻¹, ?_⟩
  · rw [E, pK, permutationMatrix_mul_eq, Cx.pm, JetModuleSystems.S.functionMatrix_mul]
    exact congrArg (mx _) (funext fun x => by simp [toUnit_val₂, mul_assoc, -Units.val_mul])
variable (c j) in
def carrierIndexValue (ω : NameSampleSpace) := ((c.LetterResidueMap j · ω), (c.ξ j · ω), fun s => iv (coord (c.μ' j) (c.nl j (.inr s))) ω)
variable (c) in
def IsAdmissibleRenamingSequence (r : ℕ → Ren) : Prop := ∀ᶠ j in c.UU, ∀ ω, carrierIndexValue c j ((r j).1 ω) = carrierIndexValue c j ω
def RenamingConditionOnPoint (x : c.S.X ι) : Prop := ∀ r, IsAdmissibleRenamingSequence c r → c.S.ren r x = x
theorem isAdmissibleRenamingSequence_of_base {r} (h : c.KeepsNames (Base (c := c)) r) : IsAdmissibleRenamingSequence c r := h.mono fun j h ω => by
  have m : ∀ {T : Type} [Fintype T] (f : T → Name) t, f t ∈ Finset.univ.image f := fun _ t => Finset.mem_image_of_mem _ (Finset.mem_univ t)
  refine Prod.ext (funext fun e => ?_) (Prod.ext (funext fun e => ?_) (funext fun e => ?_)) <;> simp only [carrierIndexValue, LetterResidueMap, Rc.ξ, iv, coord]
  exacts [by rw [h ω _ (Finset.mem_union_left _ (Finset.mem_union_left _ (m _ e)))], by rw [h ω _ (Finset.mem_union_right _ (m _ e))],
    by rw [h ω _ (Finset.mem_union_left _ (Finset.mem_union_right _ (m _ e)))]]
theorem coordinatePair_unit_action (h : (c.AffineMapsAtLevel j)ˣ) (ω) : carrierIndexValue c j ((c.π j h).1 ω) = (h.1.app (carrierIndexValue c j ω).1 fun s => ((cond s.1 ((carrierIndexValue c j ω).2.1 ((), s.2)) ((carrierIndexValue c j ω).2.2 s.2) : ℤ) : c.Zn j), (carrierIndexValue c j ω).2) := by
  refine Prod.ext (c.π_eq j h ω).1 (Prod.ext (funext fun e => ?_) (funext fun e => ?_)) <;> simp only [carrierIndexValue, Rc.ξ, iv, coord]
  exacts [by rw [(c.π_eq j h ω).2 (nm (c.μ e.1 j) (c.nc j e)) fun _ q => c.nl_ne_nc j _ e (congrArg Prod.snd q).symm], by rw [(c.π_eq j h ω).2 (nm (c.μ' j) (c.nl j (.inr e))) fun _ q => Sum.inr_ne_inl ((c.nl j).injective (congrArg Prod.snd q))]]
theorem RenamingConditionOnPoint.op {x : c.S.X ι} (h : RenamingConditionOnPoint x) {t : Mat (ConstantFieldFamily K) κ ι} (q : c.S.AsymptoticMatrixCondition t) : RenamingConditionOnPoint (c.S.op t x) := fun r a => (lw.rename_operator_comm _ _ q x).trans (congrArg _ (h r a))
theorem renaming_copy_carrier (r) (x : c.S.X ι) : c.S.ren r (c.S.cp (ν := ν) 1 x) = c.S.cp 1 (c.S.ren r x) :=
  (c.g.K.S.rename_copy_eq_copy_mul 1 r x).trans (.trans (congrArg (c.S.cp · x) (funext₂ fun _ _ => (mul_one _).trans (one_mul _).symm)) (c.g.K.S.copy_rename₂ 1 r x).symm)
theorem RenamingConditionOnPoint.cp {x : c.S.X ι} (h : RenamingConditionOnPoint x) : RenamingConditionOnPoint (c.S.cp (ν := ν) 1 x) := fun r a => (renaming_copy_carrier r x).trans (congrArg _ (h r a))
theorem carrierIndexValue_conj {r : Ren} (a : ∀ ω, carrierIndexValue c j (r.1 ω) = carrierIndexValue c j ω) (u : (c.AffineMapsAtLevel j)ˣ) (ω) : carrierIndexValue c j (((c.π j u)⁻¹ * r * c.π j u).1 ω) = carrierIndexValue c j ω := by
  have b : (c.π j u⁻¹).1 ((c.π j u).1 ω) = ω := by rw [map_inv]; exact Equiv.symm_apply_apply _ _
  rw [← map_inv, Subgroup.coe_mul, Subgroup.coe_mul, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, coordinatePair_unit_action, a, ← coordinatePair_unit_action, b]
theorem RenamingConditionOnPoint.tw {x : c.S.X ι} (h : RenamingConditionOnPoint x) {r} (a : IsAdmissibleRenamingSequence c r) (u : ∀ j, (c.AffineMapsAtLevel j)ˣ) : c.S.ren (fun j => r j * c.π j (u j)) x = c.S.ren (fun j => c.π j (u j)) x := by
  have := lw.ren_mul (S := c.S) (fun j => c.π j (u j)) (fun j => (c.π j (u j))⁻¹ * r j * c.π j (u j)) x
  rw [h _ (a.mono fun j a => carrierIndexValue_conj a (u j))] at this
  exact (congrArg (c.S.ren · x) (funext fun j => by rw [Pi.mul_apply, mul_assoc, mul_inv_cancel_left])).trans this
theorem RenamingConditionOnPoint.ind {x : c.S.X ι} (h : RenamingConditionOnPoint x) : RenamingConditionOnPoint (ind c.S x) :=
  have : RenamingConditionOnPoint (c.S.cp (ν := c.Fx) (fun j x => c.π j (c.eF j x)) x) := fun r a => (c.g.K.S.rename_copy_eq_copy_mul (ν := c.Fx) (fun j x => c.π j (c.eF j x)) r x).trans
    (dist_le_zero.1 (c.g.K.S.cp_le (ν := c.Fx) (fun j x => r j * c.π j (c.eF j x)) (fun j x => c.π j (c.eF j x)) x x 0 fun q => dist_le_zero.2 (h.tw a fun j => c.eF j (q j))))
  this.op (quasiInvertible_of_equiv (ι := ι.mul c.Fx) (κ := c.Fx.mul ι) fun _ => Equiv.prodComm _ _)
theorem ren_hon {σ : Type} [Fintype σ] {a ε f} (m : c.Ad f) (h : PartsDef9 v (σ := σ) a ε f) {r : ℕ → Ren} (b : ∀ᶠ j in c.UU, ∀ ω, (∀ s, c.ξ j s ((r j).1 ω) = c.ξ j s ω) ∧ ∀ α, f j α ((r j).1 ω) = f j α ω) :
    c.S.ren (ι := P v) r (hon v a ε f) = hon v a ε f := by
  obtain ⟨r', d, b⟩ : ∃ r' : ℕ → Ren, (∀ᶠ j in c.UU, r j = r' j) ∧ ∀ j ω, (∀ s, c.ξ j s ((r' j).1 ω) = c.ξ j s ω) ∧ ∀ α, f j α ((r' j).1 ω) = f j α ω :=
    ⟨fun j => if ∀ ω, (∀ s, c.ξ j s ((r j).1 ω) = c.ξ j s ω) ∧ ∀ α, f j α ((r j).1 ω) = f j α ω then r j else 1, b.mono fun _ b => (if_pos b).symm, fun j => by dsimp only; split_ifs with b; exacts [b, fun _ => ⟨fun _ => rfl, fun _ => rfl⟩]⟩
  have E : (fun j α => f j α ∘ (r' j).1.symm) = f := funext₃ fun j α ω => ((b j _).2 α).symm.trans (congrArg _ (Equiv.apply_symm_apply _ _))
  have := h.ren r' (fun j s => funext fun ω => (b j ω).1 s)
  rw [E] at this
  exact (c.K.S.rename_congr_of_eventually_eq d _).trans (this m)
theorem carrier_letters_relation (T : SideOperationFacts v e s M) (α : At (c := c) s M) (h : Car s M w x) (a : RenamingConditionOnPoint w) : RenamingConditionOnPoint x := fun r b => by
  obtain ⟨⟨z, V⟩, -⟩ := (T.see α).2.2.2 x x h.1.1 h.1.1
  rw [← dist_eq_zero, ← ((T.see α).2.1.2 _ ⟨(c.bk.into _ _ _ (c.bk.ren _ _ _ r 1 V).1).1, c.g.toGlobalLocalConeSystem.rename_mem₂ _ _ _ _ h.1.2⟩ _ h.1).1, T.ren α r x h.1.1, h.2 α, dist_eq_zero]
  exact ((α.E.rename_iso _ r r).2.2 _).trans (congrArg _ (a.ind.cp r b))
abbrev fN (c : Cx A Φ K l k δ Ax) (N : ℕ → ℕ) (y : Lt) (j : ℕ) (α : y.σ g δ) (ω : NameSampleSpace) : ℤ := -(letterCount₂ (c := c) N y j α ω : ℤ)
theorem at_inj : ∀ᶠ j in c.UU, Function.Injective (y.at (g := g) (δ := δ) (c.J j)) := .of_forall fun _ _ _ h => Subtype.ext (congrArg Prod.fst h)
theorem small_single_rows_of_abs_le {σ : Type} [Fintype σ] {ρ : ∀ j, σ → c.LevelRowIndex j} {f} (i : ∀ᶠ j in c.UU, (ρ j).Injective) (a : c.Adm f) (b : ∀ᶠ j in c.UU, ∀ α ω, |f j α ω| ≤ c.Q j ^ (7 * c.lam)) : c.FormSmallnessCondition (c.sg ρ) f :=
  ⟨a, (i.and (b.and eventually_abs_rowForm_le_pow)).mono fun _ a => ⟨linearIndependent_pi_single_intCast a.1, fun α => ⟨a.2.2 _ α, a.2.1 α⟩⟩⟩
theorem relation_zero_of_eventually_injective {σ : Type} [Fintype σ] {ρ : ∀ j, σ → c.LevelRowIndex j} (i : ∀ᶠ j in c.UU, (ρ j).Injective) : c.FormSmallnessCondition (c.sg ρ) 0 :=
  small_single_rows_of_abs_le i ⟨0, .of_forall fun _ => ⟨∅, fun _ _ _ _ => rfl, by simp⟩⟩ (.of_forall fun _ _ _ => by simp)
theorem small_single_rows_const : c.FormSmallnessCondition (c.sg fun _ => y.at _) (fN c N y) := small_single_rows_of_abs_le at_inj ⟨0, .of_forall fun j => ⟨Finset.univ.image fun e => nm (l ^ c.ν j) (c.nl j (.inl e)), fun α _ _ e => by
    simp only [fN, letterCount₂, LetterResidueMap, coord, e _ (Finset.mem_coe.2 (Finset.mem_image_of_mem _ (Finset.mem_univ _)))],
  fun s _ m => let ⟨_, _, q⟩ := Finset.mem_image.1 m; c.nl_ne_nc j _ s (congrArg Prod.snd q)⟩⟩ ((c.ν_eq.and (c.Q_top.eventually_gt_atTop 0)).mono fun j a α ω => by
    rw [abs_neg, Nat.abs_cast]
    exact_mod_cast (Nat.mod_le _ _).trans ((ZMod.val_lt _).le.trans (a.1.2.1.trans (Nat.pow_le_pow_right a.2 (by omega)))))
variable (x) in
def FX (t : Mat (ConstantFieldFamily K) c.Fx c.Fx) : Prop := ∀ (ν : ExponentialSizeIndexSets c.b) (Ψ : c.cov.CoverModuleFamily ν) z, c.bk.Val Ψ x z → c.S.op (k1 ν (k1 (P v) t)) z = z
theorem fixed_of_kroneckerOne_apply_eq (J : c.Jets) {t} (q : c.S.AsymptoticMatrixCondition t) (h : o₂ c.S e (k1 (P v) t) x = x) : FX x t := fun _ _ _ V => val_uniq (val_o J V (qk q)) (h.symm ▸ V)
theorem FX.up {x' : c.S.X (c.SideAuxiliaryType (P v) e')} {t} (h : FX x t) (u : Up x x') (G : c.cov.Good e') : FX x' t :=
  let ⟨f, _, q, a⟩ := u; fun _ Ψ z V => h _ Ψ z ((c.bk.up Ψ x z f.1 G q).2 (a ▸ V))
variable (x) in
structure CarrierPropertyBundle : Prop where
  fam : Fam e x
  fs : FirstCarrierLaw x
  sg : ∀ s, FX x (De.sg _ (dF c) s)
  rz : RenamingConditionOnPoint x
variable (H : c.Regs) (I : c.WindowInRange v)
include H I
theorem carrier_condition_of_injective_letters (G : c.cov.Good e) {σ : Type} [Fintype σ] {ρ : ∀ j, σ → c.LevelRowIndex j} (i : ∀ᶠ j in c.UU, (ρ j).Injective) (d) : CarrierPropertyBundle (cn c.S e (M := P v) (wd v 0 d (c.sg ρ) 0)) :=
  have m := fun a => (relation_zero_of_eventually_injective i).sm'.sub fun α => (0 : σ → ℕ) α ≤ a ∧ a < (0 : σ → ℕ) α + d α
  let ⟨Ψ, _⟩ := full_ex' G
  ⟨(c.bk.into _ _ _ (c.bk.const Ψ _ G)).1, cover_point_law_of_module_law G (hs_sum fun a l => module_law_of_affine_sheet (H.hon v I _ a l _ _ (m a)).2), fun s _ Ψ _ V => val_uniq (c.bk.const Ψ _ G) V ▸
    (op_kroneckerOne_copies (qk quasiIso_signMatrix) 1 _).trans (congrArg _ (kroneckerOne_signMatrix (R := ConstantFieldFamily K) (dF c) s ▸ (gr_iff fun _ => two_ne_zero.isUnit).1 (gr_ind _ _) s)),
    (RenamingConditionOnPoint.ind fun r b => bS_eq (lw.rename_iso r) Iso.id fun a l => ren_hon (m a).1 (H.hon v I _ a l _ _ (m a)).1 (b.mono fun _ b ω =>
      ⟨congrFun (congrArg (·.2.1) (b ω)), fun _ => rfl⟩)).cp.cp⟩
theorem rename_atom_eq_self {r : ℕ → Ren} (b : ∀ᶠ j in c.UU, ∀ ω, (∀ s, c.ξ j s ((r j).1 ω) = c.ξ j s ω) ∧ ∀ α : y.σ g δ, c.LetterResidueMap j (y.at _ α) ((r j).1 ω) = c.LetterResidueMap j (y.at _ α) ω) :
    c.S.ren r (Cx.letterAtom v N y) = Cx.letterAtom v N y := bS_eq (lw.rename_iso r) Iso.id fun a l => ren_hon small_single_rows_const.sm'.1 (H.hon v I _ _ (by omega) _ _ small_single_rows_const.sm').1
  (b.mono fun j b ω => ⟨(b ω).1, fun α => by simp only [fN, letterCount₂, (b ω).2]⟩)
theorem carrier_condition_of_thin (J : c.Jets) (O : OmU c) (hC : 2 * c.h ≤ c.C) (L : 5 ≤ c.C) (t : Thin v e s) (L₁ : Le' (c := c) 8 (s ·) (M ·)) (L₂ : Le' (c := c) 0 (M ·) (c.Q · ^ c.lam))
    (T : SideOperationFacts v e s M) (h : Car s M (Cx.letterAtom v N y) x) {x' : c.S.X (c.SideAuxiliaryType (P v) e')} (u : Up x x') (G : c.cov.Good e') : CarrierPropertyBundle x' ∧ SecondCarrierLaw y x' ∧ ∀ h : ∀ j, ΓK c y j, FX x' (pK h) := by
  obtain ⟨α, -⟩ := T.ex L₁ _ c.Z_finite_nonempty_le.2.1.choose_spec
  obtain ⟨τ⟩ := tw_ex (y := y) J O hC I t L₂ α h
  have f := fun a l => (H.hon v I _ a l _ _ (small_single_rows_const (N := N) (y := y)).sm').2
  refine ⟨⟨up_fam u G, fun _ _ _ r p z m => τ.fs J I (H.alg v I).1 (hs_sum fun a l => module_law_of_affine_sheet (f _ (by omega))) _ _ r p z (m.up u G), fun s => (fixed_of_kroneckerOne_apply_eq J quasiIso_signMatrix (τ.sg s)).up u G, ?_⟩,
    fun _ _ _ r p z m => τ.fn J I L (module_law_for_run small_single_rows_const.sm' f) _ _ r p z (m.up u G), fun h => (fixed_of_kroneckerOne_apply_eq J (quasiIsometry_group_matrix h) (τ.pm (fun h => rename_atom_eq_self H I (.of_forall fun j ω => ?_)) h)).up u G⟩
  · obtain ⟨-, _, q, rfl⟩ := u
    exact (carrier_letters_relation T α h fun r b => rename_atom_eq_self H I (b.mono fun _ b ω => ⟨congrFun (congrArg (·.2.1) (b ω)), fun _ => congrFun (congrArg (·.1) (b ω)) _⟩)).cp.op q
  · refine ⟨congrFun (congrArg (·.2.1) (coordinatePair_unit_action (h j).1 ω)), fun α => (congrFun (congrArg (·.1) (coordinatePair_unit_action (h j).1 ω)) _).trans ?_⟩
    simp only [Aff.app, Pi.add_apply, mulVec, (h j).2 α]; simp [carrierIndexValue]

end TranscendenceDegreeOne.E.De
end
