import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Analysis.Jets.JetsAtReading
import Gln.AbelianVarieties.PadicPeriodBound.JetModuleSystems.SubstitutionMatrices.JetsToModules
import Gln.AbelianVarieties.PadicPeriodBound.JetModuleSystems.ModuleSystems.Main

open Filter Topology Matrix Fintype MvPolynomial
open scoped NNReal Kronecker
noncomputable section
namespace TranscendenceDegreeOne.E.De
open AbcFoundations HCone HeightLimitLattices PeriodBoundConeSystems Classical JetModuleSystems JetModuleSystems.S JetModuleSystems.Vl JetModuleSystems.S.Lg
open MumfordTateTateForms.N (mx Tri)
attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid
set_option backward.isDefEq.respectTransparency false
variable {b : Base} {R G 𝔞 V : ℕ → Type} [∀ j, CommRing (R j)] [∀ j, Group (G j)] [∀ j, CommRing (𝔞 j)] [∀ j, Fintype (V j)] [∀ j, DecidableEq (V j)]
  {S : UltrafilterModuleSystem b R G} {ι κ ι' κ' ν μ : ExponentialSizeIndexSets b}
theorem lw : S.Laws := moduleSystemLawsStatement_holds _ _ _ S
theorem il : S.IntoLaws := mapsIntoStatement_holds _ _ _ S
theorem quasiInvertible_of_equiv (e : ∀ j, ι.ι j ≃ κ.ι j) : S.AsymptoticMatrixCondition (ι := ι) (κ := κ) fun j => mx _ (e j) := UltrafilterModuleSystem.AsymptoticMatrixCondition.equiv e
theorem qU {θ : Mat R ι ι} (h : ∀ᶠ j in (b.U : Filter ℕ), IsUnit (θ j)) : S.AsymptoticMatrixCondition θ :=
  lw.quasiIso_of_unit _ (fun j => (θ j)⁻¹) (h.mono fun _ h => have := (isUnit_iff_isUnit_det _).1 h; ⟨mul_nonsing_inv _ this, nonsing_inv_mul _ this⟩)
theorem q1 : S.AsymptoticMatrixCondition (ι := ι) (κ := ι) fun _ => 1 := qU (.of_forall fun _ => isUnit_one)
theorem nrE {θ θ' : Mat R κ ι} (h : ∀ᶠ j in (b.U : Filter ℕ), θ j = θ' j) : S.AreNearMatrices θ θ' :=
  .of_eq h
theorem qC {θ θ' : Mat R κ ι} (q : S.AsymptoticMatrixCondition θ) (h : ∀ᶠ j in (b.U : Filter ℕ), θ j = θ' j) : S.AsymptoticMatrixCondition θ' ∧ S.op θ' = S.op θ := ⟨lw.quasiIso_of_near _ _ q (nrE h), lw.op_nr _ _ q (nrE h)⟩
theorem sim0 : ι.Lil fun j => card (ι.ι j) - card (ι.ι j) := ExponentialSizeIndexSets.Sim.refl ι
theorem inj {θ : Mat R κ ι} (q : S.AsymptoticMatrixCondition θ) : Function.Injective (S.op θ) := (lw.op_iso _ q).1.1.injective
theorem sq {a : Mat R μ κ} {c : Mat R κ ι} {a' : Mat R μ ν} {c' : Mat R ν ι} (p : S.AsymptoticMatrixCondition a) (q : S.AsymptoticMatrixCondition c) (p' : S.AsymptoticMatrixCondition a') (q' : S.AsymptoticMatrixCondition c')
    (r : S.AreNearMatrices (fun j => a j * c j) fun j => a' j * c' j) (x) : S.op a (S.op c x) = S.op a' (S.op c' x) := by
  rw [← lw.op_mul _ _ p q, ← lw.op_mul _ _ p' q', lw.op_nr _ _ (lw.qi_mul _ _ p q) r]
theorem sub_eq {k α β α' β' : Type} [CommRing k] [Fintype β] [Fintype α'] {t : Matrix β' α' k} {s : Matrix β α k} (e : α ≃ α') (e' : β ≃ β')
    (z : ∀ y x, s y x = t (e' y) (e x)) : mx k e' * s = t * mx k e := (permMatrix_mul_eq_submatrix _ _).trans (Eq.trans (by ext; simp [z]) (JetModuleSystems.S.mul_functionMatrix _ _).symm)
theorem sub {t : Mat R κ' ι'} {s : Mat R κ ι} (e : ∀ j, ι.ι j ≃ ι'.ι j) (e' : ∀ j, κ.ι j ≃ κ'.ι j) (z : ∀ j y x, s j y x = t j (e' j y) (e j x)) (q : S.AsymptoticMatrixCondition s ∨ S.AsymptoticMatrixCondition t) :
    (S.AsymptoticMatrixCondition s ∧ S.AsymptoticMatrixCondition t) ∧ ∀ y, S.op (fun j => mx _ (e' j)) (S.op s y) = S.op t (S.op (fun j => mx _ (e j)) y) := by
  have z' := fun j => sub_eq (e j) (e' j) (z j)
  have a : ∀ {ι κ ι' κ' : ExponentialSizeIndexSets b} {t : Mat R κ' ι'} {s : Mat R κ ι} (e : ∀ j, ι.ι j ≃ ι'.ι j) (e' : ∀ j, κ.ι j ≃ κ'.ι j), (∀ j y x, s j y x = t j (e' j y) (e j x)) → S.AsymptoticMatrixCondition s → S.AsymptoticMatrixCondition t :=
    fun e e' z q => ((((quasiInvertible_of_equiv e').mul q).nr (.of_eq (.of_forall fun j => sub_eq (e j) (e' j) (z j)))).of_mul (quasiInvertible_of_equiv (S := S) e).sim).1
  have q : S.AsymptoticMatrixCondition s ∧ S.AsymptoticMatrixCondition t := q.elim (fun q => ⟨q, a e e' z q⟩) fun q => ⟨a (fun j => (e j).symm) (fun j => (e' j).symm) (by simp [z]) q, q⟩
  exact ⟨q, sq (quasiInvertible_of_equiv e') q.1 q.2 (quasiInvertible_of_equiv e) (nrE (.of_forall z'))⟩
theorem mm (e : ∀ j, ι.ι j ≃ κ.ι j) (e' : ∀ j, κ.ι j ≃ μ.ι j) (y : S.X ι) :
    S.op (fun j => mx _ (e' j)) (S.op (fun j => mx _ (e j)) y) = S.op (fun j => mx _ ((e j).trans (e' j))) y := by
  rw [← lw.op_mul _ _ (quasiInvertible_of_equiv e') (quasiInvertible_of_equiv e)]; simp only [JetModuleSystems.S.functionMatrix_mul]; rfl
abbrev ml (t' : Mat R μ κ) (t : Mat R κ ι) : Mat R μ ι := fun j => t' j * t j
abbrev sm (f : ∀ j, R j) (t : Mat R κ ι) : Mat R κ ι := fun j => f j • t j
abbrev ci (R : ℕ → Type) [∀ j, CommRing (R j)] (t : Mat (fun _ => ℤ) κ ι) : Mat R κ ι := fun j => (t j).map (Int.castRingHom _)
abbrev k1 (ν : ExponentialSizeIndexSets b) (t : Mat R κ ι) : Mat R (κ.mul ν) (ι.mul ν) := fun j => t j ⊗ₖ (1 : Matrix (ν.ι j) (ν.ι j) (R j))
theorem qk {t : Mat R κ ι} (q : S.AsymptoticMatrixCondition t) : S.AsymptoticMatrixCondition (k1 ν t) := lw.quasiIso_kronecker _ _ q q1
theorem op_kroneckerOne_copies {t : Mat R κ ι} (q : S.AsymptoticMatrixCondition t) (ρ : Rg G ν) (x) : S.op (k1 ν t) (S.cp ρ x) = S.cp ρ (S.op t x) :=
  lw.copies_operator_compat ρ ρ t _ q q1 (.of_forall fun _ _ _ h => by rw [not_not.1 (mt one_apply_ne h)]) x
theorem renaming_one_apply (x : S.X ι) : S.ren (fun _ => 1) x = x := lw.rename_one₂ _ (.of_forall fun _ => rfl) x
theorem fix_of {𝒱} {x : S.X ι} {θ : Mat R ι ι} (i : S.Into 𝒱 x x) (q : S.AsymptoticMatrixCondition θ) (h : ∀ᶠ j in (b.U : Filter ℕ), (1, θ j) ∈ 𝒱 j) : S.op θ x = x :=
  (congrArg _ (renaming_one_apply x)).symm.trans (il.eq _ _ _ (fun _ => 1) θ i h q le_rfl)
def eV (α β γ : Type) : (α × β) × γ ≃ (α × γ) × β := ⟨fun a => ((a.1.1, a.2), a.1.2), fun a => ((a.1.1, a.2), a.1.2), fun _ => rfl, fun _ => rfl⟩
variable (S μ) in
def wV (z : S.X (ι.mul ν)) : S.X ((ι.mul μ).mul ν) := S.op (ι := (ι.mul ν).mul μ) (κ := (ι.mul μ).mul ν) (fun _ => mx _ (eV _ _ _)) (S.cp 1 z)
variable (S μ) in
def wD (z : S.X (ι.mul ν)) : S.X (ι.mul (ν.mul μ)) := S.op (ι := (ι.mul ν).mul μ) (κ := ι.mul (ν.mul μ)) (fun _ => mx _ (Equiv.prodAssoc _ _ _)) (S.cp 1 z)
theorem moduleEmbedding_injective : Function.Injective (wV S μ (ι := ι) (ν := ν)) := (inj (quasiInvertible_of_equiv (ι := (ι.mul ν).mul μ) (κ := (ι.mul μ).mul ν) _)).comp (lw.cp_iso _).1.injective
theorem moduleMap_copy (x : S.X ι) : wD S μ (S.cp (ν := ν) 1 x) = S.cp 1 x := (lw.cp_cp 1 1 x).trans (congrArg (S.cp · x) (funext₂ fun _ _ => mul_one _))
abbrev MatrixRingHomFamily (𝔞 R : ℕ → Type) [∀ j, CommRing (R j)] [∀ j, CommRing (𝔞 j)] (ν : ExponentialSizeIndexSets b) := ∀ j, 𝔞 j →+* Matrix (ν.ι j) (ν.ι j) (R j)
abbrev vi (r : MatrixRingHomFamily 𝔞 R ν) (t : Mat 𝔞 κ ι) : Mat R (κ.mul ν) (ι.mul ν) := fun j => via (r j) (t j)
variable {r : MatrixRingHomFamily 𝔞 R ν} {z z' : S.X (ι.mul ν)}
theorem quasiInvertible_via_mul {t' : Mat 𝔞 μ κ} {t : Mat 𝔞 κ ι} (q' : S.AsymptoticMatrixCondition (vi r t')) (q : S.AsymptoticMatrixCondition (vi r t)) : S.AsymptoticMatrixCondition (vi r (ml t' t)) ∧
    ∀ y, S.op (vi r (ml t' t)) y = S.op (vi r t') (S.op (vi r t) y) := by
  rw [show vi r (ml t' t) = ml (vi r t') (vi r t) from funext fun j => via_mul _ _ _]; exact ⟨q'.mul q, lw.op_mul _ _ q' q⟩
theorem moduleEmbedding_op_comm {t : Mat 𝔞 κ ι} (q : S.AsymptoticMatrixCondition (vi r t)) : S.AsymptoticMatrixCondition (vi r (k1 μ t)) ∧ ∀ z, S.op (vi r (k1 μ t)) (wV S μ z) = wV S μ (S.op (vi r t) z) :=
  let ⟨a, c⟩ := sub (S := S) (t := vi r (k1 μ t)) (s := k1 μ (vi r t)) (fun _ => eV _ _ _) (fun _ => eV _ _ _)
    (fun j y x => by by_cases h : y.2 = x.2 <;> simp [via, eV, one_apply, h]) (.inl (qk q))
  ⟨a.2, fun z => (c _).symm.trans (congrArg _ (op_kroneckerOne_copies q 1 z))⟩
variable (z r) in
def IsModuleOverImage : Prop := S.Into (RenamingMatrixPairSets.of (ι := ι.mul ν) (κ := ι.mul ν) fun j => Set.range fun a => (1 : Matrix (ι.ι j) (ι.ι j) (R j)) ⊗ₖ r j a) z z
abbrev o1 (ι : ExponentialSizeIndexSets b) (t : Mat R κ μ) : Mat R (ι.mul κ) (ι.mul μ) := fun j => (1 : Matrix (ι.ι j) (ι.ι j) (R j)) ⊗ₖ t j
theorem IsModuleOverImage.wV (h : IsModuleOverImage r z) {t : Mat 𝔞 μ μ} (q : S.AsymptoticMatrixCondition (vi r (o1 ι t))) : S.op (vi r (o1 ι t)) (wV S μ z) = wV S μ z :=
  let ⟨a, c⟩ := sub (S := S) (t := vi r (o1 ι t)) (s := fun j y x => vi r (o1 ι t) j (eV _ _ _ y) (eV _ _ _ x)) (ι := (ι.mul ν).mul μ) (κ := (ι.mul ν).mul μ) (fun _ => eV _ _ _) (fun _ => eV _ _ _) (fun _ _ _ => rfl) (.inr q)
  (c _).symm.trans (congrArg _ (fix_of (il.tn _ _ _ 1 1 h) a.1 (.of_forall fun j => ⟨rfl, fun a' a => Submodule.subset_span ⟨by simp, t j a' a, by
    ext y x; by_cases h : y.1 = x.1 <;> simp [via, eV, one_apply, h]⟩⟩)))
theorem IsModuleOverImage.smul (h : IsModuleOverImage r z) {f : ∀ j, 𝔞 j} {t : Mat 𝔞 ι ι} (q : S.AsymptoticMatrixCondition (vi r (sm f t))) : S.AsymptoticMatrixCondition (vi r t) ∧ S.op (vi r (sm f t)) z = S.op (vi r t) z := by
  have e : (vi r (sm f t)) = ml (vi r t) (o1 (κ := ν) (μ := ν) ι fun j => r j (f j)) := funext fun j => by
    rw [ml, o1, ← via_smul, vi, vi, ← via_mul, Matrix.mul_smul, Matrix.mul_one]
  rw [e] at q ⊢
  obtain ⟨a, c⟩ := lw.quasiIso_of_mul _ _ sim0 q
  exact ⟨a, by rw [lw.op_mul _ _ a c, fix_of h c (.of_forall fun j => ⟨rfl, _, rfl⟩)]⟩
theorem copy_one_module_property (x : S.X ι) : IsModuleOverImage r (S.cp 1 x) := by
  have := il.one (fun _ => 1) _ x (q1 (S := S))
  rw [lw.op_one, renaming_one_apply] at this
  refine il.mono _ _ _ _ (il.tn _ _ _ 1 1 this) (.of_forall ?_)
  rintro j ⟨_, _⟩ ⟨rfl, a, rfl⟩
  refine Submodule.subset_span ⟨rfl, fun q' q => ?_⟩
  exact Set.mem_of_eq_of_mem (y := (_, r j a q' q • 1)) (Prod.ext rfl (by ext; simp [mul_comm])) (by
    change _ • _ ∈ Submodule.span _ _; exact Submodule.smul_mem _ _ (Submodule.subset_span (Prod.ext (inv_mul_cancel _) rfl)))
structure HighOrderJetData (b : Base) (e : ∀ j, V j → ℕ) where
  n : ∀ j, V j → ℕ
  pos : ∀ j v, 0 < n j v
  small : ∃ C : ℝ, ∀ᶠ j in (b.U : Filter ℕ), Real.log (card (ExponentBox₅ (n j))) ≤ C * b.H₀ j
  lim : Tendsto (fun j => ∑ v, (e j v : ℝ) / n j v) b.U (𝓝 0)
variable {e : ∀ j, V j → ℕ} (t : HighOrderJetData b e)
abbrev HighOrderJetData.ix : ExponentialSizeIndexSets b := { ι := fun j => ExponentBox₅ (t.n j), ne := fun j => ⟨fun v => ⟨0, t.pos j v⟩⟩, small := t.small }
abbrev IntegralRingInVariables (V : ℕ → Type) (j : ℕ) := MvPolynomial (V j) ℤ
abbrev HighOrderJetData.integralJetMatrix (R : ℕ → Type) [∀ j, CommRing (R j)] (θ : Mat (IntegralRingInVariables V) κ ι) : Mat R (κ.mul t.ix) (ι.mul t.ix) := ci R (vi (ν := t.ix) (fun j => (Vl.J ℤ (t.n j)).toRingHom) θ)
variable (r) in
def HighOrderJetData.ρ : MatrixRingHomFamily (fun j => MvPolynomial (V j) (𝔞 j)) R (ν.mul t.ix) := fun j =>
  (reindexAlgEquiv (R j) _ (Equiv.prodComm _ _)).toRingEquiv.toRingHom.comp ((blockMatrixHom (r j) _).comp (Vl.J (𝔞 j) (t.n j)).toRingHom)
theorem HighOrderJetData.ρ_apply (j p y x) : t.ρ r j p y x = r j (Vl.J _ (t.n j) p y.2 x.2) y.1 x.1 := rfl
theorem J_C {k V : Type} [CommRing k] [Fintype V] [DecidableEq V] {n : V → ℕ} (a : k) : Vl.J k n (C a) = a • 1 := ((Vl.J k n).commutes a).trans (Algebra.algebraMap_eq_smul_one a)
theorem J_nil {k V : Type} [CommRing k] [Fintype V] [DecidableEq V] {n : V → ℕ} (y) : Vl.J k n (X y ^ n y) = 0 := Matrix.ext fun a c => by
  rw [J_apply, X_pow_eq_monomial, monomial_mul, coeff_monomial, if_neg fun e => ?_, Matrix.zero_apply]
  have := DFunLike.congr_fun e y
  have := (a y).2
  simp only [Finsupp.add_apply, Finsupp.single_eq_same, mon_apply] at *
  omega
theorem via_J {k V α : Type} [CommRing k] [Fintype V] [DecidableEq V] [Fintype α] (n : V → ℕ) (θ : Matrix α α (MvPolynomial V ℤ)) (T : Matrix α α k) :
    via (Vl.J k n).toRingHom (θ.map (MvPolynomial.map (Int.castRingHom k)) * T.map C) = (via (Vl.J ℤ n).toRingHom θ).map (Int.castRingHom k) * T ⊗ₖ (1 : Matrix (ExponentBox₅ n) (ExponentBox₅ n) k) := by
  rw [via_mul]; congr 1 <;> ext y x
  · refine (J_apply _ _ _).trans (.trans ?_ (congrArg (Int.castRingHom k) (J_apply _ _ _)).symm)
    rw [← coeff_map, map_mul, map_monomial, (Int.castRingHom k).map_one]; rfl
  · exact congrFun₂ (J_C _) _ _
theorem HighOrderJetData.ρ_nil (j y) : t.ρ r j (X y ^ t.n j y) = 0 := (congrArg (fun s => reindexAlgEquiv (R j) _ (Equiv.prodComm _ _) (blockMatrixHom (r j) _ s)) (J_nil y)).trans (by rw [map_zero, map_zero])
theorem HighOrderJetData.ρ_comm {j s} (h : ∀ a, Commute s (r j a)) (p) : Commute (s ⊗ₖ (1 : Matrix (ExponentBox₅ (t.n j)) _ (R j))) (t.ρ r j p) := Matrix.ext fun y x => by
  refine Eq.trans ?_ ((congrFun₂ (h (Vl.J _ (t.n j) p y.2 x.2)).eq y.1 x.1).trans ?_) <;> simp [mul_apply, sum_prod_type, one_apply] <;> rfl
theorem viaRepresentation_int_matrix (s : Mat (fun _ => ℤ) κ ι) : vi r (ci _ s) = k1 ν (ci _ s) := by
  funext j; ext y x; simp [via, ← diagonal_intCast, diagonal_apply, one_apply]
variable (z) (θ θ' : Mat (IntegralRingInVariables V) ι ι)
def HighOrderJetData.JetsToModulesProperty : Prop := (S.AsymptoticMatrixCondition (t.integralJetMatrix R θ) ∧ S.AsymptoticMatrixCondition (t.integralJetMatrix R θ')) ∧ S.op (k1 ν (t.integralJetMatrix R θ)) (wV S t.ix z) = S.op (k1 ν (t.integralJetMatrix R θ')) (wV S t.ix z)
abbrev ext (T : Mat 𝔞 ι ι) : Mat (fun j => MvPolynomial (V j) (𝔞 j)) ι ι := fun j => (θ j).map (MvPolynomial.map (Int.castRingHom _)) * (T j).map C
variable {t z θ θ'}
theorem rv₀ {T : Mat 𝔞 ι ι} (q : S.AsymptoticMatrixCondition (vi r T)) (p : S.AsymptoticMatrixCondition (t.integralJetMatrix R θ)) : S.AsymptoticMatrixCondition (vi (t.ρ r) (ext θ T)) ∧ S.op (ι := ι.mul (ν.mul t.ix)) (κ := (ι.mul t.ix).mul ν)
    (fun _ => mx _ ((Equiv.prodAssoc _ _ _).symm.trans (eV _ _ _))) (S.op (vi (t.ρ r) (ext θ T)) (wD S _ z)) = S.op (k1 ν (t.integralJetMatrix R θ)) (wV S _ (S.op (vi r T) z)) := by
  have p' : S.AsymptoticMatrixCondition (vi r (t.integralJetMatrix 𝔞 θ)) := by rw [viaRepresentation_int_matrix]; exact qk p
  obtain ⟨a, c⟩ := quasiInvertible_via_mul p' (moduleEmbedding_op_comm (μ := t.ix) q).1
  obtain ⟨d, f⟩ := sub (s := vi (t.ρ r) (ext θ T)) (t := vi r (ml (t.integralJetMatrix 𝔞 θ) (k1 t.ix T))) (fun _ => (Equiv.prodAssoc _ _ _).symm.trans (eV _ _ _)) (fun _ => (Equiv.prodAssoc _ _ _).symm.trans (eV _ _ _))
    (fun j y x => congrArg (fun s : Matrix (_ × _) (_ × _) _ => r j (s (y.1, y.2.2) (x.1, x.2.2)) y.2.1 x.2.1) (via_J (t.n j) (θ j) (T j))) (.inr a)
  exact ⟨d.1, by rw [f, c, wD, mm, ← (moduleEmbedding_op_comm q).2]; exact congrFun (congrArg _ (viaRepresentation_int_matrix _)) _⟩
theorem jets_related_of_op_eq {T : Mat 𝔞 ι ι} (q : S.AsymptoticMatrixCondition (vi r T)) (p : S.AsymptoticMatrixCondition (t.integralJetMatrix R θ)) (p' : S.AsymptoticMatrixCondition (t.integralJetMatrix R θ')) (h : S.AsymptoticMatrixCondition (vi (t.ρ r) (ext θ T)) → S.AsymptoticMatrixCondition (vi (t.ρ r) (ext θ' T)) →
    S.op (vi (t.ρ r) (ext θ T)) (wD S _ z) = S.op (vi (t.ρ r) (ext θ' T)) (wD S _ z)) : t.JetsToModulesProperty (S.op (vi r T) z) θ θ' :=
  ⟨⟨p, p'⟩, by rw [← (rv₀ q p).2, ← (rv₀ q p').2, h (rv₀ (z := z) q p).1 (rv₀ (z := z) q p').1]⟩
theorem graded_moduleEmbedding (d : ∀ j, μ.ι j → ℕ) : S.gr (ι := (ι.mul μ).mul ν) (fun j y => d j y.1.2) 1 (wV S μ z) = wV S μ z := by
  rw [wV, lw.gr_op (ι := (ι.mul ν).mul μ) (fun j y => d j y.2) _ 1 1 _ _ (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl) (quasiInvertible_of_equiv _) (.of_forall fun j => ⟨fun y x => ?_, fun _ _ _ => rfl⟩),
    lw.grading_copies_compat 0 _ 1 1 1 1 (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl) (by simp) fun _ _ _ => rfl, lw.gr_zero]
  by_cases h : y = eV _ _ _ x
  · subst h; simp [eV]
  · simp [mx, h]
section
variable {F k : ℕ → Type} [∀ j, Field (F j)] [∀ j, Field (k j)] {W : ∀ j, LeveledPartitionPartyModel (F j)} {rp : ∀ j, FieldMatrixRepresentation (F j) (k j)} {L : StableSubobjectLattices W rp b} {m : LevelwiseModuleStructure L}
  {ψ : MatrixRingHomFamily (IntegralRingInVariables V) k ν} {z : m.ms.X (ι.mul ν)}
theorem spec₀ (h : IsModuleOverImage ψ z) (p : m.ms.AsymptoticMatrixCondition (t.integralJetMatrix k θ)) (q : m.ms.AsymptoticMatrixCondition (vi ψ θ)) (d : ∀ᶠ j in (b.U : Filter ℕ), ∀ v, (∀ y x, (θ j y x).degreeOf v ≤ e j v) ∨ ψ j (X v ^ e j v) = 0) :
    m.ms.gr (ι := (ι.mul t.ix).mul ν) (fun j y => lex y.1.2) 1 (m.ms.op (vi ψ (o1 (κ := t.ix) (μ := t.ix) ι fun j => bin ℤ (t.n j) (t.n j)))
      (m.ms.op (k1 ν (t.integralJetMatrix k θ)) (wV _ _ z))) = wV _ _ (m.ms.op (vi ψ θ) z) := by
  let B : Mat (IntegralRingInVariables V) (ι.mul t.ix) (ι.mul t.ix) := fun j => of fun y x => TaylorShiftJetMatrix _ (θ j y.1 x.1) y.2 x.2
  have tri : ∀ j, Tri (fun y => lex y.1.2) (fun y => lex y.1.2) (vi ψ B j) (vi ψ (k1 t.ix θ) j) := fun j y x => have := mulMatrix_lex_triangular (θ j y.1.1 x.1.1) y.1.2 x.1.2
    ⟨fun l => by simp [B, via, this.1 l], by
      have e : k1 t.ix θ j y.1 x.1 = scalar _ (θ j y.1.1 x.1.1) y.1.2 x.1.2 := by simp [diagonal_apply, one_apply]
      simp only [B, via, e, this.2, of_apply]; split_ifs <;> simp⟩
  obtain ⟨q₀, f₀⟩ := moduleEmbedding_op_comm (μ := t.ix) q
  have q₂ := lw.quasiIso_triangular _ _ _ _ q₀ (.of_forall tri)
  have qc : m.ms.AsymptoticMatrixCondition (vi ψ (o1 (κ := t.ix) (μ := t.ix) ι fun j => bin ℤ (t.n j) (t.n j))) :=
    qU (.of_forall fun j => (isUnit_one.kronecker ((isUnit_iff_isUnit_det _).2 bin_unit)).map (blockMatrixHom (ψ j) _))
  rw [sq qc (qk p) q₂ qc (ExponentialSizeIndexSets.Lil.of_le (g := fun j => 2 * (∑ v, (e j v : ℝ) / t.n j v) * card (((ι.mul t.ix).mul ν).ι j))
    (negligible_two_mul_card_of_tendsto_zero t.lim) (d.mono fun j h => ⟨Nat.cast_nonneg _, (rank_edge (fun y => JetBoxIndexCondition (e j) y.1.2) fun y x hy hx => ?_).trans ?_⟩)), h.wV qc,
    lw.gr_op _ _ 1 1 _ _ (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl) q₀ (.of_forall fun j => ⟨tri j, fun _ _ _ => rfl⟩), graded_moduleEmbedding (μ := t.ix) fun j => lex (e := t.n j), f₀]
  · have := mulMatrix_mul_binomial_sub_mem (I := RingHom.ker (ψ j)) (fun v => (h v).imp_left fun a => a y.1.1 x.1.1)
      (fun v => not_le.1 fun a => hy ⟨v, a⟩) fun v => not_le.1 fun a => hx ⟨v, a⟩
    rw [← viaRepresentation_int_matrix (r := ψ)]
    simp only [vi, ← via_mul]
    refine sub_eq_zero.2 (congrFun₂ (show ψ j _ = ψ j _ from ?_) _ _)
    refine Eq.trans (congrArg _ ?_) (((RingHom.sub_mem_ker_iff _).1 this).trans (congrArg _ (blkR _ (fun i i' => TaylorShiftJetMatrix _ (θ j i i')) y.1 x.1).symm))
    simp [mul_apply, sum_prod_type, one_apply, via, J_apply]
  · have := card_box_edge_le (e j) (t.pos j)
    rw [card_congr (β := ι.ι j × {a // JetBoxIndexCondition (e j) a} × ν.ι j) ⟨fun y => (y.1.1.1, ⟨_, y.2⟩, y.1.2), fun y => ⟨((y.1, y.2.1), y.2.2), y.2.1.2⟩, fun _ => rfl, fun _ => rfl⟩]
    simp only [card_prod, Nat.cast_mul]
    nlinarith [mul_le_mul_of_nonneg_left this (mul_pos (ι.pos j) (ν.pos j)).le]
theorem spec (u : t.JetsToModulesProperty z θ θ') (h : IsModuleOverImage ψ z) (q : m.ms.AsymptoticMatrixCondition (vi ψ θ)) (q' : m.ms.AsymptoticMatrixCondition (vi ψ θ')) (d : ∀ᶠ j in (b.U : Filter ℕ), ∀ v,
    (∀ y x, (θ j y x).degreeOf v ≤ e j v ∧ (θ' j y x).degreeOf v ≤ e j v) ∨ ψ j (X v ^ e j v) = 0) : m.ms.op (vi ψ θ) z = m.ms.op (vi ψ θ') z := moduleEmbedding_injective (μ := t.ix) (by
  rw [← spec₀ h u.1.1 q (d.mono fun _ d v => (d v).imp_left fun a y x => (a y x).1), ← spec₀ h u.1.2 q' (d.mono fun _ d v => (d v).imp_left fun a y x => (a y x).2), u.2])
end

end TranscendenceDegreeOne.E.De
