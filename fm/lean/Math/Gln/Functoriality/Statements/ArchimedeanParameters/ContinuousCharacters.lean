import Gln.Functoriality.Statements.ArchimedeanWeilGroups.WeightVectors
import Gln.Functoriality.SmallRank.AutomorphicForms.CuspidalBasics.IdeleClassCompactness
import Gln.Functoriality.Statements.ArchimedeanParameters.LocalStatements
import Gln.Functoriality.Statements.ArchimedeanParameters.CuspFormStatement
import Gln.Functoriality.Statements.ArchimedeanParameters.StandardModuleNonzero
import Gln.Functoriality.Statements.ArchimedeanWeilGroups.Structure
import Gln.Functoriality.SmallRank.AutomorphicForms.LocalComponents.AdelicTopology
import Gln.Functoriality.Statements.ArchimedeanParameters.CombinedStatement
import Gln.Functoriality.Statements.ArchimedeanParameters.ExistenceUniquenessWeights
import Gln.Functoriality.Statements.ArchimedeanExactness.CuspFormTransport
import Gln.Functoriality.Statements.ArchimedeanParameters.StandardModules
import Gln.Functoriality.Statements.AutomorphicForms.ModelComparison.Archimedean
import Gln.Functoriality.SmallRank.GaloisRepresentations.Basics.ArchimedeanWeights
import Gln.Functoriality.SmallRank.PadicGroups.JacquetExponents.PolynomialRoots
import Gln.Functoriality.Statements.ArchimedeanExactness.SymmetricPowerRecursion
import Gln.Functoriality.Statements.ArchimedeanParameters.Nonvacuity
import Gln.Functoriality.Statements.ArchimedeanParameters.DiscreteSeriesTypes
import Gln.Functoriality.Statements.ArchimedeanParameters.Normalisation
import Gln.Functoriality.Statements.ArchimedeanParameters.TrivialRepresentation
section
open NumberField Complex
open scoped Quaternion Classical
noncomputable section
namespace ArchimedeanWeilGroup.ComplexUnitsCharacters
open ArchimedeanLanglandsParameter (W complexQuasiCharacter)
open ArchimedeanWeilGroup.WeilGroupStructure ArchimedeanWeilGroup.ComplexCharacterIndependence ArchimedeanWeilGroup.WeightVectorBasis
def eU (w : ℂ) : ℂˣ := Units.mk0 (Complex.exp w) (Complex.exp_ne_zero w)
theorem continuous_expUnit₂ : Continuous eU :=
  Units.isEmbedding_val₀.continuous_iff.2 (by
    show Continuous fun w => Complex.exp w
    exact Complex.continuous_exp)
theorem expUnit_add₃ (a b : ℂ) : eU (a + b) = eU a * eU b := Units.ext (Complex.exp_add a b)
theorem expUnit_zero₃ : eU 0 = 1 := Units.ext Complex.exp_zero
theorem exists_eq_complexChar_of_continuous (c : ℂˣ →* ℂ) (hc : Continuous c) : ∃ l u, ∀ z : ℂˣ, c z = complexQuasiCharacter l u z := by
  have c1 : c 1 = 1 := map_one c
  obtain ⟨a, ha⟩ := AutomorphicRepresentationsGL.exists_exp (f := fun t : ℝ => c (eU t))
    (hc.comp (continuous_expUnit₂.comp continuous_ofReal)) (by simp [expUnit_zero₃])
    fun s t => by simp only [ofReal_add, expUnit_add₃, map_mul]
  obtain ⟨b, hb⟩ := AutomorphicRepresentationsGL.exists_exp (f := fun t : ℝ => c (eU (t * I)))
    (hc.comp (continuous_expUnit₂.comp (continuous_ofReal.mul continuous_const))) (by simp [expUnit_zero₃])
    fun s t => by simp only [ofReal_add, add_mul, expUnit_add₃, map_mul]
  have h2 : Complex.exp (b * (2 * Real.pi : ℝ)) = 1 := by
    rw [← hb (2 * Real.pi)]
    have : eU (((2 * Real.pi : ℝ) : ℂ) * I) = 1 := Units.ext (by
      simp [eU, Complex.exp_two_pi_mul_I])
    rw [this, c1]
  obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.1 h2
  have p0 : ((2 * Real.pi : ℝ) : ℂ) ≠ 0 := by
    simp [Real.pi_ne_zero]
  have hbn : b = n * I := by
    apply mul_right_cancel₀ p0
    rw [hn]; push_cast; ring
  refine ⟨n, a / 2, fun z => ?_⟩
  have n0 : ‖(z : ℂ)‖ ≠ 0 := by simp
  have n0' : (‖(z : ℂ)‖ : ℂ) ≠ 0 := by exact_mod_cast n0
  have e : z = eU (Real.log ‖(z : ℂ)‖ : ℝ) * eU ((Complex.arg z : ℝ) * I) := by
    apply Units.ext
    simp only [eU, Units.val_mul, Units.val_mk0]
    rw [← ofReal_exp, Real.exp_log (by positivity), Complex.norm_mul_exp_arg_mul_I]
  have e2 : (z : ℂ) / ‖(z : ℂ)‖ = Complex.exp ((Complex.arg z : ℝ) * I) := by
    rw [div_eq_iff n0', mul_comm, Complex.norm_mul_exp_arg_mul_I]
  conv_lhs => rw [e]
  rw [map_mul, ha, hb, hbn, complexQuasiCharacter, e2, ← Complex.exp_int_mul, Complex.cpow_def_of_ne_zero n0', ← Complex.exp_add,
    ← Complex.exp_add, ← Complex.ofReal_log (norm_nonneg _)]
  congr 1
  ring
theorem continuousAt_complexChar (l : ℤ) (u : ℂ) {z : ℂ} (hz : z ≠ 0) : ContinuousAt (complexQuasiCharacter l u) z := by
  have n0 : (‖z‖ : ℂ) ≠ 0 := by simpa using hz
  have c1 : ContinuousAt (fun z : ℂ => (‖z‖ : ℂ)) z := continuous_ofReal.continuousAt.comp continuous_norm.continuousAt
  unfold complexQuasiCharacter
  refine ContinuousAt.mul (ContinuousAt.zpow₀ (continuousAt_id.div c1 n0) l (.inl (div_ne_zero hz n0))) ?_
  refine ContinuousAt.cpow c1 continuousAt_const ?_
  exact Complex.ofReal_mem_slitPlane.2 (norm_pos_iff.2 hz)
end ArchimedeanWeilGroup.ComplexUnitsCharacters
end
end
section
open NumberField Complex
open scoped Quaternion Classical
noncomputable section
namespace ArchimedeanWeilGroup.DiagonalRepSemisimple
open ArchimedeanLanglandsParameter (W complexQuasiCharacter)
open ArchimedeanWeilGroup.WeilGroupStructure ArchimedeanWeilGroup.ComplexCharacterIndependence ArchimedeanWeilGroup.WeightVectorBasis ArchimedeanWeilGroup.ComplexUnitsCharacters
variable {F : Type} [Field F] {τ : F →+* ℂ}
def cz (x : ℍˣ) : ℂ := ⟨x.val.re, x.val.imI⟩
def cj (x : ℍˣ) : ℂ := ⟨x.val.imJ, x.val.imK⟩
theorem continuous_complexPart : Continuous fun x : W τ => cz x.1 := by
  have a : Continuous fun x : W τ => x.1.val := Units.continuous_val.comp continuous_subtype_val
  have e : (fun x : W τ => cz x.1) = fun x => (x.1.val.re : ℂ) + (x.1.val.imI : ℂ) * I := by
    funext x; exact Complex.mk_eq_add_mul_I _ _
  rw [e]
  exact (continuous_ofReal.comp (Quaternion.continuous_re.comp a)).add
    ((continuous_ofReal.comp (Quaternion.continuous_imI.comp a)).mul continuous_const)
theorem continuous_jPart : Continuous fun x : W τ => cj x.1 := by
  have a : Continuous fun x : W τ => x.1.val := Units.continuous_val.comp continuous_subtype_val
  have e : (fun x : W τ => cj x.1) = fun x => (x.1.val.imJ : ℂ) + (x.1.val.imK : ℂ) * I := by
    funext x; exact Complex.mk_eq_add_mul_I _ _
  rw [e]
  exact (continuous_ofReal.comp (Quaternion.continuous_imJ.comp a)).add
    ((continuous_ofReal.comp (Quaternion.continuous_imK.comp a)).mul continuous_const)
theorem complexPart_ne_zero_of_inC {x : ℍˣ} (h : InC x) : cz x ≠ 0 := fun e => by
  have e1 := congrArg Complex.re e
  have e2 := congrArg Complex.im e
  exact not_both h ⟨e1, e2⟩
theorem jPart_ne_zero_of_inJ {x : ℍˣ} (h : InJ x) : cj x ≠ 0 := fun e => by
  have e1 := congrArg Complex.re e
  have e2 := congrArg Complex.im e
  exact not_both ⟨e1, e2⟩ h
theorem inC_of_complexPart_ne_zero {x : W τ} (h : cz x.1 ≠ 0) : InC x.1 :=
  (cases τ x).resolve_right fun q => h (Complex.ext q.1 q.2)
theorem inJ_of_jPart_ne_zero {x : W τ} (h : cj x.1 ≠ 0) : InJ x.1 :=
  (cases τ x).resolve_left fun q => h (Complex.ext q.1 q.2)
theorem cont_of_diag {n : ℕ} {ρ : Representation ℂ (W τ) (Fin n → ℂ)} (h : Diag ρ) (v : Fin n → ℂ) :
    Continuous fun x => ρ x v := by
  obtain ⟨ι, _, b, w, hb⟩ := diag_ex h
  let G : (Fin n → ℂ) → ℂ → (Fin n → ℂ) := fun v z => ∑ a, (b.repr v a * complexQuasiCharacter (w a).1 (w a).2 z) • b a
  have hG : ∀ v (z : ℂˣ), ρ (toW τ z) v = G v z := fun v z => by
    conv_lhs => rw [← b.sum_repr v]
    rw [map_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [map_smul, hb a z, smul_smul]
  have cG : ∀ v (z : ℂ), z ≠ 0 → ContinuousAt (G v) z := fun v z hz =>
    tendsto_finsetSum _ fun a _ => ((continuousAt_const.mul (continuousAt_complexChar _ _ hz)).smul continuousAt_const)
  have eC : ∀ y : W τ, InC y.1 → ρ y v = G v (cz y.1) := fun y hy => by
    obtain ⟨z, e1, e2⟩ := exists_eq_complexUnitToQuat_of_inC hy
    obtain rfl : y = toW τ z := Subtype.ext e1
    rw [hG]; exact congrArg _ e2
  refine continuous_iff_continuousAt.2 fun x => ?_
  rcases cases τ x with hx | hx
  · refine ContinuousAt.congr (ContinuousAt.comp (f := fun x : W τ => cz x.1) (cG v _ (complexPart_ne_zero_of_inC hx)) continuous_complexPart.continuousAt) ?_
    filter_upwards [continuous_complexPart.continuousAt.eventually_ne (complexPart_ne_zero_of_inC hx)] with y hy
    exact (eC y (inC_of_complexPart_ne_zero hy)).symm
  · have hτ : IsRealEmbedding τ := by_contra fun n => not_both (inC_of_not_isRealEmbedding n x) hx
    let j : W τ := ⟨quatJUnit, j_mem τ hτ⟩
    have eJ : ∀ y : W τ, InJ y.1 → ρ y v = G (ρ j v) (cj y.1) := fun y hy => by
      obtain ⟨z, e1⟩ := exists_eq_mul_quatJUnit_of_inJ hy
      obtain rfl : y = toW τ z * j := Subtype.ext e1
      have : cj (toW τ z * j).1 = z := by
        rw [e1]; apply Complex.ext <;> simp [cj, quatJUnit]
      rw [this, ← hG, map_mul]; rfl
    refine ContinuousAt.congr (ContinuousAt.comp (f := fun x : W τ => cj x.1) (cG (ρ j v) _ (jPart_ne_zero_of_inJ hx)) continuous_jPart.continuousAt) ?_
    filter_upwards [continuous_jPart.continuousAt.eventually_ne (jPart_ne_zero_of_inJ hx)] with y hy
    exact (eJ y (inJ_of_jPart_ne_zero hy)).symm
variable {V : Type} [AddCommGroup V] [Module ℂ V]
theorem exists_isCompl_span_basis_subset {ι : Type} [Fintype ι] (b : Module.Basis ι ℂ V) (U : Submodule ℂ V) :
    ∃ S : Set ι, IsCompl U (Submodule.span ℂ (b '' S)) := by
  have key : ∀ s : Finset ι, ∃ S : Set ι, Disjoint U (Submodule.span ℂ (b '' S)) ∧
      ∀ a ∈ s, b a ∈ U ⊔ Submodule.span ℂ (b '' S) := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨∅, by simp, by simp⟩
    | insert a s _ ih =>
      obtain ⟨S, d, m⟩ := ih
      by_cases q : b a ∈ U ⊔ Submodule.span ℂ (b '' S)
      · refine ⟨S, d, fun c hc => ?_⟩
        rcases Finset.mem_insert.1 hc with rfl | hc
        · exact q
        · exact m c hc
      · have le : Submodule.span ℂ (b '' S) ≤ Submodule.span ℂ (b '' insert a S) :=
          Submodule.span_mono (Set.image_mono (Set.subset_insert _ _))
        refine ⟨insert a S, ?_, fun c hc => ?_⟩
        · rw [Submodule.disjoint_def]
          intro x hx hx'
          rw [Set.image_insert_eq, Submodule.mem_span_insert] at hx'
          obtain ⟨c, t, ht, rfl⟩ := hx'
          by_cases c0 : c = 0
          · subst c0
            rw [zero_smul, zero_add] at hx ⊢
            exact Submodule.disjoint_def.1 d _ hx ht
          · exfalso
            apply q
            have : b a = c⁻¹ • ((c • b a + t) - t) := by
              rw [add_sub_cancel_right, smul_smul, inv_mul_cancel₀ c0, one_smul]
            rw [this]
            exact Submodule.smul_mem _ _ (Submodule.sub_mem _ (Submodule.mem_sup_left hx) (Submodule.mem_sup_right ht))
        · have mono : U ⊔ Submodule.span ℂ (b '' S) ≤ U ⊔ Submodule.span ℂ (b '' insert a S) := sup_le_sup_left le _
          rcases Finset.mem_insert.1 hc with rfl | hc
          · exact Submodule.mem_sup_right (Submodule.subset_span ⟨c, Set.mem_insert _ _, rfl⟩)
          · exact mono (m c hc)
  obtain ⟨S, d, m⟩ := key Finset.univ
  refine ⟨S, d, codisjoint_iff.2 (eq_top_iff.2 ?_)⟩
  rw [← b.span_eq, Submodule.span_le]
  rintro _ ⟨a, rfl⟩
  exact m a (Finset.mem_univ a)
theorem compl_of_proj {G : Type} [Group G] {ρ : Representation ℂ G V} (U : Subrepresentation ρ) (p : V →ₗ[ℂ] V)
    (hc : ∀ x v, p (ρ x v) = ρ x (p v)) (h1 : ∀ v, p v ∈ U.toSubmodule) (h2 : ∀ v ∈ U.toSubmodule, p v = v) :
    ∃ C, IsCompl U C := by
  refine ⟨⟨LinearMap.ker p, fun g v hv => by
    rw [LinearMap.mem_ker] at hv ⊢
    rw [hc, hv, map_zero]⟩, disjoint_iff.2 (Subrepresentation.toSubmodule_injective ?_),
    codisjoint_iff.2 (Subrepresentation.toSubmodule_injective ?_)⟩
  · show U.toSubmodule ⊓ LinearMap.ker p = ⊥
    rw [eq_bot_iff]
    rintro v ⟨a, b⟩
    have b' : p v = 0 := b
    simpa [h2 v a] using b'
  · show U.toSubmodule ⊔ LinearMap.ker p = ⊤
    rw [eq_top_iff]
    intro v _
    have : v = p v + (v - p v) := by abel
    rw [this]
    refine Submodule.add_mem_sup (h1 v) ?_
    rw [LinearMap.mem_ker, map_sub, h2 _ (h1 v), sub_self]
theorem rm (ρ : Representation ℂ (W τ) V) (x y : W τ) (v : V) : ρ (x * y) v = ρ x (ρ y v) := by
  rw [map_mul]; rfl
theorem isSemisimple_of_diagonal {ρ : Representation ℂ (W τ) V} (h : Diag ρ) : ρ.IsSemisimpleRepresentation := by
  refine ⟨fun U => ?_⟩
  obtain ⟨ι, _, b, w, hb⟩ := diag_ex h
  obtain ⟨S, hS⟩ := exists_isCompl_span_basis_subset b U.toSubmodule
  have hC : ∀ z, ∀ v ∈ Submodule.span ℂ (b '' S), ρ (toW τ z) v ∈ Submodule.span ℂ (b '' S) := fun z v hv => by
    have : Submodule.span ℂ (b '' S) ≤ (Submodule.span ℂ (b '' S)).comap (ρ (toW τ z)) := by
      rw [Submodule.span_le]
      rintro _ ⟨a, ha, rfl⟩
      show ρ (toW τ z) (b a) ∈ Submodule.span ℂ (b '' S)
      rw [hb a z]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, ha, rfl⟩)
    exact this hv
  let p : V →ₗ[ℂ] V := U.toSubmodule.subtype ∘ₗ Submodule.projectionOnto _ _ hS
  have p1 : ∀ v, p v ∈ U.toSubmodule := fun v => Subtype.property _
  have p2 : ∀ v ∈ U.toSubmodule, p v = v := fun v hv => by
    show ((Submodule.projectionOnto _ _ hS v : U.toSubmodule) : V) = v
    exact congrArg Subtype.val (Submodule.projectionOnto_apply_left hS ⟨v, hv⟩)
  have p3 : ∀ v ∈ Submodule.span ℂ (b '' S), p v = 0 := fun v hv => by
    show ((Submodule.projectionOnto _ _ hS v : U.toSubmodule) : V) = 0
    exact congrArg Subtype.val (Submodule.projectionOnto_apply_right hS ⟨v, hv⟩)
  have pz : ∀ z v, p (ρ (toW τ z) v) = ρ (toW τ z) (p v) := fun z v => by
    have hv : v ∈ U.toSubmodule ⊔ Submodule.span ℂ (b '' S) := by rw [hS.sup_eq_top]; trivial
    obtain ⟨x, hx, y, hy, rfl⟩ := Submodule.mem_sup.1 hv
    rw [map_add, map_add, map_add, p2 _ (U.apply_mem_toSubmodule _ hx), p3 _ (hC z _ hy), p2 _ hx, p3 _ hy]
    simp
  by_cases hτ : IsRealEmbedding τ
  · let j : W τ := ⟨quatJUnit, j_mem τ hτ⟩
    have hj : j.1 = quatJUnit := rfl
    have c1 : ∀ v, ρ j⁻¹ (ρ j v) = v := fun v => by
      rw [← rm, inv_mul_cancel, map_one]; rfl
    have c2 : ∀ v, ρ j (ρ j⁻¹ v) = v := fun v => by
      rw [← rm, mul_inv_cancel, map_one]; rfl
    let q : V →ₗ[ℂ] V := (1 / 2 : ℂ) • (p + ρ j⁻¹ ∘ₗ p ∘ₗ ρ j)
    have qa : ∀ v, q v = (1 / 2 : ℂ) • (p v + ρ j⁻¹ (p (ρ j v))) := fun v => rfl
    have qz : ∀ z v, q (ρ (toW τ z) v) = ρ (toW τ z) (q v) := fun z v => by
      have e1 : ρ j (ρ (toW τ z) v) = ρ (toW τ (star z)) (ρ j v) := by
        rw [← rm, ← rm, j_mul_toWeilGroup hj]
      have e2 : ∀ y, ρ j⁻¹ (ρ (toW τ (star z)) y) = ρ (toW τ z) (ρ j⁻¹ y) := fun y => by
        rw [← rm, ← rm]
        congr 2
        rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, j_mul_toWeilGroup hj, mul_assoc, mul_inv_cancel, mul_one]
      rw [qa, qa, e1, pz, pz, e2, map_smul, map_add]
    have qj : ∀ v, q (ρ j v) = ρ j (q v) := fun v => by
      have e1 : ρ j⁻¹ (p (ρ j (ρ j v))) = ρ j (p v) := by
        rw [← rm, j_j hj, pz, ← j_j hj, rm, c1]
      rw [qa, qa, e1, map_smul, map_add, c2, add_comm]
    refine compl_of_proj U q (fun x v => ?_) (fun v => ?_) (fun v hv => ?_)
    · rcases cases τ x with hx | hx
      · obtain ⟨z, e, -⟩ := exists_eq_complexUnitToQuat_of_inC hx
        obtain rfl : x = toW τ z := Subtype.ext e
        exact qz z v
      · obtain ⟨z, e⟩ := exists_eq_mul_quatJUnit_of_inJ hx
        obtain rfl : x = toW τ z * j := Subtype.ext e
        rw [rm, rm, qz, qj]
    · rw [qa]
      exact Submodule.smul_mem _ _ (add_mem (p1 v) (U.apply_mem_toSubmodule _ (p1 _)))
    · rw [qa, p2 v hv, p2 _ (U.apply_mem_toSubmodule _ hv), c1]
      module
  · refine compl_of_proj U p (fun x v => ?_) p1 p2
    obtain ⟨z, e, -⟩ := exists_eq_complexUnitToQuat_of_inC (inC_of_not_isRealEmbedding hτ x)
    obtain rfl : x = toW τ z := Subtype.ext e
    exact pz z v
end ArchimedeanWeilGroup.DiagonalRepSemisimple
end
end
section
open NumberField Complex
open scoped Quaternion Classical
noncomputable section
namespace ArchimedeanWeilGroup.SemisimpleRepDiagonal
open ArchimedeanLanglandsParameter (W complexQuasiCharacter)
open ArchimedeanWeilGroup.WeilGroupStructure ArchimedeanWeilGroup.ComplexCharacterIndependence ArchimedeanWeilGroup.WeightVectorBasis ArchimedeanWeilGroup.ComplexUnitsCharacters ArchimedeanWeilGroup.DiagonalRepSemisimple
variable {F : Type} [Field F] {τ : F →+* ℂ}
theorem common_ev {V κ : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] (T : κ → V →ₗ[ℂ] V)
    (comm : ∀ i k v, T i (T k v) = T k (T i v)) (d : ℕ) : ∀ U : Submodule ℂ V, Module.finrank ℂ U ≤ d → U ≠ ⊥ →
      (∀ i, ∀ v ∈ U, T i v ∈ U) → ∃ v ∈ U, v ≠ 0 ∧ ∀ i, ∃ c : ℂ, T i v = c • v := by
  induction d with
  | zero =>
    intro U h0 hU _
    exact absurd (Submodule.finrank_eq_zero.1 (Nat.le_zero.1 h0)) hU
  | succ d ih =>
    intro U hd hU hs
    by_cases h : ∀ i, ∃ c : ℂ, ∀ v ∈ U, T i v = c • v
    · obtain ⟨v, hv, h0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hU
      exact ⟨v, hv, h0, fun i => (h i).imp fun c hc => hc v hv⟩
    · push Not at h
      obtain ⟨i, hi⟩ := h
      have : Nontrivial U := Submodule.nontrivial_iff_ne_bot.2 hU
      obtain ⟨μ, hμ⟩ := Module.End.exists_eigenvalue ((T i).restrict (hs i))
      obtain ⟨w, hw⟩ := hμ.exists_hasEigenvector
      have hw1 : T i w.1 = μ • w.1 := congrArg Subtype.val hw.apply_eq_smul
      let U' : Submodule ℂ V := U ⊓ LinearMap.ker (T i - μ • LinearMap.id)
      have mem : ∀ v, v ∈ U' ↔ v ∈ U ∧ T i v = μ • v := fun v => by
        simp [U', sub_eq_zero]
      have lt : U' < U := by
        refine lt_of_le_of_ne inf_le_left fun e => ?_
        obtain ⟨v, hv, q⟩ := hi μ
        exact q ((mem v).1 (e ▸ hv)).2
      have ne : U' ≠ ⊥ := fun e => by
        have : w.1 ∈ U' := (mem _).2 ⟨w.2, hw1⟩
        rw [e, Submodule.mem_bot] at this
        exact hw.2 (Subtype.ext this)
      obtain ⟨v, hv, r⟩ := ih U' (by have := Submodule.finrank_lt_finrank_of_lt lt; omega) ne fun k v hv => by
        have := (mem v).1 hv
        exact (mem _).2 ⟨hs k v this.1, by rw [comm, this.2, map_smul]⟩
      exact ⟨v, ((mem v).1 hv).1, r⟩
theorem continuous_toWeilGroup : Continuous (toW τ) := by
  have c : Continuous (complexUnitToQuat) := Continuous.units_map _ (LinearMap.continuous_of_finiteDimensional Quaternion.ofComplex.toLinearMap)
  exact c.subtype_mk _
theorem diagonal_of_isSemisimple {n : ℕ} {ρ : Representation ℂ (W τ) (Fin n → ℂ)} (hc : ∀ v, Continuous fun x => ρ x v)
    (hs : ρ.IsSemisimpleRepresentation) : Diag ρ := by
  let S : Set (Fin n → ℂ) := {v | ∃ p, IsWeilWeightVector ρ p v}
  have st : ∀ x, Submodule.span ℂ S ≤ (Submodule.span ℂ S).comap (ρ x) := fun x => by
    rw [Submodule.span_le]
    rintro v ⟨p, hv⟩
    show ρ x v ∈ Submodule.span ℂ S
    rcases cases τ x with hx | hx
    · obtain ⟨z, e, -⟩ := exists_eq_complexUnitToQuat_of_inC hx
      obtain rfl : x = toW τ z := Subtype.ext e
      rw [hv z]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨p, hv⟩)
    · have hτ : IsRealEmbedding τ := by_contra fun n => not_both (inC_of_not_isRealEmbedding n x) hx
      let j : W τ := ⟨quatJUnit, j_mem τ hτ⟩
      obtain ⟨z, e⟩ := exists_eq_mul_quatJUnit_of_inJ hx
      obtain rfl : x = toW τ z * j := Subtype.ext e
      have f := hv.flip (j := j) rfl
      rw [rm, f z]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, f⟩)
  let E : Subrepresentation ρ := ⟨Submodule.span ℂ S, fun g v hv => st g hv⟩
  obtain ⟨C, hC⟩ := hs.exists_isCompl E
  have cb : C.toSubmodule = ⊥ := by
    by_contra hne
    obtain ⟨v, hv, h0, hev⟩ := common_ev (fun z : ℂˣ => ρ (toW τ z)) (fun y z v => by
      rw [← rm, ← rm, ← map_mul, ← map_mul, mul_comm]) _ C.toSubmodule le_rfl hne
      fun z v hv => C.apply_mem_toSubmodule _ hv
    choose c hcv using hev
    obtain ⟨i, hi⟩ := Function.ne_iff.1 h0
    have hi : v i ≠ 0 := hi
    have inj : ∀ {a b : ℂ}, a • v = b • v → a = b := fun e => smul_left_injective ℂ h0 e
    let χ : ℂˣ →* ℂ :=
      { toFun := c
        map_one' := inj (by
          rw [← hcv, map_one, map_one, one_smul]; rfl)
        map_mul' := fun x y => inj (by
          rw [← hcv, map_mul, rm, hcv y, map_smul, hcv x, smul_smul, mul_comm]) }
    have cont : Continuous χ := by
      have e : (χ : ℂˣ → ℂ) = fun z => (ρ (toW τ z) v) i / v i := by
        funext z
        show c z = _
        rw [hcv z]
        simp [hi]
      rw [e]
      exact ((continuous_apply i).comp ((hc v).comp continuous_toWeilGroup)).div_const _
    obtain ⟨l, u, hlu⟩ := exists_eq_complexChar_of_continuous χ cont
    have m : v ∈ E.toSubmodule := Submodule.subset_span ⟨(l, u), fun z => by
      show ρ (toW τ z) v = complexQuasiCharacter l u z • v
      rw [hcv z, ← hlu z]
      rfl⟩
    have d := congrArg Subrepresentation.toSubmodule hC.inf_eq_bot
    have : v ∈ E.toSubmodule ⊓ C.toSubmodule := ⟨m, hv⟩
    rw [show E.toSubmodule ⊓ C.toSubmodule = ⊥ from d, Submodule.mem_bot] at this
    exact h0 this
  have top : Submodule.span ℂ S = ⊤ := by
    have d := congrArg Subrepresentation.toSubmodule hC.sup_eq_top
    have d' : E.toSubmodule ⊔ C.toSubmodule = ⊤ := d
    rw [cb, sup_bot_eq] at d'
    exact d'
  obtain ⟨t, ht, sp, li⟩ := exists_linearIndependent ℂ S
  let c : Module.Basis t ℂ (Fin n → ℂ) := Module.Basis.mk li (by rw [Subtype.range_coe, sp, top])
  have : Finite t := Module.Finite.finite_basis c
  choose p H using fun a : t => ht a.2
  refine ⟨t, Fintype.ofFinite t, c, fun a => (p a).1, fun a => (p a).2, fun x z a hx => ?_⟩
  have z0 : z ≠ 0 := fun e => x.1.ne_zero (by rw [hx, e]; simp)
  obtain rfl : x = toW τ (Units.mk0 z z0) := Subtype.ext (Units.ext hx)
  have := H a (Units.mk0 z z0)
  simpa [c] using this
end ArchimedeanWeilGroup.SemisimpleRepDiagonal
end
end
section
open NumberField Complex
open scoped Quaternion Classical
noncomputable section
namespace ArchimedeanWeilGroup.WeilParameterClass
open ArchimedeanLanglandsParameter (W complexQuasiCharacter)
open AutomorphicRepresentationsGL (restrictRealParameterToComplex)
open SymmetricPowerDeduction (RI)
open ArchimedeanWeilGroup.WeilGroupStructure ArchimedeanWeilGroup.ComplexCharacterIndependence ArchimedeanWeilGroup.WeightVectorBasis ArchimedeanWeilGroup.ComplexUnitsCharacters ArchimedeanWeilGroup.DiagonalRepSemisimple ArchimedeanWeilGroup.SemisimpleRepDiagonal
variable {F : Type} [Field F] {τ : F →+* ℂ} {V : Type} [AddCommGroup V] [Module ℂ V]
  {ρ : Representation ℂ (W τ) V} {ι : Type} [Fintype ι] {b : Module.Basis ι ℂ V} {w : ι → ℤ × ℂ} {s : ι → ℂ} {j : W τ}
theorem trace_in (hb : ∀ a, IsWeilWeightVector ρ (w a) (b a)) (x : W τ) (hx : InC x.1) :
    LinearMap.trace ℂ V (ρ x) = trC (Finset.univ.val.map w) x.1 := by
  obtain ⟨z, e1, e2⟩ := exists_eq_complexUnitToQuat_of_inC hx
  obtain rfl : x = toW τ z := Subtype.ext e1
  rw [trace_C hb z]
  simp only [trC, Multiset.map_map, one_mul, ← e2]
  rfl
def pS (p : ℤ × ℂ) (s : ℂ) : RI × ℝ := (.inl (decide (s = -1), p.2.im), p.2.re)
def pD (p : ℤ × ℂ) : RI × ℝ := (.inr (p.1.toNat.toPNat', p.2.im), p.2.re)
def phi (w : ι → ℤ × ℂ) (s : ι → ℂ) : RealParameter₃ :=
  (Finset.univ.filter fun a => (w a).1 = 0).val.map (fun a => pS (w a) (s a)) +
    (Finset.univ.filter fun a => 0 < (w a).1).val.map fun a => pD (w a)
theorem res_add (φ ψ : RealParameter₃) : restrictRealParameterToComplex (φ + ψ) = restrictRealParameterToComplex φ + restrictRealParameterToComplex ψ := Multiset.add_bind ..
theorem res_S (A : Multiset ι) (hA : ∀ a ∈ A, (w a).1 = 0) : restrictRealParameterToComplex (A.map fun a => pS (w a) (s a)) = A.map w := by
  induction A using Multiset.induction_on with
  | empty => simp [restrictRealParameterToComplex]
  | cons a A ih =>
    have ih := ih fun c hc => hA c (Multiset.mem_cons_of_mem hc)
    have e := hA a (Multiset.mem_cons_self a A)
    simp only [restrictRealParameterToComplex, Multiset.map_cons, Multiset.cons_bind] at ih ⊢
    rw [ih]
    have : w a = (0, ((w a).2.re : ℂ) + ((w a).2.im : ℂ) * I) := Prod.ext e (Complex.re_add_im _).symm
    simp only [pS]
    rw [← this]
    rfl
theorem res_D (B : Multiset ι) (hB : ∀ a ∈ B, 0 < (w a).1) :
    restrictRealParameterToComplex (B.map fun a => pD (w a)) = B.map w + cjC (B.map w) := by
  induction B using Multiset.induction_on with
  | empty => simp [restrictRealParameterToComplex, cjC]
  | cons a B ih =>
    have ih := ih fun c hc => hB c (Multiset.mem_cons_of_mem hc)
    have e := hB a (Multiset.mem_cons_self a B)
    have k : (((w a).1.toNat.toPNat' : ℕ+) : ℕ) = (w a).1.toNat := PNat.toPNat'_coe (by omega)
    have k' : ((((w a).1.toNat.toPNat' : ℕ+) : ℕ) : ℤ) = (w a).1 := by rw [k]; omega
    have u : ((w a).2.re : ℂ) + ((w a).2.im : ℂ) * I = (w a).2 := Complex.re_add_im _
    simp only [restrictRealParameterToComplex, cjC, Multiset.map_cons, Multiset.cons_bind] at ih ⊢
    rw [ih]
    simp only [pD, k', u, Prod.mk.eta]
    simp only [Multiset.insert_eq_cons, Multiset.cons_add, Multiset.add_cons, Multiset.singleton_add]
    exact Multiset.cons_swap ..
theorem split (T : ComplexParameter₄) (h : cjC T = T) :
    T = T.filter (fun a => a.1 = 0) + (T.filter (fun a => 0 < a.1) + cjC (T.filter fun a => 0 < a.1)) := by
  have e : cjC (T.filter fun a => 0 < a.1) = T.filter fun a => ¬ (a.1 = 0) ∧ ¬ (0 < a.1) := by
    conv_rhs => rw [← h]
    rw [cjC, cjC, Multiset.filter_map]
    congr 1
    refine Multiset.filter_congr fun a _ => ?_
    simp only [Function.comp, neg_eq_zero, Left.neg_pos_iff]
    omega
  rw [e]
  ext a
  simp only [Multiset.count_add, Multiset.count_filter]
  split_ifs <;> omega
theorem res_phi (hc : cjC (Finset.univ.val.map w) = Finset.univ.val.map w) : restrictRealParameterToComplex (phi w s) = Finset.univ.val.map w := by
  have e := split _ hc
  rw [Multiset.filter_map, Multiset.filter_map] at e
  rw [phi, res_add, res_S _ (fun a ha => (Finset.mem_filter.1 ha).2),
    res_D _ (fun a ha => (Finset.mem_filter.1 ha).2)]
  exact e.symm
theorem conj_weights_eq_self (hj : j.1 = quatJUnit) (hb : ∀ a, IsWeilWeightVector ρ (w a) (b a))
    (inj : ∀ φ ψ : ComplexParameter₄, (∀ x, InC x → trC φ x = trC ψ x) → φ = ψ) :
    cjC (Finset.univ.val.map w) = Finset.univ.val.map w := by
  refine inj _ _ fun x hx => ?_
  obtain ⟨z, e1, e2⟩ := exists_eq_complexUnitToQuat_of_inC hx
  have t : LinearMap.trace ℂ V (ρ (toW τ (star z))) = LinearMap.trace ℂ V (ρ (toW τ z)) := by
    have e : toW τ (star z) = j * (toW τ z * j⁻¹) := by
      rw [← mul_assoc, j_mul_toWeilGroup hj, mul_assoc, mul_inv_cancel, mul_one]
    rw [e, map_mul, LinearMap.trace_mul_comm, ← map_mul, mul_assoc, inv_mul_cancel, mul_one]
  rw [trace_C hb, trace_C hb] at t
  simp only [one_mul, complexChar_units_star] at t
  simp only [trC, cjC, Multiset.map_map, ← e2]
  exact t
theorem cls_phi (hj : j.1 = quatJUnit) (hD : Diag ρ) (hb : ∀ a, IsSignedWeightVector ρ j (w a) (s a) (b a))
    (hc : cjC (Finset.univ.val.map w) = Finset.univ.val.map w) : Cls ρ (trR (phi w s)) := by
  refine ⟨hD, fun x => ?_⟩
  have h1 := fun a => (hb a).1
  rcases cases τ x with hx | hx
  · rw [trR, if_pos hx, res_phi hc]
    exact trace_in h1 x hx
  · have hn : ¬ InC x.1 := fun t => not_both t hx
    rw [trR, if_neg hn]
    obtain ⟨z, e⟩ := exists_eq_mul_quatJUnit_of_inJ hx
    have ex : x = toW τ z * j := Subtype.ext (by rw [e, Subgroup.coe_mul, hj]; rfl)
    have nx : ‖x.1.val‖ = ‖(z : ℂ)‖ := by rw [e, Units.val_mul, norm_mul, norm_complexUnitToQuat, norm_j, mul_one]
    have t := trace_J hj hb z
    rw [← ex] at t
    rw [t, nx, phi, Multiset.map_add, Multiset.sum_add, Multiset.map_map, Multiset.map_map]
    have z2 : ∀ B : Multiset ι, (B.map ((fun a : RI × ℝ => Sum.elim (fun c : Bool × ℝ => (-1 : ℂ) ^ c.1.toNat *
        ((‖(z : ℂ)‖ : ℝ) : ℂ) ^ (2 * ((a.2 : ℂ) + c.2 * I))) (fun _ => 0) a.1) ∘ fun a => pD (w a))).sum = 0 := fun B => by
      refine Multiset.sum_eq_zero fun y hy => ?_
      obtain ⟨a, _, rfl⟩ := Multiset.mem_map.1 hy
      rfl
    rw [z2, add_zero]
    refine Eq.trans ?_ (Finset.sum_filter (fun a => (w a).1 = 0) _).symm |>.trans rfl
    refine Finset.sum_congr rfl fun a _ => ?_
    by_cases q : (w a).1 = 0
    · rw [if_pos q]
      have u : ((w a).2.re : ℂ) + ((w a).2.im : ℂ) * I = (w a).2 := Complex.re_add_im _
      simp only [Function.comp, pS, Sum.elim_inl, u, complexQuasiCharacter, q, zpow_zero, one_mul]
      rcases (hb a).2.1 with ⟨-, r | r⟩ | ⟨r, -⟩
      · rw [r]; norm_num
      · rw [r]; simp
      · exact absurd q r
    · rw [if_neg q]
      rcases (hb a).2.1 with ⟨r, -⟩ | ⟨-, r⟩
      · exact absurd r q
      · rw [r, zero_mul]
end ArchimedeanWeilGroup.WeilParameterClass
namespace ArchimedeanWeilGroup
open ArchimedeanLanglandsParameter (W)
open ArchimedeanWeilGroup.WeilGroupStructure ArchimedeanWeilGroup.ComplexCharacterIndependence ArchimedeanWeilGroup.WeightVectorBasis ArchimedeanWeilGroup.DiagonalRepSemisimple ArchimedeanWeilGroup.SemisimpleRepDiagonal ArchimedeanWeilGroup.WeilParameterClass
theorem parCheck (h : ArchimedeanWeilGroupFacts) : ArchimedeanLanglandsParameter.ParCheck := by
  intro F _ τ n ρ
  obtain ⟨_, _, inj, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, cd, _⟩ := h.w5
  have e : ((∀ v, Continuous fun x => ρ x v) ∧ ρ.IsSemisimpleRepresentation) ↔ Diag ρ :=
    ⟨fun q => diagonal_of_isSemisimple q.1 q.2, fun q => ⟨cont_of_diag q, isSemisimple_of_diagonal q⟩⟩
  rw [e]
  by_cases hτ : ComplexEmbedding.IsReal τ
  · rw [if_pos hτ]
    refine ⟨fun hD => ?_, fun ⟨b, l, u, _, _, _, hw, _⟩ => ⟨Fin n, inferInstance, b, l, u, hw.1⟩⟩
    let j : W τ := ⟨quatJUnit, j_mem τ hτ⟩
    obtain ⟨ι, _, b, w, s, hb⟩ := normal (j := j) rfl hD
    have hc := conj_weights_eq_self (j := j) rfl (fun a => (hb a).1) inj
    have cl := cls_phi (j := j) rfl hD hb hc
    have dn : dimR (phi w s) = n := by
      rw [← cd, res_phi hc, Multiset.card_map, Finset.card_val, Finset.card_univ, ← Module.finrank_eq_card_basis b,
        Module.finrank_fin_fun]
    have st := h.w3e.1 (phi w s)
    rw [dn] at st
    exact ((h.w3 F τ _ ρ n).1 hτ _).2 ⟨_, st, cl⟩
  · rw [if_neg hτ]
    refine ⟨fun hD => ?_, fun ⟨b, l, u, hw, _⟩ => ⟨Fin n, inferInstance, b, l, u, hw.1⟩⟩
    obtain ⟨ι, _, b, w, hb⟩ := diag_ex hD
    have dn : (Finset.univ.val.map w).card = n := by
      rw [Multiset.card_map, Finset.card_val, Finset.card_univ, ← Module.finrank_eq_card_basis b, Module.finrank_fin_fun]
    have st := h.w3e.2.1 (Finset.univ.val.map w)
    rw [dn] at st
    exact ((h.w3 F τ _ ρ n).2 hτ _).2 ⟨_, st, hD, fun x => trace_in hb x (inC_of_not_isRealEmbedding hτ x)⟩
end ArchimedeanWeilGroup
end
end
section
open Matrix
noncomputable section
namespace ArchimedeanWeilGroup.StandardHarishChandraModule
theorem isGK_span_of_exists_ne_zero {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {A : Set (GL (Fin n) 𝕜 → ℂ)} (h : AutomorphicRepresentationsGL.IsGK (Submodule.span ℂ A))
    (h0 : ∃ f ∈ A, f ≠ 0) : ArchimedeanLanglandsParameter.IsNonzeroGKModule (Submodule.span ℂ A : Set (GL (Fin n) 𝕜 → ℂ)) := by
  obtain ⟨f, hf, f0⟩ := h0
  refine ⟨⟨f, Submodule.subset_span hf, f0⟩, ⟨_, rfl⟩, fun g hg => ⟨fun X => (h g hg).2.2.2 X, fun k hk => ?_⟩⟩
  exact (h g hg).2.2.1 k (AutomorphicRepresentationsGL.Loc.mem_unitaryMaximalCompact.2 (Matrix.mem_unitaryGroup_iff'.1 hk))
end ArchimedeanWeilGroup.StandardHarishChandraModule
namespace ArchimedeanWeilGroup
theorem stdCheck (h : ArchimedeanWeilGroupFacts) : ArchimedeanLanglandsParameter.StdCheck := by
  intro F _ τ n ρ
  refine ⟨fun R hR => ?_, fun R hR => ?_⟩
  · by_cases hτ : IsRealEmbedding τ
    · obtain ⟨φ, ⟨β, a, ε, hc, ha, e, r⟩, c⟩ := ((h.w3 F τ _ ρ n).1 hτ R).1 hR
      refine ((h.w3 F τ _ ρ n).1 hτ _).2 ⟨φ, ⟨β, a, ε, hc, ha, e, r, ?_⟩, c⟩
      rw [AutomorphicRepresentationsGL.Loc.realStandardModule_eq_span]
      exact StandardHarishChandraModule.isGK_span_of_exists_ne_zero AutomorphicRepresentationsGL.Loc.isLieKModule_span_standard (StandardModuleNonzero.exists_ne_zero_mem_standard_generators a ε hc)
    · obtain ⟨b, l, u, e, x, hx, -⟩ := hR
      have := (WeilGroupStructure.inC_of_not_isRealEmbedding hτ x).1
      rw [hx] at this
      exact absurd this one_ne_zero
  · obtain ⟨b, l, u, w, r⟩ := hR
    refine ⟨b, l, u, w, r, ?_⟩
    obtain ⟨e1, e2, -⟩ := h.l1.1 ℂ n fun a => ArchimedeanLanglandsParameter.complexQuasiCharacter (l a) (u a)
    rw [e1, ← e2]
    exact StandardHarishChandraModule.isGK_span_of_exists_ne_zero AutomorphicRepresentationsGL.Loc.isGK_span_prin (DiscreteSeriesPolynomialVectors.complex_principalSeries_ne_zero l u)
end ArchimedeanWeilGroup
end
end
section
open NumberField Matrix Complex Filter
open NumberField.InfinitePlace NumberField.InfinitePlace.Completion
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace ArchimedeanWeilGroup
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk Langlands
open ArchimedeanWeilGroup.ArchStandardModuleDictionary
namespace WeilRepExistence
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
theorem at_eq (π : Cusp K (Fin n)) (τ : K →+* ℂ) : AutomorphicRepComparison.atK π.parR π.parC τ = π.parameterAtEmbedding τ := by
  unfold AutomorphicRepComparison.atK Cusp.parameterAtEmbedding
  split_ifs <;> rfl
end WeilRepExistence
theorem exRep : ArchimedeanLanglandsParameter.ExRep := by
  intro K _ _ n π τ hC
  obtain ⟨k, _, ⟨σ⟩⟩ := mods.1 K
  obtain ⟨e, he⟩ := RamanujanSelberg.exists_adelicModelComparison K n
  have hn : 0 < n := hC.1
  obtain ⟨π0, hO⟩ := AutomorphicRepComparison.dnR K n e he π hC
  obtain ⟨π', hcj⟩ := (trS k K σ n).1 π0
  have hiff : ComplexEmbedding.IsReal τ ↔ (InfinitePlace.mk (τ.comp σ.toRingHom)).IsReal := by
    rw [real_comp]; exact isReal_mk_iff.symm
  have hcard := (archimedeanDictionary_holds.tr k K σ n π' π0 hcj).2 (τ.comp σ.toRingHom)
  have hx := archimedeanDictionary_holds.ex k K τ (τ.comp σ.toRingHom) n (AutomorphicRepComparison.famC π') hiff
  obtain ⟨a, ha⟩ := hx.1 hcard
  have hrc := fun a => archimedeanDictionary_holds.rc AutomorphicRepComparison.e0 AutomorphicRepComparison.e2 AutomorphicRepComparison.ofR k K σ n e π π0 π' τ a hn he hO hcj
  exact ⟨a, fun a' => (hrc a').trans ((hx.2 a ha).1 a')⟩
theorem conjInf : ArchimedeanLanglandsParameter.ConjInf := by
  intro K _ _ n π τ a hC hR b l u hw φ hφ
  obtain ⟨k, _, ⟨σ⟩⟩ := mods.1 K
  obtain ⟨e, he⟩ := RamanujanSelberg.exists_adelicModelComparison K n
  have hn : 0 < n := hC.1
  obtain ⟨π0, hO⟩ := AutomorphicRepComparison.dnR K n e he π hC
  obtain ⟨π', hcj⟩ := (trS k K σ n).1 π0
  obtain ⟨-, hV, -⟩ := AutomorphicRepComparison.ofR K n e he hn π π0 hO
  have hP := (archimedeanDictionary_holds.rc AutomorphicRepComparison.e0 AutomorphicRepComparison.e2 AutomorphicRepComparison.ofR k K σ n e π π0 π' τ a hn he hO hcj).1 hR
  obtain ⟨⟨-, hm2⟩, -⟩ := archimedeanDictionary_holds.tr k K σ n π' π0 hcj
  have hat : AdmissibleField.In.atEm (AutomorphicRepComparison.famC π') (τ.comp σ.toRingHom) = π0.parameterAtEmbedding τ := (hm2 τ).trans (WeilRepExistence.at_eq π0 τ)
  have hiff : ComplexEmbedding.IsReal τ ↔ (InfinitePlace.mk (τ.comp σ.toRingHom)).IsReal := by
    rw [real_comp]; exact isReal_mk_iff.symm
  obtain ⟨-, -, hwt⟩ := (archimedeanDictionary_holds.ex k K τ (τ.comp σ.toRingHom) n (AutomorphicRepComparison.famC π') hiff).2 a hP
  have e1 := hwt b l u hw
  rw [hat] at e1
  have hφ' : φ ∈ (π.V : Set _) := hφ
  rw [hV] at hφ'
  obtain ⟨ψ, hψ, rfl⟩ := hφ'
  refine (RamanujanSelberg.infE RamanujanSelberg.isoB K n e ψ (ComplexEmbedding.conjugate τ) _ he).2 ?_
  have q := RamanujanSelberg.fin_inf K n π0 ψ hψ (ComplexEmbedding.conjugate τ)
  have hc : ComplexEmbedding.conjugate τ = AutomorphicRepresentationsGL.GaloisRepresentationBasics.conjugateEmbedding₄ τ := RingHom.ext fun x => rfl
  rw [AutomorphicRepresentationsGL.GaloisRepresentationBasics.inf_eq, hc, AutomorphicRepresentationsGL.GaloisRepresentationBasics.embeddingParam_conj, e1, pz, Multiset.map_map, Multiset.map_map, ← hc] at q
  have hm : (Finset.univ.val.map fun i => u i - (l i : ℂ) / 2) = Finset.univ.val.map
      ((fun a : ℤ × ℂ => a.2 + (a.1 : ℂ) / 2) ∘ (fun a : ℤ × ℂ => (-a.1, a.2)) ∘ fun i => (l i, u i)) :=
    Multiset.map_congr rfl fun i _ => by
      simp only [Function.comp, Int.cast_neg, neg_div, sub_eq_add_neg]
  rw [hm]
  exact q
end ArchimedeanWeilGroup
end
end
section
namespace ArchimedeanWeilGroup
theorem checks : ArchimedeanLanglandsParameter.Checks := ⟨weilCheck, parCheck wAll, stdCheck wAll, discCheck⟩
theorem mainRep : ArchimedeanLanglandsParameter.ArchimedeanReciprocityForReps :=
  ⟨checks, nonVac, exRep, normRep wAll archimedeanDictionary_holds mods trS cenInf, conjInf, trivRep, exactRep⟩
end ArchimedeanWeilGroup
end
