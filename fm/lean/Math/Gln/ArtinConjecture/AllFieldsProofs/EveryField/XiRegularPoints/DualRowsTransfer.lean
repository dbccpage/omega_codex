import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Pole.GeneratorsLemmas
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.PositionDefs
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Position
import Gln.ArtinConjecture.AllFields.Monodromy.PointsAndMoments
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
noncomputable section
open scoped Classical Matrix
namespace ArtinAllFieldsProofs.RetractionRegularForms
open ArtinSoluble ArtinSoluble.L ArtinSoluble.L.Blk ArtinSoluble.CA IsLocalRing Filter Topology ArtinAllFields ArtinAllFields.EF.MC ArtinAllFields.EF.MC.CohomologyPosition ArtinAllFields.EF.MC.CohomologyPosition.CocycleGenerators ArtinSoluble.Net ArtinSoluble.Model

variable {p : ℕ} [Fact p.Prime] {K : PField p} [FiniteDimensional ℚ_[p] K] {ι σ Λ Λ' A : Type} [Fintype ι] [DecidableEq ι] [Fintype σ]
  [CommRing Λ] [IsCNL Λ] [CommRing Λ'] [IsCNL Λ'] [CommRing A] [IsLocalRing A] {r : MatRep K.fixingSubgroup ι Λ}

theorem exists_rows {G : Type} [Group G] [TopologicalSpace G] {r : MatRep G ι Λ} {ε : G → Λ} {f : Λ →+* A} (h : Regular f r ε) :
    ∃ (g : ι → G) (k : ι → ι), IsUnit (f (Matrix.of fun i l => (r (g i) - ε (g i) • 1) l (k i)).det) := by
  let S : G × ι → ι → ResidueField A := fun a l => residue A (f ((r a.1 - ε a.1 • 1) l a.2))
  have top : Submodule.span (ResidueField A) (Set.range S) = ⊤ := by
    by_contra ne
    obtain ⟨L, n0, bot⟩ := Submodule.exists_dual_map_eq_bot_of_lt_top (lt_top_iff_ne_top.2 ne) inferInstance
    choose v hv using fun l => residue_surjective (L (Pi.single l 1))
    refine n0 (LinearMap.pi_ext' fun l => LinearMap.ext_ring ?_)
    show L (Pi.single l 1) = 0
    rw [← hv l, residue_eq_zero_iff]
    refine h.two v (fun g i => ?_) l
    have z := Submodule.mem_map_of_mem (f := L) (Submodule.subset_span (R := ResidueField A) (Set.mem_range_self (f := S) (g, i)))
    rw [bot, Submodule.mem_bot, LinearMap.pi_apply_eq_sum_univ] at z
    have hv' (j : ι) : (L fun l => if j = l then (1 : ResidueField A) else 0) = residue A (v j) := by
      rw [hv]; exact congrArg L (funext fun l => by simp [Pi.single_apply, eq_comm])
    refine (residue_eq_zero_iff _).1 (Eq.trans ?_ z)
    simp [S, hv', Matrix.vecMul, dotProduct, sub_mul, mul_sub, Finset.sum_sub_distrib, map_sum, map_sub, Matrix.one_apply, mul_comm, apply_ite f, apply_ite (residue A), eq_comm]
  obtain ⟨b, sub, sp, li⟩ := exists_linearIndependent (ResidueField A) (Set.range S)
  rw [top] at sp
  let bs := Module.Basis.mk li (by rw [Subtype.range_coe_subtype]; exact sp.ge)
  let e : ι ≃ b := (Pi.basisFun (ResidueField A) ι).indexEquiv bs
  choose a ha using fun i => sub (e i).2
  refine ⟨fun i => (a i).1, fun i => (a i).2, ?_⟩
  rw [← isUnit_map_iff (residue A), ← RingHom.comp_apply, RingHom.map_det, ← Matrix.isUnit_iff_isUnit_det, ← Matrix.linearIndependent_rows_iff_isUnit]
  have := li.comp e e.injective
  convert this using 1
  all_goals first | rfl | exact funext fun i => funext fun l => congrFun (ha i) l

theorem exists_presents_regular (hp : (p : Λ) ∈ maximalIdeal Λ) (c : r.Cont Λ) (φ : ℤ_[p] →+* Λ) {f : Λ →+* A} (h : Regular f r fun g => φ (fixingCyclotomicCharacter g)) :
    ∃ (m n : ℕ) (D : Matrix (Fin m) (Fin n) Λ) (u : _) (X : Matrix (Fin n) (Fin m) Λ) (Δ : Λ),
      Presents (r.cocycleFam Λ ∅) D u ∧ IsUnit (f Δ) ∧ D * X = Δ • 1 := by
  obtain ⟨g₀, k₀, unit⟩ := exists_rows h
  have hε : Continuous (fixingCyclotomicCharacter (K := K)) := (cyclotomicCharacter.continuous p ℚ_[p] (PadicAlgCl p)).comp continuous_subtype_val
  obtain ⟨r', c', e⟩ : ∃ r' : MatRep K.fixingSubgroup ι Λ, r'.Cont Λ ∧ ∀ g, r' g = φ (fixingCyclotomicCharacter g) • (r g⁻¹)ᵀ :=
    ⟨r.dual.twist ((Units.map φ.toMonoidHom).comp fixingCyclotomicCharacter), c.dual.twist (IsCont.padic hp φ (Units.continuous_val.comp hε)), fun _ => rfl⟩
  obtain ⟨m, n, D, u, u', P, P', -⟩ := (counts _).presents hε (Eqns.bounded_cocycle _) bounded_invEqns hp c c'
    (fun ψ g => by rw [e, padicHom_unique hp φ ψ]) (r.cocycleFam Λ ∅) (fun M _ i _ _ => letI := i; (r'.tensor M).invariants.comap (LinearMap.proj ()))
    (sols Λ r).1 (sols Λ r').2
  let W : Matrix ι ι Λ := Matrix.of fun i l => (r (g₀ i) - φ (fixingCyclotomicCharacter (g₀ i)) • 1) l (k₀ i)
  have kill {M : Type} [AddCommGroup M] [Module Λ M] (b : ι → M) (h : ∀ g, mvec (r' g⁻¹) b = b) (i) : W.det • b i = 0 := by
    have z g : mvec (r g - φ (fixingCyclotomicCharacter g) • 1)ᵀ b = 0 := funext fun i => by
      simpa [mvec, e, Finset.smul_sum, smul_smul, ← mul_assoc, ← map_mul, sub_smul, Matrix.one_apply, sub_eq_zero] using congrArg (φ (fixingCyclotomicCharacter g) • · i) (h g)
    have w : mvec W b = 0 := funext fun i => congrFun (z (g₀ i)) (k₀ i)
    have := congrArg (mvec W.adjugate) w
    rw [← matVec_mul, Matrix.adjugate_mul] at this
    simpa [mvec, Matrix.one_apply] using congrFun this i
  refine ⟨m, n, D, u, ?_⟩
  have z : W.det • LinearMap.id (R := Λ) (M := RowCoker Dᵀ) = 0 :=
    LinearMap.ext_on P'.span_univ (by rintro _ ⟨_, i, rfl⟩; exact kill _ (fun g => P'.univ_mem g⁻¹) i)
  choose X hX using fun j => (Submodule.mem_span_range_iff_exists_fun Λ).1
    ((Submodule.Quotient.mk_eq_zero _ (x := W.det • Pi.single j 1)).1 (LinearMap.congr_fun z (RowCoker.gen _ j)))
  exact ⟨.of fun l j => X j l, W.det, P, unit, Matrix.ext fun i j => by simpa [Matrix.mul_apply, Matrix.one_apply, Pi.single_apply, mul_comm] using congrFun (hX j) i⟩

theorem on_map (hp : (p : Λ) ∈ maximalIdeal Λ) (c : r.Cont Λ) (φ₀ : ℤ_[p] →+* Λ) {f : Λ →+* A} (h : Regular f r fun g => φ₀ (fixingCyclotomicCharacter g))
    (φ : Λ →+* Λ') {f' : Λ' →+* A} (e : f'.comp φ = f) {d : Form K.fixingSubgroup ι A} {a : σ → A} {cs : σ → Form K.fixingSubgroup ι A}
    (q : d.on f r = ∑ k, a k • (cs k).on f r) : d.on f' (r.map φ) = ∑ k, a k • (cs k).on f' (r.map φ) := by
  obtain ⟨m, n, D, u, X, Δ, P, unit, eq⟩ := exists_presents_regular hp c φ₀ h
  obtain ⟨y, L, gen⟩ := exists_gens P eq
  funext z
  have ef (x) : f' (φ x) = f x := RingHom.congr_fun e x
  let ν (l) : Λ' := (L l).sum fun a c => φ c * z.1 a.1 a.2
  have key g i : φ Δ * z.1 g i = ∑ l, φ ((y l).1 g i) * ν l := by
    let : Algebra Λ Λ' := φ.toAlgebra
    refine sub_eq_zero.1 (Submodule.mem_bot Λ' |>.1 ?_)
    rw [← Ideal.iInf_pow_eq_bot_of_isLocalRing (maximalIdeal Λ') (IsLocalRing.maximalIdeal.isMaximal Λ').ne_top, Ideal.mem_iInf]
    intro N
    let I : Submodule Λ Λ' := (maximalIdeal Λ' ^ N).restrictScalars Λ
    have mem : (fun g i => I.mkQ (z.1 g i)) ∈ contCocycles Λ (r.tensor (Λ' ⧸ I)) ∅ := by
      refine ⟨fun g g' => funext fun i => ?_, .of_isLocallyConstant ((IsLocallyConstant.iff_eventually_eq _).2 fun g => ?_), by simp⟩
      · rw [z.2.mul]
        change _ = _ + mvec (r g) (fun j => I.mkQ (z.1 g' j)) i
        rw [← map_matVec, ← map_add]
        rfl
      · obtain ⟨S, -, -, co⟩ := z.2.cont
        filter_upwards [co N g] with g' hg
        refine funext fun i => (Submodule.Quotient.eq I).2 ?_
        have : (LinearMap.proj i : (ι → Λ') →ₗ[Λ'] Λ') (z.1 g' - z.1 g) ∈ maximalIdeal Λ' ^ N := by
          refine Submodule.smul_induction_on hg (fun x hx y _ => ?_) fun x y hx hy => by rw [map_add]; exact add_mem hx hy
          rw [map_smul, smul_eq_mul]; rw [ringJacobson_eq_maximalIdeal] at hx; exact Ideal.mul_mem_right _ _ hx
        exact this
    have := gen _ _ mem g i
    simp only [← map_smul, ← map_finsuppSum, ← map_sum, Algebra.smul_def, RingHom.algebraMap_toAlgebra] at this
    exact (Submodule.Quotient.eq I).1 this
  have ex (d : Form K.fixingSubgroup ι A) : f Δ * d.on f' (r.map φ) z = ∑ l, f' (ν l) * d.on f r (y l) := by
    simp only [Form.on, Form.val, Finsupp.sum, Finset.mul_sum, Function.comp_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [mul_left_comm, ← ef Δ, ← map_mul, key, map_sum, Finset.mul_sum]
    simp only [map_mul, ef]; exact Finset.sum_congr rfl fun l _ => by ring
  refine unit.mul_left_cancel ?_
  simp only [ex, q, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [mul_left_comm, ex, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

end ArtinAllFieldsProofs.RetractionRegularForms
