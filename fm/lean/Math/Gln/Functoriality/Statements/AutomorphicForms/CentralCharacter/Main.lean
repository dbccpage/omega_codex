import Gln.Functoriality.Statements.AutomorphicForms.CentralCharacter.Schur
import Gln.Functoriality.SmallRank.AutomorphicForms.CuspidalBasics.IdeleClassCompactness
open NumberField Matrix Set Topology
open scoped Classical Matrix.Norms.Operator ContDiff
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace AutomorphicRepComparison
namespace Cen
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk
open RamanujanSelberg (GK GLFin SquareMatrix₇ capelli SmoothAt)
open SymplecticTransfer (rt)
open RankinSelbergTheory (ArchimedeanGL₃ ArchimedeanMatrixAlgebra₂ GF rI lc Sm)
open RankinSelbergTheory.A1 (localChart_matrixRealisation isEmbedding_rI)
open LocalHarmonicAnalysis.NumberFieldFlath (ArchimedeanMaximalCompactGL)
variable {K : Type} [Field K] [NumberField K] {n : ℕ} {V : Submodule ℂ (Fa K n)}
theorem contDiff_ite_matrix_of_one {W 𝕜 : Type} [DecidableEq W] [Fintype W] [RCLike 𝕜] (w : W) :
    ContDiff ℝ ∞ fun (x : Fin n → Fin n → 𝕜) (v : W) => if v = w then Matrix.of x else (1 : SquareMatrix₇ n 𝕜) := by
  refine contDiff_pi.2 fun v => ?_
  by_cases h : v = w
  · simp only [h, if_true]
    let L : (Fin n → Fin n → 𝕜) →ₗ[𝕜] Matrix (Fin n) (Fin n) 𝕜 := (Matrix.ofLinearEquiv 𝕜).toLinearMap
    exact ((LinearMap.toContinuousLinearMap L).restrictScalars ℝ).contDiff
  · simp only [h, if_false]; exact contDiff_const
theorem sa_of {𝕜 : Type} [RCLike 𝕜] {j : GLFin n 𝕜 →* GK K n} (i : (Fin n → Fin n → 𝕜) → ArchimedeanMatrixAlgebra₂ K n) (hi : ContDiff ℝ ∞ i)
    (e : ∀ h, rI (j h).1 = i h.val) (e' : ∀ h, j h = ((j h).1, 1)) {F : Fa K n} (hs : Sm F) : SmoothAt j F := fun g => by
  refine ⟨fun x => lc F g (i x), ((hs g).comp hi.contDiffOn fun x hx => ?_), fun h => ?_⟩
  · obtain ⟨u, hu⟩ : IsUnit (Matrix.of x) := (Matrix.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 hx)
    refine ⟨(j u).1, ?_⟩
    rw [e, hu]; rfl
  · show F (g * j h) = lc F g (i h.val)
    rw [← e, localChart_matrixRealisation, ← e']
theorem smoothAt_jR {F : Fa K n} (hs : Sm F) (w : RP K) : SmoothAt (jR w) F :=
  sa_of (fun x => (fun v => if v = w then Matrix.of x else 1, 1)) ((contDiff_ite_matrix_of_one w).prodMk contDiff_const) (fun h => by
    refine Prod.ext (funext fun v => ?_) (funext fun v => ?_)
    · by_cases e : v = w
      · subst e; simp [rI, jR, LocalHarmonicAnalysis.StrongMultiplicityOne₂.glL]; rfl
      · simp [rI, jR, LocalHarmonicAnalysis.StrongMultiplicityOne₂.glL, e]
    · simp [rI, jR, LocalHarmonicAnalysis.StrongMultiplicityOne₂.glL]) (fun _ => rfl) hs
theorem smoothAt_jC {F : Fa K n} (hs : Sm F) (w : CP K) : SmoothAt (jC w) F :=
  sa_of (fun x => (1, fun v => if v = w then Matrix.of x else 1)) (contDiff_const.prodMk (contDiff_ite_matrix_of_one w)) (fun h => by
    refine Prod.ext (funext fun v => ?_) (funext fun v => ?_)
    · simp [rI, jC, LocalHarmonicAnalysis.StrongMultiplicityOne₂.glL]
    · by_cases e : v = w
      · subst e; simp [rI, jC, LocalHarmonicAnalysis.StrongMultiplicityOne₂.glL]; rfl
      · simp [rI, jC, LocalHarmonicAnalysis.StrongMultiplicityOne₂.glL, e]) (fun _ => rfl) hs
theorem fin_cont {φ : Fa K n} (F : Fin' φ) : Continuous φ := continuous_iff_continuousAt.2 fun g => by
  obtain ⟨U, o, f⟩ := F.lev
  have c : Continuous fun x : GK K n => lc φ (1, g.2) (rI x.1) :=
    (F.sm _).continuousOn.comp_continuous (isEmbedding_rI.continuous.comp continuous_fst) fun x => ⟨_, rfl⟩
  refine c.continuousAt.congr (Filter.mem_of_superset
    ((o.preimage (f := fun x : GK K n => g.2⁻¹ * x.2) (by fun_prop)).mem_nhds (by simp)) fun x hx => ?_)
  show lc φ (1, g.2) (rI x.1) = φ x
  rw [localChart_matrixRealisation, ← f _ hx]
  simp
theorem mulSingle_comm_of_scalar {W 𝕜 : Type} [DecidableEq W] [RCLike 𝕜] (w : W) {x : GLFin n 𝕜} {s : 𝕜} (h : x.val = s • 1) (g : W → GLFin n 𝕜) :
    Pi.mulSingle w x * g = g * Pi.mulSingle w x := funext fun v => by
  by_cases e : v = w
  · subst e; exact Units.ext (by simp [h])
  · simp [e]
theorem mulSingle_mem_pi_KU {W 𝕜 : Type} [DecidableEq W] [RCLike 𝕜] (w : W) {x : GLFin n 𝕜} (h : x ∈ UnitaryMaximalCompact 𝕜 (Fin n)) :
    Pi.mulSingle w x ∈ Subgroup.pi univ fun _ : W => UnitaryMaximalCompact 𝕜 (Fin n) := fun v _ => by
  by_cases e : v = w
  · subst e; simpa using h
  · simp [e]
theorem scalar_mulSingle {W 𝕜 : Type} [DecidableEq W] [RCLike 𝕜] (w : W) (x : 𝕜ˣ) :
    (fun v => GeneralLinearGroup.scalar (Fin n) ((Pi.mulSingle w x : W → 𝕜ˣ) v)) =
      Pi.mulSingle w (GeneralLinearGroup.scalar (Fin n) x) := funext fun v => by
  by_cases e : v = w
  · subst e; simp
  · simp [e]
theorem sc_val {𝕜 : Type} [RCLike 𝕜] (x : 𝕜ˣ) : (GeneralLinearGroup.scalar (Fin n) x).val = x.val • 1 := by
  rw [smul_one_eq_diagonal]; rfl
theorem scal_arch (hn : 0 < n) (I : IsIrreducibleAdelicModule V) (P : ∀ φ ∈ V, Pre φ ∧ IsCapelliFinite φ) (a : (RP K → ℝˣ) × (CP K → ℂˣ)) :
    Scal V (scA (a, 1)) := by
  have F : ∀ φ ∈ V, Fin' φ := fun φ h => (P φ h).1.toFin'
  have o : Scal V (scA 1) := by rw [adelicScalar_one]; exact scal_one
  have r : Scal V (scA ((a.1, 1), 1)) := by
    induction a.1 using Pi.mulSingle_induction with
    | one => exact o
    | mul f g p q => have := p.mul q; rwa [← adelicScalar_mul, Prod.mk_mul_mk, Prod.mk_mul_mk, mul_one, mul_one] at this
    | mulSingle w x =>
      have := scal_place (j := jR w) hn I F (fun φ h => smoothAt_jR (F φ h).sm w) (fun φ h => (I.1 φ h).1.1 w)
        (fun k h => ⟨(Pi.mulSingle w k, 1), ⟨mulSingle_mem_pi_KU w h, one_mem _⟩, rfl⟩)
        (fun x s h g => Prod.ext (Prod.ext (mulSingle_comm_of_scalar w h _) ((one_mul _).trans (mul_one _).symm)) ((one_mul _).trans (mul_one _).symm))
        (fun φ h => let ⟨U, a, b, c⟩ := (P φ h).2; ⟨U, a, b, c.1 w⟩) _ _ (sc_val x)
      convert this using 1
      exact Prod.ext (Prod.ext (scalar_mulSingle w x) (funext fun _ => map_one _)) (map_one _)
  have c : Scal V (scA ((1, a.2), 1)) := by
    induction a.2 using Pi.mulSingle_induction with
    | one => exact o
    | mul f g p q => have := p.mul q; rwa [← adelicScalar_mul, Prod.mk_mul_mk, Prod.mk_mul_mk, mul_one, mul_one] at this
    | mulSingle w x =>
      have := scal_place (j := jC w) hn I F (fun φ h => smoothAt_jC (F φ h).sm w) (fun φ h => ((I.1 φ h).1.2 w).1)
        (fun k h => ⟨(1, Pi.mulSingle w k), ⟨one_mem _, mulSingle_mem_pi_KU w h⟩, rfl⟩)
        (fun x s h g => Prod.ext (Prod.ext ((one_mul _).trans (mul_one _).symm) (mulSingle_comm_of_scalar w h _)) ((one_mul _).trans (mul_one _).symm))
        (fun φ h => let ⟨U, a, b, c⟩ := (P φ h).2; ⟨U, a, b, (c.2 w).1⟩) _ _ (sc_val x)
      convert this using 1
      exact Prod.ext (Prod.ext (funext fun _ => map_one _) (scalar_mulSingle w x)) (map_one _)
  have := r.mul c
  rwa [← adelicScalar_mul, Prod.mk_mul_mk, Prod.mk_mul_mk, mul_one, mul_one, one_mul] at this
def centralEigenSubgroup {φ : Fa K n} (h0 : φ ≠ 0) : Subgroup (IdeleGroup₃ K) where
  carrier := {z | ∃ c : ℂ, ∀ g, φ (scA z * g) = c * φ g}
  one_mem' := ⟨1, fun g => by rw [adelicScalar_one, one_mul, one_mul]⟩
  mul_mem' := by
    rintro a b ⟨c, p⟩ ⟨d, q⟩
    exact ⟨c * d, fun g => by rw [adelicScalar_mul, mul_assoc, p, q, mul_assoc]⟩
  inv_mem' := by
    rintro a ⟨c, p⟩
    have e : ∀ g, φ g = c * φ (scA a⁻¹ * g) := fun g => by rw [← p, adelicScalar_inv, mul_inv_cancel_left]
    have c0 : c ≠ 0 := fun z => h0 (funext fun g => by rw [e, z, zero_mul]; rfl)
    exact ⟨c⁻¹, fun g => by rw [e g, inv_mul_cancel_left₀ c0]⟩
theorem sc_fin (b : (FiniteAdeles₄ K)ˣ) : (scA (1, b) : GK K n) = (1, GeneralLinearGroup.scalar _ b) :=
  Prod.ext (Prod.ext (funext fun _ => map_one _) (funext fun _ => map_one _)) rfl
theorem scal_all (hn : 0 < n) (I : IsIrreducibleAdelicModule V) (P : ∀ φ ∈ V, Pre φ ∧ IsCapelliFinite φ) (z : IdeleGroup₃ K) : Scal V (scA z) := by
  obtain ⟨φ, hφ, h0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot I.2.1
  have ar : ∀ a, ((a, 1) : IdeleGroup₃ K) ∈ centralEigenSubgroup h0 := fun a =>
    let ⟨c, h⟩ := scal_arch hn I P a
    ⟨c, fun g => by rw [adelicScalar_comm]; exact congrFun (h φ hφ) g⟩
  obtain ⟨U, o, f⟩ := (P φ hφ).1.lev
  have op : IsOpen (centralEigenSubgroup h0 : Set (IdeleGroup₃ K)) := by
    refine Subgroup.isOpen_of_mem_nhds _ (g := 1) (Filter.mem_of_superset
      ((o.preimage (continuous_snd.comp (continuous_adelicScalar (K := K) (ι := Fin n)))).mem_nhds (by
        show (scA 1 : GK K n).2 ∈ U
        rw [adelicScalar_one]; exact one_mem _)) fun x hx => ?_)
    have : ((1, x.2) : IdeleGroup₃ K) ∈ centralEigenSubgroup h0 := ⟨1, fun g => by rw [adelicScalar_comm, sc_fin, one_mul]; exact f _ hx g⟩
    have := mul_mem (ar x.1) this
    rwa [Prod.mk_mul_mk, mul_one, one_mul] at this
  have : DiscreteTopology (IdeleGroup₃ K ⧸ centralEigenSubgroup h0) := QuotientGroup.discreteTopology op
  obtain ⟨C, hC, h⟩ := idele_cpt (K := K)
  have : Finite (IdeleGroup₃ K ⧸ centralEigenSubgroup h0) := by
    refine Set.finite_univ_iff.1 ((hC.image QuotientGroup.continuous_mk).finite_of_discrete.subset fun q _ => ?_)
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
    obtain ⟨a, t, e⟩ := h x
    refine ⟨_, e, QuotientGroup.eq.2 ?_⟩
    rw [mul_inv, inv_mul_cancel_right]
    exact inv_mem (mul_mem ⟨1, fun g => by rw [adelicScalar_principalIdele, (P φ hφ).1.inv, one_mul]⟩ (ar _))
  have := Subgroup.finiteIndex_of_finite_quotient (H := centralEigenSubgroup h0)
  obtain ⟨c, e⟩ := (centralEigenSubgroup h0).pow_index_mem (1, z.2)
  have s : Scal V (scA (1, z.2)) := schur I (adelicScalar_comm _) (eig_pow _ V
    (fun ψ a => by rw [sc_fin]; exact (I.1 ψ a).2.2 _) hφ h0 (Subgroup.FiniteIndex.index_ne_zero (H := centralEigenSubgroup h0)) (c := c) (by
      rw [rtL_pow_apply]
      funext g
      have := e g
      rw [adelicScalar_comm, show (scA (_ ^ _) : GK K n) = scA _ ^ _ from map_pow scH _ _] at this
      exact this))
  have := (scal_arch hn I P z.1).mul s
  rwa [← adelicScalar_mul, Prod.mk_mul_mk, mul_one, one_mul] at this
end Cen
open AutomorphicRepresentationsGL in
theorem d0 : D0 := fun K _ _ n hn V I P => by
  obtain ⟨φ, hφ, h0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot I.2.1
  obtain ⟨g, h0⟩ : ∃ g, φ g ≠ 0 := Function.ne_iff.1 h0
  choose c hc' using Cen.scal_all hn I P
  have hc : ∀ z, ∀ φ ∈ V, ∀ g, φ (scA z * g) = c z * φ g := fun z φ h g => by
    rw [adelicScalar_comm]; exact congrFun (hc' z φ h) g
  refine ⟨Hecke.mk' c ?_ (fun x y => mul_right_cancel₀ h0 ?_) (fun a => mul_right_cancel₀ h0 ?_),
    fun φ h z => hc z φ h⟩
  · rw [show c = fun z => φ (scA z * g) / φ g from funext fun z => by rw [hc z φ hφ, mul_div_cancel_right₀ _ h0]]
    exact ((Cen.fin_cont (P φ hφ).1.toFin').comp (continuous_adelicScalar.mul continuous_const)).div_const _
  · rw [← hc _ φ hφ, adelicScalar_mul, mul_assoc, hc _ φ hφ, hc _ φ hφ, mul_assoc]
  · rw [← hc _ φ hφ, adelicScalar_principalIdele, (P φ hφ).1.inv, one_mul]
end AutomorphicRepComparison
