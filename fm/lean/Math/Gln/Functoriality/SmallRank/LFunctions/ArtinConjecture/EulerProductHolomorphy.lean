import Gln.Functoriality.SmallRank.LFunctions.ArtinConjecture.IntermediateStatements
import Gln.Functoriality.SmallRank.LFunctions.DirichletSeriesPositivity.Places
import Gln.Functoriality.SmallRank.Statements.ArtinConjecture.FiniteExtensionForm
import Gln.Functoriality.SmallRank.Statements.ArtinConjecture.AbsoluteGaloisForm
section
open NumberField IsDedekindDomain Filter Topology
noncomputable section
namespace ArtinSatoTate
namespace EulerProductHolomorphy

lemma norm_inv_sub_one {y : ℂ} {t : ℝ} (hy : ‖y‖ ≤ t) (ht : t ≤ 1 / 2) :
    ‖(1 - y)⁻¹ - 1‖ ≤ 2 * t := by
  have h1 : 1 / 2 ≤ ‖1 - y‖ := by
    have := norm_sub_norm_le (1 : ℂ) y
    simp only [norm_one] at this
    linarith
  have h0 : (1 - y) ≠ 0 := by
    intro h
    rw [h, norm_zero] at h1
    linarith
  have e : (1 - y)⁻¹ - 1 = y * (1 - y)⁻¹ := by
    field_simp
    ring
  rw [e, norm_mul, norm_inv]
  have h2 : ‖1 - y‖⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ (by linarith) two_pos]
    linarith
  have h3 : 0 ≤ t := (norm_nonneg y).trans hy
  calc ‖y‖ * ‖1 - y‖⁻¹ ≤ t * 2 := by gcongr
    _ = 2 * t := mul_comm _ _

lemma bound (B : Multiset ℂ) {x : ℂ} {t : ℝ} (hx : ‖x‖ ≤ t) (ht : t ≤ 1 / 2)
    (hB : ∀ a ∈ B, ‖a‖ ≤ 1) :
    ‖(B.map fun a => 1 - a * x).prod⁻¹ - 1‖ ≤ (3 ^ B.card - 1) * t := by
  have t0 : 0 ≤ t := (norm_nonneg x).trans hx
  induction B using Multiset.induction_on with
  | empty => simp
  | cons a B ih =>
    have ih' := ih fun b hb => hB b (Multiset.mem_cons_of_mem hb)
    rw [Multiset.map_cons, Multiset.prod_cons, mul_inv, Multiset.card_cons, pow_succ]
    have ha : ‖a * x‖ ≤ t := by
      rw [norm_mul]
      calc ‖a‖ * ‖x‖ ≤ 1 * t := by
            gcongr
            exact hB a (Multiset.mem_cons_self a B)
        _ = t := one_mul t
    have hq := norm_inv_sub_one ha ht
    generalize (B.map fun a => 1 - a * x).prod⁻¹ = p at ih'
    generalize (1 - a * x)⁻¹ = q at hq
    have e : q * p - 1 = (p - 1) + (q - 1) * (p - 1) + (q - 1) := by ring
    have hD : (0 : ℝ) ≤ 3 ^ B.card - 1 := by
      have : (1 : ℝ) ≤ 3 ^ B.card := one_le_pow₀ (by norm_num)
      linarith
    generalize (3 : ℝ) ^ B.card = E at ih' hD ⊢
    have hq1 : ‖q - 1‖ ≤ 1 := by linarith
    rw [e]
    calc ‖(p - 1) + (q - 1) * (p - 1) + (q - 1)‖ ≤ ‖p - 1‖ + ‖q - 1‖ * ‖p - 1‖ + ‖q - 1‖ :=
          (norm_add_le _ _).trans (by gcongr; exact (norm_add_le _ _).trans (by rw [norm_mul]))
      _ ≤ (E - 1) * t + 1 * ((E - 1) * t) + 2 * t := by gcongr
      _ ≤ (E * 3 - 1) * t := by nlinarith [mul_nonneg hD t0]

lemma differentiable_prod (B : Multiset ℂ) {n : ℕ} (hn : n ≠ 0) :
    Differentiable ℂ fun s : ℂ => (B.map fun a => 1 - a * (n : ℂ) ^ (-s)).prod := by
  have hc : (n : ℂ) ≠ 0 := by exact_mod_cast hn
  induction B using Multiset.induction_on with
  | empty => simp
  | cons a B ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons]
    refine Differentiable.mul ?_ ih
    exact (differentiable_const _).sub ((differentiable_const _).mul
      (differentiable_neg.const_cpow (Or.inl hc)))

lemma prod_ne_zero (B : Multiset ℂ) {x : ℂ} (hx : ‖x‖ < 1) (hB : ∀ a ∈ B, ‖a‖ ≤ 1) :
    (B.map fun a => 1 - a * x).prod ≠ 0 := by
  refine Multiset.prod_ne_zero fun h => ?_
  obtain ⟨a, ha, e⟩ := Multiset.mem_map.1 h
  have e1 : a * x = 1 := by linear_combination -e
  have e2 : ‖a‖ * ‖x‖ = 1 := by rw [← norm_mul, e1, norm_one]
  have := hB a ha
  nlinarith [norm_nonneg a, norm_nonneg x]

variable {F : Type} [Field F] [NumberField F]

def H (A : Pl F → Multiset ℂ) (v : Pl F) (s : ℂ) : ℂ :=
  ((A v).map fun a => 1 - a * (Ideal.absNorm v.asIdeal : ℂ) ^ (-s)).prod⁻¹

lemma norm_rpow_le (v : Pl F) {c : ℝ} (hc : 1 < c) :
    (Ideal.absNorm v.asIdeal : ℝ) ^ (-c) ≤ 1 / 2 := by
  have h2 : (2 : ℝ) ≤ Ideal.absNorm v.asIdeal := by exact_mod_cast DirichletSeriesPositivity.two_le_norm F v
  calc (Ideal.absNorm v.asIdeal : ℝ) ^ (-c) ≤ (Ideal.absNorm v.asIdeal : ℝ) ^ (-1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    _ = (Ideal.absNorm v.asIdeal : ℝ)⁻¹ := Real.rpow_neg_one _
    _ ≤ 1 / 2 := by
        rw [one_div]
        exact inv_anti₀ two_pos h2

lemma norm_x_le (v : Pl F) {c : ℝ} {s : ℂ} (hs : c ≤ s.re) :
    ‖(Ideal.absNorm v.asIdeal : ℂ) ^ (-s)‖ ≤ (Ideal.absNorm v.asIdeal : ℝ) ^ (-c) := by
  have h2 := DirichletSeriesPositivity.two_le_norm F v
  have h2' : (1 : ℝ) ≤ Ideal.absNorm v.asIdeal := by exact_mod_cast (by omega : 1 ≤ Ideal.absNorm v.asIdeal)
  rw [Complex.norm_natCast_cpow_of_pos (by omega)]
  simp only [Complex.neg_re]
  exact Real.rpow_le_rpow_of_exponent_le h2' (by linarith)

lemma summable_u {c : ℝ} (hc : 1 < c) (K : ℝ) :
    Summable fun v : Pl F => K * (Ideal.absNorm v.asIdeal : ℝ) ^ (-c) :=
  ((DirichletSeriesPositivity.ideal_summable F hc).comp_injective (i := fun v : Pl F => v.asIdeal)
    fun _ _ h => HeightOneSpectrum.ext h).mul_left K

lemma differentiableOn_H (A : Pl F → Multiset ℂ) (hA : ∀ v, ∀ a ∈ A v, ‖a‖ ≤ 1) (v : Pl F)
    {c : ℝ} (hc : 1 < c) : DifferentiableOn ℂ (H A v) {s | c < s.re} := by
  have h2 := DirichletSeriesPositivity.two_le_norm F v
  have h1 := (differentiable_prod (A v) (n := Ideal.absNorm v.asIdeal) (by omega)).differentiableOn
    (s := {s : ℂ | c < s.re})
  refine h1.inv fun s hs => prod_ne_zero _ ?_ (hA v)
  have := norm_x_le v (le_of_lt hs)
  have := norm_rpow_le v hc
  linarith

lemma hasProdLocallyUniformlyOn_euler (N : ℕ) (A : Pl F → Multiset ℂ) (hA : ∀ v, (A v).card ≤ N ∧ ∀ a ∈ A v, ‖a‖ ≤ 1)
    {c : ℝ} (hc : 1 < c) :
    HasProdLocallyUniformlyOn (H A) (fun s => ∏' v, H A v s) {s : ℂ | c < s.re} := by
  have hU : IsOpen {s : ℂ | c < s.re} := isOpen_lt continuous_const Complex.continuous_re
  have := Summable.hasProdLocallyUniformlyOn_one_add (f := fun v s => H A v s - 1) hU
    (summable_u (F := F) hc (3 ^ N)) (Eventually.of_forall fun v s hs => ?_)
    fun v => ((differentiableOn_H A (fun v => (hA v).2) v hc).continuousOn).sub continuousOn_const
  · simpa only [add_sub_cancel] using this
  · have h := bound (A v) (norm_x_le v (le_of_lt hs)) (norm_rpow_le v hc) (hA v).2
    refine h.trans ?_
    have : (3 : ℝ) ^ (A v).card ≤ 3 ^ N := pow_le_pow_right₀ (by norm_num) (hA v).1
    have h0 : (0 : ℝ) ≤ (Ideal.absNorm v.asIdeal : ℝ) ^ (-c) := by positivity
    gcongr
    linarith

end EulerProductHolomorphy

theorem hol : Hol := by
  intro F _ _ N A f x₀ hA hf hp s hs
  obtain ⟨c, hc, hcs⟩ := exists_between hs
  have hLU := EulerProductHolomorphy.hasProdLocallyUniformlyOn_euler N A hA hc
  have hU : IsOpen {s : ℂ | c < s.re} := isOpen_lt continuous_const Complex.continuous_re
  have hP : DifferentiableOn ℂ (fun s => ∏' v, EulerProductHolomorphy.H A v s) {s : ℂ | c < s.re} := by
    refine TendstoLocallyUniformlyOn.differentiableOn
      (hasProdLocallyUniformlyOn_iff_tendstoLocallyUniformlyOn.1 hLU)
      (Eventually.of_forall fun T => ?_) hU
    exact DifferentiableOn.fun_finsetProd fun v _ =>
      EulerProductHolomorphy.differentiableOn_H A (fun v => (hA v).2) v hc
  have key : Set.EqOn (fun s => ∏' v, EulerProductHolomorphy.H A v s) f {s : ℂ | c < s.re} := by
    let y : ℝ := max c x₀ + 1
    have hy1 : c < y := by have := le_max_left c x₀; simp only [y]; linarith
    have hy2 : x₀ < y := by have := le_max_right c x₀; simp only [y]; linarith
    refine (hP.analyticOnNhd hU).eqOn_of_preconnected_of_eventuallyEq
      (hf.differentiableOn.analyticOnNhd hU) (convex_halfSpace_re_gt c).isPreconnected
      (z₀ := (y : ℂ)) (by simpa using hy1) ?_
    have : {s : ℂ | max c x₀ < s.re} ∈ 𝓝 (y : ℂ) :=
      (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by
        show max c x₀ < (y : ℂ).re
        rw [Complex.ofReal_re]
        simp only [y]
        linarith)
    filter_upwards [this] with z hz
    exact (hp z ((le_max_right c x₀).trans_lt hz)).tprod_eq
  have h := hLU.hasProd (show s ∈ {s : ℂ | c < s.re} from hcs)
  rw [show (∏' v, EulerProductHolomorphy.H A v s) = f s from key hcs] at h
  exact h

end ArtinSatoTate
end
end
section
open NumberField IsDedekindDomain
open scoped Pointwise
noncomputable section
namespace ArtinSatoTate
namespace MatrixRepresentationComparison

def toGL {G : Type} [Group G] {n : ℕ} (ρ : Representation ℂ G (Fin n → ℂ)) : G →* GL (Fin n) ℂ :=
  (((Matrix.toLinAlgEquiv' : Matrix (Fin n) (Fin n) ℂ ≃ₐ[ℂ] _).symm.toMonoidHom).comp ρ).toHomUnits

section
variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L] {n : ℕ}
  (ρ : Representation ℂ Gal(L/F) (Fin n → ℂ))

omit [NumberField F] [NumberField L] in
theorem rep_toGL : rep (toGL ρ) = ρ := by
  ext1 g
  simp [rep, toGL]

omit [NumberField F] [NumberField L] in
theorem inv_eq (Q : Ideal (𝓞 L)) :
    Representation.invariants ((ρ.comp (MulAction.stabilizer Gal(L/F) Q).subtype).comp
      (Q.inertia (MulAction.stabilizer Gal(L/F) Q)).subtype) = ArtinStatementVariant.inv ρ Q := by
  ext x
  constructor
  · intro hx g
    exact hx ⟨⟨g, Ideal.inertia_le_stabilizer Q g.2⟩, Ideal.coe_mem_inertia.1 g.2⟩
  · intro hx g
    exact hx ⟨g.1.1, Ideal.coe_mem_inertia.2 g.2⟩

theorem det_bridge (Q : Ideal (𝓞 L)) [Q.IsPrime] (σ : Gal(L/F)) (h : IsArithFrobAt (𝓞 F) σ Q)
    (hs : σ ∈ MulAction.stabilizer Gal(L/F) Q) (t : ℂ) :
    LinearMap.det (1 - t • Representation.toInvariants
      (ρ.comp (MulAction.stabilizer Gal(L/F) Q).subtype)
      (Q.inertia (MulAction.stabilizer Gal(L/F) Q)) ⟨σ, hs⟩) = ArtinStatementVariant.eulerDet ρ Q σ h t := by
  refine ArtinFormalism₃.det_of_intertw (LinearEquiv.ofEq _ _ (inv_eq ρ Q)) _ _ fun y => ?_
  ext1
  simp [Representation.toInvariants]
end

theorem norm_cpow (K : Type) [Field K] [NumberField K] (v : Pl K) (s : ℂ) :
    ‖(Ideal.absNorm v.asIdeal : ℂ) ^ (-s)‖ = (Ideal.absNorm v.asIdeal : ℝ) ^ (-s.re) := by
  have := DirichletSeriesPositivity.two_le_norm K v
  rw [Complex.norm_natCast_cpow_of_pos (by omega)]
  simp

theorem zeta_ne (hZ : EulerZ) (K : Type) [Field K] [NumberField K] (s : ℂ) (hs : 1 < s.re) :
    dedekindZeta K s ≠ 0 := by
  intro h0
  have hsum : Summable fun v : Pl K => ‖-(Ideal.absNorm v.asIdeal : ℂ) ^ (-s)‖ := by
    simp only [norm_neg, norm_cpow]
    exact (DirichletSeriesPositivity.ideal_summable K hs).comp_injective (i := fun v : Pl K => v.asIdeal)
      fun a b e => HeightOneSpectrum.ext e
  have hm := (multipliable_one_add_of_summable hsum).hasProd
  have hp := (hZ K s hs).mul hm
  have hone : (fun v : Pl K => (1 - (Ideal.absNorm v.asIdeal : ℂ) ^ (-s))⁻¹ *
      (1 + -(Ideal.absNorm v.asIdeal : ℂ) ^ (-s))) = fun _ => 1 := by
    funext v
    have h2 := DirichletSeriesPositivity.two_le_norm K v
    have hlt : ‖(Ideal.absNorm v.asIdeal : ℂ) ^ (-s)‖ < 1 := by
      rw [norm_cpow]
      exact Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast (by omega : 1 < Ideal.absNorm v.asIdeal))
        (by linarith)
    have hne : 1 - (Ideal.absNorm v.asIdeal : ℂ) ^ (-s) ≠ 0 := by
      intro e
      rw [← sub_eq_zero.1 e] at hlt
      simp at hlt
    rw [← sub_eq_add_neg]
    exact inv_mul_cancel₀ hne
  rw [hone, h0, zero_mul] at hp
  exact zero_ne_one (hp.unique hasProd_one)
end MatrixRepresentationComparison

theorem dedekind_second_form_of_dedekind (h : ArtinSatoTate.Dedekind) (hZ : EulerZ) : ArtinStatementVariant.Dedekind := by
  intro F K _ _ _ _ _ hF hK
  obtain ⟨g, hg, e⟩ := @h F K _ _ hF _ _ _ hK
  exact ⟨g, hg, fun s hs => by rw [e s hs, mul_div_cancel_right₀ _ (MatrixRepresentationComparison.zeta_ne hZ F s hs)]⟩

theorem artin_second_form_of_artin (h : ArtinSatoTate.Artin) : ArtinStatementVariant.Artin := by
  intro F L _ _ _ _ _ _ _ n ρ hirr hne hc w σ hw hσ
  have : FiniteDimensional F L := Module.Finite.of_restrictScalars_finite ℚ F L
  have hr := MatrixRepresentationComparison.rep_toGL ρ
  obtain ⟨Λ, hΛ, hL⟩ := h F L n (MatrixRepresentationComparison.toGL ρ) continuous_of_discreteTopology
    (by rw [hr]; exact hirr)
    (by
      intro e
      obtain ⟨g, hg⟩ := hne
      apply hg
      rw [← hr, e]
      simp [rep])
    (by
      intro φ c hcj
      rw [hr]
      exact hc φ c fun x => hcj.eq x)
  let Φ : ∀ v : Pl F, FrobAt L v := fun v =>
    { P := (w v).asIdeal
      prime := (w v).isPrime
      lies := ⟨(hw v).symm⟩
      σ := ⟨σ v, (hσ v).mem_stabilizer⟩
      frob := fun x => by
        have := hσ v x
        rw [hw v] at this
        rw [Ideal.absNorm_apply, Submodule.cardQuot_apply]
        exact this }
  refine ⟨Λ, hΛ, fun s hs => ?_⟩
  have := hL Φ s hs
  convert this using 3 with v
  rw [FrobAt.euler_eq, hr]
  exact (MatrixRepresentationComparison.det_bridge ρ _ _ (hσ v) _ _).symm
end ArtinSatoTate
end
end
section
open NumberField IsDedekindDomain Filter Topology
open scoped Pointwise
noncomputable section
namespace ArtinSatoTate
namespace FrobeniusStabilizerComparison

variable {F : Type} [Field F] [NumberField F] {N : ℕ}

omit [NumberField F] in
lemma mem_stab {Q : Ideal (ArtinStatement.AlgebraicIntegersClosure F)} {σ : ArtinStatement.Gal F} (h : ∀ y, σ • y ∈ Q ↔ y ∈ Q) :
    σ ∈ MulAction.stabilizer (ArtinStatement.Gal F) Q := by
  rw [MulAction.mem_stabilizer_iff]
  ext y
  rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem, ← h (σ⁻¹ • y), smul_inv_smul]

lemma frob_stab {v : HeightOneSpectrum (𝓞 F)} {Q : Ideal (ArtinStatement.AlgebraicIntegersClosure F)} {σ : ArtinStatement.Gal F}
    (h : ArtinStatement.IsFrob v Q σ) : σ ∈ MulAction.stabilizer (ArtinStatement.Gal F) Q := by
  have hpos : 0 < Ideal.absNorm v.asIdeal :=
    Nat.pos_of_ne_zero (by simpa [Ideal.absNorm_eq_zero_iff] using v.ne_bot)
  refine mem_stab fun y => ⟨fun hy => h.prime.mem_of_pow_mem (Ideal.absNorm v.asIdeal) ?_, fun hy => ?_⟩
  · simpa using Q.sub_mem hy (h.frob y)
  · simpa using Q.add_mem (h.frob y) (Q.pow_mem_of_mem hy (Ideal.absNorm v.asIdeal) hpos)

omit [NumberField F] in
lemma inertia_stab {Q : Ideal (ArtinStatement.AlgebraicIntegersClosure F)} {σ : ArtinStatement.Gal F} (h : σ ∈ Q.inertia (ArtinStatement.Gal F)) :
    σ ∈ MulAction.stabilizer (ArtinStatement.Gal F) Q := by
  refine mem_stab fun y => ⟨fun hy => ?_, fun hy => ?_⟩
  · simpa using Q.sub_mem hy (h y)
  · simpa using Q.add_mem (h y) hy

def frobAt {v : HeightOneSpectrum (𝓞 F)} {Q : Ideal (ArtinStatement.AlgebraicIntegersClosure F)} {σ : ArtinStatement.Gal F}
    (h : ArtinStatement.IsFrob v Q σ) : FrobAt (AlgebraicClosure F) v where
  P := Q
  prime := h.prime
  lies := ⟨h.lies.symm⟩
  σ := ⟨σ, frob_stab h⟩
  frob := h.frob

lemma det_congr {V : Type} [AddCommGroup V] [Module ℂ V] {W W' : Submodule ℂ V} (e : W = W')
    (f : V →ₗ[ℂ] V) (hf : ∀ x ∈ W, f x ∈ W) (hg : ∀ x ∈ W', f x ∈ W') (x : ℂ) :
    LinearMap.det (1 - x • f.restrict hf) = LinearMap.det (1 - x • f.restrict hg) := by
  subst e
  rfl

lemma inv_eq (ρ : ArtinStatement.Gal F →* GL (Fin N) ℂ) (Q : Ideal (ArtinStatement.AlgebraicIntegersClosure F)) :
    ArtinStatement.inv ρ Q = Representation.invariants
      (((rep ρ).comp (MulAction.stabilizer (ArtinStatement.Gal F) Q).subtype).comp
        (Q.inertia (MulAction.stabilizer (ArtinStatement.Gal F) Q)).subtype) := by
  ext x
  constructor
  · intro hx g
    exact hx ⟨g.1.1, fun y => g.2 y⟩
  · intro hx g
    exact hx ⟨⟨g.1, inertia_stab g.2⟩, fun y => g.2 y⟩

lemma euler_eq {v : HeightOneSpectrum (𝓞 F)} {Q : Ideal (ArtinStatement.AlgebraicIntegersClosure F)} {σ : ArtinStatement.Gal F}
    (ρ : ArtinStatement.Gal F →* GL (Fin N) ℂ) (h : ArtinStatement.IsFrob v Q σ) (s : ℂ) :
    (frobAt h).euler ρ ((Ideal.absNorm v.asIdeal : ℂ) ^ (-s)) = ArtinStatement.localDet ρ h s :=
  (det_congr (inv_eq ρ Q) (ArtinStatement.rep ρ σ) (h.mapsTo ρ)
    (by intro x hx; rw [← inv_eq] at hx ⊢; exact h.mapsTo ρ x hx) _).symm

lemma zeta_ne (hZ : EulerZ) (K : Type) [Field K] [NumberField K] {s : ℂ} (hs : 1 < s.re) :
    dedekindZeta K s ≠ 0 := by
  have hn : ∀ v : Pl K, ‖(Ideal.absNorm v.asIdeal : ℂ) ^ (-s)‖
      = (Ideal.absNorm v.asIdeal : ℝ) ^ (-s.re) := fun v => by
    have h2 := DirichletSeriesPositivity.two_le_norm K v
    rw [Complex.norm_natCast_cpow_of_pos (by omega)]
    simp
  have hlt : ∀ v : Pl K, ‖(Ideal.absNorm v.asIdeal : ℂ) ^ (-s)‖ < 1 := fun v => by
    have h2 : (1 : ℝ) < Ideal.absNorm v.asIdeal := by
      exact_mod_cast (by have := DirichletSeriesPositivity.two_le_norm K v; omega : 1 < Ideal.absNorm v.asIdeal)
    rw [hn]
    exact Real.rpow_lt_one_of_one_lt_of_neg h2 (by linarith)
  have hne : ∀ v : Pl K, 1 + -(Ideal.absNorm v.asIdeal : ℂ) ^ (-s) ≠ 0 := fun v h0 => by
    have : (Ideal.absNorm v.asIdeal : ℂ) ^ (-s) = 1 := by linear_combination -h0
    have h3 := hlt v
    rw [this] at h3
    simp at h3
  have hsum : Summable fun v : Pl K => ‖-(Ideal.absNorm v.asIdeal : ℂ) ^ (-s)‖ := by
    simp only [norm_neg, hn]
    exact (DirichletSeriesPositivity.ideal_summable K hs).comp_injective
      (i := fun v : Pl K => v.asIdeal) fun a b e => HeightOneSpectrum.ext e
  have hm := multipliable_one_add_of_summable hsum
  have hP := (hZ K s hs).mul hm.hasProd
  have h1 : (fun v : Pl K => (1 - (Ideal.absNorm v.asIdeal : ℂ) ^ (-s))⁻¹ *
      (1 + -(Ideal.absNorm v.asIdeal : ℂ) ^ (-s))) = fun _ => 1 := by
    funext v
    rw [← sub_eq_add_neg] at *
    exact inv_mul_cancel₀ (by simpa [sub_eq_add_neg] using hne v)
  rw [h1] at hP
  intro h0
  rw [h0, zero_mul] at hP
  exact zero_ne_one (hP.unique hasProd_one)

end FrobeniusStabilizerComparison

theorem artin_first_form_of_artin (h : ArtinSatoTate.Artin) : ArtinStatement.Artin := by
  intro F _ _ _ N ρ hc hi h1 hs Q σ hf
  have key : ∀ (φ : AlgebraicClosure F →+* ℂ) (c : ArtinStatement.Gal F), ComplexEmbedding.IsConj φ c →
      ∃ a : ℂ, rep ρ c = a • 1 := fun φ c hj => by
    obtain ⟨a, ha⟩ := hs φ c fun x => (RingHom.congr_fun hj x).symm
    refine ⟨a, ?_⟩
    change Matrix.toLinAlgEquiv' (ρ c : Matrix (Fin N) (Fin N) ℂ) = _
    rw [ha, map_smul, map_one]
  obtain ⟨Λ, hd, hL⟩ := h F (AlgebraicClosure F) N ρ hc hi h1 key
  refine ⟨Λ, hd, fun s hs' => ?_⟩
  have := hL (fun v => FrobeniusStabilizerComparison.frobAt (hf v)) s hs'
  simpa only [FrobeniusStabilizerComparison.euler_eq] using this

theorem dedekind_first_form_of_dedekind (h : ArtinSatoTate.Dedekind) (hZ : EulerZ) : ArtinStatement.Dedekind := by
  intro F K _ _ _ _ _ hF hK
  have := hF
  obtain ⟨g, hd, hg⟩ := h F K hK
  exact ⟨g, hd, fun s hs => by rw [hg s hs, mul_div_cancel_right₀ _ (FrobeniusStabilizerComparison.zeta_ne hZ F hs)]⟩

end ArtinSatoTate
end
end
