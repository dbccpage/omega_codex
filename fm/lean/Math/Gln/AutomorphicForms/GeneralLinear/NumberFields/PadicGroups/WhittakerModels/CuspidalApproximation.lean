import Gln.AutomorphicForms.GeneralLinear.NumberFields.PadicGroups.WhittakerModels.ApproximateKernelVectors
import Gln.AutomorphicForms.GeneralLinear.NumberFields.PadicGroups.WhittakerModels.RegularSpace
import Gln.AutomorphicForms.GeneralLinear.NumberFields.PadicGroups.WhittakerModels.CuspFormFamily
import Gln.AutomorphicForms.GeneralLinear.NumberFields.PadicGroups.WhittakerModels.PoincareSeries
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.Newforms.SimpleSubspaces
import Gln.AutomorphicForms.GeneralLinear.NumberFields.Parts.Footing

open NumberField Filter Complex RamanujanSelberg Matrix MeasureTheory
open QuaternionForms (WeilGroup)
open scoped Classical ComplexConjugate Topology InnerProductSpace

noncomputable section
namespace GeneralLinearForms.LocalBijection
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Local GeneralLinearForms.SymmetricFunctions GeneralLinearForms.GodementJacquetLocalFactors
open GeneralLinearForms.RankinSelbergDefinitions (AdeleTopologyProperties)
open GeneralLinearForms.SpinorDefinitions (kv)
open GeneralLinearForms.WhittakerRays (act)
open GeneralLinearForms.GammaMultiplicativity (IsCongruenceRightInvariant)
open GeneralLinearForms.Pairs (Place Datum rankinSelbergData IsRatio HasFactors)
open GeneralLinearForms.Cuspidal (Eff Irred)
open GeneralLinearForms.Cuspidal.UnitaryCharacterTheory (ip)
open GeneralLinearForms.GodementJacquet (IsBoundedAutomorphicScalarFixed)
open GeneralLinearForms.ConverseTheoremPreliminaries (mu0)
open GeneralLinearForms.WhittakerRays (InCuspidalClass spn)
open GeneralLinearForms.Main.Top
namespace CuspModelNearKernel
variable {K : Type} [Field K] [NumberField K] {v : Pl K} {n : ℕ}

theorem bz_rightTranslate {F : G K n → ℂ} (h : IsBoundedAutomorphicScalarFixed F) (y : G K n) : IsBoundedAutomorphicScalarFixed fun g => F (g * y) :=
  ⟨h.1.comp (continuous_id.mul continuous_const), h.2.1.imp fun _ b _ => b _, fun γ g a => by simpa only [mul_assoc] using h.2.2.1 γ _ a, fun x g => by simpa only [mul_assoc] using h.2.2.2 x _⟩
theorem bz_conj {F : G K n → ℂ} (h : IsBoundedAutomorphicScalarFixed F) : IsBoundedAutomorphicScalarFixed fun g => conj (F g) :=
  ⟨continuous_conj.comp h.1, by simpa using h.2.1, fun γ g a => congrArg conj (h.2.2.1 γ g a), fun x g => congrArg conj (h.2.2.2 x g)⟩
variable (v n) in
def bz : Subrepresentation (Comp.reg v n) where
  toSubmodule :=
    { carrier := {F | IsBoundedAutomorphicScalarFixed F}
      zero_mem' := ⟨continuous_zero, ⟨0, by simp⟩, fun _ _ _ => rfl, fun _ _ => rfl⟩
      add_mem' := fun ⟨a, ⟨B, b⟩, c, d⟩ ⟨a', ⟨B', b'⟩, c', d'⟩ => ⟨a.add a', ⟨B + B', fun g => norm_add_le_of_le (b g) (b' g)⟩,
        fun γ g h => congrArg₂ (· + ·) (c γ g h) (c' γ g h), fun x g => congrArg₂ (· + ·) (d x g) (d' x g)⟩
      smul_mem' := fun z _ ⟨a, ⟨B, b⟩, c, d⟩ => ⟨a.const_smul z, ⟨‖z‖ * B, fun g => norm_mul_le_of_le le_rfl (b g)⟩,
        fun γ g h => congrArg (z * ·) (c γ g h), fun x g => congrArg (z * ·) (d x g)⟩ }
  apply_mem_toSubmodule _ _ h := bz_rightTranslate h _
theorem exists_boundedContinuous_of_bz {F : G K n → ℂ} (h : IsBoundedAutomorphicScalarFixed F) : ∃ φ : RankinSelbergDefinitions.AdelicBoundedContinuous K n, ⇑φ = F := let ⟨C, hC⟩ := h.2.1; ⟨.ofNormedAddCommGroup _ h.1 C hC, rfl⟩

variable [AdeleTopologyProperties K] (hn : 0 < n)
include hn
theorem integrable_of_bz {F F' : G K n → ℂ} (h : IsBoundedAutomorphicScalarFixed F) (h' : IsBoundedAutomorphicScalarFixed F') : Integrable F (mu0 K n) ∧ Integrable (fun g => F g * F' g) (mu0 K n) := by
  have := (slice_measure_integration K n hn).1
  obtain ⟨φ, rfl⟩ := exists_boundedContinuous_of_bz h
  obtain ⟨φ', rfl⟩ := exists_boundedContinuous_of_bz h'
  exact ⟨φ.integrable _, (φ * φ').integrable _⟩
omit hn in
theorem inner_self (F : G K n → ℂ) : ∫ g, conj (F g) * F g ∂mu0 K n = (∫ g, ‖F g‖ ^ 2 ∂mu0 K n : ℝ) := by
  simp only [conj_mul', ← ofReal_pow]
  exact integral_ofReal
variable (v) in
abbrev petersson : InnerProductSpace.Core ℂ (bz v n).toSubmodule where
  inner F F' := ∫ g, conj (F.1 g) * F'.1 g ∂mu0 K n
  conj_inner_symm F F' := by simp only [← integral_conj, map_mul, conj_conj, mul_comm]
  re_inner_nonneg F := by
    rw [inner_self]
    exact integral_nonneg fun _ => sq_nonneg _
  add_left F F' F'' := by
    simp only [Submodule.coe_add, Pi.add_apply, map_add, add_mul]
    exact integral_add (integrable_of_bz hn (bz_conj F.2) F''.2).2 (integrable_of_bz hn (bz_conj F'.2) F''.2).2
  smul_left F F' a := by simp only [Submodule.coe_smul, Pi.smul_apply, smul_eq_mul, map_mul, mul_assoc, integral_const_mul]
  definite F h := by
    obtain ⟨F, hF⟩ := F
    obtain ⟨φ, rfl⟩ := exists_boundedContinuous_of_bz hF
    have := (s_KernelsHeckeCharacters_St_sa2 K n φ φ hn hF.1 hF.2.2.1 hF.2.2.2 (integrable_of_bz hn hF hF).1 hF.2.2.1 hF.2.2.2).2.1 (ofReal_eq_zero.1 ((inner_self _).symm.trans h))
    exact Subtype.ext (congrArg DFunLike.coe this)
theorem invariant {F F' : G K n → ℂ} (h : IsBoundedAutomorphicScalarFixed F) (h' : IsBoundedAutomorphicScalarFixed F') (y) : ∫ g, F (g * y) * F' (g * y) ∂mu0 K n = ∫ g, F g * F' g ∂mu0 K n := by
  obtain ⟨φ, rfl⟩ := exists_boundedContinuous_of_bz h'
  exact (s_KernelsHeckeCharacters_St_sa2 K n F φ hn h.1 h.2.2.1 h.2.2.2 (integrable_of_bz hn h h).1 h'.2.2.1 h'.2.2.2).1 y

omit hn in
theorem component {f : Form K} {ψ M} (c : InCuspidalClass f ψ) (M1 : ‖RankinSelbergDefinitions.pv v M.val‖ ≤ 1) (sm : LocalZetaFunction.IsSimpleVector v M ψ) :
    ∃ π : Representation ℂ (GLv v f.n) (spn {v} ψ), IsComponent f π (spn {v} ψ).subtype := by
  obtain ⟨V, le, π, hπ⟩ := Comp.ex v c
  obtain ⟨x, hx⟩ := GodementJacquetLocalFactors.Model.exists_ne hπ.irr
  obtain rfl : V = spn {v} ψ := le.antisymm (by
    rw [← V.range_subtype, GodementJacquetLocalFactors.Model.range hπ hx]
    exact Proofs₂.LevelMeanOnSpan.translateSpan_le_of_mem _ _ _ (s_LocalZetaFunction_St_irr K v f ψ M c M1 sm x.1 (le x.2) fun e => hx (Subtype.ext e)))
  exact ⟨π, hπ⟩
theorem bz_of_gf {φ : G K n → ℂ} (h : AdaptedFunctions.IsCuspidalEigenform₂ hn φ) : IsBoundedAutomorphicScalarFixed φ := ⟨h.1.cont, h.1.bdd, ((adelicAnalysis_cusp_holds K _ _).1 h.1).1, h.2.2⟩
variable (v n) in
omit hn in
def vectors : Set (bz v n).toSubmodule :=
  {z | ∃ (π : Irr v n) (f : π.V →ₗ[ℂ] _) (x : π.V), ((∃ γ, π.Global γ) ∧ ∀ g x, f (π.ρ g x) = (bz v n).toRepresentation g (f x)) ∧ z = f x}
omit hn in
theorem mem_vectors {f : Form K} {W : Submodule ℂ (G K f.n → ℂ)} {π : Representation ℂ (GLv v f.n) W} (c : IsComponent f π W.subtype) (le : W ≤ (bz v f.n).toSubmodule) (x : W) : Submodule.inclusion le x ∈ vectors v f.n :=
  ⟨⟨⟨W, π, GodementJacquetLocalFactors.Model.adm c⟩, f.pos, c.irr⟩, Submodule.inclusion le, x, ⟨⟨_, _, _, _, c, rfl⟩, fun g x => Subtype.ext (funext (c.comm g x))⟩, rfl⟩
omit hn in
theorem mem_span {f : Form K} {φ} (c : InCuspidalClass f φ) (h : IsBoundedAutomorphicScalarFixed φ) : φ ∈ (Submodule.span ℂ (vectors v f.n)).map (Submodule.subtype _) := by
  have le : spn {v} φ ≤ (bz v f.n).toSubmodule := Submodule.span_le.2 (by rintro _ ⟨y, -, rfl⟩; exact bz_rightTranslate h y)
  obtain ⟨_, -, M, md, l⟩ := id c
  have := Submodule.mem_map_of_mem (f := Submodule.subtype _) ((Newforms.Simple.span_simple_vectors_eq_top c (md.2.1 v)).ge (Submodule.mem_top (x := ⟨φ, GodementJacquetLocalFactors.Model.self_mem φ, GodementJacquetLocalFactors.Model.lev_one l⟩)))
  rw [Submodule.map_span] at this
  refine Submodule.span_le.2 ?_ this
  rintro _ ⟨⟨ψ, hψ⟩, s, rfl⟩
  by_cases ψ0 : ψ = 0
  · exact ⟨0, zero_mem _, ψ0.symm⟩
  obtain ⟨π, hπ⟩ := component (s_LocalZetaFunction_classClosedUnderSpan K _ φ ψ _ c hψ.1 ψ0) (md.2.1 v) s
  exact ⟨_, Submodule.subset_span (mem_vectors hπ ((Proofs₂.LevelMeanOnSpan.translateSpan_le_of_mem _ _ _ hψ.1).trans le) ⟨ψ, GodementJacquetLocalFactors.Model.self_mem ψ⟩), rfl⟩
omit hn in
theorem cuspidal_conj {F : G K n → ℂ} (h : RankinSelbergDefinitions.IsCuspidalFunction₂ F) : RankinSelbergDefinitions.IsCuspidalFunction₂ fun g => conj (F g) := ⟨fun γ g a => congrArg conj (h.1 γ g a), fun i a b g => by
  have := h.2 i a b g
  rw [RankinSelbergDefinitions.avg] at this ⊢
  rw [@integral_conj, this, map_zero]⟩

theorem exists_component {e : Level v} {S : Finset (GLv v n →₀ ℂ)} {ε : ℝ} (h : NearlyKill e S ε) : ∃ (π : Irr v n) (γ : Sys K) (b : InnerProductSpace.Core ℂ π.V) (x : π.V), π.Global γ ∧
    (∀ g x y, b.inner (π.ρ g x) (π.ρ g y) = b.inner x y) ∧ Fixed π.ρ (e.grp n) x ∧ (b.inner x x).re > 0 ∧ ∑ ν ∈ S, (b.inner (comb π.ρ ν x) (comb π.ρ ν x)).re < ε * (b.inner x x).re := by
  let _ := (petersson v hn).toNormedAddCommGroup
  let _ : InnerProductSpace ℂ (bz v n).toSubmodule := InnerProductSpace.ofCore (petersson v hn).toCore
  have u : IsUnitary (bz v n).toRepresentation := fun g x y => invariant hn (bz_conj x.2) y.2 _
  have nrm (y : (bz v n).toSubmodule) : ‖y‖ₑ ^ 2 = ∫⁻ g, ‖conj (y.1 g)‖ₑ ^ 2 ∂mu0 K n := by
    rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), ← @inner_self_eq_norm_sq ℂ, show ⟪y, y⟫_ℂ = _ from inner_self y.1, RCLike.re_to_complex, ofReal_re,
      ofReal_integral_eq_lintegral_ofReal (by simpa [sq] using (integrable_of_bz hn y.2 y.2).2.norm) (.of_forall fun _ => sq_nonneg _)]
    simp only [← ofReal_norm, norm_conj, ENNReal.ofReal_pow (norm_nonneg _)]
  obtain ⟨S', H⟩ := exists_copy u h
  obtain ⟨F, hF, cu, F1, p⟩ := s_poincare v n hn e S'
  obtain ⟨a, ha, par⟩ := s_PoincareParseval_St_par K n hn
  have m k i : a k i ∈ (bz v n).toSubmodule := (ha k i).elim (fun e => e ▸ zero_mem _) (bz_of_gf hn)
  have m' k i : ⟨a k i, m k i⟩ ∈ Submodule.span ℂ (vectors v n) := by
    obtain ⟨z, hz, e⟩ : a k i ∈ (Submodule.span ℂ (vectors v n)).map (Submodule.subtype _) := (ha k i).elim (fun e => e ▸ zero_mem _) fun g => mem_span g.2.1 (bz_of_gf hn g)
    rwa [← show z = ⟨a k i, m k i⟩ from Subtype.ext e]
  obtain ⟨π, f, x, c, fix, lt⟩ := H ⟨F, hF⟩ (fun z => by simp [show F = 0 from congrArg Subtype.val z] at F1) (fun κ hκ => Subtype.ext (funext fun g => (p g).1 κ hκ))
    (fun g hg hg' => integral_eq_zero_of_ae (.of_forall fun y => mul_eq_zero.2 ((mul_eq_zero.1 ((p y).2 g hg hg')).imp_left fun z => by simpa using z)))
    (mem_closure _ (fun k i => ⟨a k i, m k i⟩) m' (fun k y => nrm y ▸ (par _ (bz_conj y.2)).1 k) _ (nrm _ ▸ (par _ (bz_conj hF)).2 (cuspidal_conj cu)))
  have x0 : f x ≠ 0 := fun z => by simp [z, defect] at lt
  obtain ⟨γ, hγ⟩ := c.1
  have n2 y : (⟪f y, f y⟫_ℂ).re = ‖f y‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) _
  refine ⟨π, γ, core f (c.inj (by rintro rfl; exact x0 rfl)), x, hγ, fun g x y => show ⟪f _, f _⟫_ℂ = ⟪f _, f _⟫_ℂ by rw [c.2, c.2, u], fix, (n2 x).ge.trans_lt' (by positivity), ?_⟩
  simp only [defect, comb_map c.2, ← n2, sub_neg] at lt
  exact lt
end CuspModelNearKernel

theorem s_near [Footing] {K : Type} [Field K] [NumberField K] [RankinSelbergDefinitions.AdeleTopologyProperties K] {v : Pl K} {p : Nat.Primes} {t : K →+* PadicAlgCl p} {L : Pairs.Place v} {R : Family} (H : Setting t L R) : St_near t L R := by
  intro n hn e S ε h
  obtain ⟨π, γ, b, x, hγ, inv, fix, pos, lt⟩ := CuspModelNearKernel.exists_component hn h
  obtain ⟨coh, -, ex⟩ := s_cusp H
  obtain ⟨M, ⟨Λ, hΛ⟩, hM⟩ := ex n π γ hγ
  have mem : M ∈ cuspModels t L R n := ⟨π, γ, hγ, ⟨Λ, hΛ⟩, hM⟩
  obtain ⟨β, w, a, -, eq⟩ := coh n n le_rfl M mem M mem
  obtain ⟨r, r0, hr⟩ := ((s_regular L n _ ⟨β, w, a, eq⟩).2 π Λ hΛ).2.2 b inv
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c ^ 2 * (b.inner x x).re = r := ⟨√(r / _), by rw [Real.sq_sqrt (div_pos r0 pos).le, div_mul_cancel₀ _ pos.ne']⟩
  have sc y : size L (π.coef Λ ((c : ℂ) • y)) = (b.inner y y).re / (b.inner x x).re := by
    rw [eq_div_iff pos.ne', ← mul_right_inj' r0.ne', ← mul_assoc, ← hr, b.smul_left, ← b.conj_inner_symm y (_ • y), b.smul_left, ← hc]
    simp; ring
  refine ⟨M, mem, _, hΛ.mapsTo (Set.mem_univ ((c : ℂ) • x)), Pairs.smoothOfLevel_iff.2 fun k hk g => by simp [Adm.coef, fix k hk], by rw [sc, div_self pos.ne'], ?_⟩
  rw [Finset.sum_congr rfl fun ν _ => (congrArg (size L) (funext fun g => ?_)).trans (sc (comb π.ρ ν x)), ← Finset.sum_div, div_lt_iff₀ pos]
  · exact lt
  simp [act, Adm.coef, CuspModelNearKernel.comb_apply, Finsupp.sum, Finset.mul_sum, mul_left_comm]

end GeneralLinearForms.LocalBijection
