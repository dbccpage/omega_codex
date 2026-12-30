import Gln.AutomorphicForms.GeneralLinear.NumberFields.ClassFieldTheory.LocalArtinMap.ReciprocityLaws
import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.RankinSelbergPairs.Injectivity
import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.RankinSelbergPairs.TwistFactors

open NumberField Filter Complex RamanujanSelberg Matrix
open QuaternionForms (WeilGroup)
open scoped Classical ComplexConjugate

noncomputable section
namespace GeneralLinearForms.Deligne
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Local GeneralLinearForms.RankinSelbergDefinitions
open GeneralLinearForms.GoodFieldModel (GoodField IsGoodFieldOrRankOne)
open GeneralLinearForms.SpinorDefinitions (kv)
open GeneralLinearForms.GammaMultiplicativity (cu)

namespace TwistAndDualComponents
open GeneralLinearForms.GodementJacquetLocalFactors GeneralLinearForms.Main.Top ArtinMapAndLocalConstantLaws
open GeneralLinearForms.Pairs.Locality (bar bar_eigen)
open GeneralLinearForms.Pairs.Injective (conjRep conjMap)
open GeneralLinearForms.EpsilonFactors₂.DeepTwists (twistForm eigen_twistForm)
open GeneralLinearForms.SpinorDefinitions (TranslatedInnerProduct)
variable {K : Type} [Field K] [NumberField K] {p : Nat.Primes} {χ : (Ad K)ˣ →* ℂ} {v : Pl K} {f : Form K}

theorem sat_twist (hf : Eigen f) (h : IsChar χ) : (fun u => ten (FunctorialLifts₂.sat f u) (system χ u)) =ᶠ[cofinite] FunctorialLifts₂.sat (twistForm f h) := by
  filter_upwards [EpsilonFactors₂.DeepTwists.isTwist_twistForm h hf] with u ⟨a, e, ha, he, s⟩
  rw [FunctorialLifts₂.sat_eq ha, FunctorialLifts₂.sat_eq s, system_eq he]
  simp [ten, Multiset.bind_singleton]

theorem sat_bar (hf : Eigen f) : cj (FunctorialLifts₂.sat f) =ᶠ[cofinite] FunctorialLifts₂.sat (bar f) :=
  hf.mono fun u h => (FunctorialLifts₂.sat_eq (g := bar f) (Proofs₂.ConjugateCuspForms.sat_conj u _ _ (FunctorialLifts₂.HasSatakeParameterAt.sat h))).symm

section
variable {R : Family} {t : K →+* PadicAlgCl p} (l : LawsAt R t) (k : GoodField K) (hf : Eigen f)
include l k hf
theorem par_twist (h : IsChar χ) : R t (FunctorialLifts₂.sat (twistForm f h)) = R t (FunctorialLifts₂.sat f) * R t (system χ) :=
  (l.congr _ _ (weaklyAutomorphic_satake_of_eigen (eigen_twistForm h hf)) (.inl k) (sat_twist hf h).symm).symm.trans (l.mul _ _ (weaklyAutomorphic_satake_of_eigen hf) (l.hecke χ h) (.inl k) (.inl k))
theorem par_bar : R t (FunctorialLifts₂.sat (bar f)) = star (R t (FunctorialLifts₂.sat f)) :=
  have b := l.bar _ (weaklyAutomorphic_satake_of_eigen hf) (.inl k); (l.congr _ _ b.1 (.inl k) (sat_bar hf)).trans b.2
end

def detParam (n : ℕ) : Param (UnitaryGroupProduct fun _ : Fin 1 => n) 1 where
  toFun U := ⟨scalar _ (U 0).val.det, by
    rw [mem_unitaryGroup_iff']; ext a b; fin_cases a, b; simpa [mul_apply] using (det_of_mem_unitary (U 0).2).1⟩
  map_one' := Subtype.ext (by simp)
  map_mul' U U' := Subtype.ext (by simp)
  continuous_toFun := Continuous.subtype_mk (Continuous.matrix_diagonal (continuous_pi fun _ => (continuous_subtype_val.comp (continuous_apply 0)).matrix_det)) _

theorem par_det {R : Family} {t : K →+* PadicAlgCl p} (l : LawsAt R t) (k : GoodField K) (lf : LiftsRec K R) (hf : Eigen f) (h : Pairs.IsCentre f χ)
    (ρ : Param (CompletionLanglandsSubgroup t) f.n) (hρ : ∀ g, (ρ g).val.trace = R t (FunctorialLifts₂.sat f) g) (g : CompletionLanglandsSubgroup t) : (ρ g).val.det = R t (system χ) g := by
  obtain ⟨Y, γ, hY, la, H⟩ := lf 1 (fun _ => f) (fun _ => hf) 1 (detParam f.n)
  obtain ⟨r, H⟩ := H p t
  beta_reduce at H
  obtain ⟨w, A⟩ := (api K).sat Y γ hY
  have e : γ =ᶠ[cofinite] system χ := (hY.2.and hf).mono fun u ⟨s, a, ha⟩ => by
    obtain ⟨U, rfl⟩ := uni_ex a ha.1 (Descent.unr K _ u _ ha)
    rw [← A u _ s, A u _ (la u (fun _ => U) fun _ => ha), system_eq (Pairs.Twists.centre_at h ha).1, ← det_eq_prod_roots_charpoly]
    show (diagonal fun _ : Fin 1 => U.val.det).charpoly.roots = _
    simp [charpoly_diagonal]
  rw [l.congr _ _ w (.inl k) e, (H g).2, det_eq_prod_roots_charpoly, Local.Rules.ps_inj (a := (ρ g).val.charpoly.roots) (b := (r g 0).val.charpoly.roots) fun j => ?_, ← det_eq_prod_roots_charpoly]
  · show _ = (diagonal fun _ : Fin 1 => (r g 0).val.det).trace
    simp
  · rw [FunctorialLifts₂.ps, FunctorialLifts₂.ps, uni_pow, uni_pow, ← map_pow, hρ, (H _).1 0, map_pow]; rfl

variable [AdeleTopologyProperties K] {V : Type} [AddCommGroup V] [Module ℂ V] {π : Representation ℂ (GLv v f.n) V} {i} (c : IsComponent f π i)
include c

theorem centre (h : Pairs.IsCentre f χ) (z : (kv v)ˣ) : π (blockScalarDiagonal f.n z) = cu χ v z • 1 := LinearMap.ext fun x => by
  by_cases x0 : x = 0
  · simp [x0]
  exact (s_model K _ _ _ _ _ c).2.inj (funext fun g => by rw [c.comm, Pairs.Twists.centre h (c.cl x x0)]; simp)

theorem mem_coeffs {F} : F ∈ coeffs π ↔ ∃ x ∈ LinearMap.range i, ∃ y ∈ LinearMap.range i, F = fun h => TranslatedInnerProduct x y (finitePlaceEmbedding v h) := by
  simp [(s_coeffs K (s_model K) _ _ _ _ _ c).mem, funext (Coeffs.coef_eq c _ _)]

theorem exists_sub : ∃ π' : Representation ℂ (GLv v f.n) (LinearMap.range i), IsComponent f π' (LinearMap.range i).subtype := by
  have A := (s_model K _ _ _ _ _ c).2
  have nt {W : Type} [AddCommGroup W] [Module ℂ W] {σ : Representation ℂ (GLv v f.n) W} (h : σ.IsIrreducible) : ∃ x : W, x ≠ 0 := by
    by_contra! z
    exact bot_ne_top (α := Subrepresentation σ) (Subrepresentation.toSubmodule_injective (Submodule.ext fun x => by simp [z x]))
  obtain ⟨x, hx⟩ := nt c.irr
  obtain ⟨W, le, σ, d⟩ := (free K).1.ex f v _ (c.cl x hx)
  obtain ⟨y, hy⟩ := nt d.irr
  obtain ⟨z, hz⟩ := (A.range x hx).ge (le y.2)
  obtain rfl : W = LinearMap.range i := by
    rw [A.range z fun e => hy (Subtype.ext (by simpa [e] using hz.symm)), hz]
    exact W.range_subtype.symm.trans ((s_model K _ _ _ _ _ d).2.range y hy)
  exact ⟨σ, d⟩

theorem exists_dual : ∃ (V' : Submodule ℂ (G K f.n → ℂ)) (π' : Representation ℂ (GLv v f.n) V'), IsComponent (bar f) π' V'.subtype ∧ coeffs π' = dualCoeffs π := by
  have c' := Pairs.Injective.component c (s_model K _ _ _ _ _ c).1
  obtain ⟨π', d⟩ := exists_sub c'
  have B := s_coeffs K (s_model K) _ _ _ _ _ c
  have e (x y : V) (h) : TranslatedInnerProduct (conjMap i x) (conjMap i y) (finitePlaceEmbedding v h) = coef f π i y x h⁻¹ := by
    rw [B.inv, Coeffs.coef_eq c, TranslatedInnerProduct, TranslatedInnerProduct, per, per, ← integral_conj]
    simp [conjMap]
  refine ⟨_, π', d, Set.ext fun F => (mem_coeffs d).trans ?_⟩
  rw [Submodule.range_subtype, dualCoeffs, Set.mem_ofPred_eq, B.mem]
  constructor
  · rintro ⟨_, ⟨x, rfl⟩, _, ⟨y, rfl⟩, rfl⟩
    exact ⟨y, x, funext fun h => (e x y h⁻¹).trans (by rw [inv_inv])⟩
  · rintro ⟨x, y, h⟩
    exact ⟨_, ⟨y, rfl⟩, _, ⟨x, rfl⟩, funext fun g => by simp only [e, ← h, inv_inv]⟩

end TwistAndDualComponents
end GeneralLinearForms.Deligne
