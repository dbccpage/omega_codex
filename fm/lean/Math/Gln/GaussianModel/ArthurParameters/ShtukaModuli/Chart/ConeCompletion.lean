import Gln.GaussianModel.ArthurParameters.ShtukaModuli.Algebraization.Lifting
import Gln.GaussianModel.ArthurParameters.ShtukaModuli.Chart.CorePoints
import Gln.GaussianModel.ArthurParameters.ShtukaModuli.Chart.TangentInjective
import Gln.GaussianModel.ArthurParameters.Degeneration.FormalChart.ChartOfNaturalMap
import Gln.GaussianModel.ArthurParameters.BottSamelson.Cone.DualClasses

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace ArthurParameters.Carrier
open Matrix Cartan Word Chevalley Ground
open scoped MatrixGroups LaurentSeries PowerSeries
variable {ι n R T : Type} [Fintype ι] [DecidableEq ι] [Fintype n] [DecidableEq n] {C : Cartan ι} {G : Chevalley C n} {𝔊 : Ground}
  [CommRing R] [Algebra 𝔊.k R] [IsReduced R] [CommRing T] [Algebra 𝔊.k T] {w : List C.Node} {𝔖 : Setup G 𝔊 w}
open Twisted RamanujanBound
open scoped DualNumber

theorem ext_forms {X : Variety 𝔊.k} {φ ψ : X.A →ₐ[𝔊.k] T} (h : ∀ s : X.Form, φ s.val = ψ s.val) : φ = ψ :=
  AlgHom.ext (DirectSum.Decomposition.inductionOn X.deg (by simp) (fun f => h ⟨_, _, f.2⟩) (by simp +contextual))

@[simp] theorem scale_one {X : Variety 𝔊.k} (φ : X.A →ₐ[𝔊.k] T) : Variety.scale φ 1 = φ := ext_forms fun s => by simp [Variety.scale_apply _ _ s.mem]

theorem Embedding.eval_at (E : Embedding 𝔖) [IsReduced T] (x : Family R 𝔖) (a : R →ₐ[𝔊.k] T) (le f) : E.eval (x.at a le).family f = a (E.eval x f) :=
  E.eval_map a (fun _ _ p => p.map a rfl le) f

theorem Embedding.map_irr (E : Embedding 𝔖) [Algebra.FiniteType 𝔊.k T] (x : Family R 𝔖) {a : R →ₐ[𝔊.k] T} (nil : ∀ r ∈ x.J, IsNilpotent (a r)) :
    E.P.irr.map (a.comp (E.eval x)) = ⊤ := by_contra fun ne => by
  obtain ⟨m, _, l⟩ := Ideal.exists_le_maximal _ ne
  obtain ⟨b, rfl⟩ := Monomials.exists_point 𝔊.k m
  obtain ⟨s, m, ne⟩ := (E.germ (x.at (b.comp a) fun r m => ((nil r m).map b).eq_zero)).relevant
  exact ne ((E.constantCoeff_eval ..).trans ((E.eval_at ..).trans (l (Ideal.mem_map_of_mem _ m))))

theorem Side.exists_cover (S : Side G 𝔊 w) (v : S.F.cone.Near T) :
    ∃ (N : ℕ) (φ : MvPolynomial (Fin N) 𝔊.k →ₐ[𝔊.k] T) (x : S.Near (Hull φ)), x.J = Hull.J φ ∧ v.eval = (Hull.proj φ).comp (S.coords x.m) := by
  obtain ⟨N, φ, onto⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.1 v.finiteType
  obtain ⟨m, e⟩ := S.F.model.lift v.eval v.relevant
  replace e : S.coords m = v.eval := AlgHom.ext e
  obtain ⟨x, J, rfl⟩ := S.exists_near φ onto (l := m) fun f h => e ▸ v.nilpotent.imp fun i z => z.le (Ideal.pow_mem_pow (Ideal.mem_map_of_mem _ h) i)
  exact ⟨N, φ, x, J, by rw [S.comp_coords, e]⟩

namespace Embedding.Moduli
variable {E : Embedding 𝔖} (M : E.Moduli)

def Thin (φ : M.X.A →ₐ[𝔊.k] T) : Prop := ∃ N : ℕ, ∀ s : M.X.Form, (∀ z, N ≤ ((M.germ z).eval s.val).order) → φ s.val = 0

variable {M} in
theorem Thin.ext {φ ψ : M.X.A →ₐ[𝔊.k] T} (p : M.Thin φ) (q : M.Thin ψ) (top : E.P.irr.map (φ.comp M.map.alg) = ⊤)
    (e : ∀ s : E.P.Form, φ (M.map.ring s.val) = ψ (M.map.ring s.val)) : φ = ψ := by
  obtain ⟨⟨i, p⟩, j, q⟩ := And.intro p q
  have p (s : M.X.Form) (h : ∀ z, (i + j : ℕ) ≤ ((M.germ z).eval s.val).order) := p s fun z => le_trans (by simp) (h z)
  exact (M.existsUnique_lift _ top (i + j) fun s h => p (M.map.form s) (by simpa only [Variety.Map.form_val, M.germ_map] using h)).unique ⟨fun _ => rfl, p⟩
    ⟨fun a => congr($(ext_forms (φ := φ.comp M.map.alg) (ψ := ψ.comp M.map.alg) e) a).symm, fun s h => q s fun z => le_trans (by simp) (h z)⟩

def weight : M.X.G →+ Fin w.length → ℤ := E.weight.comp (AddEquiv.ofBijective _ M.bijective).symm

@[simp] theorem weight_deg (g) : M.weight (M.map.deg g) = E.weight g := congrArg E.weight ((AddEquiv.ofBijective _ M.bijective).symm_apply_apply g)

variable [𝔖.Wide] {S : Side G 𝔊 w} (γ : G.points 𝔊.F.K) (v : S.F.cone.Near T)

theorem exists_val : ∃ φ : M.X.A →ₐ[𝔊.k] T, M.Thin φ ∧ E.P.irr.map (φ.comp M.map.alg) = ⊤ ∧
    ∀ {R : Type} [CommRing R] [Algebra 𝔊.k R] [IsReduced R] {x : S.Near R} {a : R →ₐ[𝔊.k] T} {χ}, (∀ r ∈ x.J, IsNilpotent (a r)) →
      v.eval = Variety.scale (a.comp (S.coords x.m)) χ → ∀ s : E.P.Form, φ (M.map.ring s.val) = χ (S.turn (E.weight s.deg)) * a (E.eval (x.family 𝔖 γ) s.val) := by
  have := v.finiteType
  obtain ⟨_, π, y, J, e⟩ := S.exists_cover v
  obtain ⟨N, order⟩ := (y.family 𝔖 γ).exists_order π J.le ⟨γ, γ.2, y.bases.within γ⟩
  have nil (r) (m : r ∈ y.J) := Hull.mem_J.1 (J.le m)
  have top := E.map_irr (y.family 𝔖 γ) nil
  obtain ⟨φ, ⟨p, thin⟩, -⟩ := M.existsUnique_lift _ top N fun s => order _ _ (E.isSection s)
  exact ⟨φ, ⟨N, thin⟩, (congrArg (Ideal.map · _) (AlgHom.ext p)).trans top,
    fun h f s => (p _).trans (Side.Near.value_scale γ (E.isSection s) h nil (e.symm.trans f))⟩

@[irreducible] def val : M.X.A →ₐ[𝔊.k] T := (M.exists_val γ v).choose

theorem thin_val : M.Thin (M.val γ v) := by rw [val]; exact (M.exists_val γ v).choose_spec.1
theorem map_irr : E.P.irr.map ((M.val γ v).comp M.map.alg) = ⊤ := by rw [val]; exact (M.exists_val γ v).choose_spec.2.1

variable {v} {x : S.Near R} {a : R →ₐ[𝔊.k] T} (nil : ∀ r ∈ x.J, IsNilpotent (a r))

include nil in
theorem val_scale {χ} (e : v.eval = Variety.scale (a.comp (S.coords x.m)) χ) (s : E.P.Form) :
    M.val γ v (M.map.ring s.val) = χ (S.turn (E.weight s.deg)) * a (E.eval (x.family 𝔖 γ) s.val) := by
  rw [val]; exact (M.exists_val γ v).choose_spec.2.2 nil e s

include nil in
theorem val_map (e : v.eval = a.comp (S.coords x.m)) (s : E.P.Form) : M.val γ v (M.map.ring s.val) = a (E.eval (x.family 𝔖 γ) s.val) :=
  (M.val_scale γ nil (e.trans (scale_one _).symm) s).trans (one_mul _)

theorem val_point {v : S.F.cone.Near 𝔊.k} {x : S.Near 𝔊.k} (e : v.eval = S.coords x.m) : M.val γ v = (M.germ (x.path 𝔖 γ)).coords.eval :=
  (M.thin_val γ v).ext ⟨1, fun _ h => MvPowerSeries.one_le_order_iff_constCoeff_eq_zero.1 (h _)⟩ (M.map_irr γ v) fun s =>
    (M.val_map γ (a := .id _ _) (fun r m => ⟨1, (pow_one _).trans ((x.family 𝔖 γ).le_ker (.id _ _) m)⟩) e s).trans <| .symm <|
      (congrArg _ (M.germ_map ..)).trans ((E.constantCoeff_eval ..).trans (E.eval_at ..))

theorem exists_point (v : S.F.cone.Near 𝔊.k) : ∃ x : S.Near 𝔊.k, v.eval = S.coords x.m :=
  have ⟨_, _, x, J, e⟩ := S.exists_cover v
  ⟨⟨_, ⊥, Ideal.isRadical_bot, fun _ m => (map_value ..).symm.trans (Hull.mem_J.1 (J.le (x.core m))).eq_zero⟩, e.trans (S.comp_coords ..)⟩

variable (S) in
def natural : Cut.Natural M.X S.F.cone where
  deg := S.turn.comp M.weight
  val := M.val γ
  map f u v e := (M.thin_val γ v).ext ((M.thin_val γ u).imp fun _ h s o => by simp [h s o]) (M.map_irr γ v) fun s => by
    obtain ⟨_, π, x, J, p⟩ := S.exists_cover u
    have nil (r) (m : r ∈ x.J) := Hull.mem_J.1 (J.le m)
    exact (M.val_map γ (a := f.comp (Hull.proj π)) (fun r m => (nil r m).map f) (by rw [e, p]; rfl) s).trans (congrArg f (M.val_map γ nil p s).symm)
  scale u v χ e := (M.thin_val γ v).ext ((M.thin_val γ u).imp fun _ h s o => by simp [Variety.scale_apply _ _ s.mem, h s o]) (M.map_irr γ v) fun s => by
    obtain ⟨_, π, x, J, p⟩ := S.exists_cover u
    have nil (r) (m : r ∈ x.J) := Hull.mem_J.1 (J.le m)
    rw [Variety.scale_apply _ _ (M.map.map_mem s.mem), M.val_scale γ nil (p ▸ e), M.val_map γ nil p, ← M.weight_deg]; rfl
  relevant v := have ⟨_, e⟩ := exists_point v; M.val_point γ e ▸ (M.germ _).coords.relevant
  injective u v χ e := by
    obtain ⟨⟨x, p⟩, y, q⟩ := And.intro (exists_point u) (exists_point v)
    rw [M.val_point γ p, M.val_point γ q] at e
    obtain ⟨δ, m, moves⟩ := M.pt_eq.1 (Variety.Coords.pt_eq_iff.2 ⟨χ, fun _ a h => congr($e a).trans (Variety.scale_apply _ _ h)⟩).symm
    simpa only [p, q, S.coords_eq_iff] using! S.exists_rescale ⟨one_mem _, by simpa using (x.lies 𝔖 γ).core⟩ ⟨one_mem _, by simpa using (y.lies 𝔖 γ).core⟩
      (((x.lies 𝔖 γ).moves_iff (y.lies 𝔖 γ) m).1 moves).2
  immersion v h s := by
    obtain ⟨_, π, x, J, p⟩ := S.exists_cover v
    have nil (r) (m : r ∈ x.J) := Hull.mem_J.1 (J.le m)
    obtain ⟨χ, m, same⟩ := x.immersion E γ (Hull.proj π) (fun c ne => isUnit_of_complete (Hull.J π) (by
        rw [Ideal.Quotient.eq.2 (Hull.mem_J.2 (TrivSqZeroExt.isNilpotent_iff_isNilpotent_fst.2 (by simp [TrivSqZeroExt.algebraMap_eq_inl])) :
          c - algebraMap _ _ (Hull.proj π c).fst ∈ _)]
        exact (ne.isUnit.map _).map _))
      (fun r m => (TrivSqZeroExt.isNilpotent_iff_isNilpotent_fst.1 (nil r m)).eq_zero) fun s => M.val_map γ nil p s ▸ h (M.map.form s)
    rw [p, S.comp_coords, S.coords_eq_iff.2 same, Variety.scale_apply _ _ s.mem, ← S.comp_coords, TrivSqZeroExt.fst_mul]
    exact fun e => mul_eq_zero_of_right _ (TrivSqZeroExt.ext ((TrivSqZeroExt.isUnit_iff_isUnit_fst.1 (χ.val_isUnit s.deg)).mul_right_eq_zero.1 e) rfl)
  dim_eq := M.dim_eq.trans (.trans (by have := S.lengths; omega) S.F.dim_eq.symm)

end Embedding.Moduli
end ArthurParameters.Carrier
