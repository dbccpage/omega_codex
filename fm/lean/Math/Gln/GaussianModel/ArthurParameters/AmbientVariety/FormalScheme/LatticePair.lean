import Gln.GaussianModel.ArthurParameters.AmbientVariety.FormalScheme.HasseRegularity
import Gln.GaussianModel.ArthurParameters.AmbientVariety.HasseInvariants.RationalLattice

noncomputable section

namespace ArthurParameters.Ambient.Setup.Display

open RamanujanBound RamanujanBound.Witt Matrix Legs Legs.Gauge
open scoped MatrixGroups

variable {𝔖 : Setup} (x : 𝔖.Display 𝔖.k) (h : 𝔖.Gauge 𝔖.k) (γ : SL(𝔖.N, 𝔖.F.K))

def basis : GL (Fin 𝔖.N) 𝔖.L := .mk'' (x.g (.id _ _)) (let ⟨_, u, e⟩ := x.det_g (.id _ _); e ▸ u.map _)

def top : GL (Fin 𝔖.N) 𝔖.L := x.basis * 𝔖.toL x.V * 𝔖.drop⁻¹

@[simp] theorem coe_basis : x.basis.1 = x.g (.id _ _) := rfl
theorem σ_basis : 𝔖.σGL x.basis = x.top * 𝔖.toL (𝔖.twist x.U) * 𝔖.drop := slope_eq_iff.1 (x.eq _)
theorem top_d : (x.top * 𝔖.drop) • 𝔖.std = x.basis • 𝔖.std := by simp [top, mul_smul]
theorem basis_smul : (h • x).basis = x.basis * 𝔖.toL (lin₀ h⁻¹) := Units.ext rfl
theorem top_smul : (h • x).top = x.top * 𝔖.toL (𝔖.twist (lin₁ h⁻¹)) := by simp [top, basis_smul, smul_V, toL_Φ₁, mul_assoc]
theorem basis_sl : (γ • x).basis = 𝔖.F.extendGL 𝔖.k γ.toGL * x.basis := Units.ext rfl
theorem top_sl : (γ • x).top = 𝔖.F.extendGL 𝔖.k γ.toGL * x.top := by simp only [top, basis_sl, sl_V, mul_assoc]

variable {x} in
theorem ext_top {y : 𝔖.Display 𝔖.k} (b : x.basis = y.basis) (t : x.top = y.top) : x = y := by
  have e := x.σ_basis
  rw [b, y.σ_basis, t] at e
  exact Display.ext (twist_bijective.1 (toL_injective (by simpa using e.symm))) (toL_injective (by simpa [top, b] using t))
    (funext fun s => Subsingleton.elim (.id _ _) s ▸ congr(($b).1))

theorem adapted : Adapted 𝔖.T (x.basis • 𝔖.std) (x.top • 𝔖.std) x.top := ⟨rfl, x.top_d⟩
theorem fits : 𝔖.Fits x.window x.top (x.top * 𝔖.toL (𝔖.twist x.U)) := ⟨rfl, by rw [← σ_basis]; congr 1; simp [top]⟩

variable {x} in
theorem ext_window {y : 𝔖.Display 𝔖.k} (w : x.window = y.window) (t : x.top = y.top) : x = y :=
  ext_top (by simpa [top, show x.V = y.V from congr(($w).V)] using t) t

theorem between : ∃ B : Lat 𝔖.F.O 𝔖.F.K 𝔖.N, (B.scale 1).extend 𝔖.k ≤ x.basis • 𝔖.std ∧ x.top • 𝔖.std ≤ B.extend 𝔖.k := by
  have c : (jump 𝔖.Tᶜ).1 = (wt (𝔖.ι₀ 𝔖.k) 𝔖.Tᶜ).map (𝔖.val (.id ..)) := by
    simp [coe_jump, wt, apply_ite (algebraMap _ 𝔖.L), apply_ite (𝔖.val _)]; intros; rfl
  have s : 𝔖.σGL (jump 𝔖.Tᶜ) = jump 𝔖.Tᶜ := by ext; simp [c, ← val_σ, wt, diagonal_apply, apply_ite σ]
  have u : 𝔖.drop * jump 𝔖.Tᶜ = jump .univ := by rw [drop, jump, jump, ← map_mul, jump]; congr 1; ext1 i; by_cases z : i ∈ 𝔖.T <;> simp [z]
  obtain ⟨A, a, b⟩ := x.exists_rational (g' := x.basis * jump 𝔖.Tᶜ) x.coe_basis (congrArg (x.basis.1 * ·) c)
  replace a : Lat.frob _ ≤ _ := ((Lat.map_le_map _).2 a).trans (Lat.frob_extend A).le
  rw [frob_std, map_mul, σ_basis, s, mul_assoc, u, mul_smul, jump_std] at a
  refine ⟨A.scale (-1), by simpa using b, ?_⟩
  rw [Lat.extend, Lat.map_scale, ← Lat.scale_le_iff, ← (x.fits.adapted x.adapted).1, ← Lat.smul_scale, ← Lat.diag_zero, Lat.scale_diag]
  simpa using a

@[simps] def pair : Pair 𝔖.kind where
  lower := x.basis • 𝔖.std
  upper := x.top • 𝔖.std
  isPair := have l : (x.basis • 𝔖.std).level = 0 := level_eq_zero.2 (x.det_g _)
    ⟨x.adapted.le, (x.fits.adapted x.adapted).le, l, by rw [x.adapted.level, l, zero_add, kind_T], x.between⟩
  good := ⟨_, _, _, x.adapted, x.fits, x.short (.id _ _)⟩

@[simp] theorem pair_smul : (h • x).pair = x.pair := by ext1 <;> simp only [pair, basis_smul, top_smul, mul_smul, toL_smul_std]
@[simp] theorem pair_sl : (γ • x).pair = γ • x.pair := by ext1 <;> simp only [pair, basis_sl, top_sl, mul_smul, Pair.lower_smul, Pair.upper_smul]

variable {x} in
theorem pair_eq_iff {y : 𝔖.Display 𝔖.k} : x.pair = y.pair ↔ ∃ h : 𝔖.Gauge 𝔖.k, y = h • x := by
  refine ⟨fun e => ?_, by rintro ⟨h, rfl⟩; simp⟩
  obtain ⟨h, a, b⟩ := x.fits.exists_gauge y.fits (L := x.pair.lower) (L' := x.pair.upper) x.adapted (e ▸ y.adapted)
  exact ⟨h, ext_window a (b.trans (top_smul ..).symm)⟩

@[simps pair] def mark : Marked 𝔖.kind := ⟨x.pair, _, _, x.adapted, x.fits.adapted x.adapted⟩

theorem mark_injective : Function.Injective (mark (𝔖 := 𝔖)) := fun x y e =>
  have f (x : 𝔖.Display 𝔖.k) : 𝔖.Fits x.window x.mark.x x.mark.y := x.fits
  ext_window ((f x).unique (e ▸ f y)) congr(($e).x)

theorem mark_surjective : Function.Surjective (mark (𝔖 := 𝔖)) := fun m => by
  obtain ⟨w, f⟩ := exists_fits m.left m.right
  obtain ⟨g, e⟩ : ∃ g, m.x * 𝔖.drop * (𝔖.toL w.V)⁻¹ = g := ⟨_, rfl⟩
  have l : g • 𝔖.std = m.pair.lower := by rw [← e, ← map_inv, mul_smul, toL_smul_std]; exact m.left.2
  obtain ⟨x, b, rfl⟩ : ∃ x : 𝔖.Display 𝔖.k, x.basis = g ∧ x.window = w :=
    ⟨⟨w.U, w.V, fun _ => g.1, fun s => Subsingleton.elim (.id _ _) s ▸ slope_eq_iff.2 (by rw [← e, f.frob, f.eq]; simp), fun _ => level_eq_zero.1 (by simp [l]),
      let ⟨n, G, e⟩ := exists_pole g.1; ⟨n, G, fun s => Subsingleton.elim (.id _ _) s ▸ e⟩, ((f.good_iff m.left).1 m.pair.good).map⟩, Units.ext (coe_basis _), rfl⟩
  have t : x.top = m.x := by simp [top, b, ← e]
  exact ⟨x, Marked.ext (Pair.ext (by simp [b, l]) (by simpa [t] using m.left.1)) t (by rw [f.eq, ← t]; rfl)⟩

theorem pair_surjective : Function.Surjective (pair (𝔖 := 𝔖)) := fun z => (mark_surjective z.mark).imp fun _ => congrArg Marked.pair

theorem mark_sl : (γ • x).mark = γ • x.mark := by
  ext1
  · simp
  all_goals simp only [Marked.x_smul, Marked.y_smul, mark, top_sl, sl_U, mul_assoc]

end ArthurParameters.Ambient.Setup.Display
