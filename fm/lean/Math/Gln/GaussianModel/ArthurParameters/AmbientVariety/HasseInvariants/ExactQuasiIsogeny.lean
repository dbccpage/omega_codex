import Gln.GaussianModel.ArthurParameters.AmbientVariety.HasseInvariants.ReducedFamilies
import Gln.GaussianModel.ArthurParameters.AmbientVariety.Display.Basic

noncomputable section
namespace ArthurParameters.Ambient.Hasse
open RamanujanBound Matrix Legs Setup Legs.Gauge RamanujanBound.Witt
variable {𝔖 : Setup} {R S T : Type} [CommRing R] [Algebra 𝔖.k R] [CommRing S] [Algebra 𝔖.k S] [CommRing T] [Algebra 𝔖.k T] {n : ℕ}

variable (𝔖 n R) in
@[ext] structure Exact where
  U : GL (Fin 𝔖.N) (𝔖.W₁ R)
  V : GL (Fin 𝔖.N) (𝔖.W₀ R)
  G : Matrix (Fin 𝔖.N) (Fin 𝔖.N) (𝔖.W₀ R)
  eq : ϖ (𝔖.ι₀ R) • G.map σ = G * Legs.slope U.1 V.1
  det : Associated (ϖ (𝔖.ι₀ R) ^ (n * 𝔖.N)) G.det
  short : 𝔖.Short ⟨U, V⟩

theorem map_ϖ_σ (a : R →ₐ[𝔖.k] S) (G : Matrix (Fin 𝔖.N) (Fin 𝔖.N) (𝔖.W₀ R)) :
    (ϖ (𝔖.ι₀ R) • G.map σ).map (𝔖.map₀ a) = ϖ (𝔖.ι₀ S) • (G.map (𝔖.map₀ a)).map σ := by
  ext1 i j; simp only [map_apply, Matrix.smul_apply, smul_eq_mul, map_mul, map_ϖ]; exact congrArg _ (map_σ ..)

theorem val_ϖ_σ (s : R →ₐ[𝔖.k] 𝔖.k) (G : Matrix (Fin 𝔖.N) (Fin 𝔖.N) (𝔖.W₀ R)) :
    (ϖ (𝔖.ι₀ R) • G.map σ).map (𝔖.val s) = 𝔖.ϖL • (G.map (𝔖.val s)).map 𝔖.σL := by ext1 i j; simp [val_σ]

theorem σL_smul (c : 𝔖.L) (G : Matrix (Fin 𝔖.N) (Fin 𝔖.N) 𝔖.L) : (c • G).map 𝔖.σL = 𝔖.σL c • G.map 𝔖.σL := Matrix.map_smul' _ _ _ (map_mul _)

namespace Exact
variable (x : Exact 𝔖 R n) (a : R →ₐ[𝔖.k] S)

@[simps] def map : Exact 𝔖 S n where
  U := .map (𝔖.map₁ a).toRingHom x.U
  V := .map (𝔖.map₀ a).toRingHom x.V
  G := x.G.map (𝔖.map₀ a)
  eq := by rw [← map_ϖ_σ, x.eq, Matrix.map_mul, map_slope]; rfl
  det := by simpa [AlgHom.map_det] using x.det.map (𝔖.map₀ a)
  short := x.short.map a

theorem map_map (b : S →ₐ[𝔖.k] T) : (x.map a).map b = x.map (b.comp a) := rfl

def display : 𝔖.Display R where
  U := x.U
  V := x.V
  g s := (𝔖.ϖL ^ n)⁻¹ • x.G.map (𝔖.val s)
  eq s := by rw [smul_mul_assoc, ← Matrix.map_mul, ← x.eq, val_ϖ_σ, σL_smul, smul_comm]; simp
  det_g s := by
    obtain ⟨u, e⟩ := x.det
    refine ⟨_, u.isUnit.map (𝔖.point s), ?_⟩
    rw [det_smul, ← AlgHom.mapMatrix_apply, ← AlgHom.map_det, ← e, ← val_apply]; simp [pow_mul, ϖL_ne_zero]
  regular := ⟨n, x.G, by simp [ϖL_ne_zero]⟩
  short s := x.short.map s

theorem display_map : (x.map a).display = x.display.map a := rfl

def gauge (h : 𝔖.Gauge R) : Exact 𝔖 R n where
  U := (h • x.display).U
  V := (h • x.display).V
  G := x.G * (lin₀ h⁻¹).1
  eq := by
    have := (h • x.display).slope_smul h⁻¹
    rw [Matrix.map_mul, ← smul_mul_assoc, x.eq, mul_assoc, mul_assoc, ← this, inv_smul_smul]; rfl
  det := det_mul x.G _ ▸ x.det.trans (associated_mul_unit_right _ _ (isUnits_det_units _))
  short := x.short.smul h

theorem display_gauge (h : 𝔖.Gauge R) : (x.gauge h).display = h • x.display :=
  Display.ext rfl rfl (funext fun s => by simp only [Display.smul_g, display, gauge, Matrix.map_mul, smul_mul_assoc])

theorem exists_pi {I : Type} {S : I → Type} [∀ i, CommRing (S i)] [∀ i, Algebra 𝔖.k (S i)] (x : ∀ i, Exact 𝔖 (S i) n) :
    ∃ y : Exact 𝔖 (∀ i, S i) n, ∀ i, y.map (Pi.evalAlgHom _ S i) = x i := by
  have unit {ι : 𝔖.F.𝔽 →+* ∀ i, S i} {κ : ∀ i, 𝔖.F.𝔽 →+* S i} (U : ∀ i, GL (Fin 𝔖.N) (Witt (κ i))) :
      IsUnit (Matrix.of fun a b => (⟨fun l i => (U i a b).coeff l⟩ : Witt ι)) := by
    rw [isUnit_matrix_iff, isUnit_iff_isUnit_det, Pi.isUnit_iff]
    intro i
    rw [← Pi.evalRingHom_apply S i (Matrix.det _), RingHom.map_det, ← isUnit_iff_isUnit_det]
    exact isUnit_matrix_iff.1 (U i).isUnit
  have ext {z w : 𝔖.W₀ (∀ i, S i)} (h : ∀ i, 𝔖.map₀ (Pi.evalAlgHom _ S i) z = 𝔖.map₀ (Pi.evalAlgHom _ S i) w) : z = w := by
    ext l i; exact congr($(h i).coeff l)
  choose u e using fun i => (x i).det
  have v : IsUnit (⟨fun l i => (u i).1.coeff l⟩ : 𝔖.W₀ (∀ i, S i)) := Witt.isUnit_iff.2 (Pi.isUnit_iff.2 fun i => (u i).isUnit.map res)
  refine ⟨⟨(unit fun i => (x i).U).unit, (unit fun i => (x i).V).unit, .of fun a b => ⟨fun l i => ((x i).G a b).coeff l⟩,
    Matrix.ext fun a b => ext fun i => ?_, ⟨v.unit, ext fun i => ?_⟩,
    fun j l => funext fun i => (𝔖.eqn_map (Pi.evalAlgHom _ S i) _ j).symm.trans 
      (by refine .trans (congrArg (𝔖.eqn · j) ?_) ((x i).short j l); exact Window.ext (Units.ext rfl) (Units.ext rfl))⟩,
    fun i => Exact.ext (Units.ext rfl) (Units.ext rfl) rfl⟩
  · rw [← map_apply (f := 𝔖.map₀ _), ← map_apply (f := 𝔖.map₀ _) (M := _ * _), map_ϖ_σ, Matrix.map_mul, map_slope]
    exact congr($((x i).eq) a b)
  · rw [map_mul, map_pow, map_ϖ, AlgHom.map_det]; exact e i

end Exact
end ArthurParameters.Ambient.Hasse
