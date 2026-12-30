import Gln.GaussianModel.ArthurParameters.AmbientVariety.Display.Defs
import Gln.GaussianModel.ArthurParameters.AmbientVariety.Display.CanonicalBundle
import Gln.GaussianModel.Ramanujan.Lattice.Defs

noncomputable section
namespace ArthurParameters.Ambient.Setup

open RamanujanBound Legs
open RamanujanBound.Witt Matrix
open scoped MatrixGroups
variable {𝔖 : Setup} {S S' : Type} [CommRing S] [Algebra 𝔖.k S] [CommRing S'] [Algebra 𝔖.k S']

theorem σL_eq : 𝔖.σL = 𝔖.F.σK 𝔖.k := rfl

variable (𝔖) in
theorem card_bounds : 0 < 𝔖.T.card ∧ 𝔖.T.card < 𝔖.N := by
  obtain ⟨v⟩ : Nonempty 𝔖.Dir := Fintype.card_pos_iff.1 (by have := 𝔖.two_le; rw [𝔖.card_dir]; omega)
  obtain ⟨i, j⟩ : 𝔖.Cell := v.elim id id
  exact ⟨Finset.card_pos.2 ⟨_, j.2⟩, by simpa using Finset.card_lt_univ_of_notMem i.2⟩

theorem exists_integral (γ : Matrix (Fin 𝔖.N) (Fin 𝔖.N) 𝔖.F.K) :
    ∃ (n : ℕ) (G : Matrix (Fin 𝔖.N) (Fin 𝔖.N) 𝔖.F.O), G.map (algebraMap _ 𝔖.L) = 𝔖.ϖL ^ n • γ.map (𝔖.F.ofK 𝔖.k) := by
  obtain ⟨b, h⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors 𝔖.F.O) fun i : (Fin 𝔖.N) × (Fin 𝔖.N) => γ i.1 i.2
  choose G e using h
  obtain ⟨n, u, k⟩ := IsDiscreteValuationRing.associated_pow_irreducible (nonZeroDivisors.coe_ne_zero b) (irreducible_unif 𝔖.F.O)
  have c (a : 𝔖.F.O) : algebraMap _ 𝔖.L a = 𝔖.F.ofK 𝔖.k (algebraMap _ _ a) := (𝔖.F.ofK_algebraMap _ a).symm
  refine ⟨n, .of fun i j => u * G (i, j), ?_⟩
  ext i j
  rw [ϖL, ← map_pow, ← k]
  simp only [map_apply, of_apply, c, map_mul, e, Matrix.smul_apply, smul_eq_mul, Algebra.smul_def (b : 𝔖.F.O)]; ring

namespace Display

instance : SMul SL(𝔖.N, 𝔖.F.K) (𝔖.Display S) where
  smul γ x :=
    { __ := x
      g s := γ.1.map (𝔖.F.ofK 𝔖.k) * x.g s
      eq s := by rw [Matrix.map_mul, ← mul_smul_comm, x.eq]; simp [Function.comp_def, σL_eq, Local.σK_ofK, mul_assoc]
      det_g s := by rw [det_mul, ← RingHom.mapMatrix_apply, ← RingHom.map_det, γ.2, map_one, one_mul]; exact x.det_g s
      regular := by
        obtain ⟨n, G, e⟩ := x.regular
        obtain ⟨l, A, k⟩ := exists_integral γ.1
        refine ⟨l + n, A.map (algebraMap _ _) * G, fun s => ?_⟩
        rw [Matrix.map_mul, e, pow_add, ← smul_mul_smul_comm, ← k]; simp [Function.comp_def] }

variable (γ : SL(𝔖.N, 𝔖.F.K)) (x : 𝔖.Display S)

@[simp] theorem sl_U : (γ • x).U = x.U := rfl
@[simp] theorem sl_V : (γ • x).V = x.V := rfl
theorem sl_g (s) : (γ • x).g s = γ.1.map (𝔖.F.ofK 𝔖.k) * x.g s := rfl
@[simp] theorem map_sl (a : S →ₐ[𝔖.k] S') : (γ • x).map a = γ • x.map a := rfl
@[simp] theorem shift_sl (v n) : (γ • x).shift v n = γ • x.shift v n := rfl

instance : MulAction SL(𝔖.N, 𝔖.F.K) (𝔖.Display S) where
  one_smul x := Display.ext (sl_U ..) (sl_V ..) (funext fun s => by rw [sl_g]; simp)
  mul_smul γ δ x := Display.ext (by rw [sl_U, sl_U, sl_U]) (by rw [sl_V, sl_V, sl_V])
    (funext fun s => by rw [sl_g, sl_g, sl_g, Matrix.SpecialLinearGroup.coe_mul, Matrix.map_mul, mul_assoc])

instance : SMulCommClass SL(𝔖.N, 𝔖.F.K) (𝔖.Gauge S) (𝔖.Display S) := ⟨fun _ _ _ => Display.ext rfl rfl (funext fun _ => (mul_assoc ..).symm)⟩

theorem smul_sl (h : 𝔖.Gauge S) : h • γ • x = γ • h • x := (smul_comm ..).symm

end Display

namespace Gauge

open Legs.Gauge

theorem det_tangent_mul_char (h : 𝔖.Gauge S) : (tangent h).det * char h = 1 := Units.mul_inv ((detMonoidHom.comp tangent).toHomUnits h)

theorem char_map_zpow (a : S →ₐ[𝔖.k] S') (h : 𝔖.Gauge S) (n : ℤ) : (char (map a h) ^ n).1 = a (char h ^ n).1 := by rw [char_map, ← map_zpow]; rfl

theorem char_surjective : Function.Surjective (char : 𝔖.Gauge 𝔖.k →* _) := fun c => by
  obtain ⟨l, h⟩ := Nat.exists_eq_add_of_lt 𝔖.card_bounds.2
  have pos := Nat.mul_pos 𝔖.card_bounds.1 l.succ_pos
  obtain ⟨t, e⟩ := IsAlgClosed.exists_pow_nat_eq c.1 pos
  obtain ⟨t, rfl⟩ := (ne_zero_pow pos.ne' (e ▸ c.ne_zero)).isUnit
  let D : 𝔖.k →* ParahoricSubring (𝔖.ι₀ 𝔖.k) 𝔖.Tᶜ :=
    { toFun t := ⟨diagonal fun i => if i ∈ 𝔖.T then teich _ t else 1, fun i a j b => by simp [ne_of_mem_of_not_mem a b]⟩
      map_one' := Subtype.ext (by simp)
      map_mul' a b := Subtype.ext (by rw [Subring.coe_mul]; simp +contextual) }
  have a : inner₀ (t.map D, 1) = diagonal fun _ => t.1 := by ext i j; simp [inner₀_apply, lin₀, D, diagonal_apply, apply_ite res]
  have b : (volume (lin₀ (t.map D, 1))).1 = t.1 ^ 𝔖.T.card := by simp [coe_volume, lin₀, D, apply_ite res]
  refine ⟨(t.map D, 1), Units.ext ?_⟩
  have o : lin₁ (t.map D, 1) = 1 := rfl
  simp [char_eq, coe_hodge₀, a, b, o, coe_hodge₁, inner₁, ← e]
  generalize 𝔖.T.card = j at h; rw [h]; field_simp; ring

end Gauge
end ArthurParameters.Ambient.Setup
