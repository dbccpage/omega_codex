import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Crystalline.Jets.SatakeCharacters
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Crystalline.Jets.Unipotent
noncomputable section
namespace ArtinSoluble.L.Crys.CrystallineJets
open Multivectors.Par Polynomial
variable {p : ℕ} [hp : Fact p.Prime] {D : Setting p} {A₀ A : Type} [CommRing A₀] [Algebra (PadicAlgCl p) A₀] {L : LimitField p} {g : 𝔾 p}

structure Vert (S : D.Seed) (r : A₀ →ₐ[PadicAlgCl p] PadicAlgCl p) extends Deg D.B where
  U : Place p → ZMod p → Unip r
  U_smul : ∀ w ∈ pPlaces p, ∀ a ∈ D.K, ∀ j, U (a • w) (D.act a j) = U w j

theorem val_smul_zpow {k : Type} [CommRing k] [Algebra k A₀] (a : kˣ) (x : A₀ˣ) (n : ℤ) : ((a • x) ^ n).1 = (a ^ n).1 • (x ^ n).1 := by
  rw [show a • x = Units.map (algebraMap k A₀).toMonoidHom a * x from Units.ext (Algebra.smul_def _ _), mul_zpow, ← map_zpow, Algebra.smul_def]; rfl

namespace Vert
variable {S : D.Seed} {r : A₀ →ₐ[PadicAlgCl p] PadicAlgCl p} (V : Vert S r)

def α (g : 𝔾 p) (j : ZMod p) (K : PField p) [FiniteDimensional ℚ_[p] K] : A₀ˣ :=
  Units.mk0 _ (sat_ne S g j (ϖ K)) • (V.U (D.B.place g) j).e (.ofAdd (unif K).f)

theorem coe_α (g j) (K : PField p) [FiniteDimensional ℚ_[p] K] : V.α g j K = sat S g j (ϖ K) • ((V.U (D.B.place g) j).e (.ofAdd (unif K).f)).1 := rfl

theorem α_res (hg : g ∈ D.B.E₀) (le : L ≤ D.K) (j) :
    (V.α g j (D.B.fld L g)).1 = (V.α g j (D.B.fld D.K g)).1 ^ ((unif (D.B.fld L g)).f / (unif (D.B.fld D.K g)).f) := by
  obtain ⟨e, h, k⟩ := sat_res S hg le
  rw [coe_α, coe_α, h, k, Nat.mul_div_cancel_left _ (unif _).f_pos, _root_.smul_pow, Nat.cast_mul, ← nsmul_eq_mul', ofAdd_nsmul, map_pow, Units.val_pow_eq_pow_val]

theorem α_generic [IsLocalRing A₀] (hg : g ∈ D.B.E₀) (le : L ≤ D.K) {i j} (ne : i ≠ j) (n : ℤ) :
    IsUnit ((V.α g i (D.B.fld L g)).1 - (p : PadicAlgCl p) ^ n • (V.α g j (D.B.fld L g)).1) := (unit_iff r).2 fun h =>
  ne (sat_generic S hg le (n := n) (by simpa only [coe_α, map_sub, map_smul, Unip.red, smul_eq_mul, mul_one, sub_eq_zero] using h))

theorem of_euler [IsLocalRing A₀] [Module.Finite (PadicAlgCl p) A₀] (Q : 𝔾 p → A₀[X]) (inv : ∀ g s, ∀ a ∈ D.K, Q (D.B.dec₀ s * g * a) = Q g)
    (red : ∀ g ∈ D.B.E₀, (Q g).map r = ∏ j, (1 - C (sat S g j (ϖ (D.B.fld D.K g))) * X)) (deg : ∀ g, (Q g).coeff 0 = 1 ∧ (Q g).natDegree ≤ p) :
    ∃ V : Vert S r, ∀ g ∈ D.B.E₀, Q g = ∏ j, (1 - C (V.α g j (D.B.fld D.K g)).1 * X) := by
  choose! e m pl using fun w => D.B.exists_place (w := w)
  obtain ⟨U, hU⟩ : ∃ U : _ → _ → _, ∀ g j, U g j = hensel r (Q g) (sat S g j (ϖ (D.B.fld D.K g))) (unif (D.B.fld D.K g)).f := ⟨_, fun _ _ => rfl⟩
  have key {g a} (hg : g ∈ D.B.E₀) (ha : a ∈ D.K) (j) : U (e (a • D.B.place g)) (D.act a j) = U g j := by
    have w := (Place.smul_mem_pPlaces (g := a)).2 (D.B.place_mem g)
    obtain ⟨f, k⟩ := sat_conj S hg (m _ w) ha (pl _ w)
    obtain ⟨s, x, h, q⟩ := D.B.pr_eq_iff_exists_mul.1 (D.B.pr_eq_iff_place_mem_prime.2 ⟨a, ha, (pl _ w).symm⟩)
    rw [hU, hU, f, k, q, inv _ _ _ h]
  refine ⟨⟨Classical.arbitrary _, fun w => U (e w), fun w h a ha j => by rw [← key (m w h) ha j, pl w h]⟩, fun g hg => ?_⟩
  have k := key hg (one_mem _)
  simp only [one_smul, D.act_one] at k
  simp only [coe_α, k]
  simp only [hU]
  exact hensel_spec r (fun j => sat_ne S g j _) (fun i j h => sat_generic S hg le_rfl (n := 0) (by rwa [zpow_zero, one_mul])) (red g hg) (deg g).1
    ((deg g).2.trans (ZMod.card p).ge) (Nat.cast_ne_zero.2 (unif _).f_pos.ne')

variable [NormedCommRing A] [NormedAlgebra (PadicAlgCl p) A] (i : A₀ →ₐ[PadicAlgCl p] A)

def ψ (w : Place p) (j : ZMod p) (x : 𝔾 p) : Aˣ := S.ψ j x • Units.map (i : A₀ →* A) ((V.U w j).e (.ofAdd (algebraMap ℚ_[p] _ (V.d w x))))

theorem coe_ψ (w j x) : V.ψ i w j x = (S.ψ j x).1 • i ((V.U w j).e (.ofAdd (algebraMap ℚ_[p] _ (V.d w x)))) := rfl

theorem ψ_mem (w j x) : (V.ψ i w j x).1 ∈ i.range := i.range.smul_mem (i.mem_range_self _) _

theorem vertexCharacter_artin (hg : g ∈ D.B.E₀) (le : L ≤ D.K) (j) (u : (D.B.fld L g)ˣ) : V.ψ i (D.B.place g) j (D.B.dec g (ArtinSoluble.L.art _ u)) =
    (∏ σ : Emb p (D.B.fld L g), σ u ^ S.w (D.B.place g) j (side σ)) • i (unr _ (V.α g j (D.B.fld L g)) u) := by
  rw [coe_ψ, V.art, unr_apply, α, val_smul_zpow, Units.val_zpow_eq_zpow_val, Units.val_mk0, ← sat_zpow S hg le, map_smul i, smul_smul,
    sat, mul_div_cancel₀ _ (div_ne_zero_iff.1 (sat_ne S g j u)).2, ← map_zpow, ← ofAdd_zsmul, zsmul_eq_mul, zsmul_eq_mul, PadicInt.coe_mul, map_mul,
    PadicInt.coe_intCast, PadicInt.coe_natCast, map_intCast, map_natCast]

theorem ψ_algebraic [Module.Finite (PadicAlgCl p) A₀] [Algebra ℚ_[p] A] [IsScalarTower ℚ_[p] (PadicAlgCl p) A] (E : PField p) [FiniteDimensional ℚ_[p] E]
    (h : ∀ j x, (S.ψ j x).1 ∈ E) (w j) : ∃ B : Subalgebra ℚ_[p] A, Module.Finite ℚ_[p] B ∧ ∀ x, (V.ψ i w j x).1 ∈ B := by
  obtain ⟨P, e⟩ := (V.U w j).poly
  let f := (IsScalarTower.toAlgHom ℚ_[p] _ A).comp E.val
  have : Module.Finite ℚ_[p] f.range := .range f.toLinearMap
  have := Algebra.finite_adjoin_of_finite_of_isIntegral (R := ℚ_[p]) (P.support.finite_toSet.image fun n => i (P.coeff n))
    (Set.forall_mem_image.2 fun _ _ => isIntegral_trans _ ((IsIntegral.of_finite (PadicAlgCl p) _).map i))
  refine ⟨f.range ⊔ Algebra.adjoin _ ((fun n => i (P.coeff n)) '' P.support), Subalgebra.finite_sup _ _, fun x => ?_⟩
  rw [coe_ψ, e, Algebra.smul_def, eval_eq_sum, sum_def, map_sum]
  refine Algebra.mul_mem_sup ⟨⟨_, h j x⟩, rfl⟩ (sum_mem fun n m => ?_)
  rw [map_mul, map_pow, i.commutes, toAdd_ofAdd, ← IsScalarTower.algebraMap_apply]
  exact mul_mem (Algebra.subset_adjoin ⟨n, m, rfl⟩) (pow_mem (Subalgebra.algebraMap_mem ..) _)

variable (w : Place p) (hw : w ∈ pPlaces p) (j : ZMod p)
include hw

theorem ψ_mul (x) (hx : x ∈ w.D ⊓ D.K) (y) (hy : y ∈ w.D ⊓ D.K) : V.ψ i w j (x * y) = V.ψ i w j x * V.ψ i w j y := by
  simp only [Units.ext_iff, Units.val_mul, coe_ψ, S.ψ_mul j x (D.K_le_kF hx.2) y (D.K_le_kF hy.2), D.act_K1 (D.K1_split w hw ⟨hy.1, D.K_le_F hy.2⟩), V.mul w hw x hx.1 y hy.1, PadicInt.coe_add, map_add, ofAdd_add,
    map_mul, smul_mul_smul_comm]

theorem ψ_smul (x) (hx : x ∈ w.D ⊓ D.K) (a) (ha : a ∈ D.K) : V.ψ i (a • w) (D.act a j) (a * x * a⁻¹) = V.ψ i w j x := by
  rw [ψ, ψ, ψ_conj S ha (D.K1_split w hw ⟨hx.1, D.K_le_F hx.2⟩), V.U_smul w hw a ha, V.smul w hw x hx.1]

theorem ψ_inertia (x) (hx : x ∈ w.I ⊓ D.K) : V.ψ i w j x = algebraMap (PadicAlgCl p) A (S.ψ j x) := by
  simp [coe_ψ, V.inertia w hw x hx.1, Algebra.smul_def]

theorem ψ_cont : ContinuousOn (V.ψ i w j) (w.D ⊓ D.K : Subgroup _) := by
  obtain ⟨P, e⟩ := (V.U w j).poly
  refine continuousOn_iff_continuous_restrict.2 (.of_coeHom_comp (f := .mk' (fun x : (w.D ⊓ D.K : Subgroup _) => V.ψ i w j x) fun x y => V.ψ_mul i w hw j x x.2 y y.2) ?_)
  change Continuous fun x : (w.D ⊓ D.K : Subgroup _) => (V.ψ i w j x).1
  have k (t) : i (P.eval t) = (P.map i.toRingHom).eval (i t) := (P.eval_map_apply i.toRingHom t).symm
  simp only [coe_ψ, e, k, i.commutes, toAdd_ofAdd]
  exact (Units.continuous_val.comp ((S.cont j).comp_continuous continuous_subtype_val fun x => D.K_le_kF x.2.2)).smul ((Polynomial.continuous _).comp
    ((continuous_algebraMap _ _).comp ((continuous_algebraMap _ _).comp (continuous_subtype_val.comp ((V.cont w hw).comp_continuous continuous_subtype_val (·.2.1))))))

end Vert
end ArtinSoluble.L.Crys.CrystallineJets
