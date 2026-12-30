import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowersAndLogarithmicForms.ProjectiveLine.Places
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeights.SemilinearTower.Statement

namespace AbsoluteGrothendieck.CurveHodgeTateWeights.Lc
open AbsoluteGrothendieck.L0 AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch AbsoluteGrothendieck.CrossedProductTowers.LN
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem kummer_root_coordinate_fixed {D : Set (Option (Qb p))} (hi : none ∈ D) {a : Qb p} (ha : some a ∈ D)
    {k : ℕ} {r : RatFuncAlgClosure p} (hr : r ^ p ^ k = un p (some a)) {γ : RatFuncAbsGaloisGroup p} (hγ : FixesMaxProPUnramifiedOutside₂ p D γ) : γ r = r := by
  have hp : p.Prime := Fact.out
  have hN : 0 < p ^ k := pow_pos hp.pos k
  have hr0 : r ≠ 0 := by
    rintro rfl
    rw [zero_pow hN.ne'] at hr
    exact un_ne_zero₂ p _ hr.symm
  have hz : ∀ g : RatFuncAbsGaloisGroup p, (g r / r) ^ p ^ k = 1 := fun g => by
    rw [div_pow, ← map_pow, hr, galois_apply_un, div_self (un_ne_zero₂ p _)]
  have hne : ∀ g : RatFuncAbsGaloisGroup p, g r / r ≠ 0 := fun g => div_ne_zero ((map_ne_zero_iff _ g.injective).2 hr0) hr0
  have hfix : ∀ g g' : RatFuncAbsGaloisGroup p, g (g' r / r) = g' r / r := fun g g' => by
    obtain ⟨ζ, -, h⟩ := exists_root_of_unity_eq_algebraMap p hN (hz g')
    rw [h, algebraMap_eq_const, galois_fixes_const₂]
  let χ : RatFuncAbsGaloisGroup p →* (RatFuncAlgClosure p)ˣ :=
    { toFun := fun g => Units.mk0 _ (hne g)
      map_one' := by ext; simp [hr0]
      map_mul' := fun g g' => by
        ext
        show g (g' r) / r = g r / r * (g' r / r)
        rw [← hfix g g', map_div₀]
        have : g r ≠ 0 := (map_ne_zero_iff _ g.injective).2 hr0
        field_simp }
  have hk : ∀ g, g ∈ χ.ker ↔ g r = r := fun g => by
    rw [MonoidHom.mem_ker, Units.ext_iff]
    exact div_eq_one_iff_eq hr0
  rw [← hk]
  refine hγ χ.ker inferInstance ?_ ?_ ?_
  · have : (χ.ker : Set (RatFuncAbsGaloisGroup p)) = {σ : RatFuncAbsGaloisGroup p | σ r = r} := Set.ext hk
    rw [this]
    exact open_eval (F := RatFunc (Qb p)) r fun w => w = r
  · haveI : NeZero (p ^ k) := ⟨hN.ne'⟩
    have hle : χ.range ≤ rootsOfUnity (p ^ k) (RatFuncAlgClosure p) := by
      rintro _ ⟨g, rfl⟩
      rw [mem_rootsOfUnity, Units.ext_iff]
      exact hz g
    haveI : Finite χ.range := Finite.of_injective _ (Subgroup.inclusion_injective hle)
    have hP : IsPGroup p χ.range := fun u => ⟨k, Subtype.ext (hle u.2)⟩
    rw [Subgroup.index_ker]
    exact IsPGroup.iff_card.1 hP
  · intro d hd O hO δ hδ
    rw [hk]
    have hf : δ (r ^ p ^ k) = r ^ p ^ k := by rw [hr, galois_apply_un]
    cases d with
    | none => exact absurd hi hd
    | some b =>
      have hb0 : b - a ≠ 0 := sub_ne_zero.2 fun h => hd (h ▸ ha)
      refine root_fixed_of_stabilizes_place p hO.1 hδ hN hb0 ?_ hf
      rw [hr, ← algebraMap_eq_const, RingHom.map_sub, algebraMap_eq_const, algebraMap_eq_const]
      have : un p (some a) - (cst p b - cst p a) = un p (some b) := by
        show tt p - cst p a - _ = tt p - cst p b
        ring
      rw [this]
      exact hO.2

def coordinateRootSystem (a : Qb p) : ℕ → RatFuncAlgClosure p
  | 0 => un p (some a)
  | k + 1 => Classical.choose (IsAlgClosed.exists_pow_nat_eq (coordinateRootSystem a k) (Fact.out : p.Prime).pos)

theorem coordinateRootSystem_succ (a : Qb p) (k : ℕ) : coordinateRootSystem a (k + 1) ^ p = coordinateRootSystem a k :=
  Classical.choose_spec (IsAlgClosed.exists_pow_nat_eq (coordinateRootSystem a k) (Fact.out : p.Prime).pos)

theorem coordinateRootSystem_pow (a : Qb p) (k : ℕ) : coordinateRootSystem a k ^ p ^ k = un p (some a) := by
  induction k with
  | zero => simp [coordinateRootSystem]
  | succ k ih => rw [pow_succ', pow_mul, coordinateRootSystem_succ, ih]

theorem kummer_exists_compatible_roots_x_sub {X : R.Ctx p} {A : R.Arith X} (T : R.Pre A) (j : T.KK →ₐ[RatFunc (Qb p)] RatFuncAlgClosure p)
    (π : RatFuncAbsGaloisGroup p →* X.F) {n : ℕ} (d : Fin n → Option (Qb p)) (hπ : ∀ γ : RatFuncAbsGaloisGroup p, π γ = 1 ↔ FixesMaxProPUnramifiedOutside₂ p (Set.range d) γ)
    (hR : ∀ z : RatFuncAlgClosure p, z ∈ Set.range j ↔ ∀ γ : RatFuncAbsGaloisGroup p, π γ = 1 → γ z = z)
    (hi : none ∈ Set.range d) (a : Qb p) (ha : some a ∈ Set.range d) :
    ∃ r : ℕ → T.KK, r 0 = T.x - algebraMap (Qb p) T.KK a ∧ ∀ k, r (k + 1) ^ p = r k := by
  have hin : ∀ k, coordinateRootSystem a k ∈ Set.range j := fun k =>
    (hR _).2 fun γ hγ => kummer_root_coordinate_fixed hi ha (coordinateRootSystem_pow a k) ((hπ γ).1 hγ)
  choose r hr using hin
  have hj : Function.Injective j := j.toRingHom.injective
  have h0 : j (T.x - algebraMap (Qb p) T.KK a) = un p (some a) := by
    rw [map_sub, IsScalarTower.algebraMap_apply (Qb p) (RatFunc (Qb p)) T.KK, j.commutes,
      ← IsScalarTower.algebraMap_apply (Qb p) (RatFunc (Qb p)) (RatFuncAlgClosure p), algebraMap_eq_const]
    show j (algebraMap (RatFunc (Qb p)) T.KK RatFunc.X) - cst p a = tt p - cst p a
    rw [j.commutes]
    rfl
  refine ⟨fun k => if k = 0 then T.x - algebraMap (Qb p) T.KK a else r k, rfl, fun k => ?_⟩
  apply hj
  simp only [Nat.succ_ne_zero, if_false, map_pow]
  rw [hr, coordinateRootSystem_succ]
  split_ifs with hk
  · subst hk
    rw [h0]
    rfl
  · exact (hr k).symm

end
end AbsoluteGrothendieck.CurveHodgeTateWeights.Lc
