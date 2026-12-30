import Gln.AutomorphicForms.GeneralLinear.NumberFields.ClassFieldTheory.WeilForms.CharacterSeparation
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.AsaiLifts.DecompositionGroups

open NumberField Filter RamanujanSelberg Topology
open GaussianFoundations.Motives (Qbar GalQ)
open GaussianFoundations.Ideles (primeClass atFin)
open Automorphic (IsChar)
open Automorphic.Curve (extend)

noncomputable section
namespace GeneralLinearForms.WeilForms
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Local GeneralLinearForms.Twisted
open QuaternionForms (WeilGroup)

namespace Loc
variable {E : Type} [Field E] [NumberField E] {p : Nat.Primes} {t : E →+* PadicAlgCl p} {v : Pl E}

def O (v : Pl E) : Subgroup (IC E) where
  carrier := (fun u => (atFin v u : IC E)) '' {u | ‖u.val‖ = 1}
  one_mem' := ⟨1, by simp, by simp⟩
  mul_mem' := by
    rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
    exact ⟨a * b, by simp_all, by simp⟩
  inv_mem' := by
    rintro _ ⟨a, ha, rfl⟩
    exact ⟨a⁻¹, by simp_all, by simp⟩
theorem isClosed_O : IsClosed (O v : Set (IC E)) := (SteinbergRankThree.isClosedEmbedding_atFin v).isClosedMap _ (isClosed_eq Units.continuous_val.norm continuous_const)

theorem units (h : PlaceOf t v) (d : ℕ) (c : IC E) : (∃ u : (v.adicCompletion E)ˣ, c = (atFin v u : IC E) ∧ ‖u.val‖ = (((p : ℕ) : ℝ) ^ d)⁻¹) ↔
    ∃ k, d = primeDegreeK v * k ∧ c / primeClass v ^ k ∈ O v := by
  have n : (GaussianFoundations.Ideles.pnorm v : ℝ) = ((p : ℕ) : ℝ) ^ primeDegreeK v := by exact_mod_cast DecompositionGroups₂.norm_eq h
  have p1 : (1 : ℝ) < (p : ℕ) := by exact_mod_cast p.2.one_lt
  constructor
  · rintro ⟨u, rfl, hu⟩
    obtain ⟨m, hm⟩ := GaussianFoundations.Ideles.exists_norm_eq_zpow u.ne_zero
    rw [hu, n, ← zpow_natCast, ← zpow_natCast, ← zpow_neg, ← zpow_mul, zpow_right_inj₀ (by positivity) p1.ne'] at hm
    obtain ⟨k, rfl⟩ : primeDegreeK v ∣ d := Int.natCast_dvd_natCast.1 (dvd_neg.1 ⟨m, hm⟩)
    obtain ⟨w, hw, e⟩ := SteinbergRankThree.exists_atFin_eq_pow (a := u) (n := k) (by rw [hu, n, pow_mul, inv_pow])
    exact ⟨k, rfl, w, hw, by simp [e, primeClass]⟩
  · rintro ⟨k, rfl, w, hw, e⟩
    obtain ⟨u, hu, this⟩ : ∃ u, atFin v u = GaussianFoundations.Ideles.primeIdele v ∧ ‖u.val‖ = (GaussianFoundations.Ideles.pnorm v : ℝ)⁻¹ := ⟨_, rfl, GaussianFoundations.Ideles.norm_uniformiser v⟩
    refine ⟨w * u ^ k, ?_, by rw [Units.val_mul, norm_mul, hw, Units.val_pow_eq_pow_val, norm_pow, this, n, one_mul, pow_mul, inv_pow]⟩
    rw [← eq_div_iff_mul_eq'.1 e]
    simp [hu, primeClass]

def dg (t : E →+* PadicAlgCl p) : CompletionLanglandsSubgroup t →* Multiplicative ℤ := MonoidHom.mk' (fun g => g.1.1.1.2) fun _ _ => rfl

theorem image (h2 : St_hecke) (M : Model) (h : PlaceOf t v) (b : CompletionLanglandsSubgroup t →ₜ* IC E) (hb : ∀ (χ : IC E →ₜ* Circle) g, (χ (b g) : ℂ) = M.fam t (heckeCharacterSystem χ) g) (d : ℕ) (c : IC E) :
    (∃ g : CompletionLanglandsSubgroup t, WeilGroup.deg g.1.1 = d ∧ b g = c) ↔ ∃ k, d = primeDegreeK v * k ∧ c / primeClass v ^ k ∈ O v := by
  have f := liftingCondition M
  obtain ⟨dv, g₁, m₁, d₁⟩ := (((f.named E).2 p t).2 v h).1
  lift g₁ to CompletionLanglandsSubgroup t using m₁
  have pw (k : ℕ) : WeilGroup.deg (g₁ ^ k).1.1 = primeDegreeK v * k := by
    rw [← d₁, mul_comm]
    exact (congrArg Multiplicative.toAdd (map_pow (dg t) g₁ k)).trans (by rw [toAdd_pow, nsmul_eq_mul]; rfl)
  have A (g : CompletionLanglandsSubgroup t) (k : ℕ) (hg : WeilGroup.deg g.1.1 = primeDegreeK v * k) : b g / primeClass v ^ k ∈ O v := CharacterSeparation₂.mem h2 isClosed_O fun χ a => by
    obtain ⟨Y, hY, s⟩ := ((h2.2 E).2 χ).2.1
    have := f.good E Y _ hY p t v _ h (s v fun x hx => a _ ⟨x, hx, rfl⟩) g g.2 k hg
    rw [map_div, div_eq_one, map_pow]
    exact Circle.ext (by rw [hb, this]; simp [FunctorialLifts₂.ps, heckeCharacterSystem, ch])
  have cB : IsCompact ((dg t).ker : Set (CompletionLanglandsSubgroup t)) :=
    (Subgroup.isClosed_of_isOpen _ (((f.rules E).2.2.2 p).1.isOpen t).1).isClosedEmbedding_subtypeVal.isCompact_preimage (QuaternionForms.Local.Fields.isCompact_inertia.prod isCompact_univ) |> cast
      (congrArg _ (Set.ext fun g => and_iff_left trivial))
  have B : O v ≤ (dg t).ker.map b.toMonoidHom := by
    rintro _ ⟨x, hx, rfl⟩
    refine CharacterSeparation₂.mem h2 (cB.image b.continuous).isClosed fun χ a => ?_
    obtain ⟨Y, hY, s⟩ := f.sph E _ (CharacterSeparation₂.wa h2 M χ)
    refine ((h2.2 E).2 χ).2.2 Y v {(χ (b g₁) : ℂ)} hY ((s p t v h _).2 fun g hg j e => ?_) x hx
    lift g to CompletionLanglandsSubgroup t using hg
    have := a _ ⟨g / g₁ ^ j, (MonoidHom.div_mem_ker_iff _).2 (Multiplicative.toAdd.injective (e.trans (pw j).symm)), rfl⟩
    refine (hb χ g).symm.trans ?_
    simp only [ContinuousMonoidHom.coe_toMonoidHom, MonoidHom.coe_coe, map_div, map_pow, div_eq_one] at this
    simp [this, FunctorialLifts₂.ps]
  constructor
  · rintro ⟨g, hg, rfl⟩
    obtain ⟨k, rfl⟩ : primeDegreeK v ∣ d := Int.natCast_dvd_natCast.1 (hg ▸ dv g g.2)
    exact ⟨k, rfl, A g k (by rw [hg, Nat.cast_mul])⟩
  · rintro ⟨k, rfl, hc⟩
    obtain ⟨g, hg, e⟩ := B (div_mem hc (A _ k (pw k)))
    refine ⟨g * g₁ ^ k, ?_, by rw [map_mul, ← eq_div_iff_mul_eq']; exact e.trans (div_div_div_cancel_right ..)⟩
    rw [Nat.cast_mul, ← pw]
    exact congrArg Multiplicative.toAdd ((map_mul (dg t) _ _).trans (by rw [MonoidHom.mem_ker.1 hg, one_mul]; rfl))
end Loc

theorem s_local (h2 : St_hecke) : St_local := fun M F θ T B p e x hx => by
  have f := liftingCondition M
  have at_ {E : Type} [Field E] [NumberField E] {i : E →+* Qbar} {y : M.Z} (hy : ∀ a, M.gal y (M.ε E a) = i a) : M.DefinesPadicEmbedding (x * y) (e.comp i) := fun a => by simp [hy, hx]
  have as (y z : M.Z) : y⁻¹ * (x⁻¹ * z * x) * y = (x * y)⁻¹ * z * (x * y) := by simp [mul_assoc]
  have m (g) : F.Matches M.fam e g (θ (x⁻¹ * M.j p g * x)) := ⟨fun a => by simp [T.gal, ← hx, M.usual], fun E _ _ i χ h => by
    obtain ⟨y, hy⟩ := CharacterSeparation₂.exists_y M i
    obtain ⟨ξ, t⟩ := CharacterSeparation₂.tr h2 M χ
    beta_reduce
    rw [CharacterSeparation₂.char_extend T hy B t h, f.well E ξ _ t, ((f.rules E).2.2.2 p).1.eq _ _ _ _ (at_ hy) t.1.choose_spec.map_conj, as]⟩
  refine ⟨m, fun E _ _ i v d c h => ?_⟩
  obtain ⟨y, hy⟩ := CharacterSeparation₂.exists_y M i
  have mem (g : CompletionLanglandsSubgroup (e.comp i)) : θ (x⁻¹ * M.j p g * x) ∈ F.H i := by
    rw [CharacterSeparation₂.mem_H T hy, as]
    exact (((f.rules E).2.2.2 p).1.mem _ _ _ (at_ hy)).2 g.2
  let l : CompletionLanglandsSubgroup (e.comp i) →ₜ* F.H i := ⟨MonoidHom.mk' (fun g => ⟨_, mem g⟩) fun a b => Subtype.ext (by simp [mul_assoc]), by fun_prop⟩
  rw [Loc.units h, ← Loc.image h2 M h ((B.2 E i).hom.comp l) fun χ g => (m g).2 E i χ (mem g), Subtype.exists]
  exact exists_congr fun g => ⟨fun ⟨a, b⟩ => ⟨a, b⟩, fun ⟨a, b⟩ => ⟨a, b⟩⟩

end GeneralLinearForms.WeilForms
