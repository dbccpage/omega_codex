import Gln.AnabelianGeometry.GrothendieckTeichmuller.ProfiniteGroups.CompletionExactness.Defs

noncomputable section
namespace PadicSections.GrothendieckTeichmullerTheory
namespace P1

section
variable {P : Type} [Group P] [TopologicalSpace P] [IsProfiniteGroup P]

theorem continuous_zp_profinite (g : P) : Continuous (zp g) := map_continuous (Hat.lift (zpowersHom P g))

theorem profiniteInt_continuous_ext_zi {X : Type} [TopologicalSpace X] [T2Space X] {φ ψ : ProfiniteInt₃ → X}
    (hφ : Continuous φ) (hψ : Continuous ψ) (h : ∀ n : ℤ, φ (zi n) = ψ (zi n)) : φ = ψ :=
  (Hat.dense (G := Multiplicative ℤ)).equalizer hφ hψ (funext fun x => h (Multiplicative.toAdd x))

theorem zp_zi_eq_zpow (g : P) (n : ℤ) : zp g (zi n) = g ^ n := by
  show Hat.lift (zpowersHom P g) (Hat.of (Multiplicative.ofAdd n)) = g ^ n
  rw [Hat.lift_of]; simp

theorem zp_mul_exponent (g : P) (m n : ProfiniteInt₃) : zp g (m * n) = zp g m * zp g n :=
  map_mul (Hat.lift (zpowersHom P g)) m n

theorem zp_zpow_exponent (g : P) (m : ProfiniteInt₃) (k : ℤ) : zp g (m ^ k) = zp g m ^ k :=
  map_zpow (Hat.lift (zpowersHom P g)) m k

theorem zhatPow_generator (m : ProfiniteInt₃) : zp (zi 1) m = m := by
  have := profiniteInt_continuous_ext_zi (φ := zp (zi 1)) (ψ := id) (continuous_zp_profinite _) continuous_id (fun n => by
    rw [zp_zi_eq_zpow]; show Hat.of (Multiplicative.ofAdd 1) ^ n = Hat.of (Multiplicative.ofAdd n)
    rw [← map_zpow]; congr 1; simp [← ofAdd_zsmul])
  exact congrFun this m
end

theorem map_zp_profinite {P Q : Type} [Group P] [TopologicalSpace P] [IsProfiniteGroup P]
    [Group Q] [TopologicalSpace Q] [IsProfiniteGroup Q] (g : P) (f : P →ₜ* Q) (m : ProfiniteInt₃) :
    f (zp g m) = zp (f g) m := by
  have := profiniteInt_continuous_ext_zi (φ := fun m => f (zp g m)) (ψ := zp (f g))
    ((map_continuous f).comp (continuous_zp_profinite g)) (continuous_zp_profinite _) (fun n => by
      simp only [zp_zi_eq_zpow, map_zpow])
  exact congrFun this m

def ConjContinuousHom {P : Type} [Group P] [TopologicalSpace P] [IsProfiniteGroup P] (c : P) : P →ₜ* P where
  toMonoidHom := MulAut.conj c
  continuous_toFun := by
    show Continuous fun x => c * x * c⁻¹
    exact (continuous_const.mul continuous_id).mul continuous_const

theorem zp_laws_of_powersJointlyContinuous (he : ProfiniteExtensionStatement) (hzc : PowersJointlyContinuous) : ProfinitePowerFacts := by
  intro P Q _ _ _ _ _ _ g
  refine ⟨zp_zi_eq_zpow g, zp_mul_exponent g, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hzc P⟩
  · intro f m
    refine ⟨map_zp_profinite g f m, ?_⟩
    simp only [lp, map_mul, map_zp_profinite g f m]
  · intro c m
    exact (map_zp_profinite g (ConjContinuousHom c) m).symm
  · intro m
    have := profiniteInt_continuous_ext_zi (φ := zp g⁻¹) (ψ := fun m => (zp g m)⁻¹) (continuous_zp_profinite _)
      (continuous_zp_profinite g).inv (fun n => by simp only [zp_zi_eq_zpow, inv_zpow])
    exact congrFun this m
  · intro h m hc
    have := profiniteInt_continuous_ext_zi (φ := zp (g * h)) (ψ := fun m => zp g m * zp h m) (continuous_zp_profinite _)
      ((continuous_zp_profinite g).mul (continuous_zp_profinite h)) (fun n => by simp only [zp_zi_eq_zpow, hc.mul_zpow])
    exact congrFun this m
  · intro m n
    have := profiniteInt_continuous_ext_zi (φ := zp (zp g m)) (ψ := fun n => zp g (zp m n)) (continuous_zp_profinite _)
      ((continuous_zp_profinite g).comp (continuous_zp_profinite m)) (fun k => by simp only [zp_zi_eq_zpow, zp_zpow_exponent])
    exact congrFun this n
  · have h2 := (he (Multiplicative ℤ) P).2 (zpowersHom P g)
    have hr : Set.range (zpowersHom P g) = (Subgroup.zpowers g : Set P) := by
      ext x; simp [Subgroup.mem_zpowers_iff, zpowersHom_apply]
    show Set.range (Hat.lift (zpowersHom P g)) = _
    rw [h2, hr, cl, cl, Subgroup.closure_eq, Subgroup.zpowers_eq_closure]
  · intro m
    simp only [lp, zp_mul_exponent, zhatPow_generator, zp_zi_eq_zpow, zpow_one]

end P1
end PadicSections.GrothendieckTeichmullerTheory
