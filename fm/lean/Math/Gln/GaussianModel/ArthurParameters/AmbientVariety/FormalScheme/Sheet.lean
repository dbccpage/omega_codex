import Gln.GaussianModel.ArthurParameters.AmbientVariety.FormalScheme.DisplaysOverOpen
import Gln.GaussianModel.ArthurParameters.AmbientVariety.Display.Main

noncomputable section
namespace ArthurParameters.Ambient.Setup

open RamanujanBound Legs
open RamanujanBound.Tube (Test Locally)
open TopologicalSpace
variable {𝔖 : Setup} {𝔅 : 𝔖.Base} {S : Type} [CommRing S] [Algebra 𝔖.k S] [Algebra.FiniteType 𝔖.k S] {U V : Opens 𝔅.Z}

theorem Display.exists_near (x : 𝔖.Display S) (s : S →ₐ[𝔖.k] 𝔖.k) :
    ∃ f, s f ≠ 0 ∧ ∀ t : S →ₐ[𝔖.k] 𝔖.k, t f ≠ 0 → (x.map s).pair.Near (x.map t).pair := by
  classical
  obtain ⟨I, h⟩ := x.family.pairs.finite
  obtain ⟨f, m, n, z⟩ := Affine.closed_biUnion (I := {B ∈ I | ¬(x.map s).pair.LiesOnComponent B}) (fun B _ => x.family.pairs.closed (B.scale 1) B) s trivial
    (by simp +contextual [Pair.LiesOnComponent])
  obtain ⟨e, r, k⟩ := Affine.mem_spec.1 m
  refine ⟨r, by simp [k, n], fun t n => Pair.near_iff.2 fun B o => by_contra fun c => n ?_⟩
  simp [k, z t trivial (Set.mem_iUnion₂.2 ⟨B, Finset.mem_filter.2 ⟨h t trivial B o, c⟩, o⟩)]

namespace Base

theorem locally_of_pt {x y : 𝔖.Display S} (e : ∀ s, 𝔅.pt (x.map s).pair = 𝔅.pt (y.map s).pair) :
    Locally 𝔖.k S fun T c => ∃ γ ∈ 𝔅.Γ, ∃ v n, ∃ h : 𝔖.Gauge T, y.map c = γ • h • (x.map c).shift v n := by
  have : Locally 𝔖.k S fun T c => ∃ γ ∈ 𝔅.Γ, ∀ t, ((γ • x.map c).map t).pair = ((y.map c).map t).pair := .of_away fun s => by
    obtain ⟨γ, m, h⟩ := 𝔅.pt_eq.1 (e s)
    obtain ⟨f, n, a⟩ := (γ • x).exists_near s
    obtain ⟨g, n', b⟩ := y.exists_near s
    refine ⟨f * g, by simp [n, n'], fun T c u => ⟨γ, m, fun t => ?_⟩⟩
    simp only [Display.map_sl, Display.pair_sl, Display.map_map, h, map_mul, IsUnit.mul_iff] at a u ⊢
    obtain ⟨δ, m', k⟩ := 𝔅.pt_eq.1 ((𝔅.pt_smul m _).trans (e (t.comp c)))
    rwa [(a (t.comp c) (u.1.map t).ne_zero).eq_one m' (k ▸ b _ (u.2.map t).ne_zero), one_smul] at k
  refine this.bind fun T c ⟨γ, m, h⟩ => ?_
  obtain ⟨P, _, _, _, a, f, v, n, g, k⟩ := Display.exists_cover fun t => Display.pair_eq_iff.1 (h t)
  exact .of_cover f ⟨γ, m, v, n, g, by simpa [Display.smul_sl] using k⟩

variable (𝔅) in
structure Param (z : (S →ₐ[𝔖.k] 𝔖.k) → 𝔅.Z) : Prop where
  injective : z.Injective
  isOpen (f : S) : IsOpen {w | ∃ s : S →ₐ[𝔖.k] 𝔖.k, s f ≠ 0 ∧ z s = w}
  regular {P : Type} {A : Affine 𝔖.k 𝔖.F.p P} {m} {ξ : P → S →ₐ[𝔖.k] 𝔖.k} (f : S) :
    Family A m → (∀ s ∈ A.pts, z (ξ s) = 𝔅.pt (m s).pair) → (ξ · f) ∈ A.ring

omit [Algebra.FiniteType 𝔖.k S] in
theorem exists_away_point {f : S} {s : S →ₐ[𝔖.k] 𝔖.k} (n : s f ≠ 0) : ∃ t : Localization.Away f →ₐ[𝔖.k] 𝔖.k, t.comp (IsScalarTower.toAlgHom ..) = s :=
  ⟨IsLocalization.Away.liftAlgHom f n.isUnit, by ext; simp⟩

omit [Algebra.FiniteType 𝔖.k S] in
theorem Param.away {z} (C : 𝔅.Param z) (f : S) : 𝔅.Param fun s : Localization.Away f →ₐ[𝔖.k] 𝔖.k => z (s.comp (IsScalarTower.toAlgHom _ S _)) := by
  have u (s : Localization.Away f →ₐ[𝔖.k] 𝔖.k) := ((IsLocalization.Away.algebraMap_isUnit f).map s).ne_zero
  refine ⟨fun _ _ e => IsLocalization.algHom_ext (.powers f) (C.injective e), fun g => ?_, fun g m h => ?_⟩ <;>
    obtain ⟨n, a, e⟩ := IsLocalization.Away.surj f g
  · have i (s : Localization.Away f →ₐ[𝔖.k] 𝔖.k) : s g ≠ 0 ↔ s (algebraMap _ _ (a * f)) ≠ 0 := by simp [← e, u]
    convert C.isOpen (a * f) using 3
    refine ⟨fun ⟨s, n, e⟩ => ⟨_, (i s).1 n, e⟩, fun ⟨s, n, e⟩ => ?_⟩
    obtain ⟨s, rfl⟩ := exists_away_point (right_ne_zero_of_mul (map_mul s .. ▸ n))
    exact ⟨s, (i s).2 n, e⟩
  · exact Affine.congr _ (mul_mem (C.regular a m h) (pow_mem (Affine.inv_mem (C.regular f m h) fun _ _ => u _) n)) fun s _ => by simp [← e, u]

variable (𝔅 U) in
structure Sheet where
  B : Test 𝔖.k
  x : 𝔖.Display B
  param : 𝔅.Param fun s => 𝔅.pt (x.map s).pair
  mem {z} : z ∈ U ↔ ∃ s, 𝔅.pt (x.map s).pair = z

namespace Sheet
variable (C : 𝔅.Sheet U)

theorem above : 𝔅.Over U C.x := fun s => C.mem.2 ⟨s, rfl⟩
theorem injective : Function.Injective fun s => 𝔅.pt (C.x.map s).pair := C.param.injective
theorem isOpen (f : C.B) : IsOpen {z | ∃ s : C.B →ₐ[𝔖.k] 𝔖.k, s f ≠ 0 ∧ 𝔅.pt (C.x.map s).pair = z} := C.param.isOpen f

theorem regular {S : Test 𝔖.k} {y : 𝔖.Display S} {ξ : _ → C.B →ₐ[𝔖.k] 𝔖.k} (f : C.B) (e : ∀ s, 𝔅.pt (C.x.map (ξ s)).pair = 𝔅.pt (y.map s).pair) :
    (ξ · f) ∈ (Affine.spec 𝔖.k 𝔖.F.p S).ring := C.param.regular f y.family fun s _ => e s

def away (f : C.B) : 𝔅.Sheet ⟨_, C.isOpen f⟩ where
  B := .of (Localization.Away f)
  x := C.x.map (IsScalarTower.toAlgHom ..)
  param := by simpa only [Display.map_map] using C.param.away f
  mem := by
    simp only [Display.map_map]
    exact ⟨fun ⟨s, n, e⟩ => let ⟨t, h⟩ := exists_away_point n; ⟨t, by rwa [h]⟩, fun ⟨s, e⟩ => ⟨_, ((IsLocalization.Away.algebraMap_isUnit f).map s).ne_zero, e⟩⟩

end Sheet
end Base
end ArthurParameters.Ambient.Setup
