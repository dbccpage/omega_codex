import Gln.AnabelianGeometry.ReciprocityLaw.Layers.Cusps
import Gln.AnabelianGeometry.ReciprocityLaw.HodgeTateWeights.Dihedral

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Strong.WeightOne
open Layers.Cusps Weights PadicInt

variable {G R S : Type} [CommRing R] [CommRing S] {g n : ℕ}

def intersectionForm (a b : Fin g → G) (f f' : G → R) : R :=
  ∑ i, (f (a i) * f' (b i) - f (b i) * f' (a i))

@[ext] structure Heisenberg (R : Type) where
  x : R
  y : R
  z : R

namespace Heisenberg

@[simps] instance instMul : Mul (Heisenberg R) := ⟨fun u v => ⟨u.x + v.x, u.y + v.y, u.z + v.z + u.x * v.y⟩⟩
@[simps] instance instOne : One (Heisenberg R) := ⟨0, 0, 0⟩
@[simps] instance instInv : Inv (Heisenberg R) := ⟨fun u => ⟨-u.x, -u.y, u.x * u.y - u.z⟩⟩

instance instGroup : Group (Heisenberg R) :=
  .ofLeftAxioms (fun _ _ _ => by ext <;> simp only [mul_x, mul_y, mul_z] <;> ring)
    (fun _ => by ext <;> simp) fun _ => by ext <;> simp

instance instFinite {R : Type} [Finite R] : Finite (Heisenberg R) :=
  .of_surjective (fun t : R × R × R => ⟨t.1, t.2.1, t.2.2⟩) fun u => ⟨(u.x, u.y, u.z), rfl⟩

def map (f : R →+* S) : Heisenberg R →* Heisenberg S :=
  .mk' (fun u => ⟨f u.x, f u.y, f u.z⟩) fun _ _ => by ext <;> simp

theorem conj_central (u : Heisenberg R) (t : R) : u * ⟨0, 0, t⟩ * u⁻¹ = ⟨0, 0, t⟩ :=
  mul_inv_eq_iff_eq_mul.2 (by ext <;> simp [add_comm])

theorem central_zpow (t : R) (k : ℤ) : (⟨0, 0, t⟩ : Heisenberg R) ^ k = ⟨0, 0, k * t⟩ := by
  let φ : Multiplicative R →* Heisenberg R := .mk' (⟨0, 0, ·.toAdd⟩) fun _ _ => by ext <;> simp
  rw [← zsmul_eq_mul]
  exact (map_zpow φ (.ofAdd t) k).symm

theorem prod_central (t : Fin n → R) :
    (List.ofFn fun i => (⟨0, 0, t i⟩ : Heisenberg R)).prod = ⟨0, 0, ∑ i, t i⟩ := by
  induction n with
  | zero => rfl
  | succ n ih => ext <;> simp [ih, Fin.sum_univ_succ]

theorem surfaceWord_eq_one_iff (a b : Fin g → Heisenberg R) (t : Fin n → R) :
    surfaceWord a b (fun i => ⟨0, 0, t i⟩) = 1 ↔ intersectionForm a b x y + ∑ i, t i = 0 := by
  have h (u v : Heisenberg R) : u * v * u⁻¹ * v⁻¹ = ⟨0, 0, u.x * v.y - v.x * u.y⟩ := by
    ext <;> simp only [mul_x, mul_y, mul_z, inv_x, inv_y, inv_z] <;> ring
  simp only [surfaceWord, h, prod_central]
  simp [Heisenberg.ext_iff, intersectionForm]

theorem exists_hom {p : ℕ} [Fact p.Prime] [Group G] [TopologicalSpace G] {a b : Fin g → G}
    {c : Fin n → G} (h : IsSurfacePresentation a b c) {a' b' : Fin g → Heisenberg ℤ_[p]}
    {c' : Fin n → Heisenberg ℤ_[p]} (hw : surfaceWord a' b' c' = 1) :
    ∃ φ : G →* Heisenberg ℤ_[p], Continuous (x ∘ φ) ∧ Continuous (y ∘ φ) ∧ Continuous (z ∘ φ) ∧
      (∀ i, φ (a i) = a' i) ∧ (∀ i, φ (b i) = b' i) ∧ ∀ i, φ (c i) = c' i := by
  let q (m : ℕ) := map (toZModPow (p := p) m)
  have hq {u v} (e : ∀ m, q m u = q m v) : u = v :=
    Heisenberg.ext (ext_of_toZModPow.1 fun m => congrArg x (e m))
      (ext_of_toZModPow.1 fun m => congrArg y (e m)) (ext_of_toZModPow.1 fun m => congrArg z (e m))
  choose f hf hu using fun m => h.2 _ (q m ∘ a') (q m ∘ b') (q m ∘ c')
    (by rw [← map_surfaceWord, hw, map_one])
  have hle (s : G) (m m') (hm : m ≤ m') :
      map (ZMod.castHom (pow_dvd_pow p hm) (ZMod (p ^ m))) (f m' s) = f m s := by
    let r := map (ZMod.castHom (pow_dvd_pow p hm) (ZMod (p ^ m)))
    have hr : r ∘ q m' = q m := congrArg (fun k => ⇑(map k)) (zmod_cast_comp_toZModPow m m' hm)
    obtain ⟨hl, ha, hb, hc⟩ := hf m'
    refine DFunLike.congr_fun (hu m (r.comp (f m')) ⟨hl.comp r, ?_⟩) s
    simp only [MonoidHom.coe_comp, ← hr, Function.comp_assoc, ha, hb, hc, and_self]
  choose u hu using fun s => Dihedral.exists_padicInt (fun m => (f m s).x)
    fun m m' hm => congrArg x (hle s m m' hm)
  choose v hv using fun s => Dihedral.exists_padicInt (fun m => (f m s).y)
    fun m m' hm => congrArg y (hle s m m' hm)
  choose w hw using fun s => Dihedral.exists_padicInt (fun m => (f m s).z)
    fun m m' hm => congrArg z (hle s m m' hm)
  have e (m s) : q m ⟨u s, v s, w s⟩ = f m s := Heisenberg.ext (hu s m) (hv s m) (hw s m)
  have hl (m) : IsLocallyConstant fun s => q m ⟨u s, v s, w s⟩ := by simpa only [e] using (hf m).1
  exact ⟨.mk' (fun s => ⟨u s, v s, w s⟩) fun s t => hq fun m => by simp only [map_mul, e],
    Dihedral.continuous_of_toZModPow fun m => (hl m).comp x,
    Dihedral.continuous_of_toZModPow fun m => (hl m).comp y,
    Dihedral.continuous_of_toZModPow fun m => (hl m).comp z,
    fun i => hq fun m => (e m _).trans (congrFun (hf m).2.1 i),
    fun i => hq fun m => (e m _).trans (congrFun (hf m).2.2.1 i),
    fun i => hq fun m => (e m _).trans (congrFun (hf m).2.2.2 i)⟩

end Heisenberg
end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Strong.WeightOne
