import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.BasicData.LocalRank
import Gln.ArtinConjecture.SolubleLayers.Algebra.Measures.TorusCoordinates
noncomputable section
namespace ArtinSoluble.R.Construct
variable {p : ℕ} [Fact p.Prime]

variable (p) in
def epsBar : GQ →* (ZMod p)ˣ := (Units.map PadicInt.toZMod.toMonoidHom).comp (Cheb.padicCyclotomicCharacter₂ p).toMonoidHom

structure IsChar {A : Type} [AddCommGroup A] [TopologicalSpace A] (M : Subgroup GQ) (a : GQ → A) : Prop where
  mul : ∀ x ∈ M, ∀ y ∈ M, a (x * y) = a x + a y
  cont : ContinuousOn a M

namespace IsChar
variable {A : Type} [AddCommGroup A] [TopologicalSpace A] {M : Subgroup GQ} {a : GQ → A} (h : IsChar M a) {x y : GQ}
include h
def hom : M →ₜ* Multiplicative A :=
  ⟨MonoidHom.mk' (fun g => .ofAdd (a g)) fun x y => h.mul x x.2 y y.2, h.cont.restrict⟩
theorem one : a 1 = 0 := map_one h.hom
theorem inv (hx : x ∈ M) : a x⁻¹ = -a x := map_inv h.hom ⟨x, hx⟩
theorem conj (hx : x ∈ M) (hy : y ∈ M) : a (x * y * x⁻¹) = a y := by
  rw [h.mul _ (mul_mem hx hy) _ (inv_mem hx), h.mul _ hx _ hy, h.inv hx]; abel
end IsChar

variable (p) in
structure Ground where
  seven_le : 7 ≤ p
  (L F K K1 : Subgroup GQ)
  (η ω : GQ →* ℤˣ)
  rot : GQ → ZMod p
  v : QPlace
  c : GQ
  v_char : v.char = p
  η_split : ∀ v : QPlace, v.char = p → v.D ≤ η.ker
  K1_open : IsOpen (K1 : Set GQ)
  mem_K : ∀ {g}, g ∈ K ↔ g ∈ F ∧ g ∈ L ∧ η g = 1 ∧ epsBar p g = 1
  mem_K1 : ∀ {g}, g ∈ K1 ↔ g ∈ K ∧ ω g = 1 ∧ rot g = 0
  cx : ∀ s, GQ.IsComplexConjugation s → s ∈ F ∧ s ∉ L ∧ η s = -1 ∧ ω s = 1
  L_normal : ∀ g ∈ F, ∀ x ∈ L, g * x * g⁻¹ ∈ L
  L_pow : ∀ g ∈ F, g ^ p ∈ L → g ∈ L
  rot_mul : ∀ g ∈ F, ∀ h ∈ F, rot (g * h) = rot g + ((ω g : ℤ) : ZMod p) * rot h
  onto : ∀ a e, ∃ g ∈ K, rot g = a ∧ ω g = e
  c_F : c ∈ F
  c_L : c ∈ L
  η_c : η c = -1
  eps_c : epsBar p c = -1
  ω_c : ω c = -1
  rot_c : rot c = 0
  unram : ∀ v : QPlace, v.I ⊓ F ≤ K1
  split : ∀ v : QPlace, v.char = p → v.D ⊓ F ≤ K1
  locDeg : ∀ v : QPlace, v.char = p → 2 * p ≤ F.relIndex v.D

namespace Ground
variable (G : Ground p) {g h : GQ}

theorem K1_le_K : G.K1 ≤ G.K := fun _ h => (G.mem_K1.1 h).1
theorem K_le_F : G.K ≤ G.F := fun _ h => (G.mem_K.1 h).1
theorem K1_le_F : G.K1 ≤ G.F := G.K1_le_K.trans G.K_le_F
theorem η_K (h : g ∈ G.K) : G.η g = 1 := (G.mem_K.1 h).2.2.1
include G in theorem p_ne_two : p ≠ 2 := by have := G.seven_le; omega

def act (g : GQ) (j : ZMod p) : ZMod p := G.rot g + ((G.ω g : ℤ) : ZMod p) * j
theorem act_zero (g) : G.act g 0 = G.rot g := by simp [act]
theorem act_K1 (h : g ∈ G.K1) (j) : G.act g j = j := by simp [act, (G.mem_K1.1 h).2]
theorem act_mul (hg : g ∈ G.F) (hh : h ∈ G.F) (j) : G.act (g * h) j = G.act g (G.act h j) := by
  simp [act, G.rot_mul g hg h hh]; ring
theorem rot_inv_mul (hg : g ∈ G.F) (hh : h ∈ G.F) : G.rot (g⁻¹ * h) = 0 ↔ G.rot h = G.rot g := by
  have := G.rot_mul g hg _ (mul_mem (inv_mem hg) hh)
  rw [mul_inv_cancel_left] at this
  rcases Int.units_eq_one_or (G.ω g) with e | e <;> simp [this, e]

theorem conj_K (hg : g ∈ G.F) (hh : h ∈ G.K) : g * h * g⁻¹ ∈ G.K := by
  obtain ⟨a, b, c, d⟩ := G.mem_K.1 hh
  exact G.mem_K.2 ⟨mul_mem (mul_mem hg a) (inv_mem hg), G.L_normal g hg h b, by simp [c], by simp [d]⟩
theorem conj_K1 (hg : g ∈ G.F) (hh : h ∈ G.K1) : g * h * g⁻¹ ∈ G.K1 := by
  refine G.mem_K1.2 ⟨G.conj_K hg (G.K1_le_K hh), by simp [(G.mem_K1.1 hh).2], ?_⟩
  rw [← act_zero, G.act_mul (mul_mem hg (G.K1_le_F hh)) (inv_mem hg), G.act_mul hg (G.K1_le_F hh), G.act_K1 hh,
    ← G.act_mul hg (inv_mem hg), mul_inv_cancel, G.act_K1 (one_mem _)]

def TotallyRealCompositum : Subgroup GQ where
  carrier := {g | g ∈ G.F ∧ G.rot g = 0}
  one_mem' := ⟨one_mem _, (G.mem_K1.1 (one_mem _)).2.2⟩
  mul_mem' a b := ⟨mul_mem a.1 b.1, by simp [G.rot_mul _ a.1 _ b.1, a.2, b.2]⟩
  inv_mem' a := ⟨inv_mem a.1, by
    simpa using (G.rot_inv_mul a.1 (one_mem _)).2 ((G.mem_K1.1 (one_mem _)).2.2.trans a.2.symm)⟩
def M : Subgroup GQ := G.TotallyRealCompositum ⊓ G.η.ker
theorem mem_M : g ∈ G.M ↔ g ∈ G.TotallyRealCompositum ∧ G.η g = 1 := .rfl
theorem K1_le_M : G.K1 ≤ G.M := fun _ h => ⟨⟨G.K1_le_F h, (G.mem_K1.1 h).2.2⟩, G.η_K (G.K1_le_K h)⟩
theorem conjugation_mem_totallyRealCompositum : G.c ∈ G.TotallyRealCompositum := ⟨G.c_F, G.rot_c⟩

theorem mem_FM_of_isComplexConjugation (hs : GQ.IsComplexConjugation g) : g ∈ G.TotallyRealCompositum := by
  obtain ⟨a, -, -, b⟩ := G.cx g hs
  obtain ⟨ι, hι⟩ := hs
  have e := G.rot_mul g a g a
  rw [show g * g = 1 from AlgEquiv.ext fun x => ι.injective (by simp [hι]), G.TotallyRealCompositum.one_mem.2, b] at e
  refine ⟨a, mul_left_cancel₀ (Ring.two_ne_zero (by rw [ZMod.ringChar_zmod_n]; exact G.p_ne_two)) ?_⟩
  push_cast at e
  linear_combination -e

theorem exists_chars {H : Subgroup GQ} (hH : G.TotallyRealCompositum ≤ H) {v : QPlace} (hv : v.char = p) {n : ℕ}
    (hn : n ≤ H.relIndex v.D) : ∃ (g : Fin n → GQ) (a : Fin n → GQ → ℤ_[p]), (∀ i, g i ∈ H ⊓ G.η.ker) ∧
      (∀ i j, a i (g j) = 0 ↔ i ≠ j) ∧ (∀ i, IsChar (H ⊓ G.η.ker) (a i)) ∧
      (∀ i, ∀ c ∈ H, G.η c = -1 → ∀ x ∈ H ⊓ G.η.ker, a i (c * x * c⁻¹) = -a i x) ∧
      ∀ i (w : QPlace), (∀ s ∈ H, s • v ≠ w) → ∀ x ∈ w.I, a i x = 0 := by
  classical
  obtain ⟨g, a, -, h2, h3, h4⟩ := ClassicalResults.anticyclotomic_rank (p := p) (F := H) (M := H ⊓ G.η.ker) (n := n)
    (Subgroup.isOpen_mono (G.K1_le_M.trans (inf_le_inf_right _ hH)) G.K1_open) inf_le_left
    (Subgroup.relIndex_eq_two_iff.2 ⟨_, hH G.conjugation_mem_totallyRealCompositum, fun x hx => by
      rcases Int.units_eq_one_or (G.η x) with e | e <;> simp [hx, mul_mem hx (hH G.conjugation_mem_totallyRealCompositum), e, G.η_c]⟩)
    (fun s hs => ⟨hH (G.mem_FM_of_isComplexConjugation hs), by simp [(G.cx s hs).2.2.1]⟩) hv (fun x hx => ⟨hx.2, G.η_split v hv hx.1⟩)
    (hn.trans (congrArg Subgroup.index (Subgroup.ext (H := H.subgroupOf v.D) (K := (H ⊓ G.η.ker).subgroupOf v.D)
      fun x => ⟨fun h => ⟨h, G.η_split v hv x.2⟩, fun h => h.1⟩)).le)
  refine ⟨fun i => g i, fun i x => if h : x ∈ H ⊓ G.η.ker then (a i ⟨x, h⟩).toAdd else 0, fun i => (g i).2,
    fun i j => ?_, fun i => ⟨fun x hx y hy => ?_, ?_⟩, fun i c hc e x hx => ?_, fun i w hw x hx => ?_⟩
  · simp only [dif_pos (g j).2]; exact h2 i j
  · simp only [dif_pos hx, dif_pos hy, dif_pos (mul_mem hx hy)]; exact map_mul (a i) ⟨x, hx⟩ ⟨y, hy⟩
  · refine continuousOn_iff_continuous_restrict.2 ((continuous_toAdd.comp (a i).continuous).congr fun x => ?_)
    exact (dif_pos x.2 (t := fun h => (a i ⟨x, h⟩).toAdd)).symm
  · have : c * x * c⁻¹ ∈ H ⊓ G.η.ker :=
      ⟨H.mul_mem (H.mul_mem hc hx.1) (H.inv_mem hc), G.η.normal_ker.conj_mem x hx.2 c⟩
    simp only [dif_pos hx, dif_pos this]
    exact h3 i c hc (by simp [e]) ⟨x, hx⟩ ⟨_, this⟩ rfl
  · dsimp only
    split_ifs with h
    exacts [h4 i w hw ⟨x, h⟩ hx, rfl]

structure IsSmallChar {A : Type} [AddCommGroup A] [TopologicalSpace A] (Z : Set QPlace) (a : GQ → A) : Prop
    extends IsChar G.M a where
  anti : ∀ x ∈ G.M, a (G.c * x * G.c⁻¹) = -a x
  unram : ∀ w ∉ Z, ∀ x ∈ w.I, x ∈ G.M → a x = 0

structure Axis where
  Z : Set QPlace
  d : ℕ
  a : GQ → Fin d → ℤ_[p]
  nonempty : Z.Nonempty
  char : ∀ v ∈ Z, v.char = p
  smul_mem : ∀ v ∈ Z, ∀ t ∈ G.F, t • v ∈ Z ↔ G.rot t = 0
  small : G.IsSmallChar Z a
  onto : ∀ y, ∃ x ∈ G.M, a x = y
  largest : ∀ b : GQ → ℤ_[p], G.IsSmallChar Z b → ∃ ℓ : (Fin d → ℤ_[p]) →ₗ[ℤ_[p]] ℤ_[p], ∀ x ∈ G.M, b x = ℓ (a x)

def General (g : GQ) : Prop := ∀ a : GQ → ℤ_[p], IsChar G.η.ker a →
  (∀ c, G.η c = -1 → ∀ x ∈ G.η.ker, a (c * x * c⁻¹) = -a x) → (∃ x ∈ G.η.ker, a x ≠ 0) → a g ≠ 0

structure IsPatching (R : Set (Place p)) : Prop where
  primeSet : IsPrimeSet (G.F.comap (toAbsoluteGalois p).toMonoidHom) R
  tame : ∀ w ∈ R, w ∉ pPlaces p
  split : ∀ w ∈ R, ∀ x ∈ w.D, toAbsoluteGalois p x ∈ G.F → toAbsoluteGalois p x ∈ G.K ∧ eps p x = 1
  refl : ∀ w ∈ R, ∃ x ∈ w.D, toAbsoluteGalois p x ∈ G.K ∧ G.ω (toAbsoluteGalois p x) = -1 ∧ G.General (toAbsoluteGalois p x)

end Ground
end ArtinSoluble.R.Construct
