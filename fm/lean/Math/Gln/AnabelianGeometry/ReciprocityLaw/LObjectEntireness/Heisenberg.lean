import Gln.AnabelianGeometry.ReciprocityLaw.LObjectEntireness.CupProduct

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.LObjectEntireness

variable {p : ℕ} [Fact p.Prime]

variable (p) in
@[ext] structure Heisenberg where
  (x y z : ℤ_[p])

namespace Heisenberg

instance instMul : Mul (Heisenberg p) := ⟨fun u v => ⟨u.x + v.x, u.y + v.y, u.z + v.z + u.x * v.y⟩⟩
instance instOne : One (Heisenberg p) := ⟨⟨0, 0, 0⟩⟩
instance instInv : Inv (Heisenberg p) := ⟨fun u => ⟨-u.x, -u.y, u.x * u.y - u.z⟩⟩

theorem mul_def (u v : Heisenberg p) : u * v = ⟨u.x + v.x, u.y + v.y, u.z + v.z + u.x * v.y⟩ := rfl
theorem one_def : (1 : Heisenberg p) = ⟨0, 0, 0⟩ := rfl
theorem inv_def (u : Heisenberg p) : u⁻¹ = ⟨-u.x, -u.y, u.x * u.y - u.z⟩ := rfl

instance instGroup : Group (Heisenberg p) :=
  .ofLeftAxioms (fun _ _ _ => by ext <;> simp only [mul_def] <;> ring) (by simp [mul_def, one_def])
    (by simp [mul_def, one_def, inv_def])

instance instTopologicalSpace : TopologicalSpace (Heisenberg p) := .induced (fun u => (u.x, u.y, u.z)) inferInstance

def homeomorph : Heisenberg p ≃ₜ ℤ_[p] × ℤ_[p] × ℤ_[p] :=
  Equiv.toHomeomorphOfIsInducing
    ⟨fun u => (u.x, u.y, u.z), fun u => ⟨u.1, u.2.1, u.2.2⟩, fun _ => rfl, fun _ => rfl⟩ ⟨rfl⟩

instance instCompactSpace : CompactSpace (Heisenberg p) := homeomorph.symm.compactSpace
instance instTotallyDisconnectedSpace : TotallyDisconnectedSpace (Heisenberg p) := homeomorph.symm.totallyDisconnectedSpace

@[fun_prop] theorem continuous_x : Continuous (x (p := p)) := homeomorph.continuous.fst
@[fun_prop] theorem continuous_y : Continuous (y (p := p)) := homeomorph.continuous.snd.fst
@[fun_prop] theorem continuous_z : Continuous (z (p := p)) := homeomorph.continuous.snd.snd

instance instIsTopologicalGroup : IsTopologicalGroup (Heisenberg p) where
  continuous_mul := continuous_induced_rng.2 (by simp only [Function.comp_def, mul_def]; fun_prop)
  continuous_inv := continuous_induced_rng.2 (by simp only [Function.comp_def, inv_def]; fun_prop)

def projection : Heisenberg p →* Multiplicative ℤ_[p] × Multiplicative ℤ_[p] :=
  .mk' (fun u => (.ofAdd u.x, .ofAdd u.y)) fun _ _ => rfl

theorem continuous_projection : Continuous (projection (p := p)) := continuous_x.prodMk continuous_y

end Heisenberg

variable {G H : Type} [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H] {g n : ℕ}
  {f f' z : G → ℚ_[p]}

structure IsHeisenbergLift (f f' z : G → ℚ_[p]) : Prop where
  left : IsClass f
  right : IsClass f'
  continuous : Continuous z
  map_mul : ∀ x y, z (x * y) = z x + z y + (f x * f' y - f y * f' x) / 2

namespace IsHeisenbergLift
variable (h : IsHeisenbergLift f f' z)
include h

theorem map_zpow (x : G) (m : ℤ) : z (x ^ m) = m * z x := by
  have add (j k : ℤ) : z (x ^ (j + k)) = z (x ^ j) + z (x ^ k) := by
    simp only [zpow_add, h.map_mul, h.left.map_zpow, h.right.map_zpow]
    ring
  simpa using map_zsmul (AddMonoidHom.mk' (fun k : ℤ => z (x ^ k)) add) m 1

theorem map_one : z 1 = 0 := by simpa using h.map_zpow 1 0

theorem map_inv (x : G) : z x⁻¹ = -z x := by simpa using h.map_zpow x (-1)

theorem comp (φ : H →* G) (hφ : Continuous φ) :
    IsHeisenbergLift (fun x => f (φ x)) (fun x => f' (φ x)) fun x => z (φ x) :=
  ⟨h.left.comp φ hφ, h.right.comp φ hφ, h.continuous.comp hφ, fun x y => by rw [φ.map_mul, h.map_mul]⟩

theorem map_commutators (a b : Fin g → G) :
    z (List.ofFn fun i => a i * b i * (a i)⁻¹ * (b i)⁻¹).prod = cupProduct a b f f' := by
  induction g with
  | zero => simp [cupProduct, h.map_one]
  | succ g ih =>
    simp only [List.ofFn_succ, List.prod_cons, h.map_mul, ih, cupProduct, Fin.sum_univ_succ, h.map_inv,
      h.left.map_mul, h.left.map_inv, h.right.map_mul, h.right.map_inv]
    ring

end IsHeisenbergLift

variable [CompactSpace G]

theorem IsClass.exists_integral (hf : IsClass f) :
    ∃ (k : ℚ_[p]) (t : G →* Multiplicative ℤ_[p]), Continuous t ∧ ∀ x, f x = k * (t x).toAdd := by
  obtain ⟨M, hM⟩ := (isCompact_range hf.continuous.norm).bddAbove
  obtain ⟨k, hk⟩ := NormedField.exists_lt_norm ℚ_[p] M
  replace hk (x) : ‖f x‖ < ‖k‖ := (hM ⟨x, rfl⟩).trans_lt hk
  have pos : 0 < ‖k‖ := (norm_nonneg _).trans_lt (hk 1)
  let t (x) : ℤ_[p] := ⟨f x / k, by rw [norm_div, div_le_one pos]; exact (hk x).le⟩
  exact ⟨k, .mk' (fun x => .ofAdd (t x)) fun x y =>
      Subtype.ext ((congrArg (· / k) (hf.map_mul x y)).trans (add_div ..)),
    (hf.continuous.div_const k).subtype_mk _, fun x => (mul_div_cancel₀ _ (norm_pos_iff.1 pos)).symm⟩

theorem exists_isHeisenbergLift [IsTopologicalGroup G] [TotallyDisconnectedSpace G] {a b : Fin g → G}
    {c : Fin n → G} (h : IsSurfacePresentation a b c) (hn : n ≠ 0) {U : Subgroup G}
    (hU : IsOpen (U : Set G)) {f f' : U → ℚ_[p]} (hf : IsClass f) (hf' : IsClass f') :
    ∃ z, IsHeisenbergLift f f' z := by
  have : CompactSpace U := isCompact_iff_compactSpace.1 (U.isClosed_of_isOpen hU).isCompact
  have : T2Space (Multiplicative ℤ_[p]) := inferInstanceAs (T2Space ℤ_[p])
  obtain ⟨k, t, ht, hk⟩ := hf.exists_integral
  obtain ⟨k', t', ht', hk'⟩ := hf'.exists_integral
  obtain ⟨l, hl, lifts⟩ := exists_lift_of_isOpen h hn (Heisenberg.continuous_projection (p := p))
    (fun u => ⟨⟨u.1.toAdd, u.2.toAdd, 0⟩, rfl⟩) hU (t := t.prod t') (ht.prodMk ht')
  have hx (u) : (t u).toAdd = (l u).x := congrArg (·.1.toAdd) (lifts u).symm
  have hy (u) : (t' u).toAdd = (l u).y := congrArg (·.2.toAdd) (lifts u).symm
  refine ⟨fun u => k * k' * (l u).z - f u * f' u / 2, hf, hf',
    (continuous_const.mul (Heisenberg.continuous_z.comp hl).subtype_val).sub
      ((hf.continuous.mul hf'.continuous).div_const 2), fun u v => ?_⟩
  simp only [hk, hk', hx, hy, l.map_mul, Heisenberg.mul_def, PadicInt.coe_add, PadicInt.coe_mul]
  ring

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.LObjectEntireness
