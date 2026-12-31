import Gln.GaussianModel.FormsAsCovers.Boundary.GenericSheaves.Defs

noncomputable section

namespace FormsAsCovers.Boundary.Long.Ground

open FormsAsCovers.Tests Filter

variable {P : Type} {ι : Type*} (W : Ground P) {u v : P → ℝ}

def Slight (u : P → ℝ) : Prop := ∀ᶠ m in atTop, |u| ≤ W.z m

theorem slight_iff : W.Slight u ↔ ∃ m, |u| ≤ W.z m := ⟨Eventually.exists, fun ⟨m, h⟩ => (eventually_ge_atTop m).mono fun _ l => h.trans (W.mono l)⟩

theorem slight_z (m) : W.Slight (W.z m) := W.slight_iff.2 ⟨m, (abs_of_nonneg (W.nonneg m)).le⟩

variable {W} in
theorem Slight.add (h : W.Slight u) (k : W.Slight v) : W.Slight (u + v) :=
  have ⟨m, a, b⟩ := (h.and k).exists
  W.slight_iff.2 ⟨m + 1, fun p => (abs_add_le (u p) (v p)).trans ((add_le_add (a p) (b p)).trans (W.grows m p))⟩

def slight : Submodule ℝ (P → ℝ) where
  carrier := {u | W.Slight u}
  zero_mem' := .of_forall (by simpa using W.nonneg)
  add_mem' := Slight.add
  smul_mem' c u h := by
    have (n : ℕ) : W.Slight ((n + 1) • u) := n.rec (by simpa) fun n ih => by rw [succ_nsmul]; exact ih.add h
    refine (this ⌈|c|⌉₊).mono fun m l p => le_trans ?_ (l p)
    simp only [Pi.abs_apply, Pi.smul_apply, smul_eq_mul, abs_mul, nsmul_eq_mul (α := ℝ), Nat.abs_cast]
    gcongr; exact (Nat.le_ceil _).trans (by simp)

def cone (N : PointedCone ℝ (P → ℝ)) : PointedCone ℝ (P → ℝ) where
  carrier := {u | ∃ v ∈ N, u - v ∈ W.slight}
  zero_mem' := ⟨0, zero_mem _, by simp⟩
  add_mem' := fun ⟨_, a, b⟩ ⟨_, c, d⟩ => ⟨_, add_mem a c, by rw [add_sub_add_comm]; exact add_mem b d⟩
  smul_mem' c _ := fun ⟨_, a, b⟩ => ⟨_, Submodule.smul_mem N c a, by rw [← smul_sub]; exact W.slight.smul_mem c.1 b⟩

def space (Y : Space P) : Space P where
  Convex := W.cone Y.Convex
  sup_mem := fun ⟨_, a, b⟩ ⟨_, c, d⟩ => ⟨_, Y.sup_mem a c, (Eventually.and b d).mono fun _ h p => (abs_max_sub_max_le_max ..).trans (max_le (h.1 p) (h.2 p))⟩

theorem mem_space {Y : Space P} {m} (h : v ∈ Y.Convex) (l : |u - v| ≤ W.z m) : u ∈ (W.space Y).Convex := ⟨v, h, W.slight_iff.2 ⟨m, l⟩⟩

def theory (T : Sheaves P) : Sheaves P where
  T := ⟨PUnit, fun _ _ _ => True, fun _ => 0, fun _ _ => True, fun _ => id, fun _ => id, W.cone T.Nef, T.H, T.C⟩
  one_le := T.one_le
  nef := ⟨_, T.nef, by simp⟩
  absorbs := fun ⟨_, a, b⟩ => (T.absorbs a).imp fun _ h => ⟨_, h, by simpa using neg_mem b⟩
  rotate := by simp
  mass_nonneg := by simp
  mass_ext := by simp
  ext_zero := by simp
  kills_zero := by simp
  kills_mono := by simp
  kills_ext := by simp
  kills_inf := by simp
  twist_zero := by simp
  twist_add := by simp
  ext_twist := by simp
  kills_twist := by simp
  koszul := by simp
  mass_twist := by simp
  ext_cone := by simp
  kills_cone := by simp
  cone_add := by simp
  cone_twist := by simp
  cone_comm := by simp
  cone_ext := by simp
  cut _ _ _ _ _ := .zero rfl (by simp)
  layers _ _ _ := .zero rfl (by simp)
  glue {_ _ t _} _ _ a _ e := ⟨t, fun _ _ _ h _ _ _ => a h ⟨0, trivial⟩ ⟨0, trivial⟩ ⟨0, trivial⟩, fun _ _ => rfl, fun M => e M ⟨0, trivial⟩⟩

theorem tendsto_theory (Y : Space P) : Tendsto W.theory Y.rich (W.space Y).rich :=
  le_countableGenerate_iff_of_countableInterFilter.2 <| Set.image_subset_iff.2 fun _ ⟨_, a, b⟩ => (Space.eventually_nef a).mono fun _ h => ⟨_, h, b⟩

variable (T : ι → Sheaves P)

def additiveFunctions : Submodule ℝ (∀ i, (T i).Ob → ℝ) where
  carrier := {t | ∀ i, (T i).Additive (W.Generic (T i)) (t i)}
  zero_mem' _ := by simp [Objects.Additive]
  add_mem' a b i := (a i).add (b i)
  smul_mem' c _ a i := (a i).smul c

def testNorms : Good.Norms P (W.additiveFunctions T) :=
  ⟨fun D t => W.NormLeOffBand T D t.1, (W.norms T).mono, (W.norms T).pos, (W.norms T).add, (W.norms T).smul⟩

def defect (T : Sheaves P) (m b : ℕ) (M : T.Ob) : ℝ := T.mass (T.cone W.τ M) + T.mass (T.cone (b • W.z m) M)

def OnLong (κ D : P → ℝ) (t : ∀ i, (T i).Ob → ℝ) : Prop := ∀ ε > 0, ∃ C ≥ 0, ∃ m, ∀ i (b : ℕ) M, (T i).Kills (b • W.τ) M → (T i).mass ((T i).cone κ M) = 0 →
  (T i).Kills D M → |t i M| ≤ ε * (T i).mass M + C * W.defect (T i) m b M

def BoundOnThickSheaves (κ D h : P → ℝ) (w : ℝ → ℝ) (t : ∀ i, (T i).Ob → ℝ) : Prop := ∀ ε > 0, ∃ C ≥ 0, ∃ m, ∀ i (b : ℕ) M, ∀ B ≥ 0, (T i).Kills (b • W.τ) M →
  (T i).mass ((T i).cone κ M) = 0 → (T i).Kills D M → (∀ δ ∈ Set.Ioc (0 : ℝ) 1, (T i).mass ((T i).cone (δ • h) M) ≤ B * w δ) →
    |t i M| ≤ ε * ((T i).mass M + B) + C * W.defect (T i) m b M

variable {W T} in
theorem OnLong.mono {κ D D' t} (h : W.OnLong T κ D t) (l : ∀ p, 0 < D' p → D' p ≤ D p) : W.OnLong T κ D' t := fun ε p =>
  have ⟨C, q, m, le⟩ := h ε p
  ⟨C, q, m, fun i b M x y k => le i b M x y ((T i).kills_mono k l)⟩

structure IsStrict (T : Sheaves P) (β κ : P → ℝ) : Prop extends W.IsFlat T.Nef where
  eff : T.Eff β
  nef : κ ∈ T.Nef
  nonneg : 0 ≤ κ
  le : W.τ ≤ 2 • β + κ

end FormsAsCovers.Boundary.Long.Ground
