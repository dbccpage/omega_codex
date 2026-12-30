import Gln.GaussianModel.ArthurParameters.ChevalleyGroup.AffineTitsSystem

set_option backward.isDefEq.respectTransparency false
attribute [-simp] zsmul_eq_mul nsmul_eq_mul
noncomputable section
namespace ArthurParameters.Chevalley
open Matrix Cartan
open scoped MatrixGroups
variable {ι n R S : Type} [Fintype ι] [DecidableEq ι] [Fintype n] [DecidableEq n] [CommRing R] [CommRing S] {C : Cartan ι} (G : Chevalley C n)
variable {Δ L Δ' L' K : Type} [CommRing Δ] [CommRing L] [Algebra Δ L] [CommRing Δ'] [CommRing L'] [Algebra Δ' L'] [CommRing K]
  (D : Disc Δ L) (D' : Disc Δ' L') {φ ψ : (ι → ℤ) → ℤ} {hφ : ∀ μ μ', φ (μ + μ') ≤ φ μ + φ μ'} {hψ : ∀ μ μ', ψ (μ + μ') ≤ ψ μ + ψ μ'} {g h : GL n L}

theorem conj_affLift_mem (w : C.AffWeyl) (le : ∀ μ, ψ (w.lin.wt μ) ≤ φ μ + w.lin.wt μ ⬝ᵥ w.shift) (m : g ∈ G.group (D.gauge φ hφ)) :
    G.affLift D w * g * (G.affLift D w)⁻¹ ∈ G.group (D.gauge ψ hψ) := by
  have p := G.conj_lift_mem w.lin (F' := D.gauge (fun μ => φ (w.lin⁻¹.wt μ)) (by simp [hφ])) (by simp [Disc.gauge]) m
  refine ⟨mul_mem (mul_mem (G.affLift_mem D w) m.1) (inv_mem (G.affLift_mem D w)), ?_⟩
  rw [show G.affLift D w * g * (G.affLift D w)⁻¹ = G.cochar w.shift D.τ * (G.lift w.lin * g * (G.lift w.lin)⁻¹) * (G.cochar w.shift D.τ)⁻¹ by
    simp [affLift, mul_assoc], conj_sub_one, ← cochar_neg]
  intro a b
  rw [coe_cochar, coe_cochar, mul_diagonal, diagonal_mul]
  refine D.mul_mem (D.mul_mem (D.zpow_mem _) (p.2 a b) le_rfl) (D.zpow_mem _) ?_
  have := le (w.lin⁻¹.wt (G.wt a - G.wt b))
  simp only [Weyl.wt_inv_wt, sub_dotProduct, dotProduct_neg] at this ⊢; omega

structure Disc.Maps (σ : L →+* L') : Prop where
  map_τ : Units.map (σ : L →* L') D.τ = D'.τ
  integral (c) : ∃ d, σ (algebraMap Δ L c) = algebraMap Δ' L' d

namespace Disc.Maps
variable {D D'} {σ : L →+* L'} (M : D.Maps D' σ)
include M

theorem zpow (k : ℤ) : σ (D.τ ^ k).1 = (D'.τ ^ k).1 := by rw [← M.map_τ, ← map_zpow]; rfl

theorem mem_pow {k c} (m : c ∈ D.pow k) : σ c ∈ D'.pow k := by
  obtain ⟨c, rfl⟩ := D.mem_pow.1 m
  exact D'.mem_pow.2 ((M.integral c).imp fun d e => by rw [map_mul, M.zpow, e])

theorem mem_group (m : g ∈ G.group (D.gauge φ hφ)) : GeneralLinearGroup.map σ g ∈ G.group (D'.gauge φ hφ) := G.map_mem_group σ (fun _ _ => M.mem_pow) m
theorem affLift (w) : GeneralLinearGroup.map σ (G.affLift D w) = G.affLift D' w := by simp [Chevalley.affLift, map_cochar, map_lift, M.map_τ]

theorem pos [D.IsField] [D'.IsField] (m : g ∈ G.scheme L) : G.pos D' (GeneralLinearGroup.map σ g) = G.pos D g := by
  obtain ⟨i, p, j, q, e⟩ := G.inCell_pos D m
  exact InCell.pos_eq ⟨_, M.mem_group G p, _, M.mem_group G q, by rw [← M.affLift, ← map_mul, ← map_mul, ← e]⟩
end Disc.Maps

theorem map_map_fixed {σ : R →+* R} {f : K →+* R} (fix : ∀ c, σ (f c) = f c) (v : GL n K) :
    GeneralLinearGroup.map σ (GeneralLinearGroup.map f v) = .map f v := Units.ext (ext fun _ _ => fix _)

theorem exists_fixed_mul (ν) {σ : R →+* R} {f : K →+* R} (fix : ∀ c, σ (f c) = f c) {F : Gauge ι R} (stable : ∀ μ, ∀ c ∈ F μ, σ c ∈ F μ)
    (lift : ∀ μ c, σ c - c ∈ F μ → ∃ d, c - f d ∈ F μ) {u} (m : u ∈ G.U R ν) (near : u⁻¹ * GeneralLinearGroup.map σ u ∈ G.group F) :
    ∃ v ∈ G.U K ν, ∃ h ∈ G.group F, u = GeneralLinearGroup.map f v * h := by
  suffices ∀ k : ℕ, ∃ v ∈ G.U K ν, ∃ h ∈ G.U R ν, h ∈ G.group F ∧ G.Above ν (k + 1) (((GeneralLinearGroup.map f v)⁻¹ * u * h⁻¹).1 - 1) by
    obtain ⟨k, l⟩ := Finite.exists_le fun p : n × n => ((G.wt p.1 - G.wt p.2) ⬝ᵥ ν).toNat
    obtain ⟨v, p, h, -, q, r⟩ := this k
    exact ⟨v, p, h, q, eq_mul_of_inv_mul_eq (mul_inv_eq_one.1 (Units.ext (ext fun a b => sub_eq_zero.1 (r a b (by have := l (a, b); dsimp only at this; omega)))))⟩
  intro k
  induction k with
  | zero => exact ⟨1, one_mem _, 1, one_mem _, one_mem _, by simpa using ((G.mem_U ν).1 m).2⟩
  | succ k ih =>
    obtain ⟨v, p, h, q, q', r⟩ := ih
    have pos (α) := (C.mem_roots ν α).1
    have nd := C.nodup_roots ν
    have U (c : C.Root → R) := G.prod_mem_U ν pos c
    obtain ⟨c, e⟩ := G.exists_prod ν nd (C.mem_roots ν) (mul_mem (mul_mem (inv_mem (G.map_mem_U ν f p)) m) (inv_mem q))
    generalize C.roots ν = l at *
    have low : ∀ α ∈ l, α.wt ⬝ᵥ ν < k + 1 → c α = 0 := by
      simpa using (G.prod_mem_group ν nd pos (F := .only (k + 1 ≤ · ⬝ᵥ ν) fun _ _ => by simp only [add_dotProduct]; omega)).1
        ⟨(U c).1, fun a b l => e ▸ r a b (not_le.1 l)⟩
    have near : (G.prod l c)⁻¹ * G.prod l (fun α => σ (c α)) ∈ G.group F := by
      convert mul_mem (mul_mem q' near) (inv_mem (G.map_mem_group σ stable q')) using 1
      simp [← map_prod', e, map_map_fixed fix, mul_assoc]
    have (α : C.Root) : ∃ d y, y ∈ F α.wt ∧ (α.wt ⬝ᵥ ν < k + 1 → d = 0 ∧ y = 0) ∧ (α ∈ l → α.wt ⬝ᵥ ν < k + 1 + 1 → c α = f d + y) := by
      by_cases w : α ∈ l ∧ α.wt ⬝ᵥ ν = k + 1
      swap; exact ⟨0, 0, zero_mem _, by simp, fun m _ => by simpa using low α m (by simp [m] at w; omega)⟩
      have x := G.coord_prod ν nd pos w.1 (c := fun α => σ (c α)) (d := c) fun β m l => by simp [low β m (w.2 ▸ l)]
      have s := G.prod_sub_prod ν pos (k := k + 1) (c := fun α => σ (c α)) (d := c) fun β m l => by simp [low β m l]
      have a : G.Above ν (k + 1) ((G.prod l fun α => σ (c α)).1 - (G.prod l c).1) := fun a b l => by
        have := s.2 a b (by omega); rwa [Matrix.sub_apply, s.1 a b l, sub_zero] at this
      have z := G.coord_eq_zero α fun i j e => ((G.mem_U ν).1 (inv_mem (U c))).2.mul a le_rfl i j (by rw [e]; omega)
      rw [sub_mul, one_mul, map_sub, x, sub_eq_zero, mul_sub, Units.inv_mul] at z
      obtain ⟨d, m⟩ := lift α.wt (c α) (z ▸ near.2.coord α)
      exact ⟨d, _, m, by omega, by simp⟩
    choose d y mem zero sum using this
    refine ⟨v * G.prod l d, mul_mem p (G.prod_mem_U ν pos d), G.prod l y * h, mul_mem (U y) q, mul_mem ((G.prod_mem_group ν nd pos).2 fun α _ => mem α) q', ?_⟩
    have s₁ := G.prod_sub_prod ν pos sum
    have s₂ := G.prod_sub_prod ν pos (k := k + 1) (c := fun α => f (d α) + y α) (d := fun α => f (d α)) fun α _ l => by simp [(zero α l).2]
    have s₃ := G.prod_sub_prod ν pos (c := y) (d := fun _ => 0) fun α _ l => (zero α l).2
    simp only [add_sub_cancel_left, sub_zero, show G.prod l (fun _ => (0 : R)) = 1 by simp [prod], Units.val_one] at s₂ s₃
    have x := ((G.mem_U ν).1 (U fun α => f (d α))).2
    have : G.Above ν (k + 1 + 1) ((G.prod l c).1 - (G.prod l fun α => f (d α)).1 * (G.prod l y).1) := fun a b lt => by
      have e₁ := s₁.1 a b lt; have e₂ := s₁.2 a b (by omega); have e₃ := s₂.2 a b lt
      have e₄ := x.of_sub.mul s₃.2 le_rfl a b (by omega); have e₅ := x.mul s₃.1 le_rfl a b (by omega)
      simp only [mul_sub, sub_mul, mul_one, one_mul, Matrix.sub_apply] at e₂ e₃ e₄ e₅ ⊢
      linear_combination e₁ + e₂ + e₃ - e₄ - e₅
    convert (((G.mem_U ν).1 (inv_mem (U fun α => f (d α)))).2.of_sub.mul this le_rfl).mul ((G.mem_U ν).1 (inv_mem (U y))).2.of_sub le_rfl using 1
    · simp
    · simp only [mul_sub, sub_mul, ← Units.val_mul, e, map_mul, map_prod', _root_.mul_inv_rev, mul_assoc, inv_mul_cancel_left, mul_inv_cancel, Units.val_one]

structure Disc.IsFrobenius (σ : L →+* L) (f : K →+* L) : Prop extends D.Maps D σ where
  fix (c) : σ (f c) = f c
  exists_τ : ∃ ϖ, Units.map (f : K →* L) ϖ = D.τ
  lift : ∀ c ∈ D.pow 0, σ c - c ∈ D.pow 1 → ∃ d, c - f d ∈ D.pow 1

def Disc.Bounded (k : ℕ) (g : GL n L) : Prop := ∀ a b, g a b ∈ D.pow (-k)

theorem Disc.Bounded.mul {D : Disc Δ L} {j k} (p : D.Bounded j g) (q : D.Bounded k h) : D.Bounded (j + k) (g * h) :=
  fun a b => sum_mem fun c _ => D.mul_mem (p a c) (q c b)

theorem mem_hyper : g ∈ G.hyper D ↔ g ∈ G.scheme L ∧ D.Bounded 0 g := G.mem_group D.one_mem

def spread : ℕ := Finset.univ.sup fun p : n × n => ((G.wt p.1 - G.wt p.2) ⬝ᵥ C.reg).toNat

namespace Disc.IsFrobenius
variable {D} [D.IsField] {σ : L →+* L} {f : K →+* L} (F : D.IsFrobenius σ f)
include F

theorem lift_pow (k c) (m : σ c - c ∈ D.pow k) : ∃ d, c - f d ∈ D.pow k := by
  obtain ⟨j, p⟩ := D.exists_mem_pow c
  obtain l | l := le_total k j
  · exact ⟨0, by simpa using D.pow_anti l p⟩
  induction k, l using Int.le_induction with
  | base => exact ⟨0, by simpa⟩
  | succ k _ ih =>
    obtain ⟨d, q⟩ := ih (D.pow_anti (by omega) m)
    obtain ⟨e, r⟩ := F.lift _ (D.mul_mem (D.zpow_mem (-k)) q) (by convert D.mul_mem (m := 1) (D.zpow_mem (-k)) m; rw [map_mul, F.zpow, map_sub, F.fix]; ring)
    obtain ⟨ϖ, t⟩ := F.exists_τ
    refine ⟨d + (ϖ ^ k).1 * e, ?_⟩
    convert D.mul_mem (D.zpow_mem k) r le_rfl
    rw [map_add, map_mul, show f (ϖ ^ k).1 = (D.τ ^ k).1 by rw [← t, ← map_zpow]; rfl]
    simp [mul_sub, sub_sub, mul_add]

theorem exists_near (m : g ∈ G.scheme L) {k} (near : D.Bounded k (g⁻¹ * GeneralLinearGroup.map σ g)) :
    ∃ v ∈ G.points K, ∃ h, g = GeneralLinearGroup.map f v * h ∧ D.Bounded (k * G.spread) h ∧ D.Bounded (k * G.spread) h⁻¹ := by
  obtain ⟨ν, u, p, j, q, rfl⟩ := (G.iwasawa _ D C.isRegular_reg m).exists
  obtain ⟨ϖ, t⟩ := F.exists_τ
  have c : G.cochar ν D.τ = .map f (G.cochar ν ϖ) := by rw [map_cochar, t]
  obtain ⟨u, rfl⟩ : ∃ v, u = G.cochar ν D.τ * v * (G.cochar ν D.τ)⁻¹ := ⟨(G.cochar ν D.τ)⁻¹ * u * G.cochar ν D.τ, by group⟩
  have P : G.cochar ν D.τ ∈ G.P L C.reg := by rw [cochar_eq]; exact G.torus_mem_P _ _
  replace p : u ∈ G.U L C.reg := by simpa [mul_assoc] using G.conj_mem_U _ (inv_mem P) p
  have int {j} (q : j ∈ G.hyper D) : D.Bounded 0 j := ((G.mem_hyper D).1 q).2
  replace near : D.Bounded k (u⁻¹ * GeneralLinearGroup.map σ u) := by
    simpa [c, map_map_fixed F.fix, mul_assoc] using ((int q).mul near).mul (int ((G.hyper D).inv_mem (F.mem_group G q)))
  have U := (G.U L _).mul_mem (inv_mem p) (G.map_mem_U _ σ p)
  obtain ⟨v, r, h, s, e⟩ := G.exists_fixed_mul _ F.fix (F := D.gauge (fun μ => -(k * (μ ⬝ᵥ C.reg))) (by simp [mul_add]))
    (fun _ _ => F.mem_pow) (fun _ => F.lift_pow _) p ⟨U.1, fun a b => by
      by_cases l : 0 < (G.wt a - G.wt b) ⬝ᵥ C.reg
      · rw [Matrix.sub_apply, one_apply_ne (by rintro rfl; simp at l), sub_zero]
        exact D.pow_anti (by dsimp only; nlinarith) (near a b)
      · rw [U.2 a b l]; exact zero_mem _⟩
  have bound {h} (s : h ∈ G.group (D.gauge (fun μ => -(k * (μ ⬝ᵥ C.reg))) (by simp [mul_add]))) : D.Bounded (k * G.spread) h := fun a b => by
    have : ((G.wt a - G.wt b) ⬝ᵥ C.reg).toNat ≤ G.spread := Finset.le_sup_of_le (Finset.mem_univ (a, b)) le_rfl
    exact D.pow_anti (by rw [Int.toNat_le] at this; push_cast; nlinarith) (((G.mem_group (by simpa [gauge] using D.one_mem)).1 s).2 a b)
  exact ⟨_, (G.points K).mul_mem (G.cochar_mem ν ϖ) (G.U_le_points _ r), h * j, by simp [e, c, mul_assoc], by simpa using (bound s).mul (int q),
    by simpa using (int (inv_mem q)).mul (bound (inv_mem s))⟩

theorem exists_chamber (m : g ∈ G.scheme L) (near : g⁻¹ * GeneralLinearGroup.map σ g ∈ G.I D) :
    ∃ v ∈ G.points K, ∃ i ∈ G.I D, g = GeneralLinearGroup.map f v * i := by
  have has (a : C.AffRoot) (p : a.root.Pos) : G.HasRoot D (G.U L C.reg) a := fun _ => ⟨0, by rw [affineRootSL2_upper]; exact G.x_mem_U _ _ p _⟩
  obtain ⟨w, u, p, i, q, rfl⟩ := G.exists_inCell D (fun a => (em _).imp (has a) fun l => has _ (Root.neg_pos.2 l)) m
  obtain ⟨ϖ, t⟩ := F.exists_τ
  have := G.conj_affLift_mem D w (ψ := fun μ => (if 0 ≤ w.lin⁻¹.wt μ ⬝ᵥ C.reg then 0 else 1) + μ ⬝ᵥ w.shift)
    (hψ := fun _ _ => by simp only [map_add, add_dotProduct]; omega) (by simp) ((G.I D).mul_mem ((G.I D).mul_mem q near) (inv_mem (F.mem_group G q)))
  obtain ⟨v, r, h, s, rfl⟩ := G.exists_fixed_mul _ F.fix (F := D.gauge _ _) (fun _ _ => F.mem_pow) (fun _ => F.lift_pow _) p
    (Set.mem_of_eq_of_mem (by simp [F.affLift, mul_assoc]) this)
  have c : G.affLift D w⁻¹ * h * (G.affLift D w⁻¹)⁻¹ ∈ G.I D := G.conj_affLift_mem D w⁻¹ (by simp) s
  have e := G.affLift_inv D w⁻¹
  exact ⟨_, (G.points K).mul_mem (G.U_le_points _ r) ((G.points K).mul_mem (G.cochar_mem w.shift ϖ) (G.lift_mem w.lin)), _,
    (G.I D).mul_mem ((G.I D).mul_mem ((G.I D).mul_mem (inv_mem e) c) e) q, by
      rw [map_mul, map_mul, map_cochar, map_lift, t, ← Chevalley.affLift]; simp [mul_assoc]⟩

end Disc.IsFrobenius
end ArthurParameters.Chevalley
