import Gln.GaussianModel.ArthurParameters.ChevalleyGroup.Unipotent

set_option backward.isDefEq.respectTransparency false
attribute [-simp] zsmul_eq_mul nsmul_eq_mul
noncomputable section
namespace ArthurParameters.Cartan
open Matrix
variable {ι : Type} [Fintype ι] [DecidableEq ι] (C : Cartan ι) (ν : ι → ℤ) (i : ι)

def roots : List C.Root := ({α | 0 < α.wt ⬝ᵥ ν} : Finset C.Root).toList

theorem nodup_roots : (C.roots ν).Nodup := Finset.nodup_toList _
@[simp] theorem mem_roots (α) : α ∈ C.roots ν ↔ 0 < α.wt ⬝ᵥ ν := by simp [roots]

def wall : ι → ℤ := C.reg + (C.s i).co C.reg

theorem simple_wall : (C.simple i).wt ⬝ᵥ C.wall i = 0 := by simp [wall, Root.refl_co]; ring

variable {C ν i}
theorem wall_pos {α : C.Root} : 0 < α.wt ⬝ᵥ C.wall i ↔ α.Pos ∧ α ≠ C.simple i := by
  have key {α : C.Root} (p : α.Pos) (ne : α ≠ C.simple i) : 0 < α.wt ⬝ᵥ C.wall i := by
    rw [wall, dotProduct_add, Weyl.dot_co, Root.refl_inv]; exact add_pos p (p.smul ne)
  refine ⟨fun h => ⟨by_contra fun p => ?_, fun e => h.ne' (e ▸ C.simple_wall i)⟩, fun h => key h.1 h.2⟩
  have : 0 ≤ (-α).wt ⬝ᵥ C.wall i := if e : -α = C.simple i then (e ▸ C.simple_wall i).ge else (key (Root.neg_pos.2 p) e).le
  simp at this; omega

theorem IsRegular.eq_one (r : C.IsRegular ν) {w : C.Weyl} (e : w.co ν = ν) : w = 1 := by
  obtain ⟨v, h⟩ := r.exists_weyl
  have : v⁻¹ * w * v = 1 := Weyl.eq_one_of_pos _ fun i => by_contra fun p => (h _ (simple_pos i)).not_gt <| by
    have := h _ (Root.neg_pos.2 p)
    rw [← e] at this
    simpa using this
  simpa [mul_assoc, inv_mul_eq_one] using this
end ArthurParameters.Cartan

namespace ArthurParameters.Chevalley
open Matrix Cartan
open scoped MatrixGroups
variable {ι n R S : Type} [Fintype ι] [DecidableEq ι] [Fintype n] [DecidableEq n] [CommRing R] [CommRing S] {C : Cartan ι} (G : Chevalley C n)
variable (ν : ι → ℤ) {K : Type} [Field K] (w : C.Weyl)

theorem sum_wt : ∑ a, G.wt a ⬝ᵥ ν = 0 := by
  have := G.det_points (G.cochar_mem ν (.mk0 (2 : ℚ) two_ne_zero))
  have e (s : Finset n) : ∏ a ∈ s, (2 : ℚ) ^ (G.wt a ⬝ᵥ ν) = 2 ^ ∑ a ∈ s, G.wt a ⬝ᵥ ν := by
    clear this; induction s using Finset.cons_induction <;> simp [zpow_add₀, *]
  simpa [coe_cochar, e, zpow_eq_one_iff_right₀] using this

variable {ν} in
theorem eq_zero_of_nonneg (h : ∀ a, 0 ≤ G.wt a ⬝ᵥ ν) : ν = 0 := funext fun i => by
  simpa using G.mem_of_wt (AddMonoidHom.mk' (· ⬝ᵥ ν) (by simp)).ker
    (fun a => (Finset.sum_eq_zero_iff_of_nonneg fun a _ => h a).1 (G.sum_wt ν) a (by simp)) (Pi.single i 1)

theorem moves_lift_inv : G.Moves w⁻¹ (G.lift w : GL n R)⁻¹ := by
  obtain ⟨z, e⟩ := G.lift_inv (R := R) w
  exact fun a b ne => G.wt_lift (R := R) _ a b fun f => ne (by rw [e]; simp [coe_torus, f])

theorem conj_sub_one (k g : GL n R) : (k * g * k⁻¹).1 - 1 = k.1 * (g.1 - 1) * k⁻¹.1 := by rw [mul_sub, sub_mul, mul_one, Units.mul_inv]; rfl

theorem conj_lift_mem {F F' : Gauge ι R} (h : ∀ μ, F μ ≤ F' (w.wt μ)) {g} (m : g ∈ G.group F) : G.lift w * g * (G.lift w)⁻¹ ∈ G.group F' := by
  have l := G.points_le_scheme (G.lift_mem (R := R) w)
  refine ⟨mul_mem (mul_mem l m.1) (inv_mem l), fun a b => ?_⟩
  rw [conj_sub_one,
    ← G.map_lift w (Int.castRingHom R), ← map_inv]
  simp only [mul_apply, Finset.sum_mul, coe_map, map_apply, eq_intCast]
  refine sum_mem fun c _ => sum_mem fun d _ => ?_
  by_cases p : (G.lift w : GL n ℤ) a d = 0
  · simp [p]
  by_cases q : (G.lift w : GL n ℤ)⁻¹ c b = 0
  · rw [q]; simp
  rw [← zsmul_eq_mul', ← zsmul_eq_mul]
  exact zsmul_mem (zsmul_mem (by simpa [G.wt_lift w a d p, G.moves_lift_inv w c b q] using h _ (m.2 d c)) _) _

theorem conj_lift_mem_U {g} (m : g ∈ G.U R ν) : G.lift w * g * (G.lift w)⁻¹ ∈ G.U R (w.co ν) :=
  G.conj_lift_mem w (fun μ c => by simp) m

variable (R) in
def Peels : Prop := ∀ ν, ∀ g ∈ G.points R ⊓ G.U R ν, ∃ c, G.prod (C.roots ν) c = g

theorem peels_rat : G.Peels ℚ := fun ν _ m => G.exists_prod_rat ν (C.nodup_roots ν) (C.mem_roots ν) m.1 m.2

theorem prod_split {l : List C.Root} (h : ∀ α ∈ l, α.Pos) (c i) : ∃ d, ∃ q ∈ G.U R (C.wall i), G.prod l c = G.x (C.simple i) d * q := by
  induction l with
  | nil => exact ⟨0, 1, one_mem _, by simp⟩
  | cons α l ih =>
    rw [List.forall_mem_cons] at h
    obtain ⟨d, q, m, e⟩ := ih h.2
    obtain rfl | ne := eq_or_ne α (C.simple i)
    · exact ⟨c (C.simple i) + d, q, m, by simp [e, x_add, mul_assoc]⟩
    · exact ⟨d, _, mul_mem (G.conj_mem_U _ (inv_mem (G.x_mem_P _ _ (C.simple_wall i).ge d)) (G.x_mem_U α _ (wall_pos.2 ⟨h.1, ne⟩) (c α))) m,
        by simp [e, mul_assoc]⟩

namespace Peels
variable {G}

theorem mul_N (h : G.Peels R) {u} (m : u ∈ G.points R ⊓ G.U R C.reg) (i) :
    ∃ c, ∃ u' ∈ G.points R ⊓ G.U R C.reg, u * G.N i = G.x (C.simple i) c * G.N i * u' := by
  obtain ⟨c, rfl⟩ := h _ _ m
  obtain ⟨d, q, k, e⟩ := G.prod_split (fun α => (C.mem_roots _ α).1) c i
  have p : q ∈ G.points R := (mul_mem_cancel_left (G.x_mem _ _)).1 (e ▸ G.prod_mem_points)
  obtain ⟨c', f⟩ := h (C.wall i) ((G.N i)⁻¹ * q * G.N i) ⟨mul_mem (mul_mem ((G.points R).inv_mem (G.N_mem i)) p) (G.N_mem i),
    G.conj_mem_U _ (inv_mem (G.sl_weyl (R := R) i ▸ G.sl_mem_P _ _ (C.simple_wall i) _)) k⟩
  exact ⟨d, G.prod _ c', ⟨G.prod_mem_points, G.prod_mem_U _ (fun α m => (wall_pos.1 ((C.mem_roots (C.wall i) α).1 m)).1) _⟩,
    by simp [e, f, mul_assoc]⟩

theorem exists_cell (h : G.Peels K) (H : Subgroup (GL n K)) (t : ∀ z, G.torus z ∈ H) (half : ∀ α, (∀ c, G.x α c ∈ H) ∨ ∀ c, G.x (-α) c ∈ H)
    {g} (m : g ∈ G.points K) : ∃ b ∈ H, ∃ w, ∃ u ∈ G.points K ⊓ G.U K C.reg, g = b * G.lift w * u := by
  have x (i) (c : K) : G.x (C.simple i) c ∈ G.points K ⊓ G.U K C.reg := ⟨G.x_mem _ _, G.x_mem_U _ _ (simple_pos i) _⟩
  refine G.points_induction m ?_ ?_ ?_
  · obtain ⟨z, e⟩ := G.lift_one (R := K)
    exact ⟨_, inv_mem (t z), 1, 1, one_mem _, by simp [e]⟩
  · rintro _ i c ⟨b, p, w, u, q, rfl⟩
    exact ⟨b, p, w, _, mul_mem q (x i c), mul_assoc _ _ _⟩
  rintro _ i ⟨b, p, w, u, q, rfl⟩
  obtain ⟨c, u', q, e⟩ := h.mul_N q i
  suffices ∃ b ∈ H, ∃ v, ∃ u ∈ G.points K ⊓ G.U K C.reg, G.lift w * (G.x (C.simple i) c * G.N i) = b * G.lift v * u by
    obtain ⟨b', p', v, u, q', f⟩ := this
    exact ⟨_, mul_mem p p', v, _, mul_mem q' q, by rw [mul_assoc, e]; simpa only [mul_assoc] using congr(b * $f * u')⟩
  by_cases! k : c = 0 ∨ ∀ c, G.x (w • C.simple i) c ∈ H
  · obtain ⟨⟨ε, e⟩, z, f⟩ := And.intro (G.lift_mul_x (R := K) (C.simple i) w) (G.lift_mul_N (R := K) w i)
    refine ⟨G.x (w • C.simple i) (ε.1 * c) * _, mul_mem (by obtain k | k := k <;> simp [k]) (t (weylAct z (w * C.s i))), w * C.s i, 1, one_mem _, ?_⟩
    rw [← mul_assoc, e, mul_assoc, f, lift_mul_torus]; simp [mul_assoc]
  obtain ⟨ε, e⟩ := G.lift_mul_x (R := K) (-C.simple i) w
  rw [← sl_weyl, ← sl_upper, ← map_mul, SL2.gauss (m := SL2.upper c * SL2.weyl) (-.mk0 c k.1) (by simp), map_mul, map_mul, sl_lower,
    sl_diag, cochar_eq, ← mul_assoc, ← mul_assoc, e, mul_assoc _ (G.lift w), lift_mul_torus, ← mul_assoc _ _ (G.lift w), Root.smul_neg]
  exact ⟨_, mul_mem ((half _).resolve_left (not_forall.2 k.2) _) (t _), w, _, x i _, rfl⟩

theorem bruhat (h : G.Peels K) {ν ν'} (r : C.IsRegular ν) (r' : C.IsRegular ν') {g} (m : g ∈ G.points K) :
    ∃ u ∈ G.points K ⊓ G.U K ν, ∃ w z, ∃ u' ∈ G.points K ⊓ G.U K ν', g = u * G.lift w * G.torus z * u' := by
  have conj (z) {u} (m : u ∈ G.points K ⊓ G.U K ν) : G.torus z * u * (G.torus z)⁻¹ ∈ G.points K ⊓ G.U K ν :=
    ⟨mul_mem (mul_mem (G.torus_mem z) m.1) ((G.points K).inv_mem (G.torus_mem z)), G.conj_mem_U ν (G.torus_mem_P ν z) m.2⟩
  let H : Subgroup (GL n K) :=
    { carrier := {g | ∃ u ∈ G.points K ⊓ G.U K ν, ∃ z, g = u * G.torus z}
      one_mem' := ⟨1, one_mem _, 1, by simp⟩
      mul_mem' := fun ⟨u, p, y, e⟩ ⟨v, q, z, f⟩ => ⟨_, mul_mem p (conj y q), y * z, by simp [e, f, mul_assoc]⟩
      inv_mem' := fun ⟨u, p, z, e⟩ => ⟨_, conj z⁻¹ (inv_mem p), z⁻¹, by simp [e, mul_assoc]⟩ }
  have x (α : C.Root) (p : 0 < α.wt ⬝ᵥ ν) (c) : G.x α c ∈ H := ⟨_, ⟨G.x_mem α c, G.x_mem_U α ν p c⟩, 1, by simp⟩
  obtain ⟨v, pos⟩ := r'.exists_weyl
  obtain ⟨_, ⟨u, p, z, rfl⟩, w, u', q, e⟩ := h.exists_cell H (fun z => ⟨1, one_mem _, z, by simp⟩)
    (fun α => (r α).symm.lt_or_gt.imp (x α) fun l => x _ (by simpa)) (mul_mem m (G.lift_mem v))
  obtain ⟨⟨z₁, e₁⟩, z₂, e₂⟩ := And.intro (G.lift_inv (R := K) v) (G.lift_mul_lift (R := K) v⁻¹ w)
  refine ⟨u, p, w * v⁻¹, weylAct z (w * v⁻¹)⁻¹ * z₂ * z₁, MulAut.conj (G.lift v) u', ?_, ?_⟩
  · obtain ⟨c, rfl⟩ := h _ _ q
    refine G.prod_mem (H := (G.points K ⊓ G.U K ν').comap (MulAut.conj (G.lift v)).toMonoidHom) fun α m => ?_
    obtain ⟨ε, e⟩ := G.lift_mul_x (R := K) α v
    simp [e, x_mem, G.x_mem_U _ _ (pos α ((C.mem_roots _ α).1 m))]
  · have : G.lift (w * v⁻¹) * G.torus (weylAct z (w * v⁻¹)⁻¹ * z₂ * z₁) = G.torus z * (G.lift w * (G.lift v)⁻¹) := by
      rw [e₁, ← mul_assoc (G.lift w), e₂]; simp only [map_mul, ← mul_assoc, torus_mul_lift]
    rw [mul_assoc u, this, eq_mul_inv_of_mul_eq e]; simp [mul_assoc]

end Peels
end ArthurParameters.Chevalley
