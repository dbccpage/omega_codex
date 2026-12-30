import Gln.GaussianModel.ArthurParameters.ChevalleyGroup.EntrySubgroups

set_option backward.isDefEq.respectTransparency false
attribute [-simp] zsmul_eq_mul nsmul_eq_mul
noncomputable section
namespace ArthurParameters.Chevalley
open Matrix Cartan
open scoped MatrixGroups
variable {ι n R S : Type} [Fintype ι] [DecidableEq ι] [Fintype n] [DecidableEq n] [CommRing R] [CommRing S] {C : Cartan ι} (G : Chevalley C n)
variable (ν : ι → ℤ) {X Y : Matrix n n R} {j k : ℤ} {l : List C.Root} {c d : C.Root → R} {g : GL n R}

def Above (k : ℤ) (X : Matrix n n R) : Prop := ∀ a b, (G.wt a - G.wt b) ⬝ᵥ ν < k → X a b = 0

theorem mem_U : g ∈ G.U R ν ↔ g ∈ G.scheme R ∧ G.Above ν 1 (g.1 - 1) :=
  and_congr_right' (forall₂_congr fun _ _ => imp_congr_left (by dsimp only; omega))

theorem mem_P_iff : g ∈ G.P R ν ↔ g ∈ G.scheme R ∧ G.Above ν 0 g.1 :=
  (G.mem_group (by simp)).trans (and_congr_right' (forall₂_congr fun _ _ => imp_congr_left not_le))

namespace Above
variable {G ν}
theorem add (p : G.Above ν k X) (q : G.Above ν k Y) : G.Above ν k (X + Y) := fun a b h => by simp [p a b h, q a b h]

theorem mul {m} (p : G.Above ν j X) (q : G.Above ν k Y) (le : m ≤ j + k := by omega) : G.Above ν m (X * Y) := fun a b h =>
  Finset.sum_eq_zero fun c _ => by
    by_cases e : (G.wt a - G.wt c) ⬝ᵥ ν < j
    exacts [mul_eq_zero_of_left (p a c e) _, mul_eq_zero_of_right _ (q c b (by simp only [sub_dotProduct] at *; omega))]

theorem of_sub (p : G.Above ν 1 (X - 1)) : G.Above ν 0 X := fun a b h => by
  simpa [one_apply_ne (show a ≠ b by rintro rfl; simp at h)] using p a b (by omega)

theorem diag (p : G.Above ν 1 (X - 1)) (a) : X a a = 1 := by simpa [sub_eq_zero] using p a a (by simp)

theorem of_homog {μ} {X : Matrix n n ℤ} (h : Homog G.wt μ X) {c : R} (z : μ ⬝ᵥ ν < k → c = 0) : G.Above ν k (c • intMap R X) := fun a b l => by
  by_cases e : X a b = 0
  · simp [e]
  · simp [z (h a b e ▸ l)]
end Above

def prod (l : List C.Root) (c : C.Root → R) : GL n R := (l.map fun α => G.x α (c α)).prod

@[simp] theorem prod_nil : G.prod [] c = 1 := rfl
@[simp] theorem prod_cons (α) : G.prod (α :: l) c = G.x α (c α) * G.prod l c := rfl
theorem prod_mem {H : Subgroup (GL n R)} (h : ∀ α ∈ l, G.x α (c α) ∈ H) : G.prod l c ∈ H := list_prod_mem (by simpa)
theorem prod_mem_points : G.prod l c ∈ G.points R := G.prod_mem fun _ _ => G.x_mem _ _
theorem prod_mem_U (h : ∀ α ∈ l, 0 < α.wt ⬝ᵥ ν) (c) : G.prod l c ∈ G.U R ν := G.prod_mem fun α m => G.x_mem_U α ν (h α m) _
theorem prod_congr (h : ∀ α ∈ l, c α = d α) : G.prod l c = G.prod l d := congrArg List.prod (List.map_congr_left fun α m => by rw [h α m])
theorem map_prod' (f : R →+* S) : GeneralLinearGroup.map f (G.prod l c) = G.prod l fun α => f (c α) := by induction l <;> simp [map_x, *]

theorem prod_sub_prod (h : ∀ α ∈ l, 0 < α.wt ⬝ᵥ ν) (e : ∀ α ∈ l, α.wt ⬝ᵥ ν < k → c α = d α) :
    G.Above ν k (l.map fun α => (c α - d α) • intMap R (G.E α)).sum ∧
      G.Above ν (k + 1) ((G.prod l c).1 - (G.prod l d).1 - (l.map fun α => (c α - d α) • intMap R (G.E α)).sum) := by
  induction l with
  | nil => simp [Above]
  | cons α l ih =>
    rw [List.forall_mem_cons] at h e
    obtain ⟨s, r⟩ := ih h.2 e.2
    have z : G.Above ν k ((c α - d α) • intMap R (G.E α)) := .of_homog (G.homog_E α) fun l => sub_eq_zero.2 (e.1 l)
    have y : G.Above ν (k + 1) ((G.x α (c α - d α)).1 - 1 - (c α - d α) • intMap R (G.E α)) := fun a b l => by
      rw [x_sub_one, add_sub_cancel_left, Matrix.sum_apply]
      refine Finset.sum_eq_zero fun j _ => Above.of_homog ((G.homog_E α).dpow _) (fun l => ?_) a b l
      rw [smul_dotProduct, nsmul_eq_mul] at l
      simp [e.1 (by push_cast at l; nlinarith [h.1])]
    have x (c : R) := ((G.mem_U ν).1 (G.x_mem_U α ν h.1 c)).2
    have q := ((G.mem_U ν).1 (G.prod_mem_U ν h.2 d)).2
    refine ⟨z.add s, ?_⟩
    convert Above.add (k := k + 1) (((((x (c α)).mul s).add ((x (c α)).of_sub.mul r)).add
      (((x (d α)).of_sub.mul y le_rfl).mul q.of_sub)).add (((x (d α)).mul z le_rfl).mul q.of_sub)) (z.mul q) using 1
    simp only [prod_cons, List.map_cons, List.sum_cons, Units.val_mul, show G.x α (c α) = G.x α (d α) * G.x α (c α - d α) by simp [← x_add]]
    generalize (c α - d α) • intMap R (G.E α) = Z
    noncomm_ring

theorem coord_prod (nd : l.Nodup) (h : ∀ α ∈ l, 0 < α.wt ⬝ᵥ ν) {α} (m : α ∈ l) (e : ∀ β ∈ l, β.wt ⬝ᵥ ν < α.wt ⬝ᵥ ν → c β = d β) :
    G.coord α ((G.prod l c).1 - (G.prod l d).1) = c α - d α := by
  have := G.coord_eq_zero α fun a b f => (G.prod_sub_prod ν h e).2 a b (by simp [f])
  rw [map_sub, sub_eq_zero, ← List.sum_toFinset _ nd] at this
  simpa [coord_E, m] using this

theorem root_induction {P : C.Root → Prop} (h : ∀ α, (∀ β : C.Root, β.wt ⬝ᵥ ν < α.wt ⬝ᵥ ν → P β) → P α) (α) : P α := by_contra fun no =>
  have ⟨β, m, l⟩ := Set.exists_min_image {α | ¬P α} (·.wt ⬝ᵥ ν) (Set.toFinite _) ⟨α, no⟩
  m (h β fun γ p => by_contra fun q => (l γ q).not_gt p)

theorem prod_inj {l : List C.Root} (nd : l.Nodup) (h : ∀ α ∈ l, 0 < α.wt ⬝ᵥ ν) {c d : C.Root → R} (e : G.prod l c = G.prod l d) :
    ∀ α ∈ l, c α = d α :=
  root_induction ν fun α ih m => sub_eq_zero.1 (by rw [← G.coord_prod ν nd h m fun β m l => ih β l m, e]; simp)

theorem prod_mem_group {l : List C.Root} (nd : l.Nodup) (h : ∀ α ∈ l, 0 < α.wt ⬝ᵥ ν) {F : Gauge ι R} {c} :
    G.prod l c ∈ G.group F ↔ ∀ α ∈ l, c α ∈ F α.wt := by
  refine ⟨fun p => root_induction ν fun α ih m => ?_, fun p => G.prod_mem fun α m => (G.x_mem_group α).2 (p α m)⟩
  let d (β : C.Root) := if β.wt ⬝ᵥ ν < α.wt ⬝ᵥ ν then c β else 0
  have q : G.prod l d ∈ G.group F := G.prod_mem fun β m => (G.x_mem_group β).2 (by unfold d; split_ifs with l; exacts [ih β l m, zero_mem _])
  have := (p.2.sub q.2).coord α
  rw [sub_sub_sub_cancel_right, G.coord_prod ν nd h m (by simp +contextual [d])] at this
  simpa [d] using this

def coords (l : List C.Root) (X : Matrix n n R) : ℕ → C.Root → R
  | 0 => 0
  | m + 1 => fun α => coords l X m α + G.coord α (X - (G.prod l (coords l X m)).1)

theorem map_coords (f : R →+* S) (m α) : f (G.coords l X m α) = G.coords l (X.map f) m α := by
  induction m generalizing α with
  | zero => simp [coords]
  | succ m ih => simp only [coords, map_add, map_sub, map_coord, ← coe_map, map_prod', ih]

theorem coords_prod (nd : l.Nodup) (h : ∀ α ∈ l, 0 < α.wt ⬝ᵥ ν) (m : ℕ) : ∀ α ∈ l, α.wt ⬝ᵥ ν ≤ m → G.coords l (G.prod l c).1 m α = c α := by
  induction m with
  | zero => exact fun α m l => ((h α m).not_ge l).elim
  | succ k ih => intro α m l; simp only [coords]; rw [G.coord_prod ν nd h m fun β m _ => (ih β m (by omega)).symm, add_sub_cancel]

theorem isVec_leading {g} (m : g ∈ G.points ℚ) (u : g ∈ G.U ℚ ν) {μ} (pos : 0 < μ ⬝ᵥ ν) (h : G.Above ν (μ ⬝ᵥ ν) (g.1 - 1)) :
    Lie.IsVec G μ (G.part μ (g.1 - 1)) := by
  have H : Lie.H G ν ∈ Lie.algebra G := Submodule.mem_sup_left (Lie.H_mem G ν)
  set Z := Lie.H G ν * (g.1 - 1) - (g.1 - 1) * Lie.H G ν
  have z (a b) : Z a b = ((G.wt a - G.wt b) ⬝ᵥ ν : ℤ) * (g.1 - 1) a b := by
    simp only [Z, Lie.H, Matrix.sub_apply, diagonal_mul, mul_diagonal, sub_dotProduct, Int.cast_sub]; ring
  have p : G.Above ν (μ ⬝ᵥ ν) Z := fun a b l => by rw [z, h a b l, mul_zero]
  have e : Lie.H G ν - g.1 * Lie.H G ν * g⁻¹.1 = Z + Z * (g⁻¹.1 - 1) := by
    simp only [Z, mul_sub, sub_mul, mul_assoc, Units.mul_inv, mul_one, one_mul]; abel
  convert Lie.isVec_part (Submodule.smul_mem _ ((μ ⬝ᵥ ν : ℤ) : ℚ)⁻¹ (sub_mem H (Lie.conj_mem G m H))) μ using 1
  ext a b
  rw [part_apply, part_apply]
  split_ifs with f
  · rw [e, Matrix.smul_apply, Matrix.add_apply, p.mul ((G.mem_U ν).1 (inv_mem u)).2 le_rfl a b (by simp [f]), z, f, add_zero, smul_eq_mul,
      inv_mul_cancel_left₀ (Int.cast_ne_zero.2 pos.ne')]
  · rfl

theorem exists_prod_rat (nd : l.Nodup) (h : ∀ α, α ∈ l ↔ 0 < α.wt ⬝ᵥ ν) {g} (m : g ∈ G.points ℚ) (u : g ∈ G.U ℚ ν) : ∃ c, G.prod l c = g := by
  have pos (α) := (h α).1
  suffices ∀ k : ℕ, ∃ c, G.Above ν (k + 1) (g.1 - (G.prod l c).1) by
    obtain ⟨k, l⟩ := Finite.exists_le fun p : n × n => ((G.wt p.1 - G.wt p.2) ⬝ᵥ ν).toNat
    exact (this k).imp fun c p => .symm (Units.ext (ext fun a b => sub_eq_zero.1 (p a b (by have := l (a, b); dsimp only at this; omega))))
  intro k
  induction k with
  | zero => exact ⟨0, by simpa [prod] using ((G.mem_U ν).1 u).2⟩
  | succ k ih =>
    obtain ⟨c, p⟩ := ih
    set X := g.1 - (G.prod l c).1
    have v := inv_mem (G.prod_mem_U ν pos c)
    have q := ((G.mem_U ν).1 v).2
    have vec (μ) (e : μ ⬝ᵥ ν = k + 1) : Lie.IsVec G μ (G.part μ X) := by
      have f : ((G.prod l c)⁻¹ * g).1 - 1 = (G.prod l c)⁻¹.1 * X := by rw [mul_sub, Units.inv_mul]; rfl
      convert G.isVec_leading ν (mul_mem (inv_mem G.prod_mem_points) m) (mul_mem v u) (μ := μ) (by omega) (by rw [f]; exact q.of_sub.mul p) using 1
      ext a b
      refine ite_congr rfl (fun w => ?_) fun _ => rfl
      have := q.mul p le_rfl a b (by rw [w]; omega)
      rwa [sub_mul, one_mul, Matrix.sub_apply, sub_eq_zero, ← f, eq_comm] at this
    refine ⟨fun α => c α + G.coord α X, fun a b lt => ?_⟩
    have r := (G.prod_sub_prod ν (k := k + 1) (c := fun α => c α + G.coord α X) (d := c) pos fun α _ l =>
      add_eq_left.2 (G.coord_eq_zero α fun a b e => p a b (e ▸ l)))
    simp only [add_sub_cancel_left, ← List.sum_toFinset _ nd] at r
    suffices X a b = (∑ α ∈ l.toFinset, G.coord α X • intMap ℚ (G.E α)) a b by
      have r := r.2 a b (by omega)
      simp only [X, Matrix.sub_apply] at *; linarith
    by_cases e : (G.wt a - G.wt b) ⬝ᵥ ν = k + 1
    swap; rw [p a b (by omega), r.1 a b (by omega)]
    have x : X a b = G.part (G.wt a - G.wt b) X a b := by simp [part_apply]
    have z (β : C.Root) (ne : β.wt ≠ G.wt a - G.wt b) : (G.coord β X • intMap ℚ (G.E β)) a b = 0 := by simp [(G.homog_E β).eq_zero ne.symm]
    generalize G.wt a - G.wt b = μ at *
    rw [Matrix.sum_apply, x]
    by_cases! root : ∃ α : C.Root, α.wt = μ
    · obtain ⟨α, rfl⟩ := root
      obtain ⟨q, f : _ = q • intMap ℚ (G.E α)⟩ := (vec _ e).line (G.isTriple α).e fun z : intMap ℚ (G.E α) = 0 => by
        simpa [z] using G.coord_E (R := ℚ) α α
      have : G.coord α (X - G.part α.wt X) = 0 := G.coord_eq_zero α (by simp +contextual [part_apply])
      rw [Finset.sum_eq_single_of_mem α (by simp [h, e]) fun β _ ne => z β (Root.wt_injective.ne ne), f]
      simp_all [coord_E, sub_eq_zero]
    · rw [Finset.sum_eq_zero fun β _ => z β (root β), not_imp_comm.1 (fun ne => (vec μ e).root ne (by rintro rfl; simp at e; omega)) (by simpa)]
      rfl

theorem exists_prod_of_maps {J : Type} (f : J → R →+* ℚ) (inj : ∀ c, (∀ j, f j c = 0) → c = 0) (nd : l.Nodup) (h : ∀ α, α ∈ l ↔ 0 < α.wt ⬝ᵥ ν)
    (m : ∀ j, GeneralLinearGroup.map (f j) g ∈ G.points ℚ ⊓ G.U ℚ ν) : ∃ c, G.prod l c = g := by
  obtain ⟨k, le⟩ := Finite.exists_le fun α : C.Root => (α.wt ⬝ᵥ ν).toNat
  refine ⟨G.coords l g.1 k, Units.ext (ext fun a b => sub_eq_zero.1 (inj _ fun j => ?_))⟩
  obtain ⟨c, e⟩ := G.exists_prod_rat ν nd h (m j).1 (m j).2
  suffices GeneralLinearGroup.map (f j) (G.prod l (G.coords l g.1 k)) = .map (f j) g by rw [map_sub, sub_eq_zero]; exact congr($this a b)
  simp only [map_prod', map_coords, ← coe_map, ← e]
  exact G.prod_congr fun α m => G.coords_prod ν nd (fun α => (h α).1) k α m (by simpa using le α)

end ArthurParameters.Chevalley
