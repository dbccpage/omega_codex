import Gln.GaussianModel.ArthurParameters.ChevalleyGroup.LieSerreTheorem

set_option backward.isDefEq.respectTransparency false
attribute [-simp] zsmul_eq_mul nsmul_eq_mul
noncomputable section
namespace ArthurParameters.Chevalley
open Matrix Cartan
open scoped MatrixGroups
variable {ι n R S : Type} [Fintype ι] [DecidableEq ι] [Fintype n] [DecidableEq n] [CommRing R] [CommRing S] {C : Cartan ι} (G : Chevalley C n)
variable (α β : C.Root) (w : C.Weyl) (ν : ι → ℤ) (f : R →+* S)

@[irreducible] def triple : Triple n := if α.Pos then (Lie.exists_triple G α).choose else (Lie.exists_triple G (-α)).choose.symm

theorem isTriple : Lie.IsTriple G α (G.triple α) := by
  unfold triple; split_ifs
  exacts [(Lie.exists_triple G α).choose_spec.1, by simpa only [neg_neg] using (Lie.exists_triple G (-α)).choose_spec.1.symm]

theorem triple_neg : G.triple (-α) = (G.triple α).symm := by by_cases h : α.Pos <;> simp [triple, h]
theorem triple_simple (i) : G.triple (C.simple i) = G.simpleTriple i := by
  rw [triple, ite_eq_left (simple_pos i)]; exact (Lie.exists_triple G _).choose_spec.2 i rfl

def E : Matrix n n ℤ := (G.triple α).e
def sl : SL(2, R) →* GL n R := (G.triple α).sl
def x (c : R) : GL n R := G.sl α (SL2.upper c)

theorem E_neg : G.E (-α) = (G.triple α).f := by rw [E, triple_neg]; rfl
theorem E_simple (i) : G.E (C.simple i) = G.e i := by rw [E, triple_simple]; rfl
theorem E_neg_simple (i) : G.E (-C.simple i) = G.f i := by rw [E_neg, triple_simple]; rfl
theorem homog_E : Homog G.wt α.wt (G.E α) := (G.isTriple α).e.int
theorem wt_E (a b) : G.E α a b ≠ 0 → G.wt a - G.wt b = α.wt := G.homog_E α a b
theorem divided_E : Divided (G.E α) := (G.triple α).divided
theorem lie_E : G.E α * G.E (-α) - G.E (-α) * G.E α = diagonal (G.wt · ⬝ᵥ α.co) := by rw [E_neg, E, Triple.lie, (G.isTriple α).h]

theorem x_eq (c : R) : G.x α c = (G.triple α).x c := Triple.sl_upper _ c
theorem coe_x (c : R) : (G.x α c).1 = exp (G.E α) c := by rw [x_eq]; rfl
theorem x_add (c d : R) : G.x α (c + d) = G.x α c * G.x α d := by simp [x, SL2.upper_add]
@[simp] theorem x_zero : G.x α (0 : R) = 1 := by simp [x]
theorem x_neg (c : R) : G.x α (-c) = (G.x α c)⁻¹ := eq_inv_of_mul_eq_one_left (by simp [← x_add])
theorem sl_upper (c : R) : G.sl α (SL2.upper c) = G.x α c := rfl
theorem sl_lower (c : R) : G.sl α (SL2.lower c) = G.x (-α) c := by rw [x_eq, triple_neg, sl, Triple.sl_lower]
theorem sl_diag (z : Rˣ) : G.sl α (SL2.diag z) = G.cochar α.co z := by rw [sl, Triple.sl_diag, Triple.d, (G.isTriple α).h]; rfl
theorem sl_weyl (i) : G.sl (C.simple i) SL2.weyl = (G.N i : GL n R) := by rw [sl, triple_simple, Triple.sl_weyl, N]

theorem map_sl (m) : GeneralLinearGroup.map f (G.sl α m) = G.sl α (Matrix.SpecialLinearGroup.map f m) := Units.ext (Triple.map_mat _ f m)
theorem map_x (c) : GeneralLinearGroup.map f (G.x α c) = G.x α (f c) := by simp [x, map_sl]
theorem map_N (i) : GeneralLinearGroup.map f (G.N i) = G.N i := by simp [← sl_weyl, map_sl]

theorem torus_mul_sl (z) (m : SL(2, R)) : G.torus z * G.sl α m = G.sl α (SL2.twist (char α.wt z) m) * G.torus z :=
  Triple.diag_mul_sl _ (z := fun a => char (G.wt a) z) (fun a b ne => by simp [← char_add, ← G.wt_E α a b ne])
    (fun a b ne => by rw [← char_neg, ← char_add, ← (G.isTriple α).f.int a b ne]; simp) m

theorem torus_mul_x (z : ι → Rˣ) (c : R) : G.torus z * G.x α c = G.x α (char α.wt z * c) * G.torus z := by simp [x, torus_mul_sl]
theorem sl_mul_torus (z) (m : SL(2, R)) : G.sl α m * G.torus z = G.torus z * G.sl α (SL2.twist (char α.wt z)⁻¹ m) := by
  simp [torus_mul_sl, SL2.twist_twist]
theorem x_mul_torus (z : ι → Rˣ) (c : R) : G.x α c * G.torus z = G.torus z * G.x α ((char α.wt z)⁻¹.1 * c) := by simp [torus_mul_x]

def word (l : List ι) : GL n R := (l.map G.N).prod

@[simp] theorem word_nil : (G.word [] : GL n R) = 1 := rfl
@[simp] theorem word_cons (i l) : (G.word (i :: l) : GL n R) = G.N i * G.word l := rfl
@[simp] theorem word_append (k l) : (G.word (k ++ l) : GL n R) = G.word k * G.word l := by simp [word]

theorem moves_word (l : List ι) : G.Moves (l.map C.s).prod (G.word l : GL n R) := by
  induction l with
  | nil => exact G.moves_one
  | cons i l ih => exact (G.moves_N i).mul ih

theorem word_mul_x (l : List ι) : ∃ ε : ℤˣ, ∀ c : R, ∀ β ∈ ({α, -α} : Set _), SemiconjBy (G.word l) (G.x β c) (G.x ((l.map C.s).prod • β) (ε.1 * c)) := by
  induction l with
  | nil => exact ⟨1, by simp⟩
  | cons i l ih =>
    obtain ⟨ε, h⟩ := ih
    simp only [List.map_cons, List.prod_cons, mul_smul]
    generalize (l.map C.s).prod = w at *
    obtain ⟨T, t, p, q⟩ := (G.isTriple (w • α)).conj i
    obtain ⟨δ, e, f⟩ := (G.isTriple _).unique t
    refine ⟨δ * ε, fun c β m => SemiconjBy.mul_left (Units.ext ?_) (h c β m)⟩
    simp only [Units.val_mul, coe_x, Int.cast_mul, mul_assoc]
    rw [N, Triple.coe_w]
    refine (G.divided_E _).semiconj (G.divided_E _) ?_ _
    obtain rfl | rfl := m
    · exact e ▸ p
    · simp only [Root.smul_neg, E_neg]; exact f ▸ q

variable {α β} in
theorem mul_sl_weyl {g : GL n R} {ε : ℤˣ} (p : ∀ c : R, SemiconjBy g (G.x α c) (G.x β (ε.1 * c)))
    (q : ∀ c : R, SemiconjBy g (G.x (-α) c) (G.x (-β) (ε.1 * c))) : ∃ u, g * G.sl α SL2.weyl = G.sl β (SL2.diag u * SL2.weyl) * g := by
  use Units.map (Int.castRingHom R) ε
  rw [SL2.diag_mul_weyl, SL2.weyl_eq]
  simpa [sl_upper, sl_lower] using (((p 1).mul_right (q (-1))).mul_right (p 1)).eq

theorem word_mem_torus (l : List ι) : (l.map C.s).prod = 1 → (G.word l : GL n R) ∈ G.torus.range := by
  refine word_induction (s := C.s) (P := fun l => (l.map C.s).prod = 1 → (G.word l : GL n R) ∈ G.torus.range)
    (fun _ _ => Root.Pos.smul) simple_pos (fun _ => one_mem _) (fun l i p _ e => ?_) (fun l₁ j l₂ i e h o => ?_) l
  · rw [show (l.map C.s).prod = C.s i by simpa [mul_eq_one_iff_eq_inv] using e] at p
    simp at p
  have : C.s j = _ := e ▸ Root.refl_smul _ _
  obtain ⟨ε, k⟩ := G.word_mul_x (R := R) (C.simple i) l₂
  obtain ⟨u, k⟩ := G.mul_sl_weyl (fun c => e ▸ k c _ (.inl rfl)) fun c => by simpa only [Root.smul_neg, e] using k c _ (.inr rfl)
  have d : SL2.weyl * (SL2.diag u * SL2.weyl) = SL2.diag (-u⁻¹) := by apply SL2.ext <;> simp
  simp only [word_append, word_cons, word_nil, mul_one, mul_assoc, ← sl_weyl, k]
  rw [← mul_assoc (G.sl _ _), ← map_mul, d, sl_diag, cochar_eq, ← mul_assoc, (G.moves_word l₁).mul_torus, mul_assoc, ← word_append]
  exact mul_mem ⟨_, rfl⟩ (h (by simpa [this, mul_assoc] using o))

def lift : GL n R := G.word w.exists_word.choose

variable {w} in
theorem word_eq_lift {l : List ι} (e : (l.map C.s).prod = w) : ∃ z : ι → Rˣ, G.word l = G.lift w * G.torus z := by
  obtain ⟨k, f⟩ := w⁻¹.exists_word
  obtain ⟨z, h⟩ := mul_mem (inv_mem (G.word_mem_torus (R := R) (k ++ w.exists_word.choose) (by simp [f, w.exists_word.choose_spec])))
    (G.word_mem_torus (k ++ l) (by simp [e, f]))
  exact ⟨z, by simp [h, lift, mul_assoc]⟩

theorem moves_lift : G.Moves w (G.lift w : GL n R) := by simpa only [w.exists_word.choose_spec, lift] using G.moves_word (R := R) w.exists_word.choose
theorem wt_lift (a b) : (G.lift w : GL n R) a b ≠ 0 → G.wt a = w.wt (G.wt b) := G.moves_lift w a b
theorem map_lift : GeneralLinearGroup.map f (G.lift w) = G.lift w := by simp [lift, word, map_list_prod, Function.comp_def, map_N]
theorem lift_mul_cochar (z : Rˣ) : G.lift w * G.cochar ν z = G.cochar (w.co ν) z * G.lift w := (G.moves_lift w).mul_cochar ν z
theorem lift_mul_torus (z : ι → Rˣ) : G.lift w * G.torus z = G.torus (weylAct z w) * G.lift w := (G.moves_lift w).mul_torus z
theorem torus_mul_lift (z : ι → Rˣ) : G.torus z * G.lift w = G.lift w * G.torus (weylAct z w⁻¹) := (G.moves_lift w).torus_mul z

theorem lift_mul_x' : ∃ ε : ℤˣ, ∀ c : R, ∀ β ∈ ({α, -α} : Set _), SemiconjBy (G.lift w) (G.x β c) (G.x (w • β) (ε.1 * c)) := by
  simpa only [w.exists_word.choose_spec, lift] using G.word_mul_x (R := R) α w.exists_word.choose

theorem lift_mul_x : ∃ ε : ℤˣ, ∀ c : R, G.lift w * G.x α c = G.x (w • α) (ε.1 * c) * G.lift w :=
  (G.lift_mul_x' α w).imp fun _ h c => h c α (.inl rfl)

theorem lift_mul_lift (v) : ∃ z : ι → Rˣ, G.lift v * G.lift w = G.lift (v * w) * G.torus z := by
  rw [lift, lift, ← word_append]
  exact G.word_eq_lift (by simp [w.exists_word.choose_spec, v.exists_word.choose_spec])

theorem lift_mul_N (i) : ∃ z : ι → Rˣ, G.lift w * G.N i = G.lift (w * C.s i) * G.torus z := by
  simpa [lift] using G.word_eq_lift (R := R) (l := w.exists_word.choose ++ [i]) (w := w * C.s i) (by simp [w.exists_word.choose_spec])

theorem lift_one : ∃ z : ι → Rˣ, G.lift 1 = G.torus z := (G.lift_mul_lift (R := R) 1 1).imp (by simp)

theorem lift_inv : ∃ z : ι → Rˣ, (G.lift w)⁻¹ = G.lift w⁻¹ * G.torus z := by
  obtain ⟨⟨y, e⟩, z, f⟩ := And.intro (G.lift_mul_lift (R := R) w⁻¹ w) (G.lift_one (R := R))
  exact ⟨y⁻¹ * z⁻¹, inv_eq_of_mul_eq_one_right (by simp [← mul_assoc, e, f])⟩

theorem sl_weyl_eq : ∃ z : ι → Rˣ, G.sl α SL2.weyl = G.lift α.refl * G.torus z := by
  obtain ⟨w, i, rfl⟩ := α.exists_simple
  obtain ⟨ε, k⟩ := G.lift_mul_x' (R := R) (C.simple i) w
  obtain ⟨u, k⟩ := G.mul_sl_weyl (fun c => k c _ (.inl rfl)) fun c => by simpa only [Root.smul_neg] using k c _ (.inr rfl)
  obtain ⟨z₁, e₁⟩ := G.lift_mul_N (R := R) w i
  obtain ⟨z₂, e₂⟩ := G.lift_inv (R := R) w
  obtain ⟨z₃, e₃⟩ := G.lift_mul_lift (R := R) w⁻¹ (w * C.s i)
  rw [map_mul, sl_diag, cochar_eq, eq_comm, ← eq_mul_inv_iff_mul_eq, ← eq_inv_mul_iff_mul_eq] at k
  rw [k, sl_weyl, e₁, e₂, mul_assoc, ← mul_assoc (G.torus z₁), torus_mul_lift, mul_assoc, ← mul_assoc (G.lift _), e₃, mul_assoc, ← mul_assoc,
    ← map_inv, torus_mul_lift, Root.refl_smul]
  simp only [mul_assoc, ← map_mul]
  exact ⟨_, rfl⟩

theorem points_le {H : Subgroup (GL n R)} (h : ∀ i c, G.x (C.simple i) c ∈ H ∧ G.x (-C.simple i) c ∈ H) : G.points R ≤ H := by
  refine H.closure_le.2 fun g ⟨i, c, e⟩ => ?_
  simp only [← E_simple, ← E_neg_simple, ← coe_x, Units.val_inj] at e
  exact e.elim (· ▸ (h i c).1) (· ▸ (h i c).2)

theorem N_mem (i) : G.N i ∈ G.points R :=
  have m : (G.simpleTriple i).x 1 ∈ G.points R := Subgroup.subset_closure ⟨i, _, .inl rfl⟩
  mul_mem (mul_mem m (Subgroup.subset_closure ⟨i, _, .inr rfl⟩)) m

theorem lift_mem : G.lift w ∈ G.points R := list_prod_mem (by simp [N_mem])

theorem x_mem (c : R) : G.x α c ∈ G.points R := by
  obtain ⟨w, i, rfl⟩ := α.exists_simple
  obtain ⟨ε, e⟩ := G.lift_mul_x (R := R) (w • C.simple i) w⁻¹
  rw [← mul_mem_cancel_left (G.lift_mem w⁻¹), e, inv_smul_smul]
  exact mul_mem (Subgroup.subset_closure ⟨i, _, .inl (by rw [coe_x, E_simple])⟩) (G.lift_mem _)

theorem torus_mem (z) : G.torus z ∈ G.points R := by
  refine Subgroup.pi_mem_of_mulSingle_mem (H := (G.points R).comap G.torus) z fun i => ?_
  have : G.torus (Pi.mulSingle i (z i)) = G.sl (C.simple i) (SL2.diag (z i)) := by
    rw [sl_diag, cochar_eq]; congr 1; ext1 j; by_cases e : j = i <;> simp [e]
  rw [Subgroup.mem_comap, this, ← mul_mem_cancel_right (G.N_mem i), ← sl_weyl, ← map_mul, SL2.diag_mul_weyl]
  simp [sl_upper, sl_lower, mul_mem, x_mem]

theorem cochar_mem (z) : G.cochar ν z ∈ G.points R := G.cochar_eq ν z ▸ G.torus_mem _

theorem sl_mem_points [IsLocalRing R] (m) : G.sl α m ∈ G.points R := by
  obtain ⟨a, b, c, d, rfl⟩ := SL2.exists_word m
  simp [sl_upper, sl_lower, mul_mem_cancel_right, mul_mem_cancel_left, x_mem]

theorem map_mem_points {g} (h : g ∈ G.points R) : GeneralLinearGroup.map f g ∈ G.points S :=
  G.points_le (H := (G.points S).comap (GeneralLinearGroup.map f)) (by simp [map_x, x_mem]) h

@[elab_as_elim] theorem points_induction {P : GL n R → Prop} {g} (m : g ∈ G.points R) (one : P 1)
    (x : ∀ g i c, P g → P (g * G.x (C.simple i) c)) (N : ∀ g i, P g → P (g * G.N i)) : P g := by
  let M : Submonoid (GL n R) := ⟨⟨{k | ∀ g, P g → P (g * k)}, fun p q g h => mul_assoc g _ _ ▸ q _ (p g h)⟩, by simp⟩
  have y (i) (c : R) : G.x (-C.simple i) c ∈ M := by
    have : SL2.lower c = SL2.weyl * SL2.upper (-c) * SL2.weyl * SL2.weyl * SL2.weyl := by apply SL2.ext <;> simp
    have m : G.N i ∈ M := (N · i)
    simp only [← sl_lower, this, map_mul, sl_weyl]
    exact mul_mem (mul_mem (mul_mem (mul_mem m (x · i _)) m) m) m
  let H : Subgroup (GL n R) :=
    { carrier := {k | k ∈ M ∧ k⁻¹ ∈ M}
      mul_mem' := fun p q => ⟨mul_mem p.1 q.1, by rw [_root_.mul_inv_rev]; exact M.mul_mem q.2 p.2⟩
      one_mem' := by simp
      inv_mem' := fun h => ⟨h.2, by rw [inv_inv]; exact h.1⟩ }
  have key {α} (h : ∀ c, G.x α c ∈ M) (c) : G.x α c ∈ H := ⟨h c, by rw [← x_neg]; exact h _⟩
  have := (G.points_le (H := H) (fun i c => ⟨key (fun c g => x g i c) c, key (y i) c⟩) m).1 1 one
  rwa [one_mul] at this

end ArthurParameters.Chevalley
