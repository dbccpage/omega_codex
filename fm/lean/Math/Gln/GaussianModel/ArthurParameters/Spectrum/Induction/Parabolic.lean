import Gln.GaussianModel.ArthurParameters.Spectrum.Induction.Levi
import Gln.GaussianModel.ArthurParameters.Arithmetic.Points

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ArthurParameters.Spectrum.Induce
open Matrix Chevalley Cartan
variable {ι ι' n R S : Type} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι'] [Fintype n] [DecidableEq n] [CommRing R] [CommRing S]
  {C : Cartan ι} {C' : Cartan ι'} (G : Chevalley C n) (σ : C'.Embedding C)

theorem dot_adjugate (μ : ι → ℤ) (i) : C.A i ⬝ᵥ C.A.adjugate *ᵥ μ = C.A.det * μ i := by
  change (C.A *ᵥ _) i = _
  rw [mulVec_mulVec, mul_adjugate, smul_mulVec, one_mulVec]
  rfl

def face : ι → ℤ := C.A.adjugate *ᵥ fun i => if ∃ j, σ j = i then 0 else 1

@[simp] theorem face_zero (j) : C.A (σ j) ⬝ᵥ face σ = 0 := by simp [face, dot_adjugate]
theorem face_cases (i) : (∃ j, σ j = i) ∨ 0 < C.A i ⬝ᵥ face σ := (em _).imp_right fun h => by simp [face, dot_adjugate, h, C.finite.det_pos]
theorem face_dominant : C.IsDominant (face σ) := fun i => (face_cases σ i).elim (fun ⟨j, e⟩ => by simp [← e]) le_of_lt

theorem levi_x (j) (c : R) : (G.levi σ).x (C'.simple j) c = G.x (C.simple (σ j)) c ∧ (G.levi σ).x (-C'.simple j) c = G.x (-C.simple (σ j)) c := by
  simp only [Units.ext_iff, coe_x, E_simple, E_neg_simple]
  exact ⟨rfl, rfl⟩

theorem levi_le : (G.levi σ).points R ≤ G.points R := points_le _ (by simp [levi_x, x_mem])

theorem dot_extend (μ : ι → ℤ) (ν) : μ ∘ σ ⬝ᵥ ν = μ ⬝ᵥ Function.extend σ ν 0 :=
  Fintype.sum_of_injective σ σ.injective _ _ (fun i h => by simp [Function.extend_apply' _ _ _ h]) (by simp [σ.injective.extend_apply])

theorem exists_pos_add (ν : ι → ℤ) : ∃ M : ℕ, ∀ i, (∃ j, σ j = i) ∨ 0 < C.A i ⬝ᵥ ν + M * (C.A i ⬝ᵥ face σ) := by
  refine (Finite.exists_le fun i => (C.A i ⬝ᵥ ν).natAbs + 1).imp fun M le i => (face_cases σ i).imp_right fun pos => ?_
  have := le i
  have := le_mul_of_one_le_right (Int.natCast_nonneg M) pos
  omega

theorem levi_cochar (μ) (z : Rˣ) : (G.levi σ).cochar μ z = G.cochar (Function.extend σ μ 0) z :=
  Units.ext (by simp only [coe_cochar, ← dot_extend]; rfl)

variable {G σ} in
theorem levi_apply {z} (e : ∀ j, C.A (σ j) ⬝ᵥ z = 0) {h} (m : h ∈ (G.levi σ).points R) (a b) : (G.wt a - G.wt b) ⬝ᵥ z ≠ 0 → h.1 a b = 0 :=
  ((G.mem_group (F := .only (· ⬝ᵥ z = 0) (by simp +contextual)) (by simp)).1 (points_le _ (by simp [levi_x, x_mem_group, e]) m)).2 a b

variable {G σ} in
theorem levi_commute {z} (e : ∀ j, C.A (σ j) ⬝ᵥ z = 0) {h} (m : h ∈ (G.levi σ).points R) (t) : Commute (G.cochar z t) h := Units.ext <| by
  ext a b
  by_cases k : (G.wt a - G.wt b) ⬝ᵥ z = 0
  · simp [coe_cochar, sub_eq_zero.1 ((sub_dotProduct ..).symm.trans k), mul_comm]
  · simp [coe_cochar, levi_apply e m a b k]

theorem levi_U : (G.levi σ).U R C'.reg ≤ G.U R C.reg := fun u m => by
  have p := U_le_points _ _ m
  let ν := Function.extend σ C'.reg 0
  obtain ⟨M, big⟩ := exists_pos_add σ ν
  refine G.isUnipotent_iff.1 ((G.isUnipotent_iff_above (ν := ν + (M : ℤ) • face σ) fun i => ?_).2 ⟨levi_le G σ p, fun a b lt => ?_⟩) <;>
    rw [dotProduct_add, dotProduct_smul, smul_eq_mul] at *
  · refine (big i).elim (fun ⟨j, e⟩ => ?_) id
    simpa [ν, ← e, ← dot_extend, Function.comp_def, σ.map_A] using C'.A_reg_pos j
  by_cases k : (G.wt a - G.wt b) ⬝ᵥ face σ = 0
  · exact ((mem_U ..).1 m).2 a b (by rwa [k, mul_zero, add_zero, ← dot_extend] at lt)
  · rw [Matrix.sub_apply, levi_apply (face_zero σ) p a b k, one_apply_ne fun e => by simp [e] at k, sub_zero]

theorem U_face_le : G.U R (face σ) ≤ G.U R C.reg := G.U_le _ fun α p => G.x_mem_U _ _ <| by_contra fun (no : ¬α.Pos) =>
  p.not_ge (by simpa using (face_dominant σ).nonneg (Root.neg_pos.2 no).mem_cone)

def block (X : Matrix n n R) : Matrix n n R := of fun a b => if (G.wt a - G.wt b) ⬝ᵥ face σ = 0 then X a b else 0

theorem block_apply (X : Matrix n n R) (a b) : block G σ X a b = if (G.wt a - G.wt b) ⬝ᵥ face σ = 0 then X a b else 0 := rfl
theorem map_block (f : R →+* S) (X) : (block G σ X).map f = block G σ (X.map f) := by ext; simp [block, apply_ite f]

variable {G σ}

theorem block_levi {h} (m : h ∈ (G.levi σ).points R) : block G σ h.1 = h :=
  Matrix.ext fun a b => ite_eq_left_iff.2 fun ne => (levi_apply (face_zero σ) m a b ne).symm

theorem block_one : block G σ (1 : Matrix n n R) = 1 := block_levi (h := 1) (one_mem _)

theorem block_mul {X Y : Matrix n n R} (p : G.Above (face σ) 0 X) (q : G.Above (face σ) 0 Y) : block G σ (X * Y) = block G σ X * block G σ Y := by
  ext a b
  simp only [block_apply, mul_apply, Finset.ite_sum_zero]
  refine Finset.sum_congr rfl fun c _ => ?_
  have p := p a c
  have q := q c b
  simp only [sub_dotProduct] at *
  split_ifs <;> grind

variable (G σ R) in
def horo : Subgroup (G.points R) where
  carrier := {g | G.Above (face σ) 0 g.1.1 ∧ ∀ Q ∈ (G.levi σ).ideal, ev (block G σ g.1.1) Q = 0}
  one_mem' := ⟨((G.mem_P_iff _).1 (one_mem _)).2, by simpa [block_one] using (mem_scheme _).1 (one_mem ((G.levi σ).scheme R))⟩
  mul_mem' p q := ⟨p.1.mul q.1, fun Q m => by simpa [block_mul p.1 q.1] using ev_mul _ p.2 q.2 m⟩
  inv_mem' {g} p := by
    have q := ((G.mem_P_iff _).1 (inv_mem ((G.mem_P_iff _).2 ⟨G.points_le_scheme g.2, p.1⟩))).2
    exact ⟨q, ((G.levi σ).scheme R).inv_mem (x := ⟨_, _, (block_mul p.1 q).symm.trans (by simp [block_one]),
      (block_mul q p.1).symm.trans (by simp [block_one])⟩) p.2⟩

theorem map_mem_horo (f : R →+* S) {g} (m : g ∈ horo R G σ) : G.mapPoints f g ∈ horo S G σ :=
  ⟨fun a b lt => (congrArg f (m.1 a b lt)).trans f.map_zero, fun Q h => by rw [coe_mapPoints, coe_map, ← map_block, ← map_ev, m.2 Q h, f.map_zero]⟩

theorem mem_horo_of_map {f : R →+* S} (inj : Function.Injective f) {g} (m : G.mapPoints f g ∈ horo S G σ) : g ∈ horo R G σ :=
  ⟨fun a b lt => inj ((m.1 a b lt).trans f.map_zero.symm), fun Q h => inj (by rw [map_ev, map_block, f.map_zero]; exact m.2 Q h)⟩

variable (G σ) in
def ofLevi : (G.levi σ).points R →* horo R G σ := (Subgroup.inclusion (levi_le G σ)).codRestrict _ fun h =>
  ⟨fun a b lt => levi_apply (face_zero σ) h.2 a b lt.ne, by simpa [block_levi h.2] using (mem_scheme _).1 (points_le_scheme _ h.2)⟩

theorem coe_ofLevi (h : (G.levi σ).points R) : (ofLevi G σ h).1.1 = h := rfl
theorem continuous_ofLevi [TopologicalSpace R] : Continuous (ofLevi (R := R) G σ) := (continuous_subtype_val.subtype_mk _).subtype_mk _

theorem x_mem_levi (α : C.Root) : α.Pos → α.wt ⬝ᵥ face σ = 0 → ∀ c, G.x α c ∈ (G.levi σ).points R := by
  induction α using root_induction C.reg with | h α ih => ?_
  intro pos zero c
  obtain ⟨d, nonneg, e⟩ := pos.mem_cone
  obtain ⟨i, p, q⟩ := exists_apply_pos (C := C) nonneg fun z => α.wt_ne_zero (by simp [e, z])
  obtain ⟨j, rfl⟩ := (face_cases σ i).resolve_right fun r => zero.not_gt (by
    rw [e, ← dotProduct_mulVec]
    exact Finset.sum_pos' (fun i _ => mul_nonneg (nonneg i) (face_dominant σ i)) ⟨i, by simp, mul_pos p r⟩)
  by_cases ne : α = C.simple (σ j)
  · exact ne ▸ (levi_x G σ j c).1 ▸ x_mem _ _ _
  obtain ⟨ε, conj⟩ := G.word_mul_x (R := R) α [σ j]
  have N : G.word [σ j] ∈ (G.levi σ).points R := by rw [word_cons, word_nil, mul_one]; exact (G.levi σ).N_mem j
  rw [← mul_mem_cancel_left N, (conj c α (by simp)).eq]
  refine mul_mem (ih _ ?_ (by simpa using pos.smul ne) (by simp [Root.refl_wt, -zsmul_eq_mul, zero]) _) N
  simpa [Root.refl_wt, -zsmul_eq_mul] using mul_pos (e ▸ q) (C.A_reg_pos (σ j))

theorem mem_horo_of_U {u : G.points R} (m : u.1 ∈ G.U R C.reg) : u ∈ horo R G σ := by
  refine (Subgroup.mem_map_iff_mem (G.points R).subtype_injective).1 (G.U_le C.reg (fun α (pos : α.Pos) c => ?_) m)
  refine ⟨⟨_, G.x_mem α c⟩, ?_, rfl⟩
  obtain e | lt := ((face_dominant σ).nonneg pos.mem_cone).eq_or_lt
  · exact (ofLevi G σ ⟨_, x_mem_levi α pos e.symm c⟩).2
  have p := ((G.mem_U _).1 (G.x_mem_U α _ lt c)).2
  have : block G σ (G.x α c).1 = block G σ 1 := Matrix.ext fun a b => ite_congr rfl (fun e => sub_eq_zero.1 (p a b (by omega))) fun _ => rfl
  exact ⟨p.of_sub, this ▸ (horo R G σ).one_mem.2⟩

theorem isClosed_horo [TopologicalSpace R] [IsTopologicalRing R] [T2Space R] : IsClosed (horo R G σ : Set (G.points R)) := by
  have c (a b) : Continuous fun g : G.points R => g.1.1 a b := (Units.continuous_val.comp continuous_subtype_val).matrix_elem a b
  refine .and ?_ ((G.levi σ).isClosed_zeros.preimage (continuous_matrix fun a b => (c a b).if_const _ continuous_const))
  simp only [Above, Set.ofPred_forall]
  exact isClosed_iInter fun a => isClosed_iInter fun b => isClosed_iInter fun _ => isClosed_eq (c a b) continuous_const

variable [(G.levi σ).Generates R]

variable (G σ R) in
def toLevi : horo R G σ →* (G.levi σ).points R :=
  (MonoidHom.toHomUnits ⟨⟨fun g : horo R G σ => block G σ g.1.1.1, block_one⟩, fun g h => block_mul g.2.1 h.2.1⟩).codRestrict _ fun g =>
    Generates.eq.le ((mem_scheme _).2 g.2.2)

theorem coe_toLevi (g) : (toLevi R G σ g).1.1 = block G σ g.1.1.1 := rfl
@[simp] theorem toLevi_ofLevi (h) : toLevi R G σ (ofLevi G σ h) = h := Subtype.ext (Units.ext (block_levi h.2))

theorem continuous_toLevi [TopologicalSpace R] [IsTopologicalRing R] [T2Space R] : Continuous (toLevi R G σ) :=
  (G.levi σ).isClosedEmbedding_points.continuous_iff.2 (continuous_matrix fun a b =>
    ((Units.continuous_val.comp (continuous_subtype_val.comp continuous_subtype_val)).matrix_elem a b).if_const _ continuous_const)

theorem exists_radical (g) : ∃ u ∈ G.U R (face σ), g.1.1 = u * (toLevi R G σ g).1 := by
  refine ⟨g.1.1 * (toLevi R G σ g)⁻¹.1, (G.mem_U _).2 ⟨G.points_le_scheme (mul_mem g.1.2 (levi_le G σ (Subtype.prop _))), ?_⟩, by simp⟩
  have p : G.Above (face σ) 1 (g.1.1.1 - (toLevi R G σ g).1.1) := fun a b lt =>
    sub_eq_zero.2 (ite_eq_left_iff.2 fun ne => (g.2.1 a b (by omega)).symm).symm
  simpa [sub_mul] using p.mul (m := 1) (show G.Above _ 0 (toLevi R G σ g)⁻¹.1.1 from (ofLevi G σ (toLevi R G σ g)⁻¹).2.1)

end ArthurParameters.Spectrum.Induce
