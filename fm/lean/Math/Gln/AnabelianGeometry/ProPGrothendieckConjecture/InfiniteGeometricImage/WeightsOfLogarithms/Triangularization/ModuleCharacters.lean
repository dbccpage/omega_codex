import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.WeightsOfLogarithms.Triangularization.CharacterWeight

noncomputable section
namespace ProPGrothendieck.SO.F
open Filter Topology Matrix NormedSpace ProPGrothendieck.SenTheoryCharts ProPGrothendieck.MarkedExtensions₂.B AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
open ProPGrothendieck.SurfaceGroupOuterActions (bc)
variable {p : ℕ} [Fact p.Prime] {Γ H : Type} [Group Γ] [TopologicalSpace Γ] [Group H] [TopologicalSpace H] [MulSemiringAction H ℂ_[p]] {χ : H →* ℤ_[p]ˣ} {f : Γ →* H}
variable (p H) in
def sgF : Subfield ℂ_[p] where
  carrier := {x | ∀ᶠ s : H in 𝓝 1, s • x = x}
  mul_mem' a b := (Eventually.and a b).mono fun s h => by rw [smul_mul', h.1, h.2]
  one_mem' := .of_forall smul_one
  add_mem' a b := (Eventually.and a b).mono fun s h => by rw [smul_add, h.1, h.2]
  zero_mem' := .of_forall smul_zero
  neg_mem' a := Eventually.mono a fun s h => by rw [smul_neg, h]
  inv_mem' _ a := Eventually.mono a fun s h => by rw [smul_inv'', h]
theorem isAlgClosed_sgF (o : TateSenOneVariable χ ℂ_[p]) : IsAlgClosed (sgF p H) := .of_exists_root _ fun g m i => by
  obtain ⟨x, h⟩ := IsAlgClosed.exists_root (g.map (sgF p H).subtype) (by rw [Polynomial.degree_map]; exact (Polynomial.degree_pos_of_irreducible i).ne')
  refine ⟨⟨x, ?_⟩, (sgF p H).subtype.injective (((Polynomial.eval₂_hom _ _).symm.trans (Polynomial.eval_map ..).symm).trans h)⟩
  filter_upwards [(eventually_all_finset g.support).2 fun k _ => (g.coeff k).2, ((o.con x).tendsto' 1 x (one_smul _ _)).eventually
    (((Polynomial.finite_setOfPred_isRoot (m.map (sgF p H).subtype).ne_zero).subset (Set.sdiff_subset (t := {x}))).isClosed.isOpen_compl.mem_nhds (by simp))] with s a b
  by_contra n
  refine b ⟨?_, n⟩
  have := congrArg (s • ·) h
  simp only [Polynomial.IsRoot, Set.mem_ofPred_eq, Polynomial.eval_map, Polynomial.eval₂_eq_sum, Polynomial.sum, Finset.smul_sum, smul_mul', smul_pow', smul_zero] at this ⊢
  exact (Finset.sum_congr rfl fun k l => congrArg (· * _) (a k l).symm).trans this
variable {n : ℕ}
theorem blockTriangular_exp_and_diag_exp (hp : p ≠ 2) {M : Matrix (Fin n) (Fin n) ℂ_[p]} (m : ∀ i j, ‖M i j‖ ≤ (p : ℝ)⁻¹) (t : M.BlockTriangular id) : (exp M).BlockTriangular id ∧ ∀ i, exp M i i = exp (M i i) := by
  have h := (Mx.le_iff (n := Fin n) M (inv_prime_pos_and_le_half (p := p)).1.le).2 m
  have e : ∀ i j, HasSum (fun k : ℕ => (k.factorial : ℚ_[p])⁻¹ • (M ^ k) i j) (exp M i j) := fun i j => Pi.hasSum.1 (Pi.hasSum.1 ((ex_holds₂ p (Mx (Fin n) ℂ_[p]) hp (Mx.one_le (by simp))).1 M M h h).1 i) j
  exact ⟨fun i j l => (e i j).unique (by simp only [fun k => (blockTriangular_pow_and_diag_pow t k).1 l, smul_zero, hasSum_zero]),
    fun i => (e i i).unique (by simp only [(blockTriangular_pow_and_diag_pow t _).2]; exact ((ex_holds₂ p _ hp (by simp)).1 _ _ (m i i) (m i i)).1)⟩
theorem exists_eventually_fixed_conjugating_matrix (g : GL (Fin n) (sgF p H)) : ∃ G : GL (Fin n) ℂ_[p], (∀ᶠ s : H in 𝓝 1, G.1.map (s • ·) = G.1 ∧ G⁻¹.1.map (s • ·) = G⁻¹.1) ∧ ∀ M, G⁻¹.1 * M.map (sgF p H).subtype * G.1 = (g⁻¹.1 * M * g.1).map (sgF p H).subtype := by
  have : ∀ M : Matrix (Fin n) (Fin n) (sgF p H), ∀ᶠ s : H in 𝓝 1, (M.map (sgF p H).subtype).map (s • ·) = M.map (sgF p H).subtype := fun M =>
    (eventually_all.2 fun i => eventually_all.2 fun j => (M i j).2).mono fun s h => Matrix.ext h
  refine ⟨Units.map ((sgF p H).subtype.mapMatrix (m := Fin n)).toMonoidHom g, ?_, fun M => by rw [Matrix.map_mul, Matrix.map_mul]; rfl⟩
  exact (this g.1).and (this g⁻¹.1)
theorem smul_algebraMap_padic (o : TateSenOneVariable χ ℂ_[p]) (s : H) (a : ℚ_[p]) : s • algebraMap _ ℂ_[p] a = algebraMap _ _ a := by rw [Algebra.algebraMap_eq_smul_one, act_smul o.iso, smul_one]
omit [TopologicalSpace Γ] in
theorem exists_locally_fixed_triangularization (o : TateSenOneVariable χ ℂ_[p]) {ρ : Γ →* Matrix (Fin n) (Fin n) ℚ_[p]} (u : ∀ e ∈ commutator Γ, IsNilpotent (ρ e - 1)) :
    ∃ G : GL (Fin n) ℂ_[p], (∀ᶠ s : H in 𝓝 1, G⁻¹.1.map (s • ·) = G⁻¹.1) ∧ ∀ s, (G⁻¹.1 * bc (ρ s) * G.1).BlockTriangular id := by
  have := isAlgClosed_sgF o
  let ι := ((algebraMap ℚ_[p] ℂ_[p]).codRestrict (sgF p H) fun a => Eventually.of_forall (smul_algebraMap_padic o · a)).mapMatrix (m := Fin n)
  obtain ⟨g, hg⟩ := exists_conj_blockTriangular_of_commutator (ι.toMonoidHom.comp ρ) fun e m => by simpa using (u e m).map ι
  obtain ⟨G, G1, G2⟩ := exists_eventually_fixed_conjugating_matrix g
  exact ⟨G, G1.mono fun _ => And.right, fun s i j l => (congrFun (congrFun (G2 (ι (ρ s))) i) j).trans ((hg s).map (sgF p H).subtype l)⟩
theorem exists_triangularization_diag_mem_sgF (o : TateSenOneVariable χ ℂ_[p]) {A : Matrix (Fin n) (Fin n) ℂ_[p]} (h : ∀ᶠ s : H in 𝓝 1, A.map (s • ·) = A) :
    ∃ B : GL (Fin n) ℂ_[p], (∀ᶠ s : H in 𝓝 1, B.1.map (s • ·) = B.1) ∧ (B⁻¹.1 * A * B.1).BlockTriangular id ∧ ∀ i, (B⁻¹.1 * A * B.1) i i ∈ sgF p H := by
  have := isAlgClosed_sgF o
  obtain ⟨A, rfl⟩ : ∃ M : Matrix (Fin n) (Fin n) (sgF p H), M.map (sgF p H).subtype = A := ⟨of fun i j => ⟨A i j, h.mono fun s e => congrFun (congrFun e i) j⟩, rfl⟩
  obtain ⟨b, hb⟩ := exists_conj_blockTriangular A
  obtain ⟨B, B1, B2⟩ := exists_eventually_fixed_conjugating_matrix b
  refine ⟨B, B1.mono fun _ => And.left, ?_⟩
  rw [B2]
  exact ⟨hb.map _, fun _ => Subtype.prop _⟩
theorem exp_smul_mul_eq_mul_exp_smul_conj (P : GL (Fin n) ℂ_[p]) (A : Matrix (Fin n) (Fin n) ℂ_[p]) (l : ℚ_[p]) : exp (l • A) * P = P * exp (l • (P⁻¹.1 * A * P.1)) :=
  (exp_smul_mul_unit_eq_unit_mul_exp_smul (E := Mx (Fin n) ℂ_[p]) P (x := A) (y := P⁻¹.1 * A * P.1) (show A * P.1 = P.1 * (P⁻¹.1 * A * P.1) by rw [mul_assoc, Units.mul_inv_cancel_left]) l :)
theorem exists_perm_diag_eq_exp_weight (hp : p ≠ 2) (o : TateSenOneVariable χ ℂ_[p]) (cf : Continuous f) {M : Γ → Matrix (Fin n) (Fin n) ℂ_[p]} {T : Matrix (Fin n) (Fin n) ℂ_[p]} {Q : GL (Fin n) ℂ_[p]} (a : ∀ s, (M s).BlockTriangular id) (t : T.BlockTriangular id)
    (h : ∀ᶠ s in 𝓝 1, ∀ l, OdL χ (f s) l → M s * Q.1.map (f s • ·) = Q * exp ((l : ℚ_[p]) • T)) : ∃ π : Equiv.Perm (Fin n), ∀ j, ∃ v ≠ 0, ∀ᶠ s in 𝓝 1, ∀ l, OdL χ (f s) l → M s j j * f s • v = v * exp ((l : ℚ_[p]) • T (π j) (π j)) := by
  let R : Γ × ℚ_[p] → Prop := fun z => (∀ i j, ‖(z.2 • T) i j‖ ≤ (p : ℝ)⁻¹) ∧ M z.1 * Q.1.map (f z.1 • ·) = Q * exp (z.2 • T)
  have ex := fun z : Subtype R => blockTriangular_exp_and_diag_exp hp z.2.1 fun i j l => smul_eq_zero_of_right z.1.2 (t l)
  obtain ⟨π, v, w⟩ := triangular_diagonal_eq_up_to_coboundary (fun z : Subtype R => MulSemiringAction.toRingHom H ℂ_[p] (f z.1.1)) n (fun z => M z.1.1) (fun z => exp (z.1.2 • T)) Q (fun z => ⟨a _, (ex z).1, z.2.2⟩)
    fun x e => mulVec_injective_of_isUnit Q.isUnit (e.trans (mulVec_zero _).symm)
  refine ⟨π, fun j => ⟨v j, (w j).1, ?_⟩⟩
  filter_upwards [h, eventually_all.2 fun i => eventually_all.2 fun j => eventually_norm_smul_le_inv hp o cf (T i j)] with s a b l m
  have r : R (s, l) := ⟨fun i j => (b i j).2 l m, a l m⟩
  exact ((w j).2 ⟨_, r⟩).trans (congrArg _ ((ex ⟨_, r⟩).2 _))
theorem exists_diag_characters_log_charpoly_roots {β : Γ →* Matrix (Fin n) (Fin n) ℂ_[p]} (c : Continuous β) {G : GL (Fin n) ℂ_[p]} (hg : ∀ s, (G⁻¹.1 * β s * G.1).BlockTriangular id) {N : Γ → Matrix (Fin n) (Fin n) ℂ_[p]}
    (k : ∀ s, Tendsto (fun i : ℕ => ((p : ℂ_[p]) ^ i)⁻¹ • (β s ^ p ^ i - 1)) atTop (𝓝 (N s))) : ∃ (μ : Fin n → Γ →* ℂ_[p]) (L : Fin n → Γ → ℂ_[p]), (∀ j, Continuous (μ j) ∧ ∀ s, laL p (μ j s) (L j s) ∧
      μ j s = (G⁻¹.1 * β s * G.1) j j) ∧ ∀ s, (N s).charpoly.roots = Finset.univ.val.map (L · s) := by
  have lim : ∀ s i j, Tendsto (fun a : ℕ => ((p : ℚ_[p]) ^ a)⁻¹ • ((G⁻¹.1 * β (s ^ p ^ a) * G.1) i j - (1 : Matrix (Fin n) (Fin n) ℂ_[p]) i j)) atTop (𝓝 ((G⁻¹.1 * N s * G.1) i j)) := fun s i j =>
    (tendsto_pi_nhds.1 (tendsto_pi_nhds.1 (((k s).const_mul G⁻¹.1).mul_const G.1) i) j).congr fun a => by
      rw [mul_smul_comm, smul_mul_assoc, mul_sub, sub_mul, mul_one, Units.inv_mul, map_pow, ← algebraMap_smul ℂ_[p] (_ : ℚ_[p]), map_inv₀, map_pow, map_natCast]; rfl
  let μ : Fin n → Γ →* ℂ_[p] := fun j => ⟨⟨fun s => (G⁻¹.1 * β s * G.1) j j, by simp⟩, fun s t => .trans (by simp only [map_mul, mul_assoc, Units.mul_inv_cancel_left]) (blockTriangular_mul_apply_diag₃ (hg s) (hg t) j)⟩
  exact ⟨μ, fun j s => (G⁻¹.1 * N s * G.1) j j, fun j => ⟨((continuous_const.mul c).mul continuous_const).matrix_elem j j, fun s => ⟨(lim s j j).congr fun a => by rw [← map_pow, one_apply_eq]; rfl, rfl⟩⟩,
    fun s => charpoly_roots_eq_diag_of_conj_blockTriangular G fun i j l => tendsto_nhds_unique (lim s i j) (tendsto_const_nhds.congr fun a => by rw [hg _ l, one_apply_ne (show i ≠ j from l.ne'), sub_zero, smul_zero])⟩
variable [IsTopologicalGroup H] [CompactSpace H] [TotallyDisconnectedSpace H] [IsTopologicalGroup Γ] [CompactSpace Γ] [TotallyDisconnectedSpace Γ]
  (hp : p ≠ 2) (o : TateSenOneVariable χ ℂ_[p]) (cf : Continuous f) (op : IsOpenMap f) {ρ : Γ →* Matrix (Fin n) (Fin n) ℚ_[p]} {Θ : Matrix (Fin n) (Fin n) ℂ_[p]} {P : GL (Fin n) ℂ_[p]}
include hp o cf op
theorem eventually_map_smul_eq_self_of_exp_relation (h : ∀ᶠ s in 𝓝 1, ∀ l, OdL χ (f s) l → bc (ρ s) * P.1.map (f s • ·) = P * exp ((l : ℚ_[p]) • Θ)) : ∀ᶠ s : H in 𝓝 1, Θ.map (s • ·) = Θ :=
  have c : ∀ s t, bc (ρ (s * t)) = bc (ρ s) * (bc (ρ t)).map (f s • ·) := fun s t => by
    rw [show (bc (ρ t)).map (f s • ·) = bc (ρ t) from Matrix.ext fun i j => smul_algebraMap_padic o _ _, map_mul]; exact Matrix.map_mul
  eventually_smul_eq_self_of_exp_relation hp o cf op (Od_matrix (n := Fin n) o) (u := fun s => bc (ρ s)) c (P := P) (A := Θ) h
theorem exists_characters_weights_of_triangular_module (c : Continuous ρ) (u : ∀ e ∈ commutator Γ, IsNilpotent (ρ e - 1)) (h : ∀ᶠ s in 𝓝 1, ∀ l, OdL χ (f s) l → bc (ρ s) * P.1.map (f s • ·) = exp ((l : ℚ_[p]) • Θ) * P) {N : Γ → Matrix (Fin n) (Fin n) ℂ_[p]}
    (k : ∀ s, Tendsto (fun i : ℕ => ((p : ℂ_[p]) ^ i)⁻¹ • (bc (ρ s) ^ p ^ i - 1)) atTop (𝓝 (N s))) : ∃ (μ : Fin n → Γ →* ℂ_[p]) (θ : Fin n → ℂ_[p]) (L : Fin n → Γ → ℂ_[p]), (∀ j, sgT χ f (μ j) (θ j) (L j)) ∧
      Θ.charpoly.roots = Finset.univ.val.map θ ∧ ∀ s, (N s).charpoly.roots = Finset.univ.val.map (L · s) := by
  obtain ⟨G, G1, hg⟩ := exists_locally_fixed_triangularization o u
  simp only [exp_smul_mul_eq_mul_exp_smul_conj P] at h
  obtain ⟨B, B1, t1, t2⟩ := exists_triangularization_diag_mem_sgF o (eventually_map_smul_eq_self_of_exp_relation hp o cf op h)
  obtain ⟨π, w⟩ := exists_perm_diag_eq_exp_weight hp o cf (Q := G⁻¹ * P * B) hg t1 (by
    filter_upwards [h, (cf.tendsto' 1 1 f.map_one).eventually (G1.and B1)] with s a d l m
    have y : ∀ x y : Matrix (Fin n) (Fin n) ℂ_[p], (x * y).map (f s • ·) = x.map (f s • ·) * y.map (f s • ·) := fun x y => Matrix.map_mul (f := MulSemiringAction.toRingHom H ℂ_[p] (f s))
    rw [Units.val_mul, Units.val_mul, y, y, d.1, d.2, mul_assoc _ B.1, ← exp_smul_mul_eq_mul_exp_smul_conj, ← mul_assoc, ← mul_assoc, Units.mul_inv_cancel_right, mul_assoc _ (bc _), a l m, ← mul_assoc, ← mul_assoc])
  obtain ⟨μ, L, a, b⟩ := exists_diag_characters_log_charpoly_roots (β := (algebraMap ℚ_[p] ℂ_[p]).mapMatrix.toMonoidHom.comp ρ) (by exact c.matrix_map (continuous_algebraMap ℚ_[p] ℂ_[p])) hg k
  refine ⟨μ, _, L, fun j => ⟨(a j).1, fun s => ((a j).2 s).1, t2 (π j), (w j).imp fun v e => ⟨e.1, e.2.mono fun s q l m => (congrArg (· * _) ((a j).2 s).2).trans (q l m)⟩⟩, ?_, b⟩
  rw [← charpoly_units_conj' P, ← coe_units_inv, charpoly_roots_eq_diag_of_conj_blockTriangular B t1, ← Multiset.map_univ_val_equiv π, Multiset.map_map, Multiset.map_univ_val_equiv]; rfl
end ProPGrothendieck.SO.F
