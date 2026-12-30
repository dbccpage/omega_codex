import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part20.Part01.Lemmas.Part26

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.CurveAtEachPlace.S
open Filter Topology AbsoluteGrothendieck.MarkedGraphOfGroups Multiplicative
open AbsoluteGrothendieck.ProcyclicUniformWeights (Cyc)
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open scoped Classical
variable {p : ℕ} [Fact p.Prime] {Y : SurfaceActionWeightCriterion.ClosedProPSurfaceGroup p} {k : ℕ} {G : CuspidalGraphOfGroups Y.Q k 0} {y₀ : Fin 0 → Y.Q} {g₀ : ℕ}
theorem exists_newForm_extension_vanishing_otherVertexGroups (gd : G.Good p y₀ g₀) (rg : G.Rig) {O N : Subgroup Y.Q} {z : Y.Q} (oN : IsOpen (N : Set Y.Q)) (le : N ≤ O) (nm : ∀ y ∈ O, ∀ x ∈ N, y * x * y⁻¹ ∈ N) (zO : z ∈ O) (zp : z ^ p ∈ N)
    (hz : ∀ i g, ∃ x ∈ N, g * (z * x) * g⁻¹ ∈ Cyc (G.c i)) {D} (hD : D ∈ LayerVertexGroups G O) {y} (yD : y ∈ D) (zy : z⁻¹ * y ∈ N) {l : Y.Q → ℚ_[p]} (cl : ContinuousOn l (D ⊓ N : Subgroup _)) (l0 : ∀ x ∉ D ⊓ N, l x = 0)
    (ad : ∀ x ∈ D ⊓ N, ∀ x' ∈ D ⊓ N, l (x * x') = l x + l x') (nw : ∀ x, ∑ i ∈ Finset.range p, l (y ^ i * x * (y ^ i)⁻¹) = 0) :
    ∃ l', IsZeroExtendedHom N l' ∧ (∀ x, ∑ i ∈ Finset.range p, l' (z ^ i * x * (z ^ i)⁻¹) = 0) ∧ (∀ x ∈ D, l' x = l x) ∧ ∀ A ∈ OtherVertexGroups G O D, ∀ x ∈ A, l' x = 0 := by
  obtain ⟨v, g, rfl⟩ := hD
  have p0 : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have nD : ∀ a ∈ O ⊓ (G.D v).map (MulAut.conj g).toMonoidHom, ∀ x ∈ O ⊓ (G.D v).map (MulAut.conj g).toMonoidHom ⊓ N, a * x * a⁻¹ ∈ O ⊓ (G.D v).map (MulAut.conj g).toMonoidHom ⊓ N :=
    fun a ha x hx => ⟨Subgroup.mul_mem _ (Subgroup.mul_mem _ ha hx.1) (Subgroup.inv_mem _ ha), nm a ha.1 x hx.2⟩
  have ke : ∀ x ∈ O ⊓ (G.D v).map (MulAut.conj g).toMonoidHom ⊓ N, ∀ i h, h * x * h⁻¹ ∈ Cyc (G.c i) → l x = 0 := fun x hx i h hc => by
    by_cases x1 : x = 1
    · rw [x1]; simpa using ad 1 (Subgroup.one_mem _) 1 (Subgroup.one_mem _)
    obtain ⟨x₀, h0, h1⟩ := hz i h
    have ζD : z * x₀ ∈ O ⊓ (G.D v).map (MulAut.conj g).toMonoidHom := ⟨O.mul_mem zO (le h0), V.xz_mem.2 (edge_group_mem_vertex_group_of_meet gd.1 rg x1 hc (V.xz_mem.1 hx.1.2) h1)⟩
    have cm : Commute (z * x₀) x := by
      have := mul_comm_of_mem_procyclic₅ h1 hc
      have : h * (z * x₀ * x) * h⁻¹ = h * (x * (z * x₀)) * h⁻¹ := by rw [show h * (z * x₀ * x) * h⁻¹ = h * (z * x₀) * h⁻¹ * (h * x * h⁻¹) by group, this]; group
      exact mul_left_cancel (mul_right_cancel this)
    have hN : y⁻¹ * (z * x₀) ∈ N := by
      have := N.mul_mem (N.inv_mem zy) h0
      rwa [show (z⁻¹ * y)⁻¹ * x₀ = y⁻¹ * (z * x₀) by group] at this
    have e : ∀ j : ℕ, l (y ^ j * x * (y ^ j)⁻¹) = l x := fun j => by
      rw [← form_conj_pow_eq_of_same_class nD ad yD (b := z * x₀) ⟨Subgroup.mul_mem _ (Subgroup.inv_mem _ yD) ζD, hN⟩ j hx, (cm.pow_left j).eq, mul_inv_cancel_right]
    have := nw x
    simp only [e, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at this
    exact (mul_eq_zero.1 this).resolve_left p0
  have cN := N.isClosed_of_isOpen oN
  have cD : IsCompact ((O ⊓ (G.D v).map (MulAut.conj g).toMonoidHom ⊓ N : Subgroup Y.Q) : Set Y.Q) := by
    have c1 : IsClosed {x : Y.Q | g⁻¹ * x * g ∈ G.D v} := (gd.1.1 v).1.preimage ((continuous_const_mul g⁻¹).mul_const g)
    have : ((O ⊓ (G.D v).map (MulAut.conj g).toMonoidHom ⊓ N : Subgroup Y.Q) : Set Y.Q) = (O : Set Y.Q) ∩ {x | g⁻¹ * x * g ∈ G.D v} ∩ N := by
      ext x; simp only [SetLike.mem_coe, Subgroup.mem_inf, V.xz_mem, Set.mem_inter_iff, Set.mem_setOf_eq]
    rw [this]
    exact (((O.isClosed_of_isOpen (Subgroup.isOpen_mono le oN)).inter c1).inter cN).isCompact
  obtain ⟨C, hC⟩ := cD.exists_bound_of_continuousOn cl
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt C (show (1 : ℝ) < p by exact_mod_cast (Fact.out : p.Prime).one_lt)
  have bd : ∀ x ∈ O ⊓ (G.D v).map (MulAut.conj g).toMonoidHom ⊓ N, ‖(p : ℚ_[p]) ^ n * l x‖ ≤ 1 := fun x hx => by
    rw [norm_mul, norm_pow, Padic.norm_p, inv_pow]
    exact (inv_mul_le_iff₀ (pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) n)).2 (by simpa using (hC x hx).trans hn.le)
  have mA : ∀ x : ↥((⟨N, oN⟩ : OpenSubgroup Y.Q).toSubgroup ⊓ (G.D v).map (MulAut.conj g).toMonoidHom), x.1 ∈ O ⊓ (G.D v).map (MulAut.conj g).toMonoidHom ⊓ N := fun x => ⟨⟨le x.2.1, x.2.2⟩, x.2.1⟩
  obtain ⟨L, cL, L1, L2⟩ := V.xz_gl gd ⟨N, oN⟩ v g (MonoidHom.mk' (fun x => ofAdd (⟨(p : ℚ_[p]) ^ n * l x.1, bd _ (mA x)⟩ : ℤ_[p])) fun x x' => congrArg ofAdd (Subtype.ext (by
      show (p : ℚ_[p]) ^ n * l (x.1 * x'.1) = (p : ℚ_[p]) ^ n * l x.1 + (p : ℚ_[p]) ^ n * l x'.1
      rw [ad _ (mA x) _ (mA x'), mul_add])))
    (continuous_ofAdd.comp (Continuous.subtype_mk (continuous_const.mul (cl.comp_continuous continuous_subtype_val mA)) _))
    fun i h x hc => congrArg ofAdd (Subtype.ext (by
      show (p : ℚ_[p]) ^ n * l x.1 = 0
      rw [ke _ (mA x) i h hc, mul_zero]))
  obtain ⟨l₂, d1, d0⟩ : ∃ l₂ : Y.Q → ℚ_[p], (∀ x (m : x ∈ N), l₂ x = ((p : ℚ_[p]) ^ n)⁻¹ * ((L ⟨x, m⟩).toAdd : ℚ_[p])) ∧ Continuous l₂ ∧ ∀ x ∉ N, l₂ x = 0 :=
    ⟨_, fun x m => dif_pos m, continuous_extend_zero_of_isClopen_subgroup N oN cN (fun x => ((p : ℚ_[p]) ^ n)⁻¹ * ((L x).toAdd : ℚ_[p])) (continuous_const.mul (continuous_subtype_val.comp (continuous_toAdd.comp cL))), fun x m => dif_neg m⟩
  have a2 : ∀ x ∈ N, ∀ x' ∈ N, l₂ (x * x') = l₂ x + l₂ x' := fun x hx x' hx' => by
    rw [d1 _ (N.mul_mem hx hx'), d1 x hx, d1 x' hx', show (⟨x * x', N.mul_mem hx hx'⟩ : (⟨N, oN⟩ : OpenSubgroup Y.Q).toSubgroup) = ⟨x, hx⟩ * ⟨x', hx'⟩ from rfl, map_mul, toAdd_mul, PadicInt.coe_add, mul_add]
  have e1 : ∀ x ∈ O ⊓ (G.D v).map (MulAut.conj g).toMonoidHom ⊓ N, l₂ x = l x := fun x hx => by
    rw [d1 x hx.2, L1 ⟨x, hx.2, hx.1.2⟩ ⟨x, hx.2⟩ rfl]
    exact inv_mul_cancel_left₀ (pow_ne_zero n p0) _
  have e0 : ∀ w g', (w = v → ∀ d ∈ G.D v, g' * d * g⁻¹ ∉ N) → ∀ x, g'⁻¹ * x * g' ∈ G.D w → l₂ x = 0 := fun w g' h x hx => by
    by_cases m : x ∈ N
    · rw [d1 x m, L2 w g' h ⟨x, m⟩ (V.xz_mem.2 hx)]; simp
    · exact d0.2 x m
  have hc : ∀ a ∈ O, IsZeroExtendedHom N fun x => l₂ (a * x * a⁻¹) := fun a ha => ⟨d0.1.comp ((continuous_const_mul a).mul_const a⁻¹), fun x hx => d0.2 _ fun h => hx (by simpa [mul_assoc] using nm a⁻¹ (O.inv_mem ha) _ h),
    fun x hx x' hx' => by show l₂ (a * (x * x') * a⁻¹) = l₂ (a * x * a⁻¹) + l₂ (a * x' * a⁻¹); rw [show a * (x * x') * a⁻¹ = a * x * a⁻¹ * (a * x' * a⁻¹) by group]; exact a2 _ (nm a ha x hx) _ (nm a ha x' hx')⟩
  have zj : ∀ j : ℕ, z ^ j ∈ O := fun j => O.pow_mem zO j
  obtain ⟨S, hS⟩ : ∃ S : Y.Q → ℚ_[p], ∀ x, S x = ∑ j ∈ Finset.range p, l₂ (z ^ j * x * (z ^ j)⁻¹) := ⟨_, fun _ => rfl⟩
  have HS : IsZeroExtendedHom N S := ⟨(continuous_finsetSum _ fun j _ => (hc _ (zj j)).1).congr fun x => (hS x).symm, fun x hx => (hS x).trans (Finset.sum_eq_zero fun j _ => (hc _ (zj j)).2.1 x hx), fun x hx x' hx' => by
    rw [hS, hS, hS, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun j _ => (hc _ (zj j)).2.2 x hx x' hx'⟩
  have Sz : ∀ x, S (z * x * z⁻¹) = S x := fun x => by
    have h1 := Finset.sum_range_succ' (fun j => l₂ (z ^ j * x * (z ^ j)⁻¹)) p
    have h2 := Finset.sum_range_succ (fun j => l₂ (z ^ j * x * (z ^ j)⁻¹)) p
    have h3 : l₂ (z ^ p * x * (z ^ p)⁻¹) = l₂ (z ^ 0 * x * (z ^ 0)⁻¹) := by
      by_cases hx : x ∈ N
      · rw [additive_form_conj_eq a2 zp hx]; simp
      · rw [show l₂ (z ^ p * x * (z ^ p)⁻¹) = 0 from (hc _ (zj p)).2.1 x hx]; simp [d0.2 x hx]
    rw [hS, hS, Finset.sum_congr rfl fun j _ => show l₂ (z ^ j * (z * x * z⁻¹) * (z ^ j)⁻¹) = l₂ (z ^ (j + 1) * x * (z ^ (j + 1))⁻¹) by rw [pow_succ]; congr 1; group]
    linear_combination h2 - h1 + h3
  have Sp : ∀ (i : ℕ) x, S (z ^ i * x * (z ^ i)⁻¹) = S x := fun i => i.rec (by simp) fun i h x => by
    rw [show z ^ (i + 1) * x * (z ^ (i + 1))⁻¹ = z * (z ^ i * x * (z ^ i)⁻¹) * z⁻¹ by rw [pow_succ']; group, Sz, h]
  refine ⟨fun x => l₂ x - (p : ℚ_[p])⁻¹ * S x, ⟨d0.1.sub (continuous_const.mul HS.1), fun x hx => by simp [d0.2 x hx, HS.2.1 x hx], fun x hx x' hx' => by show l₂ (x * x') - (p : ℚ_[p])⁻¹ * S (x * x') = l₂ x - (p : ℚ_[p])⁻¹ * S x + (l₂ x' - (p : ℚ_[p])⁻¹ * S x'); rw [a2 x hx x' hx', HS.2.2 x hx x' hx']; ring⟩, fun x => ?_, fun x hx => ?_, fun A hA x hx => ?_⟩
  · simp only [Finset.sum_sub_distrib, Sp, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    rw [mul_inv_cancel_left₀ p0, hS, sub_self]
  · show l₂ x - (p : ℚ_[p])⁻¹ * S x = l x
    by_cases m : x ∈ N
    · have : S x = 0 := by
        rw [hS, ← nw x]
        exact Finset.sum_congr rfl fun j _ => (form_conj_pow_eq_of_same_class nm a2 zO zy j m).symm.trans (e1 _ (nD _ (Subgroup.pow_mem _ yD j) x ⟨hx, m⟩))
      rw [this, mul_zero, sub_zero, e1 x ⟨hx, m⟩]
    · rw [d0.2 x m, HS.2.1 x m, l0 x fun h => m h.2]; simp
  · obtain ⟨⟨w, g', rfl⟩, ne⟩ := hA
    have k0 : ∀ a ∈ O, l₂ (a * x * a⁻¹) = 0 := fun a ha => e0 w (a * g') (fun e d hd hq => by
      have hq' : g' * d * g⁻¹ ∈ O := by
        have := O.mul_mem (O.inv_mem ha) (le hq)
        rwa [show a⁻¹ * (a * g' * d * g⁻¹) = g' * d * g⁻¹ by group] at this
      exact ne _ hq' (by rw [e]; exact inf_conj_vertex_group_eq_map_conj hd hq')) _ (by rw [show (a * g')⁻¹ * (a * x * a⁻¹) * (a * g') = g'⁻¹ * x * g' by group]; exact V.xz_mem.1 hx.2)
    have s0 : S x = 0 := (hS x).trans (Finset.sum_eq_zero fun j _ => k0 _ (zj j))
    have x0 : l₂ x = 0 := by simpa using k0 1 O.one_mem
    show l₂ x - (p : ℚ_[p])⁻¹ * S x = 0
    rw [x0, s0]; simp
theorem edgeGroup_holds : MR' := by
  intro p _ Y k G _ gd rg O N z oN le nm zO zp hz
  exact ⟨fun l hl nw kl => newForm_eq_zero_of_vanishes_layerVertexGroups gd oN le nm zO hz l hl nw kl, fun D hD _ y yD zy l cl l0 ad nw => exists_newForm_extension_vanishing_otherVertexGroups gd rg oN le nm zO zp hz hD yD zy cl l0 ad nw⟩
end ProPGrothendieck.MotivicMarkedExtensions.CurveAtEachPlace.S
