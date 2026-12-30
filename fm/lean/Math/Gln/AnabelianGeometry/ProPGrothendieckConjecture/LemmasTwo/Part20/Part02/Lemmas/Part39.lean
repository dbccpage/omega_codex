import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.FiniteOrbits.VertexMapExtension

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.CurveAtEachPlace.V
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.MarkedGraphOfGroups ProPGrothendieck.SO.M ProPGrothendieck.SO.C ProPGrothendieck.SO.FiniteOrbits₃ Multiplicative MulAction
open AbsoluteGrothendieck.ProcyclicUniformWeights (Cyc)
open scoped Classical
section
variable {F X A : Type} [Group F] [MulAction F X] [Group A]
theorem cocycle_conj_of_fixed_point {D : Subgroup F} {u : F → X → A} (h : ovZ D u) {d z : F} (a : d ∈ D) (b : z ∈ D) {x : X} (e : z • x = x) : u (d * z * d⁻¹) (d • x) * u d (d • x) = u d (d • x) * u z x := by
  have i := h _ (mul_mem (mul_mem a b) (inv_mem a)) _ a (d • x)
  have j : (d * z * d⁻¹)⁻¹ • d • x = d • x := by
    rw [inv_smul_eq_iff, mul_smul, mul_smul, inv_smul_smul, e]
  rw [inv_mul_cancel_right, j, h _ a _ b, inv_smul_smul] at i
  exact i.symm
theorem xz_in [TopologicalSpace F] [IsTopologicalGroup F] [TopologicalSpace X] [DiscreteTopology X] [ContinuousSMul F X] [TopologicalSpace A] (D : Subgroup F) (x₁ : X) (q : F → A)
    (c : ContinuousOn q (D ⊓ stabilizer F x₁ : Subgroup F)) (m : ∀ g ∈ D ⊓ stabilizer F x₁, ∀ h ∈ D ⊓ stabilizer F x₁, q (g * h) = q g * q h) :
    ∃ u : F → X → A, ContinuousOn u D ∧ ovZ D u ∧ (∀ z ∈ D ⊓ stabilizer F x₁, u z x₁ = q z) ∧ ∀ g x, (∀ d ∈ D, d • x₁ ≠ x) → u g x = 1 := by
  let S : Set X := {x | ∃ d ∈ D, d • x₁ = x}
  have : ∀ x ∈ S, ∃ d ∈ D, d • x₁ = x ∧ (x = x₁ → d = 1) := fun x ⟨d, a, b⟩ => by
    by_cases e : x = x₁
    exacts [⟨1, one_mem _, by rw [one_smul, e], fun _ => rfl⟩, ⟨d, a, b, (absurd · e)⟩]
  choose! σ s1 s2 s3 using this
  have hS : ∀ g ∈ D, ∀ x, g • x ∈ S ↔ x ∈ S := fun g a x =>
    ⟨fun ⟨d, b, e⟩ => ⟨g⁻¹ * d, mul_mem (inv_mem a) b, by rw [mul_smul, e, inv_smul_smul]⟩, fun ⟨d, b, e⟩ => ⟨g * d, mul_mem a b, by rw [mul_smul, e]⟩⟩
  have k : ∀ g ∈ D, ∀ x ∈ S, (σ x)⁻¹ * g * σ (g⁻¹ • x) ∈ D ⊓ stabilizer F x₁ := fun g a x b =>
    have b' := (hS _ (inv_mem a) x).2 b
    ⟨D.mul_mem (D.mul_mem (D.inv_mem (s1 _ b)) a) (s1 _ b'), (mem_stabilizer_iff.2 (by rw [mul_smul, mul_smul, s2 _ b', smul_inv_smul, inv_smul_eq_iff, s2 _ b]) : _ ∈ stabilizer F x₁)⟩
  refine ⟨fun g x => if x ∈ S then q ((σ x)⁻¹ * g * σ (g⁻¹ • x)) else 1, continuousOn_pi.2 fun x => ?_, fun g a h b x => ?_, fun z a => ?_, fun g x s => if_neg fun ⟨d, a, e⟩ => s d a e⟩
  · split_ifs with s
    · exact c.comp ((continuous_const_mul _).mul ((continuous_of_discreteTopology (f := σ)).comp (continuous_inv.smul continuous_const))).continuousOn fun g a => k g a x s
    exact continuousOn_const
  · simp only [hS _ (inv_mem a)]
    split_ifs with s
    · rw [← m _ (k g a x s) _ (k h b _ ((hS _ (inv_mem a) x).2 s))]
      simp [mul_assoc, mul_smul]
    exact (one_mul 1).symm
  · have i : z⁻¹ • x₁ = x₁ := inv_smul_eq_iff.2 (mem_stabilizer_iff.1 a.2).symm
    have o : x₁ ∈ S := ⟨1, one_mem _, one_smul _ _⟩
    simp [i, o, s3 x₁ o rfl]
theorem xz_st (O : Subgroup F) (a z : F) : z • a⁻¹ • ((1 : F) : F ⧸ O) = a⁻¹ • ((1 : F) : F ⧸ O) ↔ a * z * a⁻¹ ∈ O := by
  rw [eq_inv_smul_iff, ← mul_smul, ← mul_smul, ← mem_stabilizer_iff, stabilizer_quotient]
theorem xz_mem {D : Subgroup F} {g x : F} : x ∈ D.map (MulAut.conj g).toMonoidHom ↔ g⁻¹ * x * g ∈ D :=
  ⟨by rintro ⟨y, h, rfl⟩; simpa [mul_assoc] using h, fun h => ⟨_, h, by simp [mul_assoc]⟩⟩
end
theorem xz_gl {p : ℕ} [Fact p.Prime] {Y : SurfaceActionWeightCriterion.ClosedProPSurfaceGroup p} {k : ℕ} {G : CuspidalGraphOfGroups Y.Q k 0} {y g₀} (gd : G.Good p y g₀) (O : OpenSubgroup Y.Q) (v) (g : Y.Q)
    (f : ↥(O.toSubgroup ⊓ (G.D v).map (MulAut.conj g).toMonoidHom) →* Multiplicative ℤ_[p]) (cf : Continuous f) (f1 : ∀ i h (y : ↥(O.toSubgroup ⊓ (G.D v).map (MulAut.conj g).toMonoidHom)), h * y.1 * h⁻¹ ∈ Cyc (G.c i) → f y = 1) :
    ∃ l : O.toSubgroup →* Multiplicative ℤ_[p], Continuous l ∧ (∀ (y : ↥(O.toSubgroup ⊓ (G.D v).map (MulAut.conj g).toMonoidHom)) (z : O.toSubgroup), z.1 = y → l z = f y) ∧
      ∀ w g', (w = v → ∀ d ∈ G.D v, g' * d * g⁻¹ ∉ O.toSubgroup) → ∀ z : O.toSubgroup, z.1 ∈ (G.D w).map (MulAut.conj g').toMonoidHom → l z = 1 := by
  have := QuotientGroup.discreteTopology O.isOpen'
  have : MeasureValuedCocycles.Pf (Multiplicative ℤ_[p]) := {}
  let x₀ : Y.Q ⧸ O.toSubgroup := ((1 : Y.Q) : Y.Q ⧸ O.toSubgroup)
  have st : ∀ a z : Y.Q, z • a⁻¹ • x₀ = a⁻¹ • x₀ ↔ a * z * a⁻¹ ∈ O.toSubgroup := xz_st O.toSubgroup
  have hm : ∀ z ∈ G.D v ⊓ stabilizer Y.Q (g⁻¹ • x₀), g * z * g⁻¹ ∈ O.toSubgroup ⊓ (G.D v).map (MulAut.conj g).toMonoidHom := fun z a => ⟨(st g z).1 a.2, z, a.1, rfl⟩
  let q : Y.Q → Multiplicative ℤ_[p] := fun z => if h : g * z * g⁻¹ ∈ O.toSubgroup ⊓ (G.D v).map (MulAut.conj g).toMonoidHom then f ⟨_, h⟩ else 1
  have cq : ContinuousOn q (G.D v ⊓ stabilizer Y.Q (g⁻¹ • x₀) : Subgroup Y.Q) := continuousOn_iff_continuous_domRestrict.2 (by
    have e : Set.domRestrict (G.D v ⊓ stabilizer Y.Q (g⁻¹ • x₀) : Subgroup Y.Q) q = fun z => f ⟨g * z.1 * g⁻¹, hm z.1 z.2⟩ := funext fun z => dif_pos (hm z.1 z.2)
    rw [e]
    exact cf.comp (((continuous_const.mul continuous_subtype_val).mul continuous_const).subtype_mk _))
  obtain ⟨u0, c0, z0, e0, n0⟩ := xz_in (G.D v) (g⁻¹ • x₀) q cq fun a ha b hb => by
    simp only [q]
    rw [dif_pos (hm a ha), dif_pos (hm b hb), dif_pos (hm _ (mul_mem ha hb)), ← map_mul]
    exact congrArg f (Subtype.ext (show g * (a * b) * g⁻¹ = g * a * g⁻¹ * (g * b * g⁻¹) by group))
  let u : Fin (G.r + 1) → Y.Q → Y.Q ⧸ O.toSubgroup → Multiplicative ℤ_[p] := fun w => if w = v then u0 else 1
  have u2 : ∀ w, ∀ z ∈ G.D w, ∀ x, z • x = x → ∀ i h, h * z * h⁻¹ ∈ Cyc (G.c i) → u w z x = 1 := fun w z a x fx i h e => by
    simp only [u]
    split_ifs with ew
    · subst ew
      by_cases hx : ∃ d ∈ G.D w, d • g⁻¹ • x₀ = x
      · obtain ⟨d, hd, rfl⟩ := hx
        have a' : d⁻¹ * z * d ∈ G.D w := mul_mem (mul_mem (inv_mem hd) a) hd
        have f' : (d⁻¹ * z * d) • g⁻¹ • x₀ = g⁻¹ • x₀ := by rw [mul_smul, mul_smul, fx, inv_smul_smul]
        have := cocycle_conj_of_fixed_point z0 hd a' f'
        rw [e0 _ ⟨a', f'⟩, show q (d⁻¹ * z * d) = 1 from (dif_pos (hm _ ⟨a', f'⟩)).trans (f1 i (h * d * g⁻¹) _ (by simpa [mul_assoc] using e)), mul_one, mul_eq_right] at this
        simpa [mul_assoc] using this
      · exact n0 z x fun d hd e => hx ⟨d, hd, e⟩
    · rfl
  have ed := fun e => (edge_generator_eq_and_zpowers_mem gd.1 e).2
  obtain ⟨H, κ, cH, H1, κ1, H2, -⟩ := exists_glue_vertex_cochains ovT (proP_surfaceGroup Y) gd.1 (Pt.lim_main p _ _ _ G gd.2.2.2.2.1) proP_multiplicative_padicInt₃ (fun _ => continuous_const) u 1
    (fun w => by simp only [u]; split_ifs with e; exacts [e ▸ c0, continuousOn_const]) (fun w => isCochainWithBoundary_ovT_iff_ovZ.2 (by simp only [u]; split_ifs with e; exacts [e ▸ z0, fun _ _ _ _ _ => (one_mul 1).symm]))
    (fun e z a x fx => by
      simp [ovE, ovT, u2 _ z (ed e z a).1 x fx e 1 (by simpa [Cyc] using Subgroup.le_topologicalClosure _ a),
        u2 _ _ (ed e z a).2 ((G.t e)⁻¹ • x) (by rw [mul_smul, mul_smul, smul_inv_smul, fx]) e (G.t e) (by simpa [mul_assoc, Cyc] using Subgroup.le_topologicalClosure _ a)]) v
  rw [isCochainWithBoundary_ovT_iff_ovZ] at H1
  have cj : ∀ a z : Y.Q, a * z * a⁻¹ ∈ O.toSubgroup → H (a * z * a⁻¹) x₀ = H z (a⁻¹ • x₀) := fun a z m => by
    have := cocycle_conj_of_fixed_point H1 (d := a) (z := z) trivial trivial ((st a z).2 m)
    rw [smul_inv_smul, mul_comm] at this
    exact mul_left_cancel this
  have vx : ∀ w, ∀ z ∈ G.D w, ∀ a : Y.Q, a * z * a⁻¹ ∈ O.toSubgroup → H (a * z * a⁻¹) x₀ = u w z (a⁻¹ • x₀) := fun w z hz a m => by
    have := H2 w z hz (a⁻¹ • x₀)
    rw [inv_smul_eq_iff.2 ((st a z).2 m).symm, mul_comm] at this
    rw [cj a z m]
    exact mul_left_cancel this
  have fo : ∀ z : O.toSubgroup, z.1⁻¹ • x₀ = x₀ := fun z => by
    have := (st 1 z.1⁻¹).2 (by simp)
    simpa using this
  refine ⟨.mk' (fun z => H z.1 x₀) fun a b => (H1 a.1 trivial b.1 trivial x₀).trans (by rw [fo a]), ((continuous_apply x₀).comp cH).comp continuous_subtype_val, fun y z e => ?_, fun w g' n z hz => ?_⟩
  · obtain ⟨z', hz', e'⟩ := y.2.2
    replace e' : g * z' * g⁻¹ = y.1 := e'
    have m : g * z' * g⁻¹ ∈ O.toSubgroup := e' ▸ y.2.1
    show H z.1 x₀ = f y
    rw [e, ← e', vx v z' hz' g m]
    simp only [u, if_true]
    rw [e0 z' ⟨hz', (st g z').2 m⟩]
    exact (dif_pos (hm z' ⟨hz', (st g z').2 m⟩)).trans (congrArg f (Subtype.ext e'))
  · obtain ⟨z', hz', e'⟩ := hz
    replace e' : g' * z' * g'⁻¹ = z.1 := e'
    have m : g' * z' * g'⁻¹ ∈ O.toSubgroup := e' ▸ z.2
    show H z.1 x₀ = 1
    rw [← e', vx w z' hz' g' m]
    simp only [u]
    split_ifs with ew
    · refine n0 z' _ fun d hd e => n ew d hd ?_
      have := (st 1 (g' * d * g⁻¹)).1 (by rw [inv_one, one_smul, mul_smul, mul_smul, e, smul_inv_smul])
      simpa using this
    · rfl
end ProPGrothendieck.MotivicMarkedExtensions.CurveAtEachPlace.V
