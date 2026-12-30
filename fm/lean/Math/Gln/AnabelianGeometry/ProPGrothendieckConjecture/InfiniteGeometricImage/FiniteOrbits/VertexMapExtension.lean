import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.FiniteOrbits.VertexCochainGluing
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.Centralizers.FormOfFamily
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalCurves.ProPTree.UniversalProperty

noncomputable section
namespace ProPGrothendieck.SO.FiniteOrbits₃
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.MarkedGraphOfGroups ProPGrothendieck.SO.M ProPGrothendieck.SO.C Multiplicative
open AbsoluteGrothendieck.ProcyclicUniformWeights (Cyc)
open scoped Classical
section
variable {F X A : Type} [Group F] [MulAction F X] [Group A]
def ovT : CentralCocycle F X A := ⟨1, by simp, by simp, by simp, by simp⟩
def ovZ (D : Subgroup F) (u : F → X → A) : Prop := ∀ g ∈ D, ∀ h ∈ D, ∀ x, u (g * h) x = u g x * u h (g⁻¹ • x)
def ovA {R : Type} [Add R] (u : F → X → R) : Prop := ∀ g h x, u (g * h) x = u g x + u h (g⁻¹ • x)
theorem isCochainWithBoundary_ovT_iff_ovZ {D : Subgroup F} {u : F → X → A} : isCochainWithBoundary ovT D u ↔ ovZ D u := by simp [isCochainWithBoundary, ovZ, ovT]
variable {W D : Subgroup F} [W.Normal]
theorem smul_quotient_eq_mul (g : F) (x : F ⧸ W) : g • x = g * x := x.inductionOn' fun _ => rfl
theorem smul_quotient_eq_self_iff {z : F} (x : F ⧸ W) : z • x = x ↔ z ∈ W := by rw [smul_quotient_eq_mul, mul_eq_right, QuotientGroup.eq_one_iff]
theorem cocycle_conj_mul_eq {u : F → F ⧸ W → A} (h : ovZ D u) {g z} (a : g ∈ D) (b : z ∈ D) (c : g * z * g⁻¹ ∈ W) (x) : u (g * z * g⁻¹) x * u g x = u g x * u z (g⁻¹ • x) := by
  have := h _ (mul_mem (mul_mem a b) (inv_mem a)) _ a x
  rwa [inv_mul_cancel_right, (smul_quotient_eq_self_iff x).2 (inv_mem c), h _ a _ b, eq_comm] at this
theorem additive_cocycle_inv_conj {R : Type} [AddCommGroup R] {u : F → F ⧸ W → R} (h : ovA u) (g) {z} (c : z ∈ W) (x) : u (g⁻¹ * z * g) (g⁻¹ • x) = u z x := by
  have := h z g x
  rw [show z * g = g * (g⁻¹ * z * g) by group, h, (smul_quotient_eq_self_iff x).2 (inv_mem c), add_comm] at this
  exact add_right_cancel this
theorem smul_mem_map_mk_iff {g} (a : g ∈ D) (x : F ⧸ W) : g • x ∈ D.map (QuotientGroup.mk' W) ↔ x ∈ D.map (QuotientGroup.mk' W) := by
  rw [smul_quotient_eq_mul]; exact Subgroup.mul_mem_cancel_left _ ⟨g, a, rfl⟩
variable [TopologicalSpace F] [IsTopologicalGroup F] [TopologicalSpace A] (o : IsOpen (W : Set F))
include o
theorem exists_induced_cocycle₂ (q : F → A) (c : ContinuousOn q (W ⊓ D : Subgroup F)) (m : ∀ g ∈ W ⊓ D, ∀ h ∈ W ⊓ D, q (g * h) = q g * q h) :
    ∃ u : F → F ⧸ W → A, ContinuousOn u D ∧ ovZ D u ∧ (∀ z ∈ W, u z 1 = q z) ∧ ∀ g, ∀ x ∉ D.map (QuotientGroup.mk' W), u g x = 1 := by
  have := QuotientGroup.discreteTopology o
  have : ∀ x ∈ D.map (QuotientGroup.mk' W), ∃ d ∈ D, (d : F ⧸ W) = x ∧ (x = 1 → d = 1) := fun x ⟨d, a, b⟩ => by
    by_cases e : x = 1
    exacts [⟨1, one_mem _, e.symm, fun _ => rfl⟩, ⟨d, a, b, (absurd · e)⟩]
  choose! σ s1 s2 s3 using this
  have k : ∀ g ∈ D, ∀ x ∈ D.map (QuotientGroup.mk' W), (σ x)⁻¹ * g * σ (g⁻¹ • x) ∈ W ⊓ D := fun g a x b =>
    have b' := (smul_mem_map_mk_iff (inv_mem a) x).2 b
    ⟨(QuotientGroup.eq_one_iff _).1 (by rw [QuotientGroup.mk_mul, QuotientGroup.mk_mul, QuotientGroup.mk_inv, s2 _ b, s2 _ b', smul_quotient_eq_mul]; simp), D.mul_mem (D.mul_mem (D.inv_mem (s1 _ b)) a) (s1 _ b')⟩
  refine ⟨fun g x => if x ∈ D.map (QuotientGroup.mk' W) then q ((σ x)⁻¹ * g * σ (g⁻¹ • x)) else 1, continuousOn_pi.2 fun x => ?_, fun g a h b x => ?_, fun z a => ?_, fun g x s => if_neg s⟩
  · split_ifs with s
    · exact c.comp ((continuous_const_mul _).mul ((continuous_of_discreteTopology (f := σ)).comp (continuous_inv.smul continuous_const))).continuousOn fun g a => k g a x s
    exact continuousOn_const
  · simp only [smul_mem_map_mk_iff (inv_mem a)]
    split_ifs with s
    · rw [← m _ (k g a x s) _ (k h b _ ((smul_mem_map_mk_iff (inv_mem a) x).2 s))]
      simp [mul_assoc, mul_smul]
    exact (one_mul 1).symm
  simp [(smul_quotient_eq_self_iff _).2 (inv_mem a), s3 1 (one_mem _), one_mem]
theorem exists_shapiro_cocycle_of_isHom {p : ℕ} [Fact p.Prime] {m : F → ℤ_[p]} (h : IsHom p W m) : ∃ μ : F → F ⧸ W → ℤ_[p], Continuous μ ∧ ovA μ ∧ ∀ z ∈ W, ∀ g : F, μ z g = m (g⁻¹ * z * g) := by
  obtain ⟨u, a, b, c, -⟩ := exists_induced_cocycle₂ (D := ⊤) (A := Multiplicative ℤ_[p]) o m (h.1.mono fun _ a => a.1) fun g a i b => h.2 g a.1 i b.1
  have b' : ovA (R := ℤ_[p]) u := fun g h => b g trivial h trivial
  exact ⟨u, continuousOn_univ.1 a, b', fun z n g => (additive_cocycle_inv_conj b' g n g).symm.trans ((congrArg _ (by simp [smul_quotient_eq_mul])).trans (c _ (Subgroup.Normal.conj_mem' inferInstance _ n g)))⟩
end
variable {p : ℕ} [Fact p.Prime] {Y : SurfaceActionWeightCriterion.ClosedProPSurfaceGroup p} {k : ℕ} {G : CuspidalGraphOfGroups Y.Q k 0} {W : Subgroup Y.Q} [W.Normal] {y g} (gd : G.Good p y g) (o : IsOpen (W : Set Y.Q))
include gd o
theorem product_eq_zero_of_split_vertices_edges {φ μ : Y.Q → Y.Q ⧸ W → ℤ_[p]} (cφ : Continuous φ) (cμ : Continuous μ) (a1 : ovA φ) (a2 : ovA μ) (κ : _ → _ → ℤ_[p]) (T : _ → _ → Prop) (T1 : ∀ w, ∀ d ∈ G.D w, ∀ x, T w (d⁻¹ • x) ↔ T w x)
    (h1 : ∀ w, ∀ d ∈ G.D w, ∀ x, T w x → φ d x + κ w (d⁻¹ • x) = κ w x) (h2 : ∀ w, ∀ z ∈ G.D w, z ∈ W → ∀ x, ¬ T w x → μ z x = 0)
    (h3 : ∀ e, ∀ z ∈ Subgroup.zpowers (G.c e), z ∈ W → ∀ x, φ z x = 0 ∧ (φ (G.t e) x + κ (G.vo e) ((G.t e)⁻¹ • x) - κ (G.vt e) x) * μ z x = 0) {h} (a b : Fin h → W) (r : ProPGrothendieck.rel a b = 1) :
    familySymplecticForm (fun i => (a i).1) (fun i => (b i).1) (φ · 1) (μ · 1) = 0 := by
  have := QuotientGroup.discreteTopology o
  have : MeasureValuedCocycles.Pf (Multiplicative ℤ_[p]) := {}
  choose n n1 using fun w => cochains_conj_of_eq_on_stabilizers (A := Multiplicative ℤ_[p]) ovT (Z := G.D w) (u := fun g x => if T w x then 1 else ofAdd (μ g x)) (u' := 1) (isCochainWithBoundary_ovT_iff_ovZ.2 fun g a h _ x => by
    simp only [T1 w g a]; split_ifs; exacts [(one_mul 1).symm, a2 g h x]) (isCochainWithBoundary_ovT_iff_ovZ.2 fun _ _ _ _ _ => (one_mul 1).symm) fun z a x e => ite_eq_left_iff.2 (h2 w z a ((smul_quotient_eq_self_iff x).1 e) x)
  have n2 : ∀ w, ∀ d ∈ G.D w, ∀ x, ¬ T w x → (n w x).toAdd + μ d x = (n w (d⁻¹ • x)).toAdd := fun w d a x t => by simpa [t] using congrArg toAdd ((n1 w).1 d a x)
  have φ0 : ∀ x, φ 1 x = 0 := fun x => by simpa using a1 1 1 x
  have μ0 : ∀ x, μ 1 x = 0 := fun x => by simpa using a2 1 1 x
  have ev : Continuous fun z : (Y.Q ⧸ W → ℤ_[p]) × _ => z.1 z.2 := continuous_prod_of_discrete_right.2 continuous_apply
  let u w g x := if T w x then κ w x * μ g x else φ g x * (n w (g⁻¹ • x)).toAdd
  have u0 : ∀ w, ∀ z ∈ G.D w, z ∈ W → ∀ x, φ z x = 0 → u w z x = κ w x * μ z x := fun w z a b x e => ite_eq_left_iff.2 fun t => by rw [e, h2 w z a b x t, zero_mul, mul_zero]
  obtain ⟨H, -, -, H1, -⟩ := exists_glue_vertex_cochains (A := Multiplicative ℤ_[p]) ⟨fun g h x => .ofAdd (φ g x * μ h (g⁻¹ • x)), fun _ _ _ _ => mul_comm _ _, by simp [φ0], by simp [μ0], fun g h k x => by
      simp only [← ofAdd_add, a1 g h, a2 h k, mul_inv_rev, mul_smul]; congr 1; ring⟩ (proP_surfaceGroup Y) gd.1 (Pt.lim_main p _ _ _ G gd.2.2.2.2.1) proP_multiplicative_padicInt₃
    (fun x => ((continuous_apply x).comp (cφ.comp continuous_fst)).mul (ev.comp ((cμ.comp continuous_snd).prodMk (continuous_fst.inv.smul continuous_const)))) u 1
    (fun w => Continuous.continuousOn (continuous_pi fun x => (continuous_const.mul ((continuous_apply x).comp cμ)).if_const _
      (((continuous_apply x).comp cφ).mul ((continuous_of_discreteTopology (f := fun x => (n w x).toAdd)).comp (continuous_inv.smul continuous_const)))))
    (fun w g a h b x => show u w (g * h) x = u w g x + u w h _ + φ g x * μ h _ by
      simp only [u, T1 w g a, a1 g h, a2 g h, mul_inv_rev, mul_smul]
      split_ifs with t
      · linear_combination -μ h (g⁻¹ • x) * h1 w g a x t
      linear_combination -φ g x * n2 w h b _ (mt (T1 w g a x).1 t)) (fun e z a x f => show u _ z x + 0 + φ z x * _ = 0 + u _ _ _ + φ _ x * μ _ _ by
      have m := (smul_quotient_eq_self_iff x).1 f
      have i := h3 e z a m x
      rw [u0 _ _ ((edge_generator_eq_and_zpowers_mem gd.1 e).2 z a).1 m x i.1, u0 _ _ ((edge_generator_eq_and_zpowers_mem gd.1 e).2 z a).2 (Subgroup.Normal.conj_mem' inferInstance _ m _) _ ((additive_cocycle_inv_conj a1 _ m x).trans i.1), additive_cocycle_inv_conj a2 _ m, i.1]
      linear_combination -i.2) 0
  have := fun h => primitive_surfaceRelation_eq_sum (h := h) (f := fun w : W => φ w 1) (m := fun w => μ w 1) (H := fun w => (H w 1).toAdd) (fun x y => (a1 x y 1).trans (by rw [(smul_quotient_eq_self_iff _).2 (inv_mem x.2)])) fun x y =>
    (congrArg toAdd (H1 x trivial y trivial 1)).trans (by simp only [(smul_quotient_eq_self_iff _).2 (inv_mem x.2)]; rfl)
  exact (this h a b).symm.trans (r ▸ this 0 Fin.elim0 Fin.elim0)
theorem pairing_extension_by_one_eq_zero {A : Type} [Group A] [TopologicalSpace A] [MeasureValuedCocycles.Pf A] (pr : ProP p A) (v) (q : Y.Q → A) (c : ContinuousOn q (W ⊓ G.D v : Subgroup _)) (m : ∀ g ∈ W ⊓ G.D v, ∀ h ∈ W ⊓ G.D v, q (g * h) = q g * q h)
    (q1 : ∀ z ∈ W ⊓ G.D v, ∀ i f, f * z * f⁻¹ ∈ Cyc (G.c i) → q z = 1) : ∃ ρ : Y.Q → A, Continuous ρ ∧ (∀ g ∈ W, ∀ h, ρ (g * h) = ρ g * ρ h) ∧ (∀ z ∈ W ⊓ G.D v, ρ z = q z) ∧
    (∀ w, ∀ z ∈ G.D w, ∀ d, d * z * d⁻¹ ∈ W → (w = v → ∀ s ∈ G.D v, d * s ∉ W) → ρ (d * z * d⁻¹) = 1) ∧ ∀ (f : A → ℤ_[p]) m, Continuous f → (∀ x y, f (x * y) = f x + f y) → IsHom p W m → (∀ z ∈ W ⊓ G.D v, m z = 0) →
      ∀ h (a b : Fin h → W), ProPGrothendieck.rel a b = 1 → familySymplecticForm (fun i => (a i).1) (fun i => (b i).1) (fun z => f (ρ z)) m = 0 := by
  have := QuotientGroup.discreteTopology o
  obtain ⟨u0, c0, z0, e0, n0⟩ := exists_induced_cocycle₂ o q c m
  let u w := if w = v then u0 else 1
  let T w (x : Y.Q ⧸ W) := w = v → x ∉ (G.D v).map (QuotientGroup.mk' W)
  have T1 : ∀ w, ∀ d ∈ G.D w, ∀ x, T w (d • x) ↔ T w x := fun w d a x => forall_congr' fun e => not_congr (smul_mem_map_mk_iff (e ▸ a) x)
  have T2 : ∀ w g x, T w x → u w g x = 1 := fun w g x t => by simp only [u]; split_ifs with e; exacts [n0 g x (t e), rfl]
  have nm : W.Normal := inferInstance
  have u2 : ∀ w, ∀ z ∈ G.D w, z ∈ W → ∀ i f, f * z * f⁻¹ ∈ Cyc (G.c i) → ∀ x, u w z x = 1 := fun w z a b i f e x => by_contra fun n => n <| T2 w z x <| by
    rintro rfl ⟨d, s, rfl⟩
    have t := nm.conj_mem _ b d⁻¹
    have := cocycle_conj_mul_eq z0 (inv_mem s) a t 1
    rw [e0 _ t, q1 _ ⟨t, (G.D w).mul_mem (mul_mem (inv_mem s) a) (inv_mem (inv_mem s))⟩ i (f * d) (by simpa [mul_assoc] using e), one_mul, left_eq_mul, inv_inv, smul_quotient_eq_mul, mul_one] at this
    exact n (by simpa [u] using this)
  have ed := fun e => (edge_generator_eq_and_zpowers_mem gd.1 e).2
  obtain ⟨H, κ, cH, H1, κ1, H2, H3⟩ := exists_glue_vertex_cochains ovT (proP_surfaceGroup Y) gd.1 (Pt.lim_main p _ _ _ G gd.2.2.2.2.1) pr (fun _ => continuous_const) u 1
    (fun w => by simp only [u]; split_ifs with e; exacts [e ▸ c0, continuousOn_const]) (fun w => isCochainWithBoundary_ovT_iff_ovZ.2 (by simp only [u]; split_ifs with e; exacts [e ▸ z0, fun _ _ _ _ _ => (one_mul 1).symm]))
    (fun e z a x f => by
      have b := (smul_quotient_eq_self_iff x).1 f
      simp [ovE, ovT, u2 _ z (ed e z a).1 b e 1 (by simpa [Cyc] using Subgroup.le_topologicalClosure _ a), u2 _ _ (ed e z a).2 (nm.conj_mem' _ b _) e (G.t e) (by simpa [mul_assoc, Cyc] using Subgroup.le_topologicalClosure _ a)]) v
  rw [isCochainWithBoundary_ovT_iff_ovZ] at H1
  have H4 : ∀ w, ∀ z ∈ G.D w, z ∈ W → ∀ x, u w z x = 1 → H z x = 1 := fun w z a b x e => by simpa [e, (smul_quotient_eq_self_iff x).2 (inv_mem b)] using H2 w z a x
  refine ⟨(H · 1), (continuous_apply 1).comp cH, fun g a h => (H1 g trivial h trivial 1).trans (by rw [(smul_quotient_eq_self_iff _).2 (inv_mem a)]), fun z a => by simpa [κ1, u, e0 z a.1] using H2 v z a.2 1,
    fun w z a d b n => ?_, fun f m cf fa hm m0 h a b r => ?_⟩
  · have := cocycle_conj_mul_eq H1 (g := d) (z := z) trivial trivial b 1
    rwa [H4 w z a (by simpa [mul_assoc] using nm.conj_mem' _ b d) _ (T2 _ _ _ fun e ⟨s, i, j⟩ => n e s i ((QuotientGroup.eq_one_iff _).1 (by
      rw [QuotientGroup.mk_mul, show (s : Y.Q ⧸ W) = _ from j, smul_quotient_eq_mul]; simp))), mul_one, mul_eq_right] at this
  obtain ⟨μ, cμ, μ1, μ2⟩ := exists_shapiro_cocycle_of_isHom o hm
  have h2 : ∀ w, ∀ z ∈ G.D w, z ∈ W → ∀ x, ¬ T w x → μ z x = 0 := fun w z a b x t => by_contra fun n => t <| by
    rintro rfl ⟨d, s, rfl⟩
    exact n ((μ2 z b d).trans (m0 _ ⟨nm.conj_mem' _ b d, (G.D w).mul_mem (mul_mem (inv_mem s) a) s⟩))
  refine Eq.trans ?_ (product_eq_zero_of_split_vertices_edges gd o (φ := fun g x => f (H g x)) (continuous_pi fun x => cf.comp ((continuous_apply x).comp cH)) cμ (fun g h x => by simp only [H1 g trivial h trivial, fa]) μ1 (fun w x => f (κ w x)) T
    (fun w d a => T1 w _ (inv_mem a)) (fun w d a x t => by rw [← fa, H2 w d a, T2 w d x t, mul_one]) h2 (fun e z a b x => ⟨?_, ?_⟩) a b r)
  · have : ∀ z : W, μ z 1 = m z := fun z => by simpa using μ2 z z.2 1
    simp only [familySymplecticForm, this]
  · rw [H4 _ z (ed e z a).1 b x (u2 _ z (ed e z a).1 b e 1 (by simpa [Cyc] using Subgroup.le_topologicalClosure _ a) x)]
    simpa using fa 1 1
  refine mul_eq_zero.2 (or_iff_not_imp_right.2 fun n => ?_)
  have t1 := not_not.1 (mt (h2 _ z (ed e z a).1 b x) n)
  have t2 := not_not.1 (mt (h2 _ _ (ed e z a).2 (nm.conj_mem' _ b _) ((G.t e)⁻¹ • x)) (by rwa [additive_cocycle_inv_conj μ1 _ b]))
  rw [← fa, H3 e x fun s i => ?_]
  · simp
  simp [ovE, ovT, T2 _ s _ ((T1 _ s (ed e s i).1 x).2 t1), T2 _ ((G.t e)⁻¹ * s * G.t e) ((G.t e)⁻¹ • s • x) (by simpa [mul_smul] using (T1 _ _ (ed e s i).2 _).2 t2)]
end ProPGrothendieck.SO.FiniteOrbits₃
