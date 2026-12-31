import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.LevelQuotients.FamilyTree

noncomputable section
namespace ProPGrothendieck.SO.W
open Filter Topology AbsoluteGrothendieck AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.ProcyclicUniformWeights.UniformWeights₂ AbsoluteGrothendieck.MarkedGraphOfGroups AbsoluteGrothendieck.NodalSurfaceGroup ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.SO.U ProPGrothendieck.SO.M
open scoped Pointwise
variable {p : ℕ} [Fact p.Prime] {B O : Type} [Group B] [Group O] [TopologicalSpace O] (ι : O →* B)
def locallyConstantAlongOrbits {X Z : Type} [MulAction B X] (φ : X → Z) : Prop := ∀ x, IsLocallyConstant fun u => φ (ι u • x)
variable (p) in
def wT {V X : Type} [MulAction B V] [MulAction B X] (o t : X →[B] V) : Prop := Nonempty V ∧ (∃ s : Set V, s.Finite ∧ ∀ x, ∃ u, ∃ y ∈ s, x = ι u • y) ∧ (∃ s : Set X, s.Finite ∧ ∀ x, ∃ u, ∃ y ∈ s, x = ι u • y) ∧
  (∀ f : V → ZMod p, locallyConstantAlongOrbits ι f → f ∘ t = f ∘ o → ∀ v w, f v = f w) ∧ ∀ h : X → ZMod p, locallyConstantAlongOrbits ι h → ∃ f : V → ZMod p, locallyConstantAlongOrbits ι f ∧ f ∘ t - f ∘ o = h
theorem exists_tree_with_cyclic_edge_stabilizers [CompactSpace O] {Y : ClosedProPSurfaceGroup p} (q : O →* Y.Q) (cq : Continuous q) (sq : Function.Surjective q) (α : B →* MulAut Y.Q) (αc : ∀ b, Continuous (α b)) (au : ∀ u x, α (ι u) x = q u * x * (q u)⁻¹) {k} (G : CuspidalGraphOfGroups Y.Q k 0)
    (hG : G.Good p (nl _) Y.g) (hR : G.Rig) (pe : ∀ b e, ∃ e', ConjCyc (G.c e') (α b (G.c e))) : ∃ (V X : Type) (_ : MulAction B V) (_ : MulAction B X) (o t : X →[B] V), wT p ι o t ∧
      (∀ x : V, ∃ v w, ∀ u, ι u • x = x → q (w⁻¹ * u * w) ∈ G.D v) ∧ ∀ x : X, ∃ c, ∀ u, ι u • x = x ↔ q u ∈ Cyc c := by
  have hP : SecondMomentDistributions.ProP p Y.Q := C.proP_surfaceGroup Y
  have hM := isProPSurfaceGroup_surfaceSystem_top Y.sf
  obtain ⟨-, m2, -⟩ := malnormal_main p Y.Q Y.g _ _ hP hM
  have rc := fun e => (hG.2.1.1 e).1
  have i1 : ∀ b x, α b (α b⁻¹ x) = x := fun b x => by simp
  have i2 : ∀ b x, α b⁻¹ (α b x) = x := fun b x => by simp
  have am : ∀ b {x y}, y ∈ Cyc x → α b y ∈ Cyc (α b x) := fun b _ _ => map_mem_cyc_map (α b).toMonoidHom (αc b)
  obtain ⟨_, ms⟩ : ∃ _ : MulAction B (Subgroup Y.Q), ∀ (b : B) (H : Subgroup Y.Q) x, x ∈ b • H ↔ α b⁻¹ x ∈ H :=
    ⟨MulAction.compHom _ α, fun b H x => (Subgroup.mem_pointwise_smul_iff_inv_smul_mem (a := α b)).trans (by rw [map_inv]; rfl)⟩
  have sc : ∀ (b : B) H f, b • conjugateSubgroup₂ H f = conjugateSubgroup₂ (b • H) (α b f) := fun b H f => Subgroup.ext fun x => by simp only [ms, mem_conjugateSubgroup_iff₃, map_mul, map_inv (α b⁻¹), i2]
  have ev : ∀ H (u : O) f, ι u • conjugateSubgroup₂ H f = conjugateSubgroup₂ H (q u * f) := fun H u f => Subgroup.ext fun x => by
    rw [ms, mem_conjugateSubgroup_iff₃, mem_conjugateSubgroup_iff₃, ← map_inv, au]
    simp [mul_assoc]
  have cD : ∀ v, IsClosed (G.D v : Set Y.Q) := fun v => (hG.1.1 v).1
  let V1 : SubMulAction B (Subgroup Y.Q) := ⟨{H | ∃ v f, H = conjugateSubgroup₂ (G.D v) f}, by
    rintro b _ ⟨v, f, rfl⟩
    obtain ⟨-, I, g, h, -⟩ := nodal_tree_functoriality p Y.odd _ _ _ _ _ _ _ _ k k G G (α b) hP hM hM hG hG (αc b) (pe b) fun e => (pe b⁻¹ e).imp fun e' h => by
      have := conjCyc_symm₂ (conjCyc_map (α b).toMonoidHom (αc b) h)
      exact i1 b (G.c e) ▸ this
    exact ⟨_, _, by rw [sc, show b • G.D v = conjugateSubgroup₂ (G.D (I.σ v)) (g v) from Subgroup.ext fun x => by rw [ms, h, i1, mem_conjugateSubgroup_iff₃], conjugateSubgroup_conjugateSubgroup]⟩⟩
  let V2 : SubMulAction B (Subgroup Y.Q) := ⟨{H | ∃ e f, H = conjugateSubgroup₂ (Cyc (G.c e)) f}, by
    rintro b _ ⟨e, f, rfl⟩
    obtain ⟨e', t, h⟩ := pe b e
    exact ⟨e', _, by
      rw [sc, show b • Cyc (G.c e) = Cyc (α b (G.c e)) from Subgroup.ext fun x => (ms _ _ _).trans ⟨fun m => i1 b x ▸ am b m, fun m => i2 b (G.c e) ▸ am b⁻¹ m⟩, h, cyc_conj₂, conjugateSubgroup_conjugateSubgroup]⟩⟩
  let E : SubMulAction B (V2 × V1) := ⟨{x | x.1.1 ≤ x.2.1}, fun b _ h y m => (ms b _ y).2 (h ((ms b _ y).1 m))⟩
  let a : _ → _ → V1 := fun v f => ⟨_, v, f, rfl⟩
  let c : _ → _ → V2 := fun e f => ⟨_, e, f, rfl⟩
  have sa : ∀ x, ∃ v f, x = a v f := fun x => x.2.imp fun v h => h.imp fun f h => Subtype.ext h
  have sc' : ∀ x, ∃ e f, x = c e f := fun x => x.2.imp fun v h => h.imp fun f h => Subtype.ext h
  have ea : ∀ v (u : O) f, ι u • a v f = a v (q u * f) := fun v u f => Subtype.ext (ev _ u f)
  have ec : ∀ e (u : O) f, ι u • c e f = c e (q u * f) := fun v u f => Subtype.ext (ev _ u f)
  have ma : ∀ v f, ∀ d ∈ G.D v, a v (f * d) = a v f := fun v f d h => Subtype.ext (conjugateSubgroup_mul_of_mem f h)
  have cl : ∀ v, ∀ y ∈ G.D v, Cyc y ≤ G.D v := fun v y m => Subgroup.topologicalClosure_minimal _ (Subgroup.zpowers_le.2 m) (cD v)
  have c1 : ∀ e, G.c e ∈ G.D (G.vt e) := fun e => G.hy _
  have c0 : ∀ e, (G.t e)⁻¹ * G.c e * G.t e ∈ G.D (G.vo e) := fun e => by
    rw [show G.c e = _ from eq_inv_of_mul_eq_one_right (hG.1.2.1 e)]
    simpa [mul_assoc, CuspidalGraphOfGroups.vo] using G.hy (.inl (e, false))
  let n1 : _ → _ → E := fun e f => ⟨(c e f, a (G.vt e) f), fun x m => mem_conjugateSubgroup_iff₃.2 (cl _ _ (c1 e) (mem_conjugateSubgroup_iff₃.1 m))⟩
  let n0 : _ → _ → E := fun e f => ⟨(c e f, a (G.vo e) (f * G.t e)), fun x m => mem_conjugateSubgroup_iff₃.2 (cl _ _ (c0 e) (by simpa [mul_assoc] using conj_mem_cyc_conj_of_mem₂ (G.t e)⁻¹ (mem_conjugateSubgroup_iff₃.1 m)))⟩
  have e1 : ∀ e (u : O) f, ι u • n1 e f = n1 e (q u * f) := fun e u f => Subtype.ext (Prod.ext (ec e u f) (ea _ u f))
  have e0 : ∀ e (u : O) f, ι u • n0 e f = n0 e (q u * f) := fun e u f => Subtype.ext (Prod.ext (ec e u f) ((ea _ u _).trans (congrArg (a _) (mul_assoc _ _ _).symm)))
  have fl : ∀ (x : E) e f, x.1.1 = c e f → x = n1 e f ∨ x = n0 e f := by
    rintro ⟨⟨_, _, v, g, rfl⟩, h⟩ e f rfl
    obtain ⟨rfl, m⟩ | ⟨rfl, m⟩ := hR.2.1 e v _ _ (rc e).1 (self_mem_cyc₃ _) (conj_mem_of_conjugateSubgroup_le h _ (self_mem_cyc₃ _))
    · exact .inl (Subtype.ext (Prod.ext rfl ((congrArg (a _) (by group)).trans (ma _ f _ m))))
    · exact .inr (Subtype.ext (Prod.ext rfl ((congrArg (a _) (by group)).trans (ma _ (f * G.t e) _ m))))
  have ij : ∀ {v w f g}, a v f = a w g → v = w ∧ f⁻¹ * g ∈ G.D w := fun h => hR.1 _ _ _ (conj_mem_of_conjugateSubgroup_le (congrArg Subtype.val h).le)
  have jc : ∀ {e f g}, c e f = c e g → g⁻¹ * f ∈ Cyc (G.c e) := fun {e f g} h => m2 _ _ _ (rc e) (rc e).1 (self_mem_cyc₃ _) (by
    simpa using conj_mem_of_conjugateSubgroup_le (congrArg Subtype.val h).le _ (self_mem_cyc₃ _))
  have nl' : ∀ {X : Type} [MulAction B X] {n : Y.Q → X}, (∀ u f, ι u • n f = n (q u * f)) → ∀ φ : X → ZMod p, IsLocallyConstant (fun f => φ (n f)) ↔ ∀ f, IsLocallyConstant fun u => φ (ι u • n f) := fun h φ =>
    ⟨fun L f => by simp only [h]; exact L.comp_continuous (cq.mul continuous_const), fun L s => (cq.isClosedMap.isQuotientMap cq sq).isOpen_preimage.1 (by have := L 1 s; simp only [h, mul_one] at this; exact this)⟩
  have fi : ∀ {X I : Type} [MulAction B X] [Finite I] (n : I → Y.Q → X), (∀ i u f, ι u • n i f = n i (q u * f)) → (∀ x, ∃ i f, x = n i f) → ∃ s : Set X, s.Finite ∧ ∀ x, ∃ u, ∃ y ∈ s, x = ι u • y := fun n h k =>
    ⟨_, Set.finite_range (n · 1), fun x => by obtain ⟨i, f, rfl⟩ := k x; obtain ⟨u, rfl⟩ := sq f; exact ⟨u, _, ⟨i, rfl⟩, by rw [h, mul_one]⟩⟩
  refine ⟨V1 ⊕ V2, E, inferInstance, inferInstance, ⟨fun x => .inr x.1.1, fun _ _ => rfl⟩, ⟨fun x => .inl x.1.2, fun _ _ => rfl⟩, ⟨⟨.inl (a 0 1)⟩,
    fi (Sum.elim (fun v f => .inl (a v f)) fun e f => .inr (c e f)) ?_ ?_, fi (Sum.elim n1 n0) ?_ fun x => ?_, fun φ L h => ?_, fun h L => ?_⟩, ?_, fun x => ?_⟩
  · rintro (v | e) u f
    exacts [congrArg Sum.inl (ea v u f), congrArg Sum.inr (ec e u f)]
  · rintro (x | x)
    · obtain ⟨v, f, rfl⟩ := sa x
      exact ⟨.inl v, f, rfl⟩
    · obtain ⟨v, f, rfl⟩ := sc' x
      exact ⟨.inr v, f, rfl⟩
  · rintro (e | e)
    exacts [e1 e, e0 e]
  · obtain ⟨e, f, h⟩ := sc' x.1.1
    exact (fl x e f h).elim (fun h => ⟨.inl e, f, h⟩) fun h => ⟨.inr e, f, h⟩
  · replace h : ∀ x : E, φ (.inl x.1.2) = φ (.inr x.1.1) := congrFun h
    have k := hG.2.2.1 (fun v f => φ (.inl (a v f))) (fun v => (nl' (ea v) fun x => φ (.inl x)).2 fun f => L (.inl _)) (fun v f d m => by rw [ma v f d m])
      fun e f => (h (n0 e f)).trans (h (n1 e f)).symm
    have : ∀ x, φ x = φ (.inl (a 0 1)) := by
      rintro (x | x)
      · obtain ⟨v, f, rfl⟩ := sa x
        exact k _ _ _ _
      · obtain ⟨e, f, rfl⟩ := sc' x
        exact (h (n1 e f)).symm.trans (k _ _ _ _)
    exact fun v w => (this v).trans (this w).symm
  · obtain ⟨A, A1, A2, A3⟩ := su_holds₃ p _ k G hP hG.1 hG.2.2.2.2.1 (fun e f => h (n0 e f) - h (n1 e f))
      (fun e => ((nl' (e0 e) h).2 fun f => L _).sub ((nl' (e1 e) h).2 fun f => L _)) fun e f => by
        have : c e (f * G.c e) = c e f := Subtype.ext (conjugateSubgroup_mul_of_mem f (self_mem_cyc₃ _))
        rw [show n1 e (f * G.c e) = n1 e f from Subtype.ext (Prod.ext this (ma _ f _ (c1 e))),
          show n0 e (f * G.c e) = n0 e f from Subtype.ext (Prod.ext this ((congrArg (a _) (by group)).trans (ma _ (f * G.t e) _ (c0 e))))]
    have : ∀ x, ∃ z, ∀ v f, x = a v f → z = A v f := fun x => by
      obtain ⟨v, f, rfl⟩ := sa x
      refine ⟨A v f, fun w g e => ?_⟩
      obtain ⟨rfl, m⟩ := ij e
      rw [← A2 _ f _ m, mul_inv_cancel_left]
    choose φ hφ using this
    replace hφ : ∀ v f, φ (a v f) = A v f := fun v f => hφ _ v f rfl
    have : ∀ y, ∃ z, ∀ x : E, x.1.1 = y → z = φ x.1.2 - h x := fun y => by
      obtain ⟨e, f, rfl⟩ := sc' y
      refine ⟨φ (n1 e f).1.2 - h (n1 e f), fun x m => ?_⟩
      obtain rfl | rfl := fl x e f m
      · rfl
      · change φ (a _ _) - _ = φ (a _ _) - _
        rw [hφ, hφ]
        linear_combination -A3 e f
    choose ψ hψ using this
    have L1 : locallyConstantAlongOrbits ι φ := fun x => by
      obtain ⟨v, f, rfl⟩ := sa x
      exact (nl' (ea v) φ).1 (by simp only [hφ]; exact A1 v) f
    refine ⟨Sum.elim φ ψ, ?_, funext fun x => show φ x.1.2 - ψ x.1.1 = h x by rw [hψ _ x rfl, sub_sub_cancel]⟩
    rintro (x | x)
    · exact L1 x
    · obtain ⟨e, f, rfl⟩ := sc' x
      exact (funext fun u => hψ _ (ι u • n1 e f) rfl :).symm ▸ (L1 (n1 e f).1.2).sub (L (n1 e f))
  · rintro (x | x)
    · obtain ⟨v, f, rfl⟩ := sa x
      obtain ⟨w, rfl⟩ := sq f
      exact ⟨v, w, fun u m => by simpa [mul_assoc] using (ij ((Sum.inl_injective m).symm.trans (ea v u _))).2⟩
    · obtain ⟨e, f, rfl⟩ := sc' x
      obtain ⟨w, rfl⟩ := sq f
      exact ⟨_, w, fun u m => cl _ _ (c1 e) (by simpa [mul_assoc] using jc ((ec e u _).symm.trans (Sum.inr_injective m)))⟩
  obtain ⟨e, f, h⟩ := sc' x.1.1
  obtain ⟨v, g, h'⟩ := sa x.1.2
  refine ⟨f * G.c e * f⁻¹, fun u => ?_⟩
  rw [cyc_conj₂]
  have z : ∀ H f, q u ∈ conjugateSubgroup₂ H f → ι u • conjugateSubgroup₂ H f = conjugateSubgroup₂ H f := fun H f m => by rw [ev, ← conjugateSubgroup_mul_of_mem f (mem_conjugateSubgroup_iff₃.1 m)]; congr 1; group
  refine ⟨fun m => mem_conjugateSubgroup_iff₃.2 (by simpa [mul_assoc] using jc ((ec e u f).symm.trans (h ▸ congrArg (fun y : E => y.1.1) m))), fun m => Subtype.ext (Prod.ext (Subtype.ext ?_) (Subtype.ext ?_))⟩
  · exact show ι u • x.1.1.1 = _ by rw [h]; exact z _ _ m
  · have := x.2 (show q u ∈ x.1.1.1 by rw [h]; exact m)
    exact show ι u • x.1.2.1 = _ by rw [h'] at this ⊢; exact z _ _ this
variable {ι} {V X U : Type} [MulAction B V] [MulAction B X] {o t : X →[B] V} (T : wT p ι o t) [Group U] [TopologicalSpace U] [IsTopologicalGroup U] {i : O →* U} {j : U →* B} (e : ∀ u, j (i u) = ι u) (oi : IsOpenMap i)
  (nm : ∀ w, ∃ c : O → O, Continuous c ∧ ∀ u, w * i u = i (c u) * w)
include T e oi nm
theorem exists_tree_function_cocycle {k : X → ZMod p} {f : V → ZMod p} (lf : locallyConstantAlongOrbits ι f) (ψ : U → ZMod p) (ψ0 : ∀ u, ψ (i u) = 0) (hk : ∀ w x, k (j w • x) = k x + ψ w * (f (t x) - f (o x))) :
    ∃ (F : V → ZMod p) (y : U → ZMod p), locallyConstantAlongOrbits ι F ∧ F ∘ t - F ∘ o = k ∧ (∀ᶠ w in 𝓝 1, y w = 0) ∧ ∀ w v, F (j w • v) = F v + ψ w * f v + y w := by
  obtain ⟨⟨v⟩, -, -, con, sur⟩ := T
  obtain ⟨F, L, d⟩ := sur k fun x => by simp only [← e, hk, ψ0]; exact .const _
  refine ⟨F, fun w => F (j w • v) - F v - ψ w * f v, L, d, mem_of_superset ((oi _ ((L v).isOpen_fiber (F v))).mem_nhds ⟨1, by simp, map_one i⟩) (by rintro _ ⟨u, m, rfl⟩; simpa [ψ0, e, sub_eq_zero] using m), fun w z => ?_⟩
  obtain ⟨c, cc, h⟩ := nm w
  have := con (fun v => F (j w • v) - F v - ψ w * f v) (fun x => (IsLocallyConstant.sub (by simpa only [← e, smul_smul, ← map_mul, h, Function.comp_def] using (L (j w • x)).comp_continuous cc) (L x)).sub ((lf x).comp (ψ w * ·))) (funext fun x => by
    have a := congrFun d (j w • x)
    have b := congrFun d x
    simp only [Pi.sub_apply, Function.comp, map_smul, hk] at a b ⊢
    linear_combination a - b) z v
  linear_combination this
end ProPGrothendieck.SO.W
