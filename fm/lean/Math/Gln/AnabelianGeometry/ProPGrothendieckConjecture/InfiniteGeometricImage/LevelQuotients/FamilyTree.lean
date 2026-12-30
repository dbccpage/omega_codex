import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.LevelQuotients.GraphOfGroups
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.WeightCriterion.RightTranslationExtension

noncomputable section
namespace ProPGrothendieck.SO.M
open Filter Topology AbsoluteGrothendieck AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.ProcyclicUniformWeights.UniformWeights₂ AbsoluteGrothendieck.MarkedGraphOfGroups AbsoluteGrothendieck.NodalSurfaceGroup ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.SO.U
open scoped Pointwise
section
variable {F : Type} [Group F]
def conjugateSubgroup₂ (H : Subgroup F) (f : F) : Subgroup F := H.comap (MulAut.conj f⁻¹).toMonoidHom
theorem mem_conjugateSubgroup_iff₃ {H : Subgroup F} {f x : F} : x ∈ conjugateSubgroup₂ H f ↔ f⁻¹ * x * f ∈ H := by simp [conjugateSubgroup₂]
theorem conjugateSubgroup_conjugateSubgroup (H : Subgroup F) (f g : F) : conjugateSubgroup₂ (conjugateSubgroup₂ H g) f = conjugateSubgroup₂ H (f * g) := Subgroup.ext fun x => by simp [mem_conjugateSubgroup_iff₃, mul_assoc]
theorem conjugateSubgroup_mul_of_mem {H : Subgroup F} (f : F) {d : F} (h : d ∈ H) : conjugateSubgroup₂ H (f * d) = conjugateSubgroup₂ H f := by
  rw [← conjugateSubgroup_conjugateSubgroup, show conjugateSubgroup₂ H d = H from Subgroup.ext fun x => by rw [mem_conjugateSubgroup_iff₃, mul_mem_cancel_right h, mul_mem_cancel_left (inv_mem h)]]
theorem conj_mem_of_conjugateSubgroup_le {H K : Subgroup F} {f g : F} (h : conjugateSubgroup₂ H f ≤ conjugateSubgroup₂ K g) : ∀ d ∈ H, (f⁻¹ * g)⁻¹ * d * (f⁻¹ * g) ∈ K := fun d m => by
  simpa [mul_assoc] using mem_conjugateSubgroup_iff₃.1 (h (x := f * d * f⁻¹) (mem_conjugateSubgroup_iff₃.2 (by simpa [mul_assoc] using m)))
variable [TopologicalSpace F] [IsTopologicalGroup F]
theorem cyc_conj₂ (c t : F) : Cyc (t * c * t⁻¹) = conjugateSubgroup₂ (Cyc c) t := Subgroup.ext fun x =>
  ⟨fun m => mem_conjugateSubgroup_iff₃.2 (by simpa [mul_assoc] using conj_mem_cyc_conj_of_mem₂ t⁻¹ m), fun m => by simpa [mul_assoc] using conj_mem_cyc_conj_of_mem₂ t (mem_conjugateSubgroup_iff₃.1 m)⟩
theorem eventually_conjugateSubgroup_ne {H K : Subgroup F} (h : IsClosed (H : Set F)) (k : IsClosed (K : Set F)) {f f' : F} (n : conjugateSubgroup₂ H f ≠ conjugateSubgroup₂ K f') : ∀ᶠ g in 𝓝 f, conjugateSubgroup₂ H g ≠ conjugateSubgroup₂ K f' := by
  by_cases a : conjugateSubgroup₂ K f' ≤ conjugateSubgroup₂ H f
  · obtain ⟨x, u, v⟩ := SetLike.not_le_iff_exists.1 fun b => n (le_antisymm b a)
    refine eventually_of_mem ((k.isOpen_compl.preimage (show Continuous fun g : F => f'⁻¹ * (g * (f⁻¹ * x * f) * g⁻¹) * f' by fun_prop)).mem_nhds
      fun m => v (mem_conjugateSubgroup_iff₃.2 (by simpa [mul_assoc] using m))) fun g m e => m (mem_conjugateSubgroup_iff₃.1 (e.le (mem_conjugateSubgroup_iff₃.2 ?_)))
    simpa [mul_assoc] using mem_conjugateSubgroup_iff₃.1 u
  · obtain ⟨x, u, v⟩ := SetLike.not_le_iff_exists.1 a
    exact eventually_of_mem ((h.isOpen_compl.preimage (show Continuous fun g : F => g⁻¹ * x * g by fun_prop)).mem_nhds fun m => v (mem_conjugateSubgroup_iff₃.2 m)) fun g m e => m (mem_conjugateSubgroup_iff₃.1 (e.ge u))
end
set_option maxHeartbeats 400000 in
theorem treeOfFamily_holds : TreeOfFamily := by
  rintro p _ M l S ⟨ne, n1, og, fa⟩
  have hP : SecondMomentDistributions.ProP p l.Y.Q := C.proP_surfaceGroup l.Y
  have hM := isProPSurfaceGroup_surfaceSystem_top l.Y.sf
  obtain ⟨-, m2, m3, -⟩ := malnormal_main p l.Y.Q l.Y.g _ _ hP hM
  obtain ⟨α, αc, hα⟩ := exists_continuous_action_on_level l
  have au : ∀ (u : l.O.toSubgroup) x, α u x = l.q u * x * (l.q u)⁻¹ := fun u => l.sur.forall.2 fun w => (hα u w (u * w * u⁻¹) rfl).trans (by simp)
  have αS : ∀ d, ∀ a ∈ S, α d a ∈ S := fun d => l.sur.forall.2 fun u m =>
    hα d u ⟨_, l.O.isNormal'.conj_mem _ u.2 d⟩ rfl ▸ fa _ ⟨d, rfl⟩ u _ rfl m
  have cS : ∀ t, ∀ a ∈ S, t * a * t⁻¹ ∈ S := l.sur.forall.2 fun u a m => au u a ▸ αS u a m
  obtain ⟨k, G, hk, hG, hR, rt⟩ := exists_graphOfGroups_edges_roots ne n1 og cS
  have rc : ∀ e, tbR S (G.c e) := fun e => (rt _).2 ⟨e, conjCyc_refl₂ _⟩
  have i1 : ∀ b x, α b (α b⁻¹ x) = x := fun b x => by simp
  have i2 : ∀ b x, α b⁻¹ (α b x) = x := fun b x => by simp
  have am : ∀ b {x y}, y ∈ Cyc x → α b y ∈ Cyc (α b x) := fun b _ _ => map_mem_cyc_map (α b).toMonoidHom (αc b)
  have pe : ∀ b e, ∃ e', ConjCyc (G.c e') (α b (G.c e)) := fun b e => (rt _).1 ⟨as_max _ (αc b) (rc e).1, (rc e).2.elim fun a h => ⟨_, αS b a h.1, am b h.2⟩⟩
  obtain ⟨_, ms⟩ : ∃ _ : MulAction M.Q (Subgroup l.Y.Q), ∀ (b : M.Q) (H : Subgroup l.Y.Q) x, x ∈ b • H ↔ α b⁻¹ x ∈ H :=
    ⟨MulAction.compHom _ α, fun b H x => (Subgroup.mem_pointwise_smul_iff_inv_smul_mem (a := α b)).trans (by rw [map_inv]; rfl)⟩
  have sc : ∀ (b : M.Q) H f, b • conjugateSubgroup₂ H f = conjugateSubgroup₂ (b • H) (α b f) := fun b H f => Subgroup.ext fun x => by simp only [ms, mem_conjugateSubgroup_iff₃, map_mul, map_inv (α b⁻¹), i2]
  have ev : ∀ H (u : l.O.toSubgroup) f, u.1 • conjugateSubgroup₂ H f = conjugateSubgroup₂ H (l.q u * f) := fun H u f => Subgroup.ext fun x => by
    rw [ms, mem_conjugateSubgroup_iff₃, mem_conjugateSubgroup_iff₃, show α u.1⁻¹ x = _ from au u⁻¹ x]
    simp [mul_assoc]
  have cD : ∀ v, IsClosed (G.D v : Set l.Y.Q) := fun v => (hG.1.1 v).1
  have cC : ∀ c : l.Y.Q, IsClosed (Cyc c : Set l.Y.Q) := fun c => Subgroup.isClosed_topologicalClosure _
  have sp : ∀ {H K : Subgroup l.Y.Q}, IsClosed (H : Set l.Y.Q) → IsClosed (K : Set l.Y.Q) → ∀ {f f'}, conjugateSubgroup₂ H f ≠ conjugateSubgroup₂ K f' → ∀ᶠ b in 𝓝 (1 : M.Q), b • conjugateSubgroup₂ H f ≠ conjugateSubgroup₂ K f' :=
    fun {H K} h k {f f'} n => (eventually_smul_iff_eventually_nhds l.O.isOpen l.con l.sur (ev H) (· ≠ conjugateSubgroup₂ K f') f).2 (eventually_conjugateSubgroup_ne h k n)
  let V1 : SubMulAction M.Q (Subgroup l.Y.Q) := ⟨{H | ∃ v f, H = conjugateSubgroup₂ (G.D v) f}, by
    rintro b _ ⟨v, f, rfl⟩
    obtain ⟨-, I, g, h, -⟩ := nodal_tree_functoriality p l.Y.odd _ _ _ _ _ _ _ _ k k G G (α b) hP hM hM hG hG (αc b) (pe b) fun e => (pe b⁻¹ e).imp fun e' h => by
      have := conjCyc_symm₂ (conjCyc_map (α b).toMonoidHom (αc b) h)
      exact i1 b (G.c e) ▸ this
    exact ⟨_, _, by rw [sc, show b • G.D v = conjugateSubgroup₂ (G.D (I.σ v)) (g v) from Subgroup.ext fun x => by rw [ms, h, i1, mem_conjugateSubgroup_iff₃], conjugateSubgroup_conjugateSubgroup]⟩⟩
  let V2 : SubMulAction M.Q (Subgroup l.Y.Q) := ⟨{H | ∃ e f, H = conjugateSubgroup₂ (Cyc (G.c e)) f}, by
    rintro b _ ⟨e, f, rfl⟩
    obtain ⟨e', t, h⟩ := pe b e
    exact ⟨e', _, by
      rw [sc, show b • Cyc (G.c e) = Cyc (α b (G.c e)) from Subgroup.ext fun x => (ms _ _ _).trans ⟨fun m => i1 b x ▸ am b m, fun m => i2 b (G.c e) ▸ am b⁻¹ m⟩, h, cyc_conj₂, conjugateSubgroup_conjugateSubgroup]⟩⟩
  let E : SubMulAction M.Q (V2 × V1) := ⟨{x | x.1.1 ≤ x.2.1}, fun b _ h y m => (ms b _ y).2 (h ((ms b _ y).1 m))⟩
  let a : _ → _ → V1 := fun v f => ⟨_, v, f, rfl⟩
  let c : _ → _ → V2 := fun e f => ⟨_, e, f, rfl⟩
  have sa : ∀ x, ∃ v f, x = a v f := fun x => x.2.imp fun v h => h.imp fun f h => Subtype.ext h
  have sc' : ∀ x, ∃ e f, x = c e f := fun x => x.2.imp fun v h => h.imp fun f h => Subtype.ext h
  have ea : ∀ v (u : l.O.toSubgroup) f, u.1 • a v f = a v (l.q u * f) := fun v u f => Subtype.ext (ev _ u f)
  have ec : ∀ e (u : l.O.toSubgroup) f, u.1 • c e f = c e (l.q u * f) := fun v u f => Subtype.ext (ev _ u f)
  have ma : ∀ v f, ∀ d ∈ G.D v, a v (f * d) = a v f := fun v f d h => Subtype.ext (conjugateSubgroup_mul_of_mem f h)
  have s1 : ∀ x y : V1, x ≠ y → ∀ᶠ b in 𝓝 (1 : M.Q), b • x ≠ y := by
    rintro ⟨_, v, f, rfl⟩ ⟨_, w, g, rfl⟩ n
    exact (sp (cD v) (cD w) fun e => n (Subtype.ext e)).mono fun b h e => h (congrArg Subtype.val e)
  have s2 : ∀ x y : V2, x ≠ y → ∀ᶠ b in 𝓝 (1 : M.Q), b • x ≠ y := by
    rintro ⟨_, v, f, rfl⟩ ⟨_, w, g, rfl⟩ n
    exact (sp (cC _) (cC _) fun e => n (Subtype.ext e)).mono fun b h e => h (congrArg Subtype.val e)
  have cl : ∀ v, ∀ y ∈ G.D v, Cyc y ≤ G.D v := fun v y m => Subgroup.topologicalClosure_minimal _ (Subgroup.zpowers_le.2 m) (cD v)
  have c1 : ∀ e, G.c e ∈ G.D (G.vt e) := fun e => G.hy _
  have c0 : ∀ e, (G.t e)⁻¹ * G.c e * G.t e ∈ G.D (G.vo e) := fun e => by
    rw [show G.c e = _ from eq_inv_of_mul_eq_one_right (hG.1.2.1 e)]
    simpa [mul_assoc, CuspidalGraphOfGroups.vo] using G.hy (.inl (e, false))
  let n1 : _ → _ → E := fun e f => ⟨(c e f, a (G.vt e) f), fun x m => mem_conjugateSubgroup_iff₃.2 (cl _ _ (c1 e) (mem_conjugateSubgroup_iff₃.1 m))⟩
  let n0 : _ → _ → E := fun e f => ⟨(c e f, a (G.vo e) (f * G.t e)), fun x m => mem_conjugateSubgroup_iff₃.2 (cl _ _ (c0 e) (by simpa [mul_assoc] using conj_mem_cyc_conj_of_mem₂ (G.t e)⁻¹ (mem_conjugateSubgroup_iff₃.1 m)))⟩
  have e1 : ∀ e (u : l.O.toSubgroup) f, u.1 • n1 e f = n1 e (l.q u * f) := fun e u f => Subtype.ext (Prod.ext (ec e u f) (ea _ u f))
  have e0 : ∀ e (u : l.O.toSubgroup) f, u.1 • n0 e f = n0 e (l.q u * f) := fun e u f => Subtype.ext (Prod.ext (ec e u f) ((ea _ u _).trans (congrArg (a _) (mul_assoc _ _ _).symm)))
  have fl : ∀ (x : E) e f, x.1.1 = c e f → x = n1 e f ∨ x = n0 e f := by
    rintro ⟨⟨_, _, v, g, rfl⟩, h⟩ e f rfl
    obtain ⟨rfl, m⟩ | ⟨rfl, m⟩ := hR.2.1 e v _ _ (rc e).1.1 (self_mem_cyc₃ _) (conj_mem_of_conjugateSubgroup_le h _ (self_mem_cyc₃ _))
    · exact .inl (Subtype.ext (Prod.ext rfl ((congrArg (a _) (by group)).trans (ma _ f _ m))))
    · exact .inr (Subtype.ext (Prod.ext rfl ((congrArg (a _) (by group)).trans (ma _ (f * G.t e) _ m))))
  have ij : ∀ {v w f g}, a v f = a w g → v = w ∧ f⁻¹ * g ∈ G.D w := fun h => hR.1 _ _ _ (conj_mem_of_conjugateSubgroup_le (congrArg Subtype.val h).le)
  have jc : ∀ {e f g}, c e f = c e g → g⁻¹ * f ∈ Cyc (G.c e) := fun {e f g} h => m2 _ _ _ (rc e).1 (rc e).1.1 (self_mem_cyc₃ _) (by
    simpa using conj_mem_of_conjugateSubgroup_le (congrArg Subtype.val h).le _ (self_mem_cyc₃ _))
  have nt : ∀ v, ¬ ∀ g, g ∈ G.D v := fun v h => by
    have : ∀ w, w = v := fun w => (hR.1 w v 1 fun _ _ => h _).1
    exact hR.2.2.1 ⟨0, hk⟩ ((this _).trans (this _).symm) (this (G.vt ⟨0, hk⟩) ▸ h _)
  have nl' := fun {X : Type} [MulAction M.Q X] {n : l.Y.Q → X} h (φ : X → ZMod p) => isLocallyConstant_iff_eventually_smul l.O.isOpen l.con l.sur (n := n) h φ
  have ls : ∀ x : E, ∃ z ∈ S, ∀ u : l.O.toSubgroup, u.1 • x = x → Commute (l.q u) z := fun x => by
    obtain ⟨e, f, h⟩ := sc' x.1.1
    obtain ⟨z, z1, z2⟩ := (rc e).2
    refine ⟨_, cS f z z1, fun u m => ?_⟩
    replace m : u.1 • x.1.1 = x.1.1 := congrArg (fun y : E => y.1.1) m
    rw [h, ec] at m
    obtain ⟨ε, -, -, r, -⟩ := m3 (G.c e)
    obtain ⟨s, hs⟩ := r.ge (jc m)
    obtain ⟨t, rfl⟩ := r.ge z2
    rw [show l.q u = f * ε s * f⁻¹ by rw [hs]; group]
    exact ((Commute.all s t).map ε).conj f
  refine ⟨treeOfAction p (V := V1 ⊕ V2) (E := E) ⟨fun x => .inr x.1.1, fun _ _ => rfl⟩ ⟨fun x => .inl x.1.2, fun _ _ => rfl⟩ ⟨.inl (a 0 1)⟩
    ⟨finite_orbitRel_quotient_of_cover l.sur (Sum.elim (fun v f => .inl (a v f)) fun e f => .inr (c e f)) ?_ ?_, ?_⟩ ⟨finite_orbitRel_quotient_of_cover l.sur (Sum.elim n1 n0) ?_ fun x => ?_, fun x y n => ?_⟩ (fun φ L h => ?_) fun h L => ?_, ?_, fun u m => ?_, ls⟩
  · rintro (v | e) u f
    exacts [congrArg Sum.inl (ea v u f), congrArg Sum.inr (ec e u f)]
  · rintro (x | x)
    · obtain ⟨v, f, rfl⟩ := sa x
      exact ⟨.inl v, f, rfl⟩
    · obtain ⟨v, f, rfl⟩ := sc' x
      exact ⟨.inr v, f, rfl⟩
  · rintro (x | x) (y | y) n
    exacts [(s1 x y fun e => n (congrArg _ e)).mono fun b h e => h (Sum.inl_injective e), .of_forall fun _ => Sum.inl_ne_inr, .of_forall fun _ => Sum.inr_ne_inl,
      (s2 x y fun e => n (congrArg _ e)).mono fun b h e => h (Sum.inr_injective e)]
  · rintro (e | e)
    exacts [e1 e, e0 e]
  · obtain ⟨e, f, h⟩ := sc' x.1.1
    exact (fl x e f h).elim (fun h => ⟨.inl e, f, h⟩) fun h => ⟨.inr e, f, h⟩
  · by_cases h : x.1.1 = y.1.1
    · exact (s1 x.1.2 y.1.2 fun e => n (Subtype.ext (Prod.ext h e))).mono fun b k e => k (congrArg (·.1.2) e)
    · exact (s2 _ _ h).mono fun b k e => k (congrArg (·.1.1) e)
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
    have L1 : isLocallyInvariant M.Q φ := fun x => by
      obtain ⟨v, f, rfl⟩ := sa x
      exact (nl' (ea v) φ).1 (by simp only [hφ]; exact A1 v) f
    refine ⟨Sum.elim φ ψ, ?_, funext fun x => show φ x.1.2 - ψ x.1.1 = h x by rw [hψ _ x rfl, sub_sub_cancel]⟩
    rintro (x | x)
    · exact L1 x
    · obtain ⟨e, f, rfl⟩ := sc' x
      filter_upwards [L1 (n1 e f).1.2, L (n1 e f)] with b u v
      exact (hψ _ (b • n1 e f) rfl).trans ((congrArg₂ (· - ·) u v).trans (hψ _ (n1 e f) rfl).symm)
  · intro x
    by_contra! h
    obtain x | x := x
    · obtain ⟨v, f, rfl⟩ := sa x
      refine nt v fun g => ?_
      obtain ⟨u, hu⟩ := l.sur (f * g * f⁻¹)
      simpa [hu] using (ij ((Sum.inl_injective (h u.1)).symm.trans (ea v u f))).2
    · obtain ⟨e, f, rfl⟩ := sc' x
      refine nt _ fun g => cl _ _ (c1 e) ?_
      obtain ⟨u, hu⟩ := l.sur (f * g * f⁻¹)
      simpa [hu] using jc ((ec e u f).symm.trans (Sum.inr_injective (h u.1)))
  · have : ∀ H : Subgroup l.Y.Q, u.1 • H = H := fun H => Subgroup.ext fun x => by
      rw [ms, show α u.1⁻¹ x = _ from au u⁻¹ x, map_inv, show l.q u = 1 from m]
      simp
    refine ⟨?_, fun x => Subtype.ext (Prod.ext (Subtype.ext (this _)) (Subtype.ext (this _)))⟩
    rintro (x | x)
    exacts [congrArg Sum.inl (Subtype.ext (this _)), congrArg Sum.inr (Subtype.ext (this _))]
end ProPGrothendieck.SO.M
