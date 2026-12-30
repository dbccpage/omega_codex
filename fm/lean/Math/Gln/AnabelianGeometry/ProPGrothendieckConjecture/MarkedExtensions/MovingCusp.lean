import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedExtensions.GroupExtensions.Main
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.Assembly.PullbackReduction

noncomputable section
namespace ProPGrothendieck.MarkedExtensions₂
open Multiplicative ProPGrothendieck.MeasureValuedCocycles ProPGrothendieck.CuspidalExtension
theorem mapToMovingCusp_holds : MapToMovingCusp := by
  intro p _ g n X U B P E _ _ _ _ _ _ _ _ _ r A α ⟨h1, h2, _, h4⟩
  have cz := (unitriangular_CU_holds p g _ U.P U.A.N.S (U.fo.hy)).1
  refine ⟨⟨fun i => ⟨i, h2 i⟩, fun l m hl hm => ?_⟩, ?_⟩
  · obtain ⟨l', a, b⟩ := exists_padicHom_factor_through_phi U.A l hl
    obtain ⟨m', c, d⟩ := exists_padicHom_factor_through_phi U.A m hm
    have e1 : l ∘ α = l' ∘ A.φ := funext fun q => by simp [← b, h1]
    have e2 : m ∘ α = m' ∘ A.φ := funext fun q => by simp [← d, h1]
    rw [e1, e2, A.orientationCompat _ _ a c, ← U.A.orientationCompat _ _ a c]
    congr 1 <;> funext q
    exacts [b q, d q]
  let R (e : E) (e' : U.E) : Prop := U.A.N.π e' = r (A.N.π e) ∧ ∀ q, KernelConj U.A.N e' (α q) = α (KernelConj A.N e q)
  have un : ∀ e a b, R e a → R e b → a = b := fun e a b ha hb => eq_comm.1 (inv_mul_eq_one.1 (Mx_eq_one_of_centralizes_j U.A.N cz _ (by simp [ha.1, hb.1]) fun q => by
    obtain ⟨q, rfl⟩ := α.surjective q
    rw [← j_kernelConj, map_mul, MulAut.mul_apply, ha.2, ← hb.2, map_inv]; simp))
  choose Θ t1 t2 t3 using fun e => h4 e trivial
  have hR : ∀ e, R e (Θ e) := fun e => ⟨t1 e, fun q => U.A.N.inj (by rw [j_kernelConj]; exact t3 e _ _ (j_kernelConj _ _ _).symm)⟩
  have hj : ∀ q, Θ (A.N.j q) = U.A.N.j (α q) := fun q => un _ _ _ (hR _) ⟨by simp [Mx_proj_comp_j], fun x => by rw [kernelConj_j_eq_conj, kernelConj_j_eq_conj]; simp⟩
  have hc : Continuous Θ := by
    suffices c : IsClosed {z : E × U.E | Θ z.1 = z.2} from continuous_iff_isClosed.2 fun C hC => by
      convert ((c.inter (hC.preimage continuous_snd)).isCompact.image continuous_fst).isClosed using 1
      ext x; simp
    have : {z : E × U.E | Θ z.1 = z.2} = {z : E × U.E | U.A.N.π z.2 = r (A.N.π z.1)} ∩ ⋂ q, {z | KernelConj U.A.N z.2 (α q) = α (KernelConj A.N z.1 q)} := by
      ext z; simp only [Set.mem_inter_iff, Set.mem_iInter]
      exact ⟨fun h => show R z.1 z.2 from (show Θ z.1 = z.2 from h) ▸ hR z.1, fun h => un _ _ _ (hR _) h⟩
    rw [this]
    exact (isClosed_eq (by fun_prop) (by fun_prop)).inter (isClosed_iInter fun q => isClosed_eq (continuous_kernelConj_apply _ continuous_snd continuous_const)
      (α.continuous_toFun.comp (continuous_kernelConj_apply _ continuous_fst continuous_const)))
  let T : E →* U.E := MonoidHom.mk' Θ fun a b => un _ _ _ (hR _) ⟨by simp [t1], fun q => by rw [map_mul, map_mul, MulAut.mul_apply, MulAut.mul_apply, (hR _).2, (hR _).2]⟩
  refine ⟨⟨T, hc⟩, fun e => ⟨t1 e, t2 e⟩, hj, fun hr => ⟨(injective_iff_map_eq_one T).2 fun e he => ?_, fun e' => ?_⟩⟩
  · have he : Θ e = 1 := he
    obtain ⟨q, rfl⟩ := (A.N.ex e).1 (hr.1 (by rw [← t1, he, map_one, map_one]))
    rw [hj] at he
    rw [α.injective (U.A.N.inj (he.trans (by simp)) : α q = α 1), map_one]
  · obtain ⟨e, he⟩ := (hr.2.comp A.N.surj) (U.A.N.π e')
    obtain ⟨q, hq⟩ := (U.A.N.ex (e' * (Θ e)⁻¹)).1 (by simp [t1, ← he])
    refine ⟨A.N.j (α.symm q) * e, (T.map_mul _ _).trans ?_⟩
    change Θ _ * Θ e = _
    simp [hj, hq]
variable {p : ℕ} [Fact p.Prime] {g n : ℕ}
theorem l2_kill {F F' : Type} [Group F] [TopologicalSpace F] [Group F'] [TopologicalSpace F'] {S : CuspidalExtension.ProPSurfaceGroup p g n F} {S' : CuspidalExtension.ProPSurfaceGroup p g n F'} (f : F →ₜ* F')
    (h : ∀ i, ∃ i' t, IsConj (S'.c i' t) (f (S.c i (ofAdd 1)))) (l : F' →ₜ* Multiplicative ℤ_[p]) (hl : ∀ i t, l (S'.c i t) = 1) (i t) : (l.comp f) (S.c i t) = 1 :=
  let ⟨_, _, a⟩ := h i; lb_kill _ _ _ a l (hl _ _) t
theorem l2_ad {X X' : HyperbolicMarkedExtension p g n} (U : Up X) {b e} (h : IsMarkedExtensionIso₂ X X' b e) : ∃ W : AddedCusp X'.M (e : X.E →ₜ* X'.E).toMonoidHom U.P U.E,
    W.N.j = U.A.N.j ∧ W.N.π = U.A.N.π ∧ (∀ x, W.f x = e (U.A.f x)) ∧ PreservesCuspsAndCupForm U.A.N.S W.N.S id := by
  obtain ⟨h1, h2, f, h3, h4, h5⟩ := h
  obtain ⟨dn, un, -, -, hf, ns, -⟩ := surfaceGroupBasicProperties_holds
  obtain ⟨u, ⟨u1, u2, u3⟩, -⟩ := un p g n X'.F X'.M.S X.F X.M.S.pro _ _ _ X.M.S.one
  have us : Function.Surjective u := fun x => closure_minimal (t := u.toMonoidHom.range) (SetLike.coe_subset_coe.2 ((Subgroup.closure_le _).2 (by
    rintro _ ((⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨i, rfl⟩)
    exacts [⟨_, u1 i⟩, ⟨_, u2 i⟩, ⟨_, u3 i⟩]))) (isCompact_range u.continuous).isClosed (dn p g n X.F X.M.S x)
  obtain ⟨τ, hτ⟩ := hf p g n X.F X.M.S (u.comp f) (us.comp f.surjective)
  have hτ : ∀ x, τ x = u (f x) := hτ
  have ex : X.M.S.HasCuspExponent τ 1 := ⟨fun i => (h4 i).imp fun k a => by rw [hτ, ← u3]; exact u.toMonoidHom.map_isConj a, fun l m hl hm => by
    have k : ∀ i, ∃ i' t, IsConj (X.M.S.c i' t) (u (X'.M.S.c i (ofAdd 1))) := fun i => ⟨i, ofAdd 1, by rw [u3]⟩
    have := h5 (l.comp u) (m.comp u) (l2_kill u k l hl) (l2_kill u k m hm)
    rw [one_mul, show (τ : X.F → X.F) = u ∘ f from funext hτ]
    refine this.trans ?_
    simp [ProPSurfaceGroup.om, u1, u2]⟩
  obtain ⟨β, b1, b2, b3, s, b4⟩ := markedAutomorphismsLift_holds p g n U.P X.F (FilledGroupOfAddedCusp U.A X.hy) X.M.S τ.toMulEquiv 1 τ.continuous_toFun ex U.A.old
  have b2 : ∀ q, U.A.φ (β q) = τ (U.A.φ q) := b2
  have b3 : ∀ t, β (U.A.N.S.c (Fin.last n) t) = U.A.N.S.c (Fin.last n) t := fun t => by simpa [FilledCuspSurfaceGroup.c, FilledGroupOfAddedCusp] using b3 t.toAdd
  have b4 : ∀ i t, IsConj (U.A.N.S.c (s i) t) (β (U.A.N.S.c i t)) := fun i t => isConj_map_ofAdd_of_isConj_one β.toMonoidHom b1 _ _ (b4 i) t.toAdd
  let γ : U.P →ₜ* U.P := ⟨β.symm.toMonoidHom, (Continuous.homeoOfEquivCompactToT2 (f := β.toEquiv) b1).symm.continuous⟩
  have g1 : ∀ q, γ (β q) = q := β.symm_apply_apply
  have g2 : ∀ q, β (γ q) = q := β.apply_symm_apply
  obtain ⟨T, t1, t2, t3⟩ := ns p g (n + 1) U.P U.A.N.S (γ ∘ U.A.N.S.a) (γ ∘ U.A.N.S.b) (fun i => γ.comp (U.A.N.S.c i)) (by
      have := congrArg γ U.A.N.S.one
      simpa [CuspidalExtension.rel, map_list_prod, List.map_ofFn, Function.comp_def] using this) (by
      refine ((Function.Surjective.denseRange (f := γ) β.symm.surjective).dense_image γ.continuous (dn p g _ U.P U.A.N.S)).mono ?_
      erw [← Subgroup.coe_map (f := γ.toMonoidHom), MonoidHom.map_closure, Set.image_union, Set.image_union, ← Set.range_comp, ← Set.range_comp, ← Set.range_comp]
      rfl)
  have c1 : ∀ i t, IsConj (T.c (s i) t) (U.A.N.S.c i t) := fun i t => by
    have := γ.toMonoidHom.map_isConj (b4 i t)
    rw [t3]; exact this.trans (by erw [g1])
  have c2 : T.c (Fin.last n) = U.A.N.S.c (Fin.last n) := by
    rw [t3]; ext t; exact (congrArg γ (b3 t).symm).trans (g1 _)
  have k1 : ∀ l : U.P →ₜ* Multiplicative ℤ_[p], (∀ i t, l (T.c i t) = 1) → ∀ i t, l (U.A.N.S.c i t) = 1 := fun l hl => l2_kill (.id _) (fun i => ⟨_, _, c1 i _⟩) l hl
  have om : ∀ l m : U.P →ₜ* Multiplicative ℤ_[p], (∀ i t, l (U.A.N.S.c i t) = 1) → (∀ i t, m (U.A.N.S.c i t) = 1) → T.om l m = U.A.N.S.om l m := fun l m hl hm => by
    have k : ∀ i, ∃ i' t, IsConj (U.A.N.S.c i' t) (γ (U.A.N.S.c i (ofAdd 1))) := fun i => ⟨s.symm i, _, by
      have := (c1 (s.symm i) (ofAdd 1)).symm
      rwa [t3, Equiv.apply_symm_apply] at this⟩
    have := om_comp_eq_mul_om U.A β τ 1 ex b2 (l.comp γ) (m.comp γ) (l2_kill γ k l hl) (l2_kill γ k m hm)
    simp only [ProPSurfaceGroup.om, t1, t2, one_mul] at this ⊢
    simpa [g1] using this.symm
  have hχ : ∀ x, X'.χ (X'.M.π (e x)) = X.χ (X.M.π x) := fun x => by rw [h2, h1]
  refine ⟨⟨⟨T, U.A.N.j, U.A.N.π, U.A.N.inj, U.A.N.surj, U.A.N.ex, fun x σ hσ => ?_⟩, .comp (e : X.E →ₜ* X'.E) U.A.f, .comp (f : X.F →ₜ* X'.F) U.A.φ, fun q => ?_, fun x => ?_,
    f.surjective.comp U.A.onto, ?_, fun i => ?_, fun l m hl hm => ?_, fun x => ?_⟩, rfl, rfl, fun _ => rfl, fun i => ⟨_, c1 i _⟩, fun l m hl hm => (om l m (k1 l hl) (k1 m hm)).symm⟩
  · obtain rfl : σ = KernelConj U.A.N x := funext fun q => U.A.N.inj ((hσ q).trans (j_kernelConj _ _ _).symm)
    obtain ⟨m1, m2⟩ := U.A.N.mark x _ hσ
    erw [hχ]
    let κ : U.P →ₜ* U.P := ⟨(KernelConj U.A.N x).toMonoidHom, continuous_kernelConj_apply _ continuous_const continuous_id⟩
    refine ⟨fun i => ?_, fun l m hl hm => ?_⟩
    · obtain ⟨i, rfl⟩ := s.surjective i
      obtain ⟨k, a⟩ := m1 i
      exact ⟨_, (c1 k _).trans (a.trans (κ.toMonoidHom.map_isConj (c1 i _).symm))⟩
    · have k : ∀ i, ∃ i' t, IsConj (U.A.N.S.c i' t) (κ (U.A.N.S.c i (ofAdd 1))) := fun i => (m1 i).imp fun _ a => ⟨_, a⟩
      rw [om l m (k1 l hl) (k1 m hm)]
      exact (om (l.comp κ) (m.comp κ) (l2_kill κ k l (k1 l hl)) (l2_kill κ k m (k1 m hm))).trans (m2 l m (k1 l hl) (k1 m hm))
  · exact (congrArg e (U.A.fj q)).trans (h3 _).symm
  · exact (h2 _).trans ((congrArg b (U.A.base x)).trans (h2 _).symm)
  · rw [c2, ← U.A.ker]
    ext q; exact f.toMulEquiv.map_eq_one_iff
  · obtain ⟨y, hy⟩ := isConj_iff.1 (U.A.old i)
    obtain ⟨y, rfl⟩ := us y
    have ui : Function.Injective u := fun a c k => by
      obtain ⟨a, rfl⟩ := f.surjective a; obtain ⟨c, rfl⟩ := f.surjective c
      rw [τ.injective ((hτ a).trans (k.trans (hτ c).symm))]
    refine isConj_iff.2 ⟨y, ui ?_⟩
    rw [map_mul, map_mul, map_inv, u3, hy, t3]
    exact ((hτ _).symm.trans ((b2 _).symm.trans (congrArg _ (g2 _)))).symm
  · have k : ∀ i, ∃ i' t, IsConj (X'.M.S.c i' t) ((f : X.F →ₜ* X'.F) (X.M.S.c i (ofAdd 1))) := fun i => (h4 i).imp fun _ a => ⟨_, a⟩
    have a1 := l2_kill _ k l hl
    have a2 := l2_kill _ k m hm
    exact (om _ _ (lb_kills U.A _ a1) (lb_kills U.A _ a2)).trans ((U.A.orientationCompat _ _ a1 a2).trans (h5 l m hl hm))
  · obtain ⟨y, y1, y2, y3⟩ := U.A.pt x
    refine ⟨y, y1, congrArg e y2, ?_⟩
    erw [c2, hχ]; exact y3
theorem l2_z {X X' : HyperbolicMarkedExtension p g n} {P E : Type} [Group P] [TopologicalSpace P] [Group E] [TopologicalSpace E] (e : X.E ≃ₜ* X'.E) (W : AddedCusp X'.M (e : X.E →ₜ* X'.E).toMonoidHom P E)
    (x) (h : (e : X.E →ₜ* X'.E).toMonoidHom x = 1) : x ∈ W.Z := by
  obtain rfl : x = 1 := e.toMulEquiv.map_eq_one_iff.1 h
  exact ⟨h, 1, map_one _, map_one _, fun _ => Commute.one_left _⟩
theorem l2_holds : L2 := by
  intro p _ g n X X' U U' b e hi h
  obtain ⟨W, w1, w2, w3, w4, w5⟩ := l2_ad U h
  have hχ : ∀ x, X'.χ (X'.M.π (e x)) = X.χ (X.M.π x) := fun x => by rw [h.2.1, h.1]
  obtain ⟨α, a⟩ := pullbackReduction_XV_holds p g n _ _ _ _ X'.M _ _ _ _ _ _ W U'.A X.hy X'.ct e.continuous_toFun (fun q => e.surjective _) (by
    obtain ⟨x, hx⟩ := hi
    obtain ⟨y, rfl⟩ := X.M.surj x
    exact ⟨y, by erw [hχ]; exact hx⟩) (l2_z e W)
  obtain ⟨⟨m1, m2⟩, Θ, t1, t2, t3⟩ := mapToMovingCusp_holds p g n X' U' _ _ _ (e : X.E →ₜ* X'.E) W α a
  obtain ⟨Ξ, x⟩ := exists_continuousMulEquiv_of_bijective_compact Θ.toMonoidHom Θ.continuous (t3 e.bijective)
  have x : ∀ y, Ξ y = Θ y := x
  refine ⟨Ξ, ⟨hχ, fun y => by rw [x]; exact (t1 y).1.trans (by rw [w2]; rfl), α, fun q => by rw [x]; exact (t2 q).symm.trans (by rw [w1]), fun i => ?_, fun l m hl hm => ?_⟩,
    fun y => by rw [x, (t1 y).2, w3]⟩
  · obtain ⟨k, c⟩ := w4 i
    exact (m1 k).imp fun _ d => d.trans (α.toMulEquiv.toMonoidHom.map_isConj c)
  · have k : ∀ i, ∃ i' t, IsConj (U'.A.N.S.c i' t) ((α : U.P →ₜ* U'.P) (W.N.S.c i (ofAdd 1))) := fun i => (m1 i).imp fun _ a => ⟨_, a⟩
    exact (w5 _ _ (l2_kill _ k l hl) (l2_kill _ k m hm)).trans (m2 l m hl hm)
end ProPGrothendieck.MarkedExtensions₂
