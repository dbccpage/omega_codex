import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.LevelQuotients.CentralCocycleGluing
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalCurves.Defs

noncomputable section
namespace ProPGrothendieck.SO.FiniteOrbits₃
open Filter Topology AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.MarkedGraphOfGroups MulAction ProPGrothendieck.SO.M
open scoped Classical
variable {F X A : Type} [Group F] [MulAction F X] [Group A] (C : CentralCocycle F X A)
def isCochainWithBoundary (D : Subgroup F) (u : F → X → A) : Prop := ∀ g ∈ D, ∀ h ∈ D, ∀ x, u (g * h) x = u g x * u h (g⁻¹ • x) * C.ω g h x
theorem cochains_conj_of_eq_on_stabilizers {Z : Subgroup F} {u u' : F → X → A} (h : isCochainWithBoundary C Z u) (h' : isCochainWithBoundary C Z u') (e : ∀ z ∈ Z, ∀ x, z • x = x → u z x = u' z x) :
    ∃ β : X → A, (∀ z ∈ Z, ∀ x, β x * u z x = u' z x * β (z⁻¹ • x)) ∧ ∀ x, (∀ z ∈ Z, u z (z • x) = u' z (z • x)) → β x = 1 := by
  let R := orbitRel Z X
  choose g g1 g2 using fun x => (Quotient.mk_out' (s₁ := R) x).elim fun a b => (⟨a.1, a.2, b⟩ : ∃ g ∈ Z, g • x = (Quotient.mk'' x : Quotient R).out)
  have k : ∀ a b g h x, (a * C.ω g h x)⁻¹ * (b * C.ω g h x) = a⁻¹ * b := fun a b g h x => by rw [mul_inv_rev, mul_assoc, ← mul_assoc a⁻¹, C.ce, inv_mul_cancel_left]
  refine ⟨fun x => (u' (g x) (g x • x))⁻¹ * u (g x) (g x • x), fun z m x => ?_, fun x o => by simp only [o _ (g1 x), inv_mul_cancel]⟩
  have r : g (z⁻¹ • x) • z⁻¹ • x = g x • x := by
    rw [g2, g2, show (Quotient.mk'' (z⁻¹ • x) : Quotient R) = Quotient.mk'' x from Quotient.sound' ⟨(⟨z, m⟩ : Z)⁻¹, rfl⟩]
  have n := mul_mem (g1 x) m
  have s := mul_mem (g1 (z⁻¹ • x)) (inv_mem n)
  have t : (g (z⁻¹ • x) * (g x * z)⁻¹) • g x • x = g x • x := by rw [mul_inv_rev, mul_smul, mul_smul, inv_smul_smul, r]
  have i := h _ s _ n (g x • x)
  have j := h' _ s _ n (g x • x)
  rw [inv_mul_cancel_right, inv_smul_eq_iff.2 t.symm] at i j
  simp only [r]
  rw [i, j, k, e _ s _ t, mul_inv_rev, mul_assoc _ _ (_ * _), inv_mul_cancel_left, h _ (g1 x) _ m, h' _ (g1 x) _ m, k, inv_smul_smul]
  group
variable {k : ℕ} (G : CuspidalGraphOfGroups F k 0)
def ovE (u : Fin (G.r + 1) → F → X → A) (b : Fin k → X → A) (e : Fin k) (z : F) (x : X) : Prop :=
  u (G.vt e) z x * b e (z⁻¹ • x) * C.ω z (G.t e) x = b e x * u (G.vo e) ((G.t e)⁻¹ * z * G.t e) ((G.t e)⁻¹ • x) * C.ω (G.t e) ((G.t e)⁻¹ * z * G.t e) x
variable {G} {p : ℕ} [Fact p.Prime] [TopologicalSpace F] [IsTopologicalGroup F] {y : Fin 0 → F}
omit [Fact p.Prime] in
theorem edge_generator_eq_and_zpowers_mem (s : G.Str p y) (e) : G.y (.inl (e, false)) = (G.t e)⁻¹ * (G.c e)⁻¹ * G.t e ∧ ∀ z ∈ Subgroup.zpowers (G.c e), z ∈ G.D (G.vt e) ∧ (G.t e)⁻¹ * z * G.t e ∈ G.D (G.vo e) := by
  have a : G.y (.inl (e, false)) = (G.t e)⁻¹ * (G.c e)⁻¹ * G.t e := by rw [CuspidalGraphOfGroups.c, ← eq_inv_of_mul_eq_one_left (s.2.1 e)]; group
  refine ⟨a, ?_⟩
  rintro _ ⟨n, rfl⟩
  refine ⟨zpow_mem (G.hy _) n, ?_⟩
  have := zpow_mem (inv_mem (G.hy (.inl (e, false)))) n
  rw [a, mul_inv_rev, mul_inv_rev, inv_inv (G.c e), ← mul_assoc, conj_zpow, inv_inv] at this
  exact this
theorem exists_glue_vertex_cochains [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F] [TopologicalSpace X] [DiscreteTopology X] [ContinuousSMul F X] [TopologicalSpace A] [MeasureValuedCocycles.Pf A] (d1 : ProP p F) (s : G.Str p y) (d6 : G.IsProPPresentation p) (pr : ProP p A)
    (c : ∀ x, Continuous fun z : _ × _ => C.ω z.1 z.2 x) (u : Fin (G.r + 1) → F → X → A) (b : Fin k → X → A) (cu : ∀ w, ContinuousOn (u w) (G.D w)) (u1 : ∀ w, isCochainWithBoundary C (G.D w) (u w))
    (u2 : ∀ e, ∀ z ∈ Subgroup.zpowers (G.c e), ∀ x, z • x = x → ovE C G u b e z x) (v) :
    ∃ (H : F → X → A) (κ : _ → X → A), Continuous H ∧ isCochainWithBoundary C ⊤ H ∧ κ v = 1 ∧ (∀ w, ∀ d ∈ G.D w, ∀ x, H d x * κ w (d⁻¹ • x) = κ w x * u w d x) ∧
      ∀ e x, (∀ z ∈ Subgroup.zpowers (G.c e), ovE C G u b e z (z • x)) → H (G.t e) x * κ (G.vo e) ((G.t e)⁻¹ • x) = κ (G.vt e) x * b e x := by
  let _ : TopologicalSpace C.P := instTopologicalSpaceProd
  have : CompactSpace C.P := inferInstanceAs (CompactSpace (_ × _))
  have : T2Space C.P := inferInstanceAs (T2Space (_ × _))
  have : TotallyDisconnectedSpace C.P := inferInstanceAs (TotallyDisconnectedSpace (_ × _))
  have ev : Continuous fun z : (X → A) × X => z.1 z.2 := continuous_prod_of_discrete_right.2 continuous_apply
  have : IsTopologicalGroup C.P :=
    { continuous_mul := .prodMk (continuous_pi fun x => (((continuous_apply x).comp continuous_fst.fst).mul (ev.comp (continuous_snd.fst.prodMk (continuous_fst.snd.inv.smul continuous_const)))).mul
        ((c x).comp (continuous_fst.snd.prodMk continuous_snd.snd))) (continuous_fst.snd.mul continuous_snd.snd)
      continuous_inv := .prodMk (continuous_pi fun x => ((c x).comp (continuous_snd.inv.prodMk continuous_snd)).inv.mul (ev.comp (continuous_fst.prodMk (continuous_snd.smul continuous_const))).inv) continuous_snd.inv }
  let π : C.P →* F := .mk' Prod.snd fun _ _ => rfl
  let j : (X → A) →* C.P := .mk' (·, 1) fun a a' => Prod.ext (funext fun x => show _ = a x * a' ((1 : F)⁻¹ • x) * C.ω 1 1 x by simp [C.o1]) (one_mul 1).symm
  have P : ProP p C.P := fun N o n => by
    have := N.quotient_finite_of_isOpen o
    refine IsPGroup.iff_card.1 fun z => z.inductionOn' fun z => ?_
    obtain ⟨e, k⟩ := d1 (N.map π) (isOpenMap_snd _ o) (n.map π Prod.snd_surjective)
    obtain ⟨y, m, w⟩ := @Subgroup.pow_index_mem _ _ _ (n.map π Prod.snd_surjective) z.2
    have q : j (y⁻¹ * z ^ p ^ e).1 = y⁻¹ * z ^ p ^ e := Prod.ext rfl (show 1 = π (y⁻¹ * z ^ p ^ e) by rw [map_mul, map_inv, w, k, map_pow]; exact (inv_mul_cancel _).symm)
    obtain ⟨s, r⟩ := ((((Continuous.prodMk_left (1 : F)).tendsto 1).comp (tendsto_pi_nhds.2 fun x => tendsto_pow_prime_pow_one_of_proP pr ((y⁻¹ * z ^ p ^ e).1 x))).eventually_mem (o.mem_nhds (one_mem N))).exists
    have := (QuotientGroup.eq_one_iff _).2 (show j (_ ^ p ^ s) ∈ N from r)
    rw [map_pow, q, QuotientGroup.mk_pow, QuotientGroup.mk_mul, (QuotientGroup.eq_one_iff _).2 (inv_mem m), one_mul, QuotientGroup.mk_pow, ← pow_mul, ← pow_add] at this
    exact ⟨_, this⟩
  have m1 : ∀ (a a' : C.P) x, (a * a').1 x = a.1 x * a'.1 ((π a)⁻¹ • x) * C.ω (π a) (π a') x := fun _ _ _ => rfl
  have j1 : ∀ (a : C.P) β x, (a * j β).1 x = a.1 x * β ((π a)⁻¹ • x) := fun a β x => (m1 _ _ _).trans ((congrArg _ (C.o2 _ _)).trans (mul_one _))
  have j2 : ∀ (a : C.P) β x, (j β * a).1 x = β x * a.1 x := fun a β x => show β x * a.1 ((1 : F)⁻¹ • x) * C.ω 1 _ x = _ by simp [C.o1]
  let U w (d : F) : C.P := (u w d, d)
  have U1 : ∀ w, ∀ g ∈ G.D w, ∀ h ∈ G.D w, U w (g * h) = U w g * U w h := fun w g a h b => Prod.ext (funext (u1 w g a h b)) rfl
  let τ e : C.P := (b e, G.t e)
  let V e z := τ e * U (G.vo e) ((G.t e)⁻¹ * z * G.t e) * (τ e)⁻¹
  have V1 : ∀ e z, π (V e z) = z := fun e z => show G.t e * ((G.t e)⁻¹ * z * G.t e) * (G.t e)⁻¹ = z by group
  have V2 : ∀ e z x, ovE C G u b e z x → (V e z).1 x = u (G.vt e) z x := fun e z x o => by
    have := m1 (V e z) (τ e) x
    rw [V1, inv_mul_cancel_right] at this
    exact mul_right_cancel (mul_right_cancel (this.symm.trans o.symm))
  choose β β1 β2 using fun e => cochains_conj_of_eq_on_stabilizers C (Z := .zpowers (G.c e)) (u := fun z => (V e z).1) (u' := u (G.vt e)) (fun g a h a' x => by
      have : V e (g * h) = V e g * V e h := by
        simp only [V]
        rw [show (G.t e)⁻¹ * (g * h) * G.t e = (G.t e)⁻¹ * g * G.t e * ((G.t e)⁻¹ * h * G.t e) by group, U1 _ _ ((edge_generator_eq_and_zpowers_mem s e).2 g a).2 _ ((edge_generator_eq_and_zpowers_mem s e).2 h a').2]; group
      simp only [this, m1 (V e g), V1]) (fun g a h a' => u1 _ g ((edge_generator_eq_and_zpowers_mem s e).2 g a).1 h ((edge_generator_eq_and_zpowers_mem s e).2 h a').1) fun z a x o => V2 _ _ _ (u2 e z a x o)
  let φ w : G.D w →* C.P := .mk' (U w ·) fun g h => U1 w _ g.2 _ h.2
  obtain ⟨⟨h, q⟩, ⟨h1, h0, h2, h3⟩, -⟩ := d6 C.P P φ (fun e => j (β e) * τ e) (fun w => ((cu w).comp_continuous continuous_subtype_val Subtype.property).prodMk continuous_subtype_val) fun e => by
    have : j (β e) * V e (G.c e)⁻¹ = U (G.vt e) (G.c e)⁻¹ * j (β e) := Prod.ext (funext fun x => (j2 _ _ _).trans ((β1 e _ (by simp) x).trans (j1 (U _ _) _ _).symm))
      (show 1 * π (V e _) = _ * 1 by rw [V1, one_mul, mul_one])
    refine mul_eq_one_iff_eq_inv.2 (Eq.trans ?_ (map_inv (φ _) _))
    show j (β e) * τ e * U (G.vo e) (G.y (.inl (e, false))) * _ = U (G.vt e) (G.c e)⁻¹
    rw [eq_mul_inv_of_mul_eq this.symm, (edge_generator_eq_and_zpowers_mem s e).1]
    simp only [V]; group
  have : (π.comp h, fun w => π (q w)) = (.id _, fun _ => 1) := (d6 F d1 (fun w => (G.D w).subtype) G.t (fun _ => continuous_subtype_val) s.2.1).unique
    ⟨continuous_snd.comp h1, (congrArg π h0).trans π.map_one, fun w d => congrArg π (h2 w d), fun e => (congrArg π (h3 e)).trans (show π (q _) * (1 * G.t e) * (π (q _))⁻¹ = π (q _) * G.t e * (π (q _))⁻¹ by rw [one_mul])⟩
    ⟨continuous_id, rfl, fun _ _ => by simp, fun _ => by simp⟩
  have e1 : ∀ g, π (h g) = g := DFunLike.congr_fun (congrArg Prod.fst this)
  have e2 : ∀ w, π (q w) = 1 := congrFun (congrArg Prod.snd this)
  have e3 : ∀ g, π ((q v)⁻¹ * h g * q v) = g := fun g => by simp [e1, e2]
  have e4 : ∀ w, j ((q v)⁻¹ * q w).1 = (q v)⁻¹ * q w := fun w => Prod.ext rfl (show 1 = π ((q v)⁻¹ * q w) by simp [e2])
  refine ⟨fun g => ((q v)⁻¹ * h g * q v).1, fun w => ((q v)⁻¹ * q w).1, continuous_fst.comp ((continuous_const.mul h1).mul continuous_const), fun g _ i _ x => ?_, congrArg Prod.fst (inv_mul_cancel (q v)), fun w d m x => ?_, fun e x o => ?_⟩
  · have := m1 ((q v)⁻¹ * h g * q v) ((q v)⁻¹ * h i * q v) x
    rw [e3, e3] at this
    exact Eq.trans (congrArg (fun a : C.P => a.1 x) (show (q v)⁻¹ * h (g * i) * q v = _ by rw [map_mul]; group)) this
  · have := j1 ((q v)⁻¹ * h d * q v) ((q v)⁻¹ * q w).1 x
    rw [e3] at this
    refine this.symm.trans (Eq.trans ?_ (j2 (U w d) _ x))
    rw [e4, show h d = q w * U w d * (q w)⁻¹ from h2 w ⟨d, m⟩]
    group
  have := j1 ((q v)⁻¹ * h (G.t e) * q v) ((q v)⁻¹ * q (G.vo e)).1 x
  rw [e3] at this
  refine this.symm.trans (Eq.trans ?_ ((j2 (j (β e) * τ e) ((q v)⁻¹ * q (G.vt e)).1 x).trans (by rw [j2, β2 e x fun z a => V2 _ _ _ (o z a), one_mul])))
  rw [e4, e4, show h (G.t e) = _ from h3 e]
  group
end ProPGrothendieck.SO.FiniteOrbits₃
