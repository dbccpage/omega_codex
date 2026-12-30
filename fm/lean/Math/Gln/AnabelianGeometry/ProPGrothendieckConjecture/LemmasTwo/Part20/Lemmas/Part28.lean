import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part20.Reduction.Part01
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.FiniteOrbits.VertexCochainGluing

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.CurveAtEachPlace
open Filter Topology AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.MarkedGraphOfGroups
structure AutomorphyFactorData (F X R : Type) [Group F] [MulAction F X] [CommRing R] where
  J : F → X → R
  o : ∀ x, J 1 x = 1
  m : ∀ g h x, J (g * h) x = J g x * J h (g⁻¹ • x)
variable {F X R : Type} [Group F] [MulAction F X] [CommRing R] (C : AutomorphyFactorData F X R)
def AutomorphyFactorData.P (_ : AutomorphyFactorData F X R) : Type := (X → R) × F
instance mvG : Group C.P where
  mul a b := (fun x => a.1 x + C.J a.2 x * b.1 (a.2⁻¹ • x), a.2 * b.2)
  one := (0, 1)
  inv a := (fun x => -(C.J a.2⁻¹ x * a.1 (a.2 • x)), a.2⁻¹)
  mul_assoc a b c := Prod.ext (funext fun x => show a.1 x + C.J a.2 x * b.1 (a.2⁻¹ • x) + C.J (a.2 * b.2) x * c.1 ((a.2 * b.2)⁻¹ • x) =
    a.1 x + C.J a.2 x * (b.1 (a.2⁻¹ • x) + C.J b.2 (a.2⁻¹ • x) * c.1 (b.2⁻¹ • a.2⁻¹ • x)) by rw [C.m, mul_inv_rev, mul_smul]; ring) (mul_assoc a.2 b.2 c.2)
  one_mul a := Prod.ext (funext fun x => show (0 : R) + C.J 1 x * a.1 ((1 : F)⁻¹ • x) = a.1 x by simp [C.o]) (one_mul a.2)
  mul_one a := Prod.ext (funext fun x => show a.1 x + C.J a.2 x * 0 = a.1 x by simp) (mul_one a.2)
  inv_mul_cancel a := Prod.ext (funext fun x => show -(C.J a.2⁻¹ x * a.1 (a.2 • x)) + C.J a.2⁻¹ x * a.1 ((a.2⁻¹)⁻¹ • x) = 0 by simp) (inv_mul_cancel a.2)
variable {k : ℕ} {G : CuspidalGraphOfGroups F k 0} {p : ℕ} [Fact p.Prime] [TopologicalSpace F] [IsTopologicalGroup F] {y : Fin 0 → F}
theorem mv_up [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F] [TopologicalSpace X] [DiscreteTopology X] [ContinuousSMul F X] [TopologicalSpace R] [IsTopologicalRing R] [CompactSpace R] [T2Space R]
    [TotallyDisconnectedSpace R] (d1 : ProP p F) (s : G.Str p y) (d6 : G.IsProPPresentation p) (hp : Tendsto (fun n => (p : R) ^ n) atTop (𝓝 0)) (cJ : ∀ x, Continuous (C.J · x))
    (u : Fin (G.r + 1) → F → X → R) (b : Fin k → X → R) (cu : ∀ w, ContinuousOn (u w) (G.D w))
    (u1 : ∀ w, ∀ g ∈ G.D w, ∀ h ∈ G.D w, ∀ x, u w (g * h) x = u w g x + C.J g x * u w h (g⁻¹ • x))
    (u2 : ∀ e x, b e x + C.J (G.t e) x * u (G.vo e) ((G.t e)⁻¹ * G.c e * G.t e) ((G.t e)⁻¹ • x) = u (G.vt e) (G.c e) x + C.J (G.c e) x * b e ((G.c e)⁻¹ • x)) :
    ∃ (H : F → X → R) (κ : Fin (G.r + 1) → X → R), Continuous H ∧ (∀ g h x, H (g * h) x = H g x + C.J g x * H h (g⁻¹ • x)) ∧
      ∀ w, ∀ d ∈ G.D w, ∀ x, H d x + C.J d x * κ w (d⁻¹ • x) = κ w x + u w d x := by
  let _ : TopologicalSpace C.P := instTopologicalSpaceProd
  have : CompactSpace C.P := inferInstanceAs (CompactSpace (_ × _))
  have : T2Space C.P := inferInstanceAs (T2Space (_ × _))
  have : TotallyDisconnectedSpace C.P := inferInstanceAs (TotallyDisconnectedSpace (_ × _))
  have ev : Continuous fun z : (X → R) × X => z.1 z.2 := continuous_prod_of_discrete_right.2 continuous_apply
  have : IsTopologicalGroup C.P :=
    { continuous_mul := .prodMk (continuous_pi fun x => ((continuous_apply x).comp continuous_fst.fst).add (((cJ x).comp continuous_fst.snd).mul
        (ev.comp (continuous_snd.fst.prodMk (continuous_fst.snd.inv.smul continuous_const))))) (continuous_fst.snd.mul continuous_snd.snd)
      continuous_inv := .prodMk (continuous_pi fun x => (((cJ x).comp continuous_snd.inv).mul (ev.comp (continuous_fst.prodMk (continuous_snd.smul continuous_const)))).neg) continuous_snd.inv }
  let π : C.P →* F := .mk' Prod.snd fun _ _ => rfl
  let j : Multiplicative (X → R) →* C.P := .mk' (fun a => (a.toAdd, 1)) fun a a' =>
    Prod.ext (funext fun x => show a.toAdd x + a'.toAdd x = a.toAdd x + C.J 1 x * a'.toAdd ((1 : F)⁻¹ • x) by simp [C.o]) (one_mul 1).symm
  have P : ProP p C.P := fun N o n => by
    have := N.quotient_finite_of_isOpen o
    refine IsPGroup.iff_card.1 fun z => z.inductionOn' fun z => ?_
    obtain ⟨e, k⟩ := d1 (N.map π) (isOpenMap_snd _ o) (n.map π Prod.snd_surjective)
    obtain ⟨y, m, w⟩ := @Subgroup.pow_index_mem _ _ _ (n.map π Prod.snd_surjective) z.2
    have q : j (.ofAdd (y⁻¹ * z ^ p ^ e).1) = y⁻¹ * z ^ p ^ e := Prod.ext rfl (show 1 = π (y⁻¹ * z ^ p ^ e) by rw [map_mul, map_inv, w, k, map_pow]; exact (inv_mul_cancel _).symm)
    generalize Multiplicative.ofAdd (y⁻¹ * z ^ p ^ e).1 = β at q
    have t : Tendsto (fun n => j (β ^ p ^ n)) atTop (𝓝 1) := Tendsto.prodMk_nhds (tendsto_pi_nhds.2 fun x => by
      show Tendsto (fun n => (β ^ p ^ n).toAdd x) atTop (𝓝 0)
      simpa using hp.mul_const (β.toAdd x)) tendsto_const_nhds
    obtain ⟨s, r⟩ := (t.eventually_mem (o.mem_nhds (one_mem N))).exists
    have := (QuotientGroup.eq_one_iff _).2 r
    rw [map_pow, q, QuotientGroup.mk_pow, QuotientGroup.mk_mul, (QuotientGroup.eq_one_iff _).2 (inv_mem m), one_mul, QuotientGroup.mk_pow, ← pow_mul, ← pow_add] at this
    exact ⟨_, this⟩
  have m1 : ∀ (a a' : C.P) x, (a * a').1 x = a.1 x + C.J (π a) x * a'.1 ((π a)⁻¹ • x) := fun _ _ _ => rfl
  let U w (d : F) : C.P := (u w d, d)
  have U1 : ∀ w, ∀ g ∈ G.D w, ∀ h ∈ G.D w, U w (g * h) = U w g * U w h := fun w g a h b => Prod.ext (funext (u1 w g a h b)) rfl
  let τ e : C.P := (b e, G.t e)
  let φ w : G.D w →* C.P := .mk' (U w ·) fun g h => U1 w _ g.2 _ h.2
  obtain ⟨⟨h, q⟩, ⟨h1, h0, h2, h3⟩, -⟩ := d6 C.P P φ τ (fun w => ((cu w).comp_continuous continuous_subtype_val Subtype.property).prodMk continuous_subtype_val) fun e => by
    have ed := SO.FiniteOrbits₃.edge_generator_eq_and_zpowers_mem s e
    let a : G.D (G.vo e) := ⟨(G.t e)⁻¹ * G.c e * G.t e, (ed.2 _ (Subgroup.mem_zpowers _)).2⟩
    have k1 : U (G.vo e) (G.y (.inl (e, false))) = (U (G.vo e) ((G.t e)⁻¹ * G.c e * G.t e))⁻¹ := by
      rw [ed.1]
      exact (congrArg (U _) (show _ = ((G.t e)⁻¹ * G.c e * G.t e)⁻¹ by group)).trans (map_inv (φ (G.vo e)) a)
    have k2 : U (G.vt e) (G.c e) * τ e = τ e * U (G.vo e) ((G.t e)⁻¹ * G.c e * G.t e) :=
      Prod.ext (funext fun x => (u2 e x).symm) (show G.c e * G.t e = G.t e * ((G.t e)⁻¹ * G.c e * G.t e) by group)
    show τ e * U (G.vo e) (G.y (.inl (e, false))) * (τ e)⁻¹ * U (G.vt e) (G.c e) = 1
    rw [k1, eq_mul_inv_of_mul_eq k2]
    group
  have : (π.comp h, fun w => π (q w)) = (.id _, fun _ => 1) := (d6 F d1 (fun w => (G.D w).subtype) G.t (fun _ => continuous_subtype_val) s.2.1).unique
    ⟨continuous_snd.comp h1, (congrArg π h0).trans π.map_one, fun w d => congrArg π (h2 w d), fun e => congrArg π (h3 e)⟩
    ⟨continuous_id, rfl, fun _ _ => by simp, fun _ => by simp⟩
  have e1 : ∀ g, π (h g) = g := DFunLike.congr_fun (congrArg Prod.fst this)
  have e2 : ∀ w, π (q w) = 1 := congrFun (congrArg Prod.snd this)
  refine ⟨fun g => (h g).1, fun w => (q w).1, continuous_fst.comp h1, fun g i x => ?_, fun w d m x => ?_⟩
  · have := m1 (h g) (h i) x
    rwa [← map_mul, e1] at this
  · have := congrArg (fun a : C.P => a.1 x) (eq_mul_inv_iff_mul_eq.1 (h2 w ⟨d, m⟩))
    simp only [m1, e1, e2, C.o, inv_one, one_smul, one_mul] at this
    exact this
end ProPGrothendieck.MotivicMarkedExtensions.CurveAtEachPlace
