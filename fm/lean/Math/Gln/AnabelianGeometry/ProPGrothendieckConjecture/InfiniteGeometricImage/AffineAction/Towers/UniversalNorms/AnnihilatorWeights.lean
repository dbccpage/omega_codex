import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.AffineAction.Towers.UniversalNorms.FreeQuotientForms

noncomputable section
namespace ProPGrothendieck.SO.A.B
open Filter Topology ProPGrothendieck.SO.C
open ProPGrothendieck.VirtuallySolubleAction (AdK IsPolynomialAlongLayer)
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open ProPGrothendieck.HyperbolicCurves (lg)
open ProPGrothendieck.SO.F (lm)
open ProPGrothendieck.SO.U (t0_one)
open Subgroup (zpowers)
variable {p : ℕ} [hp : Fact p.Prime] {Y : SurfaceActionWeightCriterion.ClosedProPSurfaceGroup p} {G : Subgroup (MulAut Y.Q)}
theorem annihilator_iterate_weight_prod_eq_zero (H : AdK p G) (pG : ∀ k ∈ G, IsFrattiniTrivial p k) (gp : ∀ k ∈ G, ∀ (φ : Y.Q → ℂ_[p]) (m : ℕ), IsPolynomialAlongLayer φ → lg (k ^ m) φ = (m : ℂ_[p]) • lg k φ) {t s : MulAut Y.Q} (mt : t ∈ G) (ms : s ∈ G) (ht : HasMultiplier₂ t 1)
    {u : ℤ_[p]ˣ} (hs : HasMultiplier₂ s u) {L : ℂ_[p]} {k : ℕ} {U : Subgroup Y.Q} (o : IsOpen (U : Set Y.Q))
    (fr : ∀ l : Y.Q → ℂ_[p], IsZeroExtendedHom U l → lg t (lg s l) - lg s (lg t l) = L • lg t l ∧ ∀ y, IsRootDifference (zpowers t) U y → lg t l = 0 → lg s l y = L * l y)
    (bk : ∀ l : Y.Q → ℂ_[p], IsZeroExtendedHom U l → ((∀ y, IsRootDifference (zpowers t) U y → (lg t)^[k] l y = 0) → (lg t)^[k] l = 0) ∧ ((lg t)^[k] l = 0 → ∃ l', IsZeroExtendedHom U l' ∧ lg t l = lg t (lg t l')))
    {I : Subgroup Y.Q → Y.Q → Y.Q → ℤ_[p]} (PI : IsDualityPairingFamily I) {K : Subgroup Y.Q}
    (hsU : ∀ l : Y.Q → ℂ_[p], IsZeroExtendedHom U l → (∀ y ∈ K, l y = 0) → lg t l = 0 ∧ ∀ z, IsRootDifference (zpowers t) U z → l z = 0)
    (nmI : ∀ g : Y.Q → ℤ_[p], IsZeroExtendedHom U g → (∀ y ∈ K, g y = 0) → ∃ y ∈ ImageRootWeightZeroSubgroup t s U, I U y = g) {b : ℕ} (kσ : ∀ y ∈ K, ∀ n : ℕ, ((s ^ b) ^ n) y ∈ K)
    {f : Y.Q → ℂ_[p]} (hf : IsZeroExtendedHom U f) (kf : ∀ y ∈ K, f y = 0) :
    ∃ m : ℕ, (fun l => [b * lm p (zC p u) - b * L, b * lm p (zC p u)].foldr (fun β f => lg (s ^ b) f - β • f) l)^[m] f = 0 := by
  classical
  obtain ⟨i1, i2, i3, -, i5⟩ := PI U o
  have j0 : ∀ l, IsZeroExtendedHom U l → ∃ y ∈ U, I U y = l := fun l h => (i1 l).1 h
  have j1 : ∀ y ∈ U, IsZeroExtendedHom U (I U y) := fun y hy => (i1 _).2 ⟨y, hy, rfl⟩
  obtain ⟨V, ω, c, mV, fd, nd, sk, P, ad⟩ := exists_layer_forms_pairing o j0 i2 i5
  obtain ⟨h, x, -, sf, -⟩ := exists_surface_generators_dual_basis Y o
  obtain ⟨ε, e5⟩ := i5 h _ _ sf
  obtain ⟨y₀, h₀, z₀, h₁, e₀⟩ := exists_pairing_eq_one o j0
  obtain ⟨M, hM⟩ : ∃ M, M = lm p (zC p u) := ⟨_, rfl⟩
  rw [← hM]
  have mk : ∀ κ ∈ G, ∃ E : Module.End ℂ_[p] V, ∀ w : V, (E w).1 = lg κ w.1 := fun κ m =>
    ⟨{ toFun := fun w => ⟨lg κ w.1, (mV _).2 ((natural_operator_log H m).ho o ((mV _).1 w.2))⟩
       map_add' := fun a b => Subtype.ext ((natural_operator_log H m).ad o ((mV _).1 a.2) ((mV _).1 b.2))
       map_smul' := fun r a => Subtype.ext ((natural_operator_log H m).sm r o ((mV _).1 a.2)) }, fun _ => rfl⟩
  obtain ⟨T, hT⟩ := mk t mt
  obtain ⟨A₀, hA₀⟩ := mk s ms
  have aT : ∀ a b, ω (T a) b = -ω a (T b) := fun a b => by
    have := ad T 0 (fun y hy z hz φ ψ e e' => by
      rw [hT, hT, e, e', zero_mul]
      have := tendsto_log_pairing_sub H mt (pG t mt) ht o j1 i2 i3 e5 hy hz
      simp only [Units.val_one, map_one, one_pow, sub_self, mul_zero, zero_mul] at this
      exact tendsto_nhds_unique this tendsto_const_nhds) a b
    rw [zero_mul] at this
    exact eq_neg_of_add_eq_zero_left this
  have aA : ∀ a b, ω (A₀ a) b + ω a (A₀ b) = M * ω a b := ad A₀ M fun y hy z hz φ ψ e e' => by
    rw [hA₀, hA₀, e, e', hM]; exact lg_pairing_sub_eq_lm_mul H ms (pG s ms) hs o j1 i2 i3 e5 h₀ h₁ e₀ hy hz
  obtain ⟨A, eA⟩ : ∃ A, A = (b : ℂ_[p]) • A₀ := ⟨_, rfl⟩
  have hA : ∀ w : V, (A w).1 = lg (s ^ b) w.1 := fun w => by
    rw [gp s ms _ b (growth_property_of_homomorphism H o ((mV _).1 w.2)), eA, LinearMap.smul_apply, Submodule.coe_smul, hA₀]
  let N : Submodule ℂ_[p] V :=
    { carrier := {w | ∀ y ∈ K, w.1 y = 0}
      add_mem' := fun {a b} ha hb y hy => by rw [Submodule.coe_add, Pi.add_apply, ha y hy, hb y hy, add_zero]
      zero_mem' := fun _ _ => rfl
      smul_mem' := fun r a ha y hy => by rw [Submodule.coe_smul, Pi.smul_apply, ha y hy, smul_zero] }
  have it : ∀ (E : Module.End ℂ_[p] V) (κ : MulAut Y.Q), (∀ w : V, (E w).1 = lg κ w.1) → ∀ (n : ℕ) (w : V), ((E ^ n) w).1 = (lg κ)^[n] w.1 := fun E κ hE n => by
    induction n with
    | zero => intro w; rfl
    | succ n ih => intro w; rw [pow_succ, Module.End.mul_apply, ih, hE, Function.iterate_succ_apply]
  have hAA : ∀ a b', ω (A a) b' + ω a (A b') = (b * M) * ω a b' := fun a b' => by
    simp only [eA, LinearMap.smul_apply, map_smul, smul_eq_mul]
    linear_combination (b : ℂ_[p]) * aA a b'
  have br0 : ∀ w, T (A₀ w) - A₀ (T w) = L • T w := fun w => Subtype.ext (by
    rw [Submodule.coe_sub, Submodule.coe_smul, hT, hA₀, hA₀, hT]; exact (fr w.1 ((mV _).1 w.2)).1)
  have br : ∀ w, T (A w) - A (T w) = (b * L) • T w := fun w => by
    simp only [eA, LinearMap.smul_apply, map_smul, ← smul_sub, br0, smul_smul]
  have t0 : ∀ g : V, T g = 0 → lg t g.1 = 0 := fun g e => (hT g).symm.trans (congrArg Subtype.val e)
  have n3 : ∀ l ∈ N, ∀ g, T g = 0 → (∀ z : {z // IsRootDifference (zpowers t) U z}, g.1 z.1 = 0) → (∀ m, g ∈ LinearMap.range (A ^ m)) → ω l g = 0 := fun l hl g tg zg rg => by
    have hg := (mV _).1 g.2
    have im : ∀ m : ℕ, ∃ l', IsZeroExtendedHom U l' ∧ g.1 = (lg s)^[m] l' := fun m => by
      obtain ⟨w, e⟩ := rg m
      refine ⟨((b : ℂ_[p]) ^ m • w : V).1, (mV _).1 (Subtype.property _), ?_⟩
      rw [← it A₀ s hA₀, map_smul, ← e, eA, smul_pow, LinearMap.smul_apply]
    have iv : ∀ a, a ∈ U ∧ g.1 a = 0 → g.1 a⁻¹ = 0 := fun a ha => by
      have := hg.2.2 _ (inv_mem ha.1) _ ha.1
      rw [inv_mul_cancel, t0_one hg, ha.2, add_zero] at this
      exact this.symm
    have gx : ∀ y ∈ ImageRootWeightZeroSubgroup t s U, y ∈ U ∧ g.1 y = 0 := fun y hy =>
      Subgroup.closure_induction (p := fun y _ => y ∈ U ∧ g.1 y = 0) (fun y hy => ⟨hy.1, hy.2 g.1 (t0 g tg) (fun z hz => zg ⟨z, hz⟩) im⟩) ⟨one_mem _, t0_one hg⟩
        (fun a b _ _ ha hb => ⟨mul_mem ha.1 hb.1, by rw [hg.2.2 _ ha.1 _ hb.1, ha.2, hb.2, add_zero]⟩) (fun a _ ha => ⟨inv_mem ha.1, iv a ha⟩) hy
    have le : Submodule.span ℂ_[p] {w : V | ∃ g₀ : Y.Q → ℤ_[p], IsZeroExtendedHom U g₀ ∧ (∀ y ∈ K, g₀ y = 0) ∧ w.1 = zC p ∘ g₀} ≤ LinearMap.ker (ω.flip g) := Submodule.span_le.2 fun w ⟨g₀, a₀, k₀, e⟩ => by
      obtain ⟨y, yH, ey⟩ := nmI g₀ a₀ k₀
      exact LinearMap.mem_ker.2 ((P y (gx y yH).1 w g (by rw [e, ey])).trans (by rw [(gx y yH).2, mul_zero]))
    have := mem_span_integral_forms_vanishing o ((mV _).1 l.2) hl
    rw [show {φ | ∃ g : Y.Q → ℤ_[p], IsZeroExtendedHom U g ∧ (∀ y ∈ K, g y = 0) ∧ φ = zC p ∘ g} = V.subtype '' {w : V | ∃ g₀ : Y.Q → ℤ_[p], IsZeroExtendedHom U g₀ ∧ (∀ y ∈ K, g₀ y = 0) ∧ w.1 = zC p ∘ g₀} from
      Set.ext fun φ => ⟨fun ⟨g₀, a, b, e⟩ => ⟨⟨φ, (mV _).2 (e ▸ isForm_padicComplex_comp a)⟩, ⟨g₀, a, b, e⟩, rfl⟩, fun ⟨w, ⟨g₀, a, b, e⟩, e'⟩ => ⟨g₀, a, b, e' ▸ e⟩⟩, ← Submodule.map_span] at this
    obtain ⟨l', hl', e⟩ := this
    exact LinearMap.mem_ker.1 (le (Subtype.ext e ▸ hl'))
  obtain ⟨a, ha⟩ := weights_of_stable_isotropic ω nd sk T A (b * L) (b * M) k (fun z : {z // IsRootDifference (zpowers t) U z} => (LinearMap.proj z.1 : (Y.Q → ℂ_[p]) →ₗ[ℂ_[p]] ℂ_[p]).comp V.subtype) N aT hAA br
    (fun g tg z => by
      change (A g).1 z.1 = b * L * g.1 z.1
      rw [eA, LinearMap.smul_apply, Submodule.coe_smul, Pi.smul_apply, hA₀, (fr g.1 ((mV _).1 g.2)).2 z.1 z.2 (t0 g tg), smul_eq_mul, mul_assoc])
    (fun f hz => Subtype.ext (by rw [it T t hT]; exact (bk f.1 ((mV _).1 f.2)).1 fun y hy => by rw [← it T t hT]; exact hz ⟨y, hy⟩))
    (fun f hz => by
      obtain ⟨l', h', e⟩ := (bk f.1 ((mV _).1 f.2)).2 (by rw [← it T t hT, hz]; rfl)
      exact ⟨⟨l', (mV _).2 h'⟩, Subtype.ext (by rw [hT, hT, hT]; exact e)⟩)
    (fun l hl => ⟨Subtype.ext ((hT l).trans (hsU l.1 ((mV _).1 l.2) hl).1), fun z => (hsU l.1 ((mV _).1 l.2) hl).2 z.1 z.2⟩)
    (fun l hl y hy => by
      rw [hA]; unfold lg
      exact (tendsto_const_nhds.congr fun n => by rw [hl _ (kσ y hy _), hl y hy, sub_zero, mul_zero]).limUnder_eq) n3
  obtain ⟨X₁, e₁⟩ : ∃ X₁, X₁ = A - (b * M - b * L) • 1 := ⟨_, rfl⟩
  obtain ⟨X₂, e₂⟩ : ∃ X₂, X₂ = A - (b * M) • 1 := ⟨_, rfl⟩
  rw [← e₁, ← e₂] at ha
  have x1 : ∀ (β : ℂ_[p]) (w : V), ((A - β • 1) w).1 = lg (s ^ b) w.1 - β • w.1 := fun β w => by
    rw [LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply, Submodule.coe_sub, Submodule.coe_smul, hA]
  have op : ∀ (n : ℕ) (w : V), (fun l => [b * M - b * L, b * M].foldr (fun β f => lg (s ^ b) f - β • f) l)^[n] w.1 = (((X₁ * X₂) ^ n) w).1 := fun n => by
    induction n with
    | zero => intro w; rfl
    | succ n ih =>
      intro w
      rw [Function.iterate_succ_apply, pow_succ, Module.End.mul_apply, ← ih, Module.End.mul_apply, e₁, e₂, x1, x1]
      rfl
  have cm : Commute X₁ X₂ := by
    rw [e₁, e₂]
    exact ((Commute.refl A).sub_right ((Commute.one_right A).smul_right _)).sub_left ((Commute.one_left _).smul_left _)
  have m2 : X₂ ⟨f, (mV _).2 hf⟩ ∈ N := fun y hy => by
    rw [e₂, x1, Pi.sub_apply, Pi.smul_apply]
    change lg (s ^ b) f y - (b * M) • f y = 0
    rw [kf y hy, smul_zero, sub_zero]
    unfold lg
    exact (tendsto_const_nhds.congr fun n => by rw [kf _ (kσ y hy _), kf y hy, sub_zero, mul_zero]).limUnder_eq
  refine ⟨a + 1, (op (a + 1) ⟨f, (mV _).2 hf⟩).trans ?_⟩
  rw [cm.mul_pow, Module.End.mul_apply, pow_succ X₂, Module.End.mul_apply, pow_succ X₁, Module.End.mul_apply, ha _ m2, map_zero]
  rfl
end ProPGrothendieck.SO.A.B
