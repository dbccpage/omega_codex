import Gln.GaussianModel.ArthurParameters.Tower.Matching.EquationsColouring
import Gln.GaussianModel.Ramanujan.Sheaf.SaturatedModules

namespace ArthurParameters.Tower.Match

open RamanujanBound CategoryTheory Limits Variety GrMod Function

attribute [local instance] Abelian.hasFiniteBiproducts

variable {k : Type} [Field k] {P : Variety k} {C : Type} [SmallCategory C] [Abelian C] {W : Type} [Fintype W] {σ : W → P.Form} {T : Set P.Point} {b : P.G}

theorem ap_act {M N : P.Sheaf C} (f : M ⟶ N) (a b x m) : ap (f.app b) (ap (M.act a b x) m) = ap (N.act a b x) (ap (f.app a) m) := by
  rw [← ap_comp, f.comm, ap_comp]

theorem exists_quotient {N : P.Sheaf C} (sat : P.SaturatedOn T N.el) (av : P.Avoids T σ) (y : ∀ w, (FreydMitchellEmbedding C).obj (N.obj ((σ w).deg + b))) :
    (∀ v w, ap (N.act _ ((σ v).deg + ((σ w).deg + b)) (σ v).val) (y w) = ap (N.act _ _ (σ w).val) (y v)) ↔ ∃ x, ∀ w, ap (N.act b _ (σ w).val) x = y w := by
  have key {a b} (s : P.Form) (e : s.deg + a = b) (m) : N.of (FreydMitchellEmbedding C) b (ap (N.act a b s.val) m) = s.val • N.of (FreydMitchellEmbedding C) a m := (N.smul_of _ s.mem e m).symm
  refine ⟨fun h => ?_, fun ⟨x, e⟩ v w => N.of_injective (FreydMitchellEmbedding C) _ ?_⟩
  · obtain ⟨x, e⟩ := sat.glue σ (fun w => N.of _ _ (y w)) av fun v w => by rw [← key _ rfl, h, key _ (add_left_comm ..)]
    obtain ⟨x, rfl⟩ := (N.mem_deg _).1 (sat.mem_deg (p := x) (g := b) fun z m => let ⟨w, n⟩ := av z m; ⟨_, n, e w ▸ N.of_mem _ _⟩)
    exact ⟨x, fun w => N.of_injective (FreydMitchellEmbedding C) _ ((key _ rfl _).trans (e w))⟩
  · rw [← e, ← e, key _ rfl, key _ rfl, key _ (add_left_comm ..), key _ rfl, smul_comm]

variable [SemiLength C] {Ω Γ : Type} [MeasurableSpace Ω] [Group Γ] [MulAction Γ Ω] {𝒞 : Colours Ω} [𝒞.Invariant Γ] {Δ : Finset Γ} {c : ℝ}

theorem Net.gives {A : Type*} [Category A] {Φ : A ⥤ P.Sheaf C} {Ψ : A ⥤ P.Sheaf (Coloured 𝒞 C)} (jet : ∀ X, Φ.obj X ⟶ (Ψ.obj X).map (Coloured.forget 𝒞 C))
    (nat : ∀ {X Y} (f : X ⟶ Y) a, (Φ.map f).app a ≫ (jet Y).app a = (jet X).app a ≫ ((Ψ.map f).app a).f) {l m : ℕ} (ν : Net l) {M N : A} {U V J : ν.G → A}
    (quot : M ⟶ N) (res : ∀ g, M ⟶ U g) (glue : ∀ a g, U (ν.σ a g) ⟶ V g) (j : Fin m → ∀ g, N ⟶ J g) (fac : ∀ μ g, ∃ f, quot ≫ j μ g = res g ≫ f)
    (sat : P.SaturatedOn T (Φ.obj N).el) (av : P.Avoids T σ) (one : 1 ∈ Δ) (pos : 0 ≤ c)
    (split : ∀ w x, ∃ m, ap ((Φ.map quot).app ((σ w).deg + b)) m = ap ((Φ.obj N).act b _ (σ w).val) x)
    (solves : ∀ d (y : ∀ g, (FreydMitchellEmbedding C).obj ((Φ.obj (U g)).obj d)), (∀ g, ∑ a, ap ((Φ.map (glue a g)).app d) (y _) = 0) ↔ ∃ m, ∀ g, ap ((Φ.map (res g)).app d) m = y g)
    (detects : ∀ d x, (∀ μ g, ap ((Φ.map (j μ g)).app d) x = 0) → x = 0) (w₀ : W) (iso : ∀ g, IsIso ((Ψ.obj (J g)).act b ((σ w₀).deg + b) (σ w₀).val))
    (inj : ∀ g w, Injective (ap ((jet (V g)).app ((σ w).deg + b))) ∧ ((Ψ.obj (V g)).obj ((σ w).deg + b)).density ≤ c)
    (inj' : ∀ g v w, Injective (ap ((jet (J g)).app ((σ v).deg + ((σ w).deg + b)))) ∧ ((Ψ.obj (J g)).obj ((σ v).deg + ((σ w).deg + b))).density ≤ c)
    (defined : ∀ g w, ∃ (X : _) (S : _) (r : X ⟶ (Ψ.obj (U g)).obj ((σ w).deg + b)), X.density ≤ c ∧ Cut Δ c X S ∧
      ∀ y, (∃ x, ap ((jet _).app _) x = y) ↔ ∃ u, S u ∧ ap r.f u = y) :
    ν.Gives Δ ((Fintype.card W + Fintype.card (Fin m × W × W)) * c) (fun g => (Ψ.obj (J g)).obj b) fun μ g => (Φ.map (j μ g)).app b ≫ (jet _).app b := by
  choose X S r dens cut range using defined
  choose f fac using fac
  replace nat {X Y} (f : X ⟶ Y) (a x) : ap ((Ψ.map f).app a).f (ap ((jet X).app a) x) = ap ((jet Y).app a) (ap ((Φ.map f).app a) x) := by
    rw [← ap_comp, ← ap_comp, nat]
  have act (X a b s x) : ap ((Ψ.obj X).act a b s).f (ap ((jet X).app a) x) = ap ((jet X).app b) (ap ((Φ.obj X).act a b s) x) := (ap_act (jet X) ..).symm
  let π (g w) : Coloured.pi (X g) ⟶ X g w := ⟨biproduct.π _ w, by simp⟩
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ∀ g w, Coloured.pi (X g) ⟶ _, ∀ g w u, ap (ρ g w).f u = ap (r g w).f (ap (π g w).f u) :=
    ⟨fun g w => π g w ≫ r g w, fun _ _ => ap_comp _ _⟩
  obtain ⟨d, hd⟩ : ∃ d : ∀ a g, Coloured.pi (X (ν.σ a g)) ⟶ .pi fun w => (Ψ.obj (V g)).obj ((σ w).deg + b), ∀ a g w u,
      ap (biproduct.π (fun w => ((Ψ.obj (V g)).obj ((σ w).deg + b)).obj) w) (ap (d a g).f u) = ap ((Ψ.map (glue a g)).app _).f (ap (ρ _ w).f u) :=
    ⟨fun a g => ⟨biproduct.lift fun w => (ρ _ w ≫ (Ψ.map (glue a g)).app _).f, fun B => biproduct.hom_ext _ _ fun w => by
      simpa using (ρ _ w ≫ (Ψ.map (glue a g)).app _).comm B⟩, fun _ _ _ _ => by rw [← ap_comp, ← ap_comp, biproduct.lift_π]; rfl⟩
  let t (μ g w) := ρ g w ≫ (Ψ.map (f μ g)).app _
  let e (g) (x : Fin m × W × W) := t x.1 g x.2.2 ≫ (Ψ.obj (J g)).act _ ((σ x.2.1).deg + ((σ x.2.2).deg + b)) (σ x.2.1).val -
    t x.1 g x.2.1 ≫ (Ψ.obj (J g)).act _ _ (σ x.2.2).val
  have edges {u : ∀ g, _} {y : ∀ g w, _} (h : ∀ g w, ap (ρ g w).f (u g) = ap ((jet _).app _) (y g w)) (g) :
      ∑ a, ap (d a g).f (u _) = 0 ↔ ∀ w, ∑ a, ap ((Φ.map (glue a g)).app _) (y _ w) = 0 := by
    refine pi_eq_zero.trans (forall_congr' fun w => .trans ?_ (map_eq_zero_iff _ (inj g w).1))
    simp only [map_sum, hd, h, nat]
  have jets {g w u m} (h : ap (ρ g w).f u = ap ((jet _).app _) (ap ((Φ.map (res g)).app _) m)) (μ) :
      ap (t μ g w).f u = ap ((jet _).app _) (ap ((Φ.map (j μ g)).app _) (ap ((Φ.map quot).app _) m)) := by
    rw [← ap_comp ((Φ.map quot).app _), ← comp_app, ← Φ.map_comp, fac, Φ.map_comp, comp_app, ap_comp, ← nat, ← h]; exact ap_comp ..
  have vertex {g u} {m : ∀ w, _} (h : ∀ w, ap (ρ g w).f u = ap ((jet _).app _) (ap ((Φ.map (res g)).app _) (m w))) (μ v w) : ap (e g (μ, v, w)).f u = 0 ↔
      ap ((Φ.map (j μ g)).app _) (ap ((Φ.obj N).act _ ((σ v).deg + ((σ w).deg + b)) (σ v).val) (ap ((Φ.map quot).app _) (m w)) -
        ap ((Φ.obj N).act _ _ (σ w).val) (ap ((Φ.map quot).app _) (m v))) = 0 := by
    refine .trans ?_ (map_eq_zero_iff _ (inj' g v w).1)
    simp only [e, Coloured.sub_f, Coloured.comp_f, ap_sub, ap_comp, jets (h _), act, map_sub, ap_act (Φ.map (j μ g))]
  have out {g u m x} (h : ap (ρ g w₀).f u = ap ((jet _).app _) (ap ((Φ.map (res g)).app _) m))
      (q : ap ((Φ.map quot).app _) m = ap ((Φ.obj N).act b _ (σ w₀).val) x) (μ) :
      ap ((Φ.map (j μ g)).app b ≫ (jet _).app b) x = ap (t μ g w₀ ≫ inv ((Ψ.obj (J g)).act b ((σ w₀).deg + b) (σ w₀).val)).f u := by
    rw [Coloured.comp_f, ap_comp, ap_comp, jets h, q, ap_act, ← act, ← ap_comp _ (inv _ : _ ⟶ (Ψ.obj (J g)).obj b).f, ← Coloured.comp_f, IsIso.hom_inv_id]
    exact (ap_id _).symm
  refine ⟨fun g => .pi (X g), _, fun g u => (∀ w, S g w (ap (π g w).f u)) ∧ ∀ x, ap (e g x).f u = 0, d,
    fun μ g => t μ g w₀ ≫ inv ((Ψ.obj (J g)).act b ((σ w₀).deg + b) (σ w₀).val), fun g => ?_, fun x => ?_, fun u h => ?_⟩
  · have {Y : W → Coloured 𝒞 C} (h : ∀ w, (Y w).density ≤ c) : (Coloured.pi Y).density ≤ (Fintype.card W + Fintype.card (Fin m × W × W)) * c :=
      (Coloured.density_pi_le Y).trans ((Finset.sum_le_sum fun w _ => h w).trans (by simp [add_mul]; positivity))
    exact ⟨this (dens g), this fun w => (inj g w).2, ((Cut.all fun w => (cut g w).comap (π g w)).and
      (Cut.all fun x => (Cut.ker (e g x) one).mono le_rfl (inj' g _ _).2 fun _ => .rfl)).mono le_rfl (by simp [add_mul]) fun _ => .rfl⟩
  · choose m q using (split · x)
    choose v s eq using fun g w => (range g w _).1 ⟨ap ((Φ.map (res g)).app _) (m w), rfl⟩
    choose u hu using fun g => exists_pi (v g)
    replace hu (g w) : ap (π g w).f (u g) = v g w := hu g w
    have h (g w) := (hρ g w (u g)).trans ((congrArg _ (hu g w)).trans (eq g w))
    exact ⟨u, fun g => ⟨⟨fun w => hu g w ▸ s g w, fun ⟨μ, v, w⟩ => (vertex (h g) μ v w).2 (by
      rw [(exists_quotient sat av _).2 ⟨x, fun w => (q w).symm⟩ v w, sub_self, map_zero])⟩,
      (edges h g).2 fun w => (solves _ _).2 ⟨m w, fun _ => rfl⟩ g⟩, fun μ g => out (h g w₀) (q w₀) μ⟩
  choose y eq using fun g w => (range g w _).2 ⟨_, (h g).1.1 w, (hρ g w (u g)).symm⟩
  choose m hm using fun w => (solves _ (y · w)).1 fun g => (edges (fun g w => (eq g w).symm) g).1 (h g).2 w
  replace eq (g w) := (eq g w).symm.trans (congrArg _ (hm w g).symm)
  obtain ⟨x, q⟩ := (exists_quotient sat av fun w => ap ((Φ.map quot).app _) (m w)).1 fun v w =>
    sub_eq_zero.1 (detects _ _ fun μ g => (vertex (eq g) μ v w).1 ((h g).1.2 _))
  exact ⟨x, fun μ g => out (eq g w₀) (q w₀).symm μ⟩

end ArthurParameters.Tower.Match
