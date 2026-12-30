import Gln.AnabelianGeometry.GrothendieckTeichmuller.FundamentalGroups.RationalComparison.Part07
noncomputable section
open Classical UpperHalfPlane Filter Topology
namespace PadicSections.GrothendieckTeichmullerTheory.R
theorem discreteLoopModuloOpen_of_RW (rw' : IteratedPathPower) : DiscreteLoopModuloOpen := by
  intro e K J _ _ a b n q x U hn ia ib hq hU hx r hr
  haveI : U.toSubgroup.Normal := U.isNormal'
  haveI : Finite (_ ⧸ U.toSubgroup) := Subgroup.quotient_finite_of_isOpen _ U.isOpen
  let π : G (X Unit) →* G (MM K) × G (MM J) := MonoidHom.mk' (e.pr a b) (pr_map_mul e a b)
  let Φ : PathGroupoidUniversalGroup (X Unit) →* _ := (QuotientGroup.mk' U.toSubgroup).comp (π.comp Hat.of)
  have ho : IsOpen {s : G (X Unit) | (e.pr a b s)⁻¹ * e.pr a b r ∈ U.toSubgroup} :=
    U.isOpen.preimage ((continuous_pr₃ e a b).inv.mul continuous_const)
  obtain ⟨s, hs, r0, rfl⟩ := mem_closure_iff.1 (mem_Pi.1 hr) _ ho (by simp)
  obtain ⟨y, p, g, t, cg, dk, hp, e1⟩ := rw' _ Φ n q x hn (fun h g t cg dk => by
    ext1 u
    have h0 : Hat.of (umap h u) = profinitePathMap h (Hat.of u) := (Hat.lift_of (Hat.of.comp (umap h)) u).symm
    have ha : (e.Wm K).comp (a.comp h) = (e.Wm K).comp a := by ext1 z; exact ia.2 z _ g t cg (dk z)
    have hb : (e.Wm J).comp (b.comp h) = (e.Wm J).comp b := by ext1 z; exact ib.2 z _ g t cg (dk z)
    show QuotientGroup.mk' U.toSubgroup (e.pr a b (Hat.of (umap h u))) = QuotientGroup.mk' U.toSubgroup (e.pr a b (Hat.of u))
    rw [h0]
    simp only [El.pr, El.w, ← profinitePathMap_comp, ha, hb]) hq hU hx r0
  refine ⟨fun s => (p s).1.1, e.pr a b (cls p), ⟨a y, p.map a.continuous, fun s => ⟨(ia.1 _ x).1, (ia.1 _ x).2 (hp s)⟩,
    ia.2 _ _ g t cg dk, by simp only [El.pr, gmap_cls_eq_cls_map]⟩, ⟨b y, p.map b.continuous, fun s => ⟨(ib.1 _ x).1, (ib.1 _ x).2 (hp s)⟩,
    ib.2 _ _ g t cg dk, by simp only [El.pr, gmap_cls_eq_cls_map]⟩, ?_⟩
  have h2 : (e.pr a b (cls p))⁻¹ * e.pr a b (cls r0) ∈ U.toSubgroup := QuotientGroup.eq.1 e1.symm
  have := mul_mem h2 hs
  rw [mul_assoc, mul_inv_cancel_left] at this
  exact this
theorem mem_profiniteFundamentalGroup_of_Jd {e : El} {K : Type} [Finite K] {γ} {x : X K} {q} (h : e.IsModuliLoopAtRest γ x q) : q ∈ ProfiniteFundamentalGroup (e.Wm K x) := by
  obtain ⟨y, p, -, h2, rfl⟩ := h
  have := P.map (e.Wm K) (cls_mem p)
  rw [h2] at this
  exact mem_Pi.2 this
theorem mem_closure_Jd_pair_of_forget_eq (rj : SectionsOverOpenSubgroups) (e : El) (KK : Bool → Type) [∀ b, Finite (KK b)] (x : X (KK true)) (y : X (KK false))
    (hx : x.1.1 = I ∧ ∀ i n, ∃ q : ℚ, x.1.2 i n = q) (hy : y.1.1 = I ∧ ∀ i n, ∃ q : ℚ, y.1.2 i n = q) :
    (∀ γ a b, e.IsModuliLoopAtRest γ x a → e.IsModuliLoopAtRest γ y b → profinitePathMap (fg .inl) a = profinitePathMap (fg .inl) b) ∧
    ∀ a ∈ e.ModuliLoopsAtRest x, ∀ b ∈ e.ModuliLoopsAtRest y, profinitePathMap (fg .inl) a = profinitePathMap (fg .inl) b → (a, b) ∈ closure {q | ∃ γ, e.IsModuliLoopAtRest γ x q.1 ∧ e.IsModuliLoopAtRest γ y q.2} := by
  have key := @rj e Bool _ KK _ (fun b => Bool.rec y x b) (fun b => by cases b; exacts [hy, hx])
  refine ⟨fun γ a b q1 q2 => ((Set.ext_iff.1 key fun k => Bool.rec (motive := fun k => G (MM (KK k))) b a k).1 (subset_closure ⟨γ, fun k => by cases k; exacts [q2, q1]⟩)).2 true false,
    fun a ha b hb e1 => ?_⟩
  have h1 := (Set.ext_iff.1 key fun k => Bool.rec (motive := fun k => G (MM (KK k))) b a k).2 ⟨fun k => by cases k; exacts [hb, ha], fun k l => by
    cases k <;> cases l
    exacts [rfl, e1.symm, e1, rfl]⟩
  exact map_mem_closure (f := fun z : ∀ b, G (MM (KK b)) => (z true, z false))
    ((continuous_apply true).prodMk (continuous_apply false)) h1 (by rintro z ⟨γ, hz⟩; exact ⟨γ, hz true, hz false⟩)
theorem restLoopsTwoTuples_of_RJ (rj : SectionsOverOpenSubgroups) : RestLoopsTwoTuples := by
  intro m B f K J iK iJ x y c N hx hy c1 c2 hN h γ q q1 q2
  obtain ⟨KK, rfl, rfl⟩ : ∃ KK : Bool → Type, KK true = K ∧ KK false = J := ⟨fun b => Bool.rec J K b, rfl, rfl⟩
  have fi : ∀ b, Finite (KK b) := fun b => Bool.rec iJ iK b
  obtain ⟨k1, k2⟩ := mem_closure_Jd_pair_of_forget_eq rj f.toEl KK x y ⟨c1.1.1, hx⟩ ⟨c2.1.1, hy⟩
  have e0 := k1 γ _ _ q1 q2
  exact closure_minimal (by rintro z ⟨γ, hz⟩; exact h γ z hz.1 hz.2) hN
    (k2 _ (c1.2 _ (subset_closure ⟨γ, q1⟩)) _ (c2.2 _ (subset_closure ⟨γ, q2⟩))
      ((c1.1.2.2.1 _ (mem_profiniteFundamentalGroup_of_Jd q1)).trans (by rw [e0]; exact (c2.1.2.2.1 _ (mem_profiniteFundamentalGroup_of_Jd q2)).symm)))
theorem rc_l7 : L7 := fun _ a b => ⟨discreteLoopModuloOpen_of_RW a, restLoopsTwoTuples_of_RJ b⟩
theorem k_T (l : BaseFacts) (rt : UniformizationStatementB) {m B} (f : FixedUniformizationData m B) {K : Type} [Finite K] (L : ℕ) (x : X K) (hL : Odd L) (h1 : x.1.1 = I)
    (h2 : ∀ i, ∃ a : ℤ, x.1.2 i = dg (2 * a / L)) : ∃ c, f.T x c ∧ ∀ (K' : Type) [Finite K'] (j : K' ↪ K) x' c', Sub j x x' →
    c' ∈ ProfiniteFundamentalGroup (f.Wm K' x') → GaugeLiesOver B (sb j) (f.Wm K x) c c' → f.T x' c' := by
  obtain ⟨c, hc, h⟩ := rt m B f K L x hL h1 h2
  refine ⟨c, h K (.refl _) x c ⟨rfl, rfl⟩ hc.2.1 fun g _ => ?_, h⟩
  have : fg (sb (Function.Embedding.refl K)) = ContinuousMap.id _ := by
    ext ⟨a⟩
    refine congrArg mk (Subtype.ext (funext fun i => ?_))
    cases i <;> rfl
  rw [this, gmap_id_apply, gmap_id_apply]
theorem exists_apply_eq_dg_of_eq_dg {K : Type} {ρ : K ↪ ℚ} {φ} (hφ : IsRationalMultipleMap ρ φ) {n q : ℕ} (hn : Den n ρ) (hq : 0 < q) {x : X Unit}
    (hx : x.1.2 () = dg (2 * n / q)) (i : K) : ∃ a : ℤ, (φ x).1.2 i = dg (2 * a / (3 * q : ℕ)) := by
  obtain ⟨a, ha⟩ := hn.2 i
  have ha' : (ρ i : ℝ) * n = a := by exact_mod_cast ha
  refine ⟨q + 3 * a, ?_⟩
  have : (q : ℝ) ≠ 0 := by positivity
  rw [(hφ x).2 i, hx]; ext k
  fin_cases k <;> simp [v0, dg, ← ha'] <;> field_simp
theorem k_uniq (l : BaseFacts) (e0 : E0) (e1 : E1) (rz : UniformizationStatementC) {m B} (f : FixedUniformizationData m B) {K : Type} [Finite K] {ρ : K ↪ ℚ} {φ} (h : Adm ρ)
    (hφ : IsRationalMultipleMap ρ φ) {c c'} (h1 : f.SectionGaugeCondition φ c) (h2 : f.SectionGaugeCondition φ c') : c' = c := by
  have hb := ((e1 m B f Unit f.xs).2 _ f.ht.1).2.2.1 ()
  rw [← ((e0 f.toEl Unit f.xs f.xs).2.1 f.xs).1] at hb
  have := ((rz f.toEl K ρ h).2 φ f.xs hφ).2 (c' * c⁻¹) (mul_mem h2.1.2.1 (inv_mem h1.1.2.1))
    (((e1 m B f K _).2 _ h1.1).2.2.2.1 _ h2.1) fun r' hr' => by
      obtain ⟨_, ⟨r, hr, rfl⟩, e⟩ := hb.surjOn ⟨r', hr', rfl⟩
      have a := h1.2 r hr r' hr' e
      have b := h2.2 r hr r' hr' e
      have : c' = c' * c⁻¹ * c := by group
      rw [this, k_tr_left, a] at b
      exact (mul_inv_eq_iff_eq_mul.1 b)
  exact mul_inv_eq_one.1 this
theorem k_push (l : BaseFacts) (e0 : E0) {m B} (f : FixedUniformizationData m B) {K K' : Type} [Finite K] [Finite K'] (j : K' ↪ K) {x : X K} {x' : X K'}
    (hs : Sub j x x') : fg (sb j) (f.Wm K x) = f.Wm K' x' ∧ ∀ c ∈ ProfiniteFundamentalGroup (f.Wm K x), ∃ c' ∈ ProfiniteFundamentalGroup (f.Wm K' x'), GaugeLiesOver B (sb j) (f.Wm K x) c c' := by
  obtain ⟨s, s1, s2⟩ := (e0 f.toEl K x x).2.2 K' j
  have hx : s x = x' := Subtype.ext (Prod.ext ((s1 x).1.trans hs.1.symm) ((s1 x).2.trans hs.2.symm))
  have h : fg (sb j) (f.Wm K x) = f.Wm K' x' := hx ▸ congrArg (fun t : C(_, _) => t x) s2
  refine ⟨h, fun c hc => ?_⟩
  obtain ⟨c', ⟨a, b⟩, -⟩ := (l.pu m B f.sys _ _ (sb j) _ _ (f.Wm K x) (f.Wm K x)).1 c (mem_Pi.1 hc)
  exact ⟨c', mem_Pi.2 (h ▸ a), b⟩
theorem k_fg (e0 : E0) (e : El) {K K' S : Type} [Finite K] [Finite K'] [TopologicalSpace S] (j : K' ↪ K) (a : C(S, X K)) (b : C(S, X K'))
    (x : X K) (h : ∀ z, Sub j (a z) (b z)) (p : G S) : profinitePathMap (fg (sb j)) (e.w (profinitePathMap a p)) = e.w (profinitePathMap b p) := by
  obtain ⟨s, s1, s2⟩ := (e0 e K x x).2.2 K' j
  have : s.comp a = b := by
    ext1 z; exact Subtype.ext (Prod.ext ((s1 _).1.trans (h z).1.symm) ((s1 _).2.trans (h z).2.symm))
  rw [El.w, ← profinitePathMap_comp, s2, profinitePathMap_comp, ← profinitePathMap_comp s, this]; rfl
theorem k_adm {K K' : Type} (j : K' ↪ K) {ρ : K ↪ ℚ} (h : Adm ρ) : Adm (j.trans ρ) := ⟨fun i => h.1 _, fun i k => h.2 _ _⟩
theorem k_ex {p : ℕ → Prop} (h : ∀ᶠ q : ℕ in atTop, q.Prime → p q) (N : ℕ) : ∃ q, q.Prime ∧ N < q ∧ Odd q ∧ p q := by
  obtain ⟨a, ha⟩ := eventually_atTop.1 h
  obtain ⟨q, h1, h2⟩ := Nat.exists_infinite_primes (a + N + 3)
  exact ⟨q, h2, by omega, h2.odd_of_ne_two (by omega), ha q (by omega) h2⟩
theorem uniformizationLemma11_holds : UniformizationLemma11 := by
  intro l c7 e0 e1 n1 p0 rz rt ap fn
  refine ⟨fun m B f K _ ρ φ h hφ => ?_, fun m B f K K' _ _ j ρ φ φ' c c' h hφ hφ' h1 h2 => ?_⟩
  · obtain ⟨n, hn⟩ := (p0 f.toEl K ρ h).2.1
    obtain ⟨c, hc, hN⟩ := c7 _ _ (ProfiniteFundamentalGroup f.xs) _ (fun r c => t2 B c (f.pr i1 φ r)) _
      ((e1 m B f Unit f.xs).1.prod (e1 m B f K (φ f.xs)).1) (fun r => k_t2_cont B _) (k_n1 n1 rz f.toEl h hφ f.xs).1 fun U => by
        obtain ⟨q, hq, hlt, ho, ha⟩ := k_ex (ap m B f K ρ φ n U h hφ hn) (2 * n)
        have hq0 : (0 : ℝ) < q := by exact_mod_cast hq.pos
        let x : X Unit := ⟨(I, fun _ => dg (2 * n / q)), fun _ hl => by
          obtain ⟨a, ha⟩ := hl 0
          simp only [dg, Matrix.cons_val_zero, one_mul] at ha
          have a1 : (0 : ℝ) < a := by rw [← ha]; have := hn.1; positivity
          have a2 : (a : ℝ) < 1 := by rw [← ha, div_lt_one hq0]; exact_mod_cast hlt
          have a1' : 0 < a := by exact_mod_cast a1
          have a2' : a < 1 := by exact_mod_cast a2
          omega, fun i j hij => (hij rfl).elim⟩
        obtain ⟨c1, t1, -⟩ := k_T l rt f q x ho rfl fun _ => ⟨n, by simp [x]⟩
        obtain ⟨c2, t2', -⟩ := k_T l rt f (3 * q) (φ x) (Odd.mul (by decide) ho) (hφ x).1 (exists_apply_eq_dg_of_eq_dg hφ hn hq.pos rfl)
        haveI := (f.cov.cov Unit).2.2
        have hp := cls_mem (PathConnectedSpace.somePath x f.xs)
        exact ⟨m2 B (c1, c2) (f.pr i1 φ _), ⟨((e1 m B f _ _).2 _ t1.1).1 _ f.ht.1.1 _ (P.map i1 hp) _ (P.map i1 hp),
          ((e1 m B f _ _).2 _ t2'.1).1 _ ((hφ _).1.trans f.ht.1.1) _ (P.map φ hp) _ (P.map φ hp)⟩,
          fun r => ha x rfl (c1, c2) t1 t2' _ hp r r.2⟩
    obtain ⟨r, -, -, hr⟩ := fn m B f K ρ φ c h hφ hc.1 hc.2 fun r hr => hN ⟨r, hr⟩
    exact ⟨_, hr, fun c' h' => k_uniq l e0 e1 rz f h hφ hr h'⟩
  · have hs : ∀ z, Sub j (φ z) (φ' z) := fun z => ⟨(hφ' z).1.trans (hφ z).1.symm, funext fun i => ((hφ' z).2 i).trans ((hφ z).2 _).symm⟩
    obtain ⟨d, hd, ho⟩ := (k_push l e0 f j (hs f.xs)).2 c h1.1.2.1
    have : f.SectionGaugeCondition φ' d := ⟨((e1 m B f _ _).2 _ h1.1).2.1 K' j _ d (hs _) hd ho, fun r hr r' hr' e => by
      rw [← k_fg e0 f.toEl j φ φ' (φ f.xs) hs, ← ho _ (k_w_mem _ (k_g_mem φ hr)), h1.2 r hr r' hr' e, k_fg e0 f.toEl j φ φ' (φ f.xs) hs]⟩
    rw [k_uniq l e0 e1 rz f (k_adm j h) hφ' this h2]; exact ho
end PadicSections.GrothendieckTeichmullerTheory.R
