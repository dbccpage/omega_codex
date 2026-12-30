import Gln.AnabelianGeometry.GrothendieckTeichmuller.EllipticCurves.Uniformization.Cut
noncomputable section
open Classical Matrix UpperHalfPlane MatrixGroups Filter Topology
namespace PadicSections.GrothendieckTeichmullerTheory
namespace R

section
variable {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [CompactSpace H]
  [TotallyDisconnectedSpace H]

private theorem zp_mem_of_isClosed (S : Subgroup H) (hS : IsClosed (S : Set H)) {g : H} (hg : g ∈ S) (k : ProfiniteInt₃) : zp g k ∈ S := by
  have hs : closure (Set.range (Hat.of : Multiplicative ℤ → ProfiniteInt₃)) ⊆ {k : ProfiniteInt₃ | zp g k ∈ S} :=
    closure_minimal (by
      rintro _ ⟨n, rfl⟩
      show zp g (Hat.of n) ∈ S
      rw [zp, Hat.lift_of, zpowersHom_apply]
      exact S.zpow_mem hg _) (hS.preimage (Hat.lift (zpowersHom H g)).continuous)
  exact hs (by rw [Hat.dense.closure_range]; trivial)

private theorem lp_mem (S : Subgroup H) (hS : IsClosed (S : Set H)) {g : H} (hg : g ∈ S) (k : ProfiniteInt₃) : lp g k ∈ S :=
  S.mul_mem (S.mul_mem (zp_mem_of_isClosed S hS hg k) (zp_mem_of_isClosed S hS hg k)) hg

private theorem commute_zp_right₂ (z : P1.ProfinitePowerFacts) {c g : H} (h : Commute c g) (k : ProfiniteInt₃) : Commute c (zp g k) := by
  have e := (z H H g).2.2.2.1 c k
  rw [h.eq, mul_inv_cancel_right] at e
  exact eq_mul_of_mul_inv_eq e.symm

private theorem lp_sq (z : P1.ProfinitePowerFacts) (g : H) (k : ProfiniteInt₃) : lp (g ^ 2) k = lp g k ^ 2 := by
  rw [(z H H (g ^ 2)).2.2.2.2.2.2.2.2.1, (z H H g).2.2.2.2.2.2.2.2.1, sq, sq]
  exact (z H H g).2.2.2.2.2.1 g _ (Commute.refl g)
end

private theorem tr_mul (B : Fam) {I : Type} (c a b : G (M I)) : tr B c c (a * b) = tr B c c a * tr B c c b := by
  simp only [tr, map_mul]; group

private theorem tr_mv (B : Fam) {I : Type} (d δ y : G (M I)) :
    tr B (mv B d δ δ) (mv B d δ δ) (δ * y * δ⁻¹) = δ * tr B d d y * δ⁻¹ := by
  simp only [tr, mv, map_mul, map_inv]; group

private theorem pi_map {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y)) {x : X} {g : G X}
    (h : g ∈ ProfiniteFundamentalGroup x) : profinitePathMap f g ∈ ProfiniteFundamentalGroup (f x) := mem_Pi.2 (P.map f (mem_Pi.1 h))

private theorem ps_eq {K J : Type} {α β : J → ℚ} {w : X Unit} {x : X (Option K)} {ψ ψ' : C(MovingPointFibre x none, X J)}
    (h : IsPs α β w x ψ) (h' : IsPs α β w x ψ') : ψ = ψ' :=
  ContinuousMap.ext fun y => Subtype.ext (Prod.ext ((h y).1.trans (h' y).1.symm)
    (funext fun j => ((h y).2 j).trans ((h' y).2 j).symm))

private theorem tw_comm (lib : BaseFacts) {m B} (f : FixedUniformizationData m B) {K : Type} [Finite K] {φ : C(X Unit, X K)} {c : G (MM K)}
    (hc : f.SectionGaugeCondition φ c) {t : G (X Unit)} (ht : t ∈ ProfiniteFundamentalGroup f.xs) {T} (hT : f.toEl.IsHalfTurnLoop 1 f.xs T) (e : f.toEl.w t = T ^ 2)
    {y : G (MM K)} (hy : Commute y (f.toEl.w (profinitePathMap φ t))) : Commute (tr B c c y) (f.toEl.w (profinitePathMap φ t)) := by
  have z := lib.p1.zp
  obtain ⟨k, hk⟩ := lib.lu m B f.sys
  have h1 : tr B f.ct f.ct (f.toEl.w t) = f.toEl.w (lp t m) := by
    have : f.toEl.w (lp t m) = lp (f.toEl.w t) m := ((z _ _ t).2.2.1 (profinitePathMap (f.Wm Unit)) m).2
    rw [this, e, lp_sq z, sq, tr_mul, f.ht.2 T hT, sq]
  have h2 := hc.2 t ht _ (lp_mem _ (Subgroup.isClosed_topologicalClosure _) ht m) h1
  have h3 : f.toEl.w (profinitePathMap φ (lp t m)) = lp (f.toEl.w (profinitePathMap φ t)) m := by
    rw [((z _ _ t).2.2.1 (profinitePathMap φ) m).2]
    exact ((z _ _ (profinitePathMap φ t)).2.2.1 (profinitePathMap (f.Wm K)) m).2
  have h4 : Commute (tr B c c y) (lp (f.toEl.w (profinitePathMap φ t)) m) := by
    rw [← h3, ← h2, Commute, SemiconjBy, ← tr_mul, ← tr_mul, hy.eq]
  have h5 := commute_zp_right₂ z h4 k
  have h6 : zp (lp (f.toEl.w (profinitePathMap φ t)) m) k = f.toEl.w (profinitePathMap φ t) := hk (ProfiniteGrp.of (G (MM K))) _
  rwa [h6] at h5

private theorem gr_eq (rk : ForgetTransportLiftCompatibility) (rv : ForgetOuterInjectiveOnFixed) (e : El) {K J : Type} [Finite K] [Finite J] [Nontrivial K] {x : X (Option K)}
    {ψ : C(MovingPointFibre x none, X J)} (hg : ∀ b, (1, b) ∈ e.FibreMapGraph x ψ → b = 1) {T : G (MM (Option K))}
    (htw : IsClusterTwist (Set.range Sum.inr) (e.Wm _ x) T) {q q' : G (MM (Option K)) × G (MM J)} (hq : q ∈ e.FibreMapGraph x ψ) (hq' : q' ∈ e.FibreMapGraph x ψ)
    (c : Commute q.1 T) (c' : Commute q'.1 T) (h : profinitePathMap (fg .inr) q.1 = profinitePathMap (fg .inr) q'.1) : q.2 = q'.2 := by
  obtain ⟨r1, hr1, rfl⟩ := hq
  obtain ⟨r2, hr2, rfl⟩ := hq'
  dsimp only at c c' h ⊢
  have hm : r2⁻¹ * r1 ∈ ProfiniteFundamentalGroup (fb0 x none) := mul_mem (inv_mem hr2) hr1
  have ew : e.w (profinitePathMap (fb x none) (r2⁻¹ * r1)) = (e.w (profinitePathMap (fb x none) r2))⁻¹ * e.w (profinitePathMap (fb x none) r1) := by
    simp only [El.w, map_mul, map_inv]
  have hpu := (((rk e _ x none).1 _).1 ⟨_, ⟨_, hm, rfl⟩, rfl⟩).1
  have h1 := rv (Fin 3 ⊕ Option K) K Function.Embedding.inr _ _ _ htw hpu
    (by rw [ew]; exact c'.inv_left.mul_left c) (by rw [ew, map_mul, map_inv, h, inv_mul_cancel])
  have h2 := hg (e.w (profinitePathMap ψ (r2⁻¹ * r1))) ⟨_, hm, Prod.ext h1 rfl⟩
  simp only [El.w, map_mul, map_inv, inv_mul_eq_one] at h2
  exact h2.symm

private theorem ps_base {K J : Type} {ρ : Option K ↪ ℚ} {α β : J → ℚ} {η : J ↪ ℚ} (two : Two ρ α β η) {φ φ'}
    (hφ : IsRationalMultipleMap ρ φ) (hφ' : IsRationalMultipleMap η φ') {w : X Unit} {ψ} (hps : IsPs α β w (φ w) ψ) : ψ (fb0 (φ w) none) = φ' w := by
  refine Subtype.ext (Prod.ext ((hps _).1.trans ((hφ _).1.trans (hφ' _).1.symm)) (funext fun j => ?_))
  rw [(hps _).2 j, (hφ' _).2 j, two.val j]
  show v0 + (α j : ℝ) • ((φ w).1.2 none - v0) + _ = _
  rw [(hφ _).2 none]
  push_cast
  rw [add_sub_cancel_left, smul_smul, add_smul, add_assoc]

private theorem gr_mem (e : El) {K J : Type} [Finite K] [Finite J] {x : X (Option K)}
    {ψ : C(MovingPointFibre x none, X J)} {q : G (MM (Option K)) × G (MM J)} (hq : q ∈ e.FibreMapGraph x ψ) :
    q.1 ∈ ProfiniteFundamentalGroup (e.Wm _ x) ∧ q.2 ∈ ProfiniteFundamentalGroup (e.Wm _ (ψ (fb0 x none))) := by
  obtain ⟨r, hr, rfl⟩ := hq
  have h0 : r ∈ ProfiniteFundamentalGroup (fb0 x none) := hr
  have h1 := pi_map (fb x none) h0
  have e0 : fb x none (fb0 x none) = x := rfl
  rw [e0] at h1
  have h2 := pi_map (e.Wm (Option K)) h1
  have h3 := pi_map (e.Wm J) (pi_map ψ h0)
  simp only [El.w]
  exact ⟨h2, h3⟩

private theorem gr_tr (e1 : E1) (rq : UniformizationStatementE) {m B} (f : FixedUniformizationData m B) {K J : Type} [Finite K] [Finite J]
    {ρ : Option K ↪ ℚ} {α β : J → ℚ} {η : J ↪ ℚ} (two : Two ρ α β η) {φ φ' c c'}
    (hφ : IsRationalMultipleMap ρ φ) (hφ' : IsRationalMultipleMap η φ') (hc : f.SectionGaugeCondition φ c) (hc' : f.SectionGaugeCondition φ' c') {ψ} (hps : IsPs α β f.xs (φ f.xs) ψ)
    {q : G (MM (Option K)) × G (MM J)} (hq : q ∈ f.toEl.FibreMapGraph (φ f.xs) ψ) :
    (tr B c c q.1, tr B c' c' q.2) ∈ f.toEl.FibreMapGraph (φ f.xs) ψ := by
  obtain ⟨r0, hr0, rfl⟩ := hq
  obtain ⟨ψ', hψ, hRQ⟩ := rq m B f K J ρ α β η φ φ' c c' two hφ hφ' hc hc'
  obtain rfl := ps_eq hψ hps
  have h0 : f.toEl.w (profinitePathMap (fb (φ f.xs) none) r0) ∈ f.toEl.R2 (φ f.xs) none := ⟨_, ⟨r0, hr0, rfl⟩, rfl⟩
  obtain ⟨_, ⟨r1, hr1, rfl⟩, er1⟩ := (((e1 m B f _ (φ f.xs)).2 c hc.1).2.2.1 none).1 h0
  exact ⟨r1, hr1, Prod.ext er1 (hRQ r0 hr0 r1 hr1 er1.symm).symm⟩

private theorem lin (lib : BaseFacts) (e1 : E1) (rk : ForgetTransportLiftCompatibility) (y0 : Y0) (rv : ForgetOuterInjectiveOnFixed) (ry : GraphTransport₂) (rq : UniformizationStatementE) (s2 : S2)
    {m B} (f : FixedUniformizationData m B) (K J : Type) [Finite K] [Finite J] [Nontrivial K] (ρ : Option K ↪ ℚ) (α β : J → ℚ) (η : J ↪ ℚ)
    (two : Two ρ α β η) (d : G (M (Option K))) (d' : G (M J)) (hd : f.RationalTupleGaugeCondition ρ d) (hd' : f.RationalTupleGaugeCondition η d')
    (l : C(PuncturedLine (cf q0 (Function.Embedding.some.trans ρ)), M J)) (x : PuncturedLine (cf q0 (Function.Embedding.some.trans ρ)))
    (hl : Rep l (fun z j => α j * z.1 + β j)) (hx : x.1 = q0 (ρ none)) (r) (hr : r ∈ ProfiniteFundamentalGroup x) (r') (hr' : r' ∈ ProfiniteFundamentalGroup x)
    (h : tr B d d (profinitePathMap (inc _) r) = profinitePathMap (inc _) r') : tr B d' d' (profinitePathMap l r) = profinitePathMap l r' := by
  obtain ⟨-, a, rfl, rfl, rfl, rfl⟩ := y0 K J ρ α β η two
  obtain ⟨φ, c, d0, δ, hφ, hc, -, ho, hδ, rfl⟩ := hd
  obtain ⟨φ', c', d0', δ', hφ', hc', -, ho', hδ', rfl⟩ := hd'
  let z : RationalTupleSpace a.ρ := ⟨(f.xs, φ f.xs), (hφ f.xs).1, fun i => (hφ f.xs).2 (some i)⟩
  have hps : IsPs a.α a.β f.xs (φ f.xs) (a.ψ z) := (a.h z).2.2.1
  obtain ⟨t, ht, ⟨T, hT, eT⟩, htw, hS⟩ := s2 f.toEl K J a z φ δ δ' l x hφ rfl f.ht.1.1
    (congrFun f.hx ()) hδ hδ' hl hx
  obtain ⟨q, hq, cq, e1q, e2q⟩ := hS r hr
  obtain ⟨q', hq', cq', e1q', e2q'⟩ := hS r' hr'
  obtain ⟨_, _, ψ', -, hY, -⟩ := ry f.toEl K J a.ρ a.α a.β a.η two
  have e' : ψ' z = a.ψ z := ps_eq (hY z).2.1 hps
  have hg := (hY z).2.2.2.1
  rw [e'] at hg
  obtain ⟨m1, m2⟩ := gr_mem f.toEl (x := φ f.xs) hq
  rw [ps_base two hφ hφ' hps] at m2
  rw [← e1q, ← e1q', tr_mv, ← ho _ m1, mul_left_inj, mul_right_inj] at h
  have h2 := gr_eq rk rv f.toEl hg htw (gr_tr e1 rq f two hφ hφ' hc hc' hps hq) hq'
    (tw_comm lib f hc ht hT eT cq) cq' h
  rw [← e2q, ← e2q', tr_mv, ← ho' _ m2, ← h2]

theorem l22_of : UniformizationLemma22 := by
  intro lib _ e1 rk y0 rv ry rq s1 s2 m B ⟨f⟩
  let s : GaugeType ℚ := fun K ρ => if h : Finite K ∧ Adm ρ then
    (haveI := h.1; Classical.choose (s1 m B f K ρ h.2).1) else 1
  have hs : ∀ (K : Type) [Finite K] (ρ : K ↪ ℚ), Adm ρ → f.RationalTupleGaugeCondition ρ (s K ρ) := by
    intro K i ρ h
    simp only [s, dif_pos (And.intro i h)]
    exact Classical.choose_spec (s1 m B f K ρ h).1
  refine ⟨s, fun K _ ρ h => ((s1 m B f K ρ h).2 _ (hs K ρ h)).1, fun K K' _ j ρ h => ?_,
    fun K J _ _ _ ρ α β η two l x hl hx r hr r' hr' h =>
      lin lib e1 rk y0 rv ry rq s2 f K J ρ α β η two _ _ (hs _ ρ two.adm.1) (hs J η two.adm.2) l x hl hx r hr r' hr' h⟩
  have : Finite K' := Finite.of_injective j j.injective
  exact ((s1 m B f K ρ h).2 _ (hs K ρ h)).2 K' j _
    (hs K' _ ⟨fun i => h.1 (j i), fun i k => h.2 (j i) (j k)⟩)

end R
end PadicSections.GrothendieckTeichmullerTheory
