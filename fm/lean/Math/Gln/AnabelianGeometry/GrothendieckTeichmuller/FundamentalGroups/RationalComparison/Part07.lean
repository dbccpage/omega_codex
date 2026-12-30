import Gln.AnabelianGeometry.GrothendieckTeichmuller.EllipticCurves.Uniformization.Cut
noncomputable section
open Classical UpperHalfPlane Filter Topology
namespace PadicSections.GrothendieckTeichmullerTheory.R
section
variable (B : Fam) {I : Type}
theorem k_tr_mul (c x y : G (M I)) : tr B c c (x * y) = tr B c c x * tr B c c y := by
  simp only [tr, map_mul]; group
theorem k_tr_inv (c x : G (M I)) : tr B c c x⁻¹ = (tr B c c x)⁻¹ := by
  simp only [tr, map_inv]; group
theorem k_tr_one (c : G (M I)) : tr B c c 1 = 1 := by simp [tr]
theorem k_tr_left (g c x : G (M I)) : tr B (g * c) (g * c) x = g * tr B c c x * g⁻¹ := by
  simp only [tr]; group
theorem k_tr_mv (c p x : G (M I)) : tr B (mv B c p p) (mv B c p p) x = p * tr B c c (p⁻¹ * x * p) * p⁻¹ := by
  simp only [tr, mv, map_mul, map_inv]; group
theorem k_tr_mem {m : ProfiniteInt₃} (h : Sys m B) [Finite I] {a : M I} {c x : G (M I)} (hc : c ∈ ProfiniteFundamentalGroup a) (hx : x ∈ ProfiniteFundamentalGroup a) : tr B c c x ∈ ProfiniteFundamentalGroup a :=
  mul_mem (mul_mem hc (mem_Pi.2 ((h.bij I a a).mapsTo (mem_Pi.1 hx)))) (inv_mem hc)
theorem k_tr_surj {m : ProfiniteInt₃} (h : Sys m B) [Finite I] {a : M I} {c x : G (M I)} (hc : c ∈ ProfiniteFundamentalGroup a) (hx : x ∈ ProfiniteFundamentalGroup a) :
    ∃ y ∈ ProfiniteFundamentalGroup a, tr B c c y = x := by
  obtain ⟨y, hy, e⟩ := (h.bij I a a).surjOn (mem_Pi.1 (mul_mem (mul_mem (inv_mem hc) hx) hc))
  exact ⟨y, mem_Pi.2 hy, by simp only [tr, e]; group⟩
end
section
variable (e : El) {K J : Type} [Finite K] [Finite J]
theorem k_w_mul (x y : G (X K)) : e.w (x * y) = e.w x * e.w y := map_mul _ _ _
theorem k_w_inv (x : G (X K)) : e.w x⁻¹ = (e.w x)⁻¹ := map_inv _ _
theorem k_w_one : e.w (1 : G (X K)) = 1 := map_one _
theorem k_w_mem {x : X K} {r : G (X K)} (h : r ∈ ProfiniteFundamentalGroup x) : e.w r ∈ ProfiniteFundamentalGroup (e.Wm K x) := mem_Pi.2 (P.map _ (mem_Pi.1 h))
theorem k_g_mem {S T : Type} [TopologicalSpace S] [TopologicalSpace T] (a : C(S, T)) {x : S} {r : G S} (h : r ∈ ProfiniteFundamentalGroup x) :
    profinitePathMap a r ∈ ProfiniteFundamentalGroup (a x) := mem_Pi.2 (P.map _ (mem_Pi.1 h))
variable {S : Type} [TopologicalSpace S] (a : C(S, X K)) (b : C(S, X J))
theorem pr_map_mul (x y : G S) : e.pr a b (x * y) = e.pr a b x * e.pr a b y := by simp [El.pr, El.w]
theorem pr_map_inv (x : G S) : e.pr a b x⁻¹ = (e.pr a b x)⁻¹ := by simp [El.pr, El.w]
theorem continuous_pr₃ : Continuous (e.pr a b) :=
  ((profinitePathMap _).continuous.comp (profinitePathMap a).continuous).prodMk ((profinitePathMap _).continuous.comp (profinitePathMap b).continuous)
theorem k_t2_mul (B : Fam) (c x y : G (MM K) × G (MM J)) : t2 B c (x * y) = t2 B c x * t2 B c y := by
  simp [t2, k_tr_mul]
theorem k_t2_inv (B : Fam) (c x : G (MM K) × G (MM J)) : t2 B c x⁻¹ = (t2 B c x)⁻¹ := by
  simp [t2, k_tr_inv]
theorem k_t2_left (B : Fam) (g c x : G (MM K) × G (MM J)) : t2 B (g * c) x = g * t2 B c x * g⁻¹ := by
  simp [t2, k_tr_left, Prod.ext_iff]
theorem k_t2_m2 (B : Fam) (c p x : G (MM K) × G (MM J)) : t2 B (m2 B c p) x = p * t2 B c (p⁻¹ * x * p) * p⁻¹ := by
  simp [t2, m2, k_tr_mv, Prod.ext_iff]
theorem k_t2_cont (B : Fam) (x : G (MM K) × G (MM J)) : Continuous fun c => t2 B c x := by
  unfold t2 tr; fun_prop
variable {e} {x x' : X K} {y y' : X J} {Γ Γ' : Set (G (MM K) × G (MM J))}
theorem mul_mem_Nm {q q'} (h : q ∈ e.AuxiliaryPairRelation x y Γ) (h' : q' ∈ e.AuxiliaryPairRelation x y Γ) : q * q' ∈ e.AuxiliaryPairRelation x y Γ := by
  refine ⟨mul_mem h.1 h'.1, mul_mem h.2.1 h'.2.1, by simp [h.2.2.1, h'.2.2.1], fun g hg => ⟨?_, ?_⟩⟩
  · have := (h.2.2.2 _ (h'.2.2.2 g hg).1).1
    convert this using 1; group
  · have := (h'.2.2.2 _ (h.2.2.2 g hg).2).2
    convert this using 1; group
theorem inv_mem_Nm {q} (h : q ∈ e.AuxiliaryPairRelation x y Γ) : q⁻¹ ∈ e.AuxiliaryPairRelation x y Γ := by
  refine ⟨inv_mem h.1, inv_mem h.2.1, by simp [h.2.2.1], fun g hg => ⟨?_, ?_⟩⟩
  · simpa using (h.2.2.2 g hg).2
  · simpa using (h.2.2.2 g hg).1
theorem conj_mem_Nm_of_conj_mem {q p : G (MM K) × G (MM J)} (h : q ∈ e.AuxiliaryPairRelation x y Γ) (h1 : p.1 ∈ P (e.Wm K x) (e.Wm K x'))
    (h2 : p.2 ∈ P (e.Wm J y) (e.Wm J y')) (h3 : profinitePathMap (fg .inl) p.1 = profinitePathMap (fg .inl) p.2)
    (h4 : ∀ g ∈ Γ, p * g * p⁻¹ ∈ Γ') (h5 : ∀ g ∈ Γ', p⁻¹ * g * p ∈ Γ) : p * q * p⁻¹ ∈ e.AuxiliaryPairRelation x' y' Γ' := by
  refine ⟨mem_Pi.2 (P.mul (P.mul h1 (mem_Pi.1 h.1)) (P.inv h1)), mem_Pi.2 (P.mul (P.mul h2 (mem_Pi.1 h.2.1)) (P.inv h2)),
    by simp [h.2.2.1, h3], fun g hg => ⟨?_, ?_⟩⟩
  · have := h4 _ (h.2.2.2 _ (h5 g hg)).1
    convert this using 1; group
  · have := h4 _ (h.2.2.2 _ (h5 g hg)).2
    convert this using 1; group
theorem k_pre (B : Fam) (U : OpenNormalSubgroup (G (MM K) × G (MM J))) : ∃ U' : OpenNormalSubgroup (G (MM K) × G (MM J)),
    ∀ c u, u ∈ U' → t2 B c u ∈ U := by
  let β : G (MM K) × G (MM J) →* G (MM K) × G (MM J) := (B _).toMonoidHom.prodMap (B _).toMonoidHom
  have hβ : Continuous β := (B _).continuous.prodMap (B _).continuous
  refine ⟨⟨U.toOpenSubgroup.comap β hβ, Subgroup.Normal.comap U.isNormal' β⟩, fun c u hu => ?_⟩
  exact U.isNormal'.conj_mem (β u) hu c
end
theorem k_E_left {m B} (e1 : E1) (f : FixedUniformizationData m B) {K : Type} [Finite K] {x : X K} {c} (h : f.E x c) {p} (hp : p ∈ ProfiniteFundamentalGroup x) :
    f.E x (f.w p * c) := by
  have := ((e1 m B f K x).2 c h).1 x h.1 1 (P.one x) p (mem_Pi.1 hp)
  simpa [mv, k_w_one] using this
theorem isPointPushingLoop_of_forget_eq_one (l : BaseFacts) {I J : Type} [Finite I] (j : J ↪ I) (u : I) (hj : Set.range j = {u}ᶜ) {a : M I} {y} (h : y ∈ ProfiniteFundamentalGroup a)
    (h1 : profinitePathMap (fg j) y = 1) : IsPointPushingLoop a u y := by
  have : y ∈ ForgetKernel j a := ⟨h, h1⟩
  rw [((l.p3.on I a a).2 J j).2 u hj] at this
  exact this
theorem k_n1 (n1 : N1) (rz : UniformizationStatementC) (e : El) {K : Type} [Finite K] {ρ : K ↪ ℚ} {φ} (h : Adm ρ) (hφ : IsRationalMultipleMap ρ φ) (x : X Unit) :
    IsClosed (e.AuxiliaryPairRelation x (φ x) (e.pr i1 φ '' ProfiniteFundamentalGroup x)) ∧ ∀ q ∈ e.AuxiliaryPairRelation x (φ x) (e.pr i1 φ '' ProfiniteFundamentalGroup x), ∀ r ∈ ProfiniteFundamentalGroup x, q.1 = e.w r → q.2 = e.w (profinitePathMap φ r) := by
  obtain ⟨a, b, c⟩ := n1 e Unit K _ i1 φ x (fun z => (hφ z).1.symm)
  obtain ⟨z1, z2⟩ := (rz e K ρ h).2 φ x hφ
  refine ⟨a, fun q hq r hr e1 => ?_⟩
  have := c ?_ ?_ q hq _ (b ⟨r, hr, rfl⟩) (by simpa [El.pr, gmap_id_apply] using e1)
  · rw [this]; rfl
  · rintro y ⟨r, hr, e2⟩
    simp only [El.pr, gmap_id_apply, Prod.mk.injEq] at e2
    rw [← e2.2]; exact z1 r hr e2.1
  · exact fun y hy h1 h2 => z2 y hy h1 fun r hr => h2 _ ⟨r, hr, rfl⟩
theorem uniformizationLemma10_holds : UniformizationLemma10 := by
  intro l e0 e1 n1 rz m B f K _ ρ φ c h hφ h1 h2 hN
  have ht : f.E f.xs f.ct := f.ht.1
  obtain ⟨-, -, -, a4, a5⟩ := (e1 m B f Unit f.xs).2 _ ht
  have hd := a5 () c.1 h1 (isPointPushingLoop_of_forget_eq_one l .inl _ (by ext (i | i) <;> simp) (mul_mem h1.2.1 (inv_mem ht.2.1)) (a4 _ h1))
  rw [← ((e0 f.toEl Unit f.xs f.xs).2.1 f.xs).1] at hd
  obtain ⟨r0, hr0, e2⟩ := hd
  have e3 : c.1 = f.w r0 * f.ct := by rw [e2]; group
  refine ⟨r0, hr0, e3, ?_, fun r hr r' hr' e4 => ?_⟩
  · rw [← k_w_inv]; exact k_E_left e1 f h2 (inv_mem (k_g_mem φ hr0))
  · have := (k_n1 n1 rz f.toEl h hφ f.xs).2 _ (hN r hr) _ (mul_mem (mul_mem hr0 hr') (inv_mem hr0))
      (by simp only [t2, El.pr, gmap_id_apply, e3, k_tr_left, e4, k_w_mul, k_w_inv])
    simp only [t2, El.pr, map_mul, map_inv, k_w_mul, k_w_inv] at this
    rw [k_tr_left, this]; group
theorem rc_l9 : L9 := by
  intro l e0 n1 p0 wk jk jn m B f K _ ρ φ n U h hφ hn
  obtain ⟨U', hU⟩ := k_pre B U
  obtain ⟨i1', i2⟩ := (p0 f.toEl K ρ h).2.2 φ n hφ hn
  filter_upwards [jn f.toEl K ρ φ n h hφ hn, eventually_gt_atTop (2 * (3 * n) * U'.toSubgroup.index),
    eventually_gt_atTop (2 * n)] with q j1 hq hq2 hp x hx c c1 c2 p hp' r hr
  have hr1 : p⁻¹ * r * p ∈ ProfiniteFundamentalGroup x := mem_Pi.2 (P.mul (P.mul (P.inv hp') (mem_Pi.1 hr)) hp')
  have hxk : ∀ k, x.1.2 () k = 2 * n / q := fun k => by rw [hx]; fin_cases k <;> rfl
  obtain ⟨γ, y, y1, y2, hy⟩ := wk f.toEl Unit K i1 φ (3 * n) q x U' (by have := hn.1; omega) i2 i1' hp hq
    (fun k => ⟨2 * n, fun hd => by
      have := Int.le_of_dvd (by have := hn.1; omega) hd
      omega, by rw [hxk]; push_cast; rfl⟩) _ hr1
  have hN := jk m B f Unit K x (φ x) c _ (fun i k => ⟨2 * n / q, by rw [hxk]; push_cast; rfl⟩)
    (fun i k => ⟨2 / 3 + ρ i * (2 * n / q), by
      rw [(hφ x).2 i, Pi.add_apply, Pi.smul_apply, hxk]; push_cast
      fin_cases k <;> simp [v0, dg]⟩) c1 c2 (n1 f.toEl Unit K _ i1 φ x (fun z => (hφ z).1.symm)).1 (j1 hp x hx) γ y y1 y2
  have t1 : x.1.1 = f.xs.1.1 := c1.1.1.trans f.ht.1.1.symm
  refine ⟨_, conj_mem_Nm_of_conj_mem (p := f.pr i1 φ p) hN (P.map _ (P.map i1 hp')) (P.map _ (P.map φ hp')) ?_ ?_ ?_, ?_⟩
  · exact ((e0 f.toEl Unit x f.xs).1 t1 _ (P.map i1 hp')).trans
      ((e0 f.toEl K (φ x) (φ f.xs)).1 ((hφ _).1.trans (t1.trans (hφ _).1.symm)) _ (P.map φ hp')).symm
  · rintro _ ⟨s, hs, rfl⟩
    exact ⟨p * s * p⁻¹, mem_Pi.2 (P.mul (P.mul hp' (mem_Pi.1 hs)) (P.inv hp')), by rw [pr_map_mul, pr_map_mul, pr_map_inv]⟩
  · rintro _ ⟨s, hs, rfl⟩
    exact ⟨p⁻¹ * s * p, mem_Pi.2 (P.mul (P.mul (P.inv hp') (mem_Pi.1 hs)) hp'), by rw [pr_map_mul, pr_map_mul, pr_map_inv]⟩
  · have := U.isNormal'.conj_mem _ (hU c _ hy) (f.pr i1 φ p)
    rw [k_t2_mul, k_t2_inv, pr_map_mul, pr_map_mul, pr_map_inv] at this
    rw [k_t2_m2]
    have e : ∀ a b d : G (MM Unit) × G (MM K), (a * b * a⁻¹)⁻¹ * (a * d * a⁻¹) = a * (b⁻¹ * d) * a⁻¹ := fun a b d => by group
    rw [e]; exact this
end PadicSections.GrothendieckTeichmullerTheory.R
