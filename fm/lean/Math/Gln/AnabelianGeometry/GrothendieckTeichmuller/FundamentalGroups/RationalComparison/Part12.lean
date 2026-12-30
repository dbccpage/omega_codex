import Gln.AnabelianGeometry.GrothendieckTeichmuller.FundamentalGroups.RationalComparison.Part16
noncomputable section
open Classical UpperHalfPlane Filter Topology
namespace PadicSections.GrothendieckTeichmullerTheory.R
theorem ov_mv_profinitePathMap (B : Fam) {I J : Type} (j : J ↪ I) {a b : M I} {c p c'} (h : GaugeLiesOver B j a c c') (hp : p ∈ P a b) :
    GaugeLiesOver B j b (mv B c p p) (mv B c' (profinitePathMap (fg j) p) (profinitePathMap (fg j) p)) := fun g hg => by
  rw [k_tr_mv, k_tr_mv, map_mul, map_mul, h _ (mem_Pi.2 (P.mul (P.mul (P.inv hp) (mem_Pi.1 hg)) hp))]
  simp only [map_mul, map_inv]
theorem ov_mul_left₂ (B : Fam) {I J : Type} (j : J ↪ I) {a : M I} {c c'} (h : GaugeLiesOver B j a c c') (p) :
    GaugeLiesOver B j a (p * c) (profinitePathMap (fg j) p * c') := fun g hg => by
  rw [k_tr_left, k_tr_left, map_mul, map_mul, h _ hg, map_inv]
theorem k_n2 (n1 : N1) (e : El) {K J : Type} [Finite K] [Finite J] (a : RationalFamilyMaps K J) (z : RationalTupleSpace a.ρ) : IsClosed (a.RationalFamilyAuxRelation e z) ∧
    e.FibreMapGraph _ (a.ψ z) ⊆ a.RationalFamilyAuxRelation e z ∧ ((∀ b, (1, b) ∈ e.FibreMapGraph _ (a.ψ z) → b = 1) →
    (∀ y ∈ ProfiniteFundamentalGroup (e.Wm J (a.Ψ z)), profinitePathMap (fg .inl) y = 1 → (∀ q ∈ e.FibreMapGraph _ (a.ψ z), Commute y q.2) → y = 1) →
    ∀ q ∈ a.RationalFamilyAuxRelation e z, ∀ q' ∈ a.RationalFamilyAuxRelation e z, q.1 = q'.1 → q = q') := by
  have := n1 e _ J _ (fb z.1.2 none) (a.ψ z) (fb0 _ _) fun y => y.2.1.trans ((a.h z).2.2.1 y).1.symm
  unfold RationalFamilyMaps.RationalFamilyAuxRelation
  rw [(a.h z).2.2.2]
  exact this
theorem exists_add_smul_dg_eq_dg {n q q' : ℕ} (hq : 0 < q) (hq' : 0 < q') {α β : ℚ} (ha : ∃ a : ℤ, α * n = a) (hb : ∃ a : ℤ, β * n = a) :
    ∃ c : ℤ, v0 + (α : ℝ) • dg (2 * n / q') + (β : ℝ) • dg (2 * n / q) = dg (2 * c / (3 * q * q' : ℕ)) := by
  obtain ⟨a, ha⟩ := ha
  obtain ⟨b, hb⟩ := hb
  have ha' : (α : ℝ) * n = a := by exact_mod_cast ha
  have hb' : (β : ℝ) * n = b := by exact_mod_cast hb
  refine ⟨q * q' + 3 * q * a + 3 * q' * b, ?_⟩
  have : (q : ℝ) ≠ 0 := by positivity
  have : (q' : ℝ) ≠ 0 := by positivity
  ext k
  fin_cases k <;> simp [v0, dg, ← ha', ← hb'] <;> field_simp
theorem uniformizationLemma18_holds : UniformizationLemma18 := by
  intro l c7 e0 e1 n1 y0 rt ap1 ap2 m B f K J _ _ _ a z0 φ0 hz hφ
  have hA := k_adm .some a.two.adm.1
  have hs : ∀ z, Sub .some (a.χ z) ((φ0.comp a.ω) z) := fun z => by
    rw [ContinuousMap.comp_apply, (a.h z).1, (a.h z).2.1]
    exact ⟨(hφ _).1.trans z.2.1.symm, funext fun i => ((hφ _).2 i).trans (z.2.2 i).symm⟩
  have hI : f.xs.1.1 = I := f.ht.1.1
  have hΨ : ∀ z, (a.Ψ z).1.1 = z.1.1.1.1 := fun z => by rw [(a.h z).2.2.2]; exact ((a.h z).2.2.1 _).1.trans z.2.1
  have hcl : IsClosed {w : (G (MM Unit) × G (MM K)) × G (MM (Option K)) × G (MM J) | GaugeLiesOver B (sb .some) (f.Wm _ z0.1.2) w.2.1 w.1.2} := by
    simp only [GaugeLiesOver, Set.setOf_forall]
    refine isClosed_iInter fun g => isClosed_iInter fun _ => isClosed_eq ((profinitePathMap _).continuous.comp ?_) ?_ <;> unfold tr <;> fun_prop
  obtain ⟨w, ⟨hw, ho⟩, hN⟩ := c7 _ _ (ProfiniteFundamentalGroup f.xs × f.FibreMapGraph _ (a.ψ z0)) _ (fun r w => (t2 B w.1 (f.pr i1 φ0 r.1), t2 B w.2 r.2)) _
    ((((e1 m B f Unit f.xs).1.prod (e1 m B f K (φ0 f.xs)).1).prod ((e1 m B f _ z0.1.2).1.prod (e1 m B f J (a.Ψ z0)).1)).inter_right hcl)
    (fun r => ((k_t2_cont B _).comp continuous_fst).prodMk ((k_t2_cont B _).comp continuous_snd))
    ((n1 f.toEl Unit K _ i1 φ0 f.xs fun z => (hφ z).1.symm).1.prod (k_n2 n1 f.toEl a z0).1) fun U => by
      let U1 : OpenNormalSubgroup _ := ⟨U.toOpenSubgroup.comap (MonoidHom.inl _ _) (continuous_id.prodMk continuous_const),
        Subgroup.Normal.comap U.isNormal' _⟩
      let U2 : OpenNormalSubgroup _ := ⟨U.toOpenSubgroup.comap (MonoidHom.inr _ _) (continuous_const.prodMk continuous_id),
        Subgroup.Normal.comap U.isNormal' _⟩
      obtain ⟨q, hq, -, oq, b1, b2⟩ := k_ex (((ap1 m B f K _ φ0 a.n U1 hA hφ ⟨a.den.1.1, fun i => a.den.1.2 _⟩).and
        (ap2 m B f K J a z0 U2 hz)).mono fun q h hp => And.intro (h.1 hp) (h.2 hp)) 0
      obtain ⟨q', hq', -, oq', z, hat, b2⟩ := k_ex b2 0
      have o3 : Odd (3 * q * q') := (Odd.mul (by decide) oq).mul oq'
      obtain ⟨c1, t1, -⟩ := k_T l rt f q z.1.1 oq hat.1 fun _ => ⟨a.n, by simpa using hat.2.1⟩
      obtain ⟨d1, s1, s1'⟩ := k_T l rt f _ z.1.2 o3 (z.2.1.trans hat.1) fun i => by
        cases i with
        | none => simpa [hat.2.2] using exists_add_smul_dg_eq_dg (n := a.n) hq.pos hq'.pos (α := 1) (β := 0) ⟨a.n, by simp⟩ ⟨0, by simp⟩
        | some i => simpa [z.2.2 i, hat.2.1] using exists_add_smul_dg_eq_dg (n := a.n) hq.pos hq'.pos (α := 0) ⟨0, by simp⟩ (a.den.1.2 (some i))
      obtain ⟨d2, s2, -⟩ := k_T l rt f _ (a.Ψ z) o3 ((hΨ z).trans hat.1) fun j => by
        rw [(a.h z).2.2.2, ((a.h z).2.2.1 _).2 j, hat.2.1]
        simpa [fb0, hat.2.2] using exists_add_smul_dg_eq_dg hq.pos hq'.pos (a.den.2.1.2 j) (a.den.2.2.2 j)
      have hs' : Sub .some z.1.2 (φ0 z.1.1) := by simpa [(a.h z).1, (a.h z).2.1] using hs z
      obtain ⟨c2, m2', o2⟩ := (k_push l e0 f .some hs').2 d1 s1.1.2.1
      have t2' := s1' K .some _ c2 hs' m2' o2
      haveI := (y0 K J _ _ _ _ a.two).1
      obtain ⟨p, hp⟩ : ∃ p, p ∈ P z z0 := ⟨_, cls_mem (PathConnectedSpace.somePath z z0)⟩
      have p1 : profinitePathMap a.ω p ∈ P z.1.1 f.xs := by simpa [(a.h _).1, hz] using P.map a.ω hp
      have p2 : profinitePathMap a.χ p ∈ P z.1.2 z0.1.2 := by simpa [(a.h _).2.1] using P.map a.χ hp
      refine ⟨(m2 B (c1, c2) (f.pr i1 φ0 (profinitePathMap a.ω p)), m2 B (d1, d2) (f.pr a.χ a.Ψ p)),
        ⟨⟨⟨((e1 m B f _ _).2 _ t1.1).1 _ hI _ (P.map i1 p1) _ (P.map i1 p1),
          ((e1 m B f _ _).2 _ t2'.1).1 _ ((hφ _).1.trans hI) _ (P.map φ0 p1) _ (P.map φ0 p1)⟩,
          ((e1 m B f _ _).2 _ s1.1).1 _ (z0.2.1.trans (hz ▸ hI)) _ p2 _ p2,
          ((e1 m B f _ _).2 _ s2.1).1 _ ((hΨ _).trans (hz ▸ hI)) _ (P.map a.Ψ hp) _ (P.map a.Ψ hp)⟩, ?_⟩, fun r => ?_⟩
      · have := ov_mv_profinitePathMap B _ o2 (P.map (f.Wm _) p2)
        have e := k_fg e0 f.toEl .some a.χ _ z.1.2 hs p
        rw [profinitePathMap_comp] at e
        rw [show profinitePathMap (fg (sb .some)) (profinitePathMap (f.Wm _) (profinitePathMap a.χ p)) = _ from e] at this
        exact this
      · obtain ⟨y1, n1', u1⟩ := b1 z.1.1 hat.2.1 (c1, c2) t1 t2' _ p1 r.1 r.1.2
        obtain ⟨y2, n2', u2⟩ := b2 (d1, d2) s1 s2 p hp r.2 r.2.2
        refine ⟨(y1, y2), ⟨n1', n2'⟩, ?_⟩
        have := mul_mem (show MonoidHom.inl _ _ _ ∈ U.toSubgroup from u1) (show MonoidHom.inr _ _ _ ∈ U.toSubgroup from u2)
        rw [MonoidHom.inl_apply, MonoidHom.inr_apply, Prod.mk_mul_mk, mul_one, one_mul] at this
        exact this
  exact ⟨w.1, w.2, hw.1.1, hw.1.2, hw.2.1, hw.2.2, ho, fun r hr => (hN (⟨r, hr⟩, ⟨_, 1, one_mem _, rfl⟩)).1,
    fun r hr => (hN (1, ⟨r, hr⟩)).2⟩
theorem eq_one_of_commute_and_conj_mem_Gr (ry : GraphTransport₂) (e : El) {K J : Type} [Finite K] [Finite J] (a : RationalFamilyMaps K J) :
    (∀ z, (∀ b, (1, b) ∈ e.FibreMapGraph _ (a.ψ z) → b = 1) ∧
      ∀ y ∈ ProfiniteFundamentalGroup (e.Wm J (a.Ψ z)), profinitePathMap (fg .inl) y = 1 → (∀ q ∈ e.FibreMapGraph _ (a.ψ z), Commute y q.2) → y = 1) ∧
    ∀ z z', ∀ p ∈ P z z', ∀ q ∈ e.FibreMapGraph _ (a.ψ z), e.pr a.χ a.Ψ p * q * (e.pr a.χ a.Ψ p)⁻¹ ∈ e.FibreMapGraph _ (a.ψ z') := by
  obtain ⟨χ, Ψ, ψ, -, h1, h2⟩ := ry e K J _ _ _ _ a.two
  obtain rfl : ψ = a.ψ := funext fun z => ContinuousMap.ext fun y => Subtype.ext (Prod.ext
    (((h1 z).2.1 y).1.trans ((a.h z).2.2.1 y).1.symm) (funext fun j => (((h1 z).2.1 y).2 j).trans (((a.h z).2.2.1 y).2 j).symm))
  obtain rfl : χ = a.χ := ContinuousMap.ext fun z => (h1 z).1.trans (a.h z).2.1.symm
  obtain rfl : Ψ = a.Ψ := ContinuousMap.ext fun z => (h1 z).2.2.1.trans (a.h z).2.2.2.symm
  exact ⟨fun z => (h1 z).2.2.2, h2⟩
theorem uniformizationLemma19_holds : UniformizationLemma19 := by
  intro l e0 e1 n1 p0 y0 ry rp ps fn lm m B f K J _ _ ρ α β η φ φ' c c' h2 hφ hφ' pc pc'
  obtain ⟨-, a, rfl, rfl, rfl, rfl⟩ := y0 K J ρ α β η h2
  let σ : C(X Unit, RationalTupleSpace a.ρ) := ⟨fun x => ⟨(x, φ x), (hφ x).1, fun i => (hφ x).2 _⟩,
    (continuous_id.prodMk φ.continuous).subtype_mk _⟩
  have s1 : a.χ.comp σ = φ := ContinuousMap.ext fun x => (a.h _).2.1
  have s2 : a.Ψ.comp σ = φ' := ContinuousMap.ext fun x => by
    rw [ContinuousMap.comp_apply, (a.h _).2.2.2]
    refine Subtype.ext (Prod.ext ((((a.h _).2.2.1 _).1.trans (hφ x).1).trans (hφ' x).1.symm) (funext fun j => ?_))
    rw [((a.h _).2.2.1 _).2 j, (hφ' x).2 j, h2.val j]
    show v0 + _ • ((φ x).1.2 none - v0) + _ • x.1.2 () = _
    rw [(hφ x).2 none]; push_cast; module
  have s2' : a.Ψ (σ f.xs) = φ' f.xs := congrArg (fun t : C(_, _) => t f.xs) s2
  refine ⟨a.ψ (σ f.xs), (a.h (σ f.xs)).2.2.1, ?_⟩
  cases isEmpty_or_nonempty J with
  | inl hJ =>
    have : ∀ r, profinitePathMap (a.ψ (σ f.xs)) r = 1 := gmap_eq_one_of_const _ (φ' f.xs) fun y => Subtype.ext (Prod.ext
      ((((a.h _).2.2.1 _).1.trans (hφ _).1).trans (hφ' _).1.symm) (Subsingleton.elim _ _))
    intro r _ r' _ _
    rw [this, this, k_w_one, k_tr_one]
  | inr hJ =>
  have hA := k_adm .some h2.adm.1
  obtain ⟨φ0, hφ0⟩ := (p0 f.toEl K _ hA).1
  obtain ⟨u, d, u1, u2, d1, d2, ho, hu, hd⟩ := lm m B f K J a (σ f.xs) φ0 rfl hφ0
  obtain ⟨r0, hr0, -, p0'⟩ := fn m B f K _ φ0 u hA hφ0 u1 u2 hu
  obtain ⟨k1, k2⟩ := eq_one_of_commute_and_conj_mem_Gr ry f.toEl a
  obtain ⟨-, g1, g2⟩ := k_n2 n1 f.toEl a (σ f.xs)
  replace g2 := g2 (k1 _).1 (k1 _).2
  have hs : ∀ z, Sub .some (φ z) (φ0 z) := fun z =>
    ⟨(hφ0 z).1.trans (hφ z).1.symm, funext fun i => ((hφ0 z).2 i).trans ((hφ z).2 _).symm⟩
  have hσ : ∀ r ∈ ProfiniteFundamentalGroup f.xs, f.pr φ φ' r ∈ a.RationalFamilyAuxRelation f.toEl (σ f.xs) := fun r hr => by
    have e : ∀ r, f.pr φ φ' r = f.pr a.χ a.Ψ (profinitePathMap σ r) := fun r => by simp only [El.pr, ← profinitePathMap_comp, s1, s2]
    refine ⟨k_w_mem _ (k_g_mem φ hr), s2' ▸ k_w_mem _ (k_g_mem φ' hr),
      ((e0 f.toEl _ _ _).1 rfl _ (mem_Pi.1 (k_g_mem φ hr))).trans ((e0 f.toEl _ _ _).1 rfl _ (mem_Pi.1 (k_g_mem φ' hr))).symm,
      fun g hg => ⟨e r ▸ k2 _ _ _ (mem_Pi.1 (k_g_mem σ hr)) g hg, ?_⟩⟩
    have := k2 _ _ _ (mem_Pi.1 (k_g_mem σ (inv_mem hr))) g hg
    rwa [← e, pr_map_inv, inv_inv] at this
  have E1' : f.E (φ f.xs) (f.w (profinitePathMap φ r0⁻¹) * d.1) := k_E_left e1 f d1 (k_g_mem φ (inv_mem hr0))
  have o1 := ov_mul_left₂ B _ ho (f.w (profinitePathMap φ r0⁻¹))
  rw [k_fg e0 f.toEl .some φ φ0 (φ f.xs) hs, map_inv (profinitePathMap φ0), k_w_inv] at o1
  have o2 := ps m B f _ K .some _ φ φ0 c _ h2.adm.1 hφ hφ0 pc p0'
  have hm := mem_Pi.1 p0'.1.2.1
  rw [← (k_push l e0 f .some (hs f.xs)).1] at hm
  have o3 := (l.pu m B f.sys _ _ (sb .some) _ _ _ _).2.1 _ (mem_Pi.1 E1'.2.1) _ (mem_Pi.1 pc.1.2.1) _ hm _ hm o1 o2 1 (P.one _)
  rw [map_one, k_tr_one, tr, map_one, mul_one] at o3
  obtain ⟨_, ⟨r2, hr2, rfl⟩, e2⟩ := ((e1 m B f _ _).2 _ E1').2.2.2.2 none c pc.1
    (isPointPushingLoop_of_forget_eq_one l (sb .some) _ (by ext (i | _ | i) <;> simp [sb]) (mul_mem pc.1.2.1 (inv_mem E1'.2.1)) o3)
  have m2' : f.pr (fb _ none) (a.ψ (σ f.xs)) r2 ∈ a.RationalFamilyAuxRelation f.toEl (σ f.xs) := g1 ⟨r2, hr2, rfl⟩
  obtain ⟨D, hD⟩ : ∃ D, D = f.pr (fb _ none) (a.ψ (σ f.xs)) r2 * f.pr φ φ' r0⁻¹ * d := ⟨_, rfl⟩
  have D1 : D.1 = c := by
    rw [hD, mul_assoc]; exact (eq_mul_inv_iff_mul_eq.1 e2)
  have D2 : f.E (φ' f.xs) D.2 := by
    rw [hD, mul_assoc]
    refine k_E_left e1 f (k_E_left e1 f (s2' ▸ d2) (k_g_mem φ' (inv_mem hr0))) ?_
    rw [← s2', (a.h _).2.2.2]; exact k_g_mem _ hr2
  have A : ∀ r ∈ ProfiniteFundamentalGroup (fb0 (φ f.xs) none), ∀ r' ∈ ProfiniteFundamentalGroup (fb0 (φ f.xs) none), tr B c c (f.w (profinitePathMap (fb _ _) r)) = f.w (profinitePathMap (fb _ _) r') →
      t2 B D (f.pr (fb _ none) (a.ψ (σ f.xs)) r) = f.pr (fb _ none) (a.ψ (σ f.xs)) r' := fun r hr r' hr' e => by
    refine g2 _ ?_ _ (g1 ⟨r', hr', rfl⟩) (by rw [← D1] at e; exact e)
    have n := mul_mem_Nm m2' (hσ _ (inv_mem hr0))
    rw [hD, k_t2_left]
    exact mul_mem_Nm (mul_mem_Nm n (hd _ ⟨r, hr, rfl⟩)) (inv_mem_Nm n)
  have hb := ((e1 m B f _ _).2 _ pc.1).2.2.1 none
  have B1 : ∀ g ∈ f.FibreMapGraph _ (a.ψ (σ f.xs)), t2 B D g ∈ f.FibreMapGraph _ (a.ψ (σ f.xs)) := by
    rintro _ ⟨r, hr, rfl⟩
    obtain ⟨_, ⟨r', hr', rfl⟩, e⟩ := hb.mapsTo ⟨_, ⟨r, hr, rfl⟩, rfl⟩
    exact ⟨r', hr', (A r hr r' hr' e.symm).symm⟩
  have B2 : ∀ g ∈ f.FibreMapGraph _ (a.ψ (σ f.xs)), ∃ g' ∈ f.FibreMapGraph _ (a.ψ (σ f.xs)), t2 B D g' = g := by
    rintro _ ⟨r', hr', rfl⟩
    obtain ⟨_, ⟨_, ⟨r, hr, rfl⟩, rfl⟩, e⟩ := hb.surjOn ⟨_, ⟨r', hr', rfl⟩, rfl⟩
    exact ⟨_, ⟨r, hr, rfl⟩, A r hr r' hr' e⟩
  have C : ∀ q ∈ a.RationalFamilyAuxRelation f.toEl (σ f.xs), t2 B D q ∈ a.RationalFamilyAuxRelation f.toEl (σ f.xs) := fun q hq => by
    have D2' : f.E (a.Ψ (σ f.xs)) D.2 := s2' ▸ D2
    have D1' : f.E (φ f.xs) D.1 := D1 ▸ pc.1
    refine ⟨k_tr_mem B f.sys D1'.2.1 hq.1, k_tr_mem B f.sys D2'.2.1 hq.2.1,
      (D1'.2.2.1 _ hq.1).trans (by rw [hq.2.2.1]; exact (D2'.2.2.1 _ hq.2.1).symm), fun g hg => ?_⟩
    obtain ⟨g', hg', rfl⟩ := B2 g hg
    rw [← k_t2_inv, ← k_t2_mul, ← k_t2_mul, ← k_t2_mul, ← k_t2_mul]
    exact ⟨B1 _ (hq.2.2.2 _ hg').1, B1 _ (hq.2.2.2 _ hg').2⟩
  have pD : f.SectionGaugeCondition φ' D.2 := ⟨D2, fun r hr r' hr' e => congrArg Prod.snd
    (g2 _ (C _ (hσ r hr)) _ (hσ r' hr') (by have := pc.2 r hr r' hr' e; rw [← D1] at this; exact this))⟩
  rw [(rp m B f J _ φ' h2.adm.2 hφ').unique pc' pD]
  exact fun r hr r' hr' e => congrArg Prod.snd (A r hr r' hr' e)
end PadicSections.GrothendieckTeichmullerTheory.R
