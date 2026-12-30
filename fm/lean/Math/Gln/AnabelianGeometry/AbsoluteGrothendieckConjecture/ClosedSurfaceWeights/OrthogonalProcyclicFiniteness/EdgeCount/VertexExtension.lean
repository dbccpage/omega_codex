import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceWeights.OrthogonalProcyclicFiniteness.EdgeCount.VertexExtensionStatement

namespace AbsoluteGrothendieck.ProcyclicUniformWeights.OrthogonalProcyclicFiniteness₂
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.ProcyclicUniformWeights
noncomputable section
variable (p : ℕ) [Fact p.Prime]

section hom
variable {F : Type} [Group F] [TopologicalSpace F]

theorem homP_map_one {G : Subgroup F} {h : F → ZMod p} (hh : isLocallyConstantHomZMod p G h) : h 1 = 0 := by
  have e := hh.2 1 G.one_mem 1 G.one_mem
  rw [mul_one] at e
  linear_combination -e

theorem homP_map_inv {G : Subgroup F} {h : F → ZMod p} (hh : isLocallyConstantHomZMod p G h) {y : F}
    (hy : y ∈ G) : h y⁻¹ = - h y := by
  have e := hh.2 y hy y⁻¹ (G.inv_mem hy)
  rw [mul_inv_cancel, homP_map_one p hh] at e
  linear_combination -e

theorem isLocallyConstant_of_right_invariant_open [IsTopologicalGroup F] {U : Subgroup F} (hU : IsOpen (U : Set F))
    {θ : F → ZMod p} (hθ : ∀ x, ∀ u ∈ U, θ (x * u) = θ x) : IsLocallyConstant θ := by
  rw [IsLocallyConstant.iff_exists_open]
  intro x
  refine ⟨(fun z => x⁻¹ * z) ⁻¹' (U : Set F), hU.preimage (continuous_const.mul continuous_id),
    by simp [U.one_mem], fun z hz => ?_⟩
  have e : z = x * (x⁻¹ * z) := by group
  rw [e]
  exact hθ x _ hz
end hom

section theta
variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F]
  [TotallyDisconnectedSpace F]

theorem exists_function_extending_hom_open_invariant {G : Subgroup F} {h : F → ZMod p} (hh : isLocallyConstantHomZMod p G h) :
    ∃ (U : Subgroup F) (θ : F → ZMod p), IsOpen (U : Set F) ∧ U.Normal ∧
      (∀ x, ∀ y ∈ G, θ (x * y) = θ x + h y) ∧ (∀ x, ∀ u ∈ U, θ (u * x) = θ x) ∧
      (∀ x, ∀ u ∈ U, θ (x * u) = θ x) := by
  obtain ⟨O, hO, h1O, hOG⟩ : ∃ O : Set F, IsOpen O ∧ (1 : F) ∈ O ∧
      ∀ y ∈ G, y ∈ O → h y = 0 := by
    have hop : IsOpen ((fun x : G => h x) ⁻¹' {0}) :=
      IsLocallyConstant.iff_isOpen_fiber.mp hh.1 0
    obtain ⟨O, hO, hOe⟩ := isOpen_induced_iff.mp hop
    refine ⟨O, hO, ?_, fun y hy hyO => ?_⟩
    · have h1 : (1 : G) ∈ (fun x : G => h x) ⁻¹' {0} := by
        simp [homP_map_one p hh]
      rw [← hOe] at h1
      simpa using h1
    · have h2 : (⟨y, hy⟩ : G) ∈ (Subtype.val : G → F) ⁻¹' O := hyO
      rw [hOe] at h2
      simpa using h2
  obtain ⟨U0, hU0⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one hO h1O
  let U : Subgroup F := U0.toOpenSubgroup.toSubgroup
  have hUo : IsOpen (U : Set F) := U0.toOpenSubgroup.isOpen'
  have hUn : U.Normal := U0.isNormal'
  have hUO : ∀ u ∈ U, u ∈ O := fun u hu => hU0 hu
  have hmem : ∀ x : F, ((QuotientGroup.mk x : F ⧸ (U ⊔ G)).out)⁻¹ * x ∈ U ⊔ G := by
    intro x
    obtain ⟨n, hn⟩ := QuotientGroup.mk_out_eq_mul (U ⊔ G) x
    rw [hn, mul_inv_rev, mul_assoc, inv_mul_cancel, mul_one]
    exact (U ⊔ G).inv_mem n.2
  have key : ∀ x : F, ∃ u ∈ U, ∃ z ∈ G,
      u * z = ((QuotientGroup.mk x : F ⧸ (U ⊔ G)).out)⁻¹ * x :=
    fun x => Subgroup.mem_sup_of_normal_left.mp (hmem x)
  choose uf huf zf hzf hufz using key
  have wd : ∀ x u z, u ∈ U → z ∈ G →
      u * z = ((QuotientGroup.mk x : F ⧸ (U ⊔ G)).out)⁻¹ * x → h z = h (zf x) := by
    intro x u z hu hz e
    have e2 : (uf x)⁻¹ * u = zf x * z⁻¹ := by
      calc (uf x)⁻¹ * u = (uf x)⁻¹ * (u * z) * z⁻¹ := by group
        _ = (uf x)⁻¹ * (uf x * zf x) * z⁻¹ := by rw [e, hufz x]
        _ = zf x * z⁻¹ := by group
    have hzz : zf x * z⁻¹ ∈ G := G.mul_mem (hzf x) (G.inv_mem hz)
    have h0 : h (zf x * z⁻¹) = 0 :=
      hOG _ hzz (hUO _ (e2 ▸ U.mul_mem (U.inv_mem (huf x)) hu))
    have e3 := hh.2 (zf x * z⁻¹) hzz z hz
    rw [inv_mul_cancel_right, h0, zero_add] at e3
    exact e3.symm
  have hL : ∀ x, ∀ u ∈ U, h (zf (u * x)) = h (zf x) := by
    intro x u hu
    have hq : (QuotientGroup.mk (u * x) : F ⧸ (U ⊔ G)) = QuotientGroup.mk x := by
      rw [QuotientGroup.eq]
      have e : (u * x)⁻¹ * x = x⁻¹ * u⁻¹ * x⁻¹⁻¹ := by group
      rw [e]
      exact Subgroup.mem_sup_left (hUn.conj_mem _ (U.inv_mem hu) _)
    have hc : ((QuotientGroup.mk x : F ⧸ (U ⊔ G)).out)⁻¹ * u *
        ((QuotientGroup.mk x : F ⧸ (U ⊔ G)).out) ∈ U := by
      simpa using hUn.conj_mem _ hu ((QuotientGroup.mk x : F ⧸ (U ⊔ G)).out)⁻¹
    refine (wd (u * x) _ (zf x) (U.mul_mem hc (huf x)) (hzf x) ?_).symm
    rw [hq]
    calc _ = ((QuotientGroup.mk x : F ⧸ (U ⊔ G)).out)⁻¹ * u *
          (QuotientGroup.mk x : F ⧸ (U ⊔ G)).out * (uf x * zf x) := by group
      _ = _ := by rw [hufz x]; group
  refine ⟨U, fun x => h (zf x), hUo, hUn, ?_, hL, ?_⟩
  · intro x y hy
    have hq : (QuotientGroup.mk (x * y) : F ⧸ (U ⊔ G)) = QuotientGroup.mk x := by
      rw [QuotientGroup.eq, mul_inv_rev, mul_assoc, inv_mul_cancel, mul_one]
      exact (U ⊔ G).inv_mem (Subgroup.mem_sup_right hy)
    have e := wd (x * y) (uf x) (zf x * y) (huf x) (G.mul_mem (hzf x) hy)
      (by rw [hq, ← mul_assoc, hufz x, mul_assoc])
    show h (zf (x * y)) = h (zf x) + h y
    rw [← e, hh.2 _ (hzf x) _ hy]
  · intro x u hu
    have e : x * u = (x * u * x⁻¹) * x := by group
    show h (zf (x * u)) = h (zf x)
    rw [e]
    exact hL x _ (hUn.conj_mem u hu x)
end theta

section orbit
variable {F V ι : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F]
  [TopologicalSpace V] [T2Space V] [MulAction F V] [ContinuousSMul F V] [Finite ι]

theorem isOpen_orbit_openSubgroup (v : ι → V) (hv : ∀ w, ∃ i, ∃ x : F, x • v i = w) {U : Subgroup F}
    (hU : IsOpen (U : Set F)) (w : V) : IsOpen {w' : V | ∃ u ∈ U, u • w = w'} := by
  let S : ι → Set F := fun i => {x | ∃ u ∈ U, u • w = x • v i}
  have hS : ∀ i, IsOpen (S i) := by
    intro i
    rw [isOpen_iff_forall_mem_open]
    rintro x ⟨u, hu, hux⟩
    refine ⟨(fun z => z * x⁻¹) ⁻¹' (U : Set F), fun z hz => ?_,
      hU.preimage (continuous_id.mul continuous_const), by simp [U.one_mem]⟩
    refine ⟨z * x⁻¹ * u, U.mul_mem hz hu, ?_⟩
    rw [mul_smul, hux, ← mul_smul, inv_mul_cancel_right]
  have hc : {w' : V | ∃ u ∈ U, u • w = w'}ᶜ = ⋃ i, (fun x : F => x • v i) '' (S i)ᶜ := by
    ext w'
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_image]
    constructor
    · intro hw'
      obtain ⟨i, x, hx⟩ := hv w'
      exact ⟨i, x, fun ⟨u, hu, e⟩ => hw' ⟨u, hu, e.trans hx⟩, hx⟩
    · rintro ⟨i, x, hx, rfl⟩ ⟨u, hu, e⟩
      exact hx ⟨u, hu, e⟩
  rw [← isClosed_compl_iff, hc]
  exact isClosed_iUnion_of_finite fun i =>
    ((hS i).isClosed_compl.isCompact.image (continuous_id.smul continuous_const)).isClosed

theorem isLocallyConstant_of_locally_invariant (v : ι → V) (hv : ∀ w, ∃ i, ∃ x : F, x • v i = w) (f : V → ZMod p)
    (hf : ∀ w, ∃ U : Subgroup F, IsOpen (U : Set F) ∧ ∀ u ∈ U, f (u • w) = f w) :
    IsLocallyConstant f := by
  rw [IsLocallyConstant.iff_exists_open]
  intro w
  obtain ⟨U, hU, hfU⟩ := hf w
  refine ⟨_, isOpen_orbit_openSubgroup v hv hU w, ⟨1, U.one_mem, one_smul _ _⟩, ?_⟩
  rintro w' ⟨u, hu, e⟩
  rw [← e]
  exact hfU u hu
end orbit

theorem vertexHomExtension_holds : vertexGroupHomExtension p := by
  intro F _ _ _ _ _ _ k c V _ _ _ _ _ o t hT Ω r hcov huniq h hh hcomp
  obtain ⟨-, -, heo, het, hVcov, hker, hsurj⟩ := hT
  choose U θ hUo hUn hθG hθL hθR using fun ω => exists_function_extending_hom_open_invariant p (hh ω)
  choose ωf xf hxf using hcov
  have hE : ∀ e : procyclicCosetSpace c, (Quotient.out e.2 : F) • baseEdge c e.1 = e := by
    rintro ⟨i, Q⟩
    show (Quotient.out Q : F) • baseEdge c i = ⟨i, Q⟩
    rw [baseEdge, Sigma.smul_mk, MulAction.Quotient.smul_mk, smul_eq_mul, mul_one, QuotientGroup.out_eq']
  have hfin : ∀ w : V, ∃ s : Fin k ⊕ Fin k, ∃ x : F,
      x • Sum.elim (fun i => o (baseEdge c i)) (fun i => t (baseEdge c i)) s = w := by
    intro w
    rcases hVcov w with ⟨e, rfl⟩ | ⟨e, rfl⟩
    · exact ⟨Sum.inl e.1, Quotient.out e.2, by rw [Sum.elim_inl, ← heo, hE]⟩
    · exact ⟨Sum.inr e.1, Quotient.out e.2, by rw [Sum.elim_inr, ← het, hE]⟩
  have hω : ∀ w ω (x : F), x • r ω = w → ω = ωf w := by
    intro w ω x hx
    apply huniq ω (ωf w) ((xf w)⁻¹ * x)
    rw [mul_smul, hx, inv_smul_eq_iff, hxf w]
  have hst : ∀ w ω (x : F), x • r ω = w → (xf w)⁻¹ * x ∈ MulAction.stabilizer F (r ω) := by
    intro w ω x hx
    obtain rfl := hω w ω x hx
    rw [MulAction.mem_stabilizer_iff, mul_smul, hx, inv_smul_eq_iff, hxf w]
  let Z : F → V → ZMod p := fun g w => θ (ωf w) (xf w) - θ (ωf w) (g⁻¹ * xf w)
  have hZ : ∀ g w ω (x : F), x • r ω = w → Z g w = θ ω x - θ ω (g⁻¹ * x) := by
    intro g w ω x hx
    have hy := hst w ω x hx
    obtain rfl := hω w ω x hx
    have e1 : θ (ωf w) x = θ (ωf w) (xf w) + h (ωf w) ((xf w)⁻¹ * x) := by
      rw [← hθG _ _ _ hy, mul_inv_cancel_left]
    have e2 : θ (ωf w) (g⁻¹ * x) = θ (ωf w) (g⁻¹ * xf w) + h (ωf w) ((xf w)⁻¹ * x) := by
      rw [← hθG _ _ _ hy]; congr 1; group
    show θ (ωf w) (xf w) - θ (ωf w) (g⁻¹ * xf w) = _
    rw [e1, e2]; ring
  have hZ1 : ∀ w, Z 1 w = 0 := by
    intro w
    show θ _ _ - θ _ (1⁻¹ * _) = 0
    rw [inv_one, one_mul, sub_self]
  have hZc : ∀ g g' w, Z (g * g') w = Z g w + Z g' (g⁻¹ • w) := by
    intro g g' w
    rw [hZ g' (g⁻¹ • w) (ωf w) (g⁻¹ * xf w) (by rw [mul_smul, hxf w])]
    show θ (ωf w) (xf w) - θ (ωf w) ((g * g')⁻¹ * xf w) =
      θ (ωf w) (xf w) - θ (ωf w) (g⁻¹ * xf w) +
        (θ (ωf w) (g⁻¹ * xf w) - θ (ωf w) (g'⁻¹ * (g⁻¹ * xf w)))
    rw [show (g * g')⁻¹ * xf w = g'⁻¹ * (g⁻¹ * xf w) by group]
    ring
  have hZfix : ∀ g w, g • w = w → Z g w = h (ωf w) ((xf w)⁻¹ * g * xf w) := by
    intro g w hg
    have hs : (xf w)⁻¹ * g * xf w ∈ MulAction.stabilizer F (r (ωf w)) := by
      rw [MulAction.mem_stabilizer_iff, mul_smul, mul_smul, hxf w, hg, inv_smul_eq_iff, hxf w]
    have hs' : (xf w)⁻¹ * g⁻¹ * xf w ∈ MulAction.stabilizer F (r (ωf w)) := by
      have e : ((xf w)⁻¹ * g * xf w)⁻¹ = (xf w)⁻¹ * g⁻¹ * xf w := by group
      rw [← e]
      exact inv_mem hs
    have e : θ (ωf w) (g⁻¹ * xf w) = θ (ωf w) (xf w) + h (ωf w) ((xf w)⁻¹ * g⁻¹ * xf w) := by
      rw [← hθG _ _ _ hs']; congr 1; group
    have e' : h (ωf w) ((xf w)⁻¹ * g⁻¹ * xf w) = - h (ωf w) ((xf w)⁻¹ * g * xf w) := by
      rw [← homP_map_inv p (hh _) hs]; congr 1; group
    show θ (ωf w) (xf w) - θ (ωf w) (g⁻¹ * xf w) = _
    rw [e, e']; ring
  have hZst : ∀ ω, ∀ y ∈ MulAction.stabilizer F (r ω), Z y (r ω) = h ω y := by
    intro ω y hy
    have e := hθG ω 1 y⁻¹ (inv_mem hy)
    rw [one_mul] at e
    rw [hZ y (r ω) ω 1 (one_smul _ _), mul_one, e, homP_map_inv p (hh ω) hy]
    ring
  have hZw : ∀ g, IsLocallyConstant (Z g) := by
    intro g
    refine isLocallyConstant_of_locally_invariant p (Sum.elim (fun i => o (baseEdge c i)) (fun i => t (baseEdge c i))) hfin
      (Z g) fun w => ⟨U (ωf w), hUo _, fun u hu => ?_⟩
    show Z g (u • w) = θ (ωf w) (xf w) - θ (ωf w) (g⁻¹ * xf w)
    rw [hZ g (u • w) (ωf w) (u * xf w) (by rw [mul_smul, hxf w]), hθL _ _ _ hu]
    have e : g⁻¹ * (u * xf w) = (g⁻¹ * u * g⁻¹⁻¹) * (g⁻¹ * xf w) := by group
    rw [e, hθL _ _ _ ((hUn (ωf w)).conj_mem u hu g⁻¹)]
  have hZg : ∀ w, IsLocallyConstant (fun g => Z g w) := by
    intro w
    have h1 : IsLocallyConstant (θ (ωf w)) := isLocallyConstant_of_right_invariant_open p (hUo _) (hθR _)
    exact (IsLocallyConstant.const (θ (ωf w) (xf w))).sub
      (h1.comp_continuous (continuous_inv.mul continuous_const))
  let D : F → procyclicCosetSpace c → ZMod p := fun g e => Z g (t e) - Z g (o e)
  have hDc : ∀ g g' e, D (g * g') e = D g e + D g' (g⁻¹ • e) := by
    intro g g' e
    show Z (g * g') (t e) - Z (g * g') (o e) =
      Z g (t e) - Z g (o e) + (Z g' (t (g⁻¹ • e)) - Z g' (o (g⁻¹ • e)))
    rw [hZc, hZc, het, heo]; ring
  have hD1 : ∀ e, D 1 e = 0 := fun e => by
    show Z 1 _ - Z 1 _ = 0
    rw [hZ1, hZ1, sub_self]
  have hDg : ∀ e, IsLocallyConstant (fun g => D g e) := fun e => (hZg _).sub (hZg _)
  have hDe : ∀ i, ∀ y ∈ Cyc (c i), D y (baseEdge c i) = 0 := by
    intro i
    have hfix : c i • baseEdge c i = baseEdge c i :=
      smul_baseEdge_of_mem_cyc c i (c i) (Subgroup.le_topologicalClosure _ (Subgroup.mem_zpowers _))
    have hci : D (c i) (baseEdge c i) = 0 := by
      show Z (c i) (t (baseEdge c i)) - Z (c i) (o (baseEdge c i)) = 0
      rw [hZfix _ _ (by rw [← het, hfix]), hZfix _ _ (by rw [← heo, hfix]),
        hcomp i _ _ _ _ (hxf _) (hxf _), sub_self]
    let T : Subgroup F :=
      { carrier := {y | y • baseEdge c i = baseEdge c i ∧ D y (baseEdge c i) = 0}
        mul_mem' := by
          rintro a b ⟨ha, ha'⟩ ⟨hb, hb'⟩
          refine ⟨by rw [mul_smul, hb, ha], ?_⟩
          rw [hDc, ha', inv_smul_eq_iff.mpr ha.symm, hb', add_zero]
        one_mem' := ⟨one_smul _ _, hD1 _⟩
        inv_mem' := by
          rintro a ⟨ha, ha'⟩
          have hai : a⁻¹ • baseEdge c i = baseEdge c i := inv_smul_eq_iff.mpr ha.symm
          refine ⟨hai, ?_⟩
          have e := hDc a a⁻¹ (baseEdge c i)
          rw [mul_inv_cancel, hD1, ha', hai, zero_add] at e
          exact e.symm }
    have hzp : (Subgroup.zpowers (c i) : Set F) ⊆ {y | D y (baseEdge c i) = 0} :=
      fun y hy => ((Subgroup.zpowers_le.mpr (show c i ∈ T from ⟨hfix, hci⟩)) hy).2
    intro y hy
    have hcl : IsClosed {y : F | D y (baseEdge c i) = 0} := (hDg (baseEdge c i)).isClosed_fiber 0
    rw [Cyc, ← SetLike.mem_coe, Subgroup.topologicalClosure_coe] at hy
    exact closure_minimal hzp hcl hy
  have hstE : ∀ i (y : F), y • baseEdge c i = baseEdge c i → y ∈ Cyc (c i) := by
    intro i y hy
    rw [baseEdge, Sigma.smul_mk] at hy
    have e := sigma_mk_injective hy
    rw [MulAction.Quotient.smul_mk, smul_eq_mul, mul_one, QuotientGroup.eq, mul_one, inv_mem_iff] at e
    exact e
  let q : procyclicCosetSpace c → ZMod p := fun e => D (Quotient.out e.2) e
  have hq : ∀ (e : procyclicCosetSpace c) (x : F), x • baseEdge c e.1 = e → q e = D x e := by
    intro e x hx
    have hy : x⁻¹ * Quotient.out e.2 ∈ Cyc (c e.1) := by
      apply hstE
      rw [mul_smul, hE e, inv_smul_eq_iff, hx]
    have hxe : x⁻¹ • e = baseEdge c e.1 := by rw [inv_smul_eq_iff, hx]
    show D (Quotient.out e.2) e = D x e
    have e1 : Quotient.out e.2 = x * (x⁻¹ * Quotient.out e.2) := by group
    rw [e1, hDc, hxe, hDe _ _ hy, add_zero]
  have hqc : ∀ g e, D g e = q e - q (g⁻¹ • e) := by
    intro g e
    have h1 := hq e (Quotient.out e.2) (hE e)
    have h2 := hq (g⁻¹ • e) (g⁻¹ * Quotient.out e.2) (by
      show (g⁻¹ * Quotient.out e.2) • baseEdge c e.1 = g⁻¹ • e
      rw [mul_smul, hE e])
    have h3 := hDc g (g⁻¹ * Quotient.out e.2) e
    rw [mul_inv_cancel_left] at h3
    rw [h1, h2, h3]; ring
  have hqlc : IsLocallyConstant q := by
    rw [IsLocallyConstant.iff_isOpen_fiber]
    intro s
    rw [isOpen_sigma_iff]
    intro i
    have ht : ∀ w : V, IsLocallyConstant (fun x : F => Z x (x • w)) := by
      intro w
      have e : (fun x : F => Z x (x • w)) =
          fun x => θ (ωf w) (x * xf w) - θ (ωf w) (xf w) := by
        funext x
        rw [hZ x (x • w) (ωf w) (x * xf w) (by rw [mul_smul, hxf w]), inv_mul_cancel_left]
      rw [e]
      exact ((isLocallyConstant_of_right_invariant_open p (hUo _) (hθR _)).comp_continuous
        (continuous_id.mul continuous_const)).sub (IsLocallyConstant.const _)
    have hlc : IsLocallyConstant (fun x : F => D x (x • baseEdge c i)) := by
      have e : (fun x : F => D x (x • baseEdge c i)) =
          fun x => Z x (x • t (baseEdge c i)) - Z x (x • o (baseEdge c i)) := by
        funext x
        show Z x (t _) - Z x (o _) = _
        rw [het, heo]
      rw [e]
      exact (ht _).sub (ht _)
    have hxe : ∀ x : F, x • baseEdge c i = (⟨i, (x : F ⧸ Cyc (c i))⟩ : procyclicCosetSpace c) := by
      intro x
      rw [baseEdge, Sigma.smul_mk, MulAction.Quotient.smul_mk, smul_eq_mul, mul_one]
    have hpre : (QuotientGroup.mk : F → F ⧸ Cyc (c i)) ⁻¹'
        (@Sigma.mk (Fin k) (fun j => F ⧸ Cyc (c j)) i ⁻¹' (q ⁻¹' {s})) =
        {x | D x (x • baseEdge c i) = s} := by
      ext x
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_ofPred_eq]
      rw [hq ⟨i, (x : F ⧸ Cyc (c i))⟩ x (hxe x), ← hxe x]
    rw [← (QuotientGroup.isQuotientMap_mk _).isOpen_preimage, hpre]
    exact hlc.isOpen_fiber s
  obtain ⟨f, hf⟩ := hsurj ⟨q, hqlc⟩
  have hf' : ∀ e, f (t e) - f (o e) = q e := hf
  let Z' : F → V → ZMod p := fun g w => Z g w - (f w - f (g⁻¹ • w))
  have hZ'lc : ∀ g, IsLocallyConstant (Z' g) := fun g =>
    (hZw g).sub (f.isLocallyConstant.sub
      (f.isLocallyConstant.comp_continuous (continuous_const_smul g⁻¹)))
  have hZ'c : ∀ g g' w, Z' (g * g') w = Z' g w + Z' g' (g⁻¹ • w) := by
    intro g g' w
    show Z (g * g') w - (f w - f ((g * g')⁻¹ • w)) = Z g w - (f w - f (g⁻¹ • w)) +
      (Z g' (g⁻¹ • w) - (f (g⁻¹ • w) - f (g'⁻¹ • g⁻¹ • w)))
    rw [hZc, mul_inv_rev, mul_smul]
    ring
  have hZ'const : ∀ g w w', Z' g w = Z' g w' := by
    intro g w w'
    obtain ⟨s, hs⟩ := hker ⟨Z' g, hZ'lc g⟩ (fun e => by
      show Z g (t e) - (f (t e) - f (g⁻¹ • t e)) = Z g (o e) - (f (o e) - f (g⁻¹ • o e))
      have h1 := hqc g e
      have h0 : D g e = Z g (t e) - Z g (o e) := rfl
      rw [h0] at h1
      have h2 := hf' e
      have h3 := hf' (g⁻¹ • e)
      rw [het, heo] at h3
      linear_combination h1 - h2 + h3)
    exact (hs w).trans (hs w').symm
  rcases isEmpty_or_nonempty V with hV | ⟨⟨w0⟩⟩
  · exact ⟨fun _ => 0, IsLocallyConstant.const 0, fun x y => by simp,
      fun ω => (hV.false (r ω)).elim⟩
  · refine ⟨fun g => Z' g w0, ?_, fun x y => ?_, fun ω y hy => ?_⟩
    · exact (hZg w0).sub ((IsLocallyConstant.const (f w0)).sub
        (f.isLocallyConstant.comp_continuous (continuous_inv.smul continuous_const)))
    · show Z' (x * y) w0 = Z' x w0 + Z' y w0
      rw [hZ'c, hZ'const y (x⁻¹ • w0) w0]
    · show Z' y w0 = h ω y
      rw [hZ'const y w0 (r ω)]
      show Z y (r ω) - (f (r ω) - f (y⁻¹ • r ω)) = h ω y
      rw [inv_smul_eq_iff.mpr (MulAction.mem_stabilizer_iff.mp hy).symm, sub_self, sub_zero,
        hZst ω y hy]
end
end AbsoluteGrothendieck.ProcyclicUniformWeights.OrthogonalProcyclicFiniteness₂
