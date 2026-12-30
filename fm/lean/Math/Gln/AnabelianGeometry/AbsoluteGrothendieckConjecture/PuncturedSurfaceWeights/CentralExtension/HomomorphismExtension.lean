import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedSurfaceWeights.CentralExtension.Defs

namespace AbsoluteGrothendieck.CuspedSurfaceGroupWeights.KX
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.ProcyclicUniformWeights.OrthogonalProcyclicFiniteness₂
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem isOpen_map_of_surjective_of_compact {Gt F : Type} [Group Gt] [TopologicalSpace Gt] [IsTopologicalGroup Gt]
    [CompactSpace Gt] [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [T2Space F]
    (π : Gt →* F) (hc : Continuous π) (hs : Function.Surjective π) {U : Subgroup Gt}
    (hU : IsOpen (U : Set Gt)) : IsOpen ((U.map π : Subgroup F) : Set F) := by
  have hq := Topology.IsQuotientMap.of_surjective_continuous hs hc
  rw [← hq.isOpen_preimage]
  show IsOpen (((U.map π).comap π : Subgroup Gt) : Set Gt)
  exact Subgroup.isOpen_mono (Subgroup.le_comap_map π U) hU

theorem vertexPreimageHomsExtend_holds : vertexPreimageHomsExtend p := by
  intro F Gt _ _ _ _ _ _ _ _ _ _ _ _ π hπc hπs k c V _ _ _ _ _ o t hT Ω r hcov huniq h hh hcomp
  obtain ⟨-, -, heo, het, hVcov, hker, hsurj⟩ := hT
  choose U θ hUo hUn hθG hθL hθR using fun ω => exists_function_extending_hom_open_invariant p (hh ω)
  choose ωf xf0 hxf0 using hcov
  obtain ⟨lift, hlift⟩ : ∃ lift : F → Gt, ∀ y, π (lift y) = y :=
    ⟨fun y => (hπs y).choose, fun y => (hπs y).choose_spec⟩
  let xf : V → Gt := fun w => lift (xf0 w)
  have hxf : ∀ w, π (xf w) • r (ωf w) = w := fun w => by
    show π (lift (xf0 w)) • r (ωf w) = w
    rw [hlift]; exact hxf0 w
  have hE : ∀ e : procyclicCosetSpace c, π (lift (Quotient.out e.2)) • baseEdge c e.1 = e := by
    rintro ⟨i, Q⟩
    show π (lift (Quotient.out Q)) • baseEdge c i = ⟨i, Q⟩
    rw [hlift, baseEdge, Sigma.smul_mk, MulAction.Quotient.smul_mk, smul_eq_mul, mul_one,
      QuotientGroup.out_eq']
  have hfin : ∀ w : V, ∃ s : Fin k ⊕ Fin k, ∃ x : F,
      x • Sum.elim (fun i => o (baseEdge c i)) (fun i => t (baseEdge c i)) s = w := by
    intro w
    rcases hVcov w with ⟨e, rfl⟩ | ⟨e, rfl⟩
    · exact ⟨Sum.inl e.1, π (lift (Quotient.out e.2)), by rw [Sum.elim_inl, ← heo, hE]⟩
    · exact ⟨Sum.inr e.1, π (lift (Quotient.out e.2)), by rw [Sum.elim_inr, ← het, hE]⟩
  have hω : ∀ w ω (x : Gt), π x • r ω = w → ω = ωf w := by
    intro w ω x hx
    apply huniq ω (ωf w) ((π (xf w))⁻¹ * π x)
    rw [mul_smul, hx, inv_smul_eq_iff, hxf w]
  have hst : ∀ w ω (x : Gt), π x • r ω = w →
      (xf w)⁻¹ * x ∈ (MulAction.stabilizer F (r ω)).comap π := by
    intro w ω x hx
    obtain rfl := hω w ω x hx
    rw [Subgroup.mem_comap, MulAction.mem_stabilizer_iff, map_mul, map_inv, mul_smul, hx,
      inv_smul_eq_iff, hxf w]
  let Z : Gt → V → ZMod p := fun g w => θ (ωf w) (xf w) - θ (ωf w) (g⁻¹ * xf w)
  have hZ : ∀ g w ω (x : Gt), π x • r ω = w → Z g w = θ ω x - θ ω (g⁻¹ * x) := by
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
  have hZc : ∀ g g' w, Z (g * g') w = Z g w + Z g' ((π g)⁻¹ • w) := by
    intro g g' w
    rw [hZ g' ((π g)⁻¹ • w) (ωf w) (g⁻¹ * xf w) (by rw [map_mul, map_inv, mul_smul, hxf w])]
    show θ (ωf w) (xf w) - θ (ωf w) ((g * g')⁻¹ * xf w) =
      θ (ωf w) (xf w) - θ (ωf w) (g⁻¹ * xf w) +
        (θ (ωf w) (g⁻¹ * xf w) - θ (ωf w) (g'⁻¹ * (g⁻¹ * xf w)))
    rw [show (g * g')⁻¹ * xf w = g'⁻¹ * (g⁻¹ * xf w) by group]
    ring
  have hZfix : ∀ g w, π g • w = w → Z g w = h (ωf w) ((xf w)⁻¹ * g * xf w) := by
    intro g w hg
    have hs : (xf w)⁻¹ * g * xf w ∈ (MulAction.stabilizer F (r (ωf w))).comap π := by
      rw [Subgroup.mem_comap, MulAction.mem_stabilizer_iff, map_mul, map_mul, map_inv, mul_smul,
        mul_smul, hxf w, hg, inv_smul_eq_iff, hxf w]
    have hs' : (xf w)⁻¹ * g⁻¹ * xf w ∈ (MulAction.stabilizer F (r (ωf w))).comap π := by
      have e : ((xf w)⁻¹ * g * xf w)⁻¹ = (xf w)⁻¹ * g⁻¹ * xf w := by group
      rw [← e]
      exact inv_mem hs
    have e : θ (ωf w) (g⁻¹ * xf w) = θ (ωf w) (xf w) + h (ωf w) ((xf w)⁻¹ * g⁻¹ * xf w) := by
      rw [← hθG _ _ _ hs']; congr 1; group
    have e' : h (ωf w) ((xf w)⁻¹ * g⁻¹ * xf w) = - h (ωf w) ((xf w)⁻¹ * g * xf w) := by
      rw [← homP_map_inv p (hh _) hs]; congr 1; group
    show θ (ωf w) (xf w) - θ (ωf w) (g⁻¹ * xf w) = _
    rw [e, e']; ring
  have hZst : ∀ ω, ∀ y ∈ (MulAction.stabilizer F (r ω)).comap π, Z y (r ω) = h ω y := by
    intro ω y hy
    have e := hθG ω 1 y⁻¹ (inv_mem hy)
    rw [one_mul] at e
    rw [hZ y (r ω) ω 1 (by rw [map_one, one_smul]), mul_one, e, homP_map_inv p (hh ω) hy]
    ring
  have hZw : ∀ g, IsLocallyConstant (Z g) := by
    intro g
    refine isLocallyConstant_of_locally_invariant p (Sum.elim (fun i => o (baseEdge c i)) (fun i => t (baseEdge c i))) hfin
      (Z g) fun w => ⟨(U (ωf w)).map π, isOpen_map_of_surjective_of_compact π hπc hπs (hUo _), fun u hu => ?_⟩
    obtain ⟨u0, hu0, rfl⟩ := Subgroup.mem_map.mp hu
    show Z g (π u0 • w) = θ (ωf w) (xf w) - θ (ωf w) (g⁻¹ * xf w)
    rw [hZ g (π u0 • w) (ωf w) (u0 * xf w) (by rw [map_mul, mul_smul, hxf w]), hθL _ _ _ hu0]
    have e : g⁻¹ * (u0 * xf w) = (g⁻¹ * u0 * g⁻¹⁻¹) * (g⁻¹ * xf w) := by group
    rw [e, hθL _ _ _ ((hUn (ωf w)).conj_mem u0 hu0 g⁻¹)]
  have hZg : ∀ w, IsLocallyConstant (fun g => Z g w) := by
    intro w
    have h1 : IsLocallyConstant (θ (ωf w)) := isLocallyConstant_of_right_invariant_open p (hUo _) (hθR _)
    exact (IsLocallyConstant.const (θ (ωf w) (xf w))).sub
      (h1.comp_continuous (continuous_inv.mul continuous_const))
  let D : Gt → procyclicCosetSpace c → ZMod p := fun g e => Z g (t e) - Z g (o e)
  have hDc : ∀ g g' e, D (g * g') e = D g e + D g' ((π g)⁻¹ • e) := by
    intro g g' e
    show Z (g * g') (t e) - Z (g * g') (o e) =
      Z g (t e) - Z g (o e) + (Z g' (t ((π g)⁻¹ • e)) - Z g' (o ((π g)⁻¹ • e)))
    rw [hZc, hZc, het, heo]; ring
  have hD1 : ∀ e, D 1 e = 0 := fun e => by
    show Z 1 _ - Z 1 _ = 0
    rw [hZ1, hZ1, sub_self]
  have hDg : ∀ e, IsLocallyConstant (fun g => D g e) := fun e => (hZg _).sub (hZg _)
  have hDe : ∀ i, ∀ y ∈ (Cyc (c i)).comap π, D y (baseEdge c i) = 0 := by
    intro i y hy
    have hfix : π y • baseEdge c i = baseEdge c i := smul_baseEdge_of_mem_cyc c i (π y) hy
    show Z y (t (baseEdge c i)) - Z y (o (baseEdge c i)) = 0
    rw [hZfix _ _ (by rw [← het, hfix]), hZfix _ _ (by rw [← heo, hfix]),
      hcomp i _ _ _ _ (hxf _) (hxf _) y hy, sub_self]
  have hstE : ∀ i (y : F), y • baseEdge c i = baseEdge c i → y ∈ Cyc (c i) := by
    intro i y hy
    rw [baseEdge, Sigma.smul_mk] at hy
    have e := sigma_mk_injective hy
    rw [MulAction.Quotient.smul_mk, smul_eq_mul, mul_one, QuotientGroup.eq, mul_one, inv_mem_iff] at e
    exact e
  let q : procyclicCosetSpace c → ZMod p := fun e => D (lift (Quotient.out e.2)) e
  have hq : ∀ (e : procyclicCosetSpace c) (x : Gt), π x • baseEdge c e.1 = e → q e = D x e := by
    intro e x hx
    have hy : π (x⁻¹ * lift (Quotient.out e.2)) ∈ Cyc (c e.1) := by
      apply hstE
      rw [map_mul, map_inv, mul_smul, hE e, inv_smul_eq_iff, hx]
    have hxe : (π x)⁻¹ • e = baseEdge c e.1 := by rw [inv_smul_eq_iff, hx]
    show D (lift (Quotient.out e.2)) e = D x e
    have e1 : lift (Quotient.out e.2) = x * (x⁻¹ * lift (Quotient.out e.2)) := by group
    rw [e1, hDc, hxe, hDe _ _ hy, add_zero]
  have hqc : ∀ g e, D g e = q e - q ((π g)⁻¹ • e) := by
    intro g e
    have h1 := hq e (lift (Quotient.out e.2)) (hE e)
    have h2 := hq ((π g)⁻¹ • e) (g⁻¹ * lift (Quotient.out e.2)) (by
      show π (g⁻¹ * lift (Quotient.out e.2)) • baseEdge c e.1 = (π g)⁻¹ • e
      rw [map_mul, map_inv, mul_smul, hE e])
    have h3 := hDc g (g⁻¹ * lift (Quotient.out e.2)) e
    rw [mul_inv_cancel_left] at h3
    rw [h1, h2, h3]; ring
  have hqlc : IsLocallyConstant q := by
    rw [IsLocallyConstant.iff_isOpen_fiber]
    intro s
    rw [isOpen_sigma_iff]
    intro i
    have ht : ∀ w : V, IsLocallyConstant (fun x : Gt => Z x (π x • w)) := by
      intro w
      have e : (fun x : Gt => Z x (π x • w)) =
          fun x => θ (ωf w) (x * xf w) - θ (ωf w) (xf w) := by
        funext x
        rw [hZ x (π x • w) (ωf w) (x * xf w) (by rw [map_mul, mul_smul, hxf w]),
          inv_mul_cancel_left]
      rw [e]
      exact ((isLocallyConstant_of_right_invariant_open p (hUo _) (hθR _)).comp_continuous
        (continuous_id.mul continuous_const)).sub (IsLocallyConstant.const _)
    have hlc : IsLocallyConstant (fun x : Gt => D x (π x • baseEdge c i)) := by
      have e : (fun x : Gt => D x (π x • baseEdge c i)) =
          fun x => Z x (π x • t (baseEdge c i)) - Z x (π x • o (baseEdge c i)) := by
        funext x
        show Z x (t _) - Z x (o _) = _
        rw [het, heo]
      rw [e]
      exact (ht _).sub (ht _)
    have hxe : ∀ x : Gt, π x • baseEdge c i = (⟨i, ((π x : F) : F ⧸ Cyc (c i))⟩ : procyclicCosetSpace c) := by
      intro x
      rw [baseEdge, Sigma.smul_mk, MulAction.Quotient.smul_mk, smul_eq_mul, mul_one]
    have hQ : Topology.IsQuotientMap (fun x : Gt => ((π x : F) : F ⧸ Cyc (c i))) :=
      (QuotientGroup.isQuotientMap_mk _).comp
        (Topology.IsQuotientMap.of_surjective_continuous hπs hπc)
    have hpre : (fun x : Gt => ((π x : F) : F ⧸ Cyc (c i))) ⁻¹'
        (@Sigma.mk (Fin k) (fun j => F ⧸ Cyc (c j)) i ⁻¹' (q ⁻¹' {s})) =
        {x | D x (π x • baseEdge c i) = s} := by
      ext x
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_ofPred_eq]
      rw [hq ⟨i, ((π x : F) : F ⧸ Cyc (c i))⟩ x (hxe x), ← hxe x]
    rw [← hQ.isOpen_preimage, hpre]
    exact hlc.isOpen_fiber s
  obtain ⟨f, hf⟩ := hsurj ⟨q, hqlc⟩
  have hf' : ∀ e, f (t e) - f (o e) = q e := hf
  let Z' : Gt → V → ZMod p := fun g w => Z g w - (f w - f ((π g)⁻¹ • w))
  have hZ'lc : ∀ g, IsLocallyConstant (Z' g) := fun g =>
    (hZw g).sub (f.isLocallyConstant.sub
      (f.isLocallyConstant.comp_continuous (continuous_const_smul (π g)⁻¹)))
  have hZ'c : ∀ g g' w, Z' (g * g') w = Z' g w + Z' g' ((π g)⁻¹ • w) := by
    intro g g' w
    show Z (g * g') w - (f w - f ((π (g * g'))⁻¹ • w)) = Z g w - (f w - f ((π g)⁻¹ • w)) +
      (Z g' ((π g)⁻¹ • w) - (f ((π g)⁻¹ • w) - f ((π g')⁻¹ • (π g)⁻¹ • w)))
    rw [hZc, map_mul, mul_inv_rev, mul_smul]
    ring
  have hZ'const : ∀ g w w', Z' g w = Z' g w' := by
    intro g w w'
    obtain ⟨s, hs⟩ := hker ⟨Z' g, hZ'lc g⟩ (fun e => by
      show Z g (t e) - (f (t e) - f ((π g)⁻¹ • t e)) = Z g (o e) - (f (o e) - f ((π g)⁻¹ • o e))
      have h1 := hqc g e
      have h0 : D g e = Z g (t e) - Z g (o e) := rfl
      rw [h0] at h1
      have h2 := hf' e
      have h3 := hf' ((π g)⁻¹ • e)
      rw [het, heo] at h3
      linear_combination h1 - h2 + h3)
    exact (hs w).trans (hs w').symm
  rcases isEmpty_or_nonempty V with hV | ⟨⟨w0⟩⟩
  · exact ⟨fun _ => 0, IsLocallyConstant.const 0, fun x y => by simp,
      fun ω => (hV.false (r ω)).elim⟩
  · refine ⟨fun g => Z' g w0, ?_, fun x y => ?_, fun ω y hy => ?_⟩
    · exact (hZg w0).sub ((IsLocallyConstant.const (f w0)).sub
        (f.isLocallyConstant.comp_continuous (hπc.inv.smul continuous_const)))
    · show Z' (x * y) w0 = Z' x w0 + Z' y w0
      rw [hZ'c, hZ'const y ((π x)⁻¹ • w0) w0]
    · have hy' : π y • r ω = r ω := hy
      show Z' y w0 = h ω y
      rw [hZ'const y w0 (r ω)]
      show Z y (r ω) - (f (r ω) - f ((π y)⁻¹ • r ω)) = h ω y
      rw [inv_smul_eq_iff.mpr hy'.symm, sub_self, sub_zero, hZst ω y hy]
end
end AbsoluteGrothendieck.CuspedSurfaceGroupWeights.KX
