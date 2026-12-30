import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedGroups.WeightsOfDouble.WeightsOfSubgroup

noncomputable section
namespace ProPGrothendieck.MarkedSurfaceGroups
open AbsoluteGrothendieck AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions Filter Topology Matrix ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.SeriesGrowthTranscendence
open ProPGrothendieck.SurfaceGroupOuterActions (bc)
open ProPGrothendieck.SurfaceGroupOuterActions.K (HasWeightsZeroOneAlong)
theorem action_inclusion_eq_conj₃ {p : ℕ} [Fact p.Prime] {Y : ClosedProPSurfaceGroup p} (Z : Ac Y) (d : Y.Q) : Z.κ (Z.j d) = MulAut.conj d := by
  ext q
  apply Z.con.2.1
  rw [(Z.inn _ q).1]
  simp
theorem wd_core (ht : SelfDualExtensionByTrivialPart) {p : ℕ} [Fact p.Prime] (M : MarkedGroupWithDouble p) {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] (κ : G →* MulAut M.Q) (φ : G →* MulAut M.Y.Q)
    (ck : Continuous fun z : G × M.Q => κ z.1 z.2) (cf : Continuous fun z : G × M.Y.Q => φ z.1 z.2) (r : G →* padicAbsGaloisGroup p) (cr : Continuous r) (ro : IsOpen (r.range : Set (padicAbsGaloisGroup p)))
    (O : OpenSubgroup M.Y.Q) (N : OpenNormalSubgroup M.Y.Q) (le : ∀ u ∈ N, u ∈ O) (H : ∀ e, NodalSurfaceGroup.ActsOnSecondHomologyBy p (tp M.Y.a) (tp M.Y.b) (φ e) (padicCyclotomicChar (r e) : ℤ_[p]ˣ))
    (h0 : ∀ e, r e = 1 → ∃ q, M.i q ∈ N ∧ M.i' q ∈ N ∧ κ e = MulAut.conj q ∧ φ e = MulAut.conj (M.i q)) (h1 : ∀ e z, φ e (M.i z) = M.i (κ e z))
    (h2 : ∀ e, ∃ s ∈ N, ∀ z, φ e (M.i' z) = s * M.i' (κ e z) * s⁻¹)
    (h3 : ∀ e (K : Subgroup M.Y.Q), K.Normal → IsClosed (K : Set M.Y.Q) → (∀ z, M.i z ∈ N → M.i' z ∈ N → M.i z ∈ K ∧ M.i' z ∈ K) → ∀ d, d⁻¹ * φ e d ∈ K)
    (W : HasWeightsZeroOneAlong p (κ ·) r Set.univ) {g : ℕ} {x : Ix g → M.Y.Q} {n : M.Y.Q → Ix g → ℚ_[p]} (hx : M.Y.IsSurfaceSystemOf O x) (h : wdCo O.toSubgroup x n) :
    (∀ e, ∀ u ∈ O, φ e u ∈ O) ∧ ∃ ρ : G →* Matrix (Ix g) (Ix g) ℚ_[p], (∀ e, ρ e = wdM x n (φ e⁻¹)) ∧ (∀ e, r e = 1 → ρ e = 1) ∧ HasHodgeTateWeightsZeroOne₂ r ρ := by
  obtain ⟨-, -, ci, ci', cs, si, -⟩ := M.dbl
  have nN : N.toSubgroup.Normal := N.isNormal'
  have tv : ∀ e d, d⁻¹ * φ e d ∈ N := fun e => h3 e N.toSubgroup nN N.toOpenSubgroup.isClosed fun _ a b => ⟨a, b⟩
  have kN : ∀ e, ∀ u ∈ N, φ e u ∈ N := fun e u hu => by simpa using mul_mem hu (tv e u)
  have kO : ∀ e, ∀ u ∈ O, φ e u ∈ O := fun e u hu => by simpa using mul_mem hu (le _ (tv e u))
  let O0 : OpenSubgroup M.Q := N.toOpenSubgroup.comap M.i ci ⊓ N.toOpenSubgroup.comap M.i' ci'
  have m0 : ∀ z, z ∈ O0 ↔ M.i z ∈ N ∧ M.i' z ∈ N := fun _ => Iff.rfl
  have k0 : ∀ e, ∀ z ∈ O0, κ e z ∈ O0 := fun e z hz => by
    obtain ⟨s, hs, e2⟩ := h2 e
    refine (m0 _).2 ⟨h1 e z ▸ kN e _ hz.1, ?_⟩
    simpa [e2, mul_assoc] using mul_mem (mul_mem (inv_mem hs) (kN e _ hz.2)) hs
  obtain ⟨g', x', n', -, h'⟩ := wd_co M.Y (O0.toSubgroup.comap M.r) (O0.isOpen.preimage cs)
  have mi : ∀ z ∈ O0, M.i z ∈ O0.toSubgroup.comap M.r := fun z hz => by
    change M.r (M.i z) ∈ O0
    rwa [si]
  obtain ⟨ρ, c, eρ, hJ⟩ := wd_up M.Y φ cf r O kO hx h H
  obtain ⟨ρ', c', eρ', hw⟩ := wd_low M.i M.r ci cs si κ ck r O0 k0 h' W
  have t : ∀ e, r e = 1 → ρ e = 1 ∧ ρ' e = 1 := fun e he => by
    obtain ⟨q, a, b, e1, e2⟩ := h0 e⁻¹ (by simp [he])
    rw [eρ, eρ', e1, e2]
    refine ⟨wd_id h fun k => additive_conj_eq₂ h.add (le _ a) (h.mem k), add_eq_of_eq_sub ?_⟩
    rw [sub_sub_cancel]
    funext k
    change n' (M.i (q * _ * q⁻¹)) = n' _
    rw [map_mul, map_mul, map_inv]
    exact additive_conj_eq₂ h'.add (mi q ⟨a, b⟩) (mi _ (h'.mem k))
  refine ⟨kO, ρ, eρ, fun e he => (t e he).1, ht p G _ _ {β : M.Q →* M.Y.Q // Continuous β ∧ (∀ z ∈ O0, β z ∈ O) ∧ ∀ e, ∃ s ∈ O, ∀ z, φ e (β z) = s * β (κ e z) * s⁻¹} r ρ ρ'
    (fun β => wdM x' n (β.1.comp M.r)) _ M.Y.odd cr ro c c' t ?_ ?_ (isUnit_det_J _ _).ne_zero hJ hw⟩
  · rintro ⟨β, cb, mb, hb⟩ e
    have w := wd_mul (ι'' := Ix g') h h' (β.comp M.r) (cb.comp cs) (fun u hu => mb _ hu) x'
    obtain ⟨s, hs, hb⟩ := hb e⁻¹
    rw [eρ, eρ', Matrix.add_mul, Matrix.sub_mul, Matrix.one_mul, w _ fun k => mi _ (k0 _ _ (h'.mem k)), w _ fun k => mi _ (h'.mem k)]
    refine (wd_mul h h (φ e⁻¹).toMonoidHom (cf.comp (.prodMk_right _)) (kO _) x' _ fun k => mb _ (h'.mem k)).trans (funext fun k => ?_)
    change n (φ e⁻¹ (β _)) = n (β (M.r (M.i _))) + (n (β _) - n (β (M.r (M.i _))))
    rw [si, si, sub_self, add_zero, hb]
    exact additive_conj_eq₂ h.add hs (mb _ (k0 _ _ (h'.mem k)))
  · intro v hv e
    have ad : ∀ a ∈ O, ∀ b ∈ O, n (a * b) ⬝ᵥ v = n a ⬝ᵥ v + n b ⬝ᵥ v := fun a ha b hb => by rw [h.add a ha b hb, add_dotProduct]
    have z1 : n 1 ⬝ᵥ v = 0 := by simpa using ad 1 (one_mem _) 1 (one_mem _)
    have cj : ∀ u ∈ N, ∀ d, d * u * d⁻¹ ∈ O := fun u hu d => le _ (nN.conj_mem u hu d)
    let K : Subgroup M.Y.Q :=
      { carrier := ⋂ d, (N : Set M.Y.Q) ∩ (fun u => n (d * u * d⁻¹) ⬝ᵥ v) ⁻¹' {0}
        one_mem' := by simp [z1]
        mul_mem' := by
          simp only [Set.mem_iInter]
          refine fun {a b} ha hb d => ⟨mul_mem (ha d).1 (hb d).1, ?_⟩
          have := ad _ (cj _ (ha d).1 d) _ (cj _ (hb d).1 d)
          rwa [conj_mul, show n (d * a * d⁻¹) ⬝ᵥ v = 0 from (ha d).2, show n (d * b * d⁻¹) ⬝ᵥ v = 0 from (hb d).2, add_zero] at this
        inv_mem' := by
          simp only [Set.mem_iInter]
          refine fun {a} ha d => ⟨inv_mem (ha d).1, ?_⟩
          have := ad _ (cj _ (ha d).1 d) _ (cj _ (inv_mem (ha d).1) d)
          rw [conj_mul, show n (d * a * d⁻¹) ⬝ᵥ v = 0 from (ha d).2, zero_add, mul_inv_cancel, mul_one, mul_inv_cancel, z1] at this
          exact this.symm }
    have mK : ∀ u, u ∈ K ↔ ∀ d, u ∈ N ∧ n (d * u * d⁻¹) ⬝ᵥ v = 0 := fun u => Set.mem_iInter
    have key : ∀ β : M.Q →* M.Y.Q, Continuous β → (∀ z ∈ O0, β z ∈ N) → (∀ e, ∃ s ∈ N, ∀ z, φ e (β z) = s * β (κ e z) * s⁻¹) → ∀ z ∈ O0, β z ∈ K := fun β cb mb hb z hz => (mK _).2 fun d => by
      refine ⟨mb z hz, ?_⟩
      have cc : Continuous ((MulAut.conj d).toMonoidHom.comp β) := (continuous_const.mul cb).mul continuous_const
      have := hv ⟨_, cc, fun z hz => cj _ (mb z hz) d, fun e => by
        obtain ⟨s, hs, hb⟩ := hb e
        refine ⟨_, cj _ (mul_mem (tv e d) hs) d, fun z => ?_⟩
        simp [hb, mul_assoc]⟩
      have q := wd_row h h' (((MulAut.conj d).toMonoidHom.comp β).comp M.r) (cc.comp cs) (fun u hu => cj _ (mb _ hu) d) (mi z hz)
      rw [MonoidHom.comp_apply, si] at q
      exact (congrArg (· ⬝ᵥ v) q).trans (by rw [← dotProduct_mulVec, this, dotProduct_zero])
    have := h3 e⁻¹ K ⟨fun u hu d => (mK _).2 fun d' => ⟨nN.conj_mem _ ((mK _).1 hu 1).1 d, by simpa [mul_assoc] using ((mK _).1 hu (d' * d)).2⟩⟩
      (isClosed_iInter fun d => ContinuousOn.preimage_isClosed_of_isClosed ((by fun_prop : Continuous fun w : Ix g → ℚ_[p] => w ⬝ᵥ v).comp_continuousOn
        (h.con.comp (by fun_prop) fun u hu => cj u hu d)) N.toOpenSubgroup.isClosed isClosed_singleton)
      fun z a b => ⟨key _ ci (fun _ q => q.1) (fun e => ⟨1, one_mem _, by simp [h1]⟩) z ⟨a, b⟩, key _ ci' (fun _ q => q.2) h2 z ⟨a, b⟩⟩
    funext k
    have q := ad _ (h.mem k) _ (le _ (tv e⁻¹ (x k)))
    have q' := ((mK _).1 (this (x k)) 1).2
    rw [one_mul, inv_one, mul_one] at q'
    rw [mul_inv_cancel_left, q', h.one, add_zero, single_one_dotProduct] at q
    rw [eρ]
    exact q
theorem wd_of (cn : DoubleOfMapProperties) (ht : SelfDualExtensionByTrivialPart) (ng : DoubleActsTriviallyOnLevelGraph) : WeightsOfDouble := by
  intro p _ M Z E _ _ _ _ _ j κ m ov
  have ng := ng p M Z E j κ m ov
  obtain ⟨cj, ij, cm, hj, -, hc, dec, -⟩ := ov
  obtain ⟨-, -, ci, -, cs, si, -⟩ := M.dbl
  have cn2 := fun e => ((cn p M).2 _ _).2 _ (hc e)
  have h1 : ∀ e z, Z.κ (m e) (M.i z) = M.i (κ e z) := fun e z => by
    obtain ⟨-, _, _, -, -, h, -⟩ := hc e
    exact (h z).1
  have pj : ∀ d z, Z.pr (Z.j d * z) = Z.pr z := fun d z => by rw [map_mul, (Z.inn 1 d).2, one_mul]
  have kj : ∀ d z u, Z.κ (Z.j d * z) u = d * Z.κ z u * d⁻¹ := fun d z u => by rw [map_mul, action_inclusion_eq_conj₃]; rfl
  refine ⟨fun z l l' hl hl' => ?_, fun A ⟨cA, jA, oA, hA⟩ => ⟨fun W O l hl => ?_, fun W O f cf => ?_⟩⟩
  · obtain ⟨d, e, rfl⟩ := dec z
    simp only [pj, kj, additive_conj_eq₂ hl.2 (Subgroup.mem_top _) (Subgroup.mem_top _), additive_conj_eq₂ hl'.2 (Subgroup.mem_top _) (Subgroup.mem_top _)]
    exact (cn2 e).1 l l' hl hl'
  · obtain ⟨N, le⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one O.isOpen O.one_mem
    obtain ⟨U, oV, hU⟩ := ng N
    let G : Subgroup E := U.toSubgroup ⊓ A.comap m
    have : CompactSpace G := isCompact_iff_compactSpace.1 (U.isClosed.inter (cA.preimage cm)).isCompact
    have : CompactSpace A := isCompact_iff_compactSpace.1 cA.isCompact
    let r : G →* padicAbsGaloisGroup p := Z.pr.comp (m.comp G.subtype)
    have cr : Continuous r := Z.con.2.2.comp (cm.comp continuous_subtype_val)
    have mA : ∀ d e, Z.j d * m e ∈ A → m e ∈ A := fun d e h => (A.mul_mem_cancel_left (jA ⟨d, rfl⟩)).1 h
    have ro : IsOpen (r.range : Set (padicAbsGaloisGroup p)) := by
      convert wd_open (Z.pr.comp A.subtype) (Z.con.2.2.comp continuous_subtype_val) (by rwa [MonoidHom.range_comp, Subgroup.range_subtype]) _ (oV.preimage continuous_subtype_val)
      ext σ
      constructor
      · rintro ⟨e, rfl⟩
        exact ⟨⟨_, e.2.2⟩, ⟨1, one_mem _, e, e.2.1, by simp⟩, rfl⟩
      · rintro ⟨⟨_, hz⟩, ⟨d, -, e, he, rfl⟩, rfl⟩
        exact ⟨⟨e, he, mA d e hz⟩, (pj d _).symm⟩
    obtain ⟨g, x, n, hx, h⟩ := wd_co M.Y O O.isOpen
    obtain ⟨kO, ρ, eρ, t, hw⟩ := wd_core ht M (κ.comp G.subtype) (Z.κ.comp (m.comp G.subtype))
      ((wd_orb j κ cj ij hj).comp (continuous_subtype_val.prodMap continuous_id))
      ((wd_orb Z.j Z.κ Z.con.1 Z.con.2.1 fun e q => (Z.inn e q).1).comp ((cm.comp continuous_subtype_val).prodMap continuous_id)) r cr ro O N le (fun e => (cn2 e).1)
      (fun e he => by
        obtain ⟨d, hd⟩ := hA _ e.2.2 he
        obtain ⟨q, rfl, hq⟩ := (cn2 e).2.2.2.1 d hd
        exact ⟨q, ((hU _ e.2.1).1 q hq).1, ((hU _ e.2.1).1 q hq).2, hq, hd⟩)
      (fun e => h1 e) (fun e => (hU _ e.2.1).2.1) (fun e => (hU _ e.2.1).2.2) (wd_sub W G fun _ q => q.2) hx h
    rw [← sub_add_cancel l (homOfRationalCoordinates n (l ∘ x))]
    refine add_mem (Submodule.mem_sup_left (((weightSpaceProperties_holds p M.Y Z A ⟨cA, jA, oA, hA⟩).2 O).2.1 0 _ fun u hu => sub_eq_zero.2 (h.gen l hl u hu))) ?_
    refine Submodule.span_le.2 ?_ (Submodule.apply_mem_span_image_of_mem_span (homOfRationalCoordinates n) (hw (l ∘ x)))
    rintro _ ⟨w, ⟨k, hk, ev⟩, rfl⟩
    suffices homOfRationalCoordinates n w ∈ Z.WeightHomSpan₂ A O k by
      obtain rfl | rfl : k = 0 ∨ k = 1 := by omega
      exacts [Submodule.mem_sup_left this, Submodule.mem_sup_right this]
    obtain ⟨T, hT, oT, T1⟩ := mem_nhds_iff.1 ev
    obtain ⟨U', hU'⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one (oV.inter ((wd_open r cr ro T oT).preimage Z.con.2.2))
      ⟨⟨1, one_mem _, 1, one_mem _, by simp⟩, 1, T1, by simp⟩
    refine Submodule.subset_span ⟨cocycle_homOfRationalCoordinates h w, U'.toOpenSubgroup, fun z hz hz' u hu => ?_⟩
    obtain ⟨⟨d, hd, e, he, rfl⟩, e', he', ee⟩ := hU' hz'
    obtain ⟨e, rfl⟩ : ∃ a : G, a.1 = e := ⟨⟨e, he, mA d e hz⟩, rfl⟩
    have ee : r e' = r e := ee.trans (pj _ _)
    have er : ρ e' = ρ e := by rw [← mul_inv_cancel_left e e', map_mul, t (e⁻¹ * e') (by rw [map_mul, ee, map_inv, inv_mul_cancel]), mul_one]
    have q : _ = w := hT he'
    rw [ee, er, eρ] at q
    have ku : Z.κ (m e) u ∈ O := kO e u hu
    rw [kj, pj, additive_conj_eq₂ (cocycle_one_iff_continuousOn_and_additive.1 (cocycle_homOfRationalCoordinates h w)).2 (le hd) ku]
    refine ⟨mul_mem (mul_mem (le hd) ku) (inv_mem (le hd)), ?_⟩
    have := h.gen _ (cocycle_one_comp (cocycle_homOfRationalCoordinates h fun i => r e • w i) (Z.κ (m e⁻¹.1)).toMonoidHom (continuous_kappa_mulAut Z _) (kO e⁻¹)) _ ku
    conv_lhs => rw [← q, map_smul]
    have e1 : (Z.κ (m e⁻¹.1)).toMonoidHom (Z.κ (m e) u) = u := by simp
    rw [Function.comp_apply, e1, wd_sL] at this
    rw [Pi.smul_apply, smul_eq_mul]
    exact congrArg (zC p (padicCyclotomicChar (r e) : ℤ_[p]ˣ) ^ k * ·) this.symm
  · obtain ⟨l, zl, el⟩ := wd_ext M.r cs O.toSubgroup (fun u => (f u).toAdd) cf fun u v => by simp
    have mi : ∀ z ∈ O, M.i z ∈ O.toSubgroup.comap M.r := fun z hz => by
      change M.r (M.i z) ∈ O
      rwa [si]
    have := W (O.comap M.r cs) l zl
    rw [Ac.WeightHomSpan₂, Ac.WeightHomSpan₂, ← Submodule.span_union] at this
    replace := Submodule.apply_mem_span_image_of_mem_span (LinearMap.funLeft ℂ_[p] ℂ_[p] fun u : O => M.i u) this
    rw [show (fun u => (f u).toAdd) = LinearMap.funLeft ℂ_[p] ℂ_[p] (fun u : O => M.i u) l from funext fun u => (el _ u (si _)).symm]
    refine Submodule.span_mono ?_ this
    rintro _ ⟨ψ, hψ, rfl⟩
    obtain ⟨k, hk, z, U, hU⟩ : ∃ k ≤ 1, NodalCurveWithGroup.IsCharacterCocyclePair (O.toSubgroup.comap M.r) 1 ψ ∧ Z.HoldsNearOne A fun e => ∀ u ∈ O.toSubgroup.comap M.r, Z.κ e u ∈ O.toSubgroup.comap M.r ∧
        ψ (Z.κ e u) = zC p (padicCyclotomicChar (Z.pr e) : ℤ_[p]ˣ) ^ k * Z.pr e • ψ u := hψ.elim (fun q => ⟨0, zero_le_one, q⟩) fun q => ⟨1, le_rfl, q⟩
    rw [cocycle_one_iff_continuousOn_and_additive] at z
    refine ⟨z.1.comp_continuous (ci.comp continuous_subtype_val) fun u => mi _ u.2, fun u v => (congrArg ψ (map_mul M.i u.1 v.1)).trans (z.2 _ (mi _ u.2) _ (mi _ v.2)), k, hk, ?_⟩
    filter_upwards [(U.isOpen.preimage cm).mem_nhds (show m 1 ∈ U by rw [map_one]; exact one_mem _)] with e he hA u v uv
    exact (congrArg ψ ((congrArg M.i uv).trans (h1 e u).symm)).trans (hU _ hA he _ (mi _ u.2)).2
end ProPGrothendieck.MarkedSurfaceGroups
