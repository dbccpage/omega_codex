import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part11.Complements.Basic
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part11.Lemmas.Part13
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part11.Lemmas.Part05

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.T1.K.M
open Filter Topology Function AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal Multiplicative
open ProPGrothendieck.MeasureValuedCocycles (Pf cy)
open AbsoluteGrothendieck.ProcyclicUniformWeights (Cyc MaxCyc)
attribute [local instance] normal_sInf_pcS
theorem lc_of (na : CurveAtPlace) (wh : FinitelyGeneratedGroupWeights) : LC := by
  intro p _ g K κ P E _ _ _ _ _ _ _ _ _ _ _ j π a b p2 x g2 pre ab o mt ι N k hN hk
  have gen := fun V c (m : ∀ i, Sum.elim a b i ∈ V) => k_gen pre V c (fun i => m (.inl i)) (fun i => m (.inr i)) (·.elim0)
  have W := wh p K κ P E _ j π _ p2 x gen ab ι N k hN hk
  obtain ⟨Q, E', _, _, _, _, _, _, r, φ, jq, πq, up, φc, φs, fj, fp, x', pr, sf, -⟩ := exists_proP_quotient_extension₂ (p := p) x g2 pre
  have rc : Continuous r := up.1.comp (continuous_id.subtype_mk fun _ => trivial)
  have rs : Surjective r := fun y => (up.2.1 y).elim fun u w => ⟨u, w⟩
  have rk : ∀ y, r y = 1 ↔ y ∈ sInf (pcS p P) := fun y => (up.2.2 ⟨y, trivial⟩).trans ((proP_quotient_universal.2.2 ⟨y, trivial⟩).symm.trans (QuotientGroup.eq_one_iff y))
  obtain ⟨κa, k1, -⟩ := k_act x
  let S : CuspidalExtension.ProPSurfaceGroup p g 0 Q :=
    { a := r ∘ a
      b := r ∘ b
      c := fun i => i.elim0
      pro := pr
      one := by
        rw [CuspidalExtension.rel, List.ofFn_zero, List.prod_nil, mul_one]
        exact sf.2.1
      univ := fun D _ _ hD u v w hr => by
        rw [CuspidalExtension.rel, List.ofFn_zero, List.prod_nil, mul_one] at hr
        obtain ⟨t, ⟨t1, t2, t3⟩, tu⟩ := sf.2.2 D hD u v hr
        exact ⟨t, ⟨t1, congrFun t2, congrFun t3, fun i => i.elim0⟩, fun t' h => tu t' ⟨h.1, funext h.2.1, funext h.2.2.1⟩⟩ }
  let X : CuspidalExtension.Mx (cy p K κ) g 0 Q E' :=
    { S := S
      j := ⟨jq, x'.1⟩
      π := ⟨πq, x'.2.2.1⟩
      inj := x'.2.1
      surj := x'.2.2.2.1
      ex := Subgroup.ext_iff.1 x'.2.2.2.2
      mark := fun e' σ hσ => ⟨fun i => i.elim0, fun l m _ _ => by
        obtain ⟨e, rfl⟩ := φs e'
        have hs : ∀ x, σ (r x) = r (κa e x) := fun x => x'.2.1 ((hσ (r x)).trans (by rw [← fj, k1, map_mul, map_mul, map_inv, fj]; rfl))
        have h := o.2 e (κa e) (k1 e) (l.toMonoidHom.comp r) (m.toMonoidHom.comp r) (l.continuous_toFun.comp rc) (m.continuous_toFun.comp rc)
        refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) (fp e ▸ h :)
        show toAdd (l (σ (r (a i)))) * toAdd (m (σ (r (b i)))) - toAdd (l (σ (r (b i)))) * toAdd (m (σ (r (a i)))) = _
        rw [hs, hs]
        rfl⟩ }
  have aq := layerCohomologyFromCurves_proP_quotient rc rs rk φc φs fj fp ab
  obtain ⟨kq, k2, -⟩ := k_act x'
  obtain ⟨N', k', cl, sub, op, ker, cj, fc⟩ := na p g 0 K κ Q E' X p2 (by omega) rfl aq (motivic_proP_quotient_of_isMotivicExtension rc rs rk φc φs fj fp x x' pr mt) ι ⟨(kq ·), k2, fun O l u => Submodule.span_mono (by
    rintro ψ ⟨a, b, m, d, e⟩
    rw [nhds_subtype_eq_comap, eventually_comap] at e
    exact ⟨a, b, m, d, e.mono fun z w o => w ⟨z, o⟩ rfl trivial⟩) (wh p K κ Q E' _ jq πq (r ∘ Sum.elim a b) p2 x' (fun V c m => rs.forall.2 (gen (V.comap r) (c.preimage rc) m)) aq ι (pairsOverEmbedding πq ι)
      (kq.comp ((MonoidHom.fst _ _).comp (Subgroup.subtype _))) rfl (fun z => k2 _) O l u)⟩
  replace fj : ∀ y, φ (j y) = X.j (r y) := fj
  replace fp : ∀ e, X.π (φ e) = π e := fp
  clear_value X
  obtain rfl : N = pairsOverEmbedding π ι := SetLike.coe_injective hN
  have := IsAlgClosure.isAlgClosed K (K := κ)
  have : CompactSpace (pairsOverEmbedding π ι) := isCompact_iff_compactSpace.1 (isClosed_pairsOverEmbedding ι x.2.2.1).isCompact
  have : CompactSpace N' := isCompact_iff_compactSpace.1 cl.isCompact
  have : CompactSpace (⊤ : Subgroup P) := isCompact_iff_compactSpace.1 isCompact_univ
  obtain ⟨-, ⟨ψ, ho, n0, ev⟩, nf⟩ := MarkedSurfaceGroups.arithmeticGroup_holds p Q N' (((MonoidHom.inl _ _).comp X.j.toMonoidHom).codRestrict _ fun d => ((ker _).2 ⟨d, rfl⟩).1) k' ((MonoidHom.snd _ _).comp N'.subtype) p2
    ((X.j.continuous.prodMk continuous_const).subtype_mk _) (fun a b e => X.inj (congrArg (·.1.1) e)) (continuous_snd.comp continuous_subtype_val) (by rw [MonoidHom.range_comp, Subgroup.range_subtype]; exact op) rfl
    (fun e q => Subtype.ext (Prod.ext (cj e q) (show 1 = e.1.2 * 1 * e.1.2⁻¹ by simp))) (fun e u => ((ker e.1).1 ⟨e.2, u⟩).imp fun d w => MulEquiv.ext fun q => X.inj ((cj e q).trans (by simp [w]))) _ fc
  let f : pairsOverEmbedding π ι →* E' × padicAbsGaloisGroup p := (φ.prodMap (.id _)).comp (Subgroup.subtype _)
  have cf : Continuous f := (φc.prodMap continuous_id).comp continuous_subtype_val
  let R : OpenSubgroup (pairsOverEmbedding π ι) := ⟨N'.comap f, Subgroup.isOpen_mono (H₁ := (N'.map (.snd _ _)).comap ((MonoidHom.snd _ _).comp (Subgroup.subtype _))) (fun z ⟨y, u, v⟩ => by
    obtain ⟨d, w⟩ := (X.ex (φ z.1.1 * y.1⁻¹)).1 (by rw [map_mul, map_inv, mul_inv_eq_one, fp]; exact AlgEquiv.ext fun c => ι.injective ((z.2 c).trans ((DFunLike.congr_fun v _).symm.trans (sub u c).symm)))
    have := mul_mem ((ker _).2 ⟨d, rfl⟩).1 u
    rwa [show (X.j (id d), 1) * y = f z from Prod.ext (eq_mul_inv_iff_mul_eq.1 w) ((one_mul _).trans v)] at this) (op.preimage (continuous_snd.comp continuous_subtype_val))⟩
  let t : R →* N' := (f.comp R.toSubgroup.subtype).codRestrict _ fun z => z.2
  have ct : Continuous t := (cf.comp continuous_subtype_val).subtype_mk _
  have st : Surjective t := fun y => (φs y.1.1).elim fun e w => ⟨⟨⟨(e, y.1.2), fun c => by rw [← sub y.2 c, ← fp, w]; rfl⟩, show (φ e, y.1.2) ∈ N' from w ▸ y.2⟩, Subtype.ext (Prod.ext w rfl)⟩
  have kk : ∀ (z : R) u, r (k z u) = k' (t z) (r u) := fun z u => X.inj (by rw [← fj, hk, map_mul, map_mul, map_inv, fj]; exact (cj (t z) _).symm)
  let i : P →* pairsOverEmbedding π ι := ((MonoidHom.inl _ _).comp j).codRestrict _ fun q y => congrArg (fun s : κ ≃ₐ[K] κ => ι (s y)) (x.2.2.2.2.ge ⟨q, rfl⟩)
  obtain c | ⟨_, c, h⟩ := MarkedSurfaceGroups.lp_holds p P (pairsOverEmbedding π ι) i k ((MonoidHom.snd _ _).comp (Subgroup.subtype _)) p2 ((x.1.prodMk continuous_const).subtype_mk _) (fun a b e => x.2.1 (congrArg (·.1.1) e)) (continuous_snd.comp continuous_subtype_val)
    (by rw [MonoidHom.range_comp, Subgroup.range_subtype]; exact isOpen_snd_image_pairsOverEmbedding ι x.2.2.2.1) rfl (fun e q => Subtype.ext (Prod.ext (hk e q) (show 1 = e.1.2 * 1 * e.1.2⁻¹ by simp)))
    (fun z u => (x.2.2.2.2.le (AlgEquiv.ext fun y => ι.injective ((z.2 y).trans (DFunLike.congr_fun u _)) : π z.1.1 = 1)).imp fun d w => MulEquiv.ext fun q => x.2.1 ((hk z q).trans (by simp [w])))
    g 0 a b _ ⟨by omega, pre⟩ (fun _ c => c.elim0) W fun _ => ⟨ψ ∘ r, ⟨ho.1.comp rc, fun y u => (u trivial).elim, fun u _ v _ => (congrArg ψ (map_mul r u v)).trans (ho.2.2 _ trivial _ trivial)⟩,
      fun e => n0 (funext (rs.forall.2 (congrFun e))), (MarkedSurfaceGroups.sl_up ct ev).mono (by rintro _ ⟨z, w, rfl⟩ _ u; exact (congrArg ψ (kk z u)).trans (w trivial _))⟩
  · simpa [MarkedSurfaceGroups.MarkInertiaGroups, comp_def] using c
  obtain ⟨⟨G, _, _, _, _, q, z, uq, mx, e⟩, -, U, hU⟩ := (h ⊤ _ ⟨isOpen_univ, fun _ _ _ _ => trivial⟩).2 ⟨0, 1, rfl⟩
  obtain ⟨y, rfl⟩ := uq.2.1 z
  have cm : ∀ y, (Cyc (q y)).comap q = (Cyc (r y)).comap (r.comp (Subgroup.subtype ⊤)) := fun y => by
    rw [← map_procyclic_closure uq.1, show Cyc (r y) = _ from (map_procyclic_closure up.1 y).symm, Subgroup.comap_map_eq, Subgroup.comap_map_eq, show q.ker = (r.comp (Subgroup.subtype ⊤)).ker from Subgroup.ext fun u => (uq.2.2 u).trans (up.2.2 u).symm]
  have le : ∀ y y', Cyc (q y) ≤ Cyc (q y') ↔ Cyc (r y) ≤ Cyc (r y') := fun y y' => by rw [← Subgroup.comap_le_comap_of_surjective uq.2.1, cm, cm, Subgroup.comap_le_comap_of_surjective up.2.1]
  have n1 : r y ≠ 1 := fun w => mx.1 ((uq.2.2 y).2 ((up.2.2 y).1 w))
  refine (nf (r y) ⟨n1, up.2.1.forall.2 fun y' w => (le _ _).1 (mx.2 _ ((le _ _).2 w))⟩ (by simpa [CuspGroups₄] using n1) ⟨⟨(U.toSubgroup.comap R.toSubgroup.subtype).map t, MarkedSurfaceGroups.isOpenMap_of_continuous_surjective ct st _ (U.isOpen.preimage continuous_subtype_val)⟩, ?_⟩).elim
  rintro _ ⟨z, u, rfl⟩ -
  obtain ⟨w, -, s⟩ := hU z u trivial
  rw [e, cm] at s
  obtain ⟨_, ⟨v, s1, rfl⟩, s2⟩ := s.ge ⟨y, ⟨y, Subgroup.le_topologicalClosure _ (Subgroup.mem_zpowers _), rfl⟩, rfl⟩
  refine ⟨r w, (map_procyclic_closure (t := (MulAut.conj (r w)).toMonoidHom) (show Continuous fun u => r w * u * (r w)⁻¹ by fun_prop) _).le ⟨_, s1, ?_⟩⟩
  rw [← kk, ← show w * v * w⁻¹ = k z y from s2]; simp
end ProPGrothendieck.MotivicMarkedExtensions.T1.K.M
