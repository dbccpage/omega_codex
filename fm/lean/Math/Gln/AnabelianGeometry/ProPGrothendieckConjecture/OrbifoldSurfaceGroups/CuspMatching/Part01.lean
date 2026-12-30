import Gln.AnabelianGeometry.ProPGrothendieckConjecture.OrbifoldSurfaceGroups.CuspMatching.KernelsAgree

noncomputable section
namespace ProPGrothendieck.OrbifoldSurfaceGroup
open Multiplicative ProPGrothendieck.CuspidalExtension Subgroup
open ProPGrothendieck.MeasureValuedCocycles (Pf ArithmeticCharacterCondition)
open Classical in
theorem wt_XA (lw : LocalCurveCoverLemma) (hto : OrbifoldQuotientLemma2) (eu : SurfaceMarkingGenusComparison) (fl : OrbifoldQuotientLemma1) (sh : ProPSurfaceSubgroupLemma) (td : TorsionInMarksLemma) (xq : StableCuspSetFilling) (xm : LayerCuspMatching) : LocalCurveOverLayerFilled := by
  intro p _ n B D E W _ _ _ _ _ _ _ _ _ _ χ j π m a L f O _ i B₁ _ _ _ u g k M w ⟨ob, nv, od, ol, _⟩ oO tf mi ai sO h2 Mj hu d1 d2
  obtain ⟨φ, pr, fj, b1, b2, mk⟩ := ol w
  have n0 := i.pos
  have g0 := (hto p _ n _ D _ φ a pr nv n0).1
  have td := td p _ n _ D _ φ a m pr nv n0 mk
  have mO : ∀ x, x ∈ O ↔ M.π (j x) = 1 := fun x => by
    rw [M.ex]; exact ⟨fun h => ⟨⟨x, h⟩, Mj _⟩, fun ⟨q, h⟩ => ob.1 ((Mj q).symm.trans h) ▸ q.2⟩
  have nO : O.Normal := ⟨fun x h y => by rw [mO] at h ⊢; simp [h]⟩
  let V := O.comap φ.toMonoidHom
  have oV : IsOpen (V : Set (L w).P) := oO.preimage φ.continuous
  have kV : V.map (L w).N.j.toMonoidHom = (M.π.comp (f w)).toMonoidHom.ker := Subgroup.ext fun e => ⟨by rintro ⟨q, h, rfl⟩; exact (congrArg M.π (fj q)).trans ((mO _).1 h), fun h => by
    obtain ⟨o, ho⟩ := (M.ex (f w e)).1 h
    obtain ⟨q, rfl⟩ := ((L w).N.ex e).1 (b1 e ((ob.2.2.1 _).2 ⟨_, (Mj o).symm.trans ho⟩))
    exact ⟨q, (mO _).2 (fj q ▸ h), rfl⟩⟩
  obtain ⟨l, c, q, e, cs⟩ := (sh p _ n _ (L w).N.S V g0 n0 oV).1
  obtain ⟨L', ι, i1, i2, i3, i4, i5⟩ := lw p n l (L w) ⊤ V c q e g0 n0 isOpen_univ oV le_top (by rw [kV]; exact le_normalizer_of_normal) cs
  obtain ⟨ι', j1⟩ := xa_lift (.id _) ι i1 fun x => i2.ge trivial
  replace j1 : ∀ x, ι (ι' x) = x := j1
  have j2 : ∀ x, ι' (ι x) = x := fun x => i1 (j1 _)
  obtain ⟨ψ, p1⟩ := xa_lift (ι.comp L'.N.j) (L w).N.j (L w).N.inj fun x => (i3.le ⟨x, rfl⟩).imp fun _ h => h.2
  replace p1 : ∀ x, (L w).N.j (ψ x) = ι (L'.N.j x) := p1
  have p0 : Function.Injective ψ := fun x y h => L'.N.inj (i1 (by rw [← p1, h, p1]))
  have p2 : ∀ v ∈ V, ∃ x, ψ x = v := fun v h => (i3.ge ⟨v, h, rfl⟩).imp fun x h => (L w).N.inj ((p1 x).trans h)
  have p3 : ∀ x, φ (ψ x) ∈ O := fun x => by
    obtain ⟨v, h, k⟩ := i3.le ⟨x, rfl⟩
    rwa [(L w).N.inj ((p1 x).trans k.symm)]
  have hc : ∀ b, ∃ v ∈ V, ∀ t, ψ (L'.N.S.c b (ofAdd t)) = v * q b * (L w).N.S.c (c b) (ofAdd (p ^ e b * t)) * (v * q b)⁻¹ := fun b => (i5 b).imp fun v h => ⟨h.1, fun t => by
    simpa using xa_ext (A := ψ.comp (L'.N.S.c b)) (g := 1) (h := v * q b) (by simpa [mul_assoc] using (L w).N.inj ((p1 _).trans h.2)) t⟩
  obtain ⟨as, s, s1, s2, s3⟩ := xm p _ g n k l _ D _ φ a m O M.S i c q e pr.1 td od mk nO tf ai sO h2 cs d1 d2
  let s0 := Fin.castSuccEmb.trans s
  have s4 : ∀ b, b ∈ Set.range s0 ↔ a (c b) = 0 := fun b => ⟨by rintro ⟨b, rfl⟩; exact (s3 b).1, fun h => by
    have n : c b ≠ i := fun k => ai (k ▸ h)
    obtain ⟨b, rfl⟩ := (s2 b).2 ((Function.update_of_ne n _ _).trans h)
    exact (Fin.eq_castSucc_of_ne_last (x := b) fun k => n (by rw [k, s1])).imp fun _ k => congrArg s k⟩
  have k1 := xa_ker sh g0 n0 oV cs ψ p2 hc (Function.update a i 0) (fun b => if b ∈ Set.range s then 0 else 1) fun b => by
    split_ifs with h
    · rw [(s2 b).1 h, mul_zero]
    · have h := (s2 b).not.1 h
      have n : c b ≠ i := fun k => h (by rw [k, Function.update_self])
      rw [Function.update_of_ne n] at h ⊢
      exact (mul_one ((p : ℤ_[p]) ^ e b)).symm ▸ as b h
  have k0 := xa_ker sh g0 n0 oV cs ψ p2 hc a (fun b => if b ∈ Set.range s0 then 0 else 1) fun b => by
    split_ifs with h
    · rw [(s4 b).1 h, mul_zero]
    · exact (mul_one ((p : ℤ_[p]) ^ e b)).symm ▸ as b ((s4 b).not.1 h)
  let φO : L'.P →ₜ* O := ⟨(φ.comp ψ).toMonoidHom.codRestrict O p3, (φ.comp ψ).continuous.subtype_mk _⟩
  have pO : IsCuspPowerQuotient L'.N.S φO fun b => if b ∈ Set.range s0 then 0 else 1 := ⟨fun o => by
    obtain ⟨v, h⟩ := pr.1 o
    obtain ⟨x, rfl⟩ := p2 v (show φ v ∈ O from h ▸ o.2)
    exact ⟨x, Subtype.ext h⟩, Set.ext fun x => Subtype.ext_iff.trans ((Set.ext_iff.1 pr.2 (ψ x)).trans ((k0 _).trans ⟨fun ⟨y, h, k⟩ => p0 k ▸ h, fun h => ⟨x, h, rfl⟩⟩))⟩
  have kO : ∀ b ∉ Set.range s0, φO (L'.N.S.c b (ofAdd 1)) = 1 := fun b h => pO.2.ge (_root_.subset_closure (subset_normalClosure ⟨b, by simp only [if_neg h]⟩))
  obtain ⟨T, -⟩ := fl p _ l _ O _ φO _ k s0 pO (fun b => if_pos ⟨b, rfl⟩) kO
  have tP := hto p _ n _ _ (L w).N.S (.id _) 0 ⟨Function.surjective_id, Set.ext fun x => ⟨fun h => (show x = 1 from h) ▸ _root_.subset_closure (one_mem _),
    xa_le (.id _) ⊥ isClosed_singleton (by rintro _ ⟨b, rfl⟩; exact map_one ((L w).N.S.c b)) x⟩⟩ (notVirtuallyCommutative_of_surjective φ pr.1 nv) n0
  have pe : ∀ b, (p : ℤ_[p]) ^ e b ≠ 0 := fun b => pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)
  obtain ⟨L₂, ρ, φ', r1, r2, r3, r4, r5⟩ := xq p l (k + 1) L' s (by have := (eu p _ _ k O T M.S).1; omega) fun x b hb => by
    obtain ⟨b', y, h⟩ := xa_mark L'.N x b
    refine ⟨b', fun hb' => hb ?_, y, _, h 1⟩
    obtain ⟨v, -, hv⟩ := hc b
    obtain ⟨v', -, hv'⟩ := hc b'
    obtain ⟨i', z, h1, h3⟩ := xa_same ob td fj mk (ι x * (L w).N.j (v * q b)) (c b)
    have h4 := congrArg ι (h 1)
    rw [map_mul, map_mul, map_inv, ← p1, ← p1, hv, map_mul ψ, map_mul ψ, map_inv ψ, hv', map_mul _ (_ * _) _⁻¹, map_mul _ (v * q b), map_inv] at h4
    have h5 := (L w).N.inj ((h1 (p ^ e b * 1)).symm.trans (Eq.trans (by group) h4))
    obtain rfl := (tP.2.2.2.1 i' (c b') ((ψ y * (v' * q b'))⁻¹ * z) _ (ofAdd (p ^ e b' * (L'.χ (L'.N.π x) * 1))) (show _ * _ * _ = (L w).N.S.c _ _ from by
      rw [mul_inv_rev _ z, mul_assoc _ z, ← mul_assoc _ z⁻¹, mul_assoc _ _ z⁻¹, h5]; group) fun k => pe b' (by simpa only [ofAdd_eq_one, mul_one, Units.mul_left_eq_zero] using tP.2.2.1 _ _ rfl k)).1
    rw [s2] at hb' ⊢
    rw [h3 (.inr fun k => ?_), hb']
    by_cases n : c b' = i
    · exact mi (n ▸ k)
    · rw [od, ← Function.update_of_ne n 0 a, hb'] at k
      simp at k
  have r6 : ∀ x, ρ x = 1 → ∃ y, φ' y = 1 ∧ L'.N.j y = x := fun x h => by
    obtain ⟨y, rfl⟩ := (L'.N.ex x).1 ((r4 x).2 (by rw [h, map_one]))
    exact ⟨y, L₂.N.inj (by rw [← r3, h, map_one]), rfl⟩
  have r7 : ∀ y, φ' y = 1 → φO y = 1 := fun y h => xa_le φO ⊥ isClosed_singleton (by
    rintro _ ⟨b, rfl⟩
    show φO (L'.N.S.c b _) = 1
    dsimp only
    split_ifs with h
    exacts [by simp, kO b fun ⟨b', k⟩ => h ⟨_, k⟩]) y (r2.2.le h)
  have fo : ∀ y, f w (ι (L'.N.j y)) = M.j (φO y) := fun y => by rw [← p1, fj, Mj]; rfl
  obtain ⟨f', f1⟩ := xa_desc ρ ((f w).comp ι) r1 fun x h => by
    obtain ⟨y, k, rfl⟩ := r6 x h
    exact (fo y).trans (by rw [r7 y k, map_one])
  replace f1 : ∀ x, f' (ρ x) = f w (ι x) := f1
  obtain ⟨φ₂, f2⟩ := xa_desc φ' φO r2.1 r7
  have r8 : ∀ y, (ρ.comp ι') ((L w).N.j (ψ y)) = L₂.N.j (φ' y) := fun y => by rw [p1, ← r3]; exact congrArg ρ (j2 _)
  have r9 : ∀ b, ∃ z, ∀ t, φ' z * L₂.N.S.c b (ofAdd t) * (φ' z)⁻¹ = φ' (L'.N.S.c (s b) (ofAdd t)) := fun b => by
    obtain ⟨z, h⟩ := isConj_iff.1 (r5 b)
    obtain ⟨z, rfl⟩ := r2.1 z
    exact ⟨z, fun t => by simpa using xa_ext (C := φ'.comp (L'.N.S.c (s b))) (h := 1) (s := 1) (by simpa using h) t⟩
  refine ⟨L₂, ρ.comp ι', f', φ₂, fun x => (r1 x).elim fun y h => ⟨ι y, (congrArg ρ (j2 y)).trans h⟩, fun x => (f1 _).trans (congrArg _ (j1 x)), ⟨fun x => ⟨fun h => ?_, ?_⟩, ?_, fun b0 h => ?_⟩,
    ⟨fun o => (pO.1 o).elim fun y h => ⟨_, (f2 y).trans h⟩, Set.ext (r2.1.forall.2 fun y => ⟨fun h => ?_, xa_le φ₂ ⊥ isClosed_singleton ?_ _⟩)⟩, r2.1.forall.2 fun y => by rw [← r3, f1, fo, f2],
    r1.forall.2 fun x => by rw [f1, hu, b2, i4, (r4 x).1], r1.forall.2 fun x h => ?_, fun b => ?_⟩
  · obtain ⟨y, k, e⟩ := r6 _ h
    exact ⟨_, (k1 _).2 ⟨y, r2.2.le k, rfl⟩, by rw [p1, e]; exact j1 x⟩
  · rintro ⟨_, h, rfl⟩
    obtain ⟨y, h', rfl⟩ := (k1 _).1 h
    rw [r8, show φ' y = 1 from r2.2.ge h', map_one]
  · rintro _ ⟨b, x, t, rfl⟩
    obtain ⟨x, rfl⟩ := r2.1 x
    obtain ⟨z, h⟩ := r9 b
    obtain ⟨v, -, hv⟩ := hc (s b)
    refine ⟨c (s b), ψ (x * z⁻¹) * (v * q (s b)), ofAdd (p ^ e (s b) * toAdd t), (s2 _).1 ⟨b, rfl⟩, ?_⟩
    rw [show ψ (x * z⁻¹) * _ * _ * _ = ψ (x * z⁻¹ * L'.N.S.c (s b) (ofAdd (toAdd t)) * (x * z⁻¹)⁻¹) by simp only [map_mul ψ, map_inv ψ, hv]; group, r8]
    simp only [map_mul φ', map_inv φ', ← h]
    rw [ofAdd_toAdd]
    congr 1; group
  · obtain ⟨b, ⟨rfl, v, mv, t, k⟩, -⟩ := cs.2 b0 1
    obtain ⟨b, rfl⟩ := (s2 b).2 h
    obtain ⟨v', mv', hv⟩ := hc (s b)
    obtain ⟨x, hx⟩ := p2 _ (V.mul_mem mv (V.inv_mem mv'))
    obtain ⟨z, h⟩ := r9 b
    refine ⟨ofAdd (p ^ e (s b) * 1), by simpa using pe _, b, φ' (x * z), ofAdd 1, ?_⟩
    rw [show (L w).N.S.c _ _ = ψ (x * L'.N.S.c (s b) (ofAdd 1) * x⁻¹) by
      rw [map_mul ψ, map_mul ψ, map_inv ψ, hv, hx]
      calc _ = (v * q (s b)) * (L w).N.S.c (c (s b)) (ofAdd (p ^ e (s b) * 1)) * (v * q (s b))⁻¹ := by
            rw [eq_inv_of_mul_eq_one_left k.symm, inv_inv, ← map_inv, ← map_mul, ← map_mul, inv_mul_cancel_comm]
        _ = _ := by group, r8]
    simp only [map_mul φ', map_inv φ', ← h]
    congr 1; group
  · have nK := is_normal_topologicalClosure (normalClosure (Set.range fun b => L₂.N.S.c b (ofAdd ((Pi.single (Fin.last k) 1 : _ → ℤ_[p]) b))))
    refine xa_le φ' (topologicalClosure _) (isClosed_topologicalClosure _) ?_ y (pO.2.le ((f2 y).symm.trans h))
    rintro _ ⟨b, rfl⟩
    dsimp only
    split_ifs with h
    · simp
    by_cases h' : b ∈ Set.range s
    · obtain ⟨b, rfl⟩ := h'
      obtain ⟨b, rfl⟩ | rfl := b.eq_castSucc_or_eq_last
      · exact absurd ⟨b, rfl⟩ h
      obtain ⟨z, k⟩ := r9 (Fin.last k)
      exact k 1 ▸ nK.conj_mem _ (le_topologicalClosure _ (subset_normalClosure ⟨Fin.last _, by simp⟩)) _
    · rw [show φ' _ = 1 from r2.2.ge (_root_.subset_closure (subset_normalClosure ⟨b, by simp only [if_neg h']⟩))]
      exact one_mem _
  · rintro _ ⟨b, rfl⟩
    show φ₂ (L₂.N.S.c b _) = 1
    by_cases h : b = Fin.last k
    · obtain ⟨z, k⟩ := r9 b
      have := congrArg φ₂ (k 1)
      rw [f2, kO _ (by rw [s4, h, s1]; exact ai), map_mul, map_mul, map_inv, conj_eq_one_iff] at this
      rw [← h, Pi.single_eq_same, this]
    · simp [h]
  · obtain ⟨v, k, e⟩ := kV.ge (show ι x ∈ _ from (congrArg M.π (f1 x)).symm.trans h)
    obtain ⟨y, rfl⟩ := p2 v k
    obtain rfl := i1 ((p1 y).symm.trans e)
    exact (L₂.N.ex _).2 ⟨_, (r3 y).symm⟩
  · obtain ⟨-, v, y, h⟩ := s3 b
    obtain ⟨v', mv, hv⟩ := hc (s b.castSucc)
    refine ⟨v, (isConj_iff.2 ⟨⟨φ v', mv⟩ * y, Subtype.ext ?_⟩).trans (φ₂.toMonoidHom.map_isConj (r5 _)).symm⟩
    show _ = ((φ₂ (φ' _) : O) : D)
    rw [f2]
    show φ v' * y * _ * (φ v' * y)⁻¹ = φ (ψ _)
    rw [hv, mul_one, show ∀ x, v' * q (s b.castSucc) * x * (v' * q (s b.castSucc))⁻¹ = v' * (q (s b.castSucc) * x * (q (s b.castSucc))⁻¹) * v'⁻¹ from fun x => by group, map_mul φ, map_mul φ v', h, map_inv]
    push_cast; group
end ProPGrothendieck.OrbifoldSurfaceGroup
