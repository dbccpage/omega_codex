import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part24.SecondLemmas.Part14

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.T1.GoodReductionTowerFrames
open Filter IntermediateField ProPGrothendieck.CurveTowers ProPGrothendieck.CurveTowers.F ProPGrothendieck.CurveTowers.G Multiplicative Module
open AbsoluteGrothendieck.L0 (Qb)
open AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch (dm)
theorem o3_of (km : Z.TowerLayersStatement) (ly : LayerLevelsStatement) (tl : LayersOverTameLayer) (om : ClassesAndPairing) (rc : CurvesPositiveChar.ReductionBasicStatement) (rf : CurvesPositiveChar.ReductionExists) (hS : CurvesPositiveChar.HS) (_ : CurvesPositiveChar.RiemannRochWithForms) (rd : CurvesPositiveChar.ReductionDivisorsAndGenus) (_ : CurvesPositiveChar.DeckGroupsReduce) (op : CurvesPositiveChar.NewOrdinaryPart) (o2 : O2) : O3 := by
  intro p hp X ζ V z n k _ ρ hρ H s l le hl sD hs ns sl Y d r K re kn γ hγ ex dim T Z hT hZ
  have oH := Subgroup.isOpen_mono le V.isOpen
  have oH' := Subgroup.isOpen_mono (o3_le hs) oH
  have lp := o3_lp V n le sl ns
  have p0 : (p : ℤ_[p]) ≠ 0 := Nat.cast_ne_zero.2 hp.1.ne_zero
  obtain ⟨de, Q⟩ := o3_set km ly tl rc rf hS rd op o2 V z n hρ le hl sD hs ns sl re kn hγ ex dim
  have : CompactSpace H := isCompact_iff_compactSpace.1 (Subgroup.isClosed_of_isOpen H oH).isCompact
  have : CompactSpace (subgroupGeneratedWithElement hs) := isCompact_iff_compactSpace.1 (Subgroup.isClosed_of_isOpen _ oH').isCompact
  obtain ⟨a, b, sf⟩ : ∃ a b : Fin (H.index * (X.g - 1) + 1) → H, IsProPSurfaceGroup p a b := X.sq.2 ⟨H, oH⟩ p hp.1
  obtain ⟨a', b', sf'⟩ : ∃ a b : Fin ((subgroupGeneratedWithElement hs).index * (X.g - 1) + 1) → subgroupGeneratedWithElement hs, IsProPSurfaceGroup p a b := X.sq.2 ⟨subgroupGeneratedWithElement hs, oH'⟩ p hp.1
  have u := (om p H _ a b X.odd sf).1
  have u' := (om p (subgroupGeneratedWithElement hs) _ a' b' X.odd sf').1
  have z1 : IsPrimitiveRoot ζ (p ^ 1) := by rwa [pow_one]
  have eT : T = HomClassModule p ⊓ LinearMap.ker (∑ j ∈ Finset.range l, conjugationOnFunctions p hs ^ j) := SetLike.ext fun E => by rw [← SetLike.mem_coe, hT]; exact o3_nz X hs l E
  have hTm : ∀ E, E ∈ T ↔ E ∈ HomClassModule p ∧ (∑ j ∈ Finset.range l, conjugationOnFunctions p hs ^ j) E = 0 := fun E => by rw [eT]; rfl
  have rk := o3_rank hs hl lp sl ns oH a b a' b' u u'
  have rT : finrank ℤ_[p] T = 2 * dm k (CurvesPositiveChar.TraceZeroRegularForms K γ l) := by rw [eT]; omega
  have TH : T ≤ HomClassModule p := fun E h => ((hTm E).1 h).1
  obtain ⟨fT, frT⟩ := v4_fin u T TH
  obtain ⟨fZ, -⟩ := v4_fin u Z fun E h => TH ((hZ E).1 h).1
  have roots : ∀ f, CurvesPositiveChar.DividesOrders (fx (Qb p) X.T.af H) p f → ∃ y, y ^ p = f := fun f h => (((ly p X ⟨H, oH⟩ p _ hp.1.ne_zero rfl).2.2.2.1 f).1 h).2.2
  obtain ⟨bs⟩ : Nonempty (Basis (Fin (2 * dm k (CurvesPositiveChar.TraceZeroRegularForms K γ l))) ℤ_[p] T) := ⟨Module.finBasisOfFinrankEq ℤ_[p] T rT⟩
  choose y y0 kr using fun i => exists_kummer_root_of_mem_homClassModule oH z1 (TH (bs i).2)
  have nwb : ∀ i, CurvesPositiveChar.IsNormZeroClass (fx (Qb p) X.T.af H) (elementAsConstantAlgEquiv X s) l (y i ^ p) := fun i => o3_b1 hs ly oH z ((hTm _).1 (bs i).2).2 (y0 i) (kr i)
  have ipb : CurvesPositiveChar.IsIndependentFamily (fx (Qb p) X.T.af H) fun i => y i ^ p := fun c hc i => by
    have dv := (prod_roots_eq_pow_iff_prime_dvd_sum z (fun i => (bs i).1) y y0 kr c).1 hc
    have ev : ∀ d, (∑ i, (c i : ℤ_[p]) • bs i : T).1 d = ∑ i, (c i : ℤ_[p]) * (bs i).1 d := fun d => by simp
    obtain ⟨F, hF, eF⟩ := o3_div u (TH (∑ i, (c i : ℤ_[p]) • bs i : T).2) fun d => by rw [ev]; exact dv d
    have NF : (∑ j ∈ Finset.range l, conjugationOnFunctions p hs ^ j) F = 0 := by
      have := ((hTm _).1 (∑ i, (c i : ℤ_[p]) • bs i : T).2).2
      rw [eF, map_smul] at this
      exact (smul_eq_zero.1 this).resolve_left p0
    have e2 : (∑ i, (c i : ℤ_[p]) • bs i : T) = (p : ℤ_[p]) • (⟨F, (hTm _).2 ⟨hF, NF⟩⟩ : T) := Subtype.ext eF
    have e3 := congrArg (fun x => bs.repr x i) e2
    simp only [Basis.repr_sum_self, map_smul, Finsupp.smul_apply, smul_eq_mul] at e3
    exact prime_dvd_of_padicInt_dvd_natCast ⟨_, e3⟩
  obtain ⟨sp, e, he, ipe⟩ := Q.2.2.1 (fun i => y i ^ p) nwb ipb
  have lift : ∀ E ∈ T, (∀ d : H, d.1 ∈ X.TowerInertiaSet X.v → (p : ℤ_[p]) ∣ E d) → ∃ z ∈ Z, ∀ d, (p : ℤ_[p]) ∣ E d - z d := fun E hE hI => by
    obtain ⟨Z₀, h0, N0, i0, c0⟩ := o3_lift hs km ly oH z sf u hl lp sl Q sp ((hTm E).1 hE).1 ((hTm E).1 hE).2 hI
    exact ⟨Z₀, (hZ _).2 ⟨(hTm _).2 ⟨h0, N0⟩, i0⟩, fun d => by rw [← dvd_neg, neg_sub]; exact c0 d⟩
  refine ⟨?_, ?_, fun x hx => Submodule.span_mono ?_ (sp hx), fun E hE hyp => ?_⟩
  · have ri : ∀ i, ∃ w ∈ T, ∃ yy : X.T.KK, yy ≠ 0 ∧ yy ^ p = e i ∧ ∀ d : H, X.T.af d yy = ζ ^ (w d).appr 1 • yy := fun i => by
      obtain ⟨yy, hy⟩ := roots (e i) (he i).1.1
      have yy0 : yy ≠ 0 := fun q => (he i).1.1.1 (by rw [← hy, q, zero_pow hp.1.ne_zero])
      obtain ⟨w, hw, Nw, kw⟩ := o3_b2 hs oH z sf u hl lp sl yy0 (hy ▸ (he i).1)
      exact ⟨w, (hTm w).2 ⟨hw, Nw⟩, yy, yy0, hy, kw⟩
    choose w wT yy yy0 ye kw using ri
    choose zz zZ zc using fun i => lift (w i) (wT i) (o3_et z (yy0 i) (kw i) ((ye i).symm ▸ (he i).2))
    have li : LinearIndependent ℤ_[p] (fun i => (⟨zz i, zZ i⟩ : Z)) := linearIndependent_of_relation_dvd_prime _ fun c ec i => by
      have e0 : ∀ d, ∑ i, c i * zz i d = 0 := fun d => by
        have := congrFun (congrArg Subtype.val ec) d
        simpa using this
      have h1 : ∀ i, (p : ℤ_[p]) ∣ c i - ((c i).appr 1 : ℕ) := fun i => by simpa using g2_as (c i) 1
      obtain ⟨b, bL, q⟩ := (prod_roots_eq_pow_iff_prime_dvd_sum z w yy yy0 kw fun i => (c i).appr 1).2 fun d => by
        rw [← sub_zero (∑ i, _), ← e0 d, ← Finset.sum_sub_distrib]
        refine Finset.dvd_sum fun i _ => ?_
        rw [show (((c i).appr 1 : ℕ) : ℤ_[p]) * w i d - c i * zz i d = c i * (w i d - zz i d) - (c i - ((c i).appr 1 : ℕ)) * w i d by ring]
        exact dvd_sub ((zc i d).mul_left _) ((h1 i).mul_right _)
      have := ipe (fun i => (c i).appr 1) ⟨b, bL, by rw [← q]; exact Finset.prod_congr rfl fun i _ => by rw [ye i]⟩ i
      have := dvd_add (h1 i) (Nat.cast_dvd_cast (α := ℤ_[p]) this)
      rwa [sub_add_cancel] at this
    have := li.fintype_card_le_finrank
    rw [Fintype.card_fin] at this
    rw [rT]; omega
  · rintro _ ⟨ξ, ⟨E, hE, yv, yv0, kv, rfl⟩, rfl⟩
    rw [prime_mul_logDeriv_eq_logDeriv_pow yv0]
    exact (Q.1 _ (o3_b1 hs ly oH z ((hTm E).1 hE).2 yv0 kv)).1
  · rintro _ ⟨f, nf, rfl⟩
    obtain ⟨yy, rfl⟩ := roots f nf.1
    have yy0 : yy ≠ 0 := fun q => nf.1.1 (by rw [q, zero_pow hp.1.ne_zero])
    obtain ⟨w, hw, Nw, kw⟩ := o3_b2 hs oH z sf u hl lp sl yy0 nf
    exact ⟨_, ⟨w, (hTm w).2 ⟨hw, Nw⟩, yy, yy0, kw, rfl⟩, by rw [prime_mul_logDeriv_eq_logDeriv_pow yy0]⟩
  · rcases hyp with h | ⟨ξ, ⟨yv, yv0, kv, rfl⟩, sm⟩
    · exact lift E hE h
    · exact lift E hE (o3_et z yv0 kv ((Q.1 _ (o3_b1 hs ly oH z ((hTm E).1 hE).2 yv0 kv)).2.1 (by rwa [← prime_mul_logDeriv_eq_logDeriv_pow yv0])))
end ProPGrothendieck.MotivicMarkedExtensions.T1.GoodReductionTowerFrames
