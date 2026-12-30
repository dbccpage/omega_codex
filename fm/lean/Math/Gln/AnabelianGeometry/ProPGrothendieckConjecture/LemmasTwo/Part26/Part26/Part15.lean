import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part26.Part17

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.T1.Z
open AbsoluteGrothendieck.L0 (Qb)
theorem absValueProduct_key (zg : GoodLayerClassesUnramified) (df : DecompositionFieldImmediate) (km : TowerLayersStatement) (tg : InertiaProPTameLayersGood) {p : ℕ} [hp : Fact p.Prime] (X : Fr p) {l : ℕ} (hl : l.Prime) (ne : l ≠ p) (D : Subgroup X.P) (hD : (D : Set X.P) = X.DecompositionSet₂ X.v)
    (V : OpenNormalSubgroup X.P) (tV : ¬ p ∣ V.toSubgroup.index) (χ : ↥(D ⊓ V.toSubgroup) →* Qb p) (χl : ∀ d, χ d ^ l = 1) (U : OpenNormalSubgroup X.P) (hU : ∀ d : ↥(D ⊓ V.toSubgroup), d.1 ∈ U → χ d = 1)
    (hW : ∀ W (d : ↥(D ⊓ V.toSubgroup)), CurveTowers.G.IsSpecialFibrePoint₂ p X.v W → (∀ a, X.T.af d.1 a ∈ W ↔ a ∈ W) → χ d = 1) :
    ∃ V' : OpenNormalSubgroup X.P, ¬ p ∣ V'.toSubgroup.index ∧ V'.toSubgroup ≤ V.toSubgroup ∧ ∀ d : ↥(D ⊓ V.toSubgroup), d.1 ∈ V' → χ d = 1 := by
  have na := X.gd.1
  have mD : ∀ d, d ∈ D ↔ d ∈ X.DecompositionSet₂ X.v := fun d => Set.ext_iff.1 hD d
  have kV := km p X V.toOpenSubgroup _ rfl
  obtain ⟨gdV, -⟩ := (tg p X).2 V tV
  have mL := kV.2.2.2.2.2.1
  have : NeZero l := ⟨hl.ne_zero⟩
  have := V.isNormal'
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (Qb p) l
  obtain ⟨y₀, y00, ey₀⟩ := part26_lemma2 X km _ U χ hU
  have fixl : ∀ y : X.T.KK, (∀ d : ↥(D ⊓ V.toSubgroup), X.T.af d.1 y = χ d • y) → ∀ d ∈ V.toOpenSubgroup, d ∈ X.DecompositionSet₂ X.v → X.T.af d (y ^ l) = y ^ l := fun y e d dV dD => by
    rw [map_pow, e ⟨d, (mD d).2 dD, dV⟩, smul_pow, χl, one_smul]
  obtain ⟨g₀, g₀L, hg₀⟩ := part26_lemma4 X df km V.toOpenSubgroup (pow_ne_zero l y00) (fixl y₀ ey₀)
  have vg₀ := abv_eq_of_sub_lt na hg₀
  have g00 : g₀ ≠ 0 := fun e => by
    rw [e, map_zero] at vg₀
    exact (X.v.pos (pow_ne_zero l y00)).ne vg₀
  obtain ⟨c, c0, hcv⟩ := CurveTowers.C.exists_val_eq_norm_of_mem X.D gdV.1 g₀L g00
  obtain ⟨c', c'0, vy⟩ := part26_lemma7 X hl.ne_zero c0 (vg₀.symm.trans hcv)
  obtain ⟨y, hy⟩ : ∃ y, y = c' • y₀ := ⟨_, rfl⟩
  rw [← hy] at vy
  have y0 : y ≠ 0 := hy ▸ smul_ne_zero c'0 y00
  have ey : ∀ d : ↥(D ⊓ V.toSubgroup), X.T.af d.1 y = χ d • y := fun d => by rw [hy, part26_lemma12, ey₀, smul_comm]
  obtain ⟨g, gL, hg⟩ := part26_lemma4 X df km V.toOpenSubgroup (pow_ne_zero l y0) (fixl y ey)
  have vyl : X.v (y ^ l) = 1 := by rw [map_pow, vy, one_pow]
  have vg : X.v g = 1 := (abv_eq_of_sub_lt na hg).trans vyl
  rw [vyl] at hg
  have Rg : ∀ W, CurveTowers.G.IsSpecialFibrePoint₂ p X.v W → ∃ u ∈ fx (Qb p) X.T.af V.toSubgroup, W.valuation g = W.valuation u ^ l := fun W pW => by
    obtain ⟨u, uL, hu⟩ := part26_lemma5 X df km V.toOpenSubgroup pW y0 fun d dV dD k => by rw [ey ⟨d, (mD d).2 dD, dV⟩, hW W ⟨d, (mD d).2 dD, dV⟩ pW k, one_smul]
    refine ⟨u, uL, ?_⟩
    rw [← hu, ← map_pow]
    refine W.valuation.map_eq_of_sub_lt ?_
    rw [W.valuation.map_sub_swap, valuation_lt_iff_valuation_div_lt_one₂ (pow_ne_zero l y0)]
    exact part26_lemma10 pW (by rw [map_div₀, vyl, div_one]; exact hg)
  obtain ⟨a, b, -, -, sf⟩ := X.sq.2 V.toOpenSubgroup l hl
  have pg : IsPGroup l (rootsOfUnity l (Qb p)) := fun x => ⟨1, by rw [pow_one]; exact Subtype.ext ((mem_rootsOfUnity _ _).1 x.2)⟩
  choose t ht using fun i : Fin (2 * (V.toSubgroup.index * (X.g - 1) + 1)) => (sf (rootsOfUnity l (Qb p)) pg (fun k => if i.val = k.val then hζ.toRootsOfUnity else 1)
    (fun k => if i.val = V.toSubgroup.index * (X.g - 1) + 1 + k.val then hζ.toRootsOfUnity else 1) (part26_lemma11 _ _)).exists
  obtain ⟨χs, hχs⟩ : ∃ χs : Fin (2 * (V.toSubgroup.index * (X.g - 1) + 1)) → (V.toSubgroup →* Qb p), ∀ i d, χs i d = ((t i d : (Qb p)ˣ) : Qb p) :=
    ⟨fun i => (Units.coeHom _).comp ((rootsOfUnity l (Qb p)).subtype.comp (t i)), fun _ _ => rfl⟩
  have χsl : ∀ i d, χs i d ^ l = 1 := fun i d => by
    rw [hχs, ← Units.val_pow_eq_pow_val, (mem_rootsOfUnity l _).1 (t i d).2, Units.val_one]
  have lc : ∀ i, IsLocallyConstant (χs i) := fun i => by
    have : ⇑(χs i) = (fun x : rootsOfUnity l (Qb p) => ((x : (Qb p)ˣ) : Qb p)) ∘ t i := funext fun d => hχs i d
    rw [this]; exact (ht i).1.comp _
  choose w₀ w00 ew₀ using fun i => kV.2.2.2.2.2.2.2 (χs i) (lc i)
  have wL : ∀ i (w : X.T.KK), (∀ d : V.toSubgroup, X.T.af d w = χs i d • w) → w ^ l ∈ fx (Qb p) X.T.af V.toSubgroup := fun i w e => (mL _).2 fun d dV => by
    rw [map_pow, e ⟨d, dV⟩, smul_pow, χsl, one_smul]
  choose cs cs0 hcs using fun i => CurveTowers.C.exists_val_eq_norm_of_mem X.D gdV.1 (wL i _ (ew₀ i)) (pow_ne_zero l (w00 i))
  choose c2 c20 vw' using fun i => part26_lemma7 X hl.ne_zero (cs0 i) (hcs i)
  obtain ⟨w, hw⟩ : ∃ w : Fin (2 * (V.toSubgroup.index * (X.g - 1) + 1)) → X.T.KK, ∀ i, w i = c2 i • w₀ i := ⟨_, fun _ => rfl⟩
  have vw : ∀ i, X.v (w i) = 1 := fun i => by rw [hw]; exact vw' i
  have w0 : ∀ i, w i ≠ 0 := fun i => hw i ▸ smul_ne_zero (c20 i) (w00 i)
  have ew : ∀ i (d : V.toSubgroup), X.T.af d (w i) = χs i d • w i := fun i d => by rw [hw, part26_lemma12, ew₀, smul_comm]
  obtain ⟨z1, z2⟩ := zg p X.T.KK X.v X.D (fx (Qb p) X.T.af V.toSubgroup) X.odd na X.gd.2.1 _ X.x kV.2.2.1 kV.2.2.2.1 X.gd.2.2.1 gdV l
    (fun f => X.v f = 1 ∧ ∀ W, CurveTowers.G.IsSpecialFibrePoint₂ p X.v W → ∃ u ∈ fx (Qb p) X.T.af V.toSubgroup, W.valuation f = W.valuation u ^ l) hl ne fun _ => Iff.rfl
  obtain ⟨n, h, ⟨i₀, hi₀⟩, rl⟩ := z2 (Fin.snoc (α := fun _ => fx (Qb p) X.T.af V.toSubgroup) (fun i => ⟨w i ^ l, wL i _ (ew i)⟩) ⟨g, gL⟩) (fun i => by
    refine Fin.lastCases ?_ (fun i => ?_) i
    · rw [Fin.snoc_last]; exact ⟨vg, Rg⟩
    · rw [Fin.snoc_castSucc]
      exact z1 _ (wL i _ (ew i)) (by rw [map_pow, vw, one_pow]) fun V' pV' => by
        obtain ⟨u, uL, hu⟩ := kV.2.2.2.2.2.2.1 V' pV' (w i)
        exact ⟨u, uL, by rw [map_pow, hu]⟩)
  rw [Fin.prod_univ_castSucc] at rl
  simp only [Fin.snoc_castSucc, Fin.snoc_last] at rl
  push_cast at rl
  obtain ⟨n₀, hn₀⟩ : ∃ n₀, n₀ = n (Fin.last _) := ⟨_, rfl⟩
  rw [← hn₀] at rl
  obtain ⟨Y', hY'⟩ : ∃ Y', Y' = ∏ i, w i ^ n i.castSucc := ⟨_, rfl⟩
  have vY' : X.v Y' = 1 := by rw [hY', map_prod]; exact Finset.prod_eq_one fun i _ => by rw [map_pow, vw, one_pow]
  have Y'0 : Y' ≠ 0 := fun e => by
    rw [e, map_zero] at vY'
    exact zero_ne_one vY'
  have eP : ∏ i, (w i ^ l) ^ n i.castSucc = Y' ^ l := by
    rw [hY', ← Finset.prod_pow]; exact Finset.prod_congr rfl fun i _ => by rw [← pow_mul, ← pow_mul, mul_comm]
  rw [eP] at rl
  have q : X.v ((Y' * y ^ n₀) ^ l - (h : X.T.KK) ^ l) < 1 := by
    have e1 : (Y' * y ^ n₀) ^ l - Y' ^ l * g ^ n₀ = Y' ^ l * ((y ^ l) ^ n₀ - g ^ n₀) := by rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm n₀ l]; ring
    have e2 : X.v ((Y' * y ^ n₀) ^ l - Y' ^ l * g ^ n₀) < 1 := by
      rw [e1, map_mul, map_pow, vY', one_pow, one_mul]; exact (abv_pow_sub_pow_lt_one₃ na vyl.le vg.le hg n₀).2.2
    have := (na _ _).trans_lt (max_lt e2 rl)
    rwa [sub_add_sub_cancel] at this
  obtain ⟨Ψ, hΨ⟩ : ∃ Ψ : V.toSubgroup →* Qb p, ∀ d, Ψ d = ∏ i, χs i d ^ n i.castSucc := ⟨∏ i, χs i ^ n i.castSucc, fun d => by simp⟩
  have eY' : ∀ d : V.toSubgroup, X.T.af d Y' = Ψ d • Y' := fun d => by
    simp only [hY', hΨ, map_prod, map_pow, ew, Algebra.smul_def, mul_pow, Finset.prod_mul_distrib]
  have Ψl : ∀ d, Ψ d ^ l = 1 := fun d => by
    rw [hΨ, ← Finset.prod_pow]; exact Finset.prod_eq_one fun i _ => by rw [← pow_mul, mul_comm, pow_mul, χsl, one_pow]
  have star : ∀ d : ↥(D ⊓ V.toSubgroup), Ψ ⟨d.1, d.2.2⟩ * χ d ^ n₀ = 1 := fun d =>
    part26_lemma3 X hl ne hζ (by rw [map_mul, vY', map_pow, vy, one_pow, one_mul]) q ((mD _).1 d.2.1) (by rw [mul_pow, Ψl, ← pow_mul, mul_comm n₀, pow_mul, χl, one_pow, one_mul])
      (by rw [map_mul, eY' ⟨d.1, d.2.2⟩, map_pow, ey d, smul_pow, smul_mul_smul_comm]) ((mL _).1 h.2 d.1 d.2.2)
  have mK : ∀ d : V.toSubgroup, X.T.af d Y' = Y' ↔ Ψ d = 1 := fun d => by
    rw [eY']
    exact ⟨fun e => smul_left_injective (Qb p) Y'0 (by simpa using e), fun e => by rw [e, one_smul]⟩
  obtain ⟨K, hK⟩ : ∃ K : Subgroup X.P, ∀ d, d ∈ K ↔ d ∈ V.toSubgroup ∧ X.T.af d Y' = Y' := ⟨V.toSubgroup ⊓ (MulAction.stabilizer (RingAut X.T.KK) Y').comap X.T.af, fun d => Iff.rfl⟩
  have oK : IsOpen (K : Set X.P) := by
    have : (K : Set X.P) = (V.toSubgroup : Set X.P) ∩ {f | X.T.af f Y' = Y'} := Set.ext hK
    rw [this]; exact V.isOpen'.inter (X.T.lin.2 Y')
  obtain ⟨oN, tN⟩ := isOpen_normalCore_and_not_dvd_index hl ne V.toSubgroup tV K oK fun x xV => (hK _).2 ⟨pow_mem xV l, (mK ⟨x ^ l, pow_mem xV l⟩).2 (by
    have := Ψl ⟨x, xV⟩
    rwa [← map_pow] at this)⟩
  refine ⟨{ toSubgroup := K.normalCore, isOpen' := oN }, tN, fun d m => ((hK d).1 (K.normalCore_le m)).1, fun d m => ?_⟩
  have s := star d
  rw [(mK ⟨d.1, d.2.2⟩).1 ((hK _).1 (K.normalCore_le m)).2, one_mul] at s
  by_cases ln : l ∣ n₀
  · exfalso
    have ΨH : ∀ d : ↥(D ⊓ V.toSubgroup), Ψ ⟨d.1, d.2.2⟩ = 1 := fun d => by
      have := star d
      obtain ⟨m, hm⟩ := ln
      rwa [hm, pow_mul, χl, one_pow, mul_one] at this
    have ΨV : ∀ x : V.toSubgroup, Ψ x = 1 := fun x => by
      obtain ⟨d, dD, m⟩ := ((tg p X).2 { toSubgroup := K.normalCore, isOpen' := oN } tN).2 x.1
      have mk := (hK _).1 (K.normalCore_le m)
      have dV : d ∈ V.toSubgroup := by
        have := V.toSubgroup.mul_mem (V.toSubgroup.inv_mem mk.1) x.2
        simpa using this
      have e1 := (mK ⟨x.1 * d⁻¹, mk.1⟩).1 mk.2
      have e2 := ΨH ⟨d, (mD d).2 dD, dV⟩
      have : x = ⟨x.1 * d⁻¹, mk.1⟩ * ⟨d, dV⟩ := Subtype.ext (by simp)
      rw [this, map_mul, e1, e2, one_mul]
    have ea : ∀ j k, χs j (a k) = if j.val = k.val then ζ else 1 := fun j k => by
      rw [hχs, show t j (a k) = _ from congrFun (ht j).2.1 k]
      split_ifs <;> simp
    have eb : ∀ j k, χs j (b k) = if j.val = V.toSubgroup.index * (X.g - 1) + 1 + k.val then ζ else 1 := fun j k => by
      rw [hχs, show t j (b k) = _ from congrFun (ht j).2.2 k]
      split_ifs <;> simp
    have ev : ∀ i : Fin (2 * (V.toSubgroup.index * (X.g - 1) + 1)), l ∣ n i.castSucc := fun i => by
      have il := i.isLt
      by_cases hi : i.val < V.toSubgroup.index * (X.g - 1) + 1
      · have := ΨV (a ⟨i.val, hi⟩)
        rw [hΨ, Finset.prod_eq_single i (fun j _ ne => by rw [ea, if_neg (fun e => ne (Fin.ext e)), one_pow]) (fun h => absurd (Finset.mem_univ _) h), ea, if_pos rfl] at this
        exact (hζ.pow_eq_one_iff_dvd _).1 this
      · have := ΨV (b ⟨i.val - (V.toSubgroup.index * (X.g - 1) + 1), by omega⟩)
        rw [hΨ, Finset.prod_eq_single i (fun j _ ne => by rw [eb, if_neg (fun e => ne (Fin.ext (by simp only at e; omega))), one_pow]) (fun h => absurd (Finset.mem_univ _) h), eb,
          if_pos (by simp only; omega)] at this
        exact (hζ.pow_eq_one_iff_dvd _).1 this
    exact hi₀ (Fin.lastCases (motive := fun i => l ∣ n i) (hn₀ ▸ ln) ev i₀)
  · have := pow_gcd_eq_one.2 ⟨s, χl d⟩
    rwa [((Nat.Prime.coprime_iff_not_dvd hl).2 ln).symm.gcd_eq_one, pow_one] at this
theorem unramifiedCoveringsAreTameLayers_of_goodLayers (zg : GoodLayerClassesUnramified) (df : DecompositionFieldImmediate) (km : TowerLayersStatement) (tg : InertiaProPTameLayersGood) : UnramifiedCoveringsAreTameLayers := by
  intro p _ X l D O z hl ne hD ⟨oO, nO, e, iO⟩ hW hz
  have : Fact l.Prime := ⟨hl⟩
  have : NeZero l := ⟨hl.ne_zero⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (Qb p) l
  obtain ⟨U, hU⟩ := exists_openNormalSubgroup_inter_le_of_isOpen oO
  have : O.FiniteIndex := ⟨by rw [iO]; exact pow_ne_zero _ hl.ne_zero⟩
  have : Finite (D ⧸ O) := O.finite_quotient_of_finiteIndex
  have pQ : IsPGroup l (D ⧸ O) := IsPGroup.of_card (n := e) (by rw [← Subgroup.index_eq_card, iO])
  have main : ∀ M : Subgroup (D ⧸ O), ∀ V : OpenNormalSubgroup X.P, ¬ p ∣ V.toSubgroup.index → (V.toSubgroup.subgroupOf D).map (QuotientGroup.mk' O) = M →
      ∃ V' : OpenNormalSubgroup X.P, ¬ p ∣ V'.toSubgroup.index ∧ (V'.toSubgroup.subgroupOf D).map (QuotientGroup.mk' O) = ⊥ := by
    intro M
    induction M using WellFoundedLT.induction with
    | ind M ih =>
      intro V tV eM
      by_cases bot : M = ⊥
      · exact ⟨V, tV, eM.trans bot⟩
      have : Nontrivial M := (Subgroup.nontrivial_iff_ne_bot M).2 bot
      obtain ⟨φ, φl, q, hq⟩ := exists_nontrivial_character_of_isPGroup (pQ.to_subgroup M) hζ
      obtain ⟨ρ, hρ⟩ : ∃ ρ : ↥(D ⊓ V.toSubgroup) →* M, ∀ d, (ρ d : D ⧸ O) = QuotientGroup.mk' O ⟨d.1, d.2.1⟩ :=
        ⟨((QuotientGroup.mk' O).comp (Subgroup.inclusion inf_le_left)).codRestrict M fun d => eM ▸ ⟨⟨d.1, d.2.1⟩, Subgroup.mem_subgroupOf.2 d.2.2, rfl⟩, fun _ => rfl⟩
      have ρ1 : ∀ d : ↥(D ⊓ V.toSubgroup), (⟨d.1, d.2.1⟩ : D) ∈ O → ρ d = 1 := fun d m => Subtype.ext ((hρ d).trans ((QuotientGroup.eq_one_iff _).2 m))
      obtain ⟨V', tV', le, h'⟩ := absValueProduct_key zg df km tg X hl ne D hD V tV (φ.comp ρ) (fun d => φl _) U (fun d m => by rw [MonoidHom.comp_apply, ρ1 d (hU _ m), map_one])
        (fun W d pW k => by rw [MonoidHom.comp_apply, ρ1 d (hW W _ pW k), map_one])
      refine ih _ (lt_of_le_of_ne ?_ fun e => hq ?_) V' tV' rfl
      · rw [← eM]
        exact Subgroup.map_mono fun d m => le m
      · obtain ⟨d, dm, hd⟩ := (e ▸ q.2 : (q : D ⧸ O) ∈ (V'.toSubgroup.subgroupOf D).map (QuotientGroup.mk' O))
        have := h' ⟨d.1, d.2, le dm⟩ dm
        rwa [MonoidHom.comp_apply, show ρ ⟨d.1, d.2, le dm⟩ = q from Subtype.ext ((hρ _).trans hd)] at this
  obtain ⟨V', tV', b⟩ := main _ { toSubgroup := ⊤, isOpen' := isOpen_univ } (by rw [Subgroup.index_top]; exact (Fact.out : p.Prime).one_lt.ne' ∘ Nat.dvd_one.1) rfl
  have : QuotientGroup.mk' O z ∈ (V'.toSubgroup.subgroupOf D).map (QuotientGroup.mk' O) := ⟨z, hz V' tV', rfl⟩
  rw [b, Subgroup.mem_bot] at this
  exact (QuotientGroup.eq_one_iff z).1 this
end ProPGrothendieck.MotivicMarkedExtensions.T1.Z
