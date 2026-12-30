import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Statements.Part02
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.SectionTwo.LemmasPart13.Part06
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.Logarithms.LeafAction.UnipotentCommutators
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.FiniteOrderCharacters.KernelDomain

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.G
open ProPGrothendieck.CuspidalExtension Multiplicative Filter Topology ProPGrothendieck.IR MvPowerSeries
open ProPGrothendieck.MeasureValuedCocycles (Pf cy)
open scoped MvPowerSeries.WithPiTopology Classical
variable {p h : ℕ} [hp : Fact p.Prime] {V : Type} [Group V] [TopologicalSpace V] [Pf V] {T : CuspidalExtension.ProPSurfaceGroup p 0 3 V} {d : V}
theorem exists_universal_ratio_along_character {χ} (u : IsUniversalCharacter₃ χ) {l : V →* PadicCoordinateGroup p h} (c : Continuous l) : ∃ x, ∀ (e : _ →+* ℂ_[p]) ω, Continuous e → e.toMonoidHom.comp χ = ω → IsCrossedMapValue T d (ω.comp l) (e x) := by
  have : CompactSpace (MvPowerSeries (Fin h) ℤ_[p]) := Pi.compactSpace
  have : TotallyDisconnectedSpace (MvPowerSeries (Fin h) ℤ_[p]) := inferInstanceAs (TotallyDisconnectedSpace ((Fin h →₀ ℕ) → ℤ_[p]))
  have : CompactSpace (⊤ : AddSubgroup (MvPowerSeries (Fin h) ℤ_[p])) := isCompact_iff_compactSpace.1 isCompact_univ
  obtain ⟨F, m, w⟩ := exists_crossedHom_tripod_marks T (ψ := χ.comp l) (A := ⊤) (fun _ _ _ => trivial) (u.1.comp c) (by
    simpa only [Function.comp_def, map_pow, show C (p : ℤ_[p]) = (p : MvPowerSeries (Fin h) ℤ_[p]) from map_natCast _ p, map_zero] using (WithPiTopology.continuous_C (σ := Fin h) (R := ℤ_[p])).tendsto 0 |>.comp (tendsto_pow_atTop_nhds_zero_of_norm_lt_one (x := (p : ℤ_[p])) (PadicInt.norm_p.trans_lt <| inv_lt_one_of_one_lt₀ (Nat.one_lt_cast.2 hp.1.one_lt)))) ![0, ⟨1, trivial⟩]
  exact ⟨F d, fun e ω a b => ⟨e ∘ F, b ▸ VirtuallySolubleAction.le_map m a, (congrArg e (w 0)).trans e.map_zero, (congrArg e (w 1)).trans e.map_one, rfl⟩⟩
theorem conj_kc_one_statement_of_tu (tu : RatioOftenRootOfUnity) (j : IsConj (kc T 1) d) {χ₂} (u₂ : IsUniversalCharacter₃ (p := p) (h := 2) χ₂) {x} (n : ∀ n ≠ 0, ∀ y, x ^ n ≠ χ₂ y) (hx : ∀ (e : _ →+* ℂ_[p]) ω (ψ : V →* ℂ_[p]), Continuous e → e.toMonoidHom.comp χ₂ = ω → Continuous ψ →
      (∀ k, ψ (kc T k) = ω (ofAdd (Pi.single k 1))) → IsCrossedMapValue T d ψ (e x)) {χ} (u : IsUniversalCharacter₃ (p := p) (h := h) χ) {l l' : V →* PadicCoordinateGroup p h} (c : Continuous l) (c' : Continuous l') (L : PadicCoordinateGroup p h →* PadicCoordinateGroup p 2) (cL : Continuous L)
    (a : ∀ k, L (l (kc T k)) = ofAdd (Pi.single k 1)) {k} (b : L (l' (kc T k)) = 1) : VirtuallySolubleAction.HoldsOffFinitelyManyWalls {1} 1 fun ω => Continuous ω → ∀ v v', IsCrossedMapValue T d (ω.comp l) v → IsCrossedMapValue T d (ω.comp l') v' → ∀ n ≠ 0, v ^ n ≠ v' ^ n := by
  obtain ⟨F, hF⟩ := exists_universal_ratio_along_character (T := T) (d := d) u c
  obtain ⟨F', hF'⟩ := exists_universal_ratio_along_character (T := T) (d := d) u c'
  refine (tu p h χ F F' u fun m m0 y q => ?_).imp fun S o => ⟨o.1, fun ω s t w cω v v' i i' => (exists_ringHom_comp_universal_character u cω).elim fun e r => i.uq (hF e ω r.1 r.2) ▸ i'.uq (hF' e ω r.1 r.2) ▸ o.2 ω s t w e r.1 r.2⟩
  obtain ⟨ω, lc, o⟩ := exists_mem_ch_of_gw (tu p 2 χ₂ x 1 u₂ (by simpa using n))
  have cω := IsLocallyConstant.continuous lc
  obtain ⟨e₂, r₂⟩ := exists_ringHom_comp_universal_character u₂ cω
  obtain ⟨e, r⟩ := exists_ringHom_comp_universal_character u (ω := ω.comp L) (cω.comp cL)
  obtain ⟨M, M0, hM⟩ := exists_pow_eq_one_of_isLocallyConstant lc
  obtain ⟨w, hw⟩ := (hF' e _ r.1 r.2).mo ((cω.comp cL).comp c') j (k := k) ((congrArg ω b).trans ω.map_one)
  refine o e₂ r₂.1 r₂.2 _ (mul_ne_zero m0 M0) ?_
  rw [(hx e₂ ω _ r₂.1 r₂.2 ((cω.comp cL).comp c) fun k => congrArg ω (a k)).uq (hF e _ r.1 r.2), pow_mul, ← map_pow, q, map_mul, map_pow, hw, show e (χ y) = _ from DFunLike.congr_fun r.2 y, mul_pow, pow_right_comm]
  simp [hM]
theorem iterate_mem_ker_and_crossed_eq_pow_mul {κ : V →* V} (c : Continuous κ) (k0 : κ (kc T 0) = kc T 0) (k1 : κ (kc T 1) = d) (j : IsConj (kc T 1) d) {ψ : V →* ℂ_[p]} (cψ : Continuous ψ) (n : ψ (kc T 0) ≠ 1) {v} (ph : IsCrossedMapValue T d ψ v) {f} (m : f ∈ ContinuousTwistedCocycles ψ) {x} (o : ψ x = 1) (N : ℕ) :
    ψ (κ^[N] x) = 1 ∧ f (κ^[N] x) = v ^ N * f x := by
  obtain ⟨g, a, a0, a1, rfl⟩ := ph
  have e : ∀ y, ψ (κ y) = ψ y := DFunLike.congr_fun (continuous_hom_ext_kc T (s := ψ.comp κ) (cψ.comp c) cψ (Fin.forall_fin_two.2 ⟨congrArg ψ k0, (congrArg ψ k1).trans (isConj_iff_eq.1 (ψ.map_isConj j)).symm⟩))
  have e1 := crossedHom_ext_kc T (f := g ∘ κ) (Submodule.subset_span ⟨(continuous_and_cocycle_of_mem_Zc₂ a).1.comp c, fun x y => by simp [(continuous_and_cocycle_of_mem_Zc₂ a).2, e]⟩) ((ContinuousTwistedCocycles ψ).smul_mem (g d) a) (by simp [k0, k1, a0, a1])
  have e2 := crossedHom_ext_kc T m (add_mem ((ContinuousTwistedCocycles ψ).smul_mem (f (kc T 1) - f (kc T 0) / (ψ (kc T 0) - 1) * (ψ (kc T 1) - 1)) a) ((ContinuousTwistedCocycles ψ).smul_mem (f (kc T 0) / (ψ (kc T 0) - 1))
    (Submodule.subset_span (a := fun y => ψ y - 1) ⟨cψ.sub continuous_const, fun x y => by simp only [map_mul]; ring⟩))) (by simp [a0, a1, sub_ne_zero.2 n])
  induction N with
  | zero => simp [o]
  | succ N q =>
    rw [Function.iterate_succ_apply', e, pow_succ', mul_assoc, ← q.2, e2]
    simp [e, q.1, show g (κ _) = _ from congrFun e1 _, mul_left_comm]
theorem markedExtension_co {χ} (u : IsUniversalCharacter₃ (p := p) (h := h) χ) (t) (y) : constantCoeff (χ y) = 1 ∧ coeff (Finsupp.single t 1) (χ y) = y.toAdd t := by
  have mu : ∀ a b : MvPowerSeries (Fin h) ℤ_[p], coeff (Finsupp.single t 1) (a * b) = constantCoeff a * coeff (Finsupp.single t 1) b + coeff (Finsupp.single t 1) a * constantCoeff b := fun a b => by
    simp [coeff_mul, Finsupp.antidiagonal_single, Finset.Nat.antidiagonal_succ]
  let A : Submonoid (PadicCoordinateGroup p h) := ⟨⟨{y | constantCoeff (χ y) = 1 ∧ coeff (Finsupp.single t 1) (χ y) = y.toAdd t}, fun a b => by simp [mu, a.1, a.2, b.1, b.2, add_comm]⟩, by simp [coeff_one]⟩
  refine (DenseRange.piMap fun _ : Fin h => PadicInt.denseRange_natCast (p := p)).induction_on (p := fun y => ofAdd y ∈ A) y.toAdd
    ((isClosed_eq ((WithPiTopology.continuous_constantCoeff _).comp u.1) continuous_const).inter (isClosed_eq ((WithPiTopology.continuous_coeff _ _).comp u.1) (continuous_apply t))) fun n => ?_
  rw [show ofAdd (Pi.map (fun _ => Nat.cast) n) = ∏ i, (ofAdd (Pi.single i 1) : PadicCoordinateGroup p h) ^ n i from toAdd.injective (funext fun i => by simp [toAdd_prod, Pi.single_apply])]
  exact prod_mem fun i _ => pow_mem (show _ ∧ _ by simp [u.2, coeff_X, coeff_one, Pi.single_apply, Finsupp.single_left_inj]) _
theorem exists_and_of_pairwise_or_fin_three {A B : Fin 3 → Prop} (a : ∀ j k, k ≠ j → A j ∨ A k) (b : ∀ j k, k ≠ j → B j ∨ B k) : ∃ k, A k ∧ B k := by
  have := a 0 1 (by decide); have := a 0 2 (by decide); have := a 1 2 (by decide); have := b 0 1 (by decide); have := b 0 2 (by decide); have := b 1 2 (by decide)
  by_contra! o
  have := o 0; have := o 1; have := o 2; clear o a b; tauto
set_option maxHeartbeats 800000 in
theorem markedExtension_of (tu : RatioOftenRootOfUnity) (pi : PI) (nm : LocalGroupNonscalarOnTripod) (e1 : E1) : ThirdTripodClaim := by
  intro p hp g n K Ω P E _ _ _ _ _ _ _ _ _ _ _ X p2 g2 ι Y da lx
  obtain ⟨O, h, l, i, s, β, 𝓖, cl, ⟨nb, z1, z2⟩, hi, hβ, ⟨f₀, m₀, n₀⟩, ev, hd⟩ := e1 p g n K Ω P E X p2 g2 ι Y da lx
  choose ha i0 i1 i2 using hi
  choose a ha using ha
  refine n₀ ((pi p g n K Ω P E X p2 g2 lx O).2 _ (ev.mono fun e ⟨c, M, w, cc, cj, cM, iM, lc, w1, hM⟩ y o f m => ?_) f₀ m₀)
  have lM : ∀ x, l (c x) = M (l x) := DFunLike.congr_fun lc
  suffices w = 0 by
    rw [show y = c _ from Subtype.ext (X.inj (o.trans (cj _).symm)), hβ f ⟨m.1, m.2.1, nofun⟩, hβ f ⟨m.1, m.2.1, nofun⟩ (i 0 _), lM, i1, hM, this]
    simp [Pi.single_apply, apply_ite (zC p)]; exact .inl rfl
  obtain ⟨χ₂, u₂⟩ : ∃ χ, IsUniversalCharacter₃ (p := p) (h := 2) χ := by unfold IsUniversalCharacter₃; convert VirtuallySolubleAction.exists_character_single_eq_one_add_X (p := p) (I := Fin 2)
  obtain ⟨χ, u⟩ : ∃ χ, IsUniversalCharacter₃ (p := p) (h := h) χ := by unfold IsUniversalCharacter₃; convert VirtuallySolubleAction.exists_character_single_eq_one_add_X (p := p) (I := Fin h)
  obtain ⟨l₀, F, c₀, h₀, mF, F0, F1, H⟩ := exists_universal_ratio_tripod Y.T u₂ id
  obtain ⟨z, -, y0, d, j, y1, nd⟩ := (nm p g n K Ω P E X p2 g2 ι Y χ₂ l₀ u₂ c₀ h₀ F mF F0 F1).exists
  obtain ⟨κ, cκ, hκ⟩ := exists_continuous_hom_tripod_marks Y.T (fun N o _ => Y.T.pro ⟨N, o⟩) ![kc Y.T 0, d]
  have nr : X.j.toMonoidHom.range.Normal := (Subgroup.ext X.ex : X.π.toMonoidHom.ker = X.j.toMonoidHom.range) ▸ X.π.toMonoidHom.normal_ker
  obtain ⟨q, qc, qe⟩ := CurveTowers.e1_kap (j := X.j.toMonoidHom) X.j.continuous X.inj
  replace qe : ∀ e y, X.j (q e y) = e * X.j y * e⁻¹ := qe
  have zκ : ∀ x, Y.i (κ x) = q z.1 (Y.i x) := DFunLike.congr_fun (continuous_hom_ext_kc Y.T (s := Y.i.toMonoidHom.comp κ) (t := (q z.1).toMonoidHom.comp Y.i.toMonoidHom) (Y.i.continuous.comp cκ)
    (qc.comp (continuous_const.prodMk Y.i.continuous)) (Fin.forall_fin_two.2 ⟨(congrArg Y.i (hκ 0)).trans (X.inj (y0.trans (qe _ _).symm)), (congrArg Y.i (hκ 1)).trans (X.inj (y1.trans (qe _ _).symm))⟩))
  have zn : ∀ N x, Y.i (κ^[N] x) = q (z.1 ^ N) (Y.i x) := fun N x => N.rec (by simp) fun N r => by rw [Function.iterate_succ_apply', zκ, r, pow_succ', map_mul]; rfl
  have ci : ∀ j, Continuous (i j) := fun j => continuous_induced_rng.2 (by simp only [Function.comp_def, ha]; fun_prop)
  replace i0 : ∀ j, l (i j (Y.c 0)) = (ofAdd (Pi.single (s j 0) 1))⁻¹ := fun j => by rw [← i0, map_inv, inv_inv]
  have gw : ∀ {R}, VirtuallySolubleAction.HoldsOffFinitelyManyWalls {1} 1 R → (∀ᶠ ω in 𝓖, R ω) ∧ ∀ᶠ ω in 𝓖, R (ω.comp M) := fun ⟨S, a, b⟩ => ⟨(z1.and ((eventually_all_finset S).2 fun y m => z2 y (a y m))).mono fun ω o => b ω o.1 (by simp) o.2,
    (z1.and ((eventually_all_finset S).2 fun y m => z2 (M y) ((map_ne_one_iff _ iM).2 (a y m)))).mono fun ω o => b _ (IsLocallyConstant.comp_continuous (g := ω) o.1 cM) (by simp) o.2⟩
  let ν := Y.c 0 * Y.c 1 * (Y.c 0)⁻¹ * (Y.c 1)⁻¹
  have s01 : ∀ j, s j 0 ≠ s j 1 := fun j => (s j).injective.ne zero_ne_one
  funext t
  obtain ⟨D, mD, cD, f, ⟨b, b0, fb⟩, hf⟩ := hd χ u t
  have key : ∀ r j k, k ≠ j → f r (c (i j ν)) = 0 ∨ f r (c (i k ν)) = 0 := fun r j' k kj => mul_eq_zero.1 (by_contra fun o => by
    obtain ⟨δ, o⟩ := not_forall.1 (mt MvPowerSeries.ext o)
    obtain ⟨t', ht⟩ := i2 j' k kj
    have t0 : ∀ r, s j' r ≠ s k t' := fun r o => ht ⟨r, o⟩
    obtain ⟨ω, ⟨⟨⟨o1, o2⟩, o3⟩, o4⟩, o5⟩ := (((((gw (VirtuallySolubleAction.mk_holds p (Fin h) Unit (fun _ => f r (c (i j' ν)) * f r (c (i k ν))) 1 δ (by simpa using (map_ne_zero_iff (zC p) ((algebraMap ℚ_[p] ℂ_[p]).injective.comp Subtype.val_injective)).2 o))).1.and
      (gw (conj_kc_one_statement_of_tu tu j u₂ nd (fun e ω ψ => H e ω ψ d) u (l := l.comp (i j')) (l' := l.comp (i k)) (cl.comp (ci _)) (cl.comp (ci _)) (AddMonoidHom.toMultiplicative (.mk' (fun y => ![-y (s j' 0), y (s j' 1)]) fun x y => by simp [add_comm]))
        (show Continuous fun y : Fin h → ℤ_[p] => ![-y (s j' 0), y (s j' 1)] by fun_prop) (Fin.forall_fin_two.2 ⟨(congrArg _ (i0 _)).trans (toAdd.injective (by ext r; fin_cases r <;> simp [(s01 _).symm])),
          (congrArg _ (i1 _)).trans (toAdd.injective (by ext r; fin_cases r <;> simp [s01]))⟩) (k := t') (by
            fin_cases t'
            exacts [(congrArg _ (i0 _)).trans (toAdd.injective (by simpa [Pi.single_apply] using ⟨t0 0, t0 1⟩)), (congrArg _ (i1 _)).trans (toAdd.injective (by simpa [Pi.single_apply] using ⟨t0 0, t0 1⟩))]))).2).and z1).and (hf r).2).and
      (eventually_all.2 fun j => z2 (M (l (i j (Y.c 0)))) ((map_ne_one_iff _ iM).2 (by simp [i0])))).exists
    have cω := IsLocallyConstant.continuous o3
    obtain ⟨v, v1, v2⟩ := exists_ringHom_comp_universal_character u cω
    replace o1 := o1 v v1 fun r => by rw [← v2]; convert show _ = v.toMonoidHom.comp χ _ from (show v (χ _) = _ by rw [u.2 r, map_add, map_one]).symm
    let ψ := (ω.comp M).comp l
    have cψ : Continuous ψ := (cω.comp cM).comp cl
    have mf : v ∘ f r ∘ c ∈ ContinuousTwistedCocycles ψ := Submodule.subset_span ⟨v1.comp ((continuous_and_cocycle_of_mem_Zc₂ (hf r).1).1.comp cc), fun x y => by simp [(continuous_and_cocycle_of_mem_Zc₂ (hf r).1).2, ψ, lM, ← v2]⟩
    obtain ⟨W, w1, w2, w3⟩ := mem_nhds_iff.1 ((((show Continuous fun x => e * x * e⁻¹ by fun_prop).tendsto' 1 1 (by simp)).eventually (o4 v v1 v2)).and (eventually_all.2 fun j =>
      (((qc.comp (continuous_id.prodMk continuous_const)).mul continuous_const).tendsto' 1 1 (show q 1 (a j) * (a j)⁻¹ = 1 by simp)).eventually
        ((O.isOpen.isOpenMap_subtype_val _ ((IsLocallyConstant.comp_continuous (g := ω) o3 (cM.comp cl)).isOpen_fiber 1)).mem_nhds ⟨1, ψ.map_one, rfl⟩)))
    obtain ⟨U, hU⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one w2 w3
    obtain ⟨⟨μ, hμ⟩, hq⟩ := w1 (hU (U.toSubgroup.pow_index_mem z.1))
    have ψν : ∀ j, ψ (i j ν) = 1 := fun j => by simp only [ψ, ν, MonoidHom.comp_apply, map_mul l, map_mul (i j), map_inv]; simp
    have fin : ∀ j', v (f r (c (i j' ν))) ≠ 0 → ∃ x, IsCrossedMapValue Y.T d ((ω.comp M).comp (l.comp (i j'))) x ∧ x ^ U.toSubgroup.index = μ := fun j' o => by
      obtain ⟨x, hx⟩ := exists_universal_ratio_along_character (T := Y.T) (d := d) (l := l.comp (i j')) u (cl.comp (ci j'))
      obtain ⟨v', r'⟩ := exists_ringHom_comp_universal_character u (ω := ω.comp M) (cω.comp cM)
      obtain ⟨Q, q1, q2⟩ := hq j'
      obtain ⟨a1, a2⟩ := iterate_mem_ker_and_crossed_eq_pow_mul cκ (hκ 0) (hκ 1) j (cψ.comp (ci j')) (o5 j') (hx v' _ r'.1 r'.2) (f := (v ∘ f r ∘ c) ∘ i j') (Submodule.subset_span ⟨(continuous_and_cocycle_of_mem_Zc₂ mf).1.comp (ci j'), fun x y => (congrArg _ (map_mul _ x y)).trans ((continuous_and_cocycle_of_mem_Zc₂ mf).2 _ _)⟩) (ψν j') U.toSubgroup.index
      refine ⟨_, hx v' _ r'.1 r'.2, mul_right_cancel₀ o (a2.symm.trans (Eq.trans ?_ (hμ _ (c (Q⁻¹⁻¹ * i j' (κ^[U.toSubgroup.index] ν) * Q⁻¹)) ?_ ((congrArg ω (lM _)).trans (ψν j')))))⟩
      · exact ((crossedHom_inv_conj_of_mem_ker mf Q⁻¹ a1).2.trans (by rw [inv_inv, show ψ Q = 1 from q1, one_mul]; rfl)).symm
      rw [ActionSendsTo, show X.j _ = _ from cj _, show X.j _ = _ from cj _, inv_inv]
      simp only [MulMemClass.coe_mul, InvMemClass.coe_inv, show Q.1 = q _ _ * _ from q2, ha, zn, map_mul, map_inv, qe, id]
      group
    simp only [Finset.univ_unique, Finset.sum_const, Finset.card_singleton, Pi.one_apply, one_mul, one_smul, map_mul, mul_ne_zero_iff] at o1
    obtain ⟨x, x1, x2⟩ := fin _ o1.1
    obtain ⟨x', y1, y2⟩ := fin _ o1.2
    exact o2 (cω.comp cM) x x' x1 y1 _ Subgroup.index_ne_zero_of_finite (x2.trans y2.symm))
  obtain ⟨k, k0, k1⟩ : ∃ k, f 0 (c (i k ν)) = 0 ∧ f 1 (c (i k ν)) = 0 := by
    exact exists_and_of_pairwise_or_fin_three (key 0) (key 1)
  have e0 : D (c (i k ν)) = 0 := (mul_eq_zero.1 ((congrFun fb _).symm.trans (sub_eq_zero.2 (k0.trans k1.symm)))).resolve_left b0
  have e1 : D (c (i k (Y.c 0))) + χ (l (c (i k (Y.c 0)))) * D (c (i k (Y.c 1))) = D (c (i k (Y.c 1))) + χ (l (c (i k (Y.c 1)))) * D (c (i k (Y.c 0))) := by
    have := (continuous_and_cocycle_of_mem_Zc₂ mD).2 (c (i k ν)) (c (i k (Y.c 1)) * c (i k (Y.c 0)))
    rw [e0, show χ.comp l (c (i k ν)) = 1 by simp only [ν, MonoidHom.comp_apply, map_mul l, map_mul (i k), map_mul c, map_inv]; simp, zero_add, one_mul, show _ * (_ * _) = c (i k (Y.c 0)) * c (i k (Y.c 1)) by simp [ν], (continuous_and_cocycle_of_mem_Zc₂ mD).2, (continuous_and_cocycle_of_mem_Zc₂ mD).2] at this
    exact this
  have e2 : ∀ r, (l (c (i k (Y.c 0)))).toAdd r * (l (c (i k (Y.c 1)))).toAdd t = (l (c (i k (Y.c 1)))).toAdd r * (l (c (i k (Y.c 0)))).toAdd t := fun r => by
    have := congrArg (coeff (Finsupp.single r 1)) e1
    simp [coeff_mul, Finsupp.antidiagonal_single, Finset.Nat.antidiagonal_succ, markedExtension_co u r, cD] at this
    linear_combination this
  simp only [lM, i0, i1, map_inv, hM, toAdd_inv, toAdd_ofAdd, Pi.neg_apply, Pi.add_apply] at e2
  generalize cy p K Ω (X.π e) = x at e2
  have nu : x.1 + w (s k 0) + w (s k 1) ≠ 0 := fun o => (PadicInt.norm_units x).not_lt (by
    rw [show x.1 = -(w (s k 0) + w (s k 1)) by linear_combination o, norm_neg]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ((norm_le_pi_norm w _).trans_lt w1) ((norm_le_pi_norm w _).trans_lt w1)))
  have a0 := e2 (s k 0)
  have a1 := e2 (s k 1)
  obtain rfl | t0 := eq_or_ne t (s k 0)
  · simp only [Pi.single_eq_same, Pi.single_eq_of_ne (s01 k), Pi.single_eq_of_ne (s01 k).symm] at a1
    exact (nu (mul_left_cancel₀ x.ne_zero (by linear_combination a1))).elim
  obtain rfl | t1 := eq_or_ne t (s k 1)
  · simp only [Pi.single_eq_same, Pi.single_eq_of_ne (s01 k), Pi.single_eq_of_ne (s01 k).symm] at a0
    exact (nu (mul_left_cancel₀ x.ne_zero (by linear_combination -a0))).elim
  simp only [Pi.single_eq_same, Pi.single_eq_of_ne (s01 k), Pi.single_eq_of_ne t0, Pi.single_eq_of_ne t1] at a0
  exact mul_left_cancel₀ x.ne_zero (by simp only [Pi.zero_apply]; linear_combination -a0)
end ProPGrothendieck.MotivicMarkedExtensions.G
