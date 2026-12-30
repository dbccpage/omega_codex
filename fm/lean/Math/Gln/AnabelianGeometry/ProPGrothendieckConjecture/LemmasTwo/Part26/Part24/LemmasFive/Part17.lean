import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Reduction.Part13
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part24.SecondLemmas.Part04
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part24.LemmasFour.Part13
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part24.LemmasFour.Part02
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.CurvesPositiveCharacteristic.FirstLemmas.Part10
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.CurvesPositiveCharacteristic.FirstLemmas.Part13
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.CurvesPositiveCharacteristic.FirstLemmas.Part16
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.CurvesPositiveCharacteristic.FirstLemmas.Part11
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.CurvesPositiveCharacteristic.FirstLemmas.Part14
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.CurvesPositiveCharacteristic.FirstLemmas.Part02
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.CurvesPositiveCharacteristic.FirstLemmas.Part03
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.CurvesPositiveCharacteristic.Divisors.AdeleMultiplication
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.CurvesPositiveCharacteristic.Coverings.PullbackDegree
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.CurvesPositiveCharacteristic.Coverings.DeckTransformations

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.T1.GoodReductionTowerFrames
open Filter IntermediateField ProPGrothendieck.CurveTowers ProPGrothendieck.CurveTowers.F ProPGrothendieck.CurveTowers.G
open AbsoluteGrothendieck.L0 (Qb)
open AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch (LL IsRiemannGenus)
theorem v3_grp {P R A : Type} [Group P] [Field R] [AddCommMonoid A] (U : Subgroup P) (χ : U →* R) {l : ℕ} (lp : l.Prime) (pw : ∀ u, χ u ^ l = 1) {s₀} (n : χ s₀ ≠ 1) :
    ∃ H ≤ U, (∀ u : U, u.1 ∈ H ↔ χ u = 1) ∧ H.relIndex U = l ∧ (∀ u ∈ U, ∀ w ∈ H, u * w * u⁻¹ ∈ H) ∧ ∀ s : U, s.1 ∉ H → (∀ u : U, ∃ (n : ℕ) (w : U), w.1 ∈ H ∧ u = w * s ^ n) ∧
      ∀ s' : U, s'.1 ∉ H → ∀ f : U → A, (∀ u w : U, w.1 ∈ H → f (w * u) = f u) → ∑ j ∈ Finset.range l, f (s ^ j) = ∑ j ∈ Finset.range l, f (s' ^ j) := by
  classical
  have := Fact.mk lp
  have m : ∀ u : U, u.1 ∈ χ.ker.map U.subtype ↔ χ u = 1 := fun u => Subgroup.mem_map_iff_mem U.subtype_injective
  have pr : ∀ s, χ s ≠ 1 → IsPrimitiveRoot (χ s) l := fun s a => orderOf_eq_prime (pw s) a ▸ IsPrimitiveRoot.orderOf (χ s)
  have e : ∀ u u', χ u = χ u' → ∃ w : U, χ w = 1 ∧ u = w * u' := fun u u' a => ⟨u * u'⁻¹, by rw [map_mul, a, ← map_mul, mul_inv_cancel, map_one], by simp⟩
  refine ⟨χ.ker.map U.subtype, Subgroup.map_subtype_le _, m, ?_, fun u a w b => ?_, fun s a => ⟨fun u => ?_, fun s' a' f c => ?_⟩⟩
  · have r : χ.toHomUnits.range = Subgroup.zpowers (χ.toHomUnits s₀) := le_antisymm (by
      rintro _ ⟨u, rfl⟩
      obtain ⟨i, -, b⟩ := (pr _ n).eq_pow_of_pow_eq_one (pw u)
      exact ⟨i, Units.ext (by simpa using b)⟩) (Subgroup.zpowers_le.2 ⟨_, rfl⟩)
    rw [Subgroup.relIndex, show (χ.ker.map U.subtype).subgroupOf U = χ.toHomUnits.ker from Subgroup.ext fun u => (m u).trans (Units.ext_iff (u := χ.toHomUnits u) (v := 1)).symm, Subgroup.index_ker, r,
      Nat.card_zpowers, ← orderOf_units]
    exact orderOf_eq_prime (pw _) n
  · obtain ⟨w, b, rfl⟩ := b
    exact (m (⟨u, a⟩ * w * ⟨u, a⟩⁻¹)).2 (χ.normal_ker.conj_mem w b _)
  · obtain ⟨i, -, b⟩ := (pr _ (mt (m s).2 a)).eq_pow_of_pow_eq_one (pw u)
    obtain ⟨w, c, d⟩ := e u (s ^ i) (by rw [map_pow, b])
    exact ⟨i, w, (m w).2 c, d⟩
  · have ft : Function.FactorsThrough f χ := fun u u' b => by
      obtain ⟨w, b', rfl⟩ := e u u' b
      exact c _ _ ((m w).2 b')
    have k : ∀ s : U, s.1 ∉ χ.ker.map U.subtype → ∑ j ∈ Finset.range l, f (s ^ j) = ∑ x ∈ Polynomial.nthRootsFinset l (1 : R), Function.extend χ f 0 x := fun s a => by
      have q := pr _ (mt (m s).2 a)
      refine Finset.sum_nbij (fun j => χ s ^ j) (fun j _ => (Polynomial.mem_nthRootsFinset lp.pos _).2 (by rw [← map_pow, pw]))
        (fun i a j b => q.pow_inj (Finset.mem_range.1 a) (Finset.mem_range.1 b)) (fun x b => ?_) fun j _ => by rw [← map_pow, ft.extend_apply]
      obtain ⟨i, b, c⟩ := q.eq_pow_of_pow_eq_one ((Polynomial.mem_nthRootsFinset lp.pos _).1 b)
      exact ⟨i, Finset.mem_range.2 b, c⟩
    rw [k s a, k s' a']
theorem embedding_system_mono {k F : Type} [Field k] [Field F] [Algebra k F] {K : AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch.Dv k F} {S S' : Submodule k F} (s : S ≤ S') (h : CurvesPositiveChar.SubspaceEmbedsCurve K S) : CurvesPositiveChar.SubspaceEmbedsCurve K S' :=
  fun P Q => ⟨(h P Q).1.imp fun _ a => ⟨s a.1, a.2⟩, (h P Q).2.imp fun _ a => ⟨s a.1, a.2⟩⟩
theorem v3_fix {k : Type} [Field k] [IsAlgClosed k] {Y T : CurvesPositiveChar.Fn k} (ψ : Y.F →ₐ[k] T.F) (gl : CurvesPositiveChar.IsGaloisCovering ψ) {x : T.F} (h : ∀ γ : T.F ≃ₐ[k] T.F, (∀ a, γ (ψ a) = ψ a) → γ x = x) : ∃ b, ψ b = x := by
  obtain ⟨m, rfl⟩ := (CurvesPositiveChar.curvePullbackStatement_holds k Y T).1 ψ
  choose u hu using fun V : AbsoluteGrothendieck.ResiduesAndForms.C.Res.Place k Y.F => AbsoluteGrothendieck.ClassGroupPTorsion.C.exists_isUnif_thm V
  have : FiniteDimensional m.ψ.fieldRange T.F := Module.finite_of_finrank_pos (Nat.pos_of_ne_zero ((CurvesPositiveChar.curvePullbackStatement_holds k Y T).2 m u hu).2.1)
  have := IsGalois.of_card_aut_eq_finrank m.ψ.fieldRange T.F ((Nat.card_congr (CurvesPositiveChar.deckMapEquiv m.ψ)).symm.trans gl)
  exact CurvesPositiveChar.mem_range_of_fixed_by_deck _ h
section
variable {p : ℕ} [Fact p.Prime] {X : Fr p} {k : Type} [Field k] [IsAlgClosed k] {ρ : Qb p → k} {ζ : Qb p} {V : OpenNormalSubgroup X.P} (km : Z.TowerLayersStatement) (tl : LayersOverTameLayer) (hζ : IsPrimitiveRoot ζ p)
  (n : ¬ p ∣ V.toSubgroup.index) (rc : CurvesPositiveChar.IsConstantResidueMap ρ) {O : Subgroup X.P} (le : V.toSubgroup ≤ O)
include km tl hζ n rc le
theorem v3_red : ∃ (Y : CurvesPositiveChar.Fn k) (d : Derivation k Y.F Y.F) (r : _) (t : Y.F →ₐ[k] _) (K : _), CurvesPositiveChar.IsResidueFieldOf X.v X.D (fx _ X.T.af O) ρ d r ∧ d (r X.x) = 1 ∧ CurvesPositiveChar.IsDiagonalExpansion (r X.x) t ∧ CurvesPositiveChar.IsDivisorOfDualForm d K ∧
    IsRiemannGenus k Y.F (O.index * (X.g - 1) + 1 : ℕ) ∧ ∀ ξ ∈ fx (Qb p) X.T.af O, ReducesToRegularForm X.v X.D (fx _ X.T.af O) ξ ↔ X.v ξ ≤ 1 ∧ r ξ ∈ LL K := by
  obtain ⟨-, -, gn, ga, -⟩ := km p X ⟨O, Subgroup.isOpen_mono le V.isOpen⟩ _ rfl
  have gd := ((tl p X ζ V hζ n).2 O le).1
  have := ((CurvesPositiveChar.rc_holds p).2 k ρ rc).2.1
  obtain ⟨Y, d, r, R⟩ := CurvesPositiveChar.reductionExists_of_reductionBasicStatement CurvesPositiveChar.rc_holds p _ X.v X.D _ X.odd X.gd.1 X.gd.2.1 _ X.x gn X.gd.2.2.1 gd.1 k ρ rc
  have dx : d (r X.x) = 1 := by rw [(R.1 _ gd.1.1.1 _ gd.1.1.1 gd.1.1.2.1 gd.1.1.2.1).2.2.2, X.gd.2.2.1, residueMap_one R]
  obtain ⟨⟨t, ht⟩, ⟨K, hK⟩, -⟩ := CurvesPositiveChar.hs_holds p k Y d _ dx
  exact ⟨Y, d, r, t, K, R, dx, ht, hK, (CurvesPositiveChar.reductionDivisorsAndGenus_of CurvesPositiveChar.rc_holds CurvesPositiveChar.hs_holds CurvesPositiveChar.rk_holds CurvesPositiveChar.d0_holds CurvesPositiveChar.reductionPointsAndForms_holds p _ X.v X.D _ X.odd X.gd.1 X.gd.2.1 _ X.x gn ga X.gd.2.2.1 gd k ρ Y d r K rc R hK).1,
    (CurvesPositiveChar.reductionPointsAndForms_holds p _ X.v X.D _ X.odd X.gd.1 X.gd.2.1 _ X.x gn ga X.gd.2.2.1 gd k ρ Y d r K rc R hK).2.2⟩
theorem exists_deck_action_on_reduction {Y T : CurvesPositiveChar.Fn k} {d : Derivation k Y.F Y.F} {d' : Derivation k T.F T.F} {r r' K K'} (R : CurvesPositiveChar.IsResidueFieldOf X.v X.D (fx _ X.T.af O) ρ d r) (hK : CurvesPositiveChar.IsDivisorOfDualForm d K)
    (R' : CurvesPositiveChar.IsResidueFieldOf X.v X.D (fx _ X.T.af V.toSubgroup) ρ d' r') (hK' : CurvesPositiveChar.IsDivisorOfDualForm d' K') : ∃ (ψ : Y.F →ₐ[k] T.F) (γ : O →* T.F ≃ₐ[k] T.F), (∀ a ∈ fx (Qb p) X.T.af O, X.v a ≤ 1 → ψ (r a) = r' a) ∧
      CurvesPositiveChar.DerivationExtends (d := d) ψ d' K' ∧ (∀ u, ∀ a ∈ fx (Qb p) X.T.af V.toSubgroup, X.v a ≤ 1 → γ u (r' a) = r' (X.T.af u a)) ∧ ∀ z, (∀ u, γ u z = z) ↔ z ∈ ψ.range := by
  obtain ⟨-, -, gn, ga, gs, -⟩ := km p X ⟨O, Subgroup.isOpen_mono le V.isOpen⟩ _ rfl
  obtain ⟨gd, fe⟩ := (tl p X ζ V hζ n).2 O le
  obtain ⟨ψ, γ, a1, a2, a3, a4, a5⟩ := CurvesPositiveChar.deckGroupsReduce_of_pointsAndForms CurvesPositiveChar.rc_holds CurvesPositiveChar.reductionPointsAndForms_holds p _ X.v X.D _ X.odd X.gd.1 X.gd.2.1 _ X.x gn ga X.gd.2.2.1 gd k ρ Y d r K rc R hK _ T d' r' K' _
    (km p X V.toOpenSubgroup _ rfl).2.2.1 ((tl p X ζ V hζ n).2 _ le_rfl).1 fe R' hK'
  let σ : O →* X.T.KK ≃ₐ[fx (Qb p) X.T.af O] X.T.KK := .mk' (fun u => .ofRingEquiv (f := X.T.af u) fun m => (tower_mem_fixedField_iff X.T _ _).1 m.2 _ u.2) fun a b => AlgEquiv.ext fun z =>
    DFunLike.congr_fun (map_mul X.T.af a.1 b.1) z
  refine ⟨ψ, γ.comp σ, a1, a2, fun u => (a5 (σ u)).2.2, fun z => ⟨fun a => v3_fix ψ a3 fun δ b => ?_, ?_⟩⟩
  · obtain ⟨τ, rfl⟩ := (a4 δ).2 b
    obtain ⟨u, m, e⟩ := gs τ
    exact (show τ = σ ⟨u, m⟩ from AlgEquiv.ext e) ▸ a ⟨u, m⟩
  · rintro ⟨b, rfl⟩ u
    exact (a4 _).1 ⟨_, rfl⟩ b
end
theorem v3_of (km : Z.TowerLayersStatement) (ly : LayerLevelsStatement) (tl : LayersOverTameLayer) (tg : InertiaProPTameLayersGood) (_ : ClassesAndPairing) (ml : FormsModP) (o3 : O3) (v0 : V0) (tx : LevelReducesToLevel) (lb : CurvesPositiveChar.NewOrdinaryPartEmbeds) (ou : CurvesPositiveChar.OrdinaryRootCyclicCovering) : V3 := by
  intro p hp X ζ U hζ n k _ ρ rc ne
  obtain ⟨_, _, -⟩ := (CurvesPositiveChar.rc_holds p).2 k ρ rc
  obtain ⟨Y, d, r, t, K, R, dx, ht, hK, gY, -⟩ := v3_red km tl hζ n rc (le_refl U.toSubgroup)
  have g3 : 3 ≤ U.toSubgroup.index * (X.g - 1) + 1 := by
    obtain ⟨_, _, g2, -⟩ := X.sq.2 ⊤ p hp.out
    have i0 : U.toSubgroup.index ≠ 0 := fun e => n (e ▸ dvd_zero p)
    have i1 := mt Subgroup.index_eq_one.1 ne
    rw [show (⊤ : OpenSubgroup X.P).toSubgroup.index = 1 from Subgroup.index_top] at g2
    have : 2 * 1 ≤ U.toSubgroup.index * (X.g - 1) := Nat.mul_le_mul (by omega) (by omega)
    omega
  filter_upwards [lb p k Y d _ dx _ t K gY ht hK g3, v0 p X ζ U hζ n k ρ rc ne, eventually_gt_atTop p] with l lb v0 pl lp T d' r' K' R' hK'
  have pn : ¬ p ∣ l := fun a => pl.ne ((Nat.prime_dvd_prime_iff_eq hp.out lp).1 a)
  have l0 : (l : k) ≠ 0 := mt (CharP.cast_eq_zero_iff k p l).1 pn
  have := U.isNormal'
  obtain ⟨y1, y2, -⟩ := ly p X U.toOpenSubgroup l _ lp.ne_zero rfl
  obtain ⟨V, hV⟩ : ∃ V : OpenNormalSubgroup X.P, V.toSubgroup = Lw U.toSubgroup l := ⟨⟨⟨_, y1⟩, normal_levelKernel⟩, rfl⟩
  have VU : V.toSubgroup ≤ U.toSubgroup := hV ▸ Lw_le_self
  have n' : ¬ p ∣ V.toSubgroup.index := by
    rw [← Subgroup.relIndex_mul_index VU, hV, y2, hp.out.dvd_mul]
    exact not_or.2 ⟨fun a => pn (hp.out.dvd_of_dvd_pow a), n⟩
  have fu := tx p X ζ U hζ n k ρ rc l pn Y d r K R hK T d' r' K' R' hK'
  replace v0 := v0 lp
  rw [← hV] at R' v0 ⊢
  obtain ⟨ψ, γ, a1, a2, a3, a4⟩ := exists_deck_action_on_reduction km tl hζ n' rc VU R hK R' hK'
  replace fu := fu ψ a1
  refine embedding_system_mono (Submodule.span_le.2 ?_) (lb lp T ψ d' K' a2 fu)
  rintro h ⟨hL, y, oy, hy⟩
  have y0 : y ≠ 0 := fun e => oy.1 (e ▸ zero_mem _)
  have pw : ∀ u, (γ u y / y) ^ l = 1 := fun u => by rw [div_pow, ← map_pow, (a4 _).2 oy.2.1, div_self (pow_ne_zero _ y0)]
  have : NeZero (l : k) := ⟨l0⟩
  have : NeZero l := ⟨lp.ne_zero⟩
  obtain ⟨ω, hω⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot k l
  let χ : U.toSubgroup →* T.F := ⟨⟨fun u => γ u y / y, by simp [y0]⟩, fun a b => by
    obtain ⟨i, -, e⟩ := (hω.map_of_injective (algebraMap k T.F).injective).eq_pow_of_pow_eq_one (pw b)
    have e' := (div_eq_iff y0).1 e.symm
    simp only [map_mul, AlgEquiv.mul_apply, e', map_pow, AlgEquiv.commutes]
    field_simp⟩
  obtain ⟨s₀, n₀⟩ := not_forall.1 (mt (a4 y).1 oy.1)
  obtain ⟨H, HU, hm, ix, cj, gn⟩ := v3_grp (A := ℤ_[p]) U.toSubgroup χ lp pw (s₀ := s₀) (mt (div_eq_one_iff_eq y0).1 n₀)
  replace hm : ∀ u : U.toSubgroup, u.1 ∈ H ↔ γ u y = y := fun u => (hm u).trans (div_eq_one_iff_eq y0)
  have VH : V.toSubgroup ≤ H := fun u m => (hm ⟨u, VU m⟩).2 (by
    obtain ⟨a, b, c, rfl⟩ := R'.2.2 y
    rw [a3 _ a b c, (tower_mem_fixedField_iff X.T _ _).1 b _ m])
  have li : IsLineSubgroup X U.toSubgroup V.toSubgroup l H := ⟨VH, HU, ix⟩
  have LH : fx (Qb p) X.T.af H ≤ fx (Qb p) X.T.af V.toSubgroup := adjoin.mono _ _ _ fun _ m d k => m d (VH k)
  have mv : ∀ u ∈ U.toSubgroup, ∀ a ∈ fx (Qb p) X.T.af H, X.T.af u a ∈ fx (Qb p) X.T.af H ∧ X.v (X.T.af u a) = X.v a := fun u m a b =>
    ⟨(tower_mem_fixedField_iff X.T _ _).2 fun w o => by
      have := (tower_mem_fixedField_iff X.T _ _).1 b _ (cj _ (inv_mem m) w o)
      rw [inv_inv, map_mul, map_mul, map_inv] at this
      exact (X.T.af u).symm_apply_eq.1 this, (towerAction_mem_and_valuation_eq ((tl p X ζ V hζ n').2 ⊤ le_top).2 u a (LH b)).2⟩
  obtain ⟨Z, d₁, r₁, -, K₁, R₁, -, -, hK₁, gZ, rp⟩ := v3_red km tl hζ n' rc VH
  obtain ⟨ψ₂, γ₂, b1, b2, b3, b4⟩ := exists_deck_action_on_reduction km tl hζ n' rc VH R₁ hK₁ R' hK'
  have i₂ : Function.Injective ψ₂ := ψ₂.toRingHom.injective
  have gg : ∀ (u : H) z, γ₂ u z = γ ⟨u, HU u.2⟩ z := fun u z => by
    obtain ⟨a, b, c, rfl⟩ := R'.2.2 z
    rw [a3 _ a b c, b3 _ a b c]
  have fH : ∀ u : U.toSubgroup, u.1 ∈ H → ∀ z, γ u (ψ₂ z) = ψ₂ z := fun u m z => (gg ⟨u, m⟩ _).symm.trans ((b4 _).2 ⟨z, rfl⟩ _)
  obtain ⟨φ, rfl⟩ : ∃ φ : Y.F →ₐ[k] Z.F, ψ₂.comp φ = ψ := ⟨(AlgEquiv.ofInjective ψ₂ i₂).symm.toAlgHom.comp (ψ.codRestrict _ fun z => (b4 _).1 fun u => (gg u _).trans ((a4 _).2 ⟨z, rfl⟩ _)),
    AlgHom.ext fun z => congrArg Subtype.val ((AlgEquiv.ofInjective ψ₂ i₂).apply_symm_apply _)⟩
  obtain ⟨y, rfl⟩ := (b4 y).1 fun u => (gg u y).trans ((hm _).1 u.2)
  have sl : ∀ s : U.toSubgroup, (s ^ l).1 ∈ H := fun s => VH (hV ▸ pow_mem_levelKernel s.2)
  have key : ∀ s ∈ U.toSubgroup, s ∉ H → ∃ δ : Z.F ≃ₐ[k] Z.F, (∀ a ∈ fx (Qb p) X.T.af H, X.v a ≤ 1 → δ (r₁ a) = r₁ (X.T.af s a)) ∧ (∀ a, d₁ a ∈ CurvesPositiveChar.TraceZeroRegularForms K₁ δ l → d₁ a = 0) ∧
      l * AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch.dm k (CurvesPositiveChar.TraceZeroRegularForms K₁ δ l) = (l - 1) * (H.index * (X.g - 1)) ∧ h ∈ ψ₂ '' CurvesPositiveChar.TraceZeroRegularForms K₁ δ l := fun s m o => by
    obtain ⟨δ, c1, c2⟩ := v0 H li s m o Z d₁ r₁ K₁ R₁ hK₁
    have c3 : ∀ z, ψ₂ (δ z) = γ ⟨s, m⟩ (ψ₂ z) := fun z => by
      obtain ⟨a, b, c, rfl⟩ := R₁.2.2 z
      rw [c1 a b c, b1 a b c, a3 _ a (LH b) c, b1 _ (mv s m a b).1 ((mv s m a b).2.trans_le c)]
    have c4 : ∀ (i : ℕ) z, ψ₂ ((δ ^ i) z) = γ (⟨s, m⟩ ^ i) (ψ₂ z) := fun i => by
      induction i with
      | zero => simp
      | succ i e => exact fun z => by rw [pow_succ, pow_succ, map_mul, AlgEquiv.mul_apply, AlgEquiv.mul_apply, e, c3]
    obtain ⟨-, c5, c6⟩ := ou p k Y d _ dx _ t K gY ht hK Z T φ ψ₂ d₁ K₁ d' K' δ l _ y lp l0 gZ ⟨fun a => i₂ ((b2.1 _).symm.trans (a2.1 a)), hK₁⟩ b2 fu
      (AlgEquiv.ext fun z => i₂ ((c4 l z).trans (fH _ (sl _) z))) (fun b => ⟨fun e => by
        obtain ⟨a, e'⟩ := (a4 (ψ₂ b)).1 fun u => by
          obtain ⟨i, w, w1, rfl⟩ := (gn ⟨s, m⟩ o).1 u
          rw [map_mul, AlgEquiv.mul_apply, ← c4, show (δ ^ i) b = b from (MulAction.stabilizer (Z.F ≃ₐ[k] Z.F) b).pow_mem (x := δ) e i, fH w w1]
        exact ⟨a, i₂ e'⟩, fun ⟨a, e⟩ => i₂ ((c3 b).trans ((a4 _).2 ⟨a, congrArg ψ₂ e⟩ _))⟩) oy
    exact ⟨δ, c1, c5, c2, c6 h hL hy⟩
  have gh : NoNewExactForm X U.toSubgroup V.toSubgroup l H := ⟨li, fun s m o G G1 G2 G3 G4 => by
    obtain ⟨δ, c1, c2, -⟩ := key s m o
    obtain ⟨e1, e2⟩ := (rp _ G3.1).1 G3
    have e3 := (R₁.1 G G1 G G1 G2 G2).2.2.2
    have e4 : ∀ j : ℕ, X.T.af (s ^ j) (X.D G) ∈ fx (Qb p) X.T.af H ∧ X.v (X.T.af (s ^ j) (X.D G)) ≤ 1 := fun j =>
      (mv _ (pow_mem m j) _ G3.1).imp_right fun a => a.trans_le e1
    have e5 : ∀ j : ℕ, (δ ^ j) (r₁ (X.D G)) = r₁ (X.T.af (s ^ j) (X.D G)) := fun j => by
      induction j with
      | zero => simp
      | succ j e => rw [pow_succ', pow_succ', map_mul, AlgEquiv.mul_apply, RingAut.mul_apply, e, c1 _ (e4 j).1 (e4 j).2]
    obtain ⟨e6, e7⟩ := residueMap_finset_sum R₁ X.gd.1 (Finset.range l) _ e4
    refine (residueMap_eq_zero_iff R₁ G3.1 e1).1 (e3 ▸ c2 _ (e3 ▸ ⟨e2, ?_⟩))
    simp only [e5]
    exact e7.symm.trans ((residueMap_eq_zero_iff R₁ (sum_mem fun j _ => (e4 j).1) e6).2 G4)⟩
  obtain ⟨s, s1, s2⟩ := ((tg p X).2 V n').2 s₀
  have sU : s ∈ U.toSubgroup := inv_mem_iff.1 ((mul_mem_cancel_left s₀.2).1 (VU s2))
  have sH : s ∉ H := fun a => n₀ ((hm s₀).1 ((mul_mem_cancel_right (inv_mem a)).1 (VH s2)))
  obtain ⟨δ, c1, c2, c3, w, w1, rfl⟩ := key s sU sH
  let N : Submodule ℤ_[p] (H → ℤ_[p]) :=
    { carrier := NormZeroClasses X H s l
      zero_mem' := ⟨zero_mem _, fun _ _ => by simp⟩
      add_mem' := fun a b => ⟨add_mem a.1 b.1, fun z e => by simp only [Pi.add_apply, Finset.sum_add_distrib, a.2 z e, b.2 z e, add_zero]⟩
      smul_mem' := fun c _ a => ⟨Submodule.smul_mem _ c a.1, fun z e => by simp only [Pi.smul_apply, ← Finset.smul_sum, a.2 z e, smul_zero]⟩ }
  have sp := (o3 p X ζ V hζ n' k ρ rc H s l VH lp s1 (fun a => ⟨cj s sU a, fun b => by simpa [mul_assoc] using cj _ (inv_mem sU) _ b⟩) sH (sl ⟨s, sU⟩) Z d₁ r₁ K₁ R₁ hK₁ δ c1 c2 c3 N
    (N ⊓ ⨅ d : H, ⨅ _ : d.1 ∈ X.TowerInertiaSet X.v, LinearMap.ker (LinearMap.proj d)) rfl fun E => by simp [Submodule.mem_iInf]).2.2.1 w1
  refine (Submodule.mem_comap (f := ψ₂.toLinearMap)).1 (Submodule.span_le.2 ?_ sp)
  rintro _ ⟨ξ, ⟨E, E1, E2⟩, rfl⟩
  obtain ⟨x1, x2, -⟩ := (ml p X ζ V hζ n' k ρ rc H VH E E1.1).2 ξ E2
  refine Submodule.subset_span ⟨ξ, ⟨E ∘ Subgroup.inclusion VH, Submodule.subset_span (Set.mem_biUnion gh ⟨VH, E, fun s' m o => ⟨E1.1, fun z e => ?_⟩, rfl⟩),
    E2.imp fun y a => ⟨a.1, fun d => a.2.1 (Subgroup.inclusion VH d), a.2.2⟩⟩, (b1 ξ x1 x2).symm⟩
  let f : U.toSubgroup → H := fun u => ⟨u * z 0 * u.1⁻¹, cj _ u.2 _ (z 0).2⟩
  have zj : ∀ j, z j = f (⟨s', m⟩ ^ j) := fun j => Subtype.ext (by
    induction j with
    | zero => simp [f]
    | succ j i => simp [e, i, f, pow_succ', mul_assoc])
  have := (gn ⟨s', m⟩ o).2 ⟨s, sU⟩ sH (E ∘ f) fun u w b => by
    have := (mem_homClassModule_iff.1 E1.1).2 (f (w * u)) ⟨w, b⟩
    rw [show f (w * u) * ⟨w, b⟩ = ⟨w, b⟩ * f u from Subtype.ext (by simp [f, mul_assoc]), (mem_homClassModule_iff.1 E1.1).2, add_comm] at this
    exact (add_right_cancel this).symm
  rw [Finset.sum_congr rfl fun j _ => congrArg E (zj j)]
  have e0 := E1.2 (fun j => f ((⟨s, sU⟩ : U.toSubgroup) ^ j)) fun j => by simp [f, pow_succ', mul_assoc]
  exact this.trans e0
end ProPGrothendieck.MotivicMarkedExtensions.T1.GoodReductionTowerFrames
