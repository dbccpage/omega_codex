import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.ProperCurves.PointsOnCurve

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open Filter MvPolynomial ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.SurfaceActionLimitTower ProPGrothendieck.SurfaceActionLimitTower.J ProPGrothendieck.SurfaceActionLimitTower.GeometricIsomorphismCriterion
open scoped Pointwise Matrix Classical
variable {p : ℕ} [Fact p.Prime] {X : ClosedCurveField p} {Y : ClosedProPSurfaceGroup p} {t B J} {π : X.Au → Y.Q} {h : ℕ} {x : Ix h → Y.Q}
theorem p5_lin (mp : IsUnramifiedContinuousMap X t B J π) {O : Subgroup Y.Q} (hx : Y.IsSurfaceSystemOf O x) : ∃ Φ : (Ix h → ℂ_[p]) →ₗ[ℂ_[p]] (X.PP t Bᶜ → ℂ_[p]), (∀ α, CocycleForm X t B π 1 (NodalCurveWithGroup.hm O x α) = Φ α) ∧ (∀ α, IsSumOfFunctionValues X t B (Φ α)) ∧
    ∀ l, NodalCurveWithGroup.IsCharacterCocyclePair O 1 l → CocycleForm X t B π 1 l = Φ (l ∘ x) := by
  have hm := zc_hm_and_hm_comp weightCriterion_sy_holds hx
  have C := (co_holds p X Y.odd t B J Y.Q π mp ⟨O, hx.1⟩).2 1
  have uq : ∀ l, NodalCurveWithGroup.IsCharacterCocyclePair O 1 l → CocycleForm X t B π 1 l = CocycleForm X t B π 1 (NodalCurveWithGroup.hm O x (l ∘ x)) := fun l z => (C l z).1 _ _ (fun _ _ => rfl) fun u hu => (hm_comp_apply_of_zc weightCriterion_sy_holds hx z hu).symm
  have ad : ∀ (a : ℂ_[p]) α β, CocycleForm X t B π 1 (NodalCurveWithGroup.hm O x (a • α + β)) = a • CocycleForm X t B π 1 (NodalCurveWithGroup.hm O x α) + CocycleForm X t B π 1 (NodalCurveWithGroup.hm O x β) := fun a α β => by
    rw [← (C _ (hm α).1).2.1 a _ (hm β).1, uq _ (d1_lin a (hm α).1 (hm β).1)]
    congr 2
    exact congrArg₂ (a • · + ·) (hm α).2.symm (hm β).2.symm
  have z : CocycleForm X t B π 1 (NodalCurveWithGroup.hm O x 0) = 0 := by simpa using ad 1 0 0
  exact ⟨⟨⟨fun α => CocycleForm X t B π 1 (NodalCurveWithGroup.hm O x α), fun α β => by simpa using ad 1 α β⟩, fun a α => by simpa [z] using ad a α 0⟩, fun _ => rfl, fun α => (C _ (hm α).1).2.2.1 rfl, uq⟩
theorem p5_lev (mp : IsUnramifiedContinuousMap X t B J π) {Φ : (Ix h → ℂ_[p]) →ₗ[ℂ_[p]] (X.PP t Bᶜ → ℂ_[p])} (cf : ∀ α, IsSumOfFunctionValues X t B (Φ α)) {F M F'} (F0 : F ≠ 0) (pu : IsNormalisedPullback F M F') (su : Function.Surjective M.mulVec)
    {α : Fin h → _} (hα : ∀ i, M *ᵥ α i = Pi.single i 1) (H : InfinitelyManyParameterValues X t B fun V => ∀ a b, Φ a V = 0 → Φ b V = 0 → NodalCurveReduction.e2 F' a b = 0) : (∀ β V, Φ β V = ∑ i, (M *ᵥ β) i * Φ (α i) V) ∧
    InfinitelyManyParameterValues X t B fun V => ∀ a b : Fin h → ℂ_[p], ∑ i, a i * Φ (α i) V = 0 → ∑ i, b i * Φ (α i) V = 0 → eval (Sum.elim a b) (map (algebraMap _ ℂ_[p]) F) = 0 := by
  obtain ⟨u, hu, hF⟩ := eval_eq_mul_eval_of_isNormalisedPullback pu
  have k0 : ∀ γ, M *ᵥ γ = 0 → Φ γ = 0 := fun γ e => (zeros_lemma_holds p X Y.odd t B mp.rc.1 mp.rc.2.1).1 _ (cf γ) (H.mono (by
    rintro _ ⟨V, hV, rfl⟩
    refine ⟨V, by_contra fun n => F0 (map_injective _ (algebraMap _ ℂ_[p]).injective ((MvPolynomial.funext fun y => ?_).trans (map_zero _).symm)), rfl⟩
    have : ∀ a, ∃ a', M *ᵥ a' = a ∧ Φ a' V = 0 := su.forall.2 fun a => ⟨a - (Φ a V / Φ γ V) • γ, by simp [Matrix.mulVec_sub, Matrix.mulVec_smul, e], by simp [n]⟩
    obtain ⟨a, a1, a2⟩ := this (y ∘ .inl)
    obtain ⟨b, b1, b2⟩ := this (y ∘ .inr)
    have := (mul_eq_zero.1 ((hF a b).symm.trans (hV a b a2 b2))).resolve_left hu
    rwa [a1, b1, Sum.elim_comp_inl_inr, ← map_zero (eval y)] at this))
  have key : ∀ β V, Φ β V = ∑ i, (M *ᵥ β) i * Φ (α i) V := fun β V => by
    have : Φ (β - ∑ i, (M *ᵥ β) i • α i) = 0 := k0 _ (by
      rw [Matrix.mulVec_sub, Matrix.mulVec_sum]
      simp only [Matrix.mulVec_smul, hα]
      exact sub_eq_zero.2 (pi_eq_sum_univ' _))
    rw [map_sub, sub_eq_zero, map_sum] at this
    simp only [this, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  refine ⟨key, H.mono ?_⟩
  rintro _ ⟨V, hV, rfl⟩
  refine ⟨V, fun a b ha hb => ?_, rfl⟩
  obtain ⟨a, rfl⟩ := su a
  obtain ⟨b, rfl⟩ := su b
  exact (mul_eq_zero.1 ((hF a b).symm.trans (hV a b (by rw [key]; exact ha) (by rw [key]; exact hb)))).resolve_left hu
theorem isNonconstantMapToCurve_of_minor_ne_zero (mp : IsUnramifiedContinuousMap X t B J π) {I : Type} {b : I → X.PP t Bᶜ → ℂ_[p]} {g : I → X.Ω} (g1 : ∀ j, ∀ V ∈ X.PP t Bᶜ, g j ∈ V)
    (sp : ∀ f : MvPolynomial (I × X.PP t Bᶜ) (Qb p), aeval b.uncurry f = 0 → eval (fun u => X.ev u.2 (g u.1)) f = 0) (w : Fin h → I) {F}
    (H : InfinitelyManyParameterValues X t B fun V => ∀ a c : Fin h → ℂ_[p], ∑ i, a i * b (w i) V = 0 → ∑ i, c i * b (w i) V = 0 → eval (Sum.elim a c) (map (algebraMap _ ℂ_[p]) F) = 0) {i j} {V W : X.PP t Bᶜ}
    (e : X.ev V (g (w i)) * X.ev W (g (w j)) - X.ev W (g (w i)) * X.ev V (g (w j)) ≠ 0) : IsNonconstantMapToCurve X t B F (g ∘ w) := by
  have := Module.Finite.span_of_finite (Qb p) (Set.finite_range (g ∘ w))
  exact ⟨two_le_finrank_of_ev_minor_ne_zero V.2.1 W.2.1 ⟨g1 _ _ V.2, g1 _ _ V.2, g1 _ _ W.2, g1 _ _ W.2⟩ e _ (Submodule.subset_span ⟨i, rfl⟩) (Submodule.subset_span ⟨j, rfl⟩),
    iz_of_imp_off_zeros Y.odd mp.rc.1 H (u := g (w i)) (fun z => e (by rw [z, place_ev_zero V.2.1, place_ev_zero W.2.1]; simp)) fun V e n => ⟨fun _ => g1 _ _ V.2, mem_zs_of_eval_map_eq_zero sp (fun j => (w j, V)) _ e i n⟩⟩
theorem p5_le [Algebra SeriesGrowthTranscendence.Ab ℂ_[p]] {A A₁ : Cu X Y.Q} {O : Subgroup Y.Q} (hx : Y.IsSurfaceSystemOf O x) (ek : ∀ ζ : CharacterSpace₂ p O, IsNontrivialFiniteOrder ζ → A.HaveEqualCocycleKernels O A₁ ζ.1) {m} {ζ : Ix h → SeriesGrowthTranscendence.Ab} (hζ : ζ ∈ PrimePowerTorsionTuples p m) (n : ζ ≠ 1) :
    CocycleValueSpan₂ X A.t A.B A.π O x ζ ≤ CocycleValueSpan₂ X A₁.t A₁.B A₁.π O x ζ := by
  refine Submodule.span_mono ?_
  rintro w ⟨ψ, c, z, e1, e2, e3⟩
  have e : ∀ u ∈ O, (O : Set Y.Q).indicator ψ u = ψ u := fun u => Set.indicator_of_mem (f := ψ)
  have z' := d1_mono le_rfl z e
  have z1 : NodalCurveWithGroup.IsCharacterCocyclePair O (ψ ^ p ^ m) 0 := ⟨z.1.pow _, continuousOn_const, by simp [z.2.2.1], fun a ha b hb => by simp [(z.2.2.2 a ha b hb).1, mul_pow]⟩
  have k := (((weightCriterion_sy_holds p Y O).2 h x hx).2.2.1 _ _ _ _ z1 zc_one_zero (funext fun i => show ψ (x i) ^ p ^ m = 1 by
    rw [show ψ (x i) = _ from congrFun e1 i, Function.comp, ← map_pow, hζ i, map_one])).1
  obtain ⟨i, hi⟩ := Function.ne_iff.1 n
  have xo : x i ∈ O := by obtain ⟨-, z, z1, -⟩ := hx; rw [z1]; exact (z i).2
  have C := fun A : Cu X Y.Q => ((co_holds p X Y.odd _ _ _ Y.Q _ A.mp ⟨O, hx.1⟩).2 _ c z').1 ψ c e fun _ _ => rfl
  exact ⟨ψ, c, z, e1, e2, (C A₁).symm.trans ((ek ⟨_, ⟨z'.1, continuousOn_const, z'.2.2.1, fun a ha b hb => ⟨(z'.2.2.2 a ha b hb).1, by simp⟩⟩, fun u => Set.indicator_of_notMem (f := ψ)⟩
    ⟨⟨m, fun u hu => (congrArg (· ^ p ^ m) (e u hu)).trans (k hu)⟩, _, xo, fun q => hi ((algebraMap _ ℂ_[p]).injective ((congrFun e1 i).symm.trans (((e _ xo).symm.trans q).trans (map_one _).symm)))⟩ c z').1 ((C A).trans e3))⟩
theorem p5_h3 {G : Type} [Group G] {r : Y.Q →* G} (ly : IsDeepLayerWithGenerators p Y.g r x) : 3 ≤ h := by
  obtain ⟨pp, -, -, -, a, -, -, m, -, -, -, -, -, -, -, b, -⟩ := ly.2.2.2.2
  have c : (0 : ℤ) < m - 2 := (pos_iff_pos_of_mul_pos (b ▸ a)).1 (by have := pp.pos; positivity)
  have : 2 ^ 3 ≤ p ^ m := (Nat.pow_le_pow_left pp.two_le 3).trans (Nat.pow_le_pow_right pp.pos (by omega))
  zify at this
  nlinarith
theorem exists_iterate_eq_id_of_two_le_genus (arp : AR') (hp : p ≠ 2) {K : Type} [Field K] [Algebra (Qb p) K] (i : K →ₐ[Qb p] X.Ω) {L : IntermediateField (Qb p) K} {g} (gn : IsFunctionFieldOfGenus (Qb p) L g) (g2 : 2 ≤ g) :
    ∃ m ≠ 0, ∀ η : L →ₐ[Qb p] L, ∀ z, η^[m] z = z := by
  obtain ⟨m, m0, hm⟩ := arp p X hp (L.map i) _ (genus_transport_of_ringEquiv Function.surjective_id (L.equivMap i).toRingEquiv (L.equivMap i).commutes gn) g2
  refine ⟨m, m0, fun η z => ?_⟩
  have e := L.equivMap i
  have := hm ((e.toAlgHom.comp η).comp e.symm.toAlgHom) (e z)
  rw [← Function.Semiconj.iterate_right (f := e) (ga := η) (fun y => by simp) m z] at this
  exact e.injective this
theorem p5_bi {k K I : Type} [Field k] [Field K] [Algebra k K] {y : I → K} {z : I → k} (sp : ∀ f : MvPolynomial I k, aeval y f = 0 → eval z f = 0) {u : I} {v w : Fin h → I}
    (e : y u = ∑ i, y (v i) * y (w i)) : z u = ∑ i, z (v i) * z (w i) := by
  have := sp (.X u - ∑ i, .X (v i) * .X (w i)) (by simp [e])
  rw [map_sub, map_sum, sub_eq_zero, eval_X] at this
  exact this.trans (Finset.sum_congr rfl fun i _ => (map_mul (eval z) _ _).trans (by rw [eval_X, eval_X]))
def p5_d {R : Type} [CommRing R] (N : Matrix (Fin h) (Fin h) R) (o : Fin h) : Matrix (Fin h) (Fin h) R := N - N o o • 1
theorem pow_eq_scalar_of_minors_ne_zero (mp : IsUnramifiedContinuousMap X t B J π) {T : BranchedGaloisCover (Qb p) Y.Q} {G : Type} [Group G] [Fintype G] {r : Y.Q →* G} {w : Fin h → T.KK} {ρ F} (w2 : C.IsLinearSystemWithForm T r w ρ F) {m}
    (hm : ∀ η : C.rt T w →ₐ[Qb p] C.rt T w, ∀ z, η^[m] z = z) {Φ Ψ : Fin h → X.PP t Bᶜ → ℂ_[p]} (a2 : ∀ i, IsSumOfFunctionValues X t B (Φ i)) (b2 : ∀ i, IsSumOfFunctionValues X t B (Ψ i)) {n : Matrix (Fin h) (Fin h) ℂ_[p]}
    (hn : ∀ i V, Ψ i V = ∑ j, n j i * Φ j V)
    (a5 : InfinitelyManyParameterValues X t B fun V => ∀ a b : Fin h → ℂ_[p], ∑ i, a i * Φ i V = 0 → ∑ i, b i * Φ i V = 0 → eval (Sum.elim a b) (map (algebraMap _ ℂ_[p]) F) = 0)
    (b6 : InfinitelyManyParameterValues X t B fun V => ∀ a b : Fin h → ℂ_[p], ∑ i, a i * Ψ i V = 0 → ∑ i, b i * Ψ i V = 0 → eval (Sum.elim a b) (map (algebraMap _ ℂ_[p]) F) = 0)
    (l3 : ∃ i j V W, Φ i V * Φ j W - Φ i W * Φ j V ≠ 0) (l4 : ∃ i j V W, Ψ i V * Ψ j W - Ψ i W * Ψ j V ≠ 0) (o) : n ^ m = (n ^ m) o o • 1 := by
  refine Matrix.ext fun i' j' => by_contra fun ne => ?_
  obtain ⟨i₀, j₀, V₀, W₀, m₀⟩ := l3
  obtain ⟨i₁, j₁, V₁, W₁, m₁⟩ := l4
  let N : Matrix (Fin h) (Fin h) (MvPolynomial (((Fin h ⊕ Fin h) ⊕ Fin h × Fin h) × X.PP t Bᶜ) (Qb p)) := .of fun i j => .X (.inr (i, j), V₀)
  have ev : ∀ {R : Type} [CommRing R] (φ : _ →+* R), φ (p5_d (N ^ m) o i' j') = p5_d (N.map φ ^ m) o i' j' := fun φ => by
    have : N.map φ ^ m = (N ^ m).map φ := (map_pow φ.mapMatrix N m).symm
    simp [p5_d, this, Matrix.one_apply, apply_ite φ]
  obtain ⟨g, g1, g2, sp⟩ := sq_of countableConstantsSpecialise_holds p X Y.odd t B ((Fin h ⊕ Fin h) ⊕ Fin h × Fin h) (Sum.elim (Sum.elim Φ Ψ) fun u _ => n u.1 u.2)
    ((.X (.inl (.inl i₀), V₀) * .X (.inl (.inl j₀), W₀) - .X (.inl (.inl i₀), W₀) * .X (.inl (.inl j₀), V₀)) *
      (.X (.inl (.inr i₁), V₁) * .X (.inl (.inr j₁), W₁) - .X (.inl (.inr i₁), W₁) * .X (.inl (.inr j₁), V₁)) * p5_d (N ^ m) o i' j')
    (by
      rintro ((i | i) | u)
      exacts [a2 _, b2 _, ⟨1, fun _ => n u.1 u.2, 1, fun V => ⟨fun _ => one_mem _, by simp [placeValue_one V.2.1, coe_eq_algebraMap_padicComplex]⟩⟩])
    (by
      rw [map_mul, map_mul]
      refine mul_ne_zero (mul_ne_zero (by simpa using m₀) (by simpa using m₁)) ((ev (AlgHom.toRingHom _)).trans_ne ?_)
      exact (congrArg (fun a => p5_d (a ^ m) o i' j') (Matrix.ext fun i j => by simp [N])).trans_ne (sub_ne_zero.2 ne : p5_d (n ^ m) o i' j' ≠ 0))
  rw [map_mul, map_mul, ev, mul_ne_zero_iff, mul_ne_zero_iff] at g2
  simp only [map_sub, map_mul, eval_X] at g2
  obtain ⟨-, θ, e⟩ := i3_holds p X Y.odd _ _ Y T G r h w ρ F _ mp.rc.1 w2 (isNonconstantMapToCurve_of_minor_ne_zero mp g1 sp (.inl ∘ .inl) a5 g2.1.1)
  obtain ⟨-, θ', e'⟩ := i3_holds p X Y.odd _ _ Y T G r h w ρ F _ mp.rc.1 w2 (isNonconstantMapToCurve_of_minor_ne_zero mp g1 sp (.inl ∘ .inr) b6 g2.1.2)
  refine g2.2 (congrFun₂ (sub_eq_zero.2 (p5_sc w2.1 o rfl hm _ _ θ θ' e fun a b z q => (e' a b z q).trans ?_)) i' j')
  have gg : ∀ i, g (.inl (.inr i)) = ∑ j, X.ev V₀ (g (.inr (j, i))) • g (.inl (.inl j)) := fun i => eq_sum_smul_of_forall_ev_eq Y.odd mp.rc.1 (zeros_lemma_holds p X Y.odd _ _ mp.rc.1 mp.rc.2.1).2.1 fun V =>
    ⟨g1 _ _ V.2, fun _ => g1 _ _ V.2, p5_bi sp (u := (.inl (.inr i), V)) (v := fun j => (.inr (j, i), V₀)) (w := fun j => (.inl (.inl j), V)) (hn i V)⟩
  congr 1 <;>
  · simp only [Function.comp, gg, N, Matrix.mulVec, dotProduct, Matrix.map_apply, Matrix.of_apply, eval_X, Finset.sum_smul, Finset.smul_sum, smul_smul]
    exact Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by rw [mul_comm])
theorem p5_one (arp : AR') [Algebra SeriesGrowthTranscendence.Ab ℂ_[p]] {A : Cu X Y.Q} {S : NodalCurveWithGroup p Y.Q Y.g} (K : ∀ (O : OpenSubgroup Y.Q) n (x : Ix n → _), Y.IsSurfaceSystemOf O.toSubgroup x →
    Dim p (S.CocycleValueSpan O.toSubgroup x) ∧ ∀ l, NodalCurveWithGroup.IsCharacterCocyclePair O.toSubgroup 1 l → (l ∘ x ∈ S.CocycleValueSpan O.toSubgroup x 1 ↔ A.bz 1 l = 0)) {T : BranchedGaloisCover (Qb p) Y.Q} {i : T.KK →ₐ[Qb p] S.X.Ω} {u D D'} (H : isSmoothFibreTower i u D D')
    {G : Type} [Group G] [Fintype G] {r : Y.Q →* G} (ly : IsDeepLayerWithGenerators p Y.g r x) (ch : SubgroupLayerCondition r.ker) (nh : ∀ ω : Fin h → T.KK, C.SpansRegularForms T r ω u → C.rt T ω = fx (Qb p) T.af r.ker) (κ : MulAut Y.Q) (A₁ : Cu X Y.Q)
    (cκ : Continuous κ) (cm : A₁.IsComposedWith A κ) (ek : ∀ ζ : CharacterSpace₂ p r.ker, IsNontrivialFiniteOrder ζ → A.HaveEqualCocycleKernels r.ker A₁ ζ.1) : ∃ m ≠ 0, ∃ μ : ℂ_[p], ∀ l, NodalCurveWithGroup.IsCharacterCocyclePair r.ker 1 l → A.bz 1 (l ∘ ⇑(κ ^ m)) = μ • A.bz 1 l := by
  obtain ⟨t₁, B₁, J₁, π₁, mp₁⟩ := A₁
  obtain ⟨rfl, rfl, rfl, rfl⟩ : t₁ = A.t ∧ B₁ = A.B ∧ J₁ = A.J ∧ π₁ = κ ∘ A.π := cm
  have hx : Y.IsSurfaceSystemOf r.ker x := ⟨ly.2.1, ly.2.2.1⟩
  have h3 := p5_h3 ly
  have kp : MapsKernelsToKernels X A.t A.B A.π S := fun O l z e => by
    obtain ⟨n, x, sy⟩ := (weightCriterion_sy_holds p Y O.toSubgroup).1 O.isOpen'
    exact ((K O.toOpenSubgroup n x sy).2 l z).1 (Submodule.subset_span ⟨1, l, z, funext fun i => by simp, rfl, e⟩)
  obtain ⟨dim, K⟩ := K ⟨r.ker, hx.1⟩ h x hx
  obtain ⟨ω, ρ, F, c⟩ := (chx_holds p Y.Q _ Y.g _ _ _ Y.pro ly S).1
  obtain ⟨w, -, w1, w2⟩ := subfieldGluing_lev H r c
  obtain ⟨m, m0, hm⟩ := exists_iterate_eq_id_of_two_le_genus arp Y.odd i (L := C.rt T w) (nh w w1 ▸ mem_lev T H.auxiliaryFullCondition Y.sf.1 r.ker hx.1) (by rw [← ly.2.2.2.1]; omega)
  obtain ⟨_, -, hA⟩ := periodMatrixExists_holds p Y.Q G Y.g h r x Y.pro ly ⟨Y.a, Y.b, Y.sf⟩
  obtain ⟨M, F', am, pu, -, su, ke, -⟩ := hA S ω ρ _ c
  choose α hα using fun i => su (Pi.single i 1)
  have hh := zc_hm_and_hm_comp weightCriterion_sy_holds hx
  obtain ⟨Φ, a1, a2, a3⟩ := p5_lin A.mp hx
  obtain ⟨Ψ, b1, b2, b3⟩ := p5_lin mp₁ hx
  have zk : ∀ κ : MulAut Y.Q, Continuous κ → ∀ l, NodalCurveWithGroup.IsCharacterCocyclePair (p := p) r.ker 1 l → NodalCurveWithGroup.IsCharacterCocyclePair r.ker 1 (l ∘ κ) := fun κ c l z => continuousHom_comp_of_map_mul z c.continuousOn (fun _ _ _ _ => map_mul κ _ _) fun u => (ch κ c u).2
  have b4 : ∀ l, NodalCurveWithGroup.IsCharacterCocyclePair r.ker 1 l → Ψ (l ∘ x) = Φ ((l ∘ κ) ∘ x) := fun l z => by
    rw [← b3 l z, ← a3 _ (zk κ cκ l z)]
    exact funext fun V => congrArg₂ (cr X A.t · · V.1) rfl rfl
  have li : LinearIndependent ℂ_[p] fun i => Φ (α i) := Fintype.linearIndependent_iff.2 fun d e => by
    have := (ke _).2 ((K _ (hh (∑ i, d i • α i)).1).2 ((a1 _).trans (by simpa using e)))
    rw [(hh _).2, Matrix.mulVec_sum] at this
    simp only [Matrix.mulVec_smul, hα] at this
    exact congrFun ((pi_eq_sum_univ' d).trans this)
  have l3 : LinearIndependent ℂ_[p] fun j => Φ (α (Fin.castLE h3 j)) := li.comp _ (Fin.castLE_injective h3)
  have ci : Continuous ⇑κ⁻¹ := cκ.continuous_symm_of_equiv_compact_to_t2 (f := κ.toEquiv)
  have l4 : LinearIndependent ℂ_[p] fun j => Ψ ((NodalCurveWithGroup.hm r.ker x (α (Fin.castLE h3 j)) ∘ ⇑κ⁻¹) ∘ x) := by
    convert l3 using 2 with j
    rw [b4 _ (zk _ ci _ (hh _).1)]
    exact congrArg Φ ((_root_.funext fun i => by simp).trans (hh _).2)
  obtain ⟨a4, a5⟩ := p5_lev A.mp a2 c.bi.1 pu su hα (by
    simpa only [a1] using points_on_curve_equation_of_vanishing A.mp _ ly dim ⟨_, _, _, _, c, am, pu⟩ (fun m ζ o _ => gp_le co_holds A.mp kp hx o) (by simpa only [a1] using l3))
  obtain ⟨b5, b6⟩ := p5_lev mp₁ b2 c.bi.1 pu su hα (by
    simpa only [b1] using points_on_curve_equation_of_vanishing mp₁ _ ly dim ⟨_, _, _, _, c, am, pu⟩ (fun m ζ o n => (gp_le co_holds A.mp kp hx o).trans (p5_le hx ek o n)) (by simpa only [b1] using l4))
  obtain ⟨n, hn⟩ : ∃ n : Matrix (Fin h) (Fin h) ℂ_[p], ∀ i V, Ψ (α i) V = ∑ j, n j i * Φ (α j) V :=
    ⟨fun j i => (M *ᵥ ((NodalCurveWithGroup.hm r.ker x (α i) ∘ κ) ∘ x)) j, fun i V => by rw [← a4, ← b4 _ (hh _).1, (hh _).2]⟩
  have ck : ∀ j : ℕ, Continuous ⇑(κ ^ j) := fun j => by
    induction j with
    | zero => exact continuous_id
    | succ j ih => rw [pow_succ]; exact ih.comp cκ
  have it : ∀ l, NodalCurveWithGroup.IsCharacterCocyclePair r.ker 1 l → ∀ j, M *ᵥ ((l ∘ ⇑(κ ^ j)) ∘ x) = n ^ j *ᵥ M *ᵥ (l ∘ x) := fun l z j => by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ' n, ← Matrix.mulVec_mulVec, ← ih, pow_succ]
      refine li.fintypeLinearCombination_injective (funext fun V => ?_)
      have := (a4 _ V).symm.trans ((congrFun (b4 _ (zk _ (ck j) l z)) V).symm.trans (b5 _ V))
      simp only [Fintype.linearCombination_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      refine this.trans ?_
      generalize M *ᵥ _ = d
      simp only [hn, Finset.mul_sum, Matrix.mulVec, dotProduct, Finset.sum_mul]
      exact Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring)
  let o : Fin h := ⟨0, by omega⟩
  suffices s : n ^ m = (n ^ m) o o • 1 by
    refine ⟨m, m0, (n ^ m) o o, fun l z => funext fun V => ?_⟩
    rw [Cu.bz, a3 _ (zk _ (ck m) l z), a3 l z, Pi.smul_apply, a4, a4 (l ∘ x), it l z]
    generalize (n ^ m) o o = μ at s
    simp [s, Matrix.smul_mulVec, Finset.mul_sum, mul_assoc]
  have mn : ∀ Φ : (Ix h → ℂ_[p]) → A.P → ℂ_[p], (∀ β V, Φ β V = ∑ i, (M *ᵥ β) i * Φ (α i) V) → ∀ β : Fin 3 → _, (LinearIndependent ℂ_[p] fun j => Φ (β j)) →
      ∃ i j V W, Φ (α i) V * Φ (α j) W - Φ (α i) W * Φ (α j) V ≠ 0 := fun Φ a β l => exists_minor_ne_zero_of_linearIndependent₂ (fun i => Φ (α i)) (fun j => M *ᵥ β j) (by simp only [← a]; exact l)
  exact pow_eq_scalar_of_minors_ne_zero A.mp w2 hm (fun _ => a2 _) (fun _ => b2 _) hn a5 b6 (mn Φ a4 _ l3) (mn Ψ b5 _ l4) o
set_option linter.unusedVariables false in
theorem p5_of (hB : CharacterDiscOfFreeGroup ∧ ProperRingLawsAndGerms ∧ ProperSmallGrowthVanishing ∧ AnalyticAlgebraDomainProperties ∧ TT ∧ SL ∧ GaloisActionAndLayers ∧ WeightsZeroAndOne₂) (cq : KernelValuesFinrank) (arp : AR') : P5 := by
  intro p _ X Y A tg nc N
  have : Algebra.IsAlgebraic ℚ SeriesGrowthTranscendence.Ab := AlgebraicClosure.isAlgebraic ℚ
  let _ : Algebra SeriesGrowthTranscendence.Ab ℂ_[p] := (IsAlgClosed.lift : SeriesGrowthTranscendence.Ab →ₐ[ℚ] ℂ_[p]).toRingHom.toAlgebra
  obtain ⟨S, k0, K⟩ := p5_st tg nc
  have sg : IsOddProPSurfaceGroup p (tp Y.a) (tp Y.b) := ⟨Y.odd, fun N hN _ => Y.pro ⟨N, hN⟩, surfaceSystem_top_of_isProPSurfaceGroup Y.sf⟩
  obtain ⟨T, i, t, D, D', H⟩ := exists_isSmoothFibreTower S k0
  obtain ⟨G, _, _, r, h, x, fs, -⟩ := j_lev weightCriterion_sy_holds p Y sg
  obtain ⟨N', hN⟩ := C.tower_allTowerPrimeProperty p _ Y.Q _ _ sg T H.auxiliaryFullCondition
  obtain ⟨l, l1, l2⟩ := ((fs.1.2 N).and (fs.1.2 N')).exists
  obtain ⟨ly, ch, -⟩ := fs.2 l
  exact ⟨⟨_, ly.2.1⟩, l1, ch, p5_one arp K H ly ch fun ω => hN _ _ _ _ _ ly.2.1 l2⟩
end ProPGrothendieck.HyperbolicCurves
