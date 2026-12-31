import Gln.AbelianVarieties.MumfordTate.ThetaModels.Foundations.AbelianVariety.BaseChange
import Gln.AbelianVarieties.MumfordTate.ThetaModels.Foundations.ProjectiveModel.Basic
import Gln.AbelianVarieties.MumfordTate.ThetaModels.Foundations.ProjectiveModel.Projection

section

open Abc.AbelianVariety Abc.Galois
namespace Abc.ProjectiveModel

open CategoryTheory AlgebraicGeometry Limits MvPolynomial
variable {K F : AlgNumberField} {A : Variety K} {B : Variety F} {ι κ : Type} [Finite ι] [Finite κ]
section

theorem eval₂_mul_of_weightedHomogeneous_fibre {R S J σ : Type} [CommRing R] [CommRing S]
    (e : S →+* R) {π : σ → J}
    {p : MvPolynomial σ S} {d : J →₀ ℕ}
    (hp : IsWeightedHomogeneous (fun s => Finsupp.single (π s) 1) p d) (a : J → R) (z : σ → R) :
    eval₂ e (fun s => a (π s) * z s) p = (d.prod fun j n => a j ^ n) * eval₂ e z p := by
  have k : ∀ m : σ →₀ ℕ, ((Finsupp.weight (fun s => Finsupp.single (π s) 1) m).prod
      fun j n => a j ^ n) = m.prod fun s n => a (π s) ^ n := fun m => by
    induction m using Finsupp.induction_linear with
    | zero => simp
    | add f g hf hg =>
      rw [map_add, Finsupp.prod_add_index' (by simp) (fun _ _ _ => pow_add _ _ _), hf, hg,
        Finsupp.prod_add_index' (by simp) fun _ _ _ => pow_add _ _ _]
    | single s n => simp [Finsupp.weight_single]
  rw [eval₂_eq, eval₂_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [← hp (mem_support_iff.1 hm), k, Finsupp.prod]
  simp only [mul_pow, Finset.prod_mul_distrib]
  ring

variable {R : Type} [CommRing R] {T Y : Scheme.{0}} {V : T.Opens} {P : Spec (.of R) ⟶ T}

noncomputable def valueRingHom (h : ⊤ ≤ P ⁻¹ᵁ V) : Γ(T, V) →+* R :=
  (P.appLE V ⊤ h ≫ (Scheme.ΓSpecIso (.of R)).hom).hom

theorem value_eq_valueHom_relation (h : ⊤ ≤ P ⁻¹ᵁ V) (s : Γ(T, V)) :
    sectionValue P V s = valueRingHom h s := dite_eq_left h

theorem value_appLE_eq_value_comp (h : ⊤ ≤ P ⁻¹ᵁ V) (f : T ⟶ Y) {U : Y.Opens} (k : V ≤ f ⁻¹ᵁ U)
    (s : Γ(Y, U)) :
    sectionValue P V (f.appLE U V k s) = sectionValue (P ≫ f) U s := by
  rw [sectionValue, sectionValue, dite_eq_left h,
    dite_eq_left (show ⊤ ≤ (P ≫ f) ⁻¹ᵁ U from fun x hx =>
    k (h hx)),
    ← Scheme.Hom.appLE_comp_appLE P f U V ⊤ k h]
  rfl

theorem value_specMap_top_constant {S : Type} [CommRing S] (e : S →+* R) (a : S) :
    sectionValue (specMorphism e) ⊤ ((Scheme.ΓSpecIso (.of S)).inv a) = e a := by
  rw [sectionValue, dite_eq_left (show ⊤ ≤ specMorphism e ⁻¹ᵁ ⊤ from le_top)]
  refine Eq.trans ?_ (congrArg e (Iso.inv_hom_id_apply (Scheme.ΓSpecIso (.of S)) a))
  exact congrArg (fun f => f.hom ((Scheme.ΓSpecIso (.of S)).inv a))
    (Scheme.ΓSpecIso_naturality (CommRingCat.ofHom e))

theorem preimage_basicOpen_iff_value_ne_zero_field {Ω : Type} [Field Ω] {P : Spec (.of Ω) ⟶ T}
    (h : ⊤ ≤ P ⁻¹ᵁ V) (s : Γ(T, V)) :
    ⊤ ≤ P ⁻¹ᵁ T.basicOpen s ↔ sectionValue P V s ≠ 0 := by
  have := Scheme.basicOpen_appLE P ⊤ V h s
  rw [top_inf_eq] at this
  rw [← this, basicOpen_eq_of_affine', sectionValue, dite_eq_left h]
  generalize (Scheme.ΓSpecIso (.of Ω)).hom (P.appLE V ⊤ h s) = a
  refine ⟨fun k e => ?_, fun k x _ e => x.2.ne_top (Ideal.eq_top_of_isUnit_mem _ e k.isUnit)⟩
  exact k (Set.mem_univ (IsLocalRing.closedPoint Ω)) (e ▸ Ideal.zero_mem _)

theorem exists_section_value_eq_eval₂ {L : Type} [Field L] {X : Over (Spec (.of L))}
    (c : ProjectiveCharts X ι)
    (t : T ⟶ Spec (.of AlgNumbers)) {J : Type} (f : J → (T ⟶ X.left)) (j : J → ι)
    (hV : ∀ a, V ≤ f a ⁻¹ᵁ c.U (j a)) (p : MvPolynomial (Σ _ : J, ι) AlgNumbers) :
    ∃ s : Γ(T, V), ∀ (R : Type) [CommRing R] (e : AlgNumbers →+* R) (P : Spec (.of R) ⟶ T),
      P ≫ t = specMorphism e → ⊤ ≤ P ⁻¹ᵁ V → sectionValue P V s =
        eval₂ e (fun s => sectionValue (P ≫ f s.1) (c.U (j s.1)) (c.t (j s.1) s.2)) p := by
  let k : AlgNumbers →+* Γ(T, V) :=
    ((Scheme.ΓSpecIso (.of AlgNumbers)).inv ≫ t.appLE ⊤ V le_top).hom
  let z : (Σ _ : J, ι) → Γ(T, V) := fun s =>
    (f s.1).appLE (c.U (j s.1)) V (hV s.1) (c.t (j s.1) s.2)
  refine ⟨eval₂ k z p, fun R _ e P hP h => ?_⟩
  rw [value_eq_valueHom_relation h, eval₂_comp_left]
  congr 1
  · refine RingHom.ext fun a =>
      (value_eq_valueHom_relation h _).symm.trans
        ((value_appLE_eq_value_comp h t le_top _).trans ?_)
    rw [hP]
    exact value_specMap_top_constant e a
  · exact funext fun s =>
      (value_eq_valueHom_relation h _).symm.trans (value_appLE_eq_value_comp h _ _ _)

theorem dense_sections_algNumbers (t : T ⟶ Spec (.of AlgNumbers)) [LocallyOfFiniteType t] :
    IsVeryDense {P : Spec (.of AlgNumbers) ⟶ T | P ≫ t = 𝟙 _} := fun C V hC hV h => by
  have : LocallyOfFiniteType (Over.mk t).hom := ‹_›
  obtain ⟨_, ⟨P, rfl⟩, k⟩ :=
    dense_range_points_of_isAlgClosed (RingHom.id AlgNumbers) (Over.mk t) C V hC hV h
  exact ⟨P.left, (Over.w P).trans (specMap_ringHom_id AlgNumbers), k⟩

theorem section_eq_zero_of_value_algNumbers (t : T ⟶ Spec (.of AlgNumbers)) [LocallyOfFiniteType t]
    [IsReduced T] {s : Γ(T, V)}
    (h : ∀ P : Spec (.of AlgNumbers) ⟶ T, P ≫ t = 𝟙 _ → ⊤ ≤ P ⁻¹ᵁ V → sectionValue P V s = 0) :
      s = 0 := by
  refine eq_zero_of_basicOpen_eq_bot s (by_contra fun n => ?_)
  obtain ⟨P, h1, h2⟩ :=
    dense_sections_algNumbers t Set.univ (T.basicOpen s) isClosed_univ (T.basicOpen s).2 (by
    rw [Set.univ_inter]
    exact (TopologicalSpace.Opens.ne_bot_iff_nonempty _).1 n)
  have k : ⊤ ≤ P ⁻¹ᵁ T.basicOpen s := fun x _ => (h2 ⟨x, rfl⟩).2
  have k' : ⊤ ≤ P ⁻¹ᵁ V := fun x hx => T.basicOpen_le s (k hx)
  exact (preimage_basicOpen_iff_value_ne_zero_field k' s).1 k (h P h1 k')

end

open scoped CategoryTheory.MonObj in
theorem eval₂_addition_relation_of_finite {I : Type} [Finite I] (c : ProjectiveCharts A.X I)
    {x : GeometricPoint A → I → AlgNumbers} (hx : ∀ P, c.HoldsAt P.toSchemeHom (x P))
    {p : MvPolynomial (Σ _ : Fin 3, I) AlgNumbers} {d : Fin 3 →₀ ℕ}
    (hp : IsWeightedHomogeneous (fun s : Σ _ : Fin 3, I => Finsupp.single s.1 1) p d)
    (h : ∀ P Q, eval (fun s => x (![P, Q, P + Q] s.1) s.2) p = 0) (R : Type) [CommRing R]
    (e : AlgNumbers →+* R) (P Q : ValuedPoint A (e.comp (algebraMap K AlgNumbers))) {y : Fin 3 → I →
      R}
    (hy : ∀ j, c.HoldsAt (![P, Q, P + Q] j).toSchemeHom (y j)) :
      eval₂ e (fun s => y s.1 s.2) p = 0 := by
  let u : geometricFibre A ⟶ Spec (.of AlgNumbers) := pullback.snd _ _
  let t : pullback u u ⟶ Spec (.of AlgNumbers) := pullback.fst u u ≫ u
  have : IsLocallyNoetherian (geometricFibre A) := LocallyOfFiniteType.isLocallyNoetherian u
  have : IsIntegral (pullback u u) := inferInstance
  let a : Over.mk (t ≫ specMorphism (algebraMap K AlgNumbers)) ⟶ A.X :=
    Over.homMk (pullback.fst u u ≫ pullback.fst _ _) ((Category.assoc _ _ _).trans (by
      rw [pullback.condition]; exact (Category.assoc _ _ _).symm))
  let b : Over.mk (t ≫ specMorphism (algebraMap K AlgNumbers)) ⟶ A.X :=
    Over.homMk (pullback.snd u u ≫ pullback.fst _ _) ((Category.assoc _ _ _).trans (by
      rw [pullback.condition, ← Category.assoc]
      exact congrArg (· ≫ _) pullback.condition.symm))
  let f : Fin 3 → (pullback u u ⟶ A.X.left) := ![a.left, b.left, (a * b).left]
  have hf : ∀ {Ω : Type} [CommRing Ω] {e : AlgNumbers →+* Ω} {i : K →+* Ω}
      (ha : e.comp (algebraMap K AlgNumbers) = i) (s : Spec (.of Ω) ⟶ pullback u u)
      (hs : s ≫ t = specMorphism e) {P Q : ValuedPoint A i},
        homOverBase t ha s hs ≫ a = P.toOverHom →
      homOverBase t ha s hs ≫ b = Q.toOverHom → ∀ j, s ≫ f j = (![P, Q, P + Q] j).toSchemeHom := by
    intro Ω _ e i ha s hs P Q h1 h2 j
    fin_cases j
    · exact congrArg CommaMorphism.left h1
    · exact congrArg CommaMorphism.left h2
    · have := MonObj.comp_mul (homOverBase t ha s hs) a b
      rw [h1, h2] at this
      exact congrArg CommaMorphism.left this
  choose j j1 j2 j3 using hy
  obtain ⟨z, hz⟩ :=
    exists_section_value_eq_eval₂ (V := ⨅ i, f i ⁻¹ᵁ c.U (j i)) c t f j (fun i => iInf_le _ i) p
  have z0 : z = 0 := section_eq_zero_of_value_algNumbers t fun s hs hV => by
    have hs' : s ≫ t = specMorphism (RingHom.id AlgNumbers) :=
      hs.trans (specMap_ringHom_id AlgNumbers).symm
    have k := hf (id_comp_algebraMap_algNumbers K) s hs' (P := pointOfHom _)
      (Q := pointOfHom _) rfl rfl
    generalize pointOfHom (homOverBase t (id_comp_algebraMap_algNumbers K) s hs' ≫ a) = P' at k
    generalize pointOfHom (homOverBase t (id_comp_algebraMap_algNumbers K) s hs' ≫ b) = Q' at k
    have m := fun i => ProjectiveCharts.HoldsAt.chart c (hx (![P', Q', P' + Q'] i)) (j i)
    have n : ∀ i, IsUnit (x (![P', Q', P' + Q'] i) (j i)) := fun i => (m i).1.1 (by
      rw [← k]
      exact fun w hw => iInf_le (fun i => f i ⁻¹ᵁ c.U (j i)) i (hV hw))
    have := eval₂_mul_of_weightedHomogeneous_fibre (RingHom.id AlgNumbers) hp (fun i =>
      x (![P', Q', P' + Q'] i) (j i))
      fun s' => sectionValue (s ≫ f s'.1) (c.U (j s'.1)) (c.t (j s'.1) s'.2)
    simp only [k, ← fun i => (m i).2 (n i)] at this
    rw [hz _ _ s hs' hV]
    simp only [k]
    exact (mul_eq_zero.1 (this.symm.trans (h P' Q'))).resolve_left
      (Finset.prod_ne_zero_iff.2 fun i _ => pow_ne_zero _ (n i).ne_zero)
  let s : Spec (.of R) ⟶ pullback u u := pullback.lift (liftPoint e rfl P) (liftPoint e rfl Q)
    ((liftPoint_snd _ _ _).trans (liftPoint_snd _ _ _).symm)
  have hs : s ≫ t = specMorphism e := (pullback.lift_fst_assoc _ _ _ _).trans (liftPoint_snd _ _ _)
  have k := hf rfl s hs (P := P) (Q := Q)
    (Over.OverMorphism.ext ((pullback.lift_fst_assoc _ _ _ _).trans (liftPoint_fst _ _ _)))
    (Over.OverMorphism.ext ((pullback.lift_snd_assoc _ _ _ _).trans (liftPoint_fst _ _ _)))
  have hV : ⊤ ≤ s ⁻¹ᵁ ⨅ i, f i ⁻¹ᵁ c.U (j i) := fun w hw => by
    have : ∀ i, s w ∈ f i ⁻¹ᵁ c.U (j i) := fun i => (k i ▸ j1 i) hw
    change s w ∈ ((⨅ i, f i ⁻¹ᵁ c.U (j i) : (pullback u u).Opens) : Set _)
    rw [TopologicalSpace.Opens.coe_iInf]
    exact Set.mem_iInter.2 this
  have v := hz R e s hs hV
  rw [z0, value_eq_valueHom_relation hV, map_zero] at v
  simp only [k] at v
  rw [show (fun s : Σ _ : Fin 3, I => y s.1 s.2) = _ from funext fun s => j3 s.1 s.2,
    eval₂_mul_of_weightedHomogeneous_fibre e hp fun i => y i (j i), ← v, mul_zero]

theorem eval₂_addition_relation (c : ProjectiveCharts A.X ι) {x : GeometricPoint A → ι →
    AlgNumbers} (hx : ∀ P, c.HoldsAt P.toSchemeHom (x P))
    {p : MvPolynomial (Σ _ : Fin 3, ι) AlgNumbers} {d : Fin 3 →₀ ℕ}
    (hp : IsWeightedHomogeneous (fun s : Σ _ : Fin 3, ι => Finsupp.single s.1 1) p d)
    (h : ∀ P Q, eval (fun s => x (![P, Q, P + Q] s.1) s.2) p = 0) (R : Type) [CommRing R]
    (e : AlgNumbers →+* R) (P Q : ValuedPoint A (e.comp (algebraMap K AlgNumbers))) {y : Fin 3 → ι →
      R}
    (hy : ∀ j, c.HoldsAt (![P, Q, P + Q] j).toSchemeHom (y j)) :
      eval₂ e (fun s => y s.1 s.2) p = 0 :=
  eval₂_addition_relation_of_finite c hx hp h R e P Q hy

end Abc.ProjectiveModel

end

section

open Abc.Constructible
namespace Abc.ProjectiveModel

open MvPolynomial Filter Topology
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E] {ι : Type}
  [Fintype ι] {U : Set E} {g : E → ι → ℂ}

omit [NormedSpace ℂ E] [FiniteDimensional ℂ E] in
theorem isClosed_imageCone_of_isCompact {K : Set E} (hK : IsCompact K) (ct : ContinuousOn g K)
    (ne : ∀ k ∈ K, g k ≠ 0) :
    IsClosed (coneOver K g) := by
  obtain ⟨m, m0, hm⟩ := hK.exists_forall_le' ct.norm (a := 0) fun k hk => norm_pos_iff.2 (ne k hk)
  refine isClosed_of_closure_subset fun v hv => ?_
  have cp : IsCompact ((fun w : ℂ × E => w.1 • g w.2) ''
      Metric.closedBall 0 ((‖v‖ + 1) / m) ×ˢ K) :=
    ((isCompact_closedBall _ _).prod hK).image_of_continuousOn
      (continuousOn_fst.smul (ct.comp continuousOn_snd fun _ hw => hw.2))
  obtain ⟨w, hw, rfl⟩ := closure_minimal (t := (fun w : ℂ × E => w.1 • g w.2) ''
    Metric.closedBall 0 ((‖v‖ + 1) / m) ×ˢ K) (by
      rintro _ ⟨hz, k, hk, c, rfl⟩
      refine ⟨(c, k), ⟨?_, hk⟩, rfl⟩
      have := (norm_lt_of_mem_ball hz).le
      rw [norm_smul] at this
      rw [mem_closedBall_zero_iff, le_div_iff₀ m0]
      exact (mul_le_mul_of_nonneg_left (hm k hk) (norm_nonneg _)).trans this) cp.isClosed
    (Metric.isOpen_ball.inter_closure ⟨Metric.mem_ball_self one_pos, hv⟩)
  exact ⟨w.2, hw.2, w.1, rfl⟩

omit [FiniteDimensional ℂ E] in
theorem eventually_exists_mem_smul_eq_of_unibranch (h : IsCompactImmersion U g)
    (h₁ : IsUnibranch U fun _ : Unit => g) {u₀ : E} (hu : u₀ ∈ U)
    {N : Set (ℂ × E)} (hN : N ∈ 𝓝 (1, u₀)) :
    ∀ᶠ z in 𝓝 (g u₀), z ∈ coneOver U g → ∃ w ∈ N, w.1 • g w.2 = z := by
  obtain ⟨K, hK, KU, hc⟩ := h.cpt
  obtain ⟨i, hi⟩ := Function.ne_iff.1 (h.ne u₀ hu)
  have c1 : ContinuousAt (fun p : (ι → ℂ) × E => g p.2 i) (g u₀, u₀) :=
    (continuous_apply i).continuousAt.comp ((h.an u₀ hu).continuousAt.comp_of_eq continuousAt_snd
      rfl)
  have c2 : ContinuousAt (fun p : (ι → ℂ) × E => (p.1 i / g p.2 i, p.2)) (g u₀, u₀) :=
    (((continuous_apply i).comp continuous_fst).continuousAt.div c1 hi).prodMk continuousAt_snd
  have e := (c1.eventually_ne hi).and (c2.eventually_mem (by rwa [div_self hi]))
  rw [nhds_prod_eq, eventually_prod_iff] at e
  obtain ⟨pa, a, pb, b, e⟩ := e
  let B := {k ∈ K | ¬ ∃ w, pb w ∧ ∃ c : ℂ, g k = c • g w}
  have BK : closure B ⊆ K := closure_minimal (fun _ h => h.1) hK.isClosed
  have cl := isClosed_imageCone_of_isCompact (hK.of_isClosed_subset isClosed_closure BK)
    (h.an.continuousOn.mono (BK.trans KU)) fun k hk => h.ne k (KU (BK hk))
  have n : g u₀ ∉ coneOver (closure B) g := by
    rintro ⟨k, hk, c, e⟩
    have c0 : c ≠ 0 := by
      rintro rfl
      exact h.ne u₀ hu (e.trans (zero_smul _ _))
    obtain ⟨w, w1, w', w2, w3⟩ := ((mem_closure_iff_frequently.1 hk).and_eventually
      (h₁ u₀ hu k (KU (BK hk)) (fun _ => ⟨c⁻¹, (eq_inv_smul_iff₀ c0).2 e.symm⟩) _ b)).exists
    exact w1.2 ⟨w', w2, w3 ()⟩
  filter_upwards [a, cl.isOpen_compl.mem_nhds n] with z z1 z2
  rintro ⟨u, hu, c, rfl⟩
  obtain ⟨k, hk, c', e₁⟩ := hc u hu
  rw [e₁, smul_smul] at z1 z2 ⊢
  obtain ⟨w, w1, c'', e₂⟩ := not_not.1 fun d => z2 ⟨k, subset_closure ⟨hk, d⟩, _, rfl⟩
  rw [e₂, smul_smul] at z1 ⊢
  obtain ⟨e3, e4⟩ := e z1 w1
  exact ⟨_, e4, by simp [mul_div_cancel_right₀ _ (show g w i ≠ 0 from e3)]⟩

theorem derivative_ne_zero_of_frequently_separated_root {κ : Type} [Fintype κ]
    {Q : Polynomial (MvPolynomial κ ℂ)} (hQ : Q.Monic)
    {α : Type} {l : Filter α} {η : α → κ → ℂ} {t : α → ℂ} {p : (κ → ℂ) × ℂ}
    (h : Tendsto (fun a => (η a, t a)) l (𝓝 p)) {δ : ℝ} (hδ : 0 < δ)
    (h₁ : ∃ᶠ a in l, (Q.map (eval (η a))).Separable ∧ Q.eval₂ (eval (η a)) (t a) = 0 ∧
      ∀ r ≠ t a, Q.eval₂ (eval (η a)) r = 0 → δ ≤ ‖t a - r‖) :
    Q.derivative.eval₂ (eval p.1) p.2 ≠ 0 := by
  classical
  intro c
  have h2 := (((analyticAt_eval₂_family Q.derivative p).continuousAt.tendsto.comp
    h).norm).eventually_lt_const
    (u := δ ^ (Q.natDegree - 1)) (by rw [c, norm_zero]; positivity)
  obtain ⟨a, ⟨a1, a2, a3⟩, a4⟩ := (h₁.and_eventually h2).exists
  have m := hQ.map (eval (η a))
  have sp := IsAlgClosed.splits (Q.map (eval (η a)))
  have r : t a ∈ (Q.map (eval (η a))).roots :=
    (Polynomial.mem_roots m.ne_zero).2 ((Polynomial.eval_map _ _).trans a2)
  rw [Function.comp_apply, ← Polynomial.eval_map, ← Polynomial.derivative_map,
    sp.eval_root_derivative m r, ← hQ.natDegree_map (eval (η a)), sp.natDegree_eq_card_roots,
    ← Nat.pred_eq_sub_one, ← Multiset.card_erase_of_mem r] at a4
  refine absurd a4 (not_lt.2 ?_)
  rw [← normHom_apply, map_multiset_prod, Multiset.map_map, ← Multiset.prod_replicate,
    ← Multiset.map_const']
  refine Multiset.prod_map_le_prod_map₀ _ _ (fun _ _ => hδ.le) fun x hx => ?_
  have := (Polynomial.nodup_roots a1).mem_erase_iff.1 hx
  exact a3 x this.1 ((Polynomial.eval_map _ _).symm.trans
    ((Polynomial.mem_roots m.ne_zero).1 this.2))

theorem exists_eval_gap_on_fibre_of_projection (h : IsCompactImmersion U g)
    (h₁ : IsUnibranch U fun _ : Unit => g) {u₀ : E} (hu : u₀ ∈ U) {κ : Type}
    [Fintype κ] (L : (ι → ℂ) →L[ℂ] κ → ℂ) {Γ : (ℂ × E) ≃L[ℂ] κ → ℂ}
    (dΓ : HasStrictFDerivAt (fun w : ℂ × E => L (w.1 • g w.2)) (Γ : ℂ × E →L[ℂ] _) (1, u₀))
    (k : MvPolynomial ι ℂ) {Q : ι → Polynomial (MvPolynomial κ ℂ)} (Q1 : ∀ i, (Q i).Monic)
    (rt : ∀ i, ∀ z ∈ coneOver U g, (Q i).eval₂ (eval (L z)) (z i) = 0)
    (t2 : ∀ z ∈ coneOver U g, L z = L (g u₀) → z ≠ g u₀ → eval z k ≠ eval (g u₀) k) :
    ∃ δ > 0, ∀ᶠ w : ℂ × E in 𝓝 (1, u₀), ∀ z ∈ coneOver U g, L z = L (w.1 • g w.2) →
      eval z k ≠ eval (w.1 • g w.2) k → δ ≤ ‖eval (w.1 • g w.2) k - eval z k‖ := by
  have := FiniteDimensional.complete ℂ E
  obtain ⟨W, W1, W2, W3⟩ :=
    eventually_nhds_iff.1 (eventually_exists_mem_smul_eq_of_unibranch h h₁ hu
    dΓ.eventually_left_inverse)
  have cL := L.continuous
  have cp : IsCompact ((coneOver U g ∩ L ⁻¹' Metric.closedBall (L (g u₀)) 1) \ W) := by
    choose C hC using fun i => exists_bound_roots_family (Q1 i) (L (g u₀))
    exact ((isCompact_univ_pi fun i => isCompact_closedBall (0 : ℂ) (C i)).of_isClosed_subset
      ((isClosed_coneOver h).inter (Metric.isClosed_closedBall.preimage cL)) fun z hz i _ =>
        mem_closedBall_zero_iff.2 (hC i _ hz.2 _ (rt i z hz.1))).diff W2
  obtain ⟨ε, ε0, hε⟩ := Metric.isOpen_iff.1
    (cp.image (cL.prodMk (MvPolynomial.continuous_eval k))).isClosed.isOpen_compl
    (L (g u₀), eval (g u₀) k) (by
      rintro ⟨z, hz, e⟩
      exact t2 z hz.1.1 (congrArg Prod.fst e) (fun c => hz.2 (c ▸ W3)) (congrArg Prod.snd e))
  have tF : Tendsto (fun w : ℂ × E => w.1 • g w.2) (𝓝 (1, u₀)) (𝓝 (g u₀)) := by
    simpa using (analyticAt_smul_cone h (w := (1, u₀)) hu).continuousAt.tendsto
  refine ⟨_, half_pos ε0, ?_⟩
  filter_upwards [dΓ.eventually_left_inverse, ((cL.tendsto _).comp tF).eventually
    (Metric.ball_mem_nhds _ (lt_min ε0 one_pos)),
    (((MvPolynomial.continuous_eval k).tendsto _).comp tF).eventually
      (Metric.ball_mem_nhds _ (half_pos ε0))] with w w3 w4 w5 z z1 z2 hr
  have z4 : z ∉ W := fun c => by
    obtain ⟨w', a1, a2⟩ := W1 z c z1
    have a3 : dΓ.localInverse _ _ _ (L (w'.1 • g w'.2)) = w' := a1
    rw [a2, z2, w3] at a3
    exact hr (by rw [← a2, a3])
  by_contra c
  replace w4 : dist (L (w.1 • g w.2)) (L (g u₀)) < min ε 1 := w4
  rw [lt_min_iff, ← z2] at w4
  refine hε (a := (L z, eval z k)) ?_ ⟨z, ⟨⟨z1, w4.2.le⟩, z4⟩, rfl⟩
  rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
  refine ⟨w4.1, (dist_triangle_left _ _ (eval (w.1 • g w.2) k)).trans_lt ?_⟩
  rw [← add_halves ε]
  exact add_lt_add ((dist_eq_norm _ _).trans_lt (not_le.1 c)) w5

set_option maxHeartbeats 600000 in
theorem exists_projection_primitive_element_of_unibranch (h : IsCompactImmersion U g)
    (h₁ : IsUnibranch U fun _ : Unit => g) {u₀ : E} (hu : u₀ ∈ U) :
    ∃ (L : Matrix (Fin (Module.finrank ℂ E + 1)) ι ℂ) (k : MvPolynomial ι ℂ)
      (j : MvPolynomial (Fin (Module.finrank ℂ E + 1)) ℂ →ₐ[ℂ] MvPolynomial ι ℂ)
      (P : Polynomial (MvPolynomial (Fin (Module.finrank ℂ E + 1)) ℂ)),
      (∀ η, ∃ (t : E) (c : ℂ), L.mulVec (fderiv ℂ g u₀ t + c • g u₀) = η) ∧
      (∀ i, j (X i) = ∑ l, C (L i l) * X l) ∧
      (∀ z ∈ coneOver U g, eval z (P.eval₂ j.toRingHom k) = 0) ∧
      eval (g u₀) (P.derivative.eval₂ j.toRingHom k) ≠ 0 ∧
      ∀ (a b : MvPolynomial ι ℂ) (Q : Polynomial (MvPolynomial ι ℂ)),
        (∃ z ∈ coneOver U g, eval z b ≠ 0) → Q.Monic →
        (∀ z ∈ coneOver U g, eval z ((Q.scaleRoots b).eval a) = 0) →
        ∃ G : Polynomial _, ∀ z ∈ coneOver U g,
          eval z (a * P.derivative.eval₂ j.toRingHom k - G.eval₂ j.toRingHom k * b) = 0 := by
  classical
  have := FiniteDimensional.complete ℂ E
  obtain ⟨L, L1, L2⟩ := exists_finite_unramified_projection h hu
  choose Q Q1 Q2 using L2
  let y : Fin (Module.finrank ℂ E + 1) → MvPolynomial ι ℂ := fun i => ∑ l, C (L i l) * X l
  have ey : ∀ z P, eval z (aeval y P) = eval (L.mulVec z) P := fun z P => by
    rw [eval_aeval_eq_eval_eval]
    simp [y]
    rfl
  have ey' : ∀ z (P : Polynomial _) k, eval z (P.eval₂ (aeval y).toRingHom k) =
      P.eval₂ (eval (L.mulVec z)) (eval z k) := fun z P k => by
    rw [Polynomial.hom_eval₂]
    exact congrArg (fun φ => P.eval₂ φ _) (RingHom.ext (ey z))
  let I : Ideal (MvPolynomial ι ℂ) :=
    { carrier := {P | ∀ z ∈ coneOver U g, eval z P = 0}
      zero_mem' := fun _ _ => map_zero _
      add_mem' := fun a b z hz => by rw [map_add, a z hz, b z hz, add_zero]
      smul_mem' := fun _ _ a z hz => by rw [smul_eq_mul, map_mul, a z hz, mul_zero] }
  have hI : ∀ P, P ∈ I ↔ ∀ z ∈ coneOver U g, eval z P = 0 := fun _ => Iff.rfl
  have x0 : g u₀ ∈ coneOver U g := ⟨u₀, hu, 1, (one_smul _ _).symm⟩
  have : I.IsPrime :=
    ⟨(Ideal.ne_top_iff_one _).2 fun c => by
      simpa using c _ x0, eval_eq_zero_or_of_mul_on_coneOver h⟩
  clear_value I

  let Lc := LinearMap.toContinuousLinearMap L.mulVecLin
  have aF := analyticAt_smul_cone h (w := (1, u₀)) hu
  have dF := ((hasFDerivAt_fst (𝕜 := ℂ) (p := ((1 : ℂ), u₀))).smul
    ((h.an u₀ hu).differentiableAt.hasFDerivAt.comp ((1 : ℂ), u₀) hasFDerivAt_snd)).fderiv
  have dΓ := Lc.hasStrictFDerivAt.comp ((1 : ℂ), u₀) aF.hasStrictFDerivAt
  have ap : ∀ w : ℂ × E, Lc.comp (fderiv ℂ (fun w : ℂ × E => w.1 • g w.2) (1, u₀)) w =
      L.mulVec (fderiv ℂ g u₀ w.2 + w.1 • g u₀) := fun w => by
    erw [dF]
    simp [Lc, Matrix.mulVec_add, Matrix.mulVec_smul]
  generalize Lc.comp (fderiv ℂ (fun w : ℂ × E => w.1 • g w.2) (1, u₀)) = Γ at dΓ ap
  have inj : Function.Injective Γ.toLinearMap := (injective_iff_map_eq_zero _).2 fun w e =>
    Prod.ext (L1 _ _ ((ap w).symm.trans e)).2 (L1 _ _ ((ap w).symm.trans e)).1
  have sj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (by simp [add_comm])).1 inj
  let Γ' := (LinearEquiv.ofBijective _ ⟨inj, sj⟩).toContinuousLinearEquiv
  replace dΓ : HasStrictFDerivAt (fun w : ℂ × E => L.mulVec (w.1 • g w.2))
    (Γ' : ℂ × E →L[ℂ] _) (1, u₀) := dΓ
  have nU : ∀ᶠ w : ℂ × E in 𝓝 (1, u₀), w.2 ∈ U :=
    continuousAt_snd.eventually (h.isOpen.mem_nhds hu)
  have fr : ∀ D : MvPolynomial _ ℂ, D ≠ 0 →
      ∃ᶠ w : ℂ × E in 𝓝 (1, u₀), eval (L.mulVec (w.1 • g w.2)) D ≠ 0 := fun D hD => by
    have := frequently_eval_ne_zero hD (L.mulVec ((1 : ℂ) • g u₀))
    rwa [← dΓ.map_nhds_eq_of_equiv, frequently_map] at this

  obtain ⟨R, _, _, _, π, hπ, z0⟩ : ∃ (R : Type) (_ : CommRing R) (_ : IsDomain R) (_ : Algebra ℂ R)
      (π : MvPolynomial ι ℂ →ₐ[ℂ] R), Function.Surjective π ∧ ∀ P, π P = 0 ↔ P ∈ I :=
    ⟨_, _, inferInstance, _, Ideal.Quotient.mkₐ ℂ I, Ideal.Quotient.mkₐ_surjective ℂ I,
      fun P => Ideal.Quotient.eq_zero_iff_mem⟩
  let _ := (π.comp (aeval y)).toRingHom.toAlgebra
  have am : ∀ P : MvPolynomial _ ℂ, algebraMap _ R P = π (aeval y P) := fun _ => rfl
  have pe : ∀ (P : Polynomial (MvPolynomial (Fin (Module.finrank ℂ E + 1)) ℂ)) k,
      π (P.eval₂ (aeval y).toRingHom k) = Polynomial.aeval (π k) P := fun P k =>
    Polynomial.hom_eval₂ P _ π.toRingHom k
  have : FaithfulSMul (MvPolynomial (Fin (Module.finrank ℂ E + 1)) ℂ) R :=
    (faithfulSMul_iff_algebraMap_injective _ _).2 ((injective_iff_map_eq_zero _).2 fun P hP => by
      by_contra c
      obtain ⟨w, w1, w2⟩ := ((fr P c).and_eventually nU).exists
      exact w1 (ey _ P ▸ (hI _).1 ((z0 _).1 hP) _ ⟨_, w2, _, rfl⟩))
  have : IsScalarTower ℂ (MvPolynomial (Fin (Module.finrank ℂ E + 1)) ℂ) R :=
    .of_algHom (π.comp (aeval y))
  have : Algebra.IsIntegral (MvPolynomial (Fin (Module.finrank ℂ E + 1)) ℂ)
      R := ⟨fun x => by
    obtain ⟨x, rfl⟩ := hπ x
    induction x using MvPolynomial.induction_on with
    | C c =>
      rw [← algebraMap_eq, AlgHom.commutes, IsScalarTower.algebraMap_apply ℂ
        (MvPolynomial (Fin (Module.finrank ℂ E + 1)) ℂ)]
      exact isIntegral_algebraMap
    | add p q hp hq => exact map_add π p q ▸ hp.add hq
    | mul_X p i hp =>
      refine map_mul π p _ ▸ hp.mul ⟨Q i, Q1 i, (pe _ _).symm.trans ((z0 _).2 ((hI _).2 ?_))⟩
      rintro _ ⟨u, hu, c, rfl⟩
      rw [ey', eval_X]
      exact Q2 i u hu c⟩
  have := Algebra.FiniteType.of_surjective π hπ
  have := Algebra.FiniteType.of_restrictScalars_finiteType ℂ
    (MvPolynomial (Fin (Module.finrank ℂ E + 1)) ℂ) R
  have : Module.Finite (MvPolynomial (Fin (Module.finrank ℂ E + 1)) ℂ) R :=
    Algebra.IsIntegral.finite

  have rt : ∀ i, ∀ z ∈ coneOver U g, (Q i).eval₂ (eval (L.mulVec z)) (z i) = 0 := by
    rintro i _ ⟨u, hu, c, rfl⟩
    exact Q2 i u hu c
  have fin : {z ∈ coneOver U g | L.mulVec z = L.mulVec (g u₀) ∧ z ≠ g u₀}.Finite :=
    (Set.Finite.pi' fun i =>
      (((Q i).map (eval (L.mulVec (g u₀)))).roots.toFinset).finite_toSet).subset
      fun z hz i => Multiset.mem_toFinset.2 ((Polynomial.mem_roots ((Q1 _).map _).ne_zero).2
        ((Polynomial.eval_map _ _).trans (hz.2.1 ▸ rt i z hz.1)))
  choose i hi using fun z : fin.toFinset => Function.ne_iff.1 (fin.mem_toFinset.1 z.2).2.2.symm
  obtain ⟨s, s1, s2⟩ : ∃ s : MvPolynomial ι ℂ, eval (g u₀) s ≠ 0 ∧ ∀ z : fin.toFinset,
    eval z s = 0 :=
    ⟨∏ z : fin.toFinset, (X (i z) - C (z.1 (i z))), by
      rw [map_prod]
      exact Finset.prod_ne_zero_iff.2 fun z _ => by simpa [sub_eq_zero] using hi z,
      fun z => by rw [map_prod, Finset.prod_eq_zero (Finset.mem_univ z) (by simp)]⟩
  obtain ⟨p, hp⟩ :=
    exists_pencil_generating_integralClosure (A := MvPolynomial (Fin (Module.finrank ℂ E + 1)) ℂ)
    (π s)
  obtain ⟨p, rfl⟩ := hπ p
  obtain ⟨t, ht⟩ := (hp.union (Set.finite_iUnion (ι := fin.toFinset)
    (f := fun z => {t : ℕ | eval z.1 (s + t * p) = eval (g u₀) (s + t * p)}) fun z =>
      Set.Subsingleton.finite fun a ha b hb => by
        simp only [Set.mem_ofPred_eq, map_add, map_mul, map_natCast, s2] at ha hb
        refine Nat.cast_injective (R := ℂ) (mul_left_cancel₀ s1 ?_)
        linear_combination (b : ℂ) * ha - (a : ℂ) * hb)).exists_notMem
  rw [Set.mem_union, not_or, Set.mem_ofPred_eq, not_not, ← map_natCast π, ← map_mul, ← map_add,
    Set.mem_iUnion, not_exists] at ht
  obtain ⟨t1, t2⟩ := ht
  replace t2 : ∀ z : fin.toFinset, eval z.1 (s + t * p) ≠ eval (g u₀) (s + t * p) := t2
  generalize s + t * p = k at t1 t2
  have int := Algebra.IsIntegral.isIntegral (R := MvPolynomial (Fin (Module.finrank ℂ E + 1)) ℂ)
    (π k)
  have P0 : ∀ z ∈ coneOver U g, eval z ((minpoly
      (MvPolynomial (Fin (Module.finrank ℂ E + 1)) ℂ) (π k)).eval₂ (aeval y).toRingHom k) = 0 :=
    (hI _).1 ((z0 _).1 ((pe _ _).trans (minpoly.aeval _ _)))
  refine ⟨L, k, aeval y, minpoly _ (π k), fun η => ?_, aeval_X y, P0, ?_, fun a b Q' hb hQ' e => ?_⟩
  · obtain ⟨w, hw⟩ := sj η
    exact ⟨w.2, w.1, (ap w).symm.trans hw⟩
  swap
  · obtain ⟨G, hG⟩ := t1 (π a) (π b) (Q'.map π.toRingHom)
      (fun c => hb.elim fun z hz => hz.2 ((hI _).1 ((z0 _).1 c) z hz.1)) (hQ'.map _) (by
        have := Polynomial.map_scaleRoots Q' b π.toRingHom (by simp [hQ'.leadingCoeff])
        refine (congrArg _ this.symm).trans ((Polynomial.eval_map_apply _ a).trans ?_)
        exact (z0 _).2 ((hI _).2 e))
    refine ⟨G, (hI _).1 ((z0 _).1 ?_)⟩
    rw [map_sub, map_mul, map_mul, pe, pe, ← hG, mul_comm, sub_self]
  obtain ⟨D, D0, sp⟩ :=
    exists_separable_map_of_ne_zero (minpoly.monic int) (minpoly.irreducible int)
  obtain ⟨δ, δ0, hδ⟩ :=
    exists_eval_gap_on_fibre_of_projection h h₁ hu Lc dΓ k Q1 rt fun z z1 z2 z3 =>
    t2 ⟨z, fin.mem_toFinset.2 ⟨z1, z2, z3⟩⟩
  have tF : Tendsto (fun w : ℂ × E => w.1 • g w.2) (𝓝 (1, u₀)) (𝓝 (g u₀)) := by
    simpa using aF.continuousAt.tendsto
  rw [ey']
  refine derivative_ne_zero_of_frequently_separated_root (η := fun w : ℂ × E =>
    L.mulVec (w.1 • g w.2))
    (t := fun w => eval (w.1 • g w.2) k) (p := (L.mulVec (g u₀), eval (g u₀) k)) (minpoly.monic int)
    (((Lc.continuous.tendsto _).comp tF).prodMk_nhds
      (((MvPolynomial.continuous_eval k).tendsto _).comp tF)) δ0
    (((fr D D0).and_eventually (nU.and hδ)).mono ?_)
  rintro w ⟨w1, w2, w3⟩
  refine ⟨sp _ w1, (ey' _ _ _).symm.trans (P0 _ ⟨_, w2, _, rfl⟩), fun r hr e => ?_⟩
  obtain ⟨ψ, h1, h2⟩ := exists_ringHom_extend_apply_eq_root _ _ e
  have e' : ∀ P, eval (fun i => ψ (π (X i))) P = ψ (π P) := fun P => DFunLike.congr_fun
    (ringHom_ext (f := eval fun i => ψ (π (X i))) (g := ψ.comp π.toRingHom) (fun c => by
      have := h1 (C c)
      rw [am, aeval_C, eval_C] at this
      exact (eval_C c).trans this.symm) fun i => by simp) P
  generalize (fun i => ψ (π (X i))) = z at e'
  have z1 : z ∈ coneOver U g := by
    by_cases c : z = 0
    · exact ⟨u₀, hu, 0, c.trans (zero_smul _ _).symm⟩
    · exact h.mem_of_relations c fun P hP => (e' P).trans (by
        rw [(z0 P).2 ((hI P).2 (by rintro _ ⟨u, hu, c, rfl⟩; exact hP u hu c)), map_zero])
  have z2 : L.mulVec z = L.mulVec (w.1 • g w.2) := _root_.funext fun i => by
    have := (ey z (X i)).symm.trans ((e' _).trans (h1 (X i)))
    rwa [eval_X, eval_X] at this
  obtain rfl : eval z k = r := (e' k).trans h2
  exact w3 z z1 z2 hr

theorem exists_denominator_ne_zero_of_integral_on_cone (h : IsCompactImmersion U g)
    (h₁ : IsUnibranch U fun _ : Unit => g) {u₀ : E} (hu : u₀ ∈ U)
    {a b : MvPolynomial ι ℂ} (hb : ∃ u ∈ U, ∃ c : ℂ, eval (c • g u) b ≠ 0)
    {Q : Polynomial (MvPolynomial ι ℂ)} (hQ : Q.Monic)
    (h₂ : ∀ u ∈ U, ∀ c : ℂ, eval (c • g u) b ≠ 0 →
      Q.eval₂ (eval (c • g u)) (eval (c • g u) a / eval (c • g u) b) = 0) :
    ∃ a' b' : MvPolynomial ι ℂ, eval (g u₀) b' ≠ 0 ∧
      ∀ u ∈ U, ∀ c : ℂ, eval (c • g u) (a * b' - a' * b) = 0 := by
  obtain ⟨L, k, j, P, -, -, -, h3, h4⟩ := exists_projection_primitive_element_of_unibranch h h₁ hu
  obtain ⟨u, hu', c, hc⟩ := hb
  obtain ⟨G, hG⟩ :=
    h4 a b Q ⟨_, ⟨u, hu', c, rfl⟩, hc⟩ hQ ((eval_eq_zero_or_of_mul_on_coneOver h (P := b) (by
    rintro _ ⟨u, hu, c, rfl⟩
    rw [map_mul]
    by_cases d : eval (c • g u) b = 0
    · rw [d, zero_mul]
    · have := Polynomial.scaleRoots_eval₂_mul (p := Q) (eval (c • g u))
        (eval (c • g u) a / eval (c • g u) b) b
      rw [mul_div_cancel₀ _ d, Polynomial.eval₂_at_apply, h₂ u hu c d, mul_zero] at this
      rw [this, mul_zero])).resolve_left fun d => hc (d _ ⟨u, hu', c, rfl⟩))
  exact ⟨_, _, h3, fun u hu c => hG _ ⟨u, hu, c, rfl⟩⟩

end Abc.ProjectiveModel

end
