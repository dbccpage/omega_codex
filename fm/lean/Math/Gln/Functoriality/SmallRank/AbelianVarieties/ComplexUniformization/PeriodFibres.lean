import Gln.Functoriality.SmallRank.AbelianVarieties.ComplexUniformization.RiemannForms
import Gln.Functoriality.SmallRank.ModuliSpaces.UnitaryShimuraHecke.HodgeBundleCharts
import Gln.Functoriality.SmallRank.AbelianVarieties.AbelianSchemes.IsogenyCriterion
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.LocallyIsomorphicOnBase.IffIsoOverField
section
set_option backward.isDefEq.respectTransparency.types false
set_option linter.unusedSectionVars false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NumberField Filter Topology
open CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup
open scoped Matrix TensorProduct Classical
noncomputable section
namespace UnitaryShimuraModels.PeriodMap₃
open AbS
variable {c : UnitaryAlgebraSetting} {i : Lev c.D}
theorem mkExp {g : ℕ} {X : AbS ℂ g} {d : X.Lie} {Γ e ℓ} (hU : UnitarySimilitudeShimura.Unif X.f X.L g Γ e) (hL : IsLieDifferentialOfUniformization d Γ e ℓ) :
    ∃ ex : d.V →+ X.P ℂ, IsExp X d ex ∧ (∀ v, (ex v).1 = (e.symm (QuotientAddGroup.mk (ℓ v))).1) ∧
      ∀ v, ex v = 0 ↔ ℓ v ∈ Γ := by
  let e' : X.Pt (𝟙 _) ≃+ _ := AddEquiv.mk' (M := X.Pt (𝟙 _)) e hU.add
  let r : X.Pt (𝟙 _) →+ X.P ℂ := Pt.res X (spm (algebraMap ℂ ℂ)) (Category.comp_id _)
  have hr : ∀ x, (r x).1 = x.1 := fun x => by
    show spm (algebraMap ℂ ℂ) ≫ x.1 = _
    rw [Adm.alg_self, Category.id_comp]
  have hi : Function.Injective r := fun x y h => Subtype.ext (by rw [← hr, ← hr, h])
  let ex : d.V →+ X.P ℂ := r.comp (e'.symm.toAddMonoidHom.comp
    ((QuotientAddGroup.mk' Γ.toAddSubgroup).comp ℓ.toLinearMap.toAddMonoidHom))
  have h1 : ∀ v, (ex v).1 = (e.symm (QuotientAddGroup.mk (ℓ v))).1 := fun v => hr _
  refine ⟨ex, ⟨Γ, e, ℓ, hU, hL, h1⟩, h1, fun v => ?_⟩
  show r (e'.symm (QuotientAddGroup.mk (ℓ v))) = 0 ↔ _
  rw [map_eq_zero_iff r hi, map_eq_zero_iff _ e'.symm.injective, QuotientAddGroup.eq_zero_iff]
  rfl
section
variable {T : Type} [CommRing T] {g : ℕ} {X : AbS T g} {σ : T →+* ℂ} {Y : AbS ℂ g} {gA : Y.A ⟶ X.A}
def psh (hb : IsBC σ X Y gA) : Y.P ℂ →+ X.Pt (spm σ) :=
  (Pt.res X (𝟙 _) (by rw [Adm.alg_self, Category.id_comp, Category.id_comp])).comp (Cl.push hb _)
theorem psh_val (hb : IsBC σ X Y gA) (x : Y.P ℂ) : (psh hb x).1 = x.1 ≫ gA := Category.id_comp _
theorem fib_ext (hb : IsBC σ X Y gA) {x y : Sp ℂ ⟶ Y.A} (hx : x ≫ Y.f = 𝟙 _) (hy : y ≫ Y.f = 𝟙 _)
    (h : x ≫ gA = y ≫ gA) : x = y := hb.pb.hom_ext h (hx.trans hy.symm)
theorem P_over (x : Y.P ℂ) : x.1 ≫ Y.f = 𝟙 _ := x.2.trans (Adm.alg_self ℂ)
end
theorem torsion_family_eq_of_connected (hy : Hy) {Z : Type} [TopologicalSpace Z] [PreconnectedSpace Z] {T : Type} [CommRing T] [Algebra ℂ T]
    {g : ℕ} {X : AbS T g} {σ : Z → (T →+* ℂ)} (s s' : ∀ z, X.Pt (spm (σ z))) {m m' : ℕ} (hm : 0 < m) (hm' : 0 < m')
    (h : ∀ z, m • s z = 0) (h' : ∀ z, m' • s' z = 0) (hs : CF fun z => (s z).1) (hs' : CF fun z => (s' z).1)
    (z₀ : Z) (h0 : (s z₀).1 = (s' z₀).1) (z : Z) : (s z).1 = (s' z).1 :=
  congrArg Subtype.val (hy.tors Z T g X σ s s' (m * m') (Nat.mul_pos hm hm')
    (fun z => by rw [mul_comm, mul_smul, h, smul_zero]) (fun z => by rw [mul_smul, h', smul_zero]) hs hs' z₀
    (Subtype.ext h0) z)
theorem embNsmul (x : FiniteAdelicUnitGroupData c) (n : ℕ) (y : c.B) : emb c x (n • y) = n • emb c x y := by
  rw [emb, emb, ← map_nsmul, TensorProduct.tmul_smul, mul_smul_comm]
theorem Pr0.tors {O : AbelianVarietyWithLevel₂ c i} {d ex β x J q} (h : Pr0 O d ex β x J q) {n : ℕ} {y} (hn : n • emb c x y ∈ c.D.Λ) :
    n • ex (J y) = 0 := by rw [← map_nsmul, ← map_nsmul, h.ker, embNsmul]; exact hn
abbrev LL {g : ℕ} (lam : Fin (2 * g) → Fin g → ℂ) : (Fin (2 * g) → ℝ) →ₗ[ℝ] (Fin g → ℂ) :=
  Fintype.linearCombination ℝ lam
theorem LL_bijective_of_linearIndependent {g : ℕ} {lam : Fin (2 * g) → Fin g → ℂ} (h : LinearIndependent ℝ lam) : Function.Bijective (LL lam) := by
  have h1 : Function.Injective (LL lam) := linearIndependent_iff_injective_fintypeLinearCombination.1 h
  refine ⟨h1, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_).1 h1⟩
  simp [Module.finrank_pi_fintype, mul_comm]
theorem linearCombination_mem_span_iff {g : ℕ} {lam : Fin (2 * g) → Fin g → ℂ} (h : LinearIndependent ℝ lam) (t : Fin (2 * g) → ℝ) :
    LL lam t ∈ Submodule.span ℤ (Set.range lam) ↔ ∃ n : Fin (2 * g) → ℤ, t = fun r => (n r : ℝ) := by
  rw [Submodule.mem_span_range_iff_exists_fun]
  refine exists_congr fun n => ?_
  have : ∑ r, n r • lam r = LL lam fun r => (n r : ℝ) := by
    simp [Fintype.linearCombination_apply, Int.cast_smul_eq_zsmul]
  rw [this, (LL_bijective_of_linearIndependent h).1.eq_iff, eq_comm]
variable {T : Type} [CommRing T]
structure Fib (o : NaiveModuliObject₂ i T) (d : o.X.Lie) (b : Fin c.D.g → d.V) (σ : T →+* ℂ)
    (lam : Fin (2 * c.D.g) → Fin c.D.g → ℂ) (exz : (Fin c.D.g → ℂ) → (Sp ℂ ⟶ o.X.A)) : Type 1 where
  o' : NaiveModuliObject₂ i ℂ
  g : o'.X.A ⟶ o.X.A
  bc : o.IsNaiveObjectBaseChange₂ σ o' g
  d' : o'.X.Lie
  b' : Fin c.D.g → d'.V
  tan : IsTangentBaseChange σ d d' g b b'
  ℓ : d'.V ≃ₗ[ℂ] (Fin c.D.g → ℂ)
  hℓ : ∀ j, ℓ (b' j) = Pi.single j 1
  ex : d'.V →+ o'.X.P ℂ
  exp : IsExp o'.X d' ex
  ker : ∀ v, ex v = 0 ↔ ℓ v ∈ Submodule.span ℤ (Set.range lam)
  ind : LinearIndependent ℝ lam
  val : ∀ v, (ex v).1 ≫ g = exz (ℓ v)
theorem exists_continuous_period_fibres (hy : Hy) [Algebra ℂ T] [Algebra.FiniteType ℂ T] (n : ℕ)
    [Algebra.IsStandardSmoothOfRelativeDimension n ℂ T] (o : NaiveModuliObject₂ i T) (d : o.X.Lie)
    (b : Module.Basis (Fin c.D.g) T d.V) (σ₀ : T →ₐ[ℂ] ℂ) :
    ∃ (ch : Chart T n σ₀) (exz : (Fin n → ℂ) → (Fin c.D.g → ℂ) → (Sp ℂ ⟶ o.X.A))
      (lam : Fin (2 * c.D.g) → (Fin n → ℂ) → Fin c.D.g → ℂ),
      (∀ r, DifferentiableOn ℂ (lam r) (Metric.ball 0 ch.r)) ∧
      (∀ w : Metric.ball (0 : Fin n → ℂ) ch.r → Fin c.D.g → ℂ, Continuous w → CF fun z => exz z.1 (w z)) ∧
      ∀ z ∈ Metric.ball 0 ch.r, Nonempty (Fib o d b (ch.σ z).toRingHom (fun r => lam r z) (exz z)) := by
  obtain ⟨ch, exz, lam, h1, h2, h3⟩ := hy.per T n _ o.X d b σ₀
  refine ⟨ch, exz, lam, h1, fun w hw z₀ U h0 => ?_, fun z hz => ?_⟩
  · have hc : Continuous fun z : Metric.ball (0 : Fin n → ℂ) ch.r => (z.1, w z) := continuous_subtype_val.prodMk hw
    have ho := (h2 U 0).1
    have he : ∀ᶠ z in 𝓝 z₀, ⊤ ≤ exz z.1 (w z) ⁻¹ᵁ U :=
      (hc.continuousAt.eventually_mem (ho.mem_nhds ⟨z₀.2, h0⟩)).mono fun z h => h.2
    refine ⟨he, fun φ => ?_⟩
    obtain ⟨F, hF, hv⟩ := (h2 U φ).2
    have := ContinuousAt.comp (f := fun z : Metric.ball (0 : Fin n → ℂ) ch.r => (z.1, w z))
      (hF.continuousOn.continuousAt (ho.mem_nhds ⟨z₀.2, h0⟩)) hc.continuousAt
    refine this.congr (he.mono fun z h => ?_)
    show F (z.1, w z) = val _ U φ
    rw [val, dif_pos h, hv z.1 _ h z.2]
  · obtain ⟨o', g, bc⟩ := (hy.ob _ _ T ℂ (ch.σ z).toRingHom).1 i o
    obtain ⟨⟨d'⟩, -⟩ := lieEx_holds ℂ _ o'.X
    obtain ⟨b', tan⟩ := Om.tan_ex bc.1 d d' b
    obtain ⟨e, ℓ, hU, hL, h4, h5, h6⟩ := h3 z hz o'.X g d' b' bc.1 fun j => tan _ _ _ _ j
    obtain ⟨ex, e1, e2, e3⟩ := mkExp hU hL
    exact ⟨⟨o', g, bc, d', b', tan, ℓ, h4, ex, e1, e3, h5, fun v => by rw [e2, h6]⟩⟩
end UnitaryShimuraModels.PeriodMap₃
end
end
section
set_option backward.isDefEq.respectTransparency.types false
set_option linter.unusedSectionVars false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NumberField Filter Topology
open CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup
open scoped Matrix TensorProduct Classical
noncomputable section
namespace UnitaryShimuraModels.PeriodMap₃
open AbS
variable {c : UnitaryAlgebraSetting} {i : Lev c.D} {T : Type} [CommRing T] [Algebra ℂ T]
theorem exists_isLatticePresentation_family₂ (hy : Hy) [IsNoetherianRing T] {Z : Type} [TopologicalSpace Z] [PreconnectedSpace Z] {o : NaiveModuliObject₂ i T}
    {d : o.X.Lie} {b : Fin c.D.g → d.V} {σ : Z → (T →ₐ[ℂ] ℂ)} (hσ : ∀ t, Continuous fun z => σ z t)
    {lam : Z → Fin (2 * c.D.g) → Fin c.D.g → ℂ} (hl : ∀ r, Continuous fun z => lam z r)
    {exz : Z → (Fin c.D.g → ℂ) → (Sp ℂ ⟶ o.X.A)} (hx : ∀ w : Z → Fin c.D.g → ℂ, Continuous w → CF fun z => exz z (w z))
    (F : ∀ z, Fib o d b (σ z).toRingHom (lam z) (exz z)) (z₀ : Z) {β x J₀ q}
    (h : Pr0 (ob (F z₀).o') (F z₀).d' (F z₀).ex β x J₀ q) :
    ∃ cf : c.B →+ (Fin (2 * c.D.g) → ℝ), ∀ z, ∃ J, Pr0 (ob (F z).o') (F z).d' (F z).ex β x J q ∧
      ∀ y, (F z).ℓ (J y) = LL (lam z) (cf y) := by
  let L₀ := LinearEquiv.ofBijective _ (LL_bijective_of_linearIndependent (F z₀).ind)
  let cf : c.B →+ (Fin (2 * c.D.g) → ℝ) :=
    L₀.symm.toLinearMap.toAddMonoidHom.comp ((F z₀).ℓ.toLinearMap.toAddMonoidHom.comp J₀)
  let J : ∀ z, c.B →+ (F z).d'.V := fun z =>
    (F z).ℓ.symm.toLinearMap.toAddMonoidHom.comp ((LL (lam z)).toAddMonoidHom.comp cf)
  have hJ : ∀ z y, (F z).ℓ (J z y) = LL (lam z) (cf y) := fun z y => (F z).ℓ.apply_symm_apply _
  have h0 : ∀ y, J z₀ y = J₀ y := fun y => (F z₀).ℓ.injective ((hJ z₀ y).trans (L₀.apply_symm_apply _))
  have hk : ∀ z y, (F z).ex (J z y) = 0 ↔ emb c x y ∈ c.D.Λ := fun z y => by
    rw [← h.ker, ← h0, (F z).ker, (F z₀).ker, hJ, hJ, linearCombination_mem_span_iff (F z).ind, linearCombination_mem_span_iff (F z₀).ind]
  have ht : ∀ z {n : ℕ} {y}, n • emb c x y ∈ c.D.Λ → n • (F z).ex (J z y) = 0 := fun z n y hn => by
    rw [← map_nsmul, ← map_nsmul, hk, embNsmul]; exact hn
  have hc : ∀ y, CF fun z => ((F z).ex (J z y)).1 ≫ (F z).g := fun y => by
    simp only [Fib.val, hJ]
    refine hx _ ?_
    simp only [Fintype.linearCombination_apply]
    exact continuous_finsetSum _ fun r _ => (hl r).const_smul (cf y r)
  have hc' : ∀ y, CF fun z => (psh (F z).bc.1 ((F z).ex (J z y))).1 := fun y => by
    simp only [psh_val]; exact hc y
  have hsec : ∀ (P : o.X.Pt (𝟙 _)) (n : ℕ) y, 0 < n → n • P = 0 →
      ((F z₀).ex (J z₀ y)).1 ≫ (F z₀).g = spm (σ z₀).toRingHom ≫ P.1 →
      ∀ z, ((F z).ex (J z y)).1 ≫ (F z).g = spm (σ z).toRingHom ≫ P.1 := fun P n y hn hP e z => by
    obtain ⟨m, hm, hm'⟩ := c.D.tors (emb c x y)
    have := torsion_family_eq_of_connected hy (fun z => psh (F z).bc.1 ((F z).ex (J z y)))
      (fun z => Pt.res o.X (spm (σ z).toRingHom) (Category.comp_id _) P) hm hn
      (fun z => by rw [← map_nsmul, ht z hm', map_zero]) (fun z => by rw [← map_nsmul, hP, map_zero]) (hc' y)
      ((hy.cf Z).1 _ _ P.1 _ ((hy.cf Z).2 T (fun z => (σ z).toRingHom) hσ)) z₀ ((psh_val _ _).trans e) z
    exact (psh_val _ _).symm.trans this
  refine ⟨cf, fun z => ⟨J z, ⟨(F z).exp, h.lat, fun y y' e => ?_, hk z, fun v hv => ?_, fun a y => ?_,
    fun j y e => ?_, fun s y e => ?_, fun m y y' hm e e' => ?_⟩, hJ z⟩⟩
  · have e1 := congrArg (F z).ℓ e
    rw [hJ, hJ] at e1
    refine h.inj ?_
    rw [← h0, ← h0]
    exact (F z₀).ℓ.injective (by rw [hJ, hJ, (LL_bijective_of_linearIndependent (F z).ind).1 e1])
  · obtain ⟨t, ht⟩ := (LL_bijective_of_linearIndependent (F z).ind).2 ((F z).ℓ v)
    rw [(F z).ker, ← ht, linearCombination_mem_span_iff (F z).ind, ← linearCombination_mem_span_iff (F z₀).ind] at hv
    obtain ⟨y, hy'⟩ := h.onto ((F z₀).ℓ.symm (LL (lam z₀) t)) (by
      rw [(F z₀).ker, LinearEquiv.apply_symm_apply]; exact hv)
    refine ⟨y, (F z).ℓ.injective ?_⟩
    rw [hJ, ← ht]
    congr 1
    apply (LL_bijective_of_linearIndependent (F z₀).ind).1
    rw [← hJ, h0, hy', LinearEquiv.apply_symm_apply]
  · obtain ⟨m, hm, hm'⟩ := c.D.tors (emb c x y)
    obtain ⟨n, hn, hn'⟩ := c.D.tors (emb c x (y * (c.b.eO a).unop))
    have hv : ∀ z (p : (F z).o'.X.P ℂ), (orderActionOnPoints (F z).o'.ι a p).1 ≫ (F z).g = (p.1 ≫ (F z).g) ≫ Hom.m (End.h (o.ι a)) :=
      fun z p => by rw [Hom.app_val, Category.assoc, (F z).bc.2.1, Category.assoc]
    have := torsion_family_eq_of_connected hy (fun z => psh (F z).bc.1 ((F z).ex (J z (y * (c.b.eO a).unop))))
      (fun z => psh (F z).bc.1 (orderActionOnPoints (F z).o'.ι a ((F z).ex (J z y)))) hn hm
      (fun z => by rw [← map_nsmul, ht z hn', map_zero])
      (fun z => by rw [← map_nsmul, ← map_nsmul, ht z hm', map_zero, map_zero]) (hc' _)
      (by simp only [psh_val, hv]; exact (hy.cf Z).1 _ _ _ _ (hc y)) z₀ (by rw [h0, h0, h.lin]) z
    rw [psh_val, psh_val] at this
    exact Subtype.ext (fib_ext (F z).bc.1 (P_over _) (P_over _) this)
  · have := hsec (o.u.P j) i.n y (by have := i.hn; omega) (o.u.P_torsion j)
      (by rw [h0, h.P j y e]; exact (F z₀).bc.2.2.2.1 j) z
    exact fib_ext (F z).bc.1 (P_over _) ((F z).o'.u.P j).2 (this.trans ((F z).bc.2.2.2.1 j).symm)
  · have := hsec (o.Q s) i.m y i.hm (o.Q_tors s) (by rw [h0, h.Q s y e]; exact (F z₀).bc.2.2.2.2 s) z
    exact fib_ext (F z).bc.1 (P_over _) ((F z).o'.Q s).2 (this.trans ((F z).bc.2.2.2.2 s).symm)
  · exact hy.weil Z T _ o.X o.u.pol σ (fun z => (F z).o'.X) (fun z => (F z).g) (fun z => (F z).o'.u.pol)
      (fun z => (F z).ex (J z y)) (fun z => (F z).ex (J z y')) m hm o.u.pol_isInvertible (fun z => (F z).bc.1)
      (fun z => (F z).bc.2.2.1) (fun z => ht z e) (fun z => ht z e') (hc y) (hc y') z₀ _
      (by rw [h0, h0]; exact h.weil m y y' hm e e') z
structure At (E : PeriodMapSetting₂ c i) (o : NaiveModuliObject₂ i T) (d : o.X.Lie) (b : Fin c.D.g → d.V) (σ : T →+* ℂ) (j : TripleClasses₂ i)
    (w : c.B → Fin c.D.g → ℂ) (u : Fin c.D.N → ℂ) : Type 1 where
  o' : NaiveModuliObject₂ i ℂ
  g : o'.X.A ⟶ o.X.A
  bc : o.IsNaiveObjectBaseChange₂ σ o' g
  d' : o'.X.Lie
  b' : Fin c.D.g → d'.V
  tan : IsTangentBaseChange σ d d' g b b'
  ℓ : d'.V ≃ₗ[ℂ] (Fin c.D.g → ℂ)
  hℓ : ∀ j, ℓ (b' j) = Pi.single j 1
  ex : d'.V →+ o'.X.P ℂ
  hu : u ∈ UnitarySimilitudeShimura.Neg (NegTransposeInverseForm j.out)
  J : c.B →+ d'.V
  q : ℚ
  κ : (Fin c.D.N → ℂ) →ₗ[ℂ] d'.V
  pr : IsPeriodPresentation (ob o') d' ex (mkT j.out u hu) J q κ
  hJ : ∀ y, ℓ (J y) = w y
theorem PeriodMapSetting₂.pt_fib (E : PeriodMapSetting₂ c i) {y : Sp T ⟶ E.Y} (h : y ≫ E.f = spm (algebraMap ℂ T)) {o : NaiveModuliObject₂ i T} {s : E.R →+* T}
    (ho : y ≫ E.a ≫ E.S.c = E.S.pt s o) (σ : T →ₐ[ℂ] ℂ) {o' g} (bc : o.IsNaiveObjectBaseChange₂ σ.toRingHom o' g) :
    (spm σ.toRingHom ≫ y) ≫ E.f = 𝟙 _ ∧ (spm σ.toRingHom ≫ y) ≫ E.a ≫ E.S.c = E.S.pt E.ρ o' := by
  have h1 : (spm σ.toRingHom ≫ y) ≫ E.f = 𝟙 _ := by
    rw [Category.assoc, h, ← specMap_comp₂₈, ← specMap_id₁₀]; congr 1; ext x; simp
  have h2 := E.S.pt_bc s _ o o' g bc
  have h3 : σ.toRingHom.comp s = E.ρ := by
    apply SpecialisationMapLemmas.eq_of_specMap_eq₃
    rw [← E.S.pt_over _ o', h2, ← ho, ← Category.id_comp (spm E.ρ), ← h1]
    simp only [Category.assoc, ← E.pb.w]
  rw [h3] at h2
  exact ⟨h1, by rw [h2, Category.assoc, ho]⟩
theorem fam (hy : Hy) (E : PeriodMapSetting₂ c i) [Algebra.FiniteType ℂ T] (n : ℕ)
    [Algebra.IsStandardSmoothOfRelativeDimension n ℂ T] {y : Sp T ⟶ E.Y} (h : y ≫ E.f = spm (algebraMap ℂ T))
    {o : NaiveModuliObject₂ i T} {s : E.R →+* T} (ho : y ≫ E.a ≫ E.S.c = E.S.pt s o) (d : o.X.Lie)
    (b : Module.Basis (Fin c.D.g) T d.V) (σ₀ : T →ₐ[ℂ] ℂ) :
    ∃ (ch : Chart T n σ₀) (j : TripleClasses₂ i) (w : (Fin n → ℂ) → c.B → Fin c.D.g → ℂ) (u : (Fin n → ℂ) → Fin c.D.N → ℂ),
      (∀ t, DifferentiableOn ℂ (fun z => w z t) (Metric.ball 0 ch.r)) ∧
      ∀ z ∈ Metric.ball 0 ch.r, Nonempty (At E o d b (ch.σ z).toRingHom j (w z) (u z)) := by
  have : IsNoetherianRing T := Algebra.FiniteType.isNoetherianRing ℂ T
  obtain ⟨ch, exz, lam, h1, h2, h3⟩ := exists_continuous_period_fibres hy n o d b σ₀
  let Z := Metric.ball (0 : Fin n → ℂ) ch.r
  have : PreconnectedSpace Z := Subtype.preconnectedSpace (convex_ball _ _).isPreconnected
  let F := fun z : Z => (h3 z.1 z.2).some
  have hp : ∀ z : Z, ∃ (j : TripleClasses₂ i) (u hu J q κ : _), IsPeriodPresentation (ob (F z).o') (F z).d' (F z).ex (mkT j.out u hu) J q κ :=
    fun z => by
      obtain ⟨e1, e2⟩ := E.pt_fib h ho (ch.σ z) (F z).bc
      obtain ⟨τ, hτ⟩ := E.rep_of hy e1 e2
      obtain ⟨j, u, hu, h4⟩ := E.rep_out hy hτ
      exact ⟨j, u, hu, E.exists_isPeriodPresentation_of_rep hy h4 e2 _ (F z).exp⟩
  obtain ⟨j, u₀, hu₀, J₀, q, κ₀, h0⟩ := hp ⟨0, Metric.mem_ball_self ch.pos⟩
  obtain ⟨cf, hcf⟩ := exists_isLatticePresentation_family₂ hy (σ := fun z : Z => ch.σ z) (lam := fun z r => lam r z.1) (exz := fun z => exz z.1)
    (fun t => (ch.hol t).continuousOn.domRestrict) (fun r => (h1 r).continuousOn.domRestrict) h2 F _ h0.toPr0
  have h5 : ∀ z : Fin n → ℂ, ∃ u, z ∈ Z →
      Nonempty (At E o d b (ch.σ z).toRingHom j (fun t => LL (fun r => lam r z) (cf t)) u) := fun z => by
    by_cases hz : z ∈ Z
    · obtain ⟨J, h6, h7⟩ := hcf ⟨z, hz⟩
      obtain ⟨j', u', hu', J', q', κ', h8⟩ := hp ⟨z, hz⟩
      obtain ⟨u, hu, h9⟩ := Pr0.ext (τ := j.out) hy h6 h8
      let G := F ⟨z, hz⟩
      exact ⟨u, fun _ => ⟨⟨G.o', G.g, G.bc, G.d', G.b', G.tan, G.ℓ, G.hℓ, G.ex, hu, J, q, κ', h9, h7⟩⟩⟩
    · exact ⟨0, fun h => absurd h hz⟩
  choose u hu using h5
  refine ⟨ch, j, _, u, fun t => ?_, hu⟩
  simp only [Fintype.linearCombination_apply]
  exact DifferentiableOn.fun_sum fun r _ => (h1 r).const_smul (cf t r)
end UnitaryShimuraModels.PeriodMap₃
end
end
section
set_option backward.isDefEq.respectTransparency.types false
set_option linter.unusedSectionVars false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NumberField Filter Topology
open CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup
open scoped Matrix TensorProduct Classical
noncomputable section
namespace UnitaryShimuraModels.PeriodMap₃
open AbS
variable {c : UnitaryAlgebraSetting} {i : Lev c.D} {T : Type} [CommRing T] [Algebra ℂ T]
theorem chart_ex (hy : Hy) [Algebra.FiniteType ℂ T] (n : ℕ) [Algebra.IsStandardSmoothOfRelativeDimension n ℂ T]
    {g : ℕ} (X : AbS ℂ g) (σ₀ : T →ₐ[ℂ] ℂ) : Nonempty (Chart T n σ₀) := by
  obtain ⟨⟨d⟩, hd⟩ := lieEx_holds ℂ _ X
  obtain ⟨X', gA, hb⟩ := bcEx_holds ℂ T (algebraMap ℂ T) g X
  obtain ⟨⟨d'⟩, -⟩ := lieEx_holds T _ X'
  obtain ⟨e, -⟩ := Om.tan_e hb d d'
  have h1 : Module.finrank ℂ d.V = g := by
    have := hd d ⟨⊥, Ideal.isPrime_bot⟩
    rwa [Module.rankAtStalk_eq_finrank_of_free] at this
  obtain ⟨ch, -⟩ := hy.per T n g X' d' ((Algebra.TensorProduct.basis T (Module.finBasisOfFinrankEq ℂ d.V h1)).map e) σ₀
  exact ⟨ch⟩
def HasHolomorphicLift₂ (E : PeriodMapSetting₂ c i) (Φ : TripleClasses₂ i → (Fin c.D.N → ℂ) → (Sp ℂ ⟶ E.Y) → Prop) (n : ℕ) (y : Sp T ⟶ E.Y) (σ₀ : T →ₐ[ℂ] ℂ) :
    Prop := ∃ (ch : Chart T n σ₀) (j : TripleClasses₂ i) (v : (Fin n → ℂ) → Fin c.D.N → ℂ),
  DifferentiableOn ℂ v (Metric.ball 0 ch.r) ∧ ∀ z ∈ Metric.ball 0 ch.r, Φ j (v z) (spm (ch.σ z).toRingHom ≫ y)
theorem loc (hy : Hy) (E : PeriodMapSetting₂ c i) (Φ) [Algebra.FiniteType ℂ T] (n : ℕ)
    [Algebra.IsStandardSmoothOfRelativeDimension n ℂ T] {y : Sp T ⟶ E.Y} (h : y ≫ E.f = spm (algebraMap ℂ T))
    (σ₀ : T →ₐ[ℂ] ℂ)
    (H : ∀ (T' : Type) [CommRing T'] [Algebra ℂ T'] [Algebra.FiniteType ℂ T']
      [Algebra.IsStandardSmoothOfRelativeDimension n ℂ T'] (φ : T →+* T') (o : NaiveModuliObject₂ i T') (s : E.R →+* T')
      (d : o.X.Lie) (_ : Module.Basis (Fin c.D.g) T' d.V) (σ : T' →ₐ[ℂ] ℂ),
      (spm φ ≫ y) ≫ E.f = spm (algebraMap ℂ T') → (spm φ ≫ y) ≫ E.a ≫ E.S.c = E.S.pt s o →
      HasHolomorphicLift₂ E Φ n (spm φ ≫ y) σ) : HasHolomorphicLift₂ E Φ n y σ₀ := by
  obtain ⟨o, ho⟩ := E.S.pt_surj ((algebraMap ℂ T).comp E.ρ) (y ≫ E.a ≫ E.S.c) (by
    rw [Category.assoc, Category.assoc, E.pb.w, ← Category.assoc, h, specMap_comp₂₈])
  obtain ⟨⟨d⟩, hd⟩ := lieEx_holds T _ o.X
  obtain ⟨f, hf, ⟨b⟩⟩ := hy.fl T d.V _ σ₀.toRingHom (hd d)
  let T' := Localization.Away f
  have i0 := Algebra.IsStandardSmoothOfRelativeDimension.localization_away (S := T') f
  have i1 : Algebra.IsStandardSmoothOfRelativeDimension n ℂ T' := by
    have := Algebra.IsStandardSmoothOfRelativeDimension.trans n 0 ℂ T T'
    rwa [zero_add] at this
  have i2 := Algebra.IsStandardSmoothOfRelativeDimension.isStandardSmooth n (R := ℂ) (S := T')
  let σ' : T' →ₐ[ℂ] ℂ := IsLocalization.Away.liftAlgHom f (f := σ₀) (Ne.isUnit hf)
  have hσ : ∀ t, σ' (algebraMap T T' t) = σ₀ t := fun t => IsLocalization.Away.lift_eq f (Ne.isUnit hf) t
  obtain ⟨o', g, bc⟩ := (hy.ob _ _ T T' (algebraMap T T')).1 i o
  obtain ⟨⟨d'⟩, -⟩ := lieEx_holds T' _ o'.X
  obtain ⟨e, -⟩ := Om.tan_e bc.1 d d'
  obtain ⟨ch', j, v, h1, h2⟩ := H T' (algebraMap T T') o' _ d' (b.map e) σ'
    (by rw [Category.assoc, h, ← specMap_comp₂₈, ← IsScalarTower.algebraMap_eq])
    (by rw [E.S.pt_bc _ _ o o' g bc, ho, Category.assoc])
  obtain ⟨X₀, -⟩ := bcEx_holds T ℂ σ₀.toRingHom _ o.X
  obtain ⟨ch₀⟩ := chart_ex hy n X₀ σ₀
  obtain ⟨ch, w, h3, h4⟩ := hy.cl T T' f n σ₀ σ' hσ ch₀ ch'
  refine ⟨ch, j, v ∘ w, h1.comp h3 fun z hz => (h4 z hz).1, fun z hz => ?_⟩
  have e1 : (ch.σ z).toRingHom = (ch'.σ (w z)).toRingHom.comp (algebraMap T T') :=
    RingHom.ext fun t => ((h4 z hz).2 t).symm
  rw [e1, specMap_comp₂₈, Category.assoc]
  exact h2 _ (h4 z hz).1
theorem vecMul_rows {N : ℕ} {I : Type} [Fintype I] (κ : (Fin N → ℂ) →ₗ[ℂ] (I → ℂ)) (t : Fin N → ℂ) :
    t ᵥ* (Matrix.of fun m l => κ (Pi.single m 1) l) = κ t := by
  ext l
  rw [LinearMap.pi_apply_eq_sum_univ κ t]
  simp only [Matrix.vecMul, dotProduct, Matrix.of_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [show (Pi.single m (1 : ℂ) : Fin N → ℂ) = fun j => if m = j then 1 else 0 by
    ext a; simp [Pi.single_apply, eq_comm]]
theorem hol (hy : Hy) (E : PeriodMapSetting₂ c i) : E.Hol := by
  intro T _ _ _ n _ y σ₀ h
  refine loc hy E (fun j u p => ∃ hu, E.Rep (mkT j.out u hu) p) n h σ₀ ?_
  intro T' _ _ _ _ φ o s d b σ h ho
  obtain ⟨ch, j, w, u, h1, h2⟩ := fam hy E n h ho d b σ
  have h0 := Metric.mem_ball_self (x := (0 : Fin n → ℂ)) ch.pos
  let A := fun z hz => (h2 z hz).some
  let M : (Fin n → ℂ) → Matrix (Fin c.D.N) (Fin c.D.g) ℂ := fun z => if hz : z ∈ Metric.ball 0 ch.r then
    Matrix.of fun m l => ((A z hz).ℓ.toLinearMap ∘ₗ (A z hz).κ) (Pi.single m 1) l else 0
  have hM : ∀ z hz t, t ᵥ* M z = (A z hz).ℓ ((A z hz).κ t) := fun z hz t => by
    simp only [M, dif_pos hz]; exact vecMul_rows _ t
  obtain ⟨r, sc, hr, hr', h3, h4, -⟩ := hy.nrm n _ _ _ ch.r u M ch.pos (hy.span c) (neg_ne (A 0 h0).hu)
    (fun e => by
      have := hM 0 h0 1
      rw [e, Matrix.vecMul_zero, eq_comm, LinearEquiv.map_eq_zero_iff, map_eq_zero_iff _ (A 0 h0).pr.injectivePeriodPresentation] at this
      exact one_ne_zero this) (by
      rintro _ ⟨t, rfl⟩
      refine ((h1 (t * aB c)).sub ((h1 t).const_smul (aC' c))).congr fun z hz => ?_
      have := (A z hz).pr.kap t
      rw [uu_mkT] at this
      rw [hM z hz, ← this, map_sub, map_smul, (A z hz).hJ, (A z hz).hJ]; rfl)
  obtain ⟨ch₁, e1, e2⟩ := hy.shrinkHypothesis _ n σ ch r hr hr'
  refine ⟨ch₁, j, _, e1 ▸ h4, fun z hz => ?_⟩
  rw [e1] at hz
  have hz' := Metric.ball_subset_ball hr' hz
  obtain ⟨p1, p2⟩ := E.pt_fib h ho (ch.σ z) (A z hz').bc
  rw [e2]
  exact ⟨_, E.rep_of_isPeriodPresentation hy p1 p2 ((A z hz').pr.smul (h3 z hz))⟩
end UnitaryShimuraModels.PeriodMap₃
end
end
section
set_option backward.isDefEq.respectTransparency.types false
set_option linter.unusedSectionVars false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NumberField Filter Topology
open CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup
open scoped Matrix TensorProduct Classical
noncomputable section
namespace UnitaryShimuraModels.PeriodMap₃
open AbS
variable {c : UnitaryAlgebraSetting} {i : Lev c.D} {T T' : Type} [CommRing T] [CommRing T']
theorem baseChange_of_localBaseChange_complex {φ : T →+* ℂ} {u : NaiveModuliObject₂ i T} {o : NaiveModuliObject₂ i ℂ} {g} (h : Md.NaiveObjectLocalBaseChange φ u o g) : u.IsNaiveObjectBaseChange₂ φ o g :=
  ⟨h.b.bc, h.ι, (Polarisation.locIsoOnBase_iff_nonempty_iso_of_field _ _ _).1
    ((Cl.locIso_iff o.u.f (Cl.invertible_pullback _ u.u.pol_isInvertible) o.u.pol_isInvertible).2 h.b.li), h.b.P, h.Q⟩
theorem exists_iso_of_localBaseChange_id {o o' : NaiveModuliObject₂ i ℂ} {G} (h : Md.NaiveObjectLocalBaseChange (RingHom.id ℂ) o o' G) :
    ∃ θ : Hom o'.X o.X, Hom.m θ = G ∧ AbelianVarietyWithLevel₂.Iso (ob o') (ob o) θ := by
  obtain ⟨h0, w, hh⟩ := Md.isBaseChange_id_iff.1 h.b.bc
  exact ⟨⟨⟨G, w⟩, hh⟩, rfl, h0, fun b => Hom.ext' (h.ι b),
    (Cl.locIso_iff o'.u.f (Cl.invertible_pullback _ o.u.pol_isInvertible) o'.u.pol_isInvertible).2 h.b.li,
    fun j => (h.b.P j).trans (by rw [specMap_id₁₀]; exact Category.id_comp _),
    fun j => (h.Q j).trans (by rw [specMap_id₁₀]; exact Category.id_comp _)⟩
theorem tan_refl {g : ℕ} {X : AbS T g} (d : X.Lie) (v : d.V) : Om.IsTangentVectorBaseChange (RingHom.id T) d d (𝟙 _) v v := by
  intro A _ inst J h a _
  let L : Sp A ⟶ X.A := (d.τ A J h (a ⊗ₜ v)).1
  have key : ∀ inst' : Algebra T A, inst' = inst → L ≫ 𝟙 _ = (d.τ A J h (a ⊗ₜ v)).1 := by
    rintro _ rfl; exact Category.comp_id _
  exact key ((algebraMap T A).comp (RingHom.id T)).toAlgebra (Algebra.algebra_ext _ _ fun _ => rfl)
theorem D_tan {g : ℕ} {X X' : AbS T g} {d : X.Lie} {d' : X'.Lie} {θ : Hom X' X} {D} (hD : Lie.IsDifferentialOf d' d θ D) {v v'}
    (h : Om.IsTangentVectorBaseChange (RingHom.id T) d d' (Hom.m θ) v v') : D v' = v := by
  have h1 : Lie.IsDifferentialOf d d (Hom.id X) LinearMap.id := fun A _ _ J h a v => Subtype.ext (Category.comp_id _)
  exact Om.tan_uniq (IsBC.id X) (Om.tan_D (Φ := Hom.id X) (Φ₁ := θ) (b := 𝟙 _) rfl h1 hD h) (tan_refl d v)
theorem kap_eq {N : ℕ} {W : Type} [AddCommGroup W] [Module ℂ W] {κ : (Fin N → ℂ) →ₗ[ℂ] W} {f : Fin N → W}
    {M : Matrix (Fin N) (Fin N) ℂ} (h : ∀ m, κ (Pi.single m 1) = ∑ l, M m l • f l) (t : Fin N → ℂ) :
    κ t = ∑ l, (t ᵥ* M) l • f l := by
  have e : t = ∑ m, t m • Pi.single m (1 : ℂ) := by ext a; simp [Pi.single_apply]
  conv_lhs => rw [e]
  simp only [map_sum, map_smul, h, Finset.smul_sum, smul_smul, Matrix.vecMul, dotProduct, Finset.sum_smul]
  exact Finset.sum_comm
theorem det_ne {N : ℕ} {W : Type} [AddCommGroup W] [Module ℂ W] {κ : (Fin N → ℂ) →ₗ[ℂ] W} {f : Fin N → W}
    {M : Matrix (Fin N) (Fin N) ℂ} (hκ : Function.Injective κ) (h : ∀ m, κ (Pi.single m 1) = ∑ l, M m l • f l) :
    M.det ≠ 0 := fun e => by
  obtain ⟨t, h0, h1⟩ := Matrix.exists_vecMul_eq_zero_iff.2 e
  exact h0 (hκ (by rw [kap_eq h, h1]; simp))
theorem kap_mem (hy : Hy) {O : AbelianVarietyWithLevel₂ c i} {d ex τ J q κ} (h : IsPeriodPresentation O d ex τ J q κ) {Da}
    (hD : Lie.IsDifferentialOf d d (End.h (O.ι c.D.a)) Da) (t) : κ t ∈ LinearMap.ker (Da - aC c • (1 : Module.End ℂ d.V)) := by
  obtain ⟨Dv, hDv⟩ := Obj.diffHom lieD_holds d O.ι
  have e0 : Dv c.D.a = Da := (lieD_holds ℂ _ _ _ _ d d _).unique (hDv _) hD
  have hq := Obj.quad c.D Dv (sC c.k c.I.φ)
  rw [e0, Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one] at hq
  have h1 : ∀ Y, κ (uu τ ᵥ* Y) ∈ LinearMap.ker (Da - aC c • (1 : Module.End ℂ d.V)) := fun Y => by
    have hY : Y ∈ Submodule.span ℂ (Set.range c.I.ψ) := hy.span c ▸ Submodule.mem_top
    induction hY using Submodule.span_induction with
    | mem Y hY =>
      obtain ⟨y, rfl⟩ := hY
      rw [← h.kap, h.toPr0.da hy hD]
      exact LinearMap.congr_fun hq (J y)
    | zero => simp
    | add a b _ _ ha hb => rw [Matrix.vecMul_add, map_add]; exact add_mem ha hb
    | smul s a _ ha => rw [Matrix.vecMul_smul, map_smul]; exact Submodule.smul_mem _ _ ha
  obtain ⟨a, ha⟩ := Function.ne_iff.1 (uu_ne_zero τ)
  have ha' : uu τ a ≠ 0 := ha
  have e : t = uu τ ᵥ* Matrix.of fun a' b => if a' = a then (uu τ a)⁻¹ * t b else 0 := by
    ext b; simp [Matrix.vecMul, dotProduct, ha']
  rw [e]; exact h1 _
variable {E : PeriodMapSetting₂ c i} {ω : Coc E.S.X} (W : HodgeBundleData E.S ω)
theorem str_eq {a : ω.I} {φ : Γ(E.S.X, ω.U a) →+* T} {x : Sp T ⟶ E.S.X} (hx : spm φ ≫ (ω.aff a).fromSpec = x)
    {s : E.R →+* T} (hs : x ≫ E.S.f = spm s) : φ.comp (W.str a) = s := by
  apply SpecialisationMapLemmas.eq_of_specMap_eq₃
  rw [specMap_comp₂₈, ← E.S.pt_over _ (W.u a), ← W.hu, ← hs, ← hx]; simp only [Category.assoc]
theorem comp_eq_point_of_localBaseChange (hy : Hy) {a : ω.I} {φ : Γ(E.S.X, ω.U a) →+* T} {x : Sp T ⟶ E.S.X}
    (hx : spm φ ≫ (ω.aff a).fromSpec = x) {s : E.R →+* T} (hs : x ≫ E.S.f = spm s) {o g}
    (h : Md.NaiveObjectLocalBaseChange φ (W.u a) o g) : x ≫ E.S.c = E.S.pt s o := by
  rw [← str_eq W hx hs, Om.moduliPoint_comp_of_localBaseChange hy.ob E.S.toMod _ h, ← W.hu, ← hx, Category.assoc]
theorem exists_localBaseChange_of_point (hy : Hy) {a : ω.I} {φ : Γ(E.S.X, ω.U a) →+* T} {x : Sp T ⟶ E.S.X}
    (hx : spm φ ≫ (ω.aff a).fromSpec = x) {s : E.R →+* T} {o} (h : x ≫ E.S.c = E.S.pt s o) :
    ∃ g, Md.NaiveObjectLocalBaseChange φ (W.u a) o g := by
  have hs : x ≫ E.S.f = spm s := by rw [← Category.assoc, h, E.S.pt_over]
  obtain ⟨o₁, g₁, h₁⟩ := (hy.ob _ _ _ T φ).1 i (W.u a)
  obtain ⟨θ, hθ⟩ := Md.NaiveObjectLocalBaseChange.iso_iff.1 ((E.S.pt_iff _ _ _).1 (h.symm.trans (comp_eq_point_of_localBaseChange W hy hx hs (Om.moduli_localBaseChange_of_baseChange h₁))))
  exact ⟨_, (Om.moduli_localBaseChange_of_baseChange h₁).comp hθ (RingHom.id_comp _)⟩
theorem fr_at {a : ω.I} {φ : Γ(E.S.X, ω.U a) →+* T} {o g} (h : Md.NaiveObjectLocalBaseChange φ (W.u a) o g) {d : o.X.Lie} {f'}
    (ht : IsTangentBaseChange φ (W.d a) d g (W.f a) f') {Da} (hD : Lie.IsDifferentialOf d d (End.h (o.ι c.D.a)) Da) :
    Om.Fr f' Da ((φ.comp (W.str a)) (E.s₀ (c.D.τ c.D.a))) :=
  Om.isEigenspaceFrame_baseChange h.b.bc h.ι (W.hD a) hD ((W.str a).comp E.s₀) (E.ok.2.2.map (W.str a)) ⟨W.ind a, W.spn a⟩ ht
def HasFrameDeterminant₂ (a : ω.I) (φ : Γ(E.S.X, ω.U a) →+* ℂ) (j : TripleClasses₂ i) (u : Fin c.D.N → ℂ) (t : ℂ) : Prop :=
  ∃ (hu : u ∈ UnitarySimilitudeShimura.Neg (NegTransposeInverseForm j.out)) (o : NaiveModuliObject₂ i ℂ) (g : _) (d : o.X.Lie) (f' ex J q κ : _)
    (M : Matrix (Fin c.D.N) (Fin c.D.N) ℂ), Md.NaiveObjectLocalBaseChange φ (W.u a) o g ∧ IsTangentBaseChange φ (W.d a) d g (W.f a) f' ∧
    IsPeriodPresentation (ob o) d ex (mkT j.out u hu) J q κ ∧ (∀ m, κ (Pi.single m 1) = ∑ l, M m l • f' l) ∧ M.det = t
variable {W} {a : ω.I} {φ : Γ(E.S.X, ω.U a) →+* ℂ} {j : TripleClasses₂ i} {u : Fin c.D.N → ℂ} {t t' : ℂ}
theorem HasFrameDeterminant₂.ne (h : HasFrameDeterminant₂ W a φ j u t) : t ≠ 0 := by
  obtain ⟨_, _, _, _, _, _, _, _, _, M, -, -, h1, h2, rfl⟩ := h
  exact det_ne h1.injectivePeriodPresentation h2
theorem HasFrameDeterminant₂.smul (h : HasFrameDeterminant₂ W a φ j u t) {s : ℂ} (hs : s ≠ 0) : HasFrameDeterminant₂ W a φ j (s • u) ((s ^ c.D.N)⁻¹ * t) := by
  obtain ⟨hu, o, g, d, f', ex, J, q, κ, M, h0, h1, h2, h3, rfl⟩ := h
  refine ⟨_, o, g, d, f', ex, J, q, _, s⁻¹ • M, h0, h1, h2.smul hs, fun m => ?_, by simp⟩
  simp [h3, Finset.smul_sum, smul_smul]
theorem HasFrameDeterminant₂.uniq (hy : Hy) (h : HasFrameDeterminant₂ W a φ j u t) (h' : HasFrameDeterminant₂ W a φ j u t') : t = t' := by
  obtain ⟨hu, o, g, d, f, ex, J, q, κ, M, h0, h1, h2, h3, rfl⟩ := h
  obtain ⟨_, o', g', d', f', ex', J', q', κ', M', h0', h1', h2', h3', rfl⟩ := h'
  obtain ⟨G, rfl, hG⟩ := Om.moduli_localBaseChange_cancel h0 h0' (RingHom.id_comp _)
  obtain ⟨θ, rfl, hθ⟩ := exists_iso_of_localBaseChange_id hG
  obtain ⟨D, hD, -⟩ := lieD_holds ℂ _ _ _ _ d' d θ
  have h4 := Om.tan_cancel h0.b.bc hG.b.bc h1 h1'
  have h5 : ∀ l, D (f' l) = f l := fun l => D_tan hD (Om.tangentBaseChange_iff_forall.1 h4 l)
  have h6 := E.uniq hy h2 (hy.pi c i (ob o') (ob o) θ d' d ex' ex D _ J' q' κ' hθ hD h2.exp h2')
  obtain ⟨Da, hDa, -⟩ := lieD_holds ℂ _ _ _ _ d d (End.h (o.ι c.D.a))
  have hi := (fr_at W h0 h1 hDa).1
  congr 1
  ext m l
  refine Fintype.linearIndependent_iffₛ.1 hi (M m) (M' m) ?_ l
  rw [← h3, ← h6, LinearMap.comp_apply, h3']
  simp [h5]
theorem HasFrameDeterminant₂.inv (hy : Hy) (h : HasFrameDeterminant₂ W a φ j u t) {γ} (hγ : γ ∈ GG i j.out) :
    HasFrameDeterminant₂ W a φ j (u ᵥ* c.I.ψ (γ⁻¹ : c.Bˣ)) t := by
  obtain ⟨hu, o, g, d, f', ex, J, q, κ, M, h0, h1, h2, h3, h4⟩ := h
  have e : IsEquivalentThrough i j.out.β j.out.x j.out.β j.out.x γ⁻¹ 1 := inv_mem hγ
  have hu' := neg_rel i (τ := j.out) (τ' := mkT j.out u hu) e
  rw [uu_mkT] at hu'
  exact ⟨hu', o, g, d, f', ex, _, _, κ, M, h0, h1, h2.hom hy (τ := mkT j.out _ hu') e (by rw [uu_mkT, uu_mkT]), h3, h4⟩
theorem over_rho {y : Sp ℂ ⟶ E.Y} (h : y ≫ E.f = 𝟙 _) : (y ≫ E.a) ≫ E.S.f = spm E.ρ := by
  rw [Category.assoc, E.pb.w, ← Category.assoc, h, Category.id_comp]
theorem HasFrameDeterminant₂.rep (hy : Hy) (h : HasFrameDeterminant₂ W a φ j u t) {y : Sp ℂ ⟶ E.Y} (h0 : y ≫ E.f = 𝟙 _)
    (hx : spm φ ≫ (ω.aff a).fromSpec = y ≫ E.a) : E.π hy j u = y := by
  obtain ⟨hu, o, g, d, f', ex, J, q, κ, M, h1, -, h2, -⟩ := h
  exact E.π_eq hy (E.rep_of_isPeriodPresentation hy h0 ((Category.assoc _ _ _).symm.trans (comp_eq_point_of_localBaseChange W hy hx (over_rho h0) h1)) h2)
theorem exists_frame_matrix_of_isPeriodPresentation (hy : Hy) {y : Sp ℂ ⟶ E.Y} (h0 : y ≫ E.f = 𝟙 _) (hx : spm φ ≫ (ω.aff a).fromSpec = y ≫ E.a)
    {o g} (h : Md.NaiveObjectLocalBaseChange φ (W.u a) o g) {d : o.X.Lie} {f'} (ht : IsTangentBaseChange φ (W.d a) d g (W.f a) f') {τ ex J q κ}
    (hp : IsPeriodPresentation (ob o) d ex τ J q κ) :
    ∃ M : Matrix (Fin c.D.N) (Fin c.D.N) ℂ, ∀ m, κ (Pi.single m 1) = ∑ l, M m l • f' l := by
  obtain ⟨Da, hDa, -⟩ := lieD_holds ℂ _ _ _ _ d d (End.h (o.ι c.D.a))
  have h1 := (fr_at W h ht hDa).2
  rw [str_eq W hx (over_rho h0), show E.ρ (E.s₀ (c.D.τ c.D.a)) = aC c from RingHom.congr_fun E.hs _] at h1
  choose M hM using fun m => (Submodule.mem_span_range_iff_exists_fun ℂ).1 (h1 ▸ kap_mem hy hp hDa (Pi.single m 1))
  exact ⟨M, fun m => (hM m).symm⟩
theorem exists_hasFrameDeterminant₂ (hy : Hy) (hu : u ∈ UnitarySimilitudeShimura.Neg (NegTransposeInverseForm j.out)) (hx : spm φ ≫ (ω.aff a).fromSpec = E.π hy j u ≫ E.a) :
    ∃ t, HasFrameDeterminant₂ W a φ j u t := by
  obtain ⟨o, g, h₁⟩ := (hy.ob _ _ _ ℂ φ).1 i (W.u a)
  have h := Om.moduli_localBaseChange_of_baseChange h₁
  have hr := E.π_rep hy j hu
  obtain ⟨⟨d⟩, -⟩ := lieEx_holds ℂ _ o.X
  obtain ⟨f', ht⟩ := Om.tan_ex h₁.1 (W.d a) d (W.f a)
  obtain ⟨ex, he⟩ := hy.ec.1 _ _ d
  obtain ⟨J, q, κ, hp⟩ := E.exists_isPeriodPresentation_of_rep hy hr
    ((Category.assoc _ _ _).symm.trans (comp_eq_point_of_localBaseChange W hy hx (over_rho hr.1) h)) d he
  obtain ⟨M, hM⟩ := exists_frame_matrix_of_isPeriodPresentation hy hr.1 hx h ht hp
  exact ⟨_, hu, o, g, d, f', ex, J, q, κ, M, h, ht, hp, hM, rfl⟩
theorem HasFrameDeterminant₂.chg (hy : Hy) (h : HasFrameDeterminant₂ W a φ j u t) {a' : ω.I} {φ' : Γ(E.S.X, ω.U a') →+* ℂ} {x : Sp ℂ ⟶ E.S.X}
    (hx : spm φ ≫ (ω.aff a).fromSpec = x) (hx' : spm φ' ≫ (ω.aff a').fromSpec = x) (hs : x ≫ E.S.f = spm E.ρ)
    (hU : ⊤ ≤ x ⁻¹ᵁ (ω.U a ⊓ ω.U a')) :
    HasFrameDeterminant₂ W a' φ' j u (t * evalAt _ _ hU (ω.c a a' : Γ(E.S.X, ω.U a ⊓ ω.U a'))) := by
  obtain ⟨hu, o, g, d, f, ex, J, q, κ, M, h0, h1, h2, h3, rfl⟩ := h
  obtain ⟨g', h0'⟩ := exists_localBaseChange_of_point W hy hx' (comp_eq_point_of_localBaseChange W hy hx hs h0)
  obtain ⟨f', h1'⟩ := Om.tan_ex h0'.b.bc (W.d a') d (W.f a')
  subst hx
  obtain ⟨m, h4, h5⟩ := W.chg a a' ℂ φ φ' o d g g' f f' hU (baseChange_of_localBaseChange_complex h0) (baseChange_of_localBaseChange_complex h0') hx'.symm h1 h1'
  refine ⟨hu, o, g', d, f', ex, J, q, κ, M * m, h0', h1', h2, fun k => ?_, by rw [Matrix.det_mul, h5]⟩
  simp only [h3, h4, Finset.smul_sum, smul_smul, Matrix.mul_apply, Finset.sum_smul]
  exact Finset.sum_comm
end UnitaryShimuraModels.PeriodMap₃
end
end
section
set_option backward.isDefEq.respectTransparency.types false
set_option linter.unusedSectionVars false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NumberField Filter Topology
open CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup
open scoped Matrix TensorProduct Classical
noncomputable section
namespace UnitaryShimuraModels.PeriodMap₃
open AbS
variable {c : UnitaryAlgebraSetting} {i : Lev c.D} {E : PeriodMapSetting₂ c i} {ω : Coc E.S.X} (W : HodgeBundleData E.S ω) {T : Type} [CommRing T] [Algebra ℂ T]
theorem at_fr (hy : Hy) {a : ω.I} {φ : Γ(E.S.X, ω.U a) →+* T} {y : Sp T ⟶ E.Y} (h : y ≫ E.f = spm (algebraMap ℂ T))
    (hx : spm φ ≫ (ω.aff a).fromSpec = y ≫ E.a) {o g} (h0 : Md.NaiveObjectLocalBaseChange φ (W.u a) o g) {d : o.X.Lie} {f}
    (hf : IsTangentBaseChange φ (W.d a) d g (W.f a) f) {Da} (hD : Lie.IsDifferentialOf d d (End.h (o.ι c.D.a)) Da) {b : Fin c.D.g → d.V}
    {tt : Fin c.D.g → Fin c.D.N → T}
    (ht : ∀ j, Da (b j) = φ (W.str a (E.s₀ (c.D.τ c.D.a'))) • b j + ∑ l, tt j l • f l)
    (σ : T →ₐ[ℂ] ℂ) {j w u} (A : At E o d b σ.toRingHom j w u) :
    ∃ M : Matrix (Fin c.D.N) (Fin c.D.N) ℂ, HasFrameDeterminant₂ W a (σ.toRingHom.comp φ) j u M.det ∧
      ∀ y l, ((u ᵥ* c.I.ψ y) ᵥ* M) l = ∑ r, w y r * σ (tt r l) := by
  have p1 : (spm σ.toRingHom ≫ y) ≫ E.f = 𝟙 _ := by
    rw [Category.assoc, h, ← specMap_comp₂₈, ← specMap_id₁₀]; congr 1; ext x; simp
  have p2 : spm (σ.toRingHom.comp φ) ≫ (ω.aff a).fromSpec = (spm σ.toRingHom ≫ y) ≫ E.a := by
    rw [specMap_comp₂₈, Category.assoc, hx, Category.assoc]
  have n1 := h0.comp (Om.moduli_localBaseChange_of_baseChange A.bc) rfl
  obtain ⟨f', hf'⟩ := Om.tan_ex A.bc.1 d A.d' f
  have t1 := Om.tan_comp hf hf'
  obtain ⟨M, hM⟩ := exists_frame_matrix_of_isPeriodPresentation hy p1 p2 n1 t1 A.pr
  refine ⟨M, ⟨A.hu, A.o', _, A.d', f', A.ex, A.J, A.q, A.κ, M, n1, t1, A.pr, hM, rfl⟩, fun y l => ?_⟩
  obtain ⟨Da', hD', -⟩ := lieD_holds ℂ _ _ _ _ A.d' A.d' (End.h (A.o'.ι c.D.a))
  have hi := (fr_at W n1 t1 hD').1
  have ha : σ (φ (W.str a (E.s₀ (c.D.τ c.D.a')))) = aC' c :=
    (RingHom.congr_fun (str_eq W p2 (over_rho p1)) _).trans (RingHom.congr_fun E.hs _)
  have h1 : ∀ r, Da' (A.b' r) = aC' c • A.b' r + ∑ l, σ (tt r l) • f' l := fun r => by
    have e1 := Om.tan_D (A.bc.2.1 c.D.a) hD hD' (Om.tangentBaseChange_iff_forall.1 A.tan r)
    have e2 : IsTangentBaseChange σ.toRingHom d A.d' A.g (Fin.cons (b r) f : Fin (c.D.N + 1) → _) (Fin.cons (A.b' r) f') :=
      Om.tangentBaseChange_iff_forall.2 (Fin.cases (Om.tangentBaseChange_iff_forall.1 A.tan r) (Om.tangentBaseChange_iff_forall.1 hf'))
    have e3 := Om.tan_lin A.bc.1 e1 e2 (fun _ => Fin.cons (φ (W.str a (E.s₀ (c.D.τ c.D.a')))) (tt r))
      (fun _ => by rw [Fin.sum_univ_succ]; exact ht r) ()
    rw [Fin.sum_univ_succ] at e3
    rw [← ha]; exact e3
  have h2 : A.J y = ∑ r, w y r • A.b' r := A.ℓ.injective (by
    rw [A.hJ, map_sum]; ext s; simp [A.hℓ, Pi.single_apply])
  have h3 := A.pr.kap y
  rw [uu_mkT, kap_eq hM, A.pr.toPr0.da hy hD', h2] at h3
  refine Fintype.linearIndependent_iffₛ.1 hi _ (fun l => ∑ r, w y r * σ (tt r l)) ?_ l
  rw [← h3]
  simp only [map_sum, map_smul, h1, smul_add, Finset.sum_add_distrib, Finset.smul_sum, smul_smul, Finset.sum_smul,
    mul_comm (aC' c), add_sub_cancel_left]
  exact Finset.sum_comm
def Fr (hy : Hy) (a : ω.I) (j : TripleClasses₂ i) (u : Fin c.D.N → ℂ) : Prop :=
  ∃ φ, spm φ ≫ (ω.aff a).fromSpec = E.π hy j u ≫ E.a ∧ HasFrameDeterminant₂ W a φ j u 1
variable {W}
theorem HasFrameDeterminant₂.mem {a φ j u t} (h : HasFrameDeterminant₂ W a φ j u t) : u ∈ UnitarySimilitudeShimura.Neg (NegTransposeInverseForm j.out) := h.elim fun hu _ => hu
theorem fr_of (hy : Hy) {a φ j u} (h : HasFrameDeterminant₂ W a φ j u 1) {y : Sp ℂ ⟶ E.Y} (h0 : y ≫ E.f = 𝟙 _)
    (hx : spm φ ≫ (ω.aff a).fromSpec = y ≫ E.a) : Fr W hy a j u ∧ E.π hy j u = y :=
  ⟨⟨φ, by rw [h.rep hy h0 hx, hx], h⟩, h.rep hy h0 hx⟩
theorem fr_hol (hy : Hy) (a : ω.I) [Algebra.FiniteType ℂ T] (n : ℕ)
    [Algebra.IsStandardSmoothOfRelativeDimension n ℂ T] (y : Sp T ⟶ E.Y) (σ₀ : T →ₐ[ℂ] ℂ)
    (h : y ≫ E.f = spm (algebraMap ℂ T)) (hU : ⊤ ≤ (y ≫ E.a) ⁻¹ᵁ ω.U a) :
    HasHolomorphicLift₂ E (fun j u p => Fr W hy a j u ∧ E.π hy j u = p) n y σ₀ := by
  refine loc hy E _ n h σ₀ ?_
  intro T' _ _ _ _ χ o s d b σ h ho
  have hx : spm (χ.comp (Om.ev _ _ hU)) ≫ (ω.aff a).fromSpec = (spm χ ≫ y) ≫ E.a := by
    rw [specMap_comp₂₈, Category.assoc, Om.ev_spec, Category.assoc]
  generalize χ.comp (Om.ev _ _ hU) = φ at hx
  generalize spm χ ≫ y = y at *
  obtain ⟨g, h0⟩ := exists_localBaseChange_of_point W hy hx ((Category.assoc _ _ _).trans ho)
  obtain ⟨f, hf⟩ := Om.tan_ex h0.b.bc (W.d a) d (W.f a)
  obtain ⟨Dv, hDv⟩ := Obj.diffHom lieD_holds d o.ι
  have hq := Obj.quad c.D Dv ((φ.comp (W.str a)).comp E.s₀)
  rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one] at hq
  have h1 := (fr_at W h0 hf (hDv c.D.a)).2
  have hm : ∀ r, Dv c.D.a (b r) - φ (W.str a (E.s₀ (c.D.τ c.D.a'))) • b r ∈ Submodule.span T' (Set.range f) :=
    fun r => by rw [h1]; exact LinearMap.congr_fun hq (b r)
  choose tt htt using fun r => (Submodule.mem_span_range_iff_exists_fun T').1 (hm r)
  have ht : ∀ j, Dv c.D.a (b j) = φ (W.str a (E.s₀ (c.D.τ c.D.a'))) • b j + ∑ l, tt j l • f l := fun r => by
    rw [htt]; simp
  obtain ⟨ch, j, w, u, h2, h3⟩ := fam hy E n h ho d b σ
  have hz0 := Metric.mem_ball_self (x := (0 : Fin n → ℂ)) ch.pos
  have h4 : ∀ z, ∃ M : Matrix (Fin c.D.N) (Fin c.D.N) ℂ, z ∈ Metric.ball 0 ch.r →
      HasFrameDeterminant₂ W a ((ch.σ z).toRingHom.comp φ) j (u z) M.det ∧
      ∀ y l, ((u z ᵥ* c.I.ψ y) ᵥ* M) l = ∑ r, w z y r * ch.σ z (tt r l) := fun z => by
    by_cases hz : z ∈ Metric.ball 0 ch.r
    · obtain ⟨M, hM⟩ := at_fr W hy h hx h0 hf (hDv _) ht (ch.σ z) (h3 z hz).some
      exact ⟨M, fun _ => hM⟩
    · exact ⟨0, fun h => absurd h hz⟩
  choose M hM using h4
  obtain ⟨r, sc, hr, hr', h5, h6⟩ := hy.nd n _ _ ch.r u M (NeZero.pos _) ch.pos (hy.span c)
    (neg_ne (hM 0 hz0).1.mem) (hM 0 hz0).1.ne (by
      rintro _ ⟨t, rfl⟩
      refine differentiableOn_pi.2 fun l => DifferentiableOn.congr ?_ fun z hz => (hM z hz).2 t l
      exact DifferentiableOn.fun_sum fun r _ => (differentiableOn_pi.1 (h2 t) r).mul (ch.hol _))
  obtain ⟨ch₁, e1, e2⟩ := hy.shrinkHypothesis _ n σ ch r hr hr'
  refine ⟨ch₁, j, _, e1 ▸ h6, fun z hz => ?_⟩
  rw [e1] at hz
  have hz' := Metric.ball_subset_ball hr' hz
  have h7 := (hM z hz').1.smul (h5 z hz).1
  rw [(h5 z hz).2, inv_mul_cancel₀ (hM z hz').1.ne] at h7
  rw [e2]
  exact fr_of hy h7 (by rw [Category.assoc, h, ← specMap_comp₂₈, ← specMap_id₁₀]; congr 1; ext x; simp)
    (by rw [specMap_comp₂₈, Category.assoc, hx, Category.assoc])
variable (W) in
def taut (hy : Hy) : (E.per hy (hol hy E)).Taut ω E.a where
  Fr := Fr W hy
  mem := by
    rintro a j v ⟨φ, h1, h2⟩
    refine ⟨h2.mem, ?_⟩
    show ⊤ ≤ (E.π hy j v ≫ E.a) ⁻¹ᵁ ω.U a
    rw [← h1, Scheme.Hom.comp_preimage, (ω.aff a).fromSpec_preimage_self]
    exact le_rfl
  ex a j v hv hU := by
    have hx := Om.ev_spec _ (ω.aff a) hU
    obtain ⟨t, ht⟩ := exists_hasFrameDeterminant₂ (W := W) hy hv hx
    obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq t (NeZero.pos c.D.N)
    have h0 : s ≠ 0 := fun e => ht.ne (by rw [← hs, e, zero_pow (NeZero.ne _)])
    have h1 := ht.smul h0
    rw [hs, inv_mul_cancel₀ ht.ne] at h1
    exact ⟨s, (fr_of hy h1 (E.π_rep hy j hv).1 hx).1⟩
  uniq := by
    rintro a j v s ⟨φ, h1, h2⟩
    have h0 := (E.π_rep hy j h2.mem).1
    constructor
    · rintro ⟨φ', h1', h2'⟩
      have hs : s ≠ 0 := fun e => neg_ne h2'.mem (by rw [e, zero_smul])
      have h3 := h2.smul hs
      rw [h3.rep hy h0 h1, ← h1] at h1'
      rw [Om.ring_ext _ h1'] at h2'
      simpa using h3.uniq hy h2'
    · intro hs
      have h3 := h2.smul (s := s) fun e => by simp [e, NeZero.ne] at hs
      rw [hs, inv_one, one_mul] at h3
      exact (fr_of hy h3 h0 h1).1
  inv := by
    rintro a j v ⟨φ, h1, h2⟩ _ ⟨γ, hγ, rfl⟩
    rw [tr_mulVec]
    exact (fr_of hy (h2.inv hy hγ) (E.π_rep hy j h2.mem).1 h1).1
  chg := by
    rintro a a' j v s h ⟨φ, h1, h2⟩ hs
    have h0 := (E.π_rep hy j h2.mem).1
    have hx := Om.ev_spec _ (ω.aff a') (h.trans ((E.π hy j v ≫ E.a).preimage_mono inf_le_right))
    have h3 := h2.chg hy h1 hx (over_rho h0) h
    have hs' : s ^ c.D.N = evalAt (E.π hy j v ≫ E.a) _ h (ω.c a a' : Γ(E.S.X, ω.U a ⊓ ω.U a')) := hs
    rw [one_mul, ← hs'] at h3
    have h4 : s ^ c.D.N ≠ 0 := h3.ne
    have h5 := h3.smul (s := s) fun e => h4 (by rw [e, zero_pow (NeZero.ne _)])
    rw [inv_mul_cancel₀ h4] at h5
    exact (fr_of hy h5 h0 hx).1
  hol a T _ _ _ n _ y σ₀ h hU := fr_hol hy a n y σ₀ h hU
theorem perEx (hy : Hy) : PerEx := by
  intro c i R _ _ s₀ S ρ Y f a h1 h2 h3 h4
  let E : PeriodMapSetting₂ c i := ⟨R, s₀, S, ρ, Y, f, a, h1, h2, h3, h4⟩
  refine ⟨E.per hy (hol hy E), fun j => (Quotient.out j : c.Tri).β, fun j => (Quotient.out j : c.Tri).x,
    fun j => ⟨rfl, (Quotient.out j : c.Tri).herm⟩, fun j u hu => ?_, fun ω W => ⟨taut (E := E) W hy⟩⟩
  obtain ⟨-, p, o, h⟩ := E.π_rep hy j hu
  exact ⟨mkT _ u hu, p, o, rfl, rfl, uu_mkT _ u hu, h⟩
end UnitaryShimuraModels.PeriodMap₃
end
end
