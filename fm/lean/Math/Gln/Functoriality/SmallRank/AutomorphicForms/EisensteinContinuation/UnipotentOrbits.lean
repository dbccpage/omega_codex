import Gln.Functoriality.SmallRank.AutomorphicForms.EisensteinContinuation.OrbitIntegralVanishing
import Gln.Functoriality.SmallRank.AutomorphicForms.EisensteinContinuation.UnipotentCocompactness
import Gln.Functoriality.SmallRank.AutomorphicForms.EisensteinContinuation.BruhatStatement
import Gln.Functoriality.SmallRank.AutomorphicForms.GlobalIntertwiningOperator.HeightIntegrability
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
open scoped ENNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace EisensteinContinuation.L
open SymplecticTransfer AdelicSymplecticBasics AdelicThetaCover AbstractUnfolding EisensteinContinuation.C
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] {S0 : Finset (Pl F)} {n j : ℕ}
abbrev MaximalParabolicRadical (S0 : Finset (Pl F)) (n j : ℕ) := adelicUnipotentRadicalSp (F := F) S0 (maximalParabolicWeight n j)
abbrev twistedWeylElementSp (n : ℕ) (F : Type) [Field F] : Sp n F := mS (Jn n F) * wSp n F
theorem w0_triv {β : Sym n F} (h : (twistedWeylElementSp n F)⁻¹ * nS β * (twistedWeylElementSp n F)⁻¹⁻¹ ∈ GlobalIntertwining.RationalSiegelParabolic n F) : nS β = 1 := by
  obtain ⟨a, b, h⟩ := h
  have h1 := GlobalIntertwining.low_triv (β := symCongruence (Jn n F)⁻¹.val β) (a := a) (b := b) (a' := 1) (by
    rw [← siegelLevi_conj_siegelUnipotent, siegelLevi_one₂, mul_one, ← h, siegelLevi_inv]; group)
  rw [← siegelLevi_conj_siegelUnipotent, mul_inv_eq_one, mul_eq_left] at h1
  exact h1
theorem classify (h1 : 1 ≤ j) (h2 : j ≤ n) (γ : Sp n F) : ∃ g, g * γ⁻¹ ∈ GlobalIntertwining.RationalSiegelParabolic n F ∧
    ((∃ l c, Cut l c ∧ Fil (wl l) (wl (qj n j)) g.val) ∨
      (j = n ∧ (g ∈ GlobalIntertwining.RationalSiegelParabolic n F ∨ ∃ β, g * nS β * (twistedWeylElementSp n F)⁻¹⁻¹ ∈ GlobalIntertwining.RationalSiegelParabolic n F))) := by
  classical
  obtain ⟨a, b, l, an, vals, fil⟩ := exists_std (qj n j) (fun i => by unfold qj; split_ifs <;> simp) γ
  set g := mS a * nS b * γ
  refine ⟨g, ⟨a, b, by simp [g]⟩, ?_⟩
  by_cases nc : ∃ x y, l y < l x
  · obtain ⟨x, y, hxy⟩ := nc
    set s := Finset.univ.filter fun a => l x ≤ l a
    have hs : s.Nonempty := ⟨x, by simp [s]⟩
    have m : l x ≤ l (s.max' hs) := by simpa [s] using s.max'_mem hs
    refine .inl ⟨l, s.max' hs, ⟨⟨y, not_le.1 fun h => by have := an h; omega⟩, fun u v hu hv => ?_⟩, fil⟩
    have := an hu
    have : ¬ l x ≤ l v := fun h => not_le.2 hv (s.le_max' v (by simp [s, h]))
    omega
  push Not at nc
  let o : Fin n := ⟨0, by omega⟩
  have cst : ∀ i, l i = l o := fun i => le_antisymm (nc _ _) (nc _ _)
  have nz : ∀ i : Fin n, ¬ ((∀ k, g.val (.inl k) (.inl i) * g.val (.inr k) (.inr i) = 0) ∧
      ∀ k, g.val (.inr k) (.inl i) * g.val (.inl k) (.inr i) = 0) := fun i h => by
    have := cols g (.inl i) (.inr i)
    simp [h.1, h.2, Matrix.J] at this
  have mid : j < n → ∃ i : Fin n, qj n j i = 0 := fun h => ⟨⟨j, h⟩, by simp [qj]⟩
  have top : j = n → ∀ i : Fin n, qj n j i = 1 := fun h i => by simp [qj, h]
  rcases vals o with v | v | v
  · have e : j = n := by
      by_contra e
      obtain ⟨i, hi⟩ := mid (by omega)
      exact nz i ⟨fun k => by rw [fil (.inr k) (.inr i) (by simp [wl, cst k, v, hi]), mul_zero],
        fun k => by rw [fil (.inr k) (.inl i) (by simp [wl, cst k, v, hi]), zero_mul]⟩
    refine .inr ⟨e, .inl (exists_eq_siegelLevi_mul_siegelUnipotent ?_)⟩
    ext x y; exact fil (.inr x) (.inl y) (by simp [wl, cst x, v, top e])
  · have q : qj n j o = 1 := by simp [qj, o]; omega
    exact absurd ⟨fun k => by rw [fil (.inl k) (.inl o) (by simp [wl, cst k, v, q]), zero_mul],
      fun k => by rw [fil (.inr k) (.inl o) (by simp [wl, cst k, v, q]), zero_mul]⟩ (nz o)
  · have e : j = n := by
      by_contra e
      obtain ⟨i, hi⟩ := mid (by omega)
      exact nz i ⟨fun k => by rw [fil (.inl k) (.inl i) (by simp [wl, cst k, v, hi]), zero_mul],
        fun k => by rw [fil (.inl k) (.inr i) (by simp [wl, cst k, v, hi]), mul_zero]⟩
    have z : g.val.toBlocks₁₁ = 0 := by
      ext x y; exact fil (.inl x) (.inl y) (by simp [wl, cst x, v, top e])
    have u : (g⁻¹).val.toBlocks₁₂ * g.val.toBlocks₂₁ = 1 := by
      have : (g⁻¹).val * g.val = 1 := congrArg Subtype.val (inv_mul_cancel g)
      rw [← fromBlocks_toBlocks (g⁻¹).val, ← fromBlocks_toBlocks g.val, z, fromBlocks_multiply,
        ← fromBlocks_one, fromBlocks_inj] at this
      simpa using this.1
    obtain ⟨a', b', β, e'⟩ := exists_bigcell (g := g) (IsUnit.of_mul_eq_one_right _ u)
    refine .inr ⟨e, .inr ⟨-β, ?_⟩⟩
    rw [e', inv_inv, siegelUnipotent_neg₂, mul_inv_cancel_right, mul_assoc, ← mul_assoc (wSp n F), weylElement_mul_siegelLevi, mul_assoc (mS (invTranspose _)),
      wSp_sq, ← siegelLevi_mul]
    exact mul_mem ⟨a', b', rfl⟩ ⟨_, 0, by rw [siegelUnipotent_zero₂, mul_one]⟩
def Orb (j : ℕ) (Rp : Set (Sp n F)) (g : Sp n F) : Set Rp :=
  {γ | ∃ η ∈ unipotentRadicalSp (maximalParabolicWeight n j) F, g * η * γ.1⁻¹ ∈ GlobalIntertwining.RationalSiegelParabolic n F}
theorem Orb_eq {Rp : Set (Sp n F)} {g g' η : Sp n F} (hη : η ∈ unipotentRadicalSp (maximalParabolicWeight n j) F)
    (h : g * η * g'⁻¹ ∈ GlobalIntertwining.RationalSiegelParabolic n F) : Orb j Rp g = Orb j Rp g' := by
  ext γ
  constructor
  · rintro ⟨a, ha, e⟩
    exact ⟨η⁻¹ * a, mul_mem (inv_mem hη) ha, by convert mul_mem (inv_mem h) e using 1; group⟩
  · rintro ⟨a, ha, e⟩
    exact ⟨η * a, mul_mem hη ha, by convert mul_mem h e using 1; group⟩
def Stab (S0 : Finset (Pl F)) (j : ℕ) (g : Sp n F) : Subgroup (MaximalParabolicRadical S0 n j) :=
  (((GlobalIntertwining.RationalSiegelParabolic n F).comap (MulAut.conj g).toMonoidHom).map (ιGH S0)).subgroupOf _
theorem mem_Stab {g : Sp n F} {u : MaximalParabolicRadical S0 n j} : u ∈ Stab S0 j g ↔ ∃ η, g * η * g⁻¹ ∈ GlobalIntertwining.RationalSiegelParabolic n F ∧ ιG S0 η = u.1 :=
  Iff.rfl
theorem Stab_le (g : Sp n F) : Stab S0 j g ≤ (ΓG S0 n).subgroupOf _ := fun _ ⟨η, _, e⟩ => mem_ΓG.2 ⟨η, e⟩
instance (g : Sp n F) : Countable (Stab S0 j g) := (Subgroup.inclusion_injective (Stab_le g)).countable
instance (g : Sp n F) : DiscreteTopology (Stab S0 j g) :=
  DiscreteTopology.of_continuous_injective (f := Subgroup.inclusion (Stab_le g))
    (continuous_subtype_val.subtype_mk _) (Subgroup.inclusion_injective _)
theorem reps_unique {Rp : Set (Sp n F)} (hR : IsRepsP Rp) {r r' : Rp} (h : r.1 * r'.1⁻¹ ∈ GlobalIntertwining.RationalSiegelParabolic n F) : r = r' := by
  obtain ⟨a, b, h⟩ := h
  exact Subtype.ext ((hR r.1).unique ⟨r.2, 1, 0, by simp⟩ ⟨r'.2, a, b, by rw [← h]; simp⟩)
theorem orb_reps {Rp : Set (Sp n F)} (hR : IsRepsP Rp) (g : Sp n F) : ∃ η : Orb j Rp g → MaximalParabolicRadical S0 n j,
    RepsOf ((ΓG S0 n).subgroupOf _) (Stab S0 j g) η ∧ ∀ i, ∃ η' ∈ unipotentRadicalSp (maximalParabolicWeight n j) F, (η i).1 = ιG S0 η' ∧
      g * η' * i.1.1⁻¹ ∈ GlobalIntertwining.RationalSiegelParabolic n F := by
  choose η h1 h2 using fun i : Orb j Rp g => i.2
  refine ⟨fun i => ⟨_, rationalEmbedding_mem_adelicUnipotentRadicalSp.2 (h1 i)⟩, ⟨fun i => mem_ΓG.2 ⟨_, rfl⟩, fun γ hγ => ?_⟩,
    fun i => ⟨_, h1 i, rfl, h2 i⟩⟩
  obtain ⟨η', e⟩ : ∃ η', ιG S0 η' = γ.1 := mem_ΓG.1 hγ
  have m : η' ∈ unipotentRadicalSp (maximalParabolicWeight n j) F := rationalEmbedding_mem_adelicUnipotentRadicalSp.1 (e ▸ γ.2)
  obtain ⟨r, r1, a, b, r2⟩ := (hR (g * η')).exists
  have k : g * η' * r⁻¹ ∈ GlobalIntertwining.RationalSiegelParabolic n F := ⟨a, b, by rw [r2]; simp⟩
  refine ⟨⟨⟨r, r1⟩, η', m, k⟩, ⟨η' * (η ⟨⟨r, r1⟩, η', m, k⟩)⁻¹, ?_, by simp [ιG_mul, ιG_inv, e]⟩, fun i ⟨x, x1, x2⟩ => ?_⟩
  · change g * (η' * (η ⟨⟨r, r1⟩, η', m, k⟩)⁻¹) * g⁻¹ ∈ GlobalIntertwining.RationalSiegelParabolic n F
    convert mul_mem k (inv_mem (h2 ⟨⟨r, r1⟩, η', m, k⟩)) using 1; group
  · have : x = η' * (η i)⁻¹ := ιG_injective (S0 := S0) (x2.trans (by simp [ιG_mul, ιG_inv, e]))
    subst this
    refine Subtype.ext (reps_unique hR ?_)
    have x1' : g * (η' * (η i)⁻¹) * g⁻¹ ∈ GlobalIntertwining.RationalSiegelParabolic n F := x1
    convert mul_mem (mul_mem (inv_mem (h2 i)) (inv_mem x1')) k using 1; group
def cjN (S0 : Finset (Pl F)) (j : ℕ) (g : Sp n F) : MaximalParabolicRadical S0 n j →* GA F S0 n :=
  (MulAut.conj (ιG S0 g)).toMonoidHom.comp (Subgroup.subtype _)
theorem radicalConj_apply (g : Sp n F) (u : MaximalParabolicRadical S0 n j) : cjN S0 j g u = ιG S0 g * u.1 * (ιG S0 g)⁻¹ := rfl
theorem isClosedEmbedding_radicalConj (g : Sp n F) : IsClosedEmbedding (cjN S0 j g) :=
  ((Homeomorph.mulLeft (ιG S0 g)).trans (Homeomorph.mulRight (ιG S0 g)⁻¹)).isClosedEmbedding.comp
    (isClosed_adelicRadicalSp _).isClosedEmbedding_subtypeVal
theorem swap_zero {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] [MeasurableSpace X] [MeasurableSpace Y]
    [BorelSpace X] [BorelSpace Y] [SecondCountableTopology X] [SecondCountableTopology Y] [T2Space X] [T2Space Y]
    {α : Measure X} {β : Measure Y} [SFinite α] [SFinite β] [IsFiniteMeasureOnCompacts α]
    [IsFiniteMeasureOnCompacts β] {A K : Set X} {B K' : Set Y} [IsProbabilityMeasure (α.restrict A)]
    {g : X → Y → ℂ} (hg : Continuous (Function.uncurry g)) (h1 : IsCompact K) (h2 : A ⊆ K) (h3 : IsCompact K')
    (h4 : B ⊆ K') {I : ℂ} (s1 : ∀ x, ∫ y in B, g x y ∂β = I) (s2 : ∀ y, ∫ x in A, g x y ∂α = 0) : I = 0 := by
  have hI : Integrable (Function.uncurry g) ((α.restrict A).prod (β.restrict B)) := by
    rw [Measure.prod_restrict]
    exact (hg.continuousOn.integrableOn_compact (h1.prod h3)).mono_set (Set.prod_mono h2 h4)
  have := integral_integral_swap hI
  simpa only [s1, s2, integral_const, smul_zero, probReal_univ, one_smul] using this
theorem vanish {l : LeviMeasureData F S0 n} {lam c} (hc : Cut lam c) {g : Sp n F} (fil : Fil (wl lam) (wl (qj n j)) g.val)
    {ν : Measure (MaximalParabolicRadical S0 n j)} {E} (hq : IsQ (ΓG S0 n) (MaximalParabolicRadical S0 n j) ν E) {f : MaximalParabolicRadical S0 n j → ℂ} (cf : Continuous f)
    (hf : ∀ δ ∈ Stab S0 j g, ∀ z, f (δ * z) = f z)
    (cu : ∀ u, ∃ c ∈ C2L l, ∀ (v : MaximalParabolicRadical S0 n j) (a : NormOneAdelicGL F S0 n), ∀ u' ∈ adelicUnipotentRadicalSp S0 (maximalParabolicWeight n n),
      ιG S0 g * v.1 * (ιG S0 g)⁻¹ = mA a.1 * u' → f (v * u) = c a)
    {ι : Type} {η : ι → MaximalParabolicRadical S0 n j} (hr : RepsOf ((ΓG S0 n).subgroupOf _) (Stab S0 j g) η)
    (hi : ∑' i, ∫⁻ z in E, ‖f (η i * z)‖ₑ ∂ν ≠ ∞) : ∑' i, ∫ z in E, f (η i * z) ∂ν = 0 := by
  have := hq.1
  set V := (UnipotentRadicalIntersection S0 lam c).comap (cjN S0 j g) with hV
  have Vc : IsClosed (V : Set (MaximalParabolicRadical S0 n j)) :=
    ((isClosed_adelicRadicalSp _).inter (isClosed_adelicRadicalSp _)).preimage (isClosedEmbedding_radicalConj g).continuous
  have : LocallyCompactSpace V := locallyCompactSpace_closed_subgroup Vc
  have back : ∀ x ∈ adelicUnipotentRadicalSp S0 (wl lam), (ιG S0 g)⁻¹ * x * ιG S0 g ∈ MaximalParabolicRadical S0 n j := fun x hx => by
    rw [MaximalParabolicRadical, maximalParabolicWeight_eq_wl, mem_adelicRadical_iff_rational_conj_mem fil]; simpa [mul_assoc] using hx
  have fw : ∀ u : MaximalParabolicRadical S0 n j, cjN S0 j g u ∈ adelicUnipotentRadicalSp S0 (wl lam) := fun u =>
    (mem_adelicRadical_iff_rational_conj_mem fil _).1 (maximalParabolicWeight_eq_wl n j ▸ u.2)
  obtain ⟨K, k1, k2⟩ := unipotentRadicalIntersection_cocompact (S0 := S0) hc
  obtain ⟨νV, EV, q⟩ := WhittakerFunctionals.exists_quotient_measure_of_cocompact (Γ := Stab S0 j g) (U := V)
    (((isClosedEmbedding_radicalConj g).comp Vc.isClosedEmbedding_subtypeVal).isCompact_preimage k1) fun u => by
      obtain ⟨p, p1, p2, p3⟩ := k2 _ u.2
      have e : cjN S0 j g ⟨_, back _ p2.1⟩ = ιG S0 p := by simp [radicalConj_apply, mul_assoc]
      refine ⟨⟨⟨_, back _ p2.1⟩, show cjN S0 j g _ ∈ _ from e ▸ p2⟩,
        mem_Stab.2 ⟨g⁻¹ * p * g, by simpa [mul_assoc] using p1, by simp [ιG_mul, ιG_inv]⟩, ?_⟩
      change cjN S0 j g (_ * u.1) ∈ K
      rw [map_mul, e]; exact p3
  refine orbit_zero hq.2.1 (Stab_le g) hr q (fun δ hδ u => ?_) cf.measurable hf hi fun y => ?_
  · obtain ⟨x, x1, x2⟩ := mem_Stab.1 hδ
    have e : cjN S0 j g δ = ιG S0 (g * x * g⁻¹) := by simp [radicalConj_apply, ιG_mul, ιG_inv, x2]
    have fl := hc.fil x1 (rationalEmbedding_mem_adelicUnipotentRadicalSp.1 (e ▸ fw δ))
    simp only [hV, Subgroup.mem_comap, UnipotentRadicalIntersection, Subgroup.mem_inf, fw, true_and]
    rw [map_mul, map_mul, map_inv, e]
    exact mem_adelicRadical_iff_rational_conj_mem fl _
  · obtain ⟨cc, c1, c2⟩ := cu y
    obtain ⟨νR, ER, qR⟩ := exists_isQ_adelicRadicalGL (F := F) (S0 := S0) c
    have := q.1; have := qR.1; have := qR.prob
    let i : (adelicUnipotentRadicalGL F S0 (Fin n) (m0 c)).subgroupOf (G1 F S0 _) → V := fun r =>
      ⟨⟨_, back _ (hc.levi_mem_unipotentRadicalIntersection r.2).1⟩, by
        change cjN S0 j g _ ∈ UnipotentRadicalIntersection S0 lam c
        simpa [radicalConj_apply, mul_assoc] using hc.levi_mem_unipotentRadicalIntersection r.2⟩
    have ic : Continuous i := (((continuous_const.mul (E4.continuous_adelicSiegelLevi.comp
      (continuous_subtype_val.comp continuous_subtype_val))).mul continuous_const).subtype_mk _).subtype_mk _
    have s1 : ∀ r, ∫ e in EV, f ((e * i r).1 * y) ∂νV = ∫ e in EV, f (e.1 * y) ∂νV := fun r =>
      q.integral_mul_right (f := fun e => f (e.1 * y)) (fun γ hγ u => by
        rw [Subgroup.coe_mul, mul_assoc, hf _ hγ]) (i r)
    have s2 : ∀ e : V, ∫ r in ER, f ((e * i r).1 * y) ∂νR = 0 := fun e => by
      obtain ⟨a, ha, u, hu, e1⟩ := dec e.2.2
      rw [← c1.2.2.2 _ ⟨c, hc.1, rfl⟩ νR ER qR ⟨a, adelicRadicalGL_le_normOne _ ha⟩]
      refine integral_congr_ae (ae_of_all _ fun r => c2 _ _ _ (mA_conj_mem_siegelRadical r.1.1⁻¹ hu) ?_)
      change cjN S0 j g (e.1 * (i r).1) = mA (r.1.1 * a) * _
      rw [map_mul, e1, adelicRadicalGL_mul_comm (x := r.1.1) r.2 ha, adelicSiegelLevi_mul, adelicSiegelLevi_inv]
      simp [i, radicalConj_apply, mul_assoc]
    obtain ⟨K1, a1, a2⟩ := q.2.2.2
    obtain ⟨K2, b1, b2⟩ := qR.2.2.2
    exact swap_zero (g := fun r e => f ((e * i r).1 * y)) (cf.comp ((continuous_subtype_val.comp
      (continuous_snd.mul (ic.comp continuous_fst))).mul continuous_const)) b1 b2 a1 a2 s1 s2
end EisensteinContinuation.L
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
open scoped ENNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace EisensteinContinuation.C
open SymplecticTransfer AdelicSymplecticBasics AdelicThetaCover AbstractUnfolding EisensteinContinuation.L
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] {S0 : Finset (Pl F)} {n : ℕ}
theorem bruhatConstantTerm_holds (l : LeviMeasureData F S0 n) : BruhatConstantTerm l := by
  classical
  intro j h1 h2 Rp hR ν E hq T cT TP TN hfin cu
  have := hq.1
  have := hq.prob
  have TP' : ∀ p ∈ GlobalIntertwining.RationalSiegelParabolic n F, ∀ γ, T (p * γ) = T γ := by rintro _ ⟨a, b, rfl⟩ γ; exact TP a b γ
  have ms : ∀ γ : Rp, AEMeasurable (fun u => ‖T γ.1 u‖ₑ) (ν.restrict E) := fun γ =>
    (cT γ.1).measurable.enorm.aemeasurable
  rw [lintegral_tsum ms] at hfin
  rw [integral_tsum (fun γ : Rp => (cT γ.1).aestronglyMeasurable) hfin]
  set a : Rp → ℂ := fun γ => ∫ u in E, T γ.1 u ∂ν with ha
  have sa : Summable a := E6.summable_of_enorm (fun γ => enorm_integral_le_lintegral_enorm _) hfin
  have inv : ∀ g, ∀ δ ∈ Stab S0 j g, ∀ z, T g (δ * z) = T g z := fun g δ hδ z => by
    obtain ⟨x, x1, x2⟩ := mem_Stab.1 hδ
    rw [← TN g x z (δ * z) (by rw [x2]; rfl) (rationalEmbedding_mem_adelicUnipotentRadicalSp.1 (x2 ▸ δ.2)), ← TP' _ x1 g, inv_mul_cancel_right]
  have orb : ∀ g, ∃ η : Orb j Rp g → MaximalParabolicRadical S0 n j, RepsOf ((ΓG S0 n).subgroupOf _) (Stab S0 j g) η ∧
      ∑' i : Orb j Rp g, a i = ∑' i, ∫ z in E, T g (η i * z) ∂ν ∧
      ∑' i, ∫⁻ z in E, ‖T g (η i * z)‖ₑ ∂ν ≠ ∞ := fun g => by
    obtain ⟨η, r1, r2⟩ := orb_reps (S0 := S0) (j := j) hR g
    have e : ∀ i z, T g (η i * z) = T i.1.1 z := fun i z => by
      obtain ⟨η', m, e1, e2⟩ := r2 i
      rw [← TN g η' z _ (by rw [← e1]; rfl) m, ← TP' _ e2 i.1.1, inv_mul_cancel_right]
    refine ⟨η, r1, by simp only [e, ha], ?_⟩
    simp only [e]
    exact ne_top_of_le_ne_top hfin (ENNReal.tsum_comp_le_tsum_of_injective Subtype.val_injective
      fun γ : Rp => ∫⁻ z in E, ‖T γ.1 z‖ₑ ∂ν)
  have self : ∀ γ : Rp, γ ∈ Orb j Rp γ.1 := fun γ => ⟨1, one_mem _, by simp [one_mem]⟩
  have fib : ∀ g, {γ : Rp | Orb j Rp γ.1 = Orb j Rp g} = Orb j Rp g := fun g => Set.ext fun γ =>
    ⟨fun h => (show Orb j Rp γ.1 = _ from h) ▸ self γ, fun ⟨η, m, e⟩ => (Orb_eq m e).symm⟩
  set b : Set Rp → ℂ := fun S => ∑' γ : {γ : Rp | Orb j Rp γ.1 = S}, a γ with hb
  have tot : ∑' γ, a γ = ∑' S, b S := by
    set e := Equiv.sigmaFiberEquiv fun γ : Rp => Orb j Rp γ.1
    rw [← e.tsum_eq]
    exact (e.summable_iff.2 sa).tsum_sigma
  have bO : ∀ g, b (Orb j Rp g) = ∑' i : Orb j Rp g, a i := fun g => tsum_congr_set_coe a (fib g)
  have cls : ∀ S, b S = 0 ∨ (j = n ∧ (S = Orb j Rp 1 ∨ S = Orb j Rp (twistedWeylElementSp n F)⁻¹)) := fun S => by
    rcases isEmpty_or_nonempty {γ : Rp | Orb j Rp γ.1 = S} with h | ⟨⟨γ, hγ⟩⟩
    · exact .inl tsum_empty
    obtain ⟨g, g1, g2⟩ := classify h1 h2 γ.1
    have e : S = Orb j Rp g := (show _ = S from hγ).symm.trans (Orb_eq (one_mem _) (by simpa using g1)).symm
    rcases g2 with ⟨lam, c, hc, fil⟩ | ⟨e1, g2 | ⟨β, g2⟩⟩
    · obtain ⟨η, r1, r2, r3⟩ := orb g
      exact .inl (by rw [e, bO, r2]; exact vanish hc fil hq (cT g) (inv g) (cu g) r1 r3)
    · exact .inr ⟨e1, .inl (e.trans (Orb_eq (one_mem _) (by simpa using g2)))⟩
    · exact .inr ⟨e1, .inr (e.trans (Orb_eq (η := nS β) (by rw [e1]; exact mem_siegelRadical_iff.2 ⟨β, rfl⟩) g2))⟩
  rw [tot]
  refine ⟨fun hj => ?_, fun hj => ?_⟩
  · simp only [fun S => (cls S).resolve_right fun h => hj.ne h.1, tsum_zero]
  subst hj
  have ne : Orb j Rp 1 ≠ Orb j Rp (twistedWeylElementSp j F)⁻¹ := fun e => by
    obtain ⟨r, r1, a', b', r2⟩ := (hR 1).exists
    have k : (1 : Sp j F) * 1 * r⁻¹ ∈ GlobalIntertwining.RationalSiegelParabolic j F := ⟨a', b', by rw [one_mul]; exact mul_inv_eq_of_eq_mul r2⟩
    obtain ⟨η, m, k'⟩ : (⟨r, r1⟩ : Rp) ∈ Orb j Rp (twistedWeylElementSp j F)⁻¹ := e ▸ ⟨1, one_mem _, k⟩
    obtain ⟨β, rfl⟩ := mem_siegelRadical_iff.1 m
    have w : (twistedWeylElementSp j F)⁻¹ ∈ GlobalIntertwining.RationalSiegelParabolic j F := by
      convert mul_mem (mul_mem k' (inv_mem k)) (inv_mem (show nS β ∈ GlobalIntertwining.RationalSiegelParabolic j F from ⟨1, β, by simp⟩)) using 1
      group
    have := w0_triv (β := ⟨1, isSymm_one⟩) (mul_mem (mul_mem w ⟨1, _, by rw [siegelLevi_one₂, one_mul]⟩) (inv_mem w))
    have := congrFun₂ (congrArg Subtype.val this) (.inl ⟨0, h1⟩) (.inr ⟨0, h1⟩)
    simp [siegelUnipotent_val] at this
  rw [tsum_eq_sum (s := {Orb j Rp 1, Orb j Rp (twistedWeylElementSp j F)⁻¹}) fun S hS => (cls S).resolve_right fun h =>
    hS (by simpa using h.2), Finset.sum_pair ne, bO, bO]
  congr 1
  · obtain ⟨η, r1, r2, -⟩ := orb 1
    obtain ⟨c, -, hc⟩ := cu 1 1
    have e : ∀ u, T 1 u = c 1 := fun u => by
      simpa using hc u 1 u.1 u.2 (by simp [adelicSiegelLevi_one])
    obtain ⟨i, -, hi⟩ := r1.2 1 (one_mem _)
    rw [r2, tsum_eq_single i fun i' h => absurd (hi i' ?_) h]
    · simp [e]
    · obtain ⟨x, hx⟩ : ∃ x, ιG S0 x = (η i').1 := mem_ΓG.1 (r1.1 i')
      obtain ⟨β, rfl⟩ := mem_siegelRadical_iff.1 (rationalEmbedding_mem_adelicUnipotentRadicalSp.1 (hx ▸ (η i').2))
      exact mem_Stab.2 ⟨(nS β)⁻¹, by simpa using (show nS β ∈ GlobalIntertwining.RationalSiegelParabolic j F from ⟨1, β, by simp⟩),
        by simp [ιG_inv, hx]⟩
  · obtain ⟨η, r1, r2, r3⟩ := orb (twistedWeylElementSp j F)⁻¹
    have triv : ∀ u ∈ Stab S0 j (twistedWeylElementSp j F)⁻¹, u = 1 := fun u hu => by
      obtain ⟨x, x1, x2⟩ := mem_Stab.1 hu
      obtain ⟨β, rfl⟩ := mem_siegelRadical_iff.1 (rationalEmbedding_mem_adelicUnipotentRadicalSp.1 (x2 ▸ u.2))
      exact Subtype.ext (by rw [← x2, w0_triv x1, ιG_one]; rfl)
    let e : Orb j Rp (twistedWeylElementSp j F)⁻¹ ≃ (ΓG S0 j).subgroupOf (MaximalParabolicRadical S0 j j) :=
      Equiv.ofBijective (fun i => ⟨η i, r1.1 i⟩) ⟨fun i i' h => (r1.2 _ (r1.1 i)).unique (by simp [one_mem])
        (by rw [show η i = η i' from congrArg Subtype.val h]; simp [one_mem]), fun γ => by
          obtain ⟨i, hi, -⟩ := r1.2 _ γ.2
          exact ⟨i, Subtype.ext (mul_inv_eq_one.1 (triv _ hi)).symm⟩⟩
    rw [r2, hq.2.1.integral_eq_tsum'' _ ⟨(cT _).aestronglyMeasurable, by
      rw [hasFiniteIntegral_iff_enorm, hq.2.1.lintegral_eq_tsum'', ← e.tsum_eq]; exact r3.lt_top⟩, ← e.tsum_eq]
    rfl
end EisensteinContinuation.C
end
end
