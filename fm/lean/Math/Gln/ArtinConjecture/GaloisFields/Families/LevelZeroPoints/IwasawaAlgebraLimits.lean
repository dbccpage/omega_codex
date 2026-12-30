import Gln.ArtinConjecture.GaloisFields.Families.LevelZeroPoints.FiniteOrderCharacterValues
set_option autoImplicit false
open Filter Topology
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.h0lvl0n
open ArtinGalois.Fam ArtinGaloisProofs.ComplexRankBound ArtinGaloisProofs.GroupRingAugmentation₂
open DworkFamily.St (Ql)
variable {B : Base} {D : Datum B} {c : Coef B}

theorem eventually_UF_of_eventually_atTop {P : ℕ → Prop} (h : ∀ᶠ n in atTop, P n) : ∀ᶠ n in NatHyperfilter₂, P n :=
  (Nat.hyperfilter_le_atTop : NatHyperfilter₂ ≤ atTop) h

theorem exists_tendsto_ultrafilter_of_isCompact {X : Type} [TopologicalSpace X] {K : Set X} (hK : IsCompact K) (f : ℕ → X) (hf : ∀ n, f n ∈ K) :
    ∃ x ∈ K, Tendsto f NatHyperfilter₂ (𝓝 x) := by
  have h := hK.ultrafilter_le_nhds' ((hyperfilter ℕ).map f)
    (show f ⁻¹' K ∈ hyperfilter ℕ by rw [show f ⁻¹' K = Set.univ from Set.eq_univ_of_forall hf]; exact Filter.univ_mem)
  exact h

section gen
variable {G : Type} [CommGroup G] [TopologicalSpace G]

theorem single_pow_mem {U : OpenSubgroup G} {k : ℕ} (q : G ⧸ U.toSubgroup) {a : c.O}
    (h : ‖(a : Ql B.p)‖ ≤ ‖(B.p : Ql B.p)‖ ^ k) :
    (MonoidAlgebra.single q a : ArtinSoluble.Iwasawa.Level c.O U) ∈ Ideal.span {((B.p : ArtinSoluble.Iwasawa.Level c.O U)) ^ k} := by
  obtain ⟨b, rfl⟩ : (B.p : c.O) ^ k ∣ a := by
    have := (O_dvd c).2 h
    rwa [Ideal.span_singleton_pow, Ideal.mem_span_singleton] at this
  rw [← smul_eq_mul, ← MonoidAlgebra.smul_single, Algebra.smul_def, map_pow, map_natCast]
  exact Ideal.mul_mem_right _ _ (Ideal.subset_span rfl)

theorem exists_lim [ArtinSoluble.IsFiniteZpModule B.p G] (x : ℕ → ArtinSoluble.Iwasawa c.O G) : ∃ y, IsIwasawaUltralimit B.p x y := by
  haveI : CompactSpace c.O := O_compact c
  have hfin : ∀ U : OpenSubgroup G, Finite (G ⧸ U.toSubgroup) := fun U => Subgroup.quotient_finite_of_isOpen _ U.isOpen
  let cf : ∀ (U : OpenSubgroup G), (G ⧸ U.toSubgroup) → ℕ → c.O := fun U q n => (ArtinSoluble.Iwasawa.proj U (x n)).coeff q
  choose l _ hl using fun (U : OpenSubgroup G) (q : G ⧸ U.toSubgroup) =>
    exists_tendsto_ultrafilter_of_isCompact (isCompact_univ (X := c.O)) (cf U q) (fun _ => trivial)
  let Y : ∀ U : OpenSubgroup G, ArtinSoluble.Iwasawa.Level c.O U := fun U =>
    haveI := hfin U; haveI := Fintype.ofFinite (G ⧸ U.toSubgroup)
    ∑ q, MonoidAlgebra.single q (l U q)
  have hY : ∀ (U : OpenSubgroup G) q, (Y U).coeff q = l U q := by
    intro U q
    haveI := hfin U
    simp [Y, Finsupp.single_apply]
  have rep : ∀ (U : OpenSubgroup G) [Fintype (G ⧸ U.toSubgroup)] (z : ArtinSoluble.Iwasawa.Level c.O U),
      z = ∑ q, MonoidAlgebra.single q (z.coeff q) := by
    intro U _ z
    apply MonoidAlgebra.coeff_injective
    ext q
    simp [Finsupp.single_apply]
  have hc : ∀ (U V : OpenSubgroup G) (h : U ≤ V), ArtinSoluble.Iwasawa.transition c.O h (Y U) = Y V := by
    intro U V h
    haveI := hfin U; haveI := Fintype.ofFinite (G ⧸ U.toSubgroup)
    have e : ∀ z : ArtinSoluble.Iwasawa.Level c.O U, ∀ q', (ArtinSoluble.Iwasawa.transition c.O h z).coeff q' =
        ∑ q, if QuotientGroup.map U.toSubgroup V.toSubgroup (MonoidHom.id G) h q = q' then z.coeff q else 0 := by
      intro z q'
      conv_lhs => rw [rep U z]
      simp [ArtinSoluble.Iwasawa.transition, Finsupp.single_apply]
    apply MonoidAlgebra.coeff_injective
    ext q' : 1
    rw [e, hY V]
    refine tendsto_nhds_unique ?_ (hl V q')
    show Tendsto (fun n => (ArtinSoluble.Iwasawa.proj V (x n)).coeff q') NatHyperfilter₂ _
    simp only [← ArtinSoluble.Iwasawa.transition_proj h, e]
    refine tendsto_finset_sum _ fun q _ => ?_
    split
    · rw [hY U]; exact hl U q
    · exact tendsto_const_nhds
  refine ⟨ArtinSoluble.Iwasawa.mk Y hc, fun U k => ?_⟩
  haveI := hfin U; haveI := Fintype.ofFinite (G ⧸ U.toSubgroup)
  have hp : 0 < ‖(B.p : Ql B.p)‖ ^ k := by rw [p_inv]; have := (Fact.out : B.p.Prime).pos; positivity
  have : ∀ᶠ n in NatHyperfilter₂, ∀ q, ‖((cf U q n : c.O) : Ql B.p) - (l U q : c.O)‖ ≤ ‖(B.p : Ql B.p)‖ ^ k := by
    rw [eventually_all]
    intro q
    have h := Metric.tendsto_nhds.1 ((continuous_subtype_val.tendsto _).comp (hl U q)) _ hp
    exact h.mono fun n hn => (dist_eq_norm (E := Ql B.p) _ _ ▸ hn).le
  refine this.mono fun n hn => ?_
  rw [map_sub, ArtinSoluble.Iwasawa.proj_mk, rep U (ArtinSoluble.Iwasawa.proj U (x n) - Y U)]
  refine Ideal.sum_mem _ fun q _ => single_pow_mem q ?_
  simpa [hY] using hn q

theorem lim_gen {G : Type} [CommGroup G] [TopologicalSpace G] (F : ArtinSoluble.Iwasawa c.O G →+* Ql B.p) (hb : ∀ z, ‖F z‖ ≤ 1)
    (hF : ∀ k : ℕ, ∃ U : OpenSubgroup G, ∀ x, ArtinSoluble.Iwasawa.proj U x = 0 → ‖F x‖ ≤ ((B.p : ℝ)⁻¹) ^ k)
    (x : ℕ → ArtinSoluble.Iwasawa c.O G) (y : ArtinSoluble.Iwasawa c.O G) (h : IsIwasawaUltralimit B.p x y) :
    Tendsto (fun n => F (x n)) NatHyperfilter₂ (𝓝 (F y)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hε (inv_prime_lt_one₇ (B := B))
  obtain ⟨U, hU⟩ := hF k
  refine (h U k).mono fun n hn => ?_
  obtain ⟨w, hw⟩ := Ideal.mem_span_singleton'.1 hn
  obtain ⟨z, rfl⟩ := proj_surj U w
  have h0 : ArtinSoluble.Iwasawa.proj U (x n - y - z * (B.p : ArtinSoluble.Iwasawa c.O G) ^ k) = 0 := by
    rw [map_sub, ← hw, map_mul, map_pow, map_natCast, sub_self]
  have h2 := hU _ h0
  rw [map_sub, map_sub, map_mul, map_pow, map_natCast] at h2
  rw [dist_eq_norm]
  refine lt_of_le_of_lt ?_ hk
  rw [show F (x n) - F y = (F (x n) - F y - F z * (B.p : Ql B.p) ^ k) + F z * (B.p : Ql B.p) ^ k by ring]
  refine le_trans (IsUltrametricDist.norm_add_le_max _ _) (max_le h2 ?_)
  rw [norm_mul, norm_pow, p_inv]
  exact mul_le_of_le_one_left (by positivity) (hb z)

end gen

set_option maxHeartbeats 400000 in
theorem lim_eval (χ : Arith D) (hμ : IsOfFinOrder χ.μ) (hδ : χ.δ = 1) {fS : WeightDiamondIwasawaAlgebra D c →+* Ql B.p} (hS : EvSr χ fS)
    (x : ℕ → WeightDiamondIwasawaAlgebra D c) (y : WeightDiamondIwasawaAlgebra D c) (h : IsIwasawaUltralimit B.p x y) : Tendsto (fun n => fS (x n)) NatHyperfilter₂ (𝓝 (fS y)) := by
  obtain ⟨U1, hU1⟩ := hS.2.2 1
  have ha : ∀ a : c.O, ‖(a : Ql B.p)‖ ≤ 1 := fun a => ((Oof_mem c).1 a.2).2
  have ev : ∀ (a : c.O) (g : WeightGroup D × Dg D),
      fS (algebraMap c.O _ a * ArtinSoluble.Iwasawa.of c.O g) = (a : Ql B.p) * χ.μ g.1 := fun a g =>
    (map_mul fS _ _).trans (congrArg₂ (· * ·) (hS.1 a) ((hS.2.1 g).trans (by simp [hδ])))
  have hn : ∀ a g, ‖fS (algebraMap c.O _ a * ArtinSoluble.Iwasawa.of c.O g)‖ ≤ 1 := fun a g => by
    rw [ev, norm_mul, mu_norm χ hμ g.1, mul_one]; exact ha a
  have hq : ((B.p : ℝ)⁻¹) ^ 1 ≤ 1 := by rw [pow_one]; exact inv_prime_lt_one₇.le
  have h1 : ∀ z : WeightDiamondIwasawaAlgebra D c, ‖fS z‖ ≤ 1 := fun z =>
    (gen_le fS (Oof B c.Ep).subtype U1 _ 1 hU1 hq hq hn
      (fun a g => le_trans (norm_sub_le_max_of_ultrametric₄ _ _) (max_le (hn a g) (ha a))) z).1
  exact lim_gen fS h1 hS.2.2 x y h

set_option maxHeartbeats 400000 in
theorem extW_comp_inW₂ (χ : Arith D) (hδ : χ.δ = 1) {fS : WeightDiamondIwasawaAlgebra D c →+* Ql B.p} (hS : EvSr χ fS) :
    IsIwasawaCharacterExtension χ (fS.comp (inW D c)) := by
  refine ⟨fun o => ?_, fun g => ?_, fun k => ?_⟩
  · show fS (inW D c (algebraMap c.O _ o)) = _
    rw [show inW D c (algebraMap c.O _ o) = algebraMap c.O _ o by simp [inW, iwasawaAlgebraMap]]
    exact hS.1 o
  · show fS (inW D c (gl g)) = _
    rw [show inW D c (gl g) = gl (g, (1 : Dg D)) by simp [inW, iwasawaAlgebraMap]; rfl]
    refine (hS.2.1 _).trans ?_
    simp
  · obtain ⟨V, hV⟩ := hS.2.2 k
    let φ : WeightGroup D →ₜ* WeightGroup D × Dg D := ⟨MonoidHom.inl (WeightGroup D) (Dg D), Continuous.prodMk_left 1⟩
    obtain ⟨U, hU⟩ := ArtinSoluble.Iwasawa.exists_level φ V
    refine ⟨U, fun x hx => hV _ ?_⟩
    have e : inW D c x = ArtinSoluble.Iwasawa.push c.O φ x := by
      simp only [inW, iwasawaAlgebraMap, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, ArtinSoluble.Iwasawa.mapCoeff_id]
      rfl
    exact (congrArg (ArtinSoluble.Iwasawa.proj V) e).trans
      ((ArtinSoluble.Iwasawa.proj_push φ U V hU x).trans ((congrArg _ hx).trans (map_zero _)))

theorem apply_liftS_eq_apply_sn0 (χ : Arith D) (hδ : χ.δ = 1) {fS : WeightDiamondIwasawaAlgebra D c →+* Ql B.p} (hS : EvSr χ fS)
    {f0 : LevelWeightDiamondAlgebra D c 0 →+* Ql B.p} (hf : EvS χ 0 f0) (n : ℕ) (s : LevelWeightDiamondAlgebra D c n) :
    fS (liftLevelToIwasawa D c s) = f0 (sn0 n s) := by
  have e := characterExtension_unique χ (extW_comp_inW₂ χ hδ hS) hf.1
  induction s using MonoidAlgebra.induction_linear with
  | zero =>
    have h0 : liftLevelToIwasawa D c (show LevelWeightDiamondAlgebra D c n from (0 : MonoidAlgebra (WeightIwasawaAlgebra D c) (DiamondGroupModPow D n))) = 0 := by simp [liftLevelToIwasawa]
    exact (congrArg fS h0).trans ((map_zero fS).trans ((map_zero f0).symm.trans (congrArg f0 (map_zero (sn0 n)).symm)))
  | add a b ha hb =>
    have h0 : liftLevelToIwasawa D c (show LevelWeightDiamondAlgebra D c n from a + b) = liftLevelToIwasawa D c (show LevelWeightDiamondAlgebra D c n from a) + liftLevelToIwasawa D c (show LevelWeightDiamondAlgebra D c n from b) := by
      simp [liftLevelToIwasawa, add_mul, Finset.sum_add_distrib]
    exact (congrArg fS h0).trans ((map_add fS _ _).trans ((congrArg₂ (· + ·) ha hb).trans
      ((map_add f0 _ _).symm.trans (congrArg f0 (map_add (sn0 n) _ _).symm))))
  | single d a =>
    have h1 : sn0 (D := D) (c := c) n (show LevelWeightDiamondAlgebra D c n from MonoidAlgebra.single d a) = algebraMap (WeightIwasawaAlgebra D c) (LevelWeightDiamondAlgebra D c 0) a := by
      refine congrArg (algebraMap (WeightIwasawaAlgebra D c) (LevelWeightDiamondAlgebra D c 0)) ?_
      show MonoidAlgebra.liftNCRingHom (RingHom.id (WeightIwasawaAlgebra D c)) (1 : DiamondGroupModPow D n →* WeightIwasawaAlgebra D c) (fun _ _ => Commute.one_right _)
        (MonoidAlgebra.single d a) = a
      simp [MonoidAlgebra.liftNCRingHom, MonoidAlgebra.liftNC_single]
    have h2 : liftLevelToIwasawa D c (show LevelWeightDiamondAlgebra D c n from MonoidAlgebra.single d a) = inW D c a * gl (1, diamondRepresentativeLift d) := by
      simp [liftLevelToIwasawa, Finsupp.single_apply, apply_ite (inW D c), ite_mul]
    refine (congrArg fS h2).trans ((map_mul fS _ _).trans ?_)
    refine Eq.trans ?_ (congrArg f0 h1).symm
    rw [hS.2.1]
    simp only [hδ, MonoidHom.one_apply, map_one, Units.val_one, mul_one]
    exact RingHom.congr_fun e a

set_option maxHeartbeats 400000 in
theorem tend_y (χ : Arith D) (hμ : IsOfFinOrder χ.μ) (hδ : χ.δ = 1) {f0 : LevelWeightDiamondAlgebra D c 0 →+* Ql B.p} (hf : EvS χ 0 f0)
    {y : bT D c →+* Ql B.p} (hy : LiesOverCharacter χ y) (s : ∀ n, LevelWeightDiamondAlgebra D c n) :
    Tendsto (fun n => f0 (sn0 n (s n))) NatHyperfilter₂ (𝓝 (y fun n => algebraMap (LevelWeightDiamondAlgebra D c n) (AbstractLevelHeckeAlgebra D c n) (s n))) := by
  obtain ⟨fS, hS, hl⟩ := hy
  obtain ⟨x, hx⟩ := exists_lim (B := B) (c := c) (G := WeightGroup D × Dg D) fun n => liftLevelToIwasawa D c (s n)
  have h := hl (show bS D c from s) x hx
  refine Tendsto.congr (fun n => apply_liftS_eq_apply_sn0 χ hδ hS hf n (s n)) ?_
  have e : (y fun n => algebraMap (LevelWeightDiamondAlgebra D c n) (AbstractLevelHeckeAlgebra D c n) (s n)) = fS x := h
  rw [e]
  exact lim_eval χ hμ hδ hS _ x hx

end ArtinGaloisProofs.h0lvl0n
