import Gln.ArtinConjecture.AllFieldsProofs.EveryField.NewtonLemma.Defs
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.NewtonLemma.GluingDefs
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.NewtonGluing.Lemmas
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.NewtonLifting
open ArtinSoluble ArtinSoluble.L ArtinAllFields ArtinAllFields.Gal ArtinAllFields.EF ArtinAllFields.EF.EveryFieldAutomorphy
open ArtinAllFields.EF.RankInduction₂ (WildPrime TamePrime far)
variable {p : ℕ} [Fact p.Prime] {n : ℕ}

theorem glue (E : PField p) [FiniteDimensional ℚ_[p] E] (B : Dom E) (e : PowerSeries (IntegerSubring₂ E) ≃ₐ[IntegerSubring₂ E] B) (κ : IntegerSubring₂ E →+* AlgebraicClosure (ZMod p))
    (hκ : ∀ a, κ a = 0 ↔ ¬ IsUnit a) (f : B →+* PowerSeries (AlgebraicClosure (ZMod p))) (hf : ∀ a, f (e a) = PowerSeries.map κ a)
    (hN : ¬ p ∣ n + 1) (ν j : ℕ) (hj : 7 * ν + 8 ≤ j) (D : Setting p) (A : D.Cls) (S₀ : A.Level) (r : 𝔾 p → Mat n (IntegerSubring₂ E))
    (y : Arc p n) (x : 𝔾 p → Mat n (PowerSeries (IntegerSubring₂ E))) (hr : IsLift fun g : D.K.G => r g)
    (unr : ∀ w ∉ pPlaces p, ∀ g ∈ w.I ⊓ D.K.G, r g = 1) (hy : IsFirstOrderSurjectiveSolution D S₀.1.set j ⊥ y) (hx : IsLink D.K.G j r y x) :
    ∃ P₀ : Sol D.K n B,
      IsSolMod S₀.1 (Ideal.span {(p : B) ^ (7 * ν)} * aIdeal B e ⊔ Ideal.span {e PowerSeries.X ^ 7} * aIdeal B e) P₀ ∧
      (∀ g, (P₀.x g).det = (rB B r g).det) ∧ P₀.c = (Sol.of (fun g => rB B r g) : Sol D.K n B).c ∧
      (∀ g, MatrixCongruent (Ideal.span {e PowerSeries.X}) (P₀.x g) (rB B r g)) ∧ (∀ v, MatrixCongruent (Ideal.span {e PowerSeries.X}) (P₀.j v) 1) ∧
      (∀ v i, P₀.η v i ∈ Ideal.span {e PowerSeries.X}) ∧
      (∀ g, (P₀.x g).map f = (y g).map (PowerSeries.map (algebraMap _ _))) ∧
      ∀ v : TamePrime D.K, y (tau v.1) = 1 → ∀ i, f (P₀.η v i) = 0 := by
  classical
  have hKk : ∀ g : 𝔾 p, g ∈ D.K.G → g ∈ (D.k : Subgroup (𝔾 p)) := fun g hg => ⟨D.K_le_F hg, D.K.le hg⟩
  have hr1 : ∀ g : D.K.G, IsResiduallyTrivial (r g) := hr.res
  have hy1 : ∀ g : D.K.G, IsResiduallyTrivial (y g) := fun g => hy.res g (hKk g g.2)
  have hdet : ∀ g : D.K.G, (y g).det = 1 := fun g => by
    have := hy.det g (hKk g g.2); rwa [Ideal.mem_bot, sub_eq_zero] at this
  have hua : ∀ g : D.K.G, NewtonMatrixCongruence.ut B e j r y x g - 1 ∈ aIdeal B e := fun g =>
    NewtonMatrixCongruence.ut_sub_one_mem_aIdeal B e j r y x κ hκ f hf g (hr1 g) (hy1 g) (hx.right g g.2) (hdet g)
  have hum : ∀ g : D.K.G, NewtonMatrixCongruence.ut B e j r y x g - 1 ∈ IsLocalRing.maximalIdeal B := fun g =>
    NewtonMatrixCongruence.X_le_max B e (NewtonMatrixCongruence.a_le_X B e (hua g))
  have hca : ∀ g : D.K.G, NewtonMatrixCongruence.ct B e j r y x g - 1 ∈ aIdeal B e := fun g =>
    NewtonMatrixCongruence.ct_sub_one_mem B e j r y x hN g (hum g) (hua g)
  have hcf : ∀ g : D.K.G, f (NewtonMatrixCongruence.ct B e j r y x g) = 1 := fun g => by
    have := NewtonMatrixCongruence.f_eq_zero_of_mem_a B e κ hκ f hf (hca g)
    rwa [map_sub, map_one, sub_eq_zero] at this
  obtain ⟨Px, hPx⟩ : ∃ Px : D.K.G → Mat n B,
      ∀ g, Px g = NewtonMatrixCongruence.ct B e j r y x g • NewtonMatrixCongruence.xt B e j r y x g := ⟨_, fun _ => rfl⟩
  have hPX : ∀ g : D.K.G, MatrixCongruent (Ideal.span {e PowerSeries.X}) (Px g) (rB B r g) := fun g => by
    rw [hPx]; exact NewtonMatrixCongruence.matrixCongruent_smul_of_sub_one_mem (NewtonMatrixCongruence.a_le_X B e (hca g)) (NewtonMatrixCongruence.xt_congr_rB_mod_X B e j r y x g)
  have hPf : ∀ g : D.K.G,
      (Px g).map f = (y g).map (PowerSeries.map (algebraMap (ZMod p) (AlgebraicClosure (ZMod p)))) := fun g => by
    rw [hPx, NewtonMatrixCongruence.map_smul_eq, hcf, one_smul]
    exact NewtonMatrixCongruence.xt_map_eq_map_algebraMap B e j r y x κ hκ f hf g (hr1 g) (hy1 g) (hx.right g g.2)
  have hPm : ∀ g : D.K.G, MatrixCongruent (IsLocalRing.maximalIdeal B) (Px g) 1 := fun g => by
    rw [hPx]
    exact NewtonMatrixCongruence.matrixCongruent_smul_of_sub_one_mem (NewtonMatrixCongruence.X_le_max B e (NewtonMatrixCongruence.a_le_X B e (hca g)))
      ((NewtonMatrixCongruence.res1_iff _).1 (NewtonMatrixCongruence.res1_xt B e j r y x g (hr1 g)))
  have hxQ : ∀ g : D.K.G, MatrixCongruent (NewtonMatrixCongruence.PrimeVariablePowerIdeal B e j) (NewtonMatrixCongruence.xt B e j r y x g) ((x g).map e) := fun g =>
    NewtonMatrixCongruence.xt_congr_map_mod_Qj B e j r y x g (hx.left g g.2)
  have crit : ∀ a b : Mat n B, MatrixCongruent (Ideal.span {e PowerSeries.X}) a b → a.map f = b.map f →
      MatrixCongruent (NewtonMatrixCongruence.PrimeVariablePowerIdeal B e j) a b →
      MatrixCongruent (Ideal.span {(p : B) ^ (7 * ν)} * aIdeal B e ⊔ Ideal.span {e PowerSeries.X ^ 7} * aIdeal B e) a b :=
    fun a b h1 h2 h3 => NewtonMatrixCongruence.matCong_sup_of_matCong B e κ hκ f hf hj h1 h2 h3
  have hrB1 : ∀ g : D.K.G, r g = 1 → rB B r g = 1 := fun g hrg => by
    rw [rB, hrg]; exact Matrix.map_one _ (map_zero _) (map_one _)
  have inert : ∀ g : D.K.G, r g = 1 → MatrixCongruent (NewtonMatrixCongruence.PrimeVariablePowerIdeal B e j) ((x g).map e) 1 →
      MatrixCongruent (NewtonMatrixCongruence.PrimeVariablePowerIdeal B e j) (Px g) 1 := fun g hrg hxg => by
    have h1 := NewtonMatrixCongruence.matrixCongruent_trans (hxQ g) hxg
    have hu : NewtonMatrixCongruence.ut B e j r y x g - 1 ∈ NewtonMatrixCongruence.PrimeVariablePowerIdeal B e j := by
      rw [NewtonMatrixCongruence.ut_sub_one_eq_det_sub_mul_inverse B e j r y x g (hr1 g), hrB1 g hrg, Matrix.det_one]
      refine Ideal.mul_mem_right _ _ ?_
      simpa using (NewtonMatrixCongruence.PrimeVariablePowerIdeal B e j).neg_mem (NewtonMatrixCongruence.det_sub_mem h1)
    rw [hPx]
    exact NewtonMatrixCongruence.matrixCongruent_smul_of_sub_one_mem (NewtonMatrixCongruence.ct_sub_one_mem B e j r y x hN g (hum g) hu) h1
  have chartEx : ∀ v : TamePrime D.K, y (tau v.1) ≠ 1 → ∃ c : Fin (n + 1) → PowerSeries (ZMod p),
      (∀ i, c i ∈ Ideal.span {PowerSeries.X ^ j}) ∧ y (tau v.1) = 1 + ∑ i, c i • (y (frob v.1) - 1) ^ i.1 := by
    intro v hne
    obtain ⟨⟨⟨hτI, hτK⟩, hτmin⟩, -⟩ := isTau_tau v.2
    have hwZ : v.1.place ∈ S₀.1.set := by
      by_contra hw
      exact hne (NewtonMatrixCongruence.cong_bot (hy.unr _ hw _ hτI (hKk _ hτK)))
    have hwA : v.1.place ∈ A.set := (S₀.2.mem _ hwZ).resolve_left v.2
    have hD : v.1.place.D ≤ D.K.G := (A.split _ hwA).trans (Setting.Γ_le_K D)
    have hD' : v.1.place.D ≤ (D.k : Subgroup (𝔾 p)) := fun g hg => hKk g (hD hg)
    have hφ := isFrob_frob v.1
    have hrd : Place.resDeg (D.k : Subgroup (𝔾 p)) v.1.place = Place.resDeg D.K.G v.1.place := by
      unfold Place.resDeg; rw [inf_eq_left.2 hD', inf_eq_left.2 hD]
    have hover : Marked.IsOver ⟨v.1.place, tau v.1, frob v.1⟩ D.k :=
      ⟨A.moving _ hwA, ⟨⟨hτI, hKk _ hτK⟩, fun σ hσ => hτmin σ ⟨hσ.1, hD (v.1.place.I_le_D hσ.1)⟩⟩,
        ⟨hKk _ hφ.1, by rw [hrd]; exact hφ.2⟩⟩
    obtain ⟨E', hE', hc⟩ := hy.chart ⟨v.1.place, tau v.1, frob v.1⟩ hwZ hover
    obtain ⟨c, hcJ, rfl⟩ := NewtonMatrixCongruence.smul_adjoin_eq_sum hE'
    exact ⟨c, hcJ, NewtonMatrixCongruence.cong_bot hc⟩
  have hchc := fun v : TamePrime D.K => NewtonMatrixCongruence.congruenceCoefficients_spec j y (tau v.1) (frob v.1) (chartEx v)
  obtain ⟨η₀, hη₀⟩ : ∃ η₀ : TamePrime D.K → Fin (n + 1) → B,
      ∀ v i, η₀ v i = e (NewtonMatrixCongruence.lz (NewtonMatrixCongruence.arcChartCoeff j y (tau v.1) (frob v.1) i)) := ⟨_, fun _ _ => rfl⟩
  have hηXj : ∀ v i, η₀ v i ∈ Ideal.span {e PowerSeries.X ^ j} := fun v i => by
    rw [hη₀]; exact NewtonMatrixCongruence.liftZModSeries_mem_span_X_pow B e ((hchc v).1 i)
  have hηX : ∀ v i, η₀ v i ∈ Ideal.span {e PowerSeries.X} := fun v i =>
    (Ideal.span_singleton_le_span_singleton.2 (dvd_pow_self _ (by omega))) (hηXj v i)
  have hηQ : ∀ v i, η₀ v i ∈ NewtonMatrixCongruence.PrimeVariablePowerIdeal B e j := fun v i => NewtonMatrixCongruence.span_X_pow_le_primeVariablePowerIdeal B e j (hηXj v i)
  have hηf : ∀ v i, f (η₀ v i) = PowerSeries.map (algebraMap (ZMod p) (AlgebraicClosure (ZMod p)))
      (NewtonMatrixCongruence.arcChartCoeff j y (tau v.1) (frob v.1) i) := fun v i => by
    rw [hη₀]; exact NewtonMatrixCongruence.map_liftZModSeries B e κ f hf _
  have hη0 : ∀ v : TamePrime D.K, y (tau v.1) = 1 → η₀ v = 0 := fun v h => by
    funext i; rw [hη₀, (hchc v).2.2 h]; simp [NewtonMatrixCongruence.liftZModSeries_zero]
  choose ef hef0 hef using fun v : WildPrime D.K => hx.frame v.1.place v.2
  obtain ⟨Jf, hJf⟩ : ∃ Jf : WildPrime D.K → Mat n B, ∀ v, Jf v = 1 + (ef v).map e := ⟨_, fun _ => rfl⟩
  have hJX : ∀ v, MatrixCongruent (Ideal.span {e PowerSeries.X}) (Jf v) 1 := fun v a b => by
    rw [hJf, Matrix.add_apply, add_sub_cancel_left, Matrix.map_apply]
    exact NewtonMatrixCongruence.mem_X_of_const B e (by rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]; exact hef0 v a b)
  have hJres : ∀ v, IsResiduallyTrivial (Jf v) := fun v =>
    (NewtonMatrixCongruence.res1_iff _).2 (NewtonMatrixCongruence.mcong_mono (NewtonMatrixCongruence.X_le_max B e) (hJX v))
  have hyc : IsCont (PowerSeries (ZMod p)) fun g : D.K.G => y g :=
    hy.cont.comp (f := fun g : D.K.G => (⟨g, hKk g g.2⟩ : D.k.toSubgroup)) (continuous_subtype_val.subtype_mk _)
  refine ⟨⟨Px, η₀, Jf, (Sol.of (fun g => rB B r g) : Sol D.K n B).c⟩,
    ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, rfl, ?_, ?_, ?_, ?_, ?_⟩
  ·
    dsimp only
    have : Px = fun g : D.K.G => NewtonMatrixCongruence.ct B e j r y x g • NewtonMatrixCongruence.xt B e j r y x g := funext hPx
    rw [this]
    exact NewtonMatrixCongruence.cont_glue B e j r y x hN D.K.G hr.cont hx.cont hyc hr1 hum
  ·
    intro g h
    dsimp only
    have hrm : rB B r ↑(g * h) = rB B r g * rB B r h := by
      simp only [rB]; rw [show r ↑(g * h) = r g * r h from hr.mul g h, Matrix.map_mul]
    have hym : y ↑(g * h) = y g * y h := NewtonMatrixCongruence.cong_bot (hy.mul g (hKk g g.2) h (hKk h h.2))
    apply crit
    · refine NewtonMatrixCongruence.matrixCongruent_trans (hPX (g * h)) (NewtonMatrixCongruence.matrixCongruent_symm ?_)
      rw [hrm]; exact NewtonMatrixCongruence.matrixCongruent_mul (hPX g) (hPX h)
    · rw [Matrix.map_mul, hPf, hPf, hPf, hym, Matrix.map_mul]
    · have hxx : MatrixCongruent (NewtonMatrixCongruence.PrimeVariablePowerIdeal B e j) (NewtonMatrixCongruence.xt B e j r y x ↑(g * h))
          (NewtonMatrixCongruence.xt B e j r y x g * NewtonMatrixCongruence.xt B e j r y x h) :=
        NewtonMatrixCongruence.matrixCongruent_trans (hxQ (g * h)) (NewtonMatrixCongruence.matrixCongruent_trans
          (NewtonMatrixCongruence.link_mul B e j (hx.mul g g.2 h h.2))
          (NewtonMatrixCongruence.matrixCongruent_symm (NewtonMatrixCongruence.matrixCongruent_mul (hxQ g) (hxQ h))))
      have hdd : (NewtonMatrixCongruence.xt B e j r y x ↑(g * h)).det -
          (NewtonMatrixCongruence.xt B e j r y x g).det * (NewtonMatrixCongruence.xt B e j r y x h).det ∈ NewtonMatrixCongruence.PrimeVariablePowerIdeal B e j := by
        have := NewtonMatrixCongruence.det_sub_mem hxx; rwa [Matrix.det_mul] at this
      have huu : NewtonMatrixCongruence.ut B e j r y x ↑(g * h) - NewtonMatrixCongruence.ut B e j r y x g * NewtonMatrixCongruence.ut B e j r y x h ∈
          NewtonMatrixCongruence.PrimeVariablePowerIdeal B e j := by
        refine NewtonMatrixCongruence.sub_mem_of_mul (NewtonMatrixCongruence.isUnit_det_gluingMatrix B e j r y x _ (hr1 (g * h))) ?_ hdd
        rw [NewtonMatrixCongruence.unit_mul_det_eq_det B e j r y x _ (hr1 (g * h)),
          show NewtonMatrixCongruence.ut B e j r y x g * NewtonMatrixCongruence.ut B e j r y x h *
            ((NewtonMatrixCongruence.xt B e j r y x g).det * (NewtonMatrixCongruence.xt B e j r y x h).det) =
            (NewtonMatrixCongruence.ut B e j r y x g * (NewtonMatrixCongruence.xt B e j r y x g).det) *
            (NewtonMatrixCongruence.ut B e j r y x h * (NewtonMatrixCongruence.xt B e j r y x h).det) by ring,
          NewtonMatrixCongruence.unit_mul_det_eq_det B e j r y x _ (hr1 g), NewtonMatrixCongruence.unit_mul_det_eq_det B e j r y x _ (hr1 h), ← Matrix.det_mul,
          ← hrm, sub_self]
        exact Ideal.zero_mem _
      have hsg := NewtonMatrixCongruence.ct_pow_eq_and_sub_one_mem B e j r y x hN g (hum g)
      have hsh := NewtonMatrixCongruence.ct_pow_eq_and_sub_one_mem B e j r y x hN h (hum h)
      have hs := NewtonMatrixCongruence.ct_pow_eq_and_sub_one_mem B e j r y x hN _ (hum (g * h))
      have hm : NewtonMatrixCongruence.ct B e j r y x g * NewtonMatrixCongruence.ct B e j r y x h - 1 ∈ IsLocalRing.maximalIdeal B := by
        have : NewtonMatrixCongruence.ct B e j r y x g * NewtonMatrixCongruence.ct B e j r y x h - 1 =
            NewtonMatrixCongruence.ct B e j r y x g * (NewtonMatrixCongruence.ct B e j r y x h - 1) + (NewtonMatrixCongruence.ct B e j r y x g - 1) := by
          ring
        rw [this]; exact add_mem (Ideal.mul_mem_left _ _ hsh.2) hsg.2
      have hcc := NewtonMatrixCongruence.sub_mem_span_pow (NewtonMatrixCongruence.p_mem B) hN hs.2 hm
      rw [hs.1, mul_pow, hsg.1, hsh.1] at hcc
      rw [hPx, hPx, hPx, smul_mul_smul]
      exact NewtonMatrixCongruence.matrixCongruent_smul_smul ((Ideal.span_singleton_le_iff_mem _).2 huu hcc) hxx
  ·
    intro g
    exact (NewtonMatrixCongruence.res1_iff _).2 (hPm g)
  ·
    intro v
    have hrB : IsLift (fun g : D.K.G => rB B r g) := hr.map (algebraMap (IntegerSubring₂ E) B) inferInstance
    exact ⟨fun a b => hrB.mul a b, hrB.cont.comp continuous_subtype_val, fun a => hrB.res a⟩
  ·
    rintro g ⟨w, hwS, hgI⟩
    dsimp only
    have hwp : w ∉ pPlaces p := fun h => hwS (S₀.1.isLevel.pPlaces_subset h)
    have hrg : r g = 1 := unr w hwp g ⟨hgI, g.2⟩
    have hyg : y g = 1 := NewtonMatrixCongruence.cong_bot (hy.unr w hwS g hgI (hKk g g.2))
    apply crit
    · have := hPX g; rwa [hrB1 g hrg] at this
    · rw [hPf, hyg]; simp
    · exact inert g hrg (NewtonMatrixCongruence.link_one B e j (hx.unr w hwp g ⟨hgI, g.2⟩))
  ·
    intro v
    dsimp only
    obtain ⟨⟨⟨hτI, hτK⟩, -⟩, -⟩ := isTau_tau v.2
    have hrτ : r (tau v.1) = 1 := unr _ v.2 _ ⟨hτI, hτK⟩
    have hPτ := inert (tau v.1) hrτ (NewtonMatrixCongruence.link_one B e j (hx.unr _ v.2 _ ⟨hτI, hτK⟩))
    apply crit
    · have h1 := hPX (tau v.1)
      rw [hrB1 _ hrτ] at h1
      exact NewtonMatrixCongruence.matrixCongruent_trans h1 (NewtonMatrixCongruence.matrixCongruent_symm (NewtonMatrixCongruence.chart_cong (hηX v) _))
    · rw [NewtonMatrixCongruence.map_chart, hPf, hPf]
      conv_lhs => rw [(hchc v).2.1]
      rw [NewtonMatrixCongruence.map_chart]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hηf]
    · exact NewtonMatrixCongruence.matrixCongruent_trans hPτ (NewtonMatrixCongruence.matrixCongruent_symm (NewtonMatrixCongruence.chart_cong (hηQ v) _))
  ·
    intro v i
    exact (IsLocalRing.mem_maximalIdeal _).1 (NewtonMatrixCongruence.X_le_max B e (hηX v i))
  ·
    intro v hv
    obtain ⟨⟨⟨hτI, hτK⟩, -⟩, -⟩ := isTau_tau v.2
    have hw : v.1.place ∉ S₀.1.set := fun h => hv ((Fld.Lev.mem_primes _).2 h)
    exact hη0 v (NewtonMatrixCongruence.cong_bot (hy.unr _ hw _ hτI (hKk _ hτK)))
  ·
    exact hJres
  ·
    intro v g
    dsimp only
    have hgD : ((g : D.K.G) : 𝔾 p) ∈ v.1.place.D := Subgroup.mem_subgroupOf.1 g.2
    have hlf := NewtonMatrixCongruence.link_frame B e j (hef v ((g : D.K.G) : 𝔾 p) ⟨hgD, (g : D.K.G).2⟩)
    rw [← hJf] at hlf
    have hxJ : MatrixCongruent (NewtonMatrixCongruence.PrimeVariablePowerIdeal B e j) (NewtonMatrixCongruence.xt B e j r y x (g : D.K.G) * Jf v) (Jf v * rB B r (g : D.K.G)) :=
      NewtonMatrixCongruence.matrixCongruent_trans (NewtonMatrixCongruence.matrixCongruent_mul (hxQ g) (NewtonMatrixCongruence.matrixCongruent_refl _ _)) hlf
    have hdJ : IsUnit (Jf v).det := NewtonMatrixCongruence.isUnit_det_of_res1 (hJres v)
    have hdd : (NewtonMatrixCongruence.xt B e j r y x (g : D.K.G)).det - (rB B r (g : D.K.G)).det ∈ NewtonMatrixCongruence.PrimeVariablePowerIdeal B e j := by
      have := NewtonMatrixCongruence.det_sub_mem hxJ
      rw [Matrix.det_mul, Matrix.det_mul, mul_comm (Jf v).det, ← sub_mul] at this
      exact (Ideal.mul_unit_mem_iff_mem _ hdJ).1 this
    have hu : NewtonMatrixCongruence.ut B e j r y x (g : D.K.G) - 1 ∈ NewtonMatrixCongruence.PrimeVariablePowerIdeal B e j := by
      rw [NewtonMatrixCongruence.ut_sub_one_eq_det_sub_mul_inverse B e j r y x _ (hr1 g)]
      refine Ideal.mul_mem_right _ _ ?_
      simpa using (NewtonMatrixCongruence.PrimeVariablePowerIdeal B e j).neg_mem hdd
    have hc := NewtonMatrixCongruence.ct_sub_one_mem B e j r y x hN _ (hum g) hu
    have hyg : y (g : D.K.G) = 1 := hy.wild _ v.2 _ hgD (hKk _ (g : D.K.G).2)
    apply crit
    · have h1 := NewtonMatrixCongruence.matrixCongruent_mul (hPX g) (hJX v)
      rw [mul_one] at h1
      refine NewtonMatrixCongruence.matrixCongruent_trans h1 (NewtonMatrixCongruence.matrixCongruent_symm ?_)
      have h2 := NewtonMatrixCongruence.matrixCongruent_mul (hJX v) (NewtonMatrixCongruence.matrixCongruent_refl _ (rB B r (g : D.K.G)))
      rwa [one_mul] at h2
    · rw [Matrix.map_mul, Matrix.map_mul, hPf, hyg]
      simp only [Sol.of_c]
      rw [NewtonMatrixCongruence.rB_map_eq_one B e r κ hκ f hf _ (hr1 g)]
      simp
    · rw [hPx, Matrix.smul_mul]
      exact NewtonMatrixCongruence.matrixCongruent_smul_of_sub_one_mem hc hxJ
  ·
    intro g
    dsimp only
    rw [hPx, Matrix.det_smul, Fintype.card_fin, (NewtonMatrixCongruence.ct_pow_eq_and_sub_one_mem B e j r y x hN g (hum g)).1,
      NewtonMatrixCongruence.unit_mul_det_eq_det B e j r y x g (hr1 g)]
  · exact hPX
  · exact hJX
  · exact hηX
  · exact hPf
  · intro v h i
    dsimp only
    rw [hη0 v h]; simp

end ArtinAllFieldsProofs.NewtonLifting
