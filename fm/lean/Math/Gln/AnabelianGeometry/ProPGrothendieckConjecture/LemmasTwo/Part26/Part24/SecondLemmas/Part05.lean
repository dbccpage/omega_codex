import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part24.SecondLemmas.Part06
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.CurvesPositiveCharacteristic.SecondLemmas.Part05
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.CurvesPositiveCharacteristic.FirstLemmas.Part11
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.CurvesPositiveCharacteristic.Divisors.AdeleMultiplication
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.CurvesPositiveCharacteristic.Coverings.PullbackDegree
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.CurvesPositiveCharacteristic.FirstLemmas.Part02
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.CurvesPositiveCharacteristic.Coverings.DeckTransformations

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.T1.GoodReductionTowerFrames
open IntermediateField ProPGrothendieck.CurveTowers ProPGrothendieck.CurveTowers.F ProPGrothendieck.CurveTowers.G AbsoluteGrothendieck.ResiduesAndForms.C.Res Finset
open AbsoluteGrothendieck.L0 (Qb)
theorem o2_of (rc : CurvesPositiveChar.ReductionBasicStatement) (rf : CurvesPositiveChar.ReductionExists) (hs : CurvesPositiveChar.HS) (ca : CurvesPositiveChar.OperatorOnForms) (rp : CurvesPositiveChar.ReductionPointsAndForms) (ug : CurvesPositiveChar.UnramifiedCoveringsAreGood) (rg : CurvesPositiveChar.DeckGroupsReduce) (ln : CurvesPositiveChar.LogarithmicFormsIndependent) (n1 : CurvesPositiveChar.N1) : O2 := by
  rintro p hp F _ _ v D L p2 na vc g x gn ga dx gd k _ _ ρ Y d r K rc' re kn σ γ l m _ _ y sx sv sL rt rfl ex sp rfl du nm fy
  have rd := CurvesPositiveChar.reductionDivisorsAndGenus_of rc hs CurvesPositiveChar.rk_holds CurvesPositiveChar.d0_holds rp
  have := ((rc p).2 k ρ rc').2.1
  have p0 := hp.out.ne_zero
  have : NeZero p := ⟨p0⟩
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap (Qb p) F).injective
  obtain ⟨ζ, z⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (Qb p) p
  have C := CurvesPositiveChar.u0_C na vc gn gd
  have al := C.alg
  have vp : v p < 1 := by rw [s0_nat vc]; exact Padic.norm_p_lt_one
  have ms : ∀ (τ : F ≃ₐ[Qb p] F) (c : Qb p) a, τ (c • a) = c • τ a := fun τ c a => by rw [Algebra.smul_def, Algebra.smul_def, map_mul, τ.commutes]
  have it : ∀ j : ℕ, (σ ^ j) x = x ∧ ∀ a, v ((σ ^ j) a) = v a ∧ (a ∈ L → (σ ^ j) a ∈ L ∧ (v a ≤ 1 → (γ ^ j) (r a) = r ((σ ^ j) a))) := fun j => by
    induction j with
    | zero => exact ⟨rfl, fun a => ⟨rfl, fun o => ⟨o, fun _ => rfl⟩⟩⟩
    | succ j ih =>
      simp only [pow_succ', AlgEquiv.mul_apply]
      exact ⟨by rw [ih.1, sx], fun a => ⟨by rw [sv, (ih.2 a).1], fun o => ⟨(sL _ ((ih.2 a).2 o).1).1, fun q => by rw [((ih.2 a).2 o).2 q, (sL _ ((ih.2 a).2 o).1).2.2 ((ih.2 a).1.trans_le q)]⟩⟩⟩
  have lg : ∀ a ≠ 0, ∑ j ∈ range l, (σ ^ j) (D (a ^ p) / a ^ p) = D ((∏ j ∈ range l, (σ ^ j) a) ^ p) / (∏ j ∈ range l, (σ ^ j) a) ^ p := fun a a0 => by
    rw [← prod_pow, derivation_prod_div_prod_eq_sum_logDeriv D _ fun j => pow_ne_zero _ ((map_ne_zero (σ ^ j)).2 a0)]
    exact sum_congr rfl fun j _ => by rw [map_div₀, ← o2_der al dx _ (it j).1, map_pow]
  obtain ⟨y0, yL, hy⟩ := (divisorDivisible_iff_valuation_eq_pow gn (pow_ne_zero _ p0) _).1 du
  replace y0 : y ≠ 0 := fun o => y0 (by simp [o, p0])
  have rv : ∀ {a : F} {n : ℕ} {M : IntermediateField (Qb p) F}, n ≠ 0 → (∀ P : Place (Qb p) F, ∃ u ∈ M, P.1.valuation (a ^ n) = P.1.valuation u ^ n) → ∀ P : Place (Qb p) F, ∃ u ∈ M, P.1.valuation a = P.1.valuation u :=
    fun n0 h P => (h P).imp fun u o => ⟨o.1, (pow_left_inj₀ zero_le zero_le n0).1 ((map_pow _ _ _).symm.trans o.2)⟩
  replace hy := rv (pow_ne_zero _ p0) hy
  have fL : (y ^ p) ^ p ^ m ∈ L := by rwa [← pow_mul, ← pow_succ']
  have f0 := pow_ne_zero p y0
  obtain ⟨_, -, hE⟩ := o2_E na vc (A := {y ^ p}) (pow_ne_zero m p0) (by rintro _ rfl; exact ⟨fL, fy⟩) gd.1
  obtain ⟨-, sm, -⟩ := o2_E na vc (A := Set.range fun j : range l => (σ ^ j.1) (y ^ p)) (pow_ne_zero m p0) (by
    rintro _ ⟨j, rfl⟩
    exact ⟨map_pow (σ ^ j.1) _ _ ▸ (((it j).2 _).2 fL).1, inertial_fixes_conjugate _ (fun a => ((it j).2 a).1) (fun a o => (((it j).2 a).2 o).1) fy⟩) gd.1
  have up : ∀ j ∈ range l, ∀ a ∈ L⟮y ^ p⟯, (σ ^ j) a ∈ adjoin L (Set.range fun j : range l => (σ ^ j.1) (y ^ p)) := fun j o a q => by
    induction q using adjoin_induction with
    | mem s t => exact subset_adjoin _ _ ⟨⟨j, o⟩, congrArg _ t.symm⟩
    | algebraMap s => exact IntermediateField.algebraMap_mem _ (⟨_, (((it j).2 _).2 s.2).1⟩ : L)
    | add _ _ _ _ s t => exact map_add (σ ^ j) _ _ ▸ add_mem s t
    | inv _ _ s => exact map_inv₀ (σ ^ j) _ ▸ inv_mem s
    | mul _ _ _ _ s t => exact map_mul (σ ^ j) _ _ ▸ mul_mem s t
  obtain ⟨g', gn', rh⟩ := genus_unramified_normal_extension gn L⟮y ^ p⟯ (fun δ => (hE δ).1) fun O δ h a q => by
    obtain ⟨c, -, e⟩ := exists_rootOfUnity_map_eq_smul_of_pow_mem (pow_ne_zero _ p0) yL δ
    obtain ⟨u, s, t⟩ := hy O
    have := map_root_eq_self_of_fix_place x O δ h e y0 s t
    exact (adjoin_simple_le_iff (K := (AlgHom.equalizer (δ : F →ₐ[L] F) (AlgHom.id L F)).toIntermediateField fun b (o : δ b = b) => show δ b⁻¹ = b⁻¹ by rw [map_inv₀, o])).2 (show δ (y ^ p) = y ^ p by rw [map_pow, this]) q
  have ga' : IsGalois (L⟮y ^ p⟯.restrictScalars (Qb p)) F := inferInstanceAs (IsGalois L⟮y ^ p⟯ F)
  have le : L ≤ L⟮y ^ p⟯.restrictScalars (Qb p) := fun a o => IntermediateField.algebraMap_mem _ (⟨a, o⟩ : L)
  have fm : y ^ p ∈ L⟮y ^ p⟯.restrictScalars (Qb p) := mem_adjoin_simple_self L _
  have lm : L ≤ (adjoin L (Set.range fun j : range l => (σ ^ j.1) (y ^ p))).restrictScalars (Qb p) := fun a o => IntermediateField.algebraMap_mem _ (⟨a, o⟩ : L)
  replace hE : ∀ δ : F ≃ₐ[L] F, (∀ a ∈ L⟮y ^ p⟯.restrictScalars (Qb p), δ a ∈ L⟮y ^ p⟯.restrictScalars (Qb p)) ∧
    ((∀ a ∈ L⟮y ^ p⟯.restrictScalars (Qb p), v a ≤ 1 → v (δ a - a) < 1) → ∀ a ∈ L⟮y ^ p⟯.restrictScalars (Qb p), δ a = a) := hE
  replace up : ∀ j ∈ range l, ∀ a ∈ L⟮y ^ p⟯.restrictScalars (Qb p), (σ ^ j) a ∈ (adjoin L (Set.range fun j : range l => (σ ^ j.1) (y ^ p))).restrictScalars (Qb p) := up
  generalize (adjoin L (Set.range fun j : range l => (σ ^ j.1) (y ^ p))).restrictScalars (Qb p) = N at sm up lm
  generalize L⟮y ^ p⟯.restrictScalars (Qb p) = L' at hE up gn' rh ga' le fm
  obtain ⟨gd', fe⟩ := ug p F v D L p2 na vc g x gn ga dx gd L' g' le gn' rh hE
  have un := (CurvesPositiveChar.u2_of rc rf hs CurvesPositiveChar.rk_holds CurvesPositiveChar.curvePullbackStatement_holds rd CurvesPositiveChar.u1_holds p F v D L p2 na vc g x gn ga dx gd L' g' le gn' rh hE).1
  obtain ⟨T, d', r', re'⟩ := rf p F v D L' p2 na vc g' x gn' dx gd'.1 k ρ rc'
  obtain ⟨xL, vx, -⟩ := gd.1.1
  have e1 : d (r x) = 1 := by rw [(re.1 x xL x xL vx vx).2.2.2, dx, CurvesPositiveChar.residue_map_one re]
  have e2 : d' (r' x) = 1 := by rw [(re'.1 x (le xL) x (le xL) vx vx).2.2.2, dx, CurvesPositiveChar.residue_map_one re']
  obtain ⟨⟨t, ty⟩, -⟩ := hs p k Y d _ e1
  obtain ⟨⟨t', ty'⟩, ⟨K', kn'⟩, -⟩ := hs p k T d' _ e2
  obtain ⟨c, hc, -⟩ := ca p k Y d _ e1 g t K (rd p F v D L p2 na vc g x gn ga dx gd k ρ Y d r K rc' re kn).1 ty kn
  obtain ⟨c', hc', -⟩ := ca p k T d' _ e2 g' t' K' (rd p F v D L' p2 na vc g' x gn' ga' dx gd' k ρ T d' r' K' rc' re' kn').1 ty' kn'
  obtain ⟨ψ, γ', ψr, ⟨ψd, -⟩, gl, γr, γa⟩ := rg p F v D L p2 na vc g x gn ga dx gd k ρ Y d r K rc' re kn L' T d' r' K' g' gn' gd' fe re' kn'
  have rp' := (rp p F v D L' p2 na vc g' x gn' ga' dx gd' k ρ T d' r' K' rc' re' kn').2.2
  replace n1 := fun f o => n1 p F v D L' p2 na vc g' x gn' ga' dx gd' f ζ o z
  have dn : ∀ ξ ∈ L, ReducesToRegularForm v D L' ξ → v (∑ j ∈ range l, (σ ^ j) ξ) < 1 → r ξ ∈ CurvesPositiveChar.TraceZeroRegularForms K γ l := fun ξ o q s => by
    obtain ⟨a, b⟩ := ((rp p F v D L p2 na vc g x gn ga dx gd k ρ Y d r K rc' re kn).2.2 ξ o).1 ⟨o, fun W s pt u => q.2 W s pt (un W s pt u)⟩
    refine ⟨b, ?_⟩
    rw [sum_congr rfl fun j _ => (((it j).2 ξ).2 o).2 a, ← o2_sum na re _ fun j => ⟨(((it j).2 ξ).2 o).1, ((it j).2 ξ).1.trans_le a⟩]
    exact (CurvesPositiveChar.residue_map_eq_zero_iff_lt_one re (sum_mem fun j _ => (((it j).2 ξ).2 o).1) s.le).2 s
  have dm : ∀ a ∈ L', D a ∈ L' ∧ v (D a) ≤ v a := fun a o => by simpa [dx] using gd'.1.2.2.2.2 a o
  have lo : ∀ a ∈ L', a ≠ 0 → D a / a ∈ L' ∧ v (D a / a) ≤ 1 ∧ v (D (a ^ p) / a ^ p) < 1 ∧ ∃ b, r' (D a / a) = d' b / b := fun a o a0 => by
    have q : v (D a / a) ≤ 1 := by rw [map_div₀, div_le_one (v.pos a0)]; exact (dm a o).2
    refine ⟨div_mem (dm a o).1 o, q, by rw [g2_dp D a0, mul_comm]; exact abv_mul_lt_one_of_le_one_of_lt_one q vp, ?_⟩
    obtain ⟨s, s0, e⟩ := CurvesPositiveChar.u0_val C a0
    have u := L'.smul_mem (x := s⁻¹) o
    have u1 : v (s⁻¹ • a) = 1 := by rw [abv_smul_eq_norm_mul vc, e, ← norm_mul, inv_mul_cancel₀ s0, norm_one]
    refine ⟨r' (s⁻¹ • a), ?_⟩
    rw [(re'.1 _ u _ u u1.le u1.le).2.2.2, ← (CurvesPositiveChar.abs_div_le_one_and_residue_div re' (dm _ u).1 ((dm _ u).2.trans u1.le) u u1).2.2, D.map_smul, Algebra.smul_def, Algebra.smul_def, mul_div_mul_left _ _ ((map_ne_zero _).2 (inv_ne_zero s0))]
  have du' : ∀ a ≠ 0, a ^ p ∈ L' → (∀ P : Place (Qb p) F, ∃ u ∈ L', P.1.valuation a = P.1.valuation u) → CurvesPositiveChar.DividesOrders L' p (a ^ p) := fun a a0 o q =>
    (divisorDivisible_iff_valuation_eq_pow gn' p0 _).2 ⟨pow_ne_zero _ a0, o, fun P => (q P).imp fun u s => ⟨s.1, by rw [map_pow, s.2]⟩⟩
  have ωL : D (y ^ p) / y ^ p ∈ L := by
    have := mul_mem (inv_mem (_root_.natCast_mem L (p ^ m))) (div_mem (gd.1.2.2.2.2 _ fL).1 fL)
    rwa [g2_dp D f0, inv_mul_cancel_left₀ (Nat.cast_ne_zero.2 (pow_ne_zero _ p0))] at this
  have ωU := sp (dn _ ωL (n1 _ (du' y y0 fm fun P => (hy P).imp fun u s => ⟨le s.1, s.2⟩)).1 (lg y y0 ▸ (lo _ (le nm) (prod_ne_zero_iff.2 fun j _ => (map_ne_zero _).2 y0)).2.2.1))
  let M : AddSubmonoid T.F :=
    { carrier := {w | ∃ f, CurvesPositiveChar.IsNormZeroClass L σ l f ∧ w = r' (D f / f)}
      zero_mem' := ⟨1, ⟨(divisorDivisible_iff_valuation_eq_pow gn p0 _).2 ⟨one_ne_zero, one_mem _, fun _ => ⟨1, one_mem _, by simp⟩⟩, 1, one_mem _, by simp⟩, ((CurvesPositiveChar.residue_map_eq_zero_iff_lt_one re' (by simp) (by simp)).2 (by simp)).symm⟩
      add_mem' := by
        rintro _ _ ⟨a, ⟨a1, s, s1, s2⟩, rfl⟩ ⟨b, ⟨b1, u, u1, u2⟩, rfl⟩
        obtain ⟨a0, aL, a1⟩ := (divisorDivisible_iff_valuation_eq_pow gn p0 _).1 a1
        obtain ⟨b0, bL, b1⟩ := (divisorDivisible_iff_valuation_eq_pow gn p0 _).1 b1
        refine ⟨a * b, ⟨(divisorDivisible_iff_valuation_eq_pow gn p0 _).2 ⟨mul_ne_zero a0 b0, mul_mem aL bL, fun P => ?_⟩, s * u, mul_mem s1 u1, by simp only [map_mul, prod_mul_distrib, s2, u2, mul_pow]⟩, ?_⟩
        · obtain ⟨i, i1, i2⟩ := a1 P
          obtain ⟨j, j1, j2⟩ := b1 P
          exact ⟨i * j, mul_mem i1 j1, by rw [map_mul, map_mul, i2, j2, mul_pow]⟩
        · rw [derivation_mul_div_mul_eq_add D a0 b0, (re'.1 _ (lo a (le aL) a0).1 _ (lo b (le bL) b0).1 (lo a (le aL) a0).2.1 (lo b (le bL) b0).2.1).1] }
  obtain ⟨φ, nw, eφ⟩ := logarithmic_form_mem_of_mem_span ln e2 M (by rintro _ ⟨a, ⟨⟨a0, aL, -⟩, -⟩, rfl⟩; exact (lo a (le aL) a0).2.2.2) (lo _ fm f0).2.2.2 (by
    rw [← ψr _ ωL (lo _ fm f0).2.1]
    refine (Submodule.span_le (p := (Submodule.span k (M : Set T.F)).comap ψ.toLinearMap)).2 ?_ ωU
    rintro _ ⟨a, ⟨⟨a0, aL, a1⟩, a2⟩, rfl⟩
    exact Submodule.subset_span ⟨a, ⟨⟨a0, aL, a1⟩, a2⟩, ψr _ (div_mem (gd.1.2.2.2.2 _ aL).1 aL) (lo a (le aL) a0).2.1⟩)
  clear_value M
  obtain ⟨w, rfl⟩ := rt φ nw.1
  refine ⟨w, nw, fun δ i => ?_⟩
  obtain ⟨wd, b, bL, eb⟩ := nw
  obtain ⟨w1, wL, hw⟩ := (divisorDivisible_iff_valuation_eq_pow gn p0 _).1 wd
  replace hw := rv p0 hw
  have w0 : w ≠ 0 := fun o => w1 (by simp [o, p0])
  rw [o2_eq na re' (lo _ fm f0).1 (lo _ (le wL) w1).1 (lo _ fm f0).2.1 (lo _ (le wL) w1).2.1] at eφ
  obtain ⟨h, hm, G, Gm, η, e, vG, cs⟩ := kummerNormalForm_of s0_holds p F v D L' p2 na vc x ζ gd'.1 z _ (div_mem fm (le wL)) (div_ne_zero f0 w1)
  have h0 : h ≠ 0 := fun o => div_ne_zero f0 w1 (by simp [e, o, p0])
  obtain ⟨u, rfl⟩ : ∃ u, y = u * h * w := ⟨y / w / h, by field_simp⟩
  have u0 : u ≠ 0 := fun o => y0 (by simp [o])
  rw [← div_pow, mul_div_cancel_right₀ _ w0, mul_pow, mul_comm, mul_right_inj' (pow_ne_zero _ h0)] at e
  have um : u ^ p ∈ L' := e ▸ add_mem (one_mem _) (L'.smul_mem Gm)
  have vu : v (u ^ p - 1) ≤ ‖η‖ ^ p := by rw [e, add_sub_cancel_left, abv_smul_eq_norm_mul vc, norm_pow]; exact mul_le_of_le_one_right (by positivity) vG
  rcases cs with rfl | ⟨η1, η2, rd'⟩
  · have q := (hE δ).2 fun a _ => i a
    rw [mul_div_cancel_right₀ _ w0, map_mul, q h hm, inertial_fixes_root_of_valuation_pow_sub_one_le na vc z δ i vu (q _ um)]
  exfalso
  clear i δ
  have G1 : v (D G) = 1 := by simpa [dx] using (((s0_holds p F v D L' p2 na vc x gd'.1).2 G Gm).2.1 vG).1 rd'
  have η0 := pow_pos ((norm_sub_one_pos_and_lt_one z).1.trans η1) p
  have eΛ : D (u ^ p) / u ^ p = η ^ p • (D G / u ^ p) := by rw [← smul_div_assoc, ← D.map_smul, e, map_add, D.map_one_eq_zero, zero_add]
  rw [mul_pow, mul_pow, derivation_mul_div_mul_eq_add D (mul_ne_zero (pow_ne_zero _ u0) (pow_ne_zero _ h0)) w1, add_sub_cancel_right, derivation_mul_div_mul_eq_add D (pow_ne_zero _ u0) (pow_ne_zero _ h0)] at eφ
  have q := abv_sub_lt_of_lt_of_lt na eφ (lo h hm h0).2.2.1
  rw [add_sub_cancel_right, eΛ, abv_smul_eq_norm_mul vc, map_div₀, G1, mul_one_div, div_lt_one (v.pos (pow_ne_zero _ u0)), norm_pow] at q
  replace q : ‖η‖ ^ p < 1 := q.trans_le (by simpa only [sub_add_cancel] using abv_add_le_of_le_of_le na (vu.trans (pow_le_one₀ (norm_nonneg _) η2)) (map_one v).le)
  replace η2 := (pow_lt_one_iff_of_nonneg (norm_nonneg _) p0).1 q
  have u1 := g2_one na (vu.trans_lt q) (map_one v)
  have Λm := div_mem (dm G Gm).1 um
  have Λ1 : v (D G / u ^ p) = 1 := by rw [map_div₀, G1, u1, div_one]
  have rΛ : r' (D G / u ^ p) = r' (D G) := by
    rw [(CurvesPositiveChar.abs_div_le_one_and_residue_div re' (dm G Gm).1 G1.le um u1).2.2, (o2_eq na re' um (one_mem _) u1.le (map_one v).le).2 (vu.trans_lt q), CurvesPositiveChar.residue_map_one re', div_one]
  have rG := (rp' _ (dm G Gm).1).1 (((n1 _ (du' u u0 um fun P => by
    obtain ⟨i, i1, i2⟩ := hy P
    obtain ⟨j, j1, j2⟩ := hw P
    exact ⟨i / j / h, div_mem (le (div_mem i1 j1)) hm, by rw [map_div₀, map_div₀, ← i2, ← j2, ← map_div₀, ← map_div₀, mul_div_cancel_right₀ _ w0, mul_div_cancel_right₀ _ h0]⟩)).2 G Gm η vG e).1 η1 η2)
  generalize D G / u ^ p = Λ at *
  obtain ⟨mp, rfl⟩ := (CurvesPositiveChar.curvePullbackStatement_holds k Y T).1 ψ
  have : FiniteDimensional mp.ψ.fieldRange T.F := Module.finite_of_finrank_pos (Nat.pos_of_ne_zero (CurvesPositiveChar.deg_poleDivisor_map_eq_degree_mul CurvesPositiveChar.curvePullbackStatement_holds mp).1)
  have := IsGalois.of_card_aut_eq_finrank _ _ ((Nat.card_congr (CurvesPositiveChar.deckMapEquiv mp.ψ)).symm.trans gl)
  obtain ⟨μ', eμ⟩ := CurvesPositiveChar.mem_range_of_fixed_by_deck mp.ψ (x := r' Λ) fun β o => by
    obtain ⟨δ, rfl⟩ := (γr β).2 o
    have fv := (fe.2 δ).1
    obtain ⟨s, -, s1⟩ := exists_rootOfUnity_map_eq_smul_of_pow_mem (pow_ne_zero _ p0) yL δ
    obtain ⟨s', s0, s2⟩ := exists_rootOfUnity_map_eq_smul_of_pow_mem p0 wL δ
    have δ0 := (map_ne_zero δ).2 h0
    replace s0 : algebraMap _ F s' ≠ 0 := (map_ne_zero _).2 fun o => by simp [o, p0] at s0
    obtain ⟨a, am, ea⟩ : ∃ a ∈ L', δ u = a * u := ⟨s • h / s' • δ h, div_mem (L'.smul_mem hm) (L'.smul_mem (fv h hm).1), by
      simp only [map_mul, s2, Algebra.smul_def] at s1 ⊢
      field_simp
      exact mul_right_cancel₀ w0 (by linear_combination s1)⟩
    have a0 : a ≠ 0 := fun o => (map_ne_zero δ).2 u0 (by simp [ea, o])
    have k1 := o2_K na vc z gd'.1 dx am η1 η2 (by
      have := abv_sub_le_of_le_of_le na ((fv _ (sub_mem um (one_mem _))).2.trans_le vu) vu
      rwa [map_sub δ, map_one, sub_sub_sub_cancel_right, map_pow, ea, mul_pow, ← sub_one_mul, map_mul, u1, mul_one] at this)
    have k2 := congrArg (δ.restrictScalars (Qb p)) eΛ
    rw [ms, map_div₀, ← o2_der al dx _ (δ.commutes ⟨x, xL⟩), map_pow, AlgEquiv.restrictScalars_apply, AlgEquiv.restrictScalars_apply, ea, mul_pow,
      derivation_mul_div_mul_eq_add D (pow_ne_zero _ a0) (pow_ne_zero _ u0), eΛ, ← eq_sub_iff_add_eq, ← smul_sub] at k2
    rw [k2, abv_smul_eq_norm_mul vc, norm_pow, mul_lt_iff_lt_one_right η0] at k1
    rw [(γa δ).2.2 _ Λm Λ1.le, (o2_eq na re' (fv _ Λm).1 Λm ((fv _ Λm).2.trans Λ1).le Λ1.le).2 k1]
  obtain ⟨μ, μL, μ1, rfl⟩ := re.2.2 μ'
  have eμ' := (ψr μ μL μ1).symm.trans eμ
  have μU := dn μ μL ((rp' μ (le μL)).2 ⟨μ1, eμ'.trans rΛ ▸ rG.2⟩) (by
    obtain ⟨s, -, s1⟩ := exists_rootOfUnity_smul_of_pow_eq_pow (k := Qb p) p0 ((prod_pow _ _ _).symm.trans ((prod_congr rfl fun j _ => (map_pow (σ ^ j) w p).symm).trans eb))
    have nz : ∀ a ≠ 0, ∏ j ∈ range l, (σ ^ j) a ≠ 0 := fun a o => prod_ne_zero_iff.2 fun j _ => (map_ne_zero _).2 o
    have am := div_mem (lm (div_mem nm (s1 ▸ L.smul_mem bL))) (prod_mem fun j o => up j o h hm)
    simp only [map_mul, prod_mul_distrib] at am
    rw [mul_div_cancel_right₀ _ (nz w w0), mul_div_cancel_right₀ _ (nz h h0)] at am
    have k1 := o2_K na vc z sm dx am η1 η2 (by
      rw [← prod_pow]
      refine prod_induction _ (fun a => v (a - 1) ≤ ‖η‖ ^ p) (fun a b s t => ?_) (by simp) fun j _ => ?_
      · rw [show a * b - 1 = a * (b - 1) + (a - 1) by ring]
        exact abv_add_le_of_le_of_le na (by rwa [map_mul, g2_one na (s.trans_lt q) (map_one v), one_mul]) s
      · rwa [← map_pow, ← map_one (σ ^ j), ← map_sub, ((it j).2 _).1])
    rw [← lg u u0, eΛ] at k1
    simp only [ms] at k1
    rw [← smul_sum, abv_smul_eq_norm_mul vc, norm_pow, mul_lt_iff_lt_one_right η0] at k1
    have := abv_add_lt_of_lt_of_lt na (abv_sum_lt_one_of_forall_lt_one na (s := range l) fun j _ => ((it j).2 _).1.trans_lt ((o2_eq na re' (le μL) Λm μ1 Λ1.le).1 eμ')) k1
    rwa [← sum_add_distrib, sum_congr rfl fun j _ => by rw [← map_add, sub_add_cancel]] at this)
  have k1 := (hc' _).2.2.1.2 ⟨_, (eμ.trans rΛ).trans (re'.1 G Gm G Gm vG vG).2.2.2.symm⟩
  obtain ⟨a, ea⟩ := (hc (r μ)).2.2.1.1 (pow_eq_zero_iff p0 |>.1 (mp.ψ.toRingHom.injective (by
    show mp.ψ _ = mp.ψ 0
    rw [(hc _).1, map_neg, (show Function.Semiconj mp.ψ d d' from fun a => (ψd a).symm).iterate_right, ← (hc' _).1, k1, map_zero, zero_pow p0])))
  rw [ea, ex a (ea ▸ μU), map_zero] at eμ
  exact ((CurvesPositiveChar.residue_map_eq_zero_iff_lt_one re' Λm Λ1.le).1 eμ.symm).ne Λ1
end ProPGrothendieck.MotivicMarkedExtensions.T1.GoodReductionTowerFrames
