import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.FieldMaps.WeightOneKernel.NonvanishingForms

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open Filter PowerSeries ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.SurfaceActionWeightCriterion AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
open scoped Matrix Pointwise
theorem y0_of (hY : ProPGrothendieck.HyperbolicCurves.CharacterDiscOfFreeGroup ∧ ProPGrothendieck.HyperbolicCurves.ProperRingLawsAndGerms ∧ ProPGrothendieck.HyperbolicCurves.ProperSmallGrowthVanishing ∧ ProPGrothendieck.HyperbolicCurves.AnalyticAlgebraDomainProperties ∧ ProPGrothendieck.HyperbolicCurves.TT ∧ ProPGrothendieck.HyperbolicCurves.SL ∧ ProPGrothendieck.HyperbolicCurves.GaloisActionAndLayers ∧ ProPGrothendieck.HyperbolicCurves.WeightsZeroAndOne₂ ∧ ProPGrothendieck.HyperbolicCurves.KoszulCocycleRows ∧ ProPGrothendieck.HyperbolicCurves.KernelValuesFinrank) (vr : ProPGrothendieck.HyperbolicCurves.VanishingOnSubdisc) (l1 : ProPGrothendieck.HyperbolicCurves.L1) (kl : ProPGrothendieck.HyperbolicCurves.StableSubspacesSplitAlongLines) : ProPGrothendieck.HyperbolicCurves.Y0 := by
  obtain ⟨qe, wa, qv, qc, -, sl, gl, we, rj, cq⟩ := hY
  intro p _ Y S O hh x fr ch X A tg nc ky y nz
  classical
  by_contra! Hy
  have hp := Y.odd
  have ym : y ∈ weightOneKernelSet A O := ⟨nz.1, fun N _ => Hy N⟩
  have Rk := fun i j => (rj p Y S O hh x fr ch X A i j).1
  have U := (analyticCocycleFamilyData_of_analytic_koszulCocycle S qe wa qv qc fr ch Rk (.inl ⟨0, let ⟨_, _, c⟩ := fr.2; two_pos.trans_le c.1⟩)).U
  obtain ⟨r, i₀, η, ζ₀, k₀, en, t₀, a₀, b₀, c₀⟩ := y0_nz A S fr ch tg nc cq we qe wa vr U Rk nz (y0_kl A ch fr.1 ym)
  obtain ⟨ρ, ⟨ζ, ⟨μ, tζ⟩, kζ, x0⟩, uu, J, dJ, mx⟩ := y0_max (fun (ζ : {ζ : CharacterSpace₂ p O // Tr ζ ∧ (∀ u ∈ CommonHomKernel O {l | A.HasWeight₂ O 1 l}, ζ.1 u = 1) ∧ ζ.1 (x i₀) ≠ 1}) (u : weightOneKernelSet A O) k => kc O x i₀ ζ.1.1 (η k) u)
    ⟨⟨ζ₀, t₀, a₀, b₀⟩, ⟨y, ym⟩, k₀, c₀⟩
  obtain ⟨c₁, z₁, n₁, k₁⟩ := y0_wt A S fr ch tg nc cq we sl gl ⟨μ, tζ⟩
  obtain ⟨l, n, V, lf, hV⟩ := ky {V | A.bz ζ.1 c₁ V ≠ 0} ⟨_, (not_not.1 (mt ((zeros_lemma_holds p X hp A.t A.B A.mp.rc.1 A.mp.rc.2.1).1 _ ((rj p Y S O hh x fr ch X A i₀ i₀).2.2.1 ζ c₁ ⟨μ, tζ⟩ z₁)) n₁)).compl_mem_cofinite,
    fun V o e => o ⟨V, e, rfl⟩⟩
  have qe3 := (qe p Y S O hh x fr ch).2.2
  obtain ⟨hl, wv, zo⟩ := lf.hb
  obtain ⟨w0, w1⟩ := (wa p Y S O hh x fr ch).2 l hl
  have ri2 := (rj p Y S O hh x fr ch X A i₀ i₀).2.1
  have ri4 := fun j => (rj p Y S O hh x fr ch X A i₀ j).2.2.2 l hl
  have xO : ∀ i, x i ∈ O := fun i => fr.2.elim fun z o => o.1 i ▸ (z i).2
  have la : ∀ a ∈ O, ∀ b ∈ O, l (a * b) = l a + l b := fun a u b v => by simpa using (hl.1.2.2.2 a u b v).2
  have l0 : l 1 = 0 := by simpa using la 1 (one_mem _) 1 (one_mem _)
  let L : AddSubgroup ℂ_[p] :=
    { carrier := l '' O
      zero_mem' := ⟨1, one_mem _, l0⟩
      add_mem' := by rintro _ _ ⟨a, u, rfl⟩ ⟨b, v, rfl⟩; exact ⟨_, mul_mem u v, la a u b v⟩
      neg_mem' := by rintro _ ⟨a, u, rfl⟩; exact ⟨_, inv_mem u, eq_neg_of_add_eq_zero_left (by rw [← la _ (inv_mem u) _ u, inv_mul_cancel, l0])⟩ }
  have rx : ∀ a ∈ L, ex a ∈ ExponentialSumRing (l '' O) := fun a o => by simpa using exp_mul_C_mem_exponentialRing (L := l '' O) o 1
  have : ∀ z : ℂ_[p], ∃ ψ : CharacterSpace₂ p O, ‖z‖ < (p : ℝ)⁻¹ → ∀ u ∈ O, ψ.1 u = ζ.1 u * NormedSpace.exp (z * l u) := fun z => by
    by_cases o : ‖z‖ < (p : ℝ)⁻¹
    · exact (k2_pt hp hl ζ o).imp fun _ a _ => a
    · exact ⟨ζ, fun a => (o a).elim⟩
  choose Ψ hΨ using this
  have ow := fun z o => isExponentialOnLine_and_eq_one hp hl ζ o tζ (Ψ z) (hΨ z o)
  have gm : ∀ θ φ, IsAnalyticAlongLineWithGrowth l θ φ → ∃ f ∈ ExponentialSumRing (l '' O), coeff 0 f = φ ζ ∧ (f, φ ∘ Ψ) ∈ k2T p := fun θ φ o => by
    obtain ⟨⟨f, a, -⟩, b⟩ := (w1 θ φ o).2.2 ζ ⟨μ, tζ⟩
    exact ⟨f, (b f a).1, (b f a).2.1, a.1, fun z o => (a.2 z _ o (hΨ z o)).symm⟩
  choose F F1 F2 F3 using fun (u : weightOneKernelSet A O) (k : Fin r) => gm 0 _ (w0 _ (Rk i₀ (η k) u u.2.1))
  choose R R1 R2 R3 using fun i (j : Fin r) => gm _ _ ((ri4 (η j)).2 (V i) 1 _ one_pos (zo i) rfl).1
  obtain ⟨z0, z1, z2⟩ := NormedField.exists_norm_lt ℂ_[p] (k2_p0 (p := p))
  have bz : ∀ z, ‖z‖ < (p : ℝ)⁻¹ → ∀ i, A.bz (Ψ z).1 ((Ψ z).1 - 1) (V i) = 0 := fun z o i => by rw [(ri4 i₀).1 _ _ _ (ow z o).1, Pi.smul_apply, form_eq_zero_of_zero_order_one A (zo _), smul_zero]
  have d0 : ∀ z, ‖z‖ < (p : ℝ)⁻¹ → (Ψ z).1 (x i₀) - 1 ≠ 0 := fun z o v => x0 ((ow z o).2 _ (xO i₀) (sub_eq_zero.1 v))
  obtain ⟨ι, hι⟩ := k2_rows (Matrix.of fun i (j : Fin r) => A.bz (Ψ z0).1 (kc O x i₀ (Ψ z0).1 (η j)) (V i)) fun w o => by
    obtain ⟨c, a, a', -⟩ := (qe3 _ (∑ j, w j • kv i₀ (η j) ((Ψ z0).1 ∘ x - 1)) (Ψ z0).2.1).2 (by
      rw [symplectic_sum_smul_koszulVector]; exact Finset.sum_eq_zero fun j _ => by ring)
    obtain ⟨b, e⟩ := lf.bb _ _ _ _ (ow z0 z2).1 (norm_pos_iff.1 z1) a fun i => (mul_eq_zero.1 (by
      rw [ri2 _ _ _ a (bz z0 z2 i), a', symplectic_sum_smul_koszulVector, q2_y0 A (V i) x i₀ qe3 ri2 (Ψ z0).2.1 (bz z0 z2 i) (d0 z0 z2)]
      refine Eq.trans ?_ ((congrArg (((Ψ z0).1 (x i₀) - 1) * ·) (congrFun o i)).trans (mul_zero _))
      simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Finset.mul_sum, Pi.sub_apply, Pi.one_apply, Function.comp_apply]
      exact Finset.sum_congr rfl fun j _ => by ring)).resolve_left (d0 z0 z2)
    exact q2_inj en (d0 z0 z2) b (a'.symm.trans (funext fun k => e _ (xO k)))
  have iι : Function.Injective ι := fun i j e => by_contra fun o => hι (Matrix.det_zero_of_row_eq o (funext fun k => by simp [e]))
  have : ∀ (s : X.Au) i, ∃ u ∈ O, ∀ g ∈ A.LayerAutomorphismSet O, s • (V i).1 = g • (V i).1 → A.π g = u := fun s i => by
    by_cases o : ∃ g ∈ A.LayerAutomorphismSet O, s • (V i).1 = g • (V i).1
    · obtain ⟨g, a, b⟩ := o
      exact ⟨_, a.2, fun g' a' b' => k2_pi A a'.1 a.1 (b'.symm.trans b)⟩
    · exact ⟨1, one_mem _, fun g a b => (o ⟨g, a, b⟩).elim⟩
  choose q qO hq using this
  obtain ⟨N, NO, ζN⟩ := q2_N fr.1 ζ tζ
  obtain ⟨-, uq, gN, -⟩ := gl p X hp Y.Q A tg
  obtain ⟨n1, -, n2⟩ := gN N
  have n0 : HoldsNearIdentity₃ X fun s => s A.t = A.t := ⟨{A.t}, Set.finite_singleton _, fun s => mem_Fx_singleton_iff.1⟩
  have he : ∀ a : ℂ_[p], ex (-a) * ex a = 1 := fun a => by rw [← expSeries_add₂, neg_add_cancel, expSeries_zero₃]
  have kΨ : ∀ z, ‖z‖ < (p : ℝ)⁻¹ → ∀ u ∈ CommonHomKernel O {l | A.HasWeight₂ O 1 l}, (Ψ z).1 u = 1 := fun z o u a => by rw [hΨ z o u a.1, kζ u a, a.2 l wv wv.1]; simp
  let T := k2T p ⊓ (ExponentialSumRing (l '' O)).comap (RingHom.fst _ (ℂ_[p] → ℂ_[p]))
  let π₁ := (RingHom.fst _ _).comp T.subtype
  let P : Matrix (Fin r) (Fin r) T := .of fun j k => ⟨_, R3 (ι j) k, R1 _ _⟩
  let f : weightOneKernelSet A O → Fin r → T := fun u k => ⟨_, F3 u k, F1 _ _⟩
  have fP : ∀ u, (f u ᵥ* P.adjugate) ᵥ* P = P.det • f u := fun u => by rw [Matrix.vecMul_vecMul, Matrix.adjugate_mul, Matrix.vecMul_smul, Matrix.vecMul_one]
  have D0 : π₁ P.det ≠ 0 := fun d => hι (det_eq_zero_on_disc_of_series_det (P.map π₁) (fun z => .of fun i (j : Fin r) => A.bz (Ψ z).1 (kc O x i₀ (Ψ z).1 (η j)) (V (ι i))) (fun i j => R3 _ j) ((π₁.map_det P).symm.trans d) z0 z2)
  obtain ⟨u₀, j₀, a0⟩ : ∃ u j, π₁ ((f u ᵥ* P.adjugate) j) ≠ 0 := by
    by_contra! o
    refine dJ (Matrix.det_eq_zero_of_row_eq_zero 0 fun b => (F2 _ _).symm.trans ?_)
    have := congrArg π₁ (congrFun (fP (uu 0)) (J b))
    rw [Matrix.vecMul, dotProduct, map_sum, Finset.sum_eq_zero fun j _ => by rw [map_mul, o, zero_mul], Pi.smul_apply, smul_eq_mul, map_mul] at this
    rw [show F (uu 0) (J b) = 0 from (mul_eq_zero.1 this.symm).resolve_left D0, map_zero]
  have pt : ∀ z, ‖z‖ < (p : ℝ)⁻¹ → ∀ (u : weightOneKernelSet A O) c, NodalCurveWithGroup.IsCharacterCocyclePair O (Ψ z).1 c → P.det.1.2 z * c u = ∑ j, ((f u ᵥ* P.adjugate) j).1.2 z * A.bz (Ψ z).1 c (V (ι j)) := fun z o u c a => by
    let π₂ := (Pi.evalRingHom _ z).comp ((RingHom.snd _ _).comp T.subtype)
    have e : ∀ k, ∑ j, ((f u ᵥ* P.adjugate) j).1.2 z * A.bz (Ψ z).1 (kc O x i₀ (Ψ z).1 (η k)) (V (ι j)) = P.det.1.2 z * kc O x i₀ (Ψ z).1 (η k) u := fun k =>
      (map_sum π₂ (fun j => (f u ᵥ* P.adjugate) j * P j k) _).symm.trans (congrArg π₂ (congrFun (fP u) k))
    have b := cocycle_eq_sum_coordinates_mul_koszulCocycle U en a u.2.1
    rw [kΨ z o _ (y0_kl A ch fr.1 u.2), sub_self, mul_zero, sub_zero, ← mul_assoc, ← sq] at b
    refine mul_left_cancel₀ (pow_ne_zero 2 (d0 z o)) ?_
    simp only [Finset.mul_sum, mul_left_comm (((Ψ z).1 (x i₀) - 1) ^ 2), b, y0_ev A U fr.1 en a (bz z o _)]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [mul_left_comm, ← e, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _
  refine (k2_kl kl (ExponentialSumRing (l '' O)) (FractionRing (ExponentialSumRing (l '' O))) (nearOneAutFilter X) (fun s => seriesGaloisRingEquiv (X.res s)) (fun s j => ex (l (q s (ι j)))) {w | ∃ b ∈ ExponentialSumRing (l '' O), ∃ u, w = b • π₁ ∘ (f u ᵥ* P.adjugate)} j₀
    (by rintro _ ⟨b, m, u, rfl⟩ j; exact mul_mem m ((f u ᵥ* P.adjugate) j).2.2) ?_ (fun j o g mf h mh f0 h0 ev => o ?_) _ ⟨1, one_mem _, u₀, (one_smul _ _).symm⟩).elim fun c ⟨c0, hc⟩ => ?_
  rotate_left 2
  · have m : (c * π₁ ((f u₀ ᵥ* P.adjugate) j₀)) • R (ι j₀) ∈ Submodule.span ℂ_[p]⟦X⟧ (Set.range F) := by
      have := (Submodule.span_le (p := (Submodule.span ℂ_[p]⟦X⟧ (Set.range F)).comap (P.map π₁).vecMulLinear)).2 (by
        rintro _ ⟨b, -, u, rfl⟩
        refine Submodule.smul_mem _ b ?_
        have : (π₁ ∘ (f u ᵥ* P.adjugate)) ᵥ* P.map π₁ = π₁ P.det • F u := funext fun k => (π₁.map_vecMul _ _ k).symm.trans (congrArg π₁ (congrFun (fP u) k))
        rw [Submodule.mem_comap, Matrix.vecMulLinear_apply, this]
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨u, rfl⟩)) hc
      rwa [Submodule.mem_comap, Matrix.vecMulLinear_apply, Matrix.single_vecMul] at this
    have := y0_spec constantCoeff F uu J (by simpa only [← coeff_zero_eq_constantCoeff_apply, F2] using dJ) (fun u J => y0_det _ (fun z => .of fun a b => kc O x i₀ (Ψ z).1 (η (J b)) (u a)) (fun a b => F3 _ _) fun z o => ?_)
      (mul_ne_zero c0 a0) m (v := signedCocycleCoordinates x i₀ η ζ.1 c₁) fun u => by
        have a := kζ _ (y0_kl A ch fr.1 u.2)
        simp only [← coeff_zero_eq_constantCoeff_apply, F2, ← cocycle_eq_sum_coordinates_mul_koszulCocycle U en z₁ u.2.1, a, k₁ _ u.2 a, sub_self, mul_zero]
    · simp only [← coeff_zero_eq_constantCoeff_apply, R2] at this
      rw [← y0_ev A U fr.1 en z₁ (by rw [(ri4 i₀).1 _ _ _ (isExponentialOnLine_and_eq_one hp hl ζ (z := 0) (by simpa using k2_p0) tζ ζ (by simp)).1, zero_smul, Pi.zero_apply])] at this
      exact mul_ne_zero (pow_ne_zero 2 (sub_ne_zero.2 x0)) (hV _) this
    let M : Matrix _ _ (AnalyticFunctionAlgebra₂ p O) := .of fun a b => ⟨_, Rk i₀ (η (J b)) _ (u a).2.1⟩
    have e : ∀ ψ, M.det.1 ψ = (Matrix.of fun a b => kc O x i₀ ψ.1 (η (J b)) (u a)).det := fun ψ => ((Pi.evalAlgHom ℂ_[p] (fun _ => ℂ_[p]) ψ).comp (AnalyticFunctionAlgebra₂ p O).val).map_det M
    refine (e _).symm.trans ((mul_eq_zero.1 (vr p Y S O hh x fr ch _ l 0 _ hl one_pos (w0 _ (mul_mem (sub_mem ((wa p Y S O hh x fr ch).1 (x i₀)) (one_mem _)) M.det.2))
      (fun u a => a.2 l wv wv.1) (fun ξ t a => ?_) _ z _ (ow z o).1 (kΨ z o))).resolve_left (d0 z o))
    by_cases b : ξ.1 (x i₀) = 1
    · exact mul_eq_zero_of_left (sub_eq_zero.2 b) _
    · exact mul_eq_zero_of_right _ ((e ξ).trans (mx ⟨ξ, t, a, b⟩ u J))
  · refine (((((k2_nr.1 n0).and (k2_nr.1 n1)).and (k2_nr.1 wv.2)).and (k2_nr.1 (k2_root X μ))).and (eventually_all.2 fun i => k2_nr.1 (n2 (V i)))).mono ?_
    rintro s ⟨⟨⟨⟨st, κ, G, a⟩, b⟩, c⟩, d⟩
    have b : ∀ u ∈ O, l (κ u) = cyclotomicScalar (X.res s) * X.res s • l u := fun u o => by rw [b κ G u o, pow_one]; rfl
    have kO := ch κ G.1
    have key : ∀ z, ‖z‖ < (p : ℝ)⁻¹ → ∀ u, (Ψ z).1 (κ u) = X.res s • (Ψ ((X.res s)⁻¹ • (cyclotomicScalar (X.res s) * z))).1 u := fun z o u => by
      by_cases v : u ∈ O
      · rw [hΨ z o _ ((kO u).2 v), hΨ _ ((norm_inv_smul_cyclotomicScalar_mul _ z).symm ▸ o) u v, k2_m, k2_exp, b u v, c _ (tζ u v), ← mul_inv_cancel_left u (κ u), (ζ.2.1.2.2.2 _ v _ (NO (a u))).1, ζN _ (a u), mul_one]
      · rw [(Ψ _).2.2 _ v, (Ψ _).2.2 _ (mt (kO u).1 v)]; exact (map_zero (galoisExtendCompletion _)).symm
    have gr : ∀ f, seriesGaloisRingEquiv (X.res s) f ∈ ExponentialSumRing (l '' O) ↔ f ∈ ExponentialSumRing (l '' O) := fun f => k2_rr' _ (by
      rintro _ ⟨u, v, rfl⟩
      exact ⟨_, (kO u).2 v, b u v⟩) (by
      rintro _ ⟨u, v, rfl⟩
      have w : κ.symm u ∈ O := (kO _).1 ((κ.apply_symm_apply u).symm ▸ v)
      exact ⟨_, ⟨_, w, rfl⟩, by rw [← b _ w, κ.apply_symm_apply]⟩)
    refine ⟨⟨gr, fun j => ⟨rx _ ⟨_, qO _ _, rfl⟩, right_ne_zero_of_mul_eq_one (he _)⟩⟩, ?_⟩
    rintro _ ⟨β, m, u, rfl⟩
    let u' : weightOneKernelSet A O := ⟨_, y0_st A ch G u.2⟩
    refine ⟨C (cyclotomicScalar (X.res s)) * π₁ P.det, mul_mem (by simpa [expSeries_zero₃] using exp_mul_C_mem_exponentialRing (L := l '' O) L.zero_mem (cyclotomicScalar (X.res s))) P.det.2.2,
      mul_ne_zero ((map_ne_zero_iff _ C_injective).2 (cyclotomicScalar_ne_zero _)) D0, _, ⟨_, (gr _).2 (mul_mem m P.det.2.2), u', rfl⟩, fun j => ?_⟩
    have nq : ∀ j, ‖-l (q s (ι j))‖ ≤ 1 := fun j => (norm_neg _).trans_le (hl.2 _ (qO _ _))
    have w := y0_alg ((seriesGaloisRingEquiv (X.res s)).toRingHom.comp π₁) P (f u) (fun j => π₁ ((f u' ᵥ* P.adjugate) j) * ex (-l (q s (ι j)))) (C (cyclotomicScalar (X.res s)) * π₁ P.det) (fun k =>
      (seriesOnDisc_fst_eq (mul_mem (mul_mem (C_mem_seriesOnDisc (cyclotomicScalar (X.res s))) P.det.2.1) (galoisSeries_mem_seriesOnDisc (X.res s) (F3 u k)))
        (sum_mem (t := Finset.univ) fun j _ => mul_mem (mul_mem ((f u' ᵥ* P.adjugate) j).2.1 (exp_mem_seriesOnDisc (nq j))) (galoisSeries_mem_seriesOnDisc (X.res s) (R3 (ι j) k))) fun z o => ?_).trans Prod.fst_sum) j
    · change seriesGaloisRingEquiv _ (β * π₁ P.det) * π₁ _ = _ * seriesGaloisRingEquiv _ (β * π₁ _)
      change _ * seriesGaloisRingEquiv _ (π₁ _) = _ * seriesGaloisRingEquiv _ (π₁ _) at w
      rw [map_mul, map_mul]
      linear_combination (-seriesGaloisRingEquiv (X.res s) β * ex (l (q s (ι j)))) * w - seriesGaloisRingEquiv (X.res s) β * seriesGaloisRingEquiv (X.res s) (π₁ P.det) * π₁ ((f u' ᵥ* P.adjugate) j) * he (l (q s (ι j)))
    have a1 := U.k (Ψ ((X.res s)⁻¹ • (cyclotomicScalar (X.res s) * z))).2.1 i₀ (η k)
    have a2 := d1_mono (ψ' := (Ψ z).1) le_rfl (dp_comp ch (dp_sym G.1) (cocycle_galoisExtendCompletion a1 (X.res s))) fun u _ => (congrArg _ (κ.apply_symm_apply u).symm).trans (key z o _)
    have a3 := pt z o u' _ a2
    rw [Function.comp_apply, κ.symm_apply_apply] at a3
    rw [Prod.snd_sum, Finset.sum_apply]
    refine (mul_assoc _ _ _).trans ((congrArg (cyclotomicScalar (X.res s) * ·) a3).trans ((Finset.mul_sum _ _ _).trans (Finset.sum_congr rfl fun j _ => ?_)))
    obtain ⟨g, v, v'⟩ := d (ι j)
    have g' : g ∈ A.LayerAutomorphismSet O := ⟨v.1, NO v.2⟩
    have a4 := form_galois_equivariant_cyclotomicScalar A hp fr.1 G st (V (ι j)) g' v' a1 a2 (fun u _ => ⟨key z o u, by rw [Function.comp_apply, κ.symm_apply_apply]; rfl⟩) (bz z o _)
    rw [hΨ z o _ g'.2, ζN _ v.2, one_mul, hq s _ g g' v'] at a4
    have a5 : NormedSpace.exp (z * -l (q s (ι j))) * NormedSpace.exp (z * l (q s (ι j))) = 1 :=
      ((mul_mem (exp_mem_seriesOnDisc (nq j)) (exp_mem_seriesOnDisc (hl.2 _ (qO s (ι j))))).2 z o).symm.trans ((congrArg (sv · z) (he _)).trans (mp_one z))
    refine Eq.trans ?_ (congrArg (((f u' ᵥ* P.adjugate) j).1.2 z * NormedSpace.exp (z * -l (q s (ι j))) * ·) a4)
    generalize A.bz _ _ (V (ι j)) = t
    linear_combination (-(cyclotomicScalar (X.res s) * ((f u' ᵥ* P.adjugate) j).1.2 z * t)) * a5
  · obtain ⟨c, o, e⟩ := k2_ind l1 hp (V (ι j)).2.1 L ((O.isClosed_of_isOpen fr.1).isCompact.image_of_continuousOn hl.1.2.1) mf mh f0 h0
      (fun s => l (q s (ι j)) + -l (q s (ι j₀))) (k2_nr.2 (ev.mono fun s y => by
        have y : ex (l (q s (ι j₀))) * ga (X.res s) g * h = ex (l (q s (ι j))) * g * ga (X.res s) h := y
        simp only [expSeries_add₂]
        linear_combination ex (-l (q s (ι j₀))) * y - ga (X.res s) g * h * he (l (q s (ι j₀)))))
    refine (lf.key (ι ∘ ![j, j₀, j₀, j₀]) c o (k2_nr.2 ((k2_nr.1 e).mono fun s y g v => ?_))).elim (fun a => iι a.1) fun a => iι a.1
    rw [hq s _ _ (v 0).1 (v 0).2, hq s _ _ (v 1).1 (v 1).2, hq s _ _ (v 2).1 (v 2).2, hq s _ _ (v 3).1 (v 3).2, ← y, ← sub_eq_add_neg]
    exact sub_add_cancel _ _
end ProPGrothendieck.HyperbolicCurves
