import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.Reductions.KoszulCocycle
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.HomTheorem.Statement

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open Filter MvPolynomial ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.SurfaceActionLimitTower ProPGrothendieck.SurfaceActionLimitTower.J ProPGrothendieck.SurfaceActionLimitTower.GeometricIsomorphismCriterion
open scoped Pointwise Matrix Classical
section
variable {k K Ω : Type} [Field k] [IsAlgClosed k] [Field K] [Field Ω] [Algebra k K] [Algebra k Ω] {h : ℕ}
theorem p5_sc {ω : Fin h → K} (li : LinearIndependent k ω) (o : Fin h) {L : IntermediateField k K} (hL : L = IntermediateField.adjoin k {z | ∃ i j, z = ω i / ω j}) {m : ℕ}
    (hm : ∀ η : L →ₐ[k] L, ∀ z, η^[m] z = z) (g : Fin h → Ω) (n : Matrix (Fin h) (Fin h) k) (θ θ' : L →ₐ[k] Ω)
    (e : ∀ (a b : Fin h → k) (z : L), z.1 = (∑ i, a i • ω i) / ∑ i, b i • ω i → θ z = (∑ i, a i • g i) / ∑ i, b i • g i)
    (e' : ∀ (a b : Fin h → k) (z : L), z.1 = (∑ i, a i • ω i) / ∑ i, b i • ω i → θ' z = (∑ i, (n *ᵥ a) i • g i) / ∑ i, (n *ᵥ b) i • g i) : n ^ m = (n ^ m) o o • 1 := by
  let W := Fintype.linearCombination k ω
  have w : ∀ a, ∑ i, a i • ω i = W a := fun _ => rfl
  have wi : Function.Injective W := li.fintypeLinearCombination_injective
  have ws : ∀ i, W (Pi.single i 1) = ω i := fun i => by simp [W]
  simp only [w] at e e'
  have mem : ∀ a b, W a / W b ∈ L := fun a b => by
    have : ∀ a, W a / ω o ∈ L := fun a => by
      rw [← w, Finset.sum_div]
      exact sum_mem fun i _ => by rw [smul_div_assoc]; exact L.smul_mem (hL ▸ IntermediateField.subset_adjoin _ _ ⟨i, o, rfl⟩)
    rw [← div_div_div_cancel_right₀ (li.ne_zero o)]
    exact div_mem (this a) (this b)
  have t : ∀ a b, θ' ⟨_, mem a b⟩ = θ ⟨_, mem (n *ᵥ a) (n *ᵥ b)⟩ := fun a b => (e' a b _ rfl).trans (e _ _ _ rfl).symm
  obtain ⟨η, hη⟩ := exists_algHom_lift_of_forall_mem_range θ θ' fun z => by
    have : L ≤ (θ.fieldRange.comap θ').map L.val := hL.le.trans (IntermediateField.adjoin_le_iff.2 (by
      rintro _ ⟨i, j, rfl⟩
      exact ⟨⟨_, mem (Pi.single i 1) (Pi.single j 1)⟩, ⟨_, (t _ _).symm⟩, by simp [ws]⟩))
    obtain ⟨y, a, b⟩ := this z.2
    obtain rfl : y = z := Subtype.ext b
    exact a
  have it : ∀ j a b, η^[j] ⟨_, mem a b⟩ = ⟨_, mem (n ^ j *ᵥ a) (n ^ j *ᵥ b)⟩ := fun j a b => by
    induction j with
    | zero => simp
    | succ j ih => rw [Function.iterate_succ_apply', ih, pow_succ']; simp only [← Matrix.mulVec_mulVec]; exact θ.injective ((hη _).trans (t _ _))
  have q : ∀ a b, W (n ^ m *ᵥ a) / W (n ^ m *ᵥ b) = W a / W b := fun a b => congrArg Subtype.val ((it m a b).symm.trans (hm η _))
  generalize n ^ m = n at q
  have : Nonempty (Fin h) := ⟨o⟩
  obtain ⟨c, hc⟩ := Module.End.exists_eigenvalue (Matrix.toLin' n)
  obtain ⟨b, hb⟩ := hc.exists_hasEigenvector
  have b0 : W b ≠ 0 := fun z => hb.2 (wi (z.trans (map_zero W).symm))
  have b1 : W (n *ᵥ b) ≠ 0 := fun z => by simpa [z, b0] using q b b
  have : n = c • 1 := Matrix.toLin'.injective (LinearMap.ext fun a => wi (by
    have := q a b
    rw [div_eq_iff b1, show n *ᵥ b = c • b from hb.apply_eq_smul, map_smul, mul_smul_comm, div_mul_cancel₀ _ b0] at this
    simpa using this))
  simp [this]
end
variable {p : ℕ} [Fact p.Prime] {X : ClosedCurveField p} {Y : ClosedProPSurfaceGroup p}
theorem exists_field_inducesGroupMap_refl {A : Cu X Y.Q} (tg : A.IsProPGroupOfCurve₂) (nc : ∀ V, ¬ A.IsCuspPlace V) : ∃ (M : IntermediateField (Qb p) X.Ω) (k : ProPGrothendieck.Ge M →* Y.Q), IsCompleteCurveProPGroup p k ∧ InducesGroupMap A.J A.π .refl k := by
  obtain ⟨M, C, k, ⟨⟨c1, c2, c3, c4, -⟩, g2, g3, g4⟩, hJ, hI⟩ := tg
  refine ⟨M, k, ⟨⟨c1, c2, c3, c4, Set.finite_empty⟩, g2, g3, g4.trans (congrArg sInf (Set.ext fun U => ⟨fun u => ⟨u.1, u.2.1, u.2.2.1, fun V v _ s hs => ?_⟩,
    fun u => ⟨u.1, u.2.1, u.2.2.1, fun V v _ => u.2.2.2 V v (Set.notMem_empty _)⟩⟩))⟩, hI⟩
  refine Subgroup.mem_sInf.1 (g4.le (by_contra fun n => ?_)) U u
  have m : (s.1.restrictScalars (Qb p)).restrictScalars ℚ_[p] ∈ A.J := hJ ▸ mem_pointwiseFixer_iff.2 fun z hz => s.1.commutes ⟨z, hz⟩
  obtain ⟨w, w1, w2⟩ := hI _ m
  obtain rfl : s = w := Subtype.ext (AlgEquiv.ext w1)
  exact nc V ⟨Pl_Qb_iff_Pl_padic.1 v, _, m, smul_valuationSubring_eq_iff₂.2 fun z => ((inertia_iff_decomposition (Pl_Qb_iff_Pl_padic.1 v) s.1).1 hs z).symm, w2 ▸ n⟩
variable [Algebra SeriesGrowthTranscendence.Ab ℂ_[p]]
theorem p5_st {A : Cu X Y.Q} (tg : A.IsProPGroupOfCurve₂) (nc : ∀ V, ¬ A.IsCuspPlace V) : ∃ S : NodalCurveWithGroup p Y.Q Y.g, S.k = 0 ∧ ∀ (O : OpenSubgroup Y.Q) n (x : Ix n → _), Y.IsSurfaceSystemOf O.toSubgroup x →
    Dim p (S.CocycleValueSpan O.toSubgroup x) ∧ ∀ l, NodalCurveWithGroup.IsCharacterCocyclePair O.toSubgroup 1 l → (l ∘ x ∈ S.CocycleValueSpan O.toSubgroup x 1 ↔ A.bz 1 l = 0) := by
  obtain ⟨M, k, G, I⟩ := exists_field_inducesGroupMap_refl tg nc
  obtain ⟨S, i, k0, i1, i2⟩ := curveRestriction_T0 p Y X M k G
  obtain ⟨Z, B, π, fB, ex, cf, -, h1, h2, h3⟩ := placeModelReduction_holds₂ p Y X M k G
  have w := weightCriterion_cw_holds p Y Z ⊤ (lo_top_of_ex ex) cf
  have nr : Z.HoldsNearOne ⊤ Z.H2 := ⟨⊤, fun e he _ => w.2.2 e he⟩
  have F := fun O n (x : Ix n → _) sy => weightCriterion_fl_of_ht_fb_hf padicSimpson_ht fb_holds₃ fieldNaturality_holds p Y Z ⊤ (lo_top_of_ex ex) O n x S sy w.1 nr (ar_top_of_compatible fB h1 h2 h3 S i k0 i1 i2)
  refine ⟨S, k0, fun O n x sy => ⟨(F _ n x sy).2, fun l z => Iff.trans ?_ (fz_of co_holds f1_holds (f3_of f1_holds f2_holds) p X Y.odd _ _ _ Y.Q _ A.mp X M ∅ k .refl G I O l z)⟩⟩
  rw [(F _ n x sy).1 0 1 (by simp [PrimePowerTorsionTuples]), (weightCriterion_dw_holds p Y Z ⊤ (lo_top_of_ex ex) _ n x sy w.1 nr).2.2 l z, wk_zero_eq_comap_fz fB h1 h2 h3 G.2.2.1 O]
  rfl
theorem points_on_curve_equation_of_vanishing {t B J π} (mp : IsUnramifiedContinuousMap X t B J π) {S : NodalCurveWithGroup p Y.Q Y.g} {G : Type} [Group G] [Fintype G] {h} {r : Y.Q →* G} {x : Ix h → Y.Q} {F} (α : Fin 3 → _) (ly : IsDeepLayerWithGenerators p Y.g r x) (dim : Dim p (S.CocycleValueSpan r.ker x))
    (cs : IsPulledBackChowForm S r x F) (kp : ∀ m, ∀ ζ ∈ PrimePowerTorsionTuples p m, ζ ≠ 1 → S.CocycleValueSpan r.ker x ζ ≤ CocycleValueSpan₂ X t B π r.ker x ζ) (li : LinearIndependent ℂ_[p] fun i => CocycleForm X t B π 1 (NodalCurveWithGroup.hm r.ker x (α i))) :
    InfinitelyManyParameterValues X t B fun V => ∀ a b, CocycleForm X t B π 1 (NodalCurveWithGroup.hm r.ker x a) V = 0 → CocycleForm X t B π 1 (NodalCurveWithGroup.hm r.ker x b) V = 0 → NodalCurveReduction.e2 F a b = 0 := by
  obtain ⟨D, _, _, _, _, e, Ψ, s, c', N, e1, sat, lm, e2, vn⟩ := targetOverLimitField_holds p Y.Q G Y.g h r x Y.pro ly S F dim cs
  have hx : Y.IsSurfaceSystemOf r.ker x := ⟨ly.2.1, ly.2.2.1⟩
  obtain ⟨O, eO⟩ : ∃ O : OpenNormalSubgroup Y.Q, r.ker = O.toSubgroup := ⟨⟨⟨r.ker, ly.2.1⟩, inferInstance⟩, rfl⟩
  rw [eO] at hx li e2 kp ⊢
  obtain ⟨J', hJ, -, m'⟩ := (co_holds p X Y.odd t B J Y.Q π mp O.toOpenSubgroup).1
  replace m' : IsUnramifiedContinuousMap X t B J' π := m' Y.Q id continuousOn_id fun _ _ _ _ => rfl
  have j' : ∀ s ∈ J', π s ∈ O := fun s o => ((hJ s).1 o).2
  obtain ⟨n, g, A, b⟩ := existsFormMatrix_reduction co_holds p X t B J' Y S π m' O h x hx j'
  obtain ⟨d, hd⟩ := exists_derivation_parameter_eq_one ev_holds₂ Y.odd mp.rc.1
  obtain ⟨c, hc⟩ := affineModelOfSource_of countableConstantsSpecialise_holds p X Y.odd t B h n g A d mp.rc.2.1 hd b.1 (three_le_rank_of_linearIndependent A (fun i (V : X.PP t Bᶜ) => X.ev V (g i)) α (by simpa only [← b.2.2] using li))
  obtain ⟨𝓕, f1, f2, f3⟩ := exists_homogeneous_equations_isotropy_locus _ vn
  obtain ⟨E, E1, E2⟩ := up_holds p h D Fact.out (by rw [← map_natCast e, e1, NodalCurveReduction.norm_prime_padicComplex₁₃]) ℂ_[p] e (fun ζ => if ζ = 1 then ⊤ else CocycleValueSpan₂ X t B π O.toSubgroup x ζ) Ψ s c c' N 𝓕 e1 (NodalCurveReduction.padicComplex_uncountable p) sat lm
    (fun m ζ o => (e2 ζ).trans (Submodule.span_mono (Set.image_mono (by
      split_ifs with u
      exacts [Set.subset_univ _, kp m ζ o u])))) f1 f2
  refine (hc E E1).mono ?_
  rintro _ ⟨V, ⟨z, z1, z2, z3, z4, z5⟩, rfl⟩
  have y : ∀ β, sy (c.jt z 0) β = CocycleForm X t B π 1 (NodalCurveWithGroup.hm O.toSubgroup x β) V := fun β => (z5 0 β).trans (b.2.2 β V).symm
  refine ⟨V, fun a a' ha hb => form_eq_zero_of_map_form_eq_zero (e : ℂ_[p] →+* D) z3.2.1 ((y a).trans ha) ((y a').trans hb) fun o => f3 _ o (E2 z z1 z2 z3 z4 fun β n1 n0 T => ?_), rfl⟩
  obtain ⟨k, R, w⟩ := exists_db_of_jt_eq_zero orderOfZeroOfForms_holds (rw_of co_holds (pullbackFamilyExists_of_formRules co_holds)) S m' hx j' b hd V y n1 n0 fun j o => by
    rw [← z5]
    interval_cases j
    exacts [T.2.1, T.2.2]
  refine ⟨k, R, w.gr, w.alt, w.ker, fun m ζ o i v u => ?_, w.kos, w.one⟩
  split_ifs at u with q
  · simp [q, sy, (w.one _ _).1]
  · exact w.tor m ζ o i v u
end ProPGrothendieck.HyperbolicCurves
