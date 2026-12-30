import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.ProperCurves.TraceInvariance
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.DiscBounds.TateWeightVectors
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.ZerosLemma.Main

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open Filter Topology NormedSpace ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.SurfaceActionWeightCriterion AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
open scoped Matrix
theorem p4_fin {p : ℕ} [Fact p.Prime] {σ : padicAbsGaloisGroup p} {β₁ β₂ β₃ β₄ D₁ D₂ D₃ D₄ : ℂ_[p]} {d d' m m' : ℕ} (n₁ : β₁ ≠ 0) (n₂ : β₂ ≠ 0) (n₃ : β₃ ≠ 0) (n₄ : β₄ ≠ 0) (e₁ : σ • β₁ * D₁ = e1χ σ ^ m * β₁)
    (e₂ : σ • β₂ * D₂ = e1χ σ ^ 0 * β₂) (e₃ : σ • β₃ * D₃ = e1χ σ ^ m * β₃) (e₄ : σ • β₄ * D₄ = e1χ σ ^ m' * β₄) (e : D₄ ^ d * D₁ ^ d' = D₂ ^ d * D₃ ^ d') :
    σ • (β₄ ^ d * β₁ ^ d' / (β₂ ^ d * β₃ ^ d')) = e1χ σ ^ ((m' * d : ℕ) : ℤ) * (β₄ ^ d * β₁ ^ d' / (β₂ ^ d * β₃ ^ d')) := by
  have c := cyclotomicCharacter_ne_zero σ
  have q : ∀ {β D : ℂ_[p]} {m : ℕ}, β ≠ 0 → σ • β * D = e1χ σ ^ m * β → D ≠ 0 ∧ σ • β = e1χ σ ^ m * β / D := fun n e =>
    have := right_ne_zero_of_mul (e ▸ mul_ne_zero (pow_ne_zero _ c) n); ⟨this, eq_div_of_mul_eq this e⟩
  obtain ⟨⟨a₁, b₁⟩, ⟨a₂, b₂⟩, ⟨a₃, b₃⟩, a₄, b₄⟩ := And.intro (q n₁ e₁) (And.intro (q n₂ e₂) (And.intro (q n₃ e₃) (q n₄ e₄)))
  simp only [padicAbsGalois_smul_def, map_div₀, map_mul, map_pow] at b₁ b₂ b₃ b₄ ⊢
  rw [b₁, b₂, b₃, b₄, zpow_natCast, pow_mul]
  simp only [div_pow, mul_pow, pow_zero, one_pow, div_mul_div_comm, e]
  field_simp
theorem p4_of (hB : ProPGrothendieck.HyperbolicCurves.CharacterDiscOfFreeGroup ∧ ProPGrothendieck.HyperbolicCurves.ProperRingLawsAndGerms ∧ ProPGrothendieck.HyperbolicCurves.ProperSmallGrowthVanishing ∧ ProPGrothendieck.HyperbolicCurves.AnalyticAlgebraDomainProperties ∧ ProPGrothendieck.HyperbolicCurves.TT ∧ ProPGrothendieck.HyperbolicCurves.SL ∧ ProPGrothendieck.HyperbolicCurves.GaloisActionAndLayers ∧ ProPGrothendieck.HyperbolicCurves.WeightsZeroAndOne₂) (cq : ProPGrothendieck.HyperbolicCurves.KernelValuesFinrank) (p1 : ProPGrothendieck.HyperbolicCurves.P1) (p2 : ProPGrothendieck.HyperbolicCurves.P2) (p3 : ProPGrothendieck.HyperbolicCurves.P3) : ProPGrothendieck.HyperbolicCurves.P4 := by
  obtain ⟨qe, -, -, -, tt, -, ga, we⟩ := hB
  intro p _ Y S O h x sy cO X A tg nc ky bad
  have hp := Y.odd
  obtain ⟨S2, f2, a2, b2⟩ := p2 p Y S O h x sy cO X A tg nc bad
  obtain ⟨S3, f3, h3⟩ := p3 p Y S O h x sy cO X A tg nc ky bad
  obtain ⟨⟨-, uq, nr, -⟩⟩ : Nonempty _ := ⟨ga p X hp Y.Q A tg⟩
  obtain ⟨q1, -, q3⟩ := qe p Y S O h x sy cO
  let 𝒦 : Subgroup (MulAut Y.Q) := ⟨⟨⟨{κ | ∃ s ∈ X.PointwiseFixingSubgroup (S2 ∪ S3), A.IsCompatibleAutomorphismPair s κ}, fun ⟨s, a, b⟩ ⟨s', a', b'⟩ => ⟨_, mul_mem a a', galoisAction_mul b b'⟩⟩, 1, one_mem _, continuous_id, fun g hg => by simpa⟩,
    fun ⟨s, a, b⟩ => ⟨_, inv_mem a, galois_action_graph_inv b⟩⟩
  have sm : ∀ κ : 𝒦, ActsTriviallyOnFrattiniQuotient p O κ.1 := fun ⟨κ, s, a, b⟩ => let ⟨_, c, e⟩ := a2 s (Fx_le_Fx_of_subset Set.subset_union_left a); uq _ _ _ c b ▸ e
  let tw : 𝒦 → CharacterSpace₂ p O → CharacterSpace₂ p O := fun n ζ => ⟨ζ.1 ∘ n.1, cocycle_comp_continuous_mulAut (sm n).1 cO ζ.2.1, fun u hu => ζ.2.2 _ (mt ((sm n).2.1 u).1 hu)⟩
  have tn : ∀ n ζ, IsNontrivialFiniteOrder ζ → IsNontrivialFiniteOrder (tw n ζ) := fun n ζ ⟨⟨j, o⟩, u, a, b⟩ => ⟨⟨j, fun u hu => o _ (((sm n).2.1 u).2 hu)⟩, n.1.symm u, ((sm n).2.1 _).1 (by simpa), by simpa [tw]⟩
  suffices H : ∀ (n : 𝒦) (ζ : CharacterSpace₂ p O), IsNontrivialFiniteOrder ζ → ∀ c, NodalCurveWithGroup.IsCharacterCocyclePair O ζ.1 c → A.bz ζ.1 c = 0 → A.bz (ζ.1 ∘ n.1) (c ∘ n.1) = 0 by
    refine ⟨_, f2.union f3, fun s hs n gn ⟨t, B, J, π, mp⟩ ⟨e1, e2, e3, e4⟩ ζ t c z => ?_⟩
    dsimp only at e1 e2 e3 e4
    subst e1 e2 e3 e4
    refine ⟨H ⟨n, s, hs, gn⟩ ζ t c z, fun k => ?_⟩
    simpa [tw, Function.comp_def] using H (⟨n, s, hs, gn⟩ : 𝒦)⁻¹ _ (tn ⟨n, s, hs, gn⟩ ζ t) _ (cocycle_comp_continuous_mulAut gn.1 cO z) k
  intro n ζ T
  have c1 := cq p Y S O h x sy cO X A tg nc _ T.1
  have c2 := cq p Y S O h x sy cO X A tg nc _ (tn n ζ T).1
  obtain ⟨-, u₁, m₁, ne₁⟩ := tn n ζ T
  have z := ζ.2.1
  have z' := (tw n ζ).2.1
  obtain ⟨δ, d1, hδ⟩ : ∃ δ < (1 : ℝ), ∀ u ∈ O, ‖ζ.1 u - 1‖ ≤ δ := by
    obtain ⟨c, a, e, k⟩ := (q3 _ (ζ.1 ∘ x - 1) z).2 (by simp [SeriesGrowthTranscendence.sy, mul_comm])
    exact ⟨_, (pi_norm_lt_iff one_pos).2 ((q1 _).2 ⟨ζ, rfl⟩), fun u hu => (congrArg norm ((((weightCriterion_sy_holds p Y O).2 h x sy).2.2.1 _ _ _ _ (e1_bd z) a rfl).2 e.symm hu)).trans_le (k u hu)⟩
  choose y hy using fun i => (q3 1 (Pi.single i 1) (d1_zero O)).2 (by simp [SeriesGrowthTranscendence.sy])
  have hK : ∀ κ : 𝒦, P4K A O ζ.1 κ ∧ ActsTriviallyOnFrattiniQuotient p O κ.1 ∧ ∀ i, P4C O κ.1 (y i) := fun κ => ⟨⟨(sm κ).1, fun c hc => ⟨differenceQuotient_converges_of_cocycle p1 S sy cO (sm κ) hc d1 hδ,
    let ⟨s, a, b⟩ := κ.2; h3 s (Fx_le_Fx_of_subset Set.subset_union_right a) _ b ζ c T hc⟩⟩, sm κ, fun i => differenceQuotient_converges_of_cocycle p1 S sy cO (sm κ) (hy i).1 one_pos (by simp)⟩
  obtain ⟨⟨j, o⟩, u₀, m₀, ne₀⟩ := T
  obtain ⟨N, ch, hN⟩ : ∃ N : OpenNormalSubgroup Y.Q, SubgroupLayerCondition N.toSubgroup ∧ ∀ u ∈ N, u ∈ O ∧ ζ.1 u = 1 := by
    obtain ⟨K, hK⟩ := d1_ker ⟨O, sy.1⟩ z o
    obtain ⟨N, le, ch⟩ := (nr K.toOpenSubgroup).2.1
    exact ⟨⟨N, ⟨fun u hu g => (ch (MulAut.conj g) (by show Continuous fun v => g * v * g⁻¹; fun_prop) u).2 hu⟩⟩, ch, fun u hu => hK u (le hu)⟩
  have mN := fun κ => ch _ (sm κ).1
  have hN' : ∀ u ∈ N, u ∈ O ∧ (tw n ζ).1 u = 1 := fun u hu => ⟨(hN u hu).1, (hN _ ((mN n u).2 hu)).2⟩
  obtain ⟨I, _, e, w, W, ind, sp, bz⟩ := exists_weighted_cocycle_basis_form_kernel A co_holds zeros_lemma_holds we hp tg N
  have zn : ∀ c, NodalCurveWithGroup.IsCharacterCocyclePair O ζ.1 c → NodalCurveWithGroup.IsCharacterCocyclePair N.toSubgroup 1 c := fun c y => d1_mono (fun u hu => (hN u hu).1) y fun u hu => (hN u hu).2.symm
  have zn' : ∀ c, NodalCurveWithGroup.IsCharacterCocyclePair O ζ.1 c → NodalCurveWithGroup.IsCharacterCocyclePair N.toSubgroup 1 (c ∘ n.1) := fun c y => cocycle_comp_continuous_mulAut (sm n).1 ch (zn c y)
  obtain ⟨d, b, B⟩ := p4_B z ind fun c hc => sp c (zn c hc)
  have B' : P4B O N (tw n ζ).1 fun j => b j ∘ n.1 := ⟨fun j => cocycle_comp_continuous_mulAut (sm n).1 cO (B.1 j), independent_comp_of_preserves_subgroup B.2.1 (mN n), fun c hc => by
    obtain ⟨v, hv⟩ := B.2.2 (c ∘ n⁻¹.1) (by simpa [tw, Function.comp_def] using cocycle_comp_continuous_mulAut (sm n⁻¹).1 cO hc)
    exact ⟨v, fun u hu => by simpa using hv _ ((mN n u).2 hu)⟩⟩
  obtain ⟨κ, hκ⟩ : ∃ κ : X.Au → 𝒦, ∀ U : OpenSubgroup Y.Q, ∀ᶠ s in nearOneFilter₂ X, A.IsCompatibleAutomorphismPair s (κ s) ∧ ∀ u, u⁻¹ * (κ s).1 u ∈ U := by
    have : ∀ᶠ s in nearOneFilter₂ X, ∃ κ : 𝒦, A.IsCompatibleAutomorphismPair s κ := ⟨_, f2.union f3, fun s a => let ⟨κ, c, _⟩ := a2 s (Fx_le_Fx_of_subset Set.subset_union_left a); ⟨⟨κ, s, a, c⟩, c⟩⟩
    obtain ⟨κ, k⟩ := Filter.skolem.1 this
    exact ⟨κ, fun U => (k.and (nr U).1).mono fun s ⟨a, _, c, e⟩ => ⟨a, uq _ _ _ c a ▸ e⟩⟩
  have wt : ∀ᶠ s in nearOneFilter₂ X, ∀ u ∈ N.toSubgroup, (κ s).1 u ∈ N.toSubgroup ∧ ∀ i, e i ((κ s).1 u) = e1χ (X.res s) ^ w i * X.res s • e i u := by
    filter_upwards [hκ ⊤, (eventually_all (l := nearOneFilter₂ X)).2 fun i => (W i).2.2] with s a wt u hu using ⟨(mN _ u).2 hu, fun i => wt i _ a.1 u hu⟩
  have G : ∀ {r : ℕ} (g : Fin r → Y.Q → ℂ_[p]), (∀ j, NodalCurveWithGroup.IsCharacterCocyclePair N.toSubgroup 1 (g j)) → ∃ V : Submodule ℂ_[p] (Fin r → ℂ_[p]), (∀ v, v ∈ V ↔ A.bz 1 (fun u => ∑ j, v j * g j u) = 0) ∧
      (P4I N.toSubgroup g → (∀ᶠ s in nearOneFilter₂ X, (∃ R, P4R N.toSubgroup g (fun j => X.res s • g j) R) ∧ ∃ M, P4R N.toSubgroup g (fun j => g j ∘ (κ s).1) M) → ∃ (β : ℂ_[p]) (m : ℕ), β ≠ 0 ∧
        Module.finrank ℂ_[p] V + m = r ∧ ∀ᶠ s in nearOneFilter₂ X, ∀ M, P4R N.toSubgroup g (fun j => g j ∘ (κ s).1) M → X.res s • β * M.det = e1χ (X.res s) ^ m * β) := fun g zg => by
    obtain ⟨a, r⟩ := exists_relationMatrix_of_forall_eq_sum fun j => sp _ (zg j)
    refine ⟨(Submodule.pi {i | w i = 1} fun _ => ⊥).comap a.vecMulLinear, fun v => ?_, fun i k => p4_wt tt hp A.mp.rc.1 (fun i => (W i).1) ind i r (wt.and (k.mono fun _ a => a.1))
      (k.mono fun _ a => a.2) _ fun _ => Iff.rfl⟩
    rw [p4_gm A (O := N.toSubgroup) (ψ := 1) (fun u hu => ⟨hu, rfl⟩) (e1_sum (d1_zero _) zg v) fun u hu => (congrArg (v ⬝ᵥ ·) (r u hu)).trans (Matrix.dotProduct_mulVec _ _ _)]
    exact (bz _).symm
  obtain ⟨W₁, w1, g1⟩ := G b fun j => zn _ (B.1 j)
  obtain ⟨W₃, w3, g3⟩ := G _ fun j => zn' _ (B.1 j)
  obtain ⟨f, F⟩ := p4_F z hN B w1
  obtain ⟨W₂, w2, g2⟩ := G f fun j => zn _ (F.1 j).1
  obtain ⟨W₄, w4, g4⟩ := G _ fun j => zn' _ (F.1 j).1
  obtain ⟨L, L', hL, iv⟩ := p4_inv z hN B w1 ch F sy cO o (fun i => by simpa [Pi.norm_single] using hy i) hK fun θ k => b2 _ (fun κ m => by
    classical
    obtain ⟨⟨_, s, a, c⟩, -, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support m)
    exact ⟨s, Fx_le_Fx_of_subset Set.subset_union_left a, c⟩) k ζ
  have net := fun (k : X.Au → 𝒦) (hk : ∀ U : OpenSubgroup Y.Q, ∀ᶠ s in nearOneFilter₂ X, ∀ u, u⁻¹ * (k s).1 u ∈ U) => p4_net z hN B w1 ch F (k := fun s => (k s).1) (L := fun s => L (k s)) (L' := fun s => L' (k s))
    ((hk N.toOpenSubgroup).mono fun s a => ⟨(hK _).1, e1_k z (sm _).1 a hN, hL _⟩) fun c hc u hu => (hc.2.1.continuousAt (sy.1.mem_nhds hu)).tendsto.comp fun U hU => by
      obtain ⟨V, hV, o, m⟩ := mem_nhds_iff.1 hU
      obtain ⟨K, hK⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one (o.preimage (continuous_const_mul u)) (by simpa using m)
      exact (hk K.toOpenSubgroup).mono fun s a => hV (by simpa using hK (a u))
  have n1 := net κ fun U => (hκ U).mono fun _ a => a.2
  have n2 := net (fun s => n * κ s * n⁻¹) fun U => (hκ (U.comap n.1.toMonoidHom (sm n).1)).mono fun s a u => by simpa using a.2 (n.1.symm u)
  have tr : ∀ {r : ℕ} {g : Fin r → Y.Q → ℂ_[p]} {s M}, P4R N.toSubgroup g (fun j => g j ∘ (n * κ s * n⁻¹).1) M → P4R N.toSubgroup (fun j => g j ∘ n.1) (fun j => (g j ∘ n.1) ∘ (κ s).1) M :=
    fun r u hu => by simpa using r _ ((mN n u).2 hu)
  have gl : ∀ᶠ s in nearOneFilter₂ X, (∃ R, P4R N.toSubgroup b (fun j => X.res s • b j) R) ∧ ∃ R, P4R N.toSubgroup f (fun j => X.res s • f j) R := by
    filter_upwards [e1_root j, wt, n1, hκ N.toOpenSubgroup] with s fx wt k a
    have fi : ∀ u ∈ O, ζ.1 u = X.res s • ζ.1 u := fun u hu => (fx _ (o u hu)).symm
    refine ⟨exists_relationMatrix_of_forall_eq_sum fun j => B.2.2 _ (e1_gal _ (B.1 j) fi), exists_relationMatrix_of_forall_eq_sum fun j => F.2.2 _ (e1_gal _ (F.1 j).1 fi) ?_⟩
    have zc := e1_comp (e1_gal _ (F.1 j).1 fi) (e1_k z (sm (κ s)⁻¹).1 (N := N.toSubgroup) (fun u => by simpa using inv_mem (a.2 ((κ s).1.symm u))) hN)
    obtain ⟨v, hv⟩ := sp _ (zn _ (F.1 j).1)
    have v0 := (bz v).1 ((p4_gm A hN (F.1 j).1 hv).symm.trans (F.1 j).2)
    have := k.1 _ zc ((p4_gm A hN zc fun u hu => ?_).trans ((bz (X.res s • v)).2 fun i hi => (congrArg (galoisExtendCompletion _) (v0 i hi)).trans (map_zero _)))
    · change A.bz _ (fun x => X.res s • f j x) = 0
      simpa [Function.comp_def] using this
    have m := (mN (κ s)⁻¹ u).2 hu
    refine (congrArg (galoisExtendCompletion (X.res s)) (hv _ m)).trans ?_
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have := (wt _ m).2 i
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 (W i).1 with k | k
    · rw [map_mul]
      exact congrArg _ (by simpa [k, padicAbsGalois_smul_def] using this.symm)
    · simp [v0 i k, padicAbsGalois_smul_def]
  obtain ⟨β₁, m1, b1, r1, e1⟩ := g1 B.2.1 ((gl.and n1).mono fun s a => ⟨a.1.1, a.2.2.1.imp fun _ a => a.1⟩)
  obtain ⟨β₂, m2, b2, r2, e2⟩ := g2 F.2.1 ((gl.and n1).mono fun s a => ⟨a.1.2, a.2.2.2.imp fun _ a => a.1⟩)
  obtain ⟨β₃, m3, b3, r3, e3⟩ := g3 B'.2.1 ((gl.and n2).mono fun s a => ⟨a.1.1.imp fun _ r u hu => r _ ((mN n u).2 hu), a.2.2.1.imp fun _ a => tr a.1⟩)
  obtain ⟨β₄, m4, b4, r4, e4⟩ := g4 (independent_comp_of_preserves_subgroup F.2.1 (mN n)) ((gl.and n2).mono fun s a => ⟨a.1.2.imp fun _ r u hu => r _ ((mN n u).2 hu), a.2.2.2.imp fun _ a => tr a.1⟩)
  obtain rfl : m3 = m1 := by
    have := p4_dim A sy z hN m₀ ne₀ B _ w1
    have := p4_dim A sy z' hN' m₁ ne₁ B' _ w3
    omega
  obtain rfl : m2 = 0 := by
    rw [show W₂ = ⊤ from eq_top_iff.2 fun v _ => (w2 v).2 (by
      rw [form_of_linear_combination_cocycles A co_holds hp N.toOpenSubgroup fun j => zn _ (F.1 j).1]
      exact Finset.sum_eq_zero fun j _ => by rw [← p4_gm A hN (F.1 j).1 fun _ _ => rfl, (F.1 j).2, smul_zero]), finrank_top, Module.finrank_fin_fun] at r2
    omega
  obtain ⟨U, hU⟩ := e1_U hp A.mp.rc.1 (n1.and (n2.and (e1.and (e2.and (e3.and e4)))))
  have : m4 * d = 0 := by
    by_contra k
    refine div_ne_zero (mul_ne_zero (pow_ne_zero d b4) (pow_ne_zero (Module.finrank ℂ_[p] W₁) b1)) (mul_ne_zero (pow_ne_zero d b2) (pow_ne_zero (Module.finrank ℂ_[p] W₁) b3)) ((tt p U _ hp).1 _ (fun σ hσ => ?_) (Nat.cast_ne_zero.2 k))
    obtain ⟨s, ⟨⟨-, ⟨M₁, s1, t1, u1⟩, M₂, s2, t2, u2⟩, ⟨-, ⟨M₃, s3, t3, u3⟩, M₄, s4, t4, u4⟩, e1, e2, e3, e4⟩, rfl⟩ := hU σ hσ
    refine p4_fin b1 b2 b3 b4 (e1 _ s1) (e2 _ s2) (e3 _ (tr s3)) (e4 _ (tr s4)) ?_
    have P := fun {y : ℂ_[p]} => norm_nsmul_le_and_exp_nsmul (y := y) hp (by simp)
    rw [← u1, ← u2, ← u3, ← u4, ← (P t1 _).2, ← (P t2 _).2, ← (P t3 _).2, ← (P t4 _).2, ← (e1_add hp (P t4 _).1 (P t1 _).1).2, ← (e1_add hp (P t2 _).1 (P t3 _).1).2, iv]
  have t4 : W₄ = ⊤ := Submodule.eq_top_of_finrank_eq (by
    rw [Module.finrank_fin_fun]
    rcases mul_eq_zero.1 this with k | k <;> omega)
  intro c hc c0
  obtain ⟨v, hv⟩ := F.2.2 c hc c0
  exact (p4_gm A hN' (cocycle_comp_continuous_mulAut (sm n).1 cO hc) fun u hu => hv _ ((mN n u).2 hu)).trans ((w4 v).1 (t4 ▸ trivial))
end ProPGrothendieck.HyperbolicCurves
