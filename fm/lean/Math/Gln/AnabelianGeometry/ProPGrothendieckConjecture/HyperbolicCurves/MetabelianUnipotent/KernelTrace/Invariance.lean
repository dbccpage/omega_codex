import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.MetabelianUnipotent.KernelTrace.Conjugate

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open Filter Topology NormedSpace ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.SurfaceActionWeightCriterion AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
open scoped Matrix
theorem map_mem_commonHomKernel_weight_one {p : ℕ} [Fact p.Prime] {X : ClosedCurveField p} {Y : ClosedProPSurfaceGroup p} {A : Cu X Y.Q} {s κ} (g : A.IsCompatibleAutomorphismPair s κ) {a} (m : a ∈ CommonHomKernel ⊤ {l | A.HasWeight₂ ⊤ 1 l}) : κ a ∈ CommonHomKernel ⊤ {l | A.HasWeight₂ ⊤ 1 l} := ⟨trivial, fun l ⟨z, S, f, h⟩ _ => by
  have z' : NodalCurveWithGroup.IsCharacterCocyclePair ⊤ 1 ((galoisExtendCompletion (X.res s)⁻¹ ∘ l) ∘ κ) := d1_mono le_rfl (cocycle_comp_mulAut (cocycle_galoisExtendCompletion z _) κ g.1 fun _ => .rfl) fun u _ => (map_one (galoisExtendCompletion _)).symm
  refine (map_eq_zero (galoisExtendCompletion (X.res s)⁻¹)).1 (m.2 _ ⟨z', s.symm '' S, f.image _, fun t n μ k u _ => ?_⟩ z')
  have := h (s * t * s⁻¹) (mem_pointwiseFixer_iff.2 fun x o => by simp [mem_pointwiseFixer_iff.1 n _ ⟨x, o, rfl⟩]) _ (galois_action_graph_mul (galois_action_graph_mul g k) (galois_action_graph_inv g)) (κ u) trivial
  change (X.res s)⁻¹ • l (κ (μ u)) = _ * X.res t • (X.res s)⁻¹ • l (κ u)
  rw [show κ (μ u) = (κ * μ * κ⁻¹) (κ u) by simp, this, pow_one, pow_one, k2_m, galois_smul_zC, map_mul X.χ, map_mul X.χ, map_inv, mul_inv_cancel_comm, map_mul, map_mul, map_inv]
  exact congrArg _ ((congrArg ((X.res s)⁻¹ • ·) ((mul_smul (X.res s * X.res t) _ _).trans (mul_smul (X.res s) _ _))).trans (inv_smul_smul (X.res s) _))⟩
section
variable {p : ℕ} [Fact p.Prime] {X : ClosedCurveField p} {Y : ClosedProPSurfaceGroup p} {A : Cu X Y.Q} {O : Subgroup Y.Q} {N : OpenNormalSubgroup Y.Q} {ψ : Y.Q → ℂ_[p]} {d d' h : ℕ} {b : Fin d → Y.Q → ℂ_[p]} {f : Fin d' → Y.Q → ℂ_[p]}
  {x : Ix h → Y.Q} {κ : MulAut Y.Q}
variable (z : NodalCurveWithGroup.IsCharacterCocyclePair O ψ 0) (hN : ∀ u ∈ N, u ∈ O ∧ ψ u = 1) (B : P4B O N ψ b) {W : Submodule ℂ_[p] (Fin d → ℂ_[p])} (hW : ∀ v, v ∈ W ↔ A.bz 1 (fun u => ∑ j, v j * b j u) = 0)
include z hN B hW
variable (ch : SubgroupLayerCondition N.toSubgroup)
include ch
theorem d4_inv (F : P4F A O N ψ f) (sy : Y.IsSurfaceSystemOf O x) (cO : SubgroupLayerCondition O) {j : ℕ} (o : ∀ u ∈ O, ψ u ^ p ^ j = 1)
    {𝒦 : Subgroup (MulAut Y.Q)} (hK : ∀ κ : 𝒦, P4K A O ψ κ ∧ ActsTriviallyOnFrattiniQuotient p O κ.1) {G : Type} [Group G] (a : G →* 𝒦) (sa : Function.Surjective a) {h₀ : ℕ} (V : G → Matrix (Ix h₀) (Ix h₀) ℂ_[p])
    (hT : ∀ n, ∃ T : Module.End ℂ_[p] _, (∀ κ, V (n * κ * n⁻¹) = T (V κ)) ∧ ∀ k v, (T ^ p ^ k) v = v → T v = v)
    (sc : ∀ θ : G →₀ ℂ_[p], Finsupp.linearCombination ℂ_[p] V θ = 0 → ∃ t : ℂ_[p], ∀ c, NodalCurveWithGroup.IsCharacterCocyclePair O ψ c → CharacterCochainCondition O ψ (lw ((θ.mapDomain a).mapDomain Subtype.val) c - t • c)) :
    ∃ (L : 𝒦 → Matrix _ _ ℂ_[p]) (L' : 𝒦 → Matrix _ _ ℂ_[p]), (∀ κ : 𝒦, P4R N.toSubgroup b (fun j => lg κ.1 (b j)) (L κ) ∧ P4R N.toSubgroup f (fun j => lg κ.1 (f j)) (L' κ)) ∧
      ∀ n κ : 𝒦, d • (L' (n * κ * n⁻¹)).trace + d' • (L κ).trace = d • (L' κ).trace + d' • (L (n * κ * n⁻¹)).trace := by
  have cv : ∀ (κ : 𝒦) c, NodalCurveWithGroup.IsCharacterCocyclePair O ψ c → P4C N.toSubgroup κ.1 c := fun κ c hc u hu => ((hK κ).1.2 _ hc).1 u (hN u hu).1
  have fx := fun κ => p4_fix sy cO (hK κ).1.1 z o ((hK κ).1.2 _ (e1_bd z)).1
  choose L hL using fun κ : 𝒦 => p4_ex B.2.1 (fun j => cv κ _ (B.1 j)) ((fx κ).mono fun n a => exists_relationMatrix_of_forall_eq_sum fun j => B.2.2 _ (e1_comp (B.1 j) a))
  choose L' hL' using fun κ : 𝒦 => exists_relationMatrix_of_forall_eq_sum (g := fun j => lg κ.1 (f j)) fun j => (((hK κ).1.2 _ (F.1 j).1).2 (F.1 j).2).elim (F.2.2 _)
  refine ⟨L, L', fun κ => ⟨hL κ, hL' κ⟩, fun n κ => ?_⟩
  obtain ⟨n', hn⟩ := sa n
  obtain ⟨κ, rfl⟩ := sa κ
  obtain ⟨T, t1, t2⟩ := hT n'
  obtain ⟨k, -, ⟨M1, r1, -⟩, M2, r2, -⟩ := (p4_net z hN B hW ch F (𝓕 := atTop) (k := fun k => (n ^ p ^ k).1) (L := fun k => L (n ^ p ^ k)) (L' := fun k => L' (n ^ p ^ k))
    ((fx n).mono fun k a => ⟨(hK (n ^ p ^ k)).1, by rwa [Subgroup.coe_pow], hL (n ^ p ^ k), hL' (n ^ p ^ k)⟩) fun c hc => by
      simp only [Subgroup.coe_pow]; exact p4_to ((hK n).1.2 c hc).1).exists
  have it : ∀ q κ, a ((fun κ => n' * κ * n'⁻¹)^[q] κ) = n ^ q * a κ * (n ^ q)⁻¹ := fun q κ => by
    induction q with
    | zero => simp
    | succ q ih => rw [Function.iterate_succ_apply', map_mul, map_mul, map_inv, hn, ih]; group
  have m := fun κ => ch _ (hK κ).1.1
  have := p4_ad (fun κ => n' * κ * n'⁻¹) V ((fun κ => d • (L' κ).trace - d' • (L κ).trace) ∘ a) T (q := p ^ k) (by exact_mod_cast prime_pow_ne_zero_padicComplex k)
    t1 (fun κ => by
      rw [Function.comp_apply, Function.comp_apply, it]
      generalize a κ = κ
      generalize n ^ p ^ k = ν at r1 r2
      rw [logMatrix_conj_eq B.2.1 (m κ) (m ν) (fun j => cv κ _ (B.1 j)) r1 (hL κ) (hL (ν * κ * ν⁻¹)),
        logMatrix_conj_eq F.2.1 (m κ) (m ν) (fun j => cv κ _ (F.1 j).1) r2 (hL' κ) (hL' (ν * κ * ν⁻¹)),
        Matrix.trace_conj ((Matrix.isUnit_iff_isUnit_det _).2 (p4_unit B.2.1 (m ν) r1)), Matrix.trace_conj ((Matrix.isUnit_iff_isUnit_det _).2 (p4_unit F.2.1 (m ν) r2))])
    (t2 k) (fun θ e => by
      have ha := sc θ e
      rw [← Finsupp.linearCombination_mapDomain]
      generalize θ.mapDomain a = θ at ha ⊢
      obtain ⟨a, ha⟩ := ha
      have q : ∀ {r : ℕ} {g : Fin r → Y.Q → ℂ_[p]} {G : 𝒦 → _}, P4I N.toSubgroup g → (∀ j, NodalCurveWithGroup.IsCharacterCocyclePair O ψ (g j)) → (∀ κ : 𝒦, P4R N.toSubgroup g (fun j => lg κ.1 (g j)) (G κ)) →
          ∑ κ ∈ θ.support, θ κ * (G κ).trace = a * r := fun i zg l => by
        have := congrArg Matrix.trace (relationMatrix_unique_of_independent i (relationMatrix_linearCombination_log l θ) (C' := a • 1) fun u hu => funext fun j => by
          obtain ⟨β, hβ⟩ := ha _ (zg j)
          simpa [(hN u hu).2, sub_eq_zero, Matrix.smul_mulVec] using hβ u (hN u hu).1)
        simpa [Finsupp.linearCombination_apply, Finsupp.sum, Matrix.trace_sum] using this
      simp only [Finsupp.linearCombination_apply, Finsupp.sum, smul_eq_mul, nsmul_eq_mul, mul_sub, Finset.sum_sub_distrib, mul_left_comm (θ _), ← Finset.mul_sum,
        q B.2.1 B.1 hL, q F.2.1 (fun j => (F.1 j).1) hL']
      ring) κ
  rw [Function.comp_apply, Function.comp_apply, map_mul, map_mul, map_inv, hn] at this
  linear_combination this
end
theorem d4_p4 {p : ℕ} [Fact p.Prime] {X : ClosedCurveField p} {Y Y₀ : ClosedProPSurfaceGroup p} (S : NodalCurveWithGroup p Y.Q Y.g) (S₀ : NodalCurveWithGroup p Y₀.Q Y₀.g) {O h x} (sy : Y.IsSurfaceSystemOf O (h := h) x) (cO : SubgroupLayerCondition O) {O₀ h₀ x₀} (sy₀ : Y₀.IsSurfaceSystemOf O₀ (h := h₀) x₀) (c₀ : SubgroupLayerCondition O₀)
    (A : Cu X Y.Q) (tg : A.IsProPGroupOfCurve₂) (nc : ∀ V, ¬ A.IsCuspPlace V) (A₀ : Cu X Y₀.Q) (tg₀ : A₀.IsProPGroupOfCurve₂) (ky : CurveLayerCondition A O) {D : CharacterSpace₂ p O → Prop} (hD : ∀ ζ ψ l z, D ζ → A.HasWeight₂ O 1 l → (∀ u ∈ O, ψ.1 u = ζ.1 u * exp (z * l u)) → D ψ)
    (hD' : ∀ s κ ζ ψ, A.IsCompatibleAutomorphismPair s κ → D ζ → ψ.1 = ζ.1 ∘ κ → D ψ)
    {S2 : Set X.Ω} (f2 : S2.Finite) (a2 : ∀ s ∈ X.PointwiseFixingSubgroup S2, ∃ μ κ, A₀.IsCompatibleAutomorphismPair s μ ∧ A.IsCompatibleAutomorphismPair s κ ∧ ActsTriviallyOnFrattiniQuotient p O₀ μ ∧ ActsTriviallyOnFrattiniQuotient p O κ) (b2 : ∀ θ : MulAut Y₀.Q × MulAut Y.Q →₀ ℂ_[p], (∀ k ∈ θ.support, ∃ s ∈ X.PointwiseFixingSubgroup S2, A₀.IsCompatibleAutomorphismPair s k.1 ∧ A.IsCompatibleAutomorphismPair s k.2) →
      (∀ l, NodalCurveWithGroup.IsCharacterCocyclePair O₀ 1 l → ∀ u ∈ O₀, lw (θ.mapDomain Prod.fst) l u = 0) → ∀ ψ, D ψ → ∃ a : ℂ_[p], ∀ c, NodalCurveWithGroup.IsCharacterCocyclePair O ψ.1 c → CharacterCochainCondition O ψ.1 (lw (θ.mapDomain Prod.snd) c - a • c)) :
    HoldsNearIdentity₃ X fun s => ∀ κ, A.IsCompatibleAutomorphismPair s κ → ∀ A₁, A₁.IsComposedWith A κ → ∀ ζ, IsNontrivialFiniteOrder ζ → D ζ → A.HaveEqualCocycleKernels O A₁ ζ.1 := by
  obtain ⟨qe, -, -, -, tt, -, ga, we⟩ := j_B
  have cq := kernelValuesFinrank_holds
  have p1 := j_p1
  have hp := Y.odd
  have h3 := d4_p3 S S₀ sy cO sy₀ c₀ A tg A₀ tg₀ ky hD f2 a2 b2
  obtain ⟨⟨-, uq, nr, -⟩⟩ : Nonempty _ := ⟨ga p X hp Y.Q A tg⟩
  obtain ⟨q1, -, q3⟩ := qe p Y S O h x sy cO
  let 𝒦 : Subgroup (MulAut Y.Q) := ⟨⟨⟨{κ | ∃ s ∈ X.PointwiseFixingSubgroup S2, A.IsCompatibleAutomorphismPair s κ}, fun ⟨s, a, b⟩ ⟨s', a', b'⟩ => ⟨_, mul_mem a a', galoisAction_mul b b'⟩⟩, 1, one_mem _, continuous_id, fun g hg => by simpa⟩,
    fun ⟨s, a, b⟩ => ⟨_, inv_mem a, galois_action_graph_inv b⟩⟩
  have sm : ∀ κ : 𝒦, ActsTriviallyOnFrattiniQuotient p O κ.1 := fun ⟨κ, s, a, b⟩ => let ⟨_, _, _, c, _, e⟩ := a2 s a; uq _ _ _ c b ▸ e
  let tw : 𝒦 → CharacterSpace₂ p O → CharacterSpace₂ p O := fun n ζ => ⟨ζ.1 ∘ n.1, cocycle_comp_continuous_mulAut (sm n).1 cO ζ.2.1, fun u hu => ζ.2.2 _ (mt ((sm n).2.1 u).1 hu)⟩
  have tn : ∀ n ζ, IsNontrivialFiniteOrder ζ → IsNontrivialFiniteOrder (tw n ζ) := fun n ζ ⟨⟨j, o⟩, u, a, b⟩ => ⟨⟨j, fun u hu => o _ (((sm n).2.1 u).2 hu)⟩, n.1.symm u, ((sm n).2.1 _).1 (by simpa), by simpa [tw]⟩
  suffices H : ∀ (n : 𝒦) (ζ : CharacterSpace₂ p O), IsNontrivialFiniteOrder ζ → D ζ → ∀ c, NodalCurveWithGroup.IsCharacterCocyclePair O ζ.1 c → A.bz ζ.1 c = 0 → A.bz (ζ.1 ∘ n.1) (c ∘ n.1) = 0 by
    refine ⟨_, f2, fun s hs n gn ⟨t, B, J, π, mp⟩ ⟨e1, e2, e3, e4⟩ ζ t dζ c z => ?_⟩
    dsimp only at e1 e2 e3 e4
    subst e1 e2 e3 e4
    refine ⟨H ⟨n, s, hs, gn⟩ ζ t dζ c z, fun k => ?_⟩
    simpa [tw, Function.comp_def] using H (⟨n, s, hs, gn⟩ : 𝒦)⁻¹ _ (tn ⟨n, s, hs, gn⟩ ζ t) (hD' s n ζ _ gn dζ rfl) _ (cocycle_comp_continuous_mulAut gn.1 cO z) k
  intro n ζ T dζ
  have c1 := cq p Y S O h x sy cO X A tg nc _ T.1
  have c2 := cq p Y S O h x sy cO X A tg nc _ (tn n ζ T).1
  obtain ⟨-, u₁, m₁, ne₁⟩ := tn n ζ T
  have z := ζ.2.1
  have z' := (tw n ζ).2.1
  obtain ⟨δ, d1, hδ⟩ : ∃ δ < (1 : ℝ), ∀ u ∈ O, ‖ζ.1 u - 1‖ ≤ δ := by
    obtain ⟨c, a, e, k⟩ := (q3 _ (ζ.1 ∘ x - 1) z).2 (by simp [SeriesGrowthTranscendence.sy, mul_comm])
    exact ⟨_, (pi_norm_lt_iff one_pos).2 ((q1 _).2 ⟨ζ, rfl⟩), fun u hu => (congrArg norm ((((weightCriterion_sy_holds p Y O).2 h x sy).2.2.1 _ _ _ _ (e1_bd z) a rfl).2 e.symm hu)).trans_le (k u hu)⟩
  choose y hy using fun i => ((qe p Y₀ S₀ O₀ h₀ x₀ sy₀ c₀).2.2 1 (Pi.single i 1) (d1_zero O₀)).2 (by simp [SeriesGrowthTranscendence.sy])
  have hK : ∀ κ : 𝒦, P4K A O ζ.1 κ ∧ ActsTriviallyOnFrattiniQuotient p O κ.1 := fun κ => ⟨⟨(sm κ).1, fun c hc => ⟨differenceQuotient_converges_of_cocycle p1 S sy cO (sm κ) hc d1 hδ,
    let ⟨s, a, b⟩ := κ.2; h3 s a _ b ζ c dζ T hc⟩⟩, sm κ⟩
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
    have : ∀ᶠ s in nearOneFilter₂ X, ∃ κ : 𝒦, A.IsCompatibleAutomorphismPair s κ := ⟨_, f2, fun s a => let ⟨_, κ, _, c, _⟩ := a2 s a; ⟨⟨κ, s, a, c⟩, c⟩⟩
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
  let 𝒢 : Subgroup (MulAut Y₀.Q × MulAut Y.Q) := ⟨⟨⟨{κ | ∃ s ∈ X.PointwiseFixingSubgroup S2, A₀.IsCompatibleAutomorphismPair s κ.1 ∧ A.IsCompatibleAutomorphismPair s κ.2}, fun ⟨s, a, b⟩ ⟨s', a', b'⟩ => ⟨_, mul_mem a a', galois_action_graph_mul b.1 b'.1, galois_action_graph_mul b.2 b'.2⟩⟩,
    1, one_mem _, ⟨continuous_id, fun g hg => by simpa⟩, continuous_id, fun g hg => by simpa⟩, fun ⟨s, a, b⟩ => ⟨_, inv_mem a, galois_action_graph_inv b.1, galois_action_graph_inv b.2⟩⟩
  have sm₀ : ∀ κ : 𝒢.map (.fst _ _), ActsTriviallyOnFrattiniQuotient p O₀ κ.1 := fun ⟨_, κ, ⟨s, a, b⟩, e⟩ => let ⟨_, _, c, _, d, _⟩ := a2 s a; e ▸ (show ActsTriviallyOnFrattiniQuotient p O₀ κ.1 from (ga p X hp Y₀.Q A₀ tg₀).2.1 _ _ _ c b.1 ▸ d)
  obtain ⟨V, hθ, hT⟩ := p4_V (A := A₀) (ψ := 0) sy₀ c₀ (fun i => by simpa [Pi.norm_single] using hy i) fun κ => ⟨⟨(sm₀ κ).1, fun _ z => (zero_ne_one z.2.2.1).elim⟩, sm₀ κ,
    fun i => differenceQuotient_converges_of_cocycle p1 S₀ sy₀ c₀ (sm₀ κ) (hy i).1 one_pos (by simp)⟩
  let a₀ := (MonoidHom.fst _ _).subgroupMap 𝒢
  obtain ⟨L, L', hL, iv⟩ := d4_inv z hN B w1 ch F sy cO o hK (G := 𝒢) (((MonoidHom.snd _ _).comp 𝒢.subtype).codRestrict 𝒦 fun κ => κ.2.imp fun _ a => ⟨a.1, a.2.2⟩)
    (fun ⟨κ, s, a, b⟩ => let ⟨ν, _, c, _⟩ := a2 s a; ⟨⟨(ν, κ), s, a, c, b⟩, rfl⟩) (V ∘ a₀) (fun n => (hT (a₀ n)).imp fun T t => ⟨fun κ => by simpa using t.1 (a₀ κ), t.2⟩) fun θ k => by
    have := b2 (θ.mapDomain Subtype.val) (fun κ m => by
      classical
      obtain ⟨⟨_, a⟩, -, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support m)
      exact a) (by
      have := hθ (θ.mapDomain a₀) ((Finsupp.linearCombination_mapDomain _ _ _).trans k)
      rw [← Finsupp.mapDomain_comp] at this ⊢
      exact this) ζ dζ
    rw [← Finsupp.mapDomain_comp] at this ⊢
    exact this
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
theorem d4_of (kt : NonhyperellipticGenusSixCondition) (d2p : D2') : D4 := by
  rintro p _ Y S _ h x sy cO X A tg nc rfl Y₀ S₀ A₀ u tg₀ nc₀ nh h6 uq bd
  obtain ⟨S2, f2, a2, b2⟩ := d2p p Y S _ h x sy cO X A tg nc rfl Y₀ S₀ A₀ u tg₀ nc₀ nh h6 uq bd
  obtain ⟨h₀, x₀, sy₀⟩ := (systemsCocyclesSecondHomology_holds p Y₀ ⊤).1 isOpen_univ
  exact d4_p4 S S₀ sy cO sy₀ (fun _ _ _ => .rfl) A tg nc A₀ tg₀ (kt p Y S _ h x sy cO X A tg nc rfl nh h6)
    (fun ζ ψ l z d w e a m => by rw [e a trivial, d a m, m.2 l w w.1, mul_zero, exp_zero, mul_one]) (fun s κ ζ ψ g d e a m => e ▸ d _ (map_mem_commonHomKernel_weight_one g m)) f2 a2
    fun θ a b => b2 θ a fun l z => funext fun v => b l z v trivial
end ProPGrothendieck.HyperbolicCurves
