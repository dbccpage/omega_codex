import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.Assembly.Part02
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.Reductions.DeterminantWeights

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open Filter Topology NormedSpace ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
open scoped Matrix Pointwise
section
variable {p : ℕ} [Fact p.Prime]
theorem e2_ext (X : ClosedCurveField p) {e : ℕ} (U : OpenSubgroup (padicAbsGaloisGroup p)) (ρ : U →* Matrix (Fin e) (Fin e) ℤ_[p]) (c : Continuous ρ) :
    ∃ r : X.Au → Matrix (Fin e) (Fin e) ℤ_[p], r 1 = 1 ∧ Tendsto r (nearOneFilter₂ X) (𝓝 1) ∧ (∀ᶠ s in nearOneFilter₂ X, X.res s ∈ U) ∧ ∀ s (h : X.res s ∈ U), r s = ρ ⟨_, h⟩ := by
  classical
  have t : Tendsto X.res (nearOneFilter₂ X) (𝓝 1) := tendsto_res_nearOneFilter
  have ev : ∀ᶠ s in nearOneFilter₂ X, X.res s ∈ U := t.eventually (U.mem_nhds_one)
  let g : X.Au → U := fun s => if h : X.res s ∈ U then ⟨_, h⟩ else 1
  have hg : ∀ s (h : X.res s ∈ U), g s = ⟨_, h⟩ := fun s h => dif_pos h
  refine ⟨ρ ∘ g, ?_, (c.tendsto' 1 1 (map_one ρ)).comp (tendsto_subtype_rng.2 (t.congr' (ev.mono fun s h => ?_))), ev, fun s h => congrArg ρ (hg s h)⟩
  · exact (congrArg ρ ((hg 1 (map_one X.res ▸ one_mem U)).trans (Subtype.ext (map_one X.res)))).trans (map_one ρ)
  · exact (congrArg Subtype.val (hg s h)).symm
theorem e2_dep (hp : p ≠ 2) (X : ClosedCurveField p) {t : X.Ω} (ht : Transcendental (Qb p) t) {S : Set X.Ω} {d e : ℕ} (ρ : X.Au → Matrix (Fin d) (Fin d) ℤ_[p]) (ρ2 : X.Au → Matrix (Fin e) (Fin e) ℤ_[p])
    (q1 : ρ2 1 = 1) (q2 : Tendsto ρ2 (nearOneFilter₂ X) (𝓝 1)) (l : Fin ((d + e) ^ 2 + 1) → X.Au → ℂ_[p])
    (K : Submodule ℚ_[p] ℂ_[p]) [FiniteDimensional ℚ_[p] K] (hK : ∀ z ∈ K, ∃ a : Qb p, (a : ℂ_[p]) = z) (r1 : ρ 1 = 1) (rt : Tendsto ρ (nearOneFilter₂ X) (𝓝 1)) (lt : ∀ i, Tendsto (l i) (nearOneFilter₂ X) (𝓝 0))
    (h : ∀ s ∈ X.PointwiseFixingSubgroup S, (∀ i, l i s ∈ K ∧ (ρ s = 1 → ρ2 s = 1 → l i s = 0)) ∧ ∀ s' ∈ X.PointwiseFixingSubgroup S, ρ (s * s') = ρ s * ρ s' ∧ ρ2 (s * s') = ρ2 s * ρ2 s' ∧ ∀ i, l i (s * s') = l i s + l i s') :
    ∃ c : Fin ((d + e) ^ 2 + 1) → Qb p, c ≠ 0 ∧ ∀ s ∈ X.PointwiseFixingSubgroup (insert t S), ∑ i, (c i : ℂ_[p]) * l i s = 0 := by
  let b : Matrix (Fin d) (Fin d) ℤ_[p] × Matrix (Fin e) (Fin e) ℤ_[p] → Matrix (Fin (d + e)) (Fin (d + e)) ℤ_[p] :=
    fun a => Matrix.reindexAlgEquiv ℤ_[p] ℤ_[p] finSumFinEquiv (Matrix.fromBlocks a.1 0 0 a.2)
  have b1 : b (1, 1) = 1 := by simp only [b, Matrix.fromBlocks_one, map_one]
  have bc : Continuous b := (continuous_fst.matrix_fromBlocks continuous_const continuous_const continuous_snd).matrix_reindex _ _
  refine e1_dep compactMatrixGroupHoms_holds hp X ht (fun s => b (ρ s, ρ2 s)) l K hK (by rw [r1, q1, b1]) ((bc.tendsto' _ _ b1).comp (rt.prodMk_nhds q2)) lt fun s hs =>
    ⟨fun i => ⟨((h s hs).1 i).1, fun z => ?_⟩, fun s' hs' => ⟨?_, ((h s hs).2 s' hs').2.2⟩⟩
  · have := Matrix.fromBlocks_inj.1 ((Matrix.reindexAlgEquiv ℤ_[p] ℤ_[p] finSumFinEquiv).injective (z.trans b1.symm))
    exact ((h s hs).1 i).2 this.1 this.2.2.2
  · simp only [b, ((h s hs).2 s' hs').1, ((h s hs).2 s' hs').2.1, ← map_mul, Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
end
theorem e2_holds : ProPGrothendieck.HyperbolicCurves.E2 := by
  obtain ⟨ec, -, -, -, -, tt, -, co, zz, -, -, -, -, -, ga⟩ := j_P
  have we := weightsZeroAndOne_holds
  intro p _ X hp Q _ _ _ _ _ _ A O r x hr fr tg _ N d y d0 U0 ρ0 rc0 le ch fn sc k _ ζ ξ o eq ⟨u₀, m, ne⟩
  have hc : ∀ O r (x : Fin (r + 1) → Q), 1 ≤ r → Fr p O x → E1c p O x := fun O r x a b => ⟨b, fun ψ w z => let ⟨c, d, _⟩ := (ec p Q O r x hp a b).2.2.2.1 ψ w z; ⟨c, d⟩⟩
  have h := hc O r x hr fr
  have : N.Normal := ⟨fun u hu g => (ch (MulAut.conj g) (by show Continuous fun v => g * v * g⁻¹; fun_prop) u).2 hu⟩
  have : N.FiniteIndex := let ⟨_, he⟩ := fn.2.1 ⟨N, fn.1⟩; ⟨he.trans_ne (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)⟩
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' (e1_two hr h le fn)
  have h' := hc N (d + 1) y (by omega) fn
  obtain ⟨ρ, r1, hρ⟩ := e1_rho h' ch (ec p Q N (d + 1) y hp (by omega) fn).2.2.2.2.2
  obtain ⟨⟨-, uq, nr, -⟩⟩ : Nonempty _ := ⟨ga p X hp Q A tg⟩
  let κ : X.Au → MulAut Q := fun s => Classical.epsilon (A.IsCompatibleAutomorphismPair s)
  have ke : ∀ s κ', A.IsCompatibleAutomorphismPair s κ' → κ s = κ' := fun s κ' a => uq s _ _ (Classical.epsilon_spec ⟨κ', a⟩) a
  have hk : ∀ U : OpenSubgroup Q, ∀ᶠ s in nearOneFilter₂ X, A.IsCompatibleAutomorphismPair s (κ s) ∧ ∀ u, u⁻¹ * κ s u ∈ U := fun U =>
    Eventually.mono (f := nearOneFilter₂ X) (nr U).1 fun s ⟨κ', a, b⟩ => (ke s κ' a).symm ▸ ⟨a, b⟩
  have kt : ∀ u, Tendsto (κ · u) (nearOneFilter₂ X) (𝓝 u) := fun u => tendsto_nhds.2 fun W w hu => by
    obtain ⟨U, hU⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one (w.preimage (continuous_const_mul u)) (by simpa using hu)
    exact (hk U.toOpenSubgroup).mono fun s a => by simpa using hU (a.2 u)
  choose τ hτ using e1_tau X (k := k) (by rintro rfl; exact ne (by simpa using (o _ (le m)).1))
  obtain ⟨K, _, K1, K2⟩ := e1_K p k
  have cl : IsClosed (K : Set ℂ_[p]) := K.toSubalgebra.toSubmodule.closed_of_finiteDimensional
  let η : Bool → CharacterSpace₂ p O := fun b => cond b ζ ξ
  have o' : ∀ b, ∀ u ∈ O, (η b).1 u ^ p ^ k = 1 := fun b u hu => by cases b; exacts [(o u hu).2, (o u hu).1]
  have eq' : ∀ b, ∀ u ∈ N, ζ.1 u = (η b).1 u := fun b u hu => by cases b; exacts [eq hu, rfl]
  let ψ : Bool → (ZMod (p ^ k))ˣ → Q → ℂ_[p] := fun b j => (η b).1 ^ j.1.val
  have po : ∀ b j, ∀ u ∈ O, ψ b j u ^ p ^ k = 1 := fun b j u hu => (pow_right_comm _ _ _).trans (by rw [o' b u hu, one_pow])
  have pz : ∀ b j, NodalCurveWithGroup.IsCharacterCocyclePair O (ψ b j) 0 := fun b j => e1_z0 (e1_gal (τ j) (η b).2.1 fun u hu => (hτ j _ (o' b u hu)).symm)
  have pn : ∀ b j, ψ b j u₀ ≠ 1 := fun b j z => ne ((eq' b _ m).trans ((galoisExtendCompletion (τ j)).injective (((hτ j _ (o' b _ (le m))).trans z).trans (map_one _).symm)))
  have pg : ∀ b i j, ∀ u ∈ O, ψ b (i * j) u = τ i • ψ b j u := fun b i j u hu => by
    rw [hτ i _ (po b j u hu)]
    simp only [ψ, Pi.pow_apply, Units.val_mul, ZMod.val_mul, ← pow_mul, ← pow_eq_pow_mod _ (o' b u hu), mul_comm]
  let D := fun b j s => (cocycleActionMatrix₂ O x (ψ b j) u₀ (κ s)).det
  have Dt : ∀ b j, Tendsto (fun s => ‖D b j s - 1‖) (nearOneFilter₂ X) (𝓝 0) := fun b j => tendsto_iff_norm_sub_tendsto_zero.1 (tendsto_det_cocycleActionMatrix_one h kt (pz b j) (le m))
  have ev : ∀ᶠ s in nearOneFilter₂ X, ∀ b j, E1k O (ψ b j) (κ s) ∧ ‖D b j s - 1‖ ≤ (p : ℝ)⁻¹ := eventually_all.2 fun b => eventually_all.2 fun j => by
    obtain ⟨U, hU⟩ := d1_ker ⟨O, fr.1⟩ (pz b j) (po b j)
    exact ((hk U.toOpenSubgroup).mono fun s a => e1_k (pz b j) a.1.1 a.2 hU).and ((Dt b j).eventually_le_const (inv_pos.2 (by exact_mod_cast (Fact.out : p.Prime).pos)))
  have Lt : ∀ b j, Tendsto (fun s => padicLogNearOne (D b j s)) (nearOneFilter₂ X) (𝓝 0) := fun b j =>
    tendsto_zero_iff_norm_tendsto_zero.2 ((Dt b j).congr' (ev.mono fun s a => (padicLogNearOne_norm hp (a b j).2).symm))
  choose β hβ using fun b j => e1_wt A tt co zz we hp tg h (pz b j) (po b j) (le m) (pn b j) hk
  obtain ⟨ρ2, q1, q2, q3, q4⟩ := e2_ext X U0 ρ0 rc0
  obtain ⟨S, fS, hS⟩ := (hk ⊤).and (ev.and (q3.and sc))
  refine e1_rank (L := Qb p) _ _ fun J => ?_
  obtain ⟨c, c0, hc⟩ := e2_dep hp X A.mp.rc.1 (S := S) (ρ ∘ κ) ρ2 q1 q2 (fun i s => padicLogNearOne (D true (J i) s) - padicLogNearOne (D false (J i) s)) K.toSubalgebra.toSubmodule K1
    ((congrArg ρ (ke 1 1 ⟨continuous_id, by simp⟩)).trans r1)
    (tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j => e1_iso.isEmbedding.tendsto_nhds_iff.2 (by
      rw [← r1, (hρ 1 continuous_id).1]
      exact (((e1_y h' (d1_zero N) i).1.2.1.continuousAt (fn.1.mem_nhds (generator_mem_of_isFreeProPOn fn j))).tendsto.comp (kt _)).congr' ((hk ⊤).mono fun s a => ((hρ _ a.1.1).1 i j).symm)))
    (fun i => by simpa using (Lt true (J i)).sub (Lt false (J i))) fun s hs => by
      obtain ⟨⟨g, -⟩, a, u, sc⟩ := hS s hs
      have Dk := fun b j => padicLogNearOne_mem hp K.toSubalgebra cl (det_cocycleActionMatrix_mem_closed_subfield h K cl (pz b j) (fun u hu => K2 _ (po b j u hu)) (a b j).1 (le m)) (a b j).2
      refine ⟨fun i => ⟨sub_mem (Dk _ _) (Dk _ _), fun z z2 => ?_⟩, fun s' hs' => ?_⟩
      · have e : ∀ b, ∀ u ∈ N, (N : Set Q).indicator (ψ true (J i)) u = ψ b (J i) u := fun b u hu => (Set.indicator_of_mem hu _).trans (congrArg (· ^ _) (eq' b u hu))
        obtain ⟨t, ht⟩ := sc _ g ⟨⟨_, u⟩, (q4 s u).symm.trans z2, rfl⟩ ((hρ _ g.1).2.1 z) ⟨_, d1_mono le (pz _ _) (e true), fun u hu => Set.indicator_of_notMem hu _⟩
        have := fun b => det_cocycleActionMatrix_eq_pow_of_scalar hr h N le (pz b _) (a b _).1 m (pn b _) (e b) ht
        simp only [D, this, sub_self]
      · obtain ⟨⟨g', -⟩, a', u', -⟩ := hS s' hs'
        have e := ke _ _ (galoisAction_mul g g')
        have : ∀ b j, padicLogNearOne (D b j (s * s')) = padicLogNearOne (D b j s') + padicLogNearOne (D b j s) := fun b j => by
          rw [← padicLogNearOne_mul hp (a' b j).2 (a b j).2]
          simp only [D, e, e1_mul h (pz b j) (a b j).1 (a' b j).1 (le m), Matrix.det_mul]
        exact ⟨(congrArg ρ e).trans ((hρ _ g.1).2.2 _ g'.1), by
          rw [q4 s u, q4 s' u', q4 (s * s') (map_mul X.res s s' ▸ mul_mem u u'), ← map_mul ρ0]
          exact congrArg ρ0 (Subtype.ext (map_mul X.res s s')), fun i => by simp only [this]; ring⟩
  refine ⟨c, c0, fun i => (τ i).injective ?_⟩
  obtain ⟨U, hU⟩ := e1_U hp A.mp.rc.1 (ev.and ((eventually_all.2 fun b => eventually_all.2 (hβ b)).and ((eventually_all.2 fun a => e1_fix (τ i (c a))).and ⟨_, fS.insert _, hc⟩)))
  refine ((tt p U (∑ a, τ i (c a) * (β false (i * J a) - β true (i * J a))) hp).2 _ fun σ hσ e e1 e2 => ?_).trans (map_zero _).symm
  obtain ⟨s, ⟨a, w, f, q⟩, rfl⟩ := hU σ hσ
  have g : ∀ b j, galoisExtendCompletion (τ i) (padicLogNearOne (D b j s)) = _ := fun b j =>
    ((padicLogNearOne_smul hp _ (a b j).2).symm.trans (congrArg _ (det_cocycleActionMatrix_galois_smul h _ (pz b j) (pg b i j) (a b j).1 (le m)).symm)).trans (w b (i * j) e e1 e2)
  have q := congrArg (galoisExtendCompletion (τ i)) q
  simp only [map_sum, map_mul, map_sub, g, galoisExtendCompletion_coe, map_zero, padicAbsGalois_smul_def, f, map_ratCast] at q ⊢
  rw [PadicComplex.coe_eq, map_sum, Finset.sum_mul, ← Finset.sum_sub_distrib, ← sub_eq_zero, ← Finset.sum_sub_distrib]
  refine .trans (Finset.sum_congr rfl fun a _ => ?_) q
  simp only [map_mul, Matrix.of_apply, Rat.cast_sub, Rat.cast_natCast, map_sub, map_natCast, ← PadicComplex.coe_eq, ψ, η, Units.val_mul, cond]
  ring
end ProPGrothendieck.HyperbolicCurves
