import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.AffineCurves.Weights.LogDeterminant

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open Filter Topology NormedSpace ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
open scoped Matrix Pointwise
section
variable {p : ℕ} [Fact p.Prime] {Q : Type} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [TotallyDisconnectedSpace Q] {O N : Subgroup Q}
theorem e1_two {r d : ℕ} (hr : 1 ≤ r) {x : Fin (r + 1) → Q} (h : E1c p O x) [N.Normal] [N.FiniteIndex] (le : N ≤ O) {y : Fin d → Q} (f : Fr p N y) : 2 ≤ d := by
  have z := d1_zero (p := p) O
  let φ : Matrix (Fin (r + 1)) (Fin d) ℂ_[p] := .of fun b i => basisCocycle O x 1 b (y i)
  have : Function.Injective φ.vecMulLinear := (injective_iff_map_eq_zero _).2 fun v hv => funext fun a => by
    have s := e1_sum z (fun b => (e1_y h z b).1) v
    simpa [(e1_y h z _).2, Matrix.one_apply] using e1_ker s N (cocycle_ext_on_generators₂ f (d1_mono le s fun _ _ => rfl) (d1_zero N) (congrFun hv)) (generator_mem_of_isFreeProPOn h.1 a) rfl
  have := LinearMap.finrank_le_finrank_of_injective this
  simp only [Module.finrank_fin_fun] at this
  omega
omit [IsTopologicalGroup Q] [CompactSpace Q] [TotallyDisconnectedSpace Q] in
theorem e1_iso : Isometry (zC p) := AddMonoidHomClass.isometry_of_norm _ fun _ => padicComplex_norm_algebraMap _
theorem e1_rho {d : ℕ} {y : Fin d → Q} (h : E1c p N y) (ch : SubgroupLayerCondition N) (e : ∀ u ∈ N, ∃ n : Fin d → ℤ_[p], ∀ l, NodalCurveWithGroup.IsCharacterCocyclePair N 1 l → l u = ∑ i, zC p (n i) * l (y i)) :
    ∃ ρ : MulAut Q → Matrix (Fin d) (Fin d) ℤ_[p], ρ 1 = 1 ∧ ∀ κ : MulAut Q, Continuous κ → (∀ i j, zC p (ρ κ i j) = basisCocycle N y 1 i (κ (y j))) ∧ (ρ κ = 1 → IsTrivialOnHoms p N κ) ∧
      ∀ κ' : MulAut Q, Continuous κ' → ρ (κ * κ') = ρ κ * ρ κ' := by
  choose! n hn using e
  have Y := e1_y h (d1_zero N)
  have K : ∀ κ : MulAut Q, Continuous κ → E1k N (1 : Q → ℂ_[p]) κ := fun κ c => ⟨c, fun u hu => ⟨(ch κ c u).2 hu, rfl⟩⟩
  have m := fun κ c j => ((K κ c).2 _ (generator_mem_of_isFreeProPOn h.1 j)).1
  have a : ∀ κ : MulAut Q, Continuous κ → ∀ i j, zC p (n (κ (y j)) i) = basisCocycle N y 1 i (κ (y j)) := fun κ c i j => by
    simp [hn _ (m κ c j) _ (Y i).1, (Y i).2, Matrix.one_apply]
  refine ⟨fun κ => .of fun i j => n (κ (y j)) i, ?_, fun κ c => ⟨a κ c, fun o => ⟨c, fun l z => cocycle_ext_on_generators₂ h.1 (e1_comp z (K κ c)) z fun j => ?_⟩, fun κ' c' => ?_⟩⟩
  · ext i j
    refine e1_iso.injective ((a 1 continuous_id i j).trans (((Y i).2 j).trans ?_))
    simp [Matrix.one_apply, eq_comm]
  · have : ∀ i, n (κ (y j)) i = (1 : Matrix _ _ ℤ_[p]) i j := fun i => congrFun (congrFun o i) j
    simp [hn _ (m κ c j) _ z, this, Matrix.one_apply]
  · ext i j
    refine e1_iso.injective ((a (κ * κ') (c.comp c') i j).trans ((hn _ (m κ' c' j) _ (e1_comp (Y i).1 (K κ c))).trans ?_))
    simp [Matrix.mul_apply, a κ c, mul_comm]
end
theorem galoisAction_mul {p : ℕ} [Fact p.Prime] {X : ClosedCurveField p} {Q : Type} [Group Q] [TopologicalSpace Q] {A : Cu X Q} {s s' : X.Au} {κ κ' : MulAut Q} (a : A.IsCompatibleAutomorphismPair s κ) (b : A.IsCompatibleAutomorphismPair s' κ') : A.IsCompatibleAutomorphismPair (s * s') (κ * κ') :=
  ⟨a.1.comp b.1, fun g hg => by
    obtain ⟨b1, -, b3⟩ := b.2 g hg
    obtain ⟨a1, -, a3⟩ := a.2 _ b1
    rw [show s * s' * g * (s * s')⁻¹ = s * (s' * g * s'⁻¹) * s⁻¹ by group, show (s * s')⁻¹ * g * (s * s') = s'⁻¹ * (s⁻¹ * g * s) * s' by group, a3, b3]
    exact ⟨a1, (b.2 _ (a.2 g hg).2.1).2.1, rfl⟩⟩
theorem e1_tau {p : ℕ} [Fact p.Prime] (X : ClosedCurveField p) {k : ℕ} [NeZero (p ^ k)] (k0 : k ≠ 0) (i : (ZMod (p ^ k))ˣ) : ∃ τ : padicAbsGaloisGroup p, ∀ z : ℂ_[p], z ^ p ^ k = 1 → τ • z = z ^ i.1.val := by
  have u : IsUnit (i.1.val : ℤ_[p]) := PadicInt.isUnit_iff.2 (PadicInt.norm_natCast_eq_one_iff.2 ((Nat.coprime_pow_right_iff (Nat.pos_of_ne_zero k0) _ _).1 (ZMod.val_coe_unit_coprime i)).symm)
  obtain ⟨τ, h⟩ := padicCyclotomicChar_surjective X u.unit
  exact ⟨τ, fun z hz => by rw [padicCyclotomicChar_cyc k z hz, h, u.unit_spec, map_natCast, ZMod.natCast_zmod_val]⟩
theorem e1_K (p k : ℕ) [Fact p.Prime] : ∃ K : IntermediateField ℚ_[p] ℂ_[p], FiniteDimensional ℚ_[p] K ∧ (∀ z ∈ K, ∃ a : Qb p, (a : ℂ_[p]) = z) ∧ ∀ z, z ^ p ^ k = 1 → z ∈ K := by
  have k0 := pow_pos (Fact.out : p.Prime).pos k
  have f : {x : ℂ_[p] | x ^ p ^ k = 1}.Finite := by
    classical
    exact (Polynomial.nthRoots (p ^ k) (1 : ℂ_[p])).toFinset.finite_toSet.subset fun x hx => by simpa [Polynomial.mem_nthRoots k0] using hx
  have := f.to_subtype
  refine ⟨.adjoin _ {x | x ^ p ^ k = 1}, IntermediateField.finiteDimensional_adjoin fun x hx => IsIntegral.of_pow k0 (hx ▸ isIntegral_one), fun z hz => ?_,
    fun z hz => IntermediateField.subset_adjoin _ _ hz⟩
  exact IntermediateField.adjoin_le_iff (T := (IsScalarTower.toAlgHom ℚ_[p] (Qb p) ℂ_[p]).fieldRange).2 (fun x hx => let ⟨a, b, _⟩ := exists_padicAlgCl_coe_eq_of_pow_prime_pow_eq_one k x hx; ⟨a, b⟩) hz
theorem e1_of (hP : ProPGrothendieck.HyperbolicCurves.CharactersCocyclesFromValues ∧ ProPGrothendieck.HyperbolicCurves.RingLawsAndGerms ∧ ProPGrothendieck.HyperbolicCurves.FX ∧ ProPGrothendieck.HyperbolicCurves.SmallGrowthVanishing ∧ ProPGrothendieck.HyperbolicCurves.FreeLineConnected ∧ ProPGrothendieck.HyperbolicCurves.TT ∧ ProPGrothendieck.HyperbolicCurves.SL ∧ ProPGrothendieck.HyperbolicCurves.RestrictionCompositionFormRules ∧ ProPGrothendieck.HyperbolicCurves.InfiniteZerosVanishing ∧ ProPGrothendieck.HyperbolicCurves.OrderOfZeroOfForms ∧ ProPGrothendieck.HyperbolicCurves.F1 ∧ ProPGrothendieck.HyperbolicCurves.F3 ∧ ProPGrothendieck.HyperbolicCurves.FZ ∧ ProPGrothendieck.HyperbolicCurves.ExistsUnramifiedContinuousMap ∧ ProPGrothendieck.HyperbolicCurves.GaloisActionAndLayers)
    (we : ProPGrothendieck.HyperbolicCurves.WeightsZeroAndOne₂) (ca : ProPGrothendieck.HyperbolicCurves.CompactMatrixGroupHoms) : ProPGrothendieck.HyperbolicCurves.E1 := by
  obtain ⟨ec, -, -, -, -, tt, -, co, zz, -, -, -, -, -, ga⟩ := hP
  intro p _ X hp Q _ _ _ _ _ _ A O r x hr fr tg _ N d y le ch fn sc k _ ζ ξ o eq ⟨u₀, m, ne⟩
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
  obtain ⟨S, fS, hS⟩ := (hk ⊤).and (ev.and sc)
  refine e1_rank (L := Qb p) _ _ fun J => ?_
  obtain ⟨c, c0, hc⟩ := e1_dep ca hp X A.mp.rc.1 (S := S) (ρ ∘ κ) (fun i s => padicLogNearOne (D true (J i) s) - padicLogNearOne (D false (J i) s)) K.toSubalgebra.toSubmodule K1
    ((congrArg ρ (ke 1 1 ⟨continuous_id, by simp⟩)).trans r1)
    (tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j => e1_iso.isEmbedding.tendsto_nhds_iff.2 (by
      rw [← r1, (hρ 1 continuous_id).1]
      exact (((e1_y h' (d1_zero N) i).1.2.1.continuousAt (fn.1.mem_nhds (generator_mem_of_isFreeProPOn fn j))).tendsto.comp (kt _)).congr' ((hk ⊤).mono fun s a => ((hρ _ a.1.1).1 i j).symm)))
    (fun i => by simpa using (Lt true (J i)).sub (Lt false (J i))) fun s hs => by
      obtain ⟨⟨g, -⟩, a, sc⟩ := hS s hs
      have Dk := fun b j => padicLogNearOne_mem hp K.toSubalgebra cl (det_cocycleActionMatrix_mem_closed_subfield h K cl (pz b j) (fun u hu => K2 _ (po b j u hu)) (a b j).1 (le m)) (a b j).2
      refine ⟨fun i => ⟨sub_mem (Dk _ _) (Dk _ _), fun z => ?_⟩, fun s' hs' => ?_⟩
      · have e : ∀ b, ∀ u ∈ N, (N : Set Q).indicator (ψ true (J i)) u = ψ b (J i) u := fun b u hu => (Set.indicator_of_mem hu _).trans (congrArg (· ^ _) (eq' b u hu))
        obtain ⟨t, ht⟩ := sc _ g ((hρ _ g.1).2.1 z) ⟨_, d1_mono le (pz _ _) (e true), fun u hu => Set.indicator_of_notMem hu _⟩
        have := fun b => det_cocycleActionMatrix_eq_pow_of_scalar hr h N le (pz b _) (a b _).1 m (pn b _) (e b) ht
        simp only [D, this, sub_self]
      · obtain ⟨⟨g', -⟩, a', -⟩ := hS s' hs'
        have e := ke _ _ (galoisAction_mul g g')
        have : ∀ b j, padicLogNearOne (D b j (s * s')) = padicLogNearOne (D b j s') + padicLogNearOne (D b j s) := fun b j => by
          rw [← padicLogNearOne_mul hp (a' b j).2 (a b j).2]
          simp only [D, e, e1_mul h (pz b j) (a b j).1 (a' b j).1 (le m), Matrix.det_mul]
        exact ⟨(congrArg ρ e).trans ((hρ _ g.1).2.2 _ g'.1), fun i => by simp only [this]; ring⟩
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
