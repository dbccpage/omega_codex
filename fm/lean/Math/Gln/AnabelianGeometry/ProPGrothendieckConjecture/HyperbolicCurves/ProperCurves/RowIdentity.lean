import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.Reductions.KoszulCocycle
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.AffineCurves.CharacterFamilies.LineRestriction
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.WeightCriterion.AffineCocycle
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.PadicSimpson.Rows.SeriesValues

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open Filter PowerSeries ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.SurfaceActionWeightCriterion AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
open scoped Matrix Pointwise
section
variable {K : Type} [Field K] {h r : ℕ} {i : Ix h} {e : Fin r → Ix h}
theorem symplectic_sum_smul_koszulVector (u d : Ix h → K) (w : Fin r → K) : sy u (∑ j, w j • kv i (e j) d) = ∑ j, w j * (d i * u (e j) - d (e j) * u i) := by
  let L : (Ix h → K) →+ K := .mk' (sy u) (symplecticForm_add_right₂ u)
  exact (map_sum L _ _).trans (Finset.sum_congr rfl fun j _ => (symplecticForm_smul_right₂ _ _ _).trans (by rw [symplecticForm_koszulVector]))
theorem symplectic_single_swap_eq_zero_iff (w : Ix h → K) : sy (Pi.single i.swap 1) w = 0 ↔ w i = 0 := by
  rcases i with k | k <;> simp [sy, Pi.single_apply]
theorem q2_inj (en : EnumeratesComplementOfPair₂ i e) {d : Ix h → K} (n : d i ≠ 0) {w : Fin r → K} (b : K) (o : ∑ j, w j • kv i (e j) d = b • d) : w = 0 := by
  have ne := fun j => (en.2 (e j)).1 ⟨j, rfl⟩
  have sw : i ≠ i.swap := by rcases i with k | k <;> simp
  have a := congrArg (sy (Pi.single i.swap 1)) o
  rw [symplectic_sum_smul_koszulVector, symplecticForm_smul_right₂, Finset.sum_eq_zero fun j _ => by rw [Pi.single_eq_of_ne (ne j).2, Pi.single_eq_of_ne sw]; ring] at a
  rw [(mul_eq_zero.1 a.symm).resolve_right (mt (symplectic_single_swap_eq_zero_iff d).1 n)] at o
  funext k
  have a := congrArg (sy (Pi.single (e k) 1)) o
  rw [symplectic_sum_smul_koszulVector, symplecticForm_smul_right₂, zero_mul, Finset.sum_eq_single k (fun j _ m => by rw [Pi.single_eq_of_ne (en.1.ne m), Pi.single_eq_of_ne (ne k).1.symm]; ring) (by simp),
    Pi.single_eq_same, Pi.single_eq_of_ne (ne k).1.symm, mul_zero, sub_zero, mul_one] at a
  exact (mul_eq_zero.1 a).resolve_right n
theorem q2_sum (en : EnumeratesComplementOfPair₂ i e) {y w : Ix h → K} (a : y i = 0) (b : w i = 0) : ∑ j, y (e j) * sy (Pi.single (e j) 1) w = sy y w := by
  rw [Fintype.sum_of_injective e en.1 _ (fun k => y k * sy (Pi.single k 1) w) (fun k o => by
    rcases not_and_or.1 (mt (en.2 k).2 o) with m | m <;> rw [not_not.1 m]
    · rw [a, zero_mul]
    · rw [(symplectic_single_swap_eq_zero_iff w).2 b, mul_zero]) fun _ => rfl]
  simp [sy, Pi.single_apply, sub_eq_add_neg, Finset.sum_add_distrib]
theorem ringHom_comp_koszulVector (φ : K →+* K) (j : Ix h) (d : Ix h → K) : φ ∘ kv i j d = kv i j (φ ∘ d) := by
  have : ∀ a b : Ix h, φ (standardSymplecticMatrix₃ a b) = standardSymplecticMatrix₃ a b := fun a b => by rcases a with k | k <;> simp [standardSymplecticMatrix₃, Pi.single_apply, apply_ite φ]
  funext k
  simp [kv, this]
end
theorem q2_N {p : ℕ} [Fact p.Prime] {Q : Type} [Group Q] [TopologicalSpace Q] {O : Subgroup Q} (hO : IsOpen (O : Set Q)) (ζ : CharacterSpace₂ p O) {m : ℕ} (t : ∀ u ∈ O, ζ.1 u ^ p ^ m = 1) :
    ∃ N : OpenSubgroup Q, N.toSubgroup ≤ O ∧ ∀ u ∈ N, ζ.1 u = 1 := by
  classical
  have z := ζ.2.1.2.2
  refine ⟨⟨⟨⟨⟨{u | u ∈ O ∧ ζ.1 u = 1}, fun a b => ⟨mul_mem a.1 b.1, by rw [(z.2 _ a.1 _ b.1).1, a.2, b.2, one_mul]⟩⟩, one_mem _, z.1⟩, fun {u} a => ⟨inv_mem a.1, ?_⟩⟩, ?_⟩, fun _ a => a.1, fun _ a => a.2⟩
  · simpa [a.2, z.1] using (z.2 _ a.1 _ (inv_mem a.1)).1.symm
  · convert ζ.2.1.1.isOpen_inter_preimage hO ((Polynomial.nthRoots (p ^ m) (1 : ℂ_[p])).toFinset.erase 1).finite_toSet.isClosed.isOpen_compl using 1
    ext u
    refine and_congr_right fun o => ?_
    simp [Polynomial.mem_nthRoots (pow_pos (Fact.out : p.Prime).pos m), t u o]
section
variable {p : ℕ} [Fact p.Prime] {X : ClosedCurveField p} {Y : ClosedProPSurfaceGroup p} {O : Subgroup Y.Q} {ψ ψ' : Y.Q → ℂ_[p]} (A : Cu X Y.Q) (V : A.P) {h r : ℕ} (x : Ix h → Y.Q) (i : Ix h) {e : Fin r → Ix h}
  (qe : ∀ (ψ : Y.Q → ℂ_[p]) w, NodalCurveWithGroup.IsCharacterCocyclePair O ψ 0 → ((∃ c, NodalCurveWithGroup.IsCharacterCocyclePair O ψ c ∧ c ∘ x = w ∧ ∀ u ∈ O, ‖c u‖ ≤ ‖w‖) ↔ sy (ψ ∘ x - 1) w = 0))
  (ri : ∀ ψ c V, NodalCurveWithGroup.IsCharacterCocyclePair O ψ c → A.bz ψ (ψ - 1) V = 0 → (ψ (x i) - 1) * A.bz ψ c V = sy (fun k => A.bz ψ (kc O x i ψ k) V) (c ∘ x)) (z' : NodalCurveWithGroup.IsCharacterCocyclePair O ψ' 0)
include qe z'
theorem koszulCocycle_isCocycle_and_comp_eq_koszulVector (j : Ix h) : NodalCurveWithGroup.IsCharacterCocyclePair O ψ' (kc O x i ψ' j) ∧ kc O x i ψ' j ∘ x = kv i j (ψ' ∘ x - 1) :=
  Classical.epsilon_spec (p := fun c => NodalCurveWithGroup.IsCharacterCocyclePair O ψ' c ∧ c ∘ x = kv i j (ψ' ∘ x - 1)) (((qe _ _ z').2 (by rw [symplecticForm_koszulVector]; ring)).imp fun _ a => ⟨a.1, a.2.1⟩)
variable (b : A.bz ψ' (ψ' - 1) V = 0) (n : ψ' (x i) - 1 ≠ 0)
include ri b n
theorem q2_y0 : A.bz ψ' (kc O x i ψ' i) V = 0 := by
  have a := koszulCocycle_isCocycle_and_comp_eq_koszulVector x i qe z' i
  exact (mul_eq_zero.1 ((ri _ _ V a.1 b).trans (by rw [a.2, symplecticForm_koszulVector, sub_self]))).resolve_left n
theorem q2_row (fr : Y.IsSurfaceSystemOf O x) {s g : X.Au} {κ : MulAut Y.Q} (ga : A.IsCompatibleAutomorphismPair s κ) (st : s A.t = A.t) (hg : g ∈ A.LayerAutomorphismSet O) (v : s • V.1 = g • V.1) (en : EnumeratesComplementOfPair₂ i e) (ch : SubgroupLayerCondition O)
    (z : NodalCurveWithGroup.IsCharacterCocyclePair O ψ 0) (o : ∀ u, ψ' (κ u) = X.res s • ψ u) (k : Fin r) :
    cyclotomicScalar (X.res s) * ψ' (A.π g) * ∑ j, A.bz ψ' (kc O x i ψ' (e j)) V * my O x i e κ ψ' j k = (ψ' (x i) - 1) ^ 2 * X.res s • A.bz ψ (kc O x i ψ (e k)) V := by
  have a := koszulCocycle_isCocycle_and_comp_eq_koszulVector x i qe z (e k)
  have a' := koszulCocycle_isCocycle_and_comp_eq_koszulVector x i qe (cocycle_comp_mulAut z' κ ga.1 (ch κ ga.1)) (e k)
  have ci : Continuous κ.symm := Continuous.continuous_symm_of_equiv_compact_to_t2 (f := κ.toEquiv) ga.1
  have y := cocycle_comp_mulAut a'.1 κ.symm ci (ch _ ci)
  rw [show (ψ' ∘ κ) ∘ κ.symm = ψ' from funext fun u => by simp] at y
  have q := (((systemsCocyclesSecondHomology_holds p Y O).2 h x fr).2.2.1 _ _ _ _ (cocycle_galoisExtendCompletion a.1 (X.res s)) a'.1 (funext fun i => (o _).symm)).2 (by
    rw [Function.comp_assoc, a.2, a'.2]
    refine (ringHom_comp_koszulVector (galoisExtendCompletion (X.res s)) _ _).trans (congrArg _ (funext fun j => ?_))
    simp only [Function.comp_apply, Pi.sub_apply, Pi.one_apply, map_sub, map_one, o]; rfl)
  have w := form_galois_equivariant_cyclotomicScalar A Y.odd fr.1 ga st V hg v a.1 y (fun u m => ⟨o u, by rw [Function.comp_apply, κ.symm_apply_apply]; exact (q ((ch κ ga.1 u).1 m)).symm⟩) b
  have r1 := ri _ _ _ y b
  have r2 := ri _ _ _ (cocycle_character_sub_one₂ z') b
  rw [b, mul_zero] at r2
  rw [← w]
  simp only [my, Matrix.of_apply]
  rw [q2_sum en (y := fun k => A.bz ψ' (kc O x i ψ' k) V) (q2_y0 A V x i qe ri z' b n) (by simp [mul_comm]), symplecticForm_sub_right, symplecticForm_smul_right₂, symplecticForm_smul_right₂, ← r1, show ψ' ∘ x - 1 = (ψ' - 1) ∘ x from rfl, ← r2]
  ring
end
theorem q2_of (hB : ProPGrothendieck.HyperbolicCurves.CharacterDiscOfFreeGroup ∧ ProPGrothendieck.HyperbolicCurves.ProperRingLawsAndGerms ∧ ProPGrothendieck.HyperbolicCurves.ProperSmallGrowthVanishing ∧ ProPGrothendieck.HyperbolicCurves.AnalyticAlgebraDomainProperties ∧ ProPGrothendieck.HyperbolicCurves.TT ∧ ProPGrothendieck.HyperbolicCurves.SL ∧ ProPGrothendieck.HyperbolicCurves.GaloisActionAndLayers ∧ ProPGrothendieck.HyperbolicCurves.WeightsZeroAndOne₂) (rj : ProPGrothendieck.HyperbolicCurves.KoszulCocycleRows) (l1 : ProPGrothendieck.HyperbolicCurves.L1) (kl : ProPGrothendieck.HyperbolicCurves.StableSubspacesSplitAlongLines) : ProPGrothendieck.HyperbolicCurves.Q2 := by
  intro p _ Y S O hh x fr ch X A tg _ _ r i₀ η σ m ⟨ζ, μ, tζ⟩ l n V en km x0 lf
  have hp := Y.odd
  obtain ⟨qe, wa, -, -, -, -, gl, -⟩ := hB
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
  choose γ0 g1 g2 g3 using fun φ : AnalyticFunctionAlgebra₂ p O => gm 0 φ (w0 φ φ.2)
  choose R R1 R2 R3 using fun i (j : Fin r) => gm _ _ ((ri4 (η j)).2 (V i) 1 _ one_pos (zo i) rfl).1
  let γ : AnalyticFunctionAlgebra₂ p O →ₐ[ℂ_[p]] ℂ_[p]⟦X⟧ :=
    { toFun := γ0
      map_one' := seriesOnDisc_fst_eq (g3 1) (one_mem _) fun _ _ => rfl
      map_zero' := seriesOnDisc_fst_eq (g3 0) (zero_mem _) fun _ _ => rfl
      map_mul' := fun a b => seriesOnDisc_fst_eq (g3 _) (mul_mem (g3 a) (g3 b)) fun _ _ => rfl
      map_add' := fun a b => seriesOnDisc_fst_eq (g3 _) (add_mem (g3 a) (g3 b)) fun _ _ => rfl
      commutes' := fun c => seriesOnDisc_fst_eq (g3 _) (C_mem_seriesOnDisc c) fun _ _ => rfl }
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
  refine ⟨γ, .of fun i j => R (ι i) j, ι, k2_le kl (A.kq O x i₀ η σ m) (ExponentialSumRing (l '' O)) (fun e => seriesGaloisRingEquiv (X.res e.1.1)) (fun e i => ex (-l (q e.1.1 (ι i)))) (fun e i => ex (l (q e.1.1 (ι i)))) _ γ _ _
    ⟨g2, fun i j => R2 _ j⟩ (fun d => hι (det_eq_zero_on_disc_of_series_det _ (fun z => .of fun i (j : Fin r) => A.bz (Ψ z).1 (kc O x i₀ (Ψ z).1 (η j)) (V (ι i))) (fun i j => R3 _ j) d z0 z2)) g1 (fun i j => R1 _ j)
    (fun e i => ⟨rx _ (neg_mem ⟨_, qO _ _, rfl⟩), rx _ ⟨_, qO _ _, rfl⟩, he _⟩) ?_ fun i j i' j' f mf h mh f0 h0 ev => ?_⟩
  · refine (k2_fil A).le ((((((k2_nr.1 n0).and (k2_nr.1 n1)).and (k2_nr.1 wv.2)).and (k2_nr.1 (k2_root X μ))).and (eventually_all.2 fun i => k2_nr.1 (n2 (V i)))).comap _ |>.mono ?_)
    rintro ⟨⟨s, κ⟩, G⟩ ⟨⟨⟨⟨st, κ', G', a⟩, b⟩, c⟩, d⟩
    obtain rfl := uq s κ κ' G G'
    have b : ∀ u ∈ O, l (κ u) = cyclotomicScalar (X.res s) * X.res s • l u := fun u o => by rw [b κ G u o, pow_one]; rfl
    have kO := ch κ G.1
    have key : ∀ z, ‖z‖ < (p : ℝ)⁻¹ → ∀ u, (Ψ z).1 (κ u) = X.res s • (Ψ ((X.res s)⁻¹ • (cyclotomicScalar (X.res s) * z))).1 u := fun z o u => by
      by_cases v : u ∈ O
      · rw [hΨ z o _ ((kO u).2 v), hΨ _ ((norm_inv_smul_cyclotomicScalar_mul _ z).symm ▸ o) u v, k2_m, k2_exp, b u v, c _ (tζ u v), ← mul_inv_cancel_left u (κ u), (ζ.2.1.2.2.2 _ v _ (NO (a u))).1, ζN _ (a u), mul_one]
      · rw [(Ψ _).2.2 _ v, (Ψ _).2.2 _ (mt (kO u).1 v)]; exact (map_zero (galoisExtendCompletion _)).symm
    obtain ⟨k1, M, k2, k3⟩ := km ⟨⟨s, κ⟩, G⟩
    refine ⟨fun f => k2_rr' _ ?_ ?_, fun φ => (k1 φ).imp fun φ' o => ⟨o.1, seriesOnDisc_fst_eq (g3 φ') (galoisSeries_mem_seriesOnDisc _ (g3 φ)) fun z v => o.2 _ _ (key z v)⟩, M,
      C (cyclotomicScalar (X.res s))⁻¹ * (ex (l (x i₀)) * C (ζ.1 (x i₀)) - 1) ^ 2, mul_mem (by simpa [expSeries_zero₃] using exp_mul_C_mem_exponentialRing (L := l '' O) L.zero_mem (cyclotomicScalar (X.res s))⁻¹) (pow_mem (sub_mem (exp_mul_C_mem_exponentialRing (Set.mem_image_of_mem l (xO i₀)) _) (one_mem _)) 2),
      fun o => ?_, k2, fun i k => ?_⟩
    · rintro _ ⟨u, v, rfl⟩
      exact ⟨_, (kO u).2 v, b u v⟩
    · rintro _ ⟨u, v, rfl⟩
      have w : κ.symm u ∈ O := (kO _).1 ((κ.apply_symm_apply u).symm ▸ v)
      exact ⟨_, ⟨_, w, rfl⟩, by rw [← b _ w, κ.apply_symm_apply]⟩
    · have t := congrArg (coeff 0) (pow_eq_zero_iff two_ne_zero |>.1 ((mul_eq_zero.1 o).resolve_left ((map_ne_zero_iff _ C_injective).2 (inv_ne_zero (cyclotomicScalar_ne_zero _)))))
      rw [map_sub, coeff_mul_C, ex, coeff_rescale] at t
      simp [sub_eq_zero] at t
      exact x0 t
    · obtain ⟨g, u, v⟩ := d (ι i)
      have u' : g ∈ A.LayerAutomorphismSet O := ⟨u.1, NO u.2⟩
      have y := seriesOnDisc_fst_eq (mul_mem (mul_mem (C_mem_seriesOnDisc (cyclotomicScalar (X.res s))) (exp_mem_seriesOnDisc (hl.2 _ (qO s (ι i))))) (sum_mem (t := Finset.univ) fun j _ => mul_mem (R3 (ι i) j) (g3 (M j k))))
        (mul_mem (pow_mem (sub_mem (mul_mem (exp_mem_seriesOnDisc (hl.2 _ (xO i₀))) (C_mem_seriesOnDisc (ζ.1 (x i₀)))) (one_mem _)) 2) (galoisSeries_mem_seriesOnDisc (X.res s) (R3 (ι i) k))) fun z o => by
          have w := q2_row A (V (ι i)) x i₀ qe3 ri2 (Ψ z).2.1 (bz z o _) (d0 z o) fr G st u' v en ch (Ψ _).2.1 (key z o) k
          rw [hΨ z o _ u'.2, hΨ z o _ (xO i₀), ζN _ u.2, one_mul, hq s _ g u' v, mul_comm (ζ.1 _)] at w
          simpa only [Prod.snd_mul, Prod.pow_snd, Pi.pow_apply, Prod.snd_sum, Prod.snd_sub, Prod.snd_one, Pi.sub_apply, Pi.one_apply, Pi.mul_apply, Finset.sum_apply, Function.comp_apply, k3] using w
      simp only [Prod.fst_mul, Prod.pow_fst, Prod.fst_sum, Prod.fst_sub, Prod.fst_one] at y
      have hC : C (cyclotomicScalar (X.res s))⁻¹ * C (cyclotomicScalar (X.res s)) = 1 := by rw [← map_mul, inv_mul_cancel₀ (cyclotomicScalar_ne_zero _), map_one]
      show ∑ j, R (ι i) j * γ0 (M j k) = _ * ex (-l (q s (ι i))) * ga (X.res s) (R (ι i) k)
      generalize ∑ j, R (ι i) j * γ0 (M j k) = S at y
      linear_combination C (cyclotomicScalar (X.res s))⁻¹ * ex (-l (q s (ι i))) * y - S * ex (-l (q s (ι i))) * ex (l (q s (ι i))) * hC - S * he (l (q s (ι i)))
  · obtain ⟨c, o, e⟩ := k2_ind l1 hp (V (ι i)).2.1 L ((O.isClosed_of_isOpen fr.1).isCompact.image_of_continuousOn hl.1.2.1) mf mh f0 h0
      (fun s => l (q s (ι i)) + -l (q s (ι j)) + -l (q s (ι i')) + l (q s (ι j'))) (k2_nr.2 (((k2_nr.1 n1).and (eventually_comap.1 ((k2_fil A).ge ev))).mono fun s ⟨⟨κ, G, _⟩, y⟩ => by
        have y : ex (-l (q s (ι i))) * ex (l (q s (ι j))) * ga (X.res s) f * h = ex (-l (q s (ι i'))) * ex (l (q s (ι j'))) * f * ga (X.res s) h := y ⟨⟨s, κ⟩, G⟩ rfl
        simp only [expSeries_add₂]
        linear_combination ex (l (q s (ι i))) * ex (-l (q s (ι j))) * y - ga (X.res s) f * h * he (l (q s (ι i))) - ga (X.res s) f * h * ex (-l (q s (ι i))) * ex (l (q s (ι i))) * he (l (q s (ι j)))))
    refine (lf.key (ι ∘ ![i, j, i', j']) c o (k2_nr.2 ((k2_nr.1 e).mono fun s y g v => ?_))).imp (fun a => ⟨iι a.1, iι a.2⟩) fun a => ⟨iι a.1, iι a.2⟩
    rw [hq s _ _ (v 0).1 (v 0).2, hq s _ _ (v 1).1 (v 1).2, hq s _ _ (v 2).1 (v 2).2, hq s _ _ (v 3).1 (v 3).2, ← y, sub_eq_add_neg, sub_eq_add_neg]
    rfl
end ProPGrothendieck.HyperbolicCurves
