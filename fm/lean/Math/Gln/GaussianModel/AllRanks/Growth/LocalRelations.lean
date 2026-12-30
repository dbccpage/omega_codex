import Gln.GaussianModel.AllRanks.Growth.PrimeIntervals
import Gln.GaussianModel.AllRanks.Growth.RegularReduction
import Gln.GaussianModel.AllRanks.Growth.StableLatticeRefinement
import Gln.GaussianModel.AllRanks.ShtukaField.Refinements.Congruence

noncomputable section

namespace Grand.Growth

open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology 𝔸 Far Finset Real
open GaussianFoundations.Integers (constants)
open scoped NumberField

section World

variable {τ : Scale} {L : Lin} [World L] (W : AllFields τ L) {n : ℕ} [HasField n] {Y : FarRule L n Unit} {ρ : ℝ} {𝒞 : Counter Y ρ}

variable {W} in
theorem Counter.IsFar.eventually_refine (far : 𝒞.IsFar W) {K} (K0 : 0 < K) (wide : ∀ x ∈ Y.labels, (x.1 : ℝ)⁻¹ ≤ K) : ∃ N ≠ 0, ∀ᶠ g in recedingFilter n, ∀ α : Fin n → 𝓞 (Fld n),
    𝒞.Good W 2 ⟨g, intDir α⟩ → ∀ ξ ≥ 0, ∃ B, ∀ {p : FPrime (Fld n)} {M g' α' V}, Refines N M g g' → FCyclic p p.p M α α' → N < p.p → intDir α' ∈ linearAt g' →
      (∀ η, 𝒞.Low (constants L).incl ((FarPoint.model W ⟨g', intDir α'⟩).scale η)) → PosDiv V → B ≤ ddeg V →
      V ≤ (𝒞.depth / 4 / K * density g * log (p.p : ℕ)) • p.div W (embeddingInAlgebraicClosure₂ n) → 𝒞.Good W 7 ⟨g', intDir α'⟩ ∧
        distAt V (Y.val (constants L).incl ((FarPoint.model W ⟨g, intDir α⟩).scale ξ)) (Y.val (constants L).incl ((FarPoint.model W ⟨g', intDir α'⟩).scale ξ)) ≤ 25 * 𝒞.δ := by
  classical
  have h0 := 𝒞.depth_pos
  have (w : Pos) : Finite {l // (w, l) ∈ Y.labels} := (Y.labels.finite_toSet.preimage (Prod.mk_right_injective w).injOn).to_subtype
  obtain ⟨N, ne, h⟩ := (divisible_ne_zero.and (Y.labels.eventually_all.2 fun x _ =>
    eventually_clusters W (Subtype.val (p := fun l => (x.1, l) ∈ Y.labels)) x.1.2 (half_pos h0))).exists
  refine ⟨N, ne, (Y.labels.eventually_all.2 h).mono fun g h α good ξ ξ0 => ?_⟩
  have r0 := density_pos g
  choose! H h using fun x m => h x m α
  obtain ⟨B, B0, big⟩ := ((eventually_ge_atTop 0).and (Y.labels.eventually_all.2 fun x _ => eventually_ge_atTop (exp ξ * (x.1 * density g) * H x))).exists
  refine ⟨2 * (𝒞.width * B) / 𝒞.δ, fun {p M g' α' V} r c lt lin low v deep le => ?_⟩
  set S := (FarPoint.model W ⟨g, intDir α⟩).scale ξ with eS
  set S' := (FarPoint.model W ⟨g', intDir α'⟩).scale ξ with eS'
  have key (w : Pos) : ∃ T T' : {l // (w, l) ∈ Y.labels} → L.Sub Unit, Akin 𝒞.depth T (S w ·) ∧ Alike T' (S' w ·) ∧
      ∀ l, HasSize (T l) B 0 ∧ distAt V (T' l) (T l) ≤ 𝒞.depth := by
    obtain _ | ⟨⟨l, m⟩⟩ := isEmpty_or_nonempty {l // (w, l) ∈ Y.labels}
    · exact ⟨_, _, ⟨(Below.refl _).mono h0.le, (Below.refl _).mono h0.le⟩, .refl _, isEmptyElim⟩
    have ⟨w0, _⟩ := And.intro w.2 (density_pos g')
    have scale := (levels W).scale_width (l := exp ξ * (w * density g)) (by positivity)
    obtain ⟨T, T', a, b, size, d⟩ := h _ m r c (Nat.not_dvd_of_pos_of_lt (by omega) lt) ((levels W).frame (exp ξ * (w * density g)))
      ((levels W).frame (exp ξ * (w * density g'))) (by rw [scale]; positivity) (by rw [scale, (levels W).scale_width (by positivity), r.density_eq, c.det_eq]; ring)
    rw [scale] at size d
    rw [eS, eS', FarPoint.model_scale, FarPoint.model_scale]
    refine ⟨T, T', a.mono (half_le_self h0.le), b, fun l => ⟨.of_height_le₂ (size l).1 ((size l).2.trans (big _ m)),
      (d (θ := 𝒞.depth / 4) v (by positivity) (le.trans ?_) l).trans (by linarith)⟩⟩
    rw [p.smul_div_eq, p.smul_div_eq]
    refine prime_mono _ p ?_
    grw [← one_le_exp ξ0, ← inv_le_of_inv_le₀ w0 (wide _ m)]; exact le_of_eq (by ring)
  choose U U' akin alike near using key
  let T : FarModel L n := fun w l => if m : (w, l) ∈ Y.labels then U w ⟨l, m⟩ else ⊥
  let T' : FarModel L n := fun w l => if m : (w, l) ∈ Y.labels then U' w ⟨l, m⟩ else ⊥
  have e (w) (l : {l // (w, l) ∈ Y.labels}) : T w l = U w l ∧ T' w l = U' w l := ⟨dite_eq_left l.2, dite_eq_left l.2⟩
  have cl : Close Y.labels 𝒞.depth T S := fun w => by simp only [e]; exact ⟨(akin w).le, (akin w).ge⟩
  have cl' : Close Y.labels 0 T' S' := fun w => by simp only [e]; exact ⟨(alike w).le, (alike w).ge⟩
  simp only [← (e _ _).1, ← (e _ _).2] at near
  have neutral : IsNeutral (constants L).incl := fun _ _ => (constants L).incl_mem
  let A := 𝒞.approx
  have loss := A.loss_le (T := T) neutral v B0 (fun x m => (near x.1 ⟨x.2, m⟩).1) 𝒞.δ_pos deep
  have test := abs_le.1 (A.test_add_loss_le (T := T') (T' := T) (constants L).incl v h0.le fun x m => (near x.1 ⟨x.2, m⟩).2)
  have old := A.test_le_of_close (constants L).incl cl h0.le
  refine ⟨⟨lin, fun η => ⟨low η, (A.test_scale _ η ξ).trans_le ?_⟩⟩, ?_⟩
  · linarith [A.test_le_of_close (constants L).incl cl'.symm le_rfl, (good ξ).le, A.loss_nonneg (constants L).incl v T', 𝒞.mul_depth]
  · grw [distAt_triangle v _ (Y.val (constants L).incl T), distAt_le_dist v, A.dist_le_of_close _ cl.symm h0.le, distAt_comm v,
      distAt_triangle v _ (Y.val (constants L).incl T'), distAt_le_dist v, A.dist_le_of_close _ cl'.symm le_rfl,
      A.distAt_le neutral v h0.le fun x m => (near x.1 ⟨x.2, m⟩).2]
    linarith [A.test_le_of_close (constants L).incl cl'.symm le_rfl, (good ξ).le, (low ξ).le_test, 𝒞.mul_depth, 𝒞.δ_pos]

def Factors.Counts {I : Type} [Fintype I] (F : Factors I Y.sites) (ξ : I → ℝ) (ν η : ℝ) : Prop := ∃ G ∈ generic W n, ∀ Λ : ℕ, ∀ᶠ X in atTop,
  ∀ x : Fin Λ → FarPoint n, (∀ b, Shaped X (x b).g ∧ x b ∈ G) → 1 - rk (univ.inf fun b => F.far W ξ (x b)) ≤ ν + Λ * η

variable {W} in
theorem Factors.Counts.exists_best [NeZero n] {I : Type} [Fintype I] [Nonempty I] {F : Factors I Y.sites} {ξ ν η} (h : F.Counts W ξ ν η) (far : 𝒞.IsFar W) (ξ0 : 0 ≤ ξ)
    (η0 : 0 < η) (slack : 7 + 9 * n ≤ 𝒞.slack) : ∃ Λ : ℕ, Λ * η ≤ ν ∧
    (∃ᶠ X in atTop, ∃ (g : Fin Λ → _) (α : Fin Λ → Fin n → 𝓞 (Fld n)), (∀ b, Shaped X (g b) ∧ α b ≠ 0 ∧ 𝒞.Good W 2 ⟨g b, intDir (α b)⟩) ∧
      1 - rk (univ.inf fun b => F.far W ξ ⟨g b, intDir (α b)⟩) ∈ Set.Icc (2 * Λ * η) (2 * ν)) ∧
    ∀ᶠ X in atTop, ∀ x : Fin (Λ + 1) → FarPoint n, (∀ b, Shaped X (x b).g ∧ 𝒞.Good W 7 (x b)) →
      1 - rk (univ.inf fun b => F.far W ξ (x b)) ≤ (Λ + 1) * (2 * η + (n + 1) * 𝒞.step I) := by
  obtain ⟨G, gen, count⟩ := h
  let Q (Λ : ℕ) := ∃ᶠ X in atTop, ∃ (g : Fin Λ → _) (α : Fin Λ → Fin n → 𝓞 (Fld n)), (∀ b, Shaped X (g b) ∧ α b ≠ 0 ∧ 𝒞.Good W 2 ⟨g b, intDir (α b)⟩ ∧ ⟨g b, intDir (α b)⟩ ∈ G) ∧
    2 * Λ * η ≤ 1 - rk (univ.inf fun b => F.far W ξ ⟨g b, intDir (α b)⟩)
  have few {Λ} (q : Q Λ) : Λ * η ≤ ν := by
    obtain ⟨X, ⟨g, α, a, b⟩, c⟩ := (q.and_eventually (count Λ)).exists
    linarith [c (fun b => ⟨g b, intDir (α b)⟩) fun b => ⟨(a b).1, (a b).2.2.2⟩]
  obtain ⟨Λ, q, no⟩ := Nat.exists_not_and_succ_of_not_zero_of_exists (p := (¬Q ·)) (not_not.2 (.of_forall fun _ => ⟨1, 0, by simp⟩))
    ((exists_nat_gt (ν / η)).imp fun _ l q => l.not_ge ((le_div_iff₀ η0).2 (few q)))
  rw [not_not] at q
  refine ⟨Λ, few q, (q.and_eventually (count Λ)).mono fun X ⟨⟨g, α, a, b⟩, c⟩ => ⟨g, α, fun b => ⟨(a b).1, (a b).2.1, (a b).2.2.1⟩, b,
    by linarith [few q, c (fun b => ⟨g b, intDir (α b)⟩) fun b => ⟨(a b).1, (a b).2.2.2⟩]⟩, ?_⟩
  obtain ⟨K, -, slides⟩ := exists_slides W Y
  obtain ⟨D, le⟩ := Finite.exists_le fun i => exp (ξ i)
  filter_upwards [not_frequently.1 no, slides 𝒞 far, eventually_shaped (eventually_stableRecedingFilter.1 (eventually_most W (far.eventually_good.and gen)))] with X no slides most x h
  obtain ⟨α, a, b⟩ := exists_replace univ (M := fun b => F.far W ξ (x b)) (M' := fun b (α : Fin n → 𝓞 (Fld n)) => F.far W ξ ⟨(x b).g, intDir α⟩)
    (P := fun b α => α ≠ 0 ∧ 𝒞.Good W 2 ⟨(x b).g, intDir α⟩ ∧ ⟨(x b).g, intDir α⟩ ∈ G) fun b _ Z =>
      ((slides _ (h b).1 F ξ D fun i => ⟨one_le_exp (ξ0 i), le i⟩).exists_int (h b).2 (by norm_num) slack
        ((directions_site_ne (x b).g (one_ne_zero (α := Fin n → ℚ))).and (most _ (h b).1 (h b).1.stable)) Z).imp
          fun _ h => ⟨⟨fun z => h.1.1 (by simp [z, FarPoint.site, intDir]), h.1.2⟩, h.2.2⟩
  have := not_le.1 fun l => no ⟨fun b => (x b).g, α, fun b => ⟨(h b).1, a b (mem_univ b)⟩, l⟩
  rw [card_fin] at b
  push_cast at b this; linarith

end World

variable {L : Lin} [World L] [Arith L] {n : ℕ} [HasField n] {I : Type} [Fintype I] {Y : FarRule L n Unit} {ρ θ ν η : ℝ} {𝒞 : Counter Y ρ} {ξ : I → ℝ}

omit [Arith L] in
theorem exists_incl {G : SubField L} {Z : L.Sub Unit} (h : G Z) : ∃ X, G.incl X = Z := (G.range_incl.symm ▸ h : G.incl.range Z).imp fun _ => And.right

omit [Arith L] in
theorem rankExcess_red_inf_le {V : L.Div} {Λ : ℕ} {M M' : Fin Λ → L.Sub Unit} {δ} (h : ∀ b, dist (red V (M b)) (red V (M' b)) ≤ δ) (Z) :
    exc (red V (univ.inf M)) (red V Z) ≤ 2 * (Λ * δ) + (red V).loss (stack M) (diag _ L) + (rk (univ.inf M) - rk (Z ⊓ univ.inf M')) := by
  have d : dist (univ.inf fun b => red V (M b)) (univ.inf fun b => red V (M' b)) ≤ Λ * δ := (dist_finsetInf ..).trans ((sum_le_sum fun b _ => h b).trans (by simp))
  have sub (M : Fin Λ → L.Sub Unit) : red V (univ.inf M) ≤ univ.inf fun b => red V (M b) := Finset.le_inf fun b m => (red V).mono (Finset.inf_le m)
  refine (excess_mono₃ (sub M) ((red V).mono (inf_le_left (b := univ.inf M')))).trans ((excess_triangle₄ ..).trans
    ((add_le_add ((excess_le_dist₂ ..).trans d) (excess_of_ge₂ (((red V).mono inf_le_right).trans (sub M'))).le).trans ?_))
  rw [Spec.rk_eq, Spec.loss, spec_stack, rk_stack]; linarith [abs_le.1 ((abs_rk_sub_le ..).trans d)]

theorem shaped_pt [NeZero n] {H : FarHeight (matrices L) n} {k p ζ Z} (m : p ∈ primesAt H θ ζ k) (half : θ ≤ 2⁻¹) (Z1 : 1 ≤ Z) (vol : Z ^ n = (p.p : ℕ) * exp ζ) :
    Shaped Z (H.pt k).g := by
  have ⟨⟨_, _⟩, _, _⟩ := And.intro (FPrime.mem_window.1 m) (And.intro (H.side_pos k) p.p.2.pos)
  have e : log (Z ^ n) = log (p.p : ℕ) + ζ := by rw [vol, log_mul (by positivity) (by positivity), log_exp]
  rw [H.lattice_eq]
  refine shaped_shrink Z1 ‹_› ?_ ?_ <;> rw [← log_le_log_iff (by positivity) (by positivity)]
  · linarith
  · rw [log_mul two_ne_zero (by positivity)]; linarith [log_two_gt_d9]

namespace Factors

variable (F : Factors I Y.sites)

def _root_.Grand.Growth.Rule.special (Y : FarRule L n Unit) (g : GL (Fin n) 𝔸) (α : Fin n → 𝓞 (Fld n)) (ξ : ℝ) : (legField L n).lin.Sub Unit :=
  Classical.epsilon fun Z => (legField L n).incl Z = Y.val (constants L).incl ((FarPoint.model (matrices L) ⟨g, intDir α⟩).scale ξ)

theorem _root_.Grand.Growth.Rule.incl_special (Y : FarRule L n Unit) (g α ξ) :
    (legField L n).incl (Y.special g α ξ) = Y.val (constants L).incl ((FarPoint.model (matrices L) ⟨g, intDir α⟩).scale ξ) :=
  Classical.epsilon_spec (exists_incl (FarPoint.legField_invariant (Y.invariant_scale ⟨g, intDir α⟩ ξ) fun i => ⟨α i, rfl⟩))

theorem frobOn_special (t g α) : frobOn L n t (F.join fun i => Y.special g α (ξ i)) = F.far (matrices L) (t + ξ ·) ⟨g, intDir α⟩ :=
  (F.map_join ..).trans (congrArg F.join (funext fun i => (congrArg (frob L t ·) (Y.incl_special g α (ξ i))).trans (Y.frob_val ..)))

theorem rk_inf_shift (t : ℝ) {J : Type} (s : Finset J) (x : J → FarPoint n) :
    rk (s.inf fun b => F.far (matrices L) (t + ξ ·) (x b)) = rk (s.inf fun b => F.far (matrices L) ξ (x b)) := by
  choose Z e using fun b i => exists_incl (FarPoint.intClosure_invariant (Y.invariant_scale (x b) (ξ i)))
  have := ((frob L t).toSitedFieldEmbedding.rk_eq (s.inf fun b => F.join (Z b))).trans ((intClosure L).incl.rk_eq _).symm
  simp only [Hom.map_finsetInf, map_join] at this
  simpa only [PartialFieldEmb.toFEmb_apply, e, Rule.frob_val, far, kernel] using this

theorem to_far (H : FarHeight (matrices L) n) {A : (Sht (matrices L) n).Sub Unit} (gives : Y.Gives A) (ξ) :
    H.limit.To (fun k => F.far (matrices L) ξ (H.pt k)) (F.join fun i => H.emb (Sht.flow _ n (ξ i) A)) :=
  .finsetSup fun i _ => H.limit.to_perm _ (gives.to_flow H (ξ i))

variable [NeZero n] [Nonempty I]

theorem eventually_refine (far : 𝒞.IsFar (matrices L)) (slack : 2 ≤ 𝒞.slack) {K} (K0 : 0 < K) (wide : ∀ x ∈ Y.labels, (x.1 : ℝ)⁻¹ ≤ K) (θ0 : 0 < θ)
    (thin : fdeg n * θ ≤ 𝒞.depth / 4 / K) : ∀ᶠ X in atTop, ∀ g (α : Fin n → 𝓞 (Fld n)), Shaped X g → α ≠ 0 → 𝒞.Good (matrices L) 2 ⟨g, intDir α⟩ → ∀ ξ ≥ 0,
    ∀ᶠ p : FPrime (Fld n) in cofinite, ∀ Z > 0, Z ^ n = (p.p : ℕ) * X ^ n → ∃ x : FarPoint n, Shaped Z x.g ∧ 𝒞.Good (matrices L) 7 x ∧
      dist (red (depthAt L θ (log (X ^ n)) p) (F.far (matrices L) ξ ⟨g, intDir α⟩)) (red _ (F.far (matrices L) ξ x)) ≤ 𝒞.step I := by
  obtain ⟨N, ne, clusters⟩ := far.eventually_refine K0 wide
  filter_upwards [eventually_shaped clusters, eventually_forall_ge_atTop.2 (eventually_shaped far.eventually_low)] with X clusters low g α s nz good ξ ξ0
  choose B near using fun i => clusters g s α good (ξ i) (ξ0 i)
  filter_upwards [FPrime.tendsto_p.eventually_gt_atTop N, s.eventually_refines ne good.linear nz,
    eventually_all.2 fun i => (tendsto_depthAt (L := L) θ0 (log (X ^ n))).eventually_ge_atTop (B i)] with p big refines deep Z Z0 vol
  obtain ⟨M, g', α', r, c, lin, shaped⟩ := refines
  have ⟨_, _, _, _⟩ := And.intro s.pos (And.intro 𝒞.δ_pos (And.intro (density_pos g) (unit_pos I 𝒞.ρ_pos)))
  have v := posDiv_depthAt (L := L) θ0 (log (X ^ n)) p
  replace near (i) := near i r ⟨⟨1, by simp⟩, c.1, c.2.1, c.2.2⟩ big lin (low Z (le_of_pow_le_pow_left₀ (NeZero.ne n) Z0.le (vol ▸ le_mul_of_one_le_left (by positivity) (mod_cast p.p.2.pos))) _
    (shaped Z Z0 vol) (shaped Z Z0 vol).stable _ lin) v (deep i) (depthAt_le (by grw [exp_log (by positivity), ← thin, s.le_density]) p)
  exact ⟨⟨g', intDir α'⟩, shaped Z Z0 vol, (near (Classical.arbitrary I)).1, (F.distAt_le v (fun _ => Y.on_val ..) (fun _ => Y.on_val ..)
    (fun i => by linarith [(good (ξ i)).corank' slack]) 𝒞.ρ_pos fun i => (near i).2).trans (by unfold Counter.step; gcongr; linarith)⟩

variable (H : FarHeight (matrices L) n) [IsSmall H] {F}

theorem Counts.exists_relations (h : F.Counts (matrices L) ξ ν η) {A : (Sht (matrices L) n).Sub Unit} (gives : Y.Gives A) (far : 𝒞.IsFar (matrices L)) (ξ0 : 0 ≤ ξ)
    (η0 : 0 < η) (slack : 7 + 9 * n ≤ 𝒞.slack) (fine : (ν + η) * ((n + 3) * 𝒞.step I) ≤ η ^ 2) {K} (K0 : 0 < K) (wide : ∀ x ∈ Y.labels, (x.1 : ℝ)⁻¹ ≤ K)
    (θ0 : 0 < θ) (half : θ ≤ 2⁻¹) (thin : fdeg n * θ ≤ 𝒞.depth / 4 / K) : ∃ Λ : ℕ, Λ * η ≤ ν ∧ ∃ᶠ ζ in atTop, ∃ (X : _) (g : Fin Λ → _) (α : Fin Λ → Fin n → 𝓞 (Fld n)),
      (∀ b, Shaped X (g b) ∧ 𝒞.Good (matrices L) 2 ⟨g b, intDir (α b)⟩) ∧ letI Z := univ.inf fun b => F.join fun i => Y.special (g b) (α b) (ξ i)
      1 - rk Z ≤ 2 * ν ∧ ∀ t ≥ 0, exc (red (window H θ ζ) (H.diag (frobOn L n t Z))) (red _ (F.join fun i => H.emb (Sht.flow _ n (t + ξ i) A))) ≤ 4 * η := by
  obtain ⟨Λ, few, often, best⟩ := h.exists_best far ξ0 η0 slack
  have n0 := n.cast_nonneg (α := ℝ)
  refine ⟨Λ, few, (tendsto_log_atTop.comp (tendsto_pow_atTop (NeZero.ne n))).frequently (often.mp ?_)⟩
  filter_upwards [eventually_gt_atTop 0, F.eventually_refine far (by linarith) K0 wide θ0 thin] with X X0 refines ⟨g, α, old, lo, hi⟩
  have image (t) : frobOn L n t (univ.inf fun b => F.join fun i => Y.special (g b) (α b) (ξ i)) = univ.inf fun b => F.far (matrices L) (t + ξ ·) ⟨g b, intDir (α b)⟩ := by
    simp only [Hom.map_finsetInf, frobOn_special]
  refine ⟨X, g, α, fun b => ⟨(old b).1, (old b).2.2⟩, by rwa [← (frobOn L n 0).rk_eq, image, rk_inf_shift], fun t t0 => ?_⟩
  rw [← F.rk_inf_shift t] at lo
  rw [image]
  refine rankExcess_red_window_le θ0 (H.to_diag _) (F.to_far H gives (t + ξ ·)) ?_
  have side : Tendsto (fun p : FPrime (Fld n) => ((p.p : ℕ) * X ^ n) ^ (n : ℝ)⁻¹) cofinite atTop :=
    (tendsto_rpow_atTop (by have := NeZero.pos n; positivity)).comp ((tendsto_natCast_atTop_atTop.comp FPrime.tendsto_p).atTop_mul_const (by positivity))
  filter_upwards [H.tendsto.eventually far.eventually_good, eventually_primesAt H (side.eventually (best.and (eventually_ge_atTop 1))) θ (log (X ^ n)),
    eventually_primesAt H ((eventually_all.2 fun b => refines _ _ (old b).1 (old b).2.1 (old b).2.2 (t + ξ ·) fun i => add_nonneg t0 (ξ0 i)).and
      (eventually_loss_lt (FPrime.divisors (matrices L) (embeddingInAlgebraicClosure₂ n)) (stack fun b => F.far (matrices L) (t + ξ ·) ⟨g b, intDir (α b)⟩) (diag _ L) η0
        (by positivity : 0 < θ * exp (log (X ^ n)) * log 2))) θ (log (X ^ n))] with k good a b p m
  obtain ⟨⟨best, Z1⟩, refines, loss⟩ := And.intro (a p m) (b p m)
  have vol : (((p.p : ℕ) * X ^ n) ^ (n : ℝ)⁻¹) ^ n = (p.p : ℕ) * X ^ n := rpow_inv_natCast_pow (by positivity) (NeZero.ne n)
  choose x shaped good' near using fun b => refines b _ (one_pos.trans_le Z1) vol
  replace best := best (Fin.cons (H.pt k) x) (Fin.cases ⟨shaped_pt (ζ := log (X ^ n)) m half Z1 (by rw [vol, exp_log (by positivity)]), good.mono (by norm_num)⟩ fun b => ⟨shaped b, good' b⟩)
  rw [← F.rk_inf_shift t, Fin.univ_succ, inf_cons, inf_map] at best
  simp only [Function.comp_def, Function.Embedding.coeFn_mk, Fin.cons_zero, Fin.cons_succ] at best
  replace loss : (red (depthAt L θ (log (X ^ n)) p)).loss _ _ < η := loss _ (by gcongr; exact mod_cast p.p.2.two_le)
  have s0 : 0 ≤ 𝒞.step I := mul_nonneg (mul_nonneg (by linarith) 𝒞.δ_pos.le) (unit_pos I 𝒞.ρ_pos).le
  grw [← few] at fine
  replace fine : (Λ + 1) * ((n + 3) * 𝒞.step I) ≤ η := le_of_mul_le_mul_left (by linarith only [fine]) η0
  exact (rankExcess_red_inf_le near _).trans (by linarith only [fine, loss, best, lo, s0])

end Factors

end Grand.Growth
