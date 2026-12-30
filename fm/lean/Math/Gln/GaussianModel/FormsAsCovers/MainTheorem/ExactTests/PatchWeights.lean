import Gln.GaussianModel.FormsAsCovers.MainTheorem.ExactTests.Patch
import Gln.GaussianModel.FormsAsCovers.MainTheorem.ExactTests.WallAtDepth

noncomputable section
namespace FormsAsCovers.Summit.Exact
open Filter Topology FormsAsCovers.Near FormsAsCovers.Near.Arch FormsAsCovers.Tests FormsAsCovers.Tests.Space FormsAsCovers.Tests.Sheaves
open FormsAsCovers.Infinity.True.Wall (Data Scale)
open FormsAsCovers.Near.Copy (whole isWhole)
open Grand.Limit (Divisors IsConvex)
open MvPolynomial (X rename)
variable {P Y : Type} {z W G D : P → ℝ} {Θ : Tests.Poly P} {κ : TheoryConstantsCost} {m i : ℕ}

@[simp] theorem patch_f (π : Patches P) : (patch π i).f = π.w i := rfl

@[simp] theorem patch_e (π : Patches P) : (patch π i).e = π.e i := rfl

variable [Divisors P]

structure IsFine (S : Data (whole P)) (π : Patches P) (D : P → ℝ) (i : ℕ) : Prop where
  weighs : ∃ H ∈ S.F.Tame, ∀ σ : ℝ → ℝ, LocallyLipschitz σ → (∀ t, |σ t| ≤ 1) → NearConvex (whole P) S.F.z S.W {p | 0 < π.e i p} (H + σ ∘ π.w i * (D ⊓ π.e i))
  heavy : NearWeighs (whole P) S.F.z S.W (π.e i) (π.w i) (π.e i)
  inner : D ⊓ ((π.e i - (4⁻¹ : ℝ) • (S.W ⊔ 0)) ⊔ 0) ∈ S.F.Tame
  tame : (patch π i).pieces S.W D ⊆ S.F.Tame
  sharp : S.IsEdge (π.G i) (π.Θ i) → ∃ b > 0, ∃ c > 0, c ≤ 1 ∧
    ∀ s > 0, ∀ᶠ x in S.late, x.T.Dom s S.F.z → NormOn x.T (fun M => x.T.Kills (c • π.G i) M ∧ KilledByDominatedDivisor x.T c (S.deep x.l) M) (π.Θ i) (b * s)

open NumberField FormsAsCovers.Near.Copy in
theorem eventually_isFine {n j N d : ℕ} [Grand.HasField n] [IsPrincipalIdealRing (𝓞 (Grand.Fld n))] [NeZero n] {pr : P → Graph.Pair n} {ε δ t l K u}
    {T : Tubes j N d pr W D ε δ t l} (real : Infinity.True.Tubes.IsTrue K T u) (f : Parts n δ) (U : Flat.IsUnits fun p => (pr p).chain) (concavity : IsConvex (-W)) (C L)
    (div : ∀ i, (patch ((T.copies f isWhole 0).patches (Infinity.True.Tubes.polyOf u)) i).pieces W D ⊆ (whole P).Div) :
    ∀ᶠ H in Infinity.Polar.large P, ∀ S : Data (whole P), S.F.z = (fun p => (pr p).chain.z) → S.F.H = H → S.F.C = C → S.K = L → S.W = W →
      ∀ i, IsFine S ((T.copies f isWhole 0).patches (Infinity.True.Tubes.polyOf u)) D i := by
  obtain ⟨c, close⟩ := real.close
  have pos p := (pr p).chain.z_nonneg
  have up (q : Many n P j) := le_mul_of_one_le_left (pos q.2) (one_le_pow₀ (n := j) q.1.one_le)
  have tube := isTube_congr (isTube_mono (fun _ => Grand.Chain.z_nonneg _) (fun q => (Grand.Chain.smul_z ..).trans_le (up q)) T.data.tube)
    (u _).2 (u _).2 (.of_forall fun _ q _ _ => (max_le_iff.1 (close q)).1) (.of_forall fun _ q _ _ => (max_le_iff.1 (close q)).2) fun _ _ => rfl
  obtain ⟨H₀, dH, weighs⟩ := tube.weighs_inf
  obtain ⟨H₂, d₂, heavy⟩ := tube.weighs
  obtain ⟨H₁, cH, edge⟩ := Infinity.True.Wall.exists_sharp (Y := whole P) tube.edge real.thom ⟨Many.convex (convex_z U) le_rfl, fun q => (pos _).trans (up q), Many.convex_snd concavity⟩ C L
  let π := T.copies f isWhole 0
  have copies {v} (d : v ∈ (whole (Many n P j)).Div) := Infinity.True.Wall.eventually_tame isWhole (Set.range_subset_iff.2 fun i => (π.copy i).div d) (Set.countable_range _)
  filter_upwards [copies dH, copies (Space.mem_div cH), Infinity.True.Wall.eventually_tame isWhole (Set.iUnion_subset div) (Set.countable_iUnion fun _ => by simp [Term.pieces]),
    copies (inf_div tube.div.1 (sup_div (sub_mem tube.div.2 (Submodule.smul_mem _ (4⁻¹ : ℝ) (sup_div (div_of_concave (V := (W ·.2)) (Many.convex_snd concavity)) (zero_mem _)))) (zero_mem _)))]
    with H t₀ t₁ t₂ t₃ S ez eH eC eK eW i
  obtain ⟨e, pe, -, ee⟩ := π.fibre i
  refine ⟨⟨_, t₀ _ eH ⟨i, rfl⟩, fun σ lip le => ?_⟩, ⟨_, (π.copy i).div d₂, fun σ le => by
    rw [ez, eW]; exact Infinity.True.Wall.near_copy (π.copy i) pe pos ee (heavy (.mk _ (LocallyLipschitz.comp σ.2 ((f.gentle i).smooth.of_le one_le_two).locallyLipschitz)) fun _ => le _)⟩,
    by rw [eW]; exact t₃ _ eH ⟨i, rfl⟩, by rw [eW]; exact Set.iUnion_subset_iff.1 (t₂ _ eH) i,
    fun h => edge S (π.copy i) pe (ee.trans (congrArg (e • ·) ez.symm)) eW.symm eC eK (t₁ _ eH ⟨i, rfl⟩) h.infinity⟩
  rw [ez, eW]
  exact Infinity.True.Wall.near_copy (π.copy i) pe pos ee (weighs (.mk _ (lip.comp ((f.gentle i).smooth.of_le one_le_two).locallyLipschitz)) fun _ => le _)

theorem exists_bounded {F : Infinity.Norm.Setup (whole P)} (mem : Θ ∈ F.polys) : ∃ B, Bounded F Θ B := by
  induction mem using Algebra.adjoin_induction with
  | mem _ h => obtain ⟨u, ⟨R, p, d⟩, rfl⟩ := h; exact ⟨_, bounded_X (d.mono (lt_add_one R).le) (by positivity)⟩
  | algebraMap c => exact ⟨|c|, Subalgebra.algebraMap_mem _ c, abs_nonneg c, .of_forall fun _ => by simpa using normLE_const c⟩
  | add _ _ _ _ a b => exact ⟨_, a.choose_spec.add b.choose_spec⟩
  | mul _ _ _ _ a b => exact ⟨_, a.choose_spec.mul b.choose_spec⟩

variable {S : Data (whole P)} {π : Patches P} (h : IsPatch S π m i) (fine : IsFine S π D i) (dD : D ∈ (whole P).Div) (pD : 0 ≤ D) (half : ∀ p, 2 * D p ≤ max (S.W p) 0)
include h fine dD pD half

theorem IsPatch.exists_frozen : ∃ b > 0, ∀ (n : ℕ) (c : ℝ), ∀ᶠ x : Scale P in S.late, ∀ᶠ δ in 𝓝[>] 0, ∀ {a χ M}, x.T.IsTest (fun _ => True) a χ →
    x.T.LiesOn ((patch π i).heart S.W n c ⊓ S.deep x.l) M →
      |x.T.op (π.cycle D i) χ M - c * x.T.op (X D * π.Θ i) χ M| ≤ b / (n + 1) * a * (x.T.mass M + Near.slope x.T δ M S.F.z) := by
  obtain ⟨H, tame, weighs⟩ := fine.weighs
  obtain ⟨⟨A, pA, degree⟩, B, -, pB, norm⟩ := And.intro (S.exists_degree tame) (exists_bounded h.edge.mem)
  refine ⟨2 * A * B + 1, by positivity, fun n c => ?_⟩
  obtain ⟨r, pr, er⟩ : ∃ r > (0 : ℝ), r = (n + 1) / 2 := ⟨_, by positivity, rfl⟩
  let σ (t : ℝ) := max (min (r * (t - c)) 1) (-1)
  have one t : |σ t| ≤ 1 := abs_le.2 ⟨le_max_right .., max_le (min_le_right ..) (by simp)⟩
  have lip : LocallyLipschitz σ := ((ContDiff.locallyLipschitz (𝕂 := ℝ) (by fun_prop)).min_const 1).max_const _
  have first := h.valid.first dD pD; have de : π.e i ∈ _ := h.valid.3.1; have := h.valid.ramp_mem_div S.band.dW; have := S.band.dW; have := h.valid.3.1
  have dv : σ ∘ π.w i * (D ⊓ π.e i) ∈ (whole P).Div := by
    convert (show r • ((patch π i).first D - c • (D ⊓ π.e i)) ⊓ (D ⊓ π.e i) ⊔ -(D ⊓ π.e i) ∈ (whole P).Div by divisor) using 1
    ext p
    have : 0 ≤ min (D p) (π.e i p) := le_inf pD h.valid.1 p
    dsimp [σ, Term.first]; rw [max_mul_of_nonneg _ _ this, min_mul_of_nonneg _ _ this]; ring_nf
  have dF : (patch π i).heart S.W n c ∈ (whole P).Div := by unfold Term.heart; divisor
  filter_upwards [degree de dv (weighs σ lip one) (by convert weighs (-σ) lip.neg (by simpa using one) using 1; ext; simp [sub_eq_add_neg]), S.theories norm,
    S.rich (((Times.of (Θ := π.Θ i) first).sub ((Times.of dD).smul c)).op_eq ((Times.of dv).smul r⁻¹) dF fun p q => by
      obtain ⟨pW, e, w⟩ : _ ∧ S.W p < 2 * π.e i p ∧ (n + 1) * |π.w i p - c| < 2 := Term.of_heart q
      have := abs_le.1 (show |r * (π.w i p - c)| ≤ 1 by rw [abs_mul, abs_of_pos pr, er]; linarith)
      dsimp [σ, Term.first]
      rw [min_eq_left this.2, max_eq_left this.1, min_eq_left (by linarith [(half p).trans_eq (max_eq_left pW.le)])]; field_simp)] with x degree norm eq
  refine degree.mono fun δ degree a χ M t on => ?_
  have := eq t (on.mono fun _ _ => min_le_left ..)
  simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at this
  refine (congrArg abs this).trans_le ?_
  have := t.nonneg; have := add_nonneg (x.T.mass_nonneg M) (slope_nonneg (T := x.T) (δ := δ) (M := M) (z := S.F.z))
  grw [abs_mul, op_mul, degree M (x.T.op (π.Θ i) χ) _ (on.of_le 8 fun p q => by
    have := (Term.of_heart (lt_min_iff.1 q).1).1
    exact (min_le_min ((min_le_left ..).trans (sub_le_self _ (mul_pos four_pos this).le)) (le_mul_of_one_le_left (lt_min_iff.1 q).2.le (by simp))).trans
      (mul_min_of_nonneg (a := (8 : ℝ)) _ _ (by simp)).ge)
    (norm thick_top t).2 fun _ => (norm thick_top t).le trivial, abs_of_pos (inv_pos.2 pr), er, ← (lt_add_one (2 * A * B)).le]; apply le_of_eq; field_simp

end FormsAsCovers.Summit.Exact
