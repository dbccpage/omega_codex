import Gln.GaussianModel.FiniteCovers.Algebraicity.SeesawBundles.DiagonalSlices
open scoped FiniteCoverTheory.Flags

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace FiniteCoverTheory.DivisibilityMarkings.Av.BestSubbundle
open GaussianFoundations (Lin World Sheaves Places PrimeDivisors)
open GaussianFoundations.Flag (extendedHeight)
open Host FiniteCoverTheory.Flags Filter Topology NeutralBundleDegrees Surface
open scoped ENNReal
variable {W : Lin} [World W] [Sheaves W] [Places W] {𝒟 : PrimeDivisors W Nat.Primes} {G : Type} {K : Cells 𝒟 G} [inst : Terms W K] [Group G] [Fintype G]
  {φ : GaussianFoundations.Flag.Map (W.Sub Unit) (W.Sub Unit)} {ψ : GaussianFoundations.Flag.Map (W.Sub Unit) (W.Sub Unit)} {L : ℕ × G → GaussianFoundations.Flag (W.Sub Unit)} {E : ℕ × G → GaussianFoundations.Flag (W.Sub Unit)} {C C' : ℕ × G → GaussianFoundations.Flag (W.Sub Unit)} {c c' : GaussianFoundations.Flag (W.Sub Unit)}
  {fixed : Set (GaussianFoundations.Flag (W.Sub Unit))} {S : Finset ℕ} {e η s R β : ℝ} {Good : ℕ → Prop}

theorem splitting_of_iso (g : Gated φ ψ fixed c L E) (mC : IsMarking K.Split C) (mL : IsMarking K.Split L) (mE : IsMarking K.Split E)
    (mem : ∀ v, C v ∈ fixed) (n : ∀ v, Neutral (C v)) (n' : Neutral c') (cen : ∀ v, Central c c' (C v)) (s0 : 0 ≤ s) {χ : GaussianFoundations.Flag.Map (W.Sub Unit) (W.Sub Unit)} (h : IsEmb χ)
    (hc : GaussianFoundations.Flag.map (GaussianFoundations.Flag.map c φ) χ = GaussianFoundations.Flag.map c φ) (near : (mass fun v =>
      dist (GaussianFoundations.Flag.map ((s : ℝ) • C v) φ + E v) (GaussianFoundations.Flag.map (GaussianFoundations.Flag.map ((s : ℝ) • C v) φ + GaussianFoundations.Flag.map (L v) ψ) χ)) ≤ η) :
    Splitting φ ψ L E (fun v => ((s : ℝ) • C v)) (2 * η) := fun z t => by
  have l := g.prod.left.embed.toIsSpec
  have r := g.prod.right.embed.toIsSpec
  have sum (x c : GaussianFoundations.Flag (W.Sub Unit)) (y : GaussianFoundations.Flag (W.Sub Unit)) : (GaussianFoundations.Flag.map (x + c : GaussianFoundations.Flag _) φ + GaussianFoundations.Flag.map y ψ) = ((GaussianFoundations.Flag.map x φ + GaussianFoundations.Flag.map y ψ) + GaussianFoundations.Flag.map c φ) := by
    simpa [GaussianFoundations.Flag.map_zero _] using ((indep g.prod).map_add_map_add_map_add_map x c y 0).symm
  have ms := mC.map (@HSMul.hSMul ℝ (GaussianFoundations.Flag _) _ instHSMul s)
  have m₁ := (ms.push g.prod.left).map₂ mE (@HAdd.hAdd (GaussianFoundations.Flag _) _ _ instHAdd)
  have m₂ := ms.prod mL g.prod
  have a := (dist_average_le₂ m₁ (m₂.push h)).trans near
  rw [av_map_of_isEmb h m₂, averageProd g.prod ms mL] at a
  obtain ⟨S, zero⟩ := (mC.map₂ mL Prod.mk rfl).supp
  have mb := isMarking_over (G := G) K.Split S fun _ => (1 : ℝ)
  have m₃ := ms.map₂ mb fun x b => (x + ((b : ℝ) • c) : GaussianFoundations.Flag _)
  have m₄ := m₃.prod mL g.prod
  have b := (dist_average_le₂ m₄ (m₄.push h)).trans <| le_trans (mass_le_mass (m₄.supp_dist (m₄.push h))
    (m₁.supp_dist (m₂.push h)) fun v => by
      split_ifs with k
      · obtain ⟨Γ, γ, γL, γc⟩ := g.gate v
        have e := (indep g.prod).map_add_map_add_map_add_map ((s : ℝ) • C v) c 0 (L v)
        simp only [GaussianFoundations.Flag.map_zero _, FiniteCoverTheory.Flags.coneAdd_zero₂, FiniteCoverTheory.Flags.flag_zero_add] at e
        have e' := congrArg (GaussianFoundations.Flag.map · Γ) (e.trans (sum ..))
        simp only [γ.embed.map_add, γL, γc c (.inl rfl), g.graded, show GaussianFoundations.Flag.map (GaussianFoundations.Flag.map ((s : ℝ) • C v) φ) Γ = GaussianFoundations.Flag.map ((s : ℝ) • C v) φ by
          rw [map_smul_of_isSpec l, map_smul_of_isSpec γ.embed.toIsSpec, γc _ (.inr (mem v))]] at e'
        rw [e] at e'
        rw [GaussianFoundations.Flag.one_smul]
        nth_rw 1 [e']
        rw [sum, h.embed.map_add, hc]
        exact (dist_coneAdd_le₂ ..).trans_eq (by rw [dist_self, add_zero])
      · simp [Prod.mk_eq_zero.1 (zero v k), GaussianFoundations.Flag.map_zero _, GaussianFoundations.Flag.map_zero _, GaussianFoundations.Flag.map_zero _]) near
  rw [av_map_of_isEmb h m₄, averageProd g.prod m₃ mL, av_add_smul ms mb (fun _ => by positivity) (fun v => neutral_dil s0 (n v)) g.neutral_c n'
    (cen (0, 1)).opposite fun v => ((cen v).dil s0).eq] at b
  generalize mass (G := G) _ = k at b
  generalize (av fun v => ((s : ℝ) • C v)) = y at a b ⊢
  have d := GaussianFoundations.Flag.excess_add_le (GaussianFoundations.Flag.map y φ + GaussianFoundations.Flag.map z ψ) (GaussianFoundations.Flag.map ((k : ℝ) • c) φ) (GaussianFoundations.Flag.map (GaussianFoundations.Flag.map y φ + GaussianFoundations.Flag.map (av L) ψ) χ) (GaussianFoundations.Flag.map ((k : ℝ) • c) φ) t 0
  nth_rw 2 [sum] at b
  rw [h.embed.map_add, map_smul_of_isSpec l, map_smul_of_isSpec h.embed.toIsSpec, hc, ← map_smul_of_isSpec l] at b
  rw [gap_self, add_zero, add_zero, ← sum] at d
  have u := (call_le_add total_eq (GaussianFoundations.Flag.map (y + ((k : ℝ) • c)) φ + GaussianFoundations.Flag.map (av L) ψ) (GaussianFoundations.Flag.map (y + ((k : ℝ) • c)) φ + GaussianFoundations.Flag.map z ψ) _ _ t).trans
    (add_le_add_three d b le_rfl)
  rw [call_sum (indep g.prod), dist_self] at u
  have w := call_le_add total_eq (GaussianFoundations.Flag.map (GaussianFoundations.Flag.map y φ + GaussianFoundations.Flag.map (av L) ψ) χ) (GaussianFoundations.Flag.map y φ + GaussianFoundations.Flag.map z ψ)
    (av fun v => (GaussianFoundations.Flag.map ((s : ℝ) • C v) φ + E v)) (GaussianFoundations.Flag.map y φ + GaussianFoundations.Flag.map z ψ) t
  rw [dist_self, dist_comm] at w
  linarith

theorem Splitting.squash (h : Splitting φ ψ L E (fun v => ((s : ℝ) • C v)) e) (p : IsProd φ ψ) (mC : MarkedAt K.Split Good S C)
    (mE : IsMarking K.Split E) (tails : Tails C R η) (s0 : 0 ≤ s) (β0 : 0 < β) :
    Splitting φ ψ L E (fun v => ((β⁻¹ * s : ℝ) • squash S R β C v)) (e + 2 * s * η) := fun z t => by
  have ms := mC.isMarking.map (@HSMul.hSMul ℝ (GaussianFoundations.Flag _) _ instHSMul s)
  have mc := (mC.clip tails.1).isMarking.map (@HSMul.hSMul ℝ (GaussianFoundations.Flag _) _ instHSMul s)
  have mb := (isMarking_over (G := G) K.Split S fun _ => -R).map (s * ·)
  have m {C : ℕ × G → GaussianFoundations.Flag (W.Sub Unit)} (m : IsMarking K.Split C) := (m.push p.left).map₂ mE (@HAdd.hAdd (GaussianFoundations.Flag _) _ _ instHAdd)
  have d : (mass fun v => dist ((s : ℝ) • C v) ((s : ℝ) • clip (C v) (-R) R)) ≤ s * η := by
    simp only [dist_dil_all, max_eq_left s0, mass_const_mul]
    exact mul_le_mul_of_nonneg_left tails.2 s0
  have le (x y : GaussianFoundations.Flag (W.Sub Unit)) (w) : dist (GaussianFoundations.Flag.map x φ + w : GaussianFoundations.Flag _) (GaussianFoundations.Flag.map y φ + w : GaussianFoundations.Flag _) ≤ dist x y :=
    (dist_coneAdd_le₂ ..).trans_eq (by rw [dist_self, add_zero, p.left.embed.dist_map])
  simp only [Av.squash, GaussianFoundations.Flag.smul_smul _ (by positivity : 0 ≤ β⁻¹ * s) β0.le, show β⁻¹ * s * β = s by field_simp, GaussianFoundations.Flag.smul_shift _ s0,
    GaussianFoundations.Flag.map_shift, GaussianFoundations.Flag.shift_add]
  rw [average_shift (m mc) mb, average_shift mc mb, GaussianFoundations.Flag.map_shift, GaussianFoundations.Flag.shift_add, call_shift]
  have := (h z t).trans (add_le_add_left ((call_le_add total_eq _ _ _ _ t).trans (add_le_add_three le_rfl
    ((dist_average_le₂ (m ms) (m mc)).trans ((mass_le_mass ((m ms).supp_dist (m mc)) (ms.supp_dist mc) fun v => le ..).trans d))
    ((le ..).trans ((dist_average_le₂ ms mc).trans d)))) e)
  linarith

theorem agree_squash {Q : Surface K} {v σ} (h : Q.Agree v C C' σ η) (m : MarkedAt K.Split Good S C) (m' : MarkedAt K.Split Good S C')
    (t : Tails C R η) (t' : Tails C' R η) (β0 : 0 < β) : Q.Agree v (squash S R β C) (squash S R β C') σ (β * (η + η + η)) := fun s s0 => by
  have g := (fibreAt (Q.place v)).grade_red
  have near {C : ℕ × G → GaussianFoundations.Flag (W.Sub Unit)} (m : MarkedAt K.Split Good S C) (t : Tails C R η) :=
    (dist_map_le_of_isSpec g _ _).trans ((dist_translateAverage_le m.isMarking (m.clip t.1).isMarking (mul_pos s0 β0) σ).trans t.2)
  simp only [translateAverage_squash m t.1 β0 s0, translateAverage_squash m' t.1 β0 s0, map_smul_of_isSpec g, map_shift_of_isSpec g, dist_dil_all, dist_shift, max_eq_left β0.le]
  exact mul_le_mul_of_nonneg_left ((dist_triangle4 ..).trans (add_le_add_three ((dist_comm ..).trans_le (near m t))
    (h _ (mul_pos s0 β0)) (near m' t'))) β0.le

omit inst in
theorem squash_mem {D : CompleteSublattice (W.Sub Unit)} (β0 : 0 < β) (h : ∀ v t, right ((C v) t) ∈ D) (v t) :
    right ((squash S R β C v) t) ∈ D := by
  rw [squash, GaussianFoundations.Flag.smul_apply _ β0, GaussianFoundations.Flag.shift_apply]
  generalize t / β - _ = u
  rw [clip_apply₂]
  split_ifs
  exacts [by rw [GaussianFoundations.Flag.Map.top]; exact D.top_mem, h .., by rw [GaussianFoundations.Flag.Map.bot]; exact D.bot_mem]

theorem exists_simple (emb : IsEmb ψ) (mE : IsMarking K.Split E) {z z' μ : GaussianFoundations.Flag (W.Sub Unit)} {a b d : ℝ} (fin : height z ≠ ∞) (l : GaussianFoundations.Flag.mean z = 0) (s0 : 0 ≤ s)
    (lo : GaussianFoundations.Flag.shift z (-s) ≤ z') (hi : z' ≤ GaussianFoundations.Flag.shift z s) (ha : dist z μ < a) (hb : dist z' μ < b)
    (hd : GaussianFoundations.Flag.pair z μ - (loc E (GaussianFoundations.Flag.map z ψ) - (height z).toReal) < d) : ∃ y : GaussianFoundations.Flag (W.Sub Unit), GaussianFoundations.Flag.IsFinite y ∧ (∀ x, extendedHeight (DFunLike.coe (F := GaussianFoundations.Flag _) y x) ≠ ∞) ∧
      GaussianFoundations.Flag.mean y = 0 ∧ dist y μ ≤ a ∧ dist μ (clamp y μ s) ≤ b ∧ GaussianFoundations.Flag.pair y μ - deg E (GaussianFoundations.Flag.map y ψ) ≤ d := by
  have t : Tendsto (fun y => y) (𝓝 z) (𝓝 z) := tendsto_id
  have cl : Continuous (loc E) := (LipschitzWith.of_dist_le' fun x y => (abs_loc_sub_right mE x y).trans_eq (mul_comm ..)).continuous
  have A := (t.dist (tendsto_const_nhds (x := μ))).eventually_le_const ha
  have B := ((show Continuous fun y => dist μ (clamp y μ s) by unfold clamp; fun_prop).tendsto z).eventually_le_const
    ((dist_clamp_le s0 lo hi μ).trans_lt hb)
  have D := ((continuous_id.pair (continuous_const (y := μ))).sub ((cl.comp (continuous_map_of_isSpec emb.embed.toIsSpec)).sub
    (continuous_const (y := (height z).toReal))) |>.tendsto z).eventually_le_const hd
  obtain ⟨ε, ε0, near⟩ := Metric.nhds_basis_closedBall.eventually_iff.1 (A.and (B.and D))
  obtain ⟨y, simple, close, mean, le, -⟩ := z.exists_isFinite ε0
  obtain ⟨A, B, D⟩ := @near (y) close
  replace le : height ((y) : GaussianFoundations.Flag (W.Sub Unit)) ≤ height z := by rwa [height_eq_val, height_eq_val]
  have f := ne_top_of_le_ne_top fin le
  refine ⟨(y), simple, fun x => GaussianFoundations.Flag.eheight_ne_top.2 ((simple.simple_of_height ((height_eq_val _).symm.trans_ne f)).2 x),
    mean.trans l, A, B, le_trans ?_ D⟩
  rw [deg, height_map_of_isEmb emb]
  exact sub_le_sub_left (sub_le_sub_left (ENNReal.toReal_mono fin le) _) _

end FiniteCoverTheory.DivisibilityMarkings.Av.BestSubbundle
