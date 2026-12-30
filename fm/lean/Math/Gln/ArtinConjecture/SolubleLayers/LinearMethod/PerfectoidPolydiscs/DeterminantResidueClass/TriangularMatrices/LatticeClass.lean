import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PerfectoidPolydiscs.DeterminantResidueClass.TriangularMatrices.DlogResidueTheorem
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PerfectoidPolydiscs.DeterminantResidueClass.TriangularMatrices.NewtonDominantTerm
noncomputable section
open Filter Topology Set
namespace ArtinSoluble.L.BerkovichSpaces.DeterminantResidueClass.Tr
open C.Rec Loc
variable {p : ℕ} [Fact p.Prime] (𝔈 : Curve p) (s : Bool) {ι : Type} [Fintype ι] [DecidableEq ι]

def pr (i : ι) : Hol 𝔈.D →ₐ[ℂ_[p]] Hol (𝔈.disc ι) := Hol.pull _ _ (· i)
def qq (i : ι) : Hol (𝔈.disc ι) := Hol.mk _ fun x => 𝔈.coord s s (x i)
@[simp] theorem eval_eq_coord_diag (i : ι) (x) : Hol.ev _ x (qq 𝔈 s i) = 𝔈.coord s s (x i) := Hol.ev_mk (𝔈.coord_mem s s i) _
theorem pr_q1_eq_qq (i : ι) : pr 𝔈 i (q1 𝔈 s) = qq 𝔈 s i := by ext; simp [pr, Hol.ev_pull (ClassicalVectors.isMor_eval 𝔈 i)]
theorem pr_coord_eq_coord (i : ι) (a) : pr 𝔈 i (Hol.coord _ () a) = Hol.coord _ i a := PerfectoidCovers.pull_coord (ClassicalVectors.isMor_eval 𝔈 i) (fun _ => rfl) a
theorem mapsTo_comap_proj_spec (i : ι) : MapsTo (Pt.comap (pr 𝔈 i)) (spec _) (spec _) := Hol.mapsTo_pull (ClassicalVectors.isMor_eval 𝔈 i)

abbrev Tube (Ψ : (ι → Q2 p) → ℂ_[p]) (g : Pt p (Hol (𝔈.disc ι)) → ℂ_[p]) : Prop := IsTube (spec _) (qq 𝔈 s) (cpt _ ∘ 𝔈.pt s) Ψ g
def cl (g : Pt p (Hol (𝔈.disc ι)) → ℂ_[p]) (r : ℝ) : AlexanderSpanierDeRhamCochain p (Hol (𝔈.disc ι)) := AlexanderSpanierDeRhamCochain.step g * AlexanderSpanierDeRhamCochain.prod fun i => AlexanderSpanierDeRhamCochain.top r (qq 𝔈 s i)

def killed : AddSubmonoid ((ι → Q2 p) → ℂ_[p]) where
  carrier := {Ψ | ∃ g, Tube 𝔈 s Ψ g ∧ ∀ᶠ r in 𝓝[>] 0, deRhamComplex.Exact (spec _) (2 * Fintype.card ι) (cl 𝔈 s g r)}
  zero_mem' := ⟨0, ⟨finite_range_const, fun _ => rfl, ⟨∅, by simp⟩, by simp⟩, .of_forall fun _ => by simpa [cl] using Cx.Exact.zero⟩
  add_mem' := by
    rintro Ψ Ψ' ⟨g, ⟨f, e, ⟨A, hA, cA, n⟩, c⟩, h⟩ ⟨g', ⟨f', e', ⟨B, hB, cB, n'⟩, c'⟩, h'⟩
    refine ⟨g + g', ⟨(f.add f').subset (range_subset_iff.2 fun x => add_mem_add ⟨x, rfl⟩ ⟨x, rfl⟩), fun k => congrArg₂ (· + ·) (e k) (e' k),
      ⟨_, union_subset hA hB, cA.union cB, fun x hx => ?_⟩, fun x hx z => ?_⟩, ?_⟩
    · simpa using (n x ⟨hx.1, hx.2 ∘ .inl⟩).add (n' x ⟨hx.1, hx.2 ∘ .inr⟩)
    · filter_upwards [c x hx z, c' x hx z] with y a b using congrArg₂ (· + ·) a b
    · filter_upwards [h, h'] with r a b
      rw [cl, map_add, add_mul]; exact a.add b

variable {𝔈 s} in
theorem killed_add {Ψ} (h : Ψ ∈ killed 𝔈 s) (a : ι → Q2 p) : (fun k => Ψ (k + a)) ∈ killed 𝔈 s := by
  obtain ⟨τ, ev, m⟩ : ∃ τ : (ι → 𝔈.X) → Hol (𝔈.disc ι) →ₐ[ℂ_[p]] Hol (𝔈.disc ι), (∀ y x f, Hol.ev _ x (τ y f) = Hol.ev _ (x + y) f) ∧
      ∀ y, MapsTo (Pt.comap (τ y)) (spec _) (spec _) :=
    ⟨_, fun y => Hol.ev_pull (ClassicalVectors.isAdic_add 𝔈 y).1, fun y => Hol.mapsTo_pull (ClassicalVectors.isAdic_add 𝔈 y).1⟩
  have P : IsProper (τ (𝔈.pt s a)) (spec _) (spec _) := by
    refine isProper_inv (m _) (m (-𝔈.pt s a)) ?_ ?_ <;> exact fun x _ => Pt.ext fun f => congrArg x (by ext; simp [ev])
  have q i : τ (𝔈.pt s a) (qq 𝔈 s i) = qq 𝔈 s i := by
    ext x; simp [ev, Curve.coord, Curve.pt, 𝔈.q_smul, (𝔈.q_ξ_eq_zero s s).2 rfl]
  obtain ⟨g, ⟨f, e, ⟨A, hA, cA, n⟩, c⟩, h⟩ := h
  have t := (Pt.continuous_comap (τ (𝔈.pt s a))).tendsto
  refine ⟨g ∘ Pt.comap (τ (𝔈.pt s a)), ⟨f.subset (range_comp_subset_range _ _), fun k => (congrArg g ?_).trans (e _),
    ⟨_, inter_subset_left, P.compact A hA cA, fun x hx => (t x).eventually (n _ ⟨m _ hx.1, fun k => hx.2 ⟨hx.1, k⟩⟩)⟩,
    fun x hx z => (t x).eventually (c _ (m _ hx) (by simpa [q] using z))⟩, h.mono fun r h => ?_⟩
  · ext f; simp [cpt, ev, ClassicalVectors.pt_add]
  · simpa [cl, map_coprod, q] using h.map P

theorem not_killed {ρ₀ : ℝ} (h0 : 0 ≤ ρ₀) (h1 : ρ₀ < 1) :
    ∃ ρ ∈ Ioo ρ₀ 1, {k | (𝔈.disc ι).rad (𝔈.pt s k) ≤ ρ}.indicator 1 ∉ killed 𝔈 s := by
  obtain ⟨ρ, hρ, m, n, c, m0, n0, M, M0, h⟩ := exists_circle 𝔈 s h0 h1
  have ρ0 := h0.trans_lt hρ.1
  have mem {x} := mem_ball_iff (𝔈.disc ι) ⟨ρ0, hρ.2⟩ (x := x)
  replace h (i : ι) x hx := h (Pt.comap (pr 𝔈 i) x) (mapsTo_comap_proj_spec 𝔈 i hx)
  simp only [Pt.comap_apply, map_sub, map_smul, map_pow (pr 𝔈 _), pr_q1_eq_qq, pr_coord_eq_coord] at h
  refine ⟨ρ, hρ, fun ⟨g, hg, ex⟩ => Top.not_exact (𝔈.disc ι) ?_⟩
  have lc x hx (i : ι) (l : x (qq 𝔈 s i) < M) := ins_eventually_const fun e => l.ne (h i x hx e).1
  have eq := thin_eq (g' := fun x => ∏ i, ins ρ (Hol.coord (𝔈.disc ι) i 1) x) hg isClosed_univ (fun x hx => (mem.1 hx).1) (isCompact_ball _ hρ.2)
    (fun x hx k => mem.2 ⟨hx.1, by simpa [discIndicator_apply, Finset.prod_eq_zero_iff] using k⟩) fun x hx z => by
      filter_upwards [eventually_all.2 fun i => lc x hx.1 i ((z i).trans_lt M0)] with y hy
      obtain ⟨k, rfl⟩ := (zeros_eq (𝔈.isZeros (ι := ι) s)).le ⟨hx.1, z⟩
      simp only [hy, hg.eq]
      simp [discIndicator_apply, Finset.prod_boole, indicator_apply, ClassicalVectors.rad_le, ρ0.le, cpt, LocalModelAction.rad_eq]
      rfl
  obtain ⟨r, ⟨eq, con, rM⟩, ex, r0⟩ := (((eq.and ((thin_const hg).and (gt_mem_nhds M0))).filter_mono nhdsWithin_le_nhds).and (ex.and self_mem_nhdsWithin)).exists
  have H := Coh.prod fun i => residue r0 ρ0 m0 fun x hx e => (h i x hx e).imp_left fun k => rM.trans_eq k.symm
  replace H := ((H.congr ex.deg fun x hx => by
    by_cases l : ∀ i, x (qq 𝔈 s i) ≤ r
    · rw [gm_prod_step fun i => lc x hx i ((l i).trans_lt rM), cl, map_mul, gm_step (con x hx l), smul_one_mul, eq x ⟨hx, trivial⟩ l]
    · obtain ⟨i, l⟩ := not_forall.1 l
      have := gm_top (mt le_of_eq l)
      rw [cl, map_mul, gm_prod_zero i (by exact this), gm_prod_zero i (by simp [this]), mul_zero]).mono
    fun x hx k => mem.2 ⟨hx, k⟩).exact (fun x hx => (mem.1 hx).1) (isCompact_ball _ hρ.2)
  have sm (c : ℂ_[p]) (φ : ι → AlexanderSpanierDeRhamCochain p (Hol (𝔈.disc ι))) : AlexanderSpanierDeRhamCochain.prod (fun i => c • φ i) = c ^ Fintype.card ι • AlexanderSpanierDeRhamCochain.prod φ := by
    simpa [AlexanderSpanierDeRhamCochain.prod, Function.comp_def] using (List.smul_prod (Finset.univ.toList.map φ) c).symm
  have := ((ex.sub H).smul ((n / m : ℂ_[p]) ^ Fintype.card ι)⁻¹).sub (Top.radius (𝔈.disc ι) (r := fun _ => ρ) fun _ => ⟨ρ0, hρ.2⟩)
  rwa [sub_sub_cancel, sm, inv_smul_smul₀ (by simp [m0, n0]), sub_sub_cancel] at this

variable {L : AddSubgroup (ι → Q2 p)} (o : IsOpen (L : Set (ι → Q2 p))) (c : IsCompact (L : Set (ι → Q2 p)))
include o c

theorem lattice_not_killed : (L : Set (ι → Q2 p)).indicator 1 ∉ killed 𝔈 s := fun h => by
  classical
  have z := 𝔈.isZeros (ι := ι) s
  have ct : Continuous fun k => (𝔈.disc ι).rad (𝔈.pt s k) := (continuous_pi fun i => z.cont i 1).norm
  obtain ⟨a, -, ha⟩ := c.exists_isMaxOn ⟨0, L.zero_mem⟩ ct.continuousOn
  obtain ⟨ρ, hρ, n⟩ := not_killed (ι := ι) 𝔈 s (ρ₀ := (𝔈.disc ι).rad (𝔈.pt s a)) (norm_nonneg _) ((pi_norm_lt_iff one_pos).2 ((𝔈.disc ι).lt _))
  have := QuotientAddGroup.discreteTopology o
  have fin := ((z.proper ρ hρ.2).image (QuotientAddGroup.continuous_mk (N := L))).finite_of_discrete
  have one (q : (ι → Q2 p) ⧸ L) : (fun k : ι → Q2 p => if (k : _ ⧸ L) = q then 1 else 0) ∈ killed 𝔈 s := by
    obtain ⟨b, rfl⟩ := QuotientAddGroup.mk_surjective q
    simpa [indicator_apply, QuotientAddGroup.eq_iff_sub_mem, sub_eq_add_neg] using killed_add h (-b)
  apply n
  convert sum_mem (t := fin.toFinset) fun q _ => one q
  ext k
  rw [Finset.sum_apply, Finset.sum_ite_eq, indicator_apply]
  refine if_congr (Iff.trans ⟨fun h => ⟨k, h, rfl⟩, fun ⟨b, hb, e⟩ => ?_⟩ fin.mem_toFinset.symm) rfl rfl
  have l := (ClassicalVectors.rad_le 𝔈).1 (le_trans (ha (QuotientAddGroup.eq.1 e)) hρ.1.le)
  rw [← add_neg_cancel_left b k, mem_setOf, ← ClassicalVectors.pt_add]
  exact (ClassicalVectors.rad_le 𝔈).2 ⟨l.1, fun i => (𝔈.rad_add _ _).trans (max_le (((ClassicalVectors.rad_le 𝔈).1 hb).2 i) (l.2 i))⟩

theorem exists_lattice : ∃ g, Tube 𝔈 s ((L : Set (ι → Q2 p)).indicator 1) g ∧ ∃ c ≠ (0 : ℂ_[p]),
    ∀ᶠ r in 𝓝[>] 0, deRhamComplex.Exact (spec _) (2 * Fintype.card ι) (cl 𝔈 s g r - c • AlexanderSpanierDeRhamCochain.topOf _) := by
  obtain ⟨g, hg : Tube 𝔈 s ((L : Set (ι → Q2 p)).indicator 1) g⟩ := exists_isTube (𝔈.isZeros (ι := ι) s)
    (LocallyConstant.indicator (1 : LocallyConstant _ ℂ_[p]) ⟨c.isClosed, o⟩).2 (.intro' c c.isClosed fun _ h => indicator_of_notMem h _)
  obtain ⟨ρ, ρ0, con⟩ := (thin_const hg).exists_gt
  obtain ⟨A, hA, cA, n⟩ := tube_supp hg
  have H r (h : r ∈ Ioc 0 ρ) : Coh (spec _) A (2 * Fintype.card ι) (cl 𝔈 s g r) (cl 𝔈 s g ρ) :=
    ((Coh.prod fun i => top_rad h.1 h.2 (qq 𝔈 s i)).step hg.finite fun x hx m => con x hx fun i => (m i).2).mono fun x hx m => n x hx m.2
  obtain ⟨a, e⟩ := Top.span _ ((H ρ ⟨ρ0, le_rfl⟩).closed hA cA)
  have ev := eventually_of_mem (Ioc_mem_nhdsGT ρ0) fun r h => exact_trans ((H r h).exact hA cA) e
  exact ⟨g, hg, a, fun k => lattice_not_killed 𝔈 s o c ⟨g, hg, by simpa [k] using ev⟩, ev⟩
end ArtinSoluble.L.BerkovichSpaces.DeterminantResidueClass.Tr
