import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PerfectoidPolydiscs.Covers.Sections
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PerfectoidPolydiscs.Covers.Group
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PerfectoidPolydiscs.Diagonal.TorusAction
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PerfectoidPolydiscs.Diagonal.ExtensionAndSorting
noncomputable section
open Filter Topology
namespace ArtinSoluble.L.BerkovichSpaces.StdFn
open C.Rec Loc
variable {p : ℕ} [Fact p.Prime] {𝔈 : Curve p} {K : PField p} [FiniteDimensional ℚ_[p] K]
variable {F : Model 𝔈 K} {Λ : Legs F} {𝔅 : FarguesFontaineRing Λ} {N : ℕ} {V : Set (Pt p (Hol (LegDisc Λ (LegIndex F N))))} {Ω : Geo p}

theorem torsionFree (E M : Type) [Field E] [AddCommGroup M] [Module E M] : Module.IsTorsionFree E M := inferInstance
scoped instance : Module.IsTorsionFree K (𝔅.B Ω) := torsionFree _ _

theorem near {R : Type} [CommRing R] [Algebra ℂ_[p] R] {Z : Set (Pt p R)} {s q} (hs : 𝔅.IsPoly Z s) (hq : 𝔅.IsPoly Z q)
    {φ : R →ₐ[ℂ_[p]] Ω} (m : .of φ ∈ Z) (q0 : q Ω φ ≠ 0) (O : Set K) (h : ∀ c : K, s Ω φ = c • q Ω φ → O ∈ 𝓝 c) :
    ∀ᶠ z in 𝓝[Z] (Pt.of φ), ∀ c : K, (∀ (Ω : Geo p) (φ : R →ₐ[ℂ_[p]] Ω), .of φ = z → s Ω φ = c • q Ω φ) → c ∈ O := by
  let G : Filter K := (𝓝[Z] (Pt.of φ)).bind fun z => 𝓟 {c | ∀ (Ω : Geo p) (φ : R →ₐ[ℂ_[p]] Ω), .of φ = z → s Ω φ = c • q Ω φ}
  show O ∈ G
  have n0 : 𝔅.nrm q (.of φ) ≠ 0 := by simpa [hq.nrm_of m]
  have L (c : K) : Tendsto (‖· - c‖) G (𝓝 (‖s Ω φ - c • q Ω φ‖ / ‖q Ω φ‖)) := fun S hS => by
    have P := hs.sub (hq.smul c)
    rw [← P.nrm_of m, ← hq.nrm_of m] at hS
    rw [mem_map, mem_bind']
    filter_upwards [(P.continuousOn _ m).div (hq.continuousOn _ m) n0 hS, (hq.continuousOn _ m).tendsto.eventually_ne n0,
      self_mem_nhdsWithin] with z a b m t e
    obtain ⟨Ω, φ, rfl⟩ := z.exists_geo
    rw [hq.nrm_of m] at b
    rwa [Set.mem_preimage, Pi.div_apply, P.nrm_of m, hq.nrm_of m, e _ _ rfl, ← sub_smul, norm_smul, mul_div_cancel_right₀ _ b] at a
  refine mem_iff_ultrafilter.2 fun U le => ?_
  obtain ⟨c, -, hc⟩ := (isCompact_closedBall (0 : K) _).ultrafilter_le_nhds' U
    (le (((L 0).eventually (ge_mem_nhds (lt_add_one _))).mono fun _ => mem_closedBall_iff_norm.2))
  exact hc (h c (by simpa [q0, sub_eq_zero] using tendsto_nhds_unique ((L c).mono_left le) ((tendsto_norm_sub_self c).mono_left hc)))

variable {z : Pt p (Hol (MatrixLegDisc Λ N))} {φ : Hol (MatrixLegDisc Λ N) →ₐ[ℂ_[p]] Ω} {w : Equiv.Perm (LegIndex F N)} {k : Fin N} {c c' : K} {t : Fin N → Kˣ}
  {Ψ : (Fin N → Kˣ) → ℂ_[p]}

variable (𝔅) in
def Rel (w : Equiv.Perm (LegIndex F N)) (k : Fin N) (c : K) (z : Pt p (Hol (MatrixLegDisc Λ N))) : Prop :=
  ∀ (Ω : Geo p) (φ : Hol (MatrixLegDisc Λ N) →ₐ[ℂ_[p]] Ω), .of φ = z →
    𝔅.mat (φ.comp (prY Λ N)) k k = c • ∏ i, 𝔅.legs (φ.comp (prP Λ N)) (w (k, i))

theorem isStd_iff : 𝔅.IsStd t z ↔ ∀ k, Rel 𝔅 1 k (t k) z := ⟨fun h k Ω φ e => h Ω φ e k, fun h Ω φ e k => h k Ω φ e⟩

theorem rel_of (m : .of φ ∈ spec (MatrixLegDisc Λ N)) :
    Rel 𝔅 w k c (.of φ) ↔ 𝔅.mat (φ.comp (prY Λ N)) k k = c • ∏ i, 𝔅.legs (φ.comp (prP Λ N)) (w (k, i)) :=
  (𝔅.isPoly_mat mapsTo_comap_prY k k).forall_iff ((FarguesFontaineRing.IsPoly.prod _ fun i => 𝔅.isPoly_legs mapsTo_comap_prP (w (k, i))).smul c) m

theorem comp_matrixProj_mem_spec (m : .of φ ∈ spec (MatrixLegDisc Λ N)) : .of (φ.comp (prY Λ N)) ∈ spec (MatrixDisc F N) := mapsTo_comap_prY m
theorem comp_legProj_mem_spec (m : .of φ ∈ spec (MatrixLegDisc Λ N)) : .of (φ.comp (prP Λ N)) ∈ spec (LegDisc Λ (LegIndex F N)) := mapsTo_comap_prP m

def LegsApart (z : Pt p (Hol (MatrixLegDisc Λ N))) : Prop := z ∈ spec _ ∧ z.comap (prP Λ N) ∈ Apart Λ _
theorem ap (hV : V ⊆ Apart Λ _) (m : z ∈ 𝔅.TriangularPart V) : LegsApart z := ⟨m.1.1.1, hV m.1.1.2⟩
variable (𝔅) in
theorem LegsApart.ne (h : LegsApart (.of φ)) : ∀ j, 𝔅.legs (φ.comp (prP Λ N)) j ≠ 0 := (𝔅.of_mem_legged (comp_legProj_mem_spec h.1)).1 h.2.1
variable (𝔅) in
theorem LegsApart.prod_ne (h : LegsApart (.of φ)) {I : Type} [Fintype I] (j : I → LegIndex F N) : ∏ i, 𝔅.legs (φ.comp (prP Λ N)) (j i) ≠ 0 := by
  rw [← norm_pos_iff, norm_prod]; exact Finset.prod_pos fun _ _ => norm_pos_iff.2 (h.ne 𝔅 _)

theorem LegsApart.unique (h : LegsApart z) (a : Rel 𝔅 w k c z) (b : Rel 𝔅 w k c' z) : c = c' := by
  obtain ⟨Ω, φ, rfl⟩ := z.exists_geo
  exact smul_left_injective K (h.prod_ne 𝔅 _) ((a _ _ rfl).symm.trans (b _ _ rfl))

variable (𝔅 w) in
theorem LegsApart.near (h : LegsApart z) (O : Set (Fin N → K)) (hO : ∀ t : Fin N → K, (∀ k, Rel 𝔅 w k (t k) z) → O ∈ 𝓝 t) :
    ∀ᶠ x in 𝓝[spec _] z, ∀ t : Fin N → K, (∀ k, Rel 𝔅 w k (t k) x) → t ∈ O := by
  have n (k) (O : Set K) : (∀ c, Rel 𝔅 w k c z → O ∈ 𝓝 c) → ∀ᶠ x in 𝓝[spec _] z, ∀ c, Rel 𝔅 w k c x → c ∈ O := fun e => by
    obtain ⟨Ω, φ, rfl⟩ := z.exists_geo
    exact StdFn.near (𝔅.isPoly_mat mapsTo_comap_prY k k) (FarguesFontaineRing.IsPoly.prod .univ fun i => 𝔅.isPoly_legs mapsTo_comap_prP (w (k, i))) h.1
      (h.prod_ne 𝔅 _) O fun c r => e c ((rel_of h.1).2 r)
  by_cases! e : ∀ k, ∃ c, Rel 𝔅 w k c z
  · choose t r using e
    have := hO t r
    rw [nhds_pi] at this
    obtain ⟨I, S, hS, le⟩ := mem_pi'.1 this
    exact (eventually_all.2 fun k => n k (S k) fun c e => h.unique (r k) e ▸ hS k).mono fun x a t r => le fun k _ => a k _ (r k)
  · obtain ⟨k, e⟩ := e
    exact (n k ∅ fun c r => (e c r).elim).mono fun x a t r => (a _ (r k)).elim

theorem det_tri (m : .of φ ∈ spec (MatrixLegDisc Λ N)) (h : (Pt.of φ).comap (prY Λ N) ∈ Tri F N) :
    (𝔅.mat (φ.comp (prY Λ N))).det = ∏ k, 𝔅.mat (φ.comp (prY Λ N)) k k :=
  Matrix.det_of_upperTriangular ((𝔅.of_mem_tri (comp_matrixProj_mem_spec m)).1 h)

theorem det_rel (m : .of φ ∈ spec (MatrixLegDisc Λ N)) (h : (Pt.of φ).comap (prY Λ N) ∈ Tri F N) (r : ∀ k, Rel 𝔅 w k (t k) (.of φ)) :
    (𝔅.mat (φ.comp (prY Λ N))).det = (∏ k, t k).1 • ∏ j, 𝔅.legs (φ.comp (prP Λ N)) j := by
  rw [det_tri m h, ← Equiv.prod_comp w, Fintype.prod_prod_type, Units.coe_prod, ← Finset.prod_smul]
  exact Finset.prod_congr rfl fun k _ => r k _ _ rfl

theorem exists_rel (hV : V ⊆ Apart Λ _) (m : z ∈ 𝔅.TriangularPart V) : ∃ (w : _) (t : Fin N → Kˣ), ∀ k, Rel 𝔅 w k (t k) z := by
  obtain ⟨Ω, φ, rfl⟩ := z.exists_geo
  have h := ap hV m
  obtain ⟨ν, -, d⟩ := m.1.2
  choose y hy e using fun k => 𝔅.factor Ω F.m _ (𝔅.mat_mem (comp_matrixProj_mem_spec h.1) k k)
  obtain ⟨u, w, E⟩ := 𝔅.legs_unique (y' := fun j : LegIndex F N => y j.1 j.2) (𝔅.legs_mem (comp_legProj_mem_spec h.1)) (fun j => hy _ _) (h.ne 𝔅)
    (Dvd.intro_left (algebraMap K _ (ν : K)⁻¹) (by
      rw [← Algebra.smul_def, inv_smul_eq_iff₀ ν.ne_zero, ← d _ _ rfl, det_tri h.1 m.2, Fintype.prod_prod_type]
      exact Finset.prod_congr rfl fun k _ => e k))
  refine ⟨w, blockProd u, fun k => ?_⟩
  rw [rel_of h.1, ← e, blockProd, Units.coe_prod, ← Finset.prod_smul]
  exact Finset.prod_congr rfl fun i _ => E (k, i)

theorem LegsApart.block (h : LegsApart z) (a : 𝔅.IsStd t z) (b : Rel 𝔅 w k c z) (i) : (w (k, i)).1 = k := by
  obtain ⟨Ω, φ, rfl⟩ := z.exists_geo
  obtain ⟨j, -, d⟩ := 𝔅.leg_dvd_prod (s := .univ) (c := fun i => 𝔅.legs (φ.comp (prP Λ N)) (k, i))
    (𝔅.legs_mem (comp_legProj_mem_spec h.1) (w (k, i))) (h.ne 𝔅 _) (by
      rw [← (inv_smul_eq_iff₀ (t k).ne_zero).2 (a _ _ rfl k), b _ _ rfl, smul_smul, Algebra.smul_def]
      exact (Finset.dvd_prod_of_mem (fun i => 𝔅.legs (φ.comp (prP Λ N)) (w (k, i))) (Finset.mem_univ i)).mul_left _)
  obtain ⟨r, hr, e⟩ := d 0 (by rw [zero_add, pow_one]; exact 𝔅.legs_mem (comp_legProj_mem_spec h.1) _)
  obtain ⟨u, rfl⟩ := Submodule.mem_one.1 hr
  rw [mul_comm, ← Algebra.smul_def] at e
  by_contra ne
  exact ((𝔅.of_mem_apart (comp_legProj_mem_spec h.1)).1 h.2).2 (k, j) (w (k, i)) (fun e => ne (by rw [← e]))
    (.mk0 u (left_ne_zero_of_smul (e.symm.trans_ne (h.ne 𝔅 _)))) e

theorem Rel.one (r : Rel 𝔅 w k c z) (h : ∀ i, (w (k, i)).1 = k) : Rel 𝔅 1 k c z := fun Ω φ e =>
  (r Ω φ e).trans (congrArg _ (Fintype.prod_bijective (fun i => (w (k, i)).2) (Finite.injective_iff_bijective.1 fun i j e =>
    congrArg Prod.snd (w.injective (Prod.ext ((h i).trans (h j).symm) e))) _ _ fun i => congrArg _ (Prod.ext (h i) rfl)))

theorem emb : IsOpenEmbedding fun (t : Fin N → Kˣ) k => (t k : K) := .piMap fun _ => Units.isOpenEmbedding_val

variable (𝔅 w) in
theorem isCompact (hV : V ⊆ Apart Λ _) (hc : IsCompact V) {C : Set (Fin N → Kˣ)} (hC : IsCompact C) {ρ : ℝ} (hρ : ρ < 1) :
    IsCompact (𝔅.TriangularPart V ∩ (Pt.comap (prY Λ N) ⁻¹' DiagonalClasses.UpLe F N ρ ∩ {z | ∃ t ∈ C, ∀ k, Rel 𝔅 w k (t k) z})) := by
  have sp : V ⊆ spec _ := fun _ h => (hV h).1.1
  have bd k : ∀ᶠ r in 𝓝[<] (1 : ℝ), ∀ z ∈ 𝔅.TriangularPart V, ∀ t ∈ C, Rel 𝔅 w k (t k) z → ∀ b, z.comap (prY Λ N) (Hol.coord _ (b, k, k) 1) ≤ r := by
    have P := FarguesFontaineRing.IsPoly.prod .univ fun i => 𝔅.isPoly_legs (Z := V) (f := .id _ _) sp (w (k, i))
    obtain ⟨A, hA⟩ := hC.exists_bound_of_continuousOn ((continuous_apply k).comp emb.continuous).continuousOn
    obtain ⟨B, hB⟩ := hc.bddAbove_image P.continuousOn
    obtain ⟨r, r1, h⟩ := 𝔅.bdd_ent (A * B)
    filter_upwards [Ioo_mem_nhdsLT r1] with r' lt z m t ht e b
    obtain ⟨Ω, φ, rfl⟩ := z.exists_geo
    have mV : .of (φ.comp (prP Λ N)) ∈ V := m.1.1.2
    rw [← entry_coord]
    exact (PerfectoidCovers.coord_le (h ((φ.comp (prY Λ N)).comp (entry F k k)) (mapsTo_entry k k (comp_matrixProj_mem_spec m.1.1.1))
      ((congrArg norm (e _ _ rfl)).trans_le ((norm_smul _ _).trans_le (mul_le_mul (hA t ht)
        ((P.nrm_of mV).ge.trans (hB ⟨_, mV, rfl⟩)) (norm_nonneg _) ((norm_nonneg _).trans (hA t ht)))))) b).trans lt.1.le
  obtain ⟨r, hr, bd, lt⟩ := PerfectoidCovers.exists_rad ((eventually_all.2 bd).and (Ioo_mem_nhdsLT hρ))
  refine isCompact_iff_ultrafilter_le_nhds'.2 fun U hU => ?_
  replace hU := eventually_mem_set.2 (Ultrafilter.mem_coe.2 hU)
  obtain ⟨z, ⟨m, -, mV⟩, le⟩ := (PerfectoidCovers.isCompact_pair (V := ball (MatrixDisc F N) r) (Set.subset_biUnion_of_mem hr)
    (isCompact_ball _ hr.2) sp hc).ultrafilter_le_nhds' U (hU.mono fun z ⟨m, u, t, ht, e⟩ =>
      ⟨m.1.1.1, (mem_ball_iff _ hr).2 ⟨mapsTo_comap_prY m.1.1.1, DiagonalClasses.coord_le m.2 u lt.1.le fun k => bd k z m t ht (e k)⟩, m.1.1.2⟩)
  obtain ⟨tr, up⟩ := (isClosed_tri.inter (DiagonalClasses.isClosed_upLe ρ)).mem_of_tendsto
    (((Pt.continuous_comap (prY Λ N)).tendsto z).mono_left le) (hU.mono fun _ h => ⟨h.1.2, h.2.1⟩)
  obtain ⟨t, ht, e⟩ : ∃ t ∈ C, ∀ k, Rel 𝔅 w k (t k) z := by
    by_contra ne
    obtain ⟨x, ⟨-, -, t, ht, e⟩, h⟩ := (hU.and ((LegsApart.near 𝔅 w ⟨m, hV mV⟩ _ fun t e =>
      (hC.image emb.continuous).isClosed.compl_mem_nhds (by rintro ⟨t, ht, rfl⟩; exact ne ⟨t, ht, e⟩)).filter_mono
        (le_inf le (le_principal_iff.2 (hU.mono fun _ h => h.1.1.1.1))))).exists
    exact h _ e ⟨t, ht, rfl⟩
  exact ⟨z, ⟨⟨⟨⟨m, mV⟩, ∏ k, t k, trivial, by rintro Ω φ rfl; exact det_rel m tr e⟩, tr⟩, up, t, ht, e⟩, le⟩

variable (𝔅) in
theorem isLindelof (hV : V ⊆ Apart Λ _) (hc : IsCompact V) : IsLindelof (𝔅.TriangularPart V) := by
  have := (emb (N := N) (K := K)).secondCountableTopology
  have := (emb (N := N) (K := K)).locallyCompactSpace
  have := isLindelof_iUnion fun i : Equiv.Perm (LegIndex F N) × ℕ × {q : ℚ // (q : ℝ) < 1} =>
    (isCompact 𝔅 i.1 hV hc (isCompact_compactCovering _ i.2.1) i.2.2.2).isLindelof
  rwa [← Set.inter_iUnion, Set.inter_eq_left.2] at this
  intro z m
  obtain ⟨w, t, e⟩ := exists_rel hV m
  obtain ⟨n, hn⟩ := exists_mem_compactCovering t
  obtain ⟨r, hr, b⟩ := Set.mem_iUnion₂.1 (mapsTo_comap_prY m.1.1.1)
  obtain ⟨q, lt, q1⟩ := exists_rat_btwn hr.2
  exact Set.mem_iUnion.2 ⟨(w, n, ⟨q, q1⟩), fun i => (PerfectoidCovers.coord_le b _).trans lt.le, t, hn, e⟩

variable (𝔅) in
def val (Ψ : (Fin N → Kˣ) → ℂ_[p]) (z : Pt p (Hol (MatrixLegDisc Λ N))) : ℂ_[p] := ∑ᶠ (t) (_ : 𝔅.IsStd t z), Ψ t

theorem val_zero (h : ∀ t, 𝔅.IsStd t z → Ψ t = 0) : val 𝔅 Ψ z = 0 := finsum_mem_of_eqOn_zero (s := {t | 𝔅.IsStd t z}) h

theorem LegsApart.val (h : LegsApart z) (a : 𝔅.IsStd t z) : val 𝔅 Ψ z = Ψ t := by
  have this t' : 𝔅.IsStd t' z ↔ t' = t := ⟨fun b => funext fun k => Units.ext (h.unique (isStd_iff.1 b k) (isStd_iff.1 a k)), (· ▸ a)⟩
  simp [StdFn.val, this]

theorem val_const (hV : V ⊆ Apart Λ _) (hΨ : IsLocallyConstant Ψ) (m : z ∈ 𝔅.TriangularPart V) : ∀ᶠ x in 𝓝[𝔅.TriangularPart V] z, val 𝔅 Ψ x = val 𝔅 Ψ z := by
  have h := ap hV m
  have n w O hO := (h.near 𝔅 w O hO).filter_mono (nhdsWithin_mono (s := 𝔅.TriangularPart V) z fun _ m => m.1.1.1)
  by_cases! e : ∃ t, 𝔅.IsStd t z
  · obtain ⟨t, a⟩ := e
    filter_upwards [self_mem_nhdsWithin, eventually_all.2 fun w => n w {_t | ∀ k i, (w (k, i)).1 = k}
        fun _ r => univ_mem' fun _ k => h.block a (r k),
      n 1 _ fun c r => (emb.isOpenMap _ (hΨ.isOpen_fiber (Ψ t))).mem_nhds ⟨t, rfl, funext fun k => h.unique (isStd_iff.1 a k) (r k)⟩]
      with x m b c
    obtain ⟨w, t', r⟩ := exists_rel hV m
    have r k := (r k).one (b w _ r k)
    rw [h.val a, (ap hV m).val (isStd_iff.2 r)]
    exact (emb.injective.mem_set_image (a := t')).1 (c _ r)
  refine (n 1 ∅ fun c r => (e (fun k => .mk0 (c k) ?_) (isStd_iff.2 r)).elim).mono fun x a => ?_
  · obtain ⟨w, t, r'⟩ := exists_rel hV m
    obtain ⟨Ω, φ, rfl⟩ := z.exists_geo
    exact left_ne_zero_of_smul (((r k _ _ rfl).symm.trans (r' k _ _ rfl)).trans_ne (smul_ne_zero (t k).ne_zero (h.prod_ne 𝔅 _)))
  · rw [val_zero fun t b => (e t b).elim, val_zero fun t b => (a _ (isStd_iff.1 b)).elim]

theorem val_mul {z'} (d : Fin N → Kˣ) (h : ∀ k (c : K), Rel 𝔅 1 k (d k * c) z' ↔ Rel 𝔅 1 k c z) :
    val 𝔅 Ψ z' = val 𝔅 (fun t => Ψ (d * t)) z := by
  rw [val, ← finsum_comp_equiv (.mulLeft d)]
  simp only [val, isStd_iff, Equiv.coe_mulLeft, Pi.mul_apply, Units.val_mul, h]

theorem val_comap_diag_action (m : z ∈ spec _) (d d' : Fin N → Kˣ) :
    val 𝔅 Ψ (z.comap (actMatrixFactor Λ (diag d) (diag d'))) = val 𝔅 (fun t => Ψ (d * t * d')) z := by
  simp only [mul_right_comm d _ d']
  refine val_mul _ fun k c => ?_
  obtain ⟨Ω, φ, rfl⟩ := z.exists_geo
  rw [Pt.comap_of, rel_of m, rel_of (φ := φ.comp _) (mapsTo_comap_actMatrixFactor _ _ m), AlgHom.comp_assoc, AlgHom.comp_assoc, actMatrixFactor_comp_prY, actMatrixFactor_comp_prP,
    ← AlgHom.comp_assoc, 𝔅.mat_comp_actY (comp_matrixProj_mem_spec m), coe_diag, coe_diag, Matrix.diagonal_map (map_zero _), Matrix.diagonal_map (map_zero _),
    Matrix.mul_diagonal, Matrix.diagonal_mul, mul_right_comm, ← map_mul, ← Algebra.smul_def, mul_smul _ c]
  exact smul_right_inj ((d * d') k).ne_zero

theorem val_comap_legAction (m : z ∈ spec _) (u : LegIndex F N → Kˣ) : val 𝔅 Ψ (z.comap (actLegFactor Λ u 1)) = val 𝔅 (fun t => Ψ ((blockProd u)⁻¹ * t)) z := by
  refine val_mul _ fun k c => ?_
  obtain ⟨Ω, φ, rfl⟩ := z.exists_geo
  rw [Pt.comap_of, rel_of m, rel_of (φ := φ.comp _) (mapsTo_comap_actLegFactor _ _ m), AlgHom.comp_assoc, AlgHom.comp_assoc, actLegFactor_comp_prY, actLegFactor_comp_prP,
    ← AlgHom.comp_assoc, mul_comm]
  simp only [𝔅.legs_comp_actP (comp_legProj_mem_spec m), Finset.prod_smul, smul_smul, Equiv.Perm.one_apply, ← Units.coe_prod, Pi.inv_apply, blockProd,
    Units.inv_mul_cancel_right]

variable (𝔅) (hV : V ⊆ Apart Λ _) (hc : IsCompact V) (hΨ : IsCc Ψ)
include hV hc hΨ

theorem _root_.ArtinSoluble.L.BerkovichSpaces.FarguesFontaineRing.isStdFn : 𝔅.IsStdFn V Ψ (Classical.epsilon (𝔅.IsStdFn V Ψ)) := by
  obtain ⟨f, le, h⟩ := DiagonalClasses.exists_extend (isLindelof 𝔅 hV hc) ((𝔅.TriangularPart V).indicator (val 𝔅 Ψ)) fun z m => by
    filter_upwards [val_const hV hΨ.smooth m, self_mem_nhdsWithin] with x e m'
    rwa [Set.indicator_of_mem m, Set.indicator_of_mem m']
  have := isCompact_iff_compactSpace.1 hΨ.compact
  refine Classical.epsilon_spec (p := 𝔅.IsStdFn V Ψ) ⟨f, ((hΨ.smooth.comp_continuous
    (continuous_subtype_val (p := (· ∈ tsupport Ψ)))).range_finite.insert 0).subset (le.trans ?_),
    fun z m => (h z m).mono fun _ e => e.trans (Set.indicator_of_mem m _)⟩
  refine Set.range_subset_iff.2 fun z => or_iff_not_imp_right.2 fun ne => Set.indicator_apply_eq_zero.2 fun m => val_zero fun t a => ?_
  exact image_eq_zero_of_notMem_tsupport fun ht => ne ⟨⟨t, ht⟩, by rw [Set.indicator_of_mem m, (ap hV m).val a]; rfl⟩

theorem germ_step (m : z ∈ 𝔅.TriangularPart V) : Wall.germ z (AlexanderSpanierDeRhamCochain.step (Classical.epsilon (𝔅.IsStdFn V Ψ))) = val 𝔅 Ψ z • 1 :=
  Wall.germ_const ((𝔅.isStdFn hV hc hΨ).2 z m)

theorem germ_std (m : z ∈ 𝔅.TriangularPart V) : Wall.germ z (𝔅.std V Ψ) = val 𝔅 Ψ z • Wall.germ z (AlexanderSpanierDeRhamCochain.map (prY Λ N) (AlexanderSpanierDeRhamCochain.upperEntriesTopClass F N)) := by
  rw [FarguesFontaineRing.std, map_mul, germ_step 𝔅 hV hc hΨ m, smul_one_mul]

theorem germ_map {f : Hol (MatrixLegDisc Λ N) →ₐ[ℂ_[p]] Hol (MatrixLegDisc Λ N)} (m : z.comap f ∈ 𝔅.TriangularPart V) :
    Wall.germ z (AlexanderSpanierDeRhamCochain.map f (𝔅.std V Ψ)) = val 𝔅 Ψ (z.comap f) • Wall.germ z (AlexanderSpanierDeRhamCochain.map (f.comp (prY Λ N)) (AlexanderSpanierDeRhamCochain.upperEntriesTopClass F N)) := by
  rw [FarguesFontaineRing.std, map_mul, map_mul, AlexanderSpanierDeRhamCochain.map_step, AlexanderSpanierDeRhamCochain.map_map, Wall.germ_const (c := val 𝔅 Ψ (z.comap f)), smul_one_mul]
  exact ((Pt.continuous_comap f).tendsto z).eventually ((𝔅.isStdFn hV hc hΨ).2 _ m)

theorem step_cocycle : deRhamComplex.Cocycle (𝔅.TriangularPart V) 0 (AlexanderSpanierDeRhamCochain.step (Classical.epsilon (𝔅.IsStdFn V Ψ))) :=
  Wall.step_cocycle (𝔅.isStdFn hV hc hΨ).1 fun z m => ⟨_, (𝔅.isStdFn hV hc hΨ).2 z m⟩

theorem step_null : deRhamComplex.NullOn (𝔅.TriangularPart V \ {z | ∃ t ∈ tsupport Ψ, ∀ k, Rel 𝔅 1 k (t k) z}) (AlexanderSpanierDeRhamCochain.step (Classical.epsilon (𝔅.IsStdFn V Ψ))) :=
  fun z m => by
    rw [← Wall.germ_eq_zero, germ_step 𝔅 hV hc hΨ m.1,
      val_zero fun t a => image_eq_zero_of_notMem_tsupport fun ht => m.2 ⟨t, ht, isStd_iff.1 a⟩, zero_smul]

theorem cocycle : deRhamComplex.Cocycle (𝔅.TriangularPart V) (dimSubLegCount F N) (𝔅.std V Ψ) := by
  have := (step_cocycle 𝔅 hV hc hΨ).mul ((DiagonalClasses.cocycle_topClass .univ).map (f := prY Λ N) (Set.mapsTo_univ _ _))
  rwa [zero_add] at this

end ArtinSoluble.L.BerkovichSpaces.StdFn
