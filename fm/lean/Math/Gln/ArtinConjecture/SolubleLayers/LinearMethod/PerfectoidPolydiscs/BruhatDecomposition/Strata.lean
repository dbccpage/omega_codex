import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PerfectoidPolydiscs.BruhatDecomposition.Cells
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PerfectoidPolydiscs.Covers.Polydisc
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PerfectoidPolydiscs.Covers
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PerfectoidPolydiscs.BruhatDecomposition.Defs
noncomputable section
open Filter Topology
open scoped TensorProduct
open Algebra.TensorProduct (includeLeft includeRight productMap)
namespace ArtinSoluble.L.BerkovichSpaces.BruhatDecomposition
open C.Rec Loc
set_option linter.unusedSectionVars false
variable {p : ℕ} [hp : Fact p.Prime] {𝔈 : Curve p} {K : PField p} [FiniteDimensional ℚ_[p] K] {F : Model 𝔈 K} {Λ : Legs F}
  {R S I : Type} [CommRing R] [Algebra ℂ_[p] R] [CommRing S] [Algebra ℂ_[p] S] {Ω : Geo p} {N : ℕ}
variable (𝔅 : FarguesFontaineRing Λ)

namespace Cells
variable {φ ψ : Hol (MatrixDisc F N) →ₐ[ℂ_[p]] Ω}
theorem entry_mem (m : .of φ ∈ spec (MatrixDisc F N)) (r s) : .of (φ.comp (entry F r s)) ∈ spec (EntryDisc F) := mapsTo_entry r s (x := .of φ) m

theorem act_entry (g h : GL (Fin N) K) (i k) (e : ∀ r s, g i r * h s k = (1 : GL (Fin N) K) i r * (1 : GL (Fin N) K) s k) :
    (twoSidedMulPullback F g h).comp (entry F i k) = entry F i k := by
  conv_rhs => rw [← (entry F i k).id_comp, ← actY_one]
  ext; simp only [AlgHom.comp_apply, eval_actY, ev_entry, Curve.lin, Model.mulMat, Matrix.of_apply, mul_right_comm _ (F.b _), e]

theorem ent_sum (m : .of φ ∈ spec (MatrixDisc F N)) (t : Finset I) {f : I → _} (hf : ∀ j, (MatrixDisc F N).IsMor (EntryDisc F) ⊤ (f j)) :
    𝔅.ent (φ.comp (Hol.pull _ _ (∑ j ∈ t, f j))) = ∑ j ∈ t, 𝔅.ent (φ.comp (Hol.pull _ _ (f j))) := by
  let A : AddSubmonoid _ := ⟨⟨{f | (MatrixDisc F N).IsMor (EntryDisc F) ⊤ f}, fun a b => PerfectoidCovers.isMor_add_disc.comp (a.prod b)⟩, PerfectoidCovers.mor_const 0⟩
  let e : A →+ 𝔅.B Ω := .mk' (fun f => 𝔅.ent (φ.comp (Hol.pull _ _ f.1))) fun a b => by
    have c := a.2.prod b.2
    have := (𝔅.isSec_ent Ω).add (φ.comp (Hol.pull _ _ _)) (Hol.mapsTo_pull c (x := .of φ) m)
    simp only [AlgHom.comp_assoc] at this
    rwa [PerfectoidCovers.pull_comp c PerfectoidCovers.isMor_add_disc, PerfectoidCovers.pull_comp c Disc.isMor_fst, PerfectoidCovers.pull_comp c Disc.isMor_snd] at this
  simpa only [e, AddMonoidHom.mk'_apply, AddSubmonoid.coe_finsetSum] using map_sum e (fun j => ⟨f j, hf j⟩) t

theorem mat_act (m : .of φ ∈ spec (MatrixDisc F N)) (g h : GL (Fin N) K) :
    𝔅.mat (φ.comp (twoSidedMulPullback F g h)) = g.1.map (algebraMap K (𝔅.B Ω)) * 𝔅.mat φ * h.1.map (algebraMap K (𝔅.B Ω)) := by
  ext i k
  refine Eq.trans ?_ ((ent_sum 𝔅 m .univ fun j : Fin N × Fin N =>
    (PerfectoidCovers.mor_lin (.of fun b b' => F.repr (g i j.1 * h j.2 k * F.b b') b)).comp (PerfectoidCovers.mor_entry j.1 j.2)).trans ?_)
  · rw [← ent_eq, twoSidedMulPullback, entry, PerfectoidCovers.pull_comp (PerfectoidCovers.mor_lin _) (PerfectoidCovers.mor_entry i k)]
    refine congrArg (fun f => 𝔅.ent (φ.comp (Hol.pull _ _ f))) (funext₂ fun x b => ?_)
    simp only [Finset.sum_apply, Function.comp_apply, Curve.lin, Model.mulMat, Matrix.of_apply, mul_right_comm _ (F.b _)]
    exact Fintype.sum_prod_type_right _
  simp only [Matrix.mul_apply, Finset.sum_mul, Fintype.sum_prod_type_right, Matrix.map_apply]
  refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun r _ => ?_
  have := (𝔅.isSec_ent Ω).smul _ (entry_mem m r s) (g i r * h s k)
  rwa [AlgHom.comp_assoc, entry, PerfectoidCovers.pull_comp (PerfectoidCovers.mor_entry r s) (PerfectoidCovers.mor_lin _), Algebra.smul_def, map_mul, mul_right_comm] at this

theorem mat_zero (m : .of φ ∈ spec (MatrixDisc F N)) (r s) : 𝔅.mat φ r s = 0 ↔ ∀ b, φ (Hol.coord _ (b, r, s) 1) = 0 := by
  have z := ent_sum 𝔅 m (∅ : Finset Unit) fun _ => PerfectoidCovers.mor_const 0
  have c : (MatrixDisc F N).IsMor (EntryDisc F) ⊤ 0 := PerfectoidCovers.mor_const 0
  rw [Finset.sum_empty, Finset.sum_empty] at z
  rw [← z]
  refine ((𝔅.isSec_ent Ω).bij.injOn.eq_iff (entry_mem m r s) (Hol.mapsTo_pull c (x := .of φ) m)).trans ?_
  rw [show Hol.pull (MatrixDisc F N) (EntryDisc F) 0 = (Algebra.ofId _ _).comp (Hol.ev _ 0) by ext; simp [Hol.ev_pull c], ← AlgHom.comp_assoc,
    Subsingleton.elim (φ.comp (Algebra.ofId _ _)) (Algebra.ofId _ _), PerfectoidCovers.point_eq_origin PerfectoidCovers.disc_rad_zero (entry_mem m r s)]
  simp

theorem mat_inj (a : .of φ ∈ spec (MatrixDisc F N)) (b : .of ψ ∈ spec (MatrixDisc F N)) (e : 𝔅.mat φ = 𝔅.mat ψ) : φ = ψ := PerfectoidCovers.point_ext a b fun ⟨i, r, s⟩ x => by
  simpa using AlgHom.congr_fun ((𝔅.isSec_ent Ω).bij.injOn (entry_mem a r s) (entry_mem b r s) (congrFun₂ e r s)) (Hol.coord _ i x)

theorem mat_surj (x : Matrix (Fin N) (Fin N) (𝔅.B Ω)) (w : ∀ r s, x r s ∈ 𝔅.W Ω ^ F.a) :
    ∃ φ : Hol (MatrixDisc F N) →ₐ[ℂ_[p]] Ω, .of φ ∈ spec (MatrixDisc F N) ∧ 𝔅.mat φ = x := by
  choose f m e using fun r s => (𝔅.isSec_ent Ω).bij.surjOn (w r s)
  obtain ⟨φ, ⟨a, b⟩, -⟩ := existsUnique_point (MatrixDisc F N) (fun i => PerfectoidCovers.chr (f i.2.1 i.2.2) i.1) fun i => PerfectoidCovers.coord_lt_one (m i.2.1 i.2.2) i.1
  exact ⟨φ, a, Matrix.ext fun r s => (congrArg 𝔅.ent (PerfectoidCovers.point_ext (entry_mem a r s) (m r s) fun i x => by
    rw [AlgHom.comp_apply, entry_coord, b]; rfl)).trans (e r s)⟩

theorem mat_bdd (M : ℝ) : ∃ C ⊆ spec (MatrixDisc F N), IsCompact C ∧
    ∀ {Ω : Geo p} {φ : Hol (MatrixDisc F N) →ₐ[ℂ_[p]] Ω}, .of φ ∈ spec (MatrixDisc F N) → (∀ r s, ‖𝔅.mat φ r s‖ ≤ M) → .of φ ∈ C := by
  obtain ⟨ρ, lt, h⟩ := 𝔅.bdd_ent M
  have : max ρ (1 / 2) ∈ Set.Ioo 0 1 := ⟨by positivity, max_lt lt one_half_lt_one⟩
  exact ⟨_, fun _ m => ((mem_ball_iff _ this).1 m).1, isCompact_ball _ this.2, fun m l => (mem_ball_iff _ this).2
    ⟨m, fun ⟨i, r, s⟩ => le_max_of_le_left (by simpa using PerfectoidCovers.coord_le (h _ (entry_mem m r s) (l r s)) i)⟩⟩

theorem map_det_lY_eq_smul (m : .of φ ∈ spec (MatrixDisc F N)) (σ) : φ (lY F N σ).det = Λ.c σ ^ N • 𝔅.l Ω σ (𝔅.mat φ).det := by
  rw [φ.map_det, RingHom.map_det, ← show Λ.c σ • (𝔅.l Ω σ).mapMatrix (𝔅.mat φ) = φ.mapMatrix (lY F N σ) from
    Matrix.ext fun r s => 𝔅.l_ent σ _ (entry_mem m r s), Matrix.det_smul_of_tower, Fintype.card_fin]

theorem sat_X {A V} {φ ψ : Hol (MatrixLegDisc Λ N) →ₐ[ℂ_[p]] Ω} (a : .of φ ∈ 𝔅.X A V) (b : .of ψ ∈ spec (MatrixLegDisc Λ N)) (q : ψ.comp (prP Λ N) = φ.comp (prP Λ N))
    (e : (𝔅.mat (ψ.comp (prY Λ N))).det = (𝔅.mat (φ.comp (prY Λ N))).det) : .of ψ ∈ 𝔅.X A V := by
  refine ⟨⟨b, by rw [Set.mem_preimage, Pt.comap_of, q]; exact a.1.2⟩, a.2.imp fun ν h => ⟨h.1, fun Ω' χ c => ?_⟩⟩
  obtain ⟨n, -, hn⟩ := 𝔅.cont _ _ (Fin N × Fin N) (fun j => (prP Λ N).comp (legAt Λ j)) (fun j => (prY Λ N).comp (entry F j.1 j.2))
    (Matrix.det (.of fun r s => .X (.inr (r, s))) - (ν : K) • ∏ j, .X (.inl j)) (spec _) (fun j _ m => mapsTo_legAt j (mapsTo_comap_prP m))
    fun j _ m => mapsTo_entry _ _ (mapsTo_comap_prY m)
  replace hn (Ω : Geo p) (φ : Hol (MatrixLegDisc Λ N) →ₐ[ℂ_[p]] Ω) (m : .of φ ∈ spec (MatrixLegDisc Λ N)) :
      n (.of φ) = 0 ↔ (𝔅.mat (φ.comp (prY Λ N))).det = (ν : K) • ∏ j, 𝔅.legs (φ.comp (prP Λ N)) j := by
    simp [hn Ω φ m, sub_eq_zero, AlgHom.map_det, Matrix.map, FarguesFontaineRing.mat, FarguesFontaineRing.legs, AlgHom.comp_assoc]
  rw [← hn _ χ (c ▸ b), c, hn _ ψ b, e, q, h.2 Ω φ rfl]

theorem exists_compact {Z V C : Set (Pt p R)} (pr : Hol (MatrixDisc F N) →ₐ[ℂ_[p]] R) (par : S →ₐ[ℂ_[p]] R) (cV : IsCompact V) (cC : IsCompact C)
    (mV : Set.MapsTo (Pt.comap pr) V (spec _)) (mC : Set.MapsTo (Pt.comap pr) C (spec _))
    (sat : ∀ {Ω : Geo p} {φ ψ : R →ₐ[ℂ_[p]] Ω}, .of φ ∈ V → .of ψ ∈ C → ψ.comp par = φ.comp par →
      (𝔅.mat (ψ.comp pr)).det = (𝔅.mat (φ.comp pr)).det → .of ψ ∈ Z) :
    ∃ V' ⊆ Z, IsCompact V' ∧ ∀ {Ω : Geo p} {φ ψ : R →ₐ[ℂ_[p]] Ω}, .of φ ∈ V → .of ψ ∈ C → ψ.comp par = φ.comp par →
      (𝔅.mat (ψ.comp pr)).det = (𝔅.mat (φ.comp pr)).det → .of ψ ∈ V' := by
  have c : IsCompact (times V C) := by
    have (a : R ⊗[ℂ_[p]] R) : ∃ B, ∀ x ∈ times V C, x a ≤ B := by
      induction a with
      | zero => exact ⟨0, by simp⟩
      | add a b h k => exact h.elim fun _ h => k.elim fun _ k => ⟨_, fun x m => (x.add_le a b).trans (max_le_max (h x m) (k x m))⟩
      | tmul a b =>
        obtain ⟨B, h⟩ := (cV.prod cC).bddAbove_image ((Pt.continuous_val a).fst'.mul (Pt.continuous_val b).snd').continuousOn
        exact ⟨B, fun x m => h ⟨_, Set.mk_mem_prod m.1 m.2, by simp [← map_mul]⟩⟩
    choose B h using this
    exact (Pt.isCompact_le B).of_isClosed_subset ((cV.isClosed.preimage (Pt.continuous_comap _)).inter
      (cC.isClosed.preimage (Pt.continuous_comap _))) fun x m a => h a x m
  obtain ⟨A, a, h⟩ : ClosedCond (times V C) fun _ χ => (χ.comp includeRight).comp par = (χ.comp includeLeft).comp par ∧
      (𝔅.mat ((χ.comp includeRight).comp pr)).det = (𝔅.mat ((χ.comp includeLeft).comp pr)).det := by
    simp only [AlgHom.comp_assoc]
    refine cond_and (cond_eq _ _) ?_
    simpa only [AlgHom.map_det, AlgHom.mapMatrix_apply, Matrix.map, Matrix.of_apply, MvPolynomial.aeval_X, cond, FarguesFontaineRing.mat, AlgHom.comp_assoc] using
      cond_poly 𝔅 (Z := times V C) (fun j : Bool × Fin N × Fin N => ((bif j.1 then includeRight else includeLeft).comp pr).comp (entry F j.2.1 j.2.2))
      (by rintro ⟨_ | _, r, s⟩ x m; exacts [mapsTo_entry r s (mV m.1), mapsTo_entry r s (mC m.2)])
      (Matrix.det (.of fun r s => .X (true, r, s))) (Matrix.det (.of fun r s => .X (false, r, s)))
  refine ⟨_, ?_, (c.inter_right a).image (Pt.continuous_comap includeRight), fun {Ω φ ψ} m m' e d => ?_⟩
  · rintro _ ⟨x, ⟨m, k⟩, rfl⟩
    obtain ⟨Ω, χ, rfl⟩ := x.exists_geo
    exact ((h Ω χ m).1 k).elim (sat (φ := χ.comp includeLeft) (ψ := χ.comp includeRight) m.1 m.2)
  have t : .of (productMap φ ψ) ∈ times V C := by simp [times, Pt.comap_of, m, m']
  exact ⟨_, ⟨t, (h Ω _ t).2 (by simp [e, d])⟩, by simp [Pt.comap_of]⟩
end Cells

theorem isStrat_Y : IsStrat 𝔅 (twoSidedMulPullback F) (.id _ _) (InvertibleLocus F N) := by
  have sat {Ω : Geo p} {φ ψ : Hol (MatrixDisc F N) →ₐ[ℂ_[p]] Ω} (a : .of φ ∈ InvertibleLocus F N) (b : .of ψ ∈ spec (MatrixDisc F N)) (e : (𝔅.mat ψ).det = (𝔅.mat φ).det) :
      .of ψ ∈ InvertibleLocus F N := ⟨b, fun σ => by rw [Pt.of_apply, Cells.map_det_lY_eq_smul 𝔅 b, e, ← Cells.map_det_lY_eq_smul 𝔅 a.1]; exact a.2 σ⟩
  refine Cells.Data.isStrat (par := Algebra.ofId _ _) ⟨isSpace_invertibleLocus, actY_one, actY_comp, fun _ m => m.1, mapsTo_invertibleLocus, fun _ _ => Subsingleton.elim _ _,
    fun V hV c s _ => eventually_actY_sub_lt (fun _ m => (hV m).1) c s, fun m => Cells.mat_zero 𝔅 m.1, fun m => Cells.mat_act 𝔅 m.1,
    fun a b e _ => Cells.mat_inj 𝔅 a.1 b.1 e, fun m x w e => ?_, fun V hV c M => ?_⟩ Cells.act_entry
  · obtain ⟨ψ, b, rfl⟩ := Cells.mat_surj 𝔅 x w
    exact ⟨ψ, sat m b e, Subsingleton.elim _ _, rfl⟩
  obtain ⟨C, hC, cC, h⟩ := Cells.mat_bdd (N := N) 𝔅 M
  obtain ⟨V', a, b, k⟩ := Cells.exists_compact 𝔅 (Z := InvertibleLocus F N) (.id _ _) (Algebra.ofId _ _) c cC (fun _ m => (hV m).1) (fun _ m => hC m)
    fun a b _ => sat (hV a) (hC b)
  exact ⟨V', a, b, fun m m' e d l => k m (h m'.1 l) e d⟩

theorem isStrat_X {V : Set (Pt p (Hol (LegDisc Λ (LegIndex F N))))} (hV : V ⊆ Apart Λ _) (hc : IsCompact V) :
    IsStrat 𝔅 (actMatrixFactor Λ) (prY Λ N) (𝔅.X .univ V) := by
  have y {Ω : Geo p} {φ : Hol (MatrixLegDisc Λ N) →ₐ[ℂ_[p]] Ω} (m : .of φ ∈ 𝔅.X .univ V) : .of (φ.comp (prY Λ N)) ∈ spec (MatrixDisc F N) := mapsTo_comap_prY (x := .of φ) m.1.1
  have l {Ω : Geo p} {φ : Hol (MatrixLegDisc Λ N) →ₐ[ℂ_[p]] Ω} (m : .of φ ∈ 𝔅.X .univ V) : .of (φ.comp (prP Λ N)) ∈ spec (LegDisc Λ (LegIndex F N)) := mapsTo_comap_prP (x := .of φ) m.1.1
  refine Cells.Data.isStrat (par := prP Λ N) ⟨𝔅.isSpace isClosed_univ (fun _ m => (hV m).1) fun _ _ => ⟨V, le_rfl, hc, self_mem_nhdsWithin⟩,
    actMatrixFactor_one, actMatrixFactor_comp, fun _ m => mapsTo_comap_prY m.1.1, fun g h _ m => (𝔅.comap_actMatrixFactor_mem_iff g h).2 m, actMatrixFactor_comp_prP,
    fun V hV c s _ => eventually_actMatrixFactor_sub_lt (fun _ m => (hV m).1.1) c s, fun m => Cells.mat_zero 𝔅 (y m),
    fun m g h => by rw [AlgHom.comp_assoc, actMatrixFactor_comp_prY, ← AlgHom.comp_assoc, Cells.mat_act 𝔅 (y m)],
    fun a b e q => (PerfectoidCovers.existsUnique_pair (y b) (l b)).unique ⟨a.1.1, Cells.mat_inj 𝔅 (y a) (y b) e, q⟩ ⟨b.1.1, rfl, rfl⟩,
    fun m x w e => ?_, fun W hW c M => ?_⟩ fun g h i k e => by rw [← AlgHom.comp_assoc, actMatrixFactor_comp_prY, AlgHom.comp_assoc, Cells.act_entry g h i k e]
  · obtain ⟨ψ, b, rfl⟩ := Cells.mat_surj 𝔅 x w
    obtain ⟨χ, ⟨c, rfl, q⟩, -⟩ := PerfectoidCovers.existsUnique_pair b (l m)
    exact ⟨χ, Cells.sat_X 𝔅 m c q e, q, rfl⟩
  obtain ⟨C, hC, cC, h⟩ := Cells.mat_bdd (N := N) 𝔅 M
  obtain ⟨V', a, b, k⟩ := Cells.exists_compact 𝔅 (Z := 𝔅.X .univ V) (prY Λ N) (prP Λ N) c (PerfectoidCovers.isCompact_pair hC cC (fun _ m => (hV m).1.1) hc)
    (fun _ m => mapsTo_comap_prY (hW m).1.1) (fun _ m => mapsTo_comap_prY m.1) fun a b => Cells.sat_X 𝔅 (hW a) b.1
  exact ⟨V', a, b, fun m m' e d l => k m ⟨m'.1.1, h (y m') l, m'.1.2⟩ e d⟩
end ArtinSoluble.L.BerkovichSpaces.BruhatDecomposition
