import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PerfectoidPolydiscs.KoecherPrinciple.BerkovichSeminorm
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PerfectoidPolydiscs.Covers.RatioFunction
noncomputable section
open Filter Topology
namespace ArtinSoluble.L.BerkovichSpaces
open C.Rec
namespace DepthOfSections
open Loc
variable {p : ℕ} [hp : Fact p.Prime] {𝔈 : Curve p} {K : PField p} [FiniteDimensional ℚ_[p] K] {F : Model 𝔈 K} {Λ : Legs F}
  {R S T : Type} [CommRing R] [Algebra ℂ_[p] R] [CommRing S] [Algebra ℂ_[p] S] [CommRing T] [Algebra ℂ_[p] T] {Z U : Set (Pt p R)} {m : ℤ}

section
variable {Y : Type} [MetricSpace Y] [IsUltrametricDist Y] {ν : Pt p R → Y} (c : ContinuousOn ν Z) {A : Set Y}
include c

theorem openIn_pre (o : IsOpen A) : OpenIn (Z ∩ ν ⁻¹' A) Z := by simpa only [OpenIn, Set.inter_comm] using continuousOn_iff'.1 c A o
theorem closedIn_pre (o : IsClosed A) : ClosedIn (Z ∩ ν ⁻¹' A) Z := by simpa only [ClosedIn, Set.inter_comm] using continuousOn_iff_isClosed.1 c A o

theorem clopen (h : Deep Z m) (o : IsClopen A) : Deep (Z ∩ ν ⁻¹' A) m := fun r r0 j hj a ca => by
  have s := isSoft_small (p := p) (R := R) r0.le
  obtain ⟨b, cb, e, z⟩ := s.exists_extend (openIn_pre c o.2) ca.toChain
  exact SoftComplexes.exact_congr ((h r r0 j hj b (s.closed_extend Set.inter_subset_left ⟨cb, fun x m => by
    simpa using sub_mem (ca.closed x m) (s.d_null _ _ (e x m))⟩ z)).restrict (closedIn_pre c o.1)) ca.deg fun x m => sub_mem_comm_iff.1 (e x m)

theorem deep_ne (h : Deep Z m) (y : Y) : Deep (Z ∩ ν ⁻¹' {y}ᶜ) m := of_open fun C s hC => by
  have c' := c.mono (Set.inter_subset_left (t := ν ⁻¹' {y}ᶜ))
  obtain ⟨ε, ε0, l⟩ := hC.exists_forall_le' ((continuous_id.dist (continuous_const (y := y))).comp_continuousOn (c'.mono s)) fun x m => dist_pos.2 (s m).2
  have o := (IsUltrametricDist.isClopen_ball y ε).compl
  refine ⟨_, openIn_pre c' o.2, fun x m => ⟨s m, (l x m).not_gt⟩, ?_⟩
  rw [Set.inter_assoc, ← Set.preimage_inter, Set.inter_eq_right (s := {y}ᶜ) |>.2 (by simpa)]; exact clopen c h o

theorem deep_eq (h : IsDeepSpace Z m) (y : Y) : Deep (Z ∩ ν ⁻¹' {y}) m := fun r r0 j hj a ca => by
  have e : ⋂ ε : Set.Ioi (0 : ℝ), Z ∩ ν ⁻¹' Metric.ball y ε = Z ∩ ν ⁻¹' {y} := by
    rw [← Set.inter_iInter, ← Set.preimage_iInter, ← Metric.closedBall_zero, ← Metric.biInter_gt_ball, Set.iInter_subtype]; rfl
  have o := IsUltrametricDist.isClopen_ball y
  obtain ⟨ε, b, cb, z⟩ := SoftComplexes.closed_of_iInter (isSoft_small r0.le) h.1 (fun ε : Set.Ioi (0 : ℝ) => closedIn_pre c (o ε).1)
    (Monotone.directed_ge fun _ _ l _ m => ⟨m.1, Metric.ball_subset_ball (show _ ≤ _ from l) m.2⟩) (e.symm ▸ ca)
  have := (clopen c h.2 (o ε) r r0 j hj b cb).restrict (closedIn_pre (c.mono Set.inter_subset_left) (isClosed_singleton (x := y)))
  rw [Set.inter_assoc, ← Set.preimage_inter, Set.inter_singleton_of_mem (Metric.mem_ball_self ε.2)] at this
  exact SoftComplexes.exact_congr this ca.deg fun x m => sub_mem_comm_iff.1 (z x (e.ge m))
end

theorem iso_comp {f : R →ₐ[ℂ_[p]] S} {Z'} (h : IsIso f Z' Z) (e : T ≃ₐ[ℂ_[p]] R) {W} (sub : Set.MapsTo (Pt.comap e.symm.toAlgHom) W Z) :
    IsIso (f.comp e.toAlgHom) (above (f.comp e.toAlgHom) Z' W) W := by
  have l : Function.LeftInverse (Pt.comap e.toAlgHom) (Pt.comap e.symm.toAlgHom) := fun _ => by ext; simp
  have r : Function.RightInverse (Pt.comap e.toAlgHom) (Pt.comap e.symm.toAlgHom) := fun _ => by ext; simp
  refine ⟨⟨fun _ m => m.2, fun V s hV => ?_⟩, ⟨fun _ m => m.2, fun x a y b q => h.bij.injOn a.1 b.1 (r.injective q), fun y m => ?_⟩,
    fun x m s ε hε => e.surjective.exists₂.1 (h.dense x m.1 s ε hε)⟩
  · convert h.compact _ (sub.mono_left s).image_subset (hV.image (Pt.continuous_comap _)) using 1
    rw [Set.image_eq_preimage_of_inverse l r]; exact Set.ext fun x => and_congr_left fun m => and_iff_left (s m)
  · obtain ⟨x, a, q⟩ := h.bij.surjOn (sub m)
    have : x.comap (f.comp e.toAlgHom) = y := by rw [← Pt.comap_comap, q, l]
    exact ⟨x, ⟨a, by rwa [← this] at m⟩, this⟩

variable (𝔅 : FarguesFontaineRing Λ) {N : ℕ} {V : Set (Pt p (Hol (LegDisc Λ (LegIndex F N))))} {J : Type} [Fintype J]

theorem depth_above (sub : V ⊆ spec _) (h : IsDeepSpace V m) : IsDeepSpace (above (prP Λ N) (spec _) V) (m + dimY F N) := by
  have i := iso_comp (isIso_prod (MatrixDisc F N) (LegDisc Λ (LegIndex F N))) (Algebra.TensorProduct.comm _ _ _) (W := times V (spec (MatrixDisc F N))) fun x m => ⟨m.2, sub m.1⟩
  have key {R S T : Type} [CommRing R] [Algebra ℂ_[p] R] [CommRing S] [Algebra ℂ_[p] S] [CommRing T] [Algebra ℂ_[p] T] (f : R →ₐ[ℂ_[p]] T) (g : S →ₐ[ℂ_[p]] T)
      {Z Y V} (h : Set.MapsTo (Pt.comap f) Z Y) :
      above ((Algebra.TensorProduct.productMap f g).comp (Algebra.TensorProduct.comm _ _ _).toAlgHom) Z (times V Y) = above g Z V :=
    Set.ext fun x => and_congr_right fun m => by
      refine Iff.trans (and_congr (iff_of_eq (congrArg (· ∈ V) ?_)) (iff_of_eq (congrArg (· ∈ Y) ?_))) (and_iff_left (h m)) <;> ext <;> simp
  rw [key (Hol.pull _ _ Prod.fst) _ (mapsTo_comap_prY (Λ := Λ))] at i
  refine ⟨fun z m => ?_, fun r r0 j hj a c => ?_⟩
  · obtain ⟨A, a1, a2, a3⟩ := isSpace_spec _ z m.1; obtain ⟨B, b1, b2, b3⟩ := h.1 _ m.2
    exact ⟨above (prP Λ N) A B, fun _ m => ⟨a1 m.1, b1 m.2⟩, a2.inter_right (b2.isClosed.preimage (Pt.continuous_comap _)),
      inter_mem (nhdsWithin_mono _ Set.inter_subset_left a3) ((Pt.continuous_comap _).continuousWithinAt.tendsto_nhdsWithin (fun _ m => m.2) b3)⟩
  have b := i.bij_small (h.1.times (isSpace_spec _)) r0 j
  have v := vanishes_times (MatrixDisc F N) h.1 r0 (h.2 r r0 (j - dimY F N) (by omega)); rw [sub_add_cancel] at v
  obtain ⟨u, c, e⟩ := b.surj a c
  have := e.add ((b.exact u c).2 (v u c)); rwa [sub_add_cancel] at this

theorem exists_root {s} (h : 𝔅.IsPoly Z s) {y : Hol Λ.B1.D →ₐ[ℂ_[p]] R} (hy : Set.MapsTo (Pt.comap y) Z (spec _)) (hU : IsCompact U) (sub : U ⊆ Z)
    (ne : ∀ z ∈ U, z (y (Hol.coord _ 0 1)) ≠ 0) : ∃ f, Root U f ∧ ∀ (Ω : Geo p) (φ : R →ₐ[ℂ_[p]] Ω), .of φ ∈ U → ∀ j, s Ω φ ∈ 𝔅.W Ω ^ (j + 1) →
      (f (.of φ) = 0 ↔ ∃ r ∈ 𝔅.W Ω ^ j, s Ω φ = 𝔅.one (φ.comp y) * r) := by
  obtain ⟨P, hP⟩ := h
  obtain ⟨f, a, b⟩ := 𝔅.div R _ _ Subtype.val Subtype.val P U (fun i => i.2.mono_left sub) (fun i => i.2.mono_left sub) hU ⟨y, hy⟩ ne
  refine ⟨f, .of_approx hU fun n ε hε => ?_, fun Ω φ m j w => b Ω φ m j _ w (hP Ω φ)⟩
  obtain ⟨a, k, h⟩ := a n ε hε
  exact ⟨(a, ⟨_, (dens U).pow_mem ne k⟩), by simpa only [map_pow] using h⟩

theorem dvd_iff {Ω} {y c : 𝔅.B Ω} (hy : y ∈ 𝔅.W Ω) (y0 : y ≠ 0) {n : ℕ} (hc : c ∈ 𝔅.W Ω ^ (n + 1)) : (∃ r ∈ 𝔅.W Ω ^ n, c = y * r) ↔ y ∣ c :=
  ⟨fun ⟨r, _, e⟩ => ⟨r, e⟩, fun h => let ⟨_, _, h⟩ := 𝔅.leg_dvd_prod (s := {()}) (c := fun _ => c) hy y0 (by simpa); h n hc⟩

theorem eq_prod {Ω} {y : J → 𝔅.B Ω} (hy : ∀ j, y j ∈ 𝔅.W Ω) (y0 : ∀ j, y j ≠ 0) (ap : ∀ i j, i ≠ j → ∀ u : Kˣ, y i ≠ (u : K) • y j) (s : Finset J) {c}
    (hc : c ∈ 𝔅.W Ω ^ s.card) (h : ∀ j ∈ s, y j ∣ c) : ∃ k : K, c = k • ∏ j ∈ s, y j := by
  induction s using Finset.cons_induction generalizing c with
  | empty => obtain ⟨k, rfl⟩ := Submodule.mem_one.1 hc; exact ⟨k, Algebra.algebraMap_eq_smul_one k⟩
  | cons i s ni ih =>
    rw [Finset.card_cons] at hc; rw [Finset.forall_mem_cons] at h
    obtain ⟨r, hr, rfl⟩ := (dvd_iff 𝔅 (hy i) (y0 i) hc).2 h.1
    refine (ih hr fun j m => ?_).imp fun k e => by rw [e, Finset.prod_cons, mul_smul_comm]
    obtain ⟨_ | _, -, H⟩ := 𝔅.leg_dvd_prod (s := .univ) (c := (cond · (y i) r)) (hy j) (y0 j) (by simpa using h.2 j m)
    · obtain ⟨r, -, e⟩ := H (s.card - 1) (by rwa [Nat.sub_add_cancel (Finset.card_pos.2 ⟨j, m⟩)]); exact ⟨r, e⟩
    obtain ⟨_, w, (e : y i = _)⟩ := H 0 (by rw [pow_one]; exact hy i); obtain ⟨k, rfl⟩ := Submodule.mem_one.1 w
    exact (ap i j (fun e => ni (e ▸ m)) (.mk0 k fun z => y0 i (by rw [e, z, map_zero, mul_zero])) (by rw [Units.val_mk0, e, mul_comm, Algebra.smul_def])).elim

abbrev Rat (z : Pt p (Hol (MatrixLegDisc Λ N))) (k : K) : Prop :=
  𝔅.IsRatio (fun _ φ => (𝔅.mat (φ.comp (prY Λ N))).det) (fun _ φ => ∏ j, 𝔅.legs (φ.comp (prP Λ N)) j) z k

theorem depth_rat_locus {Z C : Set (Pt p (Hol (MatrixLegDisc Λ N)))} (h : IsDeepSpace Z m) (hC : IsCompact C) (sub : Z ⊆ C) (sp : C ⊆ spec _)
    (ne : ∀ j, ∀ z ∈ C, z (Hol.coord _ (.inr j) 1) ≠ 0) (ap : ∀ z ∈ Z, z.comap (prP Λ N) ∈ Apart Λ _) :
    IsDeepSpace {z ∈ Z | ∃ k, Rat 𝔅 z k} (m - Fintype.card (LegIndex F N)) := by
  choose f rt hf using fun j => exists_root 𝔅 (𝔅.isPoly_det_mat (N := N)) (y := (prP Λ N).comp (legAt Λ j)) (fun _ m => mapsTo_legAt j (mapsTo_comap_prP m)) hC sp
    (by rw [AlgHom.comp_apply, legAt_coord, prP_coord]; exact ne j)
  refine (h.eqs hC sub .univ rt fun _ => .const hC le_rfl).congr fun z => and_congr_right fun m => ?_
  obtain ⟨Ω, φ, rfl⟩ := z.exists_geo
  have s := sp (sub m); have sP : .of (φ.comp (prP Λ N)) ∈ spec _ := mapsTo_comap_prP s
  obtain ⟨y0, ap⟩ := (𝔅.of_mem_apart sP).1 (ap _ m)
  have d := 𝔅.det_mem (φ := φ.comp (prY Λ N)) (mapsTo_comap_prY s)
  have this (j) : f j (.of φ) = 0 ↔ 𝔅.legs (φ.comp (prP Λ N)) j ∣ (𝔅.mat (φ.comp (prY Λ N))).det := by
    rw [← Nat.sub_add_cancel (Fintype.card_pos_iff.2 ⟨j⟩)] at d
    exact (hf j Ω φ (sub m) _ d).trans (dvd_iff 𝔅 (𝔅.legs_mem sP j) (y0 j) d)
  simp only [this, FarguesFontaineRing.isRatio_of 𝔅.isPoly_det_mat 𝔅.isPoly_prod_legs s]
  exact ⟨eq_prod 𝔅 (𝔅.legs_mem sP) y0 ap _ d, fun ⟨k, e⟩ j m => by rw [e, Algebra.smul_def]; exact (Finset.dvd_prod_of_mem _ m).mul_left _⟩

theorem deep_rat (sub : V ⊆ Apart Λ _) (h : IsDeepSpace V m) : Deep {z ∈ above (prP Λ N) (spec _) V | ∃ k, Rat 𝔅 z k} (m + dimSubLegCount F N) := by
  refine of_box (fun _ m => m.1.1) fun ρ hρ => of_open fun C s hC => ?_
  have cv (j) := Pt.continuous_val (p := p) (Hol.coord (MatrixLegDisc Λ N) (.inr j) 1)
  choose ε ε0 l using fun j => hC.exists_forall_le' (cv j).continuousOn fun z m => (z.nonneg _).lt_of_ne' (by rw [← prP_coord]; exact (sub (s m).1.1.2).1.2 j)
  have cB := isCompact_ball (MatrixLegDisc Λ N) hρ.2; have le := box_subset (Z := above (prP Λ N) (spec _) V) Set.inter_subset_left hρ
  have d := (depth_box (depth_above (fun _ m => (sub m).1.1) h) Set.inter_subset_left hρ).all fun j U s h =>
    h.lt cB (s.trans le) (.const cB (half_pos (ε0 j)).le) (.of_roots cB (roots_coord (MatrixLegDisc Λ N) (.inr j)))
  replace d := depth_rat_locus 𝔅 d (cB.inter_right (isClosed_iInter fun j => isClosed_le (continuous_const (y := ε j / 2)) (cv j)))
    (fun z m => ⟨le m.1, Set.mem_iInter.2 fun j => (m.2 j).le⟩) (fun _ m => ((mem_ball_iff _ hρ).1 m.1).1)
    (fun j z m => ((half_pos (ε0 j)).trans_le (Set.mem_iInter.1 m.2 j)).ne') fun _ m => sub m.1.1.2
  rw [add_sub_assoc] at d
  exact ⟨_, ⟨_, isOpen_iInter_of_finite fun j => isOpen_lt (continuous_const (y := ε j / 2)) (cv j), rfl⟩,
    fun z m => ⟨s m, Set.mem_iInter.2 fun j => (half_lt_self (ε0 j)).trans_le (l j z m)⟩,
    IsDeepSpace.deep (d.congr fun z => ⟨fun m => ⟨⟨⟨m.1.1.1, m.2⟩, m.1.1.2⟩, Set.mem_iInter.2 m.1.2⟩, fun m => ⟨⟨⟨m.1.1.1, m.1.2⟩, Set.mem_iInter.1 m.2⟩, m.1.1.2⟩⟩)⟩

theorem deep_univ (sub : V ⊆ Apart Λ _) (h : IsDeepSpace V m) : Deep (𝔅.X .univ V) (m + dimSubLegCount F N) := by
  have t0 (z) (m : z ∈ above (prP Λ N) (spec _) V) : 𝔅.nrm (fun _ φ => ∏ j, 𝔅.legs (φ.comp (prP Λ N)) j) z ≠ 0 := by
    obtain ⟨Ω, φ, rfl⟩ := z.exists_geo
    rw [𝔅.isPoly_prod_legs.nrm_of m.1, norm_ne_zero_iff]
    exact Finset.prod_ne_zero_iff.2 fun j _ => (𝔅.of_mem_legged (φ := φ.comp (prP Λ N)) (sub m.2).1.1).1 (sub m.2).1 j
  choose! ν hν using fun (z : Pt p (Hol (MatrixLegDisc Λ N))) (h : ∃ k, Rat 𝔅 z k) => h
  convert deep_ne (ν := ν) (fun z m A hA => ?_) (deep_rat 𝔅 sub h) 0 using 1
  · exact Set.ext fun z => ⟨fun ⟨m, k, _, h⟩ => ⟨⟨m, k, h⟩, ((hν z ⟨k, h⟩).unique h (t0 z m)).trans_ne k.ne_zero⟩, fun m => ⟨m.1.1, .mk0 _ m.2, trivial, hν z m.1.2⟩⟩
  · rw [mem_map]
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_mono z (fun _ m => m.1.1) ((hν z m.2).eventually 𝔅.isPoly_det_mat 𝔅.isPoly_prod_legs m.1.1 (t0 z m.1) hA)] with y m h
    exact h _ (hν y m.2)

open KoecherPrinciple₂ in
theorem apart : Deep (Apart Λ J) (Fintype.card J) := by
  classical
  refine of_box (fun _ m => m.1.1) fun ρ hρ => of_open fun C s hC => ?_
  obtain ⟨ε, ε0, gap⟩ := exists_gap hC fun _ m => (s m).1
  obtain ⟨r, hr, rfl⟩ := exists_invValuation_eq ε0
  have := LF.proper p K
  obtain ⟨t, t1, t2⟩ := (isCompact_closedBall (0 : K) 1).elim_nhds_subcover (fun v => {u | ab p (u - v) * sg ρ < sg r}) fun v _ =>
    (isOpen_lt (by simp only [ab_apply]; fun_prop) continuous_const).mem_nhds (by simpa)
  have cB := isCompact_ball (LegDisc Λ J) hρ.2; have le := box_subset (D := LegDisc Λ J) subset_rfl hρ
  let I := J ⊕ {i : J × J // i.1 ≠ i.2} × t
  let c : I → ℝ := Sum.elim 0 fun _ => r
  let l : I → J → K := Sum.elim bs fun i => bs i.1.1.1 - i.2.1 • bs i.1.1.2
  have d := (depth_box (depth_spec₂ _) subset_rfl hρ).all fun i U s h =>
    h.lt cB (s.trans le) (.const cB (c := c i) (by cases i; exacts [le_rfl, hr.1.le])) (root_xi cB (l i))
  refine ⟨_, ⟨{x | ∀ i, c i < x (xi Λ (l i))}, by rw [Set.setOf_forall]; exact isOpen_iInter_of_finite fun _ => isOpen_lt continuous_const (Pt.continuous_val _), rfl⟩,
    fun x m => ⟨s m, ?_⟩, (d.congr fun x => and_congr_left fun h => and_congr_left fun b => ⟨fun sp => ?_, fun m => m.1.1⟩).2⟩
  · rintro (j | ⟨i, u⟩)
    · exact (x.nonneg _).lt_of_ne' (by have := (s m).1.1.2 j; rwa [← xi_basisVector] at this)
    · exact (lt_sz (s m).1.1.1 hr).1 (gap x m _ _ i.2 _ (mem_closedBall_zero_iff.1 (t1 _ u.2)))
  have n := isN sp
  have key {i j} (ne : i ≠ j) {u : K} (hu : ‖u‖ ≤ 1) : 0 < sz x (bs i - u • bs j) := by
    obtain ⟨v, m, lt⟩ := Set.mem_iUnion₂.1 (t2 (mem_closedBall_zero_iff.2 hu))
    have := n.add (bs i - u • bs j) ((u - v) • bs j); rw [n.smul, sub_smul, sub_add_sub_cancel] at this
    refine ε0.trans ((lt_max_iff.1 (((lt_sz sp hr).2 (h (.inr (⟨(i, j), ne⟩, ⟨v, m⟩)))).trans_le this)).resolve_right (lt_asymm (lt_of_le_of_lt ?_ lt)))
    exact mul_le_mul_of_nonneg_left ((sz_lt sp hρ).2 (by rw [xi_basisVector]; exact b j)).le (by rw [ab_apply]; positivity)
  refine mem_apart.2 ⟨sp, fun j => (n.nonneg _).lt_of_ne' (mt (sz_eq_zero sp).1 (h (.inl j)).ne'), fun i j ne u => (le_total ‖u‖ 1).elim (key ne) fun l => ?_⟩
  have u0 := one_pos.trans_le l
  have := mul_pos (a := ab p u) (pow_pos u0 _) (key ne.symm (u := u⁻¹) (by rw [norm_inv]; exact inv_le_one_of_one_le₀ l))
  rwa [← n.smul, smul_sub, smul_inv_smul₀ (norm_pos_iff.1 u0), ← n.neg, neg_sub] at this

end DepthOfSections
end ArtinSoluble.L.BerkovichSpaces
