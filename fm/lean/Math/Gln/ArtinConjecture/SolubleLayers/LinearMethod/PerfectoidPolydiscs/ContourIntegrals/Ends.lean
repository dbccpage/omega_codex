import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PerfectoidPolydiscs.IteratedIntegrals.Defs
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PerfectoidPolydiscs.KoecherPrinciple.UltrametricNorm
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PerfectoidPolydiscs.Covers.Continuity
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PerfectoidPolydiscs.Sheets.ThinTubes
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Blocks.TateSen.WittCoordinates
noncomputable section
open Filter Topology
namespace ArtinSoluble.L.BerkovichSpaces.ContourIntegrals
open C.Rec Loc IteratedIntegrals
variable {p : ℕ} [Fact p.Prime] {𝔈 : Curve p} {K : PField p} [FiniteDimensional ℚ_[p] K] {F : Model 𝔈 K} {Λ : Legs F} {J : Type} [LinearOrder J] [Fintype J]

section
variable {ι X : Type} [Fintype ι] (D : Disc p ι X)
theorem exists_dense : ∃ S : Set (Hol D), S.Countable ∧ ∀ a, ∀ ρ < 1, ∀ ε > 0, ∃ b ∈ S, ∀ x ∈ ball D ρ, x (a - b) ≤ ε := by
  obtain ⟨u, hu⟩ := TopologicalSpace.exists_dense_seq ℂ_[p]
  let f (L : List (ℕ × (ι → PInvertedNaturals p))) := (L.map fun a => u a.1 • Hol.mk D (D.mon a.2)).sum
  refine ⟨_, Set.countable_range f, fun a ρ hρ ε hε => ?_⟩
  obtain ⟨g, m, hg⟩ := Disc.mem_holIn.1 (Hol.mem D a) ρ hρ ε hε
  obtain ⟨L, hL⟩ : ∃ L, ∀ x, ‖g x - Hol.ev D x (f L)‖ ≤ ε := by
    refine Ser.poly_ind (P := fun g => ∃ L, ∀ x, ‖g x - Hol.ev D x (f L)‖ ≤ ε) (fun r _ a => ?_) (fun g g' ⟨L, h⟩ ⟨L', h'⟩ => ⟨L ++ L', fun x => ?_⟩) m
    · obtain ⟨n, hn⟩ := hu.exists_dist_lt r hε
      refine ⟨[(n, a)], fun x => le_trans ?_ hn.le⟩
      simpa [f, Hol.ev_mk (Disc.mon_mem a), ← sub_mul, dist_eq_norm] using Ser.norm_term_le (D.rad_lt x).le (r - u n) a
    · simpa only [f, List.map_append, List.sum_append, map_add, Pi.add_apply, add_sub_add_comm] using Ser.add_le' (h x) (h' x)
  exact ⟨_, ⟨L, rfl⟩, fun x hx => hx _ _ fun y hy => by simpa using Ser.add_le' (hg y hy) (hL y)⟩

variable {D}
theorem isLindelof {Z} (h : Z ⊆ spec D) : IsLindelof Z := by
  obtain ⟨S, c, H⟩ := exists_dense D
  have := c.to_subtype
  have l (q : {q : ℚ // (q : ℝ) < 1}) : IsLindelof (ball D q.1 ∩ Z) := by
    have := isCompact_iff_compactSpace.1 (isCompact_ball D q.2)
    have : SecondCountableTopology (ball D q.1) := (Continuous.isClosedEmbedding (f := fun (x : ball D q.1) (a : S) => x.1 a.1)
      (continuous_pi fun a => (Pt.continuous_val _).comp continuous_subtype_val) fun x y e => Subtype.ext <| Pt.ext fun a => eq_of_forall_dist_le fun ε hε => by
        obtain ⟨b, m, hb⟩ := H a _ q.2 _ (half_pos hε)
        have k (x : ball D q.1) : dist (x.1 a) (x.1 b) ≤ ε / 2 := (abs_sub_map_le_sub x.1 a b).trans (hb _ x.2)
        have kx := k x
        rw [show x.1 b = y.1 b from congrFun e ⟨b, m⟩] at kx
        linarith [dist_triangle_right (x.1 a) (y.1 a) (y.1 b), k y]).secondCountableTopology
    rw [← Subtype.image_preimage_coe]
    exact (HereditarilyLindelofSpace.isLindelof _).image continuous_subtype_val
  have := isLindelof_iUnion l
  rwa [← Set.iUnion_inter, Set.inter_eq_right.2 fun x m => ?_] at this
  obtain ⟨ρ, hρ, m⟩ := Set.mem_iUnion₂.1 (h m)
  obtain ⟨q, a, b⟩ := exists_rat_btwn hρ.2
  exact Set.mem_iUnion.2 ⟨⟨q, b⟩, PerfectoidCovers.ball_le a.le m⟩
end

variable (Λ J) in
abbrev Sp : Type := Pt p (Hol (LegDisc Λ J))
variable {b : Prop} {x : Sp Λ J} {i j : J} {u u' : K} {a a' : Option J} {s : ℝ} {Ψ : Option J → K → ℂ_[p]}
variable (x j) in
abbrev leg : Pt p (Hol Λ.B1.D) := x.comap (legAt Λ j)
def size (z : Pt p (Hol Λ.B1.D)) : ℝ := KoecherPrinciple₂.sg (z (Hol.coord _ 0 1))
variable (Λ) in
abbrev elementT (σ : Emb p K) : Pt p (Hol Λ.B1.D) := cpt _ (Λ.t σ)
def sc (u : K) (z : Pt p (Hol Λ.B1.D)) : Pt p (Hol Λ.B1.D) := z.comap (dilationPullback Λ u)
theorem l_sc (z : Pt p _) (σ) : sc u z (lE Λ σ) = ‖u‖ * z (lE Λ σ) := SheetPushforward.val_dilationPullback_ell Λ σ z u
theorem l_cpt (y σ) : cpt _ y (lE Λ σ) = ‖Λ.l σ y‖ := congrArg norm (ev_lE σ y)
theorem endValue_eq_zero_iff {σ τ} : elementT Λ σ (lE Λ τ) = 0 ↔ τ = σ := by
  rw [l_cpt]
  exact ⟨not_imp_not.1 fun h => (SheetPushforward.norm_l_pos h).ne', by rintro rfl; simpa using (SheetPushforward.isZeros Λ τ).zero 0 1⟩
theorem leg_cpt (y : J → Λ.B1.X) (j) : leg (cpt (LegDisc Λ J) y) j = cpt _ (y j) := Pt.ext fun a => congrArg norm (ev_legAt j y a)
theorem leg_mem (h : x ∈ spec _) (j) : leg x j ∈ spec _ := mapsTo_legAt j h
theorem leg_act (γ : J → Kˣ) : leg (x.comap (monomialPullback Λ γ 1)) j = sc (γ j) (leg x j) := by simp only [leg, sc, Pt.comap_comap, actP_comp_legAt, Equiv.Perm.one_apply]
theorem ab_nonneg (u : K) : 0 ≤ KoecherPrinciple₂.ab p u := pow_nonneg (norm_nonneg u) _
theorem dense_cpt {ι X : Type} [Fintype ι] {D : Disc p ι X} : spec D ⊆ closure (.range (cpt D)) := Set.iUnion₂_subset fun _ h =>
  have ⟨_, a, b⟩ := exists_between h.2
  (ball_subset_closure D h.1 a b).trans (closure_mono (Set.image_subset_range _ _))

section
variable {z : Pt p (Hol Λ.B1.D)} (h : z ∈ spec _)
include h
theorem coord_mem : z (Hol.coord _ 0 1) ∈ Set.Ico 0 1 := ⟨z.nonneg _, PerfectoidCovers.coord_lt_one h 0⟩
theorem size_nonneg : 0 ≤ size z := KoecherPrinciple₂.invValuation_zero.ge.trans (KoecherPrinciple₂.invValuation_strictMonoOn.monotoneOn (by simp) (coord_mem h) (z.nonneg _))
theorem size_eq_zero : size z = 0 ↔ z (Hol.coord _ 0 1) = 0 := by rw [← KoecherPrinciple₂.invValuation_strictMonoOn.injOn.eq_iff (coord_mem h) (y := 0) (by simp), KoecherPrinciple₂.invValuation_zero, size]
theorem size_cont : ContinuousAt size z := (KoecherPrinciple₂.continuousAt_invValuation (coord_mem h)).tendsto.comp ((Pt.continuous_val _).tendsto z)
theorem size_sc (u : K) : size (sc u z) = KoecherPrinciple₂.ab p u * size z := by
  refine tendsto_nhds_unique_of_frequently_eq ((size_cont (mapsTo_comap_actE u h)).tendsto.comp ((Pt.continuous_comap _).tendsto z))
    ((size_cont h).tendsto.const_mul _) ((mem_closure_iff_frequently.1 (dense_cpt h)).mono ?_)
  rintro _ ⟨y, rfl⟩
  simpa only [Function.comp_apply, comap_actE_cpt, size, SheetPushforward.cpt_coord] using (KoecherPrinciple₂.isUltrametricSeminorm_radius Λ).smul u y
theorem size_pos {σ} (n : z (lE Λ σ) ≠ 0) : 0 < size z := (size_nonneg h).lt_of_ne' fun e => n <| by
  rw [PerfectoidCovers.eq_origin Λ.B1.rad_zero h (Fin.forall_fin_one.2 ((size_eq_zero h).1 e)), l_cpt]; simpa using SheetPushforward.l_smul Λ σ 0 0
end
theorem size_tee_pos (σ) : 0 < size (elementT Λ σ) := have ⟨_, h⟩ := SheetPushforward.exists_other F σ; size_pos (cpt_mem _ _) (mt endValue_eq_zero_iff.1 h)

variable (b x j) in
def IsEndAt : Option J → K → Prop
  | none, u => (b ∨ u = 0) ∧ ∃ σ, leg x j = sc u (elementT Λ σ)
  | some i, u => i < j ∧ x (gap Λ j i u) = 0
variable (b x j) in
def Free : Prop := ∀ a u, ¬IsEndAt b x j a u
variable (x j) in
def Off : Prop := ∀ σ, leg x j (lE Λ σ) ≠ 0
theorem IsEndAt.all (h : IsEndAt b x j a u) : IsEndAt True x j a u := by cases a; exacts [⟨.inl trivial, h.2⟩, h]
theorem IsEndAt.not_off (h : IsEndAt b x j none u) : ¬Off x j := fun o => have ⟨σ, e⟩ := h.2; o σ (by rw [e, l_sc, endValue_eq_zero_iff.2 rfl, mul_zero])

theorem mor_fold (i j : J) (u : K) : (LegDisc Λ J).IsMor (LegDisc Λ J) ⊤ fun y => Function.update y j (u • y i) := PerfectoidCovers.mor_pi fun k => by
  by_cases e : k = j <;> simp only [Function.update_apply, e, if_true, if_false]
  exacts [PerfectoidCovers.mor_smul u (PerfectoidCovers.mor_legAt i), PerfectoidCovers.mor_legAt k]

variable (hx : x ∈ spec _)
include hx
theorem comap_fold (h : x (gap Λ j i u) = 0) : x.comap (Hol.pull (LegDisc Λ J) (LegDisc Λ J) fun y => Function.update y j (u • y i)) = x := by
  obtain ⟨Ω, φ, rfl⟩ := x.exists_geo
  have g := PerfectoidCovers.mor_gap (Λ := Λ) j i u
  have z := PerfectoidCovers.mor_const (D := LegDisc Λ J) (E := Λ.B1.D) 0
  have key {f} (m : (LegDisc Λ J).IsMor Λ.B1.D ⊤ f) {t} (h : φ t = 0) (e : ∀ y, Λ.B1.D.T (f y) 0 1 = Hol.ev _ y t) (k a) :
      φ (Hol.pull _ ((LegDisc Λ J).prod Λ.B1.D) (fun y => (id y, f y)) (Hol.coord _ k a)) = k.elim (fun k => φ (Hol.coord _ k a)) fun _ => if a = 0 then 1 else 0 := by
    rcases k with k | k
    · rw [PerfectoidCovers.pull_coord (Disc.isMor_id.prod m) (i := k) fun _ => rfl]; rfl
    refine PerfectoidCovers.chr_eq_zero (t := PerfectoidCovers.chr (φ.comp (Hol.pull _ ((LegDisc Λ J).prod Λ.B1.D) fun y => (id y, f y))) (.inr k)) ((congrArg φ ?_).trans h) a
    ext y; rw [← e, Subsingleton.elim k 0]; exact (Hol.ev_pull (Disc.isMor_id.prod m) y _).trans (PerfectoidCovers.ev_coord _ _ _)
  have e := PerfectoidCovers.point_ext (PerfectoidCovers.comp_mem (Hol.mapsTo_pull (Disc.isMor_id.prod g)) hx) (PerfectoidCovers.comp_mem (Hol.mapsTo_pull (Disc.isMor_id.prod z)) hx) fun k a =>
    (key g (norm_eq_zero.1 h) (by simp) k a).trans (key z (map_zero φ) (by simp [PerfectoidCovers.rad_eq_zero.1 Λ.B1.rad_zero]) k a).symm
  have m : ((LegDisc Λ J).prod Λ.B1.D).IsMor (LegDisc Λ J) ⊤ fun y => Function.update y.1 j (y.1 j - y.2) := PerfectoidCovers.mor_pi fun k => by
    by_cases e : k = j <;> simp only [Function.update_apply, e, if_true, if_false]
    exacts [PerfectoidCovers.mor_sub ((PerfectoidCovers.mor_legAt j).comp Disc.isMor_fst) Disc.isMor_snd, (PerfectoidCovers.mor_legAt k).comp Disc.isMor_fst]
  refine Pt.ext fun t => congrArg (norm : Ω → ℝ) ?_
  have := DFunLike.congr_fun e (Hol.pull _ (LegDisc Λ J) (fun y => Function.update y.1 j (y.1 j - y.2)) t)
  simp only [AlgHom.comp_apply] at this
  refine (congrArg φ ?_).trans (this.trans (congrArg φ ?_)) <;> ext y
  · rw [Hol.ev_pull (mor_fold i j u), Hol.ev_pull (Disc.isMor_id.prod g), Hol.ev_pull m]; simp
  · rw [Hol.ev_pull (Disc.isMor_id.prod z), Hol.ev_pull m]; simp
theorem val_of_gap (h : x (gap Λ j i u) = 0) {s t} (e : ∀ y : J → Λ.B1.X, Hol.ev (LegDisc Λ J) (Function.update y j (u • y i)) s = Hol.ev (LegDisc Λ J) y t) : x s = x t := by
  refine (DFunLike.congr_fun (comap_fold hx h) s).symm.trans (congrArg x ?_)
  ext y; rw [Hol.ev_pull (mor_fold i j u), e]
theorem IsEndAt.leg_eq (h : IsEndAt b x j (some i) u) : leg x j = sc u (leg x i) := Pt.ext fun _ => val_of_gap hx h.2 (by simp)
theorem IsEndAt.off (h : IsEndAt b x j (some i) u) (u0 : u ≠ 0) (o : Off x i) : Off x j := fun σ => by
  rw [h.leg_eq hx, l_sc]; exact mul_ne_zero (norm_ne_zero_iff.2 u0) (o σ)

theorem mem_closure_nodes {a : J → Option J} {u : J → K} (h : ∀ j i, a j = some i → IsEndAt b x j (some i) (u j)) :
    x ∈ closure (cpt (LegDisc Λ J) '' {y | ∀ j i, a j = some i → y j = u j • y i}) := by
  suffices ∀ S : Finset J, x ∈ closure (cpt (LegDisc Λ J) '' {y | ∀ j ∈ S, ∀ i, a j = some i → y j = u j • y i}) by simpa using this .univ
  intro S
  induction S using Finset.induction_on_max with
  | empty => simpa using dense_cpt hx
  | insert j S lt ih =>
    rcases e : a j with _ | i
    · simpa [e] using ih
    rw [← comap_fold hx (h j i e).2]
    refine map_mem_closure (Pt.continuous_comap _) ih ?_
    rintro _ ⟨y, hy, rfl⟩
    refine ⟨_, (Finset.forall_mem_insert ..).2 ⟨?_, fun k m l e => ?_⟩, (PerfectoidCovers.comap_cpt (mor_fold i j (u j)) y).symm⟩
    · simp [e, (h j i e).1.ne]
    · simpa [(lt k m).ne, ((h k l e).1.trans (lt k m)).ne] using hy k m l e

theorem IsEndAt.exists_size (h : IsEndAt b x j a u) {P : ℝ → Prop} (t : ∀ σ, P (size (elementT Λ σ))) (l : ∀ i < j, P (size (leg x i))) :
    ∃ m, P m ∧ size (leg x j) = KoecherPrinciple₂.ab p u * m := by
  rcases a with _ | i
  · obtain ⟨σ, e⟩ := h.2; exact ⟨_, t σ, by rw [e, size_sc (cpt_mem _ _)]⟩
  · exact ⟨_, l i h.1, by rw [h.leg_eq hx, size_sc (leg_mem hx i)]⟩
theorem IsEndAt.eq_zero (h : IsEndAt b x j a u) (l : ∀ i < j, 0 < size (leg x i)) : u = 0 ↔ size (leg x j) = 0 := by
  obtain ⟨m, m0, e⟩ := h.exists_size hx (P := (0 < ·)) size_tee_pos l
  simp [e, m0.ne']
theorem exists_at (h : ¬Off x j) : ∃ u, IsEndAt True x j none u := by
  obtain ⟨σ, e⟩ := not_forall_not.1 h
  exact (SheetPushforward.exists_cpt (leg_mem hx j) e).imp fun u e => ⟨.inl trivial, σ, by rw [← e, sc, comap_actE_cpt]⟩
theorem Free.off (h : Free b x j) (hb : b) : Off x j := by_contra fun n => have ⟨u, e⟩ := exists_at hx n; h none u ⟨.inl hb, e.2⟩
theorem Off.pos (h : Off x j) : 0 < size (leg x j) := size_pos (leg_mem hx j) (h (F.emb (true, 0)))
theorem Free.pos (h : Free b x j) : 0 < size (leg x j) := (size_nonneg (leg_mem hx j)).lt_of_ne' fun e => h none 0 ⟨.inr rfl, F.emb (true, 0), by
  rw [sc, comap_actE_cpt, zero_smul]; exact PerfectoidCovers.eq_origin Λ.B1.rad_zero (leg_mem hx j) (Fin.forall_fin_one.2 ((size_eq_zero (leg_mem hx j)).1 e))⟩
theorem mem_legged : x ∈ NonzeroLegsLocus Λ J ↔ ∀ j, 0 < size (leg x j) := (and_iff_right hx).trans (forall_congr' fun j => by
  rw [(size_nonneg (leg_mem hx j)).lt_iff_ne', Ne, Ne, size_eq_zero (leg_mem hx j), Pt.comap_apply, legAt_coord])
theorem apart_of_free (h : ∀ j, Free b x j) : x ∈ Apart Λ J := ⟨(mem_legged hx).2 fun j => (h j).pos hx, fun i j ne u e =>
  ne.lt_or_gt.elim (fun l => h j (some i) _ ⟨l, gap_symm hx u.ne_zero e⟩) fun l => h i (some j) _ ⟨l, e⟩⟩

theorem IsEndAt.val_none (s0 : 0 ≤ s) (c : IsContour s Ψ) (l : ∀ i < j, 0 < size (leg x i)) (o : b → ∀ i < j, Off x i) (h : IsEndAt b x j none u) (h' : IsEndAt b x j a u') : Ψ a u' = Ψ none u := by
  have z := (h.eq_zero hx l).trans (h'.eq_zero hx l).symm
  by_cases u0 : u = 0
  · rw [u0, z.1 u0, c.small a 0 (by simpa)]
  rcases a with _ | i
  · obtain ⟨σ, e⟩ := h.2
    obtain ⟨σ', e'⟩ := h'.2
    have E (τ) := DFunLike.congr_fun (e'.symm.trans e) (lE Λ τ)
    simp only [l_sc] at E
    obtain rfl : σ' = σ := endValue_eq_zero_iff.1 ((mul_eq_zero.1 ((E σ').symm.trans (by rw [endValue_eq_zero_iff.2 rfl, mul_zero]))).resolve_left (norm_ne_zero_iff.2 u0))
    obtain ⟨τ, ne⟩ := SheetPushforward.exists_other F σ'
    exact c.root _ _ (mul_right_cancel₀ (mt endValue_eq_zero_iff.1 ne) (E τ))
  · exact (h.not_off (h'.off hx (mt z.2 u0) (o (h.1.resolve_right u0) i h'.1))).elim

theorem IsEndAt.val_eq (s0 : 0 < s) (c : IsContour s Ψ) (f : ∀ i < j, Free b x i) (h : IsEndAt b x j a u) (h' : IsEndAt b x j a' u') : Ψ a' u' = Ψ a u := by
  have l (i m) := (f i m).pos hx
  have o (hb i m) := (f i m).off hx hb
  rcases a with _ | i
  · exact h.val_none hx s0.le c l o h'
  rcases a' with _ | i'
  · exact (h'.val_none hx s0.le c l o h).symm
  have z := (h.eq_zero hx l).trans (h'.eq_zero hx l).symm
  by_cases u0 : u = 0
  · rw [u0, z.1 u0, c.small (some i) 0 (by simpa using s0.le), c.small (some i') 0 (by simpa using s0.le)]
  have m := PerfectoidCovers.mor_sub (PerfectoidCovers.mor_smul u (PerfectoidCovers.mor_legAt (Λ := Λ) i)) (PerfectoidCovers.mor_smul u' (PerfectoidCovers.mor_legAt i'))
  have e := (val_of_gap hx h.2 (t := Hol.mk _ fun y => Λ.B1.D.T (u • y i - u' • y i') 0 1) fun y => by rw [Hol.ev_mk (m 0 1)]; simp [h'.1.ne]).symm.trans h'.2
  have g := PerfectoidCovers.van_smul m hx u⁻¹ e (Hol.ev_mk (m 0 1)) (ev_gap (u⁻¹ * u') i i') fun y => by rw [smul_sub, inv_smul_smul₀ u0, mul_smul]
  rcases lt_trichotomy i i' with k | rfl | k
  · exact (f i' h'.1 (some i) _ ⟨k, gap_symm hx (mul_ne_zero (inv_ne_zero u0) (mt z.2 u0)) g⟩).elim
  · refine congrArg _ (by_contra fun ne => (l i h.1).ne' ((size_eq_zero (leg_mem hx i)).2 ?_))
    exact PerfectoidCovers.van_smul (g := (· i)) m hx (u - u')⁻¹ e (Hol.ev_mk (m 0 1)) (fun y => by rw [ev_legAt, PerfectoidCovers.ev_coord]) fun y => by
      rw [← sub_smul, inv_smul_smul₀ (sub_ne_zero.2 (Ne.symm ne))]
  · exact (f i h.1 (some i') _ ⟨k, g⟩).elim

theorem IsEndAt.act (h : IsEndAt b x j a u) (γ : J → Kˣ) : IsEndAt b (x.comap (monomialPullback Λ γ 1)) j a ((γ j / a.elim 1 γ : Kˣ) * u) := by
  rcases a with _ | i
  · exact ⟨h.1.imp_right fun e => by rw [e, mul_zero], h.2.imp fun σ e => by rw [leg_act, e]; simp [sc, comap_actE_cpt, mul_smul]⟩
  · refine ⟨h.1, PerfectoidCovers.van_smul (PerfectoidCovers.mor_gap j i u) hx (γ j) h.2 (ev_gap u j i) (fun y => (eval_actP _ _ _ _).trans (ev_gap _ _ _ _)) fun y => ?_⟩
    simp [smul_sub, smul_smul, mul_right_comm _ u]

theorem tendsto_size (j) : Tendsto (fun y : Sp Λ J => size (leg y j)) (𝓝 x) (𝓝 (size (leg x j))) :=
  (size_cont (leg_mem hx j)).tendsto.comp ((Pt.continuous_comap _).tendsto x)
theorem not_at_near {A : Set K} (c : IsCompact A) (h : ∀ u ∈ A, ¬IsEndAt b x j a u) : ∀ᶠ y in 𝓝 x, ∀ u ∈ A, y ∈ spec _ → ¬IsEndAt b y j a u := by
  refine c.eventually_forall_of_forall_eventually fun u m => ?_
  rcases a with _ | i
  · have : IsClosed {z : Sp Λ J × K | IsEndAt b z.1 j none z.2} := (isClosed_const.union (isClosed_eq continuous_snd continuous_const)).and <| by
      rw [Set.setOf_exists]
      exact isClosed_iUnion_of_finite fun σ => isClosed_eq (Pt.continuous_comap _).fst' ((isContFam_actE.continuousOn (isSpace_spec _)).comp_continuous
        (f := fun z : Sp Λ J × K => (z.2, elementT Λ σ)) (by fun_prop) fun _ => ⟨trivial, cpt_mem _ _⟩ :)
    exact mem_of_superset (this.compl_mem_nhds (h u m)) fun _ k _ => k
  by_cases l : i < j
  · exact ((continuous_swap.tendsto (x, u)).eventually (eventually_nhdsWithin_iff.1 ((continuousOn_gap j i (u, x) ⟨trivial, hx⟩).eventually_ne
      fun e => h u m ⟨l, e⟩))).mono fun _ k m e => k ⟨trivial, m⟩ e.2
  · exact .of_forall fun _ _ e => l e.1

theorem at_near (l : ∀ i < j, 0 < size (leg x i)) {O : Set K} (o : IsOpen O) (h : ∀ u, IsEndAt b x j a u → u ∈ O) :
    ∀ᶠ y in 𝓝 x, y ∈ spec _ → ∀ u, IsEndAt b y j a u → u ∈ O := by
  obtain ⟨m, m0, t, l⟩ := ((eventually_all.2 fun σ => eventually_lt_nhds (size_tee_pos (Λ := Λ) σ)).and
    (eventually_all.2 fun i => eventually_all.2 fun k => eventually_lt_nhds (l i k))).exists_gt
  obtain ⟨M, M1, hM⟩ := ((eventually_ge_atTop 1).and ((tendsto_id.atTop_mul_const m0).eventually_gt_atTop (size (leg x j)))).exists
  filter_upwards [not_at_near hx ((isCompact_closedBall (0 : K) M).diff o) fun u k e => k.2 (h u e), (tendsto_size hx j).eventually_lt_const hM,
    eventually_all.2 fun i => eventually_all.2 fun k => (tendsto_size hx i).eventually_const_lt (l i k)] with y n lt l hy u e
  obtain ⟨m', mm, q⟩ := e.exists_size hy (P := (m < ·)) t l
  refine by_contra fun k => n u ⟨mem_closedBall_zero_iff.2 (le_of_not_ge fun ge => lt.not_ge ?_), k⟩ hy e
  rw [q]; exact mul_le_mul (ge.trans (le_self_pow₀ (M1.trans ge) Module.finrank_pos.ne')) mm.le m0.le (ab_nonneg u)
end ArtinSoluble.L.BerkovichSpaces.ContourIntegrals
