import Gln.GaussianModel.FiniteCovers.Square.Construction.CurveRestriction

noncomputable section
namespace FiniteCoverTheory.Converse.Build
open GaussianFoundations GaussianFoundations.Rules GaussianFoundations.Motives GaussianFoundations.Motives.GaloisCurveConstruction Lin.Sub Places Filter MeasureTheory Set
open Integers (PrimePlace placesOver isClosed_exists_val)
variable {L : Lin} [World L] [Sheaves L] [Places L] {Z Z' : Flow} {D : PrimeDivisors L Nat.Primes} (c : GaussianFoundations.Curve L Z)

theorem parts_stab [Saturated L] (D p) {S : Set Z} (s : IsCompact S) : MeasurableSet[parts D p] {v | ∃ u ∈ S, u ∈ c.stab v} := by
  have one {ι : Type} [Finite ι] (B : L.Sub ι) : MeasurableSet[parts D p] {v : L.Place | ∃ u ∈ S, val v (c.tr u B) = val v B} := by
    obtain ⟨C, l, count, d⟩ := s.isSeparable.exists_countable_dense_subset
    convert MeasurableSet.iInter fun q : {q : ℚ // (0 : ℝ) < q} =>
      .biUnion count fun u _ => parts_dist D p (c.tr u B) B (measurableSet_Iio (a := (q.1 : ℝ)))
    ext v
    have k : Continuous fun u => dist (val v (c.tr u B)) (val v B) := ((val v).continuous.comp (c.continuous_tr B)).dist continuous_const
    simp only [mem_ofPred_eq, mem_iInter, mem_iUnion, exists_prop]
    refine ⟨fun ⟨u, m, e⟩ q => (mem_closure_iff.1 (d m) _ (isOpen_lt k (continuous_const (y := (q.1 : ℝ)))) (by simpa [e] using q.2)).imp
      fun _ => And.symm, fun h => ?_⟩
    by_contra! n
    obtain ⟨a, a0, n⟩ := s.exists_forall_le' k.continuousOn fun u m => dist_pos.2 (n u m)
    obtain ⟨q, q0, q1⟩ := exists_rat_btwn a0
    obtain ⟨u, m, h⟩ := h ⟨q, q0⟩
    exact (n u (l m)).not_gt (lt_trans h q1)
  let I := Σ n, {B : L.Sub (Fin n) // c.Alg B}
  let B (t : Finset I) := sigma fun i : t => i.1.2.1
  have iff t (v : L.Place) u : val v (c.tr u (B t)) = val v (B t) → ∀ i ∈ t, val v (c.tr u i.2.1) = val v i.2.1 := by
    rw [PHom.map_sigma _ fun i : t => i.1.2.2, Lax.map_sigma, Lax.map_sigma, ← dist_eq_zero, dist_sigma, Finset.sum_eq_zero_iff_of_nonneg (by simp)]
    exact fun h i m => dist_eq_zero.1 (h ⟨i, m⟩ (by simp))
  convert (parts_iUnion D p (fun t => (isClosed_exists_val s (c.continuous_tr (B t)) (B t)).isOpen_compl) fun t => (one (B t)).compl).compl
  ext v
  simp only [compl_iUnion, compl_compl, mem_iInter]
  refine ⟨fun ⟨u, m, h⟩ t => ⟨u, m, h _ (c.Alg.sigma fun i => i.1.2.2)⟩, fun h => ?_⟩
  obtain ⟨u, m, h⟩ := s.inter_iInter_nonempty (fun i : I => {u | val v (c.tr u i.2.1) = val v i.2.1})
    (fun i => isClosed_eq ((val v).continuous.comp (c.continuous_tr _)) continuous_const) fun t =>
      (h t).imp fun u h => ⟨h.1, mem_iInter₂.2 (iff t v u h.2)⟩
  refine ⟨u, m, fun ι _ B b => ?_⟩
  have : val v (c.tr u (B.reindex (Finite.equivFin ι))) = val v (B.reindex _) := mem_iInter.1 h ⟨_, _, c.Alg.reindex b⟩
  rwa [PHom.map_reindex _ _ b, Lax.map_reindex, Lax.map_reindex, ← dist_eq_zero, dist_reindex, dist_eq_zero] at this

variable (D) in
structure Chooses (θ : PrimePlace L → Z) : Prop where
  ord_eq (p) : D.ord p =ᵐ[volume] c.ord p
  pos (x) : Z.pos (θ x) = Real.log x.1
  isPart (p) {U} : MeasurableSet U → IsPart D p {v | θ (p, v) ∈ U}
  mem (p) : ∀ᵐ v ∂placesOver D p, θ (p, v) ∈ c.stab v

theorem exists_chooses [Saturated L] [PrimeCrossings c] (e : ∀ p, D.ord p =ᵐ[volume] c.ord p) : ∃ θ, Chooses D c θ := by
  have k (p : Nat.Primes) := Z.isCompact_preimage_pos (isCompact_singleton (x := Real.log p))
  choose f m h using fun p : Nat.Primes => @exists_selection _ _ (parts D p) _ _ _ _ (fun v => Z.pos ⁻¹' {Real.log p} ∩ c.stab v)
    (Z.real (Real.log p)) (fun v => (k p).isClosed.inter (c.isClosed_stab v))
    fun T t => (@measurableSet_setOfPred _ (parts D p) _).1 (by simpa only [mem_inter_iff, and_assoc, SetLike.mem_coe] using parts_stab c D p (t.inter (k p)))
  refine ⟨fun x => f x.1 x.2, e, fun x => (h x.1 x.2).elim (·.1) fun h => by rw [h.2, Z.pos_real],
    fun p _ u => ⟨(m p u).1, Saturated.out (m p u).2⟩, fun p => ?_⟩
  filter_upwards [Integers.ae_order_pos D p, (Integers.placesOver_ac D p).ae_le ((e p).and (c.ord_pos_iff p))] with v pos ⟨e, l⟩
  exact ((h p v).resolve_right (·.1 ((l.1 (e ▸ pos)).mem.imp fun _ => And.symm))).2

variable {c} {θ : PrimePlace L → Z} (H : Chooses D c θ)
include H

theorem Chooses.measurable : Measurable θ := measurable_from_prod_countable_right fun p _ u => (H.isPart p u).1

theorem Chooses.exists_curve [Crossings.Arith c] (q : Onto Z Z') (lie : Z'.Lie) :
    ∃ C : FullCurve D Z', C.Sharp ∧ (∀ w ψ, C.K w ψ = c.kernel w (ψ ∘ q)) ∧ (∀ ψ, C.energy ψ = c.energy (ψ ∘ q)) ∧
      C.sites = (⋃ w, (c.factor w).sites) ∧ C.frob = q ∘ θ ∧ ∀ p, p ∈ C.good ↔ ∀ᵐ v ∂placesOver D p, ∀ u ∈ c.stab v, Z.pos u = 0 → q u = 1 := by
  classical
  obtain ⟨M, K, energy, good, per⟩ := Crossings.exists_curve c q H.ord_eq lie
  have sub w := subset_iUnion (fun w => (c.factor w).sites) w
  have pos x := (q.pos_hom _).trans (H.pos x)
  have e p (g : p ∈ M.good) : ∀ᵐ v ∂placesOver D p, M.frob (p, v) = (q ∘ θ) (p, v) := by
    filter_upwards [per p g, H.mem p] with v a b
    obtain ⟨n, (k : _ = q _)⟩ := Subgroup.mem_zpowers_iff.1 (a.subset ⟨_, b, rfl⟩)
    obtain rfl : n = 1 := by simpa [M.pos_frob, H.pos, (Crossings.log_pos p).ne'] using congrArg Z'.pos k
    simpa using k
  have move {p} (g : p ∈ M.good) {P : L.Place → Z' → Prop} (h : ∀ᵐ v ∂placesOver D p, P v (M.frob (p, v))) :
      ∀ᵐ v ∂placesOver D p, P v ((q ∘ θ) (p, v)) := by filter_upwards [h, e p g] with v a b using b ▸ a
  refine (fun chain_all equidistributed => ⟨{ M with
    sites := ⋃ w, (c.factor w).sites, chain_all, equidistributed
    countable := countable_iUnion fun _ => Factor.countable _
    on_K w ψ := K w ψ ▸ On.mono (Factor.on_K ..) (sub w)
    chain p g w n := (chain_all p g w n).imp fun _ h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.mono fun _ => FullCurveStrips.vanishes⟩
    frob := q ∘ θ, measurable_frob := q.hom.continuous.measurable.comp H.measurable, pos_frob := pos
    crossing p g := by filter_upwards [M.crossing p g, e p g] with v a b using b ▸ a
    crossing_all p g := by filter_upwards [M.crossing_all p g, e p g] with v a b using b ▸ a
    conj_frob p g z := (Measure.map_congr ((e p g).mono fun _ h => by simp only [h])).trans ((M.conj_frob p g z).trans (Measure.map_congr (e p g)))
    one_class p g := (M.one_class p g).imp fun z => move g (P := fun _ => IsConj z) },
    SlidingFunctions.Curves.sharp_quotient q H.ord_eq _ K fun p g => move g (P := fun v z => q '' c.stab v = Subgroup.zpowers z) (per p g),
    K, energy, rfl, rfl, good⟩) (fun p _ w n => ?_) fun f a b => ?_
  · obtain ⟨T, anti, const, rank, h⟩ := Crossings.exists_chain c p n
    refine ⟨T, anti, fun a => ⟨(const a).1, On.mono (const a).2 (sub w)⟩, rank, ?_⟩
    filter_upwards [Integers.ae_order_pos D p, (Integers.placesOver_ac D p).ae_le (h.and (H.ord_eq p))] with v pos ⟨k, e⟩ a h ξ α o m n le l
    rw [e, K]
    refine k (e ▸ pos) a h ξ _ (q.isOpenProfile o).profile ((q.mass_comp o.lsc.measurable).trans_lt m) n.le
      (fun z => (le _).trans (show Crossings.intervalSlab Z' .. ≤ _ from ?_)) l.1
    have := Real.log_two_gt_d9.trans_le (Real.log_le_log two_pos (Crossings.two_le p))
    simp only [Crossings.intervalSlab_apply, q.pos_hom]; grind
  refine (Square.Build.equidistributed_congr (θ' := fun x => if x.1 ∈ M.good then M.frob x else q (θ x)) M.equidistributed M.pos_frob
    (fun x => by split_ifs; exacts [M.pos_frob x, pos x]) (M.eventually_good.mono fun p g v => ite_eq_left g) f a b).congr
      fun t => tsum_congr fun p => congrArg _ (integral_congr_ae ?_)
  by_cases g : p ∈ M.good
  exacts [(e p g).mono fun v h => by simp [g, h], by simp [g]]

end FiniteCoverTheory.Converse.Build
