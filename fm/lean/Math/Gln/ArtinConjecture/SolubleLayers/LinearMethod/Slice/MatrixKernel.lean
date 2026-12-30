import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Slice.OneLayer
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Slice.GeneratorRescaling
noncomputable section
namespace ArtinSoluble.L.SliceTheory
open Function Charts
open G (Spec Full SkewPair polys rk deg Distinct)
open G.Can (BundledLayer Case Ker)
variable {p : ℕ} [Fact p.Prime] {D : Setting p} {X : R.Slice D.toR} {O O' ι κ σ : Type} [CommRing O] [CommRing O']
  [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype σ] [DecidableEq σ] {M : Meas X} {Q : Finset D.Probe}

open Filter hiding pmap
open Finset Can
open G (Pair ents diff enough part)
open G.Gauge (pmap)

variable (X) in
include X in
theorem Can.exists_more (𝓒 : Finset (Case D.toR)) (n : ℕ) : ∃ N : Finset D.Probe, N.card = n ∧ ∀ x ∈ 𝓒, x.L.Splits (x.Q ∪ N) := by
  obtain ⟨_, 𝓕, h𝓕, -⟩ := (R.Setting.memOpenSet_bot (D := D.toR) (X := X.toSliceRing)).exists_generic
  have new (Q : Finset D.Probe) := h𝓕.notMem ((D.isPrimeSet_primesUnderProbes Q).mono D.setting_le_conjugationFixedField)
  induction n with
  | zero => exact ⟨∅, rfl, fun x _ => by simpa using x.splits⟩
  | succ n ih =>
    obtain ⟨N, rfl, hN⟩ := ih
    obtain ⟨q, h1, h2⟩ := h𝓕.exists <| (new N).and <| 𝓒.eventually_all.2 fun x _ => (new (x.Q ∪ N)).and (h𝓕.split x.L)
    refine ⟨insert q N, card_insert_of_notMem fun k => h1 ⟨q, k, Place.mem_prime_self _ _⟩, fun x hx => ?_⟩
    rw [union_insert]
    constructor <;> simp only [forall_mem_insert]
    · exact ⟨⟨by simp, fun a ha k => ((h2 x hx).1 ⟨a, ha, G.PlaceDescent.mem_prime_symm k⟩).elim⟩,
        fun a ha => ⟨fun k => ((h2 x hx).1 ⟨a, ha, k⟩).elim, (hN x hx).distinct a ha⟩⟩
    · exact ⟨(h2 x hx).2, (hN x hx).split⟩

abbrev Can.cut (g : Pair D.Probe O) (Q : Finset D.Probe) : Pair Q O := fun t => (g t).submatrix Subtype.val Subtype.val

theorem Can.eventually_kernel (hM : M.Laws) (am : M.Ample) (pu : M.Pure) (T : Finset D.Probe) : ∀ᶠ y : Gen X in big X, y.x.Anti →
    ∃ g : Pair D.Probe y.V.O, ∀ Q ⊆ T, (BundledLayer.K D.toR).Splits Q → enough (rk D.toR D.K) ≤ Q.card → BasePair M y (cut g Q) := by
  obtain ⟨r, r1, r2⟩ : ∃ r : D.Probe → D.Probe, (∀ q, (r q).w.prime D.K = q.w.prime D.K) ∧
      ∀ q q', q.w.prime D.K = q'.w.prime D.K → r q = r q' :=
    let s := Setoid.ker fun q : D.Probe => q.w.prime D.K
    ⟨fun q => (Quotient.mk s q).out, Quotient.mk_out (s := s), fun _ _ e => congrArg Quotient.out (Quotient.sound e)⟩
  have inj {Q} (h : (BundledLayer.K D.toR).Splits Q) : Set.InjOn r Q := fun a ha b hb e =>
    h.distinct a ha b hb (by rw [← r1, e, r1]; exact Place.mem_prime_self _ _)
  by_cases en : enough (rk D.toR D.K) ≤ (T.image r).card
  swap
  · exact .of_forall fun _ _ => ⟨0, fun Q hQ h k =>
      (en (k.trans (card_le_card_of_injOn r (fun _ a => mem_image_of_mem r (hQ a)) (inj h)))).elim⟩
  have sp : (BundledLayer.K D.toR).Splits (T.image r) := ⟨forall_mem_image.2 fun a _ => forall_mem_image.2 fun b _ k =>
    r2 _ _ (by rw [← r1 a, ← r1 b, Place.prime_eq_of_mem k]), fun _ _ => inf_le_right⟩
  have : Nonempty (T.image r) := (card_pos.1 (by unfold enough at en; omega)).to_subtype
  choose! f hf using fun q (h : q ∈ T) => (⟨⟨_, mem_image_of_mem r h⟩, rfl⟩ : ∃ a : T.image r, a.1 = r q)
  filter_upwards [eventually_up hM am pu sp en] with y u an
  obtain ⟨g, hg⟩ := (u an).exists_base
  choose γ hK hγ using fun q : D.Probe => (show q.w ∈ (r q).w.prime D.K by rw [r1]; exact Place.mem_prime_self _ _)
  choose s s1 s2 using fun q => exists_sqrt y ⟨γ q, hK q⟩
  refine ⟨fun t => .of fun a b => s a * g t (f a) (f b) * s b, fun Q hQ h en => ?_⟩
  have : Nonempty Q := (card_pos.1 (by unfold enough at en; omega)).to_subtype
  have e (q : Q) := hf q (hQ q.2)
  have i : Injective fun q : Q => f q := fun a b k => Subtype.ext (inj h a.2 b.2 (by rw [← e, ← e]; exact congrArg _ k))
  obtain ⟨ρ, hρ⟩ := i.hasLeftInverse
  refine ⟨⟨fun t a b => ?_, .trans ?_ ((Matrix.rank_submatrix_le (diff (pmap y.V.inc g)) (fun q : Q => f q) fun q : Q => f q).trans hg.rank)⟩,
    fun t => funext fun J => ?_, fun N k => ?_⟩
  · have : g t (f b) (f a) = -g t (f a) (f b) := Subtype.ext (hg.skew t _ _)
    exact congrArg y.V.inc (show s b * g t (f b) (f a) * s a = -(s a * g t (f a) (f b) * s b) by rw [this]; ring)
  · let d := Matrix.diagonal fun q : Q => y.V.inc (s q)
    refine .trans (congrArg _ ?_).le ((Matrix.rank_mul_le_left _ d).trans (Matrix.rank_mul_le_right d _))
    ext a b; rw [Matrix.mul_diagonal, Matrix.diagonal_mul]; simp [diff]; ring
  · rw [(u an).AK_eq_prod_mul_part h i (fun q => ⟨γ q, hK q⟩) fun q => by rw [e]; exact hγ q, ← hg.poly, G.part_pminor_eq_pminor_submatrix i]
    simp only [← s2]; exact pminor_scale (fun q : Q => s q) _ J
  · exact ((hg.univ (fun t => (N t).submatrix ρ ρ) ⟨fun t _ _ => k.skew t _ _, (Matrix.rank_submatrix_le (diff N) ρ ρ).trans k.rank⟩).comp
      fun s : Bool × Q × Q => (s.1, f s.2.1, f s.2.2)).congr (fun _ => by simp [ents, s1]) fun s => congrArg₂ (N s.1) (hρ _) (hρ _)

theorem Meas.Laws.eventually_solves (hM : M.Laws) (am : M.Ample) (pu : M.Pure) (𝓒 : Finset (Case D.toR)) :
    ∀ᶠ y : Gen X in big X, y.x.Anti → ∃ P : Ker D.toR y.Ω, ∀ c ∈ 𝓒, M.Solves y P c ∧
      (G.enough (rk D.toR D.K) ≤ c.Q.card → GaugeRigidity.large (Fintype.card c.L.Gal) ≤ c.Q.card → ∃ S : G.TwistRankBound.Sp y.Ω y.V.κ,
        GaugeRigidity.Residual p (rk D.toR D.K) S c.L.ωGal (fun t => c.L.block c.Q (P t c.L) 1) fun t => c.L.on c.Q (P t c.L)) := by
  obtain ⟨𝓛, fin, mem⟩ : ∃ 𝓛 : Set (BundledLayer D.toR), 𝓛.Finite ∧ ∀ B, B ∈ 𝓛 ↔ ∃ x ∈ 𝓒, x.L.U ≤ B.U :=
    ⟨_, 𝓒.finite_toSet.biUnion fun x _ => (lay x.safe).finite_ge, by simp⟩
  obtain ⟨n, en, lg⟩ := ((eventually_ge_atTop (enough (rk D.toR D.K))).and
    (fin.eventually_all.2 fun B _ => eventually_ge_atTop (GaugeRigidity.large (Fintype.card B.Gal)))).exists
  obtain ⟨N, rfl, hN⟩ := exists_more X 𝓒 n
  obtain ⟨T, hT⟩ : ∃ T, ∀ x ∈ 𝓒, x.Q ∪ N ⊆ T := ⟨_, fun _ => subset_biUnion_of_mem fun x : Case D.toR => x.Q ∪ N⟩
  have H := fin.eventually_all.2 fun L hL => T.powerset.eventually_all.2 fun Q _ => eventually_all.2 fun h : L.Splits Q ∧ N ⊆ Q =>
    eventually_final hM am pu h.1 (en.trans (card_le_card h.2)) ((lg L hL).trans (card_le_card h.2))
  have H' := 𝓒.eventually_all.2 fun x _ => eventually_all.2 fun a => eventually_all.2 <|
    eventually_final hM am pu (N := lay x.safe) ⟨x.splits.distinct, x.splits.split⟩ a
  filter_upwards [H, H', eventually_kernel hM am pu T] with y H H' hg an
  obtain ⟨g, hg⟩ := hg an
  let ok (L : BundledLayer D.toR) (Q) := L ∈ 𝓛 ∧ Q ⊆ T ∧ L.Splits Q ∧ N ⊆ Q
  replace H {L Q} (h : ok L Q) := H L h.1 Q (mem_powerset.2 h.2.1) h.2.2 an _
    (hg Q h.2.1 (h.2.2.1.mono L.le_K) (en.trans (card_le_card h.2.2.2)))
  have (t) (L : BundledLayer D.toR) (a b : D.Probe × L.Gal) : ∃ v, ∀ Q P, ok L Q → Sol M y L (cut g Q) P →
      ∀ ha hb, v = P t (⟨a.1, ha⟩, a.2) (⟨b.1, hb⟩, b.2) := by
    by_cases h : ok L (insert a.1 (insert b.1 N))
    · obtain ⟨P₀, f⟩ := H h
      exact ⟨_, fun Q P k s ha hb => (congrFun₂ (f.sol.restrict (insert_subset ha (insert_subset hb k.2.2.2)) s (H k).choose_spec.up t rfl)
        (⟨a.1, mem_insert_self _ _⟩, a.2) (⟨b.1, mem_insert_of_mem (mem_insert_self _ _)⟩, b.2)).symm⟩
    · refine ⟨0, fun Q P ⟨k1, k2, k3, k4⟩ _ ha hb => (h ?_).elim⟩
      have le := insert_subset ha (insert_subset hb k4)
      exact ⟨k1, le.trans k2, ⟨fun _ a _ b => k3.distinct _ (le a) _ (le b), fun _ a => k3.split _ (le a)⟩,
        (subset_insert _ _).trans (subset_insert _ _)⟩
  choose! Γ hΓ using fun t (L : D.Layer) (a b : D.Probe × L.Gal) (s : L.Safe) => this t (lay s) a b
  refine ⟨Γ, fun x hx => ?_⟩
  have ok' {L} (le : x.L ≤ L) : ok (lay (x.safe.mono le)) (x.Q ∪ N) :=
    ⟨(mem _).2 ⟨x, hx, le⟩, hT x hx, ⟨(hN x hx).distinct, ((hN x hx).mono le).split⟩, subset_union_right⟩
  obtain ⟨P, f⟩ := H (ok' le_rfl)
  let i : x.Q ↪ ↥(x.Q ∪ N) := Subtype.impEmbedding _ _ fun _ => mem_union_left _
  let j : x.L.Places x.Q ↪ ↥(x.Q ∪ N) × (lay x.safe).Gal := i.prodMap (.refl _)
  have e (t) (q q' : x.Q) (a b) : Γ t x.L (q, a) (q', b) = P t (j (q, a)) (j (q', b)) :=
    hΓ t _ _ _ _ _ P (ok' le_rfl) f.sol _ _
  have e1 (t) : x.L.on x.Q (Γ t x.L) = (P t).submatrix j j := Matrix.ext fun _ _ => e t _ _ _ _
  have e2 (t) : x.L.block x.Q (Γ t x.L) 1 = (pmap y.V.inc (cut g (x.Q ∪ N)) t).submatrix i i := Matrix.ext fun q q' =>
    (Fintype.sum_congr _ _ fun y => (mul_one _).trans (e t q q' 1 y)).trans ((f.sol t).1.row (i q, 1) (i q'))
  refine ⟨⟨⟨fun t => ?_, fun t q hq q' hq' k a b => ?_, fun t L le q hq q' hq' a k => ?_, fun ι _ _ a b lt => ?_⟩,
    fun t => ?_, fun t => ?_⟩, fun a b => ⟨y.sp, ?_⟩⟩
  · rw [e1]; exact fun z w => f.sol.skew f.up f.base t (j z) (j w)
  · rw [e t ⟨q, hq⟩ ⟨q', hq'⟩, e t ⟨q, hq⟩ ⟨q', hq'⟩]; exact (f.sol.stable f.up t).inv k _ _ a b
  · obtain ⟨P₁, s, push⟩ := f.push (lay (x.safe.mono le)) le
    simp only [e t ⟨q, hq⟩ ⟨q', hq'⟩]
    exact (hΓ t L _ _ _ _ P₁ (ok' le) s _ _).trans (BundledLayer.pushes_apply (push t) (i ⟨q, hq⟩) (i ⟨q', hq'⟩) a k)
  · rw [e1, e1]
    by_contra k
    have := (Matrix.rank_submatrix_le (diff P) (j ∘ a) (j ∘ b)).trans (f.sol.rank f.up f.base)
    rw [Matrix.rank_of_isUnit _ ((Matrix.isUnit_iff_isUnit_det _).2 (Ne.isUnit (by exact k)))] at this
    exact lt.not_ge this
  · rw [e1, ← G.part_pminor_eq_pminor_submatrix j.injective, (f.sol t).2]
    exact congrArg (y.V.inc ∘ ·) (hM.A_comp y.near f.up.atL t j.injective).symm
  · rw [e2, ← G.part_pminor_eq_pminor_submatrix i.injective, f.base.poly']
    exact congrArg (y.V.inc ∘ ·) (hM.A_comp y.near (f.up.atK false) t i.injective).symm
  · obtain ⟨P₀, f₀⟩ := H' x hx a b an _ (hg x.Q (subset_union_left.trans (hT x hx)) ⟨x.splits.distinct, fun _ _ => inf_le_right⟩ a)
    rw [funext e2, funext fun t => (e1 t).trans (f₀.sol.restrict subset_union_left f.sol f.up t rfl)]
    exact f₀.residual

end ArtinSoluble.L.SliceTheory
