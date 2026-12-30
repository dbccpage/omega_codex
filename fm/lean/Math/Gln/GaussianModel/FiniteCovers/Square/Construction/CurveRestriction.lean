import Gln.GaussianModel.Foundations.SlidingFunctions.Curves.Covers

noncomputable section
namespace FiniteCoverTheory.Square.Build
open GaussianFoundations GaussianFoundations.Rules GaussianFoundations.Motives Filter MeasureTheory Set
open Integers (PrimePlace placesOver)

variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow} {D : PrimeDivisors L Nat.Primes}

theorem equidistributed_congr {θ θ' : PrimePlace L → Z} (h : Equidistributed D θ) (pos : ∀ x, Z.pos (θ x) = Real.log x.1)
    (pos' : ∀ x, Z.pos (θ' x) = Real.log x.1) (e : ∀ᶠ p in cofinite, ∀ v, θ' (p, v) = θ (p, v)) : Equidistributed D θ' := by
  intro f c k
  obtain ⟨b, low⟩ := (k.image Z.continuous_pos).bddBelow
  obtain ⟨B, bad⟩ := (e.image fun p : Nat.Primes => Real.log p).bddAbove
  refine (h f c k).congr' ((eventually_gt_atTop (B - b)).mono fun t l => tsum_congr fun p => congrArg _ ?_)
  by_cases g : ∀ v, θ' (p, v) = θ (p, v)
  · simp only [g]
  have z {u} (e : Z.pos u = Real.log p) : f (Z.real (-t) * u) = 0 := image_eq_zero_of_notMem_tsupport fun m => by
    have := low ⟨_, m, rfl⟩; simp [e] at this; linarith [bad ⟨p, g, rfl⟩]
  simp [z (pos (p, _)), z (pos' (p, _))]

theorem exists_restrict (M : FullCurve D Z) {G : Set Nat.Primes} (le : G ⊆ M.good) (ev : ∀ᶠ p in cofinite, p ∈ G) {θ : PrimePlace L → Z}
    (m : Measurable θ) (pos : ∀ x, Z.pos (θ x) = Real.log x.1) (e : ∀ p ∈ G, ∀ v, θ (p, v) = M.frob (p, v)) :
    ∃ C : FullCurve D Z, (M.Sharp → C.Sharp) ∧ C.good = G ∧ C.frob = θ ∧ C.sites = M.sites ∧ C.K = M.K ∧ C.energy = M.energy := by
  refine ⟨{ M with
    good := G, eventually_good := ev, frob := θ, measurable_frob := m, pos_frob := pos
    crossing p g := by simpa only [e p g] using M.crossing p (le g)
    conj_frob p g := by simpa only [e p g] using M.conj_frob p (le g)
    equidistributed := equidistributed_congr M.equidistributed M.pos_frob pos (ev.mono e)
    chain p g := M.chain p (le g)
    apart p g := M.apart p (le g)
    crossing_all p g := by simpa only [e p g] using M.crossing_all p (le g)
    chain_all p g := M.chain_all p (le g)
    apart_all p g := M.apart_all p (le g)
    one_class p g := by simpa only [e p g] using M.one_class p (le g) }, fun s => ⟨fun p g => ?_⟩, rfl, rfl, rfl, rfl, rfl⟩
  filter_upwards [s.out p (le g)] with v ⟨a, b, c, d, t, l⟩
  rw [← e p g] at b c l
  exact ⟨a, b, c, d, t, l⟩

variable (Z) in
abbrev same : Onto Z Z := .ofHom (.id Z)

@[simp] theorem same_apply (z : Z) : same Z z = z := rfl

theorem exists_full (c : GaussianFoundations.Curve L Z) [Crossings.Arith c] (e : ∀ p, D.ord p =ᵐ[volume] c.ord p) (lie : Z.Lie) :
    ∃ M : FullCurve D Z, M.sites = (⋃ w, (c.factor w).sites) ∧ M.K = c.kernel ∧ M.energy = c.energy ∧
      (∀ p, p ∈ M.good ↔ ∀ᵐ v ∂placesOver D p, ∀ u ∈ c.stab v, Z.pos u = 0 → u = 1) ∧
      ∀ p ∈ M.good, ∀ᵐ v ∂placesOver D p, c.stab v = Subgroup.zpowers (M.frob (p, v)) := by
  obtain ⟨M, K, energy, good, per⟩ := Crossings.exists_curve c (same Z) e lie
  replace K : M.K = c.kernel := funext₂ K
  have sub w := subset_iUnion (fun w => (c.factor w).sites) w
  refine (fun chain_all => ⟨{ M with
    sites := ⋃ w, (c.factor w).sites, chain_all
    countable := countable_iUnion fun _ => Factor.countable _
    on_K w ψ := K ▸ On.mono (Factor.on_K ..) (sub w)
    chain p g w n := (chain_all p g w n).imp fun _ h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.mono fun _ => FullCurveStrips.vanishes⟩ },
    rfl, K, funext energy, good, fun p g => (per p g).mono fun v h => SetLike.coe_injective ((image_id _).symm.trans h)⟩) fun p _ w n => ?_
  obtain ⟨T, anti, const, rank, h⟩ := Crossings.exists_chain c p n
  refine ⟨T, anti, fun a => ⟨(const a).1, On.mono (const a).2 (sub w)⟩, rank, ?_⟩
  filter_upwards [Integers.ae_order_pos D p, (Integers.placesOver_ac D p).ae_le (h.and (e p))] with v pos ⟨k, e⟩ a h ξ α o m n le l
  rw [e, K]
  refine k (e ▸ pos) a h ξ _ o.profile m n.le (fun z => (le _).trans (show Crossings.intervalSlab Z .. ≤ _ from ?_)) l.1
  have := Real.log_two_gt_d9.trans_le (Real.log_le_log two_pos (Crossings.two_le p))
  simp only [Crossings.intervalSlab_apply]; grind

end FiniteCoverTheory.Square.Build
