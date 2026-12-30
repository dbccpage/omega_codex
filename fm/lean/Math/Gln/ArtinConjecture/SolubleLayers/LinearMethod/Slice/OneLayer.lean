import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Slice.BaseField
import Gln.ForMathlib.Compatibility.MemLp
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Slice.InductiveStep
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Rigidity.RelativeGauge
import Gln.ArtinConjecture.SolubleLayers.TwistPolynomials.CanonicalMatrices.DominantTwists
noncomputable section
namespace ArtinSoluble.L.SliceTheory
open Function Charts
open G (Spec Full SkewPair polys rk deg Distinct)
open G.Can (BundledLayer Case Ker)
variable {p : ℕ} [Fact p.Prime] {D : Setting p} {X : R.Slice D.toR} {O O' ι κ σ : Type} [CommRing O] [CommRing O']
  [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype σ] [DecidableEq σ] {M : Meas X} {Q : Finset D.Probe}
  {y : Gen X} {B L : BundledLayer D.toR} {g : G.Pair Q y.V.O}
open Filter
open G (Pair ents diff enough part ev Pushes)
open G.Gauge (pmap)
namespace Can

variable (M y L g) in
def Sol (P : Pair (Q × L.Gal) y.Ω) : Prop := ∀ t, GaugeRigidity.Good (pmap y.V.inc g t) (P t) ∧ pminor (P t) = y.V.inc ∘ M.LayerPolynomials L y.x Q t

theorem Up.inv (u : Up M Q y L) (t) (k : L.Gal) : part (Prod.map id (k * ·)) (y.V.inc ∘ M.LayerPolynomials L y.x Q t) = y.V.inc ∘ M.LayerPolynomials L y.x Q t :=
  congrArg (y.V.inc ∘ ·) (u.laws.AL_galois_invariant y.near t (u.laws.isUnit u.reg t u.atL) u.splits u.unram (u.anti.thru Q) k)

theorem Up.artinω (u : Up M Q y L) (e : L.U = D.Kω) (t v) : G.ev (y.V.inc ∘ M.LayerPolynomials L y.x Q t) (v ∘ Prod.fst) =
    G.ev (y.V.inc ∘ M.BaseFieldPolynomials false y.x Q t) v * G.ev (y.V.inc ∘ M.BaseFieldPolynomials true y.x Q t) v := by
  rw [Meas.LayerPolynomials, show Fld.of L = .Kω from Fld.ext e]
  exact u.laws.ev_artinω u.reg t (u.atK false) (e ▸ above_K u.splits) _ v

namespace Sol
variable {P : Pair (Q × L.Gal) y.Ω} (s : Sol M y L g P) (u : Up M Q y L)
include s u

theorem stable (t) : GaugeRigidity.Stable (pmap y.V.inc g t) (P t) := ⟨fun k => (s t).1.invariant (by rw [(s t).2, u.inv]), (s t).1.row⟩

theorem rank (h : BasePair M y g) : (diff P).rank ≤ rk D.toR L.U := by
  obtain ⟨P', r, k⟩ := u.exists_stable h
  rwa [← show P' = P from funext fun t => (s t).1.unique ((k t).2.trans (s t).2.symm) (k t).1.sums]

theorem skew (h : BasePair M y g) (t) : IsSkew (Prod.map id L.cGal) (P t) := fun z => by
  have inv : Involutive L.cGal := fun x => congrArg Prod.snd (u.splits.lines.invol L.is.isFld (z.1, x))
  refine ((s t).1.firm_of_good_of_alternating (h.skew t)).skew (inv.toPerm _) (fun J => ?_) z
  rw [(s t).2]
  exact congrArg y.V.inc (u.laws.AL_image_cGal_eq_neg_one_pow_mul y.near t (u.laws.isUnit u.reg t u.atL) u.splits u.unram u.anti J)

end Sol

theorem Up.start (u : Up M Q y L) (h : BasePair M y g) : ∃ P, Sol M y (.K D.toR) g P := by
  have en := u.enough
  choose P h1 h2 using fun t => (GaugeRigidity.Solved.start (H := (BundledLayer.K D.toR).Gal) (a := pminor (pmap y.V.inc g t))
    (by rw [Fintype.card_coe]; unfold G.enough at en; omega) y.two_ne ⟨_, rfl⟩ fun N k =>
      (h.spec (N := fun _ => N) ⟨fun _ => k, by simp [diff]⟩).polys.comp (Prod.mk t)).good _ rfl
  exact ⟨P, fun t => ⟨h2 t, by rw [h1, h.poly', u.AL_baseField_eq_part_AK]; rfl⟩⟩

theorem eventually_step (hM : M.Laws) (am : M.Ample) (st : G.Step D.toR B.U L.U) (sp : L.Splits Q)
    (lg : GaugeRigidity.large (Fintype.card L.Gal) ≤ Q.card) (t) : ∀ᶠ y : Gen X in big X, Up M Q y L → ∀ (g : Pair Q y.V.O) P, BasePair M y g → Sol M y B g P →
    ∃ P', pminor P' = y.V.inc ∘ M.LayerPolynomials L y.x Q t ∧ GaugeRigidity.Good (pmap y.V.inc g t) P' ∧ G.Can.Cover (P t) P' (BundledLayer.res (L := L) (B := B) st.galois.le) := by
  have le : L.U ≤ B.U := st.galois.le
  filter_upwards [hM.eventually_step am st (splits_top sp) (above_L sp le) (fun z => z.1.2) t] with y hub u g P h s
  obtain ⟨n, b, one, artin, -, moves⟩ := hub (u.anti.thru Q)
  replace moves := moves _ (h.skew t) (h.poly' t)
  have d (z : Q × B.Gal) : deg B.U L.U (layerLine B Q z).w = 1 := G.PlaceDescent.deg_eq_one.2 fun _ k => sp.split' (B.place_mem_primesUnderProbes z) ⟨k.1, B.le_K k.2⟩
  simp only [d, Nat.cast_one, one_mul] at artin
  obtain ⟨P', -, k⟩ := u.exists_stable h
  rw [← (k t).2]
  refine GaugeRigidity.Step.exists_good (b := b) ?_ (s.stable (u.mono le) t).inv (fun δ => by intros; exact (k t).1.inv ..) (s t).1
  rw [h.poly', (s t).2, (k t).2]
  refine ⟨BundledLayer.res_surjective le, BundledLayer.card_ker le ▸ BundledLayer.step_prime st, by simpa using lg, ⟨_, (k t).2⟩, u.inv t, one, artin, moves, ?_⟩
  obtain ⟨a, e⟩ | e := st.degree
  · obtain rfl : B = .K D.toR := BundledLayer.ext a
    refine .inr fun x z ne e0 => ?_
    have h1 := (GaugeRigidity.artin_jet (u.one (u.mono le).atL t) one artin x z).2 (ne_of_apply_ne _ ne)
    have h2 := (GaugeRigidity.artin_jet (σ := Unit) (u.one (u.atK false) t) (fun _ => u.one (u.atK true) t)
      (fun v => (u.artinω e t v).trans (by rw [Fintype.prod_unique])) x.1 z.1).2 ne
    have f (w : Q × L.Gal) (x : Q × (BundledLayer.K D.toR).Gal) : Prod.map id (BundledLayer.res le) w = x ↔ w.1 = x.1 := Prod.fst_injective.eq_iff.symm
    have h3 : G.br (y.V.inc ∘ M.LayerPolynomials (.K D.toR) y.x Q t) x z = G.br (y.V.inc ∘ M.BaseFieldPolynomials false y.x Q t) x.1 z.1 := by
      rw [u.AL_baseField_eq_part_AK]; simp [G.br, part]
    simp only [f] at h1
    rw [Fintype.sum_unique (ι := Unit)] at h2
    have := u.valuation_bracket_eq_one true t ne
    rw [show G.br (y.V.inc ∘ M.BaseFieldPolynomials true y.x Q t) x.1 z.1 = 0 by linear_combination h1 - h2 + h3 + e0] at this
    simp at this
  · refine .inl ⟨y.V.O, fun _ => Subtype.property _, fun _ => Subtype.property _, fun _ => Subtype.property _, ?_,
      fun _ _ ne => (u.valuation_bracket_eq_one _ t ne).ge⟩
    rw [BundledLayer.card_ker le, e]
    exact (y.V.O.valuation_lt_one_iff p).1 fun k => (y.V.isUnit_iff _).1 k (by simp)

variable (M y L g) in
structure Final (P : Pair (Q × L.Gal) y.Ω) : Prop where
  up : Up M Q y L
  base : BasePair M y g
  sol : Sol M y L g P
  push : ∀ (B : BundledLayer D.toR) (le : L.U ≤ B.U), ∃ P₁, Sol M y B g P₁ ∧ ∀ t, Pushes (Prod.map id (BundledLayer.res le)) (P t) (P₁ t)

theorem large_mono (le : L.U ≤ B.U) : GaugeRigidity.large (Fintype.card B.Gal) ≤ GaugeRigidity.large (Fintype.card L.Gal) := by
  have := Fintype.card_le_of_surjective _ (BundledLayer.res_surjective le)
  unfold GaugeRigidity.large; gcongr; skip

theorem eventually_final (hM : M.Laws) (am : M.Ample) (pu : M.Pure) {N : BundledLayer D.toR} (sp : N.Splits Q) (en : enough (rk D.toR D.K) ≤ Q.card)
    (lg : GaugeRigidity.large (Fintype.card N.Gal) ≤ Q.card) : ∀ᶠ y : Gen X in big X, y.x.Anti → ∀ g : Pair Q y.V.O, BasePair M y g → ∃ P, Final M y N g P := by
  have step := N.finite_ge.eventually_all.2 fun B _ => N.finite_ge.eventually_all.2 fun L (a : N.U ≤ L.U) =>
    eventually_all.2 fun st : G.Step D.toR B.U L.U => eventually_all.2 (eventually_step hM am st (sp.mono a) ((large_mono a).trans lg))
  filter_upwards [step, eventually_up hM am pu sp en] with y step u an g hg
  replace u := u an
  have climb {B P} (s : Sol M y B g P) (L : BundledLayer D.toR) (a : N.U ≤ L.U) (b : L.U ≤ B.U) :
      ∃ P', Sol M y L g P' ∧ ∀ t, Pushes (Prod.map id (BundledLayer.res b)) (P' t) (P t) := by
    refine B.is.induction (P := fun U => ∀ L : BundledLayer D.toR, L.U = U → ∀ b : L.U ≤ B.U, ∃ P', Sol M y L g P' ∧
      ∀ t, Pushes (Prod.map id (BundledLayer.res b)) (P' t) (P t)) L.is b (fun L e b => ?_) ?_ L rfl b
    · obtain rfl := BundledLayer.ext e
      have : ⇑(BundledLayer.res b) = id := funext (L.toGal_surjective.forall.2 fun _ => rfl)
      exact ⟨P, s, fun t z w => by simp [this, Finset.sum_filter]⟩
    · rintro U _ hU - h1 h2 st ih F' rfl b
      obtain ⟨F, rfl⟩ : ∃ F : BundledLayer D.toR, F.U = U := ⟨⟨U, hU⟩, rfl⟩
      have le : F'.U ≤ F.U := st.galois.le
      replace a := a.trans h1
      obtain ⟨P₁, s₁, p₁⟩ := ih F rfl h2
      choose P₂ e good cov using fun t => step F (a.trans le) F' a st t (u.mono a) g P₁ hg s₁
      refine ⟨P₂, fun t => ⟨good t, e t⟩, fun t z w => ?_⟩
      rw [show ⇑(BundledLayer.res b) = BundledLayer.res h2 ∘ BundledLayer.res le from funext (F'.toGal_surjective.forall.2 fun _ => rfl)]
      refine .trans ?_ (p₁ t (Prod.map id (BundledLayer.res le) z) w)
      simp only [← (cov t).pushes _ _, Finset.sum_fiberwise_eq_sum_filter]; simp [Prod.map_map]
  obtain ⟨P₀, s₀⟩ := u.start hg
  obtain ⟨P, s, -⟩ := climb s₀ N le_rfl N.le_K
  refine ⟨P, u, hg, s, fun B le => ?_⟩
  obtain ⟨P₁, s₁, -⟩ := climb s₀ B le B.le_K
  obtain ⟨P₂, s₂, H⟩ := climb s₁ N le_rfl le
  exact ⟨P₁, s₁, fun t => (s t).1.unique ((s₂ t).2.trans (s t).2.symm) (s₂ t).1.toSums ▸ H t⟩

theorem Final.residual {L : D.Layer} {sf : L.Safe} {P} (f : Final M y (lay sf) g P) :
    GaugeRigidity.Residual p (rk D.toR D.K) y.sp L.ωGal (pmap y.V.inc g) P := by
  obtain ⟨U, hU⟩ := G.exists_univ y.two_ne (c := (id : Q → Q)) (fun _ => rfl) (rk D.toR D.K)
  have surj (L : D.Layer) : Surjective L.ωGal := fun a => by
    obtain rfl | rfl := Int.units_eq_one_or a
    exacts [⟨1, map_one _⟩, ⟨L.toGal ⟨_, D.σ_mem_K⟩, D.ω_σ⟩]
  have inj : Injective (⊤ : D.Layer).ωGal := (injective_iff_map_eq_one _).2 <| (⊤ : D.Layer).toGal_surjective.forall.2 fun a k =>
    (⊤ : D.Layer).toGal_eq_one.2 (D.mem_Kω.2 ⟨a.2, k⟩)
  refine ⟨D.p_ne_two, G.even_rk le_rfl, surj L, (R.Setting.Layer.isPGroup_ker (le_top (a := L))).to_le fun a k => inj (by simpa using k),
    fun t => (f.sol t).1, fun t => (f.sol.stable f.up t).inv, f.base.rank, fun x => ⟨_, _, (congrFun (f.sol x.1).2 x.2).symm, rfl⟩,
    ⟨pmap y.V.red g, U, fun _ _ _ => ⟨_, rfl, rfl⟩, hU, f.base.univ U hU.toSkewPair⟩, _, full f.up.univ true, fun ⟨t, J⟩ => ⟨_, ?_, rfl⟩⟩
  obtain ⟨P₁, s, push⟩ := f.push (lay (sf.mono le_top)) L.le_Kω
  have u := f.up.mono (B := lay (sf.mono le_top)) L.le_Kω
  have e {A : Matrix (L.Places Q) (L.Places Q) y.Ω} {A₁} (h : Pushes (Prod.map id (R.Setting.Layer.res (le_top (a := L)))) A A₁) :
      GaugeRigidity.branch A₁ (⊤ : D.Layer).ωGal = GaugeRigidity.branch A L.ωGal := by
    ext q q'
    refine .trans (Finset.sum_congr rfl fun k _ => ?_) (Finset.sum_fiberwise _ (R.Setting.Layer.res (le_top (a := L))) _)
    rw [← (R.Setting.Layer.res (le_top (a := L))).map_one, BundledLayer.pushes_apply h, Finset.sum_mul]
    exact Finset.sum_congr rfl fun a m => by simp [← (Finset.mem_filter.1 m).2]
  exact congrFun (((s.stable u t).pminor_branch (ω := (⊤ : D.Layer).ωGal) ⟨inj, surj ⊤⟩
    (by rw [f.base.poly', (s t).2]; exact u.artinω rfl t)).symm.trans (congrArg pminor (e (push t)))) J

theorem Sol.restrict {Q' : Finset D.Probe} {g' : Pair Q' y.V.O} {P P'} (le : Q ⊆ Q') (s : Sol M y L g P) (s' : Sol M y L g' P') (u : Up M Q' y L)
    (t) (e : (g' t).submatrix (Subtype.impEmbedding _ _ le) (Subtype.impEmbedding _ _ le) = g t) :
    (P' t).submatrix (Prod.map (Subtype.impEmbedding _ _ le) id) (Prod.map (Subtype.impEmbedding _ _ le) id) = P t := by
  have inj := (Subtype.impEmbedding _ _ le).injective.prodMap (injective_id (α := L.Gal))
  refine (s t).1.unique ?_ ?_
  · rw [← G.part_pminor_eq_pminor_submatrix inj, (s t).2, (s' t).2]
    exact congrArg (y.V.inc ∘ ·) (u.laws.A_comp y.near u.atL t inj).symm
  · rw [G.Gauge.pmap, ← e]
    exact ⟨fun z q => (s' t).1.row (⟨_, le z.1.2⟩, z.2) ⟨_, le q.2⟩, fun z q => (s' t).1.col (⟨_, le z.1.2⟩, z.2) ⟨_, le q.2⟩⟩

end Can
end ArtinSoluble.L.SliceTheory
