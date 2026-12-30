import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.ProPSurfaceExtensions.Defs
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.FreeProPQuotients.CentralExtension
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.FreeProPQuotients.Detection
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.CupProduct.BallQuotientTorsion
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.WeightCriterion.AffineCocycle

noncomputable section
namespace ProPGrothendieck.SO.D
open ProPGrothendieck.SO.V ProPGrothendieck.SurfaceGroupOuterActions.B
variable {p : ℕ} [hp : Fact p.Prime]
def normalizedCocycle {G : Type} [Group G] (c : G → G → ZMod p) : G → G → ZMod p := fun g k => c g k - c 1 1
theorem ci_id {G : Type} [Group G] [TopologicalSpace G] {c : G → G → ZMod p} (h : Z2 1 c) (g k l : G) : c k l + c g (k * l) = c (g * k) l + c g k := by
  simpa using h.2 g k l
theorem ci_nrm {G : Type} [Group G] [TopologicalSpace G] {c : G → G → ZMod p} (h : Z2 1 c) : ccN (normalizedCocycle c) := by
  refine ⟨fun x y z => ?_, fun x => ⟨?_, ?_⟩⟩
  · have := ci_id h x y z
    simp only [normalizedCocycle]; linear_combination -this
  · have := ci_id h 1 1 x
    simp only [normalizedCocycle, one_mul] at this ⊢; linear_combination this
  · have := ci_id h x 1 1
    simp only [normalizedCocycle, mul_one] at this ⊢; linear_combination -this
theorem ci_lin {G : Type} [Group G] {g : ℕ} (x y : G → G → ZMod p) (r : ZMod p) (a b : Fin g → G) : cv (fun u v => x u v - r * y u v) a b = cv x a b - r * cv y a b := by
  simp only [cv, Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring
variable (Y : SurfaceActionWeightCriterion.ClosedProPSurfaceGroup p)
theorem ci_cob {c : Y.Q → Y.Q → ZMod p} (hc : Z2 1 c) (z : cv (normalizedCocycle c) Y.a Y.b = 0) : ∃ u, IsCoboundaryOn ⊤ 1 c u := by
  obtain ⟨N, o, nn, e⟩ := cc_lc _ hc.1
  obtain ⟨m, hm⟩ := Y.pro ⟨N, o⟩
  have hm : Nat.card (Y.Q ⧸ N) = p ^ m := hm
  have pN : IsPGroup p (Y.Q ⧸ N) := .of_card hm
  have : Finite (Y.Q ⧸ N) := Nat.finite_of_card_ne_zero (hm.trans_ne (pow_pos hp.out.pos m).ne')
  have : DiscreteTopology (Y.Q ⧸ N) := QuotientGroup.discreteTopology o
  have lm : IsLocallyConstant (QuotientGroup.mk' N) := (IsLocallyConstant.of_discrete id).comp_continuous QuotientGroup.continuous_mk
  let d : Y.Q ⧸ N → Y.Q ⧸ N → ZMod p := fun x y => normalizedCocycle c x.out y.out
  have dc : ∀ x y : Y.Q, d x y = normalizedCocycle c x y := fun x y => by
    obtain ⟨n, hn⟩ := QuotientGroup.mk_out_eq_mul N x
    obtain ⟨n', hn'⟩ := QuotientGroup.mk_out_eq_mul N y
    simp only [d, normalizedCocycle, hn, hn']
    exact congrArg (· - c 1 1) (e x y n n.2 n' n'.2)
  have hn := ci_nrm hc
  have hd : ccN d := by
    refine ⟨fun x y z => ?_, fun x => ?_⟩
    · obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective x
      obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective y
      obtain ⟨z, rfl⟩ := QuotientGroup.mk_surjective z
      rw [← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul, dc, dc, dc, dc]
      exact hn.1 x y z
    · obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective x
      rw [← QuotientGroup.mk_one, dc, dc]
      exact hn.2 x
  have : Finite (ccE d hd) := inferInstanceAs (Finite (ZMod p × Y.Q ⧸ N))
  have pP : IsPGroup p (ccE d hd) := .of_card (n := m + 1) (by
    rw [show Nat.card (ccE d hd) = Nat.card (ZMod p × Y.Q ⧸ N) from rfl, Nat.card_prod, hm, Nat.card_zmod, pow_succ, mul_comm])
  have r1 : rel ((QuotientGroup.mk' N) ∘ Y.a) ((QuotientGroup.mk' N) ∘ Y.b) = 1 := by rw [← map_relator₂, Y.sf.2.1, map_one]
  have r2 : rel (fun i => ccK hd (0, QuotientGroup.mk' N (Y.a i))) (fun i => ccK hd (0, QuotientGroup.mk' N (Y.b i))) = 1 := by
    refine cc_ext hd ?_ ?_
    · rw [cc_rel, cc_one]
      simp only [cc_K]
      rw [show (fun i => QuotientGroup.mk' N (Y.a i)) = QuotientGroup.mk' N ∘ Y.a from rfl, show (fun i => QuotientGroup.mk' N (Y.b i)) = QuotientGroup.mk' N ∘ Y.b from rfl, cv_comp_monoidHom]
      rw [← z]
      exact congrArg (fun f => cv f Y.a Y.b) (funext fun x => funext fun y => dc x y)
    · rw [cc_rels, cc_one]
      exact r1
  obtain ⟨t, ⟨lt, ta, tb⟩, -⟩ := Y.sf.2.2 _ pP _ _ r2
  have s : (ccS hd).comp t = QuotientGroup.mk' N := (Y.sf.2.2 _ pN _ _ r1).unique
    ⟨lt.comp (ccS hd), funext fun i => congrArg (fun x => (ccU hd x).2) (congrFun ta i), funext fun i => congrArg (fun x => (ccU hd x).2) (congrFun tb i)⟩ ⟨lm, rfl, rfl⟩
  have s' : ∀ g, (ccU hd (t g)).2 = (g : Y.Q ⧸ N) := fun g => DFunLike.congr_fun s g
  refine ⟨fun g => c 1 1 - (ccU hd (t g)).1, isCoboundaryOn_top_iff.2 ⟨lt.comp fun x => c 1 1 - (ccU hd x).1, fun g k => ?_⟩⟩
  have := congrArg Prod.fst (cc_mul hd (t g) (t k))
  rw [← map_mul, s', s', dc] at this
  simp only [normalizedCocycle] at this
  simp only [MonoidHom.one_apply, Module.End.one_apply]
  linear_combination -this
theorem ci_idx {c : Y.Q → Y.Q → ZMod p} (hc : Z2 1 c) {V : Subgroup Y.Q} (o : IsOpen (V : Set Y.Q)) (i : V.index = p) : ∃ u, IsCoboundaryOn V 1 c u := by
  obtain ⟨c₀, z₀, -, -, n₀, d₀⟩ := exponentPQuotientStatement_holds p Y ⊥ fun _ _ _ _ _ _ _ => bot_le
  obtain ⟨-, u₀, -, h₀⟩ := d₀ V o i
  have ne : cv (normalizedCocycle c₀) Y.a Y.b ≠ 0 := fun e => (ci_cob Y z₀ e).elim n₀
  let r := cv (normalizedCocycle c) Y.a Y.b / cv (normalizedCocycle c₀) Y.a Y.b
  have ze : Z2 1 (fun g k => c g k - r * c₀ g k) := ⟨hc.1.sub ((IsLocallyConstant.const r).mul z₀.1), fun g k l => by
    have a := ci_id hc g k l
    have b := ci_id z₀ g k l
    simp only [MonoidHom.one_apply, Module.End.one_apply]
    linear_combination a - r * b⟩
  obtain ⟨u, hu⟩ := ci_cob Y ze (by
    rw [show normalizedCocycle (fun g k => c g k - r * c₀ g k) = fun g k => normalizedCocycle c g k - r * normalizedCocycle c₀ g k from funext fun g => funext fun k => by simp only [normalizedCocycle]; ring, ci_lin,
      div_mul_cancel₀ _ ne, sub_self])
  have hu := hu.le (le_top : V ≤ ⊤)
  refine ⟨fun g => u g + r * u₀ g, hu.1.add ((IsLocallyConstant.const r).mul h₀.1), fun g a k b => ?_⟩
  have x := hu.2 g a k b
  have y := h₀.2 g a k b
  simp only [MonoidHom.one_apply, Module.End.one_apply] at x y ⊢
  linear_combination x + r * y
theorem ci_pro : AbsoluteGrothendieck.SecondMomentDistributions.ProP p Y.Q := fun N o _ => Y.pro ⟨N, o⟩
theorem ci_sub {U : Subgroup Y.Q} (oU : IsOpen (U : Set Y.Q)) {c : U → U → ZMod p} (hc : Z2 1 c) {V : Subgroup U} (o : IsOpen (V : Set U)) (i : V.index = p) : ∃ u, IsCoboundaryOn V 1 c u := by
  obtain ⟨h, -, -, x, -, s⟩ := (SurfaceActionWeightCriterion.systemsCocyclesSecondHomology_holds p Y U).1 oU
  have : MeasureValuedCocycles.Pf Y.Q := {}
  have := profinite_of_isClosed₃ (U.isClosed_of_isOpen oU)
  have pr : ∀ O : OpenSubgroup U, ∃ e, O.toSubgroup.index = p ^ e := fun O => by
    obtain ⟨j, w⟩ := Y.pro ⟨O.toSubgroup.map U.subtype, oU.isOpenMap_subtype_val _ O.isOpen⟩
    exact ((Nat.dvd_prime_pow hp.1).1 (Dvd.intro _ ((Subgroup.index_map_subtype O.toSubgroup).symm.trans w))).imp fun _ => And.right
  exact ci_idx { Q := U, g := h, a := x ∘ .inl, b := x ∘ .inr, odd := Y.odd, pro := pr, sf := s } hc o i
end ProPGrothendieck.SO.D
