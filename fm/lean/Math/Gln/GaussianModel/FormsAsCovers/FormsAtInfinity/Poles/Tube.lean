import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.Poles.UnitPole
import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.Poles.CommonBases
import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.DeepTube.Main
import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.Patch.AlmostEveryPlace
import Gln.GaussianModel.FormsAsCovers.SheafTests.FlatCoordinates.StandardLatticePatch

noncomputable section

namespace FormsAsCovers.Infinity.Pole
open Grand Grand.Limit Real Set Filter Topology NumberField
open FormsAsCovers.Graph hiding seen
open FormsAsCovers.Tests.Flat (IsUnits Label)
open FormsAsCovers.Tube (view)
open FormsAsCovers.Boundary.Leaf (IsWeak isWeak_iff isWeak_smul)
open Patch (Complexify InPatch rho)
open Deep (Sits OnTube)

variable {n : ℕ}

theorem eventually_unique {P : Type} [Divisors P] {c : P → Chain n} (U : IsUnits c) :
    ∀ᶠ ε in 𝓝[>] 0, ∀ {p g A B E g' A' B' E'}, Sits (c p) ε g A B E → Sits (c p) ε g' A' B' E' → g = g' ∧ E = E' := by
  filter_upwards [U.exists_level 1, Tests.Flat.eventually_small n (r := 5⁻¹)] with ε ⟨_, _, L⟩ small p g A B E g' A' B' E' s s'
  obtain ⟨z, d, s⟩ | h := s <;> obtain ⟨z', d', s'⟩ | h' := s'
  · obtain rfl : g = g' := by grind [L.label_eq d s, L.label_eq d' s']
    exact ⟨rfl, rfl⟩
  · exact absurd z h'.1.z_pos.ne'
  · exact absurd z' h.1.z_pos.ne'
  · simp [h.unique h' small]

variable [HasField n] [IsPrincipalIdealRing (𝓞 (Fld n))]

structure IsGood (ε : ℝ) (p : Pair n) : Prop where
  tropical : Tube.Tropical p.chain (graph p.det)
  planar : p.chain.IsPlanar
  weak {b : BlurredBall n n} : InPatch (view p.chain 1) ε b → ∀ κ, IsWeak p.det κ ↔ IsWeak p.chain κ

theorem IsGood.mono {ε δ} {p : Pair n} (h : IsGood ε p) (l : δ ≤ ε) : IsGood δ p := ⟨h.1, h.2, fun k => h.3 (k.mono l)⟩

structure IsUnder (c : Chain n) (X : ℝ) : Prop where
  finite {σ : ℝ} : |σ| ≤ 1 / 5 → graph c σ ≠ 0 → X ≤ graph c σ
  pole : IsQuaternion c → 0 < X → X ≤ depth c ∧ c.mirror.z ≤ 3 / 2 * c.z

omit [IsPrincipalIdealRing (𝓞 (Fld n))] in
theorem legs_det (p : Pair n) : p.det.z = p.chain.z ∧ p.det.mirror.z = p.chain.mirror.z :=
  ⟨z_eq_of_fieldAnomaly p.first, by simpa only [Chain.fieldMirror_z] using z_eq_of_fieldAnomaly p.second⟩

variable [IsGauss (Fld n)] {i : 𝓞 (Fld n)} (hi : i * i = -1) (two : fdeg n = 2)
include hi two

theorem isQuaternion_det {p : Pair n} (z : 0 < p.chain.z) (z' : 0 < p.chain.mirror.z) :
    IsQuaternion p.det ∧ ∀ E > 0, IsWeak p.det (exp (-E)) ↔ p.chain.z * E ≤ depth p.det := by
  obtain ⟨K, points⟩ := Patch.exists_base_points hi two
  obtain ⟨b, x, hb, r⟩ := points _ p.det_fixed ((legs_det p).1 ▸ z) ((legs_det p).2 ▸ z')
  obtain ⟨b', h, -⟩ := Chain.Motion.exists_isBlurred hb (1 * 𝔸.ratGL (Tube.coords (base n)).mat)
  rw [view, smul_inv_smul] at h
  exact ⟨⟨p.det_fixed, b', h⟩, by simpa [view, legs_det] using (depth_eq hb r).2⟩

theorem almost_good (rank : 2 ≤ frank n) : ∃ ε > 0, ∀ (P : Type) [PairPlaces n P], (∀ p : P, (pair p).chain.IsPlanar) → ∀ᶠ p in almost P, IsGood ε (pair p) := by
  obtain ⟨K, K', δ, pδ, h⟩ := Patch.almost_determinant_of_planar hi two rank
  obtain ⟨C, pC, comp⟩ := Patch.exists_comparable K
  obtain ⟨ε, pε, leaf⟩ := Patch.exists_leaf K
  refine ⟨min ε (δ / C), by positivity, fun P _ planar => ?_⟩
  filter_upwards [h P planar, almost_tropical P rank] with p ⟨complex, h⟩ trop
  refine ⟨trop, planar p, fun {b} near κ => ?_⟩
  obtain ⟨x, r⟩ := leaf complex (near.mono (min_le_left ..))
  obtain ⟨q, ⟨b', hb', r'⟩, e⟩ := h b x near.1 r (((comp r).2.1 _ near).trans ((le_div_iff₀' pC).1 (min_le_right ..)))
  have a := r.length near.1
  have a' := r'.length hb'
  simp only [Tube.view_z, Patch.view_one_mirror_z, legs_det, ← Complex.sq_norm] at a a' e
  replace e : ‖Patch.detSigma q‖ ^ 2 = ‖Patch.detSigma x‖ ^ 2 := by rw [← e]; simp [Patch.detSigma, dotProduct, mul_comm]
  refine (isWeak_smul.symm.trans (isWeak_iff r' hb')).trans (.trans ?_ ((isWeak_iff r near.1).symm.trans isWeak_smul))
  rw [e, show ‖detAt q‖ ^ 2 = ‖detAt x‖ ^ 2 by linarith]

theorem exists_onTube {η : ℝ} (pη : 0 < η) : ∃ (K : Complexify n (frank n)) (t l : _) (C : ℝ), Deep.IsPair K t l ∧
    ∀ᶠ ε in 𝓝[>] 0, ∀ {p : Pair n} {g A B E}, IsGood η p → Sits (view p.chain 1) ε g A B E →
      ((∃ j, A (t j) ≤ C * (view p.chain 1).z) ∧ ∃ j, B (l j) ≤ C * (view p.chain 1).z) ∧
      ∀ {e W X} {edge : Prop}, IsUnder p.det X → e ≤ E → 0 ≤ W → (edge → E + 2 * W ≤ X) → OnTube K t l (view p.chain 1) ε 1 e W edge := by
  have : NeZero (frank n) := ⟨(fieldRank_pos n).ne'⟩
  obtain ⟨K, t, l, rot, pair, ages⟩ := exists_bases hi two
  obtain ⟨C, least⟩ := pair.exists_least
  obtain ⟨δ, pδ, leaf⟩ := Patch.exists_leaf K
  have small : ∀ᶠ h : GL (Fin n) 𝔸 in 𝓝 1, |Tube.position h| ≤ 1 / 5 :=
    ((𝔸.continuous_absDet.tendsto _).log (𝔸.absDet_pos _).ne').neg.abs.eventually_le_const (by simp)
  refine ⟨K, t, l, C, pair, ?_⟩
  filter_upwards [Tests.Flat.eventually_near (Tests.Flat.eventually_frame (one_mem _) small), Ioc_mem_nhdsGT pδ, Ioc_mem_nhdsGT pη, Tests.Flat.eventually_fine (n := n),
    Deep.eventually_deep (n := n) 0] with ε frame l₁ l₂ fine deep p g A B E good sits
  have pE := (zero_mul _).symm.trans_lt (deep sits)
  obtain ⟨z, d, s⟩ | @⟨b, h⟩ := sits
  · obtain ⟨h, pos, lin, e⟩ := frame d _ p.fixed s
    have s' := e ▸ s
    replace ages := ages p.fixed lin s'
    refine ⟨?_, fun {_ W _ _} under le pW edge => .sharp z d s le ?_ ?_ ?_⟩ <;> simp only [← e, ages, z, mul_zero]
    · exact ⟨(s'.exists_left p.fixed lin).imp fun _ => Eq.le, (s'.exists_right p.fixed lin).imp fun _ => Eq.le⟩
    · exact s'.exists_left p.fixed lin
    · exact s'.exists_right p.fixed lin
    intro m j lt
    obtain ⟨⟨a, le⟩, twice⟩ := good.tropical h lin s'
    rw [← e] at pE edge
    unfold Tube.term at le twice
    have := under.finite pos (ne_of_gt (by
      linarith [show 0 ≤ Tube.left _ a from s'.age_nonneg _, show 0 ≤ Tube.right _ a from s'.mirror.age_nonneg _]))
    exact (twice j (by linarith [edge m])).imp fun _ => .imp_right fun _ => by linarith
  obtain ⟨x, r⟩ := leaf (Boundary.Leaf.isComplex_view hi rot p.fixed good.planar (one_mem _)) (h.mono l₁.2)
  have z := h.1.z_pos
  obtain ⟨a, a'⟩ := least h.1 r (fine (Deep.dist_labelOf h))
  refine ⟨⟨a.imp fun _ e => by nlinarith only [e, z], a'.imp fun _ e => by nlinarith only [e, z]⟩,
    fun {_ W X _} under le pW edge => .blurred h r le fun m _ => ?_⟩
  have z' : 0 < (view p.chain 1).mirror.z := h.1.mirror_z ▸ div_pos z (sqrt_pos.2 h.1.det_pos)
  simp only [Tube.view_z, Patch.view_one_mirror_z] at z z' edge pE ⊢
  obtain ⟨q, weak⟩ := isQuaternion_det hi two z z'
  replace weak := (good.weak (h.mono l₂.2) _).1 ((weak (-log (rho b) + 2 * (W / p.chain.z)) (add_pos_of_pos_of_nonneg (pos_of_mul_pos_right pE z.le) (by positivity))).2
    (le_of_eq_of_le (by field_simp) ((edge m).trans (under.pole q (by linarith [edge m])).1)))
  replace weak := (isWeak_iff r h.1).1 (weak.smul _)
  rw [← mul_pow, sq_le_sq₀ (norm_nonneg _) (by positivity)] at weak
  refine (norm_div ..).trans_le ((div_le_of_le_mul₀ (norm_nonneg _) (exp_nonneg _) weak).trans_eq ?_)
  rw [neg_add, neg_neg, exp_add, exp_log (Patch.rho_pos h.1), one_add_one_eq_two]

theorem exists_duration (P : Type) [PairPlaces n P] {η : ℝ} (pη : 0 < η) : ∃ (D : P → ℝ) (C : ℝ), IsDivisor D ∧
    ∀ᶠ ε in 𝓝[>] 0, ∀ {p g A B E}, IsGood η (pair p) → Sits (view (pair p).chain 1) ε g A B E → E ≤ D p ∧ D p ≤ E + C * pole p := by
  have : NeZero (frank n) := ⟨(fieldRank_pos n).ne'⟩
  have U : IsUnits fun p : P => view (pair p).chain 1 := ⟨(Patch.hasUnits_views P).1.1, (Patch.hasUnits_views P).1.2⟩
  obtain ⟨K, t, l, M, dual, on⟩ := exists_onTube hi two pη
  obtain ⟨δ, pδ, on, coords, unique⟩ := (eventually_mem_nhdsWithin.and (on.and
    ((Deep.exists_coords U (fun i => (dual.ne_zero i).1) fun i => (dual.ne_zero i).2).and (eventually_unique U)))).exists
  choose! g A B E sits using fun (p : P) (h : IsGood η (pair p) ∧ ∃ g A B E, Sits (view (pair p).chain 1) δ g A B E) => h.2
  obtain ⟨θ, Y, X, C, h⟩ := coords {p | IsGood η (pair p) ∧ ∃ g A B E, Sits (view (pair p).chain 1) δ g A B E} g A B E sits
  have top {Y : Fin (frank n) → P → ℝ} (h : ∀ j, IsConvex (Y j)) : IsDivisor (Deep.top Y) := (IsConvex.sup' _ fun j _ => h j).isDivisor
  refine ⟨_, 2 * (2 * M + 6 * C), (convex_pole.isDivisor.const_mul (2 * M + 6 * C)).sub ((top fun j => (h.convex j).1).add (top fun j => (h.convex j).2)), ?_⟩
  filter_upwards [Ioc_mem_nhdsGT pδ, Deep.eventually_deep (n := n) (M + 3 * C)] with ε le deep p g' A' B' E' good s
  have m : IsGood η (pair p) ∧ ∃ g A B E, Sits (view (pair p).chain 1) δ g A B E := ⟨good, _, _, _, _, s.mono le.2⟩
  obtain ⟨-, rfl⟩ := unique (sits p m) (s.mono le.2)
  have := abs_le.1 (h.compare (K := M) (fun p m => (on m.1 (sits p m)).1) (p := p) m (deep s)).1
  simp only [Tube.view_z, pole] at this ⊢
  constructor <;> linarith [this.1, this.2]

end FormsAsCovers.Infinity.Pole
