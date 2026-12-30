import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.FreeProPQuotients.CharacterRank
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.FreeProPQuotients.Detection

noncomputable section
namespace ProPGrothendieck.SO.V
open MulAction Subgroup Topology Multiplicative AbsoluteGrothendieck.SecondMomentDistributions Module
open ProPGrothendieck.SO.U (IsFreeProPQuotient)
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open LinearMap (funLeft ker range)
variable {p : ℕ} [hp : Fact p.Prime] {B : Type} [Group B] [TopologicalSpace B] [MeasureValuedCocycles.Pf B] {F : Subgroup B} [nF : F.Normal]
variable (p F) in
def c2S : B →* End (ZMod p) (c2H p F) where
  toFun g := c2P p (.mk' (fun y : F => (⟨g⁻¹ * y * g, nF.conj_mem' _ y.2 g⟩ : F)) fun a b => Subtype.ext (by simp [mul_assoc])) (((continuous_const.mul continuous_subtype_val).mul continuous_const).subtype_mk _)
  map_one' := LinearMap.ext fun f => Subtype.ext (funext fun y => congrArg f.1 (Subtype.ext (by simp)))
  map_mul' g h := LinearMap.ext fun f => Subtype.ext (funext fun y => congrArg f.1 (Subtype.ext (by simp [mul_assoc])))
theorem conjOperator_eq_one_of_mem {y : B} (m : y ∈ F) : c2S p F y = 1 := LinearMap.ext fun f => Subtype.ext (funext fun z => by
  show f.1 (⟨y, m⟩⁻¹ * z * ⟨y, m⟩) = f.1 z
  rw [f.2.2, f.2.2, c2_inv]; ring)
theorem conjOperator_eq_of_inv_mul_mem {g g' : B} (m : g⁻¹ * g' ∈ F) : c2S p F g' = c2S p F g := by rw [← mul_inv_cancel_left g g', map_mul, conjOperator_eq_one_of_mem m, mul_one]
variable (i : F.index = p) {c : B} (n : c ∉ F)
include i n
omit [TopologicalSpace B] [MeasureValuedCocycles.Pf B] in
theorem c2_cs (g : B) : ∃ j : ℕ, g * c ^ j ∈ F := by
  obtain ⟨j, hj⟩ := (d1_bi i (x := (c : B ⧸ F)) (mt (QuotientGroup.eq_one_iff c).1 n)).2 (g : B ⧸ F)⁻¹
  exact ⟨j.1, (QuotientGroup.eq_one_iff _).1 (by rw [QuotientGroup.mk_mul, QuotientGroup.mk_pow, show (c : B ⧸ F) ^ j.1 = _ from hj, mul_inv_cancel])⟩
theorem exists_norm_eq_finsum_cosets {y : B → B ⧸ F → ZMod p} (h : IsCoinducedCocycle y) : ∃ φ : c2H p F, ∀ z : F, ((∑ j ∈ Finset.range p, c2S p F c ^ j) φ).1 z = ∑ᶠ q, y z q := by
  have y1 : ∀ q, y 1 q = 0 := fun q => by simpa using h.2 1 1 q
  have k : ∀ (g : B) (z : F), y (g⁻¹ * z * g) (1 : B) = y z (g : B ⧸ F) := fun g z => by
    have a := h.2 g⁻¹ (z * g) ((1 : B) : B ⧸ F)
    have b := h.2 z g (g : B ⧸ F)
    have c := h.2 g⁻¹ g ((1 : B) : B ⧸ F)
    have e : (g⁻¹)⁻¹ • ((1 : B) : B ⧸ F) = (g : B ⧸ F) := by
      rw [inv_inv]; show ((g * 1 : B) : B ⧸ F) = _
      rw [mul_one]
    have e' : (z : B)⁻¹ • (g : B ⧸ F) = (g : B ⧸ F) := QuotientGroup.eq.2 (by simpa [mul_assoc] using nF.conj_mem' _ z.2 g)
    rw [e] at a c; rw [e'] at b; rw [inv_mul_cancel, y1] at c
    rw [mul_assoc, a, b]; linear_combination -c
  refine ⟨⟨fun z => y z (1 : B), (IsLocallyConstant.iff_continuous _).2 ((h.1 _).comp continuous_subtype_val), fun a b => by
    show y ((a : B) * b) _ = _
    rw [h.2, inv_smul_mk_one_of_mem a.2]⟩, fun z => ?_⟩
  rw [← finsum_comp _ (d1_bi i (x := (c : B ⧸ F)) (mt (QuotientGroup.eq_one_iff c).1 n)), finsum_eq_sum_of_fintype, Fin.sum_univ_eq_sum_range (fun j => y z ((c : B ⧸ F) ^ j)), LinearMap.sum_apply, Submodule.coe_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← map_pow]; exact k (c ^ j) z
variable (tf : ∀ z ∈ F, z ^ p = 1 → z = 1) (c1 : c ^ p = 1) (o : IsOpen (F : Set B))
include tf c1 o
theorem c2_ex {φ : c2H p F} (e : c2S p F c φ = φ) : ∃ f : c2H p B, c2P p F.subtype continuous_subtype_val f = φ := by
  have := QuotientGroup.discreteTopology o
  choose j hj using fun q : B ⧸ F => (d1_bi i (x := (c : B ⧸ F)) (mt (QuotientGroup.eq_one_iff c).1 n)).2 q⁻¹
  have r : ∀ g : B, g * c ^ (j g).1 ∈ F := fun g => (QuotientGroup.eq_one_iff _).1 (by rw [QuotientGroup.mk_mul, QuotientGroup.mk_pow, show (c : B ⧸ F) ^ (j g).1 = _ from hj g, mul_inv_cancel])
  have ep : ∀ k : ℕ, c2S p F (c ^ k) φ = φ := fun k => by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, map_mul, Module.End.mul_apply, e, ih]
  have w : ∀ a b : ℕ, (c ^ a)⁻¹ * c ^ b ∈ F → c ^ a = c ^ b := fun a b m => inv_mul_eq_one.1 (tf _ m (by
    rw [((Commute.pow_pow_self c _ _).inv_left).mul_pow, inv_pow, pow_right_comm, pow_right_comm c b, c1]; simp))
  refine ⟨⟨fun g => φ.1 ⟨_, r g⟩, φ.2.1.comp_continuous (f := fun g : B => (⟨_, r g⟩ : F)) ((continuous_id.mul ((continuous_of_discreteTopology (f := fun q : B ⧸ F => c ^ (j q).1)).comp QuotientGroup.continuous_mk)).subtype_mk _),
    fun g h => ?_⟩, Subtype.ext (funext fun z => ?_)⟩
  · have m := mul_mem (r g) (nF.conj_mem' _ (r h) (c ^ (j g).1))
    have q : g * c ^ (j g).1 * ((c ^ (j g).1)⁻¹ * (h * c ^ (j h).1) * c ^ (j g).1) = g * h * c ^ ((j h).1 + (j g).1) := by rw [pow_add]; group
    have e1 := w (j (g * h : B)).1 ((j h).1 + (j g).1) (by
      have := mul_mem (inv_mem (r (g * h))) (q ▸ m)
      rwa [mul_inv_rev, mul_assoc, inv_mul_cancel_left] at this)
    have key : (⟨_, r (g * h)⟩ : F) = ⟨_, r g⟩ * ⟨_, nF.conj_mem' _ (r h) (c ^ (j g).1)⟩ := Subtype.ext ((congrArg (g * h * ·) e1).trans q.symm)
    show φ.1 ⟨_, r (g * h)⟩ = _
    rw [key, φ.2.2]
    exact congrArg _ (congrFun (congrArg Subtype.val (ep (j g).1)) ⟨_, r h⟩)
  · have := w (j (z : B)).1 0 (by simpa using mul_mem (inv_mem (r z)) z.2)
    exact congrArg φ.1 (Subtype.ext (by show (z : B) * c ^ (j (z : B)).1 = z; rw [this]; simp))
theorem exists_centralizer_character_ne_one (pr : ProP p B) (np : ¬ IsProcyclic (centralizer {c} ⊓ F)) {a : B} (ha : a ∈ centralizer {c} ⊓ F) : ∃ ψ : centralizer {c} →* Multiplicative (ZMod p), Continuous ψ ∧ ψ ⟨a, ha.1⟩ = 1 ∧
    ∃ (a' : B) (m : a' ∈ centralizer {c} ⊓ F), ψ ⟨a', m.1⟩ ≠ 1 := by
  have cN := v1_cc c
  have := profinite_of_isClosed₃ cN
  have := profinite_t2Space (B := centralizer {c})
  let s : centralizer {c} := ⟨c, mem_centralizer_singleton_iff.2 rfl⟩
  have cen : ∀ g : centralizer {c}, Commute g s := fun g => Subtype.ext (mem_centralizer_singleton_iff.1 g.2)
  have : (zpowers s).Normal := ⟨fun x hx g => by
    obtain ⟨k, rfl⟩ := hx
    rw [((cen g).zpow_right k).eq, mul_inv_cancel_right]; exact zpow_mem (mem_zpowers s) k⟩
  by_cases dn : Dense (Subgroup.closure {s, ⟨a, ha.1⟩} : Set (centralizer {c}))
  · refine absurd ⟨a, Set.Subset.antisymm (fun y hy => ?_) (closure_minimal (zpowers_le.2 ha) (cN.inter (isClosed_of_isOpen F o)))⟩ np
    let A := (zpowers (⟨a, ha.1⟩ : centralizer {c})).topologicalClosure
    have cl : IsClosed ((A ⊔ zpowers s : Subgroup (centralizer {c})) : Set (centralizer {c})) := by
      rw [mul_normal]
      have : Finite (zpowers s) := (isOfFinOrder_iff_pow_eq_one.2 ⟨p, hp.1.pos, Subtype.ext c1⟩).finite_zpowers
      exact ((isClosed_topologicalClosure _).isCompact.mul (Set.toFinite (zpowers s : Set (centralizer {c}))).isCompact).isClosed
    have tp := closure_minimal (show (Subgroup.closure {s, ⟨a, ha.1⟩} : Set (centralizer {c})) ⊆ (A ⊔ zpowers s : Subgroup (centralizer {c})) from (closure_le _).2 (by
      rintro x (rfl | rfl)
      · exact mem_sup_right (mem_zpowers _)
      · exact mem_sup_left (le_topologicalClosure _ (mem_zpowers _)))) cl (dn ⟨y, hy.1⟩)
    obtain ⟨u, hu, v, hv, e⟩ := mem_sup_of_normal_right.1 tp
    have uF : u.1 ∈ F := topologicalClosure_minimal _ (t := F.subgroupOf (centralizer {c})) (zpowers_le.2 ha.2) ((isClosed_of_isOpen F o).preimage continuous_subtype_val) hu
    obtain ⟨k, rfl⟩ := hv
    have v1 : (s ^ k).1 = 1 := tf _ (by
      have := mul_mem (inv_mem uF) hy.2
      rwa [← show (u * s ^ k).1 = y from congrArg Subtype.val e, Subgroup.coe_mul, inv_mul_cancel_left] at this) (by
      show ((s ^ k) ^ p).1 = 1
      rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, show s ^ p = 1 from Subtype.ext c1, one_zpow]; rfl)
    have : u.1 = y := by rw [← show (u * s ^ k).1 = y from congrArg Subtype.val e, Subgroup.coe_mul, v1, mul_one]
    exact this ▸ map_mem_closure continuous_subtype_val hu (by rintro _ ⟨k, rfl⟩; exact ⟨k, rfl⟩)
  obtain ⟨ψ, cψ, su, l⟩ := exists_character_of_not_dense (pro_sub pr _) dn
  obtain ⟨g, hg⟩ := su (ofAdd 1)
  obtain ⟨j, hj⟩ := c2_cs i n g.1
  refine ⟨ψ, cψ, l (Subgroup.subset_closure (by simp)), _, ⟨(g * s ^ j).2, hj⟩, ?_⟩
  show ψ (g * s ^ j) ≠ 1
  rw [map_mul, map_pow, show ψ s = 1 from l (Subgroup.subset_closure (by simp)), one_pow, mul_one, hg]
  exact fun q => one_ne_zero (α := ZMod p) (ofAdd_eq_one.1 q)
end ProPGrothendieck.SO.V
