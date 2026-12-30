import Gln.ArtinConjecture.AllFields.EveryField.Analysis.MatrixCoefficients.BoundedChains.Defs
import Gln.ArtinConjecture.AllFields.EveryField.Analysis.TestComplex.Places
import Gln.ArtinConjecture.AllFields.EveryField.Operators.TestVectors.LocalGroup
import Gln.ArtinConjecture.AllFields.EveryField.Analysis.LinearForm.Defs
noncomputable section
open scoped Classical
namespace ArtinAllFields.EF.An.Core
open CategoryTheory Sh _root_.ArtinAllFields.Cx Function
variable {p N : ℕ} [Fact p.Prime] [NeZero N] {K R : Type} [Field K] [NumberField K] [CommRing R]

def hkA {L : ArtinSoluble.L.PField p} (M : LocalMonoidModule N R L) (o : Bool) (y x : GL (Fin N) L) : Module.End R M.M :=
  if ∃ g ∈ iwahoriSubgroup₈ L N, ∃ h ∈ iwahoriSubgroup₈ L N, idOrInverseTranspose o x = g * y * h then M.A (idOrInverseTranspose o x) else 0

namespace CompactInductionAtPlaces
open Lc Filter Topology
open scoped TensorProduct Pointwise
variable {V : An.Places p K} (M : ∀ u, LocalMonoidModule N R (V.𝒦 u)) (u : V.ι)

def onU : Module.End R (M u).M →ₗ[R] Module.End R (⨂[R] u, (M u).M) :=
  (PiTensorProduct.mapMultilinear R (fun u => (M u).M) fun u => (M u).M).toLinearMap (fun v => (1 : Module.End R (M v).M)) u

variable {M u} {x y g : GL (Fin N) (V.𝒦 u)}

theorem actAtPlace_eq_map_update (b) : onU M u b = PiTensorProduct.map (update (fun v => (1 : Module.End R (M v).M)) u b) := rfl

theorem actAtPlace_mul (b c w) : onU M u b (onU M u c w) = onU M u (b * c) w := by
  simp only [actAtPlace_eq_map_update]
  rw [← Module.End.mul_apply, ← PiTensorProduct.map_mul]
  congr 2; ext1 v
  obtain rfl | n := eq_or_ne v u; simp; simp [n]

theorem ori_ori₂ (o) (x : GL (Fin N) R) : idOrInverseTranspose o (idOrInverseTranspose o x) = x := by cases o <;> rfl

theorem dbl_supp {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {J : Subgroup G} (c : IsCompact (J : Set G)) (o : IsOpen (J : Set G)) {f : G →* G}
    (co : Continuous f) (inv : ∀ x, f (f x) = x) (y) : ∃ s : Finset (G ⧸ J.comap f), ∀ q ∉ s, ¬ ∃ g ∈ J, ∃ h ∈ J, f q.out = g * y * h :=
  (EF.Op.TestVectors₂.exists_cosets (J := J.comap f) (o.preimage co) (((c.mul (isCompact_singleton (x := y))).mul c).image co)).imp fun _ k q n ⟨g, a, h, b, e⟩ =>
    k q n ⟨f q.out, ⟨_, ⟨g, a, y, rfl, rfl⟩, h, b, e.symm⟩, inv _⟩

theorem hkA_support (M : LocalMonoidModule N R (V.𝒦 u)) {o} (co : Continuous (idOrInverseTranspose (N := N) (R := V.𝒦 u) o)) (y) :
    ∃ s : Finset (_ ⧸ (iwahoriSubgroup₈ (V.𝒦 u) N).comap (idOrInverseTranspose o)), ∀ q ∉ s, hkA M o y q.out = 0 :=
  (dbl_supp (J := iwahoriSubgroup₈ (V.𝒦 u) N) isCompact_iwahori₅ isOpen_iwahori₇ co (ori_ori₂ o) y).imp fun _ k q n => if_neg (k q n)

theorem hkA_eq_hkA_true_ori (o) : hkA (M u) o y x = hkA (M u) true y (idOrInverseTranspose o x) := rfl

theorem hk_eq : hkA (M u) true y x = if ∃ g ∈ iwahoriSubgroup₈ _ N, ∃ h ∈ iwahoriSubgroup₈ _ N, x = g * y * h then (M u).A x else 0 := rfl

theorem heckeAction_one_eq_ite : hkA (M u) true 1 x = if x ∈ iwahoriSubgroup₈ _ N then (M u).A x else 0 :=
  hk_eq.trans (if_congr ⟨fun ⟨g, a, h, b, e⟩ => e ▸ mul_mem (mul_mem a (one_mem _)) b, fun m => ⟨x, m, 1, one_mem _, by simp⟩⟩ rfl rfl)

theorem ρ_apply (g a : GA K N) (f : V.ind M) : ((V.ind M).ρ g f).1 a = f.1 (g⁻¹ * a) := rfl

theorem loc_off (a : GA K N) : V.loc u (part {V.pl u}ᶜ a) = 1 := by rw [V.loc_part, if_neg (by simp)]

theorem op_T {W : Type} [AddCommGroup W] (A : _ → W → W) (w) : (IwahoriModuleEnd.T y).op A w = ∑ r ∈ (IwAux.fin (QuotientGroup.mk y⁻¹)).toFinset, A r.out⁻¹ w := by
  obtain ⟨k, e⟩ := QuotientGroup.mk_out_eq_mul (iwahoriSubgroup₈ (V.𝒦 u) N) 1
  have : ∑ᶠ r ∈ MulAction.orbit (iwahoriSubgroup₈ (V.𝒦 u) N) (QuotientGroup.mk y⁻¹ : _ ⧸ iwahoriSubgroup₈ _ N), Finsupp.single (k.1 • r) (1 : ℤ) =
      ∑ᶠ r ∈ k • MulAction.orbit (iwahoriSubgroup₈ (V.𝒦 u) N) (QuotientGroup.mk y⁻¹ : _ ⧸ iwahoriSubgroup₈ _ N), Finsupp.single r 1 :=
    (finsum_mem_image (f := (Finsupp.single · (1 : ℤ))) (MulAction.injective k).injOn).symm
  rw [IwahoriModuleEnd.op, IwahoriModuleEnd.T, Finsupp.linearCombination_single, one_smul, e, one_mul, this, MulAction.smul_orbit, finsum_mem_eq_finite_toFinset_sum _ (IwAux.fin _),
    ← Finsupp.sum_finset_sum_index (by simp) (by simp [add_smul])]
  simp

variable (good : V.Good M)
include good

theorem hkA_true_one_one : hkA (M u) true 1 1 = 1 := by rw [heckeAction_one_eq_ite, if_pos (one_mem _), good.A_one]

theorem A_mul (a : x ∈ mon _ N) (b : y ∈ mon _ N) : (M u).A (x * y) = (M u).A y * (M u).A x := LinearMap.ext ((good.act u).mul x a y b)

theorem heckeAction_mul_iwahori (m : y ∈ mon _ N) (k : g ∈ iwahoriSubgroup₈ _ N) : hkA (M u) true y (x * g) = hkA (M u) true 1 g * hkA (M u) true y x := by
  rw [heckeAction_one_eq_ite, if_pos k, hk_eq, hk_eq, mul_ite, mul_zero]
  exact if_ctx_congr ⟨fun ⟨a, b, c, d, e⟩ => ⟨a, b, _, mul_mem d (inv_mem k), by rw [← mul_assoc, ← e, mul_inv_cancel_right]⟩,
    fun ⟨a, b, c, d, e⟩ => ⟨a, b, _, mul_mem d k, by rw [← mul_assoc, ← e]⟩⟩
    (fun ⟨a, b, c, d, e⟩ => A_mul good (e ▸ mul_mem (mul_mem (iwahori_le_monoid b) m) (iwahori_le_monoid d)) (iwahori_le_monoid k)) fun _ => rfl

theorem heckeAction_one_iwahori_mul (k : g ∈ iwahoriSubgroup₈ _ N) : hkA (M u) true 1 (g * x) = hkA (M u) true 1 x * hkA (M u) true 1 g := by
  simp only [heckeAction_one_eq_ite, if_pos k, ite_mul, zero_mul]
  exact if_ctx_congr (mul_mem_cancel_left k) (fun m => A_mul good (iwahori_le_monoid k) (iwahori_le_monoid m)) fun _ => rfl

theorem at_mul (f : V.ind M) (k : g ∈ iwahoriSubgroup₈ _ N) (a) : f.1 (a * V.inc u g) = onU M u (hkA (M u) true 1 g) (f.1 a) := by
  rw [← congrFun (good.fixed f g k) (a * _), ← good.map_update_eq_rt_inc, mul_inv_cancel_right, heckeAction_one_eq_ite, if_pos k]; rfl

variable (u) in
theorem exists_beta : ∃ β : Module.End R (M u).M →ₗ[R] Module.End R (V.ind M),
    ∀ b f a, (β b f).1 a = onU M u (hkA (M u) true 1 (V.loc u a) * b) (f.1 (part {V.pl u}ᶜ a)) := by
  suffices ∀ b (f : V.ind M), ∃ g : V.ind M, g.1 = fun a => onU M u (hkA (M u) true 1 (V.loc u a) * b) (f.1 (part {V.pl u}ᶜ a)) by
    choose β e using this
    have add (f g : V.ind M) (a) : (f + g).1 a = f.1 a + g.1 a := rfl
    have smul (r : R) (f : V.ind M) (a) : (r • f).1 a = r • f.1 a := rfl
    refine ⟨.mk₂ R β ?_ ?_ ?_ ?_, fun b f => congrFun (e b f)⟩ <;> refine fun _ _ _ => Subtype.ext (funext fun a => ?_) <;>
      simp only [add, smul, e, mul_add, mul_smul_comm, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply]
  intro b f
  obtain ⟨rt, sm, C, c, z⟩ := good.exists_iff.1 ⟨f, rfl⟩
  refine good.exists_iff.2 ⟨fun g m => funext fun a => ?_, ?_, _, c.mul (isCompact_iwahori₅.image (V.continuous_inc u)), fun a n => ?_⟩
  · obtain ⟨a, rfl⟩ := mul_right_surjective g a
    simp only [V.rightTranslate_apply₇, mul_inv_cancel_right]
    rw [map_mul (part _), ← congrFun (rt (part {V.pl u}ᶜ g) fun v => by rw [V.loc_part]; split_ifs; exacts [m v, one_mem _]) (_ * _), V.rightTranslate_apply₇, mul_inv_cancel_right,
      actAtPlace_eq_map_update, actAtPlace_eq_map_update, ← Module.End.mul_apply, ← Module.End.mul_apply, ← PiTensorProduct.map_mul, ← PiTensorProduct.map_mul]
    congr 2; ext1 v
    obtain rfl | n := eq_or_ne v u
    · rw [update_self, update_self, loc_off, good.A_one, mul_one, map_mul, heckeAction_mul_iwahori good (one_mem _) (m v), mul_assoc, heckeAction_one_eq_ite (x := V.loc v g), if_pos (m v)]
    · rw [update_of_ne n, update_of_ne n, V.loc_part, if_pos (by simpa), mul_one, one_mul]
  · have t := (V.continuous_loc (N := N) u).tendsto' 1 1 (map_one _)
    filter_upwards [((continuous_part {V.pl u}ᶜ).tendsto' (1 : GA K N) 1 (map_one _)).eventually sm, t.eventually (isOpen_iwahori₇.eventually_mem (iwahoriSubgroup₈ _ N).one_mem),
      t.eventually (eventually_of_mem (basis_lev.mem _) (good.smooth u).choose_spec)] with x a (b : _ ∈ iwahoriSubgroup₈ _ N) c g
    rw [map_mul (part _), a, map_mul (V.loc u), heckeAction_one_iwahori_mul good b, heckeAction_one_eq_ite (x := V.loc u x), if_pos b, c, mul_one]
  rw [heckeAction_one_eq_ite]
  split_ifs with m; swap; simp
  rw [z _ fun k => n ⟨_, k, _, ⟨_, m, rfl⟩, ?_⟩, map_zero]
  conv_rhs => rw [← part_mul_compl {V.pl u}ᶜ a, map_mul, compl_compl]
  simp only [V.inc_loc, part_part, Set.inter_singleton_of_mem (show V.pl u ∈ V.set from ⟨u, rfl⟩)]

theorem hecke_at (m : y ∈ mon _ N) {f : V.ind M} {a w} (h : ∀ g, f.1 (a * (V.inc u g)⁻¹) = onU M u (hkA (M u) true 1 (x * g⁻¹)) w) :
    ((V.hecke M u (.T y)).hom f).1 a = onU M u (hkA (M u) true y x) w := by
  have orb (x : GL (Fin N) (V.𝒦 u)) : QuotientGroup.mk x⁻¹ ∈ (IwAux.fin (QuotientGroup.mk y⁻¹)).toFinset ↔ ∃ g ∈ iwahoriSubgroup₈ _ N, ∃ h ∈ iwahoriSubgroup₈ _ N, x = g * y * h := by
    rw [Set.Finite.mem_toFinset]
    refine ⟨fun ⟨k, (e : QuotientGroup.mk (k.1 * y⁻¹) = _)⟩ => ⟨_, QuotientGroup.eq.1 e.symm, _, inv_mem k.2, by group⟩, ?_⟩
    rintro ⟨g, a, h, b, rfl⟩
    exact ⟨⟨_, inv_mem b⟩, (QuotientGroup.eq (a := h⁻¹ * y⁻¹)).2 (by simpa [mul_assoc] using a)⟩
  rw [good.hecke_eq_op_rightTranslate (good.act u) (Subring.subset_closure ⟨y, m, rfl⟩), op_T, Finset.sum_apply]
  simp only [← good.map_update_eq_rt_inc, ← actAtPlace_eq_map_update, h, actAtPlace_mul, inv_inv]
  rw [← LinearMap.sum_apply, ← map_sum, hk_eq (y := y), ← if_congr (orb x) rfl rfl, ← Finset.sum_ite_eq _ _ fun _ => (M u).A x]
  congr 2
  refine Finset.sum_congr rfl fun r k => ?_
  obtain ⟨_, b, _, d, e⟩ := (orb r.out⁻¹).1 (by rwa [inv_inv, QuotientGroup.out_eq'])
  rw [heckeAction_one_eq_ite, mul_ite, mul_zero]
  refine (if_ctx_congr ?_ (fun k => ?_) fun _ => rfl).symm
  · simpa using QuotientGroup.eq (s := iwahoriSubgroup₈ _ N) (a := x⁻¹) (b := r.out)
  · rw [← A_mul good (iwahori_le_monoid k) (e ▸ mul_mem (mul_mem (iwahori_le_monoid b) m) (iwahori_le_monoid d)), mul_inv_cancel_right]

end CompactInductionAtPlaces

open CompactInductionAtPlaces Lc Pointwise in
set_option maxHeartbeats 800000 in
theorem exists_ind {V : An.Places p K} {M : ∀ u, LocalMonoidModule N R (V.𝒦 u)} (good : V.Good M) {u o 𝔲} (h𝔲 : 𝔲 = {V.pl u}) (L : EF.Op.TestVectors₂.At N (GL (Fin N) (V.𝒦 u)) 𝔲)
    (hL : ∀ a, idOrInverseTranspose o (L.loc a) = V.loc u a) : ∃ (I : EF.Op.TestVectors₂.Ind R L ((iwahoriSubgroup₈ _ N).comap (idOrInverseTranspose o)) (hkA (M u) o 1)) (e : I.V ≅ V.ind M),
      ∀ y ∈ mon _ N, IsHeckeEndomorphism (hkA (M u) o y) I (e.hom ≫ V.hecke M u (.T y) ≫ e.inv) ∧ (support fun q : _ ⧸ (iwahoriSubgroup₈ _ N).comap (idOrInverseTranspose o) => hkA (M u) o y q.out).Finite := by
  subst h𝔲
  obtain ⟨β, e⟩ := exists_beta u good
  have lo (g) : V.loc u (L.inc g) = idOrInverseTranspose o g := by rw [← hL, L.loc_inc]
  have inc (g) : V.inc u (idOrInverseTranspose o g) = L.inc g := by rw [← lo, V.inc_loc, L.part_inc]
  have co : Continuous (idOrInverseTranspose (N := N) (R := V.𝒦 u) o) := ((V.continuous_loc u).comp L.cont_inc).congr lo
  have cos {C} := EF.Op.TestVectors₂.exists_cosets (J := (iwahoriSubgroup₈ (V.𝒦 u) N).comap (idOrInverseTranspose o)) (C := C) (isOpen_iwahori₇.preimage co)
  have mv (g b f a) : ((V.ind M).ρ (L.inc g) (β b f)).1 a = onU M u (hkA (M u) true 1 (idOrInverseTranspose o (g⁻¹ * L.loc a)) * b) (f.1 (part {V.pl u}ᶜ a)) := by
    rw [ρ_apply, e, ← map_inv L.inc, map_mul (part _), L.part_compl, one_mul, map_mul (V.loc u), lo, ← hL, map_mul (idOrInverseTranspose o)]
  have sum (b : _ → _) (f : _ → _) (s : Finset (_ ⧸ (iwahoriSubgroup₈ (V.𝒦 u) N).comap (idOrInverseTranspose o))) (z : ∀ q ∉ s, β (b q.out) (f q.out) = 0) (a) :
      ∃ g k : GL (Fin N) (V.𝒦 u), idOrInverseTranspose o k ∈ iwahoriSubgroup₈ (V.𝒦 u) N ∧ L.loc a = g * k ∧ (∑ᶠ q : _ ⧸ (iwahoriSubgroup₈ (V.𝒦 u) N).comap (idOrInverseTranspose o), (V.ind M).ρ (L.inc q.out) (β (b q.out) (f q.out))).1 a =
        onU M u (hkA (M u) true 1 (idOrInverseTranspose o k) * b g) ((f g).1 (part {V.pl u}ᶜ a)) := by
    refine ⟨_, _, QuotientGroup.eq.1 (QuotientGroup.out_eq' (s := (iwahoriSubgroup₈ (V.𝒦 u) N).comap (idOrInverseTranspose o)) (L.loc a)), (mul_inv_cancel_left _ _).symm, ?_⟩
    refine ((AddMonoidHom.mk' (fun f : V.ind M => f.1 a) fun _ _ => rfl).map_finsum (s.finite_toSet.subset (support_subset_iff'.2 fun q n => ?_))).trans
      ((finsum_eq_single _ (QuotientGroup.mk (L.loc a)) fun q n => ?_).trans (mv _ _ _ a))
    · rw [z q n, map_zero]
    · rw [AddMonoidHom.mk'_apply, mv, heckeAction_one_eq_ite, if_neg, zero_mul, map_zero, LinearMap.zero_apply]
      exact fun k => n ((QuotientGroup.out_eq' q).symm.trans (QuotientGroup.eq.2 k))
  have hk (y) (m : y ∈ mon (V.𝒦 u) N) : (∀ f, (V.hecke M u (.T y)).hom (β 1 f) =
      ∑ᶠ q : _ ⧸ (iwahoriSubgroup₈ (V.𝒦 u) N).comap (idOrInverseTranspose o), (V.ind M).ρ (L.inc q.out) (β (hkA (M u) o y q.out) f)) ∧
      (support fun q : _ ⧸ (iwahoriSubgroup₈ (V.𝒦 u) N).comap (idOrInverseTranspose o) => hkA (M u) o y q.out).Finite := by
    obtain ⟨s, z⟩ := hkA_support (M u) co y
    refine ⟨fun (f : V.ind M) => Subtype.ext (funext fun a => ?_), s.finite_toSet.subset (support_subset_iff'.2 z)⟩
    obtain ⟨g, k, mk, eq, h⟩ := sum (hkA (M u) o y) (fun _ => f) s (fun q n => by rw [z q n, map_zero, LinearMap.zero_apply]) a
    rw [hkA_eq_hkA_true_ori o, ← heckeAction_mul_iwahori good m mk, ← map_mul (idOrInverseTranspose o) g k, ← eq, hL] at h
    refine Eq.trans ?_ h.symm
    refine hecke_at good m (f := β 1 f) fun g => ?_
    have : part {V.pl u}ᶜ (V.inc u g) = 1 := by rw [← (V.inc_spec u g).1]; simp [part_part]
    simp only [e, map_mul, map_inv, V.loc_inc, this, inv_one, mul_one]
  refine ⟨⟨V.ind M, fun f => ?_, β, fun b c f => ?_, fun j m f => ?_, fun j m f => ?_, fun g b f => ?_, fun f => ?_⟩, .refl _, fun y m => ?last⟩
  case last => rw [Iso.refl_hom, Iso.refl_inv, Category.id_comp, Category.comp_id]; exact hk y m
  · exact ((continuous_inv.tendsto' (1 : GA K N) 1 inv_one).eventually (good.exists_iff.1 ⟨f, rfl⟩).2.1).mono fun g e => Subtype.ext (funext e)
  any_goals refine Subtype.ext (funext fun a => ?_)
  · simp only [e, actAtPlace_mul, loc_off, hkA_true_one_one good, one_mul, mul_assoc, part_part, Set.inter_self]
  · rw [mv, e, inv_inv, map_mul (idOrInverseTranspose o), heckeAction_one_iwahori_mul good m, mul_one, hL]; rfl
  · rw [e, e, ρ_apply, map_inv L.inc, inv_inv, ← inc, V.inc_comm (loc_off a), at_mul good f m, actAtPlace_mul, mul_one]; rfl
  · rw [ρ_apply, e, e, ρ_apply]; simp only [map_mul, map_inv, loc_off, inv_one, one_mul, part_part, Set.inter_self]
  · obtain ⟨C, c, z⟩ := (good.exists_iff.1 ⟨f, rfl⟩).2.2
    obtain ⟨s, hs⟩ := cos (c.image L.cont_loc)
    obtain ⟨g, k, m, eq, h⟩ := sum (fun _ => 1) (fun g => (V.ind M).ρ (L.inc g⁻¹) f) s (fun q n => Subtype.ext <| funext fun a => by
      rw [e, ρ_apply, z _ fun k => hs q n ⟨_, k, ?_⟩, map_zero]; rfl
      rw [L.loc_part (Set.singleton_subset_iff.2 (Set.mem_range_self u)), map_mul, L.loc_one (a := part _ a) (by simp [part_part])]
      simp [L.loc_inc]) a
    have : (L.inc g⁻¹)⁻¹ * part {V.pl u}ᶜ a * V.inc u (idOrInverseTranspose o k) = a := by
      rw [map_inv L.inc, inv_inv, inc k, ← L.comm (g := g) (a := part {V.pl u}ᶜ a) (by simp [part_part]), mul_assoc, ← map_mul L.inc g k, ← eq, L.split]
    refine h.trans (.trans ?_ ((at_mul good f m _).symm.trans (congrArg f.1 this)))
    rw [mul_one, ρ_apply]

end ArtinAllFields.EF.An.Core
