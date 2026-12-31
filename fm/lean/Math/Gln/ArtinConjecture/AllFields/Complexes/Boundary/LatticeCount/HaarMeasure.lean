import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.Trace
import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.Local
import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.Tori.Periods
import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.AdicGroups.Modulus
noncomputable section
open scoped Classical Pointwise
namespace ArtinAllFields.Bd.LatticeCount₂
open Matrix Ch ArtinAllFields.Cx Lc Topology
open Kron (IsTest IsDist)
open Kron.EulerLocalisation (coset test_coset exists_cosets sum_cosets stab_mem)
variable {p n : ℕ} [Fact p.Prime] {K R : Type} [Field K] [NumberField K] [CommRing R] [Algebra ℤ_[p] R]

section
variable {Q Q' : Type} [TopologicalSpace Q] [TopologicalSpace Q'] {U : Set Q}
theorem test_image {e : Q → Q'} (h : IsHomeomorph e) (t : IsTest .univ U) : IsTest .univ (e '' U) :=
  ⟨t.1.image h.1, h.2 _ t.2, Set.subset_univ _⟩
theorem dist_image {e : Q → Q'} (h : IsHomeomorph e) {μ : Set Q' → R} (d : IsDist .univ μ) : IsDist .univ fun U => μ (e '' U) := fun U V a b c => by
  simp only [Set.image_union]; exact d _ _ (test_image h a) (test_image h b) (Set.disjoint_image_of_injective h.injective c)

variable [AddCommGroup Q] {e : Q →+ Fin n → ℚ_[p]} {μ : Set Q → R}

theorem scale_adic (ad : IsAdic p e) (d : IsDist .univ μ) (tm : ∀ U x, IsTest .univ U → e x = 0 → μ ((x + ·) '' U) = μ U)
    {h : Q →+ Q} (ho : IsHomeomorph h) (he : ∀ x, e (h x) = e x) (sp : ∀ V ∈ 𝓝 (0 : Q), ∃ L : AddSubgroup Q, Tori.Lat L ∧ ↑L ⊆ V ∧ ∀ x ∈ L, ∃ y ∈ L, e y = e x ∧ h y = y)
    {u} (ori : ActsOnOrientationBy e h u) (t : IsTest .univ U) :
    algebraMap _ R u * μ (h '' U) = μ U := by
  have := ad.group
  have := ad.t2
  obtain ⟨A, L₀, hA, l₀, o⟩ := ori
  obtain rfl : A = 1 := ext_iff_mulVec.2 fun y => by obtain ⟨x, rfl⟩ := ad.quot.surjective y; rw [← hA, he, one_mulVec]
  obtain ⟨L, l, st, on⟩ := sp _ (stab_mem t)
  have l' : Tori.Lat (L.map h) := test_image ho l
  replace o : u * L.relIndex (L.map h) = (L.map h).relIndex L := by
    have c₀ : Adic.IsCompactOpenAddSubgroup L₀ := ⟨l₀.1, l₀.2⟩
    have c : Adic.IsCompactOpenAddSubgroup L := ⟨l.1, l.2⟩
    have k := congrArg (Rat.cast : ℚ → ℚ_[p]) ((div_eq_div_iff (c.ne l'.2) (c₀.ne (c₀.map ho).2)).1 (Adic.modulus_eq_of_co_of_isHomeomorph c c₀ ho))
    have ne : (L₀.relIndex (L₀.map h) : ℚ_[p]) ≠ 0 := mod_cast (c₀.map ho).ne l₀.2
    refine PadicInt.ext (mul_right_cancel₀ ne ?_)
    rw [det_one] at o
    push_cast at k ⊢
    linear_combination k + L.relIndex (L.map h) * o
  have cs (N : AddSubgroup Q) (x : Q) : coset (x : Q ⧸ N) = (x + ·) '' N := by
    rw [Set.image_add_left]; exact Set.ext fun y => eq_comm.trans QuotientAddGroup.eq
  have tr (x : Q) : IsHomeomorph (x + ·) := (Homeomorph.addLeft x).isHomeomorph
  have mv {V x y} (v : IsTest .univ V) (k : e y = e x) : μ ((y + ·) '' V) = μ ((x + ·) '' V) := by
    rw [← tm _ (y - x) (test_image (tr x) v) (by simp [k]), Set.image_image]; simp only [← add_assoc, sub_add_cancel]
  have idx {L M : AddSubgroup Q} (l : Tori.Lat L) (l' : Tori.Lat M) (on : ∀ x ∈ L, ∃ y ∈ L ⊓ M, e y = e x) (x) :
      μ ((x + ·) '' L) = M.relIndex L * μ ((x + ·) '' (L ⊓ M : AddSubgroup Q)) := by
    have k := Tori.lat_inf l l'.2
    obtain ⟨s, hs⟩ := exists_cosets k l (by simp)
    rw [← AddSubgroup.inf_relIndex_left, Tori.card_cosets hs, ← nsmul_eq_mul]
    refine (sum_cosets (dist_image (tr x) d) k hs).2.trans (Finset.sum_eq_card_nsmul fun y m => ?_)
    induction y using QuotientAddGroup.induction_on with | H y => ?_
    obtain ⟨z, a, c⟩ := on y ((hs y).2 m)
    rw [show (y : Q ⧸ L ⊓ M) = (y - z : Q) from QuotientAddGroup.eq_iff_sub_mem.2 (by rwa [sub_sub_cancel]), cs, Set.image_image]
    simp only [← add_assoc]
    exact mv k (by simp [c])
  obtain ⟨s, hs⟩ := exists_cosets l t st
  rw [(sum_cosets d l hs).2, (sum_cosets (dist_image ho d) l hs).2, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  induction x using QuotientAddGroup.induction_on with | H x => ?_
  rw [cs, show h '' ((x + ·) '' L) = (h x + ·) '' L.map h by simp only [AddSubgroup.coe_map, Set.image_image, map_add], mv l' (he x),
    idx l l', idx l' l, inf_comm, ← mul_assoc]
  · congr 1; simpa using congrArg (algebraMap _ R) o
  · rintro _ ⟨x, m, rfl⟩; exact (on x m).imp fun y k => ⟨⟨⟨y, k.1, k.2.2⟩, k.1⟩, k.2.1.trans (he x).symm⟩
  · exact fun x m => (on x m).imp fun y k => ⟨⟨k.1, y, k.1, k.2.2⟩, k.2.1⟩
end

theorem homeo_mulVec (g : GA K n) : IsHomeomorph (g.val *ᵥ ·) :=
  Homeomorph.isHomeomorph ⟨⟨(g.val *ᵥ ·), (g⁻¹.val *ᵥ ·), fun _ => by simp, fun _ => by simp⟩,
    continuous_const.matrix_mulVec continuous_id, continuous_const.matrix_mulVec continuous_id⟩

open ArtinSoluble.Z.K.Ad in
theorem scale (X : Side p K) {μ : Set (Fin n → Af K) → R} (d : IsDist .univ μ)
    (tm : ∀ U x, IsTest .univ U → idem (wild p K) • x = 0 → μ ((x + ·) '' U) = μ U) {g : GA K n} (hg : part (wild p K) g = 1)
    {U} (t : IsTest .univ U) : μ ((g.val *ᵥ ·) '' U) = eps p .univ R g.det * μ U := by
  have := X.totallyComplex
  obtain ⟨Q, hQ⟩ : ∃ Q : Submodule (Af K) (Fin n → Af K), ∀ x, x ∈ Q := ⟨⊤, fun _ => trivial⟩
  obtain ⟨e, ad, ker, ori⟩ := exists_adic (p := p) (fun _ : Fin n => .univ) Q (by simp [idem_univ, hQ]) rfl
  let i : Q ≃ₜ (Fin n → Af K) := ⟨.subtypeUnivEquiv hQ, continuous_subtype_val, continuous_id.subtype_mk _⟩
  let h : Q →+ Q := .mk' (fun x => ⟨g.val *ᵥ x.1, hQ _⟩) fun x y => Subtype.ext (mulVec_add g.val x.1 y.1)
  have gw (x : Fin n → Af K) : idem (wild p K) • g.val *ᵥ x = idem (wild p K) • x := by
    rw [← smul_mulVec, part_eq_iff.1 (hg.trans (map_one _).symm), smul_mulVec]; simp
  have eq {x y : Q} (k : idem (wild p K) • x.1 = idem (wild p K) • y.1) : e x = e y := by
    rw [← sub_eq_zero, ← map_sub, ker, smul_sub, sub_eq_zero]; exact Subtype.ext k
  have := scale_adic ad (dist_image i.isHomeomorph d) (fun U x t k => ?_) (h := h)
    (i.symm.isHomeomorph.comp ((homeo_mulVec g).comp i.isHomeomorph)) (fun x => eq (gw _)) (fun V m => ?_)
    (ori g h (fun _ => hQ _) fun _ => rfl) (test_image i.symm.isHomeomorph t)
  · rw [← Units.inv_mul_eq_iff_eq_mul, ← map_inv]
    simp only [Set.image_image, i.apply_symm_apply, Set.image_id'] at this
    exact this
  · rw [← tm _ x (test_image i.isHomeomorph t) (congrArg Subtype.val ((ker x).1 k)), Set.image_image, Set.image_image]; rfl
  obtain ⟨q, ne, le⟩ := (hasBasis_box (0 : Fin n → Af K)).mem_iff.1 (i.symm.continuous.continuousAt.preimage_mem_nhds m)
  refine ⟨(boxGrp (Fin n) .univ (q : K)).comap Q.subtype.toAddMonoidHom,
    ⟨i.isCompact_preimage.2 (isCompact_box 0 _), (isClopen_box _ 0 (Nat.cast_ne_zero.2 ne)).2.preimage i.continuous, Set.subset_univ _⟩,
    fun x k => le k, fun x k => ⟨idem (wild p K) • x, mem_box.2 fun j w _ => ?_, eq (by simp [smul_smul, idem_sq]),
      Subtype.ext ((mulVec_smul ..).trans (gw _))⟩⟩
  refine le_trans ?_ (mem_box.1 k j w trivial)
  by_cases c : w ∈ wild p K <;> simp [val_eq, ev_idem, c]

theorem cong_of_local {q : ℕ} {a : GA K n}
    (h : ∀ (v : Pl K) i j, Valued.v ((evG v a)⁻¹.val i j) ≤ v.valuation K 1 ∧ Valued.v (((evG v a).val - 1) i j) ≤ v.valuation K q) : a ∈ cong q K n := by
  refine mem_cong.2 ⟨fun i j v => (h v i j).1.trans_eq (v.valuation K).map_one, fun i j v => ?_⟩
  have := (h v i j).2
  rwa [val_evalGL, ← (ev v).mapMatrix.map_one, ← RingHom.mapMatrix_apply, ← RingHom.map_sub] at this

open ArtinSoluble.Z.K.Ad in
theorem exists_rat {S : Set (Pl K)} (fin : S.Finite) (a : GA K n) {V} (hV : V ∈ 𝓝 (part S a)) : ∃ γ, part S (rat γ) ∈ V := by
  obtain rfl | ⟨v₀, h₀⟩ := S.eq_empty_or_nonempty
  · exact ⟨1, by simpa using mem_of_mem_nhds hV⟩
  obtain ⟨q, ne, le⟩ := hasBasis_cong.mem_iff.1 ((continuous_const.mul continuous_id : Continuous (part S a * ·)).tendsto' 1 _ (mul_one _) hV)
  have (v : Pl K) : ∀ᶠ y : Matrix (Fin n) (Fin n) (v.adicCompletion K) in 𝓝 1,
      y.det ≠ 0 ∧ ∀ i j, Valued.v (y⁻¹ i j) ≤ v.valuation K 1 ∧ Valued.v ((y - 1) i j) ≤ v.valuation K q := by
    refine (continuous_id.matrix_det.continuousAt.eventually_ne (by simp)).and (Filter.eventually_all.2 fun i => Filter.eventually_all.2 fun j => .and ?_ ?_)
    · refine ((continuous_id.matrix_elem i j).continuousAt.comp (continuousAt_matrix_inv 1 ?_)).eventually_mem ((isClopen_v v one_ne_zero).2.mem_nhds ?_)
      · rw [Ring.inverse_eq_inv']; exact continuousAt_inv₀ (by simp)
      · by_cases c : i = j <;> simp [c]
    · exact ((continuous_sub_right 1).matrix_elem i j).continuousAt.eventually_mem ((isClopen_v v (Nat.cast_ne_zero.2 ne)).2.mem_nhds (by simp))
  have de : DenseRange fun γ : Matrix (Fin n) (Fin n) K => γ.map (algebraMap K (Af K)) := .piMap fun _ => .piMap fun _ => denseRange_algebraMap
  obtain ⟨γ, H⟩ := de.mem_nhds (fin.eventually_all.2 fun v _ =>
    ((((continuous_const (y := a⁻¹.val)).matrix_mul continuous_id).matrix_map (continuous_ev v)).tendsto' a.val 1 (by rw [id, a.inv_mul]; simp)).eventually (this v))
  obtain ⟨γ, rfl⟩ : IsUnit γ := (isUnit_iff_isUnit_det _).2 <| Ne.isUnit fun e => (H v₀ h₀).1 <| by
    simp only [← RingHom.mapMatrix_apply, ← RingHom.map_det, det_mul, id, e, map_zero, mul_zero]
  have : part S (a⁻¹ * rat γ) ∈ cong q K n := by
    refine cong_of_local fun v i j => ?_
    rw [evalGL_part]; split_ifs with c
    · rw [coe_units_inv, val_evalGL, Units.val_mul, show (rat γ).val = id (γ.val.map (algebraMap K (Af K))) from rfl]; exact (H v c).2 i j
    · by_cases c : i = j <;> simp [c]
  exact ⟨γ, by simpa using le this⟩

theorem const_of_emb (X : Side p K) {f : GA K n → R} (s : IsLocallyConstant f) (w : ∀ a, f (part (wild p K) a) = f a) {r}
    (h : ∀ γ, f (X.emb γ) = r) (a) : f a = r := by
  obtain ⟨γ, e⟩ := exists_rat (finite_wild p K) (X.nat a) ((s.comp_continuous (continuous_nat X)).eventually_eq _)
  simp only [Set.mem_setOf, Function.comp_apply, X.nat_part, X.nat_nat, w] at e
  exact e.symm.trans (h γ)

end ArtinAllFields.Bd.LatticeCount₂
