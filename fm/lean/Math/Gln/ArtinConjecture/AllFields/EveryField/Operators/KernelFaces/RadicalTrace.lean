import Gln.ArtinConjecture.AllFields.EveryField.Operators.KernelFaces.VertexSupports
import Gln.ArtinConjecture.AllFields.EveryField.Operators.KernelFaces.CosetCount
noncomputable section
open scoped Classical Pointwise
open Matrix Function Topology
namespace ArtinAllFields.EF.Op.KernelFaces
open Ch ArtinAllFields.Cx KernelFaceDefs
open Kron (IsTest IsDist)
variable {K A k : Type} {p j a b N : ℕ} [Fact p.Prime] [NeZero j] [Field K] [NumberField K] [CommRing A] [Algebra ℤ_[p] A] (X : Side p K)
  (tr : List (Rad K a b × GA K a × GA K b) → Set (Rad K a b) → A) {l : LeviMatrix₄ K a b} {Y : Set (Mat K (a + b) (a + b))}

def natMatLevi : LeviMatrix₄ K a b → LeviMatrix₄ K a b := Prod.map (natMat X) (natMat X)

def radicalTraceFamily (s : List (GeneralLinearOver K (a + b) × GeneralLinearOver K (a + b))) (Y : Set (Mat K (a + b) (a + b))) (l : LeviMatrix₄ K a b) : A :=
  (dens A X l.1 ^ b * dens A X l.2 ^ a : Aˣ) * alongRad X (trP X tr) s (natMat X ⁻¹' Y) (natMatLevi X l)

theorem exists_jac (d : l ∈ dom p j K a ×ˢ dom p j K b) : ∃ φ, ch A p φ = dens A X l.1 ^ b * dens A X l.2 ^ a ∧
    (∀ w, natMat X (tri l w) = blockMat X (natMatLevi X l) (ad φ w) ∧ dens A X (tri l w) = dens A X l.1 * dens A X l.2) ∧
    (∀ m, org X (1, Op.rad m) (natMatLevi X l) = ad φ (ra m * l.2)) ∧ ∀ s Y, radicalTraceFamily X tr s Y l = ch A p φ * trP X tr s (natMatLevi X l) {z | tri l (ad φ⁻¹ z) ∈ Y} := by
  obtain ⟨g, r⟩ := exists_rel (finite_sidePlaces X) (dom_P X d.1)
  obtain ⟨h, r'⟩ := exists_rel (finite_sidePlaces X) (dom_P X d.2)
  obtain ⟨φ, c, e⟩ : ∃ φ, ch A p φ = dens A X l.1 ^ b * dens A X l.2 ^ a ∧ ∀ w : Rad K a b, ad φ w = sp X.P (-(g⁻¹.val * w * h⁻¹.val)) w := by
    refine ⟨(part X.P (-g⁻¹), part X.P h), ?_, fun w => ?_⟩
    · have (g : GA K a) : (-g).det = (-1) ^ a * g.det := Units.ext (by simp [det_neg])
      simp only [blockCharacter_apply, Lc.det_part, eps_part]
      simp [this, eps_neg_one X, dens_eq X r, dens_eq X r', mul_comm]
    have v {N} (g : GA K N) : (part X.P g).val = sp X.P g.val 1 := Lc.val_part ..
    conv_lhs => rw [← splice_self X.P w, ad_apply, ← map_inv, v, v, splice_mul_splice, splice_mul_splice]
    simp [-coe_units_inv]
  have L : natMatLevi X l = sp X.P (tp (g⁻¹.val, h⁻¹.val)) l := Prod.ext (nat_eq r) (nat_eq r')
  have n (w) : natMat X (tri l w) = blockMat X (natMatLevi X l) (ad φ w) ∧ dens A X (tri l w) = dens A X l.1 * dens A X l.2 := by
    obtain ⟨G, R, d, i⟩ := rel_tri r r' w
    exact ⟨by rw [nat_eq R, i, e, L, blockMat_splice], by rw [dens_eq X R, dens_eq X r, dens_eq X r', d, map_mul]⟩
  refine ⟨φ, c, n, fun m => ?_, fun s Y => ?_⟩
  · simp only [org, L, map_splice, splice_splice_left, right_stability, e]
    simp only [sp, smul_neg]
    rw [← Matrix.smul_mul (idem X.P), ← Matrix.mul_smul _ (idem X.P), ← Matrix.mul_smul _ (idem X.P), show idem X.P • l.2 = _ from r']
    simp [radicalOriginMap, leviTranspose_apply, ra_eq_map_algebraMap, Matrix.mul_assoc, -coe_units_inv]
  rw [radicalTraceFamily, c, alongRad]
  refine congrArg _ (congrArg _ (Set.ext fun z => ?_))
  have := (isInv_nat X (Tr.isOpen_invOn (finite_sidePlaces X)) le_rfl fun _ _ h => by simp [invOn, h]).inv (rel_tri r r' (ad φ⁻¹ z)).choose_spec.1.invOn
  rw [(n _).1, ← ad_mul, mul_inv_cancel, ad_one] at this
  simp only [Set.mem_preimage, this, Set.mem_setOf_eq]

namespace IsTr
variable {tr} (h : IsTr p tr) (nil : IsNilpotent (p : A))
include h

theorem isKer_along (s) : IsKer (dom p j K a ×ˢ dom p j K b) (dom p j K _) (alongRad X (trP X tr) s) :=
  isKer_slice (isClosedEmbedding_blockMat X) (T := trP X tr s) (fun _ => h.dist _) (fun W _ => h.smoothP X s W) fun _ _ m => ⟨dom_of_det m (det_blockMat ..), trivial⟩

include nil
theorem isKer_fam (s) : IsKer (dom p j K a ×ˢ dom p j K b) (dom p j K _) (radicalTraceFamily X tr s) := by
  have I {N} := isInv_dom (j := j) (N := N) X
  have k := h.isKer_along (j := j) X s
  refine ⟨fun l => IsDist.const_mul (fun U W u w d => k.dist _ _ _ (I.test u) (I.test w) (d.preimage _)) _, fun U t => isSch_mul ((I.prod I).isSchwartz_comp (k.sch _ (I.test t))) fun l m => ?_⟩
  exact ((dens_smooth X nil (dom_P X m.1)).prod_nhds (dens_smooth X nil (dom_P X m.2))).mono fun z e => by rw [e.1, e.2]

theorem fam_off (t : IsTest (dom p j K _) Y) (n : l ∉ dom p j K a ×ˢ dom p j K b) (s) : radicalTraceFamily X tr s Y l = 0 := support_subset_iff'.1 ((h.isKer_fam X nil s).sch Y t).sub l n

theorem fam_zero (t : IsTest (dom p j K _) Y) (n : ∀ w, tri l w ∉ Y) (s) : radicalTraceFamily X tr s Y l = 0 := by
  refine by_cases (fun d => ?_) (h.fam_off X nil t · s)
  obtain ⟨φ, -, -, -, e⟩ := exists_jac X tr d
  simp [e, n, trP, (h.dist _).empty]

theorem fam_move (t : IsTest (dom p j K _) Y) {γ} (m : γ ∈ PP K a b) {s : List _} (hs : ∀ δ ∈ s, δ ∈ PP K a b) :
    radicalTraceFamily X tr (s.map (γ * ·)) (move .univ γ '' Y) (moveLevi γ l) = radicalTraceFamily X tr s Y l := by
  have t' : IsTest (dom p j K _) (move .univ γ '' Y) := t.image (moveHomeo _ γ) fun _ => move_dom.2
  by_cases d : l ∈ dom p j K a ×ˢ dom p j K b
  swap; · rw [h.fam_off X nil t d, h.fam_off X nil t' fun m => d ⟨move_dom.1 m.1, move_dom.1 m.2⟩]
  have e : natMatLevi X (moveLevi γ l) = mvL X γ (natMatLevi X l) := Prod.ext (nat_move X (dom_P X d.1) _) (nat_move X (dom_P X d.2) _)
  rw [radicalTraceFamily, radicalTraceFamily, ← h.alongRad_equivariant_parabolic X m hs _ ((isInv_dom X).test t).univ, e, (isInv_dom X).pre t.3, (isInv_dom X).pre t'.3, Set.image_image, Set.image_image,
    Set.image_congr fun y m => nat_move X (dom_P X (t.3 m)) γ]
  simp only [moveLevi, Prod.map, dens_move X (dom_P X d.1), dens_move X (dom_P X d.2), blockCharacter_lin]
  push_cast; ring

theorem fam_nat (t : IsTest (dom p j K _) Y) (s) :
    integ (radicalTraceFamily X tr s · l) (toKerIntegrand A X Y) = ((dens A X l.1)⁻¹ ^ a * (dens A X l.2)⁻¹ ^ b : Aˣ) * alongRad X (trP X tr) s Y (natMatLevi X l) := by
  by_cases d : l ∈ dom p j K a ×ˢ dom p j K b
  swap
  · rw [support_subset_iff'.1 ((h.isKer_along X s).sch Y t).sub (natMatLevi X l) (((isInv_dom X).prod (isInv_dom X)).mem.not.2 d), mul_zero]
    exact Lc.integ_eq_zero ((isKer_nat X nil).sch Y t) fun U u _ => h.fam_off X nil u d s
  obtain ⟨φ, c, n, -, e⟩ := exists_jac X tr d
  simp only [e]
  change integ (fun V => ch A p φ * trP X tr s (natMatLevi X l) V) (fun z => toKerIntegrand A X Y (tri l (ad φ⁻¹ z))) = _
  simp only [toKerIntegrand_eq X t.3, n, ← ad_mul, mul_inv_cancel, ad_one, mul_ite, mul_one, mul_zero]
  refine (Lc.integ_ite ((h.dist _).const_mul _).empty (blockMat X (natMatLevi X l) ⁻¹' Y) _).trans ?_
  rw [smul_eq_mul, mul_right_comm, ← Units.val_mul, c]
  refine congrArg (fun u : Aˣ => u.val * _) (Additive.ofMul.injective ?_)
  simp only [ofMul_mul, ofMul_pow, ofMul_inv]; module

theorem fam_torus (t : IsTest (dom p j K _) Y) (inv : ∀ m ∈ divOn a b (wild p K) 1, ∀ y ∈ Y, tri 1 (idem (wild p K) • m) * y ∈ Y) : ∀ᶠ n in big p, ∀ l,
    cube (radicalTraceFamily X tr · Y l) (fun I : Set (Dir K a b) => (1, Op.rad (∑ d with d ∈ I, n • dir d))) = fullTerm p A n Y l := by
  obtain ⟨V, o, le⟩ := compact_open_separated_add_right t.1 t.2 le_rfl
  filter_upwards [eventually_big (p := p) ((continuous_tri (continuous_const (y := (0 : LeviMatrix₄ K a b))) continuous_id).tendsto' 0 0 tri_zero o)] with n ⟨np, hn⟩ l
  by_cases! ex : ∀ w, tri l w ∉ Y
  · simp [h.fam_zero X nil t ex, cube, Kron.kuhn, fullTerm, tameTerm, cosetSum, Set.indicator_apply, tri_mul, ex]
  have d := dom_of_det (t.3 ex.choose_spec) (det_tri ..)
  obtain ⟨φ, -, -, og, e⟩ := exists_jac X tr d
  obtain ⟨g, r⟩ := exists_rel (Lc.finite_wild p K) (dom_wild d.2).1
  obtain ⟨θ, cθ, hθ⟩ : ∃ θ, ch A p θ = (eps p (wild p K) A g.det ^ a)⁻¹ ∧ ∀ w : Rad K a b, ad θ w = idem (wild p K)ᶜ • w + idem (wild p K) • w * l.2 := by
    refine ⟨(1, (part (wild p K) g)⁻¹), by simp [blockCharacter_apply, Lc.det_part, eps_part], fun w => ?_⟩
    rw [ad_apply, inv_inv, Lc.val_part, ← show idem (wild p K) • l.2 = _ from r]; simp [Matrix.mul_add, add_comm]
  obtain ⟨ν, cν, hν⟩ : ∃ ν, ch A p ν = 1 ∧ ∀ w : Rad K a b, ad ν w = n • w := by
    let u := Units.mk0 (n : K) (Nat.cast_ne_zero.2 fun e => np (e ▸ dvd_zero p))
    have := eps_princ (p := p) (R := A) .univ u
    rw [← eps_part _ᶜ, Set.compl_univ, Lc.part_empty, map_one, mul_one] at this
    exact ⟨(GeneralLinearGroup.scalar _ (princ u), 1), by simp [blockCharacter_apply, this], fun w => by ext1; simp [ad_apply, ← diagonal_natCast, show (princ u).val = n from map_natCast (algebraMap K (Af K)) n]⟩
  let v (I : Set (Dir K a b)) := ad φ (ra (∑ d with d ∈ I, n • dir d) * l.2)
  have key := count_eq (p := p) np (μ := fun W => ch A p φ * cube tr (v ·, 1) ((0 + ad (φ * θ) ·) '' W)) (c := (eps p (wild p K) A g.det ^ a : Aˣ))
    (((isDist_cube h.dist _).image (affHomeo 0 _) (Set.mapsTo_univ _ _)).const_mul _) (V := {w | tri l (ad θ w) ∈ Y}) ?_ (fun x m w k => ?_) fun x => ?_
  · refine .trans ?_ (key.trans ?_)
    · have l1 (m : Matrix (Fin a) (Fin b) K) : lin X (1, Op.rad m) = 1 := by simp [lin, lv₁, lv₂, Prod.mk_one_one]
      simp only [e, trP, zero_add, image_ad]
      rw [cube_const_mul, cube_map _ (tr · _), cube_apply]
      simp only [og, l1, Set.preimage_setOf_eq, ← ad_mul, _root_.mul_inv_rev, mul_inv_cancel_left, v]
    · have u : IsUnit _ := ⟨_, rel_det r⟩
      rw [fullTerm, dif_pos u, rel_eps r]
      simp only [tameTerm, Set.indicator_apply, Set.mem_preimage, Set.mem_setOf_eq, hθ, idem_smul_splice, idem_sp', tri_mul, one_mul, Prod.fst_one, Matrix.one_mul, Pi.one_apply]
  · have := test_aff (slice_test isClosedEmbedding_tri t l) 0 θ⁻¹
    simp only [zero_add, image_ad, inv_inv] at this; exact this
  · have := inv _ ((smul_lat np).1 ⟨w, k, rfl⟩).1 _ (le (Set.add_mem_add (show _ ∈ Y from m) (hn w k)))
    simpa only [Set.mem_setOf_eq, map_add, hθ (n • w), id, tri_add, add_zero, tri_mul, one_mul, Prod.fst_one, Matrix.one_mul, add_assoc] using this
  have := h.period' (φ * θ * ν) v 0 1 (fun I => by
    simp only [v, add_zero, ad_mul, ← (ad φ).map_smul, hν, hθ, ← Finset.smul_sum, map_nsmul (ra (K := K) (a := a) (b := b))]
    simp only [smul_add, Matrix.smul_mul, smul_smul, idem_mul]; simp) (ad (φ * θ) x)
  simp only [map_mul, cν, cθ, mul_one, ad_mul _ _ ν, hν, Units.val_mul] at this
  rw [mul_right_comm, Units.mul_inv_eq_one] at this
  simpa only [cube_apply, Set.image_image, zero_add, map_add] using this

end ArtinAllFields.EF.Op.KernelFaces.IsTr
