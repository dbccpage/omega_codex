import Gln.ArtinConjecture.AllFieldsProofs.GaloisPoints.DeepPrimeRoots.Basic
import Gln.ArtinConjecture.AllFields.GaloisPoints.ArrowsWithCharts
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.YDeep2
open ArtinAllFields ArtinAllFields.Gal ArtinSoluble ArtinSoluble.CA IsLocalRing Module
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {n : ℕ} {b : Frame F} {S : F.Lev}


theorem twistedMul_zero_diag_eq_mul₂ {k : Type} [CommRing k] (x y : Mat n k) (i : Fin (n + 1)) :
    triangularAlgebraMul (0 : Fin n → k) x y i i = x i i * y i i := by
  rw [orderMul_apply, Fintype.sum_eq_single i fun a ha => ?_]
  · simp
  · rw [cst_zero, if_neg (by omega), zero_mul, zero_mul]

theorem prod_rootVec {k : Type} [Field k] (u : Fin (n + 1) → k) (hu : ∀ i, u i ≠ 0) (i l : Fin (n + 1)) :
    ∏ a, u a ^ rootVec i l a = u i / u l := by
  classical
  have e (i : Fin (n + 1)) : ∏ a, u a ^ ((Pi.single i 1 : Fin (n + 1) → ℤ) a) = u i := by
    rw [Fintype.prod_eq_single i fun a ha => by simp [ha]]
    simp
  simp only [rootVec, Pi.sub_apply, zpow_sub₀ (hu _), Finset.prod_div_distrib, e]

theorem exists_prime_rel {k : Type} [Field k] (hp : (p : k) = 0) (u : Fin (n + 1) → k) :
    ∀ (m : ℕ) (a : Fin (n + 1) → ℤ), ∑ i, (a i).natAbs ≤ m → a ≠ 0 → ∏ i, u i ^ a i = 1 →
      ∃ a' : Fin (n + 1) → ℤ, (∃ j, (a' j : k) ≠ 0) ∧ ∏ i, u i ^ a' i = 1 := by
  have : CharP k p := (CharP.charP_iff_prime_eq_zero Fact.out).2 hp
  intro m
  induction m with
  | zero =>
    intro a ha hne
    refine absurd (funext fun i => ?_) hne
    have := Finset.single_le_sum (f := fun i => (a i).natAbs) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    show a i = 0
    omega
  | succ m ih =>
    intro a ha hne hrel
    by_cases hdiv : ∀ i, (p : ℤ) ∣ a i
    · choose c hc using hdiv
      have hc0 : c ≠ 0 := fun e => hne (funext fun i => by simp [hc i, e])
      refine ih c ?_ hc0 ?_
      · obtain ⟨j, hj⟩ := Function.ne_iff.1 hc0
        have h2 : 2 ≤ p := (Fact.out : p.Prime).two_le
        have le : ∀ i, (c i).natAbs * 2 ≤ (a i).natAbs := fun i => by
          rw [hc i, Int.natAbs_mul, Int.natAbs_natCast, mul_comm]; exact Nat.mul_le_mul_right _ h2
        have h1 : (∑ i, (c i).natAbs) * 2 ≤ ∑ i, (a i).natAbs := by rw [Finset.sum_mul]; exact Finset.sum_le_sum fun i _ => le i
        have h3 : 1 ≤ (c j).natAbs := by
          have : c j ≠ 0 := hj
          omega
        have := Finset.single_le_sum (f := fun i => (c i).natAbs) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
        omega
      · have e : (∏ i, u i ^ c i) ^ p = 1 := by
          rw [← Finset.prod_pow, ← hrel]
          exact Finset.prod_congr rfl fun i _ => by rw [hc i, mul_comm, zpow_mul, zpow_natCast]
        have e2 := sub_pow_char (p := p) (∏ i, u i ^ c i) (1 : k)
        rw [e, one_pow, sub_self] at e2
        exact sub_eq_zero.1 (eq_zero_of_pow_eq_zero e2)
    · push Not at hdiv
      obtain ⟨j, hj⟩ := hdiv
      exact ⟨a, ⟨j, fun e => hj ((CharP.intCast_eq_zero_iff k p _).1 e)⟩, hrel⟩

theorem der_rel {R k : Type} [CommRing R] [Field k] {f : R →+* k} {d : R → k} {s : Set R} (hd : d ∈ Der f s)
    (hs : ∀ r, f r = 0 → r ∈ s) (u : Fin (n + 1) → R) (hu : ∀ i, f (u i) ≠ 0) (a : Fin (n + 1) → ℤ)
    (h : ∏ i, f (u i) ^ a i = 1) : ∑ i, (a i : k) * (d (u i) / f (u i)) = 0 := by
  have lpow (r : R) (hr : f r ≠ 0) (m : ℕ) : d (r ^ m) / f (r ^ m) = m * (d r / f r) := by
    induction m with
    | zero => simp [der_one hd.2.1]
    | succ m ih =>
      have hm : f (r ^ m) ≠ 0 := by rw [map_pow]; exact pow_ne_zero _ hr
      rw [pow_succ, hd.2.1, map_mul, add_div, mul_div_mul_left _ _ hm, mul_comm (f (r ^ m)) (f r), mul_div_mul_left _ _ hr, ih]
      push_cast; ring
  have lprod (t : Finset (Fin (n + 1))) (m : Fin (n + 1) → ℕ) :
      d (∏ i ∈ t, u i ^ m i) / f (∏ i ∈ t, u i ^ m i) = ∑ i ∈ t, (m i : k) * (d (u i) / f (u i)) := by
    classical
    induction t using Finset.induction_on with
    | empty => simp [der_one hd.2.1]
    | insert i t hi ih =>
      have h1 : f (u i ^ m i) ≠ 0 := by rw [map_pow]; exact pow_ne_zero _ (hu i)
      have h2 : f (∏ i ∈ t, u i ^ m i) ≠ 0 := by
        rw [map_prod]; exact Finset.prod_ne_zero_iff.2 fun j _ => by rw [map_pow]; exact pow_ne_zero _ (hu j)
      rw [Finset.prod_insert hi, Finset.sum_insert hi, hd.2.1, map_mul, add_div, mul_div_mul_left _ _ h1,
        mul_comm (f (u i ^ m i)) (f _), mul_div_mul_left _ _ h2, lpow _ (hu i), ih]
      ring
  have cast (i) : (a i : k) = ((a i).toNat : k) - ((-a i).toNat : k) := by
    rw [← Int.cast_natCast (R := k) (a i).toNat, ← Int.cast_natCast (R := k) (-a i).toNat, ← Int.cast_sub]
    congr 1; omega
  have e : f (∏ i, u i ^ (a i).toNat) = f (∏ i, u i ^ (-a i).toNat) := by
    simp only [map_prod, map_pow]
    have : ∀ i, f (u i) ^ (a i) = f (u i) ^ (a i).toNat / f (u i) ^ (-a i).toNat := fun i => by
      rw [← zpow_natCast, ← zpow_natCast, ← zpow_sub₀ (hu i)]; congr 1; omega
    simp only [this, Finset.prod_div_distrib] at h
    exact eq_of_div_eq_one h
  have ed : d (∏ i, u i ^ (a i).toNat) = d (∏ i, u i ^ (-a i).toNat) :=
    sub_eq_zero.1 (by rw [← der_sub hd.1]; exact hd.2.2 _ (hs _ (by rw [map_sub, e, sub_self])))
  simp only [cast, sub_mul, Finset.sum_sub_distrib, ← lprod, e, ed, sub_self]

variable {z : Point (Y n b S)} {w : F.Prime}

theorem loc_tame (hw : ¬ Wild w) (g : F.G) : (upt n b S).loc w g = (upt n b S).x g := by
  rw [GPt.loc, isFlagged_universalPoint.k_tame w hw, one_unipotentConj]

theorem tame_vanish (hp : (p : Y n b S) ∈ z.ker) {x : (Y n b S → z.k) × (F.Prime → Mat n z.k)}
    (hd : x.1 ∈ Der z.f (∅ : Set (Y n b S))) (hT : ∀ j, x.1 ((upt n b S).t j) = 0) (hw : ¬ Wild w) (hv : Deep w)
    (hη : ∀ i, x.1 ((upt n b S).η w i) = 0) (hφ : tan z w x (frob w) = 0) : ∀ g ∈ Dec w, tan z w x g = 0 := by
  refine tan_eq_zero_of_gen hp hd hT w hv hφ ?_
  have inv (g : F.G) : tan z w x g = 0 ↔ Inv z.f x.1 (upt n b S).t (x.2 w) ((upt n b S).x g).y := by
    rw [tan_apply, sub_eq_zero, pt_loc_y, loc_tame hw, pt_t]; rfl
  have hpow (m : ℕ) : tan z w x (frob w ^ m) = 0 := by
    induction m with
    | zero => rw [pow_zero, tan_one hd]
    | succ m ih => rw [pow_succ, tan_mul hd hT, ih, hφ, zero_orderMul, orderMul_zero, add_zero]
  rw [inv, (isLocPt_universalPoint n b S).toIsPt.chart w hv]
  exact (inv_one hd).add hd (inv_orderPolyShift hd hT hη ((inv _).1 (hpow _)))

theorem cut_rel (hp : (p : Y n b S) ∈ z.ker) (ht : z.pt.t = 0) (hw : ¬ Wild w) (hv : Deep w) (hr : ¬ z.pt.Indep w) :
    ∃ j : Fin (n + 1), ∀ x : (Y n b S → z.k) × (F.Prime → Mat n z.k), x.1 ∈ Der z.f z.ker →
      (∀ i, i ≠ j → tan z w x (frob w) i i = 0) → tan z w x (frob w) j j = 0 := by
  simp only [GPt.Indep, not_forall] at hr
  obtain ⟨a, ha, hne⟩ := hr
  have hφ : frob w ∈ Dec w := frob_mem w
  have hε : F.ε (frob w) = 1 := hv.2 ⟨Subgroup.mem_subgroupOf.1 hφ, (frob w).2⟩
  let u : Fin (n + 1) → Y n b S := fun i => ((upt n b S).x (frob w)).y i i
  have hu : ∀ i, z.pt.δ w i (frob w) = z.f (u i) := fun i => by rw [pt_δ, GPt.δ, loc_tame hw]
  have hu0 : ∀ i, z.f (u i) ≠ 0 := fun i => by
    have e : z.pt.loc w (frob w * (frob w)⁻¹) = 1 := by rw [mul_inv_cancel, pt_loc, loc_one, El.map_one]
    have e2 : (z.pt.loc w (frob w * (frob w)⁻¹)).y i i = z.pt.δ w i (frob w) * z.pt.δ w i (frob w)⁻¹ := by
      rw [pt_loc_y, loc_mul, groupMul_y_eq_algebraMul, map_orderMul, ← pt_t, ht, twistedMul_zero_diag_eq_mul₂, GPt.δ, GPt.δ, pt_loc_y, pt_loc_y]
    rw [e, El.one_y, Matrix.one_apply_eq, hu] at e2
    exact left_ne_zero_of_mul_eq_one e2.symm
  have hrel := ha _ hφ hε
  simp only [hu] at hrel
  obtain ⟨a', ⟨j, hj⟩, hrel'⟩ := exists_prime_rel (p := p) (p_eq_zero hp) (fun i => z.f (u i)) _ a le_rfl hne hrel
  refine ⟨j, fun x hd h0 => ?_⟩
  have key := der_rel hd (fun r hr => hr) u hu0 a' hrel'
  have hX (i) : tan z w x (frob w) i i = x.1 (u i) := by
    rw [tan_apply, Matrix.sub_apply, Matrix.map_apply, loc_tame hw, algebraCommutator, ht, Matrix.sub_apply, twistedMul_zero_diag_eq_mul₂, twistedMul_zero_diag_eq_mul₂]
    ring
  rw [Finset.sum_eq_single j (fun i _ hi => by rw [← hX, h0 i hi, zero_div, mul_zero]) (by simp)] at key
  rw [hX]
  simpa [hj, hu0 j] using key

end ArtinAllFieldsProofs.YDeep2
