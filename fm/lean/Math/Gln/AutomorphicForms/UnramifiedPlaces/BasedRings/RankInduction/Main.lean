import Gln.AutomorphicForms.UnramifiedPlaces.BasedRings.RankInduction.Induction
import Gln.AutomorphicForms.UnramifiedPlaces.BasedRings.RankInduction.DeepChamber
import Gln.AutomorphicForms.UnramifiedPlaces.BasedRings.BasisCoefficients
set_option autoImplicit false
open Filter Multiset
open scoped Classical
noncomputable section
namespace UnramifiedPlaces.BasedRingRigidity.A
open ChamberAlternants N.BasedRingsWithPoints.PointedBasedRing
theorem deep_eq : ∀ n, A.deep n = BasedRingRigidity.deep n
  | 0 => rfl
  | n + 1 => by rw [A.deep, BasedRingRigidity.deep, deep_eq n]
theorem count_sum_singleton_le_one {α : Type} {n : ℕ} {f : Fin n → α} (hf : f.Injective) (u : α) : count u (∑ i, {f i}) ≤ 1 := by
  have : (∑ i, {f i} : Multiset α) = Finset.univ.val.map f := by rw [← sum_map_singleton (Multiset.map f _), Multiset.map_map]; rfl
  rw [this]
  exact nodup_iff_count_le_one.1 (Finset.univ.nodup.map hf) u
theorem Top.eq {n : ℕ} {f : Multiset (Z n)} {l l' : Z n} (h : Top f l) (h' : Top f l') : l = l' :=
  toLex.injective (le_antisymm (h'.2 _ (count_pos.1 (by rw [h.1]; simp))) (h.2 _ (count_pos.1 (by rw [h'.1]; simp))))
theorem Lat.IsLatticeIndexing.y {n : ℕ} {L : Lat n} {io : Z n → L.E} (h : L.IsLatticeIndexing io) : ∀ᶠ l in BasedRingRigidity.deep n, L.m L.y {io l} = ∑ i, {io (l + -e1 i)} := by
  rw [Lat.IsLatticeIndexing, deep_eq] at h
  have ei : Function.Injective (e1 : Fin n → WeightLattice n) := fun i j h => by
    by_contra hij
    simpa [e1, Pi.single_apply, hij] using congrFun h i
  filter_upwards [h, eventually_all.2 fun i => deep_add (e1 i) h, eventually_all.2 fun i => deep_add (-e1 i) h] with l h0 h1 h2
  have i1 : Function.Injective fun i => io (l + e1 i) := fun i j (e : io _ = io _) => ei (add_left_cancel ((h1 i).2.1.eq (e ▸ (h1 j).2.1)))
  have i2 : Function.Injective fun i => io (l + -e1 i) := fun i j (e : io _ = io _) => ei (neg_injective (add_left_cancel ((h2 i).2.1.eq (e ▸ (h2 j).2.1))))
  refine (eq_of_le_of_card_le (le_iff_count.2 fun u => ?_) ?_).symm
  · by_cases hu : u ∈ (∑ i, {io (l + -e1 i)} : Multiset L.E)
    · obtain ⟨i, rfl⟩ : ∃ i, u = io (l + -e1 i) := by simpa using hu
      refine (count_sum_singleton_le_one i2 _).trans ?_
      rw [(h2 i).1, (h2 i).2.2]
      exact count_pos.2 (by simp only [Multiset.mem_sum, mem_singleton]; exact ⟨i, Finset.mem_univ _, by simp [e1]⟩)
    · rw [count_eq_zero.2 hu]; exact Nat.zero_le _
  · have a := ind (p := fun u => io l ∈ L.m L.x {u}) (C := fun v => card v ≤ count (io l) (L.m L.x v)) (by simp)
      (fun a b ha hb => by simp only [_root_.map_add, card_add, count_add]; omega) (fun u hu => count_pos.2 hu) (L.m L.y {io l})
      fun u hu => count_pos.1 ((count_pos.2 hu).trans_le (L.T _ _))
    rw [L.lc, h0.2.2, _root_.map_sum, count_sum'] at a
    refine a.trans ((Finset.sum_le_sum (g := fun _ => 1) fun i _ => (L.T _ _).trans (by rw [h0.2.2]; exact count_sum_singleton_le_one i1 _)).trans ?_)
    simp [card_sum]
theorem exists_highest_weight_labelling {n : ℕ} (L : Lat n) : ∃ io : WeightLattice n → L.E, ∀ᶠ l in BasedRingRigidity.deep n, Top (L.Φ {io l}) l ∧ L.m L.x {io l} = ∑ i, {io (l + e1 i)} ∧ L.m L.y {io l} = ∑ i, {io (l + -e1 i)} := by
  obtain ⟨io, h⟩ := tha n L
  have h' := h.y
  rw [Lat.IsLatticeIndexing, deep_eq] at h
  exact ⟨io, (h.and h').mono fun l h => ⟨h.1.2.1, h.1.2.2, h.2⟩⟩
theorem basedRingLatticeTheorem_holds : BasedRingLatticeTheorem₂ := by
  intro n B Φ g
  let ι : Multiset B.E →+ B.A := lf B.b
  let κ : Multiset (WeightLattice n) →+ WeightLaurentPolynomials n := lf tm
  have ι1 (v u) : B.b.repr (ι v) u = count u v := ind (p := fun _ => True) (C := fun v => B.b.repr (ι v) u = count u v) (by simp)
    (fun a b ha hb => by simp [ha, hb]) (fun t _ => by simp [ι, Finsupp.single_apply, count_singleton, eq_comm]) v fun _ _ => trivial
  have κ1 (v u) : (κ v).coeff u = count u v := ind (p := fun _ => True) (C := fun v => (κ v).coeff u = count u v) (by simp)
    (fun a b ha hb => by simp [ha, hb]) (fun t _ => by simp [κ, tm, Finsupp.single_apply, count_singleton, eq_comm]) v fun _ _ => trivial
  have ι2 {a b} (h : ι a = ι b) : a = b := Multiset.ext.2 fun u => by have := ι1 a u; rw [h, ι1] at this; exact_mod_cast this.symm
  have κ2 {a b} (h : κ a = κ b) : a = b := Multiset.ext.2 fun u => by have := κ1 a u; rw [h, κ1] at this; exact_mod_cast this.symm
  have ex {α : Type} (f : α →₀ ℤ) (hf : ∀ u, 0 ≤ f u) : ∃ v : Multiset α, ∀ u, (count u v : ℤ) = f u := by
    obtain ⟨v, hv⟩ := exists_multiset_count_eq (fun u => (f u).toNat) (f.support.finite_toSet.subset fun u hu => by
      simp only [Function.mem_support] at hu; simp only [Finset.mem_coe, Finsupp.mem_support_iff]; omega)
    exact ⟨v, fun u => by rw [hv, Int.toNat_of_nonneg (hf u)]⟩
  choose M hM using fun s t => ex _ (B.pos s t)
  choose P hP using fun s => ex _ (g.2.2.1 s)
  have κ3 (a b) : κ (cv a b) = κ a * κ b := multiset_biadditive_ext (F := fun a b => κ (cv a b)) (G := fun a b => κ a * κ b) a b (by simp) (by simp)
    (fun a b c h1 h2 => by simp [h1, h2, add_mul]) (fun a b c h1 h2 => by simp [h1, h2, mul_add]) fun s _ t _ => by simp [κ, monomial_add_weight]
  let m : Multiset B.E →+ Multiset B.E →+ Multiset B.E := lf fun s => lf (M s)
  have ιs (u) : ι {u} = B.b u := multisetLift_singleton _ _
  have κs (u) : κ {u} = tm u := multisetLift_singleton _ _
  have ι3 (a b) : ι (m a b) = ι a * ι b := multiset_biadditive_ext (F := fun a b => ι (m a b)) (G := fun a b => ι a * ι b) a b (by simp) (by simp)
    (fun a b c h1 h2 => by simp [h1, h2, add_mul]) (fun a b c h1 h2 => by simp [h1, h2, mul_add]) fun s _ t _ =>
      B.b.repr.injective (Finsupp.ext fun u => by rw [ι1, ιs, ιs, ← hM]; simp [m])
  have κ4 (v) : κ (lf P v) = Φ (ι v) := ext1 (F := κ.comp (lf P)) (G := Φ.toAddMonoidHom.comp ι) v fun s _ => by
    show κ (lf P {s}) = Φ (ι {s})
    ext u
    rw [κ1, multisetLift_singleton, ιs, ← hP]; convert rfl
  clear_value m
  have fr (a : B.A) (u v) : B.b.repr (B.s a * B.b u) v = B.b.repr (a * B.b v) u := by
    rw [← B.trace_mul_star_basis_eq_repr, ← B.trace_mul_star_basis_eq_repr, ← B.ε_s]; simp only [_root_.map_mul, B.s_s]; congr 1; ring
  have dn (v) : 0 ≤ B.d (ι v) := ind (p := fun _ => True) (C := fun v => 0 ≤ B.d (ι v)) (by simp)
    (fun a b ha hb => by simp only [_root_.map_add]; omega) (fun t _ => ιs t ▸ (B.dp t).le) v fun _ _ => trivial
  have dc (s u v) : B.b.repr (B.b s * B.b u) v * B.d (B.b v) ≤ B.d (B.b s) * B.d (B.b u) := by
    obtain ⟨w, hw⟩ := Multiset.le_iff_exists_add.1 (le_count_iff_replicate_le.1 (le_refl (count v (m {s} {u}))))
    have e := congrArg (fun a => B.d (ι a)) hw
    have := dn w
    simp only [ι3, ← nsmul_singleton, _root_.map_add, _root_.map_nsmul, ιs, _root_.map_mul, nsmul_eq_mul, map_natCast, Int.cast_id, ← ι1] at e
    omega
  obtain ⟨x, hx⟩ := B.hx
  obtain ⟨y, hy⟩ := B.du x
  have px : Φ B.x = ∑ i, tm (Pi.single i 1) := by
    rw [g.1, es, Multiset.esymm, powersetCard_one, Multiset.map_map, Multiset.map_map]
    simp only [Function.comp_def, prod_singleton]; rfl
  have sy (e s) : count s (m {y} {e}) = count e (m {x} {s}) := by
    have := fr (B.b x) e s
    rw [hy, ← ιs, ← ιs, ← ιs, ← ιs, ← ι3, ← ι3, ι1, ι1] at this
    exact_mod_cast this
  have bd (s u v) : count v (m {s} {u}) ≤ (B.d (B.b s)).toNat := by
    obtain ⟨t, ht⟩ := B.du s
    have h1 := dc s u v
    have h2 := dc t v u
    rw [← ht, fr, B.ds] at h2
    have h3 := ι1 (m {s} {u}) v
    rw [ι3, ιs, ιs] at h3
    have : B.b.repr (B.b s * B.b u) v ≤ B.d (B.b s) := le_of_mul_le_mul_right (by linarith) (add_pos (B.dp u) (B.dp v))
    omega
  have f1 : lf P {x} = pw n 1 := κ2 (by rw [κ4, ιs, ← hx, px, pw, _root_.map_sum]; simp only [κs])
  have f2 : lf P {y} = pw n (-1) := κ2 (by rw [κ4, ιs, ← hy, ← hx, g.2.1, px, pw, _root_.map_sum, _root_.map_sum]; simp only [κs, bar_monomial₂, Pi.single_neg])
  have f3 (a) : m a {B.o} = a := ι2 (by rw [ι3, ιs, B.one, mul_one])
  have f4 (a b c) : m a (m b c) = m b (m a c) := ι2 (by rw [ι3, ι3, ι3, ι3, mul_left_comm])
  have f5 (a b) : lf P (m a b) = cv (lf P a) (lf P b) := κ2 (by rw [κ3, κ4, κ4, κ4, ι3, _root_.map_mul])
  have f6 : lf P {B.o} = {0} := κ2 (by rw [κ4, ιs, B.one, κs, _root_.map_one, monomial_zero_weight])
  have f7 (s) : lf P {s} ≠ 0 := fun h => g.ne s (by rw [← ιs, ← κ4, h, _root_.map_zero])
  obtain ⟨io, h⟩ : ∃ io : WeightLattice n → B.E, ∀ᶠ l in BasedRingRigidity.deep n, Top (lf P {io l}) l ∧ m {x} {io l} = ∑ i, {io (l + e1 i)} ∧ m {y} {io l} = ∑ i, {io (l + -e1 i)} :=
    exists_highest_weight_labelling ⟨⟨B.E, m, B.o, lf P, f3, f4, f5, f6, f7, fun s => ⟨_, bd s⟩⟩, {x}, {y}, f1, f2, fun e s => (sy e s).le, fun s => Or.inl fun e => sy e s⟩
  refine ⟨io, h.mono fun l h => ?_⟩
  have q := congrArg ι h.2.1
  have r := congrArg ι h.2.2
  simp only [ι3, _root_.map_sum, ιs, ← sub_eq_add_neg] at q r
  have e := κ1 (lf P {io l})
  rw [κ4, ιs] at e
  rw [hx, hy]
  refine ⟨by rw [e, h.1.1]; rfl, fun ν hν => h.1.2 ν (count_ne_zero.1 ?_), q, r⟩
  rw [e] at hν; exact_mod_cast hν
end UnramifiedPlaces.BasedRingRigidity.A
