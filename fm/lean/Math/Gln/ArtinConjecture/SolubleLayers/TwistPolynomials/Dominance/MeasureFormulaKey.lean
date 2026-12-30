import Gln.ArtinConjecture.SolubleLayers.TwistPolynomials.Basic
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Kurihara.Main
noncomputable section
namespace ArtinSoluble.G.CharacterDominance
open Iwasawa Expansion System PowerSeries
variable {p : ℕ} [Fact p.Prime] {K : LimitField p} {A O B R ι : Type} [CommRing A] [PComplete p A] [CommRing O] [CommRing B] [CommRing R]
  [Fintype ι] [DecidableEq ι]

def tends (j : R →+* O) (F : R →+* B⟦X⟧) : Subring (O × B) where
  carrier := {x | ∃ N M y, F M ∈ nonZeroDivisors _ ∧ j N = j M * x.1 ∧ F N = F M * y ∧ constantCoeff y = x.2}
  zero_mem' := ⟨0, 1, 0, by simp⟩
  one_mem' := ⟨1, 1, 1, by simp⟩
  neg_mem' := fun ⟨N, M, y, a, b, c, d⟩ => ⟨-N, M, -y, a, by simp [b, c, d]⟩
  add_mem' := fun ⟨N, M, y, a, b, c, d⟩ ⟨N', M', y', a', b', c', d'⟩ => ⟨N * M' + N' * M, M * M', y + y', by rw [map_mul]; exact mul_mem a a',
    by simp [b, b']; ring, by simp [c, c']; ring, by simp [d, d']⟩
  mul_mem' := fun ⟨N, M, y, a, b, c, d⟩ ⟨N', M', y', a', b', c', d'⟩ => ⟨N * N', M * M', y * y', by rw [map_mul]; exact mul_mem a a',
    by simp [b, b']; ring, by simp [c, c']; ring, by simp [d, d']⟩

theorem spec_of_tends {σ : Type} {j : R →+* O} {F : R →+* B⟦X⟧} (i : O →+* B) (k : ∀ r, i (j r) = 0 → F r = 0) {x : σ → O} {y : σ → B}
    (h : ∀ s, (x s, y s) ∈ tends j F) : Spec (fun s => i (x s)) y := by
  refine Spec.of_hom (i.comp ((RingHom.fst O B).comp (tends j F).subtype)) ((RingHom.snd O B).comp (tends j F).subtype) ?_ fun s => ⟨_, h s⟩
  rintro ⟨z, N, M, y, a, b, c, d⟩ (e : i z.1 = 0)
  refine d.symm.trans ?_
  rw [a.1 y (c.symm.trans (k N (by rw [b, map_mul, e, mul_zero]))), map_zero]

def num (Z : Finset ι) (c : Finset ι → R) (X Y : ι → R) (J : Finset ι) : R := ∑ I with I \ Z = J, c I * ∏ i ∈ Z, if i ∈ I then X i else Y i

theorem map_num (g : R →+* B) (Z c) (X Y : ι → R) (J) : g (num Z c X Y J) = num Z (fun I => g (c I)) (fun i => g (X i)) (fun i => g (Y i)) J := by
  simp only [num, map_sum, map_mul, map_prod, apply_ite g]

theorem form_num (Z : Finset ι) (c : Finset ι → R) (X Y : ι → R) :
    form c X Y = form (fun J : Finset {i // i ∉ Z} => num Z c X Y (J.image Subtype.val)) (fun i => X i) fun i => Y i := by
  rw [form, ← Finset.sum_fiberwise _ (Finset.subtype (· ∉ Z))]
  refine Finset.sum_congr rfl fun J _ => ?_
  simp only [num, Finset.sum_mul]
  refine (Finset.sum_congr (Finset.filter_congr fun I _ => ?_) fun I hI => ?_).symm
  · rw [← (Finset.image_injective Subtype.val_injective).eq_iff (b := J), show (I.subtype (· ∉ Z)).image Subtype.val = I \ Z by ext; simp]
  · obtain rfl := (Finset.mem_filter.1 hI).2
    rw [mono_eq_prod X, ← Z.prod_mul_prod_compl, Finset.prod_subtype Zᶜ (F := inferInstance) fun _ => Finset.mem_compl]
    simp only [mono_eq_prod, Finset.mem_subtype, mul_assoc]

theorem num_shift {Z J : Finset ι} (d : Disjoint J Z) (a : Finset ι → R) {t : ι → R} (ht : ∀ i ∉ Z, t i = 0) : num Z a t 1 J = shift a t J := by
  have k : ∀ I ⊆ Z, Z ∩ (J ∪ I) = I := fun I h => by have := Finset.disjoint_left.1 d; grind
  rw [shift, ← Finset.sum_subset (Finset.powerset_mono.2 (Finset.subset_compl_iff_disjoint_left.2 d))]
  · refine (Finset.sum_nbij' (J ∪ ·) (Z ∩ ·) (fun I h => ?_) (by simp) (fun I h => k I (by simpa using h)) (fun I h => ?_) fun I h => ?_).symm
    · have := Finset.disjoint_left.1 d; simp at h ⊢; grind
    · simp at h; grind
    · simp only [Pi.one_apply, Finset.prod_ite_mem, k I (by simpa using h)]
  · intro I _ h
    obtain ⟨i, hi, n⟩ := Finset.not_subset.1 (mt Finset.mem_powerset.2 h)
    rw [Finset.prod_eq_zero hi (ht i n), mul_zero]

theorem key {θ : System K.toSubgroup A} {S S' : Set (Place p)} {Q : ι → Marked p} {Z : Finset ι} (k : S ⊆ S') (k' : S' ⊆ S ∪ ⋃ i, (Q i).w.prime K)
    {f : Iwasawa A (Cl K.toSubgroup S) →+* O} {g : Iwasawa A (Cl K.toSubgroup S') →+* O} {a b : Finset ι → O} {u u' : O} (i : O →+* B) (hu : IsUnit (i u)) (b1 : b ∅ = 1)
    (tf : θ.Through S Q f) (tg : θ.Through S' (fun i : {i // i ∉ Z} => Q i) g) (kf : θ.IsKurihara S Q f fun J => u * a J)
    (kg : θ.IsKurihara S' (fun i : {i // i ∉ Z} => Q i) g fun J => u' * b (J.image Subtype.val)) (un : ∀ r, IsUnit (f (lower K A k r)) → IsUnit (g r))
    (F : Iwasawa A (Cl K.toSubgroup S') →+* B⟦X⟧) (F0 : ∀ r, constantCoeff (F r) = i (f (lower K A k r)))
    (FA : ∀ a, F (algebraMap A _ a) = C (i (f (algebraMap A _ a)))) {t : ι → B} (ht : ∀ z ∉ Z, t z = 0)
    (arc : ∀ z ∈ Z, ∃ E x : B⟦X⟧, E ∈ nonZeroDivisors _ ∧ F (of A (cl K S' (Q z).φ)) = C (i (f (of A (cl K S (Q z).φ)))) * (1 - E) ∧
      F (of A (cl K S' (Q z).τ) - 1) = E * x ∧ constantCoeff x = t z) (den : IsUnit (ev (fun J => i (a J)) t)) {J} (d : Disjoint J Z) :
    (b J, slope (fun J => i (a J)) t J) ∈ tends g F := by
  obtain ⟨T, hT, sT, qT, ue, fr⟩ := tf.exists_free
  have sT' : S' ⊆ T := k'.trans (Set.union_subset sT (Set.iUnion_subset fun i => prime_subset hT.stable (qT i)))
  obtain ⟨s, c, us, eq, fc⟩ := isKurihara_iff.1 kf T sT hT qT
  let n := fun J => lower K A sT' (num Z c (fun i => of A (cl K T (Q i).τ) - 1) (fun i => θ.euler T (Q i).w (Q i).φ) J)
  let m := fun J : Finset ι => ∏ i ∈ J, θ.cofactor S' (Q i)
  have um : ∀ J, IsUnit (f (lower K A k (m J))) := fun J => by simp only [m, map_prod, lower_cofactor]; exact IsUnit.prod_iff.2 fun i _ => tf.simple i
  have us' : IsUnit (g (lower K A sT' s)) := un _ (by simpa using us)
  obtain ⟨v, hv⟩ : ∃ v, ∀ J, Disjoint J Z → g (n J) = v * g (m J) * b J := by
    choose e he using fun J => (us'.mul (un _ (um J))).dvd (a := g (n J))
    have ex : θ.Expands (fun i : {i // i ∉ Z} => Q i) g sT' (θ.meas T) fun J => e (J.image Subtype.val) :=
      ⟨s, _, us', eq.trans (form_num Z _ _ _), fun J => (he _).trans (by simp [m, Finset.prod_image Subtype.val_injective.injOn, mul_assoc])⟩
    have := ex.unique (isKurihara_iff.1 kg T sT' hT fun i => qT i) tg hT fun x => by
      obtain ⟨π, h1, h2⟩ := fr (x.map Subtype.val Subtype.val)
      refine ⟨π, by cases x <;> exact h1, fun y ne => ?_⟩
      have := h2 (y.map Subtype.val Subtype.val) ((Subtype.val_injective.sumMap Subtype.val_injective).ne ne)
      cases y <;> exact this
    generalize g (θ.eul _ _) = E at this
    refine ⟨g (lower K A sT' s) * E * u', fun J d => ?_⟩
    have h := congrFun this (J.subtype _)
    rw [show (J.subtype (· ∉ Z)).image Subtype.val = J by ext; simpa using fun h => Finset.disjoint_left.1 d h] at h
    rw [he, h]; ring
  choose! E x nz Fφ Fτ x0 using arc
  let cf := fun z => i (f (θ.cofactor S (Q z)))
  have : ∀ z ∈ Z, ∃ y, F (θ.euler S' (Q z).w (Q z).φ) = E z * y ∧ constantCoeff y = cf z := by
    intro z hz
    have r : (i.comp f) (θ.euler S (Q z).w (Q z).φ) = 0 := by simp [tf.root z]
    have co : cf z = _ := θ.apply_cofactor (i.comp f) (Q z)
    rw [apply_euler] at r
    obtain ⟨H, e⟩ := Polynomial.dvd_iff_isRoot.2 r
    refine ⟨-C (i (f (of A (cl K S (Q z).φ)))) * H.eval₂ C (F (of A (cl K S' (Q z).φ))), ?_, ?_⟩
    · rw [apply_euler, show F.comp (algebraMap A _) = C.comp ((i.comp f).comp (algebraMap A _)) from RingHom.ext FA, ← Polynomial.map_map, e, Polynomial.eval_map]
      simp [Fφ z hz]; ring
    · rw [co, e, map_mul, Polynomial.hom_eval₂, F0]; simp
  choose! y Fy y0 using this
  let l := num Z (fun I => F (lower K A sT' (c I))) x y
  have Fn : ∀ J, F (n J) = (∏ z ∈ Z, E z) * l J := fun J => by
    simp only [n, l, num, map_sum, map_mul, map_prod, Finset.mul_sum]
    refine Finset.sum_congr rfl fun I _ => ?_
    rw [mul_left_comm, ← Finset.prod_mul_distrib]
    refine congrArg _ (Finset.prod_congr rfl fun z hz => ?_)
    split_ifs
    · rw [← Fτ z hz]; simp
    · rw [← Fy z hz]; simp
  generalize f (θ.eul _ _) = E' at fc ue
  obtain ⟨w, uw, l0⟩ : ∃ w, IsUnit w ∧ ∀ J, Disjoint J Z → constantCoeff (l J) = w * constantCoeff (F (m J)) * shift (fun J => i (a J)) t J := by
    refine ⟨i (f (lower K A sT s) * E') * i u * ∏ z ∈ Z, cf z, (((us.mul ue).map i).mul hu).mul (IsUnit.prod_iff.2 fun z _ => (tf.simple z).map i), fun J d => ?_⟩
    rw [← num_shift d _ ht]
    simp only [l, num, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun I hI => ?_
    obtain rfl := (Finset.mem_filter.1 hI).2
    have e1 : (∏ z ∈ I, cf z) * constantCoeff (∏ z ∈ Z, if z ∈ I then x z else y z) = (∏ z ∈ I \ Z, cf z) * ((∏ z ∈ Z, cf z) * ∏ z ∈ Z, if z ∈ I then t z else 1) := by
      rw [← Finset.prod_sdiff (Finset.inter_subset_right (s₁ := Z) (s₂ := I)), Finset.sdiff_inter_self_right, ← Finset.prod_ite_mem, mul_assoc, map_prod,
        ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
      refine congrArg _ (Finset.prod_congr rfl fun z hz => ?_)
      split_ifs <;> simp [x0 z hz, y0 z hz]
    have e2 : constantCoeff (F (lower K A sT' (c I))) = i (f (lower K A sT s)) * ((∏ z ∈ I, cf z) * (i E' * (i u * i (a I)))) := by
      simpa [F0, cf] using congrArg i (fc I)
    have e3 : constantCoeff (F (m (I \ Z))) = ∏ z ∈ I \ Z, cf z := by simp [m, F0, cf]
    simp only [map_mul, e2, e3, Pi.one_apply]
    linear_combination i (f (lower K A sT s)) * i E' * i u * i (a I) * e1
  have s0 : shift (fun J => i (a J)) t ∅ = ev (fun J => i (a J)) t := by simp [shift, ev]
  have m1 : m ∅ = 1 := Finset.prod_empty
  have uF : IsUnit (constantCoeff (F (m J))) := by rw [F0]; exact (um J).map i
  have l1 := l0 ∅ (by simp)
  rw [s0, m1, map_one, map_one, mul_one] at l1
  have ul : IsUnit (l ∅ * F (m J)) := by rw [isUnit_iff_constantCoeff, map_mul, l1]; exact (uw.mul den).mul uF
  obtain ⟨q, hq⟩ := ul.dvd (a := l J)
  refine ⟨n J, n ∅ * m J, q, ?_, ?_, ?_, ?_⟩
  · rw [map_mul, Fn, mul_assoc]; exact mul_mem (prod_mem nz) ul.mem_nonZeroDivisors
  · rw [map_mul, hv J d, hv ∅ (by simp), b1, m1, map_one]; ring
  · rw [map_mul, Fn, Fn, hq]; ring
  · refine ((Ring.inverse_mul_eq_iff_eq_mul _ _ _ den).2 ((uw.mul uF).mul_left_cancel ?_)).symm
    rw [← l0 J d, hq, map_mul, map_mul, l1]; ring

end ArtinSoluble.G.CharacterDominance
