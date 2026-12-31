import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Summands.Summand
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.ThetaCoefficients.FiniteSubalgebra
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.MultiplicityDefs
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Complexes.FramePolydisc
noncomputable section
open scoped Classical ArtinAllFields.EF.RankInduction₂.Fr
namespace ArtinAllFields.EF.RankInduction₂.Purity₃.HeckePoints₂
open IsLocalRing Polynomial Gal
open Pat (OO)
open Summands₂ (Mon)
variable {p n a c : ℕ} [Fact p.Prime] {E : ArtinSoluble.ImagQuad p} {F : Fld E} {S : F.Lev} {k Λ Λ' : Type} [Field k] [CommRing Λ] [CommRing Λ'] {Q Q' : k[X]}

def rv (n : ℕ) (Q : k[X]) : k[X] := (Q.comp (X - 1)).reflect (n + 1)

theorem reversedPoly_injective (h : rv n Q = rv n Q') : Q = Q' := by
  have := congrArg (fun P : k[X] => (reflect (n + 1) P).comp (X + 1)) h
  simp only [rv, reflect_reflect] at this
  rwa [comp_assoc, comp_assoc, show (X - 1 : k[X]).comp (X + 1) = X by rw [sub_comp, X_comp, one_comp]; exact add_sub_cancel_right (X : k[X]) 1, comp_X, comp_X] at this
theorem mon_iff [Nontrivial Λ] {Q : Λ[X]} : Mon n Q ↔ Q.IsMonicOfDegree (n + 1) := by rw [isMonicOfDegree_iff]; exact ⟨fun h => ⟨h.1, h.2⟩, fun h => ⟨h.1, h.2⟩⟩
theorem mon_comp (m : Mon n Q) : Mon n (Q.comp (X - 1)) := mon_iff.2 (by simpa using (mon_iff.1 m).comp one_ne_zero (isMonicOfDegree_X_sub_one (1 : k)))
theorem mon_prod [Nontrivial Λ] (x : Fin (n + 1) → Λ) : Mon n (∏ i, (X - C (x i))) := mon_iff.2 ⟨by simp [natDegree_finsetProd_X_sub_C_eq_card], monic_prod_X_sub_C ..⟩

theorem reversedPoly_ext_of_monic (m : Mon n Q) (m' : Mon n Q') (h : ∀ i : Fin (n + 1), (rv n Q).coeff (i + 1) = (rv n Q').coeff (i + 1)) : Q = Q' := reversedPoly_injective (n := n) <| ext fun i => by
  by_cases l : n < revAt (n + 1) i
  · rw [rv, rv, coeff_reflect, coeff_reflect, (mon_comp m).coeff l, (mon_comp m').coeff l]
  change ¬ n < ite _ _ _ at l
  obtain ⟨j, lt, rfl⟩ : ∃ j < n + 1, i = j + 1 := ⟨i - 1, by split_ifs at l <;> omega⟩
  exact h ⟨j, lt⟩

theorem vieta (x : Fin (n + 1) → k) (i : Fin (n + 1)) : Sh.esym x i = (-1) ^ (i.1 + 1) * (rv n (∏ i, (X - C (x i - 1)))).coeff (i + 1) := by
  have : (∏ i, (X - C (x i - 1))).comp (X - 1) = ∏ i, (X + C (-x i)) := by rw [prod_comp]; simp [← sub_eq_add_neg]
  rw [rv, this, coeff_reflect, revAt_le i.2, Finset.prod_X_add_C_coeff _ _ (by simp; omega), Finset.card_fin, Nat.sub_sub_self i.2, Finset.mul_sum]
  exact Finset.sum_congr rfl fun s m => by rw [← (Finset.mem_powersetCard.1 m).2.trans (Nat.succ_eq_add_one _), ← Finset.prod_neg]; simp

theorem exists_monic_reversedPoly_coeff_eq {e : ℕ → k} (one : e 0 = 1) (deg : ∀ i, n + 1 < i → e i = 0) : ∃ Q, Mon n Q ∧ ∀ i, (rv n Q).coeff i = e i := by
  obtain ⟨P, h⟩ : ∃ P : k[X], ∀ i, P.coeff i = e i := ⟨(PowerSeries.mk e).trunc (n + 2), fun i => by rw [PowerSeries.coeff_trunc, PowerSeries.coeff_mk]; grind⟩
  have m : Mon n (P.reflect (n + 1)) := ⟨natDegree_le_iff_coeff_eq_zero.2 fun i l => by rw [coeff_reflect, revAt_eq_self_of_lt l, h, deg i l], by simp [h, one]⟩
  exact ⟨(P.reflect (n + 1)).comp (X + 1), mon_iff.2 (by simpa using (mon_iff.1 m).comp one_ne_zero (isMonicOfDegree_X_add_one (1 : k))), by simp [rv, comp_assoc, h]⟩

theorem exists_factors (C : Cut n) {e e' : ℕ → k} (one : e 0 = 1 ∧ e' 0 = 1) (deg : ∀ i, (C.k + 1 < i → e i = 0) ∧ (C.k' + 1 < i → e' i = 0))
    (mul : ∀ j, (rv n Q).coeff j = ∑ i ∈ .range (j + 1), e i * e' (j - i)) :
    ∃ A B, Mon C.k A ∧ Mon C.k' B ∧ Q = A * B ∧ ∀ i, (rv C.k A).coeff i = e i ∧ (rv C.k' B).coeff i = e' i := by
  obtain ⟨A, a, ha⟩ := exists_monic_reversedPoly_coeff_eq one.1 fun i => (deg i).1
  obtain ⟨B, b, hb⟩ := exists_monic_reversedPoly_coeff_eq one.2 fun i => (deg i).2
  refine ⟨A, B, a, b, reversedPoly_injective (n := n) (ext fun j => ?_), fun i => ⟨ha i, hb i⟩⟩
  rw [mul, rv, mul_comp, show n + 1 = C.k + 1 + (C.k' + 1) by have := C.sum; omega, reflect_mul _ _ (mon_comp a).le (mon_comp b).le, coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [← ha, ← hb, rv]

theorem prod_cut (C : Cut n) (f : Fin (n + 1) → Λ) : ∏ i, f i = (∏ i : Fin (C.k + 1), f (sh C.c i)) * ∏ i : Fin (C.k' + 1), f (sh C.c' i) := by
  have k (a b) (h : a + 1 + (b + 1) = n + 1) : ∏ i, f i = (∏ i : Fin (a + 1), f (sh 0 i)) * ∏ i : Fin (b + 1), f (sh (a + 1) i) := by
    have := Finset.prod_range_add (fun i => f (Fin.ofNat _ i)) (a + 1) (b + 1)
    rw [h] at this
    simpa only [Finset.prod_range, sh, zero_add, Fin.ofNat_val_eq_self] using this
  obtain ⟨a, b, _ | _, h⟩ := C
  exacts [(k b a (by omega)).trans (mul_comm ..), k a b (by omega)]

def part (P : Dat F n k) (c a : ℕ) (w : Bool) (Q : TamePrime F → k[X]) : Dat F a k :=
  ⟨⟨bif w then P.w else 0, fun v g i => P.δ v g (sh c i)⟩, fun v i => (poly (P.η v) %ₘ Q v).coeff i, fun v i => (Q v).coeff i⟩

variable {P : Dat F n k} {w : Bool} {A B : TamePrime F → k[X]} {y : Sh.Datum (n + 1) Λ S} {ψ : Λ →+* k}

theorem part_Q {v} (m : Mon a (A v)) : (part P c a w A).Q v = A v := m.eq_poly

theorem part_eqn {C : Cut n} (a : ∀ v, Mon C.k (A v)) (b : ∀ v, Mon C.k' (B v)) (m : ∀ v, P.Q v = A v * B v) {r} (h : C.Eqn P (part P C.c _ true A) (part P C.c' _ false B) r) : r = 0 := by
  cases h <;> (try simp only [part_Q (a _), part_Q (b _)]) <;> simp [part, m]

theorem map_rev (P : Dat F n Λ) (ψ : Λ →+* k) (v i) : ψ (P.rev v i) = (rv n ((P.map ψ).Q v)).coeff i := Fr.map_rev ψ (P' := P.map ψ) (fun _ => rfl) i

variable (y ψ P) in
structure Agree : Prop where
  δ : ∀ (v : WildPrime F) (g : Dec v.1) i, ψ (y.δ i (S.loc v.1.place g.1)) = P.δ v g i
  η : ∀ v i, ψ (y.η v i) = P.η ⟨v.1.1, v.2⟩ i
  s : ∀ v i, ψ (y.s v i) = (-1) ^ (i.1 + 1) * (rv n (P.Q ⟨v.1.1, v.2⟩)).coeff (i + 1)

theorem agree_same {z : Sh.Datum (n + 1) Λ' S} {φ : Λ' →+* Λ} (h : y.Same (z.map φ)) : Agree P y ψ ↔ Agree P z (ψ.comp φ) := by
  have e (v : WildPrime F) (g i) : (y.δ i (S.loc v.1.place g)).1 = φ (z.δ i (S.loc v.1.place g)) := by
    have : S.part {v | Wild v.1} (S.loc v.1.place g) = S.loc v.1.place g := S.ext_proj fun u => by
      rw [S.proj_part, S.loc_place]; split_ifs with m
      · rfl
      · rw [S.proj_incl_of_ne]; have := v.2; simp only [Set.mem_setOf_eq] at m; grind
    rw [← this, h.δ]; rfl
  have η (v i) : y.η v i = φ (z.η v i) := congrFun₂ h.η v i
  have s (v i) : y.s v i = φ (z.s v i) := congrFun₂ h.s v i
  constructor <;> exact fun h => ⟨by simpa only [e, RingHom.comp_apply] using h.1, by simpa only [η, RingHom.comp_apply] using h.2, by simpa only [s, RingHom.comp_apply] using h.3⟩

theorem map_s (nb : y.Numbered) (v i) : ψ (y.s v i) = Sh.esym (fun i => ψ (y.δ i v.φ)) i := by simp only [nb.s, Sh.esym, map_sum, map_prod]

theorem Agree.roots (h : Agree P y ψ) (nb : y.Numbered) (v : Sh.Tame S) : P.Q ⟨v.1.1, v.2⟩ = ∏ i, (X - C (ψ (y.δ i v.φ) - 1)) :=
  reversedPoly_ext_of_monic (Summands₂.mon_Q ..) (mon_prod _) fun i => mul_left_cancel₀ (a := (-1) ^ (i.1 + 1)) (by simp) (by rw [← h.s, ← vieta, map_s nb])

theorem numbered_of {f : Λ →+* Λ'} (inj : Function.Injective f) (h : (y.map f).Numbered) : y.Numbered :=
  ⟨fun v => funext fun i => inj (by simpa [Sh.Datum.map, Sh.esym] using congrFun (h.s v) i), fun v i => inj (by simpa [Sh.Datum.map, Sh.Datum.poly, eval_finsetSum] using h.τ v i)⟩

theorem Agree.part [IsDomain Λ] (h : Agree P y ψ) (nb : y.Numbered) (inj : ∀ v : Sh.Tame S, Function.Injective fun i => (y.δ i v.φ).1 - 1) (le : c + a ≤ n)
    {z : Sh.Datum (a + 1) Λ S} (nz : z.Numbered) (e : ∀ i, z.δ i = y.δ (sh c i))
    (hA : ∀ v : Sh.Tame S, A ⟨v.1.1, v.2⟩ = ∏ i : Fin (a + 1), (X - C (ψ (y.δ (sh c i) v.φ) - 1))) : Agree (part P c a w A) z ψ where
  δ v g i := by rw [e]; exact h.δ ..
  s v i := by rw [part_Q (by rw [hA]; exact mon_prod _), hA, ← vieta, map_s nz]; simp only [e]
  η v i := by
    let x (i : Fin (a + 1)) := (y.δ (sh c i) v.φ).1 - 1
    have ix : x.Injective := (inj v).comp fun i j h => by
      have := congrArg Fin.val h
      rw [sh, sh, Fin.val_ofNat, Fin.val_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this; omega
    have m := mon_prod x
    have : poly (z.η v) = poly (y.η v) %ₘ ∏ i, (X - C (x i)) := eq_of_natDegree_lt_card_of_eval_eq _ _ ix (fun i => by
      have := nz.τ v i
      rw [e, nb.τ, add_right_inj] at this
      exact this.symm.trans (eval₂_modByMonic_eq_self_of_root (f := .id Λ) (by rw [eval₂_finsetProd]; exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [x]))).symm) (by
      rw [Fintype.card_fin, Nat.lt_succ_iff, max_le_iff, natDegree_le_iff_coeff_eq_zero, natDegree_le_iff_coeff_eq_zero]
      exact ⟨fun _ => Summands₂.coeff_poly_of_lt _, m.coeff_mod _⟩)
    rw [← Summands₂.coeff_poly (z.η v), this, ← coeff_map, map_modByMonic _ m.monic, Summands₂.map_poly, show ψ ∘ y.η v = _ from funext (h.η v)]
    simp [HeckePoints₂.part, hA, Polynomial.map_prod, x]

variable {W : Type} [CommRing W] [IsScal p W] (𝔣 : Frame W n S) {g : 𝕋 (OO W) F n →+* k}

theorem agree_frame (ker : rel₀ _ n S ≤ RingHom.ker g) : Agree ((uT _ F n).map g) 𝔣.y ((g.comp 𝔣.ι).comp (Fr.const _)) :=
  ⟨fun v x i => (RingHom.sub_mem_ker_iff g).1 (ker (𝔣.δ v x i)), fun v i => congrArg g (𝔣.η v i),
    fun v i => (congrArg g (𝔣.s v i)).trans (by rw [g.map_mul, g.map_pow, g.map_neg, g.map_one, map_rev])⟩

theorem a_mem (B : Subring (𝕋 (OO W) F n)) (v : Sh.Tame S) (h : ∀ i, 𝔣.ι (Fr.const _ (𝔣.y.s v i)) ∈ B) (i) : Ser.X (OO W) (.a ⟨v.1.1, v.2⟩ i) ∈ B := by
  refine ThetaCoefficients.a_mem B (P := uT _ _ n) (v := ⟨v.1.1, v.2⟩) (fun k => ?_) i
  have : (-1) ^ (k.1 + 1) * (uT _ _ n).rev _ (k + 1) ∈ B := Set.mem_of_eq_of_mem (s := (B : Set _)) (𝔣.s v k).symm (h _)
  rcases neg_one_pow_eq_or (𝕋 (OO W) F n) (k.1 + 1) with e | e <;> simpa [e] using this

theorem mem_range {O σ τ : Type} [CommRing O] [ArtinSoluble.CA.IsCNL O] {f : σ → τ} {r i} (h : Ser.ev O (fun k => Ser.X O (f k)) r = Ser.X O i) : ∃ k, f k = i := by
  by_contra! n
  obtain ⟨π, hπ⟩ := AnalyticLocalRing.ex (O := O) (fun j => if j = i then 0 else Ser.X O j) fun i => by split_ifs; exacts [zero_mem _, Ser.X_mem _]
  have := Ser.hom_ext (π.comp (Ser.ev O fun k => Ser.X O (f k))) (Ser.ev O fun k => Ser.X O (f k)) (by simp [Ser.ev_X fun k => Ser.X_mem (O := O) (f k), hπ, n])
  simpa [h, hπ, SerAux.res_X] using congr((SerAux.res O {i} ($this r)).coeff (.single ⟨i, Finset.mem_singleton_self i⟩ 1))

theorem exists_var (v : Sh.Tame S) (i) : ∃ j, 𝔣.var j = .a ⟨v.1.1, v.2⟩ i := by
  obtain ⟨r, h⟩ := a_mem 𝔣 𝔣.ι.range v (fun _ => ⟨_, rfl⟩) i
  obtain ⟨e, k⟩ := Fr.frame_equiv 𝔣
  exact mem_range ((k r).symm.trans h)

theorem exists_sub (ι : Λ →+* Λ') {I : Ideal Λ'} (inj : I.comap ι = ⊥) (A : Subring Λ) : ∃ B : Subring Λ', ∀ {a r}, ι a - r ∈ I → (r ∈ B ↔ a ∈ A) :=
  ⟨(A.map ((Ideal.Quotient.mk I).comp ι)).comap (Ideal.Quotient.mk I), fun {a r} h => by
    rw [Subring.mem_comap, ← Ideal.Quotient.eq.2 h]
    exact ((RingHom.injective_iff_ker_eq_bot ((Ideal.Quotient.mk I).comp ι)).2 (by rwa [← RingHom.comap_ker, Ideal.mk_ker])).mem_set_image⟩

theorem frame_var (ker : rel₀ _ n S ≤ RingHom.ker g) (f : OO 𝔣.Λ →+* k) (h : Agree ((uT _ F n).map g) 𝔣.y (f.comp (Fr.const _)))
    (hw : f (Fr.const _ (.X 𝔣.w)) = g (uT _ F n).w) (j) : f (Fr.const _ (.X j)) = g (𝔣.ι (Fr.const _ (.X j))) := by
  obtain ⟨B, b⟩ := exists_sub 𝔣.ι 𝔣.inj (f.eqLocus (g.comp 𝔣.ι))
  have b' {a r} (e : 𝔣.ι a = r) := @b a r (by rw [e, sub_self]; exact zero_mem _)
  have h' := agree_frame 𝔣 ker
  refine (b' (𝔣.ι_X j)).1 ?_
  rcases e : 𝔣.var j with (_ | ⟨v, x, i⟩) | ⟨v, i⟩ | ⟨v, i⟩
  · have := (𝔣.ι_X 𝔣.w).trans (congrArg _ 𝔣.var_w)
    exact (b' this).2 (hw.trans (congrArg g this).symm)
  · exact (add_mem_cancel_left B.one_mem).1 ((b (𝔣.δ v x i)).2 ((h.δ v x i).trans (h'.δ v x i).symm))
  · by_cases m : v.1 ∈ S.primes
    · exact (b' (𝔣.η ⟨⟨v.1, m⟩, v.2⟩ i)).2 ((h.η _ i).trans (h'.η _ i).symm)
    refine (b ?_).2 (zero_mem _)
    rw [𝔣.ι.map_zero, zero_sub, neg_mem_iff]
    simp only [rel₀, Ser.cut, Submodule.mem_iInf]
    exact fun _ _ _ _ _ _ h => congrFun (h.2 v m) i
  · exact a_mem 𝔣 B ⟨⟨v.1, 𝔣.mem j v i e⟩, v.2⟩ (fun i => (b' rfl).2 ((h.s _ i).trans (h'.s _ i).symm)) i

end ArtinAllFields.EF.RankInduction₂.Purity₃.HeckePoints₂
