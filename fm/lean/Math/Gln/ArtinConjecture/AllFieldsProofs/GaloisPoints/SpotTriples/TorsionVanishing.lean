import Gln.ArtinConjecture.AllFieldsProofs.GaloisPoints.SpotTriples.LevelChange
import Gln.ArtinConjecture.AllFields.GaloisPoints.GroupIdentities
import Gln.ArtinConjecture.AllFields.GaloisPoints.LargeLevels
import Gln.ArtinConjecture.AllFields.GaloisPoints.ConeDefs
import Gln.ArtinConjecture.AllFields.BaseChange.Towers.ZetaChangeOfLevel

set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace ArtinAllFieldsProofs.TripleLevelChange
open Matrix ArtinSoluble ArtinSoluble.CA IsLocalRing Module ArtinAllFields ArtinAllFields.Gal ArtinAllFields.Fld
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {n : ℕ}

section
variable {R : Type} [CommRing R] (j : Fin n)

def tail (P : GPt F n R) (g : F.G) : R := ∏ i : Fin (n + 1) with j.1 + 1 < i.1, (P.x g).y i i

theorem minor_eq (x : Mat n R) :
    minor 0 j x = x j.succ j.succ * ∏ i : Fin (n + 1) with j.1 + 1 < i.1, x i i := by
  rw [minor_zero, ← Finset.prod_insert (f := fun i => x i i) (by simp)]
  refine Finset.prod_congr ?_ fun _ _ => rfl
  ext i
  simp [Fin.ext_iff]
  omega

theorem omul_zero_diag₃ (x y : Mat n R) (i : Fin (n + 1)) : triangularAlgebraMul 0 x y i i = x i i * y i i := by
  rw [orderMul_apply, Finset.sum_eq_single i (fun m _ hm => ?_) (by simp)]
  · simp
  · rw [cst_zero, if_neg (by omega)]; simp

theorem omul_zero_of_adjacent (x y : Mat n R) {i l : Fin (n + 1)} (h : i.1 + 1 = l.1 ∨ l.1 + 1 = i.1) :
    triangularAlgebraMul 0 x y i l = x i i * y i l + x i l * y l l := by
  have ne : i ≠ l := fun e => by subst e; omega
  rw [orderMul_apply, Finset.sum_eq_add i l ne (fun m _ hm => ?_) (by simp) (by simp)]
  · simp
  · rw [cst_zero, if_neg (by omega)]; simp

variable (P : GPt F n R) (h : ∀ g k, P.x (g * k) = groupLaw₂ 0 (P.x g) (P.x k))

def numer (φ g : F.G) : R :=
  ((P.x φ).y j.castSucc j.castSucc - (P.x φ).y j.succ j.succ) * (P.x g).e j -
    (P.x φ).y j.castSucc j.succ * (tail j P g * (P.x g).y j.succ j.castSucc)

include h in
theorem numer_mul {φ g k : F.G} (comm : Commute φ k) :
    numer j P φ (g * k) = minor 0 j (P.x g).y * numer j P φ k + minor 0 j (P.x k).y * numer j P φ g := by
  have c := congrArg (fun x => x.y j.castSucc j.succ) (congrArg P.x comm.eq)
  simp only [h, groupMul_y_eq_algebraMul, omul_zero_of_adjacent _ _ (show j.castSucc.1 + 1 = j.succ.1 ∨ _ from .inl (by simp))] at c
  have t : tail j P (g * k) = tail j P g * tail j P k := by
    simp only [tail, h, groupMul_y_eq_algebraMul, omul_zero_diag₃, Finset.prod_mul_distrib]
  have e : (P.x (g * k)).e j = (P.x g).y j.succ j.castSucc * (P.x k).y j.castSucc j.succ * (tail j P g * tail j P k) +
      minor 0 j (P.x g).y * (P.x k).e j + (P.x g).e j * minor 0 j (P.x k).y := by
    simp [h, groupLaw₂, defect_zero, tail, Finset.prod_mul_distrib]
  rw [numer, numer, numer, t, e, h g k]
  simp only [groupMul_y_eq_algebraMul, omul_zero_of_adjacent _ _ (show j.succ.1 + 1 = j.castSucc.1 ∨ j.castSucc.1 + 1 = j.succ.1 from .inr (by simp)),
    minor_eq j]
  simp only [tail]
  linear_combination (((P.x g).y j.succ j.castSucc *
    (∏ i : Fin (n + 1) with j.1 + 1 < i.1, (P.x g).y i i) * ∏ i : Fin (n + 1) with j.1 + 1 < i.1, (P.x k).y i i)) * c
end

variable {b : Frame F} {S : F.Lev} {z : Point (Y n b S)}

theorem z_t (h0 : I0 n b S ≤ z.ker) : z.pt.t = 0 :=
  funext fun j => z.mem_ker.1 (h0 (Ideal.subset_span (.inr ⟨j, rfl⟩)))

theorem z_p (h0 : I0 n b S ≤ z.ker) : (p : z.k) = 0 := by
  rw [← map_natCast z.f p]; exact z.mem_ker.1 (h0 (Ideal.subset_span (Set.mem_insert _ _)))

theorem numer_pow (h0 : I0 n b S ≤ z.ker) (j : Fin n) {v : F.Prime} (hv : Deep v) {g : F.G} (hg : g ∈ Dec v)
    (hp : ∃ x : v.H, x ^ p = toCl v.D Set.univ ⟨g, hg, g.2⟩) : numer j z.pt (frob v) g = 0 := by
  let m := maximalIdeal (Y n b S)
  have key : ∀ k : ℕ, numer j (upt n b S) (frob v) g ∈ I0 n b S ⊔ m ^ k := by
    intro k
    let Q := Y n b S ⧸ (I0 n b S ⊔ m ^ k)
    let π : Y n b S →+* Q := Ideal.Quotient.mk _
    let P := (upt n b S).map π
    have L := isLocPt_universalPoint n b S
    have t0 : π ∘ (upt n b S).t = 0 := funext fun i => Ideal.Quotient.eq_zero_iff_mem.2
      (le_sup_left (a := I0 n b S) (Ideal.subset_span (.inr ⟨i, rfl⟩)))
    have p0 : (p : Q) = 0 := by
      rw [← map_natCast π p]
      exact Ideal.Quotient.eq_zero_iff_mem.2 (le_sup_left (a := I0 n b S) (Ideal.subset_span (Set.mem_insert _ _)))
    have hm : ∀ a c, P.x (a * c) = groupLaw₂ 0 (P.x a) (P.x c) := fun a c => by
      simp only [P, GPt.map_x, L.mul, map_groupMul, t0]
    have h1 : P.x 1 = 1 := by simp [P, L.one]
    have e1 : numer j P (frob v) 1 = 0 := by simp [numer, h1, one_apply, Fin.ext_iff]
    let inc : v.D →* F.G := Subgroup.inclusion inf_le_right
    have com : ∀ a c : v.D, Commute (inc a) (inc c) := fun a c => Subtype.ext (hv.commute a.2 c.2).eq
    have com' : ∀ a : v.D, Commute (frob v) (inc a) := fun a => Subtype.ext (hv.commute ⟨frob_mem v, (frob v).2⟩ a.2).eq
    let U : Subgroup v.D :=
      { carrier := {a | numer j P (frob v) (inc a) = 0}
        one_mem' := by simpa using e1
        mul_mem' := fun {a c} ha hc => by
          show numer j P (frob v) (inc (a * c)) = 0
          rw [map_mul, numer_mul j P hm (com' c), ha, hc]; simp
        inv_mem' := fun {a} ha => by
          show numer j P (frob v) (inc a⁻¹) = 0
          have h2 := numer_mul j P hm (g := inc a⁻¹) (com' a)
          have u : IsUnit (minor 0 j (P.x (inc a)).y) := by
            refine IsUnit.of_mul_eq_one (minor 0 j (P.x (inc a⁻¹)).y) ?_
            have := congrArg (fun x => x.y) (hm (inc a) (inc a⁻¹))
            rw [← map_mul, mul_inv_cancel, map_one, h1] at this
            simp only [groupMul_y_eq_algebraMul, El.one_y] at this
            rw [minor_zero, minor_zero, ← Finset.prod_mul_distrib, Finset.prod_congr rfl fun i _ => (omul_zero_diag₃ _ _ i).symm, ← this]
            simp
          rw [← map_mul, inv_mul_cancel, map_one, e1, ha, mul_zero, zero_add] at h2
          exact (u.mul_right_eq_zero).1 h2.symm }
    have hpow : ∀ a, a ^ p ∈ U := fun a => by
      have : ∀ i : ℕ, ∃ c : Q, numer j P (frob v) (inc (a ^ i)) = (i : Q) * c * numer j P (frob v) (inc a) := by
        intro i
        have hh : ∀ i : ℕ, numer j P (frob v) (inc (a ^ i)) =
            (i : Q) * minor 0 j (P.x (inc a)).y ^ (i - 1) * numer j P (frob v) (inc a) ∧
            minor 0 j (P.x (inc (a ^ i))).y = minor 0 j (P.x (inc a)).y ^ i := by
          intro i
          induction i with
          | zero => simp [e1, h1]
          | succ i ih =>
            refine ⟨?_, ?_⟩
            · rw [pow_succ, map_mul, numer_mul j P hm (com' a), ih.1, ih.2]
              cases i with
              | zero => simp
              | succ l => simp; ring
            · rw [pow_succ, map_mul, hm, groupMul_y_eq_algebraMul, minor_zero, Finset.prod_congr rfl fun _ _ => omul_zero_diag₃ _ _ _,
                Finset.prod_mul_distrib, ← minor_zero, ← minor_zero, ih.2, pow_succ]
        exact ⟨_, (hh i).1⟩
      obtain ⟨c, hc⟩ := this p
      show numer j P (frob v) (inc (a ^ p)) = 0
      rw [hc, p0]; simp
    have hop : IsOpen (U : Set v.D) := by
      refine Subgroup.isOpen_of_mem_nhds _ (g := 1) ?_
      have cl : Continuous inc := Continuous.subtype_mk continuous_subtype_val _
      have cc : ∀ (f : F.G → Y n b S), IsCont (Y n b S) f → ∀ᶠ a in nhds (1 : v.D), π (f (inc a)) = π (f 1) := by
        intro f hf
        have := (cl.tendsto 1).eventually (isCont_self_iff.1 hf k (inc 1))
        filter_upwards [this] with a ha
        rw [map_one] at ha
        exact Ideal.Quotient.eq.2 (Ideal.mem_sup_right ha)
      filter_upwards [cc _ (L.cont_e j), cc _ (L.cont_y j.succ j.castSucc),
        Filter.eventually_all.2 fun i => cc _ (L.cont_y i i)] with a ha1 ha2 ha3
      show numer j P (frob v) (inc a) = 0
      rw [← e1]
      simp [numer, tail, P, ha1, ha2, ha3]
    have le : clKer v.D Set.univ ≤ U := sInf_le ⟨hop,
      (Subgroup.commutator_le.2 fun a _ c _ => by
        rw [commutatorElement_eq_one_iff_mul_comm.2 (Subgroup.inclusion_injective (inf_le_right : v.D ≤ F.G) (by rw [map_mul, map_mul]; exact (com a c).eq))]
        exact U.one_mem), ⟨1, fun a => by simpa using hpow a⟩, fun w hw => absurd (Set.mem_univ w) hw⟩
    obtain ⟨x, hx⟩ := hp
    obtain ⟨a, rfl⟩ := toCl_surjective v.D Set.univ x
    rw [← map_pow] at hx
    have := U.mul_mem (hpow a) (le (QuotientGroup.eq.1 hx))
    rw [mul_inv_cancel_left] at this
    refine Ideal.Quotient.eq_zero_iff_mem.1 ?_
    rw [← show numer j P (frob v) g = π (numer j (upt n b S) (frob v) g) by simp [numer, tail, P]]
    exact this
  have : numer j (upt n b S) (frob v) g ∈ I0 n b S := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, ← Submodule.mem_bot (R := Y0 n b S),
      ← Ideal.iInf_pow_eq_bot_of_isLocalRing (maximalIdeal (Y0 n b S)) (maximalIdeal.isMaximal _).ne_top, Submodule.mem_iInf]
    intro k
    rw [maximalIdeal_quotient_eq_map, ← Ideal.map_pow]
    have h2 := Ideal.mem_map_of_mem (Ideal.Quotient.mk (I0 n b S)) (key k)
    rwa [Ideal.map_sup, Ideal.map_quotient_self, bot_sup_eq] at h2
  rw [show numer j z.pt (frob v) g = z.f (numer j (upt n b S) (frob v) g) by simp [numer, tail, Point.pt]]
  exact z.mem_ker.1 (h0 this)

variable (h0 : I0 n b S ≤ z.ker)
include h0

theorem diag_ne (i : Fin (n + 1)) (g : F.G) : z.pt.χ i g ≠ 0 := pointCharacter₂_val h0 i g ▸ (pointCharacter₂ h0 i g).ne_zero

theorem tripleAt_tors (j : Fin n) {a : S.H} (ha : IsOfFinOrder a) (hS : S.IsDeep)
    (hd : ∀ v ∈ S.primes, Deep v → z.pt.χ j.castSucc (frob v) ≠ z.pt.χ j.succ (frob v))
    (hp : ∀ v : S.primes, Deep v.1 → ∃ x, x ^ p = S.proj v a) : z.pt.tripleAt S j a = 0 := by
  refine Finset.sum_eq_zero fun v _ => ?_
  have e : toCl v.1.D Set.univ (Function.surjInv (toCl_surjective v.1.D Set.univ) (S.proj v a)) = S.proj v a :=
    Function.surjInv_eq (toCl_surjective v.1.D Set.univ) _
  have mem : locRep S a v ∈ Dec v.1 := (Function.surjInv (toCl_surjective v.1.D Set.univ) (S.proj v a)).2.1
  have hP : IsFlagged S (Y n b S) (upt n b S) := (isLocPt_universalPoint n b S).toIsFlagged
  by_cases hw : Wild v.1
  · have ht : locRep S a v ∈ Tors v.1 := by
      refine ⟨mem, ?_⟩
      have h1 := (S.proj v).toMonoidHom.isOfFinOrder ha
      rw [show cl v.1.D Set.univ (locRep S a v : 𝔾 p) = S.proj v a from (dif_pos _).trans e]
      exact h1
    have := (hP.tors v.1 hw _ ht).2
    rw [GPt.loc] at this
    simp only [Point.pt, GPt.loc_map, El.map_e]
    rw [GPt.loc, this]
    simp [hw]
  · have dv : Deep v.1 := (hS _ (S.mem_primes.1 v.2)).resolve_left hw
    have hn := numer_pow h0 j dv mem (by
      obtain ⟨x, hx⟩ := hp v dv
      exact ⟨x, hx.trans e.symm⟩)
    have d0 := sub_ne_zero.2 (hd v v.2 dv)
    have l0 := diag_ne h0 j.succ (locRep S a v)
    have t0 : tail j z.pt (locRep S a v) ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => diag_ne h0 i _
    have f0 := diag_ne h0 j.succ (frob v.1)
    have inv1 : z.pt.χ j.succ (frob v.1)⁻¹ = (z.pt.χ j.succ (frob v.1))⁻¹ := by
      rw [← pointCharacter₂_val h0, ← pointCharacter₂_val h0, map_inv, Units.val_inv_eq_inv_val]
    have lz : z.pt.loc v.1 (locRep S a v) = z.pt.x (locRep S a v) := by
      rw [GPt.loc, show z.pt.k v.1 = 1 by simp [Point.pt, hP.k_tame v.1 hw], one_unipotentConj]
    simp only [lz, if_neg hw, minor_eq, GPt.entry, GPt.ratio, inv1]
    simp only [numer, tail, GPt.χ] at hn d0 l0 t0 f0 ⊢
    field_simp
    linear_combination hn
end ArtinAllFieldsProofs.TripleLevelChange
