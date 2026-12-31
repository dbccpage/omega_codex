import Gln.AnabelianGeometry.Foundations.LFunctions.InducedEulerProduct.TopTerm
import Gln.AnabelianGeometry.Foundations.LFunctions.InducedEulerProduct.LocalFactor
noncomputable section
open Classical Polynomial Kronecker
namespace PadicSections.G.FunctionFieldLanglands.ProductFormulaTraceTheory.TruncatedProduct
open HE HR
open InductionInGroup LocalFrobenius ComapCoprimePartFixed TopTerm₂
variable {K R : Type} [Field K] [CommRing R] {p : ℕ} {H H' : Subgroup (GK K)} {Z : ValuationSubringSet K} {κ κ' : GK K → R[X]}
def TruncatedEulerProduct₂ (p : ℕ) (H : Subgroup (GK K)) (Z : ValuationSubringSet K) (κ : GK K → R[X]) (n : ℕ) : R[X] :=
  ∏ᶠ (o : PlaceOrbitQuotient H) (_ : IsPlaceOff Z o.out ∧ dg p H o.out < n), expand R (dg p H o.out) (κ (fr p H o.out)⁻¹)
theorem fin_lt (hf : ∀ n, {o : PlaceOrbitQuotient H | o.out ≠ ⊤ ∧ dg p H o.out = n}.Finite) (n : ℕ) : {o : PlaceOrbitQuotient H | IsPlaceOff Z o.out ∧ dg p H o.out < n}.Finite :=
  ((Set.finite_lt_nat n).biUnion fun k _ => hf k).subset fun _ ho => Set.mem_biUnion ho.2 ⟨ho.1.1, rfl⟩
theorem truncatedEulerProduct_mul (hf : ∀ n, {o : PlaceOrbitQuotient H | o.out ≠ ⊤ ∧ dg p H o.out = n}.Finite) :
    TruncatedEulerProduct₂ p H Z (κ * κ') = fun n => TruncatedEulerProduct₂ p H Z κ n * TruncatedEulerProduct₂ p H Z κ' n := by
  funext n
  simp only [TruncatedEulerProduct₂, Pi.mul_apply, map_mul]
  exact finprod_mem_mul_distrib (fin_lt hf n)
theorem eu_one_eq_one (E : LocalFrobeniusFacts p K) (h : IsOpenGaloisSubgroup₂ H) : TruncatedEulerProduct₂ p H Z κ 1 = 1 :=
  finprod_eq_one_of_forall_eq_one fun _ => finprod_eq_if.trans (if_neg fun ho => frobeniusDegree_ne_zero E h ho.1.1 (Nat.lt_one_iff.1 ho.2))
theorem cf_of_eq_ik (h' : IsOpenGaloisSubgroup₂ H') (hz : H.carrier ∩ InertiaOff₂ Z ⊆ H') (c : IsNormalizedPolynomialClassFunction H' Z κ') (e : ∀ g : H, κ g = ik H' H κ' g) : IsNormalizedPolynomialClassFunction H Z κ := by
  have := fi h'
  have k : ∀ a ∈ H'.subgroupOf H, ∀ b ∈ H'.subgroupOf H, κ' (b * a * b⁻¹ : H) = κ' a := fun a ha b hb => ((c _ ha).2 _ hb).1
  have a0 : ∀ g : H, (κ g).coeff 0 = 1 := fun g => by rw [e, ik_eq_ig_subgroupOf]; refine inducedFactor_coeff_zero (fun a ha => ?_) g; exact (c a.1 ha).1
  have a1 : ∀ g x : H, κ (x * g * x⁻¹ : H) = κ g := fun g x => by rw [e, e, ik_eq_ig_subgroupOf, ik_eq_ig_subgroupOf]; exact inducedFactor_conj k g x
  have a2 : ∀ g x : H, x.1 ∈ InertiaOff₂ Z → κ (g * x : H) = κ g := fun g x hx => by
    rw [e, e, ik_eq_ig_subgroupOf, ik_eq_ig_subgroupOf]
    refine inducedFactor_mul_of_invariant k g x fun y => ?_
    obtain ⟨s, hs, hi⟩ := hx
    have i : ((y * x * y⁻¹ : H) : GK K) ∈ InertiaOff₂ Z := ⟨_, of_act y.1 hs, inert_conj y.1 hi⟩
    have j := hz ⟨(y * x * y⁻¹).2, i⟩
    exact ⟨j, fun a ha => ((c _ ha).2 _ j).2 i⟩
  exact fun g hg => ⟨a0 ⟨g, hg⟩, fun x hx => ⟨a1 ⟨g, hg⟩ ⟨x, hx⟩, a2 ⟨g, hg⟩ ⟨x, hx⟩⟩⟩
theorem X_pow_dvd_eu_sub_eu_of_eq_ik (E : LocalFrobeniusFacts p K) (hf : ∀ n, {o : PlaceOrbitQuotient H | o.out ≠ ⊤ ∧ dg p H o.out = n}.Finite) (h : IsOpenGaloisSubgroup₂ H) (h' : IsOpenGaloisSubgroup₂ H') (hl : H' ≤ H)
    (hz : H.carrier ∩ InertiaOff₂ Z ⊆ H') (c : IsNormalizedPolynomialClassFunction H' Z κ') (e : ∀ g : H, κ g = ik H' H κ' g) (n : ℕ) : X ^ n ∣ TruncatedEulerProduct₂ p H Z κ n - TruncatedEulerProduct₂ p H' Z κ' n := by
  have iv : ∀ g ∈ H, ∀ s, IsPlaceOff Z s ∧ dg p H s < n → IsPlaceOff Z (act g s) ∧ dg p H (act g s) < n := fun g hg s hs =>
    ⟨of_act g hs.1, by rw [frobeniusDegree_act_eq hg]; exact hs.2⟩
  have hS := fin_lift E h h' hl (fun s => IsPlaceOff Z s ∧ dg p H s < n) iv (fun _ hs => hs.1.1) (fin_lt hf n)
  have le : ∀ s, IsPlaceOff Z s ∧ dg p H' s < n → IsPlaceOff Z s ∧ dg p H s < n := fun s hs => by
    have := (lf E h h' hl hs.1.1 H.one_mem).1
    rw [act_one] at this
    exact ⟨hs.1, (Nat.le_of_dvd (Nat.pos_of_ne_zero (frobeniusDegree_ne_zero E h' hs.1.1)) this).trans_lt hs.2⟩
  let ψ : PlaceOrbitQuotient H' → R[X] := fun o => if IsPlaceOff Z o.out ∧ dg p H o.out < n then expand R (dg p H' o.out) (κ' (fr p H' o.out)⁻¹) else 1
  have sψ : Function.mulSupport ψ ⊆ hS.toFinset := fun o ho => by
    rw [Set.Finite.coe_toFinset]; by_contra q; exact ho (if_neg q)
  have e1 : TruncatedEulerProduct₂ p H Z κ n = ∏ᶠ o, ψ o := by
    rw [fp H ψ ((Finset.finite_toSet _).subset sψ)]
    refine finprod_congr fun o => ?_
    rw [finprod_eq_if]
    split_ifs with q
    · obtain ⟨T, hT, b⟩ := InducedLocalFactor.bij E h h' hl hz q.1 c ⟨_, H.inv_mem (E H h _ q.1.1).1⟩ rfl
      rw [← e] at b
      simp only [← hT]
      rw [b, finprod_mem_finset_eq_prod]
      refine Finset.prod_congr rfl fun x hx => (if_pos ?_).symm
      obtain ⟨g, hg, b⟩ := (hT x).1 hx
      exact b ▸ iv g hg _ q
    · refine (finprod_eq_one_of_forall_eq_one fun x => finprod_eq_if.trans <| ite_eq_right_iff.2 fun hx => if_neg fun r => q ?_).symm
      obtain ⟨g, hg, b⟩ := (eqv H).symm hx
      exact b ▸ iv g hg _ r
  rw [e1, finprod_eq_prod_of_mulSupport_subset _ sψ, TruncatedEulerProduct₂, finprod_eq_prod_of_mulSupport_subset (s := hS.toFinset)]
  · refine dvd_prod_sub_prod _ _ _ _ fun o => ?_
    rw [finprod_eq_if]
    by_cases q : IsPlaceOff Z o.out ∧ dg p H' o.out < n
    · simp only [ψ, if_pos q, if_pos (le _ q), sub_self, dvd_zero]
    · simp only [ψ, if_neg q]
      split_ifs with r
      · exact (pow_dvd_pow _ (not_lt.1 fun u => q ⟨r.1, u⟩)).trans (X_pow_dvd_expand_sub_one (c _ (H'.inv_mem (E H' h' _ r.1.1).1)).1 _)
      · simp
  · intro o ho
    rw [Set.Finite.coe_toFinset]
    by_contra q
    exact ho (finprod_eq_if.trans (if_neg fun r => q (le _ r)))
theorem of_e1 (h1 : E1) : E2 := by
  intro l p _ ka K _ _ _ hb R _ _ H Z κ κ' h
  have E : LocalFrobeniusFacts p K := fun H h => (h1 l p ka K hb H h).2
  have hf := (h1 l p ka K hb H h).1
  refine ⟨fun n t n' t' _ _ a => ?_, fun H' hl h' hz c e => ⟨cf_of_eq_ik h' hz c e, fun P Q => and_congr_right fun _ => forall_congr' fun n => ?_⟩⟩
  · have := tq (F := TruncatedEulerProduct₂ p H Z κ) (F' := TruncatedEulerProduct₂ p H Z κ') (n' := n') (t' := t') (by rw [eu_one_eq_one E h, coeff_one_zero]) a
    rw [← truncatedEulerProduct_mul hf] at this
    exact this
  · refine dvd_iff_dvd_of_dvd_sub ?_
    rw [sub_sub_sub_cancel_right, ← mul_sub]
    exact (X_pow_dvd_eu_sub_eu_of_eq_ik E hf h h' hl hz c e n).mul_left P

end PadicSections.G.FunctionFieldLanglands.ProductFormulaTraceTheory.TruncatedProduct
