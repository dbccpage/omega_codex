import Gln.ArtinConjecture.GaloisFields.Families.BaseChangePeriods.PrimeUnderTamePlace
set_option autoImplicit false
open ArtinSoluble ArtinSoluble.R Filter Polynomial
open scoped Classical NumberField
noncomputable section
namespace ArtinGaloisProofs.rk_l6
open ArtinGalois.ReciprocityTheoremAssembly
open ArtinGalois.Fam (Base Datum Coef Loci FamilyThroughAnchor CanP Lies PlaceLiesAbove Off)

section comb
variable {W Q : Type}

def comb (l : List (ℤ × W × ℕ)) (q : W → Q) (N : ℕ) : Q × ℕ →₀ ℤ :=
  (l.map fun e => Finsupp.single (q e.2.1, e.2.2) e.1).sum +
    ∑ w ∈ (l.map fun e => e.2.1).toFinset, Finsupp.single (q w, N) 1

theorem comb_sum {R : Type} [CommRing R] (l : List (ℤ × W × ℕ)) (q : W → Q) (N : ℕ) (f : Q × ℕ → R)
    (hf : ∀ e ∈ l, f (q e.2.1, N) = 0) :
    (comb l q N).sum (fun x c => c • f x) = (l.map fun e => (e.1 : R) * f (q e.2.1, e.2.2)).sum := by
  have hφ : ∀ t : Q × ℕ →₀ ℤ, t.sum (fun x c => c • f x) = Finsupp.linearCombination ℤ f t := fun t => rfl
  rw [hφ, comb, map_add, map_list_sum, map_sum]
  rw [Finset.sum_eq_zero fun w hw => ?_, add_zero, List.map_map]
  · refine congrArg List.sum (List.map_congr_left fun e _ => ?_)
    rw [Function.comp_apply, Finsupp.linearCombination_single, zsmul_eq_mul]
  · obtain ⟨e, he, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hw)
    rw [Finsupp.linearCombination_single, hf e he, smul_zero]

theorem comb_mem (l : List (ℤ × W × ℕ)) (q : W → Q) (N : ℕ) (hN : ∀ e ∈ l, e.2.2 ≠ N) {e : ℤ × W × ℕ} (he : e ∈ l) :
    (q e.2.1, N) ∈ (comb l q N).support := by
  rw [Finsupp.mem_support_iff, comb, Finsupp.add_apply, Finsupp.finsetSum_apply]
  have h0 : (l.map fun a => Finsupp.single (q a.2.1, a.2.2) a.1).sum (q e.2.1, N) = 0 := by
    rw [← Finsupp.applyAddHom_apply, map_list_sum]
    refine List.sum_eq_zero fun x hx => ?_
    rw [List.map_map] at hx
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hx
    exact Finsupp.single_eq_of_ne fun h => hN a ha (Prod.mk.inj h).2.symm
  rw [h0, zero_add]
  refine ne_of_gt (Finset.sum_pos' (fun w _ => ?_) ⟨e.2.1, List.mem_toFinset.2 (List.mem_map.2 ⟨e, he, rfl⟩), ?_⟩)
  · rw [Finsupp.single_apply]
    split_ifs <;> norm_num
  · rw [Finsupp.single_eq_same]
    norm_num

theorem comb_sub (l : List (ℤ × W × ℕ)) (q : W → Q) (N : ℕ) {x : Q × ℕ} (hx : x ∈ (comb l q N).support) :
    ∃ e ∈ l, x.1 = q e.2.1 := by
  by_contra hne
  push_neg at hne
  refine Finsupp.mem_support_iff.1 hx ?_
  rw [comb, Finsupp.add_apply, Finsupp.finsetSum_apply, ← Finsupp.applyAddHom_apply, map_list_sum,
    List.sum_eq_zero fun y hy => ?_, zero_add, Finset.sum_eq_zero fun w hw => ?_]
  · obtain ⟨e, he, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hw)
    exact Finsupp.single_eq_of_ne fun h => hne e he (by rw [h])
  · rw [List.map_map] at hy
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 hy
    exact Finsupp.single_eq_of_ne fun h => hne e he (by rw [h])

end comb

section fam
variable [CanP] {B : Base} {D : Datum B} {c : Coef B} {𝔊 : Loci D c} {φ : RamanujanSelberg.G D.K D.N → ℂ} {𝓕 : FamilyThroughAnchor 𝔊 φ}
  {S : Setting B.p} {k : PadicCoefficientRing₂ B.p} {m : ℕ} {e : WeightAlgebra k m ≃+* ArtinGalois.Fam.WeightDiamondIwasawaAlgebra D c} {X : Fam S k m}

theorem H_const (l : IsFam 𝓕 e X) {v : QPlace} {w : RamanujanSelberg.Pl D.K} (hv : Lies v.ideal w) (hp : (B.p : DworkFamily.St.Zb) ∉ v.ideal)
    (hlev : Place.ofQ B.p v ∉ X.lev) : (X.H (Place.ofQ B.p v)).map l.eT.toRingHom = 𝓕.FamilyHeckePolynomial fun _ => w :=
  l.H (fun _ => v) (fun _ => w) (fun _ => hv) (off_const D hv hp (place_off l hv hp hlev))

theorem op_eq (l : IsFam 𝓕 e X) (L : List (ℤ × RamanujanSelberg.Pl D.K × ℕ)) (v : RamanujanSelberg.Pl D.K → QPlace)
    (hv : ∀ w, Lies (v w).ideal w) (N : ℕ) (hN : B.p < N) (hp : ∀ a ∈ L, (B.p : 𝓞 D.K) ∉ a.2.1.asIdeal)
    (hlev : ∀ a ∈ L, Place.ofQ B.p (v a.2.1) ∉ X.lev) :
    l.eT (X.op (comb L (fun w => Place.ofQ B.p (v w)) N)) =
      (L.map fun a => (a.1 : 𝓕.TT) * (𝓕.FamilyHeckePolynomial fun _ => a.2.1).coeff a.2.2).sum := by
  rw [Fam.op, comb_sum L (fun w => Place.ofQ B.p (v w)) N (fun x => (X.H x.1).coeff x.2) fun a ha => ?_, map_list_sum, List.map_map]
  · refine congrArg List.sum (List.map_congr_left fun a ha => ?_)
    rw [Function.comp_apply, map_mul, map_intCast, ← H_const l (hv _) (p_not_mem (hv _) (hp a ha)) (hlev a ha),
      coeff_map]
    rfl
  · exact Polynomial.coeff_eq_zero_of_natDegree_lt
      ((X.H_deg _ (tame_ofQ (p_not_mem (hv _) (hp a ha))) (hlev a ha)).2.trans_lt hN)

theorem eT_eval₂ (l : IsFam 𝓕 e X) (P : (WeightAlgebra k m)[X]) (x : X.T) :
    l.eT (aeval x P) = aeval (l.eT x) (P.map e.toRingHom) := by
  rw [aeval_def, aeval_def, eval₂_map, ← RingEquiv.coe_toRingHom, hom_eval₂]
  exact congrArg (fun f => eval₂ f _ P) (RingHom.ext fun s => l.alg s)

end fam

theorem coefficientField_le_of_integerRing_le {B : Base} (c c' : Coef B) (h : ArtinGalois.Fam.Oof B c.Ep ≤ ArtinGalois.Fam.Oof B c'.Ep) : c.Ep ≤ c'.Ep := by
  intro x hx
  have hp0 : (B.p : PadicAlgCl B.p) ≠ 0 := by exact_mod_cast B.fp.out.ne_zero
  obtain ⟨n, hn⟩ : ∃ n : ℕ, (B.p : PadicAlgCl B.p) ^ n * x ∈ ArtinGalois.Fam.Oof B c.Ep := by
    by_cases hx0 : x = 0
    · exact ⟨0, by simp [hx0]⟩
    have hlt : ‖(B.p : PadicAlgCl B.p)‖ < 1 := by
      rw [← map_natCast (algebraMap ℚ_[B.p] (PadicAlgCl B.p)), PadicAlgCl.norm_extends]
      exact Padic.norm_p_lt_one
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (inv_pos.2 (norm_pos_iff.2 hx0)) hlt
    refine ⟨n, Subring.mem_inf.2 ⟨mul_mem (pow_mem (natCast_mem c.Ep B.p) n) hx, (Valuation.mem_integer_iff _ _).2 ?_⟩⟩
    show ‖(B.p : PadicAlgCl B.p) ^ n * x‖ ≤ 1
    rw [norm_mul, norm_pow]
    calc _ ≤ ‖x‖⁻¹ * ‖x‖ := mul_le_mul_of_nonneg_right hn.le (norm_nonneg x)
      _ = 1 := inv_mul_cancel₀ (norm_ne_zero_iff.2 hx0)
  have h1 : (B.p : PadicAlgCl B.p) ^ n * x ∈ c'.Ep := (Subring.mem_inf.1 (h hn)).1
  have h2 := mul_mem (inv_mem (pow_mem (natCast_mem c'.Ep B.p) n)) h1
  rwa [inv_mul_cancel_left₀ (pow_ne_zero n hp0)] at h2

end ArtinGaloisProofs.rk_l6
