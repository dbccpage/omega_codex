import Gln.Functoriality.SmallRank.AutomorphicForms.AutomorphicInduction.Datum
import Gln.Functoriality.SmallRank.AutomorphicForms.LocalComponents.SphericalComponents
import Gln.Functoriality.SmallRank.NumberFields.PlacesInExtensions.ResidueDegrees
import Gln.Functoriality.SmallRank.AutomorphicForms.AutomorphicInduction.FunctionalEquation
open NumberField Filter Topology Polynomial
open scoped Classical
noncomputable section
namespace BaseChangeAndInduction
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphicTensorProduct
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
namespace Ai
theorem prod_root {ζ : ℂ} {d : ℕ} (hζ : IsPrimitiveRoot ζ d) (hd : 0 < d) (a : ℂ) :
    ∏ j ∈ Finset.range d, (1 - C (a * ζ ^ j) * X) = 1 - C (a ^ d) * X ^ d := by
  refine Polynomial.funext fun x => ?_
  have e := congrArg (Polynomial.eval 1) (X_pow_sub_C_eq_prod hζ hd (rfl : (a * x) ^ d = (a * x) ^ d))
  simp only [eval_sub, eval_pow, eval_X, one_pow, eval_C, eval_prod] at e
  simp only [eval_sub, eval_one, eval_mul, eval_C, eval_X, eval_prod, eval_pow]
  rw [← mul_pow, e]
  exact Finset.prod_congr rfl fun j _ => by ring
theorem eulerPoly_add₇ (s t : Multiset ℂ) : eulerPolynomial₂ (s + t) = eulerPolynomial₂ s * eulerPolynomial₂ t := by simp [eulerPolynomial₂, Multiset.map_add]
theorem eulerPoly_sum₂ {ι : Type*} (T : Finset ι) (F : ι → Multiset ℂ) : eulerPolynomial₂ (∑ i ∈ T, F i) = ∏ i ∈ T, eulerPolynomial₂ (F i) := by
  induction T using Finset.induction_on with
  | empty => simp [eulerPolynomial₂]
  | insert i T hi ih => rw [Finset.sum_insert hi, Finset.prod_insert hi, eulerPoly_add₇, ih]
theorem exists_exponents_satake_and_support_of_spherical (glob : Glob) {k : Fld} [NumberField k] (A : Isob k) (v : AutomorphicTensorProduct.Pl k) (hs : SphI A v) :
    ∃ Z : Multiset ℂ, satI A v = Z.map (fun z => (SymplecticTransfer.qv v : ℂ) ^ (-z)) ∧ isobaricSupport A v = Z.map fun z => ch (nu _ z) := by
  induction A using Multiset.induction_on with
  | empty => exact ⟨0, by simp [satI], by simp [isobaricSupport]⟩
  | cons π A ih =>
    obtain ⟨Z, h1, h2⟩ := ih fun π' h => hs π' (Multiset.mem_cons_of_mem h)
    obtain ⟨-, -, -, -, -, -, -, -, -, hsph, -⟩ := glob k π.rk π.f v π.2
    obtain ⟨Z', h1', h2'⟩ := (hsph (hs π (Multiset.mem_cons_self _ _))).2
    refine ⟨Z' + Z, ?_, ?_⟩
    · simp only [satI, Multiset.cons_bind, Multiset.map_add] at h1 ⊢; rw [h1', ← h1]
    · simp only [isobaricSupport, Multiset.cons_bind, Multiset.map_add] at h2 ⊢; rw [h2', ← h2]
theorem satakeParams_eq_of_support_eq_unramified (glob : Glob) {k : Fld} [NumberField k] (A : Isob k) (v : AutomorphicTensorProduct.Pl k) (hs : SphI A v) (Z : Multiset ℂ)
    (h : isobaricSupport A v = Z.map fun z => ch (nu _ z)) : satI A v = Z.map fun z => (SymplecticTransfer.qv v : ℂ) ^ (-z) := by
  obtain ⟨Z', h1, h2⟩ := exists_exponents_satake_and_support_of_spherical glob A v hs
  rw [h1]; exact BaseChangeAndInduction.CuspFormLocalComponents₂.map_qPow_eq_of_map_charClass_eq (x := ptV k v) (h2.symm.trans h)
section datz
theorem multiset_map_finset_sum₆ {ι α β : Type*} (T : Finset ι) (F : ι → Multiset α) (g : α → β) :
    (∑ i ∈ T, F i).map g = ∑ i ∈ T, (F i).map g := map_sum (Multiset.mapAddMonoidHom g) _ _
theorem nu_pow {x : Pt} (z : ℂ) (j : ℕ) : nu x z ^ j = nu x (j * z) := by
  induction j with
  | zero => rw [Nat.cast_zero, zero_mul, nu_zero]; exact pow_zero (nu x z)
  | succ j ih =>
    have e : nu x z ^ (j + 1) = nu x z ^ j * nu x z := by erw [pow_succ]
    rw [e, ih, ← nu_add]; push_cast; ring_nf
variable {k k' : Fld} [NumberField k] [NumberField k'] (h : k ≤ k')
def zη (η : Hecke k) (v : AutomorphicTensorProduct.Pl k) : ℂ := Classical.epsilon fun z => lch η v = nu _ z
def InductionDatumUnramifiedExponents (η : Hecke k) (d : ℕ) (b : CF k') (v : AutomorphicTensorProduct.Pl k) : Multiset ℂ :=
  ∑ w ∈ ov h v, if SplitIn h v then Zs (localComponentClass b.f w) else
    (Zs (localComponentClass b.f w)).bind fun z => (Finset.range d).val.map fun j : ℕ => z + (j : ℂ) * zη η v
theorem Dat_eq (η : Hecke k) (d : ℕ) (b : CF k') (v : AutomorphicTensorProduct.Pl k)
    (hs : ∀ w ∈ ov h v, ∃ Z : Multiset ℂ, supp (localComponentClass b.f w) = Z.map fun z => ch (nu _ z))
    (hsph : ∀ w ∈ ov h v, (b.f.loc w).Sph) (hη : ¬ SplitIn h v → ∃ z, lch η v = nu _ z) :
    Dat h η d b v = (InductionDatumUnramifiedExponents h η d b v).map fun z => ch (nu _ z) := by
  unfold Dat InductionDatumUnramifiedExponents
  rw [multiset_map_finset_sum₆]
  refine Finset.sum_congr rfl fun w hw => ?_
  unfold InductionLocalDatum
  rw [if_pos (hsph w hw)]
  by_cases hv : SplitIn h v
  · rw [if_pos hv, if_pos hv]
  · rw [if_neg hv, if_neg hv, if_pos (hsph w hw), Multiset.map_bind]
    have e : lch η v = nu _ (zη η v) := Classical.epsilon_spec (hη hv)
    refine Multiset.bind_congr fun z _ => ?_
    rw [Multiset.map_map]
    refine Multiset.map_congr rfl fun j _ => ?_
    simp only [Function.comp_apply]
    rw [e, nu_pow, ← nu_add]
end datz
section waip
variable {k k' : Fld} [NumberField k] [NumberField k'] (h : k ≤ k')
theorem satake_eq_map_qv_cpow (glob : Glob) (b : CF k') (w : AutomorphicTensorProduct.Pl k') (hsph : (b.f.loc w).Sph) :
    satI {b} w = (Zs (localComponentClass b.f w)).map fun z => (SymplecticTransfer.qv w : ℂ) ^ (-z) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, hs, -⟩ := glob k' b.rk b.f w b.2
  refine satakeParams_eq_of_support_eq_unramified glob {b} w (fun π hπ => by rw [Multiset.mem_singleton.1 hπ]; exact hsph) _ ?_
  rw [show isobaricSupport {b} w = supp (localComponentClass b.f w) by simp [isobaricSupport]]
  obtain ⟨Z, -, hZ⟩ := (hs hsph).2
  exact supp_eq_map_Zs ⟨Z, hZ⟩
theorem finprod_places_over_eq_prod (v : AutomorphicTensorProduct.Pl k) (F : AutomorphicTensorProduct.Pl k' → Polynomial ℂ) :
    ∏ᶠ w ∈ {w | und h w = v}, F w = ∏ w ∈ ov h v, F w := by
  rw [← finprod_mem_coe_finset]
  congr 1; ext w; simp [mem_placesOver₆]
theorem cpow_neg_add_nat (q : ℝ) (hq : 0 < q) (z z' : ℂ) (j : ℕ) :
    (q : ℂ) ^ (-(z + j * z')) = (q : ℂ) ^ (-z) * ((q : ℂ) ^ (-z')) ^ j := by
  have hq0 : (q : ℂ) ≠ 0 := by exact_mod_cast hq.ne'
  rw [← Complex.cpow_nat_mul, ← Complex.cpow_add _ _ hq0]; ring_nf
theorem eulerFactor_eq_finprod_expand_split (glob : Glob) (η : Hecke k) (d : ℕ) (b : CF k') (A : Isob k) (v : AutomorphicTensorProduct.Pl k)
    (hv : SplitIn h v) (hsph : ∀ w ∈ ov h v, (b.f.loc w).Sph) (hfd : ∀ w ∈ ov h v, fd h w = 1)
    (hA : satI A v = (InductionDatumUnramifiedExponents h η d b v).map fun z => (SymplecticTransfer.qv v : ℂ) ^ (-z)) :
    eulerPolynomial₂ (satI A v) = ∏ᶠ w ∈ {w | und h w = v}, Polynomial.expand ℂ (fd h w) (eulerPolynomial₂ (satI {b} w)) := by
  rw [finprod_places_over_eq_prod, hA, InductionDatumUnramifiedExponents, multiset_map_finset_sum₆, eulerPoly_sum₂]
  refine Finset.prod_congr rfl fun w hw => ?_
  rw [if_pos hv, hfd w hw, Polynomial.expand_one, satake_eq_map_qv_cpow glob b w (hsph w hw), BaseChangeAndInduction.qv_eq_qv_placeUnder_pow_residueDegree h w, mem_placesOver₆.1 hw, hfd w hw, pow_one]
end waip
section wain
variable {k k' : Fld} [NumberField k] [NumberField k'] (h : k ≤ k')
theorem eulerPoly_bind₂ {α : Type*} (s : Multiset α) (f : α → Multiset ℂ) : eulerPolynomial₂ (s.bind f) = (s.map fun a => eulerPolynomial₂ (f a)).prod := by
  induction s using Multiset.induction_on with
  | empty => simp [eulerPolynomial₂]
  | cons a s ih => rw [Multiset.cons_bind, eulerPoly_add₇, ih, Multiset.map_cons, Multiset.prod_cons]
theorem eulerFactor_eq_finprod_expand_nonsplit (glob : Glob) (η : Hecke k) {d : ℕ} (b : CF k') (A : Isob k) (v : AutomorphicTensorProduct.Pl k) (w0 : AutomorphicTensorProduct.Pl k')
    (hv : ov h v = {w0}) (hns : ¬ SplitIn h v) (hsph : (b.f.loc w0).Sph) (hfd : fd h w0 = d) (hd : 0 < d)
    (hζ : IsPrimitiveRoot ((SymplecticTransfer.qv v : ℂ) ^ (-zη η v)) d)
    (hA : satI A v = (InductionDatumUnramifiedExponents h η d b v).map fun z => (SymplecticTransfer.qv v : ℂ) ^ (-z)) :
    eulerPolynomial₂ (satI A v) = ∏ᶠ w ∈ {w | und h w = v}, Polynomial.expand ℂ (fd h w) (eulerPolynomial₂ (satI {b} w)) := by
  have hw0 : und h w0 = v := mem_placesOver₆.1 (by rw [hv]; exact Finset.mem_singleton_self _)
  rw [finprod_places_over_eq_prod, hA, InductionDatumUnramifiedExponents, hv, Finset.sum_singleton, Finset.prod_singleton, if_neg hns, Multiset.map_bind,
    eulerPoly_bind₂, satake_eq_map_qv_cpow glob b w0 hsph, hfd, eulerPolynomial₂, map_multiset_prod]
  simp only [Multiset.map_map]
  congr 1
  refine Multiset.map_congr rfl fun z _ => ?_
  simp only [Function.comp_apply]
  have e1 : eulerPolynomial₂ (Multiset.map (fun j : ℕ => (SymplecticTransfer.qv v : ℂ) ^ (-(z + (j : ℂ) * zη η v))) (Finset.range d).val) =
      ∏ j ∈ Finset.range d, (1 - Polynomial.C ((SymplecticTransfer.qv v : ℂ) ^ (-z) * ((SymplecticTransfer.qv v : ℂ) ^ (-zη η v)) ^ j) * Polynomial.X) := by
    rw [eulerPolynomial₂, Multiset.map_map, Finset.prod_eq_multiset_prod]
    congr 1
    refine Multiset.map_congr rfl fun j _ => ?_
    simp only [Function.comp_apply]
    rw [cpow_neg_add_nat _ (SymplecticTransfer.residueCard_pos₃ v)]
  rw [e1, prod_root hζ hd, map_sub, map_one, map_mul, Polynomial.expand_C, Polynomial.expand_X, BaseChangeAndInduction.qv_eq_qv_placeUnder_pow_residueDegree h w0, hw0, hfd,
    cpow_pow_real _ (SymplecticTransfer.residueCard_pos₃ v), ← Complex.cpow_nat_mul]
end wain
end Ai
end BaseChangeAndInduction
