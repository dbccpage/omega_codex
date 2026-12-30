import Gln.ArtinConjecture.AllFields.BaseChange.Main.InitialPoints
import Gln.ArtinConjecture.AllFields.BaseChange.Towers.ZetaChangeOfLevel
import Gln.ArtinConjecture.AllFields.CharacterSpaces.Basic
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.FieldTheory.Separable

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

noncomputable section
namespace ArtinAllFields.BaseChange₃.KatzExpansion
open ArtinSoluble Iwasawa Fld Fld.Lev IsLocalRing

section Points
variable {p : ℕ} {O R A Γ Δ : Type} [Fact p.Prime] [CommRing O] [PComplete p O] [CommRing R] [CommRing A] [PComplete p A]
  [CommGroup Γ] [TopologicalSpace Γ] [IsFiniteZpModule p Γ] [CommGroup Δ] [TopologicalSpace Δ] [IsFiniteZpModule p Δ]

theorem taylor_push (x : Pt O Γ A) (φ : Δ →ₜ* Γ) (μ : Iwasawa O Δ) : push A φ ((x.pull φ).taylor μ) = x.taylor (push O φ μ) :=
  (RingHom.congr_fun (x.taylor_pull φ) μ).symm

theorem isUnit_taylor (x : Pt O Γ A) {μ : Iwasawa O Γ} : IsUnit (x.taylor μ) ↔ IsUnit (x μ) := by
  rw [Iwasawa.isUnit_iff, Pt.aug_taylor]

theorem centre_pull_eq_comap [IsLocalRing A] (x : Pt O Γ A) (φ : Δ →ₜ* Γ) :
    (x.pull φ).zp.centre = x.centre.comap ((Pt.univ O Γ).pull φ).zp := by
  have e : (x.pull φ).zp = ((Pt.univ O Γ).pull φ).zp.map x := by
    conv_lhs => rw [← Pt.univ_map x, Pt.map_pull, Pt.padicIntPoint_map]
  rw [e]; rfl

theorem pull_one_taylor [CA.IsCNL A] (x : Pt O Γ A) (μ : Iwasawa ℤ_[p] Δ) :
    (x.pull (1 : Δ →ₜ* Γ)).zp.taylor μ = mapCoeff Δ (padicIntHom p A) μ := by
  refine RingHom.congr_fun (ringHom_ext' (F := (x.pull (1 : Δ →ₜ* Γ)).zp.taylor) (F' := mapCoeff Δ (padicIntHom p A))
    (maximalIdeal (Iwasawa A Δ)) (PComplete.mem_maximalIdeal p _) (fun g => ?_) (fun a => ?_) fun g => ?_) μ
  · rw [Iwasawa.maximalIdeal_eq, mem_adicIdeal, map_sub, map_one, Pt.aug_taylor]
    simp [← Pt.coe_chr]
  · rw [Pt.taylor_algebraMap, mapCoeff_algebraMap]
    exact congrArg (algebraMap A _) (RingHom.congr_fun (padicIntHom_unique (((x.pull (1 : Δ →ₜ* Γ)).zp).comp (algebraMap ℤ_[p] _))) a)
  · simp [Pt.taylor_of]

theorem exists_unit_sub_mem {L : Type} [CommRing L] [IsLocalRing L] {J : Ideal L} (hJ : J ≠ ⊤) {a b : L}
    (h : Associated (Ideal.Quotient.mk J a) (Ideal.Quotient.mk J b)) : ∃ u : Lˣ, a - u * b ∈ J := by
  obtain ⟨v, hv⟩ := h.symm
  obtain ⟨u, hu⟩ := Ideal.Quotient.mk_surjective (v : L ⧸ J)
  have : Nontrivial (L ⧸ J) := Ideal.Quotient.nontrivial_iff.2 hJ
  have : IsLocalHom (Ideal.Quotient.mk J) := IsLocalHom.of_surjective _ Ideal.Quotient.mk_surjective
  obtain ⟨u', rfl⟩ : IsUnit u := isUnit_of_map_unit (Ideal.Quotient.mk J) u (hu ▸ v.isUnit)
  refine ⟨u', Ideal.Quotient.eq.1 ?_⟩
  rw [map_mul, hu, mul_comm, hv]

theorem fib_le [IsLocalRing A] : (maximalIdeal A).map (algebraMap A (Iwasawa A Γ)) ⊔ tors A Γ ≤ maximalIdeal (Iwasawa A Γ) := by
  rw [Iwasawa.maximalIdeal_eq]
  refine sup_le (Ideal.map_le_iff_le_comap.2 fun a ha => ?_) (augIdeal_le.2 fun g _ => of_sub_one_mem_adicIdeal _ g)
  rw [Ideal.mem_comap, mem_adicIdeal]; simpa using ha

theorem pt_prime [IsLocalRing A] (x : Pt O Γ A) : x.centre.IsPrime := Ideal.comap_isPrime _ _
end Points

open Polynomial in
theorem roots_of_residue {A : Type} [CommRing A] [IsLocalRing A] [IsAdicComplete (maximalIdeal A) A] {m : ℕ} {f : A[X]}
    (hd : f.natDegree ≤ m) (h0 : f.coeff 0 = 1) (c : Fin m → ResidueField A) (hc : Function.Injective c) (hn : ∀ k, c k ≠ 0)
    (e : f.map (residue A) = ∏ k, (1 - C (c k) * X)) :
    ∃ r : Fin m → A, (∀ k, residue A (r k) = c k) ∧ f = ∏ k, (1 - C (r k) * X) := by
  have eP : f.map (residue A) = C (∏ k, -c k) * ∏ k, (X - C (c k)⁻¹) := by
    rw [e, map_prod, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun k _ => by
      rw [mul_sub, ← C_mul, neg_mul, mul_inv_cancel₀ (hn k), map_neg, map_neg, map_one]; ring
  have hQ : (∏ k, (X - C (c k)⁻¹)).Monic := monic_prod_of_monic _ _ fun k _ => monic_X_sub_C _
  have hQd : (∏ k, (X - C (c k)⁻¹)).natDegree = m := by
    rw [natDegree_prod_of_monic _ _ fun k _ => monic_X_sub_C _]; simp
  have hm : residue A (f.coeff m) = ∏ k, -c k := by
    rw [← coeff_map, eP, coeff_C_mul]
    have := hQ.coeff_natDegree
    rw [hQd] at this
    rw [this, mul_one]
  have hn' : (∏ k, -c k) ≠ 0 := Finset.prod_ne_zero_iff.2 fun k _ => neg_ne_zero.2 (hn k)
  obtain ⟨u, hu⟩ : IsUnit (f.coeff m) := residue_ne_zero_iff_isUnit _ |>.1 (hm ▸ hn')
  have hfd : f.natDegree = m := hd.antisymm (le_natDegree_of_ne_zero (hu ▸ u.ne_zero))
  let g : A[X] := C (↑u⁻¹ : A) * f
  have gc : g.coeff m = 1 := by simp only [g, coeff_C_mul, ← hu]; exact u.inv_mul
  have gd : g.natDegree ≤ m := (natDegree_C_mul_le _ _).trans hd
  have gm : g.Monic := monic_of_natDegree_le_of_coeff_eq_one m gd gc
  have eg : g.map (residue A) = ∏ k, (X - C (c k)⁻¹) := by
    simp only [g, Polynomial.map_mul, map_C, eP, ← mul_assoc, ← C_mul]
    rw [← hm, ← hu, ← map_mul, u.inv_mul, map_one, C_1, one_mul]
  have hensel : ∀ k, ∃ s, g.IsRoot s ∧ residue A s = (c k)⁻¹ := fun k => by
    obtain ⟨s₀, hs₀⟩ := residue_surjective (R := A) (c k)⁻¹
    have v : residue A (g.eval s₀) = 0 := by
      rw [← eval₂_at_apply, ← eval_map, eg, hs₀, eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ k) (by simp)
    have d : IsUnit (Ideal.Quotient.mk (maximalIdeal A) (g.derivative.eval s₀)) := by
      refine ((residue_ne_zero_iff_isUnit _).1 ?_).map _
      rw [← eval₂_at_apply, ← eval_map, ← derivative_map, eg, hs₀]
      refine (separable_prod_X_sub_C_iff.2 fun a b hab => hc (inv_injective hab)).eval₂_derivative_ne_zero (RingHom.id _) ?_
      rw [eval₂_id, eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ k) (by simp)
    obtain ⟨s, hs, h⟩ := HenselianRing.is_henselian (I := maximalIdeal A) g gm s₀ ((residue_eq_zero_iff _).1 v) d
    exact ⟨s, hs, (Ideal.Quotient.eq.2 h).trans hs₀⟩
  choose s hs hr using hensel
  have co : Pairwise fun i j => IsCoprime (X - C (s i)) (X - C (s j)) := fun i j ne => by
    refine isCoprime_X_sub_C_of_isUnit_sub ((residue_ne_zero_iff_isUnit _).1 ?_)
    rw [map_sub, hr, hr, sub_ne_zero]
    exact fun h => ne (hc (inv_injective h))
  have sm : (∏ k, (X - C (s k))).Monic := monic_prod_of_monic _ _ fun k _ => monic_X_sub_C _
  have dvd : (∏ k, (X - C (s k))) ∣ g := Fintype.prod_dvd_of_coprime co fun k => dvd_iff_isRoot.2 (hs k)
  have eq : g = ∏ k, (X - C (s k)) := eq_of_monic_of_dvd_of_natDegree_le sm gm dvd (by
    rw [natDegree_prod_of_monic _ _ fun k _ => monic_X_sub_C _]; simpa using gd)
  have su (k) : IsUnit (s k) := (residue_ne_zero_iff_isUnit _).1 (by rw [hr]; exact inv_ne_zero (hn k))
  choose v hv using su
  refine ⟨fun k => ↑(v k)⁻¹, fun k => ?_, ?_⟩
  · refine mul_left_cancel₀ (inv_ne_zero (hn k)) ?_
    rw [inv_mul_cancel₀ (hn k), ← hr k, ← map_mul, ← hv k, Units.mul_inv, map_one]
  · have ef : f = C ((u : A) * ∏ k, -s k) * ∏ k, (1 - C (↑(v k)⁻¹ : A) * X) := by
      rw [map_mul, map_prod, mul_assoc, ← Finset.prod_mul_distrib]
      have : f = C (u : A) * g := by simp only [g, ← mul_assoc, ← C_mul, u.mul_inv, C_1, one_mul]
      refine this.trans (congrArg _ (eq.trans (Finset.prod_congr rfl fun k _ => ?_)))
      rw [mul_sub, ← mul_assoc, ← C_mul, neg_mul, ← hv k, Units.mul_inv, map_neg, map_neg, map_one]; ring
    have one : (u : A) * ∏ k, -s k = 1 := by
      have := congrArg (Polynomial.eval 0) ef
      simpa [← coeff_zero_eq_eval_zero, h0, eval_prod] using this.symm
    conv_lhs => rw [ef, one, C_1, one_mul]

section Levels
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {S T : F.Lev} {N : ℕ} {O A : Type} [CommRing O] [IsCoef p O]
  [CommRing A] [IsLocalRing A]

theorem toCl_eq_one {w : Place p} (hw : w ∉ S) {g : F.G} (hg : ↑g ∈ w.I) : S.toCl g = 1 :=
  (QuotientGroup.eq_one_iff g).2 (Subgroup.mem_sInf.2 fun _ h => h.2.2.2 w hw hg)

theorem frob_notMem {𝔭 : Ideal S.Λ} {w : Place p} (hw : w ∉ S) {φ : F.G} (hφ : w.IsFrob F.G φ) (hs : ¬ S.Collides 𝔭 w) :
    of ℤ_[p] (S.toCl φ) - 1 ∉ 𝔭 := fun m => hs fun g hg => by
  let K : Subgroup F.G := (Sd.ch 𝔭).ker.comap S.toCl.toMonoidHom
  have : IsClosed (K : Set F.G) := (Sd.isClosed_ker 𝔭).preimage S.toCl.continuous
  obtain ⟨g', hg', e⟩ := hφ.D_le (H := K.map F.G.subtype) (F.K.isClosed.isClosedMap_subtype_val _ this)
    (fun x hx => ⟨⟨x, hx.2⟩, (show ⟨x, hx.2⟩ ∈ K from (congrArg (Sd.ch 𝔭) (toCl_eq_one hw (g := ⟨x, hx.2⟩) hx.1)).trans (map_one _)), rfl⟩)
    ⟨φ, Sd.character_eq_one_iff_sub_one_mem.2 m, rfl⟩ (show (g : 𝔾 p) ∈ w.D ⊓ F.G from ⟨hg, g.2⟩)
  obtain rfl : g' = g := Subtype.ext e
  exact Sd.character_eq_one_iff_sub_one_mem.1 hg'

theorem tor_eq_prod (t : T.Tor N) : t = ∏ i, T.emb i (t i) := (Finset.univ_prod_mulSingle t).symm

theorem centre_eq_upSeed (hS : S.HasSplitArtinAndInjectiveUnits) (h : S ≤ T) {x : Pt O (T.Tor N) A} (hx : T.eis O N ≤ x.centre) (hu : T.Unr S x) :
    x.centre = upSeed h (x.pull (S.toTor T N le_rfl)).centre := by
  have m (a) : Lev.lower h (T.art (S.mapH T le_rfl a)) = S.art a := S.map_art_mapH_eq_art h a
  have k (i) (a : T.H) : Sd.ch x.centre (T.emb i (S.mapH T le_rfl (S.sec (Lev.lower h (T.art a))))) = Sd.ch x.centre (T.emb i a) := by
    rw [← div_eq_one, ← map_div, ← map_div, Sd.character_eq_one_iff_sub_one_mem]
    exact hu.sub_one_mem h hx i (by rw [map_div, map_div, m, hS.artin_section, div_self'])
  ext μ
  rw [Pt.centre_pull]
  refine Iff.trans ?_ (Iff.trans Ideal.mem_comap Ideal.mem_comap).symm
  rw [push_push]
  conv_lhs => rw [← push_id (A := O) μ]
  refine Sd.push_mem_congr (fun t => ?_) μ
  conv_lhs => rw [ContinuousMonoidHom.id_toFun, tor_eq_prod t]
  conv_rhs => rw [tor_eq_prod t]
  simp only [ContinuousMonoidHom.comp_toFun, map_prod, torMap_emb, k]

theorem lower_lower {U : F.Lev} (h : S ≤ T) (h' : T ≤ U) (c : U.LevelClassGroup) : Lev.lower h (Lev.lower h' c) = Lev.lower (h.trans h') c := by
  obtain ⟨g, rfl⟩ := toCl_surjective _ _ c
  rw [Sd.lower_toCl, Sd.lower_toCl, Sd.lower_toCl]

theorem lower_self (c : T.LevelClassGroup) : Lev.lower (le_refl T) c = c := by
  obtain ⟨g, rfl⟩ := toCl_surjective _ _ c
  exact Sd.lower_toCl _ g

theorem over_map [PComplete p A] {x : Pt O (S.Tor N) A} (hx : S.Near x) {𝔰 : Ideal (S.𝔸 O N)} (le : x.centre ≤ 𝔰)
    (Γ : Type) [CommGroup Γ] [TopologicalSpace Γ] [IsFiniteZpModule p Γ] : S.Over 𝔰 (x.map (algebraMap A (Iwasawa A Γ))) :=
  ⟨(hx.iwasawa Γ).complete, fun a ha => (not_not.1 fun h => ha (le h) : IsUnit (x a)).map (algebraMap A (Iwasawa A Γ))⟩

theorem residue_chr_ne {n : ℕ} {x : Pt O (S.Tor n) A} {w : Place p} (hw : w ∉ S) {φ : F.G} (hφ : w.IsFrob F.G φ)
    (hs : ∀ 𝔭 ∈ quots S x.centre, ¬ S.Collides 𝔭 w) {k j : Fin n} (ne : k ≠ j) :
    residue A (x.chr (S.glob k (S.toCl φ)) : A) ≠ residue A (x.chr (S.glob j (S.toCl φ)) : A) := fun e => by
  refine frob_notMem hw hφ (hs _ (ratios_mem_quots ne)) ?_
  rw [Sd.mem_ratios, map_sub, map_one, mapCoeff_of, map_sub, map_one, push_of]
  change x (of O _ - 1) ∈ maximalIdeal A
  rw [← residue_eq_zero_iff, map_sub, map_one, ← Pt.coe_chr, map_sub, map_one, sub_eq_zero]
  change residue A ((x.chr (S.glob k (S.toCl φ) / S.glob j (S.toCl φ))) : A) = 1
  rw [map_div, div_eq_mul_inv, Units.val_mul, map_mul, e, ← map_mul, Units.mul_inv, map_one]

end Levels

end ArtinAllFields.BaseChange₃.KatzExpansion
