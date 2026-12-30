import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.CompactGroupLifts.StepStatements

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg
open scoped Classical ComplexConjugate

namespace GeneralLinearForms.Local
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Main.Top

theorem Slices.cut {H : Type} [Group H] [TopologicalSpace H] (X : Slices H) (χ : H →* ℂ) (d : ℕ+) (c : ℂ) (P : ℕ+ → C(H, ℂ))
    (hP : ∀ j, ∀ u ∈ X.T (d * j), P j u = if χ u = c ^ (j : ℕ) then 1 else 0) :
    ∃ X' : Slices H, ∀ j φ, X'.E j φ = ((d : ℕ) : ℂ)⁻¹ * X.E (d * j) (P j * φ) := by
  refine ⟨⟨fun j => {u | u ∈ X.T (d * j) ∧ χ u = c ^ (j : ℕ)}, fun j => ((d : ℕ) : ℂ)⁻¹ • (X.E (d * j)).comp (LinearMap.mulLeft ℂ (P j)),
    fun j m u h => ⟨mul_assoc d j m ▸ X.pow _ m u h.1, by rw [map_pow, h.2, ← pow_mul, PNat.mul_coe]⟩, fun j φ h => ?_, fun j φ h u hu => ?_⟩, fun _ _ => rfl⟩
  · refine mul_eq_zero_of_right _ (X.zero _ (P j * φ) fun u hu => ?_)
    rw [ContinuousMap.mul_apply, hP j u hu]
    split_ifs with e
    · rw [h u ⟨hu, e⟩, mul_zero]
    · exact zero_mul _
  · replace h : X.E (d * j) (P j * (φ * star φ)) = 0 := (mul_eq_zero.1 h).resolve_left (by simp)
    have z := X.zero (d * j) (P j * φ * star (P j * φ) - P j * (φ * star φ)) fun u hu => by
      simp only [ContinuousMap.sub_apply, ContinuousMap.mul_apply, ContinuousMap.star_apply, hP j u hu]
      split_ifs <;> simp
    rw [map_sub, h, sub_zero] at z
    simpa [hP j u hu.1, hu.2] using X.faith _ _ z u hu.1

variable {K : Type} [Field K] [NumberField K] {R : Sys K → Prop} (Λ : Level K R)

def IsPlaceWeighting (E : C(Λ.H, ℂ) →ₗ[ℂ] ℂ) (V : Finset (Pl K)) (n : Pl K → ℕ) (ψ : C(Λ.H, ℂ)) (c : Pl K → ℂ) : Prop :=
  ∀ φ γ, Tr Λ φ γ → IsWeaklyAutomorphic γ → E (ψ * φ) = ∑ w ∈ V, c w * FunctorialLifts₂.ps (n w) (lr γ w)

variable {Λ} in
theorem IsPlaceWeighting.prod (t : TraceSystemRules Λ) (l : LrTw K) {E V n ψ c} (h : IsPlaceWeighting Λ E V n ψ c) {χ e} (he : Chr e) (hχ : Tr Λ χ (ch e)) (a : Pl K → ℂ) (s : Finset (Pl K)) :
    IsPlaceWeighting Λ E V n (ψ * ∏ x ∈ s, (χ - .const _ (a x))) fun w => c w * ∏ x ∈ s, (e w ^ n w - a x) := by
  induction s using Finset.induction_on with
  | empty => simpa using h
  | insert x s hx ih =>
    intro φ γ h1 h2
    have e1 : (fun v => ten (ch e v) (γ v)) = tw γ e := funext fun v => by simp [ten, ch, tw, mul_comm]
    have a1 := ih _ _ (e1 ▸ t.mul _ _ _ _ hχ h1) (((cuspidalSumRulesImplication_holds (dirichletMeanRulesImplication_holds s_chr) s_chr K).tw ∅ γ e he).1 h2)
    have e2 : ∀ Q : C(Λ.H, ℂ), ψ * ((χ - .const _ (a x)) * Q) * φ = ψ * Q * (χ * φ) - a x • (ψ * Q * φ) := fun Q => by
      ext u; simp; ring
    simp only [Finset.prod_insert hx]
    rw [e2, map_sub, map_smul, a1, ih _ _ h1 h2, l γ e h2 he, smul_eq_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun w _ => ?_
    simp only [FunctorialLifts₂.ps, tw, Multiset.map_map, Function.comp, mul_pow, Multiset.sum_map_mul_right]
    ring

theorem s_place : St_place := by
  intro lt st cmp K _ _ R Λ X hX lr1 li hR v
  have t := st K R Λ
  have l := ((lt K).2 lr1).1
  have dg := s_deg (dirichletMeanRulesImplication_holds s_chr) K
  have cr := s_chr K
  have pos : ∀ w : Pl K, 0 < primeDegreeK w := fun w => (dg.deg w).1 ▸ Ideal.inertiaDeg_pos _ _
  obtain ⟨ε, hε⟩ := rational_places_aux_one
  obtain ⟨p, hp⟩ := ε.surjective (v.under (𝓞 ℚ))
  obtain ⟨V, -, hV⟩ := dg.fib (ε p)
  have eV : {w : Pl K | ((p : ℕ) : 𝓞 K) ∈ w.asIdeal} = V := Set.ext fun w => (dg.mem p _ (((hε p).2 p).1.2 dvd_rfl) w).trans (hV w).symm
  obtain ⟨κ, ⟨κ1, fr⟩, hκ⟩ := s_ComplexPlaces_St_hkG K V primeDegreeK fun w _ => pos w
  have cκ : Chr κ := (hκ 1).imp fun _ h w _ => by simpa [ch] using h w
  obtain ⟨χ, tχ, χ1, χm⟩ := t.chr κ (hR κ cκ)
  have tχ' : Tr Λ (star χ) (ch κ⁻¹) := by
    convert t.star _ _ tχ
    funext w
    simp [ch, cj, inv_eq_conj (κ1 w)]
  let W : ℕ+ → Finset (Pl K) := fun k => V.filter (primeDegreeK · ∣ k)
  let x : ℕ+ → Pl K → ℂ := fun k w => κ w ^ ((k : ℕ) / primeDegreeK w)
  have w1 : ∀ k : ℕ+, IsPlaceWeighting Λ ((X p).E k) (W k) ((k : ℕ) / primeDegreeK ·) 1 (primeDegreeK ·) := fun k φ γ h1 h2 => by
    rw [one_mul, cmp _ _ (li γ h2).1 (hX φ γ h1).1 ((hX φ γ h1).2.mono fun p h j => (h j).trans ((lt K).1 γ p j).symm) p k, (li γ h2).2, (lt K).1,
      sm, eV, finsum_mem_coe_finset, Finset.sum_filter]
  have val : ∀ k, ∀ u ∈ (X p).T k, ∃ w ∈ W k, χ u = x k w := fun k u hu => by
    have := (((w1 k).prod t l cκ tχ (x k) (W k)).prod t l (cr.inv _ cκ) tχ' (fun w => conj (x k w)) (W k)) 1 _ t.one
      (IsUnimodularCuspidalOff.wa (S := ∅) ⟨cr.one, by simp [ch]⟩)
    rw [Finset.sum_eq_zero fun w hw => mul_eq_zero_of_left (mul_eq_zero_of_left (mul_eq_zero_of_right _ (Finset.prod_eq_zero hw (sub_self _))) _) _,
      one_mul, mul_one] at this
    simpa [Finset.prod_eq_zero_iff, sub_eq_zero] using (X p).faith k (∏ w ∈ W k, (χ - .const _ (x k w))) (by convert this; ext; simp) u hu
  let d : ℕ+ := ⟨_, pos v⟩
  have dv : ∀ j : ℕ+, ((d * j : ℕ+) : ℕ) / primeDegreeK v = j := fun j => Nat.mul_div_cancel_left _ (pos v)
  have vW : ∀ j, v ∈ W (d * j) := fun j => Finset.mem_filter.2 ⟨(hV v).2 hp.symm, dvd_mul_right _ _⟩
  let N : ℕ+ → ℂ := fun j => ∏ w ∈ (W (d * j)).erase v, (κ v ^ (j : ℕ) - x (d * j) w)
  have N0 : ∀ j, N j ≠ 0 := fun j => Finset.prod_ne_zero_iff.2 fun w hw => sub_ne_zero.2 fun e => by
    obtain ⟨ne, hw⟩ := Finset.mem_erase.1 hw
    obtain ⟨hw, dw⟩ := Finset.mem_filter.1 hw
    refine fr v ((hV v).2 hp.symm) w hw ne.symm (isOfFinOrder_iff_pow_eq_one.2 ⟨j, j.pos, ?_⟩)
    rw [div_pow, ← pow_mul', pow_mul, e, ← pow_mul, ← pow_mul, Nat.div_mul_cancel dw]
    exact div_self (pow_ne_zero _ (norm_ne_zero_iff.1 (by simp [κ1])))
  obtain ⟨X', hX'⟩ := (X p).cut ⟨⟨χ, χ1⟩, χm⟩ d (κ v) (fun j => (N j)⁻¹ • ∏ w ∈ (W (d * j)).erase v, (χ - .const _ (x (d * j) w))) fun j u hu => by
    have : (∏ w ∈ (W (d * j)).erase v, (χ - .const _ (x (d * j) w))) u = ∏ w ∈ (W (d * j)).erase v, (χ u - x (d * j) w) := by simp
    rw [ContinuousMap.smul_apply, this, smul_eq_mul]
    split_ifs with e
    · rw [show χ u = _ from e, inv_mul_cancel₀ (N0 j)]
    · obtain ⟨w, hw, e'⟩ := val _ u hu
      refine mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_erase.2 ⟨?_, hw⟩) (sub_eq_zero.2 e'))
      rintro rfl
      exact e (e'.trans (congrArg (κ w ^ ·) (dv j)))
  refine ⟨X', fun φ γ h1 h2 j => ?_⟩
  have := (w1 (d * j)).prod t l cκ tχ (x (d * j)) ((W (d * j)).erase v) φ γ h1 h2
  rw [one_mul, Finset.sum_eq_single_of_mem v (vW j) fun w hw ne =>
    mul_eq_zero_of_left (mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_erase.2 ⟨ne, hw⟩) (sub_self _))) _] at this
  rw [hX', smul_mul_assoc, map_smul, this, smul_eq_mul]
  simp only [dv]
  have := N0 j
  have : (primeDegreeK v : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (pos v).ne'
  change (primeDegreeK v : ℂ)⁻¹ * ((N j)⁻¹ * (primeDegreeK v * N j * _)) = _
  field_simp

end GeneralLinearForms.Local
