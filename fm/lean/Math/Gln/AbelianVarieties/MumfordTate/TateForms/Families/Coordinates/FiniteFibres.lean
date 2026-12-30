import Gln.AbelianVarieties.MumfordTate.TateForms.Families.Coordinates.Defs
import Gln.AbelianVarieties.MumfordTate.TateForms.Families.TowerSizes.Main

open Complex Matrix Filter NumberField
noncomputable section
namespace MumfordTateTateForms.LU
open MumfordTateTateForms.LG MumfordTateTateForms.LG.Raw
variable {K₀ : IntermediateField ℚ ℂ} {n g l N t s : ℕ} {Φ : Raw K₀ n g} {K : IntermediateField ℚ ℂ}
theorem fib_finite (h : Std Φ K l) (F : Type) [Field F] (x : Fin n → F) : {φ : RegK Φ K →+* F | ∀ i, φ ⟨yy Φ i, pol_le (coordinate_mem_polynomialSubring i)⟩ = x i}.Finite := by
  classical
  haveI : FiniteDimensional ℚ K := h.fin
  haveI : NumberField K := @NumberField.mk K _ inferInstance h.fin
  let bs := NumberField.RingOfIntegers.basis K
  let ρ : 𝓞 K →+* ℂ := K.val.toRingHom.comp (algebraMap (𝓞 K) K)
  let e := fun j => ρ (bs j)
  have he : ∀ j, e j ∈ IntegersAwayFrom₂ K 1 := fun j => mem_localizedIntegers_one_iff.2 ⟨(algebraMap (𝓞 K) K (bs j)).2,
    (NumberField.RingOfIntegers.isIntegral_coe (bs j)).map K.val.toRingHom.toIntAlgHom⟩
  have hspan : ∀ c ∈ IntegersAwayFrom₂ K 1, ∃ z : _ → ℤ, c = ∑ j, (z j : ℂ) * e j := by
    intro c hc
    obtain ⟨hcK, hci⟩ := mem_localizedIntegers_one_iff.1 hc
    have hi : IsIntegral ℤ (⟨c, hcK⟩ : K) :=
      (isIntegral_algHom_iff K.val.toRingHom.toIntAlgHom (fun a b e => Subtype.ext e)).1 hci
    refine ⟨bs.repr (⟨⟨c, hcK⟩, hi⟩ : 𝓞 K), ?_⟩
    have e2 := congrArg ρ (bs.sum_repr (⟨⟨c, hcK⟩, hi⟩ : 𝓞 K))
    rw [map_sum] at e2
    simp only [map_zsmul, zsmul_eq_mul] at e2
    exact e2.symm
  have hint : ∀ j, ∃ P : Polynomial ℤ, P.Monic ∧ Polynomial.aeval (e j) P = 0 := fun j => by
    obtain ⟨p, hp, e0⟩ := (mem_localizedIntegers_one_iff.1 (he j)).2
    exact ⟨p, hp, by rw [Polynomial.aeval_def]; exact e0⟩
  choose P hPm hP0 using hint
  let ce : _ → RegK Φ K := fun j => ⟨cst Φ (e j), pol_le (cst_pol (he j))⟩
  obtain ⟨k, C, A, w, hAm, hA0, -⟩ := a_root h
  let θ : RegK Φ K := ⟨_, pow_mul_mem_regularRing k⟩
  let ι : Pol Φ K →+* RegK Φ K := Subring.inclusion pol_le
  have hb0 : (Φ.b : ℂ) ≠ 0 := by exact_mod_cast h.fam.b_dvd.2.1
  have hinv : ∀ (φ φ' : RegK Φ K →+* F) {u v : RegK Φ K}, u * v = 1 → φ u = φ' u → φ v = φ' v := by
    intro φ φ' u v e0 hu
    have h1 : φ u * φ v = 1 := by rw [← map_mul, e0, map_one]
    have h2 : φ' u * φ' v = 1 := by rw [← map_mul, e0, map_one]
    rw [← hu] at h2
    exact mul_left_cancel₀ (left_ne_zero_of_mul_eq_one h1) (h1.trans h2.symm)
  have agree : ∀ φ φ' : RegK Φ K →+* F, (∀ i, φ ⟨yy Φ i, pol_le (coordinate_mem_polynomialSubring i)⟩ = φ' ⟨yy Φ i, pol_le (coordinate_mem_polynomialSubring i)⟩) →
      (∀ j, φ (ce j) = φ' (ce j)) → ∀ f (hf : f ∈ Pol Φ K), φ ⟨f, pol_le hf⟩ = φ' ⟨f, pol_le hf⟩ := by
    intro φ φ' hy hc f hf
    have hcs : ∀ c ∈ IntegersAwayFrom₂ K 1, cst Φ c ∈ (φ.eqLocus φ').map (RegK Φ K).subtype := by
      intro c hc'
      obtain ⟨z, rfl⟩ := hspan c hc'
      rw [show cst Φ (∑ j, (z j : ℂ) * e j) = ∑ j, z j • (ce j).1 by simp [map_sum, zsmul_eq_mul, ce]]
      exact Subring.sum_mem _ fun j _ => Subring.zsmul_mem _ ((mem_map_sub (ce j)).2 (hc j)) _
    exact (mem_map_sub ⟨f, pol_le hf⟩).1
      (pol_ind hcs (fun i => (mem_map_sub (A := φ.eqLocus φ') ⟨yy Φ i, pol_le (coordinate_mem_polynomialSubring i)⟩).2 (hy i)) hf)
  have hext : ∀ φ φ' : RegK Φ K →+* F, (∀ i, φ ⟨yy Φ i, pol_le (coordinate_mem_polynomialSubring i)⟩ = φ' ⟨yy Φ i, pol_le (coordinate_mem_polynomialSubring i)⟩) →
      (∀ j, φ (ce j) = φ' (ce j)) → φ θ = φ' θ → φ = φ' := by
    intro φ φ' hy hc hθ
    have hP := agree φ φ' hy hc
    have hP' : Pol Φ K ≤ (φ.eqLocus φ').map (RegK Φ K).subtype := fun f hf => (mem_map_sub ⟨f, pol_le hf⟩).2 (hP f hf)
    have hb : cst Φ (Φ.b : ℂ)⁻¹ ∈ (φ.eqLocus φ').map (RegK Φ K).subtype :=
      (mem_map_sub ⟨_, bi_mem⟩).2 (hinv φ φ' (u := ⟨cst Φ (Φ.b : ℂ), pol_le (cst_pol (natCast_mem _ Φ.b))⟩)
        (Subtype.ext (by show cst Φ (Φ.b : ℂ) * cst Φ (Φ.b : ℂ)⁻¹ = 1; rw [← map_mul, mul_inv_cancel₀ hb0, map_one]))
        (hP _ (cst_pol (natCast_mem _ Φ.b))))
    have ha : (fun τ => Φ.a τ : BaseFunction Φ) ∈ (φ.eqLocus φ').map (RegK Φ K).subtype := by
      rw [a_eq h.fam k]; exact mul_mem (pow_mem hb k) ((mem_map_sub θ).2 hθ)
    have := reg_le hP' ha ((mem_map_sub ⟨_, inv_mem_regularFunctions⟩).2 (hinv φ φ' (bd_unit h) (hP _ (bd_mem h)))) hb
    exact RingHom.ext fun f => (mem_map_sub f).1 (this f.2)
  have affineRootPolynomial : ∀ (φ : RegK Φ K →+* F) j, Polynomial.aeval (φ (ce j)) (P j) = 0 := by
    intro φ j
    have h1 : Polynomial.aeval (ce j) (P j) = 0 := by
      refine (map_eq_zero_iff (RegK Φ K).subtype.toIntAlgHom (fun a b e0 => Subtype.ext e0)).1 ?_
      rw [← Polynomial.aeval_algHom_apply (RegK Φ K).subtype.toIntAlgHom]
      show Polynomial.aeval (cst Φ (e j)) (P j) = 0
      rw [show cst Φ (e j) = (cst Φ).toIntAlgHom (e j) from rfl, Polynomial.aeval_algHom_apply, hP0 j, map_zero]
    rw [show φ (ce j) = φ.toIntAlgHom (ce j) from rfl, Polynomial.aeval_algHom_apply, h1, map_zero]
  have ev0 : (A.map ι).eval θ = 0 := Subtype.ext ((by rw [Polynomial.eval_map]; exact Polynomial.hom_eval₂ A ι (RegK Φ K).subtype θ :
    ((A.map ι).eval θ).1 = Polynomial.aeval θ.1 A).trans hA0)
  have hθroot : ∀ φ : RegK Φ K →+* F, (A.map (φ.comp ι)).eval (φ θ) = 0 := fun φ => by
    rw [Polynomial.eval_map, ← Polynomial.hom_eval₂, ← Polynomial.eval_map, ev0, map_zero]
  have exists_place_above₆ : ∀ v : _ → F, {φ : RegK Φ K →+* F | (∀ i, φ ⟨yy Φ i, pol_le (coordinate_mem_polynomialSubring i)⟩ = x i) ∧ ∀ j, φ (ce j) = v j}.Finite := by
    intro v
    rcases Set.eq_empty_or_nonempty {φ : RegK Φ K →+* F | (∀ i, φ ⟨yy Φ i, pol_le (coordinate_mem_polynomialSubring i)⟩ = x i) ∧ ∀ j, φ (ce j) = v j}
      with h0 | ⟨ψ, hψ, hψv⟩
    · rw [h0]; exact Set.finite_empty
    refine Set.Finite.of_finite_image (f := fun φ : RegK Φ K →+* F => φ θ)
      ((A.map (ψ.comp ι)).roots.toFinset.finite_toSet.subset ?_) ?_
    · rintro _ ⟨φ, ⟨hφ, hφv⟩, rfl⟩
      have q : A.map (φ.comp ι) = A.map (ψ.comp ι) := by
        ext i
        rw [Polynomial.coeff_map, Polynomial.coeff_map]
        exact agree φ ψ (fun i => (hφ i).trans (hψ i).symm) (fun j => (hφv j).trans (hψv j).symm) _ (A.coeff i).2
      simp only [Finset.mem_coe, Multiset.mem_toFinset]
      rw [Polynomial.mem_roots (hAm.map _).ne_zero, Polynomial.IsRoot.def, ← q]
      exact hθroot φ
    · rintro φ ⟨hφ, hφv⟩ φ' ⟨hφ', hφv'⟩ e0
      exact hext φ φ' (fun i => (hφ i).trans (hφ' i).symm) (fun j => (hφv j).trans (hφv' j).symm) e0
  have hV : (Set.univ.pi fun j => {t : F | Polynomial.aeval t (P j) = 0}).Finite :=
    Set.Finite.pi fun j => ((P j).map (algebraMap ℤ F)).roots.toFinset.finite_toSet.subset fun t ht => by
      simp only [Finset.mem_coe, Multiset.mem_toFinset]
      rw [Polynomial.mem_roots ((hPm j).map _).ne_zero, Polynomial.IsRoot.def, Polynomial.eval_map_algebraMap]
      exact ht
  refine (hV.biUnion fun v _ => exists_place_above₆ v).subset fun φ hφ => ?_
  exact Set.mem_biUnion (x := fun j => φ (ce j)) (Set.mem_univ_pi.2 fun j => affineRootPolynomial φ j) ⟨hφ, fun j => rfl⟩
theorem tow' : AllF fun {_ n _} Φ K l _ => ∀ (p p' : ℕ) [Fact p.Prime] [Fact p'.Prime] (A : Set (Fin n → ℂ)) (B : Set (Fin n → ℂ_[p])) (B' : Set (Fin n → ℂ_[p'])),
    A.Finite → B.Finite → B'.Finite → ∀ᶠ C in atTop, ∀ ν ≠ 0, ∃ (X : Tow Φ K (l ^ ν)) (b : X.Frame (C * ν) (C * ν ^ 2)), Fintype.card X.G ≤ l ^ (C * ν) ∧
    (∀ m i α, X.Nice (C * ν) (C * ν * (α.degree + 1) * Nat.log 2 (α.degree + 2)) ⟨_, X.fibreDerivative_mem m i α⟩) ∧
    (∀ φ : X.S →+* ℂ, (fun i => φ (X.y i)) ∈ A → b.Tame X φ) ∧
    (∀ φ : X.S →+* ℂ_[p], (∀ f, ‖φ f‖ ≤ 1) → (fun i => φ (X.y i)) ∈ B → b.Tame X φ) ∧
    ∀ φ : X.S →+* ℂ_[p'], (∀ f, ‖φ f‖ ≤ 1) → (fun i => φ (X.y i)) ∈ B' → b.Tame X φ := by
  intro K₀ n g l _ Φ K hf le fin z p p' _ _ A B B' hA hB hB'
  have h : Std Φ K l := ⟨hf, le, fin⟩
  have fin_of : ∀ (F : Type) [NormedField F] (T : Set (Fin n → F)) (Q : (RegK Φ K →+* F) → Prop), T.Finite →
      {φ₀ : RegK Φ K →+* F | Q φ₀ ∧ (fun i => φ₀ ⟨yy Φ i, pol_le (coordinate_mem_polynomialSubring i)⟩) ∈ T}.Finite := fun F _ T Q hT =>
    (hT.biUnion fun x _ => fib_finite h F x).subset fun φ hφ => Set.mem_biUnion hφ.2 fun i => rfl
  have hSA := fin_of ℂ A (fun _ => True) hA
  have hSB := fin_of ℂ_[p] B (fun φ₀ => ∀ f, ‖φ₀ f‖ ≤ 1) hB
  have hSB' := fin_of ℂ_[p'] B' (fun φ₀ => ∀ f, ‖φ₀ f‖ ≤ 1) hB'
  obtain ⟨C₀, hC⟩ := torsionTower_holds K₀ n g l Φ K hf le fin z p p' hSA.toFinset hSB.toFinset hSB'.toFinset
    (fun φ hφ => (hSB.mem_toFinset.1 hφ).1) (fun φ hφ => (hSB'.mem_toFinset.1 hφ).1)
  refine Filter.eventually_atTop.2 ⟨C₀, fun C hC₀ ν hν => ?_⟩
  obtain ⟨X, b, c, t₁, t₂, t₃, t₄⟩ := hC ν hν
  have e₁ : C₀ * ν ≤ C * ν := Nat.mul_le_mul_right _ hC₀
  have e₂ : C₀ * ν ^ 2 ≤ C * ν ^ 2 := Nat.mul_le_mul_right _ hC₀
  refine ⟨X, b.mono h e₁ e₂, c.trans (Nat.pow_le_pow_right hf.b_dvd.1.pos e₁),
    fun m i α => (t₁ m i α).mono h e₁ (by gcongr), fun φ e => (t₂ φ (hSA.mem_toFinset.2 ⟨trivial, e⟩)).mono h e₁ e₂,
    fun φ hn e => (t₃ φ (hSB.mem_toFinset.2 ⟨fun f => hn _, e⟩)).mono h e₁ e₂,
    fun φ hn e => (t₄ φ (hSB'.mem_toFinset.2 ⟨fun f => hn _, e⟩)).mono h e₁ e₂⟩
end MumfordTateTateForms.LU
