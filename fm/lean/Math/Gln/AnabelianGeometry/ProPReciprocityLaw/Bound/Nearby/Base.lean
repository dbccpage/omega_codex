import Gln.AnabelianGeometry.ProPReciprocityLaw.Bound.Nearby.Point
import Gln.AbelianVarieties.MumfordTate.TateForms.GaloisRepresentations.TorsionTower.ValueHomomorphism

set_option autoImplicit false

open MvPolynomial NumberField MumfordTateTateForms.LG MumfordTateTateForms.LG.Raw

namespace MainClauses.AnabelianReciprocity.ProP.Bound.Nearby

variable {𝔉 : MumfordTateTateForms.LG.Families}

open Approximate

variable {K₀ K : IntermediateField ℚ ℂ} {n g l p : ℕ} [Fact p.Prime] {Φ : Raw K₀ n g}
  {S : Subring (BaseFunction Φ)} {io : ℂ →+* ℂ_[p]} {z : Fin n → ℂ} {x x' : Fin n → ℂ_[p]} {ε : ℝ}

def coordinates (hS : Pol Φ K ≤ S) (i : Fin n) : S := ⟨yy Φ i, hS (coordinate_mem_polynomialSubring i)⟩

theorem subtype_comp_eval₂Hom (hS : Pol Φ K ≤ S) :
    S.subtype.comp (eval₂Hom (Int.castRingHom S) (coordinates hS)) =
      eval₂Hom (Int.castRingHom (BaseFunction Φ)) (yy Φ) :=
  ringHom_ext (by simp) (by simp [coordinates])

theorem isIntegralElem_coordinates (hS : Pol Φ K ≤ S) {f : S} (hf : IsIntegral (Pol Φ K) f.1) :
    (eval₂Hom (Int.castRingHom S) (coordinates hS)).IsIntegralElem f := by
  refine .of_map (g := S.subtype) Subtype.val_injective ?_
  rw [subtype_comp_eval₂Hom]
  let := (eval₂Hom (Int.castRingHom (BaseFunction Φ)) (yy Φ)).toAlgebra
  have hP : Pol Φ K ≤ (integralClosure (MvPolynomial (Fin n) ℤ) (BaseFunction Φ)).toSubring :=
    pol_ind (fun c hc => (mem_localizedIntegers_one_iff.1 hc).2.map_of_comp_eq (Int.castRingHom _) (cst Φ)
      (RingHom.ext_int _ _)) fun i => by
        rw [← eval₂Hom_X' (Int.castRingHom (BaseFunction Φ)) (yy Φ) i]
        exact RingHom.isIntegralElem_map _
  exact isIntegral_trans (R := MvPolynomial (Fin n) ℤ)
    (A := integralClosure (MvPolynomial (Fin n) ℤ) (BaseFunction Φ)) _
    (hf.map_of_comp_eq (Subring.inclusion hP) (RingHom.id _) rfl)

theorem isNoetherianRing_regK (Φ : Raw K₀ n g) (K : IntermediateField ℚ ℂ) [NumberField K] :
    IsNoetherianRing (RegK Φ K) := by
  let c : 𝓞 K →+* RegK Φ K :=
    ((cst Φ).comp ((algebraMap K ℂ).comp (algebraMap (𝓞 K) K))).codRestrict _ fun c =>
      pol_le (cst_pol (mem_localizedIntegers_one_iff.2 ⟨c.1.2, c.isIntegral_coe.algebraMap⟩))
  let e := eval₂Hom c (Sum.elim (coordinates pol_le) ![⟨_, a_mem⟩, ⟨_, inv_mem_regularFunctions⟩, ⟨_, bi_mem⟩])
  have hX i : _ ∈ ((RegK Φ K).subtype.comp e).range :=
    ⟨X i, congrArg Subtype.val (eval₂Hom_X' _ _ i)⟩
  have h : RegK Φ K ≤ ((RegK Φ K).subtype.comp e).range := by
    refine reg_le (pol_ind (fun a ha => ?_) fun i => hX (.inl i)) (hX (.inr 0)) (hX (.inr 1))
      (hX (.inr 2))
    obtain ⟨hK, hint⟩ := mem_localizedIntegers_one_iff.1 ha
    exact ⟨C ⟨⟨a, hK⟩, (isIntegral_algebraMap_iff (A := K) (B := ℂ)).1 hint⟩,
      congrArg Subtype.val (eval₂Hom_C _ _ _)⟩
  exact isNoetherianRing_of_surjective _ _ e fun f => (h f.2).imp fun _ => Subtype.ext

theorem norm_aeval_sub_le (hx : ∀ i, ‖x i‖ ≤ 1) (hx' : ∀ i, ‖x' i‖ ≤ 1) (h0 : 0 ≤ ε)
    (hε : ∀ i, ‖x' i - x i‖ ≤ ε) (P : MvPolynomial (Fin n) ℤ) : ‖aeval x' P - aeval x P‖ ≤ ε := by
  induction P using MvPolynomial.induction_on with
  | C c => simpa using h0
  | add P Q hP hQ => rw [map_add, map_add, add_sub_add_comm]; exact norm_add_le_of_le hP hQ
  | mul_X P i hP =>
    convert Approximate.norm_add_le_of_le (norm_mul_le_of_le_one hP (hx' i))
      (norm_mul_le_of_le_one (hε i) (norm_aeval_le_one hx P)) using 2
    simp only [map_mul, aeval_X]
    ring

theorem norm_evS_sub_le {c : Fin n → ℂ_[p]} {F : MvPowerSeries (Fin n) ℂ_[p]} (hF : F ∈ IntS p n)
    (hx : ∀ i, ‖x i - c i‖ < 1) (hx' : ∀ i, ‖x' i - c i‖ < 1) (h0 : 0 ≤ ε)
    (hε : ∀ i, ‖x' i - x i‖ ≤ ε) :
    ‖evS (fun i => x' i - c i) F - evS (fun i => x i - c i) F‖ ≤ ε := by
  rw [evS, evS, ← ((polynomialGrowth_of_mem_integralSeries hF).summable hx').tsum_sub ((polynomialGrowth_of_mem_integralSeries hF).summable hx)]
  refine IsUltrametricDist.norm_tsum_le_of_forall_le fun d => ?_
  rw [← mul_sub, mul_comm]
  refine norm_mul_le_of_le_one ?_ (mem_intS.1 hF d)
  simpa only [map_prod, map_pow, aeval_X] using norm_aeval_sub_le (fun i => (hx i).le)
    (fun i => (hx' i).le) h0 (fun i => by simpa using hε i) (∏ i, X i ^ d i)

theorem near_point (A : Approximation x) (hx : Φ.Near io z x) (j : ℕ) : Φ.Near io z (A.point j) :=
  fun i => near_trans (A.norm_sub_lt_one j i) (hx i)

theorem norm_le_one_of_near (hg : Φ.Good io z) (hx : Φ.Near io z x) (i : Fin n) : ‖x i‖ ≤ 1 :=
  norm_le_one_of_norm_sub_le (hg.2.1 i) (hx i).le

theorem comp_coordinates (hΦ : Φ.Fam l) (hz : z ∈ Φ.T) (hS : Pol Φ K ≤ S) {φ : S →+* ℂ_[p]}
    (hφ : ∀ f : S, φ f = Φ.val io z x (MumfordTateTateForms.LG.ext Φ f)) : φ ∘ coordinates hS = x :=
  funext fun i => by rw [Function.comp_apply, hφ, coordinates, value_extendZero_coordinate hΦ io hz]

theorem toRingEquiv_mem_fixing {ι : K →+* ℂ_[p]} (hι : ∀ y : K, ι y = io y)
    (τ : ℂ_[p] ≃ₐ[Φ.Kx io K z x] ℂ_[p]) : τ.toRingEquiv ∈ fixing ι x :=
  ⟨fun y => τ.commutes ⟨_, IntermediateField.subset_adjoin _ _ (.inr (.inl ⟨y, y.2, (hι y).symm⟩))⟩,
    fun i => τ.commutes ⟨_, IntermediateField.subset_adjoin _ _ (.inr (.inr ⟨i, rfl⟩))⟩⟩

theorem exists_encard_conjugates_le_mul (h : Std Φ K l) (hz : z ∈ Φ.T) (hg : Φ.Good io z)
    {ι : K →+* ℂ_[p]} (hι : ∀ y : K, ι y = io y) :
    ∃ D : ℕ, ∀ x, Φ.Near io z x → ∀ (X : Type) (ψ : X → ℂ_[p]), (conjugates ι x ψ).encard ≤
      D * (Set.range fun τ : ℂ_[p] ≃ₐ[Φ.Kx io K z x] ℂ_[p] => ⇑τ ∘ ψ).encard := by
  obtain ⟨k, -, P, -, hP, ha, -⟩ := a_root h
  let w (o : Option (Fin n)) : RegK Φ K := o.elim (Φ.b ^ k * ⟨_, a_mem⟩) (coordinates pol_le)
  obtain ⟨D, hD⟩ := exists_encard_conjugates_le (g := w) ι fun o =>
    isIntegralElem_coordinates pol_le (by
      cases o with
      | none => exact ⟨P, hP, ha⟩
      | some i => exact isIntegral_algebraMap (x := (⟨_, coordinate_mem_polynomialSubring i⟩ : Pol Φ K)))
  refine ⟨D, fun x hx X ψ => ?_⟩
  obtain ⟨φ, hφ⟩ := val_reg h io hz hg hx
  have hy := comp_coordinates h.fam hz pol_le fun f => (hφ f).1
  refine (encard_conjugates_le_mul (φ ∘ w) ψ).trans
    (mul_le_mul' (hy ▸ hD φ) (Set.encard_le_encard ?_))
  rintro _ ⟨τ, hτ, rfl⟩
  have hfix : Φ.Kx io K z x ≤
      (τ.toRingHom.eqLocusField (.id _)).toIntermediateField fun r => by simp := by
    refine IntermediateField.adjoin_le_iff.2 ?_
    rintro _ (rfl | ⟨y, hy, rfl⟩ | ⟨i, rfl⟩)
    · have := hτ.2 none
      simp only [w, Function.comp_apply, Option.elim, map_mul, map_pow, map_natCast] at this
      rw [(hφ _).1, val_res h.fam io hz] at this
      exact mul_left_cancel₀ (pow_ne_zero _ (Nat.cast_ne_zero.2 h.fam.toBase.b_dvd.2.1)) this
    · exact hι ⟨y, hy⟩ ▸ hτ.1 ⟨y, hy⟩
    · exact hy ▸ hτ.2 (some i)
  exact ⟨.ofRingEquiv (f := τ) fun y => hfix y.2, rfl⟩

end MainClauses.AnabelianReciprocity.ProP.Bound.Nearby
