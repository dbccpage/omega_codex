import Gln.Functoriality.SmallRank.PadicGroups.HyperspecialSubgroups.UnitsAreNorms
import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitaryGroups.UnitaryGroupDefs

open scoped NumberField TensorProduct WithZeroTopology
open IsDedekindDomain NumberField AutomorphyLiftingStatement Matrix WithZero

set_option linter.unusedSectionVars false

namespace DefiniteUnitaryGroup
section
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
  {B : Type} [DivisionRing B] [Algebra E B] [StarRing B] [StarModule E B] [FiniteDimensional E B]
  (C : AdConj E) {w : Pl E} (hw : conjPlace E w = w) {n : ℕ}

@[reducible] noncomputable def placeCompletionStarRing : StarRing (Ew E w) where
  star := cw C hw
  star_involutive := localConj_localConj₂ C hw hw
  star_mul x y := (map_mul _ x y).trans (mul_comm _ _)
  star_add := map_add _

@[reducible] noncomputable def localAlgebraStarRing : StarRing (LocalAlgebraAt B w) where
  star := localDagger C hw
  star_involutive := localDagger_localDagger C hw hw
  star_mul := localDagger_mul C hw
  star_add := map_add _

def DaggerIsConjTranspose (ψ : LocalAlgebraAt B w ≃ₐ[Ew E w] Matrix (Fin n) (Fin n) (Ew E w)) : Prop :=
  ∀ x, ψ (localDagger C hw x) = (ψ x)ᵀ.map (cw C hw)

theorem exists_moved : ∃ a : Ew E w, Valued.v a ≤ 1 ∧ cw C hw a ≠ a := by
  by_contra! h
  refine IsCMField.complexConj_ne_one E (AlgEquiv.ext fun e => ?_)
  have h' : ∀ a : 𝓞 E, IsCMField.complexConj E (algebraMap _ E a) = algebraMap _ E a := fun a => by
    have := h (algebraMap E _ (algebraMap _ E a)) (by rw [v_alg]; exact w.valuation_le_one a)
    rw [cw_algebraMap_eq_algebraMap_star] at this
    exact (algebraMap E (Ew E w)).injective this
  obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (A := 𝓞 E) e
  simp [h']

theorem loc_main (ho : Odd n) (hu : IsUnramifiedOverRat w) :
    (∀ _ : LocalAlgebraAt B w ≃ₐ[Ew E w] Matrix (Fin n) (Fin n) (Ew E w),
      ∃ ψ : LocalAlgebraAt B w ≃ₐ[Ew E w] Matrix (Fin n) (Fin n) (Ew E w), DaggerIsConjTranspose C hw ψ) ∧
    (∀ ψ : LocalAlgebraAt B w ≃ₐ[Ew E w] Matrix (Fin n) (Fin n) (Ew E w),
      (∀ x ∈ ordOf B ψ, localDagger C hw x ∈ ordOf B ψ) → ∃ ψ' : LocalAlgebraAt B w ≃ₐ[Ew E w] Matrix (Fin n) (Fin n) (Ew E w),
        DaggerIsConjTranspose C hw ψ' ∧ ordOf B ψ' = ordOf B ψ) ∧
    ∀ ψ ψ' : LocalAlgebraAt B w ≃ₐ[Ew E w] Matrix (Fin n) (Fin n) (Ew E w), DaggerIsConjTranspose C hw ψ → DaggerIsConjTranspose C hw ψ' →
      ∃ g, localDagger C hw g * g = 1 ∧ g * localDagger C hw g = 1 ∧ ∀ x, ψ' x = ψ (localDagger C hw g * x * g) := by
  let _ := placeCompletionStarRing C hw
  let _ := localAlgebraStarRing (B := B) C hw
  have : StarModule (Ew E w) (LocalAlgebraAt B w) := ⟨localDagger_smul C hw⟩
  obtain ⟨p, -, hp⟩ := hu
  rw [← v_alg, map_natCast] at hp
  have hv : ∀ x : Ew E w, Valued.v (star x) = Valued.v x := valuation_localConj C hw
  have hps : star (p : Ew E w) = p := star_natCast p
  have hf : Finite (IsLocalRing.ResidueField (w.adicCompletionIntegers E)) :=
    Nat.finite_of_card_ne_zero (by rw [card_res]; exact Ideal.absNorm_eq_zero_iff.not.2 w.ne_bot)
  obtain ⟨a, ha, ha'⟩ := exists_moved C hw
  obtain ⟨b, hb, hb'⟩ := res_ne hv hps hp hf ha ha'
  obtain ⟨β, hβ, hβ'⟩ := exists_beta hb hb'
  have hN := norm_onto hv hf (int_cpt w)
    (Valued.continuous_valuation_of_surjective (w.valuedAdicCompletion_surjective E)) (continuous_localConj C hw) hb hb'
  have hδ : star b - b ≠ 0 := by rintro h; simp [h] at hb'
  have hδ' : star (star b - b) = -(star b - b) := by simp
  have ho' : Odd (Fintype.card (Fin n)) := by simpa using ho
  have : Nonempty (Fin n) := ⟨⟨0, ho.pos⟩⟩
  refine ⟨fun ψ => ?_, fun ψ hψ => ?_, fun ψ ψ' h h' => std_conj ho' h h'⟩
  · obtain ⟨h, h1, h2, h3⟩ := exists_herm hδ hδ' ψ
    obtain ⟨x, hx⟩ := hN (p - 1) (by simp) (by
      rw [Valuation.map_sub_swap]; exact Valuation.map_one_sub_of_lt _ (hp ▸ exp_lt))
    obtain ⟨y, a, ⟨y, rfl⟩, h4, h5⟩ := herm_odd (p := (p : Ew E w)) (x := x) hβ (by rw [hx]; ring)
      (by rintro h; rw [h, map_zero] at hp; exact exp_ne_zero hp.symm) (norm_or hps hp hN) ho' h1 h2
    exact ⟨_, std_of h3 y h4 h5⟩
  · obtain ⟨ψ', h1, h2⟩ := std_of_stab hv hβ hβ' hN hδ hδ'
      (fun x hx => (fixed_val hps hp x hx).elim fun r h => ⟨_, h⟩) ψ hψ
    exact ⟨ψ', h1, Set.ext h2⟩

theorem exists_localUnitarySubgroup_component_eq (a : LocalAlgebraAt B w) (h : localDagger C hw a * a = 1) (h' : a * localDagger C hw a = 1) :
    ∃ g ∈ LocalUnitarySubgroup₂ B C w, pr B w g.1.1 = a := by
  have h1 : pr B w (1 + singleAdelicAlgebra w (a - 1)) = a := by simp [-map_sub]
  have h2 : ∀ u, u ≠ w → pr B u (1 + singleAdelicAlgebra w (a - 1)) = 1 := fun u hu => by
    simp [-map_sub, pr_singleAdelicAlgebra_ne hu]
  obtain ⟨g, hg⟩ := exists_G C (1 + singleAdelicAlgebra w (a - 1)) fun u => by
    by_cases hu : u = w
    · subst hu
      have : ∀ u' (e : conjPlace E u' = u), u' = u → localDagger C e (pr B u' (1 + singleAdelicAlgebra u (a - 1))) = localDagger C hw a := by
        rintro _ _ rfl; rw [h1]
      rw [this _ _ hw, h1]; exact ⟨h, h'⟩
    · rw [h2 u hu, h2 _ fun e => hu (cPl_inj (e.trans hw.symm)), localDagger_one]; simp
  exact ⟨g, (mem_localUnitarySubgroup_iff₂ C).2 fun u hu _ => by rw [hg, h2 u hu], by rw [hg, h1]⟩

theorem pr_inv (g : FiniteAdelicUnitaryGroup₄ B C) : pr B w (g⁻¹).1.1 = localDagger C hw (pr B w g.1.1) := by
  rw [← dagger_eq_inv_of_unitary, pr_dagger_eq_localDagger C hw]

theorem Hyp.std (ho : Odd n) (hu : IsUnramifiedOverRat w) {H} (h : Hyp B n C w H) :
    ∃ ψ : LocalAlgebraAt B w ≃ₐ[Ew E w] Matrix (Fin n) (Fin n) (Ew E w), DaggerIsConjTranspose C hw ψ ∧
      ∀ g, g ∈ H ↔ g ∈ LocalUnitarySubgroup₂ B C w ∧ pr B w g.1.1 ∈ ordOf B ψ := by
  obtain ⟨ψ, h1, h2⟩ := h
  obtain ⟨ψ', h3, h4⟩ := (loc_main C hw ho hu).2.1 ψ fun x hx => by
    simpa [pr_dagger_eq_localDagger C hw] using h1 (singleAdelicAlgebra w x) (by rwa [pr_singleAdelicAlgebra])
  exact ⟨ψ', h3, h4 ▸ h2⟩

end

theorem tHyp : HyperspecialSubgroupProperties := by
  intro n E _ _ _ B _ _ _ _ _ C w ho hn hw hu ⟨ψ₀⟩
  refine ⟨?_, fun H H' h h' => ?_, fun H h y hy => ?_⟩
  · obtain ⟨ψ, hψ⟩ := (loc_main C hw ho hu).1 ψ₀
    have st : ∀ x ∈ ordOf B ψ, localDagger C hw x ∈ ordOf B ψ := fun x hx i j => by
      rw [hψ, map_apply, valuation_localConj]; exact hx j i
    refine ⟨{ carrier := {g | g ∈ LocalUnitarySubgroup₂ B C w ∧ pr B w g.1.1 ∈ ordOf B ψ}
              one_mem' := ⟨one_mem _, fun i j => ?_⟩
              mul_mem' := fun {a b} ha hb => ⟨mul_mem ha.1 hb.1, ?_⟩
              inv_mem' := fun {a} ha => ⟨inv_mem ha.1, ?_⟩ }, ψ, fun x hx => ?_, fun g => Iff.rfl⟩
    · change IsIntegralMatrix₆ Valued.v (ψ (pr B w (a.1.1 * b.1.1)))
      rw [map_mul, map_mul]; exact IsIntegralMatrix₆.mul ha.2 hb.2
    · change Valued.v (ψ (pr B w 1) i j) ≤ 1
      rw [map_one, map_one, one_apply]; split_ifs <;> simp
    · rw [pr_inv C hw]; exact st _ ha.2
    · rw [pr_dagger_eq_localDagger C hw]; exact st _ hx
  · obtain ⟨ψ, h1, h2⟩ := h.std C hw ho hu
    obtain ⟨ψ', h1', h2'⟩ := h'.std C hw ho hu
    obtain ⟨a, a1, a2, a3⟩ := (loc_main C hw ho hu).2.2 ψ ψ' h1 h1'
    obtain ⟨g, hg, rfl⟩ := exists_localUnitarySubgroup_component_eq C hw a a1 a2
    refine ⟨g, hg, fun x => ?_⟩
    rw [h2, h2', Subgroup.mul_mem_cancel_right _ hg, Subgroup.mul_mem_cancel_left _ (inv_mem hg)]
    refine and_congr_right fun _ => ?_
    change IsIntegralMatrix₆ Valued.v (ψ' _) ↔ IsIntegralMatrix₆ Valued.v (ψ (pr B w ((g⁻¹).1.1 * x.1.1 * g.1.1)))
    rw [a3, map_mul (pr B w), map_mul (pr B w), pr_inv C hw]
  · obtain ⟨ψ, h1, h2⟩ := h.std C hw ho hu
    have hy' : y w * cw C hw (y w) = 1 := by rw [← c_apply, ← ad_mul, hy]; rfl
    have hv : Valued.v (y w) = 1 := by
      have := congrArg Valued.v hy'
      rwa [map_mul, valuation_localConj, map_one, ← sq, pow_eq_one_iff_of_nonneg zero_le two_ne_zero] at this
    let i₀ : Fin n := ⟨0, ho.pos⟩
    let d : Fin n → Ew E w := fun i => if i = i₀ then y w else 1
    have hd : ∀ i, d i * cw C hw (d i) = 1 := fun i => by
      simp only [d]; split_ifs <;> simp [hy']
    have e : ψ (localDagger C hw (ψ.symm (diagonal d))) = diagonal fun i => cw C hw (d i) := by
      rw [h1, ψ.apply_symm_apply, diagonal_transpose, diagonal_map (map_zero _)]
    obtain ⟨g, hg, hg'⟩ := exists_localUnitarySubgroup_component_eq C hw (ψ.symm (diagonal d))
      (ψ.injective (by simp [e, mul_comm, hd])) (ψ.injective (by simp [e, hd]))
    refine ⟨g, (h2 g).2 ⟨hg, fun i j => ?_⟩, ?_⟩
    · rw [hg', ψ.apply_symm_apply, diagonal_apply]
      simp only [d]; split_ifs <;> simp [hv]
    · rw [coe_unitaryComponent, hg', (hn.cp _ ψ _).2, ψ.apply_symm_apply]; simp [d]

end DefiniteUnitaryGroup
