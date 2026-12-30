import Gln.AutomorphicForms.GeneralLinear.KernelsHeckeCharacters.LocalCharacterExtension

open NumberField IsDedekindDomain NumberField.Units NumberField.Units.dirichletUnitTheorem Submodule RamanujanSelberg
open scoped Classical

noncomputable section
namespace GeneralLinearForms.Proofs₂.CongruenceUnitsAtPlaces
open GeneralLinearForms.KernelsHeckeCharacters GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.SatakeSystemBackground

theorem lat {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (L : Submodule ℤ E) [DiscreteTopology L] :
    ∃ (s : ℕ) (b : Fin s → E), (∀ j, b j ∈ L) ∧ LinearIndependent ℝ b ∧
      ∀ x ∈ L, ∃ n : Fin s → ℤ, x = ∑ j, n j • b j := by
  let B := Module.finBasis ℤ L
  have hsp : span ℤ (Set.range fun j => (B j : E)) = L := by
    have h1 : (Set.range fun j => (B j : E)) = L.subtype '' Set.range B := by
      rw [← Set.range_comp]; rfl
    rw [h1, ← Submodule.map_span, B.span_eq, Submodule.map_top, Submodule.range_subtype]
  refine ⟨_, fun j => (B j : E), fun j => (B j).2, ?_, fun x hx => ⟨fun j => B.repr ⟨x, hx⟩ j, ?_⟩⟩
  · rw [linearIndependent_iff_card_eq_finrank_span, Fintype.card_fin]
    have hd : DiscreteTopology (span ℤ (Set.range fun j => (B j : E))) := by rw [hsp]; infer_instance
    rw [Real.finrank_eq_int_finrank_of_discrete hd, Set.finrank, hsp]
  · have h := congrArg L.subtype (B.sum_repr ⟨x, hx⟩)
    rw [map_sum] at h
    simp only [map_smul, Submodule.subtype_apply] at h
    exact h.symm

variable {k : Type} [Field k] [NumberField k]

theorem isSUnit_empty_of_unit (u : (𝓞 k)ˣ) : SU (∅ : Finset (Pl k)) ((u : 𝓞 k) : k) := by
  refine ⟨by simp, fun v _ => ?_⟩
  have h1 := v.valuation_le_one (K := k) (u : 𝓞 k)
  have h2 := v.valuation_le_one (K := k) ((u⁻¹ : (𝓞 k)ˣ) : 𝓞 k)
  have h3 : v.valuation k (algebraMap (𝓞 k) k u) * v.valuation k (algebraMap (𝓞 k) k (u⁻¹ : (𝓞 k)ˣ)) = 1 := by
    rw [← map_mul, ← map_mul]; simp
  refine le_antisymm h1 ?_
  calc (1 : _) = _ := h3.symm
    _ ≤ v.valuation k (algebraMap (𝓞 k) k u) * 1 := mul_le_mul_right h2 _
    _ = _ := mul_one _

theorem exists_unit_of_isSUnit_empty (x : k) (hx : SU (∅ : Finset (Pl k)) x) : ∃ u : (𝓞 k)ˣ, ((u : 𝓞 k) : k) = x := by
  obtain ⟨a, ha⟩ := HeightOneSpectrum.mem_integers_of_valuation_le_one k x (fun v => (hx.2 v (by simp)).le)
  obtain ⟨b, hb⟩ := HeightOneSpectrum.mem_integers_of_valuation_le_one k x⁻¹
    (fun v => by rw [map_inv₀, hx.2 v (by simp)]; simp)
  have hab : a * b = 1 := by
    apply FaithfulSMul.algebraMap_injective (𝓞 k) k
    rw [map_mul, ha, hb, map_one, mul_inv_cancel₀ hx.1]
  exact ⟨⟨a, b, hab, by rw [mul_comm]; exact hab⟩, ha⟩

def UnitsCongruentOneAt (T : Finset (Pl k)) : Subgroup (𝓞 k)ˣ where
  carrier := {u | ∀ v ∈ T, v.valuation k (((u : 𝓞 k) : k) - 1) < 1}
  one_mem' := fun v _ => by simp
  mul_mem' := by
    intro x y hx hy v hv
    have e : (((x * y : (𝓞 k)ˣ) : 𝓞 k) : k) - 1 = (((x : 𝓞 k) : k) - 1) * ((y : 𝓞 k) : k) + (((y : 𝓞 k) : k) - 1) := by
      push_cast; ring
    rw [e]
    refine lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt ?_ (hy v hv))
    rw [map_mul, (isSUnit_empty_of_unit y).2 v (by simp), mul_one]; exact hx v hv
  inv_mem' := by
    intro x hx v hv
    have e : (((x⁻¹ : (𝓞 k)ˣ) : 𝓞 k) : k) - 1 = -((((x : 𝓞 k) : k) - 1) * (((x⁻¹ : (𝓞 k)ˣ) : 𝓞 k) : k)) := by
      have : ((x : 𝓞 k) : k) * (((x⁻¹ : (𝓞 k)ˣ) : 𝓞 k) : k) = 1 := by
        rw [← map_mul]; simp
      linear_combination this
    rw [e, Valuation.map_neg, map_mul, (isSUnit_empty_of_unit x⁻¹).2 v (by simp), mul_one]; exact hx v hv

def ph : (InfinitePlace k → ℝ) →ₗ[ℝ] (logSpace k) where
  toFun f := fun w => (w.1.mult : ℝ) * f w.1
  map_add' f g := by ext w; simp [mul_add]
  map_smul' c f := by ext w; simp; ring

theorem ph_logAbsInfinitePlaces_eq_logEmbedding (u : (𝓞 k)ˣ) : ph (logAbsInfinitePlaces (((u : 𝓞 k) : k))) = logEmbedding k (Additive.ofMul u) := by
  ext w; simp [ph, logAbsInfinitePlaces, logEmbedding_component]

theorem map_units_zpow' (u : (𝓞 k)ˣ) (n : ℤ) : (((u ^ n : (𝓞 k)ˣ) : 𝓞 k) : k) = ((u : 𝓞 k) : k) ^ n := by
  have := congrArg Units.val (map_zpow (Units.map (algebraMap (𝓞 k) k).toMonoidHom) u n)
  rw [Units.val_zpow_eq_zpow_val] at this
  exact this

theorem main : CongruenceUnitsGenerators := by
  intro k _ _ T hT
  let L : Submodule ℤ (logSpace k) :=
    Submodule.map (logEmbedding k).toIntLinearMap (AddSubgroup.toIntSubmodule (UnitsCongruentOneAt T).toAddSubgroup)
  have hle : L ≤ unitLattice k := Submodule.map_mono le_top
  have : DiscreteTopology L := DiscreteTopology.of_subset (s := (unitLattice k : Set (logSpace k)))
    (inferInstanceAs (DiscreteTopology (unitLattice k))) hle
  obtain ⟨s, b, hb, hli, hsp⟩ := lat L
  have hb' : ∀ j, ∃ u : (𝓞 k)ˣ, u ∈ UnitsCongruentOneAt T ∧ logEmbedding k (Additive.ofMul u) = b j := by
    intro j
    obtain ⟨u, hu, hub⟩ := hb j
    exact ⟨Additive.toMul u, hu, hub⟩
  choose e he heb using hb'
  refine ⟨s, fun j => ((e j : 𝓞 k) : k), fun j => ⟨isSUnit_empty_of_unit _, he j⟩, ?_, ?_⟩
  · refine LinearIndependent.of_comp ph ?_
    have : (ph ∘ fun j => logAbsInfinitePlaces (((e j : 𝓞 k) : k))) = b := by
      funext j; rw [Function.comp_apply, ph_logAbsInfinitePlaces_eq_logEmbedding, heb]
    rw [this]; exact hli
  · intro x hx hxT
    obtain ⟨u, rfl⟩ := exists_unit_of_isSUnit_empty x hx
    have huE : u ∈ UnitsCongruentOneAt T := hxT
    obtain ⟨n, hn⟩ := hsp (logEmbedding k (Additive.ofMul u)) ⟨Additive.ofMul u, huE, rfl⟩
    refine ⟨n, ?_⟩
    set p : (𝓞 k)ˣ := ∏ j, e j ^ n j with hp
    have hpE : p ∈ UnitsCongruentOneAt T := Subgroup.prod_mem _ fun j _ => Subgroup.zpow_mem _ (he j) _
    have hlp : logEmbedding k (Additive.ofMul p) = logEmbedding k (Additive.ofMul u) := by
      rw [hn, hp, ofMul_prod, map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [ofMul_zpow, map_zsmul, heb]
    have ht : u * p⁻¹ ∈ NumberField.Units.torsion k := by
      rw [← logEmbedding_eq_zero_iff, ofMul_mul, ofMul_inv, map_add, map_neg, hlp, add_neg_cancel]
    have hqE : u * p⁻¹ ∈ UnitsCongruentOneAt T := Subgroup.mul_mem _ huE (Subgroup.inv_mem _ hpE)
    obtain ⟨m, hm, hm1⟩ := isOfFinOrder_iff_pow_eq_one.1 ((CommGroup.mem_torsion _).1 ht)
    have h1 : (((u * p⁻¹ : (𝓞 k)ˣ) : 𝓞 k) : k) = 1 := by
      refine hT _ ⟨m, hm, ?_⟩ hqE
      have := congrArg (fun y : (𝓞 k)ˣ => ((y : 𝓞 k) : k)) hm1
      simp only [Units.val_pow_eq_pow_val, map_pow, Units.val_one, map_one] at this
      exact this
    have h2 : u * p⁻¹ = 1 := by
      apply Units.ext
      apply FaithfulSMul.algebraMap_injective (𝓞 k) k
      rw [Units.val_one, map_one]; exact h1
    have h3 : u = p := mul_inv_eq_one.1 h2
    rw [h3, hp]
    simp only [Units.coe_prod, map_prod]
    refine Finset.prod_congr rfl fun j _ => ?_
    exact map_units_zpow' (e j) (n j)

end GeneralLinearForms.Proofs₂.CongruenceUnitsAtPlaces
