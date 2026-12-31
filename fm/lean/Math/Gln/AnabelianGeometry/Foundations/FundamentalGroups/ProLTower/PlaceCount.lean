import Gln.AnabelianGeometry.Foundations.FundamentalGroups.ProLTower.FixedPlacesCompositum

noncomputable section

namespace PadicSections
namespace G
namespace CompositumFixedPlaces

open B HR AffineCurveCorrespondences ConstantCompositumTower TowerPlaceCountReduction CompositumOrbitFinite TowerPreservesConstants TowerAutomorphismLift

set_option linter.unusedSectionVars false

variable {K : Type} [Field K] {p : ℕ} [hp : Fact p.Prime] [CharP K p]

theorem mem_comap_compositum_iff (X : Cv K) (u : ValuationSubring (HE.Cl K)) (z : CompositumWithConstants₂ p X.F) :
    z ∈ u.comap (algebraMap (CompositumWithConstants₂ p X.F) (HE.Cl K)) ↔ (z : HE.Cl K) ∈ u := Iff.rfl

theorem compositumFixedPlaces_phFix (l : ℕ) [Fact l.Prime] (X : Cv K) (h : Stab p l X) (g : X.G) (V : HPlace (kF (K := K) p) (CompositumWithConstants₂ p X.F))
    (u : ValuationSubring (HE.Cl K)) (hu : u.comap (algebraMap (CompositumWithConstants₂ p X.F) (HE.Cl K)) = V.1) :
    CurveTraceFormula.phFix (rs p l X h g) V ↔ ∀ z ∈ CompositumWithConstants₂ p X.F, g.1 z ∈ u ↔ z ∈ u := by
  have hk := TowerKernelAdmissible.ks_of_galois_element (p := p) g.1
  constructor
  · intro hf z hz
    have := hf ⟨z, hz⟩ ⟨g.1 z, mapL g hk ⟨z, hz⟩⟩ (fwd h g hk ⟨z, hz⟩)
    rw [← hu, mem_comap_compositum_iff, mem_comap_compositum_iff] at this
    exact this.symm
  · intro H x y hxy
    have e : (y : HE.Cl K) = g.1 x := by
      have := congrArg (fun t : ProLTowerField p l X => (t : HE.Cl K)) hxy
      simp only [coe_towerRestriction_apply] at this
      exact this.symm
    rw [← hu, mem_comap_compositum_iff, mem_comap_compositum_iff, e]
    exact (H x x.2).symm


theorem pSc_holds : TowerCountAtEveryPlace := by
  intro p l _ _ hpl ka K _ _ _ _ _ hK X hX hS h a ha hconst v d hv hcard g n hn hg
  classical
  have := charCl (K := K) (p := p)
  have T0 := decompositionGroupBasics_holds p l hpl ka K hK
  have hl : ∀ σ : HE.GK K, ∀ y, σ⁻¹ (σ y) = y := fun σ y => by
    rw [← AlgEquiv.mul_apply, inv_mul_cancel, AlgEquiv.one_apply]
  have hr : ∀ σ : HE.GK K, ∀ y, σ (σ⁻¹ y) = y := fun σ y => by
    rw [← AlgEquiv.mul_apply, mul_inv_cancel, AlgEquiv.one_apply]
  have hd : 1 ≤ d := by
    rcases Nat.eq_zero_or_pos d with h0 | h0
    · subst h0
      rw [mul_zero, pow_zero] at hcard
      have := (Nat.card_eq_one_iff_unique.1 hcard).1
      exact absurd (Subsingleton.elim (0 : IsLocalRing.ResidueField v) 1) zero_ne_one
    · exact h0
  have had : 1 ≤ a * d := Nat.mul_pos ha hd
  have hne : ∀ u : ValuationSubring (HE.Cl K), u.comap (algebraMap X.F (HE.Cl K)) = v → u ≠ ⊤ := by
    rintro u hu rfl
    apply hv; rw [← hu]; ext x; simp
  have keyC : ∀ u : ValuationSubring (HE.Cl K), u.comap (algebraMap X.F (HE.Cl K)) = v →
      ∀ σ : HE.GK K, σ ∈ X.G → (∀ z ∈ CompositumWithConstants₂ p X.F, σ z ∈ u ↔ z ∈ u) →
      ∀ c : HE.Cl K, c ^ p ^ (a * d) = c → σ c = c :=
    fun u hu σ hσX hσ => compositumPlace_fixC X u (T0 u (hne u hu)).1 (T0 u (hne u hu)).2.2.1 (a * d) had
      (by rw [hu, hcard]) σ hσX hσ
  have keyL : ∀ u : ValuationSubring (HE.Cl K), u.comap (algebraMap X.F (HE.Cl K)) = v →
      ∀ σ : HE.GK K, σ ∈ X.G → (∀ c : HE.Cl K, c ^ p ^ (a * d) = c → σ c = c) →
      ∀ z ∈ CompositumWithConstants₂ p X.F, σ z ∈ u ↔ z ∈ u := by
    intro u hu σ hσX hσ
    obtain ⟨N, -, hNc, hNiff⟩ := frobeniusDegreesAtPlace_holds p l hpl ka K hK X.F u hX (hne u hu)
    subst hu
    have hN : N = a * d := Nat.pow_right_injective (Fact.out : p.Prime).two_le (hNc.symm.trans hcard)
    obtain ⟨g₀, hg₀X, hg₀⟩ := (hNiff (a * d) had).2 (by rw [hN])
    exact apply_mem_iff_of_mem_compositum X u (a * d) had g₀ hg₀X hg₀ σ hσX hσ
  have symC : ∀ u : ValuationSubring (HE.Cl K), u.comap (algebraMap X.F (HE.Cl K)) = v →
      ∀ σ₁ σ₂ : HE.GK K, σ₁ ∈ X.G → σ₂ ∈ X.G → (∀ z ∈ CompositumWithConstants₂ p X.F, σ₁ z ∈ u ↔ σ₂ z ∈ u) →
      ∀ c : HE.Cl K, c ^ p ^ (a * d) = c → σ₁ c = σ₂ c := by
    intro u hu σ₁ σ₂ h1 h2 H c hc
    have hk := TowerKernelAdmissible.ks_of_galois_element (p := p) σ₂⁻¹
    have := keyC u hu (σ₁ * σ₂⁻¹) (X.G.mul_mem h1 (X.G.inv_mem h2)) (fun y hy => by
      rw [AlgEquiv.mul_apply]
      have hy' : σ₂⁻¹ y ∈ CompositumWithConstants₂ p X.F := mapL ⟨σ₂⁻¹, X.G.inv_mem h2⟩ hk ⟨y, hy⟩
      have := H _ hy'
      rwa [hr] at this) (σ₂ c) (by rw [← map_pow, hc])
    rw [AlgEquiv.mul_apply, hl] at this
    exact this
  have symL : ∀ u : ValuationSubring (HE.Cl K), u.comap (algebraMap X.F (HE.Cl K)) = v →
      ∀ σ₁ σ₂ : HE.GK K, σ₁ ∈ X.G → σ₂ ∈ X.G → (∀ c : HE.Cl K, c ^ p ^ (a * d) = c → σ₁ c = σ₂ c) →
      ∀ z ∈ CompositumWithConstants₂ p X.F, σ₁ z ∈ u ↔ σ₂ z ∈ u := by
    intro u hu σ₁ σ₂ h1 h2 H z hz
    have hk := TowerKernelAdmissible.ks_of_galois_element (p := p) σ₂
    have hy : σ₂ z ∈ CompositumWithConstants₂ p X.F := mapL ⟨σ₂, h2⟩ hk ⟨z, hz⟩
    have := keyL u hu (σ₁ * σ₂⁻¹) (X.G.mul_mem h1 (X.G.inv_mem h2)) (fun c hc => by
      rw [AlgEquiv.mul_apply]
      have hc' : (σ₂⁻¹ c) ^ p ^ (a * d) = σ₂⁻¹ c := by rw [← map_pow, hc]
      rw [H _ hc', hr]) (σ₂ z) hy
    rw [AlgEquiv.mul_apply, hl] at this
    exact this
  obtain ⟨w₀, hw₀⟩ := ValuationSubringExtendsAlongEmbedding.exists_comap_eq (algebraMap X.F (HE.Cl K)) v
  have hover : ∀ τ : HE.GK K, τ ∈ X.G →
      (w₀.comap (τ : HE.Cl K →+* HE.Cl K)).comap (algebraMap X.F (HE.Cl K)) = v := by
    intro τ hτ
    rw [← hw₀]; ext x
    simp only [ValuationSubring.mem_comap]
    rw [show (τ : HE.Cl K →+* HE.Cl K) (algebraMap X.F (HE.Cl K) x) = algebraMap X.F (HE.Cl K) x from
      (IntermediateField.mem_fixingSubgroup_iff _ _).1 hτ x x.2]
  obtain ⟨ζ, hζd, -, hζdiv⟩ := exists_finiteField_generator (K := K) (p := p) a ha hd
  have hζd' : ζ ^ p ^ (a * d) = ζ := by rw [pow_mul]; exact hζd
  have hζk : ζ ∈ HE.kSet (K := K) p := ⟨a * d, had, hζd'⟩
  by_cases hdn : d ∣ n
  · rw [if_pos hdn]
    have hgfix : ∀ c : HE.Cl K, c ^ p ^ (a * d) = c → g.1 c = c := fun c hc => by
      rw [hg c ⟨a * d, had, hc⟩]
      obtain ⟨k, rfl⟩ := hdn
      rw [show a * (d * k) = a * d * k by ring]; exact pow_prime_pow_mul_eq_self₄ hc k
    obtain ⟨h₀, hh₀⟩ := compositumPlace_lift X a hX hconst
    let mk : ∀ u : ValuationSubring (HE.Cl K), u.comap (algebraMap X.F (HE.Cl K)) = v →
        HPlace (kF (K := K) p) (CompositumWithConstants₂ p X.F) :=
      fun u hu => ⟨u.comap (algebraMap (CompositumWithConstants₂ p X.F) (HE.Cl K)), fun c => by
          rw [ValuationSubring.mem_comap, CompositumPlaceCompat.compat]; exact mem_valuationSubring_of_mem_constants u (ConstantExtensionLift.mem_kSet p c),
        fun htop => hv (by rw [← hu, CompositumPlaceCompat.comap_F, htop]; ext x; simp)⟩
    let φ : Fin d → HPlace (kF (K := K) p) (CompositumWithConstants₂ p X.F) := fun j =>
      mk (w₀.comap ((h₀.1 ^ (j : ℕ) : HE.GK K) : HE.Cl K →+* HE.Cl K)) (hover _ (X.G.pow_mem h₀.2 _))
    have hφ : ∀ j (z : CompositumWithConstants₂ p X.F), z ∈ (φ j).1 ↔ (h₀.1 ^ (j : ℕ)) z ∈ w₀ := fun j z => Iff.rfl
    have hset : {V : HPlace (kF (K := K) p) (CompositumWithConstants₂ p X.F) | CurveTraceFormula.phFix (rs p l X h g) V ∧
        ∃ w : ValuationSubring (HE.Cl K), w.comap (algebraMap (CompositumWithConstants₂ p X.F) (HE.Cl K)) = V.1 ∧
          w.comap (algebraMap X.F (HE.Cl K)) = v} = Set.range φ := by
      ext V
      constructor
      · rintro ⟨-, u, huV, hu⟩
        obtain ⟨τ, hτ, hact⟩ := (T0 w₀ (hne w₀ hw₀)).1 X.F u (fun z hz => by
          have e : (⟨z, hz⟩ : X.F) ∈ w₀.comap (algebraMap X.F (HE.Cl K)) ↔
              (⟨z, hz⟩ : X.F) ∈ u.comap (algebraMap X.F (HE.Cl K)) := by rw [hw₀, hu]
          exact e)
        have hτu : ∀ y, y ∈ u ↔ τ y ∈ w₀ := fun y => by
          have e : τ y ∈ HE.act τ u ↔ τ.symm (τ y) ∈ u := Iff.rfl
          rw [hact, AlgEquiv.symm_apply_apply] at e; exact e.symm
        have hτa : ∀ x : HE.Cl K, x ^ p ^ a = x → τ x = x := fun x hx =>
          (IntermediateField.mem_fixingSubgroup_iff _ _).1 hτ x ((hconst x ⟨a, ha, hx⟩).2 hx)
        obtain ⟨i, hi⟩ := exists_forall_apply_eq_frobenius_pow τ a ha hτa hd
        refine ⟨⟨i % d, Nat.mod_lt i (by omega)⟩, ?_⟩
        apply Subtype.ext
        ext z
        rw [hφ, ← huV, mem_comap_compositum_iff, hτu]
        refine (symL w₀ hw₀ (h₀.1 ^ (i % d)) τ (X.G.pow_mem h₀.2 _) hτ (fun c hc => ?_) z z.2)
        have hc' : c ^ (p ^ a) ^ d = c := by rw [← pow_mul]; exact hc
        rw [hi c hc', galois_pow_apply_of_mem_kSet hh₀ ⟨a * d, had, hc⟩]
        conv_rhs => rw [← Nat.div_add_mod i d]
        rw [pow_add, pow_mul c, pow_pow_mul_eq_self_of_base hc' (i / d)]
      · rintro ⟨j, rfl⟩
        exact ⟨(compositumFixedPlaces_phFix l X h g (φ j) _ rfl).2
          (keyL _ (hover _ (X.G.pow_mem h₀.2 _)) g.1 g.2 hgfix), _, rfl, hover _ (X.G.pow_mem h₀.2 _)⟩
    have hinj : Function.Injective φ := by
      intro i j hij
      have H : ∀ z ∈ CompositumWithConstants₂ p X.F, (h₀.1 ^ (i : ℕ)) z ∈ w₀ ↔ (h₀.1 ^ (j : ℕ)) z ∈ w₀ := fun z hz =>
        (congrArg (fun V : HPlace (kF (K := K) p) (CompositumWithConstants₂ p X.F) => (⟨z, hz⟩ : CompositumWithConstants₂ p X.F) ∈ V.1) hij).to_iff
      have e := symC w₀ hw₀ _ _ (X.G.pow_mem h₀.2 _) (X.G.pow_mem h₀.2 _) H ζ hζd'
      rw [galois_pow_apply_of_mem_kSet hh₀ hζk, galois_pow_apply_of_mem_kSet hh₀ hζk] at e
      have hdv := dvd_sub_of_frobenius_pow_eq hζdiv e
      have hi := i.isLt
      have hj := j.isLt
      have h0 := Int.eq_zero_of_abs_lt_dvd hdv (abs_sub_lt_iff.2 ⟨by omega, by omega⟩)
      exact Fin.ext (by omega)
    rw [hset, ← Set.image_univ, Set.ncard_image_of_injective _ hinj, Set.ncard_univ, Nat.card_eq_fintype_card,
      Fintype.card_fin]
  · rw [if_neg hdn]
    have hempty : {V : HPlace (kF (K := K) p) (CompositumWithConstants₂ p X.F) | CurveTraceFormula.phFix (rs p l X h g) V ∧
        ∃ w : ValuationSubring (HE.Cl K), w.comap (algebraMap (CompositumWithConstants₂ p X.F) (HE.Cl K)) = V.1 ∧
          w.comap (algebraMap X.F (HE.Cl K)) = v} = ∅ := by
      refine Set.eq_empty_iff_forall_notMem.2 fun V hV => ?_
      obtain ⟨hfix, u, huV, hu⟩ := hV
      have H := (compositumFixedPlaces_phFix l X h g V u huV).1 hfix
      have e := keyC u hu g.1 g.2 H ζ hζd'
      rw [hg ζ hζk, pow_mul] at e
      exact hdn (hζdiv n e)
    rw [hempty, Set.ncard_empty]

end CompositumFixedPlaces
end G
end PadicSections
