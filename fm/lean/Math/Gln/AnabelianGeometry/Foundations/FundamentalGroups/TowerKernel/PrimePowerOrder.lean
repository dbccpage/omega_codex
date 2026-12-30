import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerKernel.AdmissibleFixing
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.TripodFamily.RootsOfUnityResidue
import Gln.AnabelianGeometry.Foundations.Curves.GoodReduction.ResidueFieldIsomorphism
import Gln.AnabelianGeometry.Foundations.Valuations.PlacesAboveCount.InertiaFixesConstants

noncomputable section

namespace PadicSections
namespace G
namespace TowerKernelAdmissible

open B HR AffineCurveCorrespondences ConstantCompositumTower TowerPreservesConstants

set_option linter.unusedSectionVars false

variable {K : Type} [Field K] {p l : ℕ} [Fact p.Prime] [Fact l.Prime] [CharP K p] {X : Cv K}

def AlgEquivOverCompositum (g : HE.GK K) (hg : ∀ x : CompositumWithConstants₂ p X.F, g x = x) : HE.Cl K ≃ₐ[CompositumWithConstants₂ p X.F] HE.Cl K :=
  AlgEquiv.ofRingEquiv (f := g.toRingEquiv) (fun x => hg x)

def FixedFieldOfAlgEquiv (φ : HE.Cl K ≃ₐ[CompositumWithConstants₂ p X.F] HE.Cl K) : IntermediateField (CompositumWithConstants₂ p X.F) (HE.Cl K) :=
  (AlgHom.equalizer (φ : HE.Cl K →ₐ[CompositumWithConstants₂ p X.F] HE.Cl K) (AlgHom.id _ _)).toIntermediateField (fun x hx => by
    simp only [AlgHom.mem_equalizer, AlgEquiv.coe_toAlgHom, AlgHom.id_apply] at hx ⊢
    rw [map_inv₀, hx])

theorem mem_fixedFieldOfAlgEquiv_iff (φ : HE.Cl K ≃ₐ[CompositumWithConstants₂ p X.F] HE.Cl K) (x : HE.Cl K) :
    x ∈ FixedFieldOfAlgEquiv (X := X) φ ↔ φ x = x := by
  show x ∈ AlgHom.equalizer _ _ ↔ _
  rw [AlgHom.mem_equalizer]; rfl

theorem fixes_compositum_of_fixes_constants (g : HE.GK K) (hgX : g ∈ X.G) (hk : ∀ c ∈ HE.kSet (K := K) p, g c = c) :
    ∀ x : CompositumWithConstants₂ p X.F, g x = x := by
  intro x
  have h : CompositumWithConstants₂ p X.F ≤ (g : HE.Cl K →+* HE.Cl K).eqLocusField (RingHom.id _) := by
    rw [CompositumWithConstants₂, Subfield.closure_le]
    rintro y (hy | hy)
    · exact (IntermediateField.mem_fixingSubgroup_iff _ _).1 hgX y hy
    · exact hk y hy
  exact h x.2

theorem inertia_fixes_tower_of_good (w : ValuationSubring (HE.Cl K)) (hw : Gd X.F X.S w) (i : HE.GK K) (hiX : i ∈ X.G)
    (hi : HE.InertAt i w) : ∀ t ∈ ProLTowerField p l X, i t = t := by
  have hL := fixes_compositum_of_fixes_constants i hiX (fun c hc => inertiaFixesConstants_holds p K i w hi c hc)
  set i' := AlgEquivOverCompositum (X := X) i hL
  have hle : ProLTowerField p l X ≤ FixedFieldOfAlgEquiv (X := X) i' := by
    refine iSup_le fun E => ?_
    obtain ⟨E, hfd, hgal, -, hun⟩ := E
    intro x hx
    rw [mem_fixedFieldOfAlgEquiv_iff]
    haveI := hgal
    set σ := i'.restrictNormal E
    set W : ValuationSubring E := w.comap (algebraMap E (HE.Cl K))
    have hσW : ∀ a : E, σ a ∈ W ↔ a ∈ W := by
      intro a
      show algebraMap E (HE.Cl K) (σ a) ∈ w ↔ algebraMap E (HE.Cl K) a ∈ w
      rw [AlgEquiv.restrictNormal_commutes]; exact hi.1 _
    have hσv : ∀ a : E, a ∈ W → W.valuation (σ a - a) < 1 := by
      intro a ha
      refine (comap_valuation_lt_one_iff (algebraMap E (HE.Cl K)) w (σ a - a)).2 ?_
      rw [map_sub, AlgEquiv.restrictNormal_commutes]
      exact hi.2 _ ha
    have hσ1 : σ = 1 := by
      by_cases hWt : W = ⊤
      · refine AlgEquiv.ext fun a => ?_
        rw [AlgEquiv.one_apply]
        by_contra hne
        have hd : σ a - a ≠ 0 := sub_ne_zero.2 hne
        have h1 := hσv a (by rw [hWt]; trivial)
        have h2 : (σ a - a)⁻¹ ∈ W := by rw [hWt]; trivial
        have h3 := (W.valuation_le_one_iff _).2 h2
        rw [map_inv₀] at h3
        have hpos : 0 < W.valuation (σ a - a) := (Valuation.pos_iff _).2 hd
        exact absurd ((inv_le_one₀ hpos).1 h3) (not_le.2 h1)
      · have hc : ∀ c : kF (K := K) p, algebraMap (CompositumWithConstants₂ p X.F) E (algebraMap (kF (K := K) p) (CompositumWithConstants₂ p X.F) c) ∈ W := by
          intro c
          show algebraMap (CompositumWithConstants₂ p X.F) (HE.Cl K) (algebraMap (kF (K := K) p) (CompositumWithConstants₂ p X.F) c) ∈ w
          rw [CompositumPlaceCompat.compat]
          exact ResidueTowerPlaces.constant_mem_valuationSubring₄ p w c
        have hno : ¬ twOverSet (kF (K := K) p) (CompositumWithConstants₂ p X.F) (PlacesOverExcludedSet p X) E W := by
          rintro ⟨V, hV, hWV⟩
          have e : w.comap (algebraMap (CompositumWithConstants₂ p X.F) (HE.Cl K)) = V.1 := by rw [← hWV]; rfl
          exact ((CompositumPlaceCompat.pl p X w V e).1 hV) hw
        have h := hun W hWt hc hno
        have hmem : σ ∈ galoisInertiaSet (CompositumWithConstants₂ p X.F) E W := ⟨hσW, hσv⟩
        rw [h] at hmem
        exact hmem
    have e := AlgEquiv.restrictNormal_commutes i' E ⟨x, hx⟩
    rw [show i'.restrictNormal E = σ from rfl, hσ1, AlgEquiv.one_apply] at e
    exact e.symm
  intro t ht
  exact (mem_fixedFieldOfAlgEquiv_iff i' t).1 (hle ht)

theorem algEquiv_pow_apply_of_fixed {F E : Type} [Field F] [Field E] [Algebra F E] (φ : E ≃ₐ[F] E) (x : E)
    (h : φ x = x) (n : ℕ) : (φ ^ n) x = x := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pow_succ, AlgEquiv.mul_apply, h, ih]

theorem exists_prime_pow_fixes_of_mem_geometric (h : HE.GK K) (hh : h ∈ HE.barPart (K := K) p X.G) :
    ∀ t ∈ ProLTowerField p l X, ∃ e : ℕ, (h ^ l ^ e) t = t := by
  have hL := fixes_compositum_of_fixes_constants h hh.1 (fun c hc => hh.2 c hc)
  set h' := AlgEquivOverCompositum (X := X) h hL
  have hpw : ∀ (n : ℕ) (t : HE.Cl K), (h' ^ n) t = (h ^ n) t := by
    intro n
    induction n with
    | zero => intro t; rfl
    | succ n ih => intro t; rw [pow_succ, pow_succ, AlgEquiv.mul_apply, AlgEquiv.mul_apply, ih]; rfl
  let M : ℕ → IntermediateField (CompositumWithConstants₂ p X.F) (HE.Cl K) := fun e => FixedFieldOfAlgEquiv (X := X) (h' ^ l ^ e)
  have hmono : Monotone M := by
    intro e1 e2 he x hx
    simp only [M, mem_fixedFieldOfAlgEquiv_iff] at hx ⊢
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le he
    rw [pow_add, pow_mul]
    exact algEquiv_pow_apply_of_fixed _ x hx _
  have hle : ProLTowerField p l X ≤ ⨆ e, M e := by
    refine iSup_le fun E => ?_
    obtain ⟨E, hfd, hgal, ⟨a, ha⟩, -⟩ := E
    haveI := hgal
    have hσ : (h'.restrictNormal E) ^ (l ^ a) = 1 := by
      rw [← ha, ← IsGalois.card_aut_eq_finrank]
      exact pow_card_eq_one'
    intro x hx
    apply le_iSup M a
    simp only [M, mem_fixedFieldOfAlgEquiv_iff]
    have e := AlgEquiv.restrictNormal_commutes (h' ^ l ^ a) E ⟨x, hx⟩
    have e2 : (h' ^ l ^ a).restrictNormal E = (h'.restrictNormal E) ^ l ^ a :=
      map_pow (AlgEquiv.restrictNormalHom E) h' _
    rw [e2, hσ, AlgEquiv.one_apply] at e
    exact e.symm
  intro t ht
  have h1 := hle ht
  rw [← SetLike.mem_coe, IntermediateField.coe_iSup_of_directed hmono.directed_le, Set.mem_iUnion] at h1
  obtain ⟨e, he⟩ := h1
  refine ⟨e, ?_⟩
  rw [← hpw]
  exact (mem_fixedFieldOfAlgEquiv_iff _ t).1 he

end TowerKernelAdmissible
end G
end PadicSections
