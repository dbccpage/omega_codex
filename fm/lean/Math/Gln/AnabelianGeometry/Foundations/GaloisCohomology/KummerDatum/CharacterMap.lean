import Mathlib
import Gln.AnabelianGeometry.Foundations.GaloisCohomology.KummerDatum.CharacterMultiplicativity

noncomputable section

namespace PadicSections
namespace G
namespace KummerTwistRatio

open KummerCharacterFamilies

variable {K : Type} [Field K]

theorem conj_fix (p l : ℕ) (D : HE.Datum K) (hR : HE.DensityEvaluationRootConditions p l D) (M : ℕ) (s : HE.GK K)
    {g : HE.GK K} (hg : g ∈ (D.Km M).fixingSubgroup) : s⁻¹ * g * s ∈ (D.Km M).fixingSubgroup := by
  haveI : IsGalois K (D.Km M) := (hR.2.1.2.2.2.2.2.2.2.1 M).2
  have hn : Normal K (D.Km M) := inferInstance
  have hmap := (IntermediateField.normal_iff_forall_map_le'.1 hn) s
  rw [IntermediateField.mem_fixingSubgroup_iff] at hg ⊢
  intro x hx
  have hsx : s x ∈ D.Km M := hmap ⟨x, hx, rfl⟩
  show s⁻¹ (g (s x)) = x
  rw [hg _ hsx]; exact s.symm_apply_apply x

def primaryPartCharacterHom (p l : ℕ) (hp : p.Prime) [CharP (HE.Cl K) p] (hl : l.Prime) (hpl : p ≠ l) (D : HE.Datum K)
    (hR : HE.DensityEvaluationRootConditions p l D) {io : D.Om → HE.Cl K} {ch : ℕ → ℕ → D.Om → HE.GK K → HE.Cl K}
    (hKo : HE.EmbeddingWithCharacters p l D io ch) (hQ : HasCoprimeFieldSizes p l D) : D.Omˣ →* FamiliesModLocallyTorsion K p l where
  toFun x := QuotientGroup.mk (primaryPartCharacterFamily l D ch (mOf D hR.2.1.2.2.1 x) (x : D.Om))
  map_one' := (mk_one_iff p l _).2 (primaryPartCharacterFamily_const_mem p l hp hl hpl D hR hKo hQ
    (mOf_mem D hR.2.1.2.2.1 _) ⟨1, le_rfl, by simp⟩ one_ne_zero)
  map_mul' x y := by
    have hall := hR.2.1.2.2.1
    have hmono := hR.2.1.2.1
    set M := max (max (mOf D hall (x : D.Om)) (mOf D hall (y : D.Om))) (mOf D hall ((x * y : D.Omˣ) : D.Om))
    have h1 : mOf D hall (x : D.Om) ≤ M := le_trans (le_max_left _ _) (le_max_left _ _)
    have h2 : mOf D hall (y : D.Om) ≤ M := le_trans (le_max_right _ _) (le_max_left _ _)
    have h3 : mOf D hall ((x * y : D.Omˣ) : D.Om) ≤ M := le_max_right _ _
    show (QuotientGroup.mk (primaryPartCharacterFamily l D ch (mOf D hall ((x * y : D.Omˣ) : D.Om)) ((x * y : D.Omˣ) : D.Om)) : FamiliesModLocallyTorsion K p l) =
      QuotientGroup.mk (primaryPartCharacterFamily l D ch (mOf D hall (x : D.Om)) (x : D.Om)) *
        QuotientGroup.mk (primaryPartCharacterFamily l D ch (mOf D hall (y : D.Om)) (y : D.Om))
    rw [mk_primaryPartCharacterFamily_level_indep p l hp hl hpl D hR hKo hQ h3 (mOf_mem D hall _) (x * y).ne_zero,
      mk_primaryPartCharacterFamily_level_indep p l hp hl hpl D hR hKo hQ h1 (mOf_mem D hall _) x.ne_zero,
      mk_primaryPartCharacterFamily_level_indep p l hp hl hpl D hR hKo hQ h2 (mOf_mem D hall _) y.ne_zero, Units.val_mul]
    exact mk_primaryPartCharacterFamily_mul p l hp hl hpl D hR hKo hQ (hmono h1 (mOf_mem D hall _)) (hmono h2 (mOf_mem D hall _))
      x.ne_zero y.ne_zero

theorem primaryPartCharacterHom_eq_mk (p l : ℕ) (hp : p.Prime) [CharP (HE.Cl K) p] (hl : l.Prime) (hpl : p ≠ l)
    (D : HE.Datum K) (hR : HE.DensityEvaluationRootConditions p l D) {io : D.Om → HE.Cl K}
    {ch : ℕ → ℕ → D.Om → HE.GK K → HE.Cl K} (hKo : HE.EmbeddingWithCharacters p l D io ch) (hQ : HasCoprimeFieldSizes p l D)
    (x : D.Omˣ) {m : ℕ} (hx : (x : D.Om) ∈ D.Omm m) :
    primaryPartCharacterHom p l hp hl hpl D hR hKo hQ x = QuotientGroup.mk (primaryPartCharacterFamily l D ch m (x : D.Om)) := by
  have hall := hR.2.1.2.2.1
  show (QuotientGroup.mk (primaryPartCharacterFamily l D ch (mOf D hall (x : D.Om)) (x : D.Om)) : FamiliesModLocallyTorsion K p l) = _
  rw [mk_primaryPartCharacterFamily_level_indep p l hp hl hpl D hR hKo hQ (le_max_left _ m) (mOf_mem D hall _) x.ne_zero,
    mk_primaryPartCharacterFamily_level_indep p l hp hl hpl D hR hKo hQ (le_max_right (mOf D hall (x : D.Om)) m) hx x.ne_zero]

theorem primaryPartCharacterHom_equivariant (p l : ℕ) (hp : p.Prime) [CharP (HE.Cl K) p] (hl : l.Prime) (hpl : p ≠ l)
    (D : HE.Datum K) (hR : HE.DensityEvaluationRootConditions p l D) {io : D.Om → HE.Cl K}
    {ch : ℕ → ℕ → D.Om → HE.GK K → HE.Cl K} (hKo : HE.EmbeddingWithCharacters p l D io ch) (hQ : HasCoprimeFieldSizes p l D)
    (s : HE.GK K) (x : D.Omˣ) :
    primaryPartCharacterHom p l hp hl hpl D hR hKo hQ
                            (Units.map (MulSemiringAction.toRingHom (HE.GK K) D.Om s).toMonoidHom x) =
      dAct p l s (primaryPartCharacterHom p l hp hl hpl D hR hKo hQ x) := by
  have hall := hR.2.1.2.2.1
  set m := mOf D hall (x : D.Om)
  have hx := mOf_mem D hall (x : D.Om)
  have hsx : s • (x : D.Om) ∈ D.Omm m := hR.2.1.2.2.2.1 m s _ hx
  rw [primaryPartCharacterHom_eq_mk p l hp hl hpl D hR hKo hQ _ (m := m) hsx, primaryPartCharacterHom_eq_mk p l hp hl hpl D hR hKo hQ x hx]
  show (QuotientGroup.mk (primaryPartCharacterFamily l D ch m (s • (x : D.Om))) : FamiliesModLocallyTorsion K p l) =
    QuotientGroup.mk (famAct l s (primaryPartCharacterFamily l D ch m (x : D.Om)))
  obtain ⟨hU, h1, hnear⟩ := near p l hp hl hpl D hR m
  refine mk_eq_of p l 1 le_rfl _ hU h1 fun b hb g hg hgb => ?_
  have hg' : s⁻¹ * g * s ∈ (D.Km m).fixingSubgroup := conj_fix p l D hR m s hg
  have hgla := hnear _ hg' (conj_bar p s hgb) b
  obtain ⟨a0, al, av⟩ := primaryPartCharacterFamily_val p l hl D hKo hQ hb (mem_Lf_of_mem_Omm l D hx) x.ne_zero hgla
  have he := hKo.2.2.2.1 m b hb x (mem_Lf_of_mem_Omm l D hx) x.ne_zero s _ hgla
  have hg2 : s * (s⁻¹ * g * s) * s⁻¹ = g := by group
  rw [hg2] at he
  rw [pow_one, pow_one]
  show KummerCharacterFamilies.guard l (ch m b (s • (x : D.Om)) g ^ lpE l D b) = primePowerRootsOfUnityAction l s (primaryPartCharacterFamily l D ch m x b (s⁻¹ * g * s))
  rw [he, ← map_pow]
  refine guard_eq l (by rwa [map_ne_zero]) (padicValNat l (HE.Qb l D b - 1)) (by rw [← map_pow, al, map_one]) _ ?_
  rw [sLR_val, av]

end KummerTwistRatio
end G
end PadicSections
