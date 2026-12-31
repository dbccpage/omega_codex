import Gln.Functoriality.SmallRank.AutomorphicForms.UnitaryEndoscopy.CharacterIndependence
import Gln.Functoriality.SmallRank.TraceFormula.UnitarySpectralSide.FiniteRankTraces
import Gln.Functoriality.SmallRank.AutomorphicForms.CohomologyU22.BlockTriangularMatrices
import Gln.Functoriality.SmallRank.AutomorphicForms.UnitaryEndoscopy.AscentDescent
import Gln.Functoriality.SmallRank.AutomorphicForms.UnitaryEndoscopy.EvenRankKappaSums
import Gln.Functoriality.SmallRank.AutomorphicForms.UnitaryEndoscopy.ConjugatePlace
import Gln.Functoriality.SmallRank.AutomorphicForms.UnitaryEndoscopy.DefiniteKappaSums
section
open NumberField Matrix Polynomial Topology MeasureTheory Filter
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicComparison (Rp GLv)
open SimpleTraceFormula (IsLocallyConstantCompactSupport₂ BiInv doubleCosetIndicator₄ CuspLoc)
open UnitaryTraceFormula UnitaryTraceFormula.CharacterIndependence
open scoped Classical
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocallySymmetricDeRham.TraceExpansionComparison
variable {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsCMField E] {N : ℕ} {W : UnitaryTraceComparison.Half E} {ι κ : Type} {c : ι → ℂ}
  {σ : ι → ∀ w : Pl E, Rp (GLv (Fin N) w)} {S T : Finset (Pl E)} {lam : Pl E → Multiset ℂ}
theorem core2 (hN : 0 < N) (hO : LocalOrbitalIntegralBasics) (hH : HeckePreservesSpherical) (lo : LocalTraceProperties)
    (ps : ∀ (ι : Type) (s : Finset ι) (r : ι → ℝ) (Z : ι → Multiset ℂ), (∀ i ∈ s, 0 ≤ r i ∧ 0 ∉ Z i) →
      (∀ k : ℕ, ∑ i ∈ s, (r i : ℂ) * ((Z i).map (· ^ (k + 1))).sum = 0) → ∀ i ∈ s, r i = 0 ∨ Z i = 0)
    (a : ι → ℕ) (b : κ → ℂ) (π : κ → ∀ w : Pl E, Rp (GLv (Fin N) w))
    (oa : (auxiliaryDatum ι (fun i => (a i : ℂ)) σ).Ok W ∅) (ob : (auxiliaryDatum κ b π).Ok W ∅) (ap : ∀ i, 0 < a i)
    (ga : ∀ i, ∀ w ∈ W.W, (σ i w).Good) (gb : ∀ j, ∀ w ∈ W.W, (π j w).Good) {Dc : ℂ} (hD : Dc ≠ 0)
    (hT : ∀ w, w ∈ T ↔ w ∈ S ∧ w ∈ W.W) {u : Pl E} (hu : u ∈ T)
    (P : ∀ w : Pl E, (GLv (Fin N) w → ℂ) → Prop) (hP : ∀ w ∈ T.erase u, IsStableTestFunctionClass (P w))
    {i₀ : ι} (hin : (auxiliaryDatum ι (fun i => (a i : ℂ)) σ).In W S lam i₀) (sph : (σ i₀ u).Sph)
    (m : Pl E → ℕ) (f₀ : ∀ w : Pl E, GLv (Fin N) w → ℂ) (l₀ : ∀ w ∈ T.erase u, IsLocallyConstantCompactSupport₂ (f₀ w))
    (b₀ : ∀ w ∈ T.erase u, BiInv (PrincipalCongruenceSubgroup₆ w N (m w)) (f₀ w)) (p₀ : ∀ w ∈ T.erase u, P w (f₀ w))
    (t₀ : ∀ w ∈ T.erase u, trK (σ i₀ w) (f₀ w) ≠ 0)
    (fk : ℕ → GLv (Fin N) u → ℂ) (hk : ∀ k, IsCompactConjugationInvariant (fk k) ∧ SupportedOnRegularSemisimple (fk k) ∧ BiInv (PrincipalCongruenceSubgroup₆ u N 1) (fk k))
    (hZ : ∀ ρ : Rp (GLv (Fin N) u), ρ.Good → ∃ Z : Multiset ℂ, 0 ∉ Z ∧ (ρ.Sph → Z ≠ 0) ∧
      ∀ k, trK ρ (fk k) = (Z.map (· ^ (k + 1))).sum)
    (hI : ∀ (k : ℕ) (τ : ProductTestFunction₅ E N), IsRegularUnitOutside W S u τ → τ.f u = fk k → (∀ w ∈ T.erase u, P w (τ.f w)) →
      Dc * (auxiliaryDatum ι (fun i => (a i : ℂ)) σ).part W S lam τ = (auxiliaryDatum κ b π).part W S lam τ) :
    ∃ j, b j ≠ 0 ∧ (auxiliaryDatum κ b π).In W S lam j ∧ ∀ w ∈ T.erase u, AutomorphicRepresentationsGL.IsIsomorphicRep (π j w) (σ i₀ w) := by
  by_contra hno
  have uS : u ∈ S := ((hT u).1 hu).1
  have uW : u ∈ W.W := ((hT u).1 hu).2
  have tW : ∀ w ∈ T, w ∈ W.W := fun w hw => ((hT w).1 hw).2
  have te : ∀ w ∈ T.erase u, w ∈ T ∧ w ≠ u := fun w hw => ⟨Finset.mem_of_mem_erase hw, Finset.ne_of_mem_erase hw⟩
  let m₁ : Pl E → ℕ := Function.update m u 1
  have m₁u : m₁ u = 1 := Function.update_self ..
  have m₁w : ∀ w ∈ T.erase u, m₁ w = m w := fun w hw => Function.update_of_ne (te w hw).2 ..
  let JA := LevelIndices oa m₁ S T lam
  let JB := LevelIndices ob m₁ S T lam
  choose Z z0 zs ze using fun i => hZ (σ i u) (ga i u uW)
  let sg : (↥JA ⊕ ↥JB) → ∀ w : Pl E, Rp (GLv (Fin N) w) := Sum.elim (fun i => σ i.1) (fun j => π j.1)
  have lvl : ∀ w ∈ T.erase u, ∀ ρ : Rp (GLv (Fin N) w), ρ.Good → trK ρ (f₀ w) ≠ 0 → AutomorphicRepresentationsGL.Fixes ρ (PrincipalCongruenceSubgroup₆ w N (m w)) := fun w hw ρ g h0 => by
    obtain ⟨-, -, -, h4, -⟩ := lo hO hH E N w hN ρ g
    exact h4 _ _ (l₀ w hw) (b₀ w hw) h0
  have fixu : ∀ ρ : Rp (GLv (Fin N) u), ρ.Good → ∀ k, trK ρ (fk k) ≠ 0 → AutomorphicRepresentationsGL.Fixes ρ (PrincipalCongruenceSubgroup₆ u N 1) := fun ρ g k h0 => by
    obtain ⟨-, -, -, h4, -⟩ := lo hO hH E N u hN ρ g
    exact h4 _ _ (hk k).1.1 (hk k).2.2 h0
  have i₀A : i₀ ∈ JA := mem_levelIndices hN hO hH lo oa hT m₁ hin (by exact_mod_cast (ap i₀).ne') (fun w hw => ga _ _ (tW w hw)) fun w hw => by
    by_cases e : w = u
    · subst e
      rw [m₁u]
      obtain ⟨-, -, -, h4, -⟩ := lo hO hH E N w hN (σ i₀ w) (ga _ _ uW)
      exact h4 1 _ (hO E w N).2.2.2.1.1 (one_biInvariant_level_one hO N) (by rw [sph_one oa uW sph]; exact one_ne_zero)
    · have h' := Finset.mem_erase.2 ⟨e, hw⟩
      rw [m₁w w h']; exact lvl w h' _ (ga _ _ (tW w hw)) (t₀ w h')
  have key : ∀ k : ℕ, ∑ i ∈ JA with ∀ w ∈ T.erase u, AutomorphicRepresentationsGL.IsIsomorphicRep (σ i w) (σ i₀ w),
      (((a i : ℝ)) : ℂ) * ((Z i).map (· ^ (k + 1))).sum = 0 := fun k => by
    let z : (↥JA ⊕ ↥JB) → ℂ := Sum.elim (fun i => Dc * a i.1 * trK (σ i.1 u) (fk k)) (fun j => -(b j.1 * trK (π j.1 u) (fk k)))
    have hyp : ∀ f : ∀ w : Pl E, GLv (Fin N) w → ℂ, (∀ w ∈ T.erase u, IsCompactConjugationInvariant (f w) ∧ P w (f w) ∧ TraceVanishesWithoutFixedVectors (PrincipalCongruenceSubgroup₆ w N (m w)) (f w)) →
        ∑ i, z i * ∏ w ∈ T.erase u, trK (sg i w) (f w) = 0 := fun f hf => by
      let F : ∀ w : Pl E, GLv (Fin N) w → ℂ := Function.update (fun w => if w ∈ T.erase u then f w else one w N) u (fk k)
      have Fu : F u = fk k := Function.update_self ..
      have FT : ∀ w ∈ T.erase u, F w = f w := fun w hw => by
        rw [show F w = _ from Function.update_of_ne (te w hw).2 ..]; exact if_pos hw
      have Fo : ∀ w, w ∉ T → F w = one w N := fun w hw => by
        have e : w ≠ u := fun q => hw (q ▸ hu)
        rw [show F w = _ from Function.update_of_ne e ..]; exact if_neg fun q => hw (te w q).1
      have cF : ∀ w, IsCompactConjugationInvariant (F w) := fun w => by
        by_cases e : w = u
        · subst e; rw [Fu]; exact (hk k).1
        by_cases h : w ∈ T.erase u
        · rw [FT w h]; exact (hf w h).1
        · have : w ∉ T := fun q => h (Finset.mem_erase.2 ⟨e, q⟩)
          rw [Fo w this]; exact (hO E w N).2.2.2.1
      let τ : ProductTestFunction₅ E N := ⟨F, cF, Filter.eventually_cofinite.2 (T.finite_toSet.subset fun w hw => by
        by_contra q; exact hw (Fo w q))⟩
      have gt : IsRegularUnitOutside W S u τ := ⟨by show SupportedOnRegularSemisimple (F u); rw [Fu]; exact (hk k).2.1, fun w hw hs => Fo w fun q => hs ((hT w).1 q).1⟩
      have id' := hI k τ gt Fu fun w hw => by show P w (F w); rw [FT w hw]; exact (hf w hw).2.1
      have lvF : ∀ w ∈ T, ∀ ρ : Rp (GLv (Fin N) w), ρ.Good → trK ρ (F w) ≠ 0 → AutomorphicRepresentationsGL.Fixes ρ (PrincipalCongruenceSubgroup₆ w N (m₁ w)) := fun w hw ρ g h0 => by
        by_cases e : w = u
        · subst e; rw [m₁u]; rw [Fu] at h0; exact fixu ρ g k h0
        · have h' := Finset.mem_erase.2 ⟨e, hw⟩
          rw [m₁w w h']; rw [FT w h'] at h0; exact (hf w h').2.2 ρ g h0
      have pA := part_eq oa hT gt.2 JA (fun i h => rex_in_of_mem_JJ h) (fun i hi hc ht =>
        mem_levelIndices hN hO hH lo oa hT m₁ hi hc (fun w hw => ga i w (tW w hw)) fun w hw => lvF w hw _ (ga i w (tW w hw)) (ht w hw))
      have pB := part_eq ob hT gt.2 JB (fun i h => rex_in_of_mem_JJ h) (fun i hi hc ht =>
        mem_levelIndices hN hO hH lo ob hT m₁ hi hc (fun w hw => gb i w (tW w hw)) fun w hw => lvF w hw _ (gb i w (tW w hw)) (ht w hw))
      have sp : ∀ ρ : ∀ w : Pl E, Rp (GLv (Fin N) w), ∏ w ∈ T, trK (ρ w) (τ.f w) =
          trK (ρ u) (fk k) * ∏ w ∈ T.erase u, trK (ρ w) (f w) := fun ρ => by
        rw [← Finset.mul_prod_erase T _ hu]
        show trK (ρ u) (F u) * _ = _
        rw [Fu]
        exact congrArg _ (Finset.prod_congr rfl fun w hw => by show trK (ρ w) (F w) = _; rw [FT w hw])
      rw [pA, pB] at id'
      simp only [sp] at id'
      rw [Fintype.sum_sum_type]
      simp only [z, sg, Sum.elim_inl, Sum.elim_inr]
      rw [Finset.sum_coe_sort JA (fun i => Dc * a i * trK (σ i u) (fk k) * ∏ w ∈ T.erase u, trK (σ i w) (f w)),
        Finset.sum_coe_sort JB (fun j => -(b j * trK (π j u) (fk k)) * ∏ w ∈ T.erase u, trK (π j w) (f w))]
      have e1 : ∑ i ∈ JA, Dc * a i * trK (σ i u) (fk k) * ∏ w ∈ T.erase u, trK (σ i w) (f w) =
          Dc * ∑ i ∈ JA, (a i : ℂ) * (trK (σ i u) (fk k) * ∏ w ∈ T.erase u, trK (σ i w) (f w)) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
      have e2 : ∑ j ∈ JB, -(b j * trK (π j u) (fk k)) * ∏ w ∈ T.erase u, trK (π j w) (f w) =
          -∑ j ∈ JB, b j * (trK (π j u) (fk k) * ∏ w ∈ T.erase u, trK (π j w) (f w)) := by
        rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun i _ => by ring
      rw [e1, e2, id']; ring
    have M := many (T.erase u) P hP (fun w => PrincipalCongruenceSubgroup₆ w N (m w)) (fun w hw => (isOpen_and_isCompact_Km hO N _).1) f₀ l₀ b₀ p₀ z sg (by
      rintro (i | j) w hw
      · exact ga _ _ (tW w (te w hw).1)
      · exact gb _ _ (tW w (te w hw).1)) hyp (Sum.inl ⟨i₀, i₀A⟩)
    have M' := (mul_eq_zero.1 M).resolve_right (Finset.prod_ne_zero_iff.2 t₀)
    rw [Finset.sum_filter, Fintype.sum_sum_type] at M'
    simp only [z, sg, Sum.elim_inl, Sum.elim_inr] at M'
    have e0 : ∑ j : ↥JB, (if ∀ w ∈ T.erase u, AutomorphicRepresentationsGL.IsIsomorphicRep (π j.1 w) (σ i₀ w) then -(b j.1 * trK (π j.1 u) (fk k)) else 0) = 0 :=
      Finset.sum_eq_zero fun j _ => if_neg fun h => hno ⟨j.1, coeff_ne_zero_of_mem_JJ j.2, rex_in_of_mem_JJ j.2, h⟩
    have M3 : (∑ i : ↥JA, if ∀ w ∈ T.erase u, AutomorphicRepresentationsGL.IsIsomorphicRep (σ i.1 w) (σ i₀ w) then Dc * a i.1 * trK (σ i.1 u) (fk k) else 0) +
        ∑ j : ↥JB, (if ∀ w ∈ T.erase u, AutomorphicRepresentationsGL.IsIsomorphicRep (π j.1 w) (σ i₀ w) then -(b j.1 * trK (π j.1 u) (fk k)) else 0) = 0 :=
      Eq.trans (congrArg₂ (· + ·) (Finset.sum_congr rfl fun i _ => if_congr Iff.rfl rfl rfl)
        (Finset.sum_congr rfl fun j _ => if_congr Iff.rfl rfl rfl)) M'
    rw [e0, add_zero, Finset.sum_coe_sort JA (fun i => if ∀ w ∈ T.erase u, AutomorphicRepresentationsGL.IsIsomorphicRep (σ i w) (σ i₀ w) then
      Dc * a i * trK (σ i u) (fk k) else 0), ← Finset.sum_filter] at M3
    have e3 : Dc * ∑ i ∈ JA with ∀ w ∈ T.erase u, AutomorphicRepresentationsGL.IsIsomorphicRep (σ i w) (σ i₀ w),
        (((a i : ℝ)) : ℂ) * ((Z i).map (· ^ (k + 1))).sum = 0 := by
      rw [Finset.mul_sum, ← M3]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [ze i k]; push_cast; ring
    exact (mul_eq_zero.1 e3).resolve_left hD
  have := ps ι _ (fun i => (a i : ℝ)) Z (fun i _ => ⟨by positivity, z0 i⟩) key i₀
    (Finset.mem_filter.2 ⟨i₀A, fun w _ => ⟨LinearEquiv.refl _ _, fun _ _ => rfl⟩⟩)
  rcases this with e | e
  · have := ap i₀
    simp only [Nat.cast_eq_zero] at e
    omega
  · exact zs i₀ sph e

end LocallySymmetricDeRham.TraceExpansionComparison
end
end
section
open NumberField Matrix Polynomial Topology MeasureTheory Filter
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicComparison (Rp GLv)
open SimpleTraceFormula (IsLocallyConstantCompactSupport₂ BiInv doubleCosetIndicator₄ CuspLoc)
open UnitaryTraceFormula UnitaryTraceFormula.CharacterIndependence
open scoped Classical
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocallySymmetricDeRham.TraceExpansionComparison
variable {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsCMField E] {N : ℕ} {W : UnitaryTraceComparison.Half E} {S T : Finset (Pl E)} {lam : Pl E → Multiset ℂ}
theorem ok_of_support_subset {κ : Type} {b b' : κ → ℂ} {π : κ → ∀ w : Pl E, Rp (GLv (Fin N) w)} {R : Finset (Pl E)} (h : (auxiliaryDatum κ b π).Ok W R)
    (hb : ∀ i, b' i ≠ 0 → b i ≠ 0) : (auxiliaryDatum κ b' π).Ok W R where
  lin := h.lin
  nsp := h.nsp
  sph := h.sph
  ae := h.ae
  fin m hm := (h.fin m hm).subset fun i hi => ⟨hb i hi.1, hi.2⟩
theorem fam (hN : 0 < N) (hO : LocalOrbitalIntegralBasics) (hH : HeckePreservesSpherical) (lo : LocalTraceProperties)
    (ps : ∀ (ι : Type) (s : Finset ι) (r : ι → ℝ) (Z : ι → Multiset ℂ), (∀ i ∈ s, 0 ≤ r i ∧ 0 ∉ Z i) →
      (∀ k : ℕ, ∑ i ∈ s, (r i : ℂ) * ((Z i).map (· ^ (k + 1))).sum = 0) → ∀ i ∈ s, r i = 0 ∨ Z i = 0)
    (sp : ∀ (J : Type) [Fintype J] (z : J → ℂ) (Y : J → SpectralExpansionFamily E N), (∀ j, (Y j).Ok W ∅) → (SpectralExpansionFamily.sum z Y).Ok W ∅ ∧
      ∀ τ, (SpectralExpansionFamily.sum z Y).val W τ = ∑ j, z j * (Y j).val W τ ∧
        ∀ S lam, (SpectralExpansionFamily.sum z Y).part W S lam τ = ∑ j, z j * (Y j).part W S lam τ)
    {Om : Type} [Fintype Om] (ιs : Om → Type) (cs : ∀ o, ιs o → ℕ) (σs : ∀ o, ιs o → ∀ w : Pl E, Rp (GLv (Fin N) w))
    (ok : ∀ o, (auxiliaryDatum (ιs o) (fun i => (cs o i : ℂ)) (σs o)).Ok W ∅) (cp : ∀ o i, 0 < cs o i)
    (ga : ∀ o i, ∀ w ∈ W.W, (σs o i w).Good) (z : Om → ℂ) (Q Kp : Om → Prop) (hz : ∀ o, Q o → z o = 1)
    (hT : ∀ w, w ∈ T ↔ w ∈ S ∧ w ∈ W.W) {u : Pl E} (hu : u ∈ T)
    (P : ∀ w : Pl E, (GLv (Fin N) w → ℂ) → Prop) (hP : ∀ w ∈ T.erase u, IsStableTestFunctionClass (P w))
    {o₀ : Om} (hQ : Q o₀) {i₀ : ιs o₀} (hin : ∀ w ∈ W.W, w ∉ S → (σs o₀ i₀ w).Sph ∧ AutomorphicTensorProduct.sat (σs o₀ i₀ w) = lam w)
    (sph : (σs o₀ i₀ u).Sph)
    (m : Pl E → ℕ) (f₀ : ∀ w : Pl E, GLv (Fin N) w → ℂ) (l₀ : ∀ w ∈ T.erase u, IsLocallyConstantCompactSupport₂ (f₀ w))
    (b₀ : ∀ w ∈ T.erase u, BiInv (PrincipalCongruenceSubgroup₆ w N (m w)) (f₀ w)) (p₀ : ∀ w ∈ T.erase u, P w (f₀ w))
    (t₀ : ∀ w ∈ T.erase u, trK (σs o₀ i₀ w) (f₀ w) ≠ 0)
    (fk : ℕ → GLv (Fin N) u → ℂ) (hk : ∀ k, IsCompactConjugationInvariant (fk k) ∧ SupportedOnRegularSemisimple (fk k) ∧ BiInv (PrincipalCongruenceSubgroup₆ u N 1) (fk k))
    (hZ : ∀ ρ : Rp (GLv (Fin N) u), ρ.Good → ∃ Z : Multiset ℂ, 0 ∉ Z ∧ (ρ.Sph → Z ≠ 0) ∧
      ∀ k, trK ρ (fk k) = (Z.map (· ^ (k + 1))).sum)
    (hid : ∀ (k : ℕ) (τ : ProductTestFunction₅ E N), IsRegularUnitOutside W S u τ → τ.f u = fk k → (∀ w ∈ T.erase u, P w (τ.f w)) →
      ∑ o, z o * (auxiliaryDatum (ιs o) (fun i => (cs o i : ℂ)) (σs o)).part W S lam τ = 0)
    (hbad : ∀ o, ¬ Q o → ¬ Kp o → ∀ i : ιs o, (∀ w ∈ W.W, w ∉ S → (σs o i w).Sph ∧ AutomorphicTensorProduct.sat (σs o i w) = lam w) →
      (∀ w ∈ T.erase u, AutomorphicRepresentationsGL.IsIsomorphicRep (σs o i w) (σs o₀ i₀ w)) → ∀ k, trK (σs o i u) (fk k) = 0) :
    ∃ o, ¬ Q o ∧ Kp o ∧ ∃ i : ιs o, (∀ w ∈ W.W, w ∉ S → (σs o i w).Sph ∧ AutomorphicTensorProduct.sat (σs o i w) = lam w) ∧
      ∀ w ∈ T.erase u, AutomorphicRepresentationsGL.IsIsomorphicRep (σs o i w) (σs o₀ i₀ w) := by
  let Y : Om → SpectralExpansionFamily E N := fun o => auxiliaryDatum (ιs o) (fun i => (cs o i : ℂ)) (σs o)
  let ι : Type := Σ j : {o // Q o}, ιs j.1
  let κ : Type := Σ j : {o // ¬ Q o}, ιs j.1
  let a : ι → ℕ := fun p => cs p.1.1 p.2
  let σ : ι → ∀ w : Pl E, Rp (GLv (Fin N) w) := fun p => σs p.1.1 p.2
  let π : κ → ∀ w : Pl E, Rp (GLv (Fin N) w) := fun p => σs p.1.1 p.2
  let bb : κ → ℂ := fun p => -z p.1.1 * cs p.1.1 p.2
  let bad : κ → Prop := fun p => ¬ Kp p.1.1 ∧ (∀ w ∈ W.W, w ∉ S → (π p w).Sph ∧ AutomorphicTensorProduct.sat (π p w) = lam w) ∧
    ∀ w ∈ T.erase u, AutomorphicRepresentationsGL.IsIsomorphicRep (π p w) (σs o₀ i₀ w)
  let b : κ → ℂ := fun p => if bad p then 0 else bb p
  have eA : SpectralExpansionFamily.sum (fun _ : {o // Q o} => (1 : ℂ)) (fun j => Y j.1) = auxiliaryDatum ι (fun i => (a i : ℂ)) σ := by
    show auxiliaryDatum ι (fun p => (1 : ℂ) * (cs p.1.1 p.2 : ℂ)) σ = _
    simp only [one_mul]; rfl
  have eB : SpectralExpansionFamily.sum (fun j : {o // ¬ Q o} => -z j.1) (fun j => Y j.1) = auxiliaryDatum κ bb π := rfl
  obtain ⟨oa', pa⟩ := sp {o // Q o} (fun _ => 1) (fun j => Y j.1) fun j => ok j.1
  obtain ⟨ob', pb⟩ := sp {o // ¬ Q o} (fun j => -z j.1) (fun j => Y j.1) fun j => ok j.1
  rw [eA] at oa' pa
  rw [eB] at ob' pb
  have ob : (auxiliaryDatum κ b π).Ok W ∅ := ok_of_support_subset ob' fun i hi => by
    by_cases h : bad i
    · exact (hi (if_pos h)).elim
    · rwa [show b i = bb i from if_neg h] at hi
  obtain ⟨j, bj, hj, hi⟩ := core2 (σ := σ) (T := T) (S := S) (lam := lam) (i₀ := ⟨⟨o₀, hQ⟩, i₀⟩) hN hO hH lo ps a b π oa' ob
    (fun p => cp _ _) (fun p => ga _ _) (fun p => ga _ _) (Dc := 1) one_ne_zero hT hu P hP (in_iff.2 hin) sph m f₀ l₀ b₀ p₀ t₀
    fk hk hZ fun k τ gt e pq => by
      have h0 := hid k τ gt e pq
      rw [← Fintype.sum_subtype_add_sum_subtype Q] at h0
      have e1 := (pa τ).2 S lam
      have e2 := (pb τ).2 S lam
      have e3 : (auxiliaryDatum κ b π).part W S lam τ = (auxiliaryDatum κ bb π).part W S lam τ := by
        refine finsum_mem_congr rfl fun p hp => ?_
        by_cases h : bad p
        · have t0 : (auxiliaryDatum κ b π).tm W p τ = 0 := by
            rw [term_eq_prod_local_trace ob hp hT gt.2]
            refine Finset.prod_eq_zero hu ?_
            rw [e]
            exact hbad p.1.1 p.1.2 h.1 p.2 h.2.1 h.2.2 k
          show b p * _ = bb p * (auxiliaryDatum κ b π).tm W p τ
          rw [t0, mul_zero, mul_zero]
        · show b p * _ = bb p * _
          rw [show b p = bb p from if_neg h]
          rfl
      rw [one_mul, e1, e3, e2]
      have h1 : ∑ j : {o // Q o}, (1 : ℂ) * (Y j.1).part W S lam τ = ∑ j : {o // Q o}, z j.1 * (Y j.1).part W S lam τ :=
        Finset.sum_congr rfl fun j _ => by rw [hz j.1 j.2]
      have h2 : ∑ j : {o // ¬ Q o}, -z j.1 * (Y j.1).part W S lam τ = -∑ j : {o // ¬ Q o}, z j.1 * (Y j.1).part W S lam τ := by
        rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun j _ => by ring
      rw [h1, h2]
      exact eq_neg_of_add_eq_zero_left h0
  have ni : ∀ w ∈ W.W, w ∉ S → (π j w).Sph ∧ AutomorphicTensorProduct.sat (π j w) = lam w := in_iff.1 hj
  by_cases kj : Kp j.1.1
  · exact ⟨j.1.1, j.1.2, kj, j.2, ni, hi⟩
  · exact (bj (if_pos ⟨kj, ni, hi⟩)).elim
end LocallySymmetricDeRham.TraceExpansionComparison
end
end
section
open scoped Classical Topology
open MeasureTheory Filter
open AutomorphicComparison (Rp)
open SimpleTraceFormula SimpleTraceFormula.SmoothConvolutionOperator UnitaryBaseChange UnitaryBaseChange.UnitaryDescentAscent
open UnitaryTraceFormula.FiniteRankTraceDecomposition
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocallySymmetricDeRham.TraceExpansionComparison
variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [LG G]
abbrev subrepOfInvariant₂ (M : Rp G) (V : Submodule ℂ M.Y) (h : ∀ g, ∀ y ∈ V, M.π g y ∈ V) : Rp G := ⟨V, LocA.invariantSubrepresentation₂ M V h⟩
theorem hm_subrepOfInvariant {M : Rp G} {V : Submodule ℂ M.Y} (h : ∀ g, ∀ y ∈ V, M.π g y ∈ V) (hM : IsSmoothAdmissibleUnitarisable M) : IsSmoothAdmissibleUnitarisable (subrepOfInvariant₂ M V h) := by
  have sm : SymplecticTransfer.Smooth (subrepOfInvariant₂ M V h).π := fun ξ => by
    have : {g | (subrepOfInvariant₂ M V h).π g ξ = ξ} = {g | M.π g ξ.1 = ξ.1} := Set.ext fun g =>
      ⟨fun e => congrArg Subtype.val e, fun e => Subtype.ext e⟩
    rw [this]; exact hM.1 ξ.1
  refine ⟨sm, ⟨sm, fun J hJ => ?_⟩, ?_⟩
  · obtain ⟨W, wf, wh⟩ := hM.2.1.2 J hJ
    refine ⟨W.comap V.subtype, ?_, fun ξ hξ => wh ξ.1 fun j hj => congrArg Subtype.val (hξ j hj)⟩
    exact Module.Finite.of_injective ((V.subtype.restrict (p := W.comap V.subtype) (q := W) fun x hx => hx))
      fun x y e => Subtype.ext (Subtype.ext (by have h2 := congrArg Subtype.val e; exact h2))
  · obtain ⟨ip, h1, h2, h3⟩ := hM.2.2
    let ip' : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ := LinearMap.mk₂'ₛₗ (starRingEnd ℂ) (RingHom.id ℂ) (fun (x y : V) => ip x.1 y.1)
      (fun a b c => by simp) (fun c a b => by simp) (fun a b c => by simp) (fun c a b => by simp)
    refine ⟨ip', ?_, ?_, ?_⟩
    · exact fun x hx => h1 x.1 fun q => hx (Subtype.ext q)
    · exact fun x y => h2 x.1 y.1
    · intro g x y
      exact h3 g x.1 y.1
theorem tr_dec {J : Type} [Fintype J] (lg : LocalHarmonicAnalysis.HasCompactOpenSubgroupBasis G) {M : Rp G} (hM : IsSmoothAdmissibleUnitarisable M) (μ : Measure G) [IsTwoSidedHaarMeasure μ] (V : J → Submodule ℂ M.Y)
    (hV : ∀ j, ∀ g, ∀ y ∈ V j, M.π g y ∈ V j) (p : J → Module.End ℂ M.Y) (pm : ∀ j y, p j y ∈ V j)
    (ps : ∀ j, ∀ y ∈ V j, p j y = y) (pe : ∀ j g y, p j (M.π g y) = M.π g (p j y)) (pu : ∀ y, ∑ j, p j y = y)
    (s : J → ℂ) (I : Module.End ℂ M.Y) (hI : ∀ j, ∀ y ∈ V j, I y = s j • y) {f : G → ℂ} (hf : IsLocallyConstantCompactSupport₂ f) :
    finiteRankTrace₃ (I * opR μ M f) = ∑ j, s j * trR μ (subrepOfInvariant₂ M (V j) (hV j)) f := by
  have fd := op_fd (μ := μ) lg hM.2.1 hf
  have e : I * opR μ M f = ∑ j, s j • (p j * opR μ M f) := LinearMap.ext fun y => by
    rw [LinearMap.sum_apply]
    show I (opR μ M f y) = _
    conv_lhs => rw [← pu (opR μ M f y)]
    rw [map_sum]
    exact Finset.sum_congr rfl fun j _ => hI j _ (pm j _)
  have fr : ∀ j, HasFiniteRank (p j * opR μ M f) := fun j => HasFiniteRank.mul_l fd (p j)
  have fs : ∀ j, HasFiniteRank (s j • (p j * opR μ M f)) := fun j => by
    have : s j • (p j * opR μ M f) = ((s j) • (1 : Module.End ℂ M.Y)) * (p j * opR μ M f) := LinearMap.ext fun y => rfl
    rw [this]; exact HasFiniteRank.mul_l (fr j) _
  rw [congrArg finiteRankTrace₃ e, (hasFiniteRank_sum_and_trace_sum _ _ fun j => fs j).2]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [finiteRankTrace_smul (fr j)]
  congr 1
  let R := subrepOfInvariant₂ M (V j) (hV j)
  have sm : IsSmoothAdmissibleUnitarisable R := hm_subrepOfInvariant _ hM
  have o : ∀ y : V j, (opR μ R f y).1 = opR μ M f y.1 := fun y =>
    op_map (ρ := R) sm.1 hM.1 hf (V j).subtype (fun _ _ => rfl) y
  let q : M.Y →ₗ[ℂ] V j := (p j).codRestrict _ (pm j)
  have h1 : p j * opR μ M f = (V j).subtype ∘ₗ (opR μ R f ∘ₗ q) := LinearMap.ext fun y =>
    (op_map hM.1 hM.1 hf (p j) (fun g y => pe j g y) y).trans (o (q y)).symm
  have f1 := op_fd (μ := μ) (ρ := R) lg sm.2.1 hf
  have f2 : HasFiniteRank (opR μ R f ∘ₗ q) := Submodule.finiteDimensional_of_le (LinearMap.range_comp_le_range _ _)
  refine (congrArg finiteRankTrace₃ h1).trans ((ftr_comp_comm_of_finiteRank_right _ _ f2).trans (congrArg finiteRankTrace₃ (LinearMap.ext fun y => ?_)))
  exact congrArg (opR μ R f) (Subtype.ext (ps j _ y.2))
end LocallySymmetricDeRham.TraceExpansionComparison
end
end
section
open scoped Classical Topology
open NumberField MeasureTheory Filter
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open SimpleTraceFormula UnitaryBaseChange
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocallySymmetricDeRham.TraceExpansionComparison
section deg
variable {A Gf ι : Type} [Group Gf] [Fintype ι] {M : Rp Gf} (h : M.Y →ₗ[ℂ] Frm A Gf ι)
def VectorsOfDegree (k : ℕ) : Submodule ℂ M.Y where
  carrier := {y | HasDegree₂ k (h y)}
  add_mem' := fun {a b} ha hb x P e => by
    rw [map_add]; show h a x P + h b x P = 0; rw [ha x P e, hb x P e, add_zero]
  zero_mem' := fun x P e => by rw [map_zero]; rfl
  smul_mem' := fun c a ha x P e => by
    rw [map_smul]; show c • h a x P = 0; rw [ha x P e, smul_zero]
variable {h} (inj : Function.Injective h) (eqv : ∀ u y (x : A × Gf), h (M.π u y) x = h y (x.1, x.2 * u))
  (cm : ∀ y k, ∃ y', h y' = fun x P => if P.card = k then h y x P else 0)
include eqv in
theorem degreeSubspace_invariant (k : ℕ) (g : Gf) (y : M.Y) (hy : y ∈ VectorsOfDegree h k) : M.π g y ∈ VectorsOfDegree h k := fun x P e => by
  rw [eqv]; exact hy _ P e
theorem choose_degreeComponent_spec₂ (y : M.Y) (k : ℕ) (x : A × Gf) (P : Finset ι) :
    h (cm y k).choose x P = if P.card = k then h y x P else 0 :=
  congrFun (congrFun (cm y k).choose_spec x) P
def pk (k : ℕ) : Module.End ℂ M.Y where
  toFun y := (cm y k).choose
  map_add' a b := inj (by
    funext x P
    refine Eq.trans ?_ (congrFun (congrFun (map_add h (cm a k).choose (cm b k).choose) x) P).symm
    show h (cm (a + b) k).choose x P = h (cm a k).choose x P + h (cm b k).choose x P
    rw [choose_degreeComponent_spec₂ cm, choose_degreeComponent_spec₂ cm, choose_degreeComponent_spec₂ cm, show h (a + b) x P = h a x P + h b x P from congrFun (congrFun (map_add h a b) x) P]
    split_ifs
    · rfl
    · simp)
  map_smul' c a := inj (by
    funext x P
    refine Eq.trans ?_ (congrFun (congrFun (map_smul h c (cm a k).choose) x) P).symm
    show h (cm (c • a) k).choose x P = c • h (cm a k).choose x P
    rw [choose_degreeComponent_spec₂ cm, choose_degreeComponent_spec₂ cm, show h (c • a) x P = c • h a x P from congrFun (congrFun (map_smul h c a) x) P]
    split_ifs
    · rfl
    · simp)
theorem degreeProjection_spec₂ (k : ℕ) (y : M.Y) (x : A × Gf) (P : Finset ι) : h (pk inj cm k y) x P = if P.card = k then h y x P else 0 :=
  choose_degreeComponent_spec₂ cm y k x P
theorem degreeProjection_mem₂ (k : ℕ) (y : M.Y) : pk inj cm k y ∈ VectorsOfDegree h k := fun x P e => by
  rw [degreeProjection_spec₂, if_neg e]
theorem degreeProjection_eq_self (k : ℕ) (y : M.Y) (hy : y ∈ VectorsOfDegree h k) : pk inj cm k y = y := inj (by
  funext x P
  rw [degreeProjection_spec₂]
  split_ifs with e
  · rfl
  · exact (hy x P e).symm)
include eqv in
theorem degreeProjection_equivariant₂ (k : ℕ) (g : Gf) (y : M.Y) : pk inj cm k (M.π g y) = M.π g (pk inj cm k y) := inj (by
  funext x P
  rw [degreeProjection_spec₂, eqv, eqv, degreeProjection_spec₂])
theorem sum_degreeProjection₂ (y : M.Y) : ∑ j : Fin (Fintype.card ι + 1), pk inj cm j.val y = y := inj (by
  funext x P
  rw [map_sum]
  have e : (∑ j : Fin (Fintype.card ι + 1), h (pk inj cm j.val y)) x P =
      ∑ j : Fin (Fintype.card ι + 1), h (pk inj cm j.val y) x P := by
    simp only [Finset.sum_apply]
  rw [e]
  simp only [degreeProjection_spec₂]
  have hc : P.card < Fintype.card ι + 1 := Nat.lt_succ_of_le (Finset.card_le_univ P)
  rw [Finset.sum_eq_single (⟨P.card, hc⟩ : Fin (Fintype.card ι + 1))]
  · simp
  · intro b _ hb
    exact if_neg fun q => hb (Fin.ext q.symm)
  · simp)
end deg
section mv
variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [LG G] {M : Rp G} {V : Submodule ℂ M.Y}
  (hV : ∀ g, ∀ y ∈ V, M.π g y ∈ V)
theorem irr_map {Y : Submodule ℂ (subrepOfInvariant₂ M V hV).Y} (hY : IsIrreducibleSubrepresentation (subrepOfInvariant₂ M V hV) Y) : IsIrreducibleSubrepresentation M (Y.map V.subtype) := by
  obtain ⟨h1, h2, h3⟩ := hY
  refine ⟨fun e => h1 (Submodule.map_injective_of_injective V.injective_subtype (e.trans (Submodule.map_bot _).symm)), ?_, fun N' hN' hi => ?_⟩
  · rintro g _ ⟨z, hz, rfl⟩
    exact ⟨_, h2 g z hz, rfl⟩
  · have le : N' ≤ V := hN'.trans (Submodule.map_subtype_le V Y)
    have em : (N'.comap V.subtype).map V.subtype = N' := by
      rw [Submodule.map_comap_subtype]; exact inf_eq_right.2 le
    have l2 : N'.comap V.subtype ≤ Y := fun z hz => by
      obtain ⟨z', h', e⟩ := hN' hz
      rwa [← Subtype.ext e]
    rcases h3 _ l2 (fun g z hz => hi g _ hz) with e | e
    · exact .inl (by rw [← em, e, Submodule.map_bot])
    · exact .inr (by rw [← em, e])
theorem irr_comap {N : Submodule ℂ M.Y} (hN : IsIrreducibleSubrepresentation M N) (le : N ≤ V) : IsIrreducibleSubrepresentation (subrepOfInvariant₂ M V hV) (N.comap V.subtype) := by
  obtain ⟨h1, h2, h3⟩ := hN
  have em : (N.comap V.subtype).map V.subtype = N := by
    rw [Submodule.map_comap_subtype]; exact inf_eq_right.2 le
  refine ⟨fun e => h1 (by rw [← em, e, Submodule.map_bot]), fun g z hz => h2 g _ hz, fun Y hY hi => ?_⟩
  have l2 : Y.map V.subtype ≤ N := by
    rintro _ ⟨z, hz, rfl⟩
    exact hY hz
  rcases h3 _ l2 (by
    rintro g _ ⟨z, hz, rfl⟩
    exact ⟨_, hi g z hz, rfl⟩) with e | e
  · exact .inl (Submodule.map_injective_of_injective V.injective_subtype (e.trans (Submodule.map_bot _).symm))
  · exact .inr (Submodule.map_injective_of_injective V.injective_subtype (e.trans em.symm))
end mv
section loc
variable {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsCMField E] {n : ℕ} {𝔅 : Type} [Ring 𝔅] [Algebra E 𝔅] [StarRing 𝔅]
  [StarModule E 𝔅] [FiniteDimensional E 𝔅] {A : Arc (E := E) 𝔅 n} (q : UnitaryTraceFormula.HermitianMatrixFrame A) [LG (UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E 𝔅)]
  {M : Rp (UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E 𝔅)} {V : Submodule ℂ M.Y} (hV : ∀ g, ∀ y ∈ V, M.π g y ∈ V)
theorem loc_map {Y : Submodule ℂ (subrepOfInvariant₂ M V hV).Y} {w : Pl E} {ρ : Rp (GLv (Fin n) w)} (h : UnitaryTraceFormula.IsSplitLocalComponent q (subrepOfInvariant₂ M V hV) Y w ρ) :
    UnitaryTraceFormula.IsSplitLocalComponent q M (Y.map V.subtype) w ρ := by
  obtain ⟨g, j, j0, jy, jp⟩ := h
  refine ⟨g, V.subtype ∘ₗ j, fun e => j0 (LinearMap.ext fun y => Subtype.ext (LinearMap.congr_fun e y)), fun y => ⟨_, jy y, rfl⟩,
    fun x hx y => ?_⟩
  show (j _ : M.Y) = _
  rw [jp x hx y]; rfl
theorem loc_comap {N : Submodule ℂ M.Y} (le : N ≤ V) {w : Pl E} {ρ : Rp (GLv (Fin n) w)} (h : UnitaryTraceFormula.IsSplitLocalComponent q M N w ρ) :
    UnitaryTraceFormula.IsSplitLocalComponent q (subrepOfInvariant₂ M V hV) (N.comap V.subtype) w ρ := by
  obtain ⟨g, j, j0, jy, jp⟩ := h
  refine ⟨g, j.codRestrict V fun y => le (jy y), fun e => j0 (LinearMap.ext fun y => congrArg Subtype.val (LinearMap.congr_fun e y)),
    fun y => jy y, fun x hx y => Subtype.ext (jp x hx y)⟩
theorem sph_map {Y : Submodule ℂ (subrepOfInvariant₂ M V hV).Y} (h : UnitaryTraceFormula.IsSphericalAtInertPlaces q (subrepOfInvariant₂ M V hV) Y) : UnitaryTraceFormula.IsSphericalAtInertPlaces q M (Y.map V.subtype) := by
  obtain ⟨y, hy, y0, hf⟩ := h
  exact ⟨y.1, ⟨y, hy, rfl⟩, fun e => y0 (Subtype.ext e), fun g hg => congrArg Subtype.val (hf g hg)⟩
theorem sph_comap {N : Submodule ℂ M.Y} (le : N ≤ V) (h : UnitaryTraceFormula.IsSphericalAtInertPlaces q M N) : UnitaryTraceFormula.IsSphericalAtInertPlaces q (subrepOfInvariant₂ M V hV) (N.comap V.subtype) := by
  obtain ⟨y, hy, y0, hf⟩ := h
  exact ⟨⟨y, le hy⟩, hy, fun e => y0 (congrArg Subtype.val e), fun g hg => Subtype.ext (hf g hg)⟩
end loc
end LocallySymmetricDeRham.TraceExpansionComparison
end
end
section
open NumberField Matrix Polynomial Topology MeasureTheory Filter
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicComparison (Rp GLv)
open SimpleTraceFormula (IsLocallyConstantCompactSupport₂ BiInv doubleCosetIndicator₄ CuspLoc)
open UnitaryBaseChange (Arc)
open UnitaryTraceFormula UnitaryTraceFormula.CharacterIndependence
open scoped Classical
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocallySymmetricDeRham.TraceExpansionComparison
variable {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsCMField E] {N : ℕ} {W : UnitaryTraceComparison.Half E}
theorem ident (hO : LocalOrbitalIntegralBasics) (hH : HeckePreservesSpherical) (hS : SatakeSystemSeparation) {K : ℕ} {R S₁ : Finset (Pl E)} (Y : Fin K → SpectralExpansionFamily E N) (X : SpectralExpansionFamily E N) (s : Fin K → ℂ)
    (C : ℂ) (oY : ∀ j, (Y j).Ok W R) (oX : X.Ok W R) (hR : R ⊆ S₁) {u w₀ : Pl E} (uS : u ∈ S₁) (uW : u ∈ W.W) (wS : w₀ ∈ S₁)
    (wW : w₀ ∈ W.W)
    (hv : ∀ τ : ProductTestFunction₅ E N, (∃ w ∈ W.W, SupportedOnRegularSemisimple (τ.f w)) → (∃ w ∈ W.W, CuspLoc (τ.f w)) → ∑ j, s j * (Y j).val W τ = C * X.val W τ)
    (lam : Pl E → Multiset ℂ) (τ : ProductTestFunction₅ E N) (gt : IsRegularUnitOutside W S₁ u τ) (cu : CuspLoc (τ.f w₀)) :
    ∑ j, s j * (Y j).part W S₁ lam τ = C * X.part W S₁ lam τ := by
  let Yo : Option (Fin K) → SpectralExpansionFamily E N := fun o => o.elim X Y
  let zo : Option (Fin K) → ℂ := fun o => o.elim (-C) s
  have sep := hS hO hH E N W R
  obtain ⟨ok, pr⟩ := sep.2 (Option (Fin K)) zo Yo fun o => by
    cases o
    · exact oX
    · exact oY _
  have vz : ∀ τ' : ProductTestFunction₅ E N, (∀ w ∈ S₁, τ'.f w = τ.f w) → (∀ w ∈ W.W, w ∉ S₁ → BiInv (Kw w N) (τ'.f w)) →
      (SpectralExpansionFamily.sum zo Yo).val W τ' = 0 := fun τ' e _ => by
    rw [(pr τ').1, Fintype.sum_option]
    have := hv τ' ⟨u, uW, by rw [e u uS]; exact gt.1⟩ ⟨w₀, wW, by rw [e w₀ wS]; exact cu⟩
    show -C * X.val W τ' + ∑ j, s j * (Y j).val W τ' = 0
    rw [this]; ring
  have h3 := (sep.1 (SpectralExpansionFamily.sum zo Yo) S₁ τ ok hR gt.2).2.2 vz lam
  rw [(pr τ).2 S₁ lam, Fintype.sum_option] at h3
  have h4 : -C * X.part W S₁ lam τ + ∑ j, s j * (Y j).part W S₁ lam τ = 0 := h3
  linear_combination h4
section opt
variable {K : ℕ}
def oI (a : Type) (b : Fin K → Type) : Option (Fin K) → Type
  | none => a
  | some j => b j
def optionIndexCount {a : Type} {b : Fin K → Type} (ca : a → ℕ) (cb : ∀ j, b j → ℕ) : ∀ o, oI a b o → ℕ
  | none => ca
  | some j => cb j
def oS {a : Type} {b : Fin K → Type} (ca : a → ∀ w : Pl E, Rp (GLv (Fin N) w)) (cb : ∀ j, b j → ∀ w : Pl E, Rp (GLv (Fin N) w)) :
    ∀ o, oI a b o → ∀ w : Pl E, Rp (GLv (Fin N) w)
  | none => ca
  | some j => cb j
end opt
theorem iso_tr {H : Type} [Group H] {a b c : Rp H} : AutomorphicRepresentationsGL.IsIsomorphicRep a b → AutomorphicRepresentationsGL.IsIsomorphicRep b c → AutomorphicRepresentationsGL.IsIsomorphicRep a c := fun ⟨e, he⟩ ⟨f, hf⟩ =>
  ⟨e.trans f, fun g y => by simp [he, hf]⟩
section rc
variable {n : ℕ} {𝔅 : Type} [Ring 𝔅] [Algebra E 𝔅] [StarRing 𝔅] [StarModule E 𝔅] [FiniteDimensional E 𝔅]
  {A : Arc (E := E) 𝔅 (n + 1)} (q : HermitianMatrixFrame A) {M : Rp (UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E 𝔅)} {Y : Submodule ℂ M.Y}
theorem loc_rc {u w : Pl E} (h : cP u = w) (h' : cP w = u) {ρ : Rp (GLv (Fin (n + 1)) w)} (hL : IsSplitLocalComponent q M Y w ρ) :
    IsSplitLocalComponent q M Y u (ConjugatePlaceRepresentation.rc h ρ) := by
  obtain ⟨g, j, j0, jY, jπ⟩ := hL
  refine ⟨ConjugatePlaceRepresentation.rc_good h h' g, j, j0, jY, fun x hx y => ?_⟩
  have e : OrbitalEulerProduct.ConjugateTransposeInverse h (SimpleTraceFormula.cp u (q.e x.1)) = SimpleTraceFormula.cp w (q.e x.1) := (OrbitalEulerProduct.mem_finiteAdelicUnitary_iff_localComponent.1 (SplitPlaceFrame.e_mem q x) _ _ h).symm
  show j (ρ.π (OrbitalEulerProduct.ConjugateTransposeInverse h (SimpleTraceFormula.cp u (q.e x.1))) y) = _
  rw [e]
  refine jπ x (fun v v1 v2 => hx v ?_ ?_) y
  · rwa [← h'] 
  · rwa [h]
end rc
end LocallySymmetricDeRham.TraceExpansionComparison
end
end
section
open NumberField Matrix Polynomial Topology MeasureTheory Filter
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicComparison (Rp GLv)
open AutomorphicRepresentationsGL (Cusp)
open SimpleTraceFormula (IsLocallyConstantCompactSupport₂ BiInv doubleCosetIndicator₄ CuspLoc trR finiteRankTrace₃ opR IsTwoSidedHaarMeasure)
open UnitaryBaseChange (IsIrreducibleSubrepresentation IsSmoothAdmissibleUnitarisable Arc)
open UnitaryTraceFormula UnitaryTraceFormula.CharacterIndependence
open scoped Classical SimpleTraceFormula UnitaryBaseChange
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocallySymmetricDeRham.TraceExpansionComparison
variable {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsCMField E] {n : ℕ} {𝔅 : Type} [Ring 𝔅] [Algebra E 𝔅] [StarRing 𝔅]
  [StarModule E 𝔅] [FiniteDimensional E 𝔅] {A : Arc (E := E) 𝔅 (n + 1)} [SimpleTraceFormula.LG (UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E 𝔅)]
theorem ex_m0 (hO : LocalOrbitalIntegralBasics) (hH : HeckePreservesSpherical) (lo : LocalTraceProperties) {W : UnitaryTraceComparison.Half E} {σ₀ : ∀ w : Pl E, Rp (GLv (Fin (n + 1)) w)}
    (g : ∀ w ∈ W.W, (σ₀ w).Good) : ∃ m : Pl E → ℕ, ∀ w ∈ W.W, trK (σ₀ w) (congruenceSubgroupIndicator w (n + 1) (m w)) ≠ 0 := by
  have : ∀ w, ∃ m, w ∈ W.W → trK (σ₀ w) (congruenceSubgroupIndicator w (n + 1) m) ≠ 0 := fun w => by
    by_cases hw : w ∈ W.W
    · obtain ⟨-, -, -, -, h5, h6, -⟩ := lo hO hH E (n + 1) w (Nat.succ_pos n) (σ₀ w) (g w hw)
      obtain ⟨m, hm⟩ := h6
      obtain ⟨r, -, e, p⟩ := h5 m
      refine ⟨m, fun _ => ?_⟩
      have e' : trK (σ₀ w) (congruenceSubgroupIndicator w (n + 1) m) = r := e
      rw [e']; exact_mod_cast (p hm).ne'
    · exact ⟨0, fun q => (hw q).elim⟩
  choose m hm using this
  exact ⟨m, hm⟩
theorem half (h1 : SpectralInputs) (up : Up) (ke : Key) (hB : IsLargeCMField E (n + 1)) (l : AlgebraicWeight₂ (A0 E n)) (hl : wt l = 0) (D : DefiniteUnitaryForms₂ l) (q : HermitianMatrixFrame A)
    {M : Rp (UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E 𝔅)} (hM : IsSmoothAdmissibleUnitarisable M) {K : ℕ} (V : Fin K → Submodule ℂ M.Y) (hV : ∀ j, ∀ g, ∀ y ∈ V j, M.π g y ∈ V j)
    (μ : Measure (UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E 𝔅)) [IsTwoSidedHaarMeasure μ] (hv : μ.real {x | q.e x.1 ∈ EverywhereIntegralSet E (n + 1)} ≠ 0) (C : ℂ)
    (hSt : ∀ (W : UnitaryTraceComparison.Half E) (τ : ProductTestFunction₅ E (n + 1)), (∃ w ∈ W.W, SupportedOnRegularSemisimple (τ.f w)) → (∃ w ∈ W.W, CuspLoc (τ.f w)) →
      ∑ j : Fin K, (-1 : ℂ) ^ j.val * trR μ (subrepOfInvariant₂ M (V j) (hV j)) (fun x => fG W τ (q.e x.1)) =
        μ.real {x | q.e x.1 ∈ EverywhereIntegralSet E (n + 1)} * (2 * C) * St W 0 τ)
    {N : Submodule ℂ M.Y} (j₀ : Fin K) (irr : IsIrreducibleSubrepresentation M N) (hN : N ≤ V j₀) (sphN : IsSphericalAtInertPlaces q M N) {S : Finset (Pl E)}
    {ρ : ∀ w : Pl E, Rp (GLv (Fin (n + 1)) w)} {w₀ : Pl E}
    (hρ : ∀ w, cP w ≠ w → IsSplitLocalComponent q M N w (ρ w) ∧ (w ∉ S → (ρ w).Sph)) (w₀S : w₀ ∈ S) (sc : AutomorphicRepresentationsGL.SC (ρ w₀))
    (hOd : ∀ v ∉ S, cP v ≠ v → ∀ (N' : Submodule ℂ M.Y) (j : Fin K), IsIrreducibleSubrepresentation M N' → N' ≤ V j → Odd (j₀.val + j.val) → IsSphericalAtInertPlaces q M N' →
      (∀ w, cP w ≠ w → w ≠ v → w ≠ cP v → IsSplitLocalComponent q M N' w (ρ w)) → ∀ ρ', IsSplitLocalComponent q M N' v ρ' → ¬ AutomorphicRepresentationsGL.Fixes ρ' (PrincipalCongruenceSubgroup₆ v (n + 1) 1))
    {W : UnitaryTraceComparison.Half E} (w₀W : w₀ ∈ W.W) {v : Pl E} (vW : v ∈ W.W) (vS : v ∉ S) :
    ∃ Pi : Cusp E (Fin (n + 1)), Coh l.a Pi ∧ SphIn Pi ∧ ∀ w ∈ W.W, w ≠ v → AutomorphicRepresentationsGL.IsIsomorphicRep (ρ w) (Pi.loc w) := by
  obtain ⟨h0, hH, hT, hS, hBo, hC, hEu, lo, hIn, hPo, hFr, gpk, gd, mu, cu, tr, hp, sys, sm, tw, gl, sco⟩ := h1
  have hO : LocalOrbitalIntegralBasics := h0.2.2.1
  have pos := Nat.succ_pos n
  have cc : ∀ x : Pl E, cP (cP x) = x := AutomorphyLiftingStatement.cPl_cPl
  have spW : ∀ w ∈ W.W, cP w ≠ w := fun w hw => (W.spec w).2 (.inl hw)
  obtain ⟨ιD, cD, YD, σD, gD⟩ := gpk h0 hH lo E (n + 1) _ _ D.q pos D.M D.tr.1 W
  obtain ⟨ιM, cM, YM, σM, gM⟩ := gpk h0 hH lo E (n + 1) _ _ q pos M hM W
  have hg := fun j => gpk h0 hH lo E (n + 1) _ _ q pos (subrepOfInvariant₂ M (V j) (hV j)) (hm_subrepOfInvariant _ hM) W
  choose ι c Y σ gx using hg
  obtain ⟨μ', hμ⟩ := mu E hB.1.1
  have cof := (hT hO E w₀ 1 1 μ').2.2.2.2.2
  let R : Finset (Pl E) := (Filter.eventually_cofinite.1 cof).toFinset
  have un' : UnrOff μ' R := fun w hw x hx => by
    by_contra q'
    exact hw ((Set.Finite.mem_toFinset _).2 fun z => q' (z x hx))
  obtain ⟨X, xo, xr, xk⟩ := ke E W μ' R hμ un' n hB l D ιD cD YD σD gD
  let S₁ : Finset (Pl E) := S ∪ R ∪ {v}
  let T : Finset (Pl E) := S₁.filter (· ∈ W.W)
  have hT' : ∀ w, w ∈ T ↔ w ∈ S₁ ∧ w ∈ W.W := fun w => Finset.mem_filter
  have hR : R ⊆ S₁ := fun w hw => by simp [S₁, hw]
  have vS₁ : v ∈ S₁ := by simp [S₁]
  have wS₁ : w₀ ∈ S₁ := by simp [S₁, w₀S]
  have ne0 : w₀ ≠ v := fun e => vS (e ▸ w₀S)
  have vT : v ∈ T := (hT' v).2 ⟨vS₁, vW⟩
  have w₀T : w₀ ∈ T.erase v := Finset.mem_erase.2 ⟨ne0, (hT' w₀).2 ⟨wS₁, w₀W⟩⟩
  have offS : ∀ w, w ∉ S₁ → w ∉ S := fun w hw e => hw (by simp [S₁, e])
  have em : (N.comap (V j₀).subtype).map (V j₀).subtype = N := by
    rw [Submodule.map_comap_subtype]; exact inf_eq_right.2 hN
  obtain ⟨i₀, hi⟩ := (gx j₀).all _ (irr_comap (hV j₀) irr hN) (sph_comap q (hV j₀) hN sphN)
  have lN : ∀ w ∈ W.W, IsSplitLocalComponent q M N w (σ j₀ i₀ w) := fun w hw => by
    have := loc_map q (hV j₀) (hi w hw)
    rwa [em] at this
  have gσ : ∀ j i, ∀ w ∈ W.W, (σ j i w).Good := fun j i w hw => (((gx j).irr i).2.2 w hw).1.1
  have gσD : ∀ i, ∀ w ∈ W.W, (σD i w).Good := fun i w hw => ((gD.irr i).2.2 w hw).1.1
  have iρ : ∀ w ∈ W.W, AutomorphicRepresentationsGL.IsIsomorphicRep (ρ w) (σ j₀ i₀ w) := fun w hw =>
    (gM.uniq N irr w (spW w hw)).2 _ _ (hρ w (spW w hw)).1 (lN w hw)
  let lam : Pl E → Multiset ℂ := fun w => AutomorphicTensorProduct.sat (σ j₀ i₀ w)
  have sσ : ∀ w ∈ W.W, w ∉ S → (σ j₀ i₀ w).Sph := fun w hw hs => by
    have gr := (hρ w (spW w hw)).1.1
    obtain ⟨-, -, h3, -⟩ := lo hO hH E (n + 1) w pos (ρ w) gr
    exact (h3 _ (iρ w hw)).2.1.2 ((hρ w (spW w hw)).2 hs)
  have allW : ∀ f : ∀ w : Pl E, Rp (GLv (Fin (n + 1)) w), (∀ w ∈ W.W, (f w).Good) →
      (∀ w ∈ W.W, w ∉ S₁ → (f w).Sph ∧ AutomorphicTensorProduct.sat (f w) = lam w) → (∀ w ∈ T.erase v, AutomorphicRepresentationsGL.IsIsomorphicRep (f w) (σ j₀ i₀ w)) →
      ∀ w ∈ W.W, w ≠ v → AutomorphicRepresentationsGL.IsIsomorphicRep (f w) (ρ w) := fun f gf a b w hw e => by
    refine iso_tr ?_ (iso_symm (iρ w hw))
    by_cases wT : w ∈ T
    · exact b w (Finset.mem_erase.2 ⟨e, wT⟩)
    · have hs : w ∉ S₁ := fun q' => wT ((hT' w).2 ⟨q', hw⟩)
      obtain ⟨-, -, -, -, -, -, -, h8⟩ := lo hO hH E (n + 1) w pos (σ j₀ i₀ w) (gσ _ _ w hw)
      obtain ⟨p1, p2⟩ := a w hw hs
      exact iso_symm ((h8 (sσ w hw (offS w hs))).2.2.2.2.2 _ (gf w hw) p1 p2)
  have spl0 := spW w₀ w₀W
  obtain ⟨m₀, hm⟩ := ex_m0 hO hH lo (fun w hw => gσ j₀ i₀ w hw)
  obtain ⟨-, ⟨l', y, hl', ly⟩, -, -, e, e0, he⟩ := (sco E w₀ (n + 1) (SymplecticTransfer.normalizedHaar _ (Kw w₀ (n + 1) : Set (GLv (Fin (n + 1)) w₀))) pos).2 (ρ w₀) sc
  obtain ⟨L, Cu, -, tr1, -⟩ := he l' y hl'
  obtain ⟨m₁, b₁⟩ := (hO E w₀ (n + 1)).2.2.2.2.2.2.1 _ L
  have t₁ : trK (σ j₀ i₀ w₀) (SimpleTraceFormula.fW (ρ w₀) l' y) ≠ 0 := by
    have : trK (ρ w₀) (SimpleTraceFormula.fW (ρ w₀) l' y) = trK (σ j₀ i₀ w₀) (SimpleTraceFormula.fW (ρ w₀) l' y) := SimpleTraceFormula.SmoothConvolutionOperator.tr_iso sc.2.1.1 (iρ w₀ w₀W) L
    rw [← this]
    show SimpleTraceFormula.trR _ (ρ w₀) (SimpleTraceFormula.fW (ρ w₀) l' y) ≠ 0
    rw [tr1, ly]; simpa using e0
  let m : Pl E → ℕ := Function.update m₀ w₀ m₁
  let f₀ : ∀ w : Pl E, GLv (Fin (n + 1)) w → ℂ := Function.update (fun w => congruenceSubgroupIndicator w (n + 1) (m₀ w)) w₀ (SimpleTraceFormula.fW (ρ w₀) l' y)
  have mw : m w₀ = m₁ := Function.update_self ..
  have fw : f₀ w₀ = SimpleTraceFormula.fW (ρ w₀) l' y := Function.update_self ..
  have mo : ∀ w, w ≠ w₀ → m w = m₀ w := fun w e => Function.update_of_ne e ..
  have fo : ∀ w, w ≠ w₀ → f₀ w = congruenceSubgroupIndicator w (n + 1) (m₀ w) := fun w e => Function.update_of_ne e ..
  obtain ⟨fk, hk, hZ, -⟩ := (hIn hO lo E (n + 1) pos).2 v
  let ιs := oI ιD ι
  let cs := optionIndexCount cD c
  let σs : ∀ o, ιs o → ∀ w : Pl E, Rp (GLv (Fin (n + 1)) w) := oS σD σ
  let z : Option (Fin K) → ℂ := fun o => o.elim (-((-1 : ℂ) ^ j₀.val * C)) fun j => (-1 : ℂ) ^ (j.val + j₀.val)
  let Q : Option (Fin K) → Prop := fun o => ∃ j : Fin K, o = some j ∧ Even (j.val + j₀.val)
  have ok : ∀ o, (auxiliaryDatum (ιs o) (fun i => (cs o i : ℂ)) (σs o)).Ok W ∅ := fun o => by
    cases o
    · exact gD.ok
    · exact (gx _).ok
  have cp' : ∀ o i, 0 < cs o i := fun o i => by
    cases o
    · exact gD.pos i
    · exact (gx _).pos i
  have ga : ∀ o i, ∀ w ∈ W.W, (σs o i w).Good := fun o i w hw => by
    cases o
    · exact gσD i w hw
    · exact gσ _ i w hw
  have hvol : ((μ.real {x | q.e x.1 ∈ EverywhereIntegralSet E (n + 1)} : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hv
  have hval : ∀ τ : ProductTestFunction₅ E (n + 1), (∃ w ∈ W.W, SupportedOnRegularSemisimple (τ.f w)) → (∃ w ∈ W.W, CuspLoc (τ.f w)) →
      ∑ j : Fin K, (-1 : ℂ) ^ j.val * (auxiliaryDatum (ι j) (fun i => (c j i : ℂ)) (σ j)).val W τ = (2 * C) * X.val W τ := fun τ rg cl => by
    have t := hSt W τ rg cl
    have u1 : ∀ j, trR μ (subrepOfInvariant₂ M (V j) (hV j)) (fun x => fG W τ (q.e x.1)) =
        μ.real {x | q.e x.1 ∈ EverywhereIntegralSet E (n + 1)} * (auxiliaryDatum (ι j) (fun i => (c j i : ℂ)) (σ j)).val W τ := fun j =>
      ((gx j).tr μ inferInstance inferInstance τ).2
    simp only [u1] at t
    have st : St W 0 τ = X.val W τ := by rw [← hl]; exact xr τ rg
    rw [st] at t
    refine mul_left_cancel₀ hvol ?_
    rw [Finset.mul_sum]
    refine Eq.trans (Finset.sum_congr rfl fun j _ => ?_) (t.trans (by ring))
    ring
  have hid : ∀ (k : ℕ) (τ : ProductTestFunction₅ E (n + 1)), IsRegularUnitOutside W S₁ v τ → τ.f v = fk k → (∀ w ∈ T.erase v, (w = w₀ → CuspLoc (τ.f w))) →
      ∑ o, z o * (auxiliaryDatum (ιs o) (fun i => (cs o i : ℂ)) (σs o)).part W S₁ lam τ = 0 := fun k τ gt _ pq => by
    have c0 : CuspLoc (τ.f w₀) := pq w₀ w₀T rfl
    have id1 := ident hO hH hS (fun j => auxiliaryDatum (ι j) (fun i => (c j i : ℂ)) (σ j)) X (fun j => (-1 : ℂ) ^ j.val) (2 * C)
      (fun j => EvenRankSpectralSide.expansion_admissible_mono (gx j).ok (Finset.empty_subset _)) xo hR vS₁ vW wS₁ w₀W hval lam τ gt c0
    have id2 := (xk S₁ v lam τ hR vS₁ vW gt).2 (.inr ⟨w₀, wS₁, w₀W, c0⟩)
    rw [Fintype.sum_option]
    show -((-1 : ℂ) ^ j₀.val * C) * (auxiliaryDatum ιD (fun i => (cD i : ℂ)) σD).part W S₁ lam τ +
      ∑ j : Fin K, (-1 : ℂ) ^ (j.val + j₀.val) * (auxiliaryDatum (ι j) (fun i => (c j i : ℂ)) (σ j)).part W S₁ lam τ = 0
    have e1 : ∑ j : Fin K, (-1 : ℂ) ^ (j.val + j₀.val) * (auxiliaryDatum (ι j) (fun i => (c j i : ℂ)) (σ j)).part W S₁ lam τ =
        (-1 : ℂ) ^ j₀.val * ∑ j : Fin K, (-1 : ℂ) ^ j.val * (auxiliaryDatum (ι j) (fun i => (c j i : ℂ)) (σ j)).part W S₁ lam τ := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by rw [pow_add]; ring
    rw [e1, id1, id2]
    ring
  have hb1 : ∀ (j : Fin K) (i : ι j), Odd (j₀.val + j.val) → (∀ w ∈ W.W, w ∉ S₁ → (σ j i w).Sph ∧ AutomorphicTensorProduct.sat (σ j i w) = lam w) →
      (∀ w ∈ T.erase v, AutomorphicRepresentationsGL.IsIsomorphicRep (σ j i w) (σ j₀ i₀ w)) → ∀ k, trK (σ j i v) (fk k) = 0 := fun j i od a b k => by
    have irrN : IsIrreducibleSubrepresentation M ((Y j i).map (V j).subtype) := irr_map (hV j) ((gx j).irr i).1
    have leN : (Y j i).map (V j).subtype ≤ V j := Submodule.map_subtype_le _ _
    have sphN' : IsSphericalAtInertPlaces q M ((Y j i).map (V j).subtype) := sph_map q (hV j) ((gx j).irr i).2.1
    have Lm : ∀ w ∈ W.W, IsSplitLocalComponent q M ((Y j i).map (V j).subtype) w (σ j i w) := fun w hw =>
      loc_map q (hV j) (((gx j).irr i).2.2 w hw).1
    have aw := allW (σ j i) (gσ j i) a b
    have lc : ∀ w, cP w ≠ w → w ≠ v → w ≠ cP v → IsSplitLocalComponent q M ((Y j i).map (V j).subtype) w (ρ w) := fun w sw e1 e2 => by
      by_cases wW : w ∈ W.W
      · exact locW_of_iso (Lm w wW) (hρ w sw).1.1 (aw w wW e1)
      · have wc : cP w ∈ W.W := ((W.spec w).1 sw).resolve_left wW
        have ne : cP w ≠ v := fun e => e2 (by rw [← e, cc])
        have a1 : IsSplitLocalComponent q M ((Y j i).map (V j).subtype) (cP w) (ρ (cP w)) :=
          locW_of_iso (Lm _ wc) (hρ _ (spW _ wc)).1.1 (aw _ wc ne)
        have a2 := loc_rc q rfl (cc w) a1
        have a3 := loc_rc q rfl (cc w) (hρ _ (spW _ wc)).1
        exact locW_of_iso a2 (hρ w sw).1.1 ((gM.uniq N irr w sw).2 _ _ a3 (hρ w sw).1)
    have fx := hOd v vS (spW v vW) _ j irrN leN od sphN' lc (σ j i v) (Lm v vW)
    by_contra t
    obtain ⟨-, -, -, h4, -⟩ := lo hO hH E (n + 1) v pos (σ j i v) (gσ j i v vW)
    exact fx (h4 1 _ (hk k).1.1 (hk k).2.2 t)
  have hbad : ∀ o, ¬ Q o → ¬ (o = none) → ∀ i : ιs o, (∀ w ∈ W.W, w ∉ S₁ → (σs o i w).Sph ∧ AutomorphicTensorProduct.sat (σs o i w) = lam w) →
      (∀ w ∈ T.erase v, AutomorphicRepresentationsGL.IsIsomorphicRep (σs o i w) (σs (some j₀) i₀ w)) → ∀ k, trK (σs o i v) (fk k) = 0 := fun o hq hn i a b k => by
    cases o with
    | none => exact (hn rfl).elim
    | some j =>
      exact hb1 j i (by rw [add_comm]; exact Nat.not_even_iff_odd.1 fun e => hq ⟨j, rfl, e⟩) a b k
  obtain ⟨o, hq, ko, i, a, b⟩ := fam (T := T) (S := S₁) (lam := lam) pos hO hH lo (hPo hO hT lo).2 (hS hO hH E (n + 1) W ∅).2
    ιs cs σs ok cp' ga z Q (fun o => o = none) (by rintro _ ⟨j, rfl, e⟩; exact e.neg_one_pow) hT' vT
    (fun w f => w = w₀ → CuspLoc f)
    (fun w hw => tcQ (fun f hf => by
      obtain ⟨-, -, -, -, -, -, h7, -⟩ := lo hO hH E (n + 1) w pos (σ j₀ i₀ w) (gσ _ _ w ((hT' w).1 (Finset.mem_of_mem_erase hw)).2)
      obtain ⟨f', c', -, d, -, e⟩ := h7 f hf
      exact ⟨f', c', d, e⟩) _)
    (o₀ := some j₀) ⟨j₀, rfl, ⟨j₀.val, rfl⟩⟩ (i₀ := i₀) (fun w hw hs => ⟨sσ w hw (offS w hs), rfl⟩) (sσ v vW vS) m f₀
    (fun w hw => by
      by_cases e : w = w₀
      · subst e; rw [fw]; exact L
      · rw [fo w e]; exact congruenceSubgroupIndicator_locallyConstant hO _ _)
    (fun w hw => by
      by_cases e : w = w₀
      · subst e; rw [fw, mw]; exact b₁
      · rw [fo w e, mo w e]; exact ind_bi _ _)
    (fun w hw e => by subst e; rw [fw]; exact Cu)
    (fun w hw => by
      by_cases e : w = w₀
      · subst e; rw [fw]; exact t₁
      · rw [fo w e]; exact hm w ((hT' w).1 (Finset.mem_of_mem_erase hw)).2)
    fk hk hZ hid hbad
  subst ko
  have i' : ιD := i
  have a' : ∀ w ∈ W.W, w ∉ S₁ → (σD i w).Sph ∧ AutomorphicTensorProduct.sat (σD i w) = lam w := a
  have b' : ∀ w ∈ T.erase v, AutomorphicRepresentationsGL.IsIsomorphicRep (σD i w) (σ j₀ i₀ w) := b
  have aw := allW (σD i) (gσD i) a' b'
  obtain ⟨ir, sp, lw⟩ := gD.irr i
  obtain ⟨Pi, hc, hs, hL⟩ := (up E n hB l D (YD i) ir sp).2
    ⟨w₀, ρ w₀, spl0, locW_of_iso (lw w₀ w₀W).1 sc.2.1 (aw w₀ w₀W ne0), sc⟩
  exact ⟨Pi, hc, hs, fun w hw e => iso_tr (iso_symm (aw w hw e)) ((gD.uniq _ ir w (spW w hw)).2 _ _ (lw w hw).1 (hL w (spW w hw)))⟩
end LocallySymmetricDeRham.TraceExpansionComparison
end
end
section
open NumberField Matrix Polynomial Topology MeasureTheory Filter
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicComparison (Rp GLv)
open AutomorphicRepresentationsGL (Cusp)
open SimpleTraceFormula (IsLocallyConstantCompactSupport₂ BiInv doubleCosetIndicator₄ CuspLoc trR finiteRankTrace₃ opR IsTwoSidedHaarMeasure)
open UnitaryBaseChange (IsIrreducibleSubrepresentation IsSmoothAdmissibleUnitarisable)
open UnitaryTraceFormula UnitaryTraceFormula.CharacterIndependence
open scoped Classical SimpleTraceFormula UnitaryBaseChange Matrix Matrix.Norms.Operator
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocallySymmetricDeRham
namespace TraceExpansionComparison
theorem a_zero {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsCMField E] {n : ℕ} {l : AlgebraicWeight₂ (A0 E n)} (hl : wt l = 0) : l.a = 0 := by
  funext τ
  have c : (InfinitePlace.mk τ).IsComplex := IsTotallyComplex.isComplex _
  have e : l.a (AutomorphicRepresentationsGL.coE (⟨_, c⟩ : AutomorphicRepresentationsGL.CP E)) = 0 := congrFun hl ⟨_, c⟩
  rcases InfinitePlace.embedding_mk_eq τ with q | q
  · have e' : AutomorphicRepresentationsGL.coE (⟨_, c⟩ : AutomorphicRepresentationsGL.CP E) = τ := q
    rw [e'] at e
    exact e
  · have e' : AutomorphicRepresentationsGL.coE (⟨_, c⟩ : AutomorphicRepresentationsGL.CP E) = ComplexEmbedding.conjugate τ := q
    rw [e'] at e
    funext j
    have := l.cj (ComplexEmbedding.conjugate τ) j
    rw [show ComplexEmbedding.conjugate (ComplexEmbedding.conjugate τ) = τ from star_star τ, e] at this
    simpa using this
end TraceExpansionComparison
open TraceExpansionComparison
theorem unitaryTwoTwoBaseChange_holds : UnitaryTwoTwoBaseChange := fun h1 up t22 geo ep ok tm lu E _ _ hB u M i I h H N k S ρ w₀ irr dg sph hρ hSp w₀S sc hOd => by
  have h1' := h1
  obtain ⟨h0, hH, hT, hS, hBo, hC, hEu, lo, hIn, hPo, hFr, gpk, gd, mu, cu, tr, hp, sys, sm, tw, gl, sco⟩ := h1
  have hO : LocalOrbitalIntegralBasics := h0.2.2.1
  have ke : Key := kEY h1'
  obtain ⟨hI, hT2⟩ := t22 h1' geo ep ok tm lu E hB u M i I h H
  obtain ⟨l, hl⟩ := hFr.2 E (StandardMatrixAlgebra E (3 + 1)) (3 + 1) (A0 E 3) (Nat.succ_pos 3) 0 (fun _ => antitone_const)
  obtain ⟨D⟩ := EvenRankSpectralSide.ex_df h0 gd hFr l
  have la : l.a = 0 := a_zero hl
  have hM : IsSmoothAdmissibleUnitarisable M := H.harm.hm
  have pos : 0 < 4 := by norm_num
  have cc : ∀ x : Pl E, cP (cP x) = x := AutomorphyLiftingStatement.cPl_cPl
  have : IsTwoSidedHaarMeasure u.g.μf := u.g.hf
  have inj := H.rep.inj
  have eqv := H.rep.eqv
  have cm := H.cmpt
  let V : Fin (Fintype.card u.ι + 1) → Submodule ℂ M.Y := fun j => VectorsOfDegree h j.val
  have hV : ∀ j, ∀ g, ∀ y ∈ V j, M.π g y ∈ V j := fun j g y hy => degreeSubspace_invariant eqv j.val g y hy
  have hv : u.g.μf.real {x | u.q.e x.1 ∈ EverywhereIntegralSet E (3 + 1)} ≠ 0 := by
    have Sf := h0.2.2.2.2.1 E u.𝔅 4 u.A pos
    have e : {g : UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E u.𝔅 | u.q.e g.1 ∈ EverywhereIntegralSet E (3 + 1)} = (UnitaryOrbitalIntegral.U1 u.q : Set _) :=
      Set.ext fun _ => (UnitaryOrbitalIntegral.mem_U1 u.q).symm
    rw [e]
    have o := UnitaryOrbitalIntegral.U1_open u.q Sf
    have k' := UnitaryOrbitalIntegral.U1_cpt u.q Sf
    have p : 0 < u.g.μf (UnitaryOrbitalIntegral.U1 u.q : Set _) := o.measure_pos u.g.μf ⟨1, one_mem _⟩
    exact (ENNReal.toReal_pos p.ne' k'.measure_lt_top.ne).ne'
  have hSt : ∀ (W : UnitaryTraceComparison.Half E) (τ : ProductTestFunction₅ E (3 + 1)), (∃ w ∈ W.W, SupportedOnRegularSemisimple (τ.f w)) → (∃ w ∈ W.W, CuspLoc (τ.f w)) →
      ∑ j : Fin (Fintype.card u.ι + 1), (-1 : ℂ) ^ j.val * trR u.g.μf (subrepOfInvariant₂ M (V j) (hV j)) (fun x => fG W τ (u.q.e x.1)) =
        u.g.μf.real {x | u.q.e x.1 ∈ EverywhereIntegralSet E (3 + 1)} * (2 * 6 ^ Fintype.card (AutomorphicRepresentationsGL.CP E)) * St W 0 τ := fun W τ rg cl => by
    obtain ⟨ιM, cM, YM, σM, gM⟩ := gpk h0 hH lo E 4 _ _ u.q pos M hM W
    have lc := (gM.tr u.g.μf inferInstance inferInstance τ).1
    rw [← hT2 W τ rg cl]
    exact (tr_dec u.unitaryFiniteAdelicGroupProperty hM u.g.μf V hV (fun j => pk inj cm j.val) (fun j y => degreeProjection_mem₂ inj cm j.val y)
      (fun j y hy => degreeProjection_eq_self inj cm j.val y hy) (fun j g y => degreeProjection_equivariant₂ inj eqv cm j.val g y) (sum_degreeProjection₂ inj cm)
      (fun j => (-1 : ℂ) ^ j.val) I (fun j y hy => hI y j.val hy) lc).symm
  have kK : k < Fintype.card u.ι + 1 := by
    obtain ⟨y, hy, y0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot irr.1
    have : h y ≠ 0 := fun e => y0 (inj (by rw [e, map_zero]))
    obtain ⟨x, hx⟩ := Function.ne_iff.1 this
    obtain ⟨P, hP⟩ := Function.ne_iff.1 hx
    have e : P.card = k := by
      by_contra q
      exact hP (dg y hy x P q)
    exact Nat.lt_succ_of_le (e ▸ Finset.card_le_univ P)
  let j₀ : Fin (Fintype.card u.ι + 1) := ⟨k, kK⟩
  have hN : N ≤ V j₀ := fun y hy => dg y hy
  obtain ⟨W, w₀W⟩ := half_at (hSp w₀ w₀S).1
  obtain ⟨v, vW, vS⟩ := ((UnitaryBaseChange.LocT.W_inf W).sdiff S.finite_toSet).nonempty
  obtain ⟨v', vW', vS'⟩ := ((UnitaryBaseChange.LocT.W_inf W).sdiff (insert v S).finite_toSet).nonempty
  have vv : v' ≠ v := fun e => vS' (by simp [e])
  have vS'' : v' ∉ S := fun e => vS' (by simp [e])
  have hOd' : ∀ v ∉ S, cP v ≠ v → ∀ (N' : Submodule ℂ M.Y) (j : Fin (Fintype.card u.ι + 1)), IsIrreducibleSubrepresentation M N' → N' ≤ V j →
      Odd (j₀.val + j.val) → IsSphericalAtInertPlaces u.q M N' → (∀ w, cP w ≠ w → w ≠ v → w ≠ cP v → IsSplitLocalComponent u.q M N' w (ρ w)) →
      ∀ ρ', IsSplitLocalComponent u.q M N' v ρ' → ¬ AutomorphicRepresentationsGL.Fixes ρ' (PrincipalCongruenceSubgroup₆ v (3 + 1) 1) := fun v vS sv N' j ir le od sp lc ρ' lw =>
    hOd v vS sv N' j.val ir (fun y hy => le hy) od sp lc ρ' lw
  obtain ⟨P1, c1, s1, r1⟩ := half (n := 3) h1' up ke hB l hl D u.q hM V hV u.g.μf hv (6 ^ Fintype.card (AutomorphicRepresentationsGL.CP E)) hSt j₀ irr hN sph hρ
    w₀S sc hOd' w₀W vW vS
  obtain ⟨P2, c2, s2, r2⟩ := half (n := 3) h1' up ke hB l hl D u.q hM V hV u.g.μf hv (6 ^ Fintype.card (AutomorphicRepresentationsGL.CP E)) hSt j₀ irr hN sph hρ
    w₀S sc hOd' w₀W vW' vS''
  have spW : ∀ w ∈ W.W, cP w ≠ w := fun w hw => (W.spec w).2 (.inl hw)
  have ae : ∀ (P : Cusp E (Fin (3 + 1))) (x : Pl E), (∀ w ∈ W.W, w ≠ x → AutomorphicRepresentationsGL.IsIsomorphicRep (ρ w) (P.loc w)) →
      ∀ᶠ w in cofinite, w ∈ W.W → (P.loc w).Sph ∧ AutomorphicTensorProduct.sat (P.loc w) = AutomorphicTensorProduct.sat (ρ w) := fun P x r =>
    ae_off (insert x S) fun w hs hw => by
      have wx : w ≠ x := fun e => hs (by simp [e])
      have wS : w ∉ S := fun e => hs (by simp [e])
      obtain ⟨-, -, h3, -⟩ := lo hO hH E 4 w pos (ρ w) (hρ w (spW w hw)).1.1
      obtain ⟨-, p, q⟩ := h3 _ (r w hw wx)
      have sw := (hρ w (spW w hw)).2 wS
      exact ⟨p.2 sw, q sw⟩
  obtain rfl := eqPi sm tw c1 c2 (ae P1 v r1) (ae P2 v' r2)
  have rW : ∀ w ∈ W.W, AutomorphicRepresentationsGL.IsIsomorphicRep (ρ w) (P1.loc w) := fun w hw => by
    by_cases e : w = v
    · subst e; exact r2 w hw vv.symm
    · exact r1 w hw e
  rw [la] at c1
  refine ⟨P1, c1, s1, fun w sw => ?_⟩
  by_cases wW : w ∈ W.W
  · exact rW w wW
  · have wc : cP w ∈ W.W := ((W.spec w).1 sw).resolve_left wW
    obtain ⟨ιM, cM, YM, σM, gM⟩ := gpk h0 hH lo E 4 _ _ u.q pos M hM W
    have a3 := loc_rc (n := 3) u.q rfl (cc w) (hρ _ (spW _ wc)).1
    exact iso_tr ((gM.uniq N irr w sw).2 _ _ (hρ w sw).1 a3)
      (ConjugatePlaceRepresentation.rc_cusp gl pos c1.2.1 rfl (cc w) (hρ _ (spW _ wc)).1.1 (rW _ wc))
end LocallySymmetricDeRham
end
end
