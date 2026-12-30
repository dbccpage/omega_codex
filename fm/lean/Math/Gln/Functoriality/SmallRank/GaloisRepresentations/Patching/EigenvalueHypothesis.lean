import Gln.Functoriality.SmallRank.HeckeAlgebras.TaylorWilesSystems.ResidualFormsOperators
import Gln.Functoriality.SmallRank.GaloisRepresentations.Patching.BaseLevelHeckeModules
set_option linter.unusedSectionVars false
namespace RankTwoModularityLifting
section
open scoped Matrix Classical NumberField Pointwise
open IsDedekindDomain IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing
namespace LR.BaseLevelHeckeModules
open _root_.TameTaylorWilesSystems _root_.TameTaylorWilesSystems.TaylorWilesLevels
export _root_.TameTaylorWilesSystems (Adm HasSameResidualTraces Fv Gd Pl rc)
noncomputable section
def EigHyp : Prop := ∀ (l a : ℕ) [Fact l.Prime] (E : Cf l) (F L : Fld) [NumberField L] (T : Finset (Ideal Zb))
  (ρb : Rep a (kl l)) (Γ : Type) [Group Γ] (U Δ : Subgroup Γ) (D : Fac F L T a Γ U) (ι : Type) [Fintype ι]
  [DecidableEq ι] (τ : Γ → Matrix ι ι (OE E)) (𝒜 : Aut D Δ E τ) (Q : Finset (Pl L)) (b : Pl L → Fin a → ℕ)
  (w : Pl L) (P : Ideal Zb) (φ : G) (ϖ : (Fv w)ˣ) (ϖ' : ∀ w' : Pl L, (Fv w')ˣ) (N : ℕ),
  LI.Res F L T E ρb → Adm F T Q b (1 : ∀ w : Pl L, Fin a → Fv w → Ql l) → w ∉ Q → Gd F T w →
  (∀ w' ∈ Q, Apart F w w') → Ov w P → IsFrob L P φ → rc w P φ⁻¹ = ϖ → Unif ϖ → (∀ w', Unif (ϖ' w')) →
  a ≤ l ^ N → l ^ N ∣ Ideal.absNorm w.asIdeal - 1 →
  (∃ x, 𝒜.OccursAtLevel₂ ∅ 0 1 x ∧ HasSameResidualTraces L ρb (𝒜.r x)) →
  let J := {j : Pl L × Ideal Zb × G // Gd F T j.1 ∧ Ov j.1 j.2.1 ∧ IsFrob L j.2.1 j.2.2 ∧
    ∀ w' ∈ insert w Q, Apart F j.1 w'}
  let O : J → Module.End (kl l) (Γ → ι → kl l) := fun j =>
    hkR (D.tr j.1.1 (kl l) ι) (Kx j.1.1 a) (Kx j.1.1 a) 1 (diagonalPowerOnSet (ϖ' j.1.1) (firstS a 1))
  let t : J → kl l := fun j => (ρb j.1.2.2⁻¹).val.trace
  ∀ j ≤ a, ∃ M : ℕ, ∀ m ∈ D.S Δ (fun g => (τ g).map (rs E)) (insert w Q) (Function.update b w fun i => i.val) 1 ⊓
      ⨅ j', (O j').maxGenEigenspace (t j'),
    ((∑ S ∈ Finset.univ.powersetCard j, hkR (D.tr w (kl l) ι) (IwahoriSubgroup₃ w a) (IwahoriSubgroup₃ w a) 1 (diagonalPowerOnSet ϖ S) -
      ((ρb φ⁻¹).val.charpoly.roots).esymm j • 1 : Module.End (kl l) (Γ → ι → kl l)) ^ M) m = 0
end
end LR.BaseLevelHeckeModules
end
section
open scoped Matrix Classical NumberField Pointwise
open IsDedekindDomain IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing
namespace LR.EhH
open _root_.TameTaylorWilesSystems _root_.TameTaylorWilesSystems.ResidualEigenvalues
export _root_.TameTaylorWilesSystems (Adm Fv Pl hk)
noncomputable section
open _root_.TameTaylorWilesSystems.IwahoriCharacters _root_.TameTaylorWilesSystems.SphericalAtGoodPlaces _root_.TameTaylorWilesSystems.CgF _root_.TameTaylorWilesSystems.IntegralTwistedLevel _root_.TameTaylorWilesSystems.ReducedTraces _root_.TameTaylorWilesSystems.IntegralEigenvalues₂ _root_.TameTaylorWilesSystems.FormsBaseChangeConditions _root_.TameTaylorWilesSystems.HeckeOperatorCongruence _root_.TameTaylorWilesSystems.ReductionIsomorphism _root_.TameTaylorWilesSystems.CommonEigenvector₂ _root_.TameTaylorWilesSystems.CongruenceKernel _root_.TameTaylorWilesSystems.HeckeStability _root_.TameTaylorWilesSystems.TriangularCharpoly _root_.TameTaylorWilesSystems.OneDimHeckeRatio _root_.TameTaylorWilesSystems.ResidualOperators₂
variable {l : ℕ} [Fact l.Prime] {E : Cf l} {F L : Fld} [NumberField L] {T : Finset (Ideal Zb)} {a : ℕ}
  {Γ : Type} [Group Γ] {U Δ : Subgroup Γ} (D : Fac F L T a Γ U) {ι : Type} [Fintype ι] [DecidableEq ι]
end
end LR.EhH
namespace LR.BaseLevelHeckeModules
open _root_.TameTaylorWilesSystems _root_.TameTaylorWilesSystems.TaylorWilesLevels
export _root_.TameTaylorWilesSystems (Adm Fv Pl hk)
open scoped Matrix Classical NumberField Pointwise
open IsDedekindDomain IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing
theorem eigHyp : EigHyp := by
  intro l a _ E F L _ T ρb Γ _ U Δ D ι _ _ τ 𝒜 Q b w P φ ϖ ϖ' N hRes hAdm hwQ hGd hap hOv hφ hrc hϖ
    hϖ' haN hd hx
  obtain ⟨x₀, -, hx₀⟩ := hx
  obtain ⟨χw, hχ, hχ1, hreg⟩ := RootOfUnityCharacter₂.exists_chi (l := l) w a N haN hd
  have ha : 0 < a := hRes.pos
  let χ : ∀ w' : Pl L, Fin a → Fv w' → Ql l := Function.update 1 w χw
  have hχw : χ w = χw := Function.update_self _ _ _
  have hχo : ∀ w', w' ≠ w → χ w' = 1 := fun w' h => Function.update_of_ne h _ _
  let b' : Pl L → Fin a → ℕ := Function.update b w fun i => i.val
  have hb' : b' w = fun i => i.val := Function.update_self _ _ _
  have hbo : ∀ w', w' ≠ w → b' w' = b w' := fun w' h => Function.update_of_ne h _ _
  have hQ : Adm F T (insert w Q) b' χ := by
    refine ⟨fun w' hw' => ?_, fun w1 h1 w2 h2 hne => ?_⟩
    · by_cases e : w' = w
      · subst e
        rw [hb', hχw]
        exact ⟨hGd, fun i j h => h, fun i => i.2, hχ⟩
      · have hm := Finset.mem_of_mem_insert_of_ne hw' e
        rw [hbo w' e, hχo w' e]
        exact ⟨(hAdm.1 w' hm).1, (hAdm.1 w' hm).2.1, (hAdm.1 w' hm).2.2.1,
          fun _ => ⟨rfl, fun _ _ _ _ => by simp, fun _ _ => rfl⟩⟩
    · by_cases e1 : w1 = w
      · subst e1
        exact hap w2 (Finset.mem_of_mem_insert_of_ne h2 (Ne.symm hne))
      · by_cases e2 : w2 = w
        · subst e2
          intro P1 P2 o1 o2 hs
          obtain ⟨g, hg, rfl⟩ := hs
          exact hap w1 (Finset.mem_of_mem_insert_of_ne h1 e1) _ P1 o2 o1
            ⟨g⁻¹, Subgroup.inv_mem _ hg, by rw [inv_smul_smul]⟩
        · exact hAdm.2 w1 (Finset.mem_of_mem_insert_of_ne h1 e1) w2
            (Finset.mem_of_mem_insert_of_ne h2 e2) hne
  have hχ1' : ∀ w' ∈ insert w Q, ∀ j y, Valued.v y = 1 → ‖χ w' j y - 1‖ < 1 := by
    intro w' _ j y hy
    by_cases e : w' = w
    · subst e
      rw [hχw]; exact hχ1 j y hy
    · rw [hχo w' e]; simp
  have hqa : (Ideal.absNorm w.asIdeal : kl l) = 1 ∨ a = 1 := by
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · right
      have : a ≤ 1 := by simpa using haN
      omega
    · left
      have hl : l ∣ Ideal.absNorm w.asIdeal - 1 := (dvd_pow_self l hN.ne').trans hd
      have hpos : 1 ≤ Ideal.absNorm w.asIdeal := Nat.pos_of_ne_zero fun h =>
        w.ne_bot (Ideal.absNorm_eq_zero_iff.1 h)
      obtain ⟨k, hk⟩ := hl
      have e : Ideal.absNorm w.asIdeal = 1 + l * k := by omega
      rw [e]
      simp
  exact ResidualEigenvalues.core D 𝒜 hQ (Finset.mem_insert_self _ _) hb' hχ1' (by rw [hχw]; exact hreg) hRes.cm ha
    hRes.ovr.1 (fun V hV => hRes.irr V fun h hh v hv => hV h hh.1 v hv) hOv hφ hrc hϖ ϖ' hϖ' x₀ hx₀ hqa
end LR.BaseLevelHeckeModules
end
end RankTwoModularityLifting
