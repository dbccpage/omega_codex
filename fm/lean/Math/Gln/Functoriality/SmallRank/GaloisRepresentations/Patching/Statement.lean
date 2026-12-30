import Gln.Functoriality.SmallRank.AutomorphicForms.UnitaryDefinitions.AnisotropicGroup
import Gln.Functoriality.SmallRank.Statements.CMFields.TensorSymmetricPowers
import Gln.Functoriality.SmallRank.GaloisRepresentations.Automorphy.LocalGlobalCompatibility
import Gln.Functoriality.SmallRank.GaloisRepresentations.PotentialAutomorphy.TwistingAndInduction
import Gln.Functoriality.SmallRank.GaloisRepresentations.Basics.BrauerNesbitt
import Gln.Functoriality.SmallRank.GaloisRepresentations.Patching.IndexTwoSubgroups
import Gln.Functoriality.SmallRank.AutomorphicForms.WeightCongruences.Main
import Gln.Functoriality.SmallRank.GaloisRepresentations.ConjugateSelfDual.UnramifiedCMExtension
import Gln.Functoriality.SmallRank.ClassFieldTheory.CMHeckeCharacters.UnramifiedExtension
section
open scoped NumberField Matrix Classical
open NumberField Polynomial Filter
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicRepresentationsGL (Cusp CycExt)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryTraceFormula
def QuadraticPatching : Prop := ∀ (k : Fld) [NumberField k] (p : ℕ) [Fact p.Prime] (ι : Ql p ≃+* ℂ) (N : ℕ) (H : Ideal Zb → ℂ[X])
  (𝒢 : Set (Ideal Zb)), (∀ (B : Finset (Ideal Zb)) (X : Fld), FiniteDimensional ℚ X → GalOver k X →
    ∃ (k' : Fld) (_ : NumberField k') (r' : Rep N (Ol p)) (T : Finset ℕ), k ≤ k' ∧ (Gal k').relIndex (Gal k) = 2 ∧ LinearlyDisjointFromGalois k k' X ∧
      IsRep (Gal k') r' ∧ AutomorphicRepresentationsGL.IsSemisimpleOn₂ (Gal k') (gen r') ∧
      (∀ P : Ideal Zb, P.IsMaximal → Off T P → Dec P ≤ Gal k' → UnitarySimilitudeShimura.HasFrobeniusCharpoly ι k' P r' (H P)) ∧
      ∀ P ∈ B, P ∈ 𝒢 → P.IsMaximal → SplitAt P k k' ∧ UnitarySimilitudeShimura.HasFrobeniusCharpoly ι k' P r' (H P)) →
  ∃ r : Rep N (Ol p), IsRep (Gal k) r ∧ AutomorphicRepresentationsGL.IsSemisimpleOn₂ (Gal k) (gen r) ∧ ∀ P ∈ 𝒢, P.IsMaximal → UnitarySimilitudeShimura.HasFrobeniusCharpoly ι k P r (H P)
structure IsQuadraticStep (k : Fld) [NumberField k] (R T : Finset ℕ) (X : Fld) (e : ℤ) (k' : Fld) [NumberField k'] (m : ℕ) (δ : Qb)
    (η : AutomorphicRepresentationsGL.Hecke k) : Prop where
  pr : m.Prime ∧ m ∉ T
  sq : δ ^ 2 = e * m
  mem : δ ∈ k'
  cyc : ∃ s σ, CycExt k k' 2 s σ η
  idx : (Gal k').relIndex (Gal k) = 2
  deg : Module.finrank ℚ k' = 2 * Module.finrank ℚ k
  dis : LinearlyDisjointFromGalois k k' X
  spl : ∀ l ∈ R, l.Prime → ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → Dec P ≤ Gal (IntermediateField.adjoin ℚ {δ})
  at' : ∀ P : Ideal Zb, Dec P ≤ Gal (IntermediateField.adjoin ℚ {δ}) → SplitAt P k k'
  ram : ∃ v : Pl k, (m : 𝓞 k) ∈ v.asIdeal ∧ ∃ x : (Fv k v)ˣ, ‖x.val‖ = 1 ∧ η.loc v x ≠ 1
def QuadraticStepExistence : Prop := AllK fun k _ _ => (∀ (R T : Finset ℕ) (X : Fld), FiniteDimensional ℚ X → GalOver k X → AutomorphicTensorProduct.IsUnramifiedCMField k →
    ∃ (k' : Fld) (_ : NumberField k') (_ : IsCMField k') (m : ℕ) (δ : Qb) (η : AutomorphicRepresentationsGL.Hecke k), IsQuadraticStep k R T X 1 k' m δ η ∧ AutomorphicTensorProduct.IsUnramifiedCMField k') ∧
  ∃ R₀ : Finset ℕ, ∀ (R T : Finset ℕ) (X : Fld), R₀ ⊆ R → FiniteDimensional ℚ X → GalOver k X →
    ∃ (k' : Fld) (_ : NumberField k') (_ : IsCMField k') (m : ℕ) (δ : Qb) (η : AutomorphicRepresentationsGL.Hecke k), IsQuadraticStep k R T X (-1) k' m δ η ∧
      m % 8 = 7 ∧ AutomorphicTensorProduct.IsUnramifiedCMField k'
def RamifiedCuspidalBaseChange : Prop := ∀ (k k' : Fld) [NumberField k] [NumberField k'] [IsCMField k] [IsCMField k'] s σ η (C : CycExt k k' 2 s σ η)
  (N : ℕ) (P : Cusp k (Fin N)), 0 < N → P.IsRegularAlgebraicConjSelfDual → (∃ v, (P.loc v).Sph ∧ ∃ x : (Fv k v)ˣ, ‖x.val‖ = 1 ∧ η.loc v x ≠ 1) →
  ∃ P' : Cusp k' (Fin N), P'.IsRegularAlgebraicConjSelfDual ∧ ∀ w, (P.loc (AutomorphicTensorProduct.und C.le w)).Sph →
    (P'.loc w).Sph ∧ AutomorphicTensorProduct.sat (P'.loc w) = (AutomorphicTensorProduct.sat (P.loc (AutomorphicTensorProduct.und C.le w))).map (· ^ AutomorphicTensorProduct.fd C.le w)
structure Gd (k E₀ : Fld) [NumberField k] [IsCMField k] (N p : ℕ) : Prop where
  iq : ImaginaryQuadratic E₀
  le : E₀ ≤ k
  two : ∃ (d : ℕ) (δ : Qb), d % 8 = 7 ∧ δ ∈ E₀ ∧ δ ^ 2 = -(d : Qb)
  unr : AutomorphicTensorProduct.IsUnramifiedCMField k
  spl : ∀ l : ℕ, l.Prime → l ≤ N + 1 ∨ l = p → ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → Dec P ≤ Gal E₀
def PlaceSplittingProperties : Prop := (∀ (k E₀ : Fld) [NumberField k] [IsCMField k] (N p : ℕ), p.Prime → Gd k E₀ N p →
    (∃ (m : ℕ) (x : Qb), ¬ IsSquare m ∧ x ∈ k ∧ x ^ 2 = m) → 2 * N + 8 ≤ Module.finrank ℚ k → IsLargeBaseField k E₀ N p) ∧
  (∀ (k E₀ : Fld) [NumberField k] [IsCMField k] (w : Pl k) (v : UnitarySimilitudeShimura.Over k w), ImaginaryQuadratic E₀ → E₀ ≤ k →
    (Dec v.P ≤ Gal E₀ → UnitarySimilitudeShimura.SplitE E₀ w) ∧ (UnitarySimilitudeShimura.SplitE E₀ w → cP w ≠ w)) ∧
  (∀ (k : Fld) [NumberField k], (∀ P : Ideal Zb, P.IsMaximal → ∃ (w : Pl k) (v : UnitarySimilitudeShimura.Over k w), v.P = P) ∧
    (∀ (w w' : Pl k) (v : UnitarySimilitudeShimura.Over k w) (v' : UnitarySimilitudeShimura.Over k w'), v.P = v'.P → w = w') ∧ (∀ w : Pl k, Nonempty (UnitarySimilitudeShimura.Over k w)) ∧
    (∀ (w : Pl k) (v : UnitarySimilitudeShimura.Over k w) (l : ℕ), (l : 𝓞 k) ∈ w.asIdeal ↔ (l : Zb) ∈ v.P) ∧
    ∀ S : Set (Pl k), S.Finite → ∃ T : Finset ℕ, (∀ l ∈ T, l.Prime) ∧ (∀ w ∈ S, ∃ l ∈ T, (l : 𝓞 k) ∈ w.asIdeal) ∧
      ∀ (w : Pl k) (v : UnitarySimilitudeShimura.Over k w), Off T v.P → w ∉ S) ∧
  ∀ (k k' : Fld) [NumberField k] [NumberField k'] (h : k ≤ k') (w : Pl k') (v : UnitarySimilitudeShimura.Over k' w),
    (∃ u : UnitarySimilitudeShimura.Over k (AutomorphicTensorProduct.und h w), u.P = v.P) ∧ (SplitAt v.P k k' → AutomorphicTensorProduct.fd h w = 1 ∧ SymplecticTransfer.qv w = SymplecticTransfer.qv (AutomorphicTensorProduct.und h w)) ∧
    ∀ [IsCMField k] [IsCMField k'], (cP w = w → cP (AutomorphicTensorProduct.und h w) = AutomorphicTensorProduct.und h w) ∧
      ∀ E₀ : Fld, UnitarySimilitudeShimura.SplitE E₀ (AutomorphicTensorProduct.und h w) → UnitarySimilitudeShimura.SplitE E₀ w
def ConjugateSelfDualPolarisation : Prop := AllL fun k _ _ p _ ι => ∀ (N : ℕ) (P : Cusp k (Fin N)) (r : Rep N (Ol p)), 0 < N → P.IsRegularAlgebraicConjSelfDual →
  (∀ᶠ w in cofinite, (P.loc w).Sph) ∧ (IsRep (Gal k) r → AutomorphicRepresentationsGL.IsSemisimpleOn₂ (Gal k) (gen r) →
    (∀ (w : Pl k) (v : UnitarySimilitudeShimura.Over k w), w ∉ ovP k p → (P.loc w).Sph → UnitarySimilitudeShimura.HasFrobeniusCharpoly ι k v.P r (NormalizedHeckePolynomial N w (AutomorphicTensorProduct.sat (P.loc w)))) → UnitarySimilitudeShimura.IsConjugateSelfDual k r)
def GaloisRepExistenceOverGoodFields : Prop := AllL fun k _ _ p _ ι => ∀ (E₀ : Fld) (N : ℕ) (P : Cusp k (Fin N)), 0 < N → Gd k E₀ N p → P.IsRegularAlgebraicConjSelfDual → SphIn P →
  ∃ r : Rep N (Ol p), AtS ι E₀ (ovP k p ∪ {w | ¬ (P.loc w).Sph}) (fun w => AutomorphicTensorProduct.sat (P.loc w)) r
def GaloisRepresentationsFromPatching : Prop := QuadraticPatching → QuadraticStepExistence → RamifiedCuspidalBaseChange → PlaceSplittingProperties → ConjugateSelfDualPolarisation → GaloisRepresentationsOfCuspForms → GaloisRepExistenceOverGoodFields ∧ WeakGaloisRepresentationsOfCuspForms
end UnitaryTraceFormula
end
end
section
open scoped NumberField Matrix Classical
open NumberField Polynomial Filter
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicRepresentationsGL (Cusp CycExt)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryTraceFormula
namespace GaloisPatchingCM
def Hh {k : Fld} [NumberField k] [IsCMField k] (N : ℕ) (Pi : Cusp k (Fin N)) (Q : Ideal Zb) : ℂ[X] :=
  if h : ∃ (w : Pl k), ∃ v : UnitarySimilitudeShimura.Over k w, v.P = Q then NormalizedHeckePolynomial N h.choose (AutomorphicTensorProduct.sat (Pi.loc h.choose)) else 0
theorem heckePolynomialUnderPrimeCM_eq (hL : PlaceSplittingProperties) {k : Fld} [NumberField k] [IsCMField k] (N : ℕ) (Pi : Cusp k (Fin N)) {w : Pl k}
    (v : UnitarySimilitudeShimura.Over k w) : Hh N Pi v.P = NormalizedHeckePolynomial N w (AutomorphicTensorProduct.sat (Pi.loc w)) := by
  have h : ∃ (w : Pl k), ∃ v' : UnitarySimilitudeShimura.Over k w, v'.P = v.P := ⟨w, v, rfl⟩
  obtain ⟨v', hv'⟩ := h.choose_spec
  have e : h.choose = w := (hL.2.2.1 k).2.1 _ _ v' v hv'
  rw [Hh, dif_pos h, e]
structure QuadraticStepData {k : Fld} [NumberField k] [IsCMField k] {p : ℕ} [Fact p.Prime] (ι : Ql p ≃+* ℂ) {N : ℕ}
    (Pi : Cusp k (Fin N)) (𝒢 : Set (Ideal Zb)) (R : Finset ℕ) (X : Fld) (k' : Fld) [NumberField k'] [IsCMField k']
    (e : ℤ) (m : ℕ) (δ : Qb) (η : AutomorphicRepresentationsGL.Hecke k) (E' : Fld) (Pi' : Cusp k' (Fin N)) (r' : Rep N (Ol p)) : Prop where
  qs : ∃ T, IsQuadraticStep k R T X e k' m δ η
  le : k ≤ k'
  iq : ImaginaryQuadratic E'
  le' : E' ≤ k'
  bc : ∀ w', (Pi.loc (AutomorphicTensorProduct.und le w')).Sph → (Pi'.loc w').Sph ∧
    AutomorphicTensorProduct.sat (Pi'.loc w') = (AutomorphicTensorProduct.sat (Pi.loc (AutomorphicTensorProduct.und le w'))).map (· ^ AutomorphicTensorProduct.fd le w')
  rep : AtS ι E' (ovP k' p ∪ {w | ¬ (Pi'.loc w).Sph}) (fun w => AutomorphicTensorProduct.sat (Pi'.loc w)) r'
  sp : ∀ l ∈ R, l.Prime → ∀ Q ∈ 𝒢, Q.IsMaximal → (l : Zb) ∈ Q → ∀ (w' : Pl k') (v : UnitarySimilitudeShimura.Over k' w'), v.P = Q →
    UnitarySimilitudeShimura.SplitE E' w'
section
variable {k : Fld} [NumberField k] [IsCMField k] {p : ℕ} [Fact p.Prime] {ι : Ql p ≃+* ℂ} {N : ℕ}
  {Pi : Cusp k (Fin N)} {𝒢 : Set (Ideal Zb)} {R : Finset ℕ} {X : Fld} {k' : Fld} [NumberField k'] [IsCMField k']
  {e : ℤ} {m : ℕ} {δ : Qb} {η : AutomorphicRepresentationsGL.Hecke k} {E' : Fld} {Pi' : Cusp k' (Fin N)} {r' : Rep N (Ol p)}
theorem frob (hL : PlaceSplittingProperties) (D : QuadraticStepData ι Pi 𝒢 R X k' e m δ η E' Pi' r') {w' : Pl k'} (v' : UnitarySimilitudeShimura.Over k' w')
    (hsp : (Pi.loc (AutomorphicTensorProduct.und D.le w')).Sph) (hp : (p : Zb) ∉ v'.P) (hE : UnitarySimilitudeShimura.SplitE E' w')
    (hsa : SplitAt v'.P k k') : UnitarySimilitudeShimura.HasFrobeniusCharpoly ι k' v'.P r' (Hh N Pi v'.P) := by
  obtain ⟨⟨u, hu⟩, h2, -⟩ := hL.2.2.2 k k' D.le w' v'
  obtain ⟨hf, hq⟩ := h2 hsa
  obtain ⟨s1, s2⟩ := D.bc w' hsp
  have hnp : w' ∉ ovP k' p ∪ {w | ¬ (Pi'.loc w).Sph} := by
    rintro (h | h)
    · exact hp (((hL.2.2.1 k').2.2.2.1 w' v' p).1 h)
    · exact h s1
  have h3 := D.rep.2.2 w' v' hnp hE
  have e1 : NormalizedHeckePolynomial N (AutomorphicTensorProduct.und D.le w') (AutomorphicTensorProduct.sat (Pi.loc (AutomorphicTensorProduct.und D.le w'))) = NormalizedHeckePolynomial N w' (AutomorphicTensorProduct.sat (Pi'.loc w')) := by
    simp only [NormalizedHeckePolynomial]
    rw [s2, hf, hq]
    simp
  rw [← hu, heckePolynomialUnderPrimeCM_eq hL N Pi u, hu, e1]
  exact h3
end
theorem step (hP : QuadraticPatching) (hL : PlaceSplittingProperties) {k : Fld} [NumberField k] [IsCMField k] {p : ℕ} [Fact p.Prime]
    (ι : Ql p ≃+* ℂ) (N : ℕ) (Pi : Cusp k (Fin N)) (𝒢 : Set (Ideal Zb))
    (hfin : {w : Pl k | ¬ (Pi.loc w).Sph}.Finite)
    (h𝒢 : ∀ Q ∈ 𝒢, ∀ (w : Pl k) (v : UnitarySimilitudeShimura.Over k w), v.P = Q → (Pi.loc w).Sph ∧ (p : Zb) ∉ Q)
    (hs : ∀ (R : Finset ℕ) (X : Fld), FiniteDimensional ℚ X → GalOver k X →
      ∃ (k' : Fld) (_ : NumberField k') (_ : IsCMField k') (e : ℤ) (m : ℕ) (δ : Qb) (η : AutomorphicRepresentationsGL.Hecke k) (E' : Fld)
        (Pi' : Cusp k' (Fin N)) (r' : Rep N (Ol p)), QuadraticStepData ι Pi 𝒢 R X k' e m δ η E' Pi' r') :
    ∃ r : Rep N (Ol p), IsRep (Gal k) r ∧ AutomorphicRepresentationsGL.IsSemisimpleOn₂ (Gal k) (gen r) ∧
      ∀ Q ∈ 𝒢, Q.IsMaximal → UnitarySimilitudeShimura.HasFrobeniusCharpoly ι k Q r (Hh N Pi Q) := by
  have hC := hL.2.2.1 k
  have hpr : ∀ Q : Ideal Zb, ∃ l : ℕ, Q.IsMaximal → l.Prime ∧ (l : Zb) ∈ Q := by
    intro Q
    by_cases hQ : Q.IsMaximal
    · obtain ⟨w, v, rfl⟩ := hC.1 Q hQ
      obtain ⟨T, h1, h2, -⟩ := hC.2.2.2.2 {w} (Set.finite_singleton w)
      obtain ⟨l, hl, hlw⟩ := h2 w rfl
      exact ⟨l, fun _ => ⟨h1 l hl, (hC.2.2.2.1 w v l).1 hlw⟩⟩
    · exact ⟨0, fun h => absurd h hQ⟩
  choose f hf using hpr
  obtain ⟨T₀, hT1, -, hT3⟩ := hC.2.2.2.2 _ hfin
  refine hP k p ι N (Hh N Pi) 𝒢 ?_
  intro B X hX hG
  obtain ⟨k', i1, i2, e, m, δ, η, E', Pi', r', D⟩ := hs (B.image f) X hX hG
  obtain ⟨T, q⟩ := D.qs
  have hGE : Gal k' ≤ Gal E' := IntermediateField.fixingSubgroup_antitone D.le'
  refine ⟨k', i1, r', insert p T₀, D.le, q.idx, q.dis, D.rep.1, D.rep.2.1, ?_, ?_⟩
  · intro Q hQ hOff hDec
    obtain ⟨w', v', rfl⟩ := (hL.2.2.1 k').1 Q hQ
    obtain ⟨⟨u, hu⟩, -, -⟩ := hL.2.2.2 k k' D.le w' v'
    have hsp : (Pi.loc (AutomorphicTensorProduct.und D.le w')).Sph := by
      by_contra hn
      refine hT3 _ u ?_ hn
      rw [hu]
      exact fun l hl hlp => hOff l (Finset.mem_insert_of_mem hl) hlp
    exact frob hL D v' hsp (hOff p (Finset.mem_insert_self _ _) Fact.out)
      ((hL.2.1 k' E' w' v' D.iq D.le').1 (hDec.trans hGE)) (inf_le_left.trans hDec)
  · intro Q hB hG' hQ
    obtain ⟨w', v', rfl⟩ := (hL.2.2.1 k').1 Q hQ
    obtain ⟨⟨u, hu⟩, -, -⟩ := hL.2.2.2 k k' D.le w' v'
    have h1 := h𝒢 _ hG' _ u hu
    have hsa : SplitAt v'.P k k' :=
      q.at' _ (q.spl _ (Finset.mem_image_of_mem f hB) (hf _ hQ).1 _ hQ (hf _ hQ).2)
    exact ⟨hsa, frob hL D v' h1.1 h1.2 (D.sp _ (Finset.mem_image_of_mem f hB) (hf _ hQ).1 _ hG' hQ (hf _ hQ).2 _ v' rfl) hsa⟩
theorem exists_quadratic_baseChange (hB : RamifiedCuspidalBaseChange) {k k' : Fld} [NumberField k] [NumberField k'] [IsCMField k] [IsCMField k'] {R T : Finset ℕ}
    {X : Fld} {e : ℤ} {m : ℕ} {δ : Qb} {η : AutomorphicRepresentationsGL.Hecke k} (q : IsQuadraticStep k R T X e k' m δ η) {N : ℕ} (hN : 0 < N)
    {Pi : Cusp k (Fin N)} (hRA : Pi.IsRegularAlgebraicConjSelfDual) (hT : ∀ l ∈ T, l.Prime)
    (hcov : ∀ w : Pl k, ¬ (Pi.loc w).Sph → ∃ l ∈ T, (l : 𝓞 k) ∈ w.asIdeal) :
    ∃ (h : k ≤ k') (Pi' : Cusp k' (Fin N)), Pi'.IsRegularAlgebraicConjSelfDual ∧ ∀ w, (Pi.loc (AutomorphicTensorProduct.und h w)).Sph →
      (Pi'.loc w).Sph ∧ AutomorphicTensorProduct.sat (Pi'.loc w) = (AutomorphicTensorProduct.sat (Pi.loc (AutomorphicTensorProduct.und h w))).map (· ^ AutomorphicTensorProduct.fd h w) := by
  obtain ⟨s, σ, C⟩ := q.cyc
  obtain ⟨v, hmv, x, hx, hne⟩ := q.ram
  have hv : (Pi.loc v).Sph := by
    by_contra hv
    obtain ⟨l, hl, hlv⟩ := hcov v hv
    have hlm : l ≠ m := fun h => q.pr.2 (h ▸ hl)
    have cop : Nat.Coprime l m := (Nat.coprime_primes (hT l hl) q.pr.1).2 hlm
    obtain ⟨a, b, hab⟩ := Nat.isCoprime_iff_coprime.2 cop
    have h1 : (1 : 𝓞 k) ∈ v.asIdeal := by
      have h2 : (a : 𝓞 k) * (l : 𝓞 k) + (b : 𝓞 k) * (m : 𝓞 k) = 1 := by
        exact_mod_cast congrArg (Int.cast : ℤ → 𝓞 k) hab
      rw [← h2]
      exact v.asIdeal.add_mem (v.asIdeal.mul_mem_left _ hlv) (v.asIdeal.mul_mem_left _ hmv)
    exact v.isPrime.ne_top ((Ideal.eq_top_iff_one _).2 h1)
  obtain ⟨P', h1, h2⟩ := hB k k' s σ η C N Pi hN hRA ⟨v, hv, x, hx, hne⟩
  exact ⟨C.le, P', h1, h2⟩
end GaloisPatchingCM
end UnitaryTraceFormula
end
end
section
open scoped NumberField Matrix Classical
open NumberField Polynomial Filter
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicRepresentationsGL (Cusp CycExt)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryTraceFormula
namespace GaloisPatchingCM
def SphericalPrimesSatisfying {k : Fld} [NumberField k] [IsCMField k] {N : ℕ} (Pi : Cusp k (Fin N)) (p : ℕ) (A : Pl k → Prop) : Set (Ideal Zb) :=
  {Q | ∃ (w : Pl k) (v : UnitarySimilitudeShimura.Over k w), v.P = Q ∧ (Pi.loc w).Sph ∧ w ∉ ovP k p ∧ A w}
theorem spherical_of_mem_sphericalPrimesSatisfying (hL : PlaceSplittingProperties) {k : Fld} [NumberField k] [IsCMField k] {N : ℕ} {Pi : Cusp k (Fin N)} {p : ℕ}
    {A : Pl k → Prop} {Q : Ideal Zb} (hQ : Q ∈ SphericalPrimesSatisfying Pi p A) (w : Pl k) (v : UnitarySimilitudeShimura.Over k w) (hv : v.P = Q) :
    (Pi.loc w).Sph ∧ (p : Zb) ∉ Q ∧ A w := by
  obtain ⟨w₀, v₀, h0, h1, h2, h3⟩ := hQ
  have e : w = w₀ := (hL.2.2.1 k).2.1 _ _ v v₀ (hv.trans h0.symm)
  subst e
  refine ⟨h1, fun h => h2 ?_, h3⟩
  exact ((hL.2.2.1 k).2.2.2.1 w v₀ p).2 (h0 ▸ h)
theorem finite_not_spherical (hD : ConjugateSelfDualPolarisation) {k : Fld} [NumberField k] [IsCMField k] (p : ℕ) [Fact p.Prime] (ι : Ql p ≃+* ℂ) {N : ℕ}
    (hN : 0 < N) {Pi : Cusp k (Fin N)} (hRA : Pi.IsRegularAlgebraicConjSelfDual) : {w : Pl k | ¬ (Pi.loc w).Sph}.Finite :=
  Filter.eventually_cofinite.1 (hD k p ι N Pi (fun _ => 1) hN hRA).1
def Cl (j : ℕ) : Prop := AllL fun k _ _ p _ ι => ∀ (E₀ : Fld) (N : ℕ) (P : Cusp k (Fin N)), 0 < N → Gd k E₀ N p →
  (∃ (m : ℕ) (x : Qb), ¬ IsSquare m ∧ x ∈ k ∧ x ^ 2 = m) → 2 * N + 8 ≤ 2 ^ j * Module.finrank ℚ k → P.IsRegularAlgebraicConjSelfDual → SphIn P →
  ∃ r : Rep N (Ol p), AtS ι E₀ (ovP k p ∪ {w | ¬ (P.loc w).Sph}) (fun w => AutomorphicTensorProduct.sat (P.loc w)) r
theorem cl0 (hL : PlaceSplittingProperties) (hC : GaloisRepresentationsOfCuspForms) : Cl 0 := by
  intro k _ _ p _ ι E₀ N P hN hG hq hd hRA hS
  obtain ⟨r, hr, -⟩ := hC k p ι E₀ N P hN (hL.1 k E₀ N p Fact.out hG hq (by simpa using hd)) hRA hS
  exact ⟨r, hr⟩
theorem isQuadraticStep_of_subset {k : Fld} [NumberField k] {R R' T : Finset ℕ} {X : Fld} {e : ℤ} {k' : Fld} [NumberField k'] {m : ℕ} {δ : Qb}
    {η : AutomorphicRepresentationsGL.Hecke k} (q : IsQuadraticStep k R' T X e k' m δ η) (h : R ⊆ R') : IsQuadraticStep k R T X e k' m δ η :=
  { q with spl := fun l hl => q.spl l (h hl) }
theorem exists_rep_attached_outside_nonspherical (hP : QuadraticPatching) (hQ : QuadraticStepExistence) (hB : RamifiedCuspidalBaseChange) (hL : PlaceSplittingProperties) (hD : ConjugateSelfDualPolarisation) {j : ℕ} (IH : Cl j) {k : Fld} [NumberField k]
    [IsCMField k] {p : ℕ} [Fact p.Prime] (ι : Ql p ≃+* ℂ) (E₀ : Fld) (N : ℕ) (Pi : Cusp k (Fin N)) (hN : 0 < N)
    (hG : Gd k E₀ N p) (hd : 2 * N + 8 ≤ 2 ^ (j + 1) * Module.finrank ℚ k) (hRA : Pi.IsRegularAlgebraicConjSelfDual) (hS : SphIn Pi) :
    ∃ r : Rep N (Ol p), AtS ι E₀ (ovP k p ∪ {w | ¬ (Pi.loc w).Sph}) (fun w => AutomorphicTensorProduct.sat (Pi.loc w)) r := by
  have hfin := finite_not_spherical hD p ι hN hRA
  obtain ⟨T₀, hT1, hT2, -⟩ := (hL.2.2.1 k).2.2.2.2 _ hfin
  obtain ⟨r, h1, h2, h3⟩ := step hP hL ι N Pi (SphericalPrimesSatisfying Pi p fun w => UnitarySimilitudeShimura.SplitE E₀ w) hfin
    (fun Q h w v hv => ⟨(spherical_of_mem_sphericalPrimesSatisfying hL h w v hv).1, (spherical_of_mem_sphericalPrimesSatisfying hL h w v hv).2.1⟩) (by
    intro R X hX hGX
    obtain ⟨k', i1, i2, m, δ, η, q, hU⟩ := (hQ k).1 R T₀ X hX hGX hG.unr
    obtain ⟨hle, Pi', hRA', hbc⟩ := exists_quadratic_baseChange hB q hN hRA hT1 hT2
    have gd : Gd k' E₀ N p := ⟨hG.iq, hG.le.trans hle, hG.two, hU, hG.spl⟩
    have sph : SphIn Pi' := fun w hw =>
      (hbc w (hS _ ((hL.2.2.2 k k' hle w (Classical.choice ((hL.2.2.1 k').2.2.1 w))).2.2.1 hw))).1
    obtain ⟨r', hr'⟩ := IH k' p ι E₀ N Pi' hN gd ⟨m, δ, q.pr.1.prime.irreducible.not_isSquare, q.mem, by
      have := q.sq
      simpa using this⟩ (by
      rw [q.deg]
      rw [pow_succ] at hd
      linarith) hRA' sph
    refine ⟨k', i1, i2, 1, m, δ, η, E₀, Pi', r', ⟨⟨T₀, q⟩, hle, hG.iq, hG.le.trans hle, hbc, hr', ?_⟩⟩
    intro l hl hlp Q hQ' hmax hlQ w' v hv
    obtain ⟨⟨u, hu⟩, -, h5⟩ := hL.2.2.2 k k' hle w' v
    exact h5.2 E₀ (spherical_of_mem_sphericalPrimesSatisfying hL hQ' _ u (hu.trans hv)).2.2)
  refine ⟨r, h1, h2, fun w v hw hE => ?_⟩
  have hsp : (Pi.loc w).Sph := by
    by_contra hn
    exact hw (Or.inr hn)
  have hm : v.P ∈ SphericalPrimesSatisfying Pi p fun w => UnitarySimilitudeShimura.SplitE E₀ w := ⟨w, v, rfl, hsp, fun h => hw (Or.inl h), hE⟩
  have := h3 _ hm v.max
  rwa [heckePolynomialUnderPrimeCM_eq hL N Pi v] at this
theorem galoisRepExistenceOverGoodFields_of_quadraticStep (hP : QuadraticPatching) (hQ : QuadraticStepExistence) (hB : RamifiedCuspidalBaseChange) (hL : PlaceSplittingProperties) (hD : ConjugateSelfDualPolarisation) (hC : GaloisRepresentationsOfCuspForms) : GaloisRepExistenceOverGoodFields := by
  have hc : ∀ j, Cl j := by
    intro j
    induction j with
    | zero => exact cl0 hL hC
    | succ j ih =>
      intro k _ _ p _ ι E₀ N P hN hG _ hd hRA hS
      exact exists_rep_attached_outside_nonspherical hP hQ hB hL hD ih ι E₀ N P hN hG hd hRA hS
  intro k _ _ p _ ι E₀ N P hN hG hRA hS
  have hf : 0 < Module.finrank ℚ k := Module.finrank_pos
  refine exists_rep_attached_outside_nonspherical hP hQ hB hL hD (hc (2 * N + 8)) ι E₀ N P hN hG ?_ hRA hS
  have h1 : 2 * N + 8 < 2 ^ (2 * N + 8) := Nat.lt_two_pow_self
  have h2 : 2 ^ (2 * N + 8) ≤ 2 ^ (2 * N + 8 + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  calc 2 * N + 8 ≤ 2 ^ (2 * N + 8 + 1) * 1 := by omega
    _ ≤ _ := Nat.mul_le_mul_left _ hf
theorem galW (hP : QuadraticPatching) (hQ : QuadraticStepExistence) (hB : RamifiedCuspidalBaseChange) (hL : PlaceSplittingProperties) (hD : ConjugateSelfDualPolarisation) (hGG : GaloisRepExistenceOverGoodFields) : WeakGaloisRepresentationsOfCuspForms := by
  intro k _ _ p _ ι N Pi hN hRA
  have hfin := finite_not_spherical hD p ι hN hRA
  obtain ⟨T₀, hT1, hT2, -⟩ := (hL.2.2.1 k).2.2.2.2 _ hfin
  obtain ⟨R₀, hR₀⟩ := (hQ k).2
  obtain ⟨r, h1, h2, h3⟩ := step hP hL ι N Pi (SphericalPrimesSatisfying Pi p fun _ => True) hfin
    (fun Q h w v hv => ⟨(spherical_of_mem_sphericalPrimesSatisfying hL h w v hv).1, (spherical_of_mem_sphericalPrimesSatisfying hL h w v hv).2.1⟩) (by
    intro R X hX hGX
    obtain ⟨k', i1, i2, m, δ, η, q, h7, hU⟩ := hR₀ (R₀ ∪ insert p (Finset.range (N + 2)) ∪ T₀ ∪ R) T₀ X
      (by intro x hx; simp [hx]) hX hGX
    obtain ⟨hle, Pi', hRA', hbc⟩ := exists_quadratic_baseChange hB q hN hRA hT1 hT2
    have hm0 : 0 < m := q.pr.1.pos
    have hsq : δ ^ 2 = -(m : Qb) := by
      have := q.sq
      simpa using this
    have hE0 : IntermediateField.adjoin ℚ {δ} ≤ k' := IntermediateField.adjoin_le_iff.2 (by
      intro x hx
      rw [Set.mem_singleton_iff.1 hx]
      exact q.mem)
    have iq : ImaginaryQuadratic (IntermediateField.adjoin ℚ {δ}) := ⟨m, δ, hm0, hsq, rfl⟩
    have gd : Gd k' (IntermediateField.adjoin ℚ {δ}) N p := by
      refine ⟨iq, hE0, ⟨m, δ, h7, IntermediateField.mem_adjoin_simple_self ℚ δ, hsq⟩, hU, ?_⟩
      intro l hl hor Q hQ' hlQ
      refine q.spl l ?_ hl Q hQ' hlQ
      rcases hor with h | h
      · simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_range]
        left; left; right; right; omega
      · simp [h]
    have sph : SphIn Pi' := by
      intro w hw
      refine (hbc w ?_).1
      by_contra hn
      obtain ⟨l, hl, hlw⟩ := hT2 _ hn
      let v : UnitarySimilitudeShimura.Over k' w := Classical.choice ((hL.2.2.1 k').2.2.1 w)
      obtain ⟨⟨u, hu⟩, -, -⟩ := hL.2.2.2 k k' hle w v
      have hlv : (l : Zb) ∈ v.P := hu ▸ ((hL.2.2.1 k).2.2.2.1 _ u l).1 hlw
      have h8 := q.spl l (by simp [hl]) (hT1 l hl) v.P v.max hlv
      have h9 := hL.2.1 k' _ w v iq hE0
      exact h9.2 (h9.1 h8) hw
    obtain ⟨r', hr'⟩ := hGG k' p ι _ N Pi' hN gd hRA' sph
    refine ⟨k', i1, i2, -1, m, δ, η, _, Pi', r', ⟨⟨T₀, ?_⟩, hle, iq, hE0, hbc, hr', ?_⟩⟩
    · exact isQuadraticStep_of_subset q Finset.subset_union_right
    · intro l hl hlp Q hQ' hmax hlQ w' v hv
      exact (hL.2.1 k' _ w' v iq hE0).1 (q.spl l (by simp [hl]) hlp v.P v.max (hv ▸ hlQ)))
  have key : ∀ (w : Pl k) (v : UnitarySimilitudeShimura.Over k w), w ∉ ovP k p → (Pi.loc w).Sph →
      UnitarySimilitudeShimura.HasFrobeniusCharpoly ι k v.P r (NormalizedHeckePolynomial N w (AutomorphicTensorProduct.sat (Pi.loc w))) := by
    intro w v hw hsp
    have hm : v.P ∈ SphericalPrimesSatisfying Pi p fun _ => True := ⟨w, v, rfl, hsp, hw, trivial⟩
    have := h3 _ hm v.max
    rwa [heckePolynomialUnderPrimeCM_eq hL N Pi v] at this
  exact ⟨r, h1, h2, (hD k p ι N Pi r hN hRA).2 h1 h2 key, key⟩
end GaloisPatchingCM
theorem aSM : GaloisRepresentationsFromPatching := fun hP hQ hB hL hD hC =>
  have h := GaloisPatchingCM.galoisRepExistenceOverGoodFields_of_quadraticStep hP hQ hB hL hD hC
  ⟨h, GaloisPatchingCM.galW hP hQ hB hL hD h⟩
end UnitaryTraceFormula
end
end
section
open scoped NumberField Matrix Classical
open NumberField Polynomial Filter
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicRepresentationsGL (Cusp CycExt)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryTraceFormula
def ImaginaryQuadraticSteps : Prop := ∀ (k : Fld) [NumberField k] [IsTotallyReal k] (R T : Finset ℕ) (X : Fld), FiniteDimensional ℚ X → GalOver k X →
  ∃ (k' : Fld) (_ : NumberField k') (_ : IsCMField k') (m : ℕ) (δ : Qb) (η : AutomorphicRepresentationsGL.Hecke k), IsQuadraticStep k R T X (-1) k' m δ η
def TotallyRealBaseChange₂ : Prop := ∀ (k k' : Fld) [NumberField k] [NumberField k'] [IsTotallyReal k] [IsCMField k'] s σ η (C : CycExt k k' 2 s σ η)
  (N : ℕ) (P : Cusp k (Fin N)), 0 < N → P.IsRegularAlgebraic → P.dual = P → (∃ v, (P.loc v).Sph ∧ ∃ x : (Fv k v)ˣ, ‖x.val‖ = 1 ∧ η.loc v x ≠ 1) →
  (∀ᶠ v in cofinite, (P.loc v).Sph) ∧ ∃ P' : Cusp k' (Fin N), P'.IsRegularAlgebraicConjSelfDual ∧ ∀ w, (P.loc (AutomorphicTensorProduct.und C.le w)).Sph →
    (P'.loc w).Sph ∧ AutomorphicTensorProduct.sat (P'.loc w) = (AutomorphicTensorProduct.sat (P.loc (AutomorphicTensorProduct.und C.le w))).map (· ^ AutomorphicTensorProduct.fd C.le w)
def GaloisTotallyRealSelfDual : Prop := ∀ (k : Fld) [NumberField k] [IsTotallyReal k] (p : ℕ) [Fact p.Prime] (ι : Ql p ≃+* ℂ) (N : ℕ)
  (P : Cusp k (Fin N)), 0 < N → P.IsRegularAlgebraic → P.dual = P → ∃ r : Rep N (Ol p), IsRep (Gal k) r ∧ AutomorphicRepresentationsGL.IsSemisimpleOn₂ (Gal k) (gen r) ∧
    ∀ (w : Pl k) (v : UnitarySimilitudeShimura.Over k w), w ∉ ovP k p → (P.loc w).Sph → UnitarySimilitudeShimura.HasFrobeniusCharpoly ι k v.P r (NormalizedHeckePolynomial N w (AutomorphicTensorProduct.sat (P.loc w)))
def TotallyRealReduction : Prop := QuadraticPatching → ImaginaryQuadraticSteps → TotallyRealBaseChange₂ → PlaceSplittingProperties → BaseChangeAndInduction.Glob → WeakGaloisRepresentationsOfCuspForms → GaloisTotallyRealSelfDual
end UnitaryTraceFormula
end
end
section
open scoped NumberField Matrix Classical
open NumberField Polynomial Filter
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicRepresentationsGL (Cusp CycExt)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryTraceFormula
namespace GaloisPatchingTotallyReal
def Hh {k : Fld} [NumberField k] (N : ℕ) (Pi : Cusp k (Fin N)) (Q : Ideal Zb) : ℂ[X] :=
  if h : ∃ (w : Pl k), ∃ v : UnitarySimilitudeShimura.Over k w, v.P = Q then NormalizedHeckePolynomial N h.choose (AutomorphicTensorProduct.sat (Pi.loc h.choose)) else 0
theorem heckePolynomialUnderPrime_eq (hL : PlaceSplittingProperties) {k : Fld} [NumberField k] (N : ℕ) (Pi : Cusp k (Fin N)) {w : Pl k}
    (v : UnitarySimilitudeShimura.Over k w) : Hh N Pi v.P = NormalizedHeckePolynomial N w (AutomorphicTensorProduct.sat (Pi.loc w)) := by
  have h : ∃ (w : Pl k), ∃ v' : UnitarySimilitudeShimura.Over k w, v'.P = v.P := ⟨w, v, rfl⟩
  obtain ⟨v', hv'⟩ := h.choose_spec
  have e : h.choose = w := (hL.2.2.1 k).2.1 _ _ v' v hv'
  rw [Hh, dif_pos h, e]
def SphericalPrimesAway {k : Fld} [NumberField k] {N : ℕ} (Pi : Cusp k (Fin N)) (p : ℕ) : Set (Ideal Zb) :=
  {Q | ∃ (w : Pl k) (v : UnitarySimilitudeShimura.Over k w), v.P = Q ∧ (Pi.loc w).Sph ∧ w ∉ ovP k p}
theorem spherical_of_mem_sphericalPrimesAway (hL : PlaceSplittingProperties) {k : Fld} [NumberField k] {N : ℕ} {Pi : Cusp k (Fin N)} {p : ℕ}
    {Q : Ideal Zb} (hQ : Q ∈ SphericalPrimesAway Pi p) (w : Pl k) (v : UnitarySimilitudeShimura.Over k w) (hv : v.P = Q) :
    (Pi.loc w).Sph ∧ (p : Zb) ∉ Q := by
  obtain ⟨w₀, v₀, h0, h1, h2⟩ := hQ
  have e : w = w₀ := (hL.2.2.1 k).2.1 _ _ v v₀ (hv.trans h0.symm)
  subst e
  refine ⟨h1, fun h => h2 ?_⟩
  exact ((hL.2.2.1 k).2.2.2.1 w v₀ p).2 (h0 ▸ h)
theorem sph_m {k : Fld} [NumberField k] {N : ℕ} {Pi : Cusp k (Fin N)} {T : Finset ℕ} {m : ℕ} (hm : m.Prime ∧ m ∉ T)
    (hT : ∀ l ∈ T, l.Prime) (hcov : ∀ w : Pl k, ¬ (Pi.loc w).Sph → ∃ l ∈ T, (l : 𝓞 k) ∈ w.asIdeal)
    {v : Pl k} (hmv : (m : 𝓞 k) ∈ v.asIdeal) : (Pi.loc v).Sph := by
  by_contra hv
  obtain ⟨l, hl, hlv⟩ := hcov v hv
  have hlm : l ≠ m := fun h => hm.2 (h ▸ hl)
  have cop : Nat.Coprime l m := (Nat.coprime_primes (hT l hl) hm.1).2 hlm
  obtain ⟨a, b, hab⟩ := Nat.isCoprime_iff_coprime.2 cop
  have h1 : (1 : 𝓞 k) ∈ v.asIdeal := by
    have h2 : (a : 𝓞 k) * (l : 𝓞 k) + (b : 𝓞 k) * (m : 𝓞 k) = 1 := by
      exact_mod_cast congrArg (Int.cast : ℤ → 𝓞 k) hab
    rw [← h2]
    exact v.asIdeal.add_mem (v.asIdeal.mul_mem_left _ hlv) (v.asIdeal.mul_mem_left _ hmv)
  exact v.isPrime.ne_top ((Ideal.eq_top_iff_one _).2 h1)
theorem frob (hL : PlaceSplittingProperties) {k k' : Fld} [NumberField k] [NumberField k'] {p : ℕ} [Fact p.Prime] {ι : Ql p ≃+* ℂ} {N : ℕ}
    {Pi : Cusp k (Fin N)} {Pi' : Cusp k' (Fin N)} {r' : Rep N (Ol p)} (le : k ≤ k')
    (bc : ∀ w', (Pi.loc (AutomorphicTensorProduct.und le w')).Sph → (Pi'.loc w').Sph ∧
      AutomorphicTensorProduct.sat (Pi'.loc w') = (AutomorphicTensorProduct.sat (Pi.loc (AutomorphicTensorProduct.und le w'))).map (· ^ AutomorphicTensorProduct.fd le w'))
    (rep : ∀ (w : Pl k') (v : UnitarySimilitudeShimura.Over k' w), w ∉ ovP k' p → (Pi'.loc w).Sph →
      UnitarySimilitudeShimura.HasFrobeniusCharpoly ι k' v.P r' (NormalizedHeckePolynomial N w (AutomorphicTensorProduct.sat (Pi'.loc w))))
    {w' : Pl k'} (v' : UnitarySimilitudeShimura.Over k' w') (hsp : (Pi.loc (AutomorphicTensorProduct.und le w')).Sph) (hp : (p : Zb) ∉ v'.P)
    (hsa : SplitAt v'.P k k') : UnitarySimilitudeShimura.HasFrobeniusCharpoly ι k' v'.P r' (Hh N Pi v'.P) := by
  obtain ⟨⟨u, hu⟩, h2, -⟩ := hL.2.2.2 k k' le w' v'
  obtain ⟨hf, hq⟩ := h2 hsa
  obtain ⟨s1, s2⟩ := bc w' hsp
  have hnp : w' ∉ ovP k' p := fun h => hp (((hL.2.2.1 k').2.2.2.1 w' v' p).1 h)
  have h3 := rep w' v' hnp s1
  have e1 : NormalizedHeckePolynomial N (AutomorphicTensorProduct.und le w') (AutomorphicTensorProduct.sat (Pi.loc (AutomorphicTensorProduct.und le w'))) = NormalizedHeckePolynomial N w' (AutomorphicTensorProduct.sat (Pi'.loc w')) := by
    simp only [NormalizedHeckePolynomial]
    rw [s2, hf, hq]
    simp
  rw [← hu, heckePolynomialUnderPrime_eq hL N Pi u, hu, e1]
  exact h3
end GaloisPatchingTotallyReal
open GaloisPatchingTotallyReal in
theorem totallyRealReduction_holds : TotallyRealReduction := by
  intro hP hQ hB hL hG hW k _ _ p _ ι N Pi hN hRA hdu
  have hC := hL.2.2.1 k
  obtain ⟨Q₀, hQ₀⟩ := Ideal.exists_maximal Zb
  obtain ⟨w₀, -, -⟩ := hC.1 Q₀ hQ₀
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hcof⟩ := hG k N Pi w₀ hN
  have hfin : {w : Pl k | ¬ (Pi.loc w).Sph}.Finite := Filter.eventually_cofinite.1 hcof
  obtain ⟨T₀, hT1, hT2, hT3⟩ := hC.2.2.2.2 _ hfin
  have hpr : ∀ Q : Ideal Zb, ∃ l : ℕ, Q.IsMaximal → l.Prime ∧ (l : Zb) ∈ Q := by
    intro Q
    by_cases hQ : Q.IsMaximal
    · obtain ⟨w, v, rfl⟩ := hC.1 Q hQ
      obtain ⟨T, h1, h2, -⟩ := hC.2.2.2.2 {w} (Set.finite_singleton w)
      obtain ⟨l, hl, hlw⟩ := h2 w rfl
      exact ⟨l, fun _ => ⟨h1 l hl, (hC.2.2.2.1 w v l).1 hlw⟩⟩
    · exact ⟨0, fun h => absurd h hQ⟩
  choose f hf using hpr
  obtain ⟨r, h1, h2, h3⟩ := hP k p ι N (Hh N Pi) (SphericalPrimesAway Pi p) (by
    intro B X hX hGX
    obtain ⟨k', i1, i2, m, δ, η, q⟩ := hQ k (B.image f) T₀ X hX hGX
    obtain ⟨s, σ, C⟩ := q.cyc
    obtain ⟨v, hmv, x, hx, hne⟩ := q.ram
    obtain ⟨-, Pi', hRA', hbc⟩ := hB k k' s σ η C N Pi hN hRA hdu
      ⟨v, sph_m q.pr hT1 hT2 hmv, x, hx, hne⟩
    obtain ⟨r', g1, g2, -, g3⟩ := hW k' p ι N Pi' hN hRA'
    refine ⟨k', i1, r', insert p T₀, C.le, q.idx, q.dis, g1, g2, ?_, ?_⟩
    · intro Q hQ' hOff hDec
      obtain ⟨w', v', rfl⟩ := (hL.2.2.1 k').1 Q hQ'
      obtain ⟨⟨u, hu⟩, -, -⟩ := hL.2.2.2 k k' C.le w' v'
      have hsp : (Pi.loc (AutomorphicTensorProduct.und C.le w')).Sph := by
        by_contra hn
        refine hT3 _ u ?_ hn
        rw [hu]
        exact fun l hl hlp => hOff l (Finset.mem_insert_of_mem hl) hlp
      exact frob hL C.le hbc g3 v' hsp (hOff p (Finset.mem_insert_self _ _) Fact.out) (inf_le_left.trans hDec)
    · intro Q hB' hG' hQ'
      obtain ⟨w', v', rfl⟩ := (hL.2.2.1 k').1 Q hQ'
      obtain ⟨⟨u, hu⟩, -, -⟩ := hL.2.2.2 k k' C.le w' v'
      have h4 := spherical_of_mem_sphericalPrimesAway hL hG' _ u hu
      have hsa : SplitAt v'.P k k' :=
        q.at' _ (q.spl _ (Finset.mem_image_of_mem f hB') (hf _ hQ').1 _ hQ' (hf _ hQ').2)
      exact ⟨hsa, frob hL C.le hbc g3 v' h4.1 h4.2 hsa⟩)
  refine ⟨r, h1, h2, fun w v hw hsp => ?_⟩
  have := h3 _ ⟨w, v, rfl, hsp, hw⟩ v.max
  rwa [heckePolynomialUnderPrime_eq hL N Pi v] at this
end UnitaryTraceFormula
end
end
section
open scoped NumberField Matrix Classical
open NumberField Polynomial Filter
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryTraceFormula
namespace GaloisRepBaseChangeInduction
variable {p : ℕ} [Fact p.Prime] {N : ℕ}
def rankOneCharacter₂ (a : Rep 1 (Ol p)) : G → (Ol p)ˣ := fun g => Matrix.GeneralLinearGroup.det (a g)
theorem coe_rankOneCharacter (a : Rep 1 (Ol p)) (g : G) : (((rankOneCharacter₂ a g : Ol p)) : Ql p) = (gen a g).val 0 0 := by
  simp [rankOneCharacter₂, gen, Matrix.GeneralLinearGroup.val_det_apply, Matrix.det_fin_one]
theorem isCharacter_rankOneCharacter {H : Subgroup G} {a : Rep 1 (Ol p)} (h : IsRep H a) : TensorProductLifting.IsCh H (rankOneCharacter₂ a) := by
  refine ⟨fun x hx y hy => ?_, ?_⟩
  · show Matrix.GeneralLinearGroup.det (a (x * y)) = _
    rw [h.1 x hx y hy, map_mul]; rfl
  · simp only [coe_rankOneCharacter]
    exact ((continuous_apply 0).comp (continuous_apply 0)).comp_continuousOn h.2
theorem charpoly_fin_one_eq_X_sub_C {A : Type} [CommRing A] (M : Matrix (Fin 1) (Fin 1) A) : M.charpoly = X - C (M 0 0) := by
  simp [Matrix.charpoly, Matrix.charmatrix, Matrix.det_fin_one]
theorem frob_tw {ι : Ql p ≃+* ℂ} {k : Fld} {P : Ideal Zb} {r : Rep N (Ol p)} {a : Rep 1 (Ol p)} {M : Multiset ℂ} {c : ℂ}
    (hr : UnitarySimilitudeShimura.HasFrobeniusCharpoly ι k P r (AutomorphicRepresentationsGL.GaloisRepresentationBasics.pol M)) (ha : UnitarySimilitudeShimura.HasFrobeniusCharpoly ι k P a (X - C c)) :
    UnitarySimilitudeShimura.HasFrobeniusCharpoly ι k P (TensorProductLifting.tw r (rankOneCharacter₂ a)) (AutomorphicRepresentationsGL.GaloisRepresentationBasics.pol (M.map (· * c))) := by
  refine ⟨fun g hg => Units.ext ?_, fun φ hφ => ?_⟩
  · rw [AutomorphicRepresentationsGL.tw_val, hr.1 g hg]
    have : rankOneCharacter₂ a g = 1 := by simp [rankOneCharacter₂, ha.1 g hg]
    simp [this]
  · have h1 := hr.2 φ hφ
    have h2 := ha.2 φ hφ
    rw [charpoly_fin_one_eq_X_sub_C, Polynomial.map_sub, map_X, map_C] at h2
    have h3 : ι.toRingHom ((gen a φ⁻¹).val 0 0) = c := C_injective (sub_right_injective h2)
    rw [AutomorphicRepresentationsGL.gen_tw, ← Matrix.charpoly_map] at *
    have := AutomorphicRepresentationsGL.GaloisRepresentationBasics.charpoly_smul₂ h1 c
    refine Eq.trans (congrArg _ ?_) this
    ext i j
    simp [coe_rankOneCharacter, ← h3]
theorem semi_tw {H : Subgroup G} {r : Rep N (Ol p)} (θ : G → (Ol p)ˣ) (h : AutomorphicRepresentationsGL.IsSemisimpleOn₂ H (gen r)) :
    AutomorphicRepresentationsGL.IsSemisimpleOn₂ H (gen (TensorProductLifting.tw r θ)) :=
  AutomorphicRepresentationsGL.PotentialAutomorphyCyclicTowers.semisimple_of_scalar_multiple (fun g _ => ⟨((θ g : Ol p) : Ql p), by simp, AutomorphicRepresentationsGL.gen_tw r θ g⟩) h
end GaloisRepBaseChangeInduction
end UnitaryTraceFormula
end
end
section
open scoped NumberField Matrix Classical
open NumberField Polynomial Filter
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicRepresentationsGL (Cusp CycExt)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryTraceFormula
namespace RationalityImaginaryTower
open GaloisPatchingCM
def HeckePolynomialsAgreeDegreeOne {k k' : Fld} [NumberField k] [IsCMField k] [NumberField k'] [IsCMField k'] {N : ℕ} (P : Cusp k (Fin N))
    (P' : Cusp k' (Fin N)) : Prop :=
  ∀ Q : Ideal Zb, Dec Q ≤ Gal k' → ∀ (w : Pl k) (v : UnitarySimilitudeShimura.Over k w) (w' : Pl k') (v' : UnitarySimilitudeShimura.Over k' w'), v.P = Q → v'.P = Q →
    (P.loc w).Sph → (P'.loc w').Sph ∧ NormalizedHeckePolynomial N w' (AutomorphicTensorProduct.sat (P'.loc w')) = NormalizedHeckePolynomial N w (AutomorphicTensorProduct.sat (P.loc w))

section
variable {k k₁ k₂ : Fld} [NumberField k] [IsCMField k] [NumberField k₁] [IsCMField k₁] [NumberField k₂] [IsCMField k₂]
  {N : ℕ} {P : Cusp k (Fin N)} {P₁ : Cusp k₁ (Fin N)} {P₂ : Cusp k₂ (Fin N)}

theorem baseChange_refl (hL : PlaceSplittingProperties) : HeckePolynomialsAgreeDegreeOne P P := by
  intro Q hD w v w' v' h h' hs
  have e : w' = w := (hL.2.2.1 k).2.1 _ _ v' v (h'.trans h.symm)
  subst e
  exact ⟨hs, rfl⟩

theorem baseChange_of_satake_eq_map_pow (hL : PlaceSplittingProperties) (hle : k ≤ k₁) (hbc : ∀ w, (P.loc (AutomorphicTensorProduct.und hle w)).Sph → (P₁.loc w).Sph ∧
    AutomorphicTensorProduct.sat (P₁.loc w) = (AutomorphicTensorProduct.sat (P.loc (AutomorphicTensorProduct.und hle w))).map (· ^ AutomorphicTensorProduct.fd hle w)) : HeckePolynomialsAgreeDegreeOne P P₁ := by
  intro Q hD w v w' v' h h' hs
  obtain ⟨⟨u, hu⟩, h2, -⟩ := hL.2.2.2 k k₁ hle w' v'
  have e : AutomorphicTensorProduct.und hle w' = w := (hL.2.2.1 k).2.1 _ _ u v (hu.trans (h'.trans h.symm))
  subst e
  obtain ⟨hf, hq⟩ := h2 (h' ▸ inf_le_left.trans hD)
  obtain ⟨s1, s2⟩ := hbc w' hs
  refine ⟨s1, ?_⟩
  simp only [NormalizedHeckePolynomial]
  rw [s2, hf, hq]
  simp

theorem baseChange_trans₃ (hL : PlaceSplittingProperties) (hle : k₁ ≤ k₂) (a : HeckePolynomialsAgreeDegreeOne P P₁) (b : HeckePolynomialsAgreeDegreeOne P₁ P₂) : HeckePolynomialsAgreeDegreeOne P P₂ := by
  intro Q hD w v w' v' h h' hs
  obtain ⟨w₁, v₁, e⟩ := (hL.2.2.1 k₁).1 Q (h ▸ v.max)
  obtain ⟨s1, e1⟩ := a Q (hD.trans (Gal_anti hle)) w v w₁ v₁ h e hs
  obtain ⟨s2, e2⟩ := b Q hD w₁ v₁ w' v' e h' s1
  exact ⟨s2, e2.trans e1⟩
end

section
variable {p : ℕ} [Fact p.Prime] (ι : Ql p ≃+* ℂ) {N : ℕ}
include ι

theorem exists_real_quadratic_baseChange (hQ : QuadraticStepExistence) (hB : RamifiedCuspidalBaseChange) (hL : PlaceSplittingProperties) (hD : ConjugateSelfDualPolarisation) (hN : 0 < N) {k E₀ : Fld} [NumberField k] [IsCMField k]
    (Pi : Cusp k (Fin N)) (hG : Gd k E₀ N p) (hRA : Pi.IsRegularAlgebraicConjSelfDual) (hS : SphIn Pi) :
    ∃ (k' : Fld) (_ : NumberField k') (_ : IsCMField k') (Pi' : Cusp k' (Fin N)), k ≤ k' ∧ Pi'.IsRegularAlgebraicConjSelfDual ∧ SphIn Pi' ∧
      Gd k' E₀ N p ∧ (∃ (m : ℕ) (x : Qb), ¬ IsSquare m ∧ x ∈ k' ∧ x ^ 2 = m) ∧
      Module.finrank ℚ k' = 2 * Module.finrank ℚ k ∧ HeckePolynomialsAgreeDegreeOne Pi Pi' := by
  have hfin := finite_not_spherical hD p ι hN hRA
  obtain ⟨T₀, hT1, hT2, -⟩ := (hL.2.2.1 k).2.2.2.2 _ hfin
  obtain ⟨k', i1, i2, m, δ, η, q, hU⟩ := (hQ k).1 ∅ T₀ k inferInstance
    ⟨le_rfl, fun g hg x hx => mul_mem (mul_mem hg hx) (inv_mem hg)⟩ hG.unr
  obtain ⟨hle, Pi', hRA', hbc⟩ := exists_quadratic_baseChange hB q hN hRA hT1 hT2
  have gd : Gd k' E₀ N p := ⟨hG.iq, hG.le.trans hle, hG.two, hU, hG.spl⟩
  have sph : SphIn Pi' := fun w hw =>
    (hbc w (hS _ ((hL.2.2.2 k k' hle w (Classical.choice ((hL.2.2.1 k').2.2.1 w))).2.2.1 hw))).1
  exact ⟨k', i1, i2, Pi', hle, hRA', sph, gd, ⟨m, δ, q.pr.1.prime.irreducible.not_isSquare, q.mem, by
    have := q.sq
    simpa using this⟩, q.deg, baseChange_of_satake_eq_map_pow hL hle hbc⟩

theorem exists_imaginary_baseChange (hQ : QuadraticStepExistence) (hB : RamifiedCuspidalBaseChange) (hL : PlaceSplittingProperties) (hD : ConjugateSelfDualPolarisation) (hN : 0 < N) {k : Fld} [NumberField k] [IsCMField k]
    (Pi : Cusp k (Fin N)) (hRA : Pi.IsRegularAlgebraicConjSelfDual) :
    ∃ (E₀ k' : Fld) (_ : NumberField k') (_ : IsCMField k') (Pi' : Cusp k' (Fin N)), k ≤ k' ∧ Pi'.IsRegularAlgebraicConjSelfDual ∧ SphIn Pi' ∧
      Gd k' E₀ N p ∧ HeckePolynomialsAgreeDegreeOne Pi Pi' := by
  have hfin := finite_not_spherical hD p ι hN hRA
  obtain ⟨T₀, hT1, hT2, -⟩ := (hL.2.2.1 k).2.2.2.2 _ hfin
  obtain ⟨R₀, hR₀⟩ := (hQ k).2
  obtain ⟨k', i1, i2, m, δ, η, q, h7, hU⟩ := hR₀ (R₀ ∪ insert p (Finset.range (N + 2)) ∪ T₀) T₀ k
    (by intro x hx; simp [hx]) inferInstance ⟨le_rfl, fun g hg x hx => mul_mem (mul_mem hg hx) (inv_mem hg)⟩
  obtain ⟨hle, Pi', hRA', hbc⟩ := exists_quadratic_baseChange hB q hN hRA hT1 hT2
  have hm0 : 0 < m := q.pr.1.pos
  have hsq : δ ^ 2 = -(m : Qb) := by
    have := q.sq
    simpa using this
  have hE0 : IntermediateField.adjoin ℚ {δ} ≤ k' := IntermediateField.adjoin_le_iff.2 (by
    intro x hx
    rw [Set.mem_singleton_iff.1 hx]
    exact q.mem)
  have iq : ImaginaryQuadratic (IntermediateField.adjoin ℚ {δ}) := ⟨m, δ, hm0, hsq, rfl⟩
  have gd : Gd k' (IntermediateField.adjoin ℚ {δ}) N p := by
    refine ⟨iq, hE0, ⟨m, δ, h7, IntermediateField.mem_adjoin_simple_self ℚ δ, hsq⟩, hU, ?_⟩
    intro l hl hor Q hQ' hlQ
    refine q.spl l ?_ hl Q hQ' hlQ
    rcases hor with h | h
    · simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_range]
      left; right; right; omega
    · simp [h]
  have sph : SphIn Pi' := by
    intro w hw
    refine (hbc w ?_).1
    by_contra hn
    obtain ⟨l, hl, hlw⟩ := hT2 _ hn
    let v : UnitarySimilitudeShimura.Over k' w := Classical.choice ((hL.2.2.1 k').2.2.1 w)
    obtain ⟨⟨u, hu⟩, -, -⟩ := hL.2.2.2 k k' hle w v
    have hlv : (l : Zb) ∈ v.P := hu ▸ ((hL.2.2.1 k).2.2.2.1 _ u l).1 hlw
    have h8 := q.spl l (by simp [hl]) (hT1 l hl) v.P v.max hlv
    have h9 := hL.2.1 k' _ w v iq hE0
    exact h9.2 (h9.1 h8) hw
  exact ⟨_, k', i1, i2, Pi', hle, hRA', sph, gd, baseChange_of_satake_eq_map_pow hL hle hbc⟩

theorem towerR (hQ : QuadraticStepExistence) (hB : RamifiedCuspidalBaseChange) (hL : PlaceSplittingProperties) (hD : ConjugateSelfDualPolarisation) (hN : 0 < N) (j : ℕ) :
    ∀ {k E₀ : Fld} [NumberField k] [IsCMField k] (Pi : Cusp k (Fin N)), Gd k E₀ N p →
    (∃ (m : ℕ) (x : Qb), ¬ IsSquare m ∧ x ∈ k ∧ x ^ 2 = m) → 2 * N + 8 ≤ 2 ^ j * Module.finrank ℚ k → Pi.IsRegularAlgebraicConjSelfDual → SphIn Pi →
    ∃ (k' : Fld) (_ : NumberField k') (_ : IsCMField k') (Pi' : Cusp k' (Fin N)), k ≤ k' ∧ Pi'.IsRegularAlgebraicConjSelfDual ∧ SphIn Pi' ∧
      IsLargeBaseField k' E₀ N p ∧ HeckePolynomialsAgreeDegreeOne Pi Pi' := by
  induction j with
  | zero =>
    intro k E₀ _ _ Pi hG hq hd hRA hS
    exact ⟨k, inferInstance, inferInstance, Pi, le_rfl, hRA, hS, hL.1 k E₀ N p Fact.out hG hq (by simpa using hd), baseChange_refl hL⟩
  | succ j ih =>
    intro k E₀ _ _ Pi hG hq hd hRA hS
    obtain ⟨k₁, i1, i2, P₁, hle, r₁, s₁, g₁, q₁, d₁, b₁⟩ := exists_real_quadratic_baseChange ι hQ hB hL hD hN Pi hG hRA hS
    obtain ⟨k', i3, i4, P', hle', r', s', l', b'⟩ := ih P₁ g₁ q₁ (by
      rw [d₁]; rw [pow_succ] at hd; linarith) r₁ s₁
    exact ⟨k', i3, i4, P', hle.trans hle', r', s', l', baseChange_trans₃ hL hle' b₁ b'⟩

theorem tower (hQ : QuadraticStepExistence) (hB : RamifiedCuspidalBaseChange) (hL : PlaceSplittingProperties) (hD : ConjugateSelfDualPolarisation) (hN : 0 < N) {k : Fld} [NumberField k] [IsCMField k]
    (Pi : Cusp k (Fin N)) (hRA : Pi.IsRegularAlgebraicConjSelfDual) :
    ∃ (E₀ k' : Fld) (_ : NumberField k') (_ : IsCMField k') (Pi' : Cusp k' (Fin N)), k ≤ k' ∧ Pi'.IsRegularAlgebraicConjSelfDual ∧ SphIn Pi' ∧
      IsLargeBaseField k' E₀ N p ∧ HeckePolynomialsAgreeDegreeOne Pi Pi' := by
  obtain ⟨E₀, k₁, i1, i2, P₁, hle, r₁, s₁, g₁, b₁⟩ := exists_imaginary_baseChange ι hQ hB hL hD hN Pi hRA
  obtain ⟨k₂, i3, i4, P₂, hle₂, r₂, s₂, g₂, q₂, -, b₂⟩ := exists_real_quadratic_baseChange ι hQ hB hL hD hN P₁ g₁ r₁ s₁
  obtain ⟨k', i5, i6, P', hle', r', s', l', b'⟩ := towerR ι hQ hB hL hD hN (2 * N + 8) P₂ g₂ q₂ (by
    have hf : 0 < Module.finrank ℚ k₂ := Module.finrank_pos
    have h1 : 2 * N + 8 < 2 ^ (2 * N + 8) := Nat.lt_two_pow_self
    calc 2 * N + 8 ≤ 2 ^ (2 * N + 8) * 1 := by omega
      _ ≤ _ := Nat.mul_le_mul_left _ hf) r₂ s₂
  exact ⟨E₀, k', i5, i6, P', (hle.trans hle₂).trans hle', r', s', l',
    baseChange_trans₃ hL hle' (baseChange_trans₃ hL hle₂ b₁ b₂) b'⟩
end
end RationalityImaginaryTower
end UnitaryTraceFormula
end
end
section
open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory AutomorphicRepresentationsGL AutomorphicRepresentationsGL.GaloisRepresentationBasics UnitarySimilitudeShimura.FromSplitPrimes
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryTraceFormula
namespace GaloisRepresentationPatching
lemma iso_sup {k k₁ k' : Fld} [NumberField k₁] [NumberField k'] {p N : ℕ} [Fact p.Prime] {ι : Ql p ≃+* ℂ}
    {H : Ideal Zb → Polynomial ℂ} {r₁ r' : Rep N (Ol p)} {T₁ T' : Finset ℕ} (I₁ : I2 (Gal k) (Gal k₁)) (I' : I2 (Gal k) (Gal k'))
    (p₁ : IsRep (Gal k₁) r₁) (p' : IsRep (Gal k') r') (s₁ : IsSemisimpleOn₂ (Gal k₁) (gen r₁)) (s' : IsSemisimpleOn₂ (Gal k') (gen r'))
    (f₁ : ∀ P : Ideal Zb, P.IsMaximal → Off T₁ P → Dec P ≤ Gal k₁ → UnitarySimilitudeShimura.HasFrobeniusCharpoly ι k₁ P r₁ (H P))
    (f' : ∀ P : Ideal Zb, P.IsMaximal → Off T' P → Dec P ≤ Gal k' → UnitarySimilitudeShimura.HasFrobeniusCharpoly ι k' P r' (H P)) :
    ∃ X : GL (Fin N) (Ql p), ∀ g ∈ Gal k₁, g ∈ Gal k' → gen r₁ g * X = X * gen r' g := by
  have fd : FiniteDimensional ℚ (k₁ ⊔ k' : Fld) := fd_sup inferInstance inferInstance
  have : NumberField (k₁ ⊔ k' : Fld) := CharactersWithLocalConditions.nf _
  have l₁ : Gal (k₁ ⊔ k') ≤ Gal k₁ := Gal_anti le_sup_left
  have l' : Gal (k₁ ⊔ k') ≤ Gal k' := Gal_anti le_sup_right
  obtain ⟨X, hX⟩ := iso_tr (p'.1.mono l') (p₁.1.mono l₁) (cliff N p k' _ _ fd le_sup_right (hom_gen p'.1) s')
    (cliff N p k₁ _ _ fd le_sup_left (hom_gen p₁.1) s₁) fun g hg =>
    tr_deg1 (WeilDeligneTheory.chebotarev ClassFieldsTheory.chebotarev_holds₂) ⟨p'.1.mono l', p'.2.mono l'⟩ ⟨p₁.1.mono l₁, p₁.2.mono l₁⟩ (T₁ ∪ T')
      (fun P m o d φ hφ => Polynomial.map_injective ι.toRingHom ι.injective (by
        rw [(f₁ P m (fun q a => o q (by simp [a])) (d.trans l₁)).2 φ
          (((frob_iff le_sup_left m fun x hx => d hx.1).2 φ).1 hφ),
          (f' P m (fun q a => o q (by simp [a])) (d.trans l')).2 φ
          (((frob_iff le_sup_right m fun x hx => d hx.1).2 φ).1 hφ)])) hg
  exact ⟨X, fun g a b => by rw [hX g (by rw [Gal_sup]; exact ⟨a, b⟩), inv_mul_cancel_right]⟩
lemma charpoly_eq_of_mul_eq_mul₂ {E : Type} [Field E] {N : ℕ} {A B : Mat N E} {X : GL (Fin N) E} (h : X.val * A = B * X.val) :
    A.charpoly = B.charpoly := by
  rw [← Matrix.charpoly_units_conj X A, h, mul_assoc]; simp
end GaloisRepresentationPatching
open GaloisRepresentationPatching
theorem patching_holds : QuadraticPatching := by
  intro k _ p _ ι N H 𝒢 h
  have fk : FiniteDimensional ℚ k := inferInstance
  obtain ⟨k₁, _, r₁, T₁, le₁, i₁, -, p₁, s₁, f₁, -⟩ := h ∅ k fk
    ⟨le_rfl, fun g hg x hx => mul_mem (mul_mem hg hx) (inv_mem hg)⟩
  have I₁ := i2_of (Gal_anti le₁) i₁
  obtain ⟨s, hs, ns⟩ := I₁.ex
  have g₁ := hom_gen p₁.1
  let V := iV (Gal k₁) (gen r₁) s
  have hV : IsHom (Gal k) V := isHom_iV I₁ g₁ hs ns
  have cV : IsCompletelyReducibleOn (Gal k) V := cp_iV_of_finiteIndex I₁ g₁ hs ns (by have := finiteIndex_gal_of_finiteDimensional k₁; infer_instance) s₁
  have tV : ContinuousOn (fun g => (V g).val) (Gal k) :=
    (iM_cont (isOpen_Gal k₁) p₁.2).continuousOn.congr fun g hg => iV_val_eq_iM I₁ g₁ hs ns hg
  have fin := (fin_tw (Gal k) V).to_subtype
  have : ∀ K : {K | I2 (Gal k) K ∧ Tw (Gal k) K V}, ∃ F : Fld, FiniteDimensional ℚ F ∧
      ∀ k' : Fld, FiniteDimensional ℚ k' → Gal k' = K → Gal F = K := fun K => by
    by_cases e : ∃ k' : Fld, FiniteDimensional ℚ k' ∧ Gal k' = K
    · obtain ⟨F, a, b⟩ := e
      exact ⟨F, a, fun _ _ _ => b⟩
    · exact ⟨k, fk, fun k' a b => absurd ⟨k', a, b⟩ e⟩
  choose F fF hF using this
  obtain ⟨X₀, x1, x2, x3, -⟩ := exists_normal' (N := k₁ ⊔ ⨆ K, F K) (fd_sup inferInstance inferInstance)
  have key : ∀ B : Finset (Ideal Zb), ∃ (σ : Gal k →* Mat N (Ql p)) (R : Matrix (Fin N) (Fin (N + N)) (Ql p))
      (I : Matrix (Fin (N + N)) (Fin N) (Ql p)), R * I = 1 ∧ (∀ g, toH hV g * I = I * σ g) ∧ IsSemisimpleMatrixRep σ ∧
      (∀ g : Gal k, σ g = R * (V g).val * I) ∧ ∀ P ∈ B, P ∈ 𝒢 → P.IsMaximal → (∀ g : Gal k, g.1 ∈ Ine P → σ g = 1) ∧
        ∀ φ : Gal k, IsFrob k P φ → (σ φ⁻¹).charpoly.map ι.toRingHom = H P := fun B => by
    obtain ⟨k', _, r', T', le', i', dj, p', s', f', b⟩ := h B X₀ x1 (x3.over (le₁.trans (le_sup_left.trans x2)))
    have I' := i2_of (Gal_anti le') i'
    have nt : ¬ Tw (Gal k) (Gal k') V := fun t => by
      obtain ⟨g, hg, ng⟩ := I'.ex
      obtain ⟨a, ha, e⟩ := dj g hg
      have := Gal_anti (((le_iSup F ⟨_, I', t⟩).trans le_sup_right).trans x2) e
      rw [hF _ k' inferInstance rfl] at this
      exact ng ((mul_mem_cancel_left (inv_mem ha)).1 this)
    obtain ⟨a, ha, e⟩ := dj s hs
    have na : a ∉ Gal k₁ := fun c => ns ((mul_mem_cancel_left (inv_mem c)).1 (Gal_anti (le_sup_left.trans x2) e))
    obtain ⟨X, hX⟩ := iso_sup I₁ I' p₁ p' s₁ s' f₁ f'
    obtain ⟨R, I, h1, h2⟩ := exists_split_intertwiner_iV I₁ g₁ hs ns I'.le (hom_gen p'.1) ha na hX
    obtain ⟨σ, a1, a2, a3, a4⟩ := ext_sub I' hV cV nt h1 h2
    refine ⟨σ, R, I, h1, a1, a2, a3, fun P hP hG m => ?_⟩
    obtain ⟨sp, u, fr⟩ := b P hP hG m
    refine ⟨fun g hg => ?_, fun φ hφ => ?_⟩
    · have := sp ⟨Ine_le_Dec P hg, g.2⟩
      rw [a4 g this]; simp [gen, u g ⟨hg, this⟩]
    · have := ((frob_iff le' m sp).2 φ).2 hφ
      rw [a4 φ⁻¹ (inv_mem this.1)]; exact fr φ this
  choose σ R I k1 k2 k3 k4 k5 using key
  obtain ⟨B₀, hB⟩ := pigeon (fun B => trc (σ B)) ((fin_tr (toH hV)).subset (by
    rintro _ ⟨B, rfl⟩; exact ⟨N, σ B, R B, I B, k1 B, k2 B, rfl⟩))
  let Q : Rep N (Ql p) := fun g => if hg : g ∈ Gal k then (σ B₀).toHomUnits ⟨g, hg⟩ else 1
  have qv : ∀ g : Gal k, (Q g).val = σ B₀ g := fun g => by simp [Q]
  obtain ⟨ρ, hρ, Y, hY⟩ := (lat N p k fk).1 Q ⟨fun a ha b hb => Units.ext (by
      rw [Units.val_mul, qv ⟨a, ha⟩, qv ⟨b, hb⟩, ← map_mul]; exact qv ⟨_, mul_mem ha hb⟩),
    (((continuous_const.matrix_mul continuous_id).matrix_mul continuous_const).comp_continuousOn tV).congr
      fun g hg => (qv ⟨g, hg⟩).trans (k4 B₀ ⟨g, hg⟩)⟩
  have yv : ∀ g : Gal k, Y.val * σ B₀ g = (gen ρ g).val * Y.val := fun g => by
    rw [hY g g.2, ← qv, ← Units.val_mul, ← Units.val_mul, inv_mul_cancel_right]
  refine ⟨ρ, hρ, fun U hU => ?_, fun P hG m => ?_⟩
  · have : IsSemisimpleMatrixRep (toH (hom_gen hρ.1)) := (k3 B₀).sub (R := Y.val) (I := Y⁻¹.val) (by simp) fun g => by
      show _ = _ * (gen ρ g).val
      rw [hY g g.2, ← qv]; simp only [← Units.val_mul]; congr 1; group
    exact (this U fun g => hU g g.2).imp fun _ h => ⟨fun g hg => h.1 ⟨g, hg⟩, h.2⟩
  · obtain ⟨B, b1, b2⟩ := hB P
    obtain ⟨Z, hZ⟩ := brauer_nesbitt_semisimple₂ (k3 B₀) (k3 B) b2.symm
    obtain ⟨u, fr⟩ := k5 B P b1 hG m
    refine ⟨fun g hg => UnitarySimilitudeShimura.FromSplitPrimes.gen_inj ?_, fun φ hφ => ?_⟩
    · have a := hZ ⟨g, hg.2⟩
      rw [u _ hg.1, one_mul, Z.isUnit.mul_eq_left] at a
      have c := yv ⟨g, hg.2⟩
      rw [a, mul_one, eq_comm, Y.isUnit.mul_eq_right] at c
      rw [map_one]; exact Units.ext c
    · rw [← fr ⟨φ, hφ.1⟩ hφ, ← charpoly_eq_of_mul_eq_mul₂ (hZ _), charpoly_eq_of_mul_eq_mul₂ (yv _)]; rfl
end UnitaryTraceFormula
end
end
section
open scoped NumberField Classical
open NumberField Polynomial Filter IsDedekindDomain
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryTraceFormula.ConjugateSelfDualSatake
open UnitarySimilitudeShimura UnitarySimilitudeShimura.FromSplitPrimes UnitarySimilitudeShimura.Cg
variable {k : Fld} [NumberField k]

lemma placeOfPrime_eq {w : Pl k} (v : Over k w) : (pk k v.P v.max).v = w :=
  HeightOneSpectrum.ext v.ov.symm

lemma over_uniq {w w' : Pl k} (v : Over k w) (v' : Over k w') (e : v.P = v'.P) : w = w' :=
  HeightOneSpectrum.ext (by rw [v.ov, v'.ov, e])

lemma nonempty_over_place (w : Pl k) : Nonempty (Over k w) := by
  obtain ⟨P, hP, e⟩ := WeilDeligneTheory.exists_over k w
  exact ⟨⟨P, hP, e.symm⟩⟩

lemma T_of {S : Set (Pl k)} (hS : S.Finite) : ∃ T : Finset ℕ, (∀ l ∈ T, l.Prime) ∧ (∀ w ∈ S, ∃ l ∈ T, (l : 𝓞 k) ∈ w.asIdeal) ∧
      ∀ (w : Pl k) (v : Over k w), Off T v.P → w ∉ S := by
  choose p hp1 hp2 using exists_prime_mem_asIdeal (k := k)
  refine ⟨hS.toFinset.image p, ?_, fun w hw => ⟨p w, Finset.mem_image_of_mem p (by simpa using hw), hp2 w⟩, fun w v o hw => ?_⟩
  · intro l hl
    obtain ⟨w, -, rfl⟩ := Finset.mem_image.1 hl
    exact hp1 w
  · exact o (p w) (Finset.mem_image_of_mem p (by simpa using hw)) (hp1 w) ((nat_over v _).1 (hp2 w))

lemma finrank_eq_two_mul_card_complexPlaces [IsCMField k] : Module.finrank ℚ k = 2 * Fintype.card (AutomorphicRepresentationsGL.CP k) := by
  have := NumberField.IsTotallyComplex.finrank (K := k)
  rw [this]
  congr 1
  simp only [InfinitePlace.nrComplexPlaces, ← Nat.card_eq_fintype_card]

lemma prime_dvd_absNorm_of_mem₂ {w : Pl k} {l : ℕ} (hl : l.Prime) (h : (l : 𝓞 k) ∈ w.asIdeal) : l ∣ Ideal.absNorm w.asIdeal := by
  have : Finite (𝓞 k ⧸ w.asIdeal) := Ideal.finiteQuotientOfFreeOfNeBot _ w.ne_bot
  have e : Ideal.absNorm w.asIdeal = Nat.card (𝓞 k ⧸ w.asIdeal) := by
    rw [Ideal.absNorm_apply, Submodule.cardQuot_apply]
  rw [e]
  have : Fact l.Prime := ⟨hl⟩
  have o : addOrderOf (1 : 𝓞 k ⧸ w.asIdeal) = l := by
    refine addOrderOf_eq_prime ?_ ?_
    · have : ((l : 𝓞 k) : 𝓞 k ⧸ w.asIdeal) = 0 := Ideal.Quotient.eq_zero_iff_mem.2 h
      simpa using this
    · exact fun e => w.isPrime.ne_top (Ideal.eq_top_iff_one _ |>.2 (Ideal.Quotient.eq_zero_iff_mem.1 (by simpa using e)))
  exact o ▸ addOrderOf_dvd_natCard _

lemma qv_eq_absNorm (w : Pl k) : SymplecticTransfer.qv w = (Ideal.absNorm w.asIdeal : ℝ) := by
  simp [SymplecticTransfer.qv, Ideal.absNorm_apply, Submodule.cardQuot_apply]

lemma split_of_over [IsCMField k] {E₀ : Fld} (hE : ImaginaryQuadratic E₀) (le : E₀ ≤ k) {w : Pl k} (v : Over k w)
    (h : Dec v.P ≤ Gal E₀) : SplitE E₀ w := by
  have := split_of_dec hE le v.max h
  rwa [placeOfPrime_eq v] at this

lemma big_of [IsCMField k] {E₀ : Fld} {N p : ℕ} (hG : Gd k E₀ N p) : UnitaryTraceFormula.Big k (N + 1) := by
  have hU : UnitarySimilitudeShimura.Unr k := UnitarySimilitudeShimura.unr_of hG.unr
  refine ⟨hU, fun w hw => ?_⟩
  obtain ⟨q, ϖ, -, hq, -⟩ := UnitaryTraceFormula.loci k hU w hw
  obtain ⟨l, hl, hlw⟩ := exists_prime_mem_asIdeal w
  obtain ⟨v⟩ := nonempty_over_place w
  have hN : N + 1 < l := by
    by_contra hn
    have := hG.spl l hl (.inl (by omega)) v.P v.max ((nat_over v l).1 hlw)
    exact splitE_ne (split_of_over hG.iq hG.le v this) hw
  have hq' : q ^ 2 = Ideal.absNorm w.asIdeal := by
    rw [qv_eq_absNorm] at hq; exact_mod_cast hq
  have hd : l ∣ q := hl.dvd_of_dvd_pow (hq' ▸ prime_dvd_absNorm_of_mem₂ hl hlw)
  have q0 : 0 < q := by
    rcases Nat.eq_zero_or_pos q with e | e
    · have : Ideal.absNorm w.asIdeal = 0 := by rw [← hq', e]; rfl
      exact absurd (Ideal.absNorm_eq_zero_iff.1 this) w.ne_bot
    · exact e
  have : N + 1 ≤ q := by have := Nat.le_of_dvd q0 hd; omega
  rw [← hq]
  have h' : ((N + 1 : ℕ) : ℝ) ≤ q := by exact_mod_cast this
  exact pow_le_pow_left₀ (by positivity) h' 2

lemma isLargeBaseField_of_le_finrank [IsCMField k] {E₀ : Fld} {N p : ℕ} (hp : p.Prime) (hG : Gd k E₀ N p)
    (hr : ∃ (m : ℕ) (x : Qb), ¬ IsSquare m ∧ x ∈ k ∧ x ^ 2 = m) (hd : 2 * N + 8 ≤ Module.finrank ℚ k) : IsLargeBaseField k E₀ N p := by
  refine ⟨⟨hG.iq, hG.le, hr, hG.two⟩, ⟨big_of hG, ?_, ?_⟩, fun w hw => ?_⟩
  · have := finrank_eq_two_mul_card_complexPlaces (k := k); omega
  · have := finrank_eq_two_mul_card_complexPlaces (k := k); omega
  · obtain ⟨v⟩ := nonempty_over_place w
    exact splitE_ne (split_of_over hG.iq hG.le v (hG.spl p hp (.inr rfl) v.P v.max ((nat_over v p).1 hw)))
end UnitaryTraceFormula.ConjugateSelfDualSatake
end
end
section
open scoped NumberField Classical Pointwise
open NumberField Polynomial Filter IsDedekindDomain
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryTraceFormula.ConjugateSelfDualSatake
open UnitarySimilitudeShimura UnitarySimilitudeShimura.FromSplitPrimes UnitarySimilitudeShimura.Cg
variable {k k' : Fld} [NumberField k] [NumberField k']

lemma under_eq_und_asIdeal (h : k ≤ k') {w : Pl k'} (v : Over k' w) : v.P.under (𝓞 k) = (AutomorphicTensorProduct.und h w).asIdeal :=
  AutomorphicTensorProduct.under_eq_placeUnder_of_under (h := h) v.ov.symm

lemma split_fd (h : k ≤ k') {w : Pl k'} (v : Over k' w) (H : SplitAt v.P k k') :
    AutomorphicTensorProduct.fd h w = 1 ∧ SymplecticTransfer.qv w = SymplecticTransfer.qv (AutomorphicTensorProduct.und h w) := by
  let _ := (AutomorphicRepresentationsGL.incl h).toAlgebra
  have : IsScalarTower k k' Qb := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have d := (CharactersWithLocalConditions.dict k k' v.P).2.2 (by rw [galoisFixingSubgroupOfAlgebra_eq_gal, galoisFixingSubgroupOfAlgebra_eq_gal]; exact H)
  have hw : v.P.under (𝓞 k') = w.asIdeal := v.ov.symm
  have f1 : AutomorphicTensorProduct.fd h w = 1 := by
    rw [BaseChangeAndInduction.Q.fd_eq h w, ← hw]; exact d.2
  refine ⟨f1, ?_⟩
  have := (AutomorphicTensorProduct.absNorm_eq_absNorm_placeUnder_pow h w).1
  rw [f1, pow_one] at this
  rw [qv_eq_absNorm, qv_eq_absNorm, this]

variable [IsCMField k] [IsCMField k']

lemma cP_und_eq_of_cP_eq (h : k ≤ k') {w : Pl k'} (v : Over k' w) (hw : cP w = w) : cP (AutomorphicTensorProduct.und h w) = AutomorphicTensorProduct.und h w := by
  obtain ⟨c, hc⟩ := AutomorphicRepresentationsGL.La.exists_complexConjugation₂
  have e1 : (c⁻¹ • v.P).under (𝓞 k') = w.asIdeal := by
    rw [UnitarySimilitudeShimura.SemisimpleMatrixFamilies.under_c hc v.ov.symm]; exact congrArg _ hw
  have e2 := AutomorphicTensorProduct.under_eq_placeUnder_of_under (h := h) e1
  exact HeightOneSpectrum.ext ((UnitarySimilitudeShimura.SemisimpleMatrixFamilies.under_c hc (under_eq_und_asIdeal h v)).symm.trans e2)

lemma splitE_of_splitE_und (h : k ≤ k') {w : Pl k'} (v : Over k' w) {E₀ : Fld} (H : SplitE E₀ (AutomorphicTensorProduct.und h w)) : SplitE E₀ w := by
  obtain ⟨c, hc⟩ := AutomorphicRepresentationsGL.La.exists_complexConjugation₂
  obtain ⟨x, hx, hxE, hxc⟩ := H
  let y : 𝓞 k' := RingOfIntegers.mapRingHom (AutomorphicRepresentationsGL.incl h) x
  have ey : algebraMap (𝓞 k') Zb y = algebraMap (𝓞 k) Zb x := rfl
  refine ⟨y, ?_, hxE, fun hy => hxc ?_⟩
  · rw [v.ov]
    rw [← under_eq_und_asIdeal h v] at hx
    exact Ideal.mem_comap.2 (ey ▸ Ideal.mem_comap.1 hx)
  · rw [← UnitarySimilitudeShimura.SemisimpleMatrixFamilies.under_c hc (under_eq_und_asIdeal h v)]
    rw [← UnitarySimilitudeShimura.SemisimpleMatrixFamilies.under_c hc v.ov.symm] at hy
    exact Ideal.mem_comap.2 (ey ▸ Ideal.mem_comap.1 hy)
end UnitaryTraceFormula.ConjugateSelfDualSatake
namespace UnitaryTraceFormula
open ConjugateSelfDualSatake UnitarySimilitudeShimura UnitarySimilitudeShimura.FromSplitPrimes UnitarySimilitudeShimura.Cg
theorem pLC : PlaceSplittingProperties := by
  refine ⟨fun k E₀ _ _ N p hp hG hr hd => isLargeBaseField_of_le_finrank hp hG hr hd, fun k E₀ _ _ w v hE le =>
    ⟨split_of_over hE le v, splitE_ne⟩, fun k _ => ⟨fun P hP => ⟨(pk k P hP).v, ⟨P, hP, rfl⟩, rfl⟩, fun w w' v v' e => over_uniq v v' e,
      nonempty_over_place, fun w v l => nat_over v l, fun S hS => T_of hS⟩, fun k k' _ _ h w v =>
    ⟨⟨⟨v.P, v.max, (under_eq_und_asIdeal h v).symm⟩, rfl⟩, split_fd h v, cP_und_eq_of_cP_eq h v, fun E₀ H => splitE_of_splitE_und h v H⟩⟩
end UnitaryTraceFormula
end
end
section
open scoped NumberField Classical Pointwise Matrix
open NumberField Polynomial Filter IsDedekindDomain
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryTraceFormula.ConjugateSelfDualSatake
open UnitarySimilitudeShimura UnitarySimilitudeShimura.FromSplitPrimes UnitarySimilitudeShimura.Cg UnitarySimilitudeShimura.SemisimpleMatrixFamilies

lemma tr_pol {N : ℕ} {A : Matrix (Fin N) (Fin N) ℂ} {s : Multiset ℂ} (e : A.charpoly = AutomorphicRepresentationsGL.GaloisRepresentationBasics.pol s) : A.trace = s.sum := by
  rw [Matrix.trace_eq_neg_charpoly_nextCoeff, e, AutomorphicRepresentationsGL.GaloisRepresentationBasics.pol, Polynomial.multiset_prod_X_sub_C_nextCoeff, neg_neg]

variable {p : ℕ} [Fact p.Prime] (ι : Ql p ≃+* ℂ)

lemma tr_inv {N : ℕ} {A B : Matrix (Fin N) (Fin N) (Ql p)} {s : Multiset ℂ}
    (e : A.charpoly.map ι.toRingHom = (s.map fun a => X - C a).prod) (h : A * B = 1) :
    ι A.trace = s.sum ∧ ι B.trace = (s.map (·⁻¹)).sum := by
  have e1 : (A.map ι.toRingHom).charpoly = AutomorphicRepresentationsGL.GaloisRepresentationBasics.pol s := by rw [Matrix.charpoly_map, e]; rfl
  have hm : A.map ι.toRingHom * B.map ι.toRingHom = 1 := by
    rw [← Matrix.map_mul, h]; exact Matrix.map_one _ (map_zero _) (map_one _)
  have e2 := AutomorphicRepresentationsGL.GaloisRepresentationBasics.charpoly_inv₂ e1 hm
  have t1 := tr_pol e1
  have t2 := tr_pol e2
  have m : ∀ C : Matrix (Fin N) (Fin N) (Ql p), (C.map ι.toRingHom).trace = ι C.trace := fun C => by
    simp [Matrix.trace, map_sum]
  exact ⟨(m A).symm.trans t1, (m B).symm.trans t2⟩

variable {k : Fld} [NumberField k] [IsCMField k]

lemma HP_eq (N : ℕ) (w : Pl k) (s : Multiset ℂ) :
    NormalizedHeckePolynomial N w s = ((s.map ((SymplecticTransfer.qv w : ℂ) ^ (((N : ℂ) - 1) / 2) * ·)).map fun a => X - C a).prod := by
  simp [NormalizedHeckePolynomial, Multiset.map_map]

lemma residueCard_conjPlace₂ (w : Pl k) : SymplecticTransfer.qv (cP w) = SymplecticTransfer.qv w := by
  have a : ∀ u : Pl k, Ideal.absNorm u.asIdeal = Nat.card (𝓞 k ⧸ u.asIdeal) := fun u => by
    rw [Ideal.absNorm_apply, Submodule.cardQuot_apply]
  rw [qv_eq_absNorm, qv_eq_absNorm, a, a]
  exact congrArg _ (card_c w)

lemma sum_id (Q : ℂ) (hQ : Q ≠ 0) (s : Multiset ℂ) :
    ((s.map (·⁻¹)).map (Q * ·)).sum = Q * Q * ((s.map (Q * ·)).map (·⁻¹)).sum := by
  simp only [Multiset.map_map, Function.comp_def]
  rw [← Multiset.sum_map_mul_left]
  refine congrArg _ (Multiset.map_congr rfl fun a _ => ?_)
  rw [mul_inv]
  generalize a⁻¹ = b
  field_simp

theorem conjSelfDual_of_satake_conjPlace_eq_inv {N : ℕ} (hN : 0 < N) {R : Rep N (Ol p)} (hR : IsRep (Gal k) R) (hss : AutomorphicRepresentationsGL.IsSemisimpleOn₂ (Gal k) (gen R))
    (lam : Pl k → Multiset ℂ) {S : Set (Pl k)} (hS : S.Finite) (hl : ∀ w ∉ S, lam (cP w) = (lam w).map (·⁻¹))
    (hF : ∀ (w : Pl k) (v : Over k w), w ∉ S → HasFrobeniusCharpoly ι k v.P R (NormalizedHeckePolynomial N w (lam w))) : IsConjugateSelfDual k R := by
  refine isConjugateSelfDual_of_trace hR hss fun c hc g hg => ?_
  have fd : FiniteDimensional ℚ k := inferInstance
  obtain ⟨F, hF'⟩ := AutomorphicRepresentationsGL.La.ex_plus fd (.inr inferInstance)
  have ci : c⁻¹ = c := inv_eq_of_mul_eq_one_right (AutomorphicRepresentationsGL.La.complexConjugation_sq hc)
  have hs : ∀ g ∈ Gal k, c⁻¹ * g * c ∈ Gal k := fun g hg => by rw [ci]; exact AutomorphicRepresentationsGL.La.P.conj_mul_conj_mem_gal hF' hc hg
  obtain ⟨θ, hθ, hθr⟩ := LocalLiftingRing.exists_theta (l := p) (N - 1)
  have rep1 : IsRep (Gal k) (rc c R) := by
    have := LocalLiftingRing.isRep_move hR 1 hs; rwa [LocalLiftingRing.conjRep_one₂] at this
  have rep2 : IsRep (Gal k) (rd θ R) := LocalLiftingRing.isRep_dual hR (hθr N _)
  obtain ⟨B, hB⟩ := off_of_finite (k := k) (S := S ∪ cP '' S) (hS.union (hS.image _))
  have key := dense_deg1 (WeilDeligneTheory.chebotarev ClassFieldsTheory.chebotarev_holds₂) (f := fun g => (gen (rc c R) g).val.trace)
    (f' := fun g => (gen (rd θ R) g).val.trace) (continuous_id.matrix_trace.comp_continuousOn rep1.2)
    (continuous_id.matrix_trace.comp_continuousOn rep2.2) (insert p B) ?_ hg
  · have e3 : gen R (c * g * c⁻¹) = gen (rc c R) g := by
      rw [show c * g * c⁻¹ = c⁻¹ * g * c by rw [ci]]; rfl
    have key' : (gen (rc c R) g).val.trace = (gen (rd θ R) g).val.trace := key
    rw [e3, key', generic_twistedDual_val, Matrix.trace_smul, Matrix.trace_transpose, ← gen_inv hR hg, smul_eq_mul, ← mul_assoc, hθ, one_mul]
  intro P hP o dec φ hφ
  let w : Pl k := (pk k P hP).v
  let v : Over k w := ⟨P, hP, rfl⟩
  have hpP : (p : Zb) ∉ P := o p (Finset.mem_insert_self _ _) Fact.out
  have hw := hB P hP fun l hl => o l (Finset.mem_insert_of_mem hl)
  have hw1 : w ∉ S := fun h => hw (.inl h)
  have hw2 : cP w ∉ S := fun h => hw (.inr ⟨_, h, AutomorphyLiftingStatement.cPl_cPl w⟩)
  have hψ : IsFrob k (conjugatePlaceOver hc v).P (c⁻¹ * φ * c) := frob_c hφ (hs φ hφ.1) (by
    rw [under_c hc (w := w) rfl]; exact card_c w)
  have F1 := (hF w v hw1).2 φ hφ
  have F2 := (hF _ (conjugatePlaceOver hc v) hw2).2 _ hψ
  set Q : ℂ := (SymplecticTransfer.qv w : ℂ) ^ (((N : ℂ) - 1) / 2) with hQ
  rw [HP_eq] at F1 F2
  rw [show (SymplecticTransfer.qv (cP w) : ℂ) = SymplecticTransfer.qv w by rw [residueCard_conjPlace₂], ← hQ, hl w hw1] at F2
  have h2 : (gen R (c⁻¹ * φ * c)⁻¹).val * ((gen R (c⁻¹ * φ * c)⁻¹)⁻¹ : GL (Fin N) (Ql p)).val = 1 := by
    rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  have h1 : (gen R φ⁻¹).val * ((gen R φ⁻¹)⁻¹ : GL (Fin N) (Ql p)).val = 1 := by
    rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  have t2 := (tr_inv ι F2 h2).1
  have t1 := (tr_inv ι F1 h1).2
  have e1 : gen (rc c R) φ⁻¹ = gen R (c⁻¹ * φ * c)⁻¹ := by
    show gen R (c⁻¹ * φ⁻¹ * c) = _
    rw [show c⁻¹ * φ⁻¹ * c = (c⁻¹ * φ * c)⁻¹ by simp only [mul_inv_rev, inv_inv, mul_assoc]]
  have ep := LocalLiftingRing.B.eps_mul (l := p) φ φ⁻¹
  rw [mul_inv_cancel, LocalLiftingRing.B.eps_one, LocalLiftingRing.B.eps_frob hP hpP hφ] at ep
  have hqq : ((GaloisComparison.qq k P : ℕ) : ℝ) = SymplecticTransfer.qv w := by
    rw [qv_eq_absNorm]
    have : Ideal.absNorm w.asIdeal = GaloisComparison.qq k P := by
      show Ideal.absNorm (P.under (𝓞 k)) = _
      rw [Ideal.absNorm_apply, Submodule.cardQuot_apply]; rfl
    rw [this]
  have hθ' : ((θ φ⁻¹ : Ol p) : Ql p) = (GaloisComparison.qq k P : Ql p) ^ (N - 1) := by
    have a := hθ φ⁻¹
    calc ((θ φ⁻¹ : Ol p) : Ql p) = ((GaloisComparison.qq k P : Ql p) * eps p φ⁻¹) ^ (N - 1) * ((θ φ⁻¹ : Ol p) : Ql p) := by
          rw [← ep, one_pow, one_mul]
      _ = (GaloisComparison.qq k P : Ql p) ^ (N - 1) * (eps p φ⁻¹ ^ (N - 1) * ((θ φ⁻¹ : Ol p) : Ql p)) := by
          rw [mul_pow, mul_assoc]
      _ = _ := by rw [a, mul_one]
  have hqc : ι (GaloisComparison.qq k P : Ql p) = (SymplecticTransfer.qv w : ℂ) := by
    rw [map_natCast, ← hqq]; push_cast; rfl
  have q0 : (SymplecticTransfer.qv w : ℂ) ≠ 0 := by
    rw [qv_eq_absNorm]
    exact_mod_cast fun e => w.ne_bot (Ideal.absNorm_eq_zero_iff.1 e)
  have QQ : Q * Q = (SymplecticTransfer.qv w : ℂ) ^ (N - 1) := by
    rw [hQ, ← Complex.cpow_add _ _ q0, ← Complex.cpow_natCast, Nat.cast_sub hN, Nat.cast_one]
    congr 1; ring
  have Q0 : Q ≠ 0 := left_ne_zero_of_mul (QQ ▸ pow_ne_zero _ q0)
  apply ι.injective
  show ι (gen (rc c R) φ⁻¹).val.trace = ι (gen (rd θ R) φ⁻¹).val.trace
  rw [e1, t2, generic_twistedDual_val, Matrix.trace_smul, Matrix.trace_transpose, smul_eq_mul, map_mul, t1, hθ', map_pow, hqc, ← QQ,
    sum_id Q Q0]
end UnitaryTraceFormula.ConjugateSelfDualSatake
end
end
