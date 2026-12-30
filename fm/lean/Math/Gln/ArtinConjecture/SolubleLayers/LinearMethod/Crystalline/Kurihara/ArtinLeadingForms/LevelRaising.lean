import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Crystalline.Kurihara.Chart
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Families.NormRelations.Main
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Multivectors.Boundary.NormRelations
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.FixedPrimes.ArcAlgebra
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Kurihara.EulerFactors
import Gln.ArtinConjecture.SolubleLayers.Algebra.Measures.TorusHeight
noncomputable section
namespace ArtinSoluble.L.Crys.Root.ArtinLeadingForms
open Lines Filter Topology
open Fix (Lev)
variable {p : ℕ} [Fact p.Prime] {C A n : Type} [NontriviallyNormedField C] [NormedAlgebra ℚ_[p] C] [NormedAlgebra (PadicAlgCl p) C]
  [NormedAlgebra ℂ_[p] C] [IsUltrametricDist C] [CompleteSpace C] [IsAlgClosed C] [NormedCommRing A] [NormedAlgebra C A] [IsJet C A]
  [NormedAlgebra (PadicAlgCl p) A] [IsScalarTower (PadicAlgCl p) C A] [NormOneClass A] [IsUltrametricDist A] [CompleteSpace A]
  [IsLocalRing A] [NormedAlgebra ℂ_[p] A] [IsScalarTower ℂ_[p] C A] [IsScalarTower (PadicAlgCl p) ℂ_[p] C] [Fintype n] [DecidableEq n]
  {R : Root p C A} {D D' : Setting p} (Z : R.Zeta D) (L : R.Level D) {Q : n → Marked p} {S T : Lev D.K} {v w : Place p}

theorem cl_map {K K' : Subgroup (𝔾 p)} {S T : Set (Place p)} (h : K' ≤ K) (k : S ⊆ T) (ψ : Chars (Cl K S) C) (g : K') :
    ψ.comp (Cl.map h k) (toCl _ _ g) = ψ (toCl _ _ ⟨g, h g.2⟩) := congrArg ψ (congrArg (toCl K S) (Subtype.ext (by simp)))

theorem ascend {P : Lev D.K → Prop} (le : T.S ⊆ S.S) (h : P T)
    (step : ∀ U V : Lev D.K, T.S ⊆ U.S → ∀ w ∈ S.S \ T.S, w ∉ U.S → V.S = U.S ∪ w.prime D.K → P U → P V) : P S := by
  refine System.prime_induction (S.level.toIsPrimeSet.diff T.level.stable) (P := fun Y => ∀ U : Lev D.K, U.S = T.S ∪ Y → P U) ?_
    (fun Y _ hY w m n ih V e => step ⟨_, T.level.union hY⟩ V Set.subset_union_left w m (not_or_intro m.2 n)
      (e.trans (Set.union_assoc ..).symm) (ih _ rfl)) S (Set.union_diff_cancel le).symm
  rintro ⟨U, _⟩ e
  obtain rfl : U = T.S := by simpa using e
  exact h

open IsLocalRing in
theorem primitive_eul {G Λ : Type} [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G] [CommRing Λ] [CA.IsCNL Λ] [PComplete p Λ]
    (E : Edge p G) {P : Polynomial Λ} (h : P.coeff 0 = 1) {g} (ne : E.ℓ g ≠ 1) : (Fam.eul E P g).Primitive := fun m => by
  have hp : p.Prime := Fact.out
  rw [Fam.eul, ← Polynomial.aeval_algebraMap_apply] at m
  obtain ⟨k, m⟩ := (Fix.AA.mem_fix _).1 (Fix.AA.fix_poly (E.𝕀 Λ).radical Ideal.le_radical (g := g) h m)
  have : CharP (ResidueField Λ) p := (CharP.charP_iff_prime_eq_zero hp).2 (by
    simpa only [map_natCast] using (residue_eq_zero_iff _).2 (PComplete.mem_maximalIdeal p Λ))
  have : CharP (Iwasawa (ResidueField Λ) (G ⧸ E.D₀)) p := charP_of_injective_algebraMap' (ResidueField Λ) p
  have z : E.red Λ ((Iwasawa.of Λ g - 1) ^ p ^ k) = 0 := E.red_eq_zero.2 ((Bdry.algebraMap_mem_ideal (T := E.T Λ)).1 (by
    simpa using Ideal.pow_mem_of_pow_mem _ m (Nat.lt_pow_self hp.one_lt).le))
  rw [map_pow, map_sub, map_one, sub_pow_char_pow, one_pow, sub_eq_zero, ← map_pow, ← map_pow, Edge.red, RingHom.comp_apply,
    Iwasawa.mapCoeff_of] at z
  have : g ^ p ^ k ∈ E.D₀ := (QuotientGroup.eq_one_iff _).1 (Transversal.of_eq_one (p := p) _ ((Iwasawa.push_of ..).symm.trans z) :)
  exact ne ((pow_eq_one_iff_left (pow_ne_zero k hp.ne_zero)).1 ((map_pow ..).symm.trans this.2))

theorem eventually_unit {P : Polynomial A} (h : P.coeff 0 = 1) (c : Cˣ) {a : Multiplicative ℤ_[p]} (ne : a ≠ 1) :
    ∀ᶠ ξ in Disc.centre p C, IsUnit (P.eval (algebraMap C A (c * ξ a))) := by
  have l := Crys.Lead.apply (C := C) a
  have t : Tendsto (fun ξ : Disc p C => (c * ξ a : C)) (Disc.centre p C) (𝓝[≠] c) := tendsto_nhdsWithin_iff.2
    ⟨by simpa using (Tendsto.add_const 1 (l.lower one_pos)).const_mul c.1,
      (Tendsto.eventually_ne (b₂ := 0) l (by simpa)).mono fun ξ k e => k (by simp [show (ξ a : C) = 1 by simpa using e])⟩
  have : P.map (IsJet.r (C := C) (A := A)).toRingHom ≠ 0 := fun e => by simpa [h] using congrArg (·.coeff 0) e
  filter_upwards [(t.mono_right (nhdsNE_le_cofinite _)).eventually (Polynomial.finite_setOf_isRoot this).eventually_cofinite_notMem] with ξ k
  refine KuriharaTheta.isUnit_of_red (C := C) ?_
  rw [← AlgHom.coe_toRingHom, ← Polynomial.eval_map_apply]; simpa using k

end ArtinSoluble.L.Crys.Root.ArtinLeadingForms
