import Mathlib
import Gln.Functoriality.SmallRank.TraceFormula.UnitaryBaseChange.AscentDescent
import Gln.Functoriality.SmallRank.HeckeAlgebras.HeckePolynomials.HeckeSumIntegral
import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitaryGroups.HeckeData
import Gln.Functoriality.SmallRank.AutomorphicForms.ClozelConjugation.TwistedWeights
section
open Polynomial
open scoped IntermediateField
noncomputable section
namespace UnitaryBaseChange.ClozelConjugateForm
section lift
variable {R ι : Type} [Field R] [Algebra R ℂ] {v : ι → ℂ}
theorem lift_aut (hv : IsTranscendenceBasis R v) (f : MvPolynomial ι R ≃+* MvPolynomial ι R) :
    ∃ s : ℂ ≃+* ℂ, ∀ p, s (MvPolynomial.aeval v p) = MvPolynomial.aeval v (f p) := by
  letI := IsAlgClosed.isAlgClosure_of_transcendence_basis v hv
  let a := hv.1.aevalEquiv
  let e : Algebra.adjoin R (Set.range v) ≃+* Algebra.adjoin R (Set.range v) :=
    (a.symm.toRingEquiv.trans f).trans a.toRingEquiv
  refine ⟨IsAlgClosure.equivOfEquiv ℂ ℂ e, fun p => ?_⟩
  have h1 : MvPolynomial.aeval v p = algebraMap (Algebra.adjoin R (Set.range v)) ℂ (a p) := by
    simp [a]
  have h2 : e (a p) = a (f p) := by simp [e]
  rw [h1, IsAlgClosure.equivOfEquiv_algebraMap, h2]
  simp [a]
end lift
theorem move_trans {z : ℂ} (hz : Transcendental ℚ z) : ∃ s : ℂ ≃+* ℂ, s z ≠ z := by
  have ind : AlgebraicIndepOn ℚ id ({z} : Set ℂ) :=
    (algebraicIndependent_singleton_iff (⟨z, rfl⟩ : ({z} : Set ℂ))).2 hz
  obtain ⟨B, hB, tb⟩ := exists_isTranscendenceBasis_superset ind
  let b : B := ⟨z, hB rfl⟩
  let g (c : ℚ) : MvPolynomial B ℚ →ₐ[ℚ] MvPolynomial B ℚ :=
    MvPolynomial.aeval fun x => if x = b then MvPolynomial.X x + MvPolynomial.C c else MvPolynomial.X x
  have gx : ∀ c, g c (MvPolynomial.X b) = MvPolynomial.X b + MvPolynomial.C c := fun c => by simp [g]
  have gy : ∀ c x, x ≠ b → g c (MvPolynomial.X x) = MvPolynomial.X x := fun c x h => by simp [g, h]
  have gg : ∀ c, (g c).comp (g (-c)) = AlgHom.id ℚ _ := fun c => by
    ext x
    by_cases h : x = b
    · subst h; simp [gx, map_add]
    · simp [gy _ _ h]
  let f := AlgEquiv.ofAlgHom (g 1) (g (-1)) (by simpa using gg 1) (by simpa using gg (-1))
  obtain ⟨s, hs⟩ := lift_aut tb f.toRingEquiv
  refine ⟨s, fun e => ?_⟩
  have := hs (MvPolynomial.X b)
  have e2 : f.toRingEquiv (MvPolynomial.X b) = MvPolynomial.X b + MvPolynomial.C 1 := gx 1
  rw [e2] at this
  simp only [MvPolynomial.aeval_X, map_add, MvPolynomial.aeval_C, map_one] at this
  have c : s z = z + 1 := this
  rw [e] at c
  simpa using c
abbrev Qb : IntermediateField ℚ ℂ := algebraicClosure ℚ ℂ
theorem fixed_rat {z : ℂ} (h : ∀ s : ℂ ≃+* ℂ, s z = z) : ∃ q : ℚ, z = q := by
  have al : IsAlgebraic ℚ z := by
    by_contra c
    obtain ⟨s, hs⟩ := move_trans c
    exact hs (h s)
  have hy : z ∈ Qb := mem_algebraicClosure_iff'.2 al.isIntegral
  let y : Qb := ⟨z, hy⟩
  have : Algebra.IsAlgebraic ℚ Qb := algebraicClosure.isAlgebraic ℚ ℂ
  have : IsAlgClosure ℚ Qb := algebraicClosure.isAlgClosure ℚ ℂ
  have : Normal ℚ Qb := IsAlgClosure.normal ℚ Qb
  have : Algebra.IsSeparable ℚ Qb := Algebra.IsAlgebraic.isSeparable_of_perfectField
  have : IsGalois ℚ Qb := ⟨⟩
  by_cases fx : ∀ f : Qb ≃ₐ[ℚ] Qb, f y = y
  · obtain ⟨q, hq⟩ := IntermediateField.mem_bot.1 ((InfiniteGalois.mem_bot_iff_fixed y).2 fx)
    exact ⟨q, by simpa [y] using (congrArg Subtype.val hq).symm⟩
  · exfalso
    obtain ⟨σ, hσ⟩ := not_forall.1 fx
    obtain ⟨B, tb⟩ := exists_isTranscendenceBasis Qb ℂ
    obtain ⟨s, hs⟩ := lift_aut tb (MvPolynomial.mapEquiv B σ.toRingEquiv)
    have := hs (MvPolynomial.C y)
    simp only [MvPolynomial.aeval_C, MvPolynomial.mapEquiv_apply, MvPolynomial.map_C] at this
    have e1 : algebraMap Qb ℂ y = z := rfl
    rw [e1, h s] at this
    exact hσ (Subtype.ext this.symm)
theorem deg_le {y : ℂ} {O : Finset ℂ} (hy : y ∈ O) (hO : ∀ s : ℂ ≃+* ℂ, ∀ o ∈ O, s o ∈ O) :
    IsIntegral ℚ y ∧ (minpoly ℚ y).natDegree ≤ O.card := by
  let P : ℂ[X] := ∏ o ∈ O, (X - C o)
  have mP : P.Monic := monic_prod_of_monic _ _ fun o _ => monic_X_sub_C o
  have fixP : ∀ s : ℂ ≃+* ℂ, P.map (s : ℂ →+* ℂ) = P := fun s => by
    have inj : Set.InjOn s O := fun _ _ _ _ e => s.injective e
    have im : O.image s = O := Finset.eq_of_subset_of_card_le (Finset.image_subset_iff.2 (hO s))
      (by rw [Finset.card_image_of_injective _ s.injective])
    simp only [P, Polynomial.map_prod, Polynomial.map_sub, map_X, map_C]
    conv_rhs => rw [← im, Finset.prod_image inj]
    rfl
  have co : ∀ i, ∃ q : ℚ, P.coeff i = q := fun i => fixed_rat fun s => by
    have := congrArg (fun p => p.coeff i) (fixP s)
    simpa using this
  choose q hq using co
  let P₀ : ℚ[X] := ∑ i ∈ Finset.range (P.natDegree + 1), monomial i (q i)
  have e : P₀.map (algebraMap ℚ ℂ) = P := by
    ext i
    simp only [P₀, Polynomial.map_sum, map_monomial, finset_sum_coeff, coeff_monomial]
    by_cases h : i ≤ P.natDegree
    · rw [Finset.sum_ite_eq' (Finset.range _) i]
      simp [Nat.lt_succ_of_le h, hq]
    · rw [Finset.sum_ite_eq' (Finset.range _) i, if_neg (by simpa using h), coeff_eq_zero_of_natDegree_lt (not_le.1 h)]
  have m₀ : P₀.Monic := Polynomial.monic_of_injective (algebraMap ℚ ℂ).injective (e ▸ mP)
  have rt : aeval y P₀ = 0 := by
    have : eval y P = 0 := by
      simp only [P, eval_prod, eval_sub, eval_X, eval_C]
      exact Finset.prod_eq_zero hy (sub_self y)
    rw [← e, eval_map_algebraMap] at this
    exact this
  have it : IsIntegral ℚ y := ⟨P₀, m₀, by simpa [aeval_def] using rt⟩
  refine ⟨it, ?_⟩
  have d := minpoly.min ℚ y m₀ rt
  have d' : (minpoly ℚ y).natDegree ≤ P₀.natDegree :=
    natDegree_le_natDegree d
  have d2 : P₀.natDegree = P.natDegree := by rw [← e, natDegree_map]
  have d3 : P.natDegree = O.card := by
    simp [P, natDegree_prod_of_monic O (fun o => X - C o) (fun o _ => monic_X_sub_C o)]
  omega
end UnitaryBaseChange.ClozelConjugateForm
end
end
section
open scoped NumberField TensorProduct Matrix Topology Classical
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (V Ov cP Split LocalOddUnitary chosenPlaceAbove₂ uEig)
open AutomorphicComparison (Rp GLv)
open AutomorphicRepresentationsGL (Cusp)
open WeilDeligneTheory (Mat)
open DefiniteUnitaryGroup (IsHighestWeightRep IsConjugateRep)
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryBaseChange.ClozelConjugateForm
def DefiniteFrameExists : Prop := ∀ (E : CharactersWithLocalConditions.Fld) [NumberField E] [IsCMField E] (n : ℕ), UnitaryLift.Unr E → 1 ≤ n →
  ∃ (𝔅 : Type) (_ : Ring 𝔅) (_ : Algebra E 𝔅) (_ : StarRing 𝔅) (_ : StarModule E 𝔅) (_ : FiniteDimensional E 𝔅)
    (A : Arc (E := E) 𝔅 (2 * n + 1)) (Z : Fr E n 𝔅) (_ : MatFr A Z), ∀ i p, A.sg i p = 1
def HighestWeightUnique : Prop := ∀ (n d d' : ℕ) (a : Fin n → ℤ) (ξ : GL (Fin n) ℂ →* Mat d ℂ) (ξ' : GL (Fin n) ℂ →* Mat d' ℂ),
  IsHighestWeightRep a ξ → IsHighestWeightRep a ξ' → ∃ (T : Matrix (Fin d') (Fin d) ℂ) (T' : Matrix (Fin d) (Fin d') ℂ),
    T * T' = 1 ∧ T' * T = 1 ∧ ∀ g, T * ξ g = ξ' g * T
def ConjugateAlgebraicRep : Prop := ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (n : ℕ) (𝔅 : Type) [Ring 𝔅] [Algebra E 𝔅]
  [StarRing 𝔅] [StarModule E 𝔅] [FiniteDimensional E 𝔅] (A : Arc (E := E) 𝔅 (2 * n + 1)) (Z : Fr E n 𝔅) (_ : MatFr A Z)
  (l l' : AlgebraicWeight A) (s : ℂ ≃+* ℂ), (∀ i p, A.sg i p = 1) → (∀ τ, l'.a τ = l.a (s.symm.toRingHom.comp τ)) →
  ∃ (T : Matrix (∀ i, Fin (l'.d i)) (∀ i, Fin (l.d i)) ℂ) (T' : Matrix (∀ i, Fin (l.d i)) (∀ i, Fin (l'.d i)) ℂ),
    T * T' = 1 ∧ T' * T = 1 ∧ ∀ u : UnitarySubgroupOfUnits 𝔅, T * (l.ρ u).map s = l'.ρ u * T
def ExistsSupercuspidalForm : Prop := ∀ (E : CharactersWithLocalConditions.Fld) [NumberField E] [IsCMField E] (n : ℕ) (𝔅 : Type) [Ring 𝔅] [Algebra E 𝔅]
  [StarRing 𝔅] [StarModule E 𝔅] [FiniteDimensional E 𝔅] (A : Arc (E := E) 𝔅 (2 * n + 1)) (Z : Fr E n 𝔅) (_ : MatFr A Z)
  (l : AlgebraicWeight A) (M : Rp (FiniteAdelicUnitaryGroup₃ E 𝔅)) (i : M.Y →ₗ[ℂ] (FiniteAdelicUnitaryGroup₃ E 𝔅 → (∀ i, Fin (l.d i)) → ℂ)) (w : Pl E)
  (σ : Rp (GLv (Fin (2 * n + 1)) w)), UnitaryLift.Unr E → 1 ≤ n → (∀ i p, A.sg i p = 1) → IsAlgebraicAutomorphicSpace l M i → IsSmoothAdmissibleUnitarisable M → cP w ≠ w → AutomorphicRepresentationsGL.SC σ →
  ∃ N, IsIrreducibleSubrepresentation M N ∧ ScOn Z {w} M N
def IsIsomorphicSubrep {G : Type} [Group G] (M : Rp G) (N N' : Submodule ℂ M.Y) : Prop :=
  ∃ e : N ≃ₗ[ℂ] N', ∀ g (y y' : N), y'.1 = M.π g y.1 → (e y').1 = M.π g (e y).1
def FiniteIrreducibleClasses : Prop := ∀ (G : Type) [Group G] (M : Rp G) (U : Subgroup G), FiniteDimensional ℂ (fx M U) →
  ∃ X : Finset (Submodule ℂ M.Y), ∀ N, IsIrreducibleSubrepresentation M N → (∃ y ∈ N, y ≠ 0 ∧ y ∈ fx M U) → ∃ N' ∈ X, IsIsomorphicSubrep M N N'
def FiniteConjugatesNumberField : Prop := ∀ (X : Set ℂ) (T : Type) [Finite T] (c : (ℂ ≃+* ℂ) → T), (∀ s t, c s = c t → ∀ x ∈ X, s x = t x) →
  ∃ M : Subfield ℂ, FiniteDimensional ℚ M ∧ X ⊆ M
def ConjSelfDualWeight : Prop := ∀ (E : CharactersWithLocalConditions.Fld) [NumberField E] [IsCMField E] (N : ℕ) (Pi : Cusp E (Fin N)) (a : (E →+* ℂ) → Fin N → ℤ),
  IsConjugateSelfDual₂ Pi → Pi.Wt a → ∀ τ i, a (ComplexEmbedding.conjugate τ) i = -a τ i.rev
def SubquotientConjugation : Prop := ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (n : ℕ) (v : V E) (z : Fin n → ℂˣ)
  (σ σ' : Rp (LocalOddUnitary n v)) (s : ℂ ≃+* ℂ), IsConjugateRep s σ σ' → AutomorphicComparison.IsSubquotientRep (Submodule.span ℂ (UnitaryLift.unramifiedPrincipalSeriesInert v z)) σ →
  AutomorphicComparison.IsSubquotientRep (Submodule.span ℂ (UnitaryLift.unramifiedPrincipalSeriesInert v fun i => Units.map s.toRingHom.toMonoidHom (z i))) σ'
def HeckeSatakeConjugationOddGL : Prop := ∀ (F : Type) [Field F] [NumberField F] (w : Pl F) (N : ℕ) (ρ ρ' : Rp (GLv (Fin N) w)) (α β : Fin N → ℂ)
  (s : ℂ ≃+* ℂ), Odd N → IsConjugateRep s ρ ρ' → AutomorphicRepresentationsGL.HeckeM ρ α → AutomorphicRepresentationsGL.HeckeM ρ' β → SymplecticTransfer.Smooth ρ.π → SymplecticTransfer.Smooth ρ'.π →
  ∀ j, (AutomorphicRepresentationsGL.ms β).esymm j = s ((AutomorphicRepresentationsGL.ms α).esymm j)
end UnitaryBaseChange.ClozelConjugateForm
end
end
section
open scoped NumberField TensorProduct Matrix Topology Classical
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (V Ov cP Split LocalOddUnitary chosenPlaceAbove₂ uEig)
open AutomorphicComparison (Rp GLv)
open WeilDeligneTheory (Mat)
open DefiniteUnitaryGroup (IsConjugateRep)
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryBaseChange.ClozelConjugateForm
section ab
variable {H : Type} [Group H] {M M' : Rp H} {s : ℂ ≃+* ℂ} (b : M.Y ≃+ M'.Y) (b1 : ∀ (z : ℂ) y, b (z • y) = s z • b y)
def cjS (N : Submodule ℂ M.Y) : Submodule ℂ M'.Y where
  carrier := b '' N
  add_mem' := by
    rintro _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
    exact ⟨x + y, N.add_mem hx hy, map_add b x y⟩
  zero_mem' := ⟨0, N.zero_mem, map_zero b⟩
  smul_mem' := by
    rintro c _ ⟨x, hx, rfl⟩
    exact ⟨s.symm c • x, N.smul_mem _ hx, by rw [b1, s.apply_symm_apply]⟩
def cjP (N' : Submodule ℂ M'.Y) : Submodule ℂ M.Y where
  carrier := b ⁻¹' N'
  add_mem' := by
    intro x y hx hy
    simpa [map_add] using N'.add_mem hx hy
  zero_mem' := by simp
  smul_mem' := by
    intro c x hx
    simpa [b1] using N'.smul_mem (s c) hx
theorem mem_conjSubmodule₂ {N : Submodule ℂ M.Y} {y} : y ∈ cjS b b1 N ↔ b.symm y ∈ N := by
  constructor
  · rintro ⟨x, hx, rfl⟩; simpa using hx
  · exact fun h => ⟨_, h, by simp⟩
theorem b_mem {N : Submodule ℂ M.Y} {y} (h : y ∈ N) : b y ∈ cjS b b1 N := ⟨y, h, rfl⟩
variable (b2 : ∀ g y, b (M.π g y) = M'.π g (b y))
include b2 in
theorem irreducible_conjSubmodule {N : Submodule ℂ M.Y} (h : IsIrreducibleSubrepresentation M N) : IsIrreducibleSubrepresentation M' (cjS b b1 N) := by
  obtain ⟨h0, h1, h2⟩ := h
  refine ⟨fun e => h0 ?_, ?_, fun P hP st => ?_⟩
  · refine (Submodule.eq_bot_iff _).2 fun x hx => ?_
    have : b x ∈ cjS b b1 N := b_mem b b1 hx
    rw [e] at this
    simpa using this
  · rintro g _ ⟨x, hx, rfl⟩
    exact ⟨_, h1 g x hx, b2 g x⟩
  · rcases h2 (cjP b b1 P ⊓ N) inf_le_right (fun g y hy => ⟨by
        show b _ ∈ P
        rw [b2]; exact st g _ hy.1, h1 g y hy.2⟩) with e | e
    · left
      refine (Submodule.eq_bot_iff _).2 fun x hx => ?_
      have hN := hP hx
      have : b.symm x ∈ cjP b b1 P ⊓ N := ⟨by show b _ ∈ P; simpa using hx, (mem_conjSubmodule₂ b b1).1 hN⟩
      rw [e] at this
      simpa using congrArg b ((Submodule.mem_bot ℂ).1 this)
    · right
      refine le_antisymm hP ?_
      rintro _ ⟨x, hx, rfl⟩
      rw [← e] at hx
      exact hx.1
variable {T : Type} [TopologicalSpace T] [Group T]
theorem smooth_aut [TopologicalSpace H] {σ σ' : Rp H} (h : IsConjugateRep s σ σ') (a : SymplecticTransfer.Smooth σ.π) : SymplecticTransfer.Smooth σ'.π := fun y => by
  obtain ⟨e, -, e2⟩ := h
  obtain ⟨y, rfl⟩ := e.surjective y
  have : {h | σ'.π h (e y) = e y} = {h | σ.π h y = y} := Set.ext fun g => by
    simp only [Set.mem_ofPred_eq, ← e2]
    exact e.injective.eq_iff
  rw [this]; exact a y
theorem irred_aut [TopologicalSpace H] {σ σ' : Rp H} (h : IsConjugateRep s σ σ') (a : SymplecticTransfer.Irred σ.π) : SymplecticTransfer.Irred σ'.π := by
  obtain ⟨e, e1, e2⟩ := h
  obtain ⟨nt, a⟩ := a
  refine ⟨e.symm.toEquiv.nontrivial, fun W hW => ?_⟩
  let W0 : Submodule ℂ σ.Y := @cjP H _ σ σ' s e e1 W
  rcases a W0 fun g y hy => (show e _ ∈ W by rw [e2]; exact hW g _ hy) with c | c
  · left
    refine (Submodule.eq_bot_iff _).2 fun x hx => ?_
    have : e.symm x ∈ W0 := show e _ ∈ W by simpa using hx
    rw [c] at this
    simpa using congrArg e ((Submodule.mem_bot ℂ).1 this)
  · right
    refine eq_top_iff.2 fun x _ => ?_
    have : e.symm x ∈ W0 := c ▸ Submodule.mem_top
    simpa [W0, cjP] using this
theorem admis_aut [TopologicalSpace H] {σ σ' : Rp H} (h : IsConjugateRep s σ σ') (a : SymplecticTransfer.Admis σ.π) : SymplecticTransfer.Admis σ'.π := by
  refine ⟨smooth_aut h a.1, fun J hJ => ?_⟩
  obtain ⟨e, e1, e2⟩ := h
  obtain ⟨W, wf, wh⟩ := a.2 J hJ
  let W' : Submodule ℂ σ'.Y := @cjS H _ σ σ' s e e1 W
  refine ⟨W', ?_, fun y hy => ?_⟩
  · obtain ⟨B, hB⟩ := (Submodule.fg_iff_finiteDimensional W).2 wf
    refine (Submodule.fg_iff_finiteDimensional W').1 ⟨B.image e, ?_⟩
    refine le_antisymm (Submodule.span_le.2 ?_) ?_
    · intro x hx
      obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hx)
      exact ⟨c, hB ▸ Submodule.subset_span hc, rfl⟩
    · rintro _ ⟨x, hx, rfl⟩
      rw [SetLike.mem_coe, ← hB] at hx
      induction hx using Submodule.span_induction with
      | mem z hz => exact Submodule.subset_span (Finset.mem_coe.2 (Finset.mem_image_of_mem _ hz))
      | zero => simp
      | add a b _ _ ha hb => rw [map_add]; exact add_mem ha hb
      | smul a b _ hb => rw [e1]; exact Submodule.smul_mem _ _ hb
  · obtain ⟨y, rfl⟩ := e.surjective y
    exact ⟨y, wh y fun j hj => e.injective (by rw [e2, hy j hj]), rfl⟩
def jS {σ σ' : Rp T} {e : σ.Y ≃+ σ'.Y} (e1 : ∀ (z : ℂ) y, e (z • y) = s z • e y) (j : σ.Y →ₗ[ℂ] M.Y) : σ'.Y →ₗ[ℂ] M'.Y where
  toFun y := b (j (e.symm y))
  map_add' := by simp
  map_smul' c y := by
    have : e.symm (c • y) = s.symm c • e.symm y := e.injective (by simp [e1])
    simp [this, b1]
theorem jS_apply_equiv {σ σ' : Rp T} {e : σ.Y ≃+ σ'.Y} (e1 : ∀ (z : ℂ) y, e (z • y) = s z • e y) (j : σ.Y →ₗ[ℂ] M.Y) (y) :
    jS b b1 e1 j (e y) = b (j y) := by simp [jS]
theorem conjLinearMap_ne_zero {σ σ' : Rp T} {e : σ.Y ≃+ σ'.Y} (e1 : ∀ (z : ℂ) y, e (z • y) = s z • e y) {j : σ.Y →ₗ[ℂ] M.Y} (h : j ≠ 0) :
    jS b b1 e1 j ≠ 0 := fun c => h (LinearMap.ext fun y => b.injective (by
  rw [← jS_apply_equiv b b1 e1 j y, c]; simp))
end ab
section iso
variable {H : Type} [Group H] {M : Rp H} {N N' : Submodule ℂ M.Y}
theorem IsIsomorphicSubrep.symm (hN : ∀ g, ∀ y ∈ N, M.π g y ∈ N) (h : IsIsomorphicSubrep M N N') : IsIsomorphicSubrep M N' N := by
  obtain ⟨e, he⟩ := h
  refine ⟨e.symm, fun g y y' c => ?_⟩
  let z : N := ⟨M.π g (e.symm y).1, hN g _ (e.symm y).2⟩
  have : e z = y' := Subtype.ext (by rw [he g (e.symm y) z rfl, c]; simp)
  rw [← this]; simp [z]
def transportedLinearMap (e : N ≃ₗ[ℂ] N') {Y : Type} [AddCommGroup Y] [Module ℂ Y] (j : Y →ₗ[ℂ] M.Y) (h : ∀ y, j y ∈ N) : Y →ₗ[ℂ] M.Y :=
  N'.subtype ∘ₗ e.toLinearMap ∘ₗ j.codRestrict N h
theorem transportedMap_ne_zero (e : N ≃ₗ[ℂ] N') {Y : Type} [AddCommGroup Y] [Module ℂ Y] {j : Y →ₗ[ℂ] M.Y} (h : ∀ y, j y ∈ N) (j0 : j ≠ 0) :
    transportedLinearMap e j h ≠ 0 := fun c => j0 (LinearMap.ext fun y => by
  have : e (j.codRestrict N h y) = 0 := Subtype.ext (by simpa [transportedLinearMap] using LinearMap.congr_fun c y)
  simpa using congrArg Subtype.val (e.map_eq_zero_iff.1 this))
end iso
section loc
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
  {𝔅 : Type} [Ring 𝔅] [Algebra E 𝔅] [StarRing 𝔅] [StarModule E 𝔅] [FiniteDimensional E 𝔅] (Z : Fr E n 𝔅)
  {M M' : Rp (FiniteAdelicUnitaryGroup₃ E 𝔅)} {s : ℂ ≃+* ℂ} (b : M.Y ≃+ M'.Y) (b1 : ∀ (z : ℂ) y, b (z • y) = s z • b y)
  (b2 : ∀ g y, b (M.π g y) = M'.π g (b y))
include b2
theorem locG_conjSubmodule {N : Submodule ℂ M.Y} {w : Pl E} {ρ ρ' : Rp (LocalisedAlgebra 𝔅 w)ˣ} (h : IsConjugateRep s ρ ρ') (a : IsSplitLocalComponent₂ M N w ρ) :
    IsSplitLocalComponent₂ M' (cjS b b1 N) w ρ' := by
  obtain ⟨sm, ir, j, j0, jN, jh⟩ := a
  refine ⟨smooth_aut h sm, irred_aut h ir, ?_⟩
  obtain ⟨e, e1, e2⟩ := id h
  refine ⟨jS b b1 e1 j, conjLinearMap_ne_zero b b1 e1 j0, fun y => ?_, fun g hg y => ?_⟩
  · exact b_mem b b1 (jN _)
  · obtain ⟨y, rfl⟩ := e.surjective y
    rw [← e2, jS_apply_equiv, jS_apply_equiv, jh g hg, b2]
theorem locI_conjSubmodule {N : Submodule ℂ M.Y} {v : V E} {hv : ¬ Split v} {σ σ' : Rp (LocalOddUnitary n v)} (h : IsConjugateRep s σ σ') (a : IsInertLocalComponent Z M N hv σ) :
    IsInertLocalComponent Z M' (cjS b b1 N) hv σ' := by
  obtain ⟨sm, ir, j, j0, jN, jh⟩ := a
  refine ⟨smooth_aut h sm, irred_aut h ir, ?_⟩
  obtain ⟨e, e1, e2⟩ := id h
  refine ⟨jS b b1 e1 j, conjLinearMap_ne_zero b b1 e1 j0, fun y => ?_, fun g t hg ht y => ?_⟩
  · exact b_mem b b1 (jN _)
  · obtain ⟨y, rfl⟩ := e.surjective y
    rw [← e2, jS_apply_equiv, jS_apply_equiv, jh g t hg ht, b2]
omit b2
variable {N N' : Submodule ℂ M.Y}
theorem locG_of_isIsomorphicSubrep {w : Pl E} {ρ : Rp (LocalisedAlgebra 𝔅 w)ˣ} (h : IsIsomorphicSubrep M N N') (a : IsSplitLocalComponent₂ M N w ρ) : IsSplitLocalComponent₂ M N' w ρ := by
  obtain ⟨sm, ir, j, j0, jN, jh⟩ := a
  obtain ⟨e, he⟩ := h
  refine ⟨sm, ir, transportedLinearMap e j jN, transportedMap_ne_zero e jN j0, fun y => (e _).2, fun g hg y => ?_⟩
  exact he g (j.codRestrict N jN y) (j.codRestrict N jN _) (jh g hg y)
theorem locI_of_isIsomorphicSubrep {v : V E} {hv : ¬ Split v} {σ : Rp (LocalOddUnitary n v)} (h : IsIsomorphicSubrep M N N') (a : IsInertLocalComponent Z M N hv σ) : IsInertLocalComponent Z M N' hv σ := by
  obtain ⟨sm, ir, j, j0, jN, jh⟩ := a
  obtain ⟨e, he⟩ := h
  refine ⟨sm, ir, transportedLinearMap e j jN, transportedMap_ne_zero e jN j0, fun y => (e _).2, fun g t hg ht y => ?_⟩
  exact he g (j.codRestrict N jN y) (j.codRestrict N jN _) (jh g t hg ht y)
end loc
section forms
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
  {𝔅 : Type} [Ring 𝔅] [Algebra E 𝔅] [StarRing 𝔅] [StarModule E 𝔅] [FiniteDimensional E 𝔅]
  {A : Arc (E := E) 𝔅 (2 * n + 1)} {l l' : AlgebraicWeight A}
def Φ {κ κ' : Type} [Fintype κ] (s : ℂ ≃+* ℂ) (T : Matrix κ' κ ℂ) {X : Type} (F : X → κ → ℂ) : X → κ' → ℂ :=
  fun g => T *ᵥ (fun k => s (F g k))
theorem mv_map {κ κ' : Type} [Fintype κ] (s : ℂ ≃+* ℂ) (R : Matrix κ' κ ℂ) (f : κ → ℂ) :
    (fun k => s ((R *ᵥ f) k)) = R.map s *ᵥ fun k => s (f k) :=
  funext fun k => by simp [Matrix.mulVec, dotProduct, map_sum, map_mul]
theorem phi_mem {M M' : Rp (FiniteAdelicUnitaryGroup₃ E 𝔅)} {i : M.Y →ₗ[ℂ] (FiniteAdelicUnitaryGroup₃ E 𝔅 → (∀ i, Fin (l.d i)) → ℂ)}
    {i' : M'.Y →ₗ[ℂ] (FiniteAdelicUnitaryGroup₃ E 𝔅 → (∀ i, Fin (l'.d i)) → ℂ)} (hi : IsAlgebraicAutomorphicSpace l M i) (hi' : IsAlgebraicAutomorphicSpace l' M' i') (s : ℂ ≃+* ℂ)
    {T : Matrix (∀ i, Fin (l'.d i)) (∀ i, Fin (l.d i)) ℂ} (hT : ∀ u : UnitarySubgroupOfUnits 𝔅, T * (l.ρ u).map s = l'.ρ u * T)
    (y : M.Y) : ∃ y', i' y' = Φ s T (i y) := by
  obtain ⟨a, U, hU, c⟩ := (hi.2.1 (i y)).1 ⟨y, rfl⟩
  refine (hi'.2.1 _).2 ⟨fun γ g => ?_, U, hU, fun u hu g => ?_⟩
  · show T *ᵥ (fun k => s (i y (rationalUnitaryInclusion γ * g) k)) = l'.ρ γ *ᵥ (T *ᵥ fun k => s (i y g k))
    rw [a, mv_map, Matrix.mulVec_mulVec, hT, ← Matrix.mulVec_mulVec]
  · simp only [Φ, c u hu g]
theorem map_mulM (t : ℂ ≃+* ℂ) {a b c : Type} [Fintype b] (P : Matrix a b ℂ) (Q : Matrix b c ℂ) :
    (P * Q).map t = P.map t * Q.map t := by
  ext x y; simp [Matrix.mul_apply, map_sum, map_mul]
theorem matrix_one_map_ringEquiv (t : ℂ ≃+* ℂ) {a : Type} [DecidableEq a] : (1 : Matrix a a ℂ).map t = 1 := by
  ext x y; simp [Matrix.one_apply, apply_ite t]
theorem isConjugateRep_of_intertwiner {M M' : Rp (FiniteAdelicUnitaryGroup₃ E 𝔅)} {i : M.Y →ₗ[ℂ] (FiniteAdelicUnitaryGroup₃ E 𝔅 → (∀ i, Fin (l.d i)) → ℂ)}
    {i' : M'.Y →ₗ[ℂ] (FiniteAdelicUnitaryGroup₃ E 𝔅 → (∀ i, Fin (l'.d i)) → ℂ)} (hi : IsAlgebraicAutomorphicSpace l M i) (hi' : IsAlgebraicAutomorphicSpace l' M' i') (s : ℂ ≃+* ℂ)
    {T : Matrix (∀ i, Fin (l'.d i)) (∀ i, Fin (l.d i)) ℂ} {T' : Matrix (∀ i, Fin (l.d i)) (∀ i, Fin (l'.d i)) ℂ}
    (h1 : T * T' = 1) (h2 : T' * T = 1) (hT : ∀ u : UnitarySubgroupOfUnits 𝔅, T * (l.ρ u).map s = l'.ρ u * T) : IsConjugateRep s M M' := by
  let S := T'.map s.symm
  have ss : ∀ {a b : Type} (P : Matrix a b ℂ), (P.map s).map s.symm = P := fun P => by ext x y; simp
  have ss' : ∀ {a b : Type} (P : Matrix a b ℂ), (P.map s.symm).map s = P := fun P => by ext x y; simp
  have hS : ∀ u : UnitarySubgroupOfUnits 𝔅, S * (l'.ρ u).map s.symm = l.ρ u * S := fun u => by
    have e : T' * l'.ρ u = (l.ρ u).map s * T' := by
      calc T' * l'.ρ u = T' * (l'.ρ u * T) * T' := by
            rw [Matrix.mul_assoc T', Matrix.mul_assoc (l'.ρ u), h1, Matrix.mul_one]
        _ = T' * (T * (l.ρ u).map s) * T' := by rw [hT]
        _ = _ := by rw [← Matrix.mul_assoc, h2, Matrix.one_mul]
    have := congrArg (Matrix.map · s.symm) e
    simp only [map_mulM, ss] at this
    exact this
  choose f hf using phi_mem hi hi' s hT
  choose g hg using phi_mem hi' hi s.symm hS
  have back : ∀ y, g (f y) = y := fun y => hi.1 (by
    rw [hg, hf]
    funext x
    show S *ᵥ (fun k => s.symm ((T *ᵥ fun k => s (i y x k)) k)) = i y x
    have e : S * T.map s.symm = 1 := by
      have := congrArg (Matrix.map · s.symm) h2
      simp only [map_mulM, matrix_one_map_ringEquiv] at this
      exact this
    rw [mv_map, Matrix.mulVec_mulVec, e, Matrix.one_mulVec]
    funext k; simp)
  have fwd : ∀ y, f (g y) = y := fun y => hi'.1 (by
    rw [hf, hg]
    funext x
    show T *ᵥ (fun k => s ((S *ᵥ fun k => s.symm (i' y x k)) k)) = i' y x
    rw [mv_map, Matrix.mulVec_mulVec, ss', h1, Matrix.one_mulVec]
    funext k; simp)
  refine ⟨⟨⟨f, g, back, fwd⟩, fun x y => hi'.1 ?_⟩, fun z y => hi'.1 ?_, fun x y => hi'.1 ?_⟩
  · show i' (f (x + y)) = i' (f x + f y)
    rw [hf, map_add, map_add, hf, hf]
    funext p
    show T *ᵥ _ = T *ᵥ _ + T *ᵥ _
    rw [← Matrix.mulVec_add]
    congr 1; funext k; simp
  · show i' (f (z • y)) = i' (s z • f y)
    rw [hf, map_smul, map_smul, hf]
    funext p
    show T *ᵥ _ = s z • (T *ᵥ _)
    rw [← Matrix.mulVec_smul]
    congr 1; funext k; simp
  · show i' (f (M.π x y)) = i' (M'.π x (f y))
    funext p
    rw [hf, hi'.2.2, hf]
    show T *ᵥ _ = T *ᵥ _
    congr 1; funext k
    rw [hi.2.2]
end forms
end UnitaryBaseChange.ClozelConjugateForm
end
end
section
open scoped Classical
open AutomorphicComparison (Rp)
noncomputable section
namespace UnitaryBaseChange.ClozelConjugateForm
section
variable {G : Type} [Group G] {M : Rp G}
def IsStableSubmodule₁₃ (M : Rp G) (A : Submodule ℂ M.Y) : Prop := ∀ g, ∀ y ∈ A, M.π g y ∈ A
theorem IsStableSubmodule₁₃.sup {A B : Submodule ℂ M.Y} (a : IsStableSubmodule₁₃ M A) (b : IsStableSubmodule₁₃ M B) : IsStableSubmodule₁₃ M (A ⊔ B) := fun g y hy => by
  obtain ⟨x, hx, z, hz, rfl⟩ := Submodule.mem_sup.1 hy
  rw [map_add]
  exact Submodule.add_mem_sup (a g x hx) (b g z hz)
theorem IsStableSubmodule₁₃.inf {A B : Submodule ℂ M.Y} (a : IsStableSubmodule₁₃ M A) (b : IsStableSubmodule₁₃ M B) : IsStableSubmodule₁₃ M (A ⊓ B) := fun g y hy => ⟨a g y hy.1, b g y hy.2⟩
theorem IsStableSubmodule₁₃.stable_finset_sup₂ (Y : Finset (Submodule ℂ M.Y)) (h : ∀ N ∈ Y, IsStableSubmodule₁₃ M N) : IsStableSubmodule₁₃ M (Y.sup id) := by
  induction Y using Finset.induction_on with
  | empty =>
    intro g y hy
    obtain rfl : y = 0 := by simpa using hy
    simp
  | insert a s _ ih =>
    rw [Finset.sup_insert]
    exact IsStableSubmodule₁₃.sup (h a (Finset.mem_insert_self _ _)) (ih fun N hN => h N (Finset.mem_insert_of_mem hN))
theorem IsIsomorphicSubrep.refl (N : Submodule ℂ M.Y) : IsIsomorphicSubrep M N N := ⟨LinearEquiv.refl _ _, fun g y y' e => e⟩
theorem irr_le {N W : Submodule ℂ M.Y} (i : IsIrreducibleSubrepresentation M N) (s : IsStableSubmodule₁₃ M W) (h : ¬ N ≤ W) : N ⊓ W = ⊥ := by
  rcases i.2.2 (N ⊓ W) inf_le_left (IsStableSubmodule₁₃.inf i.2.1 s) with e | e
  · exact e
  · exact absurd (inf_eq_left.1 e) h
theorem iso_of_le {N₀ N₁ W : Submodule ℂ M.Y} (i₀ : IsIrreducibleSubrepresentation M N₀) (i₁ : IsIrreducibleSubrepresentation M N₁) (sW : IsStableSubmodule₁₃ M W) (h : N₀ ≤ N₁ ⊔ W) (hW : ¬ N₀ ≤ W) :
    IsIsomorphicSubrep M N₀ N₁ := by
  have n₁ : ¬ N₁ ≤ W := fun c => hW (h.trans (sup_le c le_rfl))
  have d₀ := irr_le i₀ sW hW
  have d₁ := irr_le i₁ sW n₁
  have l₁ : N₁ ≤ N₀ ⊔ W := by
    rcases i₁.2.2 (N₁ ⊓ (N₀ ⊔ W)) inf_le_left (IsStableSubmodule₁₃.inf i₁.2.1 (IsStableSubmodule₁₃.sup i₀.2.1 sW)) with e | e
    · exfalso
      obtain ⟨y, hy, y0⟩ := (Submodule.ne_bot_iff _).1 i₀.1
      obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 (h hy)
      have : a ∈ N₁ ⊓ (N₀ ⊔ W) := ⟨ha, by
        have : a = (a + b) - b := by abel
        rw [this]
        exact sub_mem (Submodule.mem_sup_left hy) (Submodule.mem_sup_right hb)⟩
      rw [e] at this
      have a0 : a = 0 := (Submodule.mem_bot ℂ).1 this
      subst a0
      rw [zero_add] at hy
      have : b ∈ N₀ ⊓ W := ⟨hy, hb⟩
      rw [d₀] at this
      exact y0 (by simpa using (Submodule.mem_bot ℂ).1 this)
    · exact inf_eq_left.1 e
  let q := W.mkQ
  let f₀ := q ∘ₗ N₀.subtype
  let f₁ := q ∘ₗ N₁.subtype
  have inj : ∀ {N : Submodule ℂ M.Y}, N ⊓ W = ⊥ → Function.Injective (q ∘ₗ N.subtype) := fun {N} d => by
    refine (injective_iff_map_eq_zero _).2 fun y hy => ?_
    have : y.1 ∈ N ⊓ W := ⟨y.2, by simpa [q] using hy⟩
    rw [d] at this
    exact Subtype.ext ((Submodule.mem_bot ℂ).1 this)
  have rng : LinearMap.range f₀ = LinearMap.range f₁ := by
    have e : ∀ {A B : Submodule ℂ M.Y}, A ≤ B ⊔ W → LinearMap.range (q ∘ₗ A.subtype) ≤ LinearMap.range (q ∘ₗ B.subtype) := fun {A B} hAB => by
      rintro _ ⟨y, rfl⟩
      obtain ⟨a, ha, b, hb, e⟩ := Submodule.mem_sup.1 (hAB y.2)
      refine ⟨⟨a, ha⟩, ?_⟩
      show q a = q y.1
      have qb : q b = 0 := (Submodule.Quotient.mk_eq_zero W).2 hb
      rw [← e, map_add, qb, add_zero]
    exact le_antisymm (e h) (e l₁)
  let E := (LinearEquiv.ofInjective f₀ (inj d₀)).trans ((LinearEquiv.ofEq _ _ rng).trans (LinearEquiv.ofInjective f₁ (inj d₁)).symm)
  have hE : ∀ y, f₁ (E y) = f₀ y := fun y => by
    have := (LinearEquiv.ofInjective f₁ (inj d₁)).apply_symm_apply ⟨f₀ y, rng ▸ ⟨y, rfl⟩⟩
    exact congrArg Subtype.val this
  have dW : ∀ y : N₀, (E y).1 - y.1 ∈ W := fun y => by
    have := hE y
    exact (Submodule.Quotient.eq W).1 this
  refine ⟨E, fun g y y' e => ?_⟩
  have c1 : (E y').1 - M.π g (E y).1 ∈ N₁ := sub_mem (E y').2 (i₁.2.1 g _ (E y).2)
  have c2 : (E y').1 - M.π g (E y).1 ∈ W := by
    have : (E y').1 - M.π g (E y).1 = ((E y').1 - y'.1) - M.π g ((E y).1 - y.1) := by
      rw [map_sub, e]; abel
    rw [this]
    exact sub_mem (dW _) (sW g _ (dW _))
  have : (E y').1 - M.π g (E y).1 ∈ N₁ ⊓ W := ⟨c1, c2⟩
  rw [d₁] at this
  exact sub_eq_zero.1 ((Submodule.mem_bot ℂ).1 this)
theorem exists_iso_of_irreducible_le_finset_sup {N₀ : Submodule ℂ M.Y} (i₀ : IsIrreducibleSubrepresentation M N₀) (Y : Finset (Submodule ℂ M.Y)) (h : ∀ N ∈ Y, IsIrreducibleSubrepresentation M N)
    (l : N₀ ≤ Y.sup id) : ∃ N ∈ Y, IsIsomorphicSubrep M N₀ N := by
  induction Y using Finset.induction_on with
  | empty => exact absurd (le_bot_iff.1 (by simpa using l)) i₀.1
  | insert a s _ ih =>
    rw [Finset.sup_insert] at l
    have hs := fun N hN => h N (Finset.mem_insert_of_mem hN)
    by_cases c : N₀ ≤ s.sup id
    · obtain ⟨N, hN, e⟩ := ih hs c
      exact ⟨N, Finset.mem_insert_of_mem hN, e⟩
    · exact ⟨a, Finset.mem_insert_self _ _, iso_of_le i₀ (h a (Finset.mem_insert_self _ _))
        (IsStableSubmodule₁₃.stable_finset_sup₂ s fun N hN => (hs N hN).2.1) l c⟩
theorem indep (f : Submodule ℂ M.Y → M.Y) (Y : Finset (Submodule ℂ M.Y)) (h : ∀ N ∈ Y, IsIrreducibleSubrepresentation M N ∧ f N ∈ N ∧ f N ≠ 0)
    (p : ∀ A ∈ Y, ∀ B ∈ Y, A ≠ B → ¬ IsIsomorphicSubrep M A B) : LinearIndepOn ℂ f (Y : Set (Submodule ℂ M.Y)) := by
  induction Y using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hs := fun N hN => h N (Finset.mem_insert_of_mem hN)
    have h₁ := h a (Finset.mem_insert_self _ _)
    rw [Finset.coe_insert, linearIndepOn_insert (by simpa using ha)]
    refine ⟨ih hs fun A hA B hB => p A (Finset.mem_insert_of_mem hA) B (Finset.mem_insert_of_mem hB), fun c => ?_⟩
    have sp : Submodule.span ℂ (f '' (s : Set (Submodule ℂ M.Y))) ≤ s.sup id := Submodule.span_le.2 (by
      rintro _ ⟨N, hN, rfl⟩
      exact (Finset.le_sup (f := id) hN) (hs N hN).2.1)
    have st := IsStableSubmodule₁₃.stable_finset_sup₂ s fun N hN => (hs N hN).1.2.1
    have le : a ≤ s.sup id := by
      by_contra n
      have := irr_le h₁.1 st n
      have m : f a ∈ a ⊓ s.sup id := ⟨h₁.2.1, sp c⟩
      rw [this] at m
      exact h₁.2.2 ((Submodule.mem_bot ℂ).1 m)
    obtain ⟨N, hN, e⟩ := exists_iso_of_irreducible_le_finset_sup h₁.1 s (fun N hN => (hs N hN).1) le
    exact p a (Finset.mem_insert_self _ _) N (Finset.mem_insert_of_mem hN) (fun q => ha (q ▸ hN)) e
end
theorem fincl : FiniteIrreducibleClasses := by
  intro G _ M U fd
  let S : Set (Submodule ℂ M.Y) := {N | IsIrreducibleSubrepresentation M N ∧ ∃ y ∈ N, y ≠ 0 ∧ y ∈ fx M U}
  let f : Submodule ℂ M.Y → M.Y := fun N => Classical.epsilon fun y => y ∈ N ∧ y ≠ 0 ∧ y ∈ fx M U
  have hf : ∀ N ∈ S, f N ∈ N ∧ f N ≠ 0 ∧ f N ∈ fx M U := fun N hN =>
    Classical.epsilon_spec (p := fun y => y ∈ N ∧ y ≠ 0 ∧ y ∈ fx M U) (by simpa using hN.2)
  let Pw : Finset (Submodule ℂ M.Y) → Prop := fun Y => (∀ N ∈ Y, N ∈ S) ∧ ∀ A ∈ Y, ∀ B ∈ Y, A ≠ B → ¬ IsIsomorphicSubrep M A B
  have bd : ∀ Y, Pw Y → Y.card ≤ Module.finrank ℂ (fx M U) := fun Y hY => by
    have li := indep f Y (fun N hN => ⟨(hY.1 N hN).1, (hf N (hY.1 N hN)).1, (hf N (hY.1 N hN)).2.1⟩) hY.2
    let v : Y → fx M U := fun N => ⟨f N.1, (hf N.1 (hY.1 N.1 N.2)).2.2⟩
    have lv : LinearIndependent ℂ v := LinearIndependent.of_comp (fx M U).subtype li
    simpa using lv.fintype_card_le_finrank
  let D : Set ℕ := {k | ∃ Y, Pw Y ∧ Y.card = k}
  have dn : D.Nonempty := ⟨0, ∅, ⟨by simp, by simp⟩, rfl⟩
  have db : BddAbove D := ⟨_, by rintro _ ⟨Y, hY, rfl⟩; exact bd Y hY⟩
  obtain ⟨Y, hY, e⟩ := Nat.sSup_mem dn db
  refine ⟨Y, fun N iN hy => ?_⟩
  by_contra no
  push_neg at no
  have nm : N ∉ Y := fun c => no N c (IsIsomorphicSubrep.refl N)
  have : (insert N Y).card ∈ D := ⟨insert N Y, ⟨fun A hA => ?_, fun A hA B hB ne c => ?_⟩, rfl⟩
  · have := le_csSup db this
    rw [← e, Finset.card_insert_of_notMem nm] at this
    omega
  · rcases Finset.mem_insert.1 hA with rfl | h
    · exact ⟨iN, hy⟩
    · exact hY.1 A h
  · rcases Finset.mem_insert.1 hA with rfl | h
    · rcases Finset.mem_insert.1 hB with rfl | h'
      · exact ne rfl
      · exact no B h' c
    · rcases Finset.mem_insert.1 hB with rfl | h'
      · exact no A h (IsIsomorphicSubrep.symm (hY.1 A h).1.2.1 c)
      · exact hY.2 A h B h' ne c
end UnitaryBaseChange.ClozelConjugateForm
end
end
section
open scoped NumberField Matrix Topology Classical
open UnitaryLift (V LocalOddUnitary)
open AutomorphicComparison (Rp)
open DefiniteUnitaryGroup (IsConjugateRep)
noncomputable section
namespace UnitaryBaseChange.ClozelConjugateForm
section gen
variable {H : Type} [Group H] {s : ℂ ≃+* ℂ}
def cjF (s : ℂ ≃+* ℂ) (A : Submodule ℂ (H → ℂ)) : Submodule ℂ (H → ℂ) where
  carrier := (fun f => s ∘ f) '' A
  add_mem' := by
    rintro _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
    exact ⟨x + y, A.add_mem hx hy, by ext g; simp⟩
  zero_mem' := ⟨0, A.zero_mem, by ext g; simp⟩
  smul_mem' := by
    rintro c _ ⟨x, hx, rfl⟩
    exact ⟨s.symm c • x, A.smul_mem _ hx, by ext g; simp⟩
theorem subQ_of_isConjugateRep [TopologicalSpace H] {P P' : Submodule ℂ (H → ℂ)} {σ σ' : Rp H} (h : IsConjugateRep s σ σ') (hP : ∀ f ∈ P, s ∘ f ∈ P')
    (q : AutomorphicComparison.IsSubquotientRep P σ) : AutomorphicComparison.IsSubquotientRep P' σ' := by
  obtain ⟨A, hA, rA, T, hT, eT⟩ := q
  obtain ⟨e, e1, e2⟩ := h
  let T' : (H → ℂ) →ₗ[ℂ] σ'.Y :=
    { toFun := fun f => e (T (s.symm ∘ f))
      map_add' := fun x y => by
        have : s.symm ∘ (x + y) = s.symm ∘ x + s.symm ∘ y := by ext g; simp
        rw [this, map_add, map_add]
      map_smul' := fun c x => by
        have : s.symm ∘ (c • x) = s.symm c • (s.symm ∘ x) := by ext g; simp
        rw [this, map_smul, e1]; simp }
  have back : ∀ f : H → ℂ, s.symm ∘ (s ∘ f) = f := fun f => by ext g; simp
  refine ⟨cjF s A, ?_, ?_, T', eq_top_iff.2 fun y _ => ?_, ?_⟩
  · rintro _ ⟨f, hf, rfl⟩
    exact hP f (hA hf)
  · rintro g _ ⟨f, hf, rfl⟩
    exact ⟨SymplecticTransfer.rt g f, rA g f hf, rfl⟩
  · obtain ⟨x, rfl⟩ := e.surjective y
    obtain ⟨f, hf, rfl⟩ : x ∈ A.map T := hT ▸ Submodule.mem_top
    exact ⟨s ∘ f, ⟨f, hf, rfl⟩, by show e (T (s.symm ∘ (s ∘ f))) = _; rw [back]⟩
  · rintro g _ ⟨f, hf, rfl⟩
    have c : SymplecticTransfer.rt g (s ∘ f) = s ∘ SymplecticTransfer.rt g f := rfl
    show e (T (s.symm ∘ SymplecticTransfer.rt g (s ∘ f))) = σ'.π g (e (T (s.symm ∘ (s ∘ f))))
    rw [c, back, back, eT g f hf, e2]
end gen
theorem sqc : SubquotientConjugation := by
  intro E _ _ _ n v z σ σ' s h q
  refine subQ_of_isConjugateRep h (fun f hf => ?_) q
  induction hf using Submodule.span_induction with
  | mem f hf =>
    refine Submodule.subset_span ⟨?_, fun u hu μ k hk dk g => ?_⟩
    · have : {h | SymplecticTransfer.rt h (s ∘ f) = s ∘ f} = {h | SymplecticTransfer.rt h f = f} := Set.ext fun x => by
        constructor
        · intro e
          funext g
          exact s.injective (congrFun e g)
        · intro e
          show s ∘ SymplecticTransfer.rt x f = _
          rw [show SymplecticTransfer.rt x f = f from e]
      show IsOpen {h | SymplecticTransfer.rt h (s ∘ f) = s ∘ f}
      rw [this]; exact hf.1
    · show s (f _) = _ * _ * s (f g)
      rw [hf.2 u hu μ k hk dk g, map_mul, map_mul, map_prod]
      congr 2
      · refine Finset.prod_congr rfl fun i _ => ?_
        simp [map_zpow₀]
      · simp [UnitaryLift.δG, SymplecticTransfer.qv, map_prod, map_zpow₀, map_natCast]
  | zero =>
    have e : s ∘ (0 : LocalOddUnitary n v → ℂ) = 0 := by ext g; simp
    rw [e]; exact Submodule.zero_mem _
  | add a b _ _ ha hb =>
    have e : s ∘ (a + b) = s ∘ a + s ∘ b := by ext g; simp
    rw [e]; exact Submodule.add_mem _ ha hb
  | smul c a _ ha =>
    have e : s ∘ (c • a) = s c • (s ∘ a) := by ext g; simp
    rw [e]; exact Submodule.smul_mem _ _ ha
end UnitaryBaseChange.ClozelConjugateForm
end
end
section
open Polynomial
open scoped IntermediateField Classical
noncomputable section
namespace UnitaryBaseChange.ClozelConjugateForm
theorem fld : FiniteConjugatesNumberField := by
  intro X T _ c hc
  have := Fintype.ofFinite T
  let L := IntermediateField.adjoin ℚ X
  have ag : ∀ s t, c s = c t → ∀ y ∈ L, s y = t y := fun s t e y hy => by
    let K : IntermediateField ℚ ℂ := ((s : ℂ →+* ℂ).eqLocusField (t : ℂ →+* ℂ)).toIntermediateField fun q => by
      show (s : ℂ →+* ℂ) _ = (t : ℂ →+* ℂ) _
      simp
    exact (IntermediateField.adjoin_le_iff.2 (fun x hx => hc s t e x hx) : L ≤ K) hy
  have orb : ∀ y ∈ L, IsIntegral ℚ y ∧ (minpoly ℚ y).natDegree ≤ Fintype.card T := fun y hy => by
    let pick : T → ℂ := fun u => if h : ∃ s, c s = u then h.choose y else y
    have hp : ∀ s, pick (c s) = s y := fun s => by
      have h : ∃ s', c s' = c s := ⟨s, rfl⟩
      simp only [pick, dif_pos h]
      exact ag _ _ h.choose_spec y hy
    let O : Finset ℂ := Finset.univ.image pick
    have mem : ∀ s : ℂ ≃+* ℂ, s y ∈ O := fun s => Finset.mem_image.2 ⟨c s, Finset.mem_univ _, hp s⟩
    have y1 : y ∈ O := mem (RingEquiv.refl ℂ)
    have st : ∀ s : ℂ ≃+* ℂ, ∀ o ∈ O, s o ∈ O := fun s o ho => by
      obtain ⟨u, -, rfl⟩ := Finset.mem_image.1 ho
      by_cases h : ∃ t, c t = u
      · obtain ⟨t, rfl⟩ := h
        rw [hp]
        exact mem (t.trans s)
      · have : pick u = y := by simp only [pick, dif_neg h]
        rw [this]; exact mem s
    obtain ⟨i, d⟩ := deg_le y1 st
    exact ⟨i, d.trans Finset.card_image_le⟩
  have ne : ∃ k, ∃ y ∈ L, (minpoly ℚ y).natDegree = k := ⟨_, 0, L.zero_mem, rfl⟩
  have bd : BddAbove {k | ∃ y ∈ L, (minpoly ℚ y).natDegree = k} :=
    ⟨Fintype.card T, by rintro _ ⟨y, hy, rfl⟩; exact (orb y hy).2⟩
  obtain ⟨y₀, hy₀, e₀⟩ := Nat.sSup_mem ne bd
  have mx : ∀ y ∈ L, (minpoly ℚ y).natDegree ≤ (minpoly ℚ y₀).natDegree := fun y hy => by
    rw [e₀]; exact le_csSup bd ⟨y, hy, rfl⟩
  have i₀ := (orb y₀ hy₀).1
  have sub : ∀ z ∈ L, z ∈ ℚ⟮y₀⟯ := fun z hz => by
    let K := IntermediateField.adjoin ℚ ({y₀, z} : Set ℂ)
    have KL : K ≤ L := IntermediateField.adjoin_le_iff.2 (by
      rintro x (rfl | rfl)
      exacts [hy₀, hz])
    have : FiniteDimensional ℚ K := IntermediateField.finiteDimensional_adjoin (fun x hx => by
      rcases hx with rfl | rfl
      exacts [i₀, (orb _ hz).1])
    obtain ⟨α, hα⟩ : ∃ α : K, IntermediateField.lift (IntermediateField.adjoin ℚ ({α} : Set K)) = K := by
      letI : Algebra ℚ K := K.algebra'
      obtain ⟨α, hα⟩ := Field.exists_primitive_element ℚ K
      exact ⟨α, by rw [show IntermediateField.adjoin ℚ ({α} : Set K) = ⊤ from hα, IntermediateField.lift_top]⟩
    have eK : ℚ⟮(α : ℂ)⟯ = K := by
      have e1 := IntermediateField.lift_adjoin_simple ℚ K α
      rw [hα] at e1
      exact e1.symm
    have iu := (orb _ (KL α.2)).1
    have y₀K : ℚ⟮y₀⟯ ≤ K := IntermediateField.adjoin_simple_le_iff.2 (IntermediateField.subset_adjoin _ _ (by simp))
    have := this
    have : ℚ⟮y₀⟯ = K := IntermediateField.eq_of_le_of_finrank_le y₀K (by
      rw [← eK, IntermediateField.adjoin.finrank iu, IntermediateField.adjoin.finrank i₀]
      exact mx _ (KL α.2))
    rw [this]
    exact IntermediateField.subset_adjoin _ _ (by simp)
  have f₀ : FiniteDimensional ℚ ℚ⟮y₀⟯ := IntermediateField.adjoin.finiteDimensional i₀
  let M : Subfield ℂ := (ℚ⟮y₀⟯).toSubfield
  let f : ℚ⟮y₀⟯ →+ M := ⟨⟨fun x => ⟨x.1, x.2⟩, rfl⟩, fun _ _ => rfl⟩
  refine ⟨M, Module.Finite.of_surjective f.toRatLinearMap fun y => ⟨⟨y.1, y.2⟩, rfl⟩, fun x hx => sub x (IntermediateField.subset_adjoin _ _ hx)⟩
end UnitaryBaseChange.ClozelConjugateForm
end
end
section
open scoped NumberField Matrix Classical
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicComparison (Rp GLv)
open DefiniteUnitaryGroup (IsConjugateRep)
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryBaseChange.UClW
theorem delta_rat {F : Type} [Field F] [NumberField F] (v : Pl F) {N : ℕ} (hN : Odd N) (μ : Fin N → ℤ) :
    ∃ r : ℚ, r ≠ 0 ∧ ((SymplecticTransfer.δnh v μ : ℝ) : ℂ) = r := by
  obtain ⟨k, rfl⟩ := hN
  have q0 : (Ideal.absNorm v.asIdeal : ℝ) ≠ 0 := (SymplecticTransfer.residueCard_pos₃ v).ne'
  have q0' : (Ideal.absNorm v.asIdeal : ℚ) ≠ 0 := by exact_mod_cast q0
  refine ⟨∏ i : Fin (2 * k + 1), (Ideal.absNorm v.asIdeal : ℚ) ^ (-((k : ℤ) - (i : ℕ)) * μ i),
    Finset.prod_ne_zero_iff.2 fun i _ => zpow_ne_zero _ q0', ?_⟩
  have : SymplecticTransfer.δnh v μ = ((∏ i : Fin (2 * k + 1), (Ideal.absNorm v.asIdeal : ℚ) ^ (-((k : ℤ) - (i : ℕ)) * μ i) : ℚ) : ℝ) := by
    rw [SymplecticTransfer.δnh, Rat.cast_prod]
    refine Finset.prod_congr rfl fun i _ => ?_
    have e : -((((2 * k + 1 : ℕ) : ℝ) - 1) / 2 - (i : ℕ)) * (μ i : ℝ) = ((-((k : ℤ) - (i : ℕ)) * μ i : ℤ) : ℝ) := by
      push_cast; ring
    rw [e, Real.rpow_intCast, SymplecticTransfer.qv]
    push_cast; rfl
  rw [this]; simp
end UnitaryBaseChange.UClW
namespace UnitaryBaseChange.ClozelConjugateForm
theorem hec : HeckeSatakeConjugationOddGL := by
  intro F _ _ w N ρ ρ' α β s hN hc hα hβ _ _ j
  by_cases hj : j ≤ N
  · have : CompactSpace (SymplecticTransfer.IntegralGLSubgroup w (Fin N)) := UnitarySimilitudeShimura.HeckePolynomialTransfer.compactSpace_integralGL₃
    obtain ⟨J, hJ⟩ := DefiniteUnitaryGroup.exists_isReps (SymplecticTransfer.IntegralGLSubgroup w (Fin N)) SymplecticTransfer.integralGLSubgroup_open (isCompact_iff_compactSpace.2 this)
      (SymplecticTransfer.tμ N w (LocalHarmonicAnalysis.Sph.ind (UnitarySimilitudeShimura.HeckePolynomialTransfer.Lj N j)))
    have h1 : DefiniteUnitaryGroup.IsHeckeSumScalarOnFixed ρ (SymplecticTransfer.IntegralGLSubgroup w (Fin N)) J _ := fun y hy => UnitarySimilitudeShimura.HeckePolynomialTransfer.sat_rep hα hj hJ y hy
    have h2 : DefiniteUnitaryGroup.IsHeckeSumScalarOnFixed ρ' (SymplecticTransfer.IntegralGLSubgroup w (Fin N)) J _ := fun y hy => UnitarySimilitudeShimura.HeckePolynomialTransfer.sat_rep hβ hj hJ y hy
    have h3 := DefiniteUnitaryGroup.IsHeckeSumScalarOnFixed.uniq hβ.1 (h1.aut hc) h2
    obtain ⟨r, r0, hr⟩ := UClW.delta_rat w hN (LocalHarmonicAnalysis.Sph.ind (UnitarySimilitudeShimura.HeckePolynomialTransfer.Lj N j))
    rw [AutomorphicRepresentationsGL.ms, AutomorphicRepresentationsGL.ms, Finset.esymm_map_val, Finset.esymm_map_val]
    rw [hr, map_mul, map_ratCast] at h3
    exact (mul_left_cancel₀ (by exact_mod_cast r0) h3).symm
  · rw [AutomorphicRepresentationsGL.ms, AutomorphicRepresentationsGL.ms, Finset.esymm_map_val, Finset.esymm_map_val,
      Finset.powersetCard_eq_empty.2 (by simpa using hj)]
    simp
end UnitaryBaseChange.ClozelConjugateForm
end
end
section
open scoped NumberField TensorProduct Matrix Topology Classical
open NumberField
open WeilDeligneTheory (Mat)
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryBaseChange.UClH
section kron
variable {I : Type} [Fintype I] [DecidableEq I]

def kron {p q : I → ℕ} (K : ∀ i, Matrix (Fin (p i)) (Fin (q i)) ℂ) : Matrix (∀ i, Fin (p i)) (∀ i, Fin (q i)) ℂ :=
  Matrix.of fun a b => ∏ i, K i (a i) (b i)

theorem kron_mul {p q r : I → ℕ} (K : ∀ i, Matrix (Fin (p i)) (Fin (q i)) ℂ) (L : ∀ i, Matrix (Fin (q i)) (Fin (r i)) ℂ) :
    kron K * kron L = kron fun i => K i * L i := by
  ext a b
  simp only [kron, Matrix.of_apply, Matrix.mul_apply, Finset.prod_univ_sum, Fintype.piFinset_univ,
    Finset.prod_mul_distrib]

theorem kron_one {p : I → ℕ} : kron (fun i => (1 : Matrix (Fin (p i)) (Fin (p i)) ℂ)) = 1 := by
  ext a b
  by_cases h : a = b
  · subst h
    simp [kron]
  · obtain ⟨j, hj⟩ := Function.ne_iff.1 h
    simp only [kron, Matrix.of_apply, Matrix.one_apply_ne h]
    exact Finset.prod_eq_zero (Finset.mem_univ j) (Matrix.one_apply_ne hj)

theorem piHom_kron {Γ : Type} [Group Γ] {q : I → ℕ} (τ : ∀ i, Γ →* Mat (q i) ℂ) (g : Γ) :
    DefiniteUnitaryGroup.piHom τ g = kron fun i => τ i g := rfl

theorem tens {Γ : Type} [Group Γ] {p q : I → ℕ} (σ : I ≃ I) (τ : ∀ i, Γ →* Mat (q i) ℂ) (τ' : ∀ j, Γ →* Mat (p j) ℂ)
    (K : ∀ i, Matrix (Fin (p (σ i))) (Fin (q i)) ℂ) (K' : ∀ i, Matrix (Fin (q i)) (Fin (p (σ i))) ℂ)
    (h1 : ∀ i, K i * K' i = 1) (h2 : ∀ i, K' i * K i = 1) (h3 : ∀ i g, K i * τ i g = τ' (σ i) g * K i) :
    ∃ (T : Matrix (∀ j, Fin (p j)) (∀ i, Fin (q i)) ℂ) (T' : Matrix (∀ i, Fin (q i)) (∀ j, Fin (p j)) ℂ),
      T * T' = 1 ∧ T' * T = 1 ∧ ∀ g, T * DefiniteUnitaryGroup.piHom τ g = DefiniteUnitaryGroup.piHom τ' g * T := by
  let e : (∀ j, Fin (p j)) ≃ ∀ i, Fin (p (σ i)) := (Equiv.piCongrLeft (fun j => Fin (p j)) σ).symm
  have he : ∀ a i, e a i = a (σ i) := fun a i => rfl
  have hp : ∀ g, DefiniteUnitaryGroup.piHom τ' g = (kron fun i => τ' (σ i) g).submatrix e e := fun g => by
    ext a b
    simp only [piHom_kron, kron, Matrix.of_apply, Matrix.submatrix_apply, he]
    exact (Equiv.prod_comp σ fun j => τ' j g (a j) (b j)).symm
  refine ⟨(kron K).submatrix e id, (kron K').submatrix id e, ?_, ?_, fun g => ?_⟩
  · rw [← Matrix.submatrix_mul _ _ _ _ _ Function.bijective_id, kron_mul]
    simp only [h1]
    rw [kron_one, Matrix.submatrix_one_equiv]
  · rw [Matrix.submatrix_mul_equiv, kron_mul]
    simp only [h2]
    rw [kron_one]
    simp
  · rw [hp, Matrix.submatrix_mul_equiv, piHom_kron]
    have e1 : (kron K).submatrix e id * kron (fun i => τ i g) = (kron K * kron fun i => τ i g).submatrix e id := by
      rw [Matrix.submatrix_mul _ _ _ _ _ Function.bijective_id]
      simp
    rw [e1, kron_mul, kron_mul]
    simp only [h3]
end kron
section rcj
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {𝔅 : Type} [Ring 𝔅] [Algebra E 𝔅] [StarRing 𝔅]
  [StarModule E 𝔅] [FiniteDimensional E 𝔅] {A : Arc (E := E) 𝔅 (2 * n + 1)} {Z : Fr E n 𝔅}

def dG (q : MatFr A Z) (φ : E →+* ℂ) : 𝔅ˣ →* GL (Fin (2 * n + 1)) ℂ :=
  (Matrix.GeneralLinearGroup.map φ).comp (Units.map (q.α : 𝔅 →* Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) E))

theorem gl_eq (q : MatFr A Z) (i : A.I) (u : 𝔅ˣ) : A.gl i u = q.gi i * dG q (A.φ i) u * (q.gi i)⁻¹ :=
  Units.ext (q.arc i u.val)

theorem sG_dG_eq_dG_comp (q : MatFr A Z) (φ : E →+* ℂ) (s : ℂ ≃+* ℂ) (u : 𝔅ˣ) :
    sG s _ (dG q φ u) = dG q (s.toRingHom.comp φ) u := by
  ext i j
  rfl

theorem caseA (q : MatFr A Z) (s : ℂ ≃+* ℂ) {i j : A.I} (h : A.φ j = s.toRingHom.comp (A.φ i)) (u : 𝔅ˣ) :
    sG s _ (A.gl i u) = (sG s _ (q.gi i) * (q.gi j)⁻¹) * A.gl j u * (sG s _ (q.gi i) * (q.gi j)⁻¹)⁻¹ := by
  rw [gl_eq q i u, map_mul, map_mul, map_inv, sG_dG_eq_dG_comp, ← h, gl_eq q j u]
  group

abbrev cC : ℂ ≃+* ℂ := starRingAut

theorem c_gl (hs : ∀ i p, A.sg i p = 1) (j : A.I) (u : 𝔅ˣ) (hu : u ∈ UnitarySubgroupOfUnits 𝔅) :
    sG cC _ (A.gl j u) = (gT (A.gl j u))⁻¹ := by
  have h1 : star u = u⁻¹ := eq_inv_of_mul_eq_one_left hu
  have h2 : A.ψ j (star u.val) = (A.ψ j u.val)ᴴ := by
    rw [A.adj]
    simp [hs]
  have h3 : ((A.gl j u)⁻¹).val = (A.ψ j u.val)ᴴ := by
    rw [← h2, ← map_inv, ← h1]
    rfl
  ext a b
  rw [conjGL_val_apply]
  show star ((A.ψ j u.val) a b) = ((A.gl j u)⁻¹).val b a
  rw [h3]
  rfl

theorem caseB (q : MatFr A Z) (s : ℂ ≃+* ℂ) (hs : ∀ i p, A.sg i p = 1) {i j : A.I}
    (h : ComplexEmbedding.conjugate (A.φ j) = s.toRingHom.comp (A.φ i)) (u : 𝔅ˣ) (hu : u ∈ UnitarySubgroupOfUnits 𝔅) :
    sG s _ (A.gl i u) = (sG s _ (q.gi i) * (sG cC _ (q.gi j))⁻¹ * (wG _)⁻¹) * nu _ (A.gl j u) *
      (sG s _ (q.gi i) * (sG cC _ (q.gi j))⁻¹ * (wG _)⁻¹)⁻¹ := by
  have e1 : dG q (s.toRingHom.comp (A.φ i)) u = sG cC _ (dG q (A.φ j) u) := by
    rw [sG_dG_eq_dG_comp, ← h]
    rfl
  have e2 : dG q (A.φ j) u = (q.gi j)⁻¹ * A.gl j u * q.gi j := by
    rw [gl_eq q j u]
    group
  rw [gl_eq q i u, map_mul, map_mul, map_inv, sG_dG_eq_dG_comp, e1, e2, map_mul, map_mul, map_inv, c_gl hs j u hu, nu_def]
  group

theorem conjugate_comp_ringEquiv_comm (s : ℂ ≃+* ℂ) (φ : E →+* ℂ) : ComplexEmbedding.conjugate (s.toRingHom.comp φ) =
    s.toRingHom.comp (ComplexEmbedding.conjugate φ) := by
  ext x
  have e1 := IsCMField.complexEmbedding_complexConj E (s.toRingHom.comp φ) x
  have e2 := IsCMField.complexEmbedding_complexConj E φ x
  rw [ComplexEmbedding.conjugate_coe_eq, RingHom.comp_apply, RingHom.comp_apply, ComplexEmbedding.conjugate_coe_eq, ← e2]
  exact e1.symm

end rcj
end UnitaryBaseChange.UClH
namespace UnitaryBaseChange.ClozelConjugateForm
open UClH
theorem hwu : HighestWeightUnique := fun _ _ _ _ _ _ h h' => UClH.iso_of_same_highestWeight h h'

theorem rcj : ConjugateAlgebraicRep := by
  intro E _ _ _ n 𝔅 _ _ _ _ _ A Z q l l' s hsg hw
  have hsurj : ∀ i, ∃ j, InfinitePlace.mk (A.φ j) = InfinitePlace.mk (s.toRingHom.comp (A.φ i)) := fun i => A.bij.2 _
  choose σ0 hσ using hsurj
  have hinj : Function.Injective σ0 := fun i i' e => by
    have h1 : InfinitePlace.mk (s.toRingHom.comp (A.φ i)) = InfinitePlace.mk (s.toRingHom.comp (A.φ i')) := by
      rw [← hσ i, ← hσ i', e]
    refine A.bij.1 (InfinitePlace.mk_eq_iff.2 ?_)
    rcases InfinitePlace.mk_eq_iff.1 h1 with h | h
    · left
      ext x
      exact s.injective (congrArg (fun f : E →+* ℂ => f x) h)
    · right
      rw [conjugate_comp_ringEquiv_comm] at h
      ext x
      exact s.injective (congrArg (fun f : E →+* ℂ => f x) h)
  let σ : A.I ≃ A.I := Equiv.ofBijective σ0 (Finite.injective_iff_bijective.1 hinj)
  have key : ∀ i, ∃ (K : Matrix (Fin (l'.d (σ i))) (Fin (l.d i)) ℂ) (K' : Matrix (Fin (l.d i)) (Fin (l'.d (σ i))) ℂ),
      K * K' = 1 ∧ K' * K = 1 ∧ ∀ u : UnitarySubgroupOfUnits 𝔅, K * (l.ξ i (A.gl i u)).map s = l'.ξ (σ i) (A.gl (σ i) u) * K := fun i => by
    rcases InfinitePlace.mk_eq_iff.1 (hσ i) with h | h
    · have ha : l'.a (A.φ (σ i)) = l.a (A.φ i) := by
        have h0 : A.φ (σ i) = s.toRingHom.comp (A.φ i) := h
        rw [hw, h0]
        congr 1
        ext x
        simp
      have h2 : DefiniteUnitaryGroup.IsHighestWeightRep (l'.a (A.φ (σ i))) ((sRep s (l.ξ i)).comp (MonoidHom.id _)) := by
        rw [ha, MonoidHom.comp_id]
        exact isHighestWeight_conjRep s (l.hw i)
      obtain ⟨K, K', a, b, c⟩ := per_i (Γ := UnitarySubgroupOfUnits 𝔅) (MonoidHom.id _) h2 (l'.hw (σ i)) (fun u => sG s _ (A.gl i u))
        (fun u => A.gl (σ i) u) _ fun u => caseA q s h u.1
      refine ⟨K, K', a, b, fun u => ?_⟩
      have := c u
      rwa [conjRep_conjGL] at this
    · have hc : s.symm.toRingHom.comp (A.φ (σ i)) = ComplexEmbedding.conjugate (A.φ i) := by
        have h' : ComplexEmbedding.conjugate (A.φ (σ i)) = s.toRingHom.comp (A.φ i) := h
        have h0 : A.φ (σ i) = s.toRingHom.comp (ComplexEmbedding.conjugate (A.φ i)) := by
          rw [← conjugate_comp_ringEquiv_comm, ← h']
          ext x
          simp
        rw [h0]
        ext x
        simp
      have ha : l'.a (A.φ (σ i)) = fun k => - l.a (A.φ i) k.rev := by
        funext k
        rw [hw, hc]
        exact l.cj _ k
      have h2 : DefiniteUnitaryGroup.IsHighestWeightRep (l'.a (A.φ (σ i))) ((sRep s (l.ξ i)).comp (nu _)) := by
        rw [ha]
        exact isHighestWeight_comp_nu (isHighestWeight_conjRep s (l.hw i))
      obtain ⟨K, K', a, b, c⟩ := per_i (Γ := UnitarySubgroupOfUnits 𝔅) (nu _) h2 (l'.hw (σ i)) (fun u => sG s _ (A.gl i u))
        (fun u => A.gl (σ i) u) _ fun u => caseB q s hsg h u.1 u.2
      refine ⟨K, K', a, b, fun u => ?_⟩
      have := c u
      rwa [conjRep_conjGL] at this
  choose K K' k1 k2 k3 using key
  let τ : ∀ i, UnitarySubgroupOfUnits 𝔅 →* Mat (l.d i) ℂ := fun i =>
    ((s.toRingHom.mapMatrix : Matrix (Fin (l.d i)) (Fin (l.d i)) ℂ →+* Matrix (Fin (l.d i)) (Fin (l.d i)) ℂ) : _ →* _).comp
      ((l.ξ i).comp ((A.gl i).comp (UnitarySubgroupOfUnits 𝔅).subtype))
  obtain ⟨T, T', t1, t2, t3⟩ := tens σ τ (fun j => (l'.ξ j).comp ((A.gl j).comp (UnitarySubgroupOfUnits 𝔅).subtype)) K K' k1 k2
    (fun i g => k3 i g)
  refine ⟨T, T', t1, t2, fun u => ?_⟩
  have e : (l.ρ u).map s = DefiniteUnitaryGroup.piHom τ u := by
    ext a b
    simp [AlgebraicWeight.ρ, DefiniteUnitaryGroup.piHom, map_prod, τ]
  rw [e]
  exact t3 u
end UnitaryBaseChange.ClozelConjugateForm
end
end
