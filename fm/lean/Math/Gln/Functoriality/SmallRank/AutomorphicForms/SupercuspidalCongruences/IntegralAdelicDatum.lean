import Gln.Functoriality.SmallRank.GaloisRepresentations.AutomorphyLifting.HeckeOperators
import Gln.ForMathlib.Compatibility.MemLp
import Gln.Functoriality.SmallRank.AutomorphicForms.SupercuspidalCongruences.RootsOfUnitySums
import Gln.Functoriality.SmallRank.HeckeAlgebras.Congruences.CommonPrime
import Gln.Functoriality.SmallRank.HeckeAlgebras.Congruences.DoubleCosets
import Gln.Functoriality.SmallRank.HeckeAlgebras.Congruences.WeightedAdjoint
import Gln.Functoriality.SmallRank.AutomorphicForms.SupercuspidalCongruences.Hypotheses
import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitaryGroups.StrongApproximation
import Gln.Functoriality.SmallRank.AutomorphicForms.SupercuspidalCongruences.HeckeData
import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitaryGroups.LocalCoefficientSystems
import Gln.Functoriality.SmallRank.TraceFormula.UnitaryBaseChange.Statement
import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitaryGroups.IntermediateStatements
import Gln.Functoriality.SmallRank.Statements.SimpleTraceFormula.SmoothRepresentations
import Gln.Functoriality.SmallRank.Statements.BaseChangeAndInduction.DepthZeroTypes
import Gln.Functoriality.SmallRank.Lattices.ClassNumberFiniteness.AdelicLatticeFiniteness
import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitaryGroups.Frame
import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitaryGroups.UnitaryGroupDefs
import Gln.Functoriality.SmallRank.Algebra.CentralSimpleAlgebras.ReducedNormAbsoluteValue
import Gln.Functoriality.SmallRank.Algebra.CentralSimpleAlgebras.LocalDivisionRamification
section

open NumberField IsDedekindDomain Matrix AutomorphyLiftingStatement

namespace TameTaylorWilesSystems.SupercuspidalCongruence

structure AdelicN (O : Type) [CommRing O] (Pr : Finset ℕ) (m : ℕ) (E : Type) [Field E] [NumberField E]
    [IsCMField E] (C : AdConj E) (W : Finset (Pl E)) (B : Type) [DivisionRing B] [Algebra E B] [StarRing B]
    (G : Type) [Group G] [TopologicalSpace G] where
  central : Algebra.IsCentral E B
  dim : Module.finrank E B = m ^ 2
  top : IsTopologicalGroup G
  j : unitary B →* G
  j_inj : Function.Injective j
  K : Subgroup G
  K_open : IsOpen (K : Set G)
  θ : K →* O
  θ_pow : ∀ k, θ k ^ (∏ p ∈ Pr, p) = 1
  finite_cosets : ∃ X : Finset G, ∀ x, ∃ γ ∈ j.range, ∃ a ∈ X, ∃ k ∈ K, x = γ * a * k
  finite_stab : ∀ x : G, {k : G | k ∈ K ∧ x * k * x⁻¹ ∈ j.range}.Finite
  I : Type
  p : I → CellEstimates.HeckeCongruences.Place K θ
  g : I → G
  J : I → Finset G
  T : I → Module.End O (CellEstimates.HeckeCongruences.forms j.range K θ)
  hecke : ∀ i, CellEstimates.HeckeCongruences.IsHecke (p i) (g i) (J i) (T i)
  comm : ∀ i i', T i * T i' = T i' * T i
  inv_mem : ∀ i, ∃ J' S, CellEstimates.HeckeCongruences.IsHecke (p i) (g i)⁻¹ J' S ∧ S ∈ Algebra.adjoin O (Set.range T)
  ι : ∀ w ∈ W, GL (Fin m) (w.adicCompletion E) →* G
  ι_inj : ∀ w hw, Function.Injective (ι w hw)
  idx : ∀ w ∈ W, I
  loc_eq : ∀ w hw, (p (idx w hw)).loc = (ι w hw).range
  K_loc : ∀ w hw x, ι w hw x ∈ K ↔ x ∈ (Matrix.GeneralLinearGroup.map (n := Fin m)
    (algebraMap (w.adicCompletionIntegers E) (w.adicCompletion E))).range
  g_eq : ∀ w hw, ∃ (ϖ : w.adicCompletion E) (x : GL (Fin m) (w.adicCompletion E)),
    Valued.v ϖ = WithZero.exp (-1 : ℤ) ∧ g (idx w hw) = ι w hw x ∧
    (x : Matrix (Fin m) (Fin m) (w.adicCompletion E)) = Matrix.diagonal fun i => if i.val = 0 then ϖ else 1
  Nrd : G →* (Ad E)ˣ
  Nrd_mem : ∀ x, Nrd x ∈ U1 C
  reducedNorm₂ : unitary B →* Eˣ
  Nrd_j : ∀ b, Nrd (j b) = FiniteAdeleRing.unitEmbedding (𝓞 E) E (reducedNorm₂ b)
  Nrd_ι : ∀ w hw (x : GL (Fin m) (w.adicCompletion E)) y,
    IsIdeleSupportedAt w (Matrix.det (x : Matrix (Fin m) (Fin m) (w.adicCompletion E))) y → Nrd (ι w hw x) = y * (C.u y)⁻¹
  Nrd_K : ∀ y ∈ U1 C, IsIntUnit y → ∃ k ∈ K, Nrd k = y
  hasse : ∀ a : Eˣ, (a : E) * IsCMField.complexConj E a = 1 →
    (∀ φ : E →+* ℂ, ∃ x ∈ Matrix.unitaryGroup (Fin m) ℂ, x.det = φ a) → ∃ b, reducedNorm₂ b = a
  approx : ∀ w hw x, Nrd x = 1 → x ∈ closure {z | ∃ b, ∃ s : GL (Fin m) (w.adicCompletion E),
    reducedNorm₂ b = 1 ∧ Matrix.det (s : Matrix (Fin m) (Fin m) (w.adicCompletion E)) = 1 ∧ z = j b * ι w hw s}

variable {O : Type} [CommRing O] {Pr : Finset ℕ} {n : ℕ} {E : Type} [Field E] [NumberField E]
  [IsCMField E] {C : AdConj E} {W : Finset (Pl E)} {B : Type} [DivisionRing B] [Algebra E B] [StarRing B]
  {G : Type} [Group G] [TopologicalSpace G] (D : AdelicN O Pr (n + 1) E C W B G)

def AdelicN.PlaceIndices : Set D.I := {i | ∃ w hw, i = D.idx w hw}

theorem AdelicN.ι_mem (w : Pl E) (hw : w ∈ W) (x) :
    D.ι w hw x ∈ Subgroup.closure ((D.K : Set G) ∪ D.g '' D.PlaceIndices) := by
  obtain ⟨ϖ, y, h1, h2, h3⟩ := D.g_eq w hw
  have := CellEstimates.HeckeCongruences.main_glGen (w.adicCompletionIntegers E) (w.adicCompletion E)
    ⟨ϖ, h1.le.trans exp_lt.le⟩ (unif_irr w h1) n y (by rw [h3]; simp)
  have hx : x ∈ (⊤ : Subgroup _) := trivial
  rw [← this] at hx
  refine (Subgroup.closure_le ((Subgroup.closure ((D.K : Set G) ∪ D.g '' D.PlaceIndices)).comap
    (D.ι w hw))).2 ?_ hx
  rintro z (hz | rfl)
  · exact Subgroup.subset_closure (Or.inl ((D.K_loc w hw z).2 hz))
  · exact Subgroup.subset_closure (Or.inr ⟨_, ⟨w, hw, rfl⟩, h2⟩)

theorem AdelicN.exists_reducedNorm_eq_of_normOne (a : Eˣ) (ha : (a : E) * IsCMField.complexConj E a = 1) : ∃ b, D.reducedNorm₂ b = a := by
  refine D.hasse a ha fun φ => ⟨_, ?_, det_diag (φ a)⟩
  have h : φ a * star (φ (a : E)) = 1 := by
    have := congrArg φ ha
    rwa [map_mul, IsCMField.complexEmbedding_complexConj, map_one] at this
  rw [mem_unitaryGroup_iff, star_eq_conjTranspose, diagonal_conjTranspose, diagonal_mul_diagonal,
    ← diagonal_one]
  congr 1; ext i
  by_cases hi : i.val = 0
  · simp only [Pi.star_apply, if_pos hi, h]
  · simp only [Pi.star_apply, if_neg hi, star_one, mul_one]

theorem AdelicN.gen_v (hW : W.Nonempty) (hg : Generates C W) (x : G) :
    ∃ γ ∈ D.j.range, ∃ h ∈ Subgroup.closure ((D.K : Set G) ∪ D.g '' D.PlaceIndices), x = γ * h := by
  have := D.top
  set H := Subgroup.closure ((D.K : Set G) ∪ D.g '' D.PlaceIndices)
  have hKH : ∀ k ∈ D.K, k ∈ H := fun k hk => Subgroup.subset_closure (Or.inl hk)
  obtain ⟨a, ha, k, hk, hk', h, hh, hx⟩ := hg _ (D.Nrd_mem x)
  obtain ⟨b, hb⟩ := D.exists_reducedNorm_eq_of_normOne a ha
  obtain ⟨k', hk1, hk2⟩ := D.Nrd_K k hk hk'
  obtain ⟨h', hh1, hh2⟩ : h ∈ H.map D.Nrd := by
    refine (Subgroup.closure_le _).2 ?_ hh
    rintro _ ⟨w, hw, ϖ, y, h1, h2, rfl⟩
    have h0 : ϖ ≠ 0 := by rintro rfl; simp at h1; exact WithZero.exp_ne_zero h1.symm
    refine ⟨D.ι w hw (GeneralLinearGroup.mkOfDetNeZero _ ((det_diag (n := n) ϖ).trans_ne h0)),
      D.ι_mem w hw _, D.Nrd_ι w hw _ y ?_⟩
    exact (det_diag (n := n) ϖ).symm ▸ h2
  obtain ⟨w, hw⟩ := hW
  set x₁ := (D.j b)⁻¹ * x * (h' * k')⁻¹ with hx₁
  have h1 : D.Nrd x₁ = 1 := by
    rw [hx₁, map_mul, map_mul, map_inv, map_inv, map_mul, D.Nrd_j, hb, hx, hh2, hk2]; group
  obtain ⟨z, hz, b', s, -, -, rfl⟩ := mem_closure_iff.1 (D.approx w hw x₁ h1)
    ((fun z => x₁⁻¹ * z) ⁻¹' D.K) (D.K_open.preimage (by fun_prop)) (by simp)
  refine ⟨D.j (b * b'), ⟨_, rfl⟩, D.ι w hw s * (x₁⁻¹ * (D.j b' * D.ι w hw s))⁻¹ * (h' * k'),
    mul_mem (mul_mem (D.ι_mem w hw s) (Subgroup.inv_mem _ (hKH _ hz))) (mul_mem hh1 (hKH _ hk1)), ?_⟩
  rw [map_mul, hx₁]; group

theorem AdelicN.card_J (w : Pl E) (hw : w ∈ W) : (D.J (D.idx w hw)).card ≤
    (Ideal.absNorm w.asIdeal ^ (n + 1) - 1) / (Ideal.absNorm w.asIdeal - 1) := by
  obtain ⟨ϖ, y, h1, h2, h3⟩ := D.g_eq w hw
  obtain ⟨-, h4, h5, -⟩ := D.hecke (D.idx w hw)
  rw [h2] at h4 h5
  have hfin : Finite (IsLocalRing.ResidueField (w.adicCompletionIntegers E)) :=
    Nat.finite_of_card_ne_zero (by rw [card_res, Ne, Ideal.absNorm_eq_zero_iff]; exact w.ne_bot)
  rw [← card_res]
  refine card_le (FaithfulSMul.algebraMap_injective (w.adicCompletionIntegers E) (w.adicCompletion E))
    (IsLocalRing.residue _) ⟨ϖ, h1.le.trans exp_lt.le⟩
    (fun r hr => unif_dvd w h1 ((nonunit_iff w r).1 hr)) (D.ι w hw) y (by rw [h3]; simp)
    _ (fun g => ?_) _ h4 h5
  rw [D.loc_eq, Subgroup.mem_inf]
  constructor
  · rintro ⟨h, x, rfl⟩
    obtain ⟨M, rfl⟩ := (D.K_loc w hw x).1 h
    exact ⟨M, rfl⟩
  · rintro ⟨M, rfl⟩
    exact ⟨(D.K_loc w hw _).2 ⟨M, rfl⟩, _, rfl⟩

def AdelicN.nd (hW : W.Nonempty) (hg : Generates C W)
    (ht : ∀ t ∈ Pr, t.Prime ∧ n + 2 < t ∧ ¬ (t : ℤ) ∣ discr E ∧ ∀ w ∈ W,
      (Ideal.absNorm w.asIdeal ^ (n + 1) - 1) / (Ideal.absNorm w.asIdeal - 1) < t) : NDatum O Pr G :=
  have := D.central
  { Γ := D.j.range, K := D.K, θ := D.θ, θ_pow := D.θ_pow, finite_cosets := D.finite_cosets
    finite_stab := D.finite_stab
    no_order := by
      rintro _ ⟨b, rfl⟩ t htP
      rw [orderOf_injective D.j D.j_inj]
      have := noOrder E B _ t (Nat.succ_pos n) D.dim (ht t htP).1 (ht t htP).2.1 (ht t htP).2.2.1 (b : B)
      rwa [orderOf_submonoid] at this
    I := D.I, p := D.p, g := D.g, J := D.J, T := D.T, hecke := D.hecke, comm := D.comm
    inv_mem := D.inv_mem, W := D.PlaceIndices
    card_lt := by
      rintro _ ⟨w, hw, rfl⟩ t htP
      exact (D.card_J w hw).trans_lt ((ht t htP).2.2.2 w hw)
    gen := D.gen_v hW hg }

end TameTaylorWilesSystems.SupercuspidalCongruence
end
section

namespace TameTaylorWilesSystems.SupercuspidalCongruence
open Module

section
variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

theorem common_eig (S : Set (End ℂ V)) (hS : ∀ f ∈ S, ∀ g ∈ S, f * g = g * f) :
    ∀ W : Submodule ℂ V, W ≠ ⊥ → (∀ f ∈ S, ∀ w ∈ W, f w ∈ W) →
      ∃ v ∈ W, v ≠ 0 ∧ ∀ f ∈ S, ∃ c : ℂ, f v = c • v := by
  intro W
  induction h : finrank ℂ W using Nat.strong_induction_on generalizing W with
  | _ k ih =>
    intro hW hst
    by_cases hsc : ∀ f ∈ S, ∃ c : ℂ, ∀ w ∈ W, f w = c • w
    · obtain ⟨v, hv, v0⟩ := (Submodule.ne_bot_iff W).1 hW
      exact ⟨v, hv, v0, fun f hf => let ⟨c, hc⟩ := hsc f hf; ⟨c, hc v hv⟩⟩
    push Not at hsc
    obtain ⟨f, hf, hnc⟩ := hsc
    have : Nontrivial W := Submodule.nontrivial_iff_ne_bot.2 hW
    obtain ⟨c, hc⟩ := End.exists_eigenvalue (f.restrict (hst f hf))
    obtain ⟨⟨u, hu⟩, hu'⟩ := hc.exists_hasEigenvector
    let W' : Submodule ℂ V := W ⊓ LinearMap.ker (f - c • 1)
    have hW' : W' ≠ ⊥ := by
      refine (Submodule.ne_bot_iff _).2 ⟨u, ⟨hu, ?_⟩, fun e => hu'.2 (Subtype.ext e)⟩
      have := congrArg Subtype.val (hu'.apply_eq_smul)
      simp only [LinearMap.coe_restrict_apply] at this
      simp [this]
    obtain ⟨x, hx, hx'⟩ := hnc c
    have hlt : finrank ℂ W' < k := by
      rw [← h]
      refine Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne inf_le_left fun e => hx' ?_)
      have : x ∈ W' := e ▸ hx
      have h2 : x ∈ LinearMap.ker (f - c • 1) := this.2
      rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply,
        sub_eq_zero] at h2
      exact h2
    refine (ih _ hlt W' rfl hW' fun g hg w hw => ⟨hst g hg w hw.1, ?_⟩).imp fun v hv =>
      ⟨hv.1.1, hv.2⟩
    have hw2 : w ∈ LinearMap.ker (f - c • 1) := hw.2
    rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply,
      sub_eq_zero] at hw2
    show g w ∈ LinearMap.ker (f - c • 1)
    rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply, sub_eq_zero,
      ← Module.End.mul_apply, hS f hf g hg, Module.End.mul_apply, hw2, map_smul]
end

end TameTaylorWilesSystems.SupercuspidalCongruence
end
section

namespace TameTaylorWilesSystems.SupercuspidalCongruence
open Module Polynomial

section
variable {O : Type} [CommRing O] [Algebra O ℂ]
  {A : Type} [CommRing A] [Algebra O A] {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  (M : A →+* End ℂ V) (hMO : ∀ o, M (algebraMap O A o) = algebraMap ℂ (End ℂ V) (algebraMap O ℂ o))

include hMO in
theorem mk_chi {v : V} (v0 : v ≠ 0) (h : ∀ x, ∃ c : ℂ, M x v = c • v) :
    ∃ χ : A →ₐ[O] ℂ, ∀ x, M x v = χ x • v := by
  choose c hc using h
  have uq : ∀ x (d : ℂ), M x v = d • v → c x = d := fun x d e =>
    smul_left_injective ℂ v0 ((hc x).symm.trans e)
  refine ⟨
    { toFun := fun x => c x
      map_one' := uq 1 1 (by simp)
      map_mul' := fun x y => uq _ _ (by
        rw [map_mul, Module.End.mul_apply, hc y, map_smul, hc x, smul_smul, mul_comm])
      map_zero' := uq 0 0 (by simp)
      map_add' := fun x y => uq _ _ (by rw [map_add, LinearMap.add_apply, hc x, hc y, add_smul])
      commutes' := fun o => uq _ _ (by rw [hMO]; simp) }, hc⟩

def IsEigensystem (χ : A →ₐ[O] ℂ) : Prop := ∃ v : V, v ≠ 0 ∧ ∀ x, M x v = χ x • v

omit [Algebra O ℂ] [Algebra O A] in
theorem isNilpotent_of_eigenvalue_eq_zero (f : End ℂ V) (h : ∀ μ : ℂ, f.HasEigenvalue μ → μ = 0) : IsNilpotent f := by
  have hm : minpoly ℂ f = X ^ (minpoly ℂ f).roots.card := by
    conv_lhs => rw [(IsAlgClosed.splits (minpoly ℂ f)).eq_prod_roots_of_monic
      (minpoly.monic (Algebra.IsIntegral.isIntegral f))]
    rw [Multiset.eq_replicate_of_mem (a := (0 : ℂ)) fun a ha => h a
      ((End.hasEigenvalue_iff_isRoot).2 ((mem_roots (minpoly.ne_zero (Algebra.IsIntegral.isIntegral f))).1 ha))]
    simp
  refine ⟨(minpoly ℂ f).roots.card, ?_⟩
  have := minpoly.aeval ℂ f
  rw [hm, map_pow, aeval_X] at this
  exact this

include hMO in
theorem nil_of_eig (Z : A) (hZ : ∀ χ : A →ₐ[O] ℂ, IsEigensystem M χ → χ Z = 0) : IsNilpotent (M Z) := by
  refine isNilpotent_of_eigenvalue_eq_zero _ fun μ hμ => ?_
  by_contra hμ0
  have hc : ∀ f ∈ Set.range M, ∀ g ∈ Set.range M, f * g = g * f := by
    rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩; rw [← map_mul, ← map_mul, mul_comm]
  obtain ⟨v, hv, v0, hv'⟩ := common_eig (Set.range M) hc (End.eigenspace (M Z) μ) hμ
    (by
      rintro _ ⟨x, rfl⟩ w hw
      rw [End.mem_eigenspace_iff] at hw ⊢
      rw [← Module.End.mul_apply, ← map_mul, mul_comm, map_mul, Module.End.mul_apply, hw, map_smul])
  obtain ⟨χ, hχ⟩ := mk_chi M hMO v0 fun x => hv' _ ⟨x, rfl⟩
  have h1 := hZ χ ⟨v, v0, hχ⟩
  have h2 := (End.mem_eigenspace_iff.1 hv).symm.trans (hχ Z)
  rw [h1, zero_smul] at h2
  exact hμ0 ((smul_eq_zero.1 h2).resolve_right v0)
end

end TameTaylorWilesSystems.SupercuspidalCongruence
end
section

namespace TameTaylorWilesSystems.SupercuspidalCongruence
open Module Polynomial

variable {O : Type} [CommRing O] [IsDomain O] [Algebra.IsIntegral ℤ O] [Algebra O ℂ]
  {A : Type} [CommRing A] [Algebra O A] {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  (M : A →+* End ℂ V) (hMO : ∀ o, M (algebraMap O A o) = algebraMap ℂ (End ℂ V) (algebraMap O ℂ o))

include hMO in
theorem eig_surj (hint : ∀ x : A, IsIntegral ℤ x) (hred : ∀ x : A, IsNilpotent x → x = 0)
    [Module.Finite O A] (hM : Function.Injective M)
    (hconj : ∀ (σ : ℂ ≃ₐ[O] ℂ) (χ : A →ₐ[O] ℂ), IsEigensystem M χ → IsEigensystem M ((σ : ℂ →ₐ[O] ℂ).comp χ))
    (φ : A →ₐ[O] ℂ) : IsEigensystem M φ := by
  classical
  have hO : Function.Injective (algebraMap O ℂ) := CellEstimates.HeckeCongruences.inj_of_int _
  obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := O) (M := A)
  have ext : ∀ χ χ' : A →ₐ[O] ℂ, (∀ t ∈ s, χ t = χ' t) → χ = χ' := fun χ χ' h => by
    ext x
    have hx : x ∈ Submodule.span O (s : Set A) := hs ▸ Submodule.mem_top
    induction hx using Submodule.span_induction with
    | mem y hy => exact h y hy
    | zero => simp
    | add a b _ _ ha hb => simp [ha, hb]
    | smul c a _ ha => simp [ha]
  have hE : {χ : A →ₐ[O] ℂ | IsEigensystem M χ}.Finite := by
    refine Set.Finite.of_finite_image (f := fun χ : A →ₐ[O] ℂ => fun t : s => χ t) ?_
      fun χ _ χ' _ h => ext χ χ' fun t ht => congrFun h ⟨t, ht⟩
    refine (Set.Finite.pi (t := fun t : s => {μ | (M t).HasEigenvalue μ})
      fun t => End.finite_hasEigenvalue _).subset ?_
    rintro _ ⟨χ, ⟨v, v0, hv⟩, rfl⟩ t -
    exact End.hasEigenvalue_of_hasEigenvector ⟨End.mem_eigenspace_iff.2 (hv t), v0⟩
  by_contra hφ
  have sep : ∀ χ : A →ₐ[O] ℂ, IsEigensystem M χ → ∃ X, χ X = 0 ∧ φ X ≠ 0 := by
    intro χ hχ
    by_contra hn
    push Not at hn
    have hle : RingHom.ker χ ≤ RingHom.ker φ := fun x hx => hn x hx
    haveI : (RingHom.ker χ).IsPrime := RingHom.ker_isPrime _
    haveI : (RingHom.ker φ).IsPrime := RingHom.ker_isPrime _
    haveI : Algebra.IsIntegral O A := ⟨fun x => (hint x).tower_top⟩
    have bot : ∀ ψ : A →ₐ[O] ℂ, (RingHom.ker ψ).comap (algebraMap O A) = ⊥ := fun ψ =>
      eq_bot_iff.2 fun o ho => by
        have : ψ (algebraMap O A o) = 0 := ho
        rw [ψ.commutes] at this
        exact (map_eq_zero_iff _ hO).1 this
    have heq : RingHom.ker χ = RingHom.ker φ := by
      by_contra hne
      have := CompatibilityTheory.Ideal.IsIntegral.comap_lt_comap (R := O) (lt_of_le_of_ne hle hne)
      rw [bot χ, bot φ] at this
      exact lt_irrefl _ this
    have hint' : (Int.castRingHom (A ⧸ RingHom.ker φ)).IsIntegral := fun x => by
      obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
      exact CellEstimates.HeckeCongruences.int_map _ (hint y)
    obtain ⟨σ, hσ⟩ := CellEstimates.HeckeCongruences.exists_aut_alg (O := O) hint' (Ideal.kerLiftAlg φ)
      (Ideal.Quotient.liftₐ (RingHom.ker φ) χ fun a ha => by rw [← heq] at ha; exact ha)
    refine hφ ?_
    convert hconj σ.symm χ hχ using 1
    ext x
    have := hσ (Ideal.Quotient.mk _ x)
    simp only [Ideal.kerLiftAlg_mk] at this
    change σ (φ x) = χ x at this
    simp [← this]
  choose X hX using sep
  let Z : A := ∏ χ ∈ hE.toFinset.attach, X χ.1 (hE.mem_toFinset.1 χ.2)
  have hZ : ∀ χ : A →ₐ[O] ℂ, IsEigensystem M χ → χ Z = 0 := fun χ hχ => by
    rw [map_prod]
    exact Finset.prod_eq_zero (i := ⟨χ, hE.mem_toFinset.2 hχ⟩) (Finset.mem_attach _ _) (hX χ hχ).1
  have hφZ : φ Z ≠ 0 := by
    rw [map_prod]
    exact Finset.prod_ne_zero_iff.2 fun χ _ => (hX χ.1 _).2
  obtain ⟨k, hk⟩ := nil_of_eig M hMO Z hZ
  have : Z ^ k = 0 := hM (by rw [map_pow, hk, map_zero])
  exact hφZ (by rw [hred Z ⟨k, this⟩, map_zero])

end TameTaylorWilesSystems.SupercuspidalCongruence
end
section

namespace TameTaylorWilesSystems.SupercuspidalCongruence
open CellEstimates.HeckeCongruences Finset Module
open scoped Matrix

variable {G : Type} [Group G] {Γ K : Subgroup G} {O : Type} [CommRing O] [Algebra O ℂ] (θ : K →* O)

noncomputable abbrev thC : K →* ℂ := (algebraMap O ℂ).toMonoidHom.comp θ

theorem stabiliserTrivial_complexChar (H : StabTriv Γ K θ) : StabTriv Γ K (thC θ) := fun x k h => by
  simp [thC, H x k h]

theorem cc_C (x : G) : cc Γ (thC θ) x = algebraMap O ℂ (cc Γ θ x) := rfl

variable [Fintype (DoubleCosetSpace₂ Γ K)] [DecidableEq (DoubleCosetSpace₂ Γ K)] (H : StabTriv Γ K θ)

noncomputable def EndComplexification : Module.End O (forms Γ K θ) →+* Module.End ℂ (forms Γ K (thC θ)) :=
  (mat (stabiliserTrivial_complexChar θ H)).symm.toRingHom.comp ((algebraMap O ℂ).mapMatrix.comp (mat H).toRingHom)

theorem mat_MC (X) : mat (stabiliserTrivial_complexChar θ H) (EndComplexification θ H X) = (algebraMap O ℂ).mapMatrix (mat H X) := by
  simp [EndComplexification]

theorem MC_inj (hO : Function.Injective (algebraMap O ℂ)) : Function.Injective (EndComplexification θ H) := by
  intro X Y h
  have := congrArg (mat (stabiliserTrivial_complexChar θ H)) h
  rw [mat_MC, mat_MC] at this
  refine (mat H).injective (Matrix.ext fun a b => hO ?_)
  exact congrFun (congrFun this a) b

theorem MC_alg (o : O) : EndComplexification θ H (algebraMap O _ o) = algebraMap ℂ _ (algebraMap O ℂ o) := by
  apply (mat (stabiliserTrivial_complexChar θ H)).injective
  rw [mat_MC, AlgEquiv.commutes, AlgEquiv.commutes]
  ext a b
  simp [Matrix.algebraMap_matrix_apply]
  split_ifs <;> simp

theorem MC_hecke {p : Place K θ} {p' : Place K (thC θ)} {g : G} {J : Finset G}
    {T : Module.End O (forms Γ K θ)} {T' : Module.End ℂ (forms Γ K (thC θ))}
    (h : IsHecke p g J T) (h' : IsHecke p' g J T') : EndComplexification θ H T = T' := by
  apply (mat (stabiliserTrivial_complexChar θ H)).injective
  rw [mat_MC]
  ext a b
  rw [RingHom.mapMatrix_apply, Matrix.map_apply, mat_hecke H h, mat_hecke (stabiliserTrivial_complexChar θ H) h', map_sum]
  refine sum_congr rfl fun j _ => ?_
  split_ifs <;> simp [cc_C]

theorem eval_MC (X) (f : forms Γ K (thC θ)) :
    evalEquiv (stabiliserTrivial_complexChar θ H) (EndComplexification θ H X f) = (algebraMap O ℂ).mapMatrix (mat H X) *ᵥ evalEquiv (stabiliserTrivial_complexChar θ H) f := by
  rw [← mat_MC]
  ext a
  have := congrFun (LinearMap.toMatrix_mulVec_repr (Basis.ofEquivFun (evalEquiv (stabiliserTrivial_complexChar θ H)))
    (Basis.ofEquivFun (evalEquiv (stabiliserTrivial_complexChar θ H))) (EndComplexification θ H X) f) a
  rw [Basis.ofEquivFun_repr_apply] at this
  rw [← this]
  rfl

end TameTaylorWilesSystems.SupercuspidalCongruence
end
section

namespace TameTaylorWilesSystems.SupercuspidalCongruence
open CellEstimates.HeckeCongruences Finset Module
open scoped Matrix

variable {G : Type} [Group G] {Γ K : Subgroup G} {O : Type} [CommRing O] [IsDedekindDomain O]
  [Algebra.IsIntegral ℤ O] [Algebra O ℂ] (θ : K →* O) [Fintype (DoubleCosetSpace₂ Γ K)] [DecidableEq (DoubleCosetSpace₂ Γ K)]
  (H : StabTriv Γ K θ)

def galoisConjForm (σ : ℂ ≃ₐ[O] ℂ) (f : forms Γ K (thC θ)) : forms Γ K (thC θ) :=
  ⟨fun x => σ ((f : G → ℂ) x), fun γ hγ x => by simp [f.2.1 γ hγ x], fun x k => by
    show σ ((f : G → ℂ) (x * k)) = thC θ k * σ ((f : G → ℂ) x)
    rw [f.2.2 x k, map_mul]; congr 1; exact σ.commutes (θ k)⟩

theorem evalEquiv_galoisConjForm (σ : ℂ ≃ₐ[O] ℂ) (f : forms Γ K (thC θ)) :
    evalEquiv (stabiliserTrivial_complexChar θ H) (galoisConjForm θ σ f) = fun a => σ (evalEquiv (stabiliserTrivial_complexChar θ H) f a) := rfl

theorem MC_conj (σ : ℂ ≃ₐ[O] ℂ) (X) (f : forms Γ K (thC θ)) :
    EndComplexification θ H X (galoisConjForm θ σ f) = galoisConjForm θ σ (EndComplexification θ H X f) := by
  apply (evalEquiv (stabiliserTrivial_complexChar θ H)).injective
  rw [eval_MC θ H, evalEquiv_galoisConjForm θ H, evalEquiv_galoisConjForm θ H, eval_MC θ H]
  ext a
  simp only [Matrix.mulVec, dotProduct, RingHom.mapMatrix_apply, Matrix.map_apply, map_sum, map_mul,
    AlgEquiv.commutes]

theorem eig_forms (Ts : Set (Module.End O (forms Γ K θ))) (hcomm : ∀ X ∈ Ts, ∀ Y ∈ Ts, X * Y = Y * X)
    (hred : ∀ x ∈ Algebra.adjoin O Ts, IsNilpotent x → x = 0) [Module.Finite O (forms Γ K θ)]
    (φ : Algebra.adjoin O Ts →ₐ[O] ℂ) :
    ∃ f : forms Γ K (thC θ), f ≠ 0 ∧ ∀ X : Algebra.adjoin O Ts, EndComplexification θ H X f = φ X • f := by
  letI : CommRing (Algebra.adjoin O Ts) :=
    { (Subalgebra.toRing (Algebra.adjoin O Ts)) with
      mul_comm := fun x y => Subtype.ext (adjoin_comm hcomm x.2 y.2).eq }
  haveI : Module.Finite O (Algebra.adjoin O Ts) :=
    Module.Finite.of_injective (Algebra.adjoin O Ts).val.toLinearMap Subtype.val_injective
  haveI : FiniteDimensional ℂ (forms Γ K (thC θ)) := Module.Finite.equiv (evalEquiv (stabiliserTrivial_complexChar θ H)).symm
  have hO : Function.Injective (algebraMap O ℂ) := CellEstimates.HeckeCongruences.inj_of_int _
  let M : Algebra.adjoin O Ts →+* End ℂ (forms Γ K (thC θ)) := (EndComplexification θ H).comp (Algebra.adjoin O Ts).val.toRingHom
  have hMO : ∀ o, M (algebraMap O _ o) = algebraMap ℂ _ (algebraMap O ℂ o) := fun o => MC_alg θ H o
  have := eig_surj M hMO (fun x => isIntegral_trans (R := ℤ) x (Algebra.IsIntegral.isIntegral (R := O) x))
    (fun x hx => Subtype.ext (hred x.1 x.2 (hx.map (Algebra.adjoin O Ts).val)))
    (fun X Y h => Subtype.ext (MC_inj θ H hO h)) (fun σ χ ⟨f, f0, hf⟩ => ⟨galoisConjForm θ σ f,
      fun e => f0 (by
        apply (evalEquiv (stabiliserTrivial_complexChar θ H)).injective
        ext a
        have := congrArg (fun g => evalEquiv (stabiliserTrivial_complexChar θ H) g a) e
        simp only [evalEquiv_galoisConjForm θ H, map_zero, Pi.zero_apply] at this
        simpa using (map_eq_zero_iff σ σ.injective).1 this),
      fun x => by
        change EndComplexification θ H x.1 (galoisConjForm θ σ f) = _
        rw [MC_conj, show EndComplexification θ H x.1 f = χ x • f from hf x]
        apply (evalEquiv (stabiliserTrivial_complexChar θ H)).injective
        ext a
        simp [evalEquiv_galoisConjForm θ H]⟩) φ
  obtain ⟨f, f0, hf⟩ := this
  exact ⟨f, f0, hf⟩

end TameTaylorWilesSystems.SupercuspidalCongruence
end
section

open scoped NumberField TensorProduct Matrix Topology Classical Pointwise
open IsDedekindDomain NumberField AutomorphyLiftingStatement CharactersWithLocalConditions DefiniteUnitaryGroup
open CellEstimates.HeckeCongruences (forms Place IsHecke)

set_option linter.unusedSectionVars false
namespace TameTaylorWilesSystems.SupercuspidalCongruence

variable {n : ℕ} {E : Type} [Field E] [NumberField E] [IsCMField E]
  {B : Type} [DivisionRing B] [Algebra E B] [StarRing B] [StarModule E B] [FiniteDimensional E B]
  {C : AdConj E} {S : Finset (Pl E)} (Z : UnitarySetup n B C S)

noncomputable def UnitarySetup.idx (w : Pl E) (h : w ∉ S) (h' : conjPlace E w ≠ w) : HeckeOperatorIndex₃ Z.F :=
  ⟨⟨w, Z.F.ψ w h, (exists_unif w).choose⟩, h, h', Z.F.O_spl w h, (exists_unif w).choose_spec⟩

theorem UnitarySetup.ex_iota (i : HeckeOperatorIndex₃ Z.F) : ∃ j : GL (Fin n) (Ew E i.1.1) →* FiniteAdelicUnitaryGroup₄ B C,
    j.range = LocalUnitarySubgroup₂ B C i.1.1 ∧ ∀ x, splitPlaceProjection C i.1.2.1 (j x) = x := by
  obtain ⟨j, -, h1, h2, -⟩ := Z.H.iota _ i.2.2.1
  refine ⟨j.comp (Units.map i.1.2.1.symm.toRingEquiv.toRingHom.toMonoidHom), ?_, fun x => ?_⟩
  · rw [← h1]
    ext g
    refine ⟨fun ⟨x, e⟩ => ⟨_, e⟩, fun ⟨x, e⟩ =>
      ⟨Units.map i.1.2.1.toRingEquiv.toRingHom.toMonoidHom x, e ▸ congrArg j (by ext; simp)⟩⟩
  · ext : 1; simp [splitPlaceProjection, h2]

theorem UnitarySetup.Nrd_loc {w : Pl E} (hw : conjPlace E w ≠ w) {g : FiniteAdelicUnitaryGroup₄ B C} (hg : g ∈ LocalUnitarySubgroup₂ B C w) {y}
    (hy : IsIdeleSupportedAt w ((Z.Nrd g : Ad E) w) y) : Z.Nrd g = y * (C.u y)⁻¹ := by
  have h1 := mem_U1.1 (Z.Nrd_mem g)
  rw [eq_mul_inv_iff_mul_eq]
  refine Units.ext (FiniteAdeleRing.ext _ fun u => ?_)
  change (Z.Nrd g : Ad E) u * C.c y u = y.val u
  by_cases a : u = conjPlace E w
  · subst a
    rw [c_loc C rfl hy.1, hy.2 _ hw]
    exact congrArg (fun z : (Ad E)ˣ => z.val (conjPlace E w)) h1
  have : C.c y u = 1 := by
    rw [c_loc C (cPl_cPl u) (y := 1) (hy.2 _ fun e => a (by rw [← e, cPl_cPl])), map_one]; rfl
  rw [this, mul_one]
  by_cases b : u = w
  · subst b; exact hy.1.symm
  · rw [hy.2 u b, Z.Nrd_at, mem_Gv'.1 hg u b a]; exact Z.N.one _

variable {O : Type} [CommRing O] (θ : Z.F.K →* O) (hθ : ∀ k : Z.F.K, (∀ w ∈ S, prG C w k.1 = 1) → θ k = 1)
noncomputable def UnitarySetup.place (i : HeckeOperatorIndex₃ Z.F) : Place Z.F.K θ where
  loc := LocalUnitarySubgroup₂ B C i.1.1
  away := Z.F.K ⊓ TrivialComponentsSubgroup B C {i.1.1, conjPlace E i.1.1}
  away_le := inf_le_left
  comm g hg c hc := Z.H.cm _ g hg c hc.2
  split k hk := by
    obtain ⟨a, ha, b1, b2, -⟩ := Z.H.dec' i.1.1 k
    exact ⟨a, ha, _, ⟨Z.F.K.mul_mem hk (Z.F.K.inv_mem (b2 hk)), b1⟩, by rw [Z.H.cm _ a ha _ b1]; simp⟩
  triv k hk := hθ k fun w hw => mem_Gv'.1 hk w (fun e => i.2.1 (e ▸ hw)) fun e => Z.cS i.2.1 (e ▸ hw)

noncomputable def UnitarySetup.T (Q : MinusculeHeckeData Z.F) (i : HeckeOperatorIndex₃ Z.F × ℕ) : Module.End O (forms (jG B C).range Z.F.K θ) :=
  heckeOp _ (Z.place θ hθ i.1) (Q.mem i) (Q.reps i)

end TameTaylorWilesSystems.SupercuspidalCongruence
end
section

open scoped NumberField TensorProduct Matrix Topology Classical Pointwise
open IsDedekindDomain NumberField AutomorphyLiftingStatement CharactersWithLocalConditions DefiniteUnitaryGroup
open CellEstimates.HeckeCongruences (forms Place IsHecke)

set_option linter.unusedSectionVars false
namespace TameTaylorWilesSystems.SupercuspidalCongruence

variable {n : ℕ} {E : Type} [Field E] [NumberField E] [IsCMField E]
  {B : Type} [DivisionRing B] [Algebra E B] [StarRing B] [StarModule E B] [FiniteDimensional E B]
  {C : AdConj E} {S : Finset (Pl E)} (Z : UnitarySetup (n + 1) B C S)

set_option maxHeartbeats 1600000 in
theorem UnitarySetup.thm62 (Q : MinusculeHeckeData Z.F) (hK : ReducedNormSurjectiveNormOne (n + 1) E B) (hS : Z.StrongApproximationAt) {O : Type} [CommRing O]
    [IsDedekindDomain O] [Algebra.IsIntegral ℤ O] [Module.Finite ℤ O] [Algebra O ℂ]
    (hsmall : ∀ z : O, (∀ s : O →+* ℂ, ‖s z‖ < 1) → z = 0) (hinj : Function.Injective (algebraMap O ℂ))
    {Pr : Finset ℕ} (hP : ∀ p ∈ Pr, p.Prime)
    (θ : Z.F.K →* O) (hθ : ∀ k : Z.F.K, (∀ w ∈ S, prG C w k.1 = 1) → θ k = 1)
    (hp : ∀ k, θ k ^ (∏ p ∈ Pr, p) = 1)
    (V : Finset (Pl E)) (hV : ∀ w ∈ V, w ∉ S ∧ conjPlace E w ≠ w) (hV0 : V.Nonempty) (hg : Generates C V)
    (ht : ∀ t ∈ Pr, t.Prime ∧ n + 2 < t ∧ ¬ (t : ℤ) ∣ discr E ∧ ∀ w ∈ V,
      (Ideal.absNorm w.asIdeal ^ (n + 1) - 1) / (Ideal.absNorm w.asIdeal - 1) < t)
    (comm : ∀ i i', Z.T θ hθ Q i * Z.T θ hθ Q i' = Z.T θ hθ Q i' * Z.T θ hθ Q i) :
    Nontrivial (forms (jG B C).range Z.F.K θ) ∧ Module.Free O (forms (jG B C).range Z.F.K θ) ∧
    Module.Finite O (forms (jG B C).range Z.F.K θ) ∧
    CellEstimates.HeckeCongruences.AllOrNone O (Algebra.adjoin O (Set.range (Z.T θ hθ Q))) ∧
    ∀ x ∈ Algebra.adjoin O (Set.range (Z.T θ hθ Q)), IsNilpotent x → x = 0 := by
  choose ι h1 h3 using Z.ex_iota
  have hm : ∀ i x, ι i x ∈ LocalUnitarySubgroup₂ B C i.1.1 := fun i x => h1 i ▸ ⟨x, rfl⟩
  have := Z.H.top
  have nm : (Z.G1 S).Normal := by
    have : (TrivialComponentsSubgroup B C (S : Set (Pl E))ᶜ).Normal := ⟨fun x hx g => mem_trivialComponentsSubgroup_iff.2 fun u hu => by simp [mem_trivialComponentsSubgroup_iff.1 hx u hu]⟩
    exact Subgroup.normal_inf_normal _ _
  obtain ⟨τ, t1, t2, t3⟩ := coarse (Z.G1 S) Z.F.K Z.H.K_open fun g hg => (Z.H.mem_K _).2 fun u => by
    by_cases hu : u ∈ S
    · rw [Z.F.O_div u hu, ← Z.Nrd_at, MonoidHom.mem_ker.1 hg.2]; exact (map_one _).le
    · rw [mem_trivialComponentsSubgroup_iff.1 hg.1 u hu]; exact one_mem _
  have g1 : ∀ w (hw : w ∈ V), Q.g ((Z.idx w (hV w hw).1 (hV w hw).2), 1) =
      ι (Z.idx w (hV w hw).1 (hV w hw).2) (splitPlaceProjection C (Z.idx w (hV w hw).1 (hV w hw).2).1.2.1
        (Q.g ((Z.idx w (hV w hw).1 (hV w hw).2), 1))) := fun w hw =>
    Q.inj _ (Q.mem _) (hm _ _) (h3 _ _).symm
  let _ := τ
  have approx : ∀ w (hw : w ∈ V) x, Z.Nrd x = 1 → x ∈ closure {z | ∃ b, ∃ s : GL (Fin (n + 1)) (w.adicCompletion E),
      Z.unitaryReducedNorm b = 1 ∧ Matrix.det (s : Matrix (Fin (n + 1)) (Fin (n + 1)) (w.adicCompletion E)) = 1 ∧
      z = jG B C b * ι (Z.idx w (hV w hw).1 (hV w hw).2) s} := by
    intro w hw x hx
    refine t3 _ _ ?_ (hS w (hV w hw).1 (hV w hw).2 x hx)
    rintro _ ⟨γ, hγ, s, hs, t, ht, a, b, rfl⟩
    refine ⟨_, ?_, t, ht, rfl⟩
    have a := congrArg Units.val a
    have b := congrArg Units.val b
    obtain ⟨γ, rfl⟩ := (range_jG_eq_rationalPoints (B := B) (C := C)).ge hγ
    obtain ⟨s, rfl⟩ := (h1 (Z.idx w (hV w hw).1 (hV w hw).2)).ge hs
    refine ⟨γ, s, Units.ext ((algebraMap E (Ew E w)).injective ?_), ?_, rfl⟩
    · have := congrArg (fun z : (Ad E)ˣ => z.val w) (Z.Nrd_j γ)
      simp only [a] at this
      exact this.symm.trans (map_one _).symm
    · have := Z.adelicReducedNorm_apply_eq_det (Z.idx w (hV w hw).1 (hV w hw).2).1.2.1 (ι _ s)
      rw [h3, b] at this
      exact this.symm
  let A : AdelicN O Pr (n + 1) E C V B (FiniteAdelicUnitaryGroup₄ B C) := {
    central := Z.D.central, dim := Z.D.dim
    top := t1, j := jG B C
    j_inj := fun a b h => Subtype.ext (incl_inj (E := E) (congrArg (fun g : FiniteAdelicUnitaryGroup₄ B C => g.1.1) h))
    K := Z.F.K, K_open := t2, θ := θ, θ_pow := hp
    finite_cosets := range_jG_eq_rationalPoints (B := B) (C := C) ▸ Z.fc
    finite_stab := range_jG_eq_rationalPoints (B := B) (C := C) ▸ Z.fs
    I := HeckeOperatorIndex₃ Z.F × ℕ, p := fun i => Z.place θ hθ i.1, g := Q.g, J := Q.J, T := Z.T θ hθ Q
    hecke := fun i => ⟨Q.mem i, (Q.reps i).1, (Q.reps i).2, fun _ _ => rfl⟩
    comm := comm
    inv_mem := fun i => by
      obtain ⟨i', a, b⟩ := Q.inv i
      have r := Q.reps (i', i.2)
      rw [a, localUnitarySubgroup_conjPlace, b] at r
      exact ⟨Q.J (i', i.2), Z.T θ hθ Q (i', i.2), ⟨Subgroup.inv_mem _ (Q.mem i), r.1, r.2, fun _ _ => rfl⟩,
        Algebra.subset_adjoin ⟨_, rfl⟩⟩
    ι := fun w hw => ι (Z.idx w (hV w hw).1 (hV w hw).2)
    ι_inj := fun w hw => Function.LeftInverse.injective (g := splitPlaceProjection C (Z.F.ψ w (hV w hw).1))
      (h3 (Z.idx w (hV w hw).1 (hV w hw).2))
    idx := fun w hw => (Z.idx w (hV w hw).1 (hV w hw).2, 1)
    loc_eq := fun w hw => (h1 _).symm
    K_loc := fun w hw x => (Q.KL (Z.idx w (hV w hw).1 (hV w hw).2) _ (hm _ x)).trans
      ((iff_of_eq (congrArg (· ∈ SymplecticTransfer.IntegralGLSubgroup w (Fin (n + 1))) (h3 (Z.idx w (hV w hw).1 (hV w hw).2) x))).trans
        (integralGLSubgroup_range x))
    g_eq := fun w hw => ⟨_, _, (Z.idx w (hV w hw).1 (hV w hw).2).2.2.2.2, g1 w hw, by
      rw [Q.eq (Z.idx w (hV w hw).1 (hV w hw).2, 1)]
      congr 1; funext i; simp only [Nat.lt_one_iff]; rfl⟩
    Nrd := Z.Nrd, Nrd_mem := Z.Nrd_mem, reducedNorm₂ := Z.unitaryReducedNorm, Nrd_j := Z.Nrd_j
    Nrd_ι := fun w hw x y hy => Z.Nrd_loc (hV w hw).2 (hm (Z.idx w (hV w hw).1 (hV w hw).2) x) (by
      have := (Z.adelicReducedNorm_apply_eq_det _ _).trans (congrArg (fun z : GL (Fin (n + 1)) (Ew E w) => z.val.det)
        (h3 (Z.idx w (hV w hw).1 (hV w hw).2) x))
      exact (congrArg (fun z => IsIdeleSupportedAt w z y) this).mpr hy)
    Nrd_K := fun y hy hu =>
      let ⟨g, a, b⟩ := (Z.ns y (congrArg Units.val (mem_U1.1 hy))).2 hu; ⟨g, a, Units.ext b⟩
    hasse := fun a ha _ => let ⟨x, h1, h2⟩ := hK a ha; ⟨⟨x, mul_eq_one_comm.1 h1, h1⟩, Units.ext h2⟩
    approx := approx }
  obtain ⟨a, b, c, -, e⟩ := thm62G hsmall hinj hP (A.nd hV0 hg ht)
  exact ⟨a, b, c, cor64G hsmall hinj hP (A.nd hV0 hg ht), e⟩

end TameTaylorWilesSystems.SupercuspidalCongruence
end
section

open scoped NumberField TensorProduct Matrix Topology Classical Pointwise
open IsDedekindDomain NumberField AutomorphyLiftingStatement CharactersWithLocalConditions DefiniteUnitaryGroup

set_option linter.unusedSectionVars false
namespace TameTaylorWilesSystems.SupercuspidalCongruence

variable {n : ℕ} {E : Type} [Field E] [NumberField E] [IsCMField E]
  {B : Type} [DivisionRing B] [Algebra E B] [StarRing B] [StarModule E B] [FiniteDimensional E B]
  {C : AdConj E} {S : Finset (Pl E)}

theorem UnitarySetup.hyperspecial_level_inf_localGL (Z : UnitarySetup n B C S) {w : Pl E} (hw : conjPlace E w = w) : Hyp B n C w (Z.F.K ⊓ LocalUnitarySubgroup₂ B C w) := by
  have nS : w ∉ S := fun h => (Z.D.spl w h).1 hw
  refine ⟨Z.F.ψ w nS, fun x hx => ?_, fun g => ?_⟩
  · rw [← Z.F.O_spl] at hx ⊢
    have := Z.F.stab w x hx
    rwa [hw] at this
  · rw [← Z.F.O_spl]
    refine ⟨fun h => ⟨h.2, (Z.H.mem_K _).1 h.1 w⟩, fun h => ⟨(Z.H.mem_K _).2 fun u => ?_, h.1⟩⟩
    by_cases a : u = w
    · exact a ▸ h.2
    · rw [mem_Gv'.1 h.1 u a (hw.symm ▸ a)]; exact one_mem _

variable (A : UnitaryTraceComparison.Arch n (E := E) B)
noncomputable def l0 : UnitaryBaseChange.HighestWeightDatum A where
  a := 0
  anti := fun _ => antitone_const
  cj := fun _ _ => by simp
  d := fun _ => 1
  ξ := fun _ => 1
  hw := fun _ => isHighestWeightRep_one

theorem l0_rho (γ) : (l0 A).ρ γ = 1 := piHom_one _ fun _ => rfl

theorem formSpace_le (F : Frame n B C S) (H : FrameFacts F) :
    UnitaryBaseChange.AlgebraicAutomorphicForms C (l0 A) ≤ SmoothAlgebraicForms (RationalPoints B C) (UnitaryBaseChange.t1 (Γ := FiniteAdelicUnitaryGroup₄ B C) (κ := (l0 A).κ)) := by
  refine Submodule.span_le.2 fun f ⟨hf1, U, hU, hU'⟩ => Submodule.subset_span ⟨?_, ?_⟩
  · intro g hg x
    rw [← range_jG_eq_rationalPoints] at hg
    obtain ⟨γ, rfl⟩ := hg
    have := hf1 γ x
    rwa [l0_rho, Matrix.one_mulVec] at this
  · have := H.top
    have ho : IsOpen ((U ⊓ F.K : Subgroup (FiniteAdelicUnitaryGroup₄ B C)) : Set (FiniteAdelicUnitaryGroup₄ B C)) := by
      rw [Subgroup.coe_inf]; exact hU.inter H.K_open
    exact ⟨U ⊓ F.K, ho, H.K_cpt.of_isClosed_subset (Subgroup.isClosed_of_isOpen _ ho) inf_le_right,
      fun u hu => hU' u hu.1⟩

theorem const_of (F : Frame n B C S) (H : FrameFacts F) {π : Submodule ℂ (FiniteAdelicUnitaryGroup₄ B C → (l0 A).κ → ℂ)}
    (h : UnitaryBaseChange.ConstA (C := C) (l0 A) π) : Const (RationalPoints B C) UnitaryBaseChange.t1 π :=
  ⟨h.1.trans (formSpace_le A F H), h.2.1, h.2.2.1, h.2.2.2⟩

end TameTaylorWilesSystems.SupercuspidalCongruence
end
section

open scoped NumberField TensorProduct Matrix Topology Classical Pointwise
open IsDedekindDomain NumberField AutomorphyLiftingStatement CharactersWithLocalConditions DefiniteUnitaryGroup

set_option linter.unusedSectionVars false
namespace TameTaylorWilesSystems.SupercuspidalCongruence

variable {n : ℕ} {E : Type} [Field E] [NumberField E] [IsCMField E]
  {B : Type} [DivisionRing B] [Algebra E B] [StarRing B] [StarModule E B] [FiniteDimensional E B]
  {C : AdConj E} {S : Finset (Pl E)} {F : Frame n B C S}
  {ι : Type} [Fintype ι] [DecidableEq ι] {τ : FiniteAdelicUnitaryGroup₄ B C →* Matrix ι ι ℂ} {π : Submodule ℂ (FiniteAdelicUnitaryGroup₄ B C → ι → ℂ)}

theorem globχ (H : FrameFacts F) (hπ : Const (RationalPoints B C) τ π) (Tw : Finset (Pl E))
    (hTw : ∀ w ∈ Tw, ∀ w' ∈ Tw, w ≠ w' → conjPlace E w ≠ w')
    (η : ∀ w, ↥(F.K ⊓ LocalUnitarySubgroup₂ B C w) →* ℂˣ) (hη : ∀ w, IsOpen {k | η w k = 1})
    (hloc : ∀ w ∈ Tw, ∃ y ∈ π, y ≠ 0 ∧ y ∈ Iso' (act τ) (F.K ⊓ LocalUnitarySubgroup₂ B C w) (η w))
    (hfx : ∀ u, u ∉ Tw → conjPlace E u ∉ Tw → HasNonzeroFixedVector τ π (F.K ⊓ LocalUnitarySubgroup₂ B C u : Subgroup (FiniteAdelicUnitaryGroup₄ B C))) :
    ∃ f ∈ π, f ≠ 0 ∧ (∀ w ∈ Tw, f ∈ Iso' (act τ) (F.K ⊓ LocalUnitarySubgroup₂ B C w) (η w)) ∧
      ∀ k ∈ F.K ⊓ TrivialComponentsSubgroup B C (↑Tw ∪ conjPlace E '' ↑Tw), act τ k f = f := by
  have := H.top
  set T₀ : Set (Pl E) := ↑Tw ∪ conjPlace E '' ↑Tw
  have sm : ∀ f ∈ π, IsOpen {g | act τ g f = f} := fun f hf => isOpen_stabilizer_of_mem_SF (hπ.1 hf)
  obtain ⟨x, hx, x0, hfix⟩ := H.glob hπ T₀ fun u hu => hfx u (fun h => hu (.inl h))
    (fun h => hu (.inr ⟨_, h, cPl_cPl u⟩))
  have key : ∀ T' : Finset (Pl E), T' ⊆ Tw → ∃ z ∈ π, z ≠ 0 ∧
      (∀ w ∈ T', z ∈ Iso' (act τ) (F.K ⊓ LocalUnitarySubgroup₂ B C w) (η w)) ∧
      ∀ k ∈ F.K ⊓ TrivialComponentsSubgroup B C T₀, act τ k z = z := by
    intro T'
    induction T' using Finset.induction_on with
    | empty => exact fun _ => ⟨x, hx, x0, by simp, hfix⟩
    | insert w T' hw ih =>
      intro hsub
      obtain ⟨z, hz, z0, hz1, hz2⟩ := ih ((Finset.subset_insert _ _).trans hsub)
      have hwT : w ∈ Tw := hsub (Finset.mem_insert_self _ _)
      obtain ⟨y, hy, y0, hyη⟩ := hloc w hwT
      let Q : Submodule ℂ (FiniteAdelicUnitaryGroup₄ B C → ι → ℂ) :=
        (⨅ u ∈ T', Iso' (act τ) (F.K ⊓ LocalUnitarySubgroup₂ B C u) (η u)) ⊓ Iso' (act τ) (F.K ⊓ TrivialComponentsSubgroup B C T₀) 1
      have mQ : ∀ v, v ∈ Q ↔ (∀ u ∈ T', v ∈ Iso' (act τ) (F.K ⊓ LocalUnitarySubgroup₂ B C u) (η u)) ∧
          ∀ k ∈ F.K ⊓ TrivialComponentsSubgroup B C T₀, act τ k v = v := fun v => by
        simp only [Q, Submodule.mem_inf, Submodule.mem_iInf, mem_iso1]
      have inAw : ∀ u ∈ T', ∀ k ∈ LocalUnitarySubgroup₂ B C u, k ∈ TrivialComponentsSubgroup B C {w, conjPlace E w} := fun u hu k hk => by
        have hu' : u ∈ Tw := hsub (Finset.mem_insert_of_mem hu)
        have h1 : u ≠ w := fun e => hw (e ▸ hu)
        refine mem_trivialComponentsSubgroup_iff.2 fun t ht => mem_Gv'.1 hk t ?_ ?_
        · rcases ht with rfl | rfl
          · exact h1.symm
          · exact fun e => hTw w hwT u hu' h1.symm e
        · rcases ht with rfl | rfl
          · exact fun e => hTw u hu' t hwT h1 e.symm
          · exact fun e => h1 (cPl_inj e).symm
      have inAw0 : ∀ k ∈ TrivialComponentsSubgroup B C T₀, k ∈ TrivialComponentsSubgroup B C {w, conjPlace E w} := fun k hk => mem_trivialComponentsSubgroup_iff.2 fun t ht => by
        rcases ht with rfl | rfl
        · exact mem_trivialComponentsSubgroup_iff.1 hk _ (.inl hwT)
        · exact mem_trivialComponentsSubgroup_iff.1 hk _ (.inr ⟨_, hwT, rfl⟩)
      obtain ⟨z', hz', hz'Q, hz'η, z'0⟩ := combine hπ.irr sm (LocalUnitarySubgroup₂ B C w) (TrivialComponentsSubgroup B C {w, conjPlace E w}) (H.exists_trivialComponents_mul_localUnitary w)
        (H.cm w) (F.K ⊓ LocalUnitarySubgroup₂ B C w) inf_le_right (H.cptV w) (η w) (hη w) Q
        (fun a ha v hv => by
          rw [mQ] at hv ⊢
          refine ⟨fun u hu k => ?_, fun k hk => ?_⟩
          · rw [← Module.End.mul_apply, ← map_mul, ← H.cm w a ha k (inAw u hu k k.2.2), map_mul,
              Module.End.mul_apply, hv.1 u hu k, map_smul]
          · rw [← Module.End.mul_apply, ← map_mul, ← H.cm w a ha k (inAw0 k hk.2), map_mul,
              Module.End.mul_apply, hv.2 k hk])
        hz ((mQ z).2 ⟨hz1, hz2⟩) z0 hy hyη y0
      obtain ⟨h1, h2⟩ := (mQ z').1 hz'Q
      refine ⟨z', hz', z'0, fun u hu => ?_, h2⟩
      rcases Finset.mem_insert.1 hu with rfl | hu
      · exact hz'η
      · exact h1 u hu
  obtain ⟨z, hz, z0, h1, h2⟩ := key Tw le_rfl
  exact ⟨z, hz, z0, h1, h2⟩

end TameTaylorWilesSystems.SupercuspidalCongruence
end
section

open scoped NumberField TensorProduct Matrix Topology Classical Pointwise
open IsDedekindDomain NumberField AutomorphyLiftingStatement CharactersWithLocalConditions DefiniteUnitaryGroup

set_option linter.unusedSectionVars false
namespace TameTaylorWilesSystems.SupercuspidalCongruence

variable {n : ℕ} {E : Type} [Field E] [NumberField E] [IsCMField E]
  {B : Type} [DivisionRing B] [Algebra E B] [StarRing B] [StarModule E B] [FiniteDimensional E B]
  {C : AdConj E} {S : Finset (Pl E)} (Z : UnitarySetup n B C S)

theorem UnitarySetup.unit_of_K {g : FiniteAdelicUnitaryGroup₄ B C} (hg : g ∈ Z.F.K) {u : Pl E} (hu : u ∈ S) :
    Valued.v (reducedNorm₂ n (Ew E u) (prG C u g : LocalAlgebraAt B u)) = 1 := by
  have a := (Z.F.O_div u hu _).1 ((Z.H.mem_K _).1 hg u)
  have b := (Z.F.O_div u hu _).1 ((Z.H.mem_K _).1 (Subgroup.inv_mem _ hg) u)
  have c : Valued.v (reducedNorm₂ n (Ew E u) (prG C u g : LocalAlgebraAt B u)) *
      Valued.v (reducedNorm₂ n (Ew E u) (prG C u g⁻¹ : LocalAlgebraAt B u)) = 1 := by
    rw [← map_mul, ← Z.N.mul, ← Units.val_mul, ← map_mul]; simp [Z.N.one]
  exact le_antisymm a (by
    by_contra! h
    exact (mul_lt_one_of_lt_of_le h b).ne c)

variable {w : Pl E} (hw : w ∈ S) (L : LocDiv n B w)
include hw

theorem UnitarySetup.mem_O {g : FiniteAdelicUnitaryGroup₄ B C} (hg : g ∈ Z.F.K) : (prG C w g : LocalAlgebraAt B w) ∈ L.O :=
  (L.mem _).2 (Z.unit_of_K hg hw).le

theorem UnitarySetup.red_ne {g : FiniteAdelicUnitaryGroup₄ B C} (hg : g ∈ Z.F.K) : L.red ⟨_, Z.mem_O hw L hg⟩ ≠ 0 := fun h =>
  ((L.ker _).1 h).ne (Z.unit_of_K hg hw)

noncomputable def UnitarySetup.residueCharOnLevel (η : L.κ →* ℂ) {t : ℕ} (ht : 0 < t) (hη : ∀ u ≠ 0, η u ^ t = 1) : Z.F.K →* ℂˣ where
  toFun k := Units.mk0 (η (L.red ⟨_, Z.mem_O hw L k.2⟩)) fun h => by
    have := hη _ (Z.red_ne hw L k.2); rw [h, zero_pow ht.ne'] at this; exact zero_ne_one this
  map_one' := Units.ext (by
    simp only [Units.val_mk0, Units.val_one]
    rw [← map_one η, ← map_one L.red]; congr 2)
  map_mul' a b := Units.ext (by
    simp only [Units.val_mk0, Units.val_mul]
    rw [← map_mul η, ← map_mul L.red]; congr 2; exact Subtype.ext (by simp))

theorem UnitarySetup.residueCharOnLevel_apply (η : L.κ →* ℂ) {t : ℕ} (ht : 0 < t) (hη : ∀ u ≠ 0, η u ^ t = 1) (k : Z.F.K) :
    (Z.residueCharOnLevel hw L η ht hη k : ℂ) = η (L.red ⟨_, Z.mem_O hw L k.2⟩) := rfl

theorem UnitarySetup.iso_of_loc {ι : Type} [Fintype ι] [DecidableEq ι] (η : L.κ →* ℂ) {t : ℕ} (ht : 0 < t)
    (hη : ∀ u ≠ 0, η u ^ t = 1) {d : ℕ} (r : (LocalAlgebraAt B w)ˣ →* WeilDeligneTheory.Mat d ℂ) (y : Fin d → ℂ)
    (hy : ∀ (g : (LocalAlgebraAt B w)ˣ) (x : L.O), (g : LocalAlgebraAt B w) = x → L.red x ≠ 0 → r g *ᵥ y = η (L.red x) • y)
    (j : (Fin d → ℂ) →ₗ[ℂ] (FiniteAdelicUnitaryGroup₄ B C → ι → ℂ))
    (hj : ∀ g ∈ LocalUnitarySubgroup₂ B C w, ∀ y, j (r (prG C w g) *ᵥ y) = act (1 : FiniteAdelicUnitaryGroup₄ B C →* Matrix ι ι ℂ) g (j y)) :
    j y ∈ Iso' (act (1 : FiniteAdelicUnitaryGroup₄ B C →* Matrix ι ι ℂ)) (Z.F.K ⊓ LocalUnitarySubgroup₂ B C w)
      ((Z.residueCharOnLevel hw L η ht hη).comp (Subgroup.inclusion inf_le_left)) := fun k => by
  rw [← hj k k.2.2, hy _ ⟨_, Z.mem_O hw L k.2.1⟩ rfl (Z.red_ne hw L k.2.1), map_smul]
  rfl

theorem UnitarySetup.isOpen_ker_residueCharOnLevel (η : L.κ →* ℂ) {t : ℕ} (ht : 0 < t) (hη : ∀ u ≠ 0, η u ^ t = 1) {d : ℕ}
    (r : (LocalAlgebraAt B w)ˣ →* WeilDeligneTheory.Mat d ℂ) (hr : IsOpen {g | r g = 1}) (y : Fin d → ℂ) (y0 : y ≠ 0)
    (hy : ∀ (g : (LocalAlgebraAt B w)ˣ) (x : L.O), (g : LocalAlgebraAt B w) = x → L.red x ≠ 0 → r g *ᵥ y = η (L.red x) • y) :
    IsOpen {k : ↥(Z.F.K ⊓ LocalUnitarySubgroup₂ B C w) | ((Z.residueCharOnLevel hw L η ht hη).comp (Subgroup.inclusion inf_le_left)) k = 1} := by
  have := Z.H.top
  have hU : IsOpen {k : ↥(Z.F.K ⊓ LocalUnitarySubgroup₂ B C w) | r (prG C w k.1) = 1} :=
    hr.preimage ((Z.H.projectionContinuous₂ w).comp continuous_subtype_val)
  have sub : {k : ↥(Z.F.K ⊓ LocalUnitarySubgroup₂ B C w) | r (prG C w k.1) = 1} ⊆
      (((Z.residueCharOnLevel hw L η ht hη).comp (Subgroup.inclusion (inf_le_left (b := LocalUnitarySubgroup₂ B C w)))).ker :
        Set ↥(Z.F.K ⊓ LocalUnitarySubgroup₂ B C w)) := fun k hk => by
    rw [SetLike.mem_coe, MonoidHom.mem_ker]
    refine Units.ext ?_
    have := hy _ ⟨_, Z.mem_O hw L k.2.1⟩ rfl (Z.red_ne hw L k.2.1)
    rw [show r (prG C w k.1) = 1 from hk, Matrix.one_mulVec] at this
    have e : (1 - η (L.red ⟨_, Z.mem_O hw L k.2.1⟩)) • y = 0 := by rw [sub_smul, one_smul, ← this, sub_self]
    exact (sub_eq_zero.1 ((smul_eq_zero.1 e).resolve_right y0)).symm
  exact Subgroup.isOpen_of_mem_nhds _ (Filter.mem_of_superset (hU.mem_nhds (x := 1) (by simp)) sub)

end TameTaylorWilesSystems.SupercuspidalCongruence
end
section

open scoped NumberField TensorProduct Matrix Topology Classical Pointwise
open IsDedekindDomain NumberField AutomorphyLiftingStatement CharactersWithLocalConditions DefiniteUnitaryGroup

set_option linter.unusedSectionVars false
namespace TameTaylorWilesSystems.SupercuspidalCongruence

variable {n : ℕ} {E : Type} [Field E] [NumberField E] [IsCMField E]
  {B : Type} [DivisionRing B] [Algebra E B] [StarRing B] [StarModule E B] [FiniteDimensional E B]
  {C : AdConj E} {S : Finset (Pl E)} {F : Frame n B C S}
  {ι : Type} [Fintype ι] [DecidableEq ι] {τ : FiniteAdelicUnitaryGroup₄ B C →* Matrix ι ι ℂ} {π : Submodule ℂ (FiniteAdelicUnitaryGroup₄ B C → ι → ℂ)}

theorem exists_level_map_eq_integralGL (H : FrameFacts F) (Q : MinusculeHeckeData F) (i : HeckeOperatorIndex₃ F) : ∀ k ∈ SymplecticTransfer.IntegralGLSubgroup i.1.1 (Fin n),
    ∃ x ∈ F.K ⊓ LocalUnitarySubgroup₂ B C i.1.1, splitPlaceProjection C i.1.2.1 x = k := fun k hk => by
  obtain ⟨x, m, e⟩ := exists_mem_Gv_iw_eq H i.2.2.1 i.1.2.1 k
  exact ⟨x, ⟨(Q.KL i _ m).2 (e ▸ hk), m⟩, e⟩

theorem sph_ofJ (H : FrameFacts F) (Q : MinusculeHeckeData F) (hπ : Const (RationalPoints B C) τ π) (i : HeckeOperatorIndex₃ F) {σ}
    (hσ : Comp τ π i.1.2.1 σ) (h : HasNonzeroFixedVector τ π (F.K ⊓ LocalUnitarySubgroup₂ B C i.1.1 : Subgroup (FiniteAdelicUnitaryGroup₄ B C))) : σ.Sph := by
  obtain ⟨v, hv, v0, h⟩ := h
  obtain ⟨φ, -, e⟩ := H.tr hπ hσ _ inf_le_right (H.cptV _) 1 isOpen_setOf_one_hom_eq_one hv (mem_iso1.2 h)
  obtain ⟨_, ⟨a, -, y, hy, rfl⟩, u0⟩ := ex_ne v0 e
  refine ⟨y, fun e => u0 (by simp [e]), fun k hk => ?_⟩
  obtain ⟨x, hx, rfl⟩ := exists_level_map_eq_integralGL H Q i k hk
  simpa using hy ⟨x, hx⟩

theorem hasFixedVector_of_spherical (H : FrameFacts F) (Q : MinusculeHeckeData F) (i : HeckeOperatorIndex₃ F) {σ} (hσ : Comp τ π i.1.2.1 σ) (h : σ.Sph) :
    HasNonzeroFixedVector τ π (F.K ⊓ LocalUnitarySubgroup₂ B C i.1.1 : Subgroup (FiniteAdelicUnitaryGroup₄ B C)) := by
  obtain ⟨g, φ, φ0, h1, h2⟩ := hσ
  obtain ⟨y, y0, hy⟩ := h
  refine ⟨φ y, h1 y, fun e => ?_, fun k hk => by rw [← h2 k hk.2, hy _ ((Q.KL i k hk.2).1 hk.1)]⟩
  rcases g.2.2 (LinearMap.ker φ) (fun k x hx => by
    obtain ⟨a, ha, rfl⟩ := exists_mem_Gv_iw_eq H i.2.2.1 i.1.2.1 k
    rw [LinearMap.mem_ker, h2 a ha, LinearMap.mem_ker.1 hx, map_zero]) with e' | e'
  · exact y0 ((Submodule.eq_bot_iff _).1 e' y e)
  · exact φ0 (LinearMap.ker_eq_top.1 e')

theorem hecke_scalarJ (H : FrameFacts F) (Q : MinusculeHeckeData F) (hπ : Const (RationalPoints B C) τ π) (i : HeckeOperatorIndex₃ F × ℕ) {σ}
    (hσ : Comp τ π i.1.1.2.1 σ) (t : ℂ) (ht : ∀ y : σ.Y, (∀ k ∈ SymplecticTransfer.IntegralGLSubgroup i.1.1.1 (Fin n), σ.π k y = y) →
      ∑ j ∈ (Q.J i).image (splitPlaceProjection C i.1.1.2.1), σ.π j y = t • y) {v} (hv : v ∈ π)
    (h : ∀ k ∈ F.K ⊓ LocalUnitarySubgroup₂ B C i.1.1.1, act τ k v = v) : ∑ j ∈ Q.J i, act τ j v = t • v := by
  obtain ⟨φ, h2, e⟩ := H.tr hπ hσ _ inf_le_right (H.cptV _) 1 isOpen_setOf_one_hom_eq_one hv (mem_iso1.2 h)
  have hJ : ∀ j ∈ Q.J i, j ∈ LocalUnitarySubgroup₂ B C i.1.1.1 := fun j hj => by
    obtain ⟨a, ha, b, hb, rfl⟩ := (Q.reps i).1 j hj
    exact mul_mem (mul_mem ha.2 (Q.mem i)) hb.2
  clear h hv
  induction e using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨a, ha, y, hy, rfl⟩ := h
    have := ht y fun k hk => by
      obtain ⟨x, hx, rfl⟩ := exists_level_map_eq_integralGL H Q i.1 k hk
      simpa using hy ⟨x, hx⟩
    rw [Finset.sum_image fun a ha b hb => Q.inj i.1 (hJ a ha) (hJ b hb)] at this
    rw [← map_smul, ← map_smul, ← this, map_sum, map_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [h2 j (hJ j hj), ← Module.End.mul_apply, ← map_mul, H.cm _ j (hJ j hj) a ha, map_mul,
      Module.End.mul_apply]
  | zero => simp
  | add a b _ _ ha hb => simp [Finset.sum_add_distrib, ha, hb]
  | smul c a _ ha => simp only [map_smul, ← Finset.smul_sum, ha, smul_comm c]

end TameTaylorWilesSystems.SupercuspidalCongruence
end
section

open scoped NumberField TensorProduct Matrix Topology Classical Pointwise
open IsDedekindDomain NumberField AutomorphyLiftingStatement CharactersWithLocalConditions DefiniteUnitaryGroup

set_option linter.unusedSectionVars false
namespace TameTaylorWilesSystems.SupercuspidalCongruence

variable {n : ℕ} {E : Type} [Field E] [NumberField E] [IsCMField E]
  {B : Type} [DivisionRing B] [Algebra E B] [StarRing B] [StarModule E B] [FiniteDimensional E B]
  {C : AdConj E} {S : Finset (Pl E)} (Z : UnitarySetup n B C S)

structure LocalTypeData (Z : UnitarySetup n B C S) (Tw : Finset (Pl E)) where
  hS : ∀ w ∈ Tw, w ∈ S
  L : ∀ w, w ∈ Tw → LocDiv n B w
  η : ∀ w (hw : w ∈ Tw), (L w hw).κ →* ℂ
  t : Pl E → ℕ
  tpos : ∀ w ∈ Tw, 0 < t w
  hη : ∀ w (hw : w ∈ Tw), ∀ u ≠ 0, η w hw u ^ t w = 1
  d : Pl E → ℕ
  r : ∀ w, w ∈ Tw → (LocalAlgebraAt B w)ˣ →* WeilDeligneTheory.Mat (d w) ℂ
  isOpenKernel : ∀ w (hw : w ∈ Tw), IsOpen {g | r w hw g = 1}
  y : ∀ w, w ∈ Tw → Fin (d w) → ℂ
  y0 : ∀ w (hw : w ∈ Tw), y w hw ≠ 0
  hy : ∀ w (hw : w ∈ Tw), ∀ (g : (LocalAlgebraAt B w)ˣ) (x : (L w hw).O), (g : LocalAlgebraAt B w) = x → (L w hw).red x ≠ 0 →
    r w hw g *ᵥ y w hw = η w hw ((L w hw).red x) • y w hw

variable {Z} {Tw : Finset (Pl E)} (D : LocalTypeData Z Tw)

noncomputable def LocalTypeData.eta (w : Pl E) : Z.F.K →* ℂˣ :=
  if hw : w ∈ Tw then Z.residueCharOnLevel (D.hS w hw) (D.L w hw) (D.η w hw) (D.tpos w hw) (D.hη w hw) else 1

theorem LocalTypeData.eta_of (w : Pl E) (hw : w ∈ Tw) :
    D.eta w = Z.residueCharOnLevel (D.hS w hw) (D.L w hw) (D.η w hw) (D.tpos w hw) (D.hη w hw) := dif_pos hw

noncomputable def LocalTypeData.th : Z.F.K →* ℂˣ := ∏ w ∈ Tw, D.eta w

theorem LocalTypeData.eta_congr (w : Pl E) {k k' : Z.F.K} (h : prG C w k.1 = prG C w k'.1) :
    D.eta w k = D.eta w k' := by
  by_cases hw : w ∈ Tw
  · rw [D.eta_of w hw]
    apply Units.ext
    simp only [UnitarySetup.residueCharOnLevel_apply]
    have e : (⟨_, Z.mem_O (D.hS w hw) (D.L w hw) k.2⟩ : (D.L w hw).O) =
        ⟨_, Z.mem_O (D.hS w hw) (D.L w hw) k'.2⟩ := Subtype.ext (congrArg Units.val h)
    rw [e]
  · simp [LocalTypeData.eta, hw]

theorem LocalTypeData.type {ι : Type} [Fintype ι] [DecidableEq ι] (f : FiniteAdelicUnitaryGroup₄ B C → ι → ℂ)
    (hTw : ∀ w ∈ Tw, ∀ w' ∈ Tw, w ≠ w' → conjPlace E w ≠ w')
    (h1 : ∀ w ∈ Tw, f ∈ Iso' (act (1 : FiniteAdelicUnitaryGroup₄ B C →* Matrix ι ι ℂ)) (Z.F.K ⊓ LocalUnitarySubgroup₂ B C w)
      ((D.eta w).comp (Subgroup.inclusion inf_le_left)))
    (h2 : ∀ k ∈ Z.F.K ⊓ TrivialComponentsSubgroup B C (↑Tw ∪ conjPlace E '' ↑Tw), act (1 : FiniteAdelicUnitaryGroup₄ B C →* Matrix ι ι ℂ) k f = f) :
    ∀ k : Z.F.K, act (1 : FiniteAdelicUnitaryGroup₄ B C →* Matrix ι ι ℂ) k f = (D.th k : ℂ) • f := by
  have key : ∀ T' : Finset (Pl E), T' ⊆ Tw → ∀ k : Z.F.K,
      (∀ u ∈ Tw, u ∉ T' → prG C u k.1 = 1 ∧ prG C (conjPlace E u) k.1 = 1) →
      act (1 : FiniteAdelicUnitaryGroup₄ B C →* Matrix ι ι ℂ) k f = (∏ w ∈ T', (D.eta w k : ℂ)) • f := by
    intro T'
    induction T' using Finset.induction_on with
    | empty =>
      intro _ k hk
      rw [Finset.prod_empty, one_smul]
      refine h2 k ⟨k.2, mem_trivialComponentsSubgroup_iff.2 fun u hu => ?_⟩
      rcases hu with hu | ⟨v, hv, rfl⟩
      · exact (hk u hu (Finset.notMem_empty u)).1
      · exact (hk v hv (Finset.notMem_empty v)).2
    | insert w T' hw ih =>
      intro hsub k hk
      have hwT : w ∈ Tw := hsub (Finset.mem_insert_self _ _)
      obtain ⟨a, ha, hka, haK, -⟩ := Z.H.dec' w k.1
      have aK := haK k.2
      let k' : Z.F.K := ⟨k.1 * a⁻¹, Z.F.K.mul_mem k.2 (Z.F.K.inv_mem aK)⟩
      have at_u : ∀ u, u ≠ w → u ≠ conjPlace E w → prG C u a = 1 := fun u h h' => mem_Gv'.1 ha u h h'
      have kw : prG C w k'.1 = 1 := mem_trivialComponentsSubgroup_iff.1 hka w (by simp)
      have kcw : prG C (conjPlace E w) k'.1 = 1 := mem_trivialComponentsSubgroup_iff.1 hka (conjPlace E w) (by simp)
      have k'u : ∀ u, u ≠ w → u ≠ conjPlace E w → prG C u k'.1 = prG C u k.1 := fun u h h' => by
        simp [k', at_u u h h']
      have hk' : ∀ u ∈ Tw, u ∉ T' → prG C u k'.1 = 1 ∧ prG C (conjPlace E u) k'.1 = 1 := by
        intro u hu hu'
        by_cases e : u = w
        · subst e; exact ⟨kw, kcw⟩
        have hn := hk u hu (by simp [e, hu'])
        refine ⟨(k'u u e (hTw w hwT u hu (Ne.symm e)).symm).trans hn.1, ?_⟩
        refine (k'u _ (hTw u hu w hwT e) fun h => e (cPl_inj h)).trans hn.2
      have e1 : k = k' * ⟨a, aK⟩ := Subtype.ext (by simp [k'])
      have hiso := h1 w hwT ⟨a, aK, ha⟩
      rw [e1, Subgroup.coe_mul, map_mul, Module.End.mul_apply]
      change act (1 : FiniteAdelicUnitaryGroup₄ B C →* Matrix ι ι ℂ) a f = _ at hiso
      rw [hiso, map_smul, ih ((Finset.subset_insert _ _).trans hsub) k' hk', smul_smul,
        Finset.prod_insert hw]
      have eA : (((D.eta w).comp (Subgroup.inclusion inf_le_left)) ⟨a, aK, ha⟩ : ℂ) =
          D.eta w (k' * ⟨a, aK⟩) := by
        change (D.eta w ⟨a, aK⟩ : ℂ) = _
        rw [D.eta_congr w (k := ⟨a, aK⟩) (k' := k' * ⟨a, aK⟩) (by simp [Subgroup.coe_mul, map_mul, kw])]
      have eB : ∏ u ∈ T', (D.eta u k' : ℂ) = ∏ u ∈ T', (D.eta u (k' * ⟨a, aK⟩) : ℂ) := by
        refine Finset.prod_congr rfl fun u hu => ?_
        have hut : u ∈ Tw := hsub (Finset.mem_insert_of_mem hu)
        have e : u ≠ w := fun h => hw (h ▸ hu)
        rw [D.eta_congr u (k := k') (k' := k' * ⟨a, aK⟩) (by
          simp only [Subgroup.coe_mul, map_mul, at_u u e (hTw w hwT u hut (Ne.symm e)).symm, mul_one])]
      rw [eA, eB]
  intro k
  rw [key Tw le_rfl k fun u hu h => (h hu).elim, LocalTypeData.th, MonoidHom.finset_prod_apply, Units.coe_prod]

theorem LocalTypeData.eta_one (w : Pl E) (hw : w ∈ Tw) (k : Z.F.K) (h : D.r w hw (prG C w k.1) = 1) :
    D.eta w k = 1 := by
  rw [D.eta_of w hw]
  apply Units.ext
  rw [UnitarySetup.residueCharOnLevel_apply, Units.val_one]
  have := D.hy w hw _ ⟨_, Z.mem_O (D.hS w hw) (D.L w hw) k.2⟩ rfl (Z.red_ne (D.hS w hw) (D.L w hw) k.2)
  rw [h, Matrix.one_mulVec] at this
  have e : (1 - D.η w hw ((D.L w hw).red ⟨_, Z.mem_O (D.hS w hw) (D.L w hw) k.2⟩)) • D.y w hw = 0 := by
    rw [sub_smul, one_smul, ← this, sub_self]
  exact (sub_eq_zero.1 ((smul_eq_zero.1 e).resolve_right (D.y0 w hw))).symm

theorem LocalTypeData.th_open : IsOpen {k : Z.F.K | D.th k = 1} := by
  have := Z.H.top
  let U : Set Z.F.K := ⋂ w : Tw, {k | D.r w.1 w.2 (prG C w.1 k.1) = 1}
  have hU : IsOpen U := isOpen_iInter_of_finite fun w =>
    (D.isOpenKernel w.1 w.2).preimage ((Z.H.projectionContinuous₂ w.1).comp continuous_subtype_val)
  have sub : U ⊆ (D.th.ker : Set Z.F.K) := fun k hk => by
    rw [SetLike.mem_coe, MonoidHom.mem_ker, LocalTypeData.th, MonoidHom.finset_prod_apply]
    refine Finset.prod_eq_one fun w hw => D.eta_one w hw k ?_
    exact Set.mem_iInter.1 hk ⟨w, hw⟩
  exact Subgroup.isOpen_of_mem_nhds D.th.ker (Filter.mem_of_superset (hU.mem_nhds (x := 1)
    (Set.mem_iInter.2 fun w => by simp)) sub)

end TameTaylorWilesSystems.SupercuspidalCongruence
end
section

open scoped NumberField TensorProduct Matrix Topology Classical Pointwise
open IsDedekindDomain NumberField AutomorphyLiftingStatement CharactersWithLocalConditions DefiniteUnitaryGroup

set_option linter.unusedSectionVars false
namespace TameTaylorWilesSystems.SupercuspidalCongruence

variable {n : ℕ} {E : Type} [Field E] [NumberField E] [IsCMField E]
  {B : Type} [DivisionRing B] [Algebra E B] [StarRing B] [StarModule E B] [FiniteDimensional E B]
  {C : AdConj E} {S : Finset (Pl E)} {Z : UnitarySetup n B C S} {Tw : Finset (Pl E)} (D : LocalTypeData Z Tw)
  {ι : Type} [Fintype ι] [DecidableEq ι]

theorem inj_loc (Z : UnitarySetup n B C S) {w : Pl E} (hw : conjPlace E w ≠ w) {d : ℕ} (r : (LocalAlgebraAt B w)ˣ →* WeilDeligneTheory.Mat d ℂ) (hr : WeilDeligneTheory.Irred r)
    (j : (Fin d → ℂ) →ₗ[ℂ] (FiniteAdelicUnitaryGroup₄ B C → ι → ℂ)) (j0 : j ≠ 0)
    (hj : ∀ g ∈ LocalUnitarySubgroup₂ B C w, ∀ y, j (r (prG C w g) *ᵥ y) = act (1 : FiniteAdelicUnitaryGroup₄ B C →* Matrix ι ι ℂ) g (j y)) :
    Function.Injective j := by
  obtain ⟨ι', -, h1, h2, -⟩ := Z.H.iota w hw
  rw [← LinearMap.ker_eq_bot]
  rcases hr.2 (LinearMap.ker j) (fun g y hy => by
    have := hj (ι' g) (h1 ▸ ⟨g, rfl⟩) y
    rw [h2] at this
    rw [LinearMap.mem_ker, this, LinearMap.mem_ker.1 hy, map_zero]) with e | e
  · exact e
  · exact (j0 (LinearMap.ker_eq_top.1 e)).elim

theorem D_open (w : Pl E) : IsOpen {k : ↥(Z.F.K ⊓ LocalUnitarySubgroup₂ B C w) | ((D.eta w).comp (Subgroup.inclusion inf_le_left)) k = 1} := by
  by_cases hw : w ∈ Tw
  · rw [D.eta_of w hw]
    exact Z.isOpen_ker_residueCharOnLevel (D.hS w hw) (D.L w hw) (D.η w hw) (D.tpos w hw) (D.hη w hw) (D.r w hw) (D.isOpenKernel w hw)
      (D.y w hw) (D.y0 w hw) (D.hy w hw)
  · simp [LocalTypeData.eta, hw]

theorem down_vec (A : UnitaryTraceComparison.Arch n (E := E) B) (hTw : ∀ w ∈ Tw, ∀ w' ∈ Tw, w ≠ w' → conjPlace E w ≠ w')
    {π : Submodule ℂ (FiniteAdelicUnitaryGroup₄ B C → (l0 A).κ → ℂ)} (hπ : UnitaryBaseChange.ConstA (C := C) (l0 A) π)
    (hloc : ∀ w (hw : w ∈ Tw), ∃ (d : ℕ) (r : (LocalAlgebraAt B w)ˣ →* WeilDeligneTheory.Mat d ℂ) (j : (Fin d → ℂ) →ₗ[ℂ] (FiniteAdelicUnitaryGroup₄ B C → (l0 A).κ → ℂ))
      (y : Fin d → ℂ), WeilDeligneTheory.Irred r ∧ j ≠ 0 ∧ (∀ y, j y ∈ π) ∧
      (∀ g ∈ LocalUnitarySubgroup₂ B C w, ∀ y, j (r (prG C w g) *ᵥ y) = act UnitaryBaseChange.t1 g (j y)) ∧ y ≠ 0 ∧
      ∀ (g : (LocalAlgebraAt B w)ˣ) (x : (D.L w hw).O), (g : LocalAlgebraAt B w) = x → (D.L w hw).red x ≠ 0 →
        r g *ᵥ y = D.η w hw ((D.L w hw).red x) • y)
    (hfx : ∀ u, u ∉ Tw → conjPlace E u ∉ Tw → HasNonzeroFixedVector UnitaryBaseChange.t1 π (Z.F.K ⊓ LocalUnitarySubgroup₂ B C u : Subgroup (FiniteAdelicUnitaryGroup₄ B C))) :
    ∃ f ∈ π, f ≠ 0 ∧ ∀ k : Z.F.K, act (1 : FiniteAdelicUnitaryGroup₄ B C →* Matrix (l0 A).κ (l0 A).κ ℂ) k.1 f = (D.th k : ℂ) • f := by
  have hC := const_of A Z.F Z.H hπ
  obtain ⟨f, hf, f0, h1, h2⟩ := globχ Z.H hC Tw hTw (fun w => (D.eta w).comp (Subgroup.inclusion inf_le_left))
    (D_open D) (fun w hw => by
      obtain ⟨d, r, j, y, hr, j0, hjπ, hj, y0, hy⟩ := hloc w hw
      refine ⟨j y, hjπ y, fun e => y0 (inj_loc Z (Z.D.spl w (D.hS w hw)).1 r hr j j0 hj (by rw [e, map_zero])), ?_⟩
      rw [D.eta_of w hw]
      exact Z.iso_of_loc (D.hS w hw) (D.L w hw) (D.η w hw) (D.tpos w hw) (D.hη w hw) r y hy j hj) hfx
  exact ⟨f, hf, f0, D.type f hTw h1 h2⟩

end TameTaylorWilesSystems.SupercuspidalCongruence
end
section

open scoped NumberField TensorProduct Matrix Topology Classical Pointwise
open IsDedekindDomain NumberField AutomorphyLiftingStatement CharactersWithLocalConditions DefiniteUnitaryGroup
open AutomorphicRepresentationsGL (Cusp)

set_option linter.unusedSectionVars false
namespace TameTaylorWilesSystems.SupercuspidalCongruence

structure Ctx (m : ℕ) (K : Fld) [NumberField K] [IsCMField K] (T : Finset (Ideal Zb)) (t : Ideal Zb → ℕ)
    (θ : Ideal Zb → G → ℂˣ) : Type 1 where
  mp : m.Prime
  m2 : m ≠ 2
  fd : PolarisedDeformation.Fd K
  π₀ : Cusp K (Fin m)
  h₀ : PolarisedDeformation.IsWeightZeroTypedForm T t θ π₀
  B : Type
  [dr : DivisionRing B]
  [al : Algebra K B]
  [sr : StarRing B]
  [sm : StarModule K B]
  [fdB : FiniteDimensional K B]
  C : AdConj K
  S : Finset (Pl K)
  A : UnitaryTraceComparison.Arch m (E := K) B
  Z : UnitarySetup m B C S
  kn : ReducedNormSurjectiveNormOne m K B
  sa : Z.StrongApproximationAt
  Q : MinusculeHeckeData Z.F
  Tw : Finset (Pl K)
  D : LocalTypeData Z Tw
  hS : ∀ w, w ∈ S ↔ w ∈ Tw ∨ conjPlace K w ∈ Tw
  hTw : ∀ w ∈ Tw, ∀ w' ∈ Tw, w ≠ w' → conjPlace K w ≠ w'
  pl : ∀ w ∈ Tw, ∃ P ∈ T, ∃ hP : P.IsMaximal, (PolarisedDeformation.pt K P hP).v = w
  plT : ∀ P ∈ T, ∀ hP : P.IsMaximal, (PolarisedDeformation.pt K P hP).v ∈ Tw
  ht : ∀ P ∈ T, ∀ hP : P.IsMaximal, D.t (PolarisedDeformation.pt K P hP).v = t P
  lev : ∀ w (hw : w ∈ Tw) (π' : Cusp K (Fin m)) (P : Ideal Zb) (hP : P.IsMaximal), P ∈ T →
    (PolarisedDeformation.pt K P hP).v = w → PolarisedDeformation.IsUnramifiedTwistAt π' π₀ P → ∀ (d : ℕ) (r : (LocalAlgebraAt B w)ˣ →* WeilDeligneTheory.Mat d ℂ), SimpleTraceFormula.IsIrreducibleSmoothDivisionRep r →
    SimpleTraceFormula.JLs (v := w) (fun g => (r g).trace) (π'.loc w) → ∃ y ≠ 0, ∀ (g : (LocalAlgebraAt B w)ˣ) (x : (D.L w hw).O),
      (g : LocalAlgebraAt B w) = x → (D.L w hw).red x ≠ 0 → r g *ᵥ y = D.η w hw ((D.L w hw).red x) • y
  rep_jacquetLanglands : ∀ w (hw : w ∈ Tw), SimpleTraceFormula.IsIrreducibleSmoothDivisionRep (D.r w hw) ∧ SimpleTraceFormula.JLs (v := w) (fun g => (D.r w hw g).trace) (π₀.loc w)
attribute [instance] Ctx.dr Ctx.al Ctx.sr Ctx.sm Ctx.fdB

variable {m : ℕ} {K : Fld} [NumberField K] [IsCMField K] {T : Finset (Ideal Zb)} {t : Ideal Zb → ℕ} {θ : Ideal Zb → G → ℂˣ}

noncomputable def Ctx.lam (X : Ctx m K T t θ) (π : Cusp K (Fin m)) (i : HeckeOperatorIndex₃ X.Z.F × ℕ) : ℂ :=
  Classical.epsilon (IsHeckeSumScalarOnFixed (π.loc i.1.1.1) (SymplecticTransfer.IntegralGLSubgroup i.1.1.1 (Fin m)) ((X.Q.J i).image (splitPlaceProjection X.C i.1.1.2.1)))

def Ctx.EF (X : Ctx m K T t θ) (f : FiniteAdelicUnitaryGroup₄ X.B X.C → ℂ) (c : HeckeOperatorIndex₃ X.Z.F × ℕ → ℂ) : Prop :=
  f ≠ 0 ∧ (∀ γ ∈ RationalPoints X.B X.C, ∀ x, f (γ * x) = f x) ∧ (∀ x (k : X.Z.F.K), f (x * k) = X.D.th k * f x) ∧
    ∀ i x, ∑ j ∈ X.Q.J i, f (x * j) = c i * f x

def CuspFormToEigensystem : Prop := ∀ (X : Ctx m K T t θ) (π : Cusp K (Fin m)), PolarisedDeformation.IsWeightZeroTypedForm T t θ π → ∃ f, X.EF f (X.lam π)

def EigensystemToCuspForm : Prop := ∀ (X : Ctx m K T t θ) (f : FiniteAdelicUnitaryGroup₄ X.B X.C → ℂ) (c : HeckeOperatorIndex₃ X.Z.F × ℕ → ℂ), X.EF f c →
  ∃ π, PolarisedDeformation.IsWeightZeroTypedForm T t θ π ∧ ∀ i, X.lam π i = c i

def EigenformsSpan : Prop := ∀ (X : Ctx m K T t θ) (f : FiniteAdelicUnitaryGroup₄ X.B X.C → ℂ), (∀ γ ∈ RationalPoints X.B X.C, ∀ x, f (γ * x) = f x) →
  (∀ x (k : X.Z.F.K), f (x * k) = X.D.th k * f x) →
  ∃ (N : ℕ) (g : Fin N → FiniteAdelicUnitaryGroup₄ X.B X.C → ℂ) (c : Fin N → HeckeOperatorIndex₃ X.Z.F × ℕ → ℂ), f = ∑ k, g k ∧
    ∀ k, (∀ γ ∈ RationalPoints X.B X.C, ∀ x, g k (γ * x) = g k x) ∧ (∀ x (k' : X.Z.F.K), g k (x * k') = X.D.th k' * g k x) ∧
      ∀ i x, ∑ j ∈ X.Q.J i, g k (x * j) = c k i * g k x

end TameTaylorWilesSystems.SupercuspidalCongruence
end
section

open scoped NumberField TensorProduct Matrix Topology Classical Pointwise
open IsDedekindDomain NumberField AutomorphyLiftingStatement CharactersWithLocalConditions DefiniteUnitaryGroup
open AutomorphicRepresentationsGL (Cusp)
open CellEstimates.HeckeCongruences (forms Place IsHecke StabTriv DoubleCosetSpace₂)

set_option linter.unusedSectionVars false
namespace TameTaylorWilesSystems.SupercuspidalCongruence

variable {m : ℕ} {K : Fld} [NumberField K] [IsCMField K] {T : Finset (Ideal Zb)} {t : Ideal Zb → ℕ}
  {θ : Ideal Zb → G → ℂˣ} (X : Ctx m K T t θ) (M : IntermediateField ℚ ℂ) [FiniteDimensional ℚ M]
  {Pr : Finset ℕ} (hP : ∀ p ∈ Pr, p.Prime) (hPr : ∀ w ∈ X.Tw, X.D.t w ∈ Pr)

theorem Ctx.eta_pow (w : Pl K) (k : X.Z.F.K) (h : w ∈ X.Tw → X.D.t w ∣ ∏ p ∈ Pr, p) :
    (X.D.eta w k : ℂ) ^ (∏ p ∈ Pr, p) = 1 := by
  by_cases hw : w ∈ X.Tw
  · obtain ⟨c, hc⟩ := h hw
    rw [X.D.eta_of w hw, UnitarySetup.residueCharOnLevel_apply, hc, pow_mul, X.D.hη w hw _ (X.Z.red_ne (X.D.hS w hw) (X.D.L w hw) k.2),
      one_pow]
  · simp [LocalTypeData.eta, hw]

include hPr in
theorem Ctx.th_pow (k : X.Z.F.K) : (X.D.th k : ℂ) ^ (∏ p ∈ Pr, p) = 1 := by
  rw [LocalTypeData.th, MonoidHom.finset_prod_apply, Units.coe_prod, ← Finset.prod_pow]
  exact Finset.prod_eq_one fun w hw => X.eta_pow w k fun _ => Finset.dvd_prod_of_mem _ (hPr w hw)

include hP hPr in
theorem Ctx.exists_integral_levelChar : ∃ θO : X.Z.F.K →* 𝓞 (CyclotomicCompositum₂ M (∏ p ∈ Pr, p)),
    ∀ k, algebraMap _ ℂ (θO k) = X.D.th k := by
  have hN : (∏ p ∈ Pr, p) ≠ 0 := Finset.prod_ne_zero_iff.2 fun p hp => (hP p hp).ne_zero
  choose f hf using fun k : X.Z.F.K => rootOfUnity_mem_range_ringOfIntegers M hN (X.D.th k) (X.th_pow hPr k)
  refine ⟨
    { toFun := f
      map_one' := algebraMap_integers_injective₆ _ (by rw [hf, map_one, map_one, Units.val_one])
      map_mul' := fun a b => algebraMap_integers_injective₆ _ (by rw [map_mul, hf, hf, hf, map_mul, Units.val_mul]) }, hf⟩

end TameTaylorWilesSystems.SupercuspidalCongruence
end
section

open scoped NumberField TensorProduct Matrix Topology Classical Pointwise
open IsDedekindDomain NumberField AutomorphyLiftingStatement CharactersWithLocalConditions DefiniteUnitaryGroup
open AutomorphicRepresentationsGL (Cusp)
open CellEstimates.HeckeCongruences (forms Place IsHecke StabTriv DoubleCosetSpace₂ mat)

set_option linter.unusedSectionVars false
namespace TameTaylorWilesSystems.SupercuspidalCongruence

variable {m : ℕ} {K : Fld} [NumberField K] [IsCMField K] {T : Finset (Ideal Zb)} {t : Ideal Zb → ℕ}
  {θ : Ideal Zb → G → ℂˣ} (X : Ctx m K T t θ) {O : Type} [CommRing O] [IsDomain O] [Algebra O ℂ]
  (θO : X.Z.F.K →* O) (hO : ∀ k, algebraMap O ℂ (θO k) = X.D.th k) (hinj : Function.Injective (algebraMap O ℂ))

include hO hinj in
theorem Ctx.integralLevelChar_eq_one (k : X.Z.F.K) (h : ∀ w ∈ X.S, prG X.C w k.1 = 1) : θO k = 1 := by
  apply hinj
  rw [hO, map_one, LocalTypeData.th, MonoidHom.finset_prod_apply, Units.coe_prod]
  refine Finset.prod_eq_one fun w hw => ?_
  rw [X.D.eta_of w hw, UnitarySetup.residueCharOnLevel_apply]
  have e : (⟨_, X.Z.mem_O (X.D.hS w hw) (X.D.L w hw) k.2⟩ : (X.D.L w hw).O) = 1 :=
    Subtype.ext (by simp [h w (X.D.hS w hw)])
  rw [e, map_one, map_one]

theorem Ctx.finite_doubleCoset_level : Finite (DoubleCosetSpace₂ (jG X.B X.C).range X.Z.F.K) := by
  obtain ⟨Y, hY⟩ := X.Z.fc
  refine Finite.of_surjective (fun a : Y => (DoubleCoset.mk (jG X.B X.C).range X.Z.F.K a : DoubleCosetSpace₂ _ _)) fun b => ?_
  obtain ⟨γ, hγ, a, ha, k, hk, e⟩ := hY b.out
  refine ⟨⟨a, ha⟩, ?_⟩
  change DoubleCoset.mk _ _ a = b
  rw [← range_jG_eq_rationalPoints] at hγ
  rw [← CellEstimates.HeckeCongruences.mk_eq hγ a hk, ← e]; exact CompatibilityTheory.DoubleCoset.out_eq' _ _ b

theorem Ctx.stab {Pr : Finset ℕ} (hP : ∀ p ∈ Pr, p.Prime) (hp : ∀ k, θO k ^ (∏ p ∈ Pr, p) = 1)
    (hno : ∀ p ∈ Pr, m + 1 < p ∧ ¬ (p : ℤ) ∣ discr K) : StabTriv (jG X.B X.C).range X.Z.F.K θO := by
  refine stabTrivN Pr hP hp (range_jG_eq_rationalPoints (B := X.B) (C := X.C) ▸ X.Z.fs) ?_
  rintro _ ⟨b, rfl⟩ p hp'
  have := X.Z.D.central
  rw [orderOf_injective (jG X.B X.C) (fun a b h => Subtype.ext (incl_inj (E := K)
    (congrArg (fun g : FiniteAdelicUnitaryGroup₄ X.B X.C => g.1.1) h)))]
  have h := noOrder K X.B m p X.mp.pos X.Z.D.dim (hP p hp') (hno p hp').1 (hno p hp').2 (b : X.B)
  rwa [orderOf_submonoid] at h

end TameTaylorWilesSystems.SupercuspidalCongruence
end
section

open scoped NumberField TensorProduct Matrix Topology Classical Pointwise
open IsDedekindDomain NumberField AutomorphyLiftingStatement CharactersWithLocalConditions DefiniteUnitaryGroup
open AutomorphicRepresentationsGL (Cusp)
open CellEstimates.HeckeCongruences (forms Place IsHecke StabTriv DoubleCosetSpace₂ mat)

set_option linter.unusedSectionVars false
namespace TameTaylorWilesSystems.SupercuspidalCongruence

variable {m : ℕ} {K : Fld} [NumberField K] [IsCMField K] {T : Finset (Ideal Zb)} {t : Ideal Zb → ℕ}
  {θ : Ideal Zb → G → ℂˣ} (X : Ctx m K T t θ) {O : Type} [CommRing O] [IsDomain O] [Algebra O ℂ]
  (θO : X.Z.F.K →* O) (hO : ∀ k, algebraMap O ℂ (θO k) = X.D.th k) (hinj : Function.Injective (algebraMap O ℂ))

theorem isH {R : Type} [CommRing R] (φ : X.Z.F.K →* R) (hφ : ∀ k : X.Z.F.K, (∀ w ∈ X.S, prG X.C w k.1 = 1) → φ k = 1)
    (i : HeckeOperatorIndex₃ X.Z.F × ℕ) : IsHecke (X.Z.place φ hφ i.1) (X.Q.g i) (X.Q.J i) (X.Z.T φ hφ X.Q i) :=
  ⟨X.Q.mem i, (X.Q.reps i).1, (X.Q.reps i).2, fun _ _ => rfl⟩

include hO hinj
theorem Ctx.complexLevelChar_eq_one (k : X.Z.F.K) (h : ∀ w ∈ X.S, prG X.C w k.1 = 1) : thC θO k = 1 := by
  simp [thC, X.integralLevelChar_eq_one θO hO hinj k h]

theorem Ctx.complexLevelChar_eq (k : X.Z.F.K) : thC θO k = X.D.th k := hO k

theorem Ctx.mem_formsC (f : FiniteAdelicUnitaryGroup₄ X.B X.C → ℂ) : f ∈ forms (jG X.B X.C).range X.Z.F.K (thC θO) ↔
    (∀ γ ∈ RationalPoints X.B X.C, ∀ x, f (γ * x) = f x) ∧ ∀ x (k : X.Z.F.K), f (x * k) = X.D.th k * f x := by
  change ((∀ γ ∈ (jG X.B X.C).range, ∀ x, f (γ * x) = f x) ∧ ∀ x (k : X.Z.F.K), f (x * k) = thC θO k * f x) ↔ _
  rw [range_jG_eq_rationalPoints]
  simp only [X.complexLevelChar_eq θO hO hinj]

noncomputable abbrev Ctx.ComplexHeckeOperator₂ (i : HeckeOperatorIndex₃ X.Z.F × ℕ) : Module.End ℂ (forms (jG X.B X.C).range X.Z.F.K (thC θO)) :=
  X.Z.T (thC θO) (X.complexLevelChar_eq_one θO hO hinj) X.Q i

theorem Ctx.TC_apply_eq_sum_translate (i : HeckeOperatorIndex₃ X.Z.F × ℕ) (f : forms (jG X.B X.C).range X.Z.F.K (thC θO)) (x : FiniteAdelicUnitaryGroup₄ X.B X.C) :
    (X.ComplexHeckeOperator₂ θO hO hinj i f : FiniteAdelicUnitaryGroup₄ X.B X.C → ℂ) x = ∑ j ∈ X.Q.J i, (f : FiniteAdelicUnitaryGroup₄ X.B X.C → ℂ) (x * j) := rfl

noncomputable abbrev Ctx.IntegralHeckeOperator (i : HeckeOperatorIndex₃ X.Z.F × ℕ) : Module.End O (forms (jG X.B X.C).range X.Z.F.K θO) :=
  X.Z.T θO (X.integralLevelChar_eq_one θO hO hinj) X.Q i

variable [Fintype (DoubleCosetSpace₂ (jG X.B X.C).range X.Z.F.K)] [DecidableEq (DoubleCosetSpace₂ (jG X.B X.C).range X.Z.F.K)]
  (H : StabTriv (jG X.B X.C).range X.Z.F.K θO)

theorem Ctx.MC_T (i : HeckeOperatorIndex₃ X.Z.F × ℕ) : EndComplexification θO H (X.IntegralHeckeOperator θO hO hinj i) = X.ComplexHeckeOperator₂ θO hO hinj i :=
  MC_hecke θO H (isH X θO _ i) (isH X (thC θO) _ i)

omit H in
theorem Ctx.commute_complexHecke_of_eigenformsSpan (hSp : EigenformsSpan (m := m) (K := K) (T := T) (t := t) (θ := θ)) (i i' : HeckeOperatorIndex₃ X.Z.F × ℕ) :
    X.ComplexHeckeOperator₂ θO hO hinj i * X.ComplexHeckeOperator₂ θO hO hinj i' = X.ComplexHeckeOperator₂ θO hO hinj i' * X.ComplexHeckeOperator₂ θO hO hinj i := by
  ext f x
  obtain ⟨hf1, hf2⟩ := (X.mem_formsC θO hO hinj f.1).1 f.2
  obtain ⟨N, g, c, e, hg⟩ := hSp X f.1 hf1 hf2
  let hk : HeckeOperatorIndex₃ X.Z.F × ℕ → (FiniteAdelicUnitaryGroup₄ X.B X.C → ℂ) → FiniteAdelicUnitaryGroup₄ X.B X.C → ℂ := fun i h x => ∑ j ∈ X.Q.J i, h (x * j)
  have hsum : ∀ i (hs : Fin N → FiniteAdelicUnitaryGroup₄ X.B X.C → ℂ), hk i (∑ k, hs k) = ∑ k, hk i (hs k) := fun i hs => by
    funext y; simp only [hk, Finset.sum_apply]; exact Finset.sum_comm
  have hg' : ∀ i k, hk i (g k) = c k i • g k := fun i k => funext fun y => (hg k).2.2 i y
  have key : ∀ i i', (X.ComplexHeckeOperator₂ θO hO hinj i (X.ComplexHeckeOperator₂ θO hO hinj i' f) : FiniteAdelicUnitaryGroup₄ X.B X.C → ℂ) =
      ∑ k, (c k i' * c k i) • g k := by
    intro i i'
    have : (X.ComplexHeckeOperator₂ θO hO hinj i (X.ComplexHeckeOperator₂ θO hO hinj i' f) : FiniteAdelicUnitaryGroup₄ X.B X.C → ℂ) = hk i (hk i' f.1) := rfl
    rw [this, e, hsum, hsum]
    simp_rw [hg']
    have lin : ∀ (a : ℂ) (h : FiniteAdelicUnitaryGroup₄ X.B X.C → ℂ), hk i (a • h) = a • hk i h := fun a h => by
      funext y; simp [hk, Finset.mul_sum]
    simp_rw [lin, hg', smul_smul]
  change (X.ComplexHeckeOperator₂ θO hO hinj i (X.ComplexHeckeOperator₂ θO hO hinj i' f) : FiniteAdelicUnitaryGroup₄ X.B X.C → ℂ) x =
    (X.ComplexHeckeOperator₂ θO hO hinj i' (X.ComplexHeckeOperator₂ θO hO hinj i f) : FiniteAdelicUnitaryGroup₄ X.B X.C → ℂ) x
  rw [key, key]
  simp_rw [mul_comm]

include H in
theorem Ctx.commute_integralHecke_of_eigenformsSpan (hSp : EigenformsSpan (m := m) (K := K) (T := T) (t := t) (θ := θ)) (i i' : HeckeOperatorIndex₃ X.Z.F × ℕ) :
    X.IntegralHeckeOperator θO hO hinj i * X.IntegralHeckeOperator θO hO hinj i' = X.IntegralHeckeOperator θO hO hinj i' * X.IntegralHeckeOperator θO hO hinj i := by
  apply MC_inj θO H hinj
  rw [map_mul, map_mul, X.MC_T θO hO hinj H, X.MC_T θO hO hinj H, X.commute_complexHecke_of_eigenformsSpan θO hO hinj hSp]

end TameTaylorWilesSystems.SupercuspidalCongruence
end
section

open scoped NumberField TensorProduct Matrix Topology Classical Pointwise
open IsDedekindDomain NumberField AutomorphyLiftingStatement CharactersWithLocalConditions DefiniteUnitaryGroup

set_option linter.unusedSectionVars false
namespace TameTaylorWilesSystems.SupercuspidalCongruence

variable {n : ℕ} {E : Type} [Field E] [NumberField E] [IsCMField E]
  {B : Type} [DivisionRing B] [Algebra E B] [StarRing B] [StarModule E B] [FiniteDimensional E B]
  {C : AdConj E} {S : Finset (Pl E)}

theorem nonempty_unitarySetup (hn : n.Prime) (h2 : n ≠ 2) (D : Datum B n C S) (unr : UnitaryLift.Unr E) : Nonempty (UnitarySetup n B C S) := by
  have N := reducedNormStatement_holds n E B hn.pos D.central D.dim
  have L : ∀ w ∈ S, Nonempty (LocDiv n B w) := fun w hw => tDiv n E B w hn D.central D.dim N (D.div w hw)
  have hy : ∀ w, conjPlace E w = w → HypFacts n B C w := fun w hw =>
    hypU n E B C w (hn.odd_of_ne_two h2) unr N hw (D.split w fun h => (D.spl w h).1 hw)
  obtain ⟨F⟩ := tFrame n E B C S hn.pos D N L fun w hw => (hy w hw).ex
  have H := tFacts n E B C S F
  obtain ⟨⟨Q⟩, a, b⟩ := tHk n E B C S F hn.two_le D N H (tSpl n E B) L hy
  obtain ⟨c, d⟩ := tFin n E B C S F hn.pos D N H
  exact ⟨⟨F, Q, fun w hw => (L w hw).some, D, N, H, c, d, hy, a, b⟩⟩

end TameTaylorWilesSystems.SupercuspidalCongruence
end
