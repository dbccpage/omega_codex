import Gln.Functoriality.SmallRank.HeckeAlgebras.CongruenceInterpolation.Congruence
import Gln.Functoriality.SmallRank.HeckeAlgebras.TaylorWilesSystems.Lemmas
import Gln.Functoriality.SmallRank.HeckeAlgebras.TaylorWilesSystems.GaloisConjugacy
import Gln.Functoriality.SmallRank.GaloisRepresentations.TameLiftingRings.FlatnessAndPoints
import Gln.Functoriality.SmallRank.HeckeAlgebras.TaylorWilesSystems.AbstractAutomorphicData
import Gln.Functoriality.SmallRank.HeckeAlgebras.TaylorWilesSystems.TameLogarithm
import Gln.Functoriality.SmallRank.PadicGroups.ParahoricTypes.IwahoriRestriction
import Gln.Functoriality.SmallRank.HeckeAlgebras.CongruenceInterpolation.ActingAlgebra
section

open scoped Matrix Classical NumberField
open IsDedekindDomain IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing

namespace TameTaylorWilesSystems
noncomputable section
namespace CommonEigenvector₂
open IwahoriCharacters IntegralUnitriangular₂ SphericalAtGoodPlaces CgF IntegralTwistedLevel ReducedTraces IntegralEigenvalues₂ FormsBaseChangeConditions HeckeOperatorCongruence ReductionIsomorphism

theorem uniformiserDiagonal_zero {K : Type} [Field K] [NumberField K] {v : HeightOneSpectrum (𝓞 K)} {a : ℕ}
    (ϖ : (Fv v)ˣ) : uniformiserDiagonal₂ ϖ (0 : Fin a → ℤ) = 1 :=
  Units.ext (by show Matrix.diagonal _ = 1; simp)

theorem monomial_uniformiserDiagonal {K : Type} [Field K] [NumberField K] {v : HeightOneSpectrum (𝓞 K)} {a : ℕ}
    (ϖ : (Fv v)ˣ) (n : Fin a → ℤ) : Mon (uniformiserDiagonal₂ ϖ n) :=
  ⟨1, fun i j h => by
    show Matrix.diagonal _ i j = 0
    exact Matrix.diagonal_apply_ne _ (by simpa using h)⟩

variable {l : ℕ} [Fact l.Prime] {E : Cf l} {F L : Fld} [NumberField L] {T : Finset (Ideal Zb)} {a : ℕ}
  {Γ : Type} [Group Γ] {U Δ : Subgroup Γ} (D : Fac F L T a Γ U) {ι : Type} [Fintype ι] [DecidableEq ι]

theorem u_ne (hFm : TameTaylorWilesSystems.T.FormsFiniteFreeBaseChange) (hH1 : TameTaylorWilesSystems.T.H1) {τ : Γ → Matrix ι ι (OE E)} (𝒜 : Aut D Δ E τ)
    {Q : Finset (Pl L)} {b : Pl L → Fin a → ℕ} {χ : ∀ w : Pl L, Fin a → Fv w → Ql l}
    (hQ : Adm F T Q b χ) {w : Pl L} (hwQ : w ∈ Q) (hb : b w = fun i => i.val)
    (hχ1 : ∀ j y, Valued.v y = 1 → ‖χ w j y - 1‖ < 1) (hq : (Ideal.absNorm w.asIdeal : kl l) = 1)
    (ϖ : (Fv w)ˣ) (n : Fin a → ℤ) {f : Γ → ι → Ql l} (hf : f ∈ D.S Δ (fun g => (τ g).map (↑)) Q b χ)
    (hU : hkR (D.tr w (Ql l) ι) (IwahoriSubgroup₃ w a) (IwahoriSubgroup₃ w a) (chB w (fun i => i.val) (χ w)) (uniformiserDiagonal₂ ϖ n) f = 0) :
    f = 0 := by
  by_contra hf0
  obtain ⟨ft, c, hc, hft, hfb0, hfbS⟩ := scale D hFm 𝒜 hQ hf hf0
  have hχ' : ∀ j, IsTameChar w (χ w j) := (hQ.1 w hwQ).2.2.2
  have hiso := red_iso D 𝒜 hQ hwQ hχ1 hfbS
  rw [hb] at hiso
  haveI : Finite (IwahoriSubgroup₃ w a ⧸ cap (IwahoriSubgroup₃ w a) (IwahoriSubgroup₃ w a) (uniformiserDiagonal₂ ϖ n)) := (ParahoricHeckeTheory.finIdx _ w a _ _ _).1
  let ψO : Gv w a → Ol l := fun h =>
    if hh : ‖chB w (fun i : Fin a => i.val) (χ w) h‖ ≤ 1 then ⟨_, mem_padicClosureIntegers_iff_norm_le_one₂.2 hh⟩ else 0
  have hψO : ∀ h ∈ IwahoriSubgroup₃ w a, ((ψO h : Ol l) : Ql l) = chB w (fun i : Fin a => i.val) (χ w) h :=
    fun h hh => by simp only [ψO, dif_pos (norm_blockChar_eq_one hχ' hh).le]
  have hψk : ∀ h ∈ IwahoriSubgroup₃ w a, residue (Ol l) (ψO h) = (1 : Gv w a → kl l) h := fun h hh => by
    rw [Pi.one_apply, ← map_one (residue (Ol l)), res_eq_iff, hψO h hh]
    simpa using norm_blockChar_sub_one_lt_one hχ' hχ1 hh
  have h1 : hkR (D.tr w (Ol l) ι) (IwahoriSubgroup₃ w a) (IwahoriSubgroup₃ w a) ψO (uniformiserDiagonal₂ ϖ n) ft = 0 := by
    apply mapCoeff_injective₂ (Ol l).subtype Subtype.val_injective
    rw [mapCoeff_heckeOperator_character, heckeOp_congr (D.tr w (Ql l) ι) (ψ := fun h => (Ol l).subtype (ψO h))
      (ψ' := chB w (fun i : Fin a => i.val) (χ w)) (fun u hu => hψO u hu), hft, map_smul, hU, smul_zero, mapCoeff_zero]
  have h2 : hkR (D.tr w (kl l) ι) (IwahoriSubgroup₃ w a) (IwahoriSubgroup₃ w a) 1 (uniformiserDiagonal₂ ϖ n) (pf (residue (Ol l)) ft) = 0 := by
    rw [← heckeOp_congr (D.tr w (kl l) ι) (ψ := fun h => residue (Ol l) (ψO h)) (ψ' := 1)
      (fun u hu => hψk u hu), ← mapCoeff_heckeOperator_character, h1, mapCoeff_zero]
  have h3 := hH1 _ w a (kl l) (Γ → ι → kl l) (D.tr w (kl l) ι) hq (uniformiserDiagonal₂ ϖ (-n)) (uniformiserDiagonal₂ ϖ n)
    (monomial_uniformiserDiagonal _ _) (monomial_uniformiserDiagonal _ _) _ hiso
  rw [h2, map_zero, ← dia_add_eq_mul, neg_add_cancel, uniformiserDiagonal_zero, heckeOp_one _ hiso] at h3
  exact hfb0 h3.symm

theorem exists_common_eigenvector₃ (hFm : TameTaylorWilesSystems.T.FormsFiniteFreeBaseChange) (hH1 : TameTaylorWilesSystems.T.H1) {τ : Γ → Matrix ι ι (OE E)} (𝒜 : Aut D Δ E τ)
    {Q : Finset (Pl L)} {b : Pl L → Fin a → ℕ} {χ : ∀ w : Pl L, Fin a → Fv w → Ql l}
    (hQ : Adm F T Q b χ) {w : Pl L} (hwQ : w ∈ Q) (hb : b w = fun i => i.val)
    (hχ1 : ∀ j y, Valued.v y = 1 → ‖χ w j y - 1‖ < 1) (hq : (Ideal.absNorm w.asIdeal : kl l) = 1)
    {ϖ : (Fv w)ˣ} (hϖ : Unif ϖ) (x : 𝒜.X)
    (hocc : 𝒜.V x ⊓ D.S Δ (fun g => (τ g).map (↑)) Q b χ ≠ ⊥) :
    ∃ f ∈ 𝒜.V x ⊓ D.S Δ (fun g => (τ g).map (↑)) Q b χ, f ≠ 0 ∧ ∃ u : ℕ → Ql l, ∀ j ≤ a, u j ≠ 0 ∧
      hkR (D.tr w (Ql l) ι) (IwahoriSubgroup₃ w a) (IwahoriSubgroup₃ w a) (chB w (fun i => i.val) (χ w)) (diagonalPowerOnSet ϖ (firstS a j)) f =
        u j • f := by
  set W := 𝒜.V x ⊓ D.S Δ (fun g => (τ g).map (↑)) Q b χ with hWdef
  have hw := (hQ.1 w hwQ).1
  have hχ' : ∀ j, IsTameChar w (χ w j) := (hQ.1 w hwQ).2.2.2
  obtain ⟨d, bs, ⟨-, hsp⟩, -⟩ := span_residue_basis_eq_algebraicForms D hFm 𝒜 hQ
  have hfd : FiniteDimensional (Ql l) (D.S Δ (fun g => (τ g).map (↑)) Q b χ) := by
    rw [← hsp]; exact FiniteDimensional.span_of_finite _ (Set.finite_range _)
  haveI : FiniteDimensional (Ql l) W := Submodule.finiteDimensional_of_le inf_le_right
  have h1τ : ((τ 1).map ((↑) : OE E → Ql l)) = 1 := by simp [𝒜.rep.1]
  have hinvτ : ∀ w, Gd F T w → ∀ g h, (τ (g * D.i w h)).map ((↑) : OE E → Ql l) = (τ g).map (↑) :=
    fun w hw g h => by simp only [𝒜.inv w hw g h]
  have hiso : ∀ f ∈ D.S Δ (fun g => (τ g).map (↑)) Q b χ,
      f ∈ Iso (D.tr w (Ql l) ι) (IwahoriSubgroup₃ w a) (chB w (fun i => i.val) (χ w)) := fun f hf => by
    have := S_le_Iso_at D h1τ hinvτ hQ hwQ hf
    rwa [hb] at this
  let n : Fin (a + 1) → Fin a → ℤ := fun j i => if i ∈ firstS a j then 1 else 0
  have hn : ∀ j, Antitone (n j) := fun j i i' h => by
    have := Fin.le_def.1 h
    simp only [n, firstS, Finset.mem_filter, Finset.mem_univ, true_and]
    split_ifs <;> omega
  let Uop : Fin (a + 1) → Module.End (Ql l) (Γ → ι → Ql l) := fun j =>
    hkR (D.tr w (Ql l) ι) (IwahoriSubgroup₃ w a) (IwahoriSubgroup₃ w a) (chB w (fun i => i.val) (χ w)) (uniformiserDiagonal₂ ϖ (n j))
  have hmaps : ∀ j, ∀ f ∈ W, Uop j f ∈ W := fun j f hf => by
    haveI : Finite (IwahoriSubgroup₃ w a ⧸ cap (IwahoriSubgroup₃ w a) (IwahoriSubgroup₃ w a) (uniformiserDiagonal₂ ϖ (n j))) := (ParahoricHeckeTheory.finIdx _ w a _ _ _).1
    refine ⟨tr_sub D w (𝒜.V x) (fun h f hf => 𝒜.stab x w hw h f hf) _ _ _ hf.1, ?_⟩
    refine TaylorWilesLevels.hkS a F L T Γ U Δ D ι (Ql l) _ Q b χ w (IwahoriSubgroup₃ w a) _ (uniformiserDiagonal₂ ϖ (n j)) ParahoricHeckeTheory.finIdx
      ⟨h1τ, fun x hx y hy => by simp only [𝒜.rep.2 x hx y hy, map_coe_matrix_mul]⟩ hinvτ hQ hw
      (fun w' hw' hne => hQ.2 w hwQ w' hw' (Ne.symm hne)) (fun _ => ⟨by rw [hb], by rw [hb]⟩)
      (fun h => absurd hwQ h) ?_ f hf.2
    exact ((ParahoricHeckeTheory.finIdx _ w a (fun i => i.val) (fun i => i.val) 1).2.2 (Ql l) a (χ w) hχ').2.2 ϖ (n j)
  let fo : Fin (a + 1) → Module.End (Ql l) W := fun j => (Uop j).restrict (hmaps j)
  have hcomm : ∀ j k, Commute (fo j) (fo k) := fun j k => by
    refine LinearMap.ext fun v => Subtype.ext ?_
    show Uop j (Uop k v) = Uop k (Uop j v)
    have h1 := (TameTaylorWilesSystems.uComm ParahoricHeckeTheory.finIdx _ w a (Ql l) (Γ → ι → Ql l) (D.tr w (Ql l) ι) (χ w) ϖ (n j) (n k)
      hχ' hϖ (hn j) (hn k) v (hiso v v.2.2)).2
    have h2 := (TameTaylorWilesSystems.uComm ParahoricHeckeTheory.finIdx _ w a (Ql l) (Γ → ι → Ql l) (D.tr w (Ql l) ι) (χ w) ϖ (n k) (n j)
      hχ' hϖ (hn k) (hn j) v (hiso v v.2.2)).2
    simp only [Uop]
    rw [h1, h2, add_comm]
  haveI : Nontrivial W := Submodule.nontrivial_iff_ne_bot.2 hocc
  obtain ⟨v, hv0, hv⟩ := TaylorWilesLevels.commonEig (Ql l) W (Fin (a + 1)) fo hcomm inferInstance
  choose cc hcc using hv
  refine ⟨v, v.2, fun h => hv0 (Subtype.ext h), fun j => if h : j < a + 1 then cc ⟨j, h⟩ else 1,
    fun j hj => ?_⟩
  have hj' : j < a + 1 := by omega
  simp only [dif_pos hj']
  have heq : Uop ⟨j, hj'⟩ v = cc ⟨j, hj'⟩ • (v : Γ → ι → Ql l) := congrArg Subtype.val (hcc ⟨j, hj'⟩)
  refine ⟨fun h0 => hv0 (Subtype.ext ?_), heq⟩
  have hz : Uop ⟨j, hj'⟩ v = 0 := by rw [heq, h0, zero_smul]
  exact u_ne D hFm hH1 𝒜 hQ hwQ hb hχ1 hq ϖ (n ⟨j, hj'⟩) v.2.2 hz
end CommonEigenvector₂
end
end TameTaylorWilesSystems
end
section

open scoped Matrix Classical NumberField
open IsDedekindDomain IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing

namespace TameTaylorWilesSystems
noncomputable section
namespace IwahoriLevelPoints₂
open IwahoriCharacters IntegralUnitriangular₂ SphericalAtGoodPlaces CgF IntegralTwistedLevel ReducedTraces IntegralEigenvalues₂ FormsBaseChangeConditions HeckeOperatorCongruence ReductionIsomorphism CommonEigenvector₂ TypeIdealGenerators

theorem algebraicForms_antitone_level {Γ : Type} [Group Γ] {A : Type} [CommRing A] {ι : Type} [Fintype ι] [DecidableEq ι]
    {Δ U U' : Subgroup Γ} {τ τ' : Γ → Matrix ι ι A} (hU : U' ≤ U) (h : ∀ u ∈ U', τ u = τ' u) :
    AlgebraicForms₃ Δ U τ ≤ AlgebraicForms₃ Δ U' τ' := fun f hf =>
  ⟨hf.1, fun u hu x => h u hu ▸ hf.2 u (hU hu) x⟩

theorem iwahoriSubgroup_le_parahoric {L : Fld} [NumberField L] {a : ℕ} (w : Pl L) {b : Fin a → ℕ} (hb : Monotone b) :
    IwahoriSubgroup₃ w a ≤ Par w b := fun h hh => by
  rw [(ParahoricHeckeTheory.finIdx _ w a (fun i => i.val) (fun i => i.val) 1).2.1] at hh
  rw [(ParahoricHeckeTheory.finIdx _ w a b b 1).2.1]
  refine ⟨hh.1, fun i j hij => hh.2 i j ?_⟩
  by_contra hc
  exact absurd (hb (Fin.le_def.2 (not_lt.1 hc))) (not_le.2 hij)

variable {l : ℕ} [Fact l.Prime] {E : Cf l} {F L : Fld} [NumberField L] {T : Finset (Ideal Zb)} {a : ℕ}
  {Γ : Type} [Group Γ] {U Δ : Subgroup Γ} (D : Fac F L T a Γ U) {ι : Type} [Fintype ι] [DecidableEq ι]

theorem parahoricForms_le_iwahoriForms (hBlk : ParahoricCharacters.IwahoriBlockCharacter) {A : Type} [CommRing A] {τ : Γ → Matrix ι ι A} {w : Pl L}
    {b : Pl L → Fin a → ℕ} (hb : ∀ i, b w i < a) (hmono : Monotone (b w)) {χ χ' : ∀ w : Pl L, Fin a → Fv w → A}
    (hχ : ∀ j, IsTameChar w (χ w j)) (hχ' : χ' w = fun i => χ w ⟨b w i, hb i⟩) :
    D.S Δ τ {w} b χ ≤ D.S Δ τ {w} (fun _ => fun i => i.val) χ' := by
  refine algebraicForms_antitone_level (fun g hg => ?_) (fun g hg => ?_)
  · rw [mem_lev] at hg ⊢
    refine ⟨hg.1, fun w' hw' => ?_⟩
    rw [Finset.mem_singleton] at hw'; subst hw'
    exact iwahoriSubgroup_le_parahoric w' hmono (hg.2 w' (Finset.mem_singleton_self _))
  · rw [mem_lev] at hg
    simp only [Finset.prod_singleton]
    rw [hχ']
    congr 1
    have hp : D.p w g⁻¹ ∈ IwahoriSubgroup₃ w a := by
      rw [map_inv]; exact Subgroup.inv_mem _ (hg.2 w (Finset.mem_singleton_self _))
    exact hBlk _ w a (b w) hb A (χ w) hmono hχ _ hp

theorem point (hFm : TameTaylorWilesSystems.T.FormsFiniteFreeBaseChange) (hH1 : TameTaylorWilesSystems.T.H1) (hBlk : ParahoricCharacters.IwahoriBlockCharacter) {τ : Γ → Matrix ι ι (OE E)}
    (𝒜 : Aut D Δ E τ) {w : Pl L} {P : Ideal Zb} (hw : Gd F T w) (hP : Ov w P) {b : Pl L → Fin a → ℕ}
    (hb : ∀ i, b w i < a) (hmono : Monotone (b w)) {χ : ∀ w : Pl L, Fin a → Fv w → Ql l}
    (hχ : ∀ j, IsTameChar w (χ w j)) (hχ1 : ∀ j y, Valued.v y = 1 → ‖χ w j y - 1‖ < 1)
    (hreg : ∀ i j, b w i ≠ b w j → ∃ y, Valued.v y = 1 ∧ χ w ⟨b w i, hb i⟩ y ≠ χ w ⟨b w j, hb j⟩ y)
    (hq : (Ideal.absNorm w.asIdeal : kl l) = 1) (x : 𝒜.X) (hocc : 𝒜.OccursAtLevel₂ {w} b χ x) :
    ∀ g ∈ Ine P ⊓ Gal L, tyI (fun j : Fin a => (Finset.univ.filter fun i => b w i = j).card)
      (fun j => χ w j (rc w P g)) (gen (𝒜.r x) g).val = ⊥ := by
  obtain ⟨ϖ, hϖ⟩ := IntegralEigenvalues₂.exists_unif w
  let b' : Pl L → Fin a → ℕ := fun _ => fun i => i.val
  let χ' : ∀ w' : Pl L, Fin a → Fv w' → Ql l := fun w' i => χ w' ⟨b w' i % a, Nat.mod_lt _ (Fin.pos i)⟩
  have hχ'w : χ' w = fun i => χ w ⟨b w i, hb i⟩ := by
    funext i; simp only [χ', Nat.mod_eq_of_lt (hb i)]
  have hQ : Adm F T {w} b χ := ⟨fun w' hw' => by
      rw [Finset.mem_singleton] at hw'; subst hw'; exact ⟨hw, hmono, hb, hχ⟩,
    fun w1 h1 w2 h2 hne => absurd ((Finset.mem_singleton.1 h1).trans (Finset.mem_singleton.1 h2).symm) hne⟩
  have hQ' : Adm F T {w} b' χ' := ⟨fun w' hw' => by
      rw [Finset.mem_singleton] at hw'; subst hw'
      rw [hχ'w]; exact ⟨hw, fun i j h => h, fun i => i.2, fun j => hχ _⟩,
    fun w1 h1 w2 h2 hne => absurd ((Finset.mem_singleton.1 h1).trans (Finset.mem_singleton.1 h2).symm) hne⟩
  have hle := parahoricForms_le_iwahoriForms D (Δ := Δ) (τ := fun g => (τ g).map (↑)) hBlk hb hmono hχ hχ'w
  have hocc' : 𝒜.V x ⊓ D.S Δ (fun g => (τ g).map (↑)) {w} b' χ' ≠ ⊥ := by
    obtain ⟨f, hf, hf0⟩ := (Submodule.ne_bot_iff _).1 hocc
    exact (Submodule.ne_bot_iff _).2 ⟨f, ⟨hf.1, hle hf.2⟩, hf0⟩
  obtain ⟨f, hf, hf0, u, hu⟩ := exists_common_eigenvector₃ D hFm hH1 𝒜 hQ' (Finset.mem_singleton_self w) rfl
    (fun j y hy => by rw [hχ'w]; exact hχ1 _ y hy) hq hϖ x hocc'
  rw [hχ'w] at hu
  have h1τ : ((τ 1).map ((↑) : OE E → Ql l)) = 1 := by simp [𝒜.rep.1]
  have hinvτ : ∀ w, Gd F T w → ∀ g h, (τ (g * D.i w h)).map ((↑) : OE E → Ql l) = (τ g).map (↑) :=
    fun w hw g h => by simp only [𝒜.inv w hw g h]
  have hpar : 𝒜.V x ⊓ Iso (D.tr w (Ql l) ι) (Par w (b w)) (chB w (b w) (χ w)) ≠ ⊥ := by
    obtain ⟨f0, hf0m, hf00⟩ := (Submodule.ne_bot_iff _).1 hocc
    exact (Submodule.ne_bot_iff _).2 ⟨f0, ⟨hf0m.1,
      S_le_Iso_at D h1τ hinvτ hQ (Finset.mem_singleton_self w) hf0m.2⟩, hf00⟩
  have hfI : f ∈ 𝒜.V x ⊓ Iso (D.tr w (Ql l) ι) (IwahoriSubgroup₃ w a)
      (chB w (fun i => i.val) fun i => χ w ⟨b w i, hb i⟩) := by
    have := S_le_Iso_at D h1τ hinvτ hQ' (Finset.mem_singleton_self w) hf.2
    rw [hχ'w] at this
    exact ⟨hf.1, this⟩
  have hps := 𝒜.ps x w P ϖ (b w) hb (χ w) u hw hP hϖ hmono hχ hreg hpar f hfI hf0 hu
  obtain ⟨X, hX, -⟩ := hps
  intro g hg
  refine TypeIdealGenerators.typeIdeal_eq_bot_of_conj_diagonal (fun i => (⟨b w i, hb i⟩ : Fin a)) (fun j => χ w j (rc w P g)) _
    (fun j => ?_) _ X (hX g hg)
  congr 1; ext i; simp [Fin.ext_iff]
end IwahoriLevelPoints₂
end
end TameTaylorWilesSystems
end
section

open scoped Matrix Classical NumberField
open IsDedekindDomain IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing

namespace TameTaylorWilesSystems
noncomputable section
namespace RootOfUnityEvaluation
open ReducedTraces

variable {l : ℕ} [Fact l.Prime]

def evR (hG : ParahoricCharacters.GroupRingEvalHom) (E : Cf l) (K : ℕ) {ζ : Ql l} (hζ : ζ ^ (l ^ K) = 1) : PolarisedDeformation.DiamondGroupRing E 1 K →+* Ql l where
  toFun := ParahoricCharacters.ev E K ζ
  map_one' := (hG l E K ζ hζ).1
  map_mul' x y := ((hG l E K ζ hζ).2 x y).2
  map_zero' := by simp [ParahoricCharacters.ev]
  map_add' x y := ((hG l E K ζ hζ).2 x y).1

theorem groupRingEval_apply (hG : ParahoricCharacters.GroupRingEvalHom) (E : Cf l) (K : ℕ) {ζ : Ql l} (hζ : ζ ^ (l ^ K) = 1) (x : PolarisedDeformation.DiamondGroupRing E 1 K) :
    evR hG E K hζ x = ParahoricCharacters.ev E K ζ x := rfl

theorem ev_single (E : Cf l) (K : ℕ) (ζ : Ql l) (m : Fin 1 → ZMod (l ^ K)) (o : OE E) :
    ParahoricCharacters.ev E K ζ (AddMonoidAlgebra.single m o) = (o : Ql l) * ζ ^ (m 0).val := by
  simp [ParahoricCharacters.ev]

theorem ev_algebraMap (E : Cf l) (K : ℕ) (ζ : Ql l) (o : OE E) :
    ParahoricCharacters.ev E K ζ (algebraMap (OE E) (PolarisedDeformation.DiamondGroupRing E 1 K) o) = o := by
  rw [AddMonoidAlgebra.coe_algebraMap, Function.comp_apply, ev_single]; simp

theorem norm_root {ζ : Ql l} {n : ℕ} (hn : 0 < n) (hζ : ζ ^ n = 1) : ‖ζ‖ = 1 := by
  have := congrArg norm hζ
  rw [norm_pow, norm_one] at this
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) hn.ne').1 this

theorem root_close {K : ℕ} {ζ : Ql l} (hζ : ζ ^ (l ^ K) = 1) : ‖ζ - 1‖ < 1 := by
  have hl := (Fact.out : l.Prime).pos
  have h1 : ‖ζ‖ = 1 := norm_root (pow_pos hl K) hζ
  let z : Ol l := ⟨ζ, mem_padicClosureIntegers_iff_norm_le_one₂.2 h1.le⟩
  have hz : residue (Ol l) z ^ (l ^ K) = 1 := by
    rw [← map_pow]; convert map_one (residue (Ol l)); exact Subtype.ext hζ
  have h2 : (residue (Ol l) z - 1) ^ (l ^ K) = 0 := by rw [sub_pow_char_pow, hz, one_pow, sub_self]
  have h3 : residue (Ol l) z = residue (Ol l) 1 := by
    rw [map_one]; exact sub_eq_zero.1 (pow_eq_zero_iff (pow_pos hl K).ne' |>.1 h2)
  have := (res_eq_iff z 1).1 h3
  simpa using this

theorem root_pow_close {K : ℕ} {ζ : Ql l} (hζ : ζ ^ (l ^ K) = 1) (m : ℕ) : ‖ζ ^ m - 1‖ < 1 :=
  root_close (K := K) (by rw [← pow_mul, mul_comm, pow_mul, hζ, one_pow])

theorem norm_sum_lt {ι : Type} (s : Finset ι) (f : ι → Ql l) (h : ∀ i ∈ s, ‖f i‖ < 1) :
    ‖∑ i ∈ s, f i‖ < 1 := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt (h i (Finset.mem_insert_self i s))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj)))

theorem ev_close (E : Cf l) (K : ℕ) {ζ : Ql l} (hζ : ζ ^ (l ^ K) = 1) (x : PolarisedDeformation.DiamondGroupRing E 1 K) :
    ‖ParahoricCharacters.ev E K ζ x - ((PolarisedDeformation.aug E 1 K x : OE E) : Ql l)‖ < 1 := by
  have haug : ((PolarisedDeformation.aug E 1 K x : OE E) : Ql l) = ParahoricCharacters.ev E K 1 x := by
    simp [PolarisedDeformation.aug, AddMonoidAlgebra.lift_apply, ParahoricCharacters.ev, Finsupp.sum]
  rw [haug]
  simp only [ParahoricCharacters.ev, Finsupp.sum, ← Finset.sum_sub_distrib]
  refine norm_sum_lt _ _ fun m _ => ?_
  rw [one_pow, mul_one, ← mul_sub_one, norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (LocalLiftingRing.mem_coefficientRing_iff.1 (x.coeff m).2).2).trans_lt
    (root_pow_close hζ _)

theorem norm_ev_le (E : Cf l) (K : ℕ) {ζ : Ql l} (hζ : ζ ^ (l ^ K) = 1) (x : PolarisedDeformation.DiamondGroupRing E 1 K) :
    ‖ParahoricCharacters.ev E K ζ x‖ ≤ 1 := by
  have h1 := ev_close E K hζ x
  have h2 := (LocalLiftingRing.mem_coefficientRing_iff.1 (PolarisedDeformation.aug E 1 K x).2).2
  have := IsUltrametricDist.norm_add_le_max (ParahoricCharacters.ev E K ζ x - ((PolarisedDeformation.aug E 1 K x : OE E) : Ql l))
    ((PolarisedDeformation.aug E 1 K x : OE E) : Ql l)
  rw [sub_add_cancel] at this
  exact this.trans (max_le h1.le h2)
end RootOfUnityEvaluation
end
end TameTaylorWilesSystems
end
section

open scoped Matrix Classical NumberField
open IsDedekindDomain IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing

namespace TameTaylorWilesSystems.RootOfUnityCharacter₂
noncomputable section
variable {l : ℕ} [Fact l.Prime]

theorem norm_root {x : Ql l} {M : ℕ} (hM : M ≠ 0) (h : x ^ M = 1) : ‖x‖ = 1 := by
  have := congrArg norm h
  rw [norm_pow, norm_one] at this
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) hM).1 this

theorem close_one {x : Ql l} {N : ℕ} (h : x ^ (l ^ N) = 1) : ‖x - 1‖ < 1 := by
  have hl : l ^ N ≠ 0 := pow_ne_zero _ (Fact.out : l.Prime).ne_zero
  have hx := norm_root hl h
  let y : Ol l := ⟨x, mem_padicClosureIntegers_iff_norm_le_one₂.2 hx.le⟩
  have hy : y ^ (l ^ N) = 1 := Subtype.ext (by simpa [y] using h)
  have h1 : residue (Ol l) y ^ (l ^ N) = 1 := by rw [← map_pow, hy, map_one]
  have h2 : (residue (Ol l) y - 1) ^ (l ^ N) = 0 := by
    rw [sub_pow_char_pow, h1, one_pow, sub_self]
  have h3 : residue (Ol l) (y - 1) = 0 := by
    rw [map_sub, map_one]; exact pow_eq_zero_iff hl |>.1 h2
  simpa [y] using (res_iff.1 h3)

theorem exists_chi {L : Fld} [NumberField L] (w : Pl L) (a N : ℕ) (ha : a ≤ l ^ N)
    (hd : l ^ N ∣ Ideal.absNorm w.asIdeal - 1) :
    ∃ χ : Fin a → Fv w → Ql l, (∀ j, IsTameChar w (χ j)) ∧
      (∀ j y, Valued.v y = 1 → ‖χ j y - 1‖ < 1) ∧
      ∀ i j, i ≠ j → ∃ y, Valued.v y = 1 ∧ χ i y ≠ χ j y := by
  have hl : 0 < l ^ N := pow_pos (Fact.out : l.Prime).pos _
  haveI : NeZero (l ^ N) := ⟨hl.ne'⟩
  obtain ⟨lg, hadd, hone, hsurj⟩ := TaylorWilesLevels.tameLog L w (l ^ N) hl hd
  haveI : NeZero ((l ^ N : ℕ) : Ql l) := ⟨by exact_mod_cast hl.ne'⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (Ql l) (l ^ N)
  let e : ZMod (l ^ N) → Ql l := fun c => ζ ^ c.val
  have he0 : e 0 = 1 := by simp [e]
  have hadd' : ∀ c c', e (c + c') = e c * e c' := fun c c' => by
    simp only [e]
    rw [ZMod.val_add, ← pow_add, pow_eq_pow_mod (c.val + c'.val) hζ.pow_eq_one]
  have hnat : ∀ n : ℕ, e n = ζ ^ n := fun n => by
    simp only [e]
    rw [ZMod.val_natCast, ← pow_eq_pow_mod n hζ.pow_eq_one]
  have hroot : ∀ c, e c ^ (l ^ N) = 1 := fun c => by
    simp only [e]; rw [← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow]
  refine ⟨fun j y => e (lg y) ^ j.val, fun j => ⟨?_, ?_, ?_⟩, fun j y _ => ?_, fun i j hij => ?_⟩
  · have : lg 1 = 0 := hone 1 (by simp)
    simp [this, he0]
  · intro x y hx hy
    simp only [hadd x y hx hy, hadd', mul_pow]
  · intro x hx
    simp [hone x hx, he0]
  · refine close_one (N := N) ?_
    rw [← pow_mul, mul_comm, pow_mul, hroot, one_pow]
  · obtain ⟨y, hy, hy1⟩ := hsurj 1
    refine ⟨y, hy, ?_⟩
    have h1 : e (lg y) = ζ := by
      rw [hy1]; simpa using hnat 1
    simp only [h1]
    intro h
    exact hij (Fin.ext (hζ.pow_inj (lt_of_lt_of_le i.2 ha) (lt_of_lt_of_le j.2 ha) h))
end
end TameTaylorWilesSystems.RootOfUnityCharacter₂
end
section

open scoped Matrix Classical NumberField
open IsDedekindDomain IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing

namespace TameTaylorWilesSystems.CongruenceKernel
noncomputable section
open IwahoriCharacters IntegralUnitriangular₂ SphericalAtGoodPlaces CgF IntegralTwistedLevel ReducedTraces IntegralEigenvalues₂ FormsBaseChangeConditions HeckeOperatorCongruence ReductionIsomorphism CommonEigenvector₂

section kill
variable {l : ℕ} [Fact l.Prime] {Γ ι X : Type}

def IsIntegralPreservingOperator (W : X → Submodule (Ql l) (Γ → ι → Ql l)) (v : Γ → ι → kl l)
    (P : Module.End (Ql l) (Γ → ι → Ql l)) : Prop :=
  (∀ x, ∀ f ∈ W x, P f ∈ W x) ∧ ∃ (PO : Module.End (Ol l) (Γ → ι → Ol l))
    (PK : Module.End (kl l) (Γ → ι → kl l)) (c : kl l), c ≠ 0 ∧
    (∀ g, pf (Ol l).subtype (PO g) = P (pf (Ol l).subtype g)) ∧
    (∀ g, pf (residue (Ol l)) (PO g) = PK (pf (residue (Ol l)) g)) ∧ PK v = c • v

variable {W : X → Submodule (Ql l) (Γ → ι → Ql l)} {v : Γ → ι → kl l}

theorem Kp_one_holds : IsIntegralPreservingOperator W v 1 :=
  ⟨fun _ _ h => h, 1, 1, 1, one_ne_zero, fun _ => rfl, fun _ => rfl, by simp⟩

theorem Kp_mul_of_Kp {P P' : Module.End (Ql l) (Γ → ι → Ql l)} (h : IsIntegralPreservingOperator W v P) (h' : IsIntegralPreservingOperator W v P') :
    IsIntegralPreservingOperator W v (P * P') := by
  obtain ⟨s, PO, PK, c, hc, hQ, hK, hv⟩ := h
  obtain ⟨s', PO', PK', c', hc', hQ', hK', hv'⟩ := h'
  refine ⟨fun x f hf => s x _ (s' x f hf), PO * PO', PK * PK', c * c', mul_ne_zero hc hc',
    fun g => ?_, fun g => ?_, ?_⟩
  · simp only [Module.End.mul_apply, hQ, hQ']
  · simp only [Module.End.mul_apply, hK, hK']
  · simp only [Module.End.mul_apply, hv', map_smul, hv, smul_smul, mul_comm c c']

theorem Kp_sub_smul_one_of_residue_ne {AO : Module.End (Ol l) (Γ → ι → Ol l)} {AQ : Module.End (Ql l) (Γ → ι → Ql l)}
    {AK : Module.End (kl l) (Γ → ι → kl l)} (hs : ∀ x, ∀ f ∈ W x, AQ f ∈ W x)
    (hQ : ∀ g, pf (Ol l).subtype (AO g) = AQ (pf (Ol l).subtype g))
    (hK : ∀ g, pf (residue (Ol l)) (AO g) = AK (pf (residue (Ol l)) g)) {u : kl l}
    (hv : AK v = u • v) (co : Ol l) (hco : residue (Ol l) co ≠ u) :
    IsIntegralPreservingOperator W v (AQ - ((co : Ql l)) • 1) := by
  refine ⟨fun x f hf => ?_, AO - co • 1, AK - residue (Ol l) co • 1, u - residue (Ol l) co,
    sub_ne_zero.2 hco.symm, fun g => ?_, fun g => ?_, ?_⟩
  · simp only [LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply]
    exact (W x).sub_mem (hs x f hf) ((W x).smul_mem _ hf)
  · simp only [LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply]
    rw [mapCoeff_sub, hQ, pf_smul]; rfl
  · simp only [LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply]
    rw [mapCoeff_sub, hK, pf_smul]
  · simp only [LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply]
    rw [hv, sub_smul]

theorem exists_Kp_annihilates_iSup (hk : ∀ x, ∃ P, IsIntegralPreservingOperator W v P ∧ ∀ f ∈ W x, P f = 0) (s : Finset X) :
    ∃ P, IsIntegralPreservingOperator W v P ∧ ∀ f ∈ ⨆ x ∈ s, W x, P f = 0 := by
  induction s using Finset.induction_on with
  | empty => exact ⟨1, Kp_one_holds, fun f hf => by simpa using hf⟩
  | insert x s hx ih =>
    obtain ⟨P, hP, hz⟩ := ih
    obtain ⟨P', hP', hz'⟩ := hk x
    refine ⟨P' * P, Kp_mul_of_Kp hP' hP, fun f hf => ?_⟩
    rw [Finset.iSup_insert] at hf
    obtain ⟨y, hy, z, hz2, rfl⟩ := Submodule.mem_sup.1 hf
    rw [map_add, Module.End.mul_apply, Module.End.mul_apply, hz z hz2, map_zero, add_zero]
    exact hz' _ (hP.1 x y hy)

theorem false_of_Kp_of_apply_eq_zero {P} (hP : IsIntegralPreservingOperator W v P) {ft : Γ → ι → Ol l} (hv : pf (residue (Ol l)) ft = v)
    (h0 : P (pf (Ol l).subtype ft) = 0) (hv0 : v ≠ 0) : False := by
  obtain ⟨-, PO, PK, c, hc, hQ, hK, hv'⟩ := hP
  have h1 : PO ft = 0 := mapCoeff_injective₂ (Ol l).subtype Subtype.val_injective (by rw [hQ, h0, mapCoeff_zero])
  have h2 := hK ft
  rw [h1, mapCoeff_zero, hv, hv'] at h2
  exact smul_ne_zero hc hv0 h2.symm
end kill

variable {l : ℕ} [Fact l.Prime] {E : Cf l} {F L : Fld} [NumberField L] {T : Finset (Ideal Zb)} {a : ℕ}
  {Γ : Type} [Group Γ] {U Δ : Subgroup Γ} (D : Fac F L T a Γ U) {ι : Type} [Fintype ι] [DecidableEq ι]

theorem adm_one {A B : Type} [CommRing A] [CommRing B] {Q : Finset (Pl L)} {b : Pl L → Fin a → ℕ}
    {χ : ∀ w : Pl L, Fin a → Fv w → A} (hQ : Adm F T Q b χ) :
    Adm F T Q b (1 : ∀ w : Pl L, Fin a → Fv w → B) :=
  ⟨fun w hw => ⟨(hQ.1 w hw).1, (hQ.1 w hw).2.1, (hQ.1 w hw).2.2.1,
    fun _ => ⟨rfl, fun _ _ _ _ => by simp, fun _ _ => rfl⟩⟩, hQ.2⟩

theorem blockChar_trivial {A : Type} [CommRing A] (w : Pl L) (b : Fin a → ℕ) (g : Gv w a) :
    chB w b (1 : Fin a → Fv w → A) g = 1 := by
  simp [chB]

theorem Sk_eq {τ : Γ → Matrix ι ι (OE E)} {Q : Finset (Pl L)} {b : Pl L → Fin a → ℕ}
    {χ : ∀ w : Pl L, Fin a → Fv w → Ql l} (hQ : Adm F T Q b χ)
    (hχ1 : ∀ w ∈ Q, ∀ j y, Valued.v y = 1 → ‖χ w j y - 1‖ < 1) :
    D.S Δ (fun g => (τ g).map (rs E)) Q b 1 =
      AlgebraicForms₃ Δ (D.lev Q b) fun g => (τO D Q b χ (fun g => (τ g).map (↑)) g).map (residue (Ol l)) := by
  have hQ1 : Adm F T Q b (1 : ∀ w : Pl L, Fin a → Fv w → Ql l) := adm_one hQ
  rw [residual_algebraicForms_eq D (Δ := Δ) (σ := τ) (σ' := τ) hQ hQ1 (fun u _ i j => by simp) (fun w hw j y hy => hχ1 w hw j y hy)]
  unfold Fac.S
  refine Fm_congr_of_eq_on_level fun u hu => ?_
  ext i j
  have h1 : ((τO D Q b (1 : ∀ w : Pl L, Fin a → Fv w → Ql l)
      (fun g => (τ g).map ((↑) : OE E → Ql l)) u i j : Ol l) : Ql l) =
      tw D Q b 1 (fun g => (τ g).map ((↑) : OE E → Ql l)) u i j :=
    congrFun (congrFun (map_τO D hQ1 (fun g _ => hint τ g) hu) i) j
  have h2 : tw D Q b (1 : ∀ w : Pl L, Fin a → Fv w → Ql l)
      (fun g => (τ g).map ((↑) : OE E → Ql l)) u i j = (τ u i j : Ql l) := by
    simp [tw, blockChar_trivial]
  have h3 : τO D Q b (1 : ∀ w : Pl L, Fin a → Fv w → Ql l)
      (fun g => (τ g).map ((↑) : OE E → Ql l)) u i j = LocalLiftingRing.coefficientRingInclusion₂ E (τ u i j) :=
    Subtype.ext (h1.trans h2)
  simp only [Matrix.map_apply, h3, blockChar_trivial, Finset.prod_const_one, one_smul, Pi.one_apply,
    Matrix.smul_apply, smul_eq_mul]
  simp [LocalLiftingRing.coefficientResidue_eq_residue_inclusion]

def ψO {w : Pl L} (χ : Fin a → Fv w → Ql l) : Gv w a → Ol l := fun h =>
  if hh : ‖chB w (fun i : Fin a => i.val) χ h‖ ≤ 1 then ⟨_, mem_padicClosureIntegers_iff_norm_le_one₂.2 hh⟩ else 0

theorem ψO_val {w : Pl L} {χ : Fin a → Fv w → Ql l} (hχ : ∀ j, IsTameChar w (χ j)) {h : Gv w a}
    (hh : h ∈ IwahoriSubgroup₃ w a) : ((ψO χ h : Ol l) : Ql l) = chB w (fun i : Fin a => i.val) χ h := by
  simp only [ψO, dif_pos (norm_blockChar_eq_one hχ hh).le]

theorem ψO_res {w : Pl L} {χ : Fin a → Fv w → Ql l} (hχ : ∀ j, IsTameChar w (χ j))
    (hχ1 : ∀ j y, Valued.v y = 1 → ‖χ j y - 1‖ < 1) {h : Gv w a} (hh : h ∈ IwahoriSubgroup₃ w a) :
    residue (Ol l) (ψO χ h) = (1 : Gv w a → kl l) h := by
  rw [Pi.one_apply, ← map_one (residue (Ol l)), res_eq_iff, ψO_val hχ hh]
  simpa using norm_blockChar_sub_one_lt_one hχ hχ1 hh

theorem U_Q {w : Pl L} {χ : Fin a → Fv w → Ql l} (hχ : ∀ j, IsTameChar w (χ j)) (g : Gv w a)
    (f : Γ → ι → Ol l) :
    pf (Ol l).subtype (hkR (D.tr w (Ol l) ι) (IwahoriSubgroup₃ w a) (IwahoriSubgroup₃ w a) (ψO χ) g f) =
      hkR (D.tr w (Ql l) ι) (IwahoriSubgroup₃ w a) (IwahoriSubgroup₃ w a) (chB w (fun i => i.val) χ) g
        (pf (Ol l).subtype f) := by
  haveI : Finite (IwahoriSubgroup₃ w a ⧸ cap (IwahoriSubgroup₃ w a) (IwahoriSubgroup₃ w a) g) := (ParahoricHeckeTheory.finIdx _ w a _ _ _).1
  rw [mapCoeff_heckeOperator_character, heckeOp_congr (D.tr w (Ql l) ι) (ψ := fun h => (Ol l).subtype (ψO χ h))
      (ψ' := chB w (fun i : Fin a => i.val) χ) (fun u hu => ψO_val hχ hu)]

theorem U_K {w : Pl L} {χ : Fin a → Fv w → Ql l} (hχ : ∀ j, IsTameChar w (χ j))
    (hχ1 : ∀ j y, Valued.v y = 1 → ‖χ j y - 1‖ < 1) (g : Gv w a) (f : Γ → ι → Ol l) :
    pf (residue (Ol l)) (hkR (D.tr w (Ol l) ι) (IwahoriSubgroup₃ w a) (IwahoriSubgroup₃ w a) (ψO χ) g f) =
      hkR (D.tr w (kl l) ι) (IwahoriSubgroup₃ w a) (IwahoriSubgroup₃ w a) 1 g (pf (residue (Ol l)) f) := by
  haveI : Finite (IwahoriSubgroup₃ w a ⧸ cap (IwahoriSubgroup₃ w a) (IwahoriSubgroup₃ w a) g) := (ParahoricHeckeTheory.finIdx _ w a _ _ _).1
  rw [mapCoeff_heckeOperator_character, heckeOp_congr (D.tr w (kl l) ι) (ψ := fun h => residue (Ol l) (ψO χ h)) (ψ' := 1)
    (fun u hu => ψO_res hχ hχ1 hu)]

theorem int_eig (hFm : TameTaylorWilesSystems.T.FormsFiniteFreeBaseChange) {τ : Γ → Matrix ι ι (OE E)} (𝒜 : Aut D Δ E τ) {Q : Finset (Pl L)}
    {b : Pl L → Fin a → ℕ} {χ : ∀ w : Pl L, Fin a → Fv w → Ql l} (hQ : Adm F T Q b χ) {w : Pl L}
    (hχ : ∀ j, IsTameChar w (χ w j)) (g : Gv w a) {f : Γ → ι → Ql l}
    (hf : f ∈ D.S Δ (fun g => (τ g).map (↑)) Q b χ) (hf0 : f ≠ 0) {c : Ql l}
    (he : hkR (D.tr w (Ql l) ι) (IwahoriSubgroup₃ w a) (IwahoriSubgroup₃ w a) (chB w (fun i => i.val) (χ w)) g f = c • f) :
    ‖c‖ ≤ 1 := by
  obtain ⟨ft, c', hc', hft, hfb0, -⟩ := scale D hFm 𝒜 hQ hf hf0
  obtain ⟨x, i, hxi⟩ : ∃ x i, residue (Ol l) (ft x i) ≠ 0 := by
    by_contra h
    push Not at h
    exact hfb0 (funext fun x => funext fun i => h x i)
  have hn : ‖(ft x i : Ql l)‖ = 1 := by
    have h1 : ¬ ‖(ft x i : Ql l)‖ < 1 := fun h => hxi (res_iff.2 h)
    exact le_antisymm (mem_padicClosureIntegers_iff_norm_le_one₂.1 (ft x i).2) (not_lt.1 h1)
  have h2 := U_Q D hχ g ft
  rw [hft, map_smul, he, smul_comm, ← hft] at h2
  have h3 := congrFun (congrFun h2 x) i
  have h4 : ‖((hkR (D.tr w (Ol l) ι) (IwahoriSubgroup₃ w a) (IwahoriSubgroup₃ w a) (ψO (χ w)) g ft x i : Ol l) : Ql l)‖ ≤ 1 :=
    mem_padicClosureIntegers_iff_norm_le_one₂.1 (Subtype.property _)
  have h5 : ((hkR (D.tr w (Ol l) ι) (IwahoriSubgroup₃ w a) (IwahoriSubgroup₃ w a) (ψO (χ w)) g ft x i : Ol l) : Ql l) =
      c * (ft x i : Ql l) := h3
  rw [h5, norm_mul, hn, mul_one] at h4
  exact h4
end
end TameTaylorWilesSystems.CongruenceKernel
end
section

open scoped Matrix Classical NumberField Pointwise
open IsDedekindDomain IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing

namespace TameTaylorWilesSystems.HeckeStability
noncomputable section
open IwahoriCharacters IntegralUnitriangular₂ SphericalAtGoodPlaces CgF IntegralTwistedLevel ReducedTraces IntegralEigenvalues₂ FormsBaseChangeConditions HeckeOperatorCongruence ReductionIsomorphism CommonEigenvector₂ CongruenceKernel

variable {l : ℕ} [Fact l.Prime] {E : Cf l} {F L : Fld} [NumberField L] {T : Finset (Ideal Zb)} {a : ℕ}
  {Γ : Type} [Group Γ] {U Δ : Subgroup Γ} (D : Fac F L T a Γ U) {ι : Type} [Fintype ι] [DecidableEq ι]

theorem not_mem_of_apart {w0 : Pl L} {P : Ideal Zb} (hP : Ov w0 P) {Q : Finset (Pl L)}
    (hap : ∀ w' ∈ Q, Apart F w0 w') : w0 ∉ Q :=
  fun h => hap w0 h P P hP hP ⟨1, Subgroup.one_mem _, (one_smul _ _).symm⟩

section
variable {τ : Γ → Matrix ι ι (OE E)} (𝒜 : Aut D Δ E τ) {Q : Finset (Pl L)} {b : Pl L → Fin a → ℕ}
  {χ : ∀ w : Pl L, Fin a → Fv w → Ql l}
include 𝒜

theorem rep_Q : RepOn U (fun g => (τ g).map ((↑) : OE E → Ql l)) :=
  ⟨by simp [𝒜.rep.1], fun x hx y hy => by beta_reduce; rw [𝒜.rep.2 x hx y hy]; exact map_coe_matrix_mul _ _⟩

theorem inv_Q : ∀ w, Gd F T w → ∀ g h, (τ (g * D.i w h)).map ((↑) : OE E → Ql l) = (τ g).map (↑) :=
  fun w hw g h => by simp only [𝒜.inv w hw g h]

theorem T_stab (hQ : Adm F T Q b χ) {w0 : Pl L} (hw0 : Gd F T w0) (hnot : w0 ∉ Q)
    (hap : ∀ w' ∈ Q, Apart F w0 w') (g : Gv w0 a) (x : 𝒜.X) {f : Γ → ι → Ql l}
    (hf : f ∈ 𝒜.V x ⊓ D.S Δ (fun g => (τ g).map (↑)) Q b χ) :
    hkR (D.tr w0 (Ql l) ι) (Kx w0 a) (Kx w0 a) 1 g f ∈
      𝒜.V x ⊓ D.S Δ (fun g => (τ g).map (↑)) Q b χ := by
  haveI : Finite (Kx w0 a ⧸ cap (Kx w0 a) (Kx w0 a) g) := (ParahoricHeckeTheory.finIdx _ w0 a _ _ _).1
  refine ⟨tr_sub D w0 (𝒜.V x) (fun h f hf => 𝒜.stab x w0 hw0 h f hf) _ _ _ hf.1, ?_⟩
  exact TaylorWilesLevels.hkS a F L T Γ U Δ D ι (Ql l) _ Q b χ w0 (Kx w0 a) 1 g ParahoricHeckeTheory.finIdx (rep_Q D 𝒜) (inv_Q D 𝒜)
    hQ hw0 (fun w' hw' _ => hap w' hw') (fun h => absurd h hnot) (fun _ => ⟨rfl, rfl⟩)
    (fun _ _ _ => rfl) f hf.2

theorem U_stab (hQ : Adm F T Q b χ) {w : Pl L} (hwQ : w ∈ Q) (hb : b w = fun i => i.val) (ϖ : (Fv w)ˣ)
    (n : Fin a → ℤ) (x : 𝒜.X) {f : Γ → ι → Ql l}
    (hf : f ∈ 𝒜.V x ⊓ D.S Δ (fun g => (τ g).map (↑)) Q b χ) :
    hkR (D.tr w (Ql l) ι) (IwahoriSubgroup₃ w a) (IwahoriSubgroup₃ w a) (chB w (fun i => i.val) (χ w)) (uniformiserDiagonal₂ ϖ n) f ∈
      𝒜.V x ⊓ D.S Δ (fun g => (τ g).map (↑)) Q b χ := by
  haveI : Finite (IwahoriSubgroup₃ w a ⧸ cap (IwahoriSubgroup₃ w a) (IwahoriSubgroup₃ w a) (uniformiserDiagonal₂ ϖ n)) := (ParahoricHeckeTheory.finIdx _ w a _ _ _).1
  have hw := (hQ.1 w hwQ).1
  refine ⟨tr_sub D w (𝒜.V x) (fun h f hf => 𝒜.stab x w hw h f hf) _ _ _ hf.1, ?_⟩
  refine TaylorWilesLevels.hkS a F L T Γ U Δ D ι (Ql l) _ Q b χ w (IwahoriSubgroup₃ w a) _ (uniformiserDiagonal₂ ϖ n) ParahoricHeckeTheory.finIdx (rep_Q D 𝒜)
    (inv_Q D 𝒜) hQ hw (fun w' hw' hne => hQ.2 w hwQ w' hw' (Ne.symm hne))
    (fun _ => ⟨by rw [hb], by rw [hb]⟩) (fun h => absurd hwQ h) ?_ f hf.2
  exact ((ParahoricHeckeTheory.finIdx _ w a (fun i => i.val) (fun i => i.val) 1).2.2 (Ql l) a (χ w)
    (hQ.1 w hwQ).2.2.2).2.2 ϖ n

omit 𝒜 in
theorem anti_first (j : ℕ) : Antitone fun i : Fin a => if i ∈ firstS a j then (1 : ℤ) else 0 :=
  fun i i' h => by
    have := Fin.le_def.1 h
    simp only [firstS, Finset.mem_filter, Finset.mem_univ, true_and]
    split_ifs <;> omega

theorem U_comm (hQ : Adm F T Q b χ) {w : Pl L} (hwQ : w ∈ Q) (hb : b w = fun i => i.val) {ϖ : (Fv w)ˣ}
    (hϖ : Unif ϖ) (j k : ℕ) {f : Γ → ι → Ql l} (hf : f ∈ D.S Δ (fun g => (τ g).map (↑)) Q b χ) :
    hkR (D.tr w (Ql l) ι) (IwahoriSubgroup₃ w a) (IwahoriSubgroup₃ w a) (chB w (fun i => i.val) (χ w)) (diagonalPowerOnSet ϖ (firstS a j))
      (hkR (D.tr w (Ql l) ι) (IwahoriSubgroup₃ w a) (IwahoriSubgroup₃ w a) (chB w (fun i => i.val) (χ w)) (diagonalPowerOnSet ϖ (firstS a k)) f) =
    hkR (D.tr w (Ql l) ι) (IwahoriSubgroup₃ w a) (IwahoriSubgroup₃ w a) (chB w (fun i => i.val) (χ w)) (diagonalPowerOnSet ϖ (firstS a k))
      (hkR (D.tr w (Ql l) ι) (IwahoriSubgroup₃ w a) (IwahoriSubgroup₃ w a) (chB w (fun i => i.val) (χ w)) (diagonalPowerOnSet ϖ (firstS a j)) f) := by
  have hχ' : ∀ j, IsTameChar w (χ w j) := (hQ.1 w hwQ).2.2.2
  have hiso : f ∈ Iso (D.tr w (Ql l) ι) (IwahoriSubgroup₃ w a) (chB w (fun i => i.val) (χ w)) := by
    have := S_le_Iso_at D (rep_Q D 𝒜).1 (inv_Q D 𝒜) hQ hwQ hf
    rwa [hb] at this
  have h1 := (TameTaylorWilesSystems.uComm ParahoricHeckeTheory.finIdx _ w a (Ql l) (Γ → ι → Ql l) (D.tr w (Ql l) ι) (χ w) ϖ _ _
    hχ' hϖ (anti_first j) (anti_first k) f hiso).2
  have h2 := (TameTaylorWilesSystems.uComm ParahoricHeckeTheory.finIdx _ w a (Ql l) (Γ → ι → Ql l) (D.tr w (Ql l) ι) (χ w) ϖ _ _
    hχ' hϖ (anti_first k) (anti_first j) f hiso).2
  exact h1.trans (by rw [add_comm]; exact h2.symm)

theorem lift_eig (hFm : TameTaylorWilesSystems.T.FormsFiniteFreeBaseChange) (hQ : Adm F T Q b χ) {w : Pl L} (hwQ : w ∈ Q)
    (hb : b w = fun i => i.val) (hχ1 : ∀ w' ∈ Q, ∀ j y, Valued.v y = 1 → ‖χ w' j y - 1‖ < 1)
    (ρb : Rep a (kl l)) (hCM : PolarisedDeformation.CM F L) (x₀ : 𝒜.X) (hx₀ : HasSameResidualTraces L ρb (𝒜.r x₀)) {ϖ : (Fv w)ˣ}
    (hϖ : Unif ϖ) (ϖ' : ∀ w' : Pl L, (Fv w')ˣ) (hϖ' : ∀ w', Unif (ϖ' w')) {v : Γ → ι → kl l}
    (hvS : v ∈ D.S Δ (fun g => (τ g).map (rs E)) Q b 1) (hv0 : v ≠ 0)
    (hT : ∀ (w' : Pl L) (P' : Ideal Zb) (φ' : G), Gd F T w' → Ov w' P' → IsFrob L P' φ' →
      (∀ w'' ∈ Q, Apart F w' w'') →
      hkR (D.tr w' (kl l) ι) (Kx w' a) (Kx w' a) 1 (diagonalPowerOnSet (ϖ' w') (firstS a 1)) v =
        (ρb φ'⁻¹).val.trace • v)
    (ub : Fin (a + 1) → kl l)
    (hU : ∀ i : Fin (a + 1), hkR (D.tr w (kl l) ι) (IwahoriSubgroup₃ w a) (IwahoriSubgroup₃ w a) 1 (diagonalPowerOnSet ϖ (firstS a i)) v =
      ub i • v) :
    ∃ (x : 𝒜.X) (f : Γ → ι → Ql l) (co : Fin (a + 1) → Ol l),
      f ∈ 𝒜.V x ⊓ D.S Δ (fun g => (τ g).map (↑)) Q b χ ∧ f ≠ 0 ∧ HasSameResidualTraces L ρb (𝒜.r x) ∧
      ∀ i : Fin (a + 1), residue (Ol l) (co i) = ub i ∧
        hkR (D.tr w (Ql l) ι) (IwahoriSubgroup₃ w a) (IwahoriSubgroup₃ w a) (chB w (fun i => i.val) (χ w)) (diagonalPowerOnSet ϖ (firstS a i)) f =
          (co i : Ql l) • f := by
  have hχ' : ∀ j, IsTameChar w (χ w j) := (hQ.1 w hwQ).2.2.2
  have hSk := Sk_eq D (Δ := Δ) (τ := τ) hQ hχ1
  obtain ⟨d, bs, ⟨-, hsp⟩, -, hspk⟩ := span_residue_basis_eq_algebraicForms D hFm 𝒜 hQ
  have hvk : v ∈ Submodule.span (kl l) (Set.range fun i => pf (residue (Ol l)) (bs i)) := by
    rw [hspk, ← hSk]; exact hvS
  obtain ⟨k, hk⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 hvk
  choose kt hkt using fun i => residue_surjective (k i)
  let ft : Γ → ι → Ol l := ∑ i, kt i • bs i
  have hft : pf (residue (Ol l)) ft = v := by
    rw [← hk, mapCoeff_sum]; exact Finset.sum_congr rfl fun i _ => by rw [pf_smul, hkt]
  have hF : pf (Ol l).subtype ft ∈ D.S Δ (fun g => (τ g).map (↑)) Q b χ := by
    rw [← hsp, mapCoeff_sum]
    exact Submodule.sum_mem _ fun i _ => by
      rw [pf_smul]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have hfd : FiniteDimensional (Ql l) (D.S Δ (fun g => (τ g).map (↑)) Q b χ) := by
    rw [← hsp]; exact FiniteDimensional.span_of_finite _ (Set.finite_range _)
  obtain ⟨s, hs⟩ := Submodule.mem_iSup_iff_exists_finset.1 (𝒜.span Q b χ hQ hF)
  by_contra hno
  let W : 𝒜.X → Submodule (Ql l) (Γ → ι → Ql l) := fun x =>
    𝒜.V x ⊓ D.S Δ (fun g => (τ g).map (↑)) Q b χ
  have hkill : ∀ x, ∃ P, IsIntegralPreservingOperator W v P ∧ ∀ f ∈ W x, P f = 0 := by
    intro x
    by_cases hCg : HasSameResidualTraces L ρb (𝒜.r x)
    · haveI : FiniteDimensional (Ql l) (W x) := Submodule.finiteDimensional_of_le inf_le_right
      let A : Fin (a + 1) → Module.End (Ql l) (Γ → ι → Ql l) := fun i =>
        hkR (D.tr w (Ql l) ι) (IwahoriSubgroup₃ w a) (IwahoriSubgroup₃ w a) (chB w (fun i => i.val) (χ w)) (diagonalPowerOnSet ϖ (firstS a i))
      have hst : ∀ x', ∀ i, ∀ f ∈ W x', A i f ∈ W x' := fun x' i f hf =>
        U_stab D 𝒜 hQ hwQ hb ϖ _ x' hf
      have hG : ∀ (i : Fin (a + 1)) (c : Ql l), (∃ f ∈ W x, f ≠ 0 ∧ A i f = c • f) →
          (∃ co : Ol l, (co : Ql l) = c ∧ residue (Ol l) co = ub i) ∨ IsIntegralPreservingOperator W v (A i - c • 1) := by
        rintro i c ⟨f, hf, h0, he⟩
        have hn := int_eig D hFm 𝒜 hQ hχ' _ hf.2 h0 he
        let co : Ol l := ⟨c, mem_padicClosureIntegers_iff_norm_le_one₂.2 hn⟩
        by_cases hr : residue (Ol l) co = ub i
        · exact Or.inl ⟨co, rfl, hr⟩
        · exact Or.inr (Kp_sub_smul_one_of_residue_ne (AO := hkR (D.tr w (Ol l) ι) (IwahoriSubgroup₃ w a) (IwahoriSubgroup₃ w a) (ψO (χ w)) (diagonalPowerOnSet ϖ (firstS a i)))
            (AK := hkR (D.tr w (kl l) ι) (IwahoriSubgroup₃ w a) (IwahoriSubgroup₃ w a) 1 (diagonalPowerOnSet ϖ (firstS a i)))
            (fun x' f hf => hst x' i f hf) (U_Q D hχ' _) (U_K D hχ' (hχ1 w hwQ) _) (hU i) co hr)
      rcases NilpotentOfEigenvalues.ds A (fun i c => ∃ co : Ol l, (co : Ql l) = c ∧ residue (Ol l) co = ub i) (IsIntegralPreservingOperator W v)
        Kp_one_holds (fun _ _ => Kp_mul_of_Kp) _ (W x) inferInstance le_rfl (hst x)
        (fun i j f hf => U_comm D 𝒜 hQ hwQ hb hϖ i j hf.2) hG with ⟨f, hf, h0, he⟩ | h
      · exfalso
        choose c hc he' using he
        choose co hco hco' using hc
        exact hno ⟨x, f, co, hf, h0, hCg, fun i => ⟨hco' i, by rw [hco]; exact he' i⟩⟩
      · exact h
    · have hnc : ¬ HasSameResidualTraces L (red (𝒜.r x₀)) (𝒜.r x) := fun h => hCg fun g hg =>
        (h g hg).trans (hx₀ g hg)
      obtain ⟨w', P', φ', hw', hP', hap, hφ', htr⟩ :=
        frob_sep TaylorWilesLevels.splitDense (T := T) hCM (𝒜.cont x₀) (𝒜.cont x) Q hnc
      have hnot := not_mem_of_apart hP' hap
      have hg : φ'⁻¹ ∈ Gal L := Subgroup.inv_mem _ hφ'.1
      refine ⟨_, Kp_sub_smul_one_of_residue_ne (AO := hkR (D.tr w' (Ol l) ι) (Kx w' a) (Kx w' a) 1 (diagonalPowerOnSet (ϖ' w') (firstS a 1)))
        (AK := hkR (D.tr w' (kl l) ι) (Kx w' a) (Kx w' a) 1 (diagonalPowerOnSet (ϖ' w') (firstS a 1)))
        (AQ := hkR (D.tr w' (Ql l) ι) (Kx w' a) (Kx w' a) 1 (diagonalPowerOnSet (ϖ' w') (firstS a 1)))
        (fun x' f hf => T_stab D 𝒜 hQ hw' hnot hap _ x' hf) (mapCoeff_heckeOperator_spherical D _ w' _) (mapCoeff_heckeOperator_spherical D _ w' _)
        (hT w' P' φ' hw' hP' hφ' hap) (𝒜.r x φ'⁻¹).val.trace ?_, fun f hf => ?_⟩
      · rw [← trace_red, ← hx₀ _ hg]; exact htr
      · simp only [LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply]
        rw [eig D 𝒜 hQ x hw' hap hP' (hϖ' _) hφ' hf, trace_gen, sub_self]
  obtain ⟨P, hP, hz⟩ := exists_Kp_annihilates_iSup hkill s
  exact false_of_Kp_of_apply_eq_zero hP hft (hz _ hs) hv0
end
end
end TameTaylorWilesSystems.HeckeStability
end
section

open scoped Matrix Classical NumberField Pointwise
open IsDedekindDomain IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing Polynomial

namespace TameTaylorWilesSystems.TriangularCharpoly
noncomputable section
open IwahoriCharacters IntegralUnitriangular₂ SphericalAtGoodPlaces CgF IntegralTwistedLevel ReducedTraces IntegralEigenvalues₂ FormsBaseChangeConditions HeckeOperatorCongruence ReductionIsomorphism CommonEigenvector₂ CongruenceKernel HeckeStability

variable {l : ℕ} [Fact l.Prime] {E : Cf l} {F L : Fld} [NumberField L] {T : Finset (Ideal Zb)} {a : ℕ}
  {Γ : Type} [Group Γ] {U Δ : Subgroup Γ} (D : Fac F L T a Γ U) {ι : Type} [Fintype ι] [DecidableEq ι]

theorem charpoly_conj_gl {R : Type} [CommRing R] {n : ℕ} (X : GL (Fin n) R) (A : Matrix (Fin n) (Fin n) R) :
    (X.val * A * X⁻¹.val).charpoly = A.charpoly := by
  rw [Matrix.coe_units_inv]; exact Matrix.charpoly_units_conj X A

theorem charpoly_tri {A : Matrix (Fin a) (Fin a) (Ol l)} {X : GL (Fin a) (Ql l)}
    (h : (X.val * A.map (algebraMap (Ol l) (Ql l)) * X⁻¹.val).BlockTriangular id) (c : Fin a → Ol l)
    (hc : ∀ i, (X.val * A.map (algebraMap (Ol l) (Ql l)) * X⁻¹.val) i i = c i) :
    A.charpoly = ∏ i, (Polynomial.X - Polynomial.C (c i)) := by
  have h1 := Matrix.charpoly_of_isUpperTriangular (X.val * A.map (algebraMap (Ol l) (Ql l)) * X⁻¹.val) h
  have h2 : (X.val * A.map (algebraMap (Ol l) (Ql l)) * X⁻¹.val).charpoly =
      (A.map (algebraMap (Ol l) (Ql l))).charpoly := charpoly_conj_gl X _
  have h3 : A.charpoly.map (algebraMap (Ol l) (Ql l)) =
      (∏ i, (Polynomial.X - Polynomial.C (c i))).map (algebraMap (Ol l) (Ql l)) := by
    rw [← Matrix.charpoly_map, ← h2, h1, Polynomial.map_prod]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [hc, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
    rfl
  exact Polynomial.map_injective _ Subtype.val_injective h3

theorem beta_eq {τ : Γ → Matrix ι ι (OE E)} (𝒜 : Aut D Δ E τ) {Q : Finset (Pl L)}
    {b : Pl L → Fin a → ℕ} {χ : ∀ w : Pl L, Fin a → Fv w → Ql l} (hQ : Adm F T Q b χ) {w : Pl L}
    (hwQ : w ∈ Q) (hb : b w = fun i => i.val)
    (hreg : ∀ i j : Fin a, i ≠ j → ∃ y, Valued.v y = 1 ∧ χ w i y ≠ χ w j y) {ρb : Rep a (kl l)}
    (ha : 0 < a) (hρ : IsHom (Gal L) ρb) (hirr : Irr (Gal L) ρb) {P : Ideal Zb} {φ : G}
    {ϖ : (Fv w)ˣ} (hOv : Ov w P) (hφ : IsFrob L P φ) (hrc : rc w P φ⁻¹ = ϖ) (hϖ : Unif ϖ)
    {x : 𝒜.X} {f : Γ → ι → Ql l} {co : Fin (a + 1) → Ol l}
    (hf : f ∈ 𝒜.V x ⊓ D.S Δ (fun g => (τ g).map (↑)) Q b χ) (hf0 : f ≠ 0) (hCg : HasSameResidualTraces L ρb (𝒜.r x))
    (hco : ∀ i, residue (Ol l) (co i) ≠ 0)
    (he : ∀ i : Fin (a + 1),
      hkR (D.tr w (Ql l) ι) (IwahoriSubgroup₃ w a) (IwahoriSubgroup₃ w a) (chB w (fun i => i.val) (χ w)) (diagonalPowerOnSet ϖ (firstS a i)) f =
        (co i : Ql l) • f)
    (hq : ∀ i : Fin a, (Ideal.absNorm w.asIdeal : kl l) ^ i.val = 1) :
    (ρb φ⁻¹).val.charpoly.roots = Finset.univ.val.map fun i : Fin a =>
      residue (Ol l) (co i.succ) / residue (Ol l) (co i.castSucc) := by
  have hw := (hQ.1 w hwQ).1
  have hχ' := (hQ.1 w hwQ).2.2.2
  have hiso : f ∈ Iso (D.tr w (Ql l) ι) (IwahoriSubgroup₃ w a) (chB w (fun i => i.val) (χ w)) := by
    have := S_le_Iso_at D (rep_Q D 𝒜).1 (inv_Q D 𝒜) hQ hwQ hf.2
    rwa [hb] at this
  let u : ℕ → Ql l := fun j => if h : j < a + 1 then (co ⟨j, h⟩ : Ql l) else 1
  have hu : ∀ j (h : j < a + 1), u j = co ⟨j, h⟩ := fun j h => dif_pos h
  have hunit : ∀ i, IsUnit (co i) := fun i => (IsLocalRing.residue_ne_zero_iff_isUnit _).1 (hco i)
  have hco0 : ∀ i, (co i : Ql l) ≠ 0 := fun i h => hco i (by
    have : co i = 0 := Subtype.ext h
    rw [this, map_zero])
  have hps := 𝒜.ps x w P ϖ (fun i => i.val) (fun i => i.2) (χ w) u hw hOv hϖ (fun i j h => h) hχ'
    (fun i j h => hreg i j (fun e => h (congrArg _ e)))
    ((Submodule.ne_bot_iff _).2 ⟨f, ⟨hf.1, hiso⟩, hf0⟩) f ⟨hf.1, hiso⟩ hf0 (fun j hj => by
      have hj' : j < a + 1 := by omega
      rw [hu j hj']
      exact ⟨hco0 _, he ⟨j, hj'⟩⟩)
  obtain ⟨X, -, hX⟩ := hps
  have hloc : φ⁻¹ ∈ loc L P := by
    have hD := ((TaylorWilesLevels.galConj L).2 P φ φ hOv.1 hφ hφ).1
    exact ⟨Subgroup.inv_mem _ hD, Subgroup.inv_mem _ hφ.1⟩
  obtain ⟨htri, hdiag, -⟩ := hX φ⁻¹ hloc hrc
  set r := 𝒜.r x with hr
  let inv : Fin (a + 1) → Ol l := fun i => ((hunit i).unit⁻¹ : (Ol l)ˣ)
  have hinv : ∀ i, inv i * co i = 1 := fun i => by
    simp only [inv]; exact (hunit i).val_inv_mul
  let cO : Fin a → Ol l := fun i =>
    (Ideal.absNorm w.asIdeal : Ol l) ^ i.val * co i.succ * inv i.castSucc
  have hcO : ∀ i, (cj X (gen r) φ⁻¹).val i i = cO i := fun i => by
    have e1 : u (i.val + 1) = co i.succ := hu _ (by omega)
    have e2 : u i.val = co i.castSucc := hu _ (by omega)
    have h1 : ((inv i.castSucc : Ol l) : Ql l) * (co i.castSucc : Ql l) = 1 :=
      congrArg Subtype.val (hinv i.castSucc)
    have h2 : ((inv i.castSucc : Ol l) : Ql l) = (co i.castSucc : Ql l)⁻¹ :=
      eq_inv_of_mul_eq_one_left h1
    have e3 : (Ol l).subtype (cO i) = (Ideal.absNorm w.asIdeal : Ql l) ^ i.val * (co i.succ : Ql l) *
        (co i.castSucc : Ql l)⁻¹ := by
      simp only [cO, map_mul, map_pow, map_natCast]
      rw [← h2]; rfl
    rw [hdiag i]
    show (Ideal.absNorm w.asIdeal : Ql l) ^ i.val * u (i.val + 1) / u i.val = (Ol l).subtype (cO i)
    rw [e1, e2, e3, div_eq_mul_inv]
  have hA := charpoly_tri (A := (r φ⁻¹).val) (X := X) htri cO hcO
  obtain ⟨Y, hY⟩ := TaylorWilesLevels.lift l a (Gal L) ρb r ha hρ hirr (𝒜.cont x) hCg
  have hg : φ⁻¹ ∈ Gal L := Subgroup.inv_mem _ hφ.1
  have hρc : (ρb φ⁻¹).val.charpoly = ∏ i : Fin a, (Polynomial.X - Polynomial.C
      (residue (Ol l) (co i.succ) / residue (Ol l) (co i.castSucc))) := by
    have h1 : (ρb φ⁻¹).val = ((cj Y r φ⁻¹).val).map (residue (Ol l)) := by
      rw [← hY.2 _ hg]; rfl
    have h2 : ((cj Y r φ⁻¹).val).charpoly = (r φ⁻¹).val.charpoly := charpoly_conj_gl Y _
    rw [h1, Matrix.charpoly_map, h2, hA, Polynomial.map_prod]
    refine Finset.prod_congr rfl fun i _ => ?_
    have h3 : residue (Ol l) (cO i) =
        residue (Ol l) (co i.succ) / residue (Ol l) (co i.castSucc) := by
      have h4 : residue (Ol l) (inv i.castSucc) * residue (Ol l) (co i.castSucc) = 1 := by
        rw [← map_mul, hinv, map_one]
      simp only [cO, map_mul, map_pow, map_natCast]
      rw [hq i, one_mul, div_eq_mul_inv, eq_inv_of_mul_eq_one_left h4]
    simp [h3]
  rw [hρc]
  have := Polynomial.roots_multiset_prod_X_sub_C (Finset.univ.val.map fun i : Fin a =>
      residue (Ol l) (co i.succ) / residue (Ol l) (co i.castSucc))
  rw [Multiset.map_map] at this
  exact this
end
end TameTaylorWilesSystems.TriangularCharpoly
end
section

open scoped Matrix Classical NumberField Pointwise
open IsDedekindDomain IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing

namespace TameTaylorWilesSystems.OneDimHeckeRatio
noncomputable section
open IwahoriCharacters IntegralUnitriangular₂ HeckeOperatorCongruence CommonEigenvector₂

section gen
variable {K : Type} [Field K] [NumberField K] {v : HeightOneSpectrum (𝓞 K)}

theorem comm_one (x y : Gv v 1) : x * y = y * x :=
  Units.ext (by
    ext i j
    rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
    simp [Matrix.mul_apply, mul_comm])

variable {A M : Type} [CommRing A] [AddCommGroup M] [Module A M]

theorem heckeOp_rank_one (ρ : Representation A (Gv v 1) M) (g : Gv v 1) {m : M}
    (hm : m ∈ Iso ρ (IwahoriSubgroup₃ v 1) 1) : hkR ρ (IwahoriSubgroup₃ v 1) (IwahoriSubgroup₃ v 1) 1 g m = ρ g m := by
  have hc : ∀ u : Gv v 1, g⁻¹ * u * g = u := fun u => by
    rw [comm_one g⁻¹ u, mul_assoc, inv_mul_cancel, mul_one]
  have hX : Reps (IwahoriSubgroup₃ v 1) g {1} := ⟨fun x hx => by rw [Finset.mem_singleton.1 hx]; exact Subgroup.one_mem _,
    fun u hu => ⟨1, ⟨Finset.mem_singleton_self _, by simpa [hc, mul_assoc] using hu⟩,
      fun y hy => Finset.mem_singleton.1 hy.1⟩⟩
  rw [heckeOp_eq_sum_reps ρ ⟨rfl, fun _ _ _ _ => by simp⟩ (fun _ _ _ => rfl) hX hm]
  simp

variable {a : ℕ} (ρ : Representation A (Gv v a) M)

theorem op_mul (hH1 : TameTaylorWilesSystems.T.H1) (hq : (Ideal.absNorm v.asIdeal : A) = 1 ∨ a = 1) (ϖ : (Fv v)ˣ)
    (n n' : Fin a → ℤ) {m : M} (hm : m ∈ Iso ρ (IwahoriSubgroup₃ v a) 1) :
    hkR ρ (IwahoriSubgroup₃ v a) (IwahoriSubgroup₃ v a) 1 (uniformiserDiagonal₂ ϖ n) (hkR ρ (IwahoriSubgroup₃ v a) (IwahoriSubgroup₃ v a) 1 (uniformiserDiagonal₂ ϖ n') m) =
      hkR ρ (IwahoriSubgroup₃ v a) (IwahoriSubgroup₃ v a) 1 (uniformiserDiagonal₂ ϖ (n + n')) m := by
  rcases hq with hq | rfl
  · rw [dia_add_eq_mul]
    exact hH1 _ v a A M ρ hq _ _ (monomial_uniformiserDiagonal _ _) (monomial_uniformiserDiagonal _ _) m hm
  · have hm' : ρ (uniformiserDiagonal₂ ϖ n') m ∈ Iso ρ (IwahoriSubgroup₃ v 1) 1 := by
      rw [IwahoriCharacters.mem_Iso] at hm ⊢
      intro u hu
      rw [← Module.End.mul_apply, ← map_mul, comm_one, map_mul, Module.End.mul_apply, hm u hu]
      simp
    rw [heckeOp_rank_one ρ _ hm, heckeOp_rank_one ρ _ hm', heckeOp_rank_one ρ _ hm, dia_add_eq_mul, map_mul,
      Module.End.mul_apply]

def nS (S : Finset (Fin a)) : Fin a → ℤ := fun i => if i ∈ S then 1 else 0

theorem nS_add_nS_of_disjoint {S S' : Finset (Fin a)} (h : Disjoint S S') : nS S + nS S' = nS (S ∪ S') := by
  funext i
  simp only [nS, Pi.add_apply, Finset.mem_union]
  by_cases h1 : i ∈ S
  · have h2 : i ∉ S' := Finset.disjoint_left.1 h h1
    simp [h1, h2]
  · simp [h1]

end gen

section eig
variable {K : Type} [Field K] [NumberField K] {v : HeightOneSpectrum (𝓞 K)} {a : ℕ}
  {A M : Type} [Field A] [AddCommGroup M] [Module A M] (ρ : Representation A (Gv v a) M)

variable {ϖ : (Fv v)ˣ} {c : Finset (Fin a) → A} {m : M}

theorem c_empty (hm : m ∈ Iso ρ (IwahoriSubgroup₃ v a) 1) (hm0 : m ≠ 0)
    (hc : ∀ S, hkR ρ (IwahoriSubgroup₃ v a) (IwahoriSubgroup₃ v a) 1 (diagonalPowerOnSet ϖ S) m = c S • m) : c ∅ = 1 := by
  have h1 : diagonalPowerOnSet ϖ (∅ : Finset (Fin a)) = 1 := by
    have : (nS (∅ : Finset (Fin a))) = 0 := by funext i; simp [nS]
    show uniformiserDiagonal₂ ϖ (nS ∅) = 1
    rw [this, uniformiserDiagonal_zero]
  have h2 := hc ∅
  rw [h1, heckeOp_one ρ hm] at h2
  have h3 : (c ∅ - 1) • m = 0 := by rw [sub_smul, ← h2, one_smul, sub_self]
  exact sub_eq_zero.1 ((smul_eq_zero.1 h3).resolve_right hm0)

theorem c_union (hH1 : TameTaylorWilesSystems.T.H1) (hq : (Ideal.absNorm v.asIdeal : A) = 1 ∨ a = 1)
    (hm : m ∈ Iso ρ (IwahoriSubgroup₃ v a) 1) (hm0 : m ≠ 0)
    (hc : ∀ S, hkR ρ (IwahoriSubgroup₃ v a) (IwahoriSubgroup₃ v a) 1 (diagonalPowerOnSet ϖ S) m = c S • m) {S S' : Finset (Fin a)}
    (h : Disjoint S S') : c (S ∪ S') = c S * c S' := by
  have h1 := op_mul ρ hH1 hq ϖ (nS S) (nS S') hm
  rw [nS_add_nS_of_disjoint h] at h1
  have e1 : hkR ρ (IwahoriSubgroup₃ v a) (IwahoriSubgroup₃ v a) 1 (uniformiserDiagonal₂ ϖ (nS S')) m = c S' • m := hc S'
  have e2 : hkR ρ (IwahoriSubgroup₃ v a) (IwahoriSubgroup₃ v a) 1 (uniformiserDiagonal₂ ϖ (nS S)) m = c S • m := hc S
  have e3 : hkR ρ (IwahoriSubgroup₃ v a) (IwahoriSubgroup₃ v a) 1 (uniformiserDiagonal₂ ϖ (nS (S ∪ S'))) m = c (S ∪ S') • m := hc _
  rw [e1, map_smul, e2, e3, smul_smul] at h1
  have h3 : (c S' * c S - c (S ∪ S')) • m = 0 := by rw [sub_smul, h1, sub_self]
  rw [mul_comm (c S)]
  exact (sub_eq_zero.1 ((smul_eq_zero.1 h3).resolve_right hm0)).symm

theorem c_ne (hH1 : TameTaylorWilesSystems.T.H1) (hq : (Ideal.absNorm v.asIdeal : A) = 1 ∨ a = 1)
    (hm : m ∈ Iso ρ (IwahoriSubgroup₃ v a) 1) (hm0 : m ≠ 0)
    (hc : ∀ S, hkR ρ (IwahoriSubgroup₃ v a) (IwahoriSubgroup₃ v a) 1 (diagonalPowerOnSet ϖ S) m = c S • m) (S : Finset (Fin a)) : c S ≠ 0 := by
  intro h0
  have h1 := op_mul ρ hH1 hq ϖ (-nS S) (nS S) hm
  have e1 : hkR ρ (IwahoriSubgroup₃ v a) (IwahoriSubgroup₃ v a) 1 (uniformiserDiagonal₂ ϖ (nS S)) m = c S • m := hc S
  rw [e1, h0, zero_smul, map_zero, neg_add_cancel, uniformiserDiagonal_zero, heckeOp_one ρ hm] at h1
  exact hm0 h1.symm

theorem c_prod (hH1 : TameTaylorWilesSystems.T.H1) (hq : (Ideal.absNorm v.asIdeal : A) = 1 ∨ a = 1)
    (hm : m ∈ Iso ρ (IwahoriSubgroup₃ v a) 1) (hm0 : m ≠ 0)
    (hc : ∀ S, hkR ρ (IwahoriSubgroup₃ v a) (IwahoriSubgroup₃ v a) 1 (diagonalPowerOnSet ϖ S) m = c S • m) (S : Finset (Fin a)) :
    c S = ∏ i ∈ S, c {i} := by
  induction S using Finset.induction_on with
  | empty => simpa using c_empty ρ hm hm0 hc
  | insert i S hi ih =>
    rw [Finset.prod_insert hi, ← ih, Finset.insert_eq,
      c_union ρ hH1 hq hm hm0 hc (Finset.disjoint_singleton_left.2 hi)]

theorem first_succ (i : Fin a) : firstS a (i.val + 1) = {i} ∪ firstS a i.val := by
  ext k
  simp only [firstS, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
    Finset.mem_singleton, Fin.ext_iff]
  omega

theorem c_ratio (hH1 : TameTaylorWilesSystems.T.H1) (hq : (Ideal.absNorm v.asIdeal : A) = 1 ∨ a = 1)
    (hm : m ∈ Iso ρ (IwahoriSubgroup₃ v a) 1) (hm0 : m ≠ 0)
    (hc : ∀ S, hkR ρ (IwahoriSubgroup₃ v a) (IwahoriSubgroup₃ v a) 1 (diagonalPowerOnSet ϖ S) m = c S • m) (i : Fin a) :
    c (firstS a (i.val + 1)) / c (firstS a i.val) = c {i} := by
  have hd : Disjoint ({i} : Finset (Fin a)) (firstS a i.val) := by
    simp [firstS]
  rw [first_succ, c_union ρ hH1 hq hm hm0 hc hd, mul_div_assoc,
    div_self (c_ne ρ hH1 hq hm hm0 hc _), mul_one]
end eig
end
end TameTaylorWilesSystems.OneDimHeckeRatio
end
section

open scoped Matrix Classical NumberField
open IsDedekindDomain IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing
set_option linter.unusedSectionVars false

namespace TameTaylorWilesSystems
namespace HeckeEigensystems
noncomputable section
open CgF HeckeOperatorCongruence CommonEigenvector₂ IwahoriLevelPoints₂

variable {l : ℕ} [Fact l.Prime] {E : Cf l} {F L : Fld} [NumberField L] {T : Finset (Ideal Zb)} {a : ℕ}
  {Γ : Type} [Group Γ] {U Δ : Subgroup Γ} (D : Fac F L T a Γ U) {ι : Type} [Fintype ι] [DecidableEq ι]

theorem S_le_Iw' (hBlk : ParahoricCharacters.IwahoriBlockCharacter) {A : Type} [CommRing A] {τ : Γ → Matrix ι ι A} {w : Pl L}
    {Q : Finset (Pl L)} (hwQ : w ∈ Q)
    {b : Pl L → Fin a → ℕ} (hb : ∀ i, b w i < a) (hmono : Monotone (b w)) {χ : ∀ w : Pl L, Fin a → Fv w → A}
    (hχ : ∀ j, IsTameChar w (χ w j)) :
    D.S Δ τ Q b χ ≤ D.S Δ τ Q (Function.update b w fun i => i.val)
      (Function.update χ w fun i => χ w ⟨b w i, hb i⟩) := by
  refine algebraicForms_antitone_level (fun g hg => ?_) (fun g hg => ?_)
  · rw [mem_lev] at hg ⊢
    refine ⟨hg.1, fun w' hw' => ?_⟩
    by_cases e : w' = w
    · subst e
      have := hg.2 w' hw'
      rw [Function.update_self] at this
      exact iwahoriSubgroup_le_parahoric w' hmono this
    · have := hg.2 w' hw'
      rwa [Function.update_of_ne e] at this
  · rw [mem_lev] at hg
    congr 1
    refine Finset.prod_congr rfl fun w' hw' => ?_
    by_cases e : w' = w
    · subst e
      have hp : D.p w' g⁻¹ ∈ IwahoriSubgroup₃ w' a := by
        have := hg.2 w' hw'
        rw [Function.update_self] at this
        rw [map_inv]; exact Subgroup.inv_mem _ this
      rw [Function.update_self, Function.update_self]
      exact hBlk _ w' a (b w') hb A (χ w') hmono hχ _ hp
    · rw [Function.update_of_ne e, Function.update_of_ne e]

theorem iwahori_heckeOp_eigenvector (hFm : TameTaylorWilesSystems.T.FormsFiniteFreeBaseChange) (hH1 : TameTaylorWilesSystems.T.H1) (hBlk : ParahoricCharacters.IwahoriBlockCharacter) {τ : Γ → Matrix ι ι (OE E)}
    (𝒜 : Aut D Δ E τ) {Q : Finset (Pl L)} {b : Pl L → Fin a → ℕ} {χ : ∀ w : Pl L, Fin a → Fv w → Ql l}
    (hQ : Adm F T Q b χ) {w : Pl L} (hwQ : w ∈ Q) (hb : ∀ i, b w i < a)
    (hχ1 : ∀ j y, Valued.v y = 1 → ‖χ w j y - 1‖ < 1) (hq : (Ideal.absNorm w.asIdeal : kl l) = 1)
    {ϖ : (Fv w)ˣ} (hϖ : Unif ϖ) (x : 𝒜.X) (hocc : 𝒜.OccursAtLevel₂ Q b χ x) :
    ∃ f ∈ 𝒜.V x, f ≠ 0 ∧
      f ∈ Iso (D.tr w (Ql l) ι) (IwahoriSubgroup₃ w a) (chB w (fun i => i.val) fun i => χ w ⟨b w i, hb i⟩) ∧
      ∃ u : ℕ → Ql l, ∀ j ≤ a, u j ≠ 0 ∧
        hkR (D.tr w (Ql l) ι) (IwahoriSubgroup₃ w a) (IwahoriSubgroup₃ w a) (chB w (fun i => i.val) fun i => χ w ⟨b w i, hb i⟩)
          (diagonalPowerOnSet ϖ (firstS a j)) f = u j • f := by
  obtain ⟨hgd, hmono, -, hχ⟩ := hQ.1 w hwQ
  set b' := Function.update b w fun i : Fin a => i.val with hb'
  set χ' := Function.update χ w fun i : Fin a => χ w ⟨b w i, hb i⟩ with hχ'
  have hbw : b' w = fun i => i.val := Function.update_self _ _ _
  have hχw : χ' w = fun i : Fin a => χ w ⟨b w i, hb i⟩ := Function.update_self _ _ _
  have hQ' : Adm F T Q b' χ' := ⟨fun w' hw' => by
      by_cases e : w' = w
      · subst e
        rw [hbw, hχw]
        exact ⟨hgd, fun i j h => h, fun i => i.2, fun _ => hχ _⟩
      · rw [show b' w' = b w' from Function.update_of_ne e _ _,
          show χ' w' = χ w' from Function.update_of_ne e _ _]
        exact hQ.1 w' hw', hQ.2⟩
  have hle := S_le_Iw' D (Δ := Δ) (τ := fun g => (τ g).map ((↑) : OE E → Ql l)) hBlk hwQ hb hmono hχ
  have hocc' : 𝒜.V x ⊓ D.S Δ (fun g => (τ g).map ((↑) : OE E → Ql l)) Q b' χ' ≠ ⊥ := by
    obtain ⟨f, hf, hf0⟩ := (Submodule.ne_bot_iff _).1 hocc
    exact (Submodule.ne_bot_iff _).2 ⟨f, ⟨hf.1, hle hf.2⟩, hf0⟩
  obtain ⟨f, hf, hf0, u, hu⟩ := exists_common_eigenvector₃ D hFm hH1 𝒜 hQ' hwQ hbw
    (fun j y hy => by rw [hχw]; exact hχ1 _ y hy) hq hϖ x hocc'
  rw [hχw] at hu
  have h1τ : ((τ 1).map ((↑) : OE E → Ql l)) = 1 := by simp [𝒜.rep.1]
  have hinvτ : ∀ w, Gd F T w → ∀ g h, (τ (g * D.i w h)).map ((↑) : OE E → Ql l) = (τ g).map (↑) :=
    fun w hw g h => by simp only [𝒜.inv w hw g h]
  have hfI := S_le_Iso_at D h1τ hinvτ hQ' hwQ hf.2
  rw [hbw, hχw] at hfI
  exact ⟨f, hf.1, hf0, hfI, u, hu⟩

end
end HeckeEigensystems
end TameTaylorWilesSystems
end
section

open scoped Matrix Classical NumberField
open IsDedekindDomain IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing

namespace TameTaylorWilesSystems
noncomputable section
namespace GroupRingTwist
open IwahoriCharacters SphericalAtGoodPlaces CgF IntegralTwistedLevel ReducedTraces IntegralEigenvalues₂ HeckeOperatorCongruence RootOfUnityEvaluation

section chi
variable {K0 : Type} [Field K0] [NumberField K0] {v : HeightOneSpectrum (𝓞 K0)} {l : ℕ} [Fact l.Prime]
  (E : Cf l) (K a : ℕ)

def groupRingTameChar (γ : Fv v → ZMod (l ^ K)) : Fin a → Fv v → PolarisedDeformation.DiamondGroupRing E 1 K := fun j y =>
  if Valued.v y = 1 then AddMonoidAlgebra.single (fun _ => (j.val : ZMod (l ^ K)) * γ y) 1 else 1

variable {E K a}

theorem v_one_of_close {y : Fv v} (h : Valued.v (y - 1) < 1) : Valued.v y = 1 := by
  have := Valuation.map_one_add_of_lt Valued.v h
  rwa [add_sub_cancel] at this

theorem isTameChar_groupRingTameChar {γ : Fv v → ZMod (l ^ K)}
    (hadd : ∀ x y, Valued.v x = 1 → Valued.v y = 1 → γ (x * y) = γ x + γ y)
    (h1 : ∀ x, Valued.v (x - 1) < 1 → γ x = 0) (j : Fin a) : IsTameChar v (groupRingTameChar E K a γ j) := by
  refine ⟨?_, fun x y hx hy => ?_, fun x hx => ?_⟩
  · simp [groupRingTameChar, h1 1 (by simp), AddMonoidAlgebra.one_def]; rfl
  · have hxy : Valued.v (x * y) = 1 := by rw [map_mul, hx, hy, one_mul]
    simp only [groupRingTameChar, if_pos hx, if_pos hy, if_pos hxy, AddMonoidAlgebra.single_mul_single, mul_one,
      hadd x y hx hy, mul_add]
    rfl
  · simp [groupRingTameChar, if_pos (v_one_of_close hx), h1 x hx, AddMonoidAlgebra.one_def]; rfl

theorem tame_map {A B : Type} [CommRing A] [CommRing B] (φ : A →+* B) {χ : Fv v → A} (h : IsTameChar v χ) :
    IsTameChar v fun y => φ (χ y) :=
  ⟨show φ (χ 1) = 1 by rw [h.1, map_one], fun x y hx hy => show φ (χ (x * y)) = φ (χ x) * φ (χ y) by
    rw [h.2.1 x y hx hy, map_mul], fun x hx => show φ (χ x) = 1 by rw [h.2.2 x hx, map_one]⟩
end chi

section tw
variable {F L : Fld} [NumberField L] {T : Finset (Ideal Zb)} {a : ℕ} {Γ : Type} [Group Γ]
  {U : Subgroup Γ} (D : Fac F L T a Γ U) {ι : Type} [Fintype ι] [DecidableEq ι]

def twG {A : Type} [CommRing A] (Q : Finset (Pl L)) (b : Pl L → Fin a → ℕ) (χ : ∀ w : Pl L, Fin a → Fv w → A)
    (τ : Γ → Matrix ι ι A) (g : Γ) : Matrix ι ι A :=
  (∏ w ∈ Q, chB w (b w) (χ w) (D.p w g⁻¹)) • τ g

omit [DecidableEq ι] in
theorem levelForms_eq_algebraicForms_twist {A : Type} [CommRing A] (Δ : Subgroup Γ) (Q : Finset (Pl L)) (b : Pl L → Fin a → ℕ)
    (χ : ∀ w : Pl L, Fin a → Fv w → A) (τ : Γ → Matrix ι ι A) :
    D.S Δ τ Q b χ = AlgebraicForms₃ Δ (D.lev Q b) (twG D Q b χ τ) := rfl

theorem twistedRep_map {A B : Type} [CommRing A] [CommRing B] (φ : A →+* B) (Q : Finset (Pl L))
    (b : Pl L → Fin a → ℕ) (χ : ∀ w : Pl L, Fin a → Fv w → A) (τ : Γ → Matrix ι ι A) (g : Γ) :
    (twG D Q b χ τ g).map φ = twG D Q b (fun w j y => φ (χ w j y)) (fun g => (τ g).map φ) g := by
  ext i k
  simp [twG, chB, map_prod]

theorem repOn_twistedRep {A : Type} [CommRing A] {Q : Finset (Pl L)} {b : Pl L → Fin a → ℕ}
    {χ : ∀ w : Pl L, Fin a → Fv w → A} (hQ : Adm F T Q b χ) {τ : Γ → Matrix ι ι A} (hτ : RepOn U τ) :
    RepOn (D.lev Q b) (twG D Q b χ τ) := by
  refine ⟨?_, fun x hx y hy => ?_⟩
  · rw [twG, Finset.prod_eq_one fun w hw => by rw [inv_one, map_one]; exact blockChar_apply_one (hQ.1 w hw).2.2.2,
      one_smul, hτ.1]
  · have hc : (∏ w ∈ Q, chB w (b w) (χ w) (D.p w (x * y)⁻¹)) =
        (∏ w ∈ Q, chB w (b w) (χ w) (D.p w x⁻¹)) * ∏ w ∈ Q, chB w (b w) (χ w) (D.p w y⁻¹) := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun w hw => ?_
      have hpx : D.p w x⁻¹ ∈ Par w (b w) := by
        rw [map_inv]; exact Subgroup.inv_mem _ (((mem_lev D).1 hx).2 w hw)
      have hpy : D.p w y⁻¹ ∈ Par w (b w) := by
        rw [map_inv]; exact Subgroup.inv_mem _ (((mem_lev D).1 hy).2 w hw)
      rw [mul_inv_rev, map_mul, ((ParahoricHeckeTheory.finIdx _ w a (b w) (b w) 1).2.2 A a (χ w)
        (hQ.1 w hw).2.2.2).2.1 _ hpy _ hpx, mul_comm]
    rw [twG, twG, twG, hc, hτ.2 x ((mem_lev D).1 hx).1 y ((mem_lev D).1 hy).1, Matrix.smul_mul,
      Matrix.mul_smul, smul_smul]
end tw
end GroupRingTwist
end
end TameTaylorWilesSystems
end
