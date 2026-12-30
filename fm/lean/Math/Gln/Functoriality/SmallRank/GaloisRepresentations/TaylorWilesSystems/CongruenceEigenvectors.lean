import Gln.Functoriality.SmallRank.HeckeAlgebras.CongruenceInterpolation.CommonEigenvector
import Gln.Functoriality.SmallRank.GaloisRepresentations.TaylorWilesSystems.CongruenceReduction
set_option linter.unusedSectionVars false
namespace AutomorphyLifting
section
open scoped Matrix Classical NumberField
open IsDedekindDomain IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing
namespace LR
open _root_.TameTaylorWilesSystems
export _root_.TameTaylorWilesSystems (Adm Fv Gd Iso Pl cap uniformiserDiagonal₂)
noncomputable section
namespace CongruenceEigenvectors
open _root_.TameTaylorWilesSystems.CommonEigenvector₂
export _root_.TameTaylorWilesSystems.CommonEigenvector₂ (uniformiserDiagonal_zero)
open _root_.TameTaylorWilesSystems.SphericalAtGoodPlaces hiding S_le_Iso' eig
open _root_.TameTaylorWilesSystems.FormsBaseChangeConditions hiding span_residue_basis_eq_algebraicForms
open _root_.TameTaylorWilesSystems.ReductionIsomorphism hiding red_iso scale
open _root_.TameTaylorWilesSystems.IwahoriCharacters _root_.TameTaylorWilesSystems.IntegralUnitriangular₂ _root_.AutomorphyLifting.LR.CongruenceIsotypicEigenvalues _root_.TameTaylorWilesSystems.CgF _root_.TameTaylorWilesSystems.IntegralTwistedLevel _root_.TameTaylorWilesSystems.ReducedTraces _root_.TameTaylorWilesSystems.IntegralEigenvalues₂ _root_.AutomorphyLifting.LR.CongruenceBaseChange _root_.TameTaylorWilesSystems.HeckeOperatorCongruence _root_.AutomorphyLifting.LR.CongruenceReductionIso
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
theorem exists_iwahori_hecke_eigenvector (hFm : TameTaylorWilesSystems.T.FormsFiniteFreeBaseChange) (hH1 : TameTaylorWilesSystems.T.H1) {τ : Γ → Matrix ι ι (OE E)} (𝒜 : Aut D Δ E τ)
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
  obtain ⟨d, bs, ⟨-, hsp⟩, -⟩ := span_residue_basis_eq_forms D hFm 𝒜 hQ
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
end CongruenceEigenvectors
end
end LR
end
section
open scoped Matrix Classical NumberField
open IsDedekindDomain IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing
namespace LR
open _root_.TameTaylorWilesSystems
export _root_.TameTaylorWilesSystems (Adm Fv Gd Iso Pl rc)
noncomputable section
namespace CongruencePoint
open _root_.TameTaylorWilesSystems.IwahoriLevelPoints₂
open _root_.TameTaylorWilesSystems.SphericalAtGoodPlaces hiding S_le_Iso' eig
open _root_.TameTaylorWilesSystems.FormsBaseChangeConditions hiding span_residue_basis_eq_algebraicForms
open _root_.TameTaylorWilesSystems.ReductionIsomorphism hiding red_iso scale
open _root_.TameTaylorWilesSystems.CommonEigenvector₂ hiding exists_common_eigenvector₃ u_ne
open _root_.TameTaylorWilesSystems.IwahoriCharacters _root_.TameTaylorWilesSystems.IntegralUnitriangular₂ _root_.AutomorphyLifting.LR.CongruenceIsotypicEigenvalues _root_.TameTaylorWilesSystems.CgF _root_.TameTaylorWilesSystems.IntegralTwistedLevel _root_.TameTaylorWilesSystems.ReducedTraces _root_.TameTaylorWilesSystems.IntegralEigenvalues₂ _root_.AutomorphyLifting.LR.CongruenceBaseChange _root_.TameTaylorWilesSystems.HeckeOperatorCongruence _root_.AutomorphyLifting.LR.CongruenceReductionIso _root_.AutomorphyLifting.LR.CongruenceEigenvectors _root_.TameTaylorWilesSystems.TypeIdealGenerators
variable {l : ℕ} [Fact l.Prime] {E : Cf l} {F L : Fld} [NumberField L] {T : Finset (Ideal Zb)} {a : ℕ}
  {Γ : Type} [Group Γ] {U Δ : Subgroup Γ} (D : Fac F L T a Γ U) {ι : Type} [Fintype ι] [DecidableEq ι]
theorem point (hFm : TameTaylorWilesSystems.T.FormsFiniteFreeBaseChange) (hH1 : TameTaylorWilesSystems.T.H1) (hBlk : ParahoricCharacters.IwahoriBlockCharacter) {τ : Γ → Matrix ι ι (OE E)}
    (𝒜 : Aut D Δ E τ) {w : Pl L} {P : Ideal Zb} (hw : Gd F T w) (hP : Ov w P) {b : Pl L → Fin a → ℕ}
    (hb : ∀ i, b w i < a) (hmono : Monotone (b w)) {χ : ∀ w : Pl L, Fin a → Fv w → Ql l}
    (hχ : ∀ j, IsTameChar w (χ w j)) (hχ1 : ∀ j y, Valued.v y = 1 → ‖χ w j y - 1‖ < 1)
    (hreg : ∀ i j, b w i ≠ b w j → ∃ y, Valued.v y = 1 ∧ χ w ⟨b w i, hb i⟩ y ≠ χ w ⟨b w j, hb j⟩ y)
    (hq : (Ideal.absNorm w.asIdeal : kl l) = 1) (x : 𝒜.X) (hocc : 𝒜.OccursAtLevel {w} b χ x)
    (hi : Irr (Gal L) (red (𝒜.r x))) :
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
  obtain ⟨f, hf, hf0, u, hu⟩ := exists_iwahori_hecke_eigenvector D hFm hH1 𝒜 hQ' (Finset.mem_singleton_self w) rfl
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
  have hps := 𝒜.ps x w P ϖ (b w) hb (χ w) u hi hw hP hϖ hmono hχ hreg hpar f hfI hf0 hu
  obtain ⟨X, hX, -⟩ := hps
  intro g hg
  refine TypeIdealGenerators.typeIdeal_eq_bot_of_conj_diagonal (fun i => (⟨b w i, hb i⟩ : Fin a)) (fun j => χ w j (rc w P g)) _
    (fun j => ?_) _ X (hX g hg)
  congr 1; ext i; simp [Fin.ext_iff]
end CongruencePoint
end
end LR
end
end AutomorphyLifting
