import Gln.Functoriality.SmallRank.HeckeAlgebras.CongruenceInterpolation.CommonEigenvector
import Gln.Functoriality.SmallRank.HeckeAlgebras.TaylorWilesSystems.BaseLevelHeckeMatrices
import Gln.Functoriality.SmallRank.PadicGroups.ParahoricTypes.PowerSumsTriangularMatrices
import Gln.Functoriality.SmallRank.HeckeAlgebras.TaylorWilesSystems.IdempotentFactorisation
import Gln.Functoriality.SmallRank.PadicGroups.ParahoricTypes.LocalFieldParahorics
section

open scoped Matrix Classical NumberField Pointwise
open IsDedekindDomain IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing

namespace TameTaylorWilesSystems.ResidualOperators₂
noncomputable section
open IwahoriCharacters SphericalAtGoodPlaces CgF IntegralTwistedLevel ReducedTraces IntegralEigenvalues₂ FormsBaseChangeConditions HeckeOperatorCongruence ReductionIsomorphism CommonEigenvector₂ CongruenceKernel HeckeStability TriangularCharpoly OneDimHeckeRatio

theorem pow_comm {R M : Type} [CommRing R] [AddCommGroup M] [Module R M] (A B : Module.End R M) (t : R)
    (S : Submodule R M) (hA : ∀ f ∈ S, A f ∈ S) (hc : ∀ f ∈ S, A (B f) = B (A f)) (k : ℕ) :
    ∀ f ∈ S, ((A - t • 1) ^ k) f ∈ S ∧ ((A - t • 1) ^ k) (B f) = B (((A - t • 1) ^ k) f) := by
  induction k with
  | zero => intro f hf; simpa using hf
  | succ k ih =>
    intro f hf
    obtain ⟨h1, h2⟩ := ih f hf
    rw [pow_succ', Module.End.mul_apply, Module.End.mul_apply, h2]
    simp only [LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply]
    refine ⟨S.sub_mem (hA _ h1) (S.smul_mem _ h1), ?_⟩
    rw [hc _ h1, map_sub, map_smul]

theorem pow_eig {R M : Type} [CommRing R] [AddCommGroup M] [Module R M] (A : Module.End R M) (t c : R)
    {v : M} (h : A v = c • v) (k : ℕ) : ((A - t • 1) ^ k) v = (c - t) ^ k • v := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', Module.End.mul_apply, ih, map_smul]
    simp only [LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply]
    rw [h, ← sub_smul, smul_smul, pow_succ]

theorem gen_stab {R M J : Type} [CommRing R] [AddCommGroup M] [Module R M] (O : J → Module.End R M)
    (t : J → R) (S : Submodule R M) (hO : ∀ j, ∀ f ∈ S, O j f ∈ S) (C : Module.End R M)
    (hCS : ∀ f ∈ S, C f ∈ S) (hc : ∀ j, ∀ f ∈ S, O j (C f) = C (O j f)) {f : M}
    (hf : f ∈ S ⊓ ⨅ j, (O j).maxGenEigenspace (t j)) :
    C f ∈ S ⊓ ⨅ j, (O j).maxGenEigenspace (t j) := by
  refine ⟨hCS f hf.1, (Submodule.mem_iInf _).2 fun j => ?_⟩
  obtain ⟨k, hk⟩ := Module.End.mem_maxGenEigenspace _ _ _ |>.1 ((Submodule.mem_iInf _).1 hf.2 j)
  refine (Module.End.mem_maxGenEigenspace _ _ _).2 ⟨k, ?_⟩
  have := ((pow_comm (O j) C (t j) S (hO j) (hc j) k) f hf.1).2
  rw [this, hk, map_zero]

variable {l : ℕ} [Fact l.Prime] {E : Cf l} {F L : Fld} [NumberField L] {T : Finset (Ideal Zb)} {a : ℕ}
  {Γ : Type} [Group Γ] {U Δ : Subgroup Γ} (D : Fac F L T a Γ U) {ι : Type} [Fintype ι] [DecidableEq ι]
  {τ : Γ → Matrix ι ι (OE E)} (𝒜 : Aut D Δ E τ) {Q : Finset (Pl L)} {b : Pl L → Fin a → ℕ}
  {χ : ∀ w : Pl L, Fin a → Fv w → Ql l}
include 𝒜

theorem rep_K : RepOn U (fun g => (τ g).map (rs E)) :=
  ⟨by beta_reduce; rw [𝒜.rep.1]; exact Matrix.map_one _ (map_zero _) (map_one _),
    fun x hx y hy => by beta_reduce; rw [𝒜.rep.2 x hx y hy]; exact Matrix.map_mul⟩

theorem inv_K : ∀ w, Gd F T w → ∀ g h, (τ (g * D.i w h)).map (rs E) = (τ g).map (rs E) :=
  fun w hw g h => by rw [𝒜.inv w hw g h]

theorem S_fd (hFm : TameTaylorWilesSystems.T.FormsFiniteFreeBaseChange) (hQ : Adm F T Q b χ)
    (hχ1 : ∀ w' ∈ Q, ∀ j y, Valued.v y = 1 → ‖χ w' j y - 1‖ < 1) :
    FiniteDimensional (kl l) (D.S Δ (fun g => (τ g).map (rs E)) Q b 1) := by
  obtain ⟨d, bs, -, -, hspk⟩ := span_residue_basis_eq_algebraicForms D hFm 𝒜 hQ
  rw [Sk_eq D hQ hχ1, ← hspk]
  exact FiniteDimensional.span_of_finite _ (Set.finite_range _)

theorem S_lift (hFm : TameTaylorWilesSystems.T.FormsFiniteFreeBaseChange) (hQ : Adm F T Q b χ)
    (hχ1 : ∀ w' ∈ Q, ∀ j y, Valued.v y = 1 → ‖χ w' j y - 1‖ < 1) {v : Γ → ι → kl l}
    (hvS : v ∈ D.S Δ (fun g => (τ g).map (rs E)) Q b 1) :
    ∃ ft : Γ → ι → Ol l, pf (residue (Ol l)) ft = v ∧
      pf (Ol l).subtype ft ∈ D.S Δ (fun g => (τ g).map (↑)) Q b χ := by
  obtain ⟨d, bs, ⟨-, hsp⟩, -, hspk⟩ := span_residue_basis_eq_algebraicForms D hFm 𝒜 hQ
  have hvk : v ∈ Submodule.span (kl l) (Set.range fun i => pf (residue (Ol l)) (bs i)) := by
    rw [hspk, ← Sk_eq D hQ hχ1]; exact hvS
  obtain ⟨k, hk⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 hvk
  choose kt hkt using fun i => residue_surjective (k i)
  refine ⟨∑ i, kt i • bs i, ?_, ?_⟩
  · rw [← hk, mapCoeff_sum]; exact Finset.sum_congr rfl fun i _ => by rw [pf_smul, hkt]
  · rw [← hsp, mapCoeff_sum]
    exact Submodule.sum_mem _ fun i _ => by
      rw [pf_smul]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

theorem sphericalHecke_mem_residualForms (hQ : Adm F T Q b χ) {w0 : Pl L} (hw0 : Gd F T w0) (hnot : w0 ∉ Q)
    (hap : ∀ w' ∈ Q, Apart F w0 w') (g : Gv w0 a) {f : Γ → ι → kl l}
    (hf : f ∈ D.S Δ (fun g => (τ g).map (rs E)) Q b 1) :
    hkR (D.tr w0 (kl l) ι) (Kx w0 a) (Kx w0 a) 1 g f ∈ D.S Δ (fun g => (τ g).map (rs E)) Q b 1 :=
  TaylorWilesLevels.hkS a F L T Γ U Δ D ι (kl l) _ Q b 1 w0 (Kx w0 a) 1 g ParahoricHeckeTheory.finIdx (rep_K D 𝒜) (inv_K D 𝒜)
    (adm_one hQ) hw0 (fun w' hw' _ => hap w' hw') (fun h => absurd h hnot) (fun _ => ⟨rfl, rfl⟩)
    (fun _ _ _ => rfl) f hf

theorem iwahoriHecke_mem_residualForms (hQ : Adm F T Q b χ) {w : Pl L} (hwQ : w ∈ Q) (hb : b w = fun i => i.val)
    (g : Gv w a) {f : Γ → ι → kl l} (hf : f ∈ D.S Δ (fun g => (τ g).map (rs E)) Q b 1) :
    hkR (D.tr w (kl l) ι) (IwahoriSubgroup₃ w a) (IwahoriSubgroup₃ w a) 1 g f ∈ D.S Δ (fun g => (τ g).map (rs E)) Q b 1 :=
  TaylorWilesLevels.hkS a F L T Γ U Δ D ι (kl l) _ Q b 1 w (IwahoriSubgroup₃ w a) 1 g ParahoricHeckeTheory.finIdx (rep_K D 𝒜) (inv_K D 𝒜)
    (adm_one hQ) (hQ.1 w hwQ).1 (fun w' hw' hne => hQ.2 w hwQ w' hw' (Ne.symm hne))
    (fun _ => ⟨by rw [hb], funext fun g => by rw [Pi.one_apply, Pi.one_apply, blockChar_trivial]⟩)
    (fun h => absurd hwQ h) (fun _ _ _ => rfl) f hf

theorem residualForms_le_iwahoriFixed (hQ : Adm F T Q b χ) {w : Pl L} (hwQ : w ∈ Q) (hb : b w = fun i => i.val) :
    D.S Δ (fun g => (τ g).map (rs E)) Q b 1 ≤ Iso (D.tr w (kl l) ι) (IwahoriSubgroup₃ w a) 1 := by
  have := S_le_Iso_at D (τ := fun g => (τ g).map (rs E)) (rep_K D 𝒜).1 (inv_K D 𝒜)
    (adm_one (B := kl l) hQ) hwQ (Δ := Δ)
  rw [hb] at this
  have e : chB w (fun i : Fin a => i.val) ((1 : ∀ w : Pl L, Fin a → Fv w → kl l) w) = 1 :=
    funext fun g => by rw [Pi.one_apply, Pi.one_apply, blockChar_trivial]
  rwa [e] at this

theorem sphericalHecke_comm_residualForms (hFm : TameTaylorWilesSystems.T.FormsFiniteFreeBaseChange) (hQ : Adm F T Q b χ)
    (hχ1 : ∀ w' ∈ Q, ∀ j y, Valued.v y = 1 → ‖χ w' j y - 1‖ < 1) {w1 w2 : Pl L} {P1 P2 : Ideal Zb}
    {φ1 φ2 : G} {ϖ1 : (Fv w1)ˣ} {ϖ2 : (Fv w2)ˣ} (h1 : Gd F T w1) (h2 : Gd F T w2)
    (a1 : ∀ w' ∈ Q, Apart F w1 w') (a2 : ∀ w' ∈ Q, Apart F w2 w') (o1 : Ov w1 P1) (o2 : Ov w2 P2)
    (u1 : Unif ϖ1) (u2 : Unif ϖ2) (f1 : IsFrob L P1 φ1) (f2 : IsFrob L P2 φ2) {f : Γ → ι → kl l}
    (hf : f ∈ D.S Δ (fun g => (τ g).map (rs E)) Q b 1) :
    hkR (D.tr w1 (kl l) ι) (Kx w1 a) (Kx w1 a) 1 (diagonalPowerOnSet ϖ1 (firstS a 1))
      (hkR (D.tr w2 (kl l) ι) (Kx w2 a) (Kx w2 a) 1 (diagonalPowerOnSet ϖ2 (firstS a 1)) f) =
    hkR (D.tr w2 (kl l) ι) (Kx w2 a) (Kx w2 a) 1 (diagonalPowerOnSet ϖ2 (firstS a 1))
      (hkR (D.tr w1 (kl l) ι) (Kx w1 a) (Kx w1 a) 1 (diagonalPowerOnSet ϖ1 (firstS a 1)) f) := by
  obtain ⟨ft, rfl, hF⟩ := S_lift D 𝒜 hFm hQ hχ1 hf
  rw [← mapCoeff_heckeOperator_spherical, ← mapCoeff_heckeOperator_spherical, ← mapCoeff_heckeOperator_spherical, ← mapCoeff_heckeOperator_spherical]
  congr 1
  apply mapCoeff_injective₂ (Ol l).subtype Subtype.val_injective
  rw [mapCoeff_heckeOperator_spherical, mapCoeff_heckeOperator_spherical, mapCoeff_heckeOperator_spherical, mapCoeff_heckeOperator_spherical]
  refine TaylorWilesLevels.comm_of_pieces (fun x => 𝒜.V x ⊓ D.S Δ (fun g => (τ g).map (↑)) Q b χ) _ _
    (fun x => ⟨_, fun f hf => eig D 𝒜 hQ x h1 a1 o1 u1 f1 hf⟩)
    (fun x => ⟨_, fun f hf => eig D 𝒜 hQ x h2 a2 o2 u2 f2 hf⟩) _ (𝒜.span Q b χ hQ hF)
end
end TameTaylorWilesSystems.ResidualOperators₂
end
section

open scoped Matrix Classical NumberField Pointwise
open IsDedekindDomain IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing

namespace TameTaylorWilesSystems.ResidualEigenvalues
noncomputable section
open IwahoriCharacters SphericalAtGoodPlaces CgF IntegralTwistedLevel ReducedTraces IntegralEigenvalues₂ FormsBaseChangeConditions HeckeOperatorCongruence ReductionIsomorphism CommonEigenvector₂ CongruenceKernel HeckeStability TriangularCharpoly OneDimHeckeRatio ResidualOperators₂

variable {l : ℕ} [Fact l.Prime] {E : Cf l} {F L : Fld} [NumberField L] {T : Finset (Ideal Zb)} {a : ℕ}
  {Γ : Type} [Group Γ] {U Δ : Subgroup Γ} (D : Fac F L T a Γ U) {ι : Type} [Fintype ι] [DecidableEq ι]

theorem core {τ : Γ → Matrix ι ι (OE E)} (𝒜 : Aut D Δ E τ) {Q : Finset (Pl L)} {b : Pl L → Fin a → ℕ}
    {χ : ∀ w : Pl L, Fin a → Fv w → Ql l} (hQ : Adm F T Q b χ) {w : Pl L} (hwQ : w ∈ Q)
    (hb : b w = fun i => i.val) (hχ1 : ∀ w' ∈ Q, ∀ j y, Valued.v y = 1 → ‖χ w' j y - 1‖ < 1)
    (hreg : ∀ i j : Fin a, i ≠ j → ∃ y, Valued.v y = 1 ∧ χ w i y ≠ χ w j y) {ρb : Rep a (kl l)}
    (hCM : PolarisedDeformation.CM F L) (ha : 0 < a) (hρ : IsHom (Gal L) ρb) (hirr : Irr (Gal L) ρb) {P : Ideal Zb}
    {φ : G} {ϖ : (Fv w)ˣ} (hOv : Ov w P) (hφ : IsFrob L P φ) (hrc : rc w P φ⁻¹ = ϖ) (hϖ : Unif ϖ)
    (ϖ' : ∀ w' : Pl L, (Fv w')ˣ) (hϖ' : ∀ w', Unif (ϖ' w')) (x₀ : 𝒜.X) (hx₀ : HasSameResidualTraces L ρb (𝒜.r x₀))
    (hqa : (Ideal.absNorm w.asIdeal : kl l) = 1 ∨ a = 1) :
    let J := {j : Pl L × Ideal Zb × G // Gd F T j.1 ∧ Ov j.1 j.2.1 ∧ IsFrob L j.2.1 j.2.2 ∧
      ∀ w' ∈ Q, Apart F j.1 w'}
    let O : J → Module.End (kl l) (Γ → ι → kl l) := fun j =>
      hkR (D.tr j.1.1 (kl l) ι) (Kx j.1.1 a) (Kx j.1.1 a) 1 (diagonalPowerOnSet (ϖ' j.1.1) (firstS a 1))
    let t : J → kl l := fun j => (ρb j.1.2.2⁻¹).val.trace
    ∀ j ≤ a, ∃ M : ℕ, ∀ m ∈ D.S Δ (fun g => (τ g).map (rs E)) Q b 1 ⊓
        ⨅ j', (O j').maxGenEigenspace (t j'),
      ((∑ S ∈ Finset.univ.powersetCard j, hkR (D.tr w (kl l) ι) (IwahoriSubgroup₃ w a) (IwahoriSubgroup₃ w a) 1 (diagonalPowerOnSet ϖ S) -
        ((ρb φ⁻¹).val.charpoly.roots).esymm j • 1 : Module.End (kl l) (Γ → ι → kl l)) ^ M) m = 0 := by
  intro J O t j _
  have hFm := TameTaylorWilesSystems.T.formsFreeBaseChange_holds
  have hH1 := ParahoricHeckeTheory.h1
  set Sk := D.S Δ (fun g => (τ g).map (rs E)) Q b 1 with hSk
  have hfd : FiniteDimensional (kl l) Sk := S_fd D 𝒜 hFm hQ hχ1
  let op : Finset (Fin a) → Module.End (kl l) (Γ → ι → kl l) := fun S =>
    hkR (D.tr w (kl l) ι) (IwahoriSubgroup₃ w a) (IwahoriSubgroup₃ w a) 1 (diagonalPowerOnSet ϖ S)
  let B : J ⊕ Finset (Fin a) → Module.End (kl l) (Γ → ι → kl l) := Sum.elim O op
  have hiso : ∀ f ∈ Sk, f ∈ Iso (D.tr w (kl l) ι) (IwahoriSubgroup₃ w a) 1 := fun f hf => residualForms_le_iwahoriFixed D 𝒜 hQ hwQ hb hf
  have hOst : ∀ j', ∀ f ∈ Sk, O j' f ∈ Sk := fun j' f hf =>
    sphericalHecke_mem_residualForms D 𝒜 hQ j'.2.1 (not_mem_of_apart j'.2.2.1 j'.2.2.2.2) j'.2.2.2.2 _ hf
  have hopst : ∀ S, ∀ f ∈ Sk, op S f ∈ Sk := fun S f hf => iwahoriHecke_mem_residualForms D 𝒜 hQ hwQ hb _ hf
  have hBst : ∀ i, ∀ f ∈ Sk, B i f ∈ Sk := by
    rintro (j' | S) f hf
    · exact hOst j' f hf
    · exact hopst S f hf
  have hOO : ∀ j1 j2, ∀ f ∈ Sk, O j1 (O j2 f) = O j2 (O j1 f) := fun j1 j2 f hf =>
    sphericalHecke_comm_residualForms D 𝒜 hFm hQ hχ1 j1.2.1 j2.2.1 j1.2.2.2.2 j2.2.2.2.2 j1.2.2.1 j2.2.2.1 (hϖ' _) (hϖ' _)
      j1.2.2.2.1 j2.2.2.2.1 hf
  have hOop : ∀ j1 S, ∀ f, O j1 (op S f) = op S (O j1 f) := fun j1 S f =>
    (TaylorWilesLevels.hkC a F L T Γ U D ι (kl l) (kl l) j1.1.1 w (Kx j1.1.1 a) (IwahoriSubgroup₃ w a) 1 1 _ (diagonalPowerOnSet ϖ S)
      (RingHom.id _) ParahoricHeckeTheory.finIdx j1.2.1 (hQ.1 w hwQ).1 (j1.2.2.2.2 w hwQ) (Or.inl rfl)).1 f
  have hopop : ∀ S S', ∀ f ∈ Sk, op S (op S' f) = op S' (op S f) := fun S S' f hf => by
    have h1 := op_mul (D.tr w (kl l) ι) hH1 hqa ϖ (nS S) (nS S') (hiso f hf)
    have h2 := op_mul (D.tr w (kl l) ι) hH1 hqa ϖ (nS S') (nS S) (hiso f hf)
    exact h1.trans (by rw [add_comm]; exact h2.symm)
  have hBB : ∀ i i', ∀ f ∈ Sk, B i (B i' f) = B i' (B i f) := by
    rintro (j1 | S) (j2 | S') f hf
    · exact hOO j1 j2 f hf
    · exact hOop j1 S' f
    · exact (hOop j2 S f).symm
    · exact hopop S S' f hf
  set e := ((ρb φ⁻¹).val.charpoly.roots).esymm j with he
  set N : Module.End (kl l) (Γ → ι → kl l) :=
    ∑ S ∈ Finset.univ.powersetCard j, op S - e • 1 with hN
  have hNf : ∀ f, N f = ∑ S ∈ Finset.univ.powersetCard j, op S f - e • f := fun f => by
    simp [hN, LinearMap.sum_apply]
  have hNS : ∀ f ∈ Sk, N f ∈ Sk := fun f hf => by
    rw [hNf]
    exact Sk.sub_mem (Sk.sum_mem fun S _ => hopst S f hf) (Sk.smul_mem _ hf)
  have hNB : ∀ i, ∀ f ∈ Sk, N (B i f) = B i (N f) := fun i f hf => by
    rw [hNf, hNf, map_sub, map_sum, map_smul]
    congr 1
    exact Finset.sum_congr rfl fun S _ => hBB (Sum.inr S) i f hf
  set W := Sk ⊓ ⨅ j', (O j').maxGenEigenspace (t j') with hW
  haveI : FiniteDimensional (kl l) W := Submodule.finiteDimensional_of_le inf_le_left
  have hWst : ∀ i, ∀ f ∈ W, B i f ∈ W := fun i f hf =>
    gen_stab O t Sk hOst (B i) (hBst i) (fun j' f hf => hBB (Sum.inl j') i f hf) hf
  have hNW : ∀ f ∈ W, N f ∈ W := fun f hf =>
    gen_stab O t Sk hOst N hNS (fun j' f hf => (hNB (Sum.inl j') f hf).symm) hf
  refine NilpotentOfEigenvalues.nil_of_eig B N W (fun i i' f hf => hBB i i' f hf.1) (fun i f hf => hNB i f hf.1) hWst hNW ?_
  intro v hvW hv0 hev
  choose c hc using hev
  have hvS : v ∈ Sk := hvW.1
  have hvI := hiso v hvS
  let cS : Finset (Fin a) → kl l := fun S => c (Sum.inr S)
  have hcS : ∀ S, hkR (D.tr w (kl l) ι) (IwahoriSubgroup₃ w a) (IwahoriSubgroup₃ w a) 1 (diagonalPowerOnSet ϖ S) v = cS S • v :=
    fun S => hc (Sum.inr S)
  have hcT : ∀ j', O j' v = t j' • v := by
    intro j'
    have h1 : O j' v = c (Sum.inl j') • v := hc (Sum.inl j')
    obtain ⟨k, hk⟩ := (Module.End.mem_maxGenEigenspace _ _ _).1 ((Submodule.mem_iInf _).1 hvW.2 j')
    rw [pow_eig _ _ _ h1] at hk
    have h2 := (smul_eq_zero.1 hk).resolve_right hv0
    have h3 : c (Sum.inl j') = t j' := by
      by_contra hne
      exact pow_ne_zero _ (sub_ne_zero.2 hne) h2
    rw [h1, h3]
  obtain ⟨x, f, co, hf, hf0, hCg, hco⟩ := lift_eig D 𝒜 hFm hQ hwQ hb hχ1 ρb hCM x₀ hx₀ hϖ ϖ' hϖ' hvS
    hv0 (fun w' P' φ' h1 h2 h3 h4 => hcT ⟨(w', P', φ'), h1, h2, h3, h4⟩)
    (fun i => cS (firstS a i)) (fun i => hcS _)
  have hres : ∀ i, residue (Ol l) (co i) ≠ 0 := fun i => by
    rw [(hco i).1]; exact c_ne _ hH1 hqa hvI hv0 hcS _
  have hq : ∀ i : Fin a, (Ideal.absNorm w.asIdeal : kl l) ^ i.val = 1 := fun i => by
    rcases hqa with h | h
    · rw [h, one_pow]
    · have : i.val = 0 := by have := i.2; omega
      rw [this, pow_zero]
  have hroots := beta_eq D 𝒜 hQ hwQ hb hreg ha hρ hirr hOv hφ hrc hϖ hf hf0 hCg hres
    (fun i => (hco i).2) hq
  have hθ : (fun i : Fin a => residue (Ol l) (co i.succ) / residue (Ol l) (co i.castSucc)) =
      fun i => cS {i} := funext fun i => by
    rw [(hco _).1, (hco _).1]
    exact c_ratio _ hH1 hqa hvI hv0 hcS i
  rw [hθ] at hroots
  rw [hNf, he, hroots, Finset.esymm_map_val, Finset.sum_smul]
  refine sub_eq_zero.2 (Finset.sum_congr rfl fun S _ => ?_)
  rw [← c_prod _ hH1 hqa hvI hv0 hcS S]
  exact hcS S
end
end TameTaylorWilesSystems.ResidualEigenvalues

namespace TameTaylorWilesSystems.TaylorWilesLevels
open scoped Matrix Classical NumberField Pointwise
open IsDedekindDomain IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing

theorem eigHyp : EigHyp := by
  intro l a _ E F L _ T ρb Γ _ U Δ D ι _ _ τ 𝒜 Q b w P φ ϖ ϖ' N hRes hAdm hwQ hGd hap hOv hφ hrc hϖ
    hϖ' haN hd hx
  obtain ⟨x₀, -, hx₀⟩ := hx
  obtain ⟨χw, hχ, hχ1, hreg⟩ := RootOfUnityCharacter₂.exists_chi (l := l) w a N haN hd
  have ha : 0 < a := hRes.odd.pos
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
end TameTaylorWilesSystems.TaylorWilesLevels
end
section

open scoped Matrix Classical NumberField Pointwise
open IsDedekindDomain IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing

namespace TameTaylorWilesSystems.ResidualLifting
noncomputable section
open IwahoriCharacters SphericalAtGoodPlaces CgF IntegralTwistedLevel ReducedTraces IntegralEigenvalues₂ FormsBaseChangeConditions HeckeOperatorCongruence ReductionIsomorphism CommonEigenvector₂ CongruenceKernel HeckeStability TriangularCharpoly OneDimHeckeRatio ResidualOperators₂

variable {l : ℕ} [Fact l.Prime] {E : Cf l} {F L : Fld} [NumberField L] {T : Finset (Ideal Zb)} {a : ℕ}
  {Γ : Type} [Group Γ] {U Δ : Subgroup Γ} (D : Fac F L T a Γ U) {ι : Type} [Fintype ι] [DecidableEq ι]

theorem red_mem {τ : Γ → Matrix ι ι (OE E)} {Q : Finset (Pl L)} {b : Pl L → Fin a → ℕ}
    {χ : ∀ w : Pl L, Fin a → Fv w → Ql l} (hQ : Adm F T Q b χ)
    (hχ1 : ∀ w ∈ Q, ∀ j y, Valued.v y = 1 → ‖χ w j y - 1‖ < 1) {g : Γ → ι → Ol l}
    (hg : pf (Ol l).subtype g ∈ D.S Δ (fun g => (τ g).map (↑)) Q b χ) :
    pf (residue (Ol l)) g ∈ D.S Δ (fun g => (τ g).map (rs E)) Q b 1 := by
  rw [Sk_eq D hQ hχ1]
  have h : g ∈ AlgebraicForms₃ Δ (D.lev Q b) (τO D Q b χ (fun g => (τ g).map (↑))) := by
    refine ⟨fun δ hδ x => ?_, fun u hu x => ?_⟩
    · funext i
      exact Subtype.ext (congrFun (hg.1 δ hδ x) i)
    · funext i
      apply Subtype.ext
      have h2 := congrFun (hg.2 u hu x) i
      have e : (τO D Q b χ (fun g => (τ g).map ((↑) : OE E → Ql l)) u).map (Ol l).subtype =
          tw D Q b χ (fun g => (τ g).map ((↑) : OE E → Ql l)) u := map_τO D hQ (fun g _ => hint τ g) hu
      have key : ∀ (M : Matrix ι ι (Ol l)) (v : ι → Ol l), (Ol l).subtype ((M *ᵥ v) i) =
          (M.map (Ol l).subtype *ᵥ fun j => (Ol l).subtype (v j)) i := fun M v =>
        RingHom.map_mulVec (Ol l).subtype M v i
      have h3 := key (τO D Q b χ (fun g => (τ g).map ((↑) : OE E → Ql l)) u) (g (x * u))
      rw [e] at h3
      exact h3.trans h2
  exact TaylorWilesLevels.forms_map₂ Δ _ _ (residue (Ol l)) g h

theorem lift_fix (hFm : TameTaylorWilesSystems.T.FormsFiniteFreeBaseChange) (hH1 : TameTaylorWilesSystems.T.H1) {τ : Γ → Matrix ι ι (OE E)} (𝒜 : Aut D Δ E τ)
    {Q : Finset (Pl L)} {b : Pl L → Fin a → ℕ} {χ : ∀ w : Pl L, Fin a → Fv w → Ql l}
    (hQ : Adm F T Q b χ) {w : Pl L} (hwQ : w ∈ Q) (hb : b w = fun i => i.val)
    (hχ1 : ∀ w' ∈ Q, ∀ j y, Valued.v y = 1 → ‖χ w' j y - 1‖ < 1)
    (hq : (Ideal.absNorm w.asIdeal : kl l) = 1 ∨ a = 1) {ϖ : (Fv w)ˣ} (hϖ : Unif ϖ) (x : 𝒜.X)
    {ft : Γ → ι → Ol l} (hft : pf (Ol l).subtype ft ∈ 𝒜.V x ⊓ D.S Δ (fun g => (τ g).map (↑)) Q b χ)
    (h0 : pf (residue (Ol l)) ft ≠ 0) (Ls : Finset (Fin a)) (αb : kl l)
    (hnil : ∀ s ∈ Ls, ∃ M : ℕ, ((hkR (D.tr w (kl l) ι) (IwahoriSubgroup₃ w a) (IwahoriSubgroup₃ w a) 1 (diagonalPowerOnSet ϖ {s}) - αb • 1) ^ M)
      (pf (residue (Ol l)) ft) = 0) :
    ∃ (f : Γ → ι → Ql l) (co : Fin (a + 1) → Ol l),
      f ∈ 𝒜.V x ⊓ D.S Δ (fun g => (τ g).map (↑)) Q b χ ∧ f ≠ 0 ∧
      (∀ i : Fin (a + 1), residue (Ol l) (co i) ≠ 0 ∧
        hkR (D.tr w (Ql l) ι) (IwahoriSubgroup₃ w a) (IwahoriSubgroup₃ w a) (chB w (fun i => i.val) (χ w)) (diagonalPowerOnSet ϖ (firstS a i)) f =
          (co i : Ql l) • f) ∧
      ∀ s ∈ Ls, residue (Ol l) (co s.succ) / residue (Ol l) (co s.castSucc) = αb := by
  have hχ' : ∀ j, IsTameChar w (χ w j) := (hQ.1 w hwQ).2.2.2
  set Sk := D.S Δ (fun g => (τ g).map (rs E)) Q b 1 with hSk
  have hfd : FiniteDimensional (kl l) Sk := S_fd D 𝒜 hFm hQ hχ1
  let W : Submodule (Ql l) (Γ → ι → Ql l) := 𝒜.V x ⊓ D.S Δ (fun g => (τ g).map (↑)) Q b χ
  let op : Finset (Fin a) → Module.End (kl l) (Γ → ι → kl l) := fun S =>
    hkR (D.tr w (kl l) ι) (IwahoriSubgroup₃ w a) (IwahoriSubgroup₃ w a) 1 (diagonalPowerOnSet ϖ S)
  have hiso : ∀ f ∈ Sk, f ∈ Iso (D.tr w (kl l) ι) (IwahoriSubgroup₃ w a) 1 := fun f hf => residualForms_le_iwahoriFixed D 𝒜 hQ hwQ hb hf
  have hopst : ∀ S, ∀ f ∈ Sk, op S f ∈ Sk := fun S f hf => iwahoriHecke_mem_residualForms D 𝒜 hQ hwQ hb _ hf
  have hopop : ∀ S S', ∀ f ∈ Sk, op S (op S' f) = op S' (op S f) := fun S S' f hf => by
    have h1 := op_mul (D.tr w (kl l) ι) hH1 hq ϖ (nS S) (nS S') (hiso f hf)
    have h2 := op_mul (D.tr w (kl l) ι) hH1 hq ϖ (nS S') (nS S) (hiso f hf)
    exact h1.trans (by rw [add_comm]; exact h2.symm)
  let Y : Submodule (kl l) (Γ → ι → kl l) :=
    { carrier := {v | ∃ g : Γ → ι → Ol l, pf (Ol l).subtype g ∈ W ∧ pf (residue (Ol l)) g = v}
      add_mem' := by
        rintro _ _ ⟨g, hg, rfl⟩ ⟨g', hg', rfl⟩
        exact ⟨g + g', by rw [mapCoeff_add]; exact W.add_mem hg hg', mapCoeff_add _ _ _⟩
      zero_mem' := ⟨0, by rw [mapCoeff_zero]; exact W.zero_mem, mapCoeff_zero _⟩
      smul_mem' := by
        rintro c _ ⟨g, hg, rfl⟩
        obtain ⟨ct, rfl⟩ := residue_surjective c
        refine ⟨ct • g, ?_, by rw [pf_smul]⟩
        rw [pf_smul]
        exact W.smul_mem _ hg }
  have hYS : ∀ v ∈ Y, v ∈ Sk := by
    rintro _ ⟨g, hg, rfl⟩
    exact red_mem D hQ hχ1 hg.2
  have hYst : ∀ S, ∀ v ∈ Y, op S v ∈ Y := by
    rintro S _ ⟨g, hg, rfl⟩
    refine ⟨hkR (D.tr w (Ol l) ι) (IwahoriSubgroup₃ w a) (IwahoriSubgroup₃ w a) (ψO (χ w)) (diagonalPowerOnSet ϖ S) g, ?_, U_K D hχ' (hχ1 w hwQ) _ g⟩
    rw [U_Q D hχ']
    exact U_stab D 𝒜 hQ hwQ hb ϖ _ x hg
  let Oj : Ls → Module.End (kl l) (Γ → ι → kl l) := fun s => op {s.1}
  let Z : Submodule (kl l) (Γ → ι → kl l) := Y ⊓ ⨅ s, (Oj s).maxGenEigenspace ((fun _ => αb) s)
  have hZst : ∀ S, ∀ v ∈ Z, op S v ∈ Z := fun S v hv =>
    gen_stab Oj (fun _ => αb) Y (fun s => hYst _) (op S) (hYst S)
      (fun s f hf => hopop _ _ f (hYS f hf)) hv
  have hZS : ∀ v ∈ Z, v ∈ Sk := fun v hv => hYS v hv.1
  have hv0Z : pf (residue (Ol l)) ft ∈ Z := by
    refine ⟨⟨ft, hft, rfl⟩, (Submodule.mem_iInf _).2 fun s => ?_⟩
    obtain ⟨M, hM⟩ := hnil s.1 s.2
    exact (Module.End.mem_maxGenEigenspace _ _ _).2 ⟨M, hM⟩
  haveI : FiniteDimensional (kl l) Z := Submodule.finiteDimensional_of_le (S₂ := Sk) hZS
  haveI : Nontrivial Z := Submodule.nontrivial_iff_ne_bot.2
    ((Submodule.ne_bot_iff _).2 ⟨_, hv0Z, h0⟩)
  let fo : Finset (Fin a) → Module.End (kl l) Z := fun S => (op S).restrict (hZst S)
  have hfo : ∀ S S', Commute (fo S) (fo S') := fun S S' =>
    LinearMap.ext fun v => Subtype.ext (hopop S S' v (hZS v v.2))
  obtain ⟨v', hv'0, hv'⟩ := CommonEigenvectors.common_eig fo hfo
  choose cS hcS' using hv'
  obtain ⟨v, hvZ⟩ := v'
  have hv0 : v ≠ 0 := fun e => hv'0 (Subtype.ext e)
  have hcS : ∀ S, hkR (D.tr w (kl l) ι) (IwahoriSubgroup₃ w a) (IwahoriSubgroup₃ w a) 1 (diagonalPowerOnSet ϖ S) v = cS S • v := fun S =>
    congrArg Subtype.val (hcS' S)
  have hvS : v ∈ Sk := hZS v hvZ
  have hvI := hiso v hvS
  have hαb : ∀ s ∈ Ls, cS {s} = αb := by
    intro s hs
    obtain ⟨k, hk⟩ := (Module.End.mem_maxGenEigenspace _ _ _).1
      ((Submodule.mem_iInf _).1 hvZ.2 ⟨s, hs⟩)
    have h1 : Oj ⟨s, hs⟩ v = cS {s} • v := hcS {s}
    rw [pow_eig _ _ _ h1] at hk
    have h2 := (smul_eq_zero.1 hk).resolve_right hv0
    by_contra hne
    exact pow_ne_zero _ (sub_ne_zero.2 hne) h2
  obtain ⟨g, hgW, hgv⟩ := hvZ.1
  have hfdS : FiniteDimensional (Ql l) (D.S Δ (fun g => (τ g).map ((↑) : OE E → Ql l)) Q b χ) := by
    obtain ⟨d, bs, ⟨-, hsp⟩, -⟩ := span_residue_basis_eq_algebraicForms D hFm 𝒜 hQ
    rw [← hsp]; exact FiniteDimensional.span_of_finite _ (Set.finite_range _)
  haveI : FiniteDimensional (Ql l) W := Submodule.finiteDimensional_of_le inf_le_right
  let A : Fin (a + 1) → Module.End (Ql l) (Γ → ι → Ql l) := fun i =>
    hkR (D.tr w (Ql l) ι) (IwahoriSubgroup₃ w a) (IwahoriSubgroup₃ w a) (chB w (fun i => i.val) (χ w)) (diagonalPowerOnSet ϖ (firstS a i))
  have hst : ∀ i, ∀ f ∈ W, A i f ∈ W := fun i f hf => U_stab D 𝒜 hQ hwQ hb ϖ _ x hf
  let Wf : Unit → Submodule (Ql l) (Γ → ι → Ql l) := fun _ => W
  have hG : ∀ (i : Fin (a + 1)) (c : Ql l), (∃ f ∈ W, f ≠ 0 ∧ A i f = c • f) →
      (∃ co : Ol l, (co : Ql l) = c ∧ residue (Ol l) co = cS (firstS a i)) ∨ IsIntegralPreservingOperator Wf v (A i - c • 1) := by
    rintro i c ⟨f, hf, h0, he⟩
    have hn := int_eig D hFm 𝒜 hQ hχ' _ hf.2 h0 he
    let co : Ol l := ⟨c, mem_padicClosureIntegers_iff_norm_le_one₂.2 hn⟩
    by_cases hr : residue (Ol l) co = cS (firstS a i)
    · exact Or.inl ⟨co, rfl, hr⟩
    · exact Or.inr (Kp_sub_smul_one_of_residue_ne (AO := hkR (D.tr w (Ol l) ι) (IwahoriSubgroup₃ w a) (IwahoriSubgroup₃ w a) (ψO (χ w)) (diagonalPowerOnSet ϖ (firstS a i)))
        (AK := hkR (D.tr w (kl l) ι) (IwahoriSubgroup₃ w a) (IwahoriSubgroup₃ w a) 1 (diagonalPowerOnSet ϖ (firstS a i)))
        (fun _ f hf => hst i f hf) (U_Q D hχ' _) (U_K D hχ' (hχ1 w hwQ) _) (hcS _) co hr)
  rcases NilpotentOfEigenvalues.ds A (fun i c => ∃ co : Ol l, (co : Ql l) = c ∧ residue (Ol l) co = cS (firstS a i)) (IsIntegralPreservingOperator Wf v)
    Kp_one_holds (fun _ _ => Kp_mul_of_Kp) _ W inferInstance le_rfl hst
    (fun i j f hf => U_comm D 𝒜 hQ hwQ hb hϖ i j hf.2) hG with ⟨f, hf, hf0, he⟩ | ⟨P, hP, hz⟩
  · choose c hc he' using he
    choose co hco hco' using hc
    refine ⟨f, co, hf, hf0, fun i => ⟨?_, by rw [hco]; exact he' i⟩, fun s hs => ?_⟩
    · rw [hco' i]; exact c_ne _ hH1 hq hvI hv0 hcS _
    · rw [hco', hco', ← hαb s hs]
      exact c_ratio _ hH1 hq hvI hv0 hcS s
  · exact (false_of_Kp_of_apply_eq_zero hP hgv (hz _ hgW) hv0).elim
end
end TameTaylorWilesSystems.ResidualLifting
end
section

open scoped Matrix Classical NumberField Pointwise
open IsDedekindDomain IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing TameTaylorWilesSystems.CommonEigenvectors

namespace TameTaylorWilesSystems.TaylorWilesLevels
noncomputable section

theorem par_congr {K : Type} [Field K] [NumberField K] {v : HeightOneSpectrum (𝓞 K)} {a : ℕ}
    {b b' : Fin a → ℕ} (h : ∀ i j, b j < b i ↔ b' j < b' i) : Par v b = Par v b' := by
  unfold Par
  simp only [h]

theorem map_esymm {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (s : Multiset R) (j : ℕ) :
    f (s.esymm j) = (s.map f).esymm j := by
  simp only [Multiset.esymm, map_multiset_sum, Multiset.powersetCard_map, Multiset.map_map,
    Function.comp_def, map_multiset_prod]

theorem b2_mono (a n : ℕ) : Monotone (b2 a n) := by
  intro i j h
  have h' : i.val ≤ j.val := h
  simp only [b2]
  split_ifs <;> omega

namespace TaylorWilesLevelData₃
variable {c : Ctx} (d : TaylorWilesLevelData₃ c)

lemma w_inj : Function.Injective d.w := by
  intro i j e
  by_contra h
  refine d.w_apart i j (Ne.symm h) (d.Q.P i) (d.Q.P i) (d.taylorWilesPlace_liesOver i) (e ▸ d.taylorWilesPlace_liesOver i) ?_
  exact ⟨1, one_mem _, (one_smul _ _).symm⟩

lemma idx_w (i : Fin d.q) (h : ∃ i', d.w i' = d.w i) : d.idx (d.w i) h = i :=
  d.w_inj (d.w_idx _ h)

lemma blockType_apply_place (i : Fin d.q) : d.bQ (d.w i) = if d.n i = c.a then 0 else b2 c.a (d.n i) := by
  have h : ∃ i', d.w i' = d.w i := ⟨i, rfl⟩
  simp only [bQ, dif_pos h, d.idx_w i h]

lemma parahoric_blockType (i : Fin d.q) : Par (d.w i) (d.bQ (d.w i)) = Par (d.w i) (b2 c.a (d.n i)) := by
  rw [blockType_apply_place]
  split_ifs with h
  · refine par_congr fun x y => ?_
    simp only [b2, h, Pi.zero_apply, lt_self_iff_false, false_iff]
    have := x.2
    have := y.2
    split_ifs <;> omega
  · rfl

lemma n_le (i : Fin d.q) : d.n i ≤ c.a := by
  refine (Multiset.count_le_card _ _).trans ?_
  refine (Polynomial.card_roots' _).trans ?_
  rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]

lemma blockType_monotone (i : Fin d.q) : Monotone (d.bQ (d.w i)) := by
  rw [blockType_apply_place]
  split_ifs
  · exact monotone_const
  · exact b2_mono _ _

lemma blockType_lt (i : Fin d.q) (x : Fin c.a) : d.bQ (d.w i) x < c.a := by
  have := x.2
  have := d.n_le i
  rw [blockType_apply_place]
  split_ifs with h
  · simpa using by omega
  · simp only [b2]
    split_ifs <;> omega

lemma frob_gal (i : Fin d.q) : (d.Q.φ i)⁻¹ ∈ Gal c.L :=
  inv_mem (d.w_frob i).1

lemma β_card (i : Fin d.q) : (d.β i).card = c.a := by
  rw [β, IsAlgClosed.card_roots_eq_natDegree, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]

lemma taylorWilesPlaceHypotheses₂ (i : Fin d.q) : d.TaylorWilesPlaceHypotheses i := by
  have hfin : Finite (rs c.E).range := by
    by_contra h
    have h' := not_finite_iff_infinite.1 h
    have := c.card
    rw [Nat.card_eq_zero_of_infinite] at this
    exact absurd this (Nat.not_lt_zero _)
  refine ⟨hfin, fun b hb => ?_, ?_, d.β_card i, rfl, c.card⟩
  · exact c.eig _ (d.frob_gal i) b (Polynomial.isRoot_of_mem_roots hb)
  · obtain ⟨x, hx⟩ : rs c.E (d.Q.α i) ∈ (rs c.E).range := ⟨_, rfl⟩
    by_cases h0 : rs c.E (d.Q.α i) = 0
    · rw [αb, h0, inv_zero]; exact zero_mem _
    · have hF := Finite.isDomain_to_isField (rs c.E).range
      obtain ⟨y, hy⟩ := hF.mul_inv_cancel (a := ⟨rs c.E (d.Q.α i), _, rfl⟩)
        (fun e => h0 (congrArg Subtype.val e))
      have : (rs c.E (d.Q.α i)) * y.1 = 1 := congrArg Subtype.val hy
      rw [αb, ← eq_inv_of_mul_eq_one_right this]
      exact y.2

end TaylorWilesLevelData₃
end
end TameTaylorWilesSystems.TaylorWilesLevels
end
section

open scoped Matrix Classical NumberField Pointwise
open IsDedekindDomain IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing TameTaylorWilesSystems.CommonEigenvectors

namespace TameTaylorWilesSystems.TaylorWilesLevels
noncomputable section
namespace TaylorWilesLevelData₃
variable {c : Ctx} (d : TaylorWilesLevelData₃ c)

def ParahoricTrace (i : Fin d.q) : Module.End (kl c.l) (c.Γ → c.ι → kl c.l) :=
  hkR (c.D.tr (d.w i) (kl c.l) c.ι) (Kx (d.w i) c.a) (Par (d.w i) (d.bQ (d.w i))) 1 1
def ResidualVOperator (i : Fin d.q) : Module.End (kl c.l) (c.Γ → c.ι → kl c.l) := d.Vop (kl c.l) (rs c.E) 1 i
def cf (i : Fin d.q) : ℕ → kl c.l := fun j => rs c.E (d.ct i j)
def HeckeLocalisation : Submodule (kl c.l) (c.Γ → c.ι → kl c.l) :=
  ⨅ j : d.JT, (c.Tw (kl c.l) j.1.1.1).maxGenEigenspace (rs c.E (c.a0 j.1))
def GG (B : Finset (Fin d.q)) : Submodule (kl c.l) (c.Γ → c.ι → kl c.l) :=
  d.HeckeLocalisation ⊓ ⨅ i ∈ B, (d.ResidualVOperator i).maxGenEigenspace (rs c.E (d.xv i))
def LL (k : c.κ) (B : Finset (Fin d.q)) : Submodule (kl c.l) (c.Γ → c.ι → kl c.l) :=
  c.D.S c.Δ (fun g => (c.τ k g).map (rs c.E)) (B.image d.w) d.bQ 1 ⊓ d.GG B

lemma cc_spec (i : Fin d.q) : (∀ j, d.cc i j ∈ (rs c.E).range) ∧ ∀ γ ≤ d.β i, γ.card = d.n i →
    ∑ j ∈ Finset.range (d.n i + 1), d.cc i j * γ.esymm j =
      ∑ j ∈ Finset.range (d.n i + 1), d.cc i j * (Multiset.replicate (d.n i) (d.αb i)).esymm j →
    γ = Multiset.replicate (d.n i) (d.αb i) := by
  have h := d.taylorWilesPlaceHypotheses₂ i
  unfold cc
  rw [dif_pos h]
  exact Classical.choose_spec (c.hyp (kl c.l) (rs c.E).range c.a (d.n i) (d.β i) (d.αb i) h.1 h.2.1
    h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2)

omit d in
lemma residueMap_lift {z : kl c.l} (h : z ∈ (rs c.E).range) : rs c.E (lft (c := c) z) = z := by
  unfold lft
  rw [dif_pos h]
  exact Classical.choose_spec h

lemma level_coeff_eq (i : Fin d.q) : d.cf i = d.cc i := funext fun j => residueMap_lift ((d.cc_spec i).1 j)

lemma residueMap_eigenvalueLift (i : Fin d.q) : rs c.E (d.αt i) = d.αb i := residueMap_lift (d.taylorWilesPlaceHypotheses₂ i).2.2.1

lemma residueMap_eq_sum_esymm (i : Fin d.q) : rs c.E (d.xv i) =
    ∑ j ∈ Finset.range (d.n i + 1), d.cf i j * (Multiset.replicate (d.n i) (d.αb i)).esymm j := by
  simp only [xv, map_sum, map_mul, map_esymm, Multiset.map_replicate, residueMap_eigenvalueLift, cf]

lemma sep (i : Fin d.q) : ∀ γ ≤ d.β i, γ.card = d.n i →
    ∑ j ∈ Finset.range (d.n i + 1), d.cf i j * γ.esymm j = rs c.E (d.xv i) →
    γ = Multiset.replicate (d.n i) (d.αb i) := fun γ h1 h2 h3 =>
  (d.cc_spec i).2 γ h1 h2 (by rw [d.residueMap_eq_sum_esymm, d.level_coeff_eq] at h3; exact h3)

lemma residualVOperator_eq (i : Fin d.q) :
    d.ResidualVOperator i = TaylorWilesLevels.Vop (c.D.tr (d.w i) (kl c.l) c.ι) (d.n i) (d.cf i) (d.ϖ (d.w i)) := by
  have e : chB (d.w i) (d.bQ (d.w i)) ((1 : ∀ v : Pl c.L, Fin c.a → Fv v → kl c.l) (d.w i)) = 1 :=
    funext fun g => by simp [chB]
  simp only [ResidualVOperator, TaylorWilesLevelData₃.Vop, TaylorWilesLevels.Vop, e, parahoric_blockType, cf]

lemma norm_one (i : Fin d.q) : ((Ideal.absNorm (d.w i).asIdeal : ℕ) : kl c.l) = 1 := by
  have hl : c.l ∣ Ideal.absNorm (d.w i).asIdeal - 1 := (dvd_pow_self c.l (by omega)).trans (d.w_norm i)
  have hpos : 1 ≤ Ideal.absNorm (d.w i).asIdeal := Nat.pos_of_ne_zero fun h =>
    (d.w i).ne_bot (Ideal.absNorm_eq_zero_iff.1 h)
  obtain ⟨k, hk⟩ := hl
  have e : Ideal.absNorm (d.w i).asIdeal = 1 + c.l * k := by omega
  rw [e]
  simp

lemma ϖ_spec (i : Fin d.q) :
    ((d.ϖ (d.w i) : (Fv (d.w i))ˣ) : Fv (d.w i)) = rc (d.w i) (d.Q.P i) (d.Q.φ i)⁻¹ ∧ Unif (d.ϖ (d.w i)) := by
  have hv := (c.rc c.L (d.w i) (d.Q.P i) (d.taylorWilesPlace_liesOver i)).2.2.2 _ (d.w_frob i)
  have hne : rc (d.w i) (d.Q.P i) (d.Q.φ i)⁻¹ ≠ 0 := by
    intro h
    rw [h, map_zero] at hv
    exact WithZero.zero_ne_coe hv
  have h : ∃ i', d.w i' = d.w i := ⟨i, rfl⟩
  have e : ((d.ϖ (d.w i) : (Fv (d.w i))ˣ) : Fv (d.w i)) = rc (d.w i) (d.Q.P i) (d.Q.φ i)⁻¹ := by
    simp only [TaylorWilesLevelData₃.ϖ, dif_pos h, d.idx_w i h, dif_pos hne, Units.val_mk0]
  exact ⟨e, by rw [Unif, e]; exact hv⟩

lemma adm {A : Type} [CommRing A] (Q' : Finset (Pl c.L)) (hQ' : Q' ⊆ d.TaylorWilesPlaces₄) (b' : Pl c.L → Fin c.a → ℕ)
    (hb : ∀ i, d.w i ∈ Q' → Monotone (b' (d.w i)) ∧ ∀ x, b' (d.w i) x < c.a) :
    Adm c.F c.T Q' b' (1 : ∀ w : Pl c.L, Fin c.a → Fv w → A) := by
  refine ⟨fun v hv => ?_, fun v hv v' hv' hne => ?_⟩
  · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 (hQ' hv)
    exact ⟨d.taylorWilesPlace_good i, (hb i hv).1, (hb i hv).2, fun _ => ⟨rfl, fun _ _ _ _ => by simp, fun _ _ => rfl⟩⟩
  · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 (hQ' hv)
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 (hQ' hv')
    exact d.w_apart i j fun e => hne (e ▸ rfl)

lemma w_mem (i : Fin d.q) : d.w i ∈ d.TaylorWilesPlaces₄ := Finset.mem_image_of_mem _ (Finset.mem_univ _)

lemma admissible_insert_iwahori {A : Type} [CommRing A] (i : Fin d.q) (Q' : Finset (Pl c.L)) (hQ' : Q' ⊆ d.TaylorWilesPlaces₄) :
    Adm c.F c.T (insert (d.w i) Q') (Function.update d.bQ (d.w i) fun x => x.val)
      (1 : ∀ w : Pl c.L, Fin c.a → Fv w → A) := by
  refine d.adm _ (Finset.insert_subset (d.w_mem i) hQ') _ fun j _ => ?_
  by_cases e : d.w j = d.w i
  · rw [e, Function.update_self]
    exact ⟨fun x y h => h, fun x => x.2⟩
  · rw [Function.update_of_ne e]
    exact ⟨d.blockType_monotone j, d.blockType_lt j⟩

omit d in
lemma τ_cong (k k' : c.κ) {u : c.Γ} (hu : u ∈ c.U) :
    (c.τ k u).map (rs c.E) = (c.τ k' u).map (rs c.E) := by
  ext i j
  simp only [Matrix.map_apply]
  rw [LocalLiftingRing.coefficientResidue_eq_residue_inclusion, LocalLiftingRing.coefficientResidue_eq_residue_inclusion, ReducedTraces.res_eq_iff]
  have h : ‖((c.τ k u i j : OE c.E) : Ql c.l) - ((c.τ k' u i j : OE c.E) : Ql c.l)‖ < 1 := by
    simpa using LocalLiftingRing.mem_lam.1 (c.cong k k' u hu i j)
  exact h

end TaylorWilesLevelData₃
end
end TameTaylorWilesSystems.TaylorWilesLevels
end
section

open scoped Matrix Classical NumberField Pointwise
open IsDedekindDomain IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing TameTaylorWilesSystems.CommonEigenvectors

namespace TameTaylorWilesSystems.TaylorWilesLevels
noncomputable section

theorem gen_comm {R M : Type} [CommRing R] [AddCommGroup M] [Module R M] {A C : Module.End R M} {t : R}
    (h : Commute A C) {m : M} (hm : m ∈ A.maxGenEigenspace t) : C m ∈ A.maxGenEigenspace t := by
  obtain ⟨k, hk⟩ := (Module.End.mem_maxGenEigenspace _ _ _).1 hm
  refine (Module.End.mem_maxGenEigenspace _ _ _).2 ⟨k, ?_⟩
  have cm : Commute (A - t • 1) C := h.sub_left ((Commute.one_left _).smul_left _)
  have := LinearMap.congr_fun (cm.pow_left k).eq m
  simp only [Module.End.mul_apply, hk, map_zero] at this
  exact this

namespace TaylorWilesLevelData₃
variable {c : Ctx} (d : TaylorWilesLevelData₃ c)

lemma comm_T (i : Fin d.q) (h : Gv (d.w i) c.a) (j : d.JT) :
    Commute (c.Tw (kl c.l) j.1.1.1) (c.D.tr (d.w i) (kl c.l) c.ι h) :=
  doubleCoset_hecke_comm_of_comm _ _ _ _ _ _ fun x => tr_comm c.D _ _ j.1.2.1 (d.taylorWilesPlace_good i) (j.2 _ (d.w_mem i)) x h

lemma comm_V (i m : Fin d.q) (hne : i ≠ m) (h : Gv (d.w i) c.a) :
    Commute (d.ResidualVOperator m) (c.D.tr (d.w i) (kl c.l) c.ι h) := by
  rw [residualVOperator_eq, TaylorWilesLevels.Vop]
  refine Commute.sum_left _ _ _ fun j _ => Commute.smul_left ?_ _
  exact doubleCoset_hecke_comm_of_comm _ _ _ _ _ _ fun x => tr_comm c.D _ _ (d.taylorWilesPlace_good m) (d.taylorWilesPlace_good i) (d.w_apart m i hne) x h

lemma residualForms_stable_translate (i : Fin d.q) (B : Finset (Fin d.q)) (hi : i ∉ B) (h : Gv (d.w i) c.a) :
    ∀ m ∈ d.GG B, c.D.tr (d.w i) (kl c.l) c.ι h m ∈ d.GG B := by
  rintro m ⟨h1, h2⟩
  refine ⟨(Submodule.mem_iInf _).2 fun j => gen_comm (d.comm_T i h j) ((Submodule.mem_iInf _).1 h1 j), ?_⟩
  refine (Submodule.mem_iInf _).2 fun m' => (Submodule.mem_iInf _).2 fun hm' => ?_
  exact gen_comm (d.comm_V i m' (fun e => hi (e ▸ hm')) h)
    ((Submodule.mem_iInf _).1 ((Submodule.mem_iInf _).1 h2 m') hm')

lemma eig (k : c.κ) (i : Fin d.q) (B : Finset (Fin d.q)) : ∀ j ≤ c.a, ∃ N : ℕ,
    ∀ m ∈ c.D.S c.Δ (fun g => (c.τ k g).map (rs c.E)) (insert (d.w i) (B.image d.w))
        (Function.update d.bQ (d.w i) fun x => x.val) 1 ⊓ d.GG B,
      ((∑ S ∈ Finset.univ.powersetCard j, hkR (c.D.tr (d.w i) (kl c.l) c.ι) (IwahoriSubgroup₃ (d.w i) c.a)
        (IwahoriSubgroup₃ (d.w i) c.a) 1 (diagonalPowerOnSet (d.ϖ (d.w i)) S) - (d.β i).esymm j • 1 :
          Module.End (kl c.l) (c.Γ → c.ι → kl c.l)) ^ N) m = 0 := by
  obtain ⟨k₀, x₀, ho, hc⟩ := c.ex
  have hB : B.image d.w ⊆ d.TaylorWilesPlaces₄ := Finset.image_subset_image (Finset.subset_univ _)
  have H := eigHyp c.l c.a c.E c.F c.L c.T c.ρb c.Γ c.U c.Δ c.D c.ι (c.τ k₀) (c.𝒜 k₀)
    (d.TaylorWilesPlaces₄.erase (d.w i)) d.bQ (d.w i) (d.Q.P i) (d.Q.φ i) (d.ϖ (d.w i)) c.unif d.N c.res
    (d.adm _ (Finset.erase_subset _ _) _ fun j _ => ⟨d.blockType_monotone j, d.blockType_lt j⟩)
    (Finset.notMem_erase _ _) (d.taylorWilesPlace_good i)
    (fun w' hw' => by
      obtain ⟨h1, h2⟩ := Finset.mem_erase.1 hw'
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 h2
      exact d.w_apart i j fun e => h1 (e ▸ rfl))
    (d.taylorWilesPlace_liesOver i) (d.w_frob i) (d.ϖ_spec i).1.symm (d.ϖ_spec i).2 c.unif_spec d.hN
    ((pow_dvd_pow _ (by omega)).trans (d.w_norm i)) ⟨x₀, ho, hc⟩
  intro j hj
  obtain ⟨M, hM⟩ := H j hj
  refine ⟨M, fun m hm => hM m ⟨?_, (Submodule.mem_iInf _).2 fun j' => ?_⟩⟩
  · have h1 := hm.1
    have h2 : m ∈ AlgebraicForms₃ c.Δ (c.D.lev (insert (d.w i) (B.image d.w))
        (Function.update d.bQ (d.w i) fun x => x.val)) (fun g => (c.τ k g).map (rs c.E)) := by
      rwa [forms_trivialCharacter_eq_algebraicForms₂] at h1
    rw [forms_trivialCharacter_eq_algebraicForms₂]
    have hle : ∀ u ∈ c.D.lev (insert (d.w i) (d.TaylorWilesPlaces₄.erase (d.w i)))
        (Function.update d.bQ (d.w i) fun x => x.val), u ∈ c.U ∧
        u ∈ c.D.lev (insert (d.w i) (B.image d.w)) (Function.update d.bQ (d.w i) fun x => x.val) := by
      intro u hu
      obtain ⟨hU, hP⟩ := (mem_lev c.D _ _ u).1 hu
      refine ⟨hU, (mem_lev c.D _ _ u).2 ⟨hU, fun w' hw' => hP w' ?_⟩⟩
      rw [Finset.insert_erase (d.w_mem i)]
      exact Finset.insert_subset (d.w_mem i) hB hw'
    refine ⟨h2.1, fun u hu x => ?_⟩
    obtain ⟨hU, hl⟩ := hle u hu
    have := h2.2 u hl x
    show (c.τ k₀ u).map (rs c.E) *ᵥ m (x * u) = m x
    rw [← τ_cong k k₀ hU]
    exact this
  · have hj' : ∀ w' ∈ d.TaylorWilesPlaces₄, Apart c.F j'.1.1 w' := fun w' hw' => j'.2.2.2.2 w' (by
      rw [Finset.insert_erase (d.w_mem i)]; exact hw')
    have h := (Submodule.mem_iInf _).1 hm.2.1 ⟨⟨j'.1, j'.2.1, j'.2.2.1, j'.2.2.2.1⟩, hj'⟩
    rw [c.a0_spec] at h
    exact h

lemma step (k : c.κ) (i : Fin d.q) (B : Finset (Fin d.q)) (hi : i ∉ B) :
    Set.BijOn (d.ParahoricTrace i) (d.LL k (insert i B)) (d.LL k B) := by
  have hsub : B.image d.w ⊆ d.TaylorWilesPlaces₄ := Finset.image_subset_image (Finset.subset_univ _)
  have H := step_bij c.D (d.GG B) (b := d.bQ) (n := d.n i) (ϖ := d.ϖ (d.w i)) (β := d.β i)
    (α := d.αb i) (cc := d.cf i) (x := rs c.E (d.xv i)) (τ := fun g => (c.τ k g).map (rs c.E))
    (Q := B.image d.w) (w := d.w i) c.finIdx c.tw (ResidualOperators₂.rep_K c.D (c.𝒜 k)).1
    (ResidualOperators₂.inv_K c.D (c.𝒜 k) _ (d.taylorWilesPlace_good i))
    (fun w' h => by
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 h
      exact d.taylorWilesPlace_good j)
    (fun h => by
      obtain ⟨j, hj, e⟩ := Finset.mem_image.1 h
      exact hi (d.w_inj e ▸ hj))
    (d.taylorWilesPlace_good i)
    (fun w' h => by
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 h
      exact d.w_apart i j fun e => hi (e ▸ hj))
    (d.parahoric_blockType i) (d.norm_one i) (d.ϖ_spec i).2 (d.β_card i) rfl
    (ResidualOperators₂.S_fd c.D (c.𝒜 k) c.formsFreeBaseChange₂ (d.admissible_insert_iwahori (A := Ql c.l) i _ hsub) (fun _ _ _ _ _ => by simp))
    (fun h => d.residualForms_stable_translate i B hi h) (d.eig k i B) (d.residueMap_eq_sum_esymm i) (d.sep i)
  have e : d.LL k (insert i B) = c.D.S c.Δ (fun g => (c.τ k g).map (rs c.E))
      (insert (d.w i) (B.image d.w)) d.bQ 1 ⊓ d.GG B ⊓
        (TaylorWilesLevels.Vop (c.D.tr (d.w i) (kl c.l) c.ι) (d.n i) (d.cf i) (d.ϖ (d.w i))).maxGenEigenspace
          (rs c.E (d.xv i)) := by
    rw [LL, Finset.image_insert, GG, GG, Finset.iInf_insert, ← residualVOperator_eq]
    ext y
    simp only [Submodule.mem_inf]
    tauto
  rw [e]
  exact H

lemma chain (k : c.κ) (ℓ : List (Fin d.q)) (hnd : ℓ.Nodup) (B : Finset (Fin d.q))
    (hB : ∀ i ∈ ℓ, i ∉ B) :
    Set.BijOn (ℓ.map d.ParahoricTrace).prod (d.LL k (B ∪ ℓ.toFinset)) (d.LL k B) := by
  induction ℓ generalizing B with
  | nil =>
    simp only [List.map_nil, List.prod_nil, List.toFinset_nil, Finset.union_empty]
    exact Set.bijOn_id _
  | cons i ℓ ih =>
    have h1 := ih (List.nodup_cons.1 hnd).2 (insert i B) fun j hj => by
      rw [Finset.mem_insert]
      rintro (rfl | h)
      · exact (List.nodup_cons.1 hnd).1 hj
      · exact hB j (List.mem_cons_of_mem _ hj) h
    have h2 := d.step k i B (hB i List.mem_cons_self)
    have e : insert i B ∪ ℓ.toFinset = B ∪ (i :: ℓ).toFinset := by
      ext x; simp only [Finset.mem_union, Finset.mem_insert, List.toFinset_cons]; tauto
    rw [e] at h1
    have := h2.comp h1
    simpa [List.map_cons, List.prod_cons, Module.End.mul_eq_comp] using this

theorem trsBij (c : Ctx) (d : TaylorWilesLevelData₃ c) : TraceMapBijective c d := by
  intro k
  have h := d.chain k (List.finRange d.q) (List.nodup_finRange _) ∅ (by simp)
  have e1 : d.LL k (∅ ∪ (List.finRange d.q).toFinset) = d.LQk k := by
    have : (∅ ∪ (List.finRange d.q).toFinset : Finset (Fin d.q)) = Finset.univ := by
      ext x; simp
    rw [this, LL, LQk, GG, iInf_sum]
    simp only [Finset.mem_univ, iInf_pos]
    rfl
  have e0 : d.LL k ∅ = d.L0k k := by
    rw [LL, L0k, GG, Finset.image_empty, forms_trivialCharacter_eq_algebraicForms₂]
    have : c.D.lev ∅ d.bQ = c.U := by simp [Fac.lev]
    rw [this]
    simp only [Finset.notMem_empty, iInf_false, iInf_top, inf_top_eq]
    rfl
  rw [e1, e0] at h
  exact h
end TaylorWilesLevelData₃
end
end TameTaylorWilesSystems.TaylorWilesLevels
end
section

open scoped Matrix Classical NumberField Pointwise
open IsDedekindDomain IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing TameTaylorWilesSystems.CommonEigenvectors

namespace TameTaylorWilesSystems.TaylorWilesLevels
noncomputable section

theorem step_nil {a : ℕ} {F L : Fld} [NumberField L] {T : Finset (Ideal Zb)} {Γ : Type} [Group Γ]
    {U Δ : Subgroup Γ} (D : Fac F L T a Γ U) {ι : Type} [Fintype ι] [DecidableEq ι] {K : Type} [Field K]
    {τ : Γ → Matrix ι ι K} {Q : Finset (Pl L)} {b : Pl L → Fin a → ℕ} {w : Pl L} {n : ℕ} {ϖ : (Fv w)ˣ}
    {β : Multiset K} {α : K} {cc : ℕ → K} {x : K} (G : Submodule K (Γ → ι → K))
    (hF : TameTaylorWilesSystems.T.FinIdx) (hTW : TameTaylorWilesSystems.T.TaylorWilesLevelResidual) (h1 : τ 1 = 1) (hinv : ∀ g h, τ (g * D.i w h) = τ g)
    (hQ : ∀ w' ∈ Q, Gd F T w') (hwQ : w ∉ Q) (hw : Gd F T w) (hap : ∀ w' ∈ Q, Apart F w w')
    (hbw : Par w (b w) = Par w (b2 a n))
    (hq : (Ideal.absNorm w.asIdeal : K) = 1) (hU : Unif ϖ) (hcard : β.card = a) (hcount : β.count α = n)
    (hfd : FiniteDimensional K (D.S Δ τ (insert w Q) (Function.update b w fun i => i.val) 1))
    (hG : ∀ h, ∀ m ∈ G, D.tr w K ι h m ∈ G)
    (hEig : ∀ j ≤ a, ∃ N : ℕ, ∀ m ∈ D.S Δ τ (insert w Q) (Function.update b w fun i => i.val) 1 ⊓ G,
      ((∑ S ∈ Finset.univ.powersetCard j, hkR (D.tr w K ι) (IwahoriSubgroup₃ w a) (IwahoriSubgroup₃ w a) 1 (diagonalPowerOnSet ϖ S) -
        β.esymm j • 1 : Module.End K (Γ → ι → K)) ^ N) m = 0)
    (hx : x = ∑ j ∈ Finset.range (n + 1), cc j * (Multiset.replicate n α).esymm j)
    (hsep : ∀ γ ≤ β, γ.card = n → ∑ j ∈ Finset.range (n + 1), cc j * γ.esymm j = x →
      γ = Multiset.replicate n α) :
    ∀ y ∈ (D.S Δ τ (insert w Q) b 1 ⊓ G ⊓ (Vop (D.tr w K ι) n cc ϖ).maxGenEigenspace x :
        Submodule K (Γ → ι → K)), ∀ s ∈ lastIndices a n, ∃ M : ℕ,
      ((hkR (D.tr w K ι) (IwahoriSubgroup₃ w a) (IwahoriSubgroup₃ w a) 1 (diagonalPowerOnSet ϖ {s}) - α • 1) ^ M) y = 0 := by
  have sI := fun c => s_insert D Δ b h1 hinv hQ hwQ hw hap c
  obtain ⟨W, hW⟩ : ∃ W, W = AlgebraicForms₃ Δ (D.lev Q b ⊓ (D.p w).ker) τ := ⟨_, rfl⟩
  simp only [← hW] at sI
  have hS : ∀ h, ∀ m ∈ W ⊓ G, D.tr w K ι h m ∈ W ⊓ G := by
    rintro h m ⟨h1, h2⟩
    exact ⟨hW ▸ translate_mem_algebraicForms D Δ hw inf_le_right h (hW ▸ h1), hG h m h2⟩
  have eI : ∀ c, D.S Δ τ (insert w Q) (Function.update b w c) 1 ⊓ G =
      (W ⊓ G) ⊓ Iso (D.tr w K ι) (Par w c) 1 := fun c => by rw [sI c, inf_right_comm]
  have eP : D.S Δ τ (insert w Q) b 1 ⊓ G = (W ⊓ G) ⊓ Iso (D.tr w K ι) (Par w (b2 a n)) 1 := by
    have := eI (b w)
    rwa [Function.update_eq_self, hbw] at this
  have hfd' : FiniteDimensional K ↥((W ⊓ G) ⊓ Iso (D.tr w K ι) (IwahoriSubgroup₃ w a) 1 : Submodule K (Γ → ι → K)) :=
    Submodule.finiteDimensional_of_le (S₂ := D.S Δ τ (insert w Q) (Function.update b w fun i => i.val) 1)
      (by rw [sI]; exact fun m hm => ⟨hm.1.1, hm.2⟩)
  have fin := fun c c' g => (hF L w a c c' g).1
  have hE' : ∀ j ≤ a, ∃ N : ℕ, ∀ m ∈ (W ⊓ G) ⊓ Iso (D.tr w K ι) (IwahoriSubgroup₃ w a) 1,
      ((∑ S ∈ Finset.univ.powersetCard j, hkR (D.tr w K ι) (IwahoriSubgroup₃ w a) (IwahoriSubgroup₃ w a) 1 (diagonalPowerOnSet ϖ S) -
        β.esymm j • 1 : Module.End K (Γ → ι → K)) ^ N) m = 0 := fun j hj => by
    obtain ⟨N, hN⟩ := hEig j hj
    exact ⟨N, fun m hm => hN m (by rw [eI]; exact hm)⟩
  obtain ⟨N₁, h⟩ := tw_sub hTW (D.tr w K ι) (W ⊓ G) hS fin ϖ β α cc x hq hU hcard hcount hfd' hE' hx hsep
  rw [eP]
  obtain ⟨Bs, hBs⟩ : ∃ Bs, Bs = (W ⊓ G) ⊓ Iso (D.tr w K ι) (Par w (b2 a n)) 1 := ⟨_, rfl⟩
  simp only [← hBs] at h ⊢
  obtain ⟨V, hV⟩ : ∃ V, V = Vop (D.tr w K ι) n cc ϖ := ⟨_, rfl⟩
  simp only [← hV] at h ⊢
  have fB : FiniteDimensional K Bs := Submodule.finiteDimensional_of_le (S₂ := (W ⊓ G) ⊓ Iso (D.tr w K ι) (IwahoriSubgroup₃ w a) 1)
    (by rw [hBs]; exact fun m hm => ⟨hm.1, iso_mono (iwahori_le_parahoric₅ n) hm.2⟩)
  have hVB : ∀ y ∈ Bs, (V - x • 1) y ∈ Bs := by
    intro y hy
    refine Submodule.sub_mem _ ?_ (Submodule.smul_mem _ _ hy)
    rw [hV]
    simp only [Vop, LinearMap.sum_apply, LinearMap.smul_apply]
    refine Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ ?_
    have := fin (b2 a n) (b2 a n) (diagonalPowerOnSet ϖ (lastIndices a j))
    rw [hBs] at hy ⊢
    exact ⟨doubleCoset_hecke_mem_of_stable _ _ hS _ _ _ _ hy.1, doubleCoset_hecke_mem_isotypic _ ⟨rfl, fun _ _ _ _ => by simp⟩ (fun _ _ _ => rfl) hy.2⟩
  intro y hy s hs
  obtain ⟨N, hN⟩ : ∃ N, N = max N₁ (Module.finrank K Bs) := ⟨_, rfl⟩
  have n1 : N₁ ≤ N := by omega
  have n3 : Module.finrank K Bs ≤ N := by omega
  exact ⟨N, (h N n1).2.1 y hy.1 (gen_pow Bs V x hVB N n3 hy.1 hy.2) s hs⟩

namespace TaylorWilesLevelData₃
variable {c : Ctx} (d : TaylorWilesLevelData₃ c)

lemma partialLevel_univ (k : c.κ) : d.LL k Finset.univ = d.LQk k := by
  rw [LL, LQk, GG, iInf_sum]
  simp only [Finset.mem_univ, iInf_pos]
  rfl

lemma nil_step (k : c.κ) (i : Fin d.q) (B : Finset (Fin d.q)) (hi : i ∉ B) :
    ∀ y ∈ d.LL k (insert i B), ∀ s ∈ lastIndices c.a (d.n i), ∃ M : ℕ,
      ((hkR (c.D.tr (d.w i) (kl c.l) c.ι) (IwahoriSubgroup₃ (d.w i) c.a) (IwahoriSubgroup₃ (d.w i) c.a) 1 (diagonalPowerOnSet (d.ϖ (d.w i)) {s}) -
        d.αb i • 1) ^ M) y = 0 := by
  have hsub : B.image d.w ⊆ d.TaylorWilesPlaces₄ := Finset.image_subset_image (Finset.subset_univ _)
  have H := step_nil c.D (d.GG B) (b := d.bQ) (n := d.n i) (ϖ := d.ϖ (d.w i)) (β := d.β i)
    (α := d.αb i) (cc := d.cf i) (x := rs c.E (d.xv i)) (τ := fun g => (c.τ k g).map (rs c.E))
    (Q := B.image d.w) (w := d.w i) c.finIdx c.tw (ResidualOperators₂.rep_K c.D (c.𝒜 k)).1
    (ResidualOperators₂.inv_K c.D (c.𝒜 k) _ (d.taylorWilesPlace_good i))
    (fun w' h => by
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 h
      exact d.taylorWilesPlace_good j)
    (fun h => by
      obtain ⟨j, hj, e⟩ := Finset.mem_image.1 h
      exact hi (d.w_inj e ▸ hj))
    (d.taylorWilesPlace_good i)
    (fun w' h => by
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 h
      exact d.w_apart i j fun e => hi (e ▸ hj))
    (d.parahoric_blockType i) (d.norm_one i) (d.ϖ_spec i).2 (d.β_card i) rfl
    (ResidualOperators₂.S_fd c.D (c.𝒜 k) c.formsFreeBaseChange₂ (d.admissible_insert_iwahori (A := Ql c.l) i _ hsub) (fun _ _ _ _ _ => by simp))
    (fun h => d.residualForms_stable_translate i B hi h) (d.eig k i B) (d.residueMap_eq_sum_esymm i) (d.sep i)
  have e : d.LL k (insert i B) = c.D.S c.Δ (fun g => (c.τ k g).map (rs c.E))
      (insert (d.w i) (B.image d.w)) d.bQ 1 ⊓ d.GG B ⊓
        (TaylorWilesLevels.Vop (c.D.tr (d.w i) (kl c.l) c.ι) (d.n i) (d.cf i) (d.ϖ (d.w i))).maxGenEigenspace
          (rs c.E (d.xv i)) := by
    rw [LL, Finset.image_insert, GG, GG, Finset.iInf_insert, ← residualVOperator_eq]
    ext y
    simp only [Submodule.mem_inf]
    tauto
  rw [e]
  exact H

theorem taylorWilesResidualStep₂ (c : Ctx) (d : TaylorWilesLevelData₃ c) : TaylorWilesResidualStep c d := by
  intro k i y hy
  have hi : i ∉ Finset.univ.erase i := Finset.notMem_erase _ _
  have e : insert i (Finset.univ.erase i) = Finset.univ := Finset.insert_erase (Finset.mem_univ _)
  have hy' : y ∈ d.LL k (insert i (Finset.univ.erase i)) := by rw [e, partialLevel_univ]; exact hy
  refine ⟨fun s hs => d.nil_step k i _ hi y hy' s hs, fun h0 => ?_⟩
  exact (d.step k i _ hi).injOn hy' (Submodule.zero_mem _) (h0.trans (map_zero _).symm)

end TaylorWilesLevelData₃
end
end TameTaylorWilesSystems.TaylorWilesLevels
end
