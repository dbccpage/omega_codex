import Gln.Functoriality.SmallRank.HeckeAlgebras.TaylorWilesSystems.BaseLevelPolarisedLifts
import Gln.Functoriality.SmallRank.HeckeAlgebras.CongruenceInterpolation.CommonEigenvector
import Gln.Functoriality.SmallRank.GaloisRepresentations.TaylorWilesSystems.CongruenceEigenvectors
import Gln.Functoriality.SmallRank.GaloisRepresentations.TaylorWilesSystems.Uniformisers
import Gln.Functoriality.SmallRank.HeckeAlgebras.TaylorWilesSystems.AbstractAutomorphicData
import Gln.Functoriality.SmallRank.HeckeAlgebras.TaylorWilesSystems.ResidualFormsOperators
section
set_option linter.unusedSectionVars false
namespace AutomorphyLifting
section
open scoped Matrix Classical NumberField
open IsDedekindDomain IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing
namespace LR.HeckeModuleSystems
open _root_.TameTaylorWilesSystems _root_.TameTaylorWilesSystems.TaylorWilesLevels
export _root_.TameTaylorWilesSystems (HasSameResidualTraces)
noncomputable section
namespace Ctx
open _root_.TameTaylorWilesSystems.TaylorWilesLevels.Ctx
variable (c : Ctx)
lemma constituentCoordinateSubspace_ne_bot_iff (k : c.κ) (x : (c.𝒜 k).X) : c.ConstituentCoordinateSubspace k x ≠ ⊥ ↔ c.P0 k x ≠ ⊥ := by
  rw [Submodule.ne_bot_iff, Submodule.ne_bot_iff]
  constructor
  · rintro ⟨z, hz, h0⟩
    exact ⟨_, hz, fun h => h0 (c.cbQ_injective k (by rw [h, map_zero]))⟩
  · rintro ⟨f, hf, h0⟩
    obtain ⟨z, rfl⟩ := c.P0_le k x hf
    exact ⟨z, hf, fun h => h0 (by rw [h, map_zero])⟩
lemma close_of_cg (k : c.κ) (x : (c.𝒜 k).X) (h : HasSameResidualTraces c.L c.ρb ((c.𝒜 k).r x)) (j : c.J0) :
    ‖c.μ0 k x j - (c.a0 j : Ql c.l)‖ < 1 := by
  have h1 := h _ (inv_mem (c.frob_gal j))
  rw [← c.a0_spec j, ReducedTraces.trace_red] at h1
  rw [μ0, ReducedTraces.trace_gen]
  exact (ReducedTraces.res_eq_iff _ ⟨(c.a0 j : Ql c.l), (c.a0 j).2.2⟩).1 h1
end Ctx
theorem baseLevelRankPos_holds (c : Ctx) : BaseLevelRankPos₅ c := by
  obtain ⟨k, x, ho, hcg⟩ := c.ex
  obtain ⟨z, hz, h0⟩ := (Submodule.ne_bot_iff _).1 ((c.constituentCoordinateSubspace_ne_bot_iff k x).2 ho)
  have hfix := (c.pieces0 k).1 x (c.close_of_cg k x hcg) z hz
  show 0 < c.dd
  rw [← c.d0_eq k]
  by_contra hd
  have hd0 : c.d0 k = 0 := by omega
  have : IsEmpty (Fin (c.d0 k)) := by rw [hd0]; infer_instance
  have he : c.e0 k = 0 := by
    rw [← c.section_mul_retraction_eq_idempotent k]; ext i j; simp [Matrix.mul_apply]
  rw [he] at hfix
  apply h0
  rw [← hfix]
  ext i
  simp [Matrix.mulVec, dotProduct]
end
end LR.HeckeModuleSystems
end
section
open scoped Matrix Classical NumberField Pointwise
open IsDedekindDomain IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing
namespace LR.HeckeModuleSystems
open _root_.TameTaylorWilesSystems _root_.TameTaylorWilesSystems.TaylorWilesLevels
export _root_.TameTaylorWilesSystems (Gd Pl)
export _root_.TameTaylorWilesSystems.TaylorWilesLevels (io trace_generic_conj)
noncomputable section
namespace Ctx
open _root_.TameTaylorWilesSystems.TaylorWilesLevels.Ctx
variable (c : Ctx)
lemma trace_gen_rr_eq (k : c.κ) (x : c.X0 k) (g : G) :
    (gen (c.rr k x) g).val.trace = (gen ((c.𝒜 k).r x.1) g).val.trace := trace_generic_conj _ _ _
lemma good_place_of_split₃ {P : Ideal Zb} {w : Pl c.L} (hw : Ov w P) (hO : PolarisedDeformation.GreenbergWilesCohomology.Out c.F c.T P)
    (hs : loc c.F P ≤ Gal c.L) : Gd c.F c.T w := by
  intro P' hP'
  have hLF : Gal c.L ≤ Gal c.F := Gal_anti c.res.cm.le
  obtain ⟨s, hsL, rfl⟩ := (c.galConj c.L).1 w P P' hw hP'
  refine ⟨S1.out_same hO ⟨s, hLF hsL, rfl⟩, fun g hg => ?_⟩
  have hg1 : g • s • P = s • P := mem_Dec.1 (Subgroup.mem_inf.1 hg).1
  have h1 : s⁻¹ * g * s ∈ loc c.F P := by
    refine Subgroup.mem_inf.2 ⟨mem_Dec.2 ?_, mul_mem (mul_mem (inv_mem (hLF hsL)) (Subgroup.mem_inf.1 hg).2) (hLF hsL)⟩
    rw [mul_smul, mul_smul, hg1, inv_smul_smul]
  have := mul_mem (mul_mem hsL (hs h1)) (inv_mem hsL)
  simpa [mul_assoc] using this
lemma unram_r (k : c.κ) (x : c.X0 k) {P : Ideal Zb} (hP : P.IsMaximal) (hO : PolarisedDeformation.GreenbergWilesCohomology.Out c.F c.T P) :
    Unram c.L P ((c.𝒜 k).r x.1) := by
  by_cases hs : loc c.F P ≤ Gal c.L
  · obtain ⟨w, hw⟩ : ∃ w : Pl c.L, (PolarisedDeformation.pt c.L P hP).v = w := ⟨_, rfl⟩
    have hov : Ov w P := hw ▸ UnitaryFormTowers.liesOver_place₂ hP
    have hgd := c.good_place_of_split₃ hov hO hs
    refine ((c.𝒜 k).sph x.1 w P hgd hov ?_).1
    obtain ⟨f, hf, h0⟩ := (Submodule.ne_bot_iff _).1 ((c.constituentCoordinateSubspace_ne_bot_iff k x.1).1 (c.constituentCoordinateSubspace_ne_bot_of_X0 k x))
    refine (Submodule.ne_bot_iff _).2 ⟨f, ⟨hf.1, ?_⟩, h0⟩
    exact CongruenceIsotypicEigenvalues.S_le_Iso' c.D (c.𝒜 k) (c.admissible_empty _) hgd (fun w' h => absurd h (Finset.notMem_empty w')) hf.2
  · exact (c.𝒜 k).inert x.1 P hP hO hs
end Ctx
theorem m0Base (c : Ctx) : M0Base c := by
  intro k (x : c.X0 k)
  refine ⟨c.rr_mem_lifts k x, fun s hs hsL g hg => ?_, fun P hP hO _ g hg => ?_⟩
  · show _ * (gen (c.rr k x) _).val.trace = (gen (c.rr k x) _).val.trace
    rw [c.trace_gen_rr_eq k x, c.trace_gen_rr_eq k x]
    exact (c.𝒜 k).pol x.1 s hs hsL g hg
  · show c.rr k x g = 1
    have := c.unram_r k x hP hO g hg
    simp [Ctx.rr, cj, this]
theorem baseLevelOccurrence_holds (c : Ctx) : BaseLevelOccurrence c := by
  intro k
  refine ⟨fun z => ⟨z.1, (c.constituentCoordinateSubspace_ne_bot_iff k z.1).1 (c.constituentCoordinateSubspace_ne_bot_of_X0 k z), Ctx.generic_conj_iso _ _ _⟩, fun x ho hcg => ?_⟩
  obtain ⟨z, hz, h0⟩ := (Submodule.ne_bot_iff _).1 ((c.constituentCoordinateSubspace_ne_bot_iff k x).2 ho)
  have hfix := (c.pieces0 k).1 x (c.close_of_cg k x hcg) z hz
  have hr : z ∈ LinearMap.range (Matrix.toLin' ((c.e0 k).map (io c.E))) :=
    ⟨z, by rw [Matrix.toLin'_apply]; exact hfix⟩
  obtain ⟨y, hy, hμ⟩ := eig_in_pieces (fun j => Matrix.toLin' ((c.T0 k j).map (io c.E))) (c.ConstituentCoordinateSubspace k) (c.μ0 k)
    (fun x z hz j => by rw [Matrix.toLin'_apply]; exact c.hecke_mulVec_eq_smul_of_mem_constituentCoordinateSubspace k x z hz j) (c.μ0 k x) z h0
    (fun j => by rw [Matrix.toLin'_apply]; exact c.hecke_mulVec_eq_smul_of_mem_constituentCoordinateSubspace k x z hz j) _ ((c.pieces0 k).2 hr)
  let y' : c.X0 k := ⟨y, hy⟩
  refine ⟨y', ?_⟩
  show AutomorphyLiftingStatement.Iso (Gal c.L) (gen (c.rr k y')) (gen ((c.𝒜 k).r x))
  have htr : Continuous fun M : Matrix (Fin c.a) (Fin c.a) (Ql c.l) => M.trace := continuous_id.matrix_trace
  have hE : Set.EqOn (fun g => (gen ((c.𝒜 k).r y) g).val.trace) (fun g => (gen ((c.𝒜 k).r x) g).val.trace)
      (Gal c.L : Set G) := by
    refine Set.EqOn.of_subset_closure (s := c.GoodPlaceGeometricFrobenius) ?_ (htr.comp_continuousOn ((c.𝒜 k).cont y).2)
      (htr.comp_continuousOn ((c.𝒜 k).cont x).2) c.goodPlaceGeometricFrobenius_subset c.subset_closure_goodPlaceGeometricFrobenius
    rintro _ ⟨j, rfl⟩
    exact hμ j
  have e : ∀ g ∈ Gal c.L, (gen (c.rr k y') g).val.trace = (gen ((c.𝒜 k).r x) g).val.trace := fun g hg => by
    rw [c.trace_gen_rr_eq k y']; exact hE hg
  have h1 : IsHom (Gal c.L) (gen (c.rr k y')) := by
    have := (c.rr_mem_lifts k y').1
    exact this.1.gen
  have h2 : IsHom (Gal c.L) (gen ((c.𝒜 k).r x)) := ((c.𝒜 k).cont x).1.gen
  have i1 : Irr (Gal c.L) (gen (c.rr k y')) := c.irrGen c.l c.a (Gal c.L) c.ρb _ (c.rr_mem_lifts k y') c.residual_irreducible_on_Gal
  exact brauer_nesbitt c.apos h1 h2 i1 (PolarisedDeformation.ka.irr_of_tr c.apos h2 h1 i1 fun g hg => (e g hg).symm) e
end
end LR.HeckeModuleSystems
end
section
open scoped Matrix Classical NumberField
open IsDedekindDomain IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing
namespace LR.IntegralEigenvalues₃
open _root_.TameTaylorWilesSystems _root_.TameTaylorWilesSystems.CongruenceKernel
export _root_.TameTaylorWilesSystems (Adm Fv Pl)
noncomputable section
open _root_.TameTaylorWilesSystems.SphericalAtGoodPlaces hiding S_le_Iso' eig
open _root_.TameTaylorWilesSystems.FormsBaseChangeConditions hiding span_residue_basis_eq_algebraicForms
open _root_.TameTaylorWilesSystems.ReductionIsomorphism hiding red_iso scale
open _root_.TameTaylorWilesSystems.CommonEigenvector₂ hiding exists_common_eigenvector₃ u_ne
open _root_.TameTaylorWilesSystems.IwahoriCharacters _root_.TameTaylorWilesSystems.IntegralUnitriangular₂ _root_.AutomorphyLifting.LR.CongruenceIsotypicEigenvalues _root_.TameTaylorWilesSystems.CgF _root_.TameTaylorWilesSystems.IntegralTwistedLevel _root_.TameTaylorWilesSystems.ReducedTraces _root_.TameTaylorWilesSystems.IntegralEigenvalues₂ _root_.AutomorphyLifting.LR.CongruenceBaseChange _root_.TameTaylorWilesSystems.HeckeOperatorCongruence _root_.AutomorphyLifting.LR.CongruenceReductionIso _root_.AutomorphyLifting.LR.CongruenceEigenvectors
section kill
variable {l : ℕ} [Fact l.Prime] {Γ ι X : Type}
variable {W : X → Submodule (Ql l) (Γ → ι → Ql l)} {v : Γ → ι → kl l}
end kill
variable {l : ℕ} [Fact l.Prime] {E : Cf l} {F L : Fld} [NumberField L] {T : Finset (Ideal Zb)} {a : ℕ}
  {Γ : Type} [Group Γ] {U Δ : Subgroup Γ} (D : Fac F L T a Γ U) {ι : Type} [Fintype ι] [DecidableEq ι]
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
end LR.IntegralEigenvalues₃
end
end AutomorphyLifting
end
section
set_option linter.unusedSectionVars false
namespace AutomorphyLifting
section
open scoped Matrix Classical NumberField Pointwise
open IsDedekindDomain IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing
namespace LR.HeckeStableSubspaces
open _root_.TameTaylorWilesSystems _root_.TameTaylorWilesSystems.HeckeStability
export _root_.TameTaylorWilesSystems (Adm HasSameResidualTraces Fv Gd Iso Pl cap uniformiserDiagonal₂ hk)
export _root_.TameTaylorWilesSystems.HeckeStability (anti_first)
noncomputable section
open _root_.TameTaylorWilesSystems.SphericalAtGoodPlaces hiding S_le_Iso' eig
open _root_.TameTaylorWilesSystems.FormsBaseChangeConditions hiding span_residue_basis_eq_algebraicForms
open _root_.TameTaylorWilesSystems.ReductionIsomorphism hiding red_iso scale
open _root_.TameTaylorWilesSystems.CommonEigenvector₂ hiding exists_common_eigenvector₃ u_ne
open _root_.TameTaylorWilesSystems.CongruenceKernel hiding int_eig
open _root_.TameTaylorWilesSystems.IwahoriCharacters _root_.TameTaylorWilesSystems.IntegralUnitriangular₂ _root_.AutomorphyLifting.LR.CongruenceIsotypicEigenvalues _root_.TameTaylorWilesSystems.CgF _root_.TameTaylorWilesSystems.IntegralTwistedLevel _root_.TameTaylorWilesSystems.ReducedTraces _root_.TameTaylorWilesSystems.IntegralEigenvalues₂ _root_.AutomorphyLifting.LR.CongruenceBaseChange _root_.TameTaylorWilesSystems.HeckeOperatorCongruence _root_.AutomorphyLifting.LR.CongruenceReductionIso _root_.AutomorphyLifting.LR.CongruenceEigenvectors _root_.AutomorphyLifting.LR.IntegralEigenvalues₃
variable {l : ℕ} [Fact l.Prime] {E : Cf l} {F L : Fld} [NumberField L] {T : Finset (Ideal Zb)} {a : ℕ}
  {Γ : Type} [Group Γ] {U Δ : Subgroup Γ} (D : Fac F L T a Γ U) {ι : Type} [Fintype ι] [DecidableEq ι]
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
  obtain ⟨d, bs, ⟨-, hsp⟩, -, hspk⟩ := span_residue_basis_eq_forms D hFm 𝒜 hQ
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
end LR.HeckeStableSubspaces
end
section
open scoped Matrix Classical NumberField Pointwise
open IsDedekindDomain IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing Polynomial
namespace LR.EigenvalueComparison
open _root_.TameTaylorWilesSystems _root_.TameTaylorWilesSystems.TriangularCharpoly
export _root_.TameTaylorWilesSystems (Adm HasSameResidualTraces Fv Iso Pl rc)
export _root_.TameTaylorWilesSystems.TriangularCharpoly (charpoly_conj_gl)
noncomputable section
open _root_.TameTaylorWilesSystems.SphericalAtGoodPlaces hiding S_le_Iso' eig
open _root_.TameTaylorWilesSystems.FormsBaseChangeConditions hiding span_residue_basis_eq_algebraicForms
open _root_.TameTaylorWilesSystems.ReductionIsomorphism hiding red_iso scale
open _root_.TameTaylorWilesSystems.CommonEigenvector₂ hiding exists_common_eigenvector₃ u_ne
open _root_.TameTaylorWilesSystems.CongruenceKernel hiding int_eig
open _root_.TameTaylorWilesSystems.HeckeStability hiding T_stab U_comm U_stab inv_Q lift_eig rep_Q
open _root_.TameTaylorWilesSystems.IwahoriCharacters _root_.TameTaylorWilesSystems.IntegralUnitriangular₂ _root_.AutomorphyLifting.LR.CongruenceIsotypicEigenvalues _root_.TameTaylorWilesSystems.CgF _root_.TameTaylorWilesSystems.IntegralTwistedLevel _root_.TameTaylorWilesSystems.ReducedTraces _root_.TameTaylorWilesSystems.IntegralEigenvalues₂ _root_.AutomorphyLifting.LR.CongruenceBaseChange _root_.TameTaylorWilesSystems.HeckeOperatorCongruence _root_.AutomorphyLifting.LR.CongruenceReductionIso _root_.AutomorphyLifting.LR.CongruenceEigenvectors _root_.AutomorphyLifting.LR.IntegralEigenvalues₃ _root_.AutomorphyLifting.LR.HeckeStableSubspaces
variable {l : ℕ} [Fact l.Prime] {E : Cf l} {F L : Fld} [NumberField L] {T : Finset (Ideal Zb)} {a : ℕ}
  {Γ : Type} [Group Γ] {U Δ : Subgroup Γ} (D : Fac F L T a Γ U) {ι : Type} [Fintype ι] [DecidableEq ι]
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
  have hps := 𝒜.ps x w P ϖ (fun i => i.val) (fun i => i.2) (χ w) u
    (_root_.TameTaylorWilesSystems.CommonEigenvectors.irr_of_tr ha (𝒜.cont x).1.red hρ hirr hCg) hw hOv hϖ (fun i j h => h) hχ'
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
end LR.EigenvalueComparison
end
end AutomorphyLifting
end
section
set_option linter.unusedSectionVars false
namespace AutomorphyLifting
section
open scoped Matrix Classical NumberField Pointwise
open IsDedekindDomain IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing
namespace LR.LevelFormsLifting
open _root_.TameTaylorWilesSystems _root_.TameTaylorWilesSystems.ResidualOperators₂
export _root_.TameTaylorWilesSystems (Adm Fv Gd Iso Pl hk)
noncomputable section
open _root_.TameTaylorWilesSystems.SphericalAtGoodPlaces hiding S_le_Iso' eig
open _root_.TameTaylorWilesSystems.FormsBaseChangeConditions hiding span_residue_basis_eq_algebraicForms
open _root_.TameTaylorWilesSystems.ReductionIsomorphism hiding red_iso scale
open _root_.TameTaylorWilesSystems.CommonEigenvector₂ hiding exists_common_eigenvector₃ u_ne
open _root_.TameTaylorWilesSystems.CongruenceKernel hiding int_eig
open _root_.TameTaylorWilesSystems.HeckeStability hiding T_stab U_comm U_stab inv_Q lift_eig rep_Q
open _root_.TameTaylorWilesSystems.TriangularCharpoly hiding beta_eq
open _root_.TameTaylorWilesSystems.IwahoriCharacters _root_.AutomorphyLifting.LR.CongruenceIsotypicEigenvalues _root_.TameTaylorWilesSystems.CgF _root_.TameTaylorWilesSystems.IntegralTwistedLevel _root_.TameTaylorWilesSystems.ReducedTraces _root_.TameTaylorWilesSystems.IntegralEigenvalues₂ _root_.AutomorphyLifting.LR.CongruenceBaseChange _root_.TameTaylorWilesSystems.HeckeOperatorCongruence _root_.AutomorphyLifting.LR.CongruenceReductionIso _root_.AutomorphyLifting.LR.CongruenceEigenvectors _root_.AutomorphyLifting.LR.IntegralEigenvalues₃ _root_.AutomorphyLifting.LR.HeckeStableSubspaces _root_.AutomorphyLifting.LR.EigenvalueComparison _root_.TameTaylorWilesSystems.OneDimHeckeRatio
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
  obtain ⟨d, bs, -, -, hspk⟩ := span_residue_basis_eq_forms D hFm 𝒜 hQ
  rw [Sk_eq D hQ hχ1, ← hspk]
  exact FiniteDimensional.span_of_finite _ (Set.finite_range _)
theorem S_lift (hFm : TameTaylorWilesSystems.T.FormsFiniteFreeBaseChange) (hQ : Adm F T Q b χ)
    (hχ1 : ∀ w' ∈ Q, ∀ j y, Valued.v y = 1 → ‖χ w' j y - 1‖ < 1) {v : Γ → ι → kl l}
    (hvS : v ∈ D.S Δ (fun g => (τ g).map (rs E)) Q b 1) :
    ∃ ft : Γ → ι → Ol l, pf (residue (Ol l)) ft = v ∧
      pf (Ol l).subtype ft ∈ D.S Δ (fun g => (τ g).map (↑)) Q b χ := by
  obtain ⟨d, bs, ⟨-, hsp⟩, -, hspk⟩ := span_residue_basis_eq_forms D hFm 𝒜 hQ
  have hvk : v ∈ Submodule.span (kl l) (Set.range fun i => pf (residue (Ol l)) (bs i)) := by
    rw [hspk, ← Sk_eq D hQ hχ1]; exact hvS
  obtain ⟨k, hk⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 hvk
  choose kt hkt using fun i => residue_surjective (k i)
  refine ⟨∑ i, kt i • bs i, ?_, ?_⟩
  · rw [← hk, mapCoeff_sum]; exact Finset.sum_congr rfl fun i _ => by rw [pf_smul, hkt]
  · rw [← hsp, mapCoeff_sum]
    exact Submodule.sum_mem _ fun i _ => by
      rw [pf_smul]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
theorem spherical_hecke_mem_residual_forms (hQ : Adm F T Q b χ) {w0 : Pl L} (hw0 : Gd F T w0) (hnot : w0 ∉ Q)
    (hap : ∀ w' ∈ Q, Apart F w0 w') (g : Gv w0 a) {f : Γ → ι → kl l}
    (hf : f ∈ D.S Δ (fun g => (τ g).map (rs E)) Q b 1) :
    hkR (D.tr w0 (kl l) ι) (Kx w0 a) (Kx w0 a) 1 g f ∈ D.S Δ (fun g => (τ g).map (rs E)) Q b 1 :=
  TaylorWilesLevels.hkS a F L T Γ U Δ D ι (kl l) _ Q b 1 w0 (Kx w0 a) 1 g ParahoricHeckeTheory.finIdx (rep_K D 𝒜) (inv_K D 𝒜)
    (adm_one hQ) hw0 (fun w' hw' _ => hap w' hw') (fun h => absurd h hnot) (fun _ => ⟨rfl, rfl⟩)
    (fun _ _ _ => rfl) f hf
theorem iwahori_hecke_mem_residual_forms (hQ : Adm F T Q b χ) {w : Pl L} (hwQ : w ∈ Q) (hb : b w = fun i => i.val)
    (g : Gv w a) {f : Γ → ι → kl l} (hf : f ∈ D.S Δ (fun g => (τ g).map (rs E)) Q b 1) :
    hkR (D.tr w (kl l) ι) (IwahoriSubgroup₃ w a) (IwahoriSubgroup₃ w a) 1 g f ∈ D.S Δ (fun g => (τ g).map (rs E)) Q b 1 :=
  TaylorWilesLevels.hkS a F L T Γ U Δ D ι (kl l) _ Q b 1 w (IwahoriSubgroup₃ w a) 1 g ParahoricHeckeTheory.finIdx (rep_K D 𝒜) (inv_K D 𝒜)
    (adm_one hQ) (hQ.1 w hwQ).1 (fun w' hw' hne => hQ.2 w hwQ w' hw' (Ne.symm hne))
    (fun _ => ⟨by rw [hb], funext fun g => by rw [Pi.one_apply, Pi.one_apply, blockChar_trivial]⟩)
    (fun h => absurd hwQ h) (fun _ _ _ => rfl) f hf
theorem residual_forms_le_iwahori_invariants (hQ : Adm F T Q b χ) {w : Pl L} (hwQ : w ∈ Q) (hb : b w = fun i => i.val) :
    D.S Δ (fun g => (τ g).map (rs E)) Q b 1 ≤ Iso (D.tr w (kl l) ι) (IwahoriSubgroup₃ w a) 1 := by
  have := S_le_Iso_at D (τ := fun g => (τ g).map (rs E)) (rep_K D 𝒜).1 (inv_K D 𝒜)
    (adm_one (B := kl l) hQ) hwQ (Δ := Δ)
  rw [hb] at this
  have e : chB w (fun i : Fin a => i.val) ((1 : ∀ w : Pl L, Fin a → Fv w → kl l) w) = 1 :=
    funext fun g => by rw [Pi.one_apply, Pi.one_apply, blockChar_trivial]
  rwa [e] at this
theorem spherical_hecke_comm_residual (hFm : TameTaylorWilesSystems.T.FormsFiniteFreeBaseChange) (hQ : Adm F T Q b χ)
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
end LR.LevelFormsLifting
end
section
open scoped Matrix Classical NumberField Pointwise
open IsDedekindDomain IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing
namespace LR.IwahoriLevelTypes
open _root_.TameTaylorWilesSystems _root_.TameTaylorWilesSystems.ResidualEigenvalues
export _root_.TameTaylorWilesSystems (Adm HasSameResidualTraces Fv Gd Iso Pl hk rc)
noncomputable section
open _root_.TameTaylorWilesSystems.SphericalAtGoodPlaces hiding S_le_Iso' eig
open _root_.TameTaylorWilesSystems.FormsBaseChangeConditions hiding span_residue_basis_eq_algebraicForms
open _root_.TameTaylorWilesSystems.ReductionIsomorphism hiding red_iso scale
open _root_.TameTaylorWilesSystems.CommonEigenvector₂ hiding exists_common_eigenvector₃ u_ne
open _root_.TameTaylorWilesSystems.CongruenceKernel hiding int_eig
open _root_.TameTaylorWilesSystems.HeckeStability hiding T_stab U_comm U_stab inv_Q lift_eig rep_Q
open _root_.TameTaylorWilesSystems.TriangularCharpoly hiding beta_eq
open _root_.TameTaylorWilesSystems.ResidualOperators₂ hiding S_fd residualForms_le_iwahoriFixed S_lift sphericalHecke_comm_residualForms sphericalHecke_mem_residualForms iwahoriHecke_mem_residualForms inv_K rep_K
open _root_.TameTaylorWilesSystems.IwahoriCharacters _root_.AutomorphyLifting.LR.CongruenceIsotypicEigenvalues _root_.TameTaylorWilesSystems.CgF _root_.TameTaylorWilesSystems.IntegralTwistedLevel _root_.TameTaylorWilesSystems.ReducedTraces _root_.TameTaylorWilesSystems.IntegralEigenvalues₂ _root_.AutomorphyLifting.LR.CongruenceBaseChange _root_.TameTaylorWilesSystems.HeckeOperatorCongruence _root_.AutomorphyLifting.LR.CongruenceReductionIso _root_.AutomorphyLifting.LR.CongruenceEigenvectors _root_.AutomorphyLifting.LR.IntegralEigenvalues₃ _root_.AutomorphyLifting.LR.HeckeStableSubspaces _root_.AutomorphyLifting.LR.EigenvalueComparison _root_.TameTaylorWilesSystems.OneDimHeckeRatio _root_.AutomorphyLifting.LR.LevelFormsLifting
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
  have hiso : ∀ f ∈ Sk, f ∈ Iso (D.tr w (kl l) ι) (IwahoriSubgroup₃ w a) 1 := fun f hf => residual_forms_le_iwahori_invariants D 𝒜 hQ hwQ hb hf
  have hOst : ∀ j', ∀ f ∈ Sk, O j' f ∈ Sk := fun j' f hf =>
    spherical_hecke_mem_residual_forms D 𝒜 hQ j'.2.1 (not_mem_of_apart j'.2.2.1 j'.2.2.2.2) j'.2.2.2.2 _ hf
  have hopst : ∀ S, ∀ f ∈ Sk, op S f ∈ Sk := fun S f hf => iwahori_hecke_mem_residual_forms D 𝒜 hQ hwQ hb _ hf
  have hBst : ∀ i, ∀ f ∈ Sk, B i f ∈ Sk := by
    rintro (j' | S) f hf
    · exact hOst j' f hf
    · exact hopst S f hf
  have hOO : ∀ j1 j2, ∀ f ∈ Sk, O j1 (O j2 f) = O j2 (O j1 f) := fun j1 j2 f hf =>
    spherical_hecke_comm_residual D 𝒜 hFm hQ hχ1 j1.2.1 j2.2.1 j1.2.2.2.2 j2.2.2.2.2 j1.2.2.1 j2.2.2.1 (hϖ' _) (hϖ' _)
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
end LR.IwahoriLevelTypes
namespace LR.HeckeModuleSystems
open _root_.TameTaylorWilesSystems _root_.TameTaylorWilesSystems.TaylorWilesLevels
export _root_.TameTaylorWilesSystems (Adm HasSameResidualTraces Fv Gd Iso Pl hk rc)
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
  exact IwahoriLevelTypes.core D 𝒜 hQ (Finset.mem_insert_self _ _) hb' hχ1' (by rw [hχw]; exact hreg) hRes.cm ha
    hRes.ovr.1 (fun V hV => hRes.irr V fun h hh v hv => hV h hh.1 v hv) hOv hφ hrc hϖ ϖ' hϖ' x₀ hx₀ hqa
end LR.HeckeModuleSystems
end
end AutomorphyLifting
end
section
set_option linter.unusedSectionVars false
namespace AutomorphyLifting
section
open scoped Matrix Classical NumberField Pointwise
open IsDedekindDomain IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing _root_.TameTaylorWilesSystems.CommonEigenvectors
namespace LR.HeckeModuleSystems
open _root_.TameTaylorWilesSystems _root_.TameTaylorWilesSystems.TaylorWilesLevels
export _root_.TameTaylorWilesSystems.TaylorWilesLevels (b2_mono)
noncomputable section
namespace AutomorphicTaylorWilesLevelData
open _root_.TameTaylorWilesSystems.TaylorWilesLevels.TaylorWilesLevelData₃
variable {c : Ctx} (d : AutomorphicTaylorWilesLevelData c)
lemma w_inj : Function.Injective d.w := by
  intro i j e
  by_contra h
  refine d.w_apart i j (Ne.symm h) (d.Q.P i) (d.Q.P i) (d.taylorWiles_prime_lies_over i) (e ▸ d.taylorWiles_prime_lies_over i) ?_
  exact ⟨1, one_mem _, (one_smul _ _).symm⟩
lemma idx_w (i : Fin d.q) (h : ∃ i', d.w i' = d.w i) : d.idx (d.w i) h = i :=
  d.w_inj (d.w_idx _ h)
lemma bQ_apply_w_eq_ite (i : Fin d.q) : d.bQ (d.w i) = if d.n i = c.a then 0 else b2 c.a (d.n i) := by
  have h : ∃ i', d.w i' = d.w i := ⟨i, rfl⟩
  simp only [bQ, dif_pos h, d.idx_w i h]
lemma parahoric_bQ_eq (i : Fin d.q) : Par (d.w i) (d.bQ (d.w i)) = Par (d.w i) (b2 c.a (d.n i)) := by
  rw [bQ_apply_w_eq_ite]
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
lemma monotone_bQ (i : Fin d.q) : Monotone (d.bQ (d.w i)) := by
  rw [bQ_apply_w_eq_ite]
  split_ifs
  · exact monotone_const
  · exact b2_mono _ _
lemma bQ_lt_rank (i : Fin d.q) (x : Fin c.a) : d.bQ (d.w i) x < c.a := by
  have := x.2
  have := d.n_le i
  rw [bQ_apply_w_eq_ite]
  split_ifs with h
  · simpa using by omega
  · simp only [b2]
    split_ifs <;> omega
lemma frob_gal (i : Fin d.q) : (d.Q.φ i)⁻¹ ∈ Gal c.L :=
  inv_mem (d.w_frob i).1
lemma β_card (i : Fin d.q) : (d.β i).card = c.a := by
  rw [β, IsAlgClosed.card_roots_eq_natDegree, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
lemma taylorWilesPlaceHypotheses_holds₃ (i : Fin d.q) : d.TaylorWilesPlaceHypotheses i := by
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
end AutomorphicTaylorWilesLevelData
end
end LR.HeckeModuleSystems
end
section
open scoped Matrix Classical NumberField Pointwise
open IsDedekindDomain IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing _root_.TameTaylorWilesSystems.CommonEigenvectors
namespace LR.HeckeModuleSystems
open _root_.TameTaylorWilesSystems _root_.TameTaylorWilesSystems.TaylorWilesLevels
export _root_.TameTaylorWilesSystems (Adm Fv Pl hk rc)
noncomputable section
namespace AutomorphicTaylorWilesLevelData
open _root_.TameTaylorWilesSystems.TaylorWilesLevels.TaylorWilesLevelData₃
variable {c : Ctx} (d : AutomorphicTaylorWilesLevelData c)
def ParahoricToSphericalTrace (i : Fin d.q) : Module.End (kl c.l) (c.Γ → c.ι → kl c.l) :=
  hkR (c.D.tr (d.w i) (kl c.l) c.ι) (Kx (d.w i) c.a) (Par (d.w i) (d.bQ (d.w i))) 1 1
def ReducedVOperator (i : Fin d.q) : Module.End (kl c.l) (c.Γ → c.ι → kl c.l) := d.Vop (kl c.l) (rs c.E) 1 i
def cf (i : Fin d.q) : ℕ → kl c.l := fun j => rs c.E (d.ct i j)
def SphericalHeckeLocalisation : Submodule (kl c.l) (c.Γ → c.ι → kl c.l) :=
  ⨅ j : d.JT, (c.SphericalHeckeOperator (kl c.l) j.1.1.1).maxGenEigenspace (rs c.E (c.a0 j.1))
def GG (B : Finset (Fin d.q)) : Submodule (kl c.l) (c.Γ → c.ι → kl c.l) :=
  d.SphericalHeckeLocalisation ⊓ ⨅ i ∈ B, (d.ReducedVOperator i).maxGenEigenspace (rs c.E (d.xv i))
def LL (k : c.κ) (B : Finset (Fin d.q)) : Submodule (kl c.l) (c.Γ → c.ι → kl c.l) :=
  c.D.S c.Δ (fun g => (c.τ k g).map (rs c.E)) (B.image d.w) d.bQ 1 ⊓ d.GG B
lemma cc_spec (i : Fin d.q) : (∀ j, d.cc i j ∈ (rs c.E).range) ∧ ∀ γ ≤ d.β i, γ.card = d.n i →
    ∑ j ∈ Finset.range (d.n i + 1), d.cc i j * γ.esymm j =
      ∑ j ∈ Finset.range (d.n i + 1), d.cc i j * (Multiset.replicate (d.n i) (d.αb i)).esymm j →
    γ = Multiset.replicate (d.n i) (d.αb i) := by
  have h := d.taylorWilesPlaceHypotheses_holds₃ i
  unfold cc
  rw [dif_pos h]
  exact Classical.choose_spec (c.hyp (kl c.l) (rs c.E).range c.a (d.n i) (d.β i) (d.αb i) h.1 h.2.1
    h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2)
omit d in
lemma residue_lift_of_mem_range₃ {z : kl c.l} (h : z ∈ (rs c.E).range) : rs c.E (lft (c := c) z) = z := by
  unfold lft
  rw [dif_pos h]
  exact Classical.choose_spec h
lemma cf_eq_cc (i : Fin d.q) : d.cf i = d.cc i := funext fun j => residue_lift_of_mem_range₃ ((d.cc_spec i).1 j)
lemma residue_alpha_lift_eq (i : Fin d.q) : rs c.E (d.αt i) = d.αb i := residue_lift_of_mem_range₃ (d.taylorWilesPlaceHypotheses_holds₃ i).2.2.1
lemma residue_xv_eq_sum_esymm (i : Fin d.q) : rs c.E (d.xv i) =
    ∑ j ∈ Finset.range (d.n i + 1), d.cf i j * (Multiset.replicate (d.n i) (d.αb i)).esymm j := by
  simp only [xv, map_sum, map_mul, map_esymm, Multiset.map_replicate, residue_alpha_lift_eq, cf]
lemma sep (i : Fin d.q) : ∀ γ ≤ d.β i, γ.card = d.n i →
    ∑ j ∈ Finset.range (d.n i + 1), d.cf i j * γ.esymm j = rs c.E (d.xv i) →
    γ = Multiset.replicate (d.n i) (d.αb i) := fun γ h1 h2 h3 =>
  (d.cc_spec i).2 γ h1 h2 (by rw [d.residue_xv_eq_sum_esymm, d.cf_eq_cc] at h3; exact h3)
lemma reducedVOperator_eq_Vop (i : Fin d.q) :
    d.ReducedVOperator i = TaylorWilesLevels.Vop (c.D.tr (d.w i) (kl c.l) c.ι) (d.n i) (d.cf i) (d.ϖ (d.w i)) := by
  have e : chB (d.w i) (d.bQ (d.w i)) ((1 : ∀ v : Pl c.L, Fin c.a → Fv v → kl c.l) (d.w i)) = 1 :=
    funext fun g => by simp [chB]
  simp only [ReducedVOperator, AutomorphicTaylorWilesLevelData.Vop, TaylorWilesLevels.Vop, e, parahoric_bQ_eq, cf]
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
  have hv := (c.rc c.L (d.w i) (d.Q.P i) (d.taylorWiles_prime_lies_over i)).2.2.2 _ (d.w_frob i)
  have hne : rc (d.w i) (d.Q.P i) (d.Q.φ i)⁻¹ ≠ 0 := by
    intro h
    rw [h, map_zero] at hv
    exact WithZero.zero_ne_coe hv
  have h : ∃ i', d.w i' = d.w i := ⟨i, rfl⟩
  have e : ((d.ϖ (d.w i) : (Fv (d.w i))ˣ) : Fv (d.w i)) = rc (d.w i) (d.Q.P i) (d.Q.φ i)⁻¹ := by
    simp only [AutomorphicTaylorWilesLevelData.ϖ, dif_pos h, d.idx_w i h, dif_pos hne, Units.val_mk0]
  exact ⟨e, by rw [Unif, e]; exact hv⟩
lemma adm {A : Type} [CommRing A] (Q' : Finset (Pl c.L)) (hQ' : Q' ⊆ d.TaylorWilesPlaceFinset) (b' : Pl c.L → Fin c.a → ℕ)
    (hb : ∀ i, d.w i ∈ Q' → Monotone (b' (d.w i)) ∧ ∀ x, b' (d.w i) x < c.a) :
    Adm c.F c.T Q' b' (1 : ∀ w : Pl c.L, Fin c.a → Fv w → A) := by
  refine ⟨fun v hv => ?_, fun v hv v' hv' hne => ?_⟩
  · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 (hQ' hv)
    exact ⟨d.taylorWiles_place_good i, (hb i hv).1, (hb i hv).2, fun _ => ⟨rfl, fun _ _ _ _ => by simp, fun _ _ => rfl⟩⟩
  · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 (hQ' hv)
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 (hQ' hv')
    exact d.w_apart i j fun e => hne (e ▸ rfl)
lemma w_mem (i : Fin d.q) : d.w i ∈ d.TaylorWilesPlaceFinset := Finset.mem_image_of_mem _ (Finset.mem_univ _)
lemma admissible_insert_iwahori₄ {A : Type} [CommRing A] (i : Fin d.q) (Q' : Finset (Pl c.L)) (hQ' : Q' ⊆ d.TaylorWilesPlaceFinset) :
    Adm c.F c.T (insert (d.w i) Q') (Function.update d.bQ (d.w i) fun x => x.val)
      (1 : ∀ w : Pl c.L, Fin c.a → Fv w → A) := by
  refine d.adm _ (Finset.insert_subset (d.w_mem i) hQ') _ fun j _ => ?_
  by_cases e : d.w j = d.w i
  · rw [e, Function.update_self]
    exact ⟨fun x y h => h, fun x => x.2⟩
  · rw [Function.update_of_ne e]
    exact ⟨d.monotone_bQ j, d.bQ_lt_rank j⟩
omit d in
lemma τ_cong (k k' : c.κ) {u : c.Γ} (hu : u ∈ c.U) :
    (c.τ k u).map (rs c.E) = (c.τ k' u).map (rs c.E) := by
  ext i j
  simp only [Matrix.map_apply]
  rw [LocalLiftingRing.coefficientResidue_eq_residue_inclusion, LocalLiftingRing.coefficientResidue_eq_residue_inclusion, ReducedTraces.res_eq_iff]
  have h : ‖((c.τ k u i j : OE c.E) : Ql c.l) - ((c.τ k' u i j : OE c.E) : Ql c.l)‖ < 1 := by
    simpa using LocalLiftingRing.mem_lam.1 (c.cong k k' u hu i j)
  exact h
end AutomorphicTaylorWilesLevelData
end
end LR.HeckeModuleSystems
end
end AutomorphyLifting
end
