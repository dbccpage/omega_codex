import Gln.Functoriality.SmallRank.HeckeAlgebras.CongruenceInterpolation.SphericalAtGoodPlaces
import Gln.Functoriality.SmallRank.HeckeAlgebras.TaylorWilesSystems.Lemmas
section

namespace TameTaylorWilesSystems

theorem congruence_of_formsFreeBaseChange (hFm : T.FormsFiniteFreeBaseChange) : T.Cong := cong hFm TaylorWilesLevels.splitDense

end TameTaylorWilesSystems
end
section

open scoped Matrix Classical NumberField
open IsDedekindDomain IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing

namespace TameTaylorWilesSystems
noncomputable section
namespace HeckeOperatorCongruence
open IwahoriCharacters SphericalAtGoodPlaces CgF IntegralTwistedLevel ReducedTraces IntegralEigenvalues₂ FormsBaseChangeConditions

section gen
variable {K : Type} [Field K] [NumberField K] {v : HeightOneSpectrum (𝓞 K)} {a : ℕ}
  {A M : Type} [CommRing A] [AddCommGroup M] [Module A M] (ρ : Representation A (Gv v a) M)

theorem heckeOp_congr {V : Subgroup (Gv v a)} {ψ ψ' : Gv v a → A} (h : ∀ u ∈ V, ψ u = ψ' u) (g : Gv v a) :
    hkR ρ V V ψ g = hkR ρ V V ψ' g := by
  unfold hkR
  exact finsum_congr fun c => by rw [h _ (c.out⁻¹).2]

theorem heckeOp_mem_invariantSubmodule {V : Subgroup (Gv v a)} (ψ : Gv v a → A) (g : Gv v a) [Finite (V ⧸ cap V V g)]
    (p : Submodule A M) (hp : ∀ h, ∀ m ∈ p, ρ h m ∈ p) {m : M} (hm : m ∈ p) : hkR ρ V V ψ g m ∈ p := by
  haveI := Fintype.ofFinite (V ⧸ cap V V g)
  rw [hkR, finsum_eq_sum_of_fintype, LinearMap.sum_apply]
  exact p.sum_mem fun c _ => by rw [LinearMap.smul_apply]; exact p.smul_mem _ (hp _ _ hm)

theorem heckeOp_one {V : Subgroup (Gv v a)} {m : M} (hm : m ∈ Iso ρ V 1) : hkR ρ V V 1 1 m = m := by
  have hX : Reps V 1 {1} := ⟨fun x hx => by rw [Finset.mem_singleton.1 hx]; exact V.one_mem,
    fun u hu => ⟨1, ⟨Finset.mem_singleton_self _, by simpa using hu⟩,
      fun y hy => Finset.mem_singleton.1 hy.1⟩⟩
  rw [heckeOp_eq_sum_reps ρ ⟨rfl, fun _ _ _ _ => by simp⟩ (fun _ _ _ => rfl) hX hm]
  simp
end gen

section loc
variable {F L : Fld} [NumberField L] {T : Finset (Ideal Zb)} {a : ℕ} {Γ : Type} [Group Γ]
  {U : Subgroup Γ} (D : Fac F L T a Γ U) {ι : Type}

theorem mapCoeff_heckeOperator_character {A B : Type} [CommRing A] [CommRing B] (φ : A →+* B) (w : Pl L) (V : Subgroup (Gv w a))
    (ψ : Gv w a → A) (g : Gv w a) [Finite (V ⧸ cap V V g)] (f : Γ → ι → A) :
    pf φ (hkR (D.tr w A ι) V V ψ g f) = hkR (D.tr w B ι) V V (fun h => φ (ψ h)) g (pf φ f) := by
  haveI := Fintype.ofFinite (V ⧸ cap V V g)
  rw [hkR, hkR, finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, LinearMap.sum_apply,
    LinearMap.sum_apply, mapCoeff_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  simp only [LinearMap.smul_apply]
  rw [pf_smul]; rfl

theorem tr_sub {A : Type} [CommRing A] (w : Pl L) (p : Submodule A (Γ → ι → A))
    (hp : ∀ h, ∀ f ∈ p, D.tr w A ι h f ∈ p) (V : Subgroup (Gv w a)) (ψ : Gv w a → A) (g : Gv w a)
    [Finite (V ⧸ cap V V g)] {f : Γ → ι → A} (hf : f ∈ p) : hkR (D.tr w A ι) V V ψ g f ∈ p :=
  heckeOp_mem_invariantSubmodule _ ψ g p hp hf

variable [Fintype ι] [DecidableEq ι]

theorem parahoric_le_maximalCompact (w : Pl L) (b : Fin a → ℕ) : Par w b ≤ Kx w a := fun h hh => by
  rw [(ParahoricHeckeTheory.finIdx _ w a b b 1).2.1] at hh
  rw [(ParahoricHeckeTheory.finIdx _ w a (fun _ => 0) (fun _ => 0) 1).2.1]
  exact ⟨hh.1, fun i j h => absurd h (lt_irrefl _)⟩

theorem i_mem_lev_at {Q : Finset (Pl L)} {b : Pl L → Fin a → ℕ} {A : Type} [CommRing A]
    {χ : ∀ w : Pl L, Fin a → Fv w → A} (hQ : Adm F T Q b χ) {w : Pl L} (hwQ : w ∈ Q)
    {h : Gv w a} (hh : h ∈ Par w (b w)) : D.i w h ∈ D.lev Q b := by
  have hw := (hQ.1 w hwQ).1
  rw [mem_lev]
  refine ⟨D.iU w hw h (parahoric_le_maximalCompact w _ hh), fun w' hw' => ?_⟩
  by_cases e : w' = w
  · subst e; rw [D.pi w' hw h]; exact hh
  · rw [D.po w w' hw (hQ.1 w' hw').1 (hQ.2 w hwQ w' hw' (Ne.symm e)) h]; exact Subgroup.one_mem _

theorem coef_at {Q : Finset (Pl L)} {b : Pl L → Fin a → ℕ} {A : Type} [CommRing A]
    {χ : ∀ w : Pl L, Fin a → Fv w → A} (hQ : Adm F T Q b χ) {w : Pl L} (hwQ : w ∈ Q) (h : Gv w a) :
    (∏ w' ∈ Q, chB w' (b w') (χ w') (D.p w' (D.i w h)⁻¹)) = chB w (b w) (χ w) h⁻¹ := by
  have hw := (hQ.1 w hwQ).1
  rw [← Finset.prod_erase_mul _ _ hwQ, map_inv, D.pi w hw h]
  rw [Finset.prod_eq_one fun w' hw' => ?_, one_mul]
  have e := Finset.ne_of_mem_erase hw'
  rw [map_inv, D.po w w' hw (hQ.1 w' (Finset.mem_of_mem_erase hw')).1
    (hQ.2 w hwQ w' (Finset.mem_of_mem_erase hw') (Ne.symm e)) h, inv_one]
  exact blockChar_apply_one (hQ.1 w' (Finset.mem_of_mem_erase hw')).2.2.2

theorem S_le_Iso_at {Δ : Subgroup Γ} {A : Type} [CommRing A] {τ : Γ → Matrix ι ι A} (h1 : τ 1 = 1)
    (hinv : ∀ w, Gd F T w → ∀ g h, τ (g * D.i w h) = τ g) {Q : Finset (Pl L)} {b : Pl L → Fin a → ℕ}
    {χ : ∀ w : Pl L, Fin a → Fv w → A} (hQ : Adm F T Q b χ) {w : Pl L} (hwQ : w ∈ Q) :
    D.S Δ τ Q b χ ≤ Iso (D.tr w A ι) (Par w (b w)) (chB w (b w) (χ w)) := by
  intro f hf
  rw [IwahoriCharacters.mem_Iso]
  intro h hh
  have hw := (hQ.1 w hwQ).1
  have hu := i_mem_lev_at D hQ hwQ hh
  have hτ : τ (D.i w h) = 1 := by have := hinv w hw 1 h; rwa [one_mul, h1] at this
  have hF := (ParahoricHeckeTheory.finIdx _ w a (b w) (b w) 1).2.2 A a (χ w) (hQ.1 w hwQ).2.2.2
  have hinvc : chB w (b w) (χ w) h * chB w (b w) (χ w) h⁻¹ = 1 := by
    rw [← hF.2.1 _ hh _ (Subgroup.inv_mem _ hh), mul_inv_cancel, hF.1]
  ext x i
  have k2 := hf.2 _ hu x
  simp only at k2
  rw [coef_at D hQ hwQ h, hτ, Matrix.smul_mulVec, Matrix.one_mulVec] at k2
  have k3 := congrFun k2 i
  simp only [Pi.smul_apply, smul_eq_mul] at k3
  simp only [Fac.tr, MonoidHom.coe_mk, OneHom.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, Pi.smul_apply,
    smul_eq_mul]
  rw [← k3, ← mul_assoc, hinvc, one_mul]
end loc
end HeckeOperatorCongruence
end
end TameTaylorWilesSystems
end
section

open scoped Matrix Classical NumberField
open IsDedekindDomain IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing

namespace TameTaylorWilesSystems
noncomputable section
namespace ReductionIsomorphism
open IwahoriCharacters IntegralUnitriangular₂ SphericalAtGoodPlaces CgF IntegralTwistedLevel ReducedTraces IntegralEigenvalues₂ FormsBaseChangeConditions HeckeOperatorCongruence

variable {l : ℕ} [Fact l.Prime] {E : Cf l} {F L : Fld} [NumberField L] {T : Finset (Ideal Zb)} {a : ℕ}
  {Γ : Type} [Group Γ] {U Δ : Subgroup Γ} (D : Fac F L T a Γ U) {ι : Type} [Fintype ι] [DecidableEq ι]

theorem norm_blockChar_sub_one_lt_one {w : Pl L} {b : Fin a → ℕ} {χ : Fin a → Fv w → Ql l} (hχ : ∀ j, IsTameChar w (χ j))
    (hχ1 : ∀ j y, Valued.v y = 1 → ‖χ j y - 1‖ < 1) {h : Gv w a} (hh : h ∈ Par w b) :
    ‖chB w b χ h - 1‖ < 1 := by
  rw [ParahoricHeckeTheory.par_eq] at hh
  have := prod_congr_norm Finset.univ (fun j => χ j (blockDet w b j h)) (fun _ => (1 : Ql l))
    fun j _ => ⟨(norm_tame (hχ j) (ParahoricHeckeTheory.valued_blockDet_eq_one hh _)).le, by simp, hχ1 j _ (ParahoricHeckeTheory.valued_blockDet_eq_one hh _)⟩
  simpa [chB] using this.2.2

theorem scale (hFm : TameTaylorWilesSystems.T.FormsFiniteFreeBaseChange) {τ : Γ → Matrix ι ι (OE E)} (𝒜 : Aut D Δ E τ) {Q : Finset (Pl L)}
    {b : Pl L → Fin a → ℕ} {χ : ∀ w : Pl L, Fin a → Fv w → Ql l} (hQ : Adm F T Q b χ)
    {f : Γ → ι → Ql l} (hf : f ∈ D.S Δ (fun g => (τ g).map (↑)) Q b χ) (hf0 : f ≠ 0) :
    ∃ (ft : Γ → ι → Ol l) (c : Ql l), c ≠ 0 ∧ pf (Ol l).subtype ft = c • f ∧
      pf (residue (Ol l)) ft ≠ 0 ∧ pf (residue (Ol l)) ft ∈
        AlgebraicForms₃ Δ (D.lev Q b) (fun g => (τO D Q b χ (fun g => (τ g).map (↑)) g).map (residue (Ol l))) := by
  obtain ⟨d, bs, ⟨-, hsp⟩, hlik, hspk⟩ := span_residue_basis_eq_algebraicForms D hFm 𝒜 hQ
  have hfS : f ∈ Submodule.span (Ql l) (Set.range fun i => pf (Ol l).subtype (bs i)) := hsp ▸ hf
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 hfS
  obtain ⟨i1, hi1⟩ : ∃ i, c i ≠ 0 := by
    by_contra h; push Not at h; apply hf0; rw [← hc]; simp [h]
  obtain ⟨i0, -, hi0⟩ := Finset.exists_max_image Finset.univ (fun i => ‖c i‖) ⟨i1, Finset.mem_univ _⟩
  have hc0 : c i0 ≠ 0 := by
    intro h; apply hi1; have := hi0 i1 (Finset.mem_univ _); rw [h, norm_zero] at this
    exact norm_le_zero_iff.1 this
  let e : Fin d → Ol l := fun i => ⟨c i / c i0, mem_padicClosureIntegers_iff_norm_le_one₂.2 (by
    rw [norm_div]; exact div_le_one_of_le₀ (hi0 i (Finset.mem_univ _)) (norm_nonneg _))⟩
  refine ⟨∑ i, e i • bs i, (c i0)⁻¹, inv_ne_zero hc0, ?_, ?_, ?_⟩
  · rw [← hc, Finset.smul_sum, mapCoeff_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [pf_smul, smul_smul]; congr 1; simp [e, div_eq_mul_inv, mul_comm]
  · intro h0
    rw [mapCoeff_sum] at h0
    have h1 := Fintype.linearIndependent_iff.1 hlik (fun i => residue (Ol l) (e i))
      (by rw [← h0]; exact Finset.sum_congr rfl fun i _ => (pf_smul _ _ _).symm) i0
    have he : e i0 = 1 := Subtype.ext (by simp [e, div_self hc0])
    rw [he, map_one] at h1; exact one_ne_zero h1
  · rw [← hspk, mapCoeff_sum]
    exact Submodule.sum_mem _ fun i _ => by
      rw [pf_smul]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

theorem red_iso {τ : Γ → Matrix ι ι (OE E)} (𝒜 : Aut D Δ E τ) {Q : Finset (Pl L)}
    {b : Pl L → Fin a → ℕ} {χ : ∀ w : Pl L, Fin a → Fv w → Ql l} (hQ : Adm F T Q b χ) {w : Pl L}
    (hwQ : w ∈ Q) (hχ1 : ∀ j y, Valued.v y = 1 → ‖χ w j y - 1‖ < 1) :
    AlgebraicForms₃ Δ (D.lev Q b) (fun g => (τO D Q b χ (fun g => (τ g).map (↑)) g).map (residue (Ol l))) ≤
      Iso (D.tr w (kl l) ι) (Par w (b w)) 1 := by
  intro f hf
  rw [IwahoriCharacters.mem_Iso]
  intro h hh
  have hw := (hQ.1 w hwQ).1
  have hu := i_mem_lev_at D hQ hwQ hh
  have hτ : τ (D.i w h) = 1 := by have := 𝒜.inv w hw 1 h; rwa [one_mul, 𝒜.rep.1] at this
  have hone : (τO D Q b χ (fun g => (τ g).map (↑)) (D.i w h)).map (residue (Ol l)) = 1 := by
    ext i j
    have h1 : ((τO D Q b χ (fun g => (τ g).map (↑)) (D.i w h) i j : Ol l) : Ql l) =
        tw D Q b χ (fun g => (τ g).map (↑)) (D.i w h) i j :=
      congrFun (congrFun (map_τO D hQ (fun g _ => hint τ g) hu) i) j
    rw [tw, coef_at D hQ hwQ h, hτ] at h1
    simp only [Matrix.map_apply]
    have hc := norm_blockChar_sub_one_lt_one (hQ.1 w hwQ).2.2.2 hχ1 (Subgroup.inv_mem _ hh)
    by_cases e : i = j
    · subst e
      rw [Matrix.one_apply_eq, ← map_one (residue (Ol l)), res_eq_iff, h1]
      simpa using hc
    · rw [Matrix.one_apply_ne e, ← map_zero (residue (Ol l)), res_eq_iff, h1]
      simp [e]
  ext x i
  have k2 := hf.2 _ hu x
  simp only at k2
  rw [hone, Matrix.one_mulVec] at k2
  simp [Fac.tr, k2]
end ReductionIsomorphism
end
end TameTaylorWilesSystems
end
