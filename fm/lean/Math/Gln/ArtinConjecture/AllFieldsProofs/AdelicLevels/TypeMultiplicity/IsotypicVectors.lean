import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.UnitaryGroupDimension.PlaceRepresentatives
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.UnitaryGroups.IntegralForms
import Gln.Functoriality.SmallRank.Assembly.UnitaryBaseChange.ConditionalLift
import Gln.Functoriality.SmallRank.TraceFormula.UnitaryAscent.LocalComponents
import Gln.Functoriality.SmallRank.Adeles.AlgebrasWithInvolution.FrameExistence
import Gln.Functoriality.SmallRank.TraceFormula.UnitaryAscent.SphericalLine
import Gln.Functoriality.SmallRank.TraceFormula.UnitaryDescent.GeneralisedEigenspaceDimension
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
open scoped NumberField TensorProduct Matrix Topology Classical
open NumberField Filter
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (V Split LocalOddUnitary chosenPlaceAbove₂ cP orb)
open AutomorphicComparison (Rp GLv)
noncomputable section
namespace ArtinAllFieldsProofs.ConstituentLevelDimension
open UnitaryBaseChange UnitaryBaseChange.AdelicMatching UnitaryBaseChange.InertHeckeOperators UnitaryBaseChange.UnitaryDescentAscent
open ArtinGaloisProofs.UnitaryFormDimension (LocalComponentDatum)

section fr
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
  {𝔅 : Type} [Ring 𝔅] [Algebra E 𝔅] [StarRing 𝔅] [StarModule E 𝔅] [FiniteDimensional E 𝔅] (Z : Fr E n 𝔅)

theorem star_val (g : FiniteAdelicUnitaryGroup₃ E 𝔅) : star g.1 = g.1⁻¹ :=
  eq_inv_of_mul_eq_one_left g.2

include Z in
theorem prW_conjugatePlace_eq_of_prW_eq {a b : FiniteAdelicUnitaryGroup₃ E 𝔅} {w : Pl E} (h : prW w a.1 = prW w b.1) : prW (cP w) a.1 = prW (cP w) b.1 := by
  have h' := Z.star_loc w _ _ h
  rw [star_val, star_val, map_inv, map_inv] at h'
  exact inv_injective h'

include Z in
theorem localComponent_conjPlace_mem_maximalCompact {a : FiniteAdelicUnitaryGroup₃ E 𝔅} {w : Pl E} (h : prW w a.1 ∈ Z.K w) : prW (cP w) a.1 ∈ Z.K (cP w) := by
  have h' := Z.K_star w _ h
  rw [star_val, map_inv] at h'
  exact inv_mem_iff.1 h'

theorem iS_sup {w : Pl E} (hw : cP w ≠ w) (g : FiniteAdelicUnitaryGroup₃ E 𝔅) (u : Pl E) :
    prW u (iS Z hw (prW w g.1)).1 = if u = w ∨ u = cP w then prW u g.1 else 1 := by
  split_ifs with h
  · rcases h with rfl | rfl
    · exact prW_iS Z hw _
    · exact prW_conjugatePlace_eq_of_prW_eq Z (prW_iS Z hw _)
  · exact prW_iS_of_ne Z hw _ (fun e => h (.inl e)) fun e => h (.inr e)

theorem prW_iG_pG_eq_ite {v : V E} (hv : ¬ Split v) (g : FiniteAdelicUnitaryGroup₃ E 𝔅) (u : Pl E) :
    prW u (iG Z hv (pG Z hv g)).1 = if u ∈ v.1 then prW u g.1 else 1 := by
  split_ifs with h
  · exact prW_eq_of_pr_eq Z _ (by rw [coe_iG_eq_iH_inG]; exact prI_iH_eq_self Z hv _) h
  · rw [coe_iG_eq_iH_inG, prW_iH_eq_one Z hv _ h]

def LevelSubgroupAtPlace (w₁ : Pl E) (Q : Subgroup (LocalisedAlgebra 𝔅 w₁)ˣ) (u : Pl E) : Subgroup (LocalisedAlgebra 𝔅 u)ˣ :=
  if h : u = w₁ then cast (congrArg (fun u : Pl E => Subgroup (LocalisedAlgebra 𝔅 u)ˣ) h.symm) Q else Z.K u

theorem Qw_apply_self (w₁ : Pl E) (Q : Subgroup (LocalisedAlgebra 𝔅 w₁)ˣ) : LevelSubgroupAtPlace Z w₁ Q w₁ = Q := by
  rw [LevelSubgroupAtPlace, dif_pos rfl]; rfl

theorem Qw_apply_of_ne {w₁ : Pl E} (Q : Subgroup (LocalisedAlgebra 𝔅 w₁)ˣ) {u : Pl E} (h : u ≠ w₁) : LevelSubgroupAtPlace Z w₁ Q u = Z.K u := by
  rw [LevelSubgroupAtPlace, dif_neg h]

def UnitaryLevelGroup (w₁ : Pl E) (Q : Subgroup (LocalisedAlgebra 𝔅 w₁)ˣ) : Subgroup (FiniteAdelicUnitaryGroup₃ E 𝔅) :=
  (⨅ u, (LevelSubgroupAtPlace Z w₁ Q u).comap (prW u)).subgroupOf _

theorem mem_unitaryLevelGroup {w₁ : Pl E} {Q : Subgroup (LocalisedAlgebra 𝔅 w₁)ˣ} {g : FiniteAdelicUnitaryGroup₃ E 𝔅} :
    g ∈ UnitaryLevelGroup Z w₁ Q ↔ prW w₁ g.1 ∈ Q ∧ ∀ u, u ≠ w₁ → prW u g.1 ∈ Z.K u := by
  have e : g ∈ UnitaryLevelGroup Z w₁ Q ↔ ∀ u, prW u g.1 ∈ LevelSubgroupAtPlace Z w₁ Q u := by
    simp [UnitaryLevelGroup, Subgroup.mem_subgroupOf, Subgroup.mem_iInf]
  rw [e]
  refine ⟨fun h => ⟨by simpa [Qw_apply_self Z] using h w₁, fun u hu => by simpa [Qw_apply_of_ne Z Q hu] using h u⟩, fun h u => ?_⟩
  by_cases hu : u = w₁
  · subst hu; rw [Qw_apply_self Z]; exact h.1
  · rw [Qw_apply_of_ne Z Q hu]; exact h.2 u hu

theorem unitaryLevelGroup_open {w₁ : Pl E} {Q : Subgroup (LocalisedAlgebra 𝔅 w₁)ˣ} (oQ : IsOpen (Q : Set (LocalisedAlgebra 𝔅 w₁)ˣ)) (le : Q ≤ Z.K w₁) :
    IsOpen (UnitaryLevelGroup Z w₁ Q : Set (FiniteAdelicUnitaryGroup₃ E 𝔅)) := by
  have o := (Z.lev (LevelSubgroupAtPlace Z w₁ Q) (fun u => ?_) ?_).1
  · have e : (UnitaryLevelGroup Z w₁ Q : Set (FiniteAdelicUnitaryGroup₃ E 𝔅)) = Subtype.val ⁻¹' {x : FiniteAdelicUnits₃ E 𝔅 | ∀ u, prW u x ∈ LevelSubgroupAtPlace Z w₁ Q u} := by
      ext g; simp [UnitaryLevelGroup, Subgroup.mem_subgroupOf, Subgroup.mem_iInf]
    rw [e]; exact o.preimage continuous_subtype_val
  · by_cases hu : u = w₁
    · subst hu; rw [Qw_apply_self Z]; exact ⟨oQ, le⟩
    · rw [Qw_apply_of_ne Z Q hu]; exact ⟨Z.K_open u, le_rfl⟩
  · filter_upwards [eventually_cofinite_ne w₁] with u hu
    exact Qw_apply_of_ne Z Q hu

theorem unitaryLevelGroup_K {w₁ : Pl E} {Q : Subgroup (LocalisedAlgebra 𝔅 w₁)ˣ} (le : Q ≤ Z.K w₁) {g : FiniteAdelicUnitaryGroup₃ E 𝔅} (hg : g ∈ UnitaryLevelGroup Z w₁ Q) (u : Pl E) :
    prW u g.1 ∈ Z.K u := by
  by_cases hu : u = w₁
  · subst hu; exact le ((mem_unitaryLevelGroup Z).1 hg).1
  · exact ((mem_unitaryLevelGroup Z).1 hg).2 u hu

theorem placeStructure_level_place {w₁ : Pl E} {Q : Subgroup (LocalisedAlgebra 𝔅 w₁)ˣ} (le : Q ≤ Z.K w₁) (h : cP w₁ ≠ w₁) :
    IsLocalProductDecomposition (UnitaryLevelGroup Z w₁ Q) Q (iS Z h) ((prW w₁).comp (UnitarySubgroupOfUnits _).subtype) where
  pi s := prW_iS Z h s
  comm s c hc := Subtype.ext (Z.ext _ _ fun u => by
    have hc' : prW w₁ c.1 = prW w₁ (1 : FiniteAdelicUnitaryGroup₃ E 𝔅).1 := by simpa using hc
    by_cases e : u = w₁
    · subst e; simp [show prW u c.1 = 1 from hc]
    · by_cases e' : u = cP w₁
      · subst e'; simp [prW_conjugatePlace_eq_of_prW_eq Z hc']
      · simp [prW_iS_of_ne Z h s e e'])
  iJ s hs := (mem_unitaryLevelGroup Z).2 ⟨by rw [prW_iS Z h]; exact hs, fun u hu => by
    by_cases e : u = cP w₁
    · subst e; exact localComponent_conjPlace_mem_maximalCompact Z (by rw [prW_iS Z h]; exact le hs)
    · rw [prW_iS_of_ne Z h s hu e]; exact one_mem _⟩
  pJ g hg := ((mem_unitaryLevelGroup Z).1 hg).1

theorem placeStructure_split_place {w₁ : Pl E} {Q : Subgroup (LocalisedAlgebra 𝔅 w₁)ˣ} {w : Pl E} (hw : cP w ≠ w)
    (n1 : w ≠ w₁) (n2 : w ≠ cP w₁) : IsLocalProductDecomposition (UnitaryLevelGroup Z w₁ Q) (Z.K w) (iS Z hw) ((prW w).comp (UnitarySubgroupOfUnits _).subtype) where
  pi s := prW_iS Z hw s
  comm s c hc := Subtype.ext (Z.ext _ _ fun u => by
    have hc' : prW w c.1 = prW w (1 : FiniteAdelicUnitaryGroup₃ E 𝔅).1 := by simpa using hc
    by_cases e : u = w
    · subst e; simp [show prW u c.1 = 1 from hc]
    · by_cases e' : u = cP w
      · subst e'; simp [prW_conjugatePlace_eq_of_prW_eq Z hc']
      · simp [prW_iS_of_ne Z hw s e e'])
  iJ s hs := (mem_unitaryLevelGroup Z).2 ⟨by
    rw [prW_iS_of_ne Z hw s n1.symm fun e => n2 (by rw [e, cPP])]; exact one_mem _, fun u _ => by
    by_cases e : u = w
    · subst e; rw [prW_iS Z hw]; exact hs
    · by_cases e' : u = cP w
      · subst e'; exact localComponent_conjPlace_mem_maximalCompact Z (by rw [prW_iS Z hw]; exact hs)
      · rw [prW_iS_of_ne Z hw s e e']; exact one_mem _⟩
  pJ g hg := ((mem_unitaryLevelGroup Z).1 hg).2 w n1

theorem mem_KG_iff_inG_mem_KH {v : V E} (hv : ¬ Split v) (s : LocalOddUnitary n v) : s ∈ UnitaryLift.OddUnitaryIntegralPoints n v ↔ inG s ∈ UnitaryBaseChange.IntegralLevelSubgroup n v := by
  rw [AdelicMatching.integralLevelSubgroup_eq_iInf, Subgroup.mem_iInf, UnitaryLift.OddUnitaryIntegralPoints, Subgroup.mem_subgroupOf, UnitaryLift.SemilocalIntegralGL, Subgroup.mem_iInf]
  exact forall_congr' fun w => (AdelicMatching.ev'_mem w (inG s)).symm

theorem placeStructure_inert_place {w₁ : Pl E} {Q : Subgroup (LocalisedAlgebra 𝔅 w₁)ˣ} (h₁ : cP w₁ ≠ w₁) {v : V E} (hv : ¬ Split v) :
    IsLocalProductDecomposition (UnitaryLevelGroup Z w₁ Q) (UnitaryLift.OddUnitaryIntegralPoints n v) (iG Z hv) (pG Z hv) where
  pi s := inG_injective (prI_iH_eq_self Z hv _)
  comm s c hc := Subtype.ext (ext_at Z hv
    (by
      have : Z.prI hv c.1 = 1 := congrArg inG hc
      simp [this])
    fun u hu => by simp [coe_iG_eq_iH_inG, prW_iH_eq_one Z hv _ hu])
  iJ s hs := (mem_unitaryLevelGroup Z).2 ⟨by rw [coe_iG_eq_iH_inG, prW_iH_eq_one Z hv _ (spl_not hv h₁)]; exact one_mem _, fun u _ => by
    by_cases e : u ∈ v.1
    · refine (AdelicMatching.K_iff Z hv e _).2 ?_
      rw [coe_iG_eq_iH_inG, prI_iH_eq_self]
      exact (mem_KG_iff_inG_mem_KH hv s).1 hs
    · rw [coe_iG_eq_iH_inG, prW_iH_eq_one Z hv _ e]; exact one_mem _⟩
  pJ g hg := (mem_KG_iff_inG_mem_KH hv _).2 <| (inG_pG_eq_prI Z hv g).symm ▸ (AdelicMatching.K_iff Z hv (chosenPlaceAbove₂ v).2 g.1).1
    (((mem_unitaryLevelGroup Z).1 hg).2 _ fun e => h₁ (conjPlace_eq_of_inert hv (e ▸ (chosenPlaceAbove₂ v).2)))

end fr

section cnt
variable {k : CharactersWithLocalConditions.Fld} [NumberField k] [IsCMField k] {n : ℕ} {𝔅 : Type} [Ring 𝔅] [Algebra k 𝔅] [StarRing 𝔅]
  [StarModule k 𝔅] [FiniteDimensional k 𝔅]

theorem isotypic_vectors_dim_of_spherical (A : Arc (E := k) 𝔅 (2 * n + 1)) (Z : Fr k n 𝔅) (nS : ∀ w, w ∉ Z.SB)
    (hU : UnitaryLift.Unr k) (hn : 1 ≤ n) (M : Rp (FiniteAdelicUnitaryGroup₃ k 𝔅)) (hM : IsSmoothAdmissibleUnitarisable M) (N : Submodule ℂ M.Y) (hN : IsIrreducibleSubrepresentation M N)
    (σ : ∀ w : Pl k, Rp (GLv (Fin (2 * n + 1)) w))
    (good : ∀ w, cP w ≠ w → (σ w).Good)
    (hσ : ∀ w, cP w ≠ w → IsSplitLocalComponent₂ M N w (Z.pull (nS w) (σ w))) (hS : IsSphericalAtNonsplitPlaces Z M N)
    (cgl : ∀ w, Continuous (Z.gl (nS w)))
    (w₁ : Pl k) (hw₁ : cP w₁ ≠ w₁) (m : ℕ) (θ : GLv (Fin (2 * n + 1)) w₁ → ℂ)
    (T : Set M.Y) (hTN : ∀ y ∈ T, y ∈ N)
    (hT : ∀ y ∈ T, ∀ u : FiniteAdelicUnitaryGroup₃ k 𝔅, (∀ w, w ≠ w₁ → w ≠ cP w₁ → prW w u.1 ∈ Z.K w) →
      Z.gl (nS w₁) (prW w₁ u.1) ∈ UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w₁ (2 * n + 1) m →
        M.π u y = θ (Z.gl (nS w₁) (prW w₁ u.1)) • y) :
    FiniteDimensional ℂ (Submodule.span ℂ T) ∧
      Module.finrank ℂ (Submodule.span ℂ T) ≤ ArtinGalois.UnitaryFormCount.mlt m θ (σ w₁) := by
  obtain ⟨lG, lI⟩ := (UnitaryBaseChange.loc UnitaryBaseChange.soft k n 𝔅 A Z hU hn).1 M N hM hN
  let R : Rp (FiniteAdelicUnitaryGroup₃ k 𝔅) := GenEigenspaceDimension.subrepOfInvariant M N hN.2.1
  have irr : IsIrreducibleSubrepresentation R ⊤ := GenEigenspaceDimension.irr_top hN
  have hR : SymplecticTransfer.Irred R.π := ArtinGaloisProofs.UnitaryFormDimension.irred_of irr
  have triv0 : Submodule.span ℂ T = ⊥ → FiniteDimensional ℂ (Submodule.span ℂ T) ∧
      Module.finrank ℂ (Submodule.span ℂ T) ≤ ArtinGalois.UnitaryFormCount.mlt m θ (σ w₁) := fun e => by
    rw [e]; exact ⟨inferInstance, by simp⟩
  have admP : ∀ w (hw : cP w ≠ w), SymplecticTransfer.Admis (Z.pull (nS w) (σ w)).π := fun w hw =>
    GenEigenspaceDimension.adm_of (lG w hw) (hσ w hw) (hσ w hw).1
  let E₁ : Submodule ℂ (σ w₁).Y :=
    Submodule.span ℂ {y | ∀ g ∈ UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w₁ (2 * n + 1) m, (σ w₁).π g y = θ g • y}
  have hmlt : ArtinGalois.UnitaryFormCount.mlt m θ (σ w₁) = Module.finrank ℂ E₁ := rfl
  let gl₁ := Z.gl (nS w₁)
  let K₁ : Set (LocalisedAlgebra 𝔅 w₁)ˣ := {x | gl₁ x ∈ UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w₁ (2 * n + 1) m}
  let ρ₁ : Rp (LocalisedAlgebra 𝔅 w₁)ˣ := Z.pull (nS w₁) (σ w₁)
  let D₁ : Submodule ℂ ρ₁.Y := Submodule.span ℂ {y | ∀ x ∈ K₁, ρ₁.π x y = θ (gl₁ x) • y}
  have hDE : D₁ = E₁ := by
    show Submodule.span ℂ _ = Submodule.span ℂ _
    congr 1
    ext y
    refine ⟨fun h g hg => ?_, fun h x hx => h _ hx⟩
    have e : gl₁ (psU Z (nS w₁) g) = g := gl_psU_eq_self Z (nS w₁) g
    have h' := h (psU Z (nS w₁) g) (show gl₁ _ ∈ _ by rw [e]; exact hg)
    rw [← e]
    exact h'
  have sch₁ : IsSchurIrreducible ρ₁ := GenEigenspaceDimension.schur_of_admissible_irreducible (admP w₁ hw₁) (hσ w₁ hw₁).2.1
  obtain ⟨j₁, j₁0, j₁N, j₁h⟩ := (hσ w₁ hw₁).2.2
  have hj₁ : LinearMap.codRestrict N j₁ j₁N ∈ IntertwinersAlong ρ₁ R (iS Z hw₁) := GenEigenspaceDimension.codRestrict_mem_hom_subrep hN.2.1 j₁N fun a y => by
    have h := j₁h (iS Z hw₁ a) (fun u a1 a2 => prW_iS_of_ne Z hw₁ a a1 a2) y
    rwa [prW_iS] at h
  by_cases hD0 : D₁ = ⊥
  · refine triv0 (Submodule.span_eq_bot.2 fun y hy => ?_)
    obtain ⟨Λ, Lf⟩ := lift (M := R) (i := iS Z hw₁) sch₁
    have top : up R (iS Z hw₁) (⊤ : Submodule ℂ ρ₁.Y) = ⊤ := by
      obtain ⟨Q, hQo, hQle⟩ : ∃ Q : Subgroup (LocalisedAlgebra 𝔅 w₁)ˣ, IsOpen (Q : Set (LocalisedAlgebra 𝔅 w₁)ˣ) ∧ Q ≤ Z.K w₁ :=
        ⟨_, Z.K_open w₁, le_rfl⟩
      exact top_le_iff.1 (le_up (placeStructure_level_place Z hQle hw₁) irr hj₁ (GenEigenspaceDimension.codRestrict_ne_zero j₁N j₁0) fun _ => trivial)
    have h : (⟨y, hTN y hy⟩ : R.Y) ∈ up R (iS Z hw₁) D₁ :=
      ArtinGaloisProofs.UnitaryFormDimension.iso_up Lf K₁ (fun x => θ (gl₁ x)) (y := (⟨y, hTN y hy⟩ : R.Y)) (by rw [top]; trivial)
        fun x hx => Subtype.ext (by
          have h := hT y hy (iS Z hw₁ x) (fun w a b => by rw [prW_iS_of_ne Z hw₁ x a b]; exact one_mem _)
            (by rw [prW_iS]; exact hx)
          rw [prW_iS] at h
          exact h)
    rw [hD0] at h
    have h0 := (up_le (X := ⊥) fun _ _ u hu => by simp [(Submodule.mem_bot ℂ).1 hu]) h
    exact congrArg Subtype.val ((Submodule.mem_bot ℂ).1 h0)
  obtain ⟨y₀, hy₀, y0⟩ := (Submodule.ne_bot_iff _).1 hD0
  have setD : ∀ y ∈ D₁, ∀ x ∈ K₁, ρ₁.π x y = θ (gl₁ x) • y := fun y hy => by
    refine Submodule.span_induction (p := fun y _ => ∀ x ∈ K₁, ρ₁.π x y = θ (gl₁ x) • y) (fun x hx => hx)
      (fun g _ => by simp) (fun a b _ _ ha hb g hg => by rw [map_add, ha g hg, hb g hg, smul_add])
      (fun c a _ ha g hg => by rw [map_smul, ha g hg, smul_comm]) hy
  let Q : Subgroup (LocalisedAlgebra 𝔅 w₁)ˣ := Z.K w₁ ⊓ (UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w₁ (2 * n + 1) m).comap gl₁ ⊓ ArtinGaloisProofs.UnitaryFormDimension.vectorStabilizer₃ ρ₁ y₀
  have leQ : Q ≤ Z.K w₁ := fun x hx => hx.1.1
  have oQ : IsOpen (Q : Set (LocalisedAlgebra 𝔅 w₁)ˣ) :=
    ((Z.K_open w₁).inter (((UnitaryTraceFormula.os0 k w₁ (2 * n + 1)).2.2.2.2.2.1 m).1.preimage (cgl w₁))).inter
      ((hσ w₁ hw₁).1 y₀)
  have θ1 : ∀ x ∈ Q, θ (gl₁ x) = 1 := fun x hx => by
    have h := setD y₀ hy₀ x hx.1.2
    rw [show ρ₁.π x y₀ = y₀ from hx.2] at h
    by_contra hne
    have : (θ (gl₁ x) - 1) • y₀ = 0 := by rw [sub_smul, ← h, one_smul, sub_self]
    exact y0 ((smul_eq_zero.1 this).resolve_left (sub_ne_zero.2 hne))
  let J : Subgroup (FiniteAdelicUnitaryGroup₃ k 𝔅) := UnitaryLevelGroup Z w₁ Q
  have fdM : FiniteDimensional ℂ (fx M J) := GenEigenspaceDimension.fd_of hM.2.1 (unitaryLevelGroup_open Z oQ leQ)
  have fdR : FiniteDimensional ℂ (fx R J) := GenEigenspaceDimension.fd_sub hN.2.1
  have hDJ : D₁ ≤ fx ρ₁ Q := fun y hy => mem_fx_iff₂.2 fun x hx => by
    rw [setD y hy x hx.1.2, θ1 x hx, one_smul]
  let L₁ : LocalComponentDatum R J :=
    { Γ := (LocalisedAlgebra 𝔅 w₁)ˣ, σ := ρ₁, i := iS Z hw₁, p := (prW w₁).comp (UnitarySubgroupOfUnits _).subtype, Jv := Q,
      placeCondition₂ := placeStructure_level_place Z leQ hw₁, sch := sch₁, fd := GenEigenspaceDimension.fd_of (admP w₁ hw₁) oQ,
      j := LinearMap.codRestrict N j₁ j₁N, hj := hj₁, j0 := GenEigenspaceDimension.codRestrict_ne_zero j₁N j₁0 }
  let V : Submodule ℂ R.Y := fx R J ⊓ up R (iS Z hw₁) D₁
  have inV : ∀ y (hy : y ∈ T), (⟨y, hTN y hy⟩ : R.Y) ∈ V := fun y hy => by
    refine ⟨mem_fx_iff₂.2 fun u hu => Subtype.ext ?_, ?_⟩
    · have hu' := (mem_unitaryLevelGroup Z).1 hu
      have h := hT y hy u (fun w a _ => hu'.2 w a) hu'.1.1.2
      rw [θ1 _ hu'.1, one_smul] at h
      exact h
    · obtain ⟨Λ, Lf⟩ := lift (M := R) (i := iS Z hw₁) sch₁
      exact ArtinGaloisProofs.UnitaryFormDimension.iso_up Lf K₁ (fun x => θ (gl₁ x)) (y := (⟨y, hTN y hy⟩ : R.Y))
        (by rw [show up R (iS Z hw₁) (⊤ : Submodule ℂ ρ₁.Y) = ⊤ from L₁.top irr]; trivial)
        fun x hx => Subtype.ext (by
          have h := hT y hy (iS Z hw₁ x) (fun w a b => by rw [prW_iS_of_ne Z hw₁ x a b]; exact one_mem _)
            (by rw [prW_iS]; exact hx)
          rw [prW_iS] at h
          exact h)
  by_cases ne : fx R J = ⊥
  · refine triv0 (Submodule.span_eq_bot.2 fun y hy => ?_)
    have := (inV y hy).1
    rw [ne] at this
    exact congrArg Subtype.val ((Submodule.mem_bot ℂ).1 this)
  have exL : ∀ w : Pl k, ArtinGaloisProofs.UnitaryFormDimension.rep w₁ w = w → ∃ L : LocalComponentDatum R J,
      (∀ g u, prW u (L.e g).1 = if ArtinGaloisProofs.UnitaryFormDimension.Cov w u then prW u g.1 else 1) ∧
      (∀ g c, prW w c.1 = 1 → Commute (L.e g) c) ∧
      (w ≠ w₁ → fx L.σ L.Jv ≠ ⊥ → Module.finrank ℂ (fx L.σ L.Jv) = 1) ∧ (w = w₁ → L = L₁) := fun w hrep => by
    by_cases e₁ : w = w₁
    · subst e₁
      refine ⟨L₁, fun g u => ?_, fun g c hc => (placeStructure_level_place Z leQ hw₁).comm _ _ hc, fun h => (h rfl).elim, fun _ => rfl⟩
      refine (iS_sup Z hw₁ g u).trans (if_congr Iff.rfl rfl rfl)
    by_cases hw : cP w = w
    · have hv : ¬ Split (orb w) := orb_inert hw
      obtain ⟨τ, hτ, fix⟩ := hS (orb w) hv
      obtain ⟨sm, ir, j, j0, jN, jh⟩ := hτ
      have hτ' : IsInertLocalComponent Z M N hv τ := ⟨sm, ir, j, j0, jN, jh⟩
      have ad := GenEigenspaceDimension.adm_of (lI (orb w) hv) hτ' sm
      let L : LocalComponentDatum R J :=
        { Γ := LocalOddUnitary n (orb w), σ := τ, i := iG Z hv, p := pG Z hv, Jv := UnitaryLift.OddUnitaryIntegralPoints n (orb w),
          placeCondition₂ := placeStructure_inert_place Z hw₁ hv, sch := GenEigenspaceDimension.schur_of_admissible_irreducible ad ir, fd := GenEigenspaceDimension.fd_of ad UnitaryLift.isOpen_oddIntegralSubgroup,
          j := LinearMap.codRestrict N j jN,
          hj := GenEigenspaceDimension.codRestrict_mem_hom_subrep hN.2.1 jN fun a y =>
            jh (iG Z hv a) a (fun u hu => by rw [coe_iG_eq_iH_inG, prW_iH_eq_one Z hv _ hu]) (by rw [coe_iG_eq_iH_inG, prI_iH_eq_self]) y,
          j0 := GenEigenspaceDimension.codRestrict_ne_zero jN j0 }
      refine ⟨L, fun g u => ?_, fun g c hc => ?_, fun _ _ => ((UnitaryBaseChange.kg k n (orb w) hU hv hn τ sm ir ad).1 fix).1,
        fun e => (e₁ e).elim⟩
      · refine (prW_iG_pG_eq_ite Z hv g u).trans (if_congr ?_ rfl rfl)
        refine ⟨fun h => Or.inl (inert_eq hv h (mem_orb w)), fun h => ?_⟩
        rcases h with rfl | rfl
        · exact mem_orb _
        · show cP w ∈ _; rw [hw]; exact mem_orb _
      · refine (placeStructure_inert_place Z (Q := Q) hw₁ hv).comm _ _ (inG_injective ?_)
        rw [inG_pG_eq_prI, map_one, ← map_one (Z.prI hv)]
        exact pr_eq_of_prW_eq Z _ fun u hu => by rw [inert_eq hv hu (mem_orb w), hc, map_one]
    · have n2 : w ≠ cP w₁ := fun e => e₁ (by
        rw [← hrep, e]
        exact (ArtinGaloisProofs.UnitaryFormDimension.rep_c w₁ w₁).trans (ArtinGaloisProofs.UnitaryFormDimension.rep_w₁ w₁))
      obtain ⟨sm, ir, j, j0, jN, jh⟩ := hσ w hw
      let L : LocalComponentDatum R J :=
        { Γ := (LocalisedAlgebra 𝔅 w)ˣ, σ := Z.pull (nS w) (σ w), i := iS Z hw, p := (prW w).comp (UnitarySubgroupOfUnits _).subtype, Jv := Z.K w,
          placeCondition₂ := placeStructure_split_place Z hw e₁ n2, sch := GenEigenspaceDimension.schur_of_admissible_irreducible (admP w hw) ir, fd := GenEigenspaceDimension.fd_of (admP w hw) (Z.K_open w),
          j := LinearMap.codRestrict N j jN,
          hj := GenEigenspaceDimension.codRestrict_mem_hom_subrep hN.2.1 jN fun a y => by
            have h := jh (iS Z hw a) (fun u a1 a2 => prW_iS_of_ne Z hw a a1 a2) y
            rwa [prW_iS] at h,
          j0 := GenEigenspaceDimension.codRestrict_ne_zero jN j0 }
      refine ⟨L, fun g u => (iS_sup Z hw g u).trans (if_congr Iff.rfl rfl rfl),
        fun g c hc => (placeStructure_split_place Z (Q := Q) hw e₁ n2).comm _ _ hc, fun _ h0 => ?_, fun e => (e₁ e).elim⟩
      have e : fx L.σ L.Jv = fx (σ w) (SymplecticTransfer.IntegralGLSubgroup w (Fin (2 * n + 1))) := by
        show fx (Z.pull (nS w) (σ w)) (Z.K w) = _
        ext y
        refine ⟨fun h => mem_fx_iff₂.2 fun u hu => ?_, fun h => mem_fx_iff₂.2 fun x hx => mem_fx_iff₂.1 h _ ((Z.K_spl w (nS w) x).1 hx)⟩
        have hk : psU Z (nS w) u ∈ Z.K w := (Z.K_spl w (nS w) _).2 (by rw [show Units.map _ (psU Z (nS w) u) = u from gl_psU_eq_self Z (nS w) u]; exact hu)
        have h' := mem_fx_iff₂.1 h _ hk
        show (σ w).π u y = y
        rw [← gl_psU_eq_self Z (nS w) u]
        exact h'
      have fd := L.fd
      have le := UnitaryBaseChange.UQ.sph_le_one (σ w) (good w hw)
      rw [← e] at le
      have pos : 0 < Module.finrank ℂ (fx L.σ L.Jv) := Nat.pos_of_ne_zero fun h => h0 (Submodule.finrank_eq_zero.1 h)
      exact le_antisymm le pos
  choose L Lsup Lcom Lone Lw₁ using fun p : {w : Pl k // ArtinGaloisProofs.UnitaryFormDimension.rep w₁ w = w} => exL p.1 p.2
  let p₁ : {w : Pl k // ArtinGaloisProofs.UnitaryFormDimension.rep w₁ w = w} := ⟨w₁, ArtinGaloisProofs.UnitaryFormDimension.rep_w₁ w₁⟩
  let cl : Pl k → {w : Pl k // ArtinGaloisProofs.UnitaryFormDimension.rep w₁ w = w} := fun u =>
    ⟨ArtinGaloisProofs.UnitaryFormDimension.rep w₁ u, ArtinGaloisProofs.UnitaryFormDimension.rep_rep w₁ u⟩
  have cov : ∀ p u, ArtinGaloisProofs.UnitaryFormDimension.Cov (p : {w : Pl k // ArtinGaloisProofs.UnitaryFormDimension.rep w₁ w = w}).1 u ↔ p = cl u := fun p u =>
    ⟨fun h => Subtype.ext (ArtinGaloisProofs.UnitaryFormDimension.rep_eq w₁ p.2 h), fun h => h ▸ ArtinGaloisProofs.UnitaryFormDimension.rep_cov w₁ u⟩
  have sup : ∀ p g u, prW u ((L p).e g).1 = if p = cl u then prW u g.1 else 1 := fun p g u =>
    (Lsup p g u).trans (if_congr (cov p u) rfl rfl)
  have ec : ∀ p q, p ≠ q → ∀ g g', Commute ((L p).e g) ((L q).e g') := fun p q pq g g' => by
    refine Lcom p g _ ?_
    rw [sup q g' p.1, if_neg]
    exact fun e => pq ((e.trans (Subtype.ext p.2)).symm)
  have prod : ∀ (l : List {w : Pl k // ArtinGaloisProofs.UnitaryFormDimension.rep w₁ w = w}), l.Nodup → ∀ g u,
      prW u ((l.map fun p => (L p).e g).prod).1 = if cl u ∈ l then prW u g.1 else 1 := by
    intro l nd g u
    induction l with
    | nil => simp
    | cons p l ih =>
      obtain ⟨hp, nd'⟩ := List.nodup_cons.1 nd
      rw [List.map_cons, List.prod_cons, Subgroup.coe_mul, map_mul, ih nd', sup]
      by_cases h : p = cl u
      · subst h
        rw [if_pos rfl, if_neg hp, mul_one, if_pos List.mem_cons_self]
      · rw [if_neg h, one_mul]
        exact if_congr (by simp [Ne.symm h]) rfl rfl
  have dec : ∀ g, ∃ S : Finset {w : Pl k // ArtinGaloisProofs.UnitaryFormDimension.rep w₁ w = w}, ∀ l : List _, l.Nodup → (∀ p ∈ S, p ∈ l) →
      ∃ j ∈ J, g = (l.map fun p => (L p).e g).prod * j := fun g => by
    have fin : {u : Pl k | prW u g.1 ∉ Z.K u}.Finite := Filter.eventually_cofinite.1 (Z.ae g.1)
    refine ⟨insert p₁ (fin.toFinset.image cl), fun l nd hl => ?_⟩
    refine ⟨((l.map fun p => (L p).e g).prod)⁻¹ * g, (mem_unitaryLevelGroup Z).2 ?_, (mul_inv_cancel_left _ _).symm⟩
    have comp : ∀ u, prW u (((l.map fun p => (L p).e g).prod)⁻¹ * g).1 = if cl u ∈ l then 1 else prW u g.1 := fun u => by
      rw [Subgroup.coe_mul, Subgroup.coe_inv, map_mul, map_inv, prod l nd g u]
      split_ifs <;> simp
    refine ⟨?_, fun u hu => ?_⟩
    · rw [comp, if_pos]
      · exact one_mem _
      · rw [show cl w₁ = p₁ from Subtype.ext (ArtinGaloisProofs.UnitaryFormDimension.rep_w₁ w₁)]
        exact hl _ (Finset.mem_insert_self _ _)
    · rw [comp]
      split_ifs with h
      · exact one_mem _
      · by_contra hK
        exact h (hl _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem cl (fin.mem_toFinset.2 hK))))
  let D : ∀ p, Submodule ℂ (L p).σ.Y := fun p =>
    if h : p = p₁ then ArtinGaloisProofs.UnitaryFormDimension.castSubspace (Lw₁ p (congrArg Subtype.val h)) D₁ else ⊥
  have eD : D p₁ = ArtinGaloisProofs.UnitaryFormDimension.castSubspace (Lw₁ p₁ rfl) D₁ := by simp [D]
  obtain ⟨c1, c2, c3⟩ := ArtinGaloisProofs.UnitaryFormDimension.cast_D (Lw₁ p₁ rfl) D₁
  have cnt := ArtinGaloisProofs.UnitaryFormDimension.count L ec hR irr dec ne [p₁] (List.nodup_singleton _) D
    (fun p hp => by
      obtain rfl := List.mem_singleton.1 hp
      rw [eD]; exact c2 hDJ)
    (fun p hp => Lone p fun e => hp (List.mem_singleton.2 (Subtype.ext e))) V
    fun y => by
      simp only [List.mem_singleton, forall_eq]
      rw [eD, c3]
      exact Submodule.mem_inf
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one] at cnt
  rw [eD, c1, hDE, ← hmlt] at cnt
  have fV : FiniteDimensional ℂ V := Submodule.finiteDimensional_of_le (inf_le_left : V ≤ fx R J)
  have le : Submodule.span ℂ T ≤ V.map N.subtype := Submodule.span_le.2 fun y hy => ⟨_, inV y hy, rfl⟩
  refine ⟨Submodule.finiteDimensional_of_le le, (Submodule.finrank_mono le).trans ?_⟩
  rw [(Submodule.equivMapOfInjective N.subtype N.injective_subtype V).finrank_eq.symm, cnt]

end cnt
end ArtinAllFieldsProofs.ConstituentLevelDimension
