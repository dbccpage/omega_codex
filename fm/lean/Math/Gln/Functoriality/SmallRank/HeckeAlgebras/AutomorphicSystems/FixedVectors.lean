import Gln.Functoriality.SmallRank.HeckeAlgebras.AutomorphicSystems.IrreducibleReductionStatement
import Gln.Functoriality.SmallRank.HeckeAlgebras.AutomorphicSystems.SemilinearJointEigenvector
import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitaryGroups.AbstractDatum
import Gln.Functoriality.SmallRank.GaloisRepresentations.LiftingRings.TypeEquationsFromCongruences
import Gln.Functoriality.SmallRank.GaloisRepresentations.Patching.PowerSeriesQuotients
import Gln.Functoriality.SmallRank.GaloisRepresentations.LiftingRings.ReductionFieldOfDefinition
import Gln.Functoriality.SmallRank.GaloisRepresentations.AttachedRepresentations.Frobenius
import Gln.Functoriality.SmallRank.GaloisRepresentations.PolarisedDeformations.UniversalLiftingRing
section

open scoped Matrix Classical NumberField
open IsDedekindDomain IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing
open AutomorphicRepresentationsGL (Cusp)
set_option linter.unusedSectionVars false

namespace TameTaylorWilesSystems
namespace HeckeEigensystems
variable {l a : ℕ} [Fact l.Prime] {K : Fld} [NumberField K] {T₀ : Finset (Ideal Zb)} {ι : Ql l ≃+* ℂ}
  {π' : Cusp K (Fin a)}

theorem act_tr (𝒢 : DefiniteUnitaryGroupDatum l a K T₀) (𝒟 : UnitaryFormsDatum 𝒢 ι 0 π') (w : Pl K) (h : Gv w a) :
    𝒢.D.act 𝒟.ξ w h = 𝒢.D.tr w (Ql l) (Fin 𝒢.n × Fin 𝒟.d) h := by
  ext f x i
  have e := (𝒟.zero rfl).2
  simp [Fac.act, sh, Fac.tr, e]

theorem loc_tr (𝒢 : DefiniteUnitaryGroupDatum l a K T₀) (𝒟 : UnitaryFormsDatum 𝒢 ι 0 π') (x : 𝒟.X) {w : Pl K} (hw : Gd (PolarisedDeformation.kp K) T₀ w) :
    𝒟.V x ≤ Submodule.span (Ql l)
      {f | ∃ φ : ((𝒟.π x).loc w).Y →ₛₗ[ι.symm.toRingHom] (𝒢.Γ → Fin 𝒢.n × Fin 𝒟.d → Ql l), (∀ y, φ y ∈ 𝒟.V x) ∧
        (∀ h y, φ (((𝒟.π x).loc w).π h y) = 𝒢.D.tr w (Ql l) (Fin 𝒢.n × Fin 𝒟.d) h (φ y)) ∧ ∃ y, f = φ y} := by
  have := 𝒟.loc x w hw
  simpa only [act_tr] using this

section core
variable {F L : Fld} [NumberField L] {T : Finset (Ideal Zb)} {Γ : Type} [Group Γ] {U : Subgroup Γ}
  (D : Fac F L T a Γ U) {n : Type} [Fintype n] [DecidableEq n]

theorem i_mem {Qb : Finset (Pl L)} {Jb : ∀ w : Pl L, Subgroup (Gv w a)} {ηb : ∀ w : Pl L, Gv w a → Ql l}
    (hA : IsAdmissibleOpenLevel F T Qb Jb ηb) {w : Pl L} (hw : Gd F T w) (hap : ∀ w' ∈ Qb, w' ≠ w → Apart F w w')
    {h : Gv w a} (hh : h ∈ Kx w a) (hJ : w ∈ Qb → h ∈ Jb w) : D.i w h ∈ D.levelAtPlaces Qb Jb := by
  refine (S1.mem_levelAtPlaces_iff D Qb Jb).2 ⟨D.iU w hw h hh, fun w' hw' => ?_⟩
  by_cases e : w' = w
  · subst e; rw [D.pi w' hw]; exact hJ hw'
  · rw [D.po w w' hw (hA.1 w' hw').1 (hap w' hw' e) h]; exact one_mem _

theorem fix_core {Δ : Subgroup Γ} {σ : Γ → Matrix n n (Ql l)} (h1 : σ 1 = 1)
    (hinv : ∀ w, Gd F T w → ∀ g h, σ (g * D.i w h) = σ g) {Qb : Finset (Pl L)}
    {Jb : ∀ w : Pl L, Subgroup (Gv w a)} {ηb : ∀ w : Pl L, Gv w a → Ql l} (hA : IsAdmissibleOpenLevel F T Qb Jb ηb)
    {w : Pl L} (hw : Gd F T w) (hap : ∀ w' ∈ Qb, w' ≠ w → Apart F w w') {f : Γ → n → Ql l}
    (hf : f ∈ D.CharacterIsotypicForms Δ σ Qb Jb ηb) {h : Gv w a} (hh : h ∈ Kx w a) (hJ : w ∈ Qb → h ∈ Jb w) (x : Γ) :
    (∏ w' ∈ Qb, ηb w' (D.p w' (D.i w h)⁻¹)) • f (x * D.i w h) = f x := by
  have := hf.2 (D.i w h) (i_mem D hA hw hap hh hJ) x
  have e : σ (D.i w h) = 1 := by
    have := hinv w hw 1 h
    rwa [one_mul, h1] at this
  simpa [e, Matrix.smul_mulVec] using this

theorem fix_out {Δ : Subgroup Γ} {σ : Γ → Matrix n n (Ql l)} (h1 : σ 1 = 1)
    (hinv : ∀ w, Gd F T w → ∀ g h, σ (g * D.i w h) = σ g) {Qb : Finset (Pl L)}
    {Jb : ∀ w : Pl L, Subgroup (Gv w a)} {ηb : ∀ w : Pl L, Gv w a → Ql l} (hA : IsAdmissibleOpenLevel F T Qb Jb ηb)
    {w : Pl L} (hw : Gd F T w) (hwQ : w ∉ Qb) (hap : ∀ w' ∈ Qb, Apart F w w') {f : Γ → n → Ql l}
    (hf : f ∈ D.CharacterIsotypicForms Δ σ Qb Jb ηb) : f ∈ Iso (D.tr w (Ql l) n) (Kx w a) 1 := by
  refine S1.mem_Iso.2 fun h hh => ?_
  funext x
  have := fix_core D h1 hinv hA hw (fun w' hw' _ => hap w' hw') hf hh (fun e => absurd e hwQ) x
  have e : ∏ w' ∈ Qb, ηb w' (D.p w' (D.i w h)⁻¹) = 1 := Finset.prod_eq_one fun w' hw' => by
    rw [← map_inv, D.po w w' hw (hA.1 w' hw').1 (hap w' hw') h⁻¹]
    exact (hA.1 w' hw').2.2.1
  rw [e, one_smul] at this
  simpa [Fac.tr] using this

theorem fix_in {Δ : Subgroup Γ} {σ : Γ → Matrix n n (Ql l)} (h1 : σ 1 = 1)
    (hinv : ∀ w, Gd F T w → ∀ g h, σ (g * D.i w h) = σ g) {Qb : Finset (Pl L)}
    {Jb : ∀ w : Pl L, Subgroup (Gv w a)} {ηb : ∀ w : Pl L, Gv w a → Ql l} (hA : IsAdmissibleOpenLevel F T Qb Jb ηb)
    {w : Pl L} (hwQ : w ∈ Qb) {f : Γ → n → Ql l}
    (hf : f ∈ D.CharacterIsotypicForms Δ σ Qb Jb ηb) : f ∈ Iso (D.tr w (Ql l) n) (Jb w) (ηb w) := by
  have hw := (hA.1 w hwQ).1
  have hap : ∀ w' ∈ Qb, w' ≠ w → Apart F w w' := fun w' hw' e => hA.2 w hwQ w' hw' (Ne.symm e)
  obtain ⟨-, hle, e1, hm, -⟩ := hA.1 w hwQ
  refine S1.mem_Iso.2 fun h hh => ?_
  funext x
  have := fix_core D h1 hinv hA hw hap hf (hle hh) (fun _ => hh) x
  have e : ∏ w' ∈ Qb, ηb w' (D.p w' (D.i w h)⁻¹) = ηb w h⁻¹ := by
    rw [Finset.prod_eq_single_of_mem w hwQ fun w' hw' ne => ?_]
    · rw [← map_inv, D.pi w hw]
    · rw [← map_inv, D.po w w' hw (hA.1 w' hw').1 (hap w' hw' ne) h⁻¹]
      exact (hA.1 w' hw').2.2.1
  rw [e] at this
  have e2 : ηb w h * ηb w h⁻¹ = 1 := by
    rw [← hm h hh h⁻¹ (inv_mem hh), mul_inv_cancel, e1]
  have e3 : f (x * D.i w h) = ηb w h • f x := by
    rw [← this, smul_smul, e2, one_smul]
  simpa [Fac.tr] using e3
end core

end HeckeEigensystems
end TameTaylorWilesSystems
end
section

open scoped Matrix Classical NumberField
open IsDedekindDomain IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing
open AutomorphicRepresentationsGL (Cusp)
set_option linter.unusedSectionVars false

namespace TameTaylorWilesSystems
namespace HeckeEigensystems
variable {l a : ℕ} [Fact l.Prime] {K : Fld} [NumberField K] {T₀ T : Finset (Ideal Zb)} {ι : Ql l ≃+* ℂ}
  {π' : Cusp K (Fin a)}

theorem sph_of_vec (hG : BaseChangeAndInduction.Glob) (ha : 0 < a) (π : Cusp K (Fin a)) (w : Pl K)
    {M : Type} [AddCommGroup M] [Module (Ql l) M] (τ : Representation (Ql l) (Gv w a) M)
    (W : Submodule (Ql l) M)
    (hW : W ≤ Submodule.span (Ql l) {f | ∃ φ : (π.loc w).Y →ₛₗ[ι.symm.toRingHom] M, (∀ y, φ y ∈ W) ∧
      (∀ h y, φ ((π.loc w).π h y) = τ h (φ y)) ∧ ∃ y, f = φ y})
    {f : M} (hf : f ∈ W) (hfI : f ∈ Iso τ (Kx w a) 1) (hf0 : f ≠ 0) : (π.loc w).Sph := by
  have hgood := (hG K a π w ha).1
  have h1 : (fun g : Gv w a => ι ((1 : Gv w a → Ql l) g)) = 1 := by funext; simp
  obtain ⟨n, φ0, y0, -, hy0, hs0⟩ := S1.loc_vec ι (π.loc w) hgood τ (Kx w a) le_rfl S1.principalCongruenceSubgroup_le_maximalCompact 1 rfl
      (fun _ _ _ _ => (mul_one 1).symm) (fun _ _ => rfl) W hW hf hfI
  obtain ⟨i0, hi0⟩ : ∃ i, y0 i ≠ 0 := by
    by_contra hc; push Not at hc
    exact hf0 (by rw [hs0]; exact Finset.sum_eq_zero fun i _ => by rw [hc i]; exact map_zero _)
  have hy : y0 i0 ∈ Iso (π.loc w).π (Kx w a) 1 := h1 ▸ hy0 i0
  exact ⟨y0 i0, hi0, fun k hk => by
    have := S1.mem_Iso.1 hy k (S1.integralGL_le_Kx hk); simpa using this⟩

section ad
variable (𝒢 : DefiniteUnitaryGroupDatum l a K T₀) (𝒟 : UnitaryFormsDatum 𝒢 ι 0 π') (Q : Finset (Pl K)) (J : ∀ w : Pl K, Subgroup (Gv w a))
  {E : Cf l} (D' : Fac (PolarisedDeformation.kp K) K T a 𝒢.Γ (𝒢.D.levelAtPlaces Q J))

structure AutomorphicSystemOfCharacter (η : ∀ w : Pl K, Gv w a → OE E) : Type 1 where
  τ : 𝒢.Γ → Matrix (Fin 𝒢.n × Fin 𝒟.d) (Fin 𝒢.n × Fin 𝒟.d) (OE E)
  𝒜 : Aut D' 𝒢.Δ E τ
  e : 𝒜.X ≃ 𝒟.X
  hτ : ∀ g i j, (τ g i j : Ql l) = (∏ w ∈ Q, (η w (𝒢.D.p w g⁻¹) : Ql l)) * 𝒢.τ 𝒟.ξ g i j
  hV : ∀ x, 𝒜.V x = 𝒟.V (e x)
  hA : ∀ x, PolarisedDeformation.IsAttachedIntegerExponent (𝒟.π (e x)) ι (PolarisedDeformation.hf a) (𝒜.r x)
  hS : ∀ x, AutomorphicRepresentationsGL.IsSemisimpleOn₂ (Gal K) (gen (𝒜.r x))
  hC : ∀ x, PolarisedDeformation.Cmp (𝒟.π (e x)) ι (𝒜.r x)

variable {𝒢 𝒟 Q J D'} {η : ∀ w : Pl K, Gv w a → OE E}

theorem τ_one : 𝒢.τ 𝒟.ξ 1 = 1 := by
  show Matrix.kroneckerMap (· * ·) (𝒢.ρ 1) (𝒟.ξ 1) = 1
  rw [𝒢.rep.1, map_one]
  exact Matrix.kroneckerMap_one_one _ zero_mul mul_zero (one_mul 1)

theorem τ_inv (w : Pl K) (hw : Gd (PolarisedDeformation.kp K) T₀ w) (g : 𝒢.Γ) (h : Gv w a) :
    𝒢.τ 𝒟.ξ (g * 𝒢.D.i w h) = 𝒢.τ 𝒟.ξ g := by
  have e := (𝒟.zero rfl).2
  simp [DefiniteUnitaryGroupDatum.τ, 𝒢.inv w hw, e]

theorem τ_map (A : AutomorphicSystemOfCharacter 𝒢 𝒟 Q J D' η) (g : 𝒢.Γ) : (A.τ g).map ((↑) : OE E → Ql l) =
    (∏ w ∈ Q, (η w (𝒢.D.p w g⁻¹) : Ql l)) • 𝒢.τ 𝒟.ξ g := by
  ext i j
  simp [A.hτ]

theorem occurs_iff_inf_forms_ne_bot (hT : S1.ExcludedPrimesHypothesis l (PolarisedDeformation.kp K) T₀ T Q) (hp : D'.p = 𝒢.D.p) (A : AutomorphicSystemOfCharacter 𝒢 𝒟 Q J D' η)
    {Q' : Finset (Pl K)} {b : Pl K → Fin a → ℕ} {χ : ∀ w : Pl K, Fin a → Fv w → Ql l}
    (hB : Adm (PolarisedDeformation.kp K) T Q' b χ) (x : A.𝒜.X) : A.𝒜.OccursAtLevel₂ Q' b χ x ↔
      𝒟.V (A.e x) ⊓ 𝒢.D.CharacterIsotypicForms 𝒢.Δ (𝒢.τ 𝒟.ξ) (Q ∪ Q') (S1.CombinedLevel Q J b)
        (S1.ec Q (fun w g => (η w g : Ql l)) b χ) ≠ ⊥ := by
  unfold Aut.OccursAtLevel₂
  rw [A.hV, S1.S_eq hT 𝒢.D D' hp J rfl (fun w g => (η w g : Ql l)) 𝒢.Δ (𝒢.τ 𝒟.ξ) _ (τ_map A) hB]

theorem occurs_empty_iff (hp : D'.p = 𝒢.D.p) (A : AutomorphicSystemOfCharacter 𝒢 𝒟 Q J D' η) (x : A.𝒜.X) : A.𝒜.OccursAtLevel₂ ∅ 0 1 x ↔
    𝒟.V (A.e x) ⊓ 𝒢.D.CharacterIsotypicForms 𝒢.Δ (𝒢.τ 𝒟.ξ) Q J (fun w g => (η w g : Ql l)) ≠ ⊥ := by
  unfold Aut.OccursAtLevel₂
  rw [A.hV]
  have : D'.S 𝒢.Δ (fun g => (A.τ g).map ((↑) : OE E → Ql l)) ∅ 0 1 =
      𝒢.D.CharacterIsotypicForms 𝒢.Δ (𝒢.τ 𝒟.ξ) Q J (fun w g => (η w g : Ql l)) := by
    unfold Fac.S Fac.CharacterIsotypicForms
    have hl : D'.lev ∅ (0 : Pl K → Fin a → ℕ) = 𝒢.D.levelAtPlaces Q J := by simp [Fac.lev]
    rw [hl]
    congr 1
    funext g
    simp only [Finset.prod_empty, one_smul]
    exact τ_map A g
  rw [this]

theorem spherical_of_occurs_of_apart₂ (hF : TameTaylorWilesSystems.T.FinIdx) (hG : BaseChangeAndInduction.Glob) (ha : 0 < a) (hT : S1.ExcludedPrimesHypothesis l (PolarisedDeformation.kp K) T₀ T Q)
    (hp : D'.p = 𝒢.D.p) (hQ : IsAdmissibleOpenLevel (PolarisedDeformation.kp K) T₀ Q J (fun w g => (η w g : Ql l)))
    (A : AutomorphicSystemOfCharacter 𝒢 𝒟 Q J D' η) {Q' : Finset (Pl K)} {b : Pl K → Fin a → ℕ}
    {χ : ∀ w : Pl K, Fin a → Fv w → Ql l} (hB : Adm (PolarisedDeformation.kp K) T Q' b χ) {x : A.𝒜.X}
    (hx : A.𝒜.OccursAtLevel₂ Q' b χ x) {P : Ideal Zb} (hP : P.IsMaximal) (hout : PolarisedDeformation.GreenbergWilesCohomology.Out (PolarisedDeformation.kp K) T₀ P)
    (hap : ∀ w ∈ Q ∪ Q', ∀ P', Ov w P' → ¬ Same (PolarisedDeformation.kp K) P P') : PolarisedDeformation.Sph (𝒟.π (A.e x)) P := by
  by_cases hs : PolarisedDeformation.Spl K P
  · obtain ⟨w, hw⟩ : ∃ w : Pl K, (PolarisedDeformation.pt K P hP).v = w := ⟨_, rfl⟩
    have hov : Ov w P := hw ▸ UnitaryFormTowers.liesOver_place₂ hP
    have same : ∀ P'', Ov w P'' → Same K P P'' := fun P'' h => UnitaryFormTowers.same_place_of_liesOver hov h
    have hgd : Gd (PolarisedDeformation.kp K) T₀ w := fun P'' h => by
      obtain ⟨g, hg, rfl⟩ := same P'' h
      exact ⟨S1.out_same hout (UnitaryFormTowers.same_mono (UnitaryFormTowers.subfield_le_self K) ⟨g, hg, rfl⟩), UnitaryFormTowers.spl_conj hs hg⟩
    have hwQ : w ∉ Q ∪ Q' := fun h => hap w h P hov (Same.refl _ _)
    have hap' : ∀ w' ∈ Q ∪ Q', Apart (PolarisedDeformation.kp K) w w' := fun w' hw' P1 P2 h1 h2 s =>
      hap w' hw' P2 h2 (UnitaryFormTowers.same_trans (UnitaryFormTowers.same_mono (UnitaryFormTowers.subfield_le_self K) (same P1 h1)) s)
    obtain ⟨f, hf, hf0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot ((occurs_iff_inf_forms_ne_bot hT hp A hB x).1 hx)
    have hfx := fix_out 𝒢.D (τ_one (𝒟 := 𝒟)) (fun w hw => τ_inv w hw) (S1.isAdmissibleOpenLevel_combinedLevel hF hT hQ hB) hgd hwQ hap'
      (Submodule.mem_inf.1 hf).2
    have := sph_of_vec hG ha (𝒟.π (A.e x)) w (𝒢.D.tr w (Ql l) (Fin 𝒢.n × Fin 𝒟.d)) (𝒟.V (A.e x))
      (loc_tr 𝒢 𝒟 (A.e x) hgd) (Submodule.mem_inf.1 hf).1 hfx hf0
    exact ⟨hP, by rw [hw]; exact this⟩
  · exact (𝒟.mem (A.e x)).inert P hP hs

theorem exists_far_supercuspidal_place (hLo : PolarisedDeformation.K.Lo) (ha : 0 < a) (hd : PolarisedDeformation.Fd K) (hu : π'.Unitary)
    (hT₀ : ∀ P ∈ T₀, P.IsMaximal ∧ PolarisedDeformation.Spl K P ∧ (l : Zb) ∉ P ∧ PolarisedDeformation.IsSupercuspidalAt₂ π' P)
    (hfar : ∃ P ∈ T₀, ∃ P' ∈ T₀, PolarisedDeformation.Far P P') {π : Cusp K (Fin a)} (hπ : HasPrescribedLocalTypes T₀ 0 π' π) {P : Ideal Zb}
    (hP : P.IsMaximal) : PolarisedDeformation.HasOtherSupercuspidalPlace l π P := by
  obtain ⟨P₁, h₁, P₂, h₂, hf⟩ := hfar
  have sc : ∀ P' ∈ T₀, PolarisedDeformation.IsSupercuspidalAt₂ π P' := fun P' h =>
    (((hLo a K π P' ha hd hπ.conjSelfDual₂.1).2.2.2.2.2.2.2.2.2.1 π' hu (hπ.ut P' (hT₀ P' h).1 (S1.not_out h))).2.1 (hT₀ P' h).2.2.2)
  rcases S1.far_of hP hf with e | e
  · exact ⟨P₁, (hT₀ P₁ h₁).2.1, sc P₁ h₁, (hT₀ P₁ h₁).2.2.1, e⟩
  · exact ⟨P₂, (hT₀ P₂ h₂).2.1, sc P₂ h₂, (hT₀ P₂ h₂).2.2.1, e⟩

end ad

end HeckeEigensystems
end TameTaylorWilesSystems
end
section

open scoped Matrix Classical NumberField
open IsDedekindDomain IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing
open AutomorphicRepresentationsGL (Cusp)
set_option linter.unusedSectionVars false

namespace TameTaylorWilesSystems
namespace HeckeEigensystems
variable {l a : ℕ} [Fact l.Prime] {K : Fld} [NumberField K] {T₀ T : Finset (Ideal Zb)} {ι : Ql l ≃+* ℂ}
  {π' : Cusp K (Fin a)}

theorem iso_symm {A : Type} [CommRing A] {H : Subgroup G} {r r' : Rep a A} (h : AutomorphyLiftingStatement.Iso H r r') :
    AutomorphyLiftingStatement.Iso H r' r := by
  obtain ⟨X, hX⟩ := h
  exact ⟨X⁻¹, fun g hg => by rw [hX g hg]; group⟩

theorem iso_trans {A : Type} [CommRing A] {H : Subgroup G} {r r' r'' : Rep a A} (h : AutomorphyLiftingStatement.Iso H r r')
    (h' : AutomorphyLiftingStatement.Iso H r' r'') : AutomorphyLiftingStatement.Iso H r r'' := by
  obtain ⟨X, hX⟩ := h
  obtain ⟨Y, hY⟩ := h'
  exact ⟨Y * X, fun g hg => by rw [hY g hg, hX g hg]; group⟩

theorem iso_mono {A : Type} [CommRing A] {H H' : Subgroup G} (hH : H ≤ H') {r r' : Rep a A}
    (h : AutomorphyLiftingStatement.Iso H' r r') : AutomorphyLiftingStatement.Iso H r r' := by
  obtain ⟨X, hX⟩ := h
  exact ⟨X, fun g hg => hX g (hH hg)⟩

theorem charpoly_iso {H : Subgroup G} {r r' : Rep a (Ql l)} (h : AutomorphyLiftingStatement.Iso H r r') {g : G} (hg : g ∈ H) :
    (r g).val.charpoly = (r' g).val.charpoly := by
  obtain ⟨X, hX⟩ := h
  rw [hX g hg]
  simp

theorem adm_nil : Adm (PolarisedDeformation.kp K) T ∅ (0 : Pl K → Fin a → ℕ) (1 : ∀ w : Pl K, Fin a → Fv w → Ql l) :=
  ⟨fun _ h => absurd h (Finset.notMem_empty _), fun _ h => absurd h (Finset.notMem_empty _)⟩

theorem unr_of {F : Fld} (hTm : ∀ P ∈ T, P.IsMaximal) {r : Rep a (Ol l)}
    (h : PolarisedDeformation.UnrOut F K T (Fin.elim0 : Fin 0 → Ideal Zb) r) :
    ∃ B : Finset ℕ, ∀ P : Ideal Zb, P.IsMaximal → Off B P → Unram K P r := by
  obtain ⟨B, hB⟩ := PolarisedDeformation.df2.exists_finset_off_imp_out_and_not_same F T hTm (Fin.elim0 : Fin 0 → Ideal Zb) (fun i => i.elim0)
  exact ⟨B, fun P hP ho => h P hP (hB P ho).1 fun i => i.elim0⟩

section ad
variable {𝒢 : DefiniteUnitaryGroupDatum l a K T₀} {𝒟 : UnitaryFormsDatum 𝒢 ι 0 π'} {Q : Finset (Pl K)} {J : ∀ w : Pl K, Subgroup (Gv w a)}
  {E : Cf l} {D' : Fac (PolarisedDeformation.kp K) K T a 𝒢.Γ (𝒢.D.levelAtPlaces Q J)} {η : ∀ w : Pl K, Gv w a → OE E}

theorem out_mk (hF : TameTaylorWilesSystems.T.FinIdx) (hG : BaseChangeAndInduction.Glob) (ha : 0 < a) (hT : S1.ExcludedPrimesHypothesis l (PolarisedDeformation.kp K) T₀ T Q)
    (hp : D'.p = 𝒢.D.p) (hQ : IsAdmissibleOpenLevel (PolarisedDeformation.kp K) T₀ Q J (fun w g => (η w g : Ql l)))
    (A : AutomorphicSystemOfCharacter 𝒢 𝒟 Q J D' η) {x : A.𝒜.X} (hx : A.𝒜.OccursAtLevel₂ ∅ 0 1 x) {r : Rep a (Ol l)} (hrep : IsRep (Gal K) r)
    (hun : ∃ B : Finset ℕ, ∀ P : Ideal Zb, P.IsMaximal → Off B P → Unram K P r)
    (hi : AutomorphyLiftingStatement.Iso (Gal K) (gen r) (gen (A.𝒜.r x))) {D U X : Set (Ideal Zb)}
    (hs : ∀ P : Ideal Zb, P.IsMaximal → P ∉ D → P ∉ U → PolarisedDeformation.GreenbergWilesCohomology.Out (PolarisedDeformation.kp K) T₀ P ∧
      ∀ w ∈ Q, ∀ P', Ov w P' → ¬ Same (PolarisedDeformation.kp K) P P')
    (hu : ∀ P ∈ D, P ∉ X → ¬ PolarisedDeformation.GreenbergWilesCohomology.Out (PolarisedDeformation.kp K) T₀ P) (hm : ∀ P ∈ D, P.IsMaximal) :
    PolarisedDeformation.Out ι π' (𝒟.π (A.e x)) r D U X := by
  have hm' := 𝒟.mem (A.e x)
  refine ⟨⟨hm'.conjSelfDual₂, hm'.wt⟩, PolarisedDeformation.ka.att_of_charpoly_eq₂ (A.hA x) r hrep (fun g hg => ?_) hun, fun P hP h1 h2 => ?_,
    fun P h1 h2 => hm'.ut P (hm P h1) (hu P h1 h2)⟩
  · exact (charpoly_iso hi hg).symm
  · obtain ⟨ho, hq⟩ := hs P hP h1 h2
    exact spherical_of_occurs_of_apart₂ hF hG ha hT hp hQ A adm_nil hx hP ho fun w hw => hq w (by simpa using hw)

theorem spherical_and_box_of_occurs (hF : TameTaylorWilesSystems.T.FinIdx) (hG : BaseChangeAndInduction.Glob) (hLo : PolarisedDeformation.K.Lo) (ha : 0 < a) (hd : PolarisedDeformation.Fd K)
    (hu : π'.Unitary) (hT : S1.ExcludedPrimesHypothesis l (PolarisedDeformation.kp K) T₀ T Q)
    (hT₀ : ∀ P ∈ T₀, P.IsMaximal ∧ PolarisedDeformation.Spl K P ∧ (l : Zb) ∉ P ∧ PolarisedDeformation.IsSupercuspidalAt₂ π' P)
    (hfar : ∃ P ∈ T₀, ∃ P' ∈ T₀, PolarisedDeformation.Far P P')
    (hp : D'.p = 𝒢.D.p) (hQ : IsAdmissibleOpenLevel (PolarisedDeformation.kp K) T₀ Q J (fun w g => (η w g : Ql l)))
    (hQl : ∀ w ∈ Q, ∀ P', Ov w P' → (l : Zb) ∉ P')
    (A : AutomorphicSystemOfCharacter 𝒢 𝒟 Q J D' η) {Q' : Finset (Pl K)} {b : Pl K → Fin a → ℕ}
    {χ : ∀ w : Pl K, Fin a → Fv w → Ql l} (hB : Adm (PolarisedDeformation.kp K) T Q' b χ) {x : A.𝒜.X}
    (hx : A.𝒜.OccursAtLevel₂ Q' b χ x) {P : Ideal Zb} (hP : P.IsMaximal) (hl : (l : Zb) ∈ P) :
    PolarisedDeformation.Sph (𝒟.π (A.e x)) P ∧ TameTaylorWilesSystems.Box a (a - 1) K P (A.𝒜.r x) := by
  have hout : PolarisedDeformation.GreenbergWilesCohomology.Out (PolarisedDeformation.kp K) T₀ P := fun P' hP' s =>
    (hT₀ P' hP').2.2.1 ((UnitaryFormTowers.same_nat s l).2 hl)
  have hap : ∀ w ∈ Q ∪ Q', ∀ P', Ov w P' → ¬ Same (PolarisedDeformation.kp K) P P' := fun w hw P' hov s => by
    rcases Finset.mem_union.1 hw with h | h
    · exact hQl w h P' hov ((UnitaryFormTowers.same_nat s l).1 hl)
    · exact (hT P' hov.1 ((hB.1 w h).1 P' hov).1).2.1 ((UnitaryFormTowers.same_nat s l).1 hl)
  have hs := spherical_of_occurs_of_apart₂ hF hG ha hT hp hQ A hB hx hP hout hap
  have hm' := 𝒟.mem (A.e x)
  exact ⟨hs, ((A.hC x).2 P hP (exists_far_supercuspidal_place hLo ha hd hu hT₀ hfar hm' hP)).2 hl hm'.wt hs⟩
end ad

theorem cg_conj {L : Fld} {ρb : Rep a (kl l)} {R r : Rep a (Ol l)} (X : GL (Fin a) (Ol l))
    (h : ∀ g ∈ Gal L, r g = cj X R g) (hρ : ∀ g ∈ Gal L, red R g = ρb g) : HasSameResidualTraces L ρb r := by
  intro g hg
  rw [← hρ g hg]
  have e : red r g = Matrix.GeneralLinearGroup.map (residue (Ol l)) X * red R g *
      (Matrix.GeneralLinearGroup.map (residue (Ol l)) X)⁻¹ := by
    simp only [red, h g hg, cj, map_mul, map_inv]
  rw [e]
  exact Matrix.trace_units_conj _ _

end HeckeEigensystems
end TameTaylorWilesSystems
end
section

open scoped NumberField Pointwise Classical
open IsDedekindDomain CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing
set_option linter.unusedSectionVars false

namespace TameTaylorWilesSystems
namespace HeckeEigensystems
variable {l a : ℕ} [Fact l.Prime] {K : Fld} [NumberField K] {T₀ : Finset (Ideal Zb)}

theorem finite_double_cosets_principal_congruence (𝒢 : DefiniteUnitaryGroupDatum l a K T₀) (Q : Finset (Pl K)) (hQ : ∀ w ∈ Q, Gd (PolarisedDeformation.kp K) T₀ w) (m : ℕ) :
    ∃ X : Finset 𝒢.Γ, ∀ x, ∃ δ ∈ 𝒢.Δ, ∃ y ∈ X, ∃ u ∈ 𝒢.D.levelAtPlaces Q (fun w => SymplecticTransfer.PrincipalCongruenceSubgroupGL w (Fin a) m),
      x = δ * y * u := by
  set V := 𝒢.D.levelAtPlaces Q fun w => SymplecticTransfer.PrincipalCongruenceSubgroupGL w (Fin a) m
  obtain ⟨X₀, hX₀⟩ := 𝒢.cls
  let C := ∀ w : Q, (SymplecticTransfer.IntegralGLSubgroup w.1 (Fin a)) ⧸ (SymplecticTransfer.PrincipalCongruenceSubgroupGL w.1 (Fin a) m).subgroupOf (SymplecticTransfer.IntegralGLSubgroup w.1 (Fin a))
  have : Finite C := Pi.finite
  have := Fintype.ofFinite C
  have hK : ∀ w ∈ Q, ∀ u ∈ 𝒢.U, 𝒢.D.p w u ∈ SymplecticTransfer.IntegralGLSubgroup w (Fin a) := fun w hw u hu => by
    rw [← UnitaryFormTowers.maximalCompact_eq_integralGL₃]; exact 𝒢.D.pU w (hQ w hw) u hu
  let f : 𝒢.U → C := fun u w => QuotientGroup.mk ⟨𝒢.D.p w.1 u, hK w.1 w.2 u u.2⟩
  let rep : C → 𝒢.U := Function.invFun f
  have hrep : ∀ u : 𝒢.U, ((rep (f u) : 𝒢.Γ))⁻¹ * (u : 𝒢.Γ) ∈ V := by
    intro u
    have e : f (rep (f u)) = f u := Function.invFun_eq ⟨u, rfl⟩
    refine (UnitaryFormTowers.mem_levelAtPlaces _ _ _ _).2 ⟨mul_mem (inv_mem (rep (f u)).2) u.2, fun w hw => ?_⟩
    have e' := congrFun e ⟨w, hw⟩
    rw [QuotientGroup.eq, Subgroup.mem_subgroupOf] at e'
    simpa [map_mul, map_inv] using e'
  refine ⟨X₀ * Finset.univ.image fun c => (rep c : 𝒢.Γ), fun x => ?_⟩
  obtain ⟨δ, hδ, y, hy, u, hu, rfl⟩ := hX₀ x
  refine ⟨δ, hδ, y * rep (f ⟨u, hu⟩), Finset.mul_mem_mul hy (Finset.mem_image_of_mem _ (Finset.mem_univ _)),
    ((rep (f ⟨u, hu⟩) : 𝒢.Γ))⁻¹ * u, hrep ⟨u, hu⟩, ?_⟩
  simp [mul_assoc]

theorem small_par (𝒢 : DefiniteUnitaryGroupDatum l a K T₀) (E : Cf l) (Q : Finset (Pl K)) (hQ : ∀ w ∈ Q, Gd (PolarisedDeformation.kp K) T₀ w)
    (J : ∀ w : Pl K, Subgroup (Gv w a)) (hJ : ∀ w ∈ Q, SymplecticTransfer.PrincipalCongruenceSubgroupGL w (Fin a) 1 ≤ J w)
    (hidx : a < (Gal (AutomorphyLiftingStatement.cyc l)).relIndex (Gal K)) : Small (OE E) 𝒢.Δ (𝒢.D.levelAtPlaces Q J) := by
  set V := 𝒢.D.levelAtPlaces Q J
  have hVU : V ≤ 𝒢.U := fun x hx => ((UnitaryFormTowers.mem_levelAtPlaces _ _ _ x).1 hx).1
  refine ⟨?_, fun x => ?_⟩
  · obtain ⟨X, hX⟩ := finite_double_cosets_principal_congruence 𝒢 Q hQ 1
    refine ⟨X, fun x => ?_⟩
    obtain ⟨δ, hδ, y, hy, u, hu, e⟩ := hX x
    obtain ⟨h1, h2⟩ := (UnitaryFormTowers.mem_levelAtPlaces _ _ _ u).1 hu
    exact ⟨δ, hδ, y, hy, u, (UnitaryFormTowers.mem_levelAtPlaces _ _ _ u).2 ⟨h1, fun w hw => hJ w hw (h2 w hw)⟩, e⟩
  · set H := V ⊓ 𝒢.Δ.map (MulAut.conj x).toMonoidHom
    have hHU : H ≤ 𝒢.U ⊓ 𝒢.Δ.map (MulAut.conj x).toMonoidHom := inf_le_inf_right _ hVU
    have := 𝒢.fin x
    have hfin : Finite H := Finite.of_injective _ (Subgroup.inclusion_injective hHU)
    refine ⟨UnitaryFormTowers.card_unit E fun hd => ?_, hfin⟩
    have := Fact.mk (Fact.out : l.Prime)
    obtain ⟨h, hh⟩ := exists_prime_orderOf_dvd_card' (G := H) l hd
    obtain ⟨δ, hδ, e⟩ := Subgroup.mem_map.1 h.2.2
    have ho' : orderOf δ = orderOf h := by
      rw [← Subgroup.orderOf_coe h, ← e]
      exact (orderOf_injective (MulAut.conj x).toMonoidHom (MulAut.conj x).injective δ).symm
    have ho : orderOf δ = l := ho'.trans hh
    exact absurd (𝒢.tors δ hδ l Fact.out ho) (not_le.2 hidx)

end HeckeEigensystems
end TameTaylorWilesSystems
end
section

open scoped Matrix Classical NumberField
open IsDedekindDomain IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing
open AutomorphicRepresentationsGL (Cusp)
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

namespace TameTaylorWilesSystems
namespace HeckeEigensystems
variable {l a : ℕ} [Fact l.Prime] {K : Fld} [NumberField K]

theorem exists_place_representatives_far {D : Set (Ideal Zb)} (hD : PolarisedDeformation.IsSplitPlaceSetAwayFromEll l K D) {P₃ : Ideal Zb}
    (hT : PolarisedDeformation.Two D {P | Same (PolarisedDeformation.kp K) P₃ P}) :
    ∃ T₀ : Finset (Ideal Zb), PolarisedDeformation.GreenbergWilesCohomology.Reps (PolarisedDeformation.kp K) T₀ ∧ (∀ P ∈ T₀, P ∈ D ∧ ¬ Same (PolarisedDeformation.kp K) P₃ P) ∧
      (∀ P ∈ D, ¬ Same (PolarisedDeformation.kp K) P₃ P → ∃ P' ∈ T₀, Same (PolarisedDeformation.kp K) P' P) ∧ ∃ P₁ ∈ T₀, ∃ P₂ ∈ T₀, PolarisedDeformation.Far P₁ P₂ := by
  have hfk : FiniteDimensional ℚ K := inferInstance
  have := UnitaryFormTowers.finiteDimensional_realSubfield₂ K
  obtain ⟨B, hB⟩ := hD.fin
  obtain ⟨T₀, h1, h2, h3⟩ := AutomorphyLiftingStatement.reps (UnitaryFormTowers.finiteDimensional_realSubfield₂ K) (fun P => P ∈ D ∧ ¬ Same (PolarisedDeformation.kp K) P₃ P) B
    fun P hP => ⟨hD.max P hP.1, hB P hP.1⟩
  obtain ⟨P₁, hP₁, P₂, hP₂, hf, n₁, n₂⟩ := hT
  obtain ⟨Q₁, hQ₁, e₁⟩ := h3 P₁ ⟨hP₁, n₁⟩
  obtain ⟨Q₂, hQ₂, e₂⟩ := h3 P₂ ⟨hP₂, n₂⟩
  refine ⟨T₀, ⟨fun P hP => hD.max P (h1 P hP).1, h2⟩, h1, fun P hP hn => h3 P ⟨hP, hn⟩, Q₁, hQ₁, Q₂, hQ₂,
    fun p hp hp1 hp2 => ?_⟩
  exact hf p hp ((UnitaryFormTowers.same_nat e₁ p).1 hp1) ((UnitaryFormTowers.same_nat e₂ p).1 hp2)

theorem sys1 (hUD : T.DefiniteUnitaryDatumExists) (hAO : T.AutOf) (hST : T.TaylorWilesSystemsExist) (hF : T.FinIdx) (hAt : PolarisedDeformation.K.At) (hLo : PolarisedDeformation.K.Lo)
    (hG : BaseChangeAndInduction.Glob) : PolarisedDeformation.MinimalTaylorWilesSystem := by
  intro l a _ K _ ι π' R' D P₃ T hk hP₃ hTwo hCov
  have ha : 0 < a := lt_trans zero_lt_one hk.one
  have hfk : FiniteDimensional ℚ K := inferInstance
  have hu : π'.Unitary := hk.w0.1.1
  obtain ⟨T₀, hreps, hsub, hcov, hfar⟩ := exists_place_representatives_far hk.dv hTwo
  have hmax₃ : P₃.IsMaximal := hk.dv.max P₃ hP₃
  obtain ⟨w₃, hw₃⟩ : ∃ w : Pl K, (PolarisedDeformation.pt K P₃ hmax₃).v = w := ⟨_, rfl⟩
  have hov₃ : Ov w₃ P₃ := hw₃ ▸ UnitaryFormTowers.liesOver_place₂ hmax₃
  have same₃ : ∀ P'', Ov w₃ P'' → Same K P₃ P'' := fun P'' h => UnitaryFormTowers.same_place_of_liesOver hov₃ h
  have inD₃ : ∀ P'', Ov w₃ P'' → P'' ∈ D := fun P'' h =>
    UnitaryFormTowers.mem_D_of_same hk.dv hP₃ (UnitaryFormTowers.same_mono (UnitaryFormTowers.subfield_le_self K) (same₃ P'' h))
  have gd₃ : Gd (PolarisedDeformation.kp K) T₀ w₃ := fun P'' h => by
    obtain ⟨g, hg, rfl⟩ := same₃ P'' h
    refine ⟨fun P' hP' s => (hsub P' hP').2 ?_, UnitaryFormTowers.spl_conj (hk.dv.spl P₃ hP₃) hg⟩
    exact UnitaryFormTowers.same_trans (UnitaryFormTowers.same_mono (UnitaryFormTowers.subfield_le_self K) ⟨g, hg, rfl⟩) (UnitaryFormTowers.same_symm s)
  have l₃ : (l : 𝓞 K) ∉ w₃.asIdeal := fun h => hk.dv.ne P₃ hP₃ ((UnitaryFormTowers.natCast_mem_iff_of_liesOver hov₃ l).2 h)
  have hT₀ : ∀ P ∈ T₀, P.IsMaximal ∧ PolarisedDeformation.Spl K P ∧ (l : Zb) ∉ P ∧ PolarisedDeformation.IsSupercuspidalAt₂ π' P := fun P h =>
    ⟨hk.dv.max P (hsub P h).1, hk.dv.spl P (hsub P h).1, hk.dv.ne P (hsub P h).1, hk.sc P (hsub P h).1⟩
  have hne : T₀.Nonempty := by obtain ⟨P₁, h, -⟩ := hfar; exact ⟨P₁, h⟩
  obtain ⟨𝒢, h𝒢⟩ := hUD l a K ι T₀ π' hk.odd hk.one hk.fd hreps hne hk.w0.1 (fun P h => (hT₀ P h).2)
  obtain ⟨𝒟⟩ := h𝒢 0 UnitaryFormTowers.isDominantConjSelfDualWeight_zero (Or.inl rfl)
  obtain ⟨mf, hmf⟩ := UnitaryFormTowers.iso_deep (v := w₃) (hG K a π' w₃ ha).1
  set M := 1 + mf
  have hM1 : 1 ≤ M := Nat.le_add_right 1 _
  set Q : Finset (Pl K) := {w₃}
  set J : ∀ w : Pl K, Subgroup (Gv w a) := fun w => SymplecticTransfer.PrincipalCongruenceSubgroupGL w (Fin a) M
  have hQgd : ∀ w ∈ Q, Gd (PolarisedDeformation.kp K) T₀ w := fun w hw => by
    rw [Finset.mem_singleton.1 hw]; exact gd₃
  obtain ⟨E₁, hE₁, hρ₁⟩ := 𝒢.int
  obtain ⟨E₀, hE₁₀, hE₀, -, hE₀'⟩ := exists_field K hfk hk.att.1 E₁ hE₁ ∅ (2 ^ a)
  refine ⟨E₀, hE₀, fun E hE hRes => ?_⟩
  have hfE := hRes.fd
  have hρE : ∀ g i j, 𝒢.ρ g i j ∈ OE E := fun g i j => by
    have := LocalLiftingRing.mem_coefficientRing_iff.1 (hρ₁ g i j)
    exact LocalLiftingRing.mem_coefficientRing_iff.2 ⟨hE (hE₁₀ this.1), this.2⟩
  have hsm := UnitaryFormTowers.small 𝒢 E Q hQgd hM1 (Finset.mem_singleton_self w₃) l₃
  have hTm : ∀ P ∈ T, P.IsMaximal := hRes.reps.1
  have hHT : S1.ExcludedPrimesHypothesis l (PolarisedDeformation.kp K) T₀ T Q := fun P hP ho => by
    obtain ⟨h1, h2⟩ := (hCov P hP).1 ho
    refine ⟨fun P' hP' s => h1 (UnitaryFormTowers.mem_D_of_same hk.dv (hsub P' hP').1 s), h2, fun w hw hov => h1 ?_⟩
    rw [Finset.mem_singleton.1 hw] at hov
    exact inD₃ P hov
  obtain ⟨D', -, hDp, hη⟩ := hAO l a K ι T₀ T π' 𝒢 𝒟 Q J E hk.odd hk.one hk.fd hu
    (fun P h => ⟨(hT₀ P h).1, (hT₀ P h).2.1, (hT₀ P h).2.2.1, (hT₀ P h).2.2.2⟩) hfar hHT hTm hfE hρE hsm hQgd
  set η : ∀ w : Pl K, Gv w a → OE E := fun _ _ => 1
  have hAdm : IsAdmissibleOpenLevel (PolarisedDeformation.kp K) T₀ Q J (fun w g => (η w g : Ql l)) :=
    ⟨fun w hw => ⟨hQgd w hw, UnitaryFormTowers.principalCongruenceSubgroupGL_le_Kx M, by simp [η], fun _ _ _ _ => by simp [η], M, UnitaryFormTowers.principalCongruence_le_principalCongruenceGL M,
      fun _ _ => by simp [η]⟩, fun w hw w' hw' hne => absurd
        ((Finset.mem_singleton.1 hw).trans (Finset.mem_singleton.1 hw').symm) hne⟩
  obtain ⟨τ, 𝒜, e, hτ, hx⟩ := hη η hAdm
  let A : AutomorphicSystemOfCharacter 𝒢 𝒟 Q J D' η := ⟨τ, 𝒜, e, hτ, fun x => (hx x).1, fun x => (hx x).2.1, fun x => (hx x).2.2.1,
    fun x => (hx x).2.2.2⟩
  have hQl : ∀ w ∈ Q, ∀ P', Ov w P' → (l : Zb) ∉ P' := fun w hw P' h => by
    rw [Finset.mem_singleton.1 hw] at h
    exact hk.dv.ne P' (inD₃ P' h)
  obtain ⟨y₀, hy₀⟩ := 𝒟.desc π' ⟨hk.w0.1, hk.w0.2, fun P hP hs => hk.sph P hP fun hD => hs (hk.dv.spl P hD),
    fun P hP _ => UnitaryFormTowers.unramifiedTwist_refl π' hP⟩
  have hglob := 𝒟.glob y₀ Q J (fun w g => (η w g : Ql l)) hAdm (fun w hw => ?_) (fun w hgd hap => ?_)
  rotate_left
  · rw [Finset.mem_singleton.1 hw, hy₀]
    exact hmf M (Nat.le_add_left _ _) _ fun _ => by simp [η]
  · rw [hy₀]
    obtain ⟨P, hP⟩ := S1.exists_liesOver₂ w
    have hPD : P ∉ D := fun hD => by
      by_cases s : Same (PolarisedDeformation.kp K) P₃ P
      · exact hap w₃ (Finset.mem_singleton_self _) P P₃ hP hov₃ (UnitaryFormTowers.same_symm s)
      · obtain ⟨P', hP', s'⟩ := hcov P hD s
        exact (hgd P hP).1 P' hP' s'
    obtain ⟨h1, h2⟩ := hk.sph P hP.1 hPD
    rwa [S1.place_eq_of_over hP h1] at h2
  set x₀ := A.e.symm y₀
  have hex : A.e x₀ = y₀ := A.e.apply_symm_apply y₀
  have hocc : A.𝒜.OccursAtLevel₂ ∅ 0 1 x₀ := (occurs_empty_iff hDp A x₀).2 (by rw [hex]; exact hglob)
  have hIrrK : Irr (Gal K) (red R') := hk.irr.mono inf_le_left
  have hAx : PolarisedDeformation.IsAttachedIntegerExponent π' ι (PolarisedDeformation.hf a) (A.𝒜.r x₀) := by
    have := A.hA x₀; rwa [hex, hy₀] at this
  obtain ⟨-, hgi, hri⟩ := (hAt l a K ι π' (PolarisedDeformation.hf a) R' ha hu hk.att).2.2.2.1 _ hAx
  have hIso₀ := hgi (TensorProductLifting.irr_gen hIrrK)
  obtain ⟨X, hX⟩ := hri hIrrK
  have hCg : HasSameResidualTraces K (red R') (A.𝒜.r x₀) := cg_conj X hX fun _ _ => rfl
  obtain ⟨hE₀a, hE₀b⟩ := hE₀' E hE hfE
  obtain ⟨d, M₀, hSys, hM⟩ := hST l a E (PolarisedDeformation.kp K) K T (red R') 𝒢.Γ (𝒢.D.levelAtPlaces Q J) 𝒢.Δ D' _ Unit
    (fun _ => A.τ) (fun _ => A.𝒜) (fun _ P σ => (l : Zb) ∈ P → TameTaylorWilesSystems.Box a (a - 1) K P σ) hRes hE₀a hE₀b
    (fun _ _ u _ i j => by simp)
    (fun _ x Q' b χ hB hocc' σ hσ hi P hPT hl => by
      have hb := (spherical_and_box_of_occurs hF hG hLo ha hk.fd hu hHT hT₀ hfar hDp hAdm hQl A hB hocc' (hTm P hPT) hl).2
      exact PolarisedDeformation.th3.box_iso ⟨inferInstance, hTm P hPT, hl⟩ (IsRep.mono (A.𝒜.cont x) inf_le_right)
        (hσ.1.mono inf_le_right) (iso_mono inf_le_right (iso_symm hi)) hb)
    ⟨(), x₀, hocc, hCg⟩
  obtain ⟨h1, h2⟩ := hM ()
  refine ⟨d, M₀, hSys, ?_, fun z => ?_⟩
  · obtain ⟨z, hz⟩ := h2 x₀ hocc hCg
    exact ⟨z, iso_trans hIso₀ (iso_symm hz)⟩
  · obtain ⟨x, hxo, hxi⟩ := h1 z
    have hb := hSys.base () z
    refine ⟨𝒟.π (A.e x), out_mk hF hG ha hHT hDp hAdm A hxo hb.lift.1 (unr_of hTm hb.unr) hxi
      (fun P hP h1 _ => ⟨fun P' hP' s => h1 (UnitaryFormTowers.mem_D_of_same hk.dv (hsub P' hP').1 s), fun w hw P' hov s => ?_⟩)
      (fun P h1 h2 => ?_) hk.dv.max⟩
    · rw [Finset.mem_singleton.1 hw] at hov
      exact h1 (UnitaryFormTowers.mem_D_of_same hk.dv (inD₃ P' hov) (UnitaryFormTowers.same_symm s))
    · obtain ⟨P', hP', s'⟩ := hcov P h1 h2
      exact fun o => o P' hP' s'

end HeckeEigensystems
end TameTaylorWilesSystems
end
