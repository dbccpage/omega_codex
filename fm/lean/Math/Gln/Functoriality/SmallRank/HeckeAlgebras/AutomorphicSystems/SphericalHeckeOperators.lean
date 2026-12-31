import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitaryGroups.AbstractDatum
import Gln.ForMathlib.Compatibility.MemLp
import Gln.Functoriality.SmallRank.PadicGroups.ParahoricTypes.LocalFieldParahorics
import Gln.Functoriality.SmallRank.HeckeAlgebras.TaylorWilesSystems.IdempotentFactorisation
import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitaryGroups.FixedVectorsLocalComponents
import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalLiftingRings.Statement
section

open scoped Matrix Classical NumberField
open IsDedekindDomain IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing

namespace TameTaylorWilesSystems.SphericalHeckeEigenvalues₂
noncomputable section
variable {F L : Fld} [NumberField L] {T : Finset (Ideal Zb)} {a : ℕ} {Γ : Type} [Group Γ] {U : Subgroup Γ}
  (D : Fac F L T a Γ U)

instance finQ (w : Pl L) (g : Gv w a) : Finite (Kx w a ⧸ cap (Kx w a) (Kx w a) g) :=
  (TameTaylorWilesSystems.ParahoricHeckeTheory.finIdx L w a _ _ g).1
instance fintype_sphericalCosets (w : Pl L) (g : Gv w a) : Fintype (Kx w a ⧸ cap (Kx w a) (Kx w a) g) := Fintype.ofFinite _

abbrev Th (w : Pl L) (A ι : Type) [CommRing A] (g : Gv w a) : Module.End A (Γ → ι → A) :=
  hkR (D.tr w A ι) (Kx w a) (Kx w a) 1 g

theorem tr_apply (w : Pl L) (A ι : Type) [CommRing A] (h : Gv w a) (f : Γ → ι → A) (x : Γ) :
    D.tr w A ι h f x = f (x * D.i w h) := rfl

theorem Th_apply (w : Pl L) (A ι : Type) [CommRing A] (g : Gv w a) (f : Γ → ι → A) :
    Th D w A ι g f = ∑ c : Kx w a ⧸ cap (Kx w a) (Kx w a) g, D.tr w A ι ((c.out : Kx w a) * g) f := by
  rw [Th, hkR, finsum_eq_sum_of_fintype, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun c _ => ?_
  simp

theorem Th_pt (w : Pl L) (A ι : Type) [CommRing A] (g : Gv w a) (f : Γ → ι → A) (x : Γ) :
    Th D w A ι g f x = ∑ c : Kx w a ⧸ cap (Kx w a) (Kx w a) g, f (x * D.i w ((c.out : Kx w a) * g)) := by
  rw [Th_apply, Finset.sum_apply]; rfl

theorem mapCoeff_sphericalDoubleCoset (w : Pl L) {A A' ι : Type} [CommRing A] [CommRing A'] (φ : A →+* A') (g : Gv w a)
    (f : Γ → ι → A) : pf φ (Th D w A ι g f) = Th D w A' ι g (pf φ f) := by
  funext x i
  simp only [pf, Th_pt, Finset.sum_apply, map_sum]

theorem Th_rep (w : Pl L) {A ι : Type} [CommRing A] [Fintype ι] [DecidableEq ι] (Δ V : Subgroup Γ)
    (τ : Γ → Matrix ι ι A) (g : Gv w a) (h1 : ∀ h ∈ Kx w a, D.i w h ∈ V ∧ τ (D.i w h) = 1)
    {f} (hf : f ∈ AlgebraicForms₃ Δ V τ) (x : Γ) (r : Kx w a) :
    f (x * D.i w (((QuotientGroup.mk r : Kx w a ⧸ cap (Kx w a) (Kx w a) g).out : Kx w a) * g)) =
      f (x * D.i w ((r : Gv w a) * g)) := by
  obtain ⟨m, hm⟩ := QuotientGroup.mk_out_eq_mul (cap (Kx w a) (Kx w a) g) r
  have hm' := (TameTaylorWilesSystems.IwahoriCharacters.mem_cap).1 m.2
  rw [hm]
  have e : (((r * m : Kx w a)) : Gv w a) * g = ((r : Gv w a) * g) * (g⁻¹ * ((m : Kx w a) : Gv w a) * g) := by
    simp [mul_assoc]
  rw [e, map_mul, ← mul_assoc]
  have := hf.2 _ (h1 _ hm').1 (x * D.i w ((r : Gv w a) * g))
  rwa [(h1 _ hm').2, Matrix.one_mulVec] at this

theorem Th_mem (w : Pl L) {A ι : Type} [CommRing A] [Fintype ι] [DecidableEq ι] (Δ V : Subgroup Γ)
    (τ : Γ → Matrix ι ι A) (hw : Gd F T w) (g : Gv w a)
    (h1 : ∀ h ∈ Kx w a, D.i w h ∈ V ∧ τ (D.i w h) = 1)
    (h2 : ∀ u ∈ V, D.p w u ∈ Kx w a ∧ (D.i w (D.p w u))⁻¹ * u ∈ V ∧ τ ((D.i w (D.p w u))⁻¹ * u) = τ u)
    {f} (hf : f ∈ AlgebraicForms₃ Δ V τ) : Th D w A ι g f ∈ AlgebraicForms₃ Δ V τ := by
  refine ⟨fun δ hδ x => ?_, fun u hu x => ?_⟩
  · simp only [Th_pt, mul_assoc, hf.1 δ hδ]
  obtain ⟨hk, hu', hτ⟩ := h2 u hu
  set k := D.p w u
  set u' := (D.i w k)⁻¹ * u with hu'def
  have pu' : D.p w u' = 1 := by simp [u', k, D.pi w hw]
  have cu : ∀ h, Commute u' (D.i w h) := fun h => D.cm w hw u' h pu'
  have eu : u = D.i w k * u' := by simp [u']
  simp only [Th_pt]
  rw [Matrix.mulVec_sum]
  have step : ∀ c : Kx w a ⧸ cap (Kx w a) (Kx w a) g,
      τ u *ᵥ f (x * u * D.i w (((c.out : Kx w a) : Gv w a) * g)) =
        f (x * D.i w (k * (((c.out : Kx w a) : Gv w a) * g))) := fun c => by
    have e : ∀ h, x * u * D.i w h = x * D.i w (k * h) * u' := fun h => by
      calc x * u * D.i w h = x * (D.i w k * u') * D.i w h := by conv_rhs => rw [← eu]
        _ = x * D.i w k * (u' * D.i w h) := by simp only [mul_assoc]
        _ = x * D.i w k * (D.i w h * u') := by rw [(cu h).eq]
        _ = x * D.i w (k * h) * u' := by rw [map_mul]; simp only [mul_assoc]
    rw [e, ← hτ, hf.2 _ hu']
  simp only [step]
  let kk : Kx w a := ⟨k, hk⟩
  have e2 : ∀ c : Kx w a ⧸ cap (Kx w a) (Kx w a) g,
      f (x * D.i w (k * (((c.out : Kx w a) : Gv w a) * g))) =
        f (x * D.i w ((((kk • c).out : Kx w a) : Gv w a) * g)) := fun c => by
    have : kk • c = QuotientGroup.mk (kk * c.out) := by
      conv_lhs => rw [← QuotientGroup.out_eq' c]
      rfl
    rw [this, Th_rep D w Δ V τ g h1 hf]
    simp [kk, mul_assoc]
  simp only [e2]
  exact Fintype.sum_equiv (MulAction.toPerm kk) _ _ (fun c => rfl)

theorem Th_stab (w : Pl L) {A ι : Type} [CommRing A] (M : Submodule A (Γ → ι → A))
    (hM : ∀ h, ∀ f ∈ M, D.tr w A ι h f ∈ M) (g : Gv w a) {f} (hf : f ∈ M) : Th D w A ι g f ∈ M := by
  rw [Th_apply]; exact Submodule.sum_mem _ fun c _ => hM _ _ hf

theorem act_eq_tr {l : ℕ} [Fact l.Prime] {m d : ℕ} (ξ : Γ →* Matrix (Fin d) (Fin d) (Ql l)) (w : Pl L)
    (h : Gv w a) (hξ : ξ (D.i w h) = 1) (f : Γ → Fin m × Fin d → Ql l) :
    D.act ξ w h f = D.tr w (Ql l) (Fin m × Fin d) h f := by
  funext x
  simp only [Fac.act, sh, LinearMap.coe_mk, AddHom.coe_mk, hξ, mul_one, tr_apply]
  rw [show Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin m) (Fin m) (Ql l)) (1 : Matrix (Fin d) (Fin d) (Ql l)) = 1
    from Matrix.one_kronecker_one, Matrix.one_mulVec]
end
end SphericalHeckeEigenvalues₂
end TameTaylorWilesSystems
end
section

open scoped Matrix Classical NumberField
open IsDedekindDomain IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing

namespace TameTaylorWilesSystems.SphericalHeckeEigenvalues₂
noncomputable section
variable {l : ℕ} [Fact l.Prime] {a : ℕ} {K : Fld} [NumberField K] {T : Finset (Ideal Zb)}

def levelCoefficientSystem (𝒢 : DefiniteUnitaryGroupDatum l a K T) {d : ℕ} (ξ : 𝒢.Γ →* Matrix (Fin d) (Fin d) (Ql l)) (Q : Finset (Pl K))
    (η : ∀ w : Pl K, Gv w a → Ql l) (g : 𝒢.Γ) : Matrix (Fin 𝒢.n × Fin d) (Fin 𝒢.n × Fin d) (Ql l) :=
  (∏ w ∈ Q, η w (𝒢.D.p w g⁻¹)) • 𝒢.τ ξ g

theorem SJ_eq_Fm_levJ (𝒢 : DefiniteUnitaryGroupDatum l a K T) {d : ℕ} (ξ : 𝒢.Γ →* Matrix (Fin d) (Fin d) (Ql l)) (Q : Finset (Pl K))
    (J : ∀ w : Pl K, Subgroup (Gv w a)) (η : ∀ w : Pl K, Gv w a → Ql l) :
    𝒢.D.CharacterIsotypicForms 𝒢.Δ (𝒢.τ ξ) Q J η = AlgebraicForms₃ 𝒢.Δ (𝒢.D.levelAtPlaces Q J) (levelCoefficientSystem 𝒢 ξ Q η) := rfl

theorem mem_levelSubgroup₂ (𝒢 : DefiniteUnitaryGroupDatum l a K T) (Q : Finset (Pl K)) (J : ∀ w : Pl K, Subgroup (Gv w a)) (u : 𝒢.Γ) :
    u ∈ 𝒢.D.levelAtPlaces Q J ↔ u ∈ 𝒢.U ∧ ∀ w ∈ Q, 𝒢.D.p w u ∈ J w := by
  simp [Fac.levelAtPlaces, Subgroup.mem_inf, Subgroup.mem_iInf]

theorem rho_i (𝒢 : DefiniteUnitaryGroupDatum l a K T) (w : Pl K) (hw : Gd (PolarisedDeformation.kp K) T w) (h : Gv w a) : 𝒢.ρ (𝒢.D.i w h) = 1 := by
  have := 𝒢.inv w hw 1 h
  rwa [one_mul, 𝒢.rep.1] at this

structure Good (𝒢 : DefiniteUnitaryGroupDatum l a K T) (Q : Finset (Pl K)) (w : Pl K) : Prop where
  gd : Gd (PolarisedDeformation.kp K) T w
  nq : w ∉ Q
  ap : ∀ w' ∈ Q, Apart (PolarisedDeformation.kp K) w w'
  nl : (l : 𝓞 K) ∉ w.asIdeal

theorem lev_h1 (𝒢 : DefiniteUnitaryGroupDatum l a K T) {π' : AutomorphicRepresentationsGL.Cusp K (Fin a)} {ι : Ql l ≃+* ℂ} {wt} (𝒟 : UnitaryFormsDatum 𝒢 ι wt π')
    {Q : Finset (Pl K)} {J : ∀ w : Pl K, Subgroup (Gv w a)} {η : ∀ w : Pl K, Gv w a → Ql l}
    (hA : IsAdmissibleOpenLevel (PolarisedDeformation.kp K) T Q J η) {w : Pl K} (hw : Good 𝒢 Q w) (h : Gv w a) (hh : h ∈ Kx w a) :
    𝒢.D.i w h ∈ 𝒢.D.levelAtPlaces Q J ∧ levelCoefficientSystem 𝒢 𝒟.ξ Q η (𝒢.D.i w h) = 1 := by
  have p1 : ∀ w' ∈ Q, 𝒢.D.p w' (𝒢.D.i w h) = 1 := fun w' hw' =>
    𝒢.D.po w w' hw.gd (hA.1 w' hw').1 (hw.ap w' hw') h
  refine ⟨(mem_levelSubgroup₂ 𝒢 Q J _).2 ⟨𝒢.D.iU w hw.gd h hh, fun w' hw' => by rw [p1 w' hw']; exact one_mem _⟩, ?_⟩
  have e : ∏ w' ∈ Q, η w' (𝒢.D.p w' (𝒢.D.i w h)⁻¹) = 1 :=
    Finset.prod_eq_one fun w' hw' => by rw [map_inv, p1 w' hw', inv_one]; exact (hA.1 w' hw').2.2.1
  rw [levelCoefficientSystem, e, one_smul, DefiniteUnitaryGroupDatum.τ, rho_i 𝒢 w hw.gd, 𝒟.ξ1 w hw.gd hw.nl h]
  exact Matrix.one_kronecker_one

theorem lev_h2 (𝒢 : DefiniteUnitaryGroupDatum l a K T) {d : ℕ} (ξ : 𝒢.Γ →* Matrix (Fin d) (Fin d) (Ql l))
    (hξ : ∀ w, Gd (PolarisedDeformation.kp K) T w → (l : 𝓞 K) ∉ w.asIdeal → ∀ h, ξ (𝒢.D.i w h) = 1)
    {Q : Finset (Pl K)} {J : ∀ w : Pl K, Subgroup (Gv w a)} {η : ∀ w : Pl K, Gv w a → Ql l}
    (hA : IsAdmissibleOpenLevel (PolarisedDeformation.kp K) T Q J η) {w : Pl K} (hw : Good 𝒢 Q w) (u : 𝒢.Γ) (hu : u ∈ 𝒢.D.levelAtPlaces Q J) :
    𝒢.D.p w u ∈ Kx w a ∧ (𝒢.D.i w (𝒢.D.p w u))⁻¹ * u ∈ 𝒢.D.levelAtPlaces Q J ∧
      levelCoefficientSystem 𝒢 ξ Q η ((𝒢.D.i w (𝒢.D.p w u))⁻¹ * u) = levelCoefficientSystem 𝒢 ξ Q η u := by
  obtain ⟨huU, huJ⟩ := (mem_levelSubgroup₂ 𝒢 Q J u).1 hu
  set k := 𝒢.D.p w u
  have hk : k ∈ Kx w a := 𝒢.D.pU w hw.gd u huU
  have p1 : ∀ w' ∈ Q, 𝒢.D.p w' (𝒢.D.i w k) = 1 := fun w' hw' =>
    𝒢.D.po w w' hw.gd (hA.1 w' hw').1 (hw.ap w' hw') k
  set u' := (𝒢.D.i w k)⁻¹ * u
  have pu' : 𝒢.D.p w u' = 1 := by simp [u', k, 𝒢.D.pi w hw.gd]
  have eu : u = u' * 𝒢.D.i w k := by
    rw [(𝒢.D.cm w hw.gd u' k pu').eq]; simp [u']
  have pw' : ∀ w' ∈ Q, 𝒢.D.p w' u' = 𝒢.D.p w' u := fun w' hw' => by
    simp [u', p1 w' hw']
  refine ⟨hk, (mem_levelSubgroup₂ 𝒢 Q J _).2 ⟨mul_mem (inv_mem (𝒢.D.iU w hw.gd k hk)) huU,
    fun w' hw' => by rw [pw' w' hw']; exact huJ w' hw'⟩, ?_⟩
  have e : ∏ w' ∈ Q, η w' (𝒢.D.p w' u'⁻¹) = ∏ w' ∈ Q, η w' (𝒢.D.p w' u⁻¹) :=
    Finset.prod_congr rfl fun w' hw' => by rw [map_inv, map_inv, pw' w' hw']
  rw [levelCoefficientSystem, levelCoefficientSystem, e]
  congr 1
  conv_rhs => rw [eu]
  rw [DefiniteUnitaryGroupDatum.τ, DefiniteUnitaryGroupDatum.τ, 𝒢.inv w hw.gd]
  congr 1
  rw [map_mul ξ u' (𝒢.D.i w k), hξ w hw.gd hw.nl, mul_one]

variable (𝒢 : DefiniteUnitaryGroupDatum l a K T) {π' : AutomorphicRepresentationsGL.Cusp K (Fin a)} {ι : Ql l ≃+* ℂ} {wt : (K →+* ℂ) → Fin a → ℤ}
  (𝒟 : UnitaryFormsDatum 𝒢 ι wt π')

theorem sphericalDoubleCosetOperator_mem_forms {Q : Finset (Pl K)} {J : ∀ w : Pl K, Subgroup (Gv w a)} {η : ∀ w : Pl K, Gv w a → Ql l}
    (hA : IsAdmissibleOpenLevel (PolarisedDeformation.kp K) T Q J η) {w : Pl K} (hw : Good 𝒢 Q w) (g : Gv w a) {f}
    (hf : f ∈ 𝒢.D.CharacterIsotypicForms 𝒢.Δ (𝒢.τ 𝒟.ξ) Q J η) : Th 𝒢.D w (Ql l) _ g f ∈ 𝒢.D.CharacterIsotypicForms 𝒢.Δ (𝒢.τ 𝒟.ξ) Q J η :=
  Th_mem 𝒢.D w 𝒢.Δ _ _ hw.gd g (fun h hh => lev_h1 𝒢 𝒟 hA hw h hh)
    (fun u hu => lev_h2 𝒢 𝒟.ξ 𝒟.ξ1 hA hw u hu) hf

theorem Th_V (x : 𝒟.X) {Q : Finset (Pl K)} {w : Pl K} (hw : Good 𝒢 Q w) (g : Gv w a) {f}
    (hf : f ∈ 𝒟.V x) : Th 𝒢.D w (Ql l) _ g f ∈ 𝒟.V x :=
  Th_stab 𝒢.D w _ (fun h f hf => by
    rw [← act_eq_tr 𝒢.D 𝒟.ξ w h (𝒟.ξ1 w hw.gd hw.nl h)]; exact 𝒟.stab x w hw.gd h f hf) g hf
end
end SphericalHeckeEigenvalues₂
end TameTaylorWilesSystems
end
section

open scoped Matrix Classical NumberField
open IsDedekindDomain IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing

set_option linter.unusedSectionVars false
namespace TameTaylorWilesSystems.SphericalHeckeEigenvalues₂
noncomputable section
variable {l : ℕ} [Fact l.Prime] {a : ℕ} {K : Fld} [NumberField K] {T : Finset (Ideal Zb)}
  (𝒢 : DefiniteUnitaryGroupDatum l a K T) {π' : AutomorphicRepresentationsGL.Cusp K (Fin a)} {ι : Ql l ≃+* ℂ} {wt : (K →+* ℂ) → Fin a → ℤ}
  (𝒟 : UnitaryFormsDatum 𝒢 ι wt π')

abbrev GlobalFunctionSpace₂ : Type := 𝒢.Γ → Fin 𝒢.n × Fin 𝒟.d → Ql l

theorem loc_fix (x : 𝒟.X) {w : Pl K} (hgd : Gd (PolarisedDeformation.kp K) T w) (hnl : (l : 𝓞 K) ∉ w.asIdeal)
    (hsm : SymplecticTransfer.Smooth ((𝒟.π x).loc w).π) {f : GlobalFunctionSpace₂ 𝒢 𝒟} (hf : f ∈ 𝒟.V x)
    (hK : ∀ h ∈ Kx w a, 𝒢.D.tr w (Ql l) _ h f = f) :
    ∃ (n : ℕ) (c : Fin n → Ql l) (φ : Fin n → (((𝒟.π x).loc w).Y →ₛₗ[ι.symm.toRingHom] GlobalFunctionSpace₂ 𝒢 𝒟))
      (z : Fin n → ((𝒟.π x).loc w).Y), (∀ i, z i ∈ Iso ((𝒟.π x).loc w).π (Kx w a) 1) ∧
      (∀ i h y, φ i (((𝒟.π x).loc w).π h y) = 𝒢.D.tr w (Ql l) _ h (φ i y)) ∧
      f = ∑ i, c i • φ i (z i) := by
  set ρ := (𝒟.π x).loc w
  obtain ⟨n, c, s, hs⟩ := Submodule.mem_span_set'.1 (𝒟.loc x w hgd hf)
  have hsp : ∀ i, ∃ φ : ρ.Y →ₛₗ[ι.symm.toRingHom] GlobalFunctionSpace₂ 𝒢 𝒟, (∀ h y, φ (ρ.π h y) = 𝒢.D.tr w (Ql l) _ h (φ y)) ∧
      ∃ y, (s i : GlobalFunctionSpace₂ 𝒢 𝒟) = φ y := fun i => by
    obtain ⟨φ, -, h2, y, hy⟩ := (s i).2
    exact ⟨φ, fun h y => by rw [h2, act_eq_tr 𝒢.D 𝒟.ξ w h (𝒟.ξ1 w hgd hnl h)], y, hy⟩
  choose φ hφ y hy using hsp
  have : CompactSpace (SymplecticTransfer.IntegralGLSubgroup w (Fin a)) := isCompact_iff_compactSpace.1 SymplecticTransfer.integralGLSubgroup_compact
  obtain ⟨Q, _, _, q, hq⟩ := DefiniteUnitaryGroup.avg (ρ.π.comp (SymplecticTransfer.IntegralGLSubgroup w (Fin a)).subtype) (Finset.univ.image y)
    fun y' _ => (hsm y').preimage continuous_subtype_val
  have hq' : ∀ i (k : SymplecticTransfer.IntegralGLSubgroup w (Fin a)), ρ.π k (∑ c, ρ.π (q c) (y i)) = ∑ c, ρ.π (q c) (y i) :=
    fun i k => hq (y i) (Finset.mem_image_of_mem _ (Finset.mem_univ _)) k
  set N : ℕ := Fintype.card Q
  have N0 : (N : Ql l) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  refine ⟨n, c, φ, fun i => (N : ℂ)⁻¹ • ∑ c, ρ.π (q c) (y i), fun i => ?_, hφ, ?_⟩
  · simp only [Iso, Submodule.mem_iInf, LinearMap.mem_ker]
    intro u hu
    rw [UnitaryFormTowers.maximalCompact_eq_integralGL₃] at hu
    have := hq' i ⟨u, hu⟩
    simp only [Pi.one_apply, one_smul, LinearMap.sub_apply, Module.End.one_apply, map_smul]
    rw [this, sub_self, smul_zero]
  · have hN : ι.symm.toRingHom ((N : ℂ)⁻¹) = (N : Ql l)⁻¹ := by simp
    have e : ∀ i, φ i ((N : ℂ)⁻¹ • ∑ c, ρ.π (q c) (y i)) =
        (N : Ql l)⁻¹ • ∑ c', 𝒢.D.tr w (Ql l) _ (q c') (φ i (y i)) := fun i => by
      rw [LinearMap.map_smulₛₗ, hN, map_sum]
      simp only [hφ]
    have key : ∑ c', 𝒢.D.tr w (Ql l) _ (q c') f = ∑ i, c i • ∑ c', 𝒢.D.tr w (Ql l) _ (q c') (φ i (y i)) := by
      rw [← hs]; simp only [map_sum, map_smul, hy]; rw [Finset.sum_comm]; simp only [Finset.smul_sum]
    have hsumf : ∑ c', 𝒢.D.tr w (Ql l) _ (q c') f = N • f := by
      rw [Finset.sum_congr rfl fun c' _ => hK _ (by rw [UnitaryFormTowers.maximalCompact_eq_integralGL₃]; exact (q c').2), Finset.sum_const,
        Finset.card_univ]
    calc f = (N : Ql l)⁻¹ • ∑ c', 𝒢.D.tr w (Ql l) _ (q c') f := by
          rw [hsumf, ← Nat.cast_smul_eq_nsmul (Ql l), smul_smul, inv_mul_cancel₀ N0, one_smul]
      _ = _ := by
          rw [key, Finset.smul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [e, smul_comm]

theorem map_hecke_eq_sphericalDoubleCosetOperator {w : Pl K} {Y : Type} [AddCommGroup Y] [Module ℂ Y] (ρ : Representation ℂ (Gv w a) Y)
    (φ : Y →ₛₗ[ι.symm.toRingHom] GlobalFunctionSpace₂ 𝒢 𝒟) (hφ : ∀ h y, φ (ρ h y) = 𝒢.D.tr w (Ql l) _ h (φ y))
    (g : Gv w a) (z : Y) :
    φ (hkR ρ (Kx w a) (Kx w a) 1 g z) = Th 𝒢.D w (Ql l) _ g (φ z) := by
  rw [hkR, finsum_eq_sum_of_fintype, LinearMap.sum_apply, map_sum, Th_apply]
  refine Finset.sum_congr rfl fun c _ => ?_
  simp only [Pi.one_apply, one_smul]
  rw [hφ, map_mul, Module.End.mul_apply]

theorem loc_eig (x : 𝒟.X) {w : Pl K} (hgd : Gd (PolarisedDeformation.kp K) T w) (hnl : (l : 𝓞 K) ∉ w.asIdeal)
    (hsm : SymplecticTransfer.Smooth ((𝒟.π x).loc w).π) {f : GlobalFunctionSpace₂ 𝒢 𝒟} (hf : f ∈ 𝒟.V x)
    (hK : ∀ h ∈ Kx w a, 𝒢.D.tr w (Ql l) _ h f = f) (g : Gv w a) (μ : ℂ)
    (hμ : ∀ z ∈ Iso ((𝒟.π x).loc w).π (Kx w a) 1, hkR ((𝒟.π x).loc w).π (Kx w a) (Kx w a) 1 g z = μ • z) :
    Th 𝒢.D w (Ql l) _ g f = ι.symm μ • f := by
  obtain ⟨n, c, φ, z, hz, hφ, rfl⟩ := loc_fix 𝒢 𝒟 x hgd hnl hsm hf hK
  simp only [map_sum, map_smul, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← map_hecke_eq_sphericalDoubleCosetOperator 𝒢 𝒟 _ (φ i) (hφ i), hμ _ (hz i), LinearMap.map_smulₛₗ, smul_comm]; rfl

theorem loc_sph (x : 𝒟.X) {w : Pl K} (hgd : Gd (PolarisedDeformation.kp K) T w) (hnl : (l : 𝓞 K) ∉ w.asIdeal)
    (hsm : SymplecticTransfer.Smooth ((𝒟.π x).loc w).π) {f : GlobalFunctionSpace₂ 𝒢 𝒟} (hf : f ∈ 𝒟.V x) (h0 : f ≠ 0)
    (hK : ∀ h ∈ Kx w a, 𝒢.D.tr w (Ql l) _ h f = f) :
    ∃ z ∈ Iso ((𝒟.π x).loc w).π (Kx w a) 1, z ≠ 0 := by
  obtain ⟨n, c, φ, z, hz, hφ, rfl⟩ := loc_fix 𝒢 𝒟 x hgd hnl hsm hf hK
  by_contra hc
  push Not at hc
  apply h0
  exact Finset.sum_eq_zero fun i _ => by rw [hc _ (hz i), map_zero, smul_zero]

theorem exists_sum_local_isotypic (x : 𝒟.X) {w : Pl K} (hgd : Gd (PolarisedDeformation.kp K) T w) (hsm : SymplecticTransfer.Smooth ((𝒟.π x).loc w).π)
    (J : Subgroup (Gv w a)) (hJ : IsCompact (J : Set (Gv w a))) (η : J →* ℂˣ) (hη : IsOpen {k | η k = 1})
    {f : GlobalFunctionSpace₂ 𝒢 𝒟} (hf : f ∈ 𝒟.V x) (hK : ∀ h : J, 𝒢.D.act 𝒟.ξ w h f = ι.symm (η h : ℂ) • f) :
    ∃ (n : ℕ) (c : Fin n → Ql l) (φ : Fin n → (((𝒟.π x).loc w).Y →ₛₗ[ι.symm.toRingHom] GlobalFunctionSpace₂ 𝒢 𝒟))
      (z : Fin n → ((𝒟.π x).loc w).Y), (∀ i, z i ∈ DefiniteUnitaryGroup.Iso' ((𝒟.π x).loc w).π J η) ∧
      (∀ i h y, φ i (((𝒟.π x).loc w).π h y) = 𝒢.D.act 𝒟.ξ w h (φ i y)) ∧
      f = ∑ i, c i • φ i (z i) := by
  set ρ := (𝒟.π x).loc w
  obtain ⟨n, c, s, hs⟩ := Submodule.mem_span_set'.1 (𝒟.loc x w hgd hf)
  have hsp : ∀ i, ∃ φ : ρ.Y →ₛₗ[ι.symm.toRingHom] GlobalFunctionSpace₂ 𝒢 𝒟, (∀ h y, φ (ρ.π h y) = 𝒢.D.act 𝒟.ξ w h (φ y)) ∧
      ∃ y, (s i : GlobalFunctionSpace₂ 𝒢 𝒟) = φ y := fun i => by
    obtain ⟨φ, -, h2, y, hy⟩ := (s i).2
    exact ⟨φ, h2, y, hy⟩
  choose φ hφ y hy using hsp
  obtain ⟨Q, _, _, q, hq⟩ := DefiniteUnitaryGroup.avgη (ρ := ρ.π) J hJ η hη (Finset.univ.image y)
    fun y' _ => (hsm y').preimage continuous_subtype_val
  set N : ℕ := Fintype.card Q
  have N0 : (N : Ql l) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  refine ⟨n, c, φ, fun i => (N : ℂ)⁻¹ • ∑ c, ((η (q c))⁻¹ : ℂˣ) • ρ.π (q c) (y i), fun i => ?_, hφ, ?_⟩
  · exact Submodule.smul_mem _ _ (hq _ (Finset.mem_image_of_mem _ (Finset.mem_univ _)))
  · have hN : ι.symm.toRingHom ((N : ℂ)⁻¹) = (N : Ql l)⁻¹ := by simp
    have e : ∀ i, φ i ((N : ℂ)⁻¹ • ∑ c, ((η (q c))⁻¹ : ℂˣ) • ρ.π (q c) (y i)) =
        (N : Ql l)⁻¹ • ∑ c', ι.symm (((η (q c'))⁻¹ : ℂˣ) : ℂ) • 𝒢.D.act 𝒟.ξ w (q c') (φ i (y i)) :=
      fun i => by
      rw [LinearMap.map_smulₛₗ, hN, map_sum]
      congr 1; refine Finset.sum_congr rfl fun c' _ => ?_
      rw [Units.smul_def, LinearMap.map_smulₛₗ, hφ]; rfl
    have key : ∑ c', ι.symm (((η (q c'))⁻¹ : ℂˣ) : ℂ) • 𝒢.D.act 𝒟.ξ w (q c') f =
        ∑ i, c i • ∑ c', ι.symm (((η (q c'))⁻¹ : ℂˣ) : ℂ) • 𝒢.D.act 𝒟.ξ w (q c') (φ i (y i)) := by
      rw [← hs]; simp only [map_sum, map_smul, hy, Finset.smul_sum]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun c' _ => smul_comm _ _ _
    have hsumf : ∑ c', ι.symm (((η (q c'))⁻¹ : ℂˣ) : ℂ) • 𝒢.D.act 𝒟.ξ w (q c') f = N • f := by
      rw [Finset.sum_congr rfl fun c' _ => by rw [hK, smul_smul, ← map_mul, Units.inv_mul, map_one, one_smul],
        Finset.sum_const, Finset.card_univ]
    calc f = (N : Ql l)⁻¹ • ∑ c', ι.symm (((η (q c'))⁻¹ : ℂˣ) : ℂ) • 𝒢.D.act 𝒟.ξ w (q c') f := by
          rw [hsumf, ← Nat.cast_smul_eq_nsmul (Ql l), smul_smul, inv_mul_cancel₀ N0, one_smul]
      _ = _ := by
          rw [key, Finset.smul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [e, smul_comm]

theorem exists_local_isotypic_ne_zero (x : 𝒟.X) {w : Pl K} (hgd : Gd (PolarisedDeformation.kp K) T w) (hsm : SymplecticTransfer.Smooth ((𝒟.π x).loc w).π)
    (J : Subgroup (Gv w a)) (hJ : IsCompact (J : Set (Gv w a))) (η : J →* ℂˣ) (hη : IsOpen {k | η k = 1})
    {f : GlobalFunctionSpace₂ 𝒢 𝒟} (hf : f ∈ 𝒟.V x) (h0 : f ≠ 0) (hK : ∀ h : J, 𝒢.D.act 𝒟.ξ w h f = ι.symm (η h : ℂ) • f) :
    ∃ z ∈ DefiniteUnitaryGroup.Iso' ((𝒟.π x).loc w).π J η, z ≠ 0 := by
  obtain ⟨n, c, φ, z, hz, hφ, rfl⟩ := exists_sum_local_isotypic 𝒢 𝒟 x hgd hsm J hJ η hη hf hK
  by_contra hc
  push Not at hc
  apply h0
  exact Finset.sum_eq_zero fun i _ => by rw [hc _ (hz i), map_zero, smul_zero]
end
end SphericalHeckeEigenvalues₂
end TameTaylorWilesSystems
end
section

open scoped Matrix Classical NumberField
open IsDedekindDomain IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing

set_option linter.unusedSectionVars false
namespace TameTaylorWilesSystems.SphericalHeckeEigenvalues₂
noncomputable section
variable {l : ℕ} [Fact l.Prime] {Γ : Type} [Group Γ] {ι : Type} [Fintype ι] [DecidableEq ι]

section pf
variable {A A' : Type} [CommRing A] [CommRing A'] (φ : A →+* A')
theorem mapCoeff_add₂ (f g : Γ → ι → A) : pf φ (f + g) = pf φ f + pf φ g := by funext x i; simp [pf]
theorem pf_smul (c : A) (f : Γ → ι → A) : pf φ (c • f) = φ c • pf φ f := by funext x i; simp [pf]
theorem mapCoeff_sum_smul {n : ℕ} (c : Fin n → A) (f : Fin n → Γ → ι → A) :
    pf φ (∑ i, c i • f i) = ∑ i, φ (c i) • pf φ (f i) := by
  funext x j; simp [pf, Finset.sum_apply, map_sum]
theorem mapCoeff_zero₂ : pf φ (0 : Γ → ι → A) = 0 := by funext x i; simp [pf]
end pf

structure Bas (Δ V : Subgroup Γ) (τ : Γ → Matrix ι ι (Ol l)) where
  d : ℕ
  b : Fin d → Γ → ι → Ol l
  all : ∀ (A' : Type) [CommRing A'] (φ : Ol l →+* A'), LinearIndependent A' (fun i => pf φ (b i)) ∧
    Submodule.span A' (Set.range fun i => pf φ (b i)) = AlgebraicForms₃ Δ V fun g => (τ g).map φ

theorem Bas.ex (hF : T.FormsFiniteFreeBaseChange) {Δ V : Subgroup Γ} {τ : Γ → Matrix ι ι (Ol l)} (hR : RepOn V τ)
    (hS : Small (Ol l) Δ V) : Nonempty (Bas Δ V τ) := by
  obtain ⟨d, b, h⟩ := hF Γ (Ol l) ι Δ V τ hR hS
  exact ⟨⟨d, b, fun A' _ φ => h A' φ⟩⟩

variable {Δ V : Subgroup Γ} {τ : Γ → Matrix ι ι (Ol l)}

theorem Bas.mem {B : Bas Δ V τ} {A' : Type} [CommRing A'] (φ : Ol l →+* A') {f : Γ → ι → A'} :
    f ∈ AlgebraicForms₃ Δ V (fun g => (τ g).map φ) ↔ ∃ c : Fin B.d → A', ∑ i, c i • pf φ (B.b i) = f := by
  rw [← (B.all A' φ).2, Submodule.mem_span_range_iff_exists_fun]

theorem Bas.coef {B : Bas Δ V τ} {A' : Type} [CommRing A'] (φ : Ol l →+* A') {c c' : Fin B.d → A'}
    (h : ∑ i, c i • pf φ (B.b i) = ∑ i, c' i • pf φ (B.b i)) : c = c' :=
  by
  have hl := Fintype.linearIndependent_iff.1 (B.all A' φ).1 (c - c') (by
    simp only [Pi.sub_apply, sub_smul, Finset.sum_sub_distrib, h, sub_self])
  funext i; exact sub_eq_zero.1 (hl i)

theorem Fm_map_ringHom_id : (AlgebraicForms₃ Δ V fun g => (τ g).map (RingHom.id (Ol l))) = AlgebraicForms₃ Δ V τ := by
  simp

theorem Bas.prim (B : Bas Δ V τ) {f : Γ → ι → Ql l}
    (hf : f ∈ AlgebraicForms₃ Δ V fun g => (τ g).map (algebraMap (Ol l) (Ql l))) (h0 : f ≠ 0) :
    ∃ (c : Ql l) (e : Fin B.d → Ol l) (i₀ : Fin B.d), c ≠ 0 ∧ e i₀ = 1 ∧
      c • f = pf (algebraMap (Ol l) (Ql l)) (∑ i, e i • B.b i) := by
  obtain ⟨v, hv⟩ := (B.mem (algebraMap (Ol l) (Ql l))).1 hf
  have hne : (Finset.univ : Finset (Fin B.d)).Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    apply h0; rw [← hv, h, Finset.sum_empty]
  obtain ⟨i₀, -, hi₀⟩ := Finset.exists_max_image Finset.univ (fun i => ‖v i‖) hne
  have v0 : v i₀ ≠ 0 := by
    intro e; apply h0; rw [← hv]
    refine Finset.sum_eq_zero fun i _ => ?_
    have := hi₀ i (Finset.mem_univ _); rw [e, norm_zero] at this
    rw [norm_le_zero_iff.1 this, zero_smul]
  refine ⟨(v i₀)⁻¹, fun i => ⟨(v i₀)⁻¹ * v i, ?_⟩, i₀, inv_ne_zero v0, Subtype.ext (inv_mul_cancel₀ v0), ?_⟩
  · rw [mem_padicClosureIntegers_iff_norm_le_one₂, norm_mul, norm_inv, inv_mul_le_iff₀ (norm_pos_iff.2 v0), mul_one]
    exact hi₀ i (Finset.mem_univ _)
  · rw [mapCoeff_sum_smul, ← hv, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [smul_smul]; rfl

theorem Bas.eig (B : Bas Δ V τ) (O₀ : Module.End (Ol l) (Γ → ι → Ol l)) (O₁ : Module.End (Ql l) (Γ → ι → Ql l))
    (hpf : ∀ g, pf (algebraMap (Ol l) (Ql l)) (O₀ g) = O₁ (pf (algebraMap (Ol l) (Ql l)) g))
    (hmem : ∀ g ∈ AlgebraicForms₃ Δ V τ, O₀ g ∈ AlgebraicForms₃ Δ V τ) (e : Fin B.d → Ol l) (i₀ : Fin B.d) (he : e i₀ = 1)
    (lam : Ql l) (hl : O₁ (pf (algebraMap (Ol l) (Ql l)) (∑ i, e i • B.b i)) =
      lam • pf (algebraMap (Ol l) (Ql l)) (∑ i, e i • B.b i)) :
    ∃ lam' : Ol l, (lam' : Ql l) = lam ∧ O₀ (∑ i, e i • B.b i) = lam' • ∑ i, e i • B.b i := by
  have hg : (∑ i, e i • B.b i) ∈ AlgebraicForms₃ Δ V τ := by
    rw [← Fm_map_ringHom_id, B.mem (RingHom.id _)]; exact ⟨e, rfl⟩
  obtain ⟨t, ht⟩ := (B.mem (RingHom.id _)).1 (Fm_map_ringHom_id (Δ := Δ) (V := V) (τ := τ) ▸ hmem _ hg)
  have ht' : O₀ (∑ i, e i • B.b i) = ∑ i, t i • B.b i := by rw [← ht]; rfl
  have key := B.coef (algebraMap (Ol l) (Ql l)) (c := fun i => (t i : Ql l)) (c' := fun i => lam * e i) (by
    rw [show (∑ i, ((t i : Ol l) : Ql l) • pf (algebraMap (Ol l) (Ql l)) (B.b i)) =
      pf (algebraMap (Ol l) (Ql l)) (O₀ (∑ i, e i • B.b i)) by rw [ht', mapCoeff_sum_smul]; rfl, hpf, hl, mapCoeff_sum_smul,
      Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [smul_smul]; rfl)
  have h0 := congrFun key i₀
  simp only [he, OneMemClass.coe_one, mul_one] at h0
  refine ⟨t i₀, h0, ?_⟩
  rw [ht', Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [smul_smul]; congr 1
  apply Subtype.ext
  have := congrFun key i
  rw [this, ← h0]; simp

theorem Bas.red_ne (B : Bas Δ V τ) (e : Fin B.d → Ol l) (i₀ : Fin B.d) (he : e i₀ = 1) :
    pf (residue (Ol l)) (∑ i, e i • B.b i) ≠ 0 := by
  intro h
  rw [mapCoeff_sum_smul] at h
  have := Fintype.linearIndependent_iff.1 (B.all _ (residue (Ol l))).1 _ h i₀
  rw [he, map_one] at this; exact one_ne_zero this
end
end SphericalHeckeEigenvalues₂
end TameTaylorWilesSystems
end
section

open scoped Matrix Classical NumberField
open IsDedekindDomain IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing

set_option linter.unusedSectionVars false
namespace TameTaylorWilesSystems.SphericalHeckeEigenvalues₂
noncomputable section
variable {l : ℕ} [Fact l.Prime] {Γ : Type} [Group Γ] {ι : Type} [Fintype ι] [DecidableEq ι]
  {Δ V : Subgroup Γ} {τ : Γ → Matrix ι ι (Ol l)}

theorem Bas.mem_algebraicForms_iff_exists_sum (B : Bas Δ V τ) {f : Γ → ι → Ol l} : f ∈ AlgebraicForms₃ Δ V τ ↔ ∃ c : Fin B.d → Ol l, ∑ i, c i • B.b i = f := by
  rw [← Fm_map_ringHom_id, B.mem (RingHom.id _)]; rfl

theorem Bas.b_mem (B : Bas Δ V τ) (k : Fin B.d) : B.b k ∈ AlgebraicForms₃ Δ V τ :=
  B.mem_algebraicForms_iff_exists_sum.2 ⟨Pi.single k 1, by simp [Pi.single_apply]⟩

def Bas.mat (B : Bas Δ V τ) (O : Module.End (Ol l) (Γ → ι → Ol l)) (hO : ∀ g ∈ AlgebraicForms₃ Δ V τ, O g ∈ AlgebraicForms₃ Δ V τ) :
    Matrix (Fin B.d) (Fin B.d) (Ol l) :=
  Matrix.of fun i k => (B.mem_algebraicForms_iff_exists_sum.1 (hO _ (B.b_mem k))).choose i

theorem Bas.mat_spec (B : Bas Δ V τ) (O : Module.End (Ol l) (Γ → ι → Ol l)) (hO : ∀ g ∈ AlgebraicForms₃ Δ V τ, O g ∈ AlgebraicForms₃ Δ V τ)
    (k : Fin B.d) : O (B.b k) = ∑ i, B.mat O hO i k • B.b i :=
  (B.mem_algebraicForms_iff_exists_sum.1 (hO _ (B.b_mem k))).choose_spec.symm

theorem Bas.mat_act (B : Bas Δ V τ) (O : Module.End (Ol l) (Γ → ι → Ol l)) (hO : ∀ g ∈ AlgebraicForms₃ Δ V τ, O g ∈ AlgebraicForms₃ Δ V τ)
    {A' : Type} [CommRing A'] (φ : Ol l →+* A') (O' : Module.End A' (Γ → ι → A'))
    (hc : ∀ g, O' (pf φ g) = pf φ (O g)) (z : Fin B.d → A') :
    O' (∑ k, z k • pf φ (B.b k)) = ∑ i, ((B.mat O hO).map φ *ᵥ z) i • pf φ (B.b i) := by
  simp only [map_sum, map_smul, hc, B.mat_spec O hO, mapCoeff_sum_smul, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_smul]
  congr 1
  simp [Matrix.mulVec, dotProduct, mul_comm]

def Bas.C (B : Bas Δ V τ) : (Fin B.d → Ql l) →ₗ[Ql l] (Γ → ι → Ql l) :=
  Fintype.linearCombination (Ql l) fun i => pf (algebraMap (Ol l) (Ql l)) (B.b i)

theorem Bas.C_apply (B : Bas Δ V τ) (v : Fin B.d → Ql l) :
    B.C v = ∑ i, v i • pf (algebraMap (Ol l) (Ql l)) (B.b i) := by
  simp [Bas.C, Fintype.linearCombination_apply]

theorem Bas.C_inj (B : Bas Δ V τ) : Function.Injective B.C := fun v v' h => by
  rw [B.C_apply, B.C_apply] at h; exact B.coef _ h

theorem Bas.C_mem (B : Bas Δ V τ) {f : Γ → ι → Ql l} :
    f ∈ (AlgebraicForms₃ Δ V fun g => (τ g).map (algebraMap (Ol l) (Ql l))) ↔ ∃ v, B.C v = f := by
  rw [B.mem]; simp [B.C_apply]

theorem Bas.span {X : Type} (B : Bas Δ V τ) (W : X → Submodule (Ql l) (Γ → ι → Ql l))
    (hsp : ∀ f ∈ (AlgebraicForms₃ Δ V fun g => (τ g).map (algebraMap (Ol l) (Ql l))),
      f ∈ ⨆ x, W x ⊓ (AlgebraicForms₃ Δ V fun g => (τ g).map (algebraMap (Ol l) (Ql l)))) :
    ∃ F : Finset X, ∀ v, v ∈ ⨆ x ∈ F, (W x).comap B.C := by
  set M := AlgebraicForms₃ Δ V fun g => (τ g).map (algebraMap (Ol l) (Ql l))
  have hb : ∀ i, ∃ s : Finset X, B.C (Pi.single i 1) ∈ ⨆ x ∈ s, W x ⊓ M := fun i =>
    Submodule.mem_iSup_iff_exists_finset.1 (hsp _ (B.C_mem.2 ⟨_, rfl⟩))
  choose s hs using hb
  refine ⟨Finset.univ.biUnion s, fun v => ?_⟩
  set S := ⨆ x ∈ Finset.univ.biUnion s, (W x).comap B.C
  have key : ∀ i, Pi.single i 1 ∈ S := fun i => by
    have hle : (⨆ x ∈ s i, W x ⊓ M) ≤ S.map B.C := iSup₂_le fun x hx y hy => by
      obtain ⟨v, rfl⟩ := B.C_mem.1 hy.2
      refine ⟨v, ?_, rfl⟩
      exact (le_biSup (fun x => (W x).comap B.C) (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, hx⟩)) hy.1
    obtain ⟨v, hv, e⟩ := hle (hs i)
    rwa [B.C_inj e] at hv
  have : v = ∑ i, v i • Pi.single i (1 : Ql l) := by
    funext j; simp [Finset.sum_apply, Pi.single_apply]
  rw [this]
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (key i)
end
end SphericalHeckeEigenvalues₂
end TameTaylorWilesSystems
end
section

open scoped Matrix Classical NumberField
open IsDedekindDomain IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing

set_option linter.unusedSectionVars false
namespace TameTaylorWilesSystems.SphericalHeckeEigenvalues₂
noncomputable section
variable {l : ℕ} [Fact l.Prime] {F L : Fld} [NumberField L] {T : Finset (Ideal Zb)} {a : ℕ} {Γ : Type}
  [Group Γ] {U : Subgroup Γ} (D : Fac F L T a Γ U)
  {ι ι' : Type} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι']

abbrev genericCoefficients (τ : Γ → Matrix ι ι (Ol l)) : Γ → Matrix ι ι (Ql l) :=
  fun g => (τ g).map (algebraMap (Ol l) (Ql l))
abbrev resT (τ : Γ → Matrix ι ι (Ol l)) : Γ → Matrix ι ι (kl l) := fun g => (τ g).map (residue (Ol l))

theorem Th_post (w : Pl L) (g : Gv w a) {A : Type} [CommRing A] (φ : (ι → A) →ₗ[A] (ι' → A))
    (f : Γ → ι → A) : Th D w A ι' g (fun x => φ (f x)) = fun x => φ (Th D w A ι g f x) := by
  funext x; rw [Th_pt, Th_pt, map_sum]

theorem congH {X X' J : Type} (wj : J → Pl L) (gj : ∀ j, Gv (wj j) a) {Δ V : Subgroup Γ}
    {τ : Γ → Matrix ι ι (Ol l)} {τ' : Γ → Matrix ι' ι' (Ol l)} (B : Bas Δ V τ) (B' : Bas Δ V τ')
    (hT : ∀ j, ∀ f ∈ AlgebraicForms₃ Δ V τ, Th D (wj j) (Ol l) ι (gj j) f ∈ AlgebraicForms₃ Δ V τ)
    (hT' : ∀ j, ∀ f ∈ AlgebraicForms₃ Δ V τ', Th D (wj j) (Ol l) ι' (gj j) f ∈ AlgebraicForms₃ Δ V τ')
    (W : X → Submodule (Ql l) (Γ → ι → Ql l)) (lam : X → J → Ql l)
    (W' : X' → Submodule (Ql l) (Γ → ι' → Ql l)) (lam' : X' → J → Ql l)
    (hW : ∀ x j, ∀ f ∈ W x ⊓ AlgebraicForms₃ Δ V (genericCoefficients τ), Th D (wj j) (Ql l) ι (gj j) f = lam x j • f)
    (hW' : ∀ x j, ∀ f ∈ W' x ⊓ AlgebraicForms₃ Δ V (genericCoefficients τ'), Th D (wj j) (Ql l) ι' (gj j) f = lam' x j • f)
    (hsp : ∀ f ∈ AlgebraicForms₃ Δ V (genericCoefficients τ'), f ∈ ⨆ x, W' x ⊓ AlgebraicForms₃ Δ V (genericCoefficients τ'))
    (hΦ : ∀ f ∈ AlgebraicForms₃ Δ V (resT τ), f ≠ 0 → ∃ φ : (ι → kl l) →ₗ[kl l] (ι' → kl l),
      (fun x => φ (f x)) ≠ 0 ∧ (fun x => φ (f x)) ∈ AlgebraicForms₃ Δ V (resT τ'))
    (x : X) (f₀ : Γ → ι → Ql l) (hf₀ : f₀ ∈ W x ⊓ AlgebraicForms₃ Δ V (genericCoefficients τ)) (h0 : f₀ ≠ 0) :
    ∃ x', W' x' ⊓ AlgebraicForms₃ Δ V (genericCoefficients τ') ≠ ⊥ ∧ ∀ j, ‖lam' x' j - lam x j‖ < 1 := by
  obtain ⟨c, e, i₀, c0, he, hce⟩ := B.prim hf₀.2 h0
  have eig : ∀ j, ∃ aj : Ol l, (aj : Ql l) = lam x j ∧
      Th D (wj j) (Ol l) ι (gj j) (∑ i, e i • B.b i) = aj • ∑ i, e i • B.b i := fun j =>
    B.eig (Th D (wj j) (Ol l) ι (gj j)) (Th D (wj j) (Ql l) ι (gj j)) (fun g => mapCoeff_sphericalDoubleCoset D _ _ _ g) (hT j) e i₀ he
      (lam x j) (by rw [← hce, map_smul, hW x j _ hf₀, smul_comm])
  choose aa haa using eig
  have wb0 := B.red_ne e i₀ he
  have wbm : pf (residue (Ol l)) (∑ i, e i • B.b i) ∈ AlgebraicForms₃ Δ V (resT τ) :=
    (B.mem (residue (Ol l))).2 ⟨fun i => residue _ (e i), (mapCoeff_sum_smul _ _ _).symm⟩
  have wbe : ∀ j, Th D (wj j) (kl l) ι (gj j) (pf (residue (Ol l)) (∑ i, e i • B.b i)) =
      residue _ (aa j) • pf (residue (Ol l)) (∑ i, e i • B.b i) := fun j => by
    rw [← mapCoeff_sphericalDoubleCoset, (haa j).2, pf_smul]
  obtain ⟨φ, hφ0, hφm⟩ := hΦ _ wbm wb0
  set wb' := fun x => φ (pf (residue (Ol l)) (∑ i, e i • B.b i) x)
  have wbe' : ∀ j, Th D (wj j) (kl l) ι' (gj j) wb' = residue _ (aa j) • wb' := fun j => by
    rw [Th_post, wbe j]; funext y; simp [wb', map_smul]
  obtain ⟨z, hz⟩ := (B'.mem (residue (Ol l))).1 hφm
  have z0 : z ≠ 0 := by
    rintro rfl; apply hφ0; rw [← hz]; simp
  set A := fun j => B'.mat (Th D (wj j) (Ol l) ι' (gj j)) (hT' j)
  have hA : ∀ j, rM (A j) *ᵥ z = residue _ (aa j) • z := fun j => by
    have h1 := B'.mat_act _ (hT' j) (residue (Ol l)) (Th D (wj j) (kl l) ι' (gj j))
      (fun g => (mapCoeff_sphericalDoubleCoset D _ _ _ g).symm) z
    rw [hz, wbe' j, ← hz, Finset.smul_sum] at h1
    simp only [smul_smul] at h1
    have := B'.coef (residue (Ol l)) h1.symm
    exact this.trans (by funext i; rfl)
  obtain ⟨Fs, hFs⟩ := B'.span W' hsp
  have hWc : ∀ x' ∈ Fs, ∀ j, ∀ v ∈ (W' x').comap B'.C, gM (A j) *ᵥ v = lam' x' j • v := by
    intro x' _ j v hv
    have hm : B'.C v ∈ W' x' ⊓ AlgebraicForms₃ Δ V (genericCoefficients τ') := ⟨hv, B'.C_mem.2 ⟨v, rfl⟩⟩
    have h1 := B'.mat_act _ (hT' j) (algebraMap (Ol l) (Ql l)) (Th D (wj j) (Ql l) ι' (gj j))
      (fun g => (mapCoeff_sphericalDoubleCoset D _ _ _ g).symm) v
    rw [← B'.C_apply, ← B'.C_apply, hW' x' j _ hm, ← map_smul] at h1
    exact (B'.C_inj h1).symm
  obtain ⟨x', -, hne, hcong⟩ := ds Fs A (fun x' => (W' x').comap B'.C) lam' aa hFs hWc z z0 hA
  refine ⟨x', ?_, fun j => by rw [← (haa j).1]; exact hcong j⟩
  obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  intro hb
  have : B'.C v ∈ W' x' ⊓ AlgebraicForms₃ Δ V (genericCoefficients τ') := ⟨hv, B'.C_mem.2 ⟨v, rfl⟩⟩
  rw [hb, Submodule.mem_bot] at this
  exact hv0 (B'.C_inj (by rw [this, map_zero]))
end
end SphericalHeckeEigenvalues₂
end TameTaylorWilesSystems
end
section

open scoped Matrix Classical NumberField
open IsDedekindDomain IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing

set_option linter.unusedSectionVars false
namespace TameTaylorWilesSystems.SphericalHeckeEigenvalues₂
noncomputable section
variable {l : ℕ} [Fact l.Prime] {a : ℕ} {K : Fld} [NumberField K] {T : Finset (Ideal Zb)}

theorem Fm_eq_of_eq_on_subgroup {Γ A ι : Type} [Group Γ] [CommRing A] [Fintype ι] [DecidableEq ι] {Δ V : Subgroup Γ}
    {τ τ' : Γ → Matrix ι ι A} (h : ∀ u ∈ V, τ u = τ' u) : AlgebraicForms₃ Δ V τ = AlgebraicForms₃ Δ V τ' := by
  ext f
  exact ⟨fun hf => ⟨hf.1, fun u hu x => h u hu ▸ hf.2 u hu x⟩,
    fun hf => ⟨hf.1, fun u hu x => (h u hu).symm ▸ hf.2 u hu x⟩⟩

def toO {ι : Type} (M : Matrix ι ι (Ql l)) : Matrix ι ι (Ol l) :=
  if h : ∀ i j, ‖M i j‖ ≤ 1 then Matrix.of fun i j => ⟨M i j, mem_padicClosureIntegers_iff_norm_le_one₂.2 (h i j)⟩ else 0

theorem toIntegralMatrix_map {ι : Type} {M : Matrix ι ι (Ql l)} (h : ∀ i j, ‖M i j‖ ≤ 1) :
    (toO M).map (algebraMap (Ol l) (Ql l)) = M := by
  ext i j; simp [toO, dif_pos h]

variable (𝒢 : DefiniteUnitaryGroupDatum l a K T) {π' : AutomorphicRepresentationsGL.Cusp K (Fin a)} {ι : Ql l ≃+* ℂ} {wt : (K →+* ℂ) → Fin a → ℤ}
  (𝒟 : UnitaryFormsDatum 𝒢 ι wt π')

theorem rho_norm (g : 𝒢.Γ) (i j) : ‖𝒢.ρ g i j‖ ≤ 1 := by
  obtain ⟨E, -, h⟩ := 𝒢.int; exact (mem_coefficientRing_iff.1 (h g i j)).2

theorem xi_norm {u : 𝒢.Γ} (hu : u ∈ 𝒢.U) (i j) : ‖𝒟.ξ u i j‖ ≤ 1 := by
  obtain ⟨E, -, h⟩ := 𝒟.int; exact (mem_coefficientRing_iff.1 (h u hu i j)).2

theorem tau_norm {u : 𝒢.Γ} (hu : u ∈ 𝒢.U) (i j) : ‖𝒢.τ 𝒟.ξ u i j‖ ≤ 1 := by
  rw [DefiniteUnitaryGroupDatum.τ, Matrix.kroneckerMap_apply, norm_mul]
  exact mul_le_one₀ (rho_norm 𝒢 _ _ _) (norm_nonneg _) (xi_norm 𝒢 𝒟 hu _ _)

variable {Q : Finset (Pl K)} {J : ∀ w : Pl K, Subgroup (Gv w a)} {η : ∀ w : Pl K, Gv w a → Ql l}

theorem eta_norm (hη : ∀ w ∈ Q, ∀ g ∈ J w, ‖η w g‖ ≤ 1) {u : 𝒢.Γ} (hu : u ∈ 𝒢.D.levelAtPlaces Q J) :
    ‖∏ w ∈ Q, η w (𝒢.D.p w u⁻¹)‖ ≤ 1 := by
  rw [norm_prod]
  exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun w hw =>
    hη w hw _ (by rw [map_inv]; exact inv_mem (((mem_levelSubgroup₂ 𝒢 Q J u).1 hu).2 w hw))

theorem norm_twistedCoefficients_le_one (hη : ∀ w ∈ Q, ∀ g ∈ J w, ‖η w g‖ ≤ 1) {u : 𝒢.Γ} (hu : u ∈ 𝒢.D.levelAtPlaces Q J) (i j) :
    ‖levelCoefficientSystem 𝒢 𝒟.ξ Q η u i j‖ ≤ 1 := by
  rw [levelCoefficientSystem, Matrix.smul_apply, smul_eq_mul, norm_mul]
  exact mul_le_one₀ (eta_norm 𝒢 hη hu) (norm_nonneg _) (tau_norm 𝒢 𝒟 ((mem_levelSubgroup₂ 𝒢 Q J u).1 hu).1 _ _)

theorem twistedCoefficients_one (hA : IsAdmissibleOpenLevel (PolarisedDeformation.kp K) T Q J η) : levelCoefficientSystem 𝒢 𝒟.ξ Q η 1 = 1 := by
  rw [levelCoefficientSystem, Finset.prod_eq_one fun w hw => by rw [inv_one, map_one]; exact (hA.1 w hw).2.2.1, one_smul,
    DefiniteUnitaryGroupDatum.τ, 𝒢.rep.1, map_one]
  exact Matrix.one_kronecker_one

theorem twistedCoefficients_mul (hA : IsAdmissibleOpenLevel (PolarisedDeformation.kp K) T Q J η) {x y : 𝒢.Γ} (hx : x ∈ 𝒢.D.levelAtPlaces Q J) (hy : y ∈ 𝒢.D.levelAtPlaces Q J) :
    levelCoefficientSystem 𝒢 𝒟.ξ Q η (x * y) = levelCoefficientSystem 𝒢 𝒟.ξ Q η x * levelCoefficientSystem 𝒢 𝒟.ξ Q η y := by
  obtain ⟨hxU, hxJ⟩ := (mem_levelSubgroup₂ 𝒢 Q J x).1 hx
  obtain ⟨hyU, hyJ⟩ := (mem_levelSubgroup₂ 𝒢 Q J y).1 hy
  have hc : ∏ w ∈ Q, η w (𝒢.D.p w (x * y)⁻¹) =
      (∏ w ∈ Q, η w (𝒢.D.p w x⁻¹)) * ∏ w ∈ Q, η w (𝒢.D.p w y⁻¹) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun w hw => ?_
    rw [_root_.mul_inv_rev, map_mul, (hA.1 w hw).2.2.2.1 _ (by rw [map_inv]; exact inv_mem (hyJ w hw)) _
      (by rw [map_inv]; exact inv_mem (hxJ w hw)), mul_comm]
  rw [levelCoefficientSystem, levelCoefficientSystem, levelCoefficientSystem, hc, DefiniteUnitaryGroupDatum.τ, DefiniteUnitaryGroupDatum.τ, DefiniteUnitaryGroupDatum.τ, 𝒢.rep.2 _ hxU _ hyU, map_mul, Matrix.smul_mul, Matrix.mul_smul,
    smul_smul, ← Matrix.mul_kronecker_mul]

def τO (Q : Finset (Pl K)) (η : ∀ w : Pl K, Gv w a → Ql l) (g : 𝒢.Γ) :
    Matrix (Fin 𝒢.n × Fin 𝒟.d) (Fin 𝒢.n × Fin 𝒟.d) (Ol l) := toO (levelCoefficientSystem 𝒢 𝒟.ξ Q η g)

theorem τO_gen (hη : ∀ w ∈ Q, ∀ g ∈ J w, ‖η w g‖ ≤ 1) {u : 𝒢.Γ} (hu : u ∈ 𝒢.D.levelAtPlaces Q J) :
    (τO 𝒢 𝒟 Q η u).map (algebraMap (Ol l) (Ql l)) = levelCoefficientSystem 𝒢 𝒟.ξ Q η u :=
  toIntegralMatrix_map (norm_twistedCoefficients_le_one 𝒢 𝒟 hη hu)

theorem algebraicForms_genericCoefficients_eq (hη : ∀ w ∈ Q, ∀ g ∈ J w, ‖η w g‖ ≤ 1) :
    AlgebraicForms₃ 𝒢.Δ (𝒢.D.levelAtPlaces Q J) (genericCoefficients (τO 𝒢 𝒟 Q η)) = 𝒢.D.CharacterIsotypicForms 𝒢.Δ (𝒢.τ 𝒟.ξ) Q J η :=
  (Fm_eq_of_eq_on_subgroup fun u hu => τO_gen 𝒢 𝒟 hη hu).trans (SJ_eq_Fm_levJ 𝒢 𝒟.ξ Q J η).symm

theorem repOn_τO (hA : IsAdmissibleOpenLevel (PolarisedDeformation.kp K) T Q J η) (hη : ∀ w ∈ Q, ∀ g ∈ J w, ‖η w g‖ ≤ 1) :
    RepOn (𝒢.D.levelAtPlaces Q J) (τO 𝒢 𝒟 Q η) := by
  have inj : Function.Injective (fun M : Matrix (Fin 𝒢.n × Fin 𝒟.d) (Fin 𝒢.n × Fin 𝒟.d) (Ol l) =>
      M.map (algebraMap (Ol l) (Ql l))) := Matrix.map_injective Subtype.val_injective
  refine ⟨inj ?_, fun x hx y hy => inj ?_⟩
  · simp only
    rw [τO_gen 𝒢 𝒟 hη (one_mem _), twistedCoefficients_one 𝒢 𝒟 hA, Matrix.map_one _ (map_zero _) (map_one _)]
  · simp only
    rw [τO_gen 𝒢 𝒟 hη (mul_mem hx hy), Matrix.map_mul, τO_gen 𝒢 𝒟 hη hx, τO_gen 𝒢 𝒟 hη hy, twistedCoefficients_mul 𝒢 𝒟 hA hx hy]
end
end SphericalHeckeEigenvalues₂
end TameTaylorWilesSystems
end
