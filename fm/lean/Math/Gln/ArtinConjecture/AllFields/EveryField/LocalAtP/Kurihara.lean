import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.KuriharaDefs
import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.ParallelSolutions.Basic
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.MeasureSystem
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.TwistDerivativesAtP.PadicCharacter
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.TwistDerivativesAtP.IntegralPushforward
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.TwistDerivativesAtP.PadicTwist
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.TwistDerivativesAtP.FiniteModel
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.TwistDerivativesAtP.DerivativeUpToUnit
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.TwistDerivativesAtP.SummandFamily
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.TwistDerivativesAtP.SummandPolynomial
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.TwistDerivativesAtP.LeibnizProductDerivative
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.TwistDerivativesAtP.UnitLifting
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.TwistDerivativesAtP.LineLeibnizRule
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.TwistDerivativesAtP.MinorCoefficients
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.TwistDerivativesAtP.MinorUniversalTwist
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.TwistDerivativesAtP.MinorDerivative
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.TwistDerivativesAtP.MinorTrivialCharacter
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.TwistDerivativesAtP.MinorPolynomial
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.TwistDerivativesAtP.MinorInterpolation
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.TwistDerivativesAtP.TensorProductDomain
noncomputable section
namespace ArtinAllFields.EF.LocalAtP
open ArtinSoluble ArtinSoluble.CA Gal RankInduction₂ Filter IsLocalRing
open scoped Classical Matrix
variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsScal p O] {D : Setting p} {A : D.Cls} {n : ℕ} {S T : D.K.Lev}
open scoped TensorProduct
variable {G B : Type} [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G] [CommRing B] [IsCNL B] [Algebra O B] [PComplete p B]
  {E E' : Scal O} {R R' : ArtinLocalAlgebra E.κ} {θ : Meas R G} {F F' : G → R}

theorem Tay.isMeas (y : Tay E B R) [IsLocalHom y.pt] (θ : MC.𝔸 B G) : IsMeas (y.f ∘ meas θ) := (ArtinAllFieldsProofs.KuranishiAtP.IntegralPushforward.good y).isMeas θ
theorem IsMeas.map (h : IsMeas θ) (f : R →ₐ[E.κ] R') : IsMeas (f ∘ θ) := ArtinAllFieldsProofs.KuranishiAtP.isMeas_map h f
include p in
theorem IsMeas.integ_map (h : IsMeas θ) (c : IsCont E.Λ F) (f : R →ₐ[E.κ] R') : integ (f ∘ θ) (f ∘ F) = f.toLinearMap.rTensor _ (integ θ F) :=
  ArtinAllFieldsProofs.KuranishiAtP.integ_map' h c f
include p in
theorem IsMeas.integ_add (h : IsMeas θ) (c : IsCont E.Λ F) (c' : IsCont E.Λ F') (a : R) : integ θ (a • F + F') = a • integ θ F + integ θ F' :=
  ArtinAllFieldsProofs.KuranishiAtP.integ_add' h c c' a
include p in
theorem IsMeas.add_integ {θ'} (h : IsMeas θ) (h' : IsMeas θ') (c : IsCont E.Λ F) (a : R) : integ (a • θ + θ') F = a • integ θ F + integ θ' F :=
  ArtinAllFieldsProofs.KuranishiAtP.add_integ' h h' c a

theorem Scal.isDomain_W : IsDomain E.W := ArtinAllFieldsProofs.KuranishiAtP.isDomain_W E

theorem Tay.exists_ev (y : Tay E B R) [IsLocalHom y.pt] {ψ : G →* R} (c : IsCont E.Λ ψ) : ∃ φ : MC.𝔸 B G →+* R ⊗[E.κ] E.W,
    (∀ θ, integ (y.f ∘ meas θ) ψ = φ θ) ∧ (∀ b : B, φ (algebraMap _ _ b) = y.f b ⊗ₜ 1) ∧ (∀ g, φ (Iwasawa.of _ g) = ψ g ⊗ₜ 1) ∧
    ∀ ξ : G →ₜ* Multiplicative ℤ_[p], let d (θ : MC.𝔸 B G) := integ (y.f ∘ meas θ) fun g => padicIntHom p O (ξ g).toAdd • ψ g
      (∀ a b, d (a * b) = d a * φ b + φ a * d b) ∧ ∀ a, MC.Supp {g | ξ g = 1} a → d a = 0 := by
  obtain ⟨φ, h1, h2, h3⟩ := ArtinAllFieldsProofs.KuranishiAtP.exists_ringHom y c
  refine ⟨φ, h1, h2, h3, fun ξ => ?_⟩
  obtain ⟨hA, hAc, hs⟩ := ArtinAllFieldsProofs.KuranishiAtP.twist_props (E := E) ξ
  have hF : (fun g => padicIntHom p O (ξ g).toAdd • ψ g) = fun g => algebraMap O E.Λ (padicIntHom p O (ξ g).toAdd) • ψ g := rfl
  intro d
  refine ⟨fun a b => ?_, fun a ha => ?_⟩
  · show integ (y.f ∘ meas (a * b)) (fun g => padicIntHom p O (ξ g).toAdd • ψ g) =
      integ (y.f ∘ meas a) (fun g => padicIntHom p O (ξ g).toAdd • ψ g) * φ b +
        φ a * integ (y.f ∘ meas b) (fun g => padicIntHom p O (ξ g).toAdd • ψ g)
    rw [hF, ← h1, ← h1]
    exact ArtinAllFieldsProofs.KuranishiAtP.leibniz y c (fun g => algebraMap O E.Λ (padicIntHom p O (ξ g).toAdd)) hA hAc a b
  · show integ (y.f ∘ meas a) (fun g => padicIntHom p O (ξ g).toAdd • ψ g) = 0
    rw [hF]
    exact ArtinAllFieldsProofs.KuranishiAtP.supp_zero y c (fun g => algebraMap O E.Λ (padicIntHom p O (ξ g).toAdd)) hA hAc
      (s := {g | ξ g = 1}) (fun g hg => hs g hg) a ha

theorem Tay.integ_push {H : Type} [CommGroup H] [TopologicalSpace H] [IsFiniteZpModule p H] (y : Tay E B R) [IsLocalHom y.pt] (c : IsCont E.Λ F)
    (π : H →ₜ* G) (θ : MC.𝔸 B H) (g : G) :
    integ (y.f ∘ meas (Iwasawa.of _ g * Iwasawa.push _ π θ)) F = integ (y.f ∘ meas θ) fun h => F (g * π h) :=
  ArtinAllFieldsProofs.KuranishiAtP.IntegralPushforward.integ_push' y c π θ g

structure Simple (Q : Polynomial R) (α : E.Λ) : Prop where
  small : α - 1 ∈ maximalIdeal E.Λ
  root : R.r (Q.eval (algebraMap _ R α - 1)) = 0
  simple : R.r (Q.derivative.eval (algebraMap _ R α - 1)) ≠ 0

namespace Line
variable {k : Kind O D} (τ : Line k S) {χ : τ.T.LevelClassGroup →* Oˣ} (sm : IsSmall χ) {Q : Polynomial R} {α : E.Λ}
include sm

theorem existsUnique_char (h : α - 1 ∈ maximalIdeal E.Λ) {a : R} (r : R.r a = algebraMap _ _ α) : ∃! ψ : τ.T'.LevelClassGroup →* R, IsCont E.Λ ψ ∧
    (∀ g, τ.lam (τ.T'.toCl g) = 1 → ψ (τ.T'.toCl g) = algebraMap O R (χ (τ.T.toCl g))) ∧
    ψ (τ.T'.toCl (if k.dual then frob τ.q.1 else (frob τ.q.1)⁻¹)) = a := by
  have h0 : τ.lam (τ.T'.toCl (frob τ.q.1)) = Multiplicative.ofAdd 1 := by
    apply Multiplicative.toAdd.injective; rw [τ.lam_frob]; rfl
  let lamM : τ.T'.LevelClassGroup →* Multiplicative ℤ_[p] := if k.dual then τ.lam.toMonoidHom else τ.lam.toMonoidHom⁻¹
  have hlamM : ∀ c, lamM c = if k.dual then τ.lam c else (τ.lam c)⁻¹ := by
    intro c; by_cases hd : k.dual <;> simp [lamM, hd]
  have hfr : lamM (τ.T'.toCl (if k.dual then frob τ.q.1 else (frob τ.q.1)⁻¹)) = Multiplicative.ofAdd 1 := by
    rw [hlamM]; by_cases hd : k.dual <;> simp [hd, h0]
  have hlamc : Continuous lamM := by
    by_cases hd : k.dual
    · have e : lamM = τ.lam.toMonoidHom := by simp [lamM, hd]
      rw [e]; exact τ.lam.continuous
    · have e : lamM = τ.lam.toMonoidHom⁻¹ := by simp [lamM, hd]
      rw [e]; exact τ.lam.continuous.inv
  have lT : τ.T ≤ τ.T' := τ.le'.le
  let res : τ.T'.LevelClassGroup →ₜ* τ.T.LevelClassGroup := Cl.map le_rfl lT
  have hres : ∀ g, res (τ.T'.toCl g) = τ.T.toCl g := fun g => congrArg τ.T.toCl (Subtype.ext (by simp))
  refine existsUnique_of_exists_of_unique ?_ ?_
  · set fr := τ.T'.toCl (if k.dual then frob τ.q.1 else (frob τ.q.1)⁻¹) with hfr_def
    set c0 : O := (((χ (res fr))⁻¹ : Oˣ) : O) with hc0_def
    have hc0 : algebraMap O E.Λ c0 - 1 ∈ maximalIdeal E.Λ := by
      have h1 := sm (res fr)⁻¹
      rw [map_inv] at h1
      have h2 := map_nonunit (algebraMap O E.Λ) _ h1
      rwa [map_sub, map_one] at h2
    set ν := α * algebraMap O E.Λ c0 with hν_def
    have hν : ν - 1 ∈ maximalIdeal E.Λ := by
      have e : ν - 1 = (α - 1) * algebraMap O E.Λ c0 + (algebraMap O E.Λ c0 - 1) := by rw [hν_def]; ring
      rw [e]; exact Ideal.add_mem _ (Ideal.mul_mem_right _ _ h) hc0
    set t : R.S := a * algebraMap O R.S c0 with ht_def
    have ht : R.r t = algebraMap E.Λ E.κ ν := by
      rw [ht_def, map_mul, r, IsScalarTower.algebraMap_apply O E.Λ R.S, ArtinAllFieldsProofs.KuranishiAtP.residueMap_algebraMap, ← map_mul]
    obtain ⟨β, hβ1, hβc⟩ := ArtinAllFieldsProofs.KuranishiAtP.bExistsChar (p := p) E R t ν hν ht
    refine ⟨(((algebraMap O R.S).toMonoidHom.comp (Units.coeHom O)).comp (χ.comp res.toMonoidHom)) * β.comp lamM,
      ?_, ?_, ?_⟩
    · exact ArtinAllFieldsProofs.KuranishiAtP.bIsCont_mul (ArtinAllFieldsProofs.KuranishiAtP.bIsCont_chi E R χ sm res res.continuous) (hβc lamM hlamc)
    · intro g hg
      have e : lamM (τ.T'.toCl g) = 1 := by rw [hlamM, hg]; simp
      simp [e, hres]
    · show algebraMap O R.S (χ (res fr) : O) * β (lamM fr) = a
      rw [hfr, hβ1, ht_def, hc0_def, mul_left_comm, ← map_mul, Units.mul_inv, map_one, mul_one]
  · rintro ψ₁ ψ₂ ⟨c₁, k₁, f₁⟩ ⟨c₂, k₂, f₂⟩
    refine ArtinAllFieldsProofs.KuranishiAtP.bChar_unique (p := p) τ.lam _ ?_ ψ₁ ψ₂ c₁ c₂ ?_ (f₁.trans f₂.symm)
    · by_cases hd : k.dual <;> simp [hd, h0]
    · intro c hc
      obtain ⟨g, rfl⟩ : ∃ g, τ.T'.toCl g = c := QuotientGroup.mk'_surjective _ c
      rw [k₁ g hc, k₂ g hc]

theorem twist_eq_iff (s : Simple Q α) (ψ : τ.T'.LevelClassGroup →* R) : τ.twist χ Q α = ψ ↔ IsCont E.Λ ψ ∧
    (∀ g, τ.lam (τ.T'.toCl g) = 1 → ψ (τ.T'.toCl g) = algebraMap O R (χ (τ.T.toCl g))) ∧
    let a := ψ (τ.T'.toCl (if k.dual then frob τ.q.1 else (frob τ.q.1)⁻¹)); Q.IsRoot (a - 1) ∧ R.r a = algebraMap _ _ α := by
  have ex : ∃ ψ : τ.T'.LevelClassGroup →* R, IsCont E.Λ ψ ∧
      (∀ g, τ.lam (τ.T'.toCl g) = 1 → ψ (τ.T'.toCl g) = algebraMap O R (χ (τ.T.toCl g))) ∧
      let a := ψ (τ.T'.toCl (if k.dual then frob τ.q.1 else (frob τ.q.1)⁻¹)); Q.IsRoot (a - 1) ∧ R.r a = algebraMap _ _ α := by
    obtain ⟨b, hb, hbr⟩ := ArtinAllFieldsProofs.KuranishiAtP.artinInducedLFunctionRoots_hensel R Q (algebraMap _ R α - 1) s.root s.simple
    have hα : R.r (algebraMap E.Λ R.S α) = algebraMap E.Λ E.κ α := by
      rw [IsScalarTower.algebraMap_apply E.Λ E.κ R.S, R.r.commutes]; rfl
    have r : R.r (b + 1) = algebraMap E.Λ E.κ α := by
      rw [map_add, hbr, map_sub, map_one, hα, sub_add_cancel]
    obtain ⟨ψ, ⟨h1, h2, h3⟩, -⟩ := τ.existsUnique_char sm s.small r
    refine ⟨ψ, h1, h2, ?_, ?_⟩
    · show Q.IsRoot (ψ _ - 1); rw [h3, add_sub_cancel_right]; exact hb
    · show R.r (ψ _) = _; rw [h3]; exact r
  have tw := Classical.epsilon_spec ex
  constructor
  · rintro rfl; exact tw
  · rintro ⟨h1, h2, h3, h4⟩
    obtain ⟨t1, t2, t3, t4⟩ := tw
    have hr : R.r (Classical.epsilon (fun ψ : τ.T'.LevelClassGroup →* R => IsCont E.Λ ψ ∧
        (∀ g, τ.lam (τ.T'.toCl g) = 1 → ψ (τ.T'.toCl g) = algebraMap O R (χ (τ.T.toCl g))) ∧
        let a := ψ (τ.T'.toCl (if k.dual then frob τ.q.1 else (frob τ.q.1)⁻¹)); Q.IsRoot (a - 1) ∧ R.r a = algebraMap _ _ α)
          (τ.T'.toCl (if k.dual then frob τ.q.1 else (frob τ.q.1)⁻¹)) - 1) = R.r (algebraMap _ R α - 1) := by
      have hα : R.r (algebraMap E.Λ R.S α) = algebraMap E.Λ E.κ α := by
        rw [IsScalarTower.algebraMap_apply E.Λ E.κ R.S, R.r.commutes]; rfl
      rw [map_sub, map_sub, t4, map_one, hα]
    have e := ArtinAllFieldsProofs.KuranishiAtP.artinInducedLFunctionRoots_unique R Q t3 h3 (by rw [map_sub, map_sub, t4, h4])
      (by rw [ArtinAllFieldsProofs.KuranishiAtP.residueMap_eval_congr R _ hr]; exact s.simple)
    exact (τ.existsUnique_char sm s.small h4).unique ⟨t1, t2, sub_left_inj.mp e⟩ ⟨h1, h2, rfl⟩

theorem ratio_map (s : Simple Q α) {θ} (h : IsMeas θ) (f : R →ₐ[E.κ] R') :
    τ.ratio χ (f ∘ θ) (Q.map f) α = f.toLinearMap.rTensor _ (τ.ratio χ θ Q α) ∧
      (IsUnit (τ.der χ (f ∘ θ) (Q.map f) α τ.lam) ↔ IsUnit (τ.der χ θ Q α τ.lam)) := by
  have hfΛ : ∀ c : E.Λ, f (algebraMap E.Λ R c) = algebraMap E.Λ R' c := by
    intro c; rw [IsScalarTower.algebraMap_apply E.Λ E.κ R.S, IsScalarTower.algebraMap_apply E.Λ E.κ R'.S, f.commutes]
  have hfO : ∀ c : O, f (algebraMap O R c) = algebraMap O R' c := by
    intro c; rw [IsScalarTower.algebraMap_apply O E.Λ R.S, IsScalarTower.algebraMap_apply O E.Λ R'.S, hfΛ]
  have hx : algebraMap _ R' α - 1 = f (algebraMap _ R α - 1) := by rw [map_sub, map_one, hfΛ]
  have key : ∀ (P : Polynomial R.S) (x : R.S), (P.map (f : R.S →+* R'.S)).eval (f x) = f (P.eval x) := by
    intro P x; rw [Polynomial.eval_map]; exact Polynomial.eval₂_at_apply (f : R.S →+* R'.S) x
  have s' : Simple (Q.map (f : R →+* R')) α := by
    refine ⟨s.small, ?_, ?_⟩
    · rw [hx, key, ArtinAllFieldsProofs.KuranishiAtP.residueMap_algHom]; exact s.root
    · rw [Polynomial.derivative_map, hx, key, ArtinAllFieldsProofs.KuranishiAtP.residueMap_algHom]
      exact s.simple
  have tw : τ.twist χ (Q.map (f : R →+* R')) α = (f : R →+* R').toMonoidHom.comp (τ.twist χ Q α) := by
    obtain ⟨t1, t2, t3, t4⟩ := (τ.twist_eq_iff sm s _).mp rfl
    refine (τ.twist_eq_iff sm s' _).mpr ⟨?_, ?_, ?_, ?_⟩
    · exact ArtinAllFieldsProofs.KuranishiAtP.bIsCont_map (f.toLinearMap.restrictScalars E.Λ) t1
    · intro g hg
      simp only [MonoidHom.comp_apply, RingHom.toMonoidHom_eq_coe, MonoidHom.coe_coe, RingHom.coe_coe]
      rw [t2 g hg, hfO]
    · simp only [MonoidHom.comp_apply, RingHom.toMonoidHom_eq_coe, MonoidHom.coe_coe, RingHom.coe_coe]
      have := t3.map (f := (f : R →+* R'))
      rwa [map_sub, map_one] at this
    · simp only [MonoidHom.comp_apply, RingHom.toMonoidHom_eq_coe, MonoidHom.coe_coe, RingHom.coe_coe]
      show R'.r (f _) = _
      rw [ArtinAllFieldsProofs.KuranishiAtP.residueMap_algHom]; exact t4
  have hder : ∀ ξ : τ.T'.LevelClassGroup →ₜ* Multiplicative ℤ_[p],
      τ.der χ (f ∘ θ) (Q.map (f : R →+* R')) α ξ = f.toLinearMap.rTensor _ (τ.der χ θ Q α ξ) := by
    intro ξ
    obtain ⟨t1, -⟩ := (τ.twist_eq_iff sm s _).mp rfl
    have c : IsCont E.Λ (fun g => padicIntHom p O (ξ g).toAdd • τ.twist χ Q α g) := by
      have := ArtinAllFieldsProofs.KuranishiAtP.bIsCont_smul t1 (fun g => algebraMap O E.Λ (padicIntHom p O (ξ g).toAdd))
        (ArtinAllFieldsProofs.KuranishiAtP.bZp_cont (O := O) (fun g => (ξ g).toAdd) (continuous_toAdd.comp ξ.continuous))
      simpa only [algebraMap_smul] using this
    have e := h.integ_map c f
    unfold Line.der
    rw [← e, tw]
    congr 1
    funext g
    simp only [Function.comp_apply, MonoidHom.comp_apply, RingHom.toMonoidHom_eq_coe, MonoidHom.coe_coe,
      RingHom.coe_coe, Algebra.smul_def, map_mul, hfO]
  have hu := ArtinAllFieldsProofs.KuranishiAtP.bUnit_map f (τ.der χ θ Q α τ.lam)
  refine ⟨?_, by rw [hder]; exact hu⟩
  have hu' : IsUnit (Algebra.TensorProduct.map f (AlgHom.id E.κ E.W) (τ.der χ θ Q α τ.lam)) ↔
      IsUnit (τ.der χ θ Q α τ.lam) := by rw [ArtinAllFieldsProofs.KuranishiAtP.tensorProduct_map_id_eq_rTensor]; exact hu
  unfold Line.ratio
  rw [hder, hder]
  simp only [← ArtinAllFieldsProofs.KuranishiAtP.tensorProduct_map_id_eq_rTensor]
  rw [map_mul, ArtinAllFieldsProofs.KuranishiAtP.bInv_map _ _ hu']

theorem der_Xi (y : Tay E B R) [IsLocalHom y.pt] {ρ : MatRep D.K.G (Fin (n + 1)) B} (h : MC.Small τ.T ρ) {x : D.K.G → Mat n R}
    (e : ∀ g, (ρ g).map y.f = k.rep x g) (s : Simple (x (frob τ.q.1) - 1).charpoly α) :
    let Q := (x (frob τ.q.1) - 1).charpoly; let θ := y.f ∘ meas (MC.Xi D.B k.t ((algebraMap O B).comp k.j) ρ τ.T')
    integ θ (τ.twist χ Q α) = 0 ∧ ∃ u, IsUnit u ∧ ∀ ξ : τ.T'.LevelClassGroup →ₜ* Multiplicative ℤ_[p], τ.der χ (k.KuriharaMeasure τ.T' x) Q α ξ = u * τ.der χ θ Q α ξ := by
  have ts := ArtinAllFieldsProofs.KuranishiAtP.c3_twist_spec (χ := χ) τ (Matrix.charpoly_monic _) s.root s.simple
    (fun r => (existsUnique_char τ sm s.small r).exists)
  exact ⟨ArtinAllFieldsProofs.KuranishiAtP.c3_integ_twist τ y h e ts, ArtinAllFieldsProofs.KuranishiAtP.c3_der_unit τ y h e ts⟩

variable {τ} {x : Tay E (PlainUniversalRingEmpty O D n) R} [IsLocalHom x.pt] (l : plainSolutionIdeal O 0 D.F S ≤ x.ker) (fit : τ.Fits χ x.pt α)
include l fit

theorem Γ_map (f : R →ₐ[E.κ] R') : τ.Γ χ (x.map f).sol.mat α = f.toLinearMap.rTensor _ (τ.Γ χ x.sol.mat α) := by
  have lT : S ≤ τ.T := le_sup_right.trans τ.le.le
  obtain ⟨B, _, _, _, _, y, _, ρ, hρ, e, ef⟩ := ArtinAllFieldsProofs.KuranishiAtP.c3_pair k lT τ.ne x l
  obtain ⟨s1, s2, s3⟩ := ArtinAllFieldsProofs.KuranishiAtP.c3_simple τ x fit
  have s : Simple (x.sol.mat (frob τ.q.1) - 1).charpoly α := ⟨s1, s2, s3⟩
  haveI : IsLocalHom (x.map f).pt := inferInstanceAs (IsLocalHom x.pt)
  obtain ⟨t1, t2, t3⟩ := ArtinAllFieldsProofs.KuranishiAtP.c3_simple τ (x.map f) fit
  have s' : Simple ((x.map f).sol.mat (frob τ.q.1) - 1).charpoly α := ⟨t1, t2, t3⟩
  haveI : IsLocalHom (y.map f).pt := inferInstanceAs (IsLocalHom y.pt)
  obtain ⟨-, u, hu, hd⟩ := der_Xi τ sm y hρ e s
  obtain ⟨-, u', hu', hd'⟩ := der_Xi τ sm (y.map f) hρ (ef f) s'
  have hQ : ((x.map f).sol.mat (frob τ.q.1) - 1).charpoly = (x.sol.mat (frob τ.q.1) - 1).charpoly.map (f : R →+* R') := by
    rw [show ((x.map f).sol.mat (frob τ.q.1)) = (x.sol.mat (frob τ.q.1)).map (f : R →+* R') from ArtinAllFieldsProofs.KuranishiAtP.c3_tay_map_mat x f _,
      ← ArtinAllFieldsProofs.KuranishiAtP.c3_map_sub_one, Matrix.charpoly_map]
  unfold Line.Γ
  rw [ArtinAllFieldsProofs.KuranishiAtP.c3_ratio_congr τ hu' hd', ArtinAllFieldsProofs.KuranishiAtP.c3_ratio_congr τ hu hd, hQ]
  exact (ratio_map τ sm s (Tay.isMeas y _) f).1

theorem Γ_sub (j : Fin n) (t : x.sol.t j = 0) (r : IsRoot τ.q ((x.pt.comp (subSolutionHom O D n 0 j)).comp (plainDataHom O D j)) α) :
    τ.Fits χ (x.pt.comp (subSolutionHom O D n 0 j)) α ∧ τ.Γ χ x.sol.mat α = τ.Γ χ (x.comp (subSolutionHom O D n 0 j)).sol.mat α := by
  have hk : j.1 ≤ n := j.2.le
  have lT : S ≤ τ.T := le_sup_right.trans τ.le.le
  have l' : τ.T ≤ τ.T' := τ.le'.le
  obtain ⟨B, _, _, _, _, y, _, ρ, ρ₁, hρ, hρ₁, e, eS, ef, ef₁, split⟩ := ArtinAllFieldsProofs.KuranishiAtP.c3_sub_family k lT τ.ne x l j t
  obtain ⟨s1, s2, s3⟩ := ArtinAllFieldsProofs.KuranishiAtP.c3_simple τ x fit
  have sF : Simple (x.sol.mat (frob τ.q.1) - 1).charpoly α := ⟨s1, s2, s3⟩
  have sepS := ArtinAllFieldsProofs.KuranishiAtP.c3_sep_sub x j t (frob τ.q.1) fit.out.1
  obtain ⟨u2, u3⟩ := ArtinAllFieldsProofs.KuranishiAtP.simple_residual_root_charpoly τ (x.comp (subSolutionHom O D n 0 j)) r sepS
  have sS : Simple ((x.comp (subSolutionHom O D n 0 j)).sol.mat (frob τ.q.1) - 1).charpoly α := ⟨s1, u2, u3⟩
  have tsS := ArtinAllFieldsProofs.KuranishiAtP.c3_twist_spec (χ := χ) τ (Matrix.charpoly_monic _) sS.root sS.simple
    (fun h => (existsUnique_char τ sm sS.small h).exists)
  have tw : τ.twist χ (x.sol.mat (frob τ.q.1) - 1).charpoly α =
      τ.twist χ ((x.comp (subSolutionHom O D n 0 j)).sol.mat (frob τ.q.1) - 1).charpoly α := by
    rw [twist_eq_iff τ sm sF]
    obtain ⟨c, hl, hr, hres⟩ := tsS
    obtain ⟨P, hP⟩ := ArtinAllFieldsProofs.KuranishiAtP.c3_Q_dvd x j t (frob τ.q.1)
    exact ⟨c, hl, by rw [hP]; exact Polynomial.root_mul_right_of_isRoot _ hr, hres⟩
  obtain ⟨h0F, uF, huF, hdF⟩ := der_Xi τ sm y hρ e sF
  obtain ⟨h0S, uS, huS, hdS⟩ := der_Xi τ sm y hρ₁ eS sS
  obtain ⟨Z, assoc⟩ := split τ.T' l' ((algebraMap O B).comp k.j)
  obtain ⟨θ', -, leib⟩ := ArtinAllFieldsProofs.KuranishiAtP.c3_der_split' (E := E) assoc
  have cS := tsS.1
  have hv := ArtinAllFieldsProofs.KuranishiAtP.c3_der_leib τ y (leib y cS h0S)
  have hQ : ∀ θ, τ.ratio χ θ (x.sol.mat (frob τ.q.1) - 1).charpoly α =
      τ.ratio χ θ ((x.comp (subSolutionHom O D n 0 j)).sol.mat (frob τ.q.1) - 1).charpoly α := fun θ => by
    unfold Line.ratio Line.der
    rw [tw]
  let rr : R →ₐ[E.κ] E.pt := R.r
  haveI : IsLocalHom (x.map rr).pt := inferInstanceAs (IsLocalHom x.pt)
  haveI : IsLocalHom (y.map rr).pt := inferInstanceAs (IsLocalHom y.pt)
  have ept : ((uP O D Empty n).map fun a => algebraMap E.Λ E.pt (x.pt a)) = (x.map rr).sol := by
    show Pl.map ⇑((algebraMap E.Λ E.κ).comp (x.pt : PlainUniversalRingEmpty O D n →+* E.Λ)) (uP O D Empty n) = _
    exact Pl.co_inj.2 fun a => by rw [Pl.co_map, Tay.sol, Pl.co_map]; exact (x.res _).symm
  have eptS : ((uP O D Empty j).map fun a => algebraMap E.Λ E.pt ((x.pt.comp (subSolutionHom O D n 0 j)) a)) =
      ((x.map rr).comp (subSolutionHom O D n 0 j)).sol := by
    show Pl.map ⇑((algebraMap E.Λ E.κ).comp ((x.pt.comp (subSolutionHom O D n 0 j)) : PlainUniversalRingEmpty O D j →+* E.Λ)) (uP O D Empty j) = _
    exact Pl.co_inj.2 fun a => by rw [Pl.co_map, Tay.sol, Pl.co_map]; exact (x.res _).symm
  obtain ⟨p1, p2, p3⟩ := ArtinAllFieldsProofs.KuranishiAtP.c3_simple τ (x.map rr) fit
  have sFp : Simple ((x.map rr).sol.mat (frob τ.q.1) - 1).charpoly α := ⟨p1, p2, p3⟩
  obtain ⟨q2, q3⟩ := ArtinAllFieldsProofs.KuranishiAtP.simple_residual_root_charpoly τ ((x.map rr).comp (subSolutionHom O D n 0 j)) r sepS
  have sSp : Simple (((x.map rr).comp (subSolutionHom O D n 0 j)).sol.mat (frob τ.q.1) - 1).charpoly α := ⟨s1, q2, q3⟩
  have tsSp := ArtinAllFieldsProofs.KuranishiAtP.c3_twist_spec (χ := χ) τ (Matrix.charpoly_monic _) sSp.root sSp.simple
    (fun h => (existsUnique_char τ sm sSp.small h).exists)
  have tp : (x.map rr).sol.t j = 0 := by
    show rr (x.sol.t j) = 0
    rw [t, map_zero]
  have twp : τ.twist χ ((x.map rr).sol.mat (frob τ.q.1) - 1).charpoly α =
      τ.twist χ (((x.map rr).comp (subSolutionHom O D n 0 j)).sol.mat (frob τ.q.1) - 1).charpoly α := by
    rw [twist_eq_iff τ sm sFp]
    obtain ⟨c, hl, hr, hres⟩ := tsSp
    obtain ⟨P, hP⟩ := ArtinAllFieldsProofs.KuranishiAtP.c3_Q_dvd (x.map rr) j tp (frob τ.q.1)
    exact ⟨c, hl, by rw [hP]; exact Polynomial.root_mul_right_of_isRoot _ hr, hres⟩
  obtain ⟨-, uFp, huFp, hdFp⟩ := der_Xi τ sm (y.map rr) hρ (ef rr) sFp
  obtain ⟨h0Sp, localUnipotentRadicalSp, huSp, hdSp⟩ := der_Xi τ sm (y.map rr) hρ₁ (ef₁ rr) sSp
  have cSp := tsSp.1
  have hvp := ArtinAllFieldsProofs.KuranishiAtP.c3_der_leib τ (y.map rr) (leib (y.map rr) cSp h0Sp)
  have hQp : ∀ θ ξ, τ.der χ θ ((x.map rr).sol.mat (frob τ.q.1) - 1).charpoly α ξ =
      τ.der χ θ (((x.map rr).comp (subSolutionHom O D n 0 j)).sol.mat (frob τ.q.1) - 1).charpoly α ξ := fun θ ξ => by
    unfold Line.der
    rw [twp]
  have u0 := fit.out.2
  simp only at u0
  rw [ept, hdFp, hQp, hvp] at u0
  have uv : IsUnit (integ ((y.map rr).f ∘ meas θ') (τ.twist χ (((x.map rr).comp (subSolutionHom O D n 0 j)).sol.mat (frob τ.q.1) - 1).charpoly α)) :=
    isUnit_of_mul_isUnit_left (isUnit_of_mul_isUnit_right u0)
  have ud := isUnit_of_mul_isUnit_right (isUnit_of_mul_isUnit_right u0)
  have vunit : IsUnit (integ (y.f ∘ meas θ') (τ.twist χ ((x.comp (subSolutionHom O D n 0 j)).sol.mat (frob τ.q.1) - 1).charpoly α)) := by
    have twmap : τ.twist χ (((x.map rr).comp (subSolutionHom O D n 0 j)).sol.mat (frob τ.q.1) - 1).charpoly α =
        rr.toRingHom.toMonoidHom.comp (τ.twist χ ((x.comp (subSolutionHom O D n 0 j)).sol.mat (frob τ.q.1) - 1).charpoly α) := by
      rw [twist_eq_iff τ sm sSp]
      obtain ⟨c, hl, hr, hres⟩ := tsS
      have hQS : (((x.map rr).comp (subSolutionHom O D n 0 j)).sol.mat (frob τ.q.1) - 1).charpoly =
          ((x.comp (subSolutionHom O D n 0 j)).sol.mat (frob τ.q.1) - 1).charpoly.map rr.toRingHom := by
        rw [show ((x.map rr).comp (subSolutionHom O D n 0 j)).sol.mat (frob τ.q.1) = ((x.comp (subSolutionHom O D n 0 j)).map rr).sol.mat (frob τ.q.1) from rfl,
          ArtinAllFieldsProofs.KuranishiAtP.c3_tay_map_mat, ← ArtinAllFieldsProofs.KuranishiAtP.c3_map_sub_one, Matrix.charpoly_map]
        rfl
      refine ⟨ArtinAllFieldsProofs.KuranishiAtP.c3_isCont_comp rr c, fun g hg => ?_, ?_⟩
      · rw [MonoidHom.comp_apply, hl g hg]
        exact ArtinAllFieldsProofs.KuranishiAtP.c3_res_commutes rr _
      · intro a
        refine ⟨?_, hres⟩
        rw [hQS]
        have h1 := hr.map (f := rr.toRingHom)
        rwa [map_sub, map_one] at h1
    apply ArtinAllFieldsProofs.KuranishiAtP.c3_unit_lift'
    have im := IsMeas.integ_map (Tay.isMeas y θ') cS rr
    rw [twmap] at uv
    have h2 : IsUnit (rr.toLinearMap.rTensor _ (integ (y.f ∘ meas θ') (τ.twist χ ((x.comp (subSolutionHom O D n 0 j)).sol.mat (frob τ.q.1) - 1).charpoly α))) := by
      rw [← im]
      exact uv
    exact h2
  refine ⟨⟨r, sepS, ?_⟩, ?_⟩
  · simp only
    rw [eptS, hdSp]
    exact huSp.mul ud
  unfold Line.Γ
  rw [ArtinAllFieldsProofs.KuranishiAtP.c3_ratio_congr τ huF hdF, ArtinAllFieldsProofs.KuranishiAtP.c3_ratio_congr τ huS hdS, hQ, ArtinAllFieldsProofs.KuranishiAtP.c3_ratio_congr τ vunit hv]

omit l fit in
theorem minor_eq {R' : ArtinLocalAlgebra E'.κ} (y' : Tay E' B R') (y : Tay E B R) [IsLocalHom y'.pt] [IsLocalHom y.pt] (le : y'.ker ≤ y.ker) {Q : Polynomial B}
    (d : Q.IsDistinguishedAt (maximalIdeal B)) (sp : (Q.map y'.pt.toRingHom).Splits) (θ θ' : MC.𝔸 B τ.T'.LevelClassGroup) (s : Simple (Q.map y.f.toRingHom) α) :
    let M {E : Scal O} {R} (y : Tay E B R) (α) := let d (θ : MC.𝔸 B τ.T'.LevelClassGroup) := τ.der χ (y.f ∘ meas θ) (Q.map y.f.toRingHom) α
      d θ τ.ξ * d θ' τ.lam = d θ' τ.ξ * d θ τ.lam
    (∀ α', (Q.map y'.pt.toRingHom).IsRoot (α' - 1) → Simple (Q.map y'.f.toRingHom) α' ∧ M y' α') → M y α := by
  intro M hyp
  obtain ⟨Ψ, hΨ, hχ, hf⟩ := ArtinAllFieldsProofs.KuranishiAtP.minor_twist τ sm d
  obtain ⟨J, hJ⟩ := ArtinAllFieldsProofs.KuranishiAtP.minor_der τ χ d Ψ hΨ hχ hf
  obtain ⟨z, hz⟩ := ArtinAllFieldsProofs.KuranishiAtP.minor_poly (A := MC.𝕆 B) d (J θ τ.ξ) (J θ' τ.lam) (J θ' τ.ξ) (J θ τ.lam)
  have one_cont : ∀ {E₀ : Scal O} {R₀ : ArtinLocalAlgebra E₀.κ}, IsCont E₀.Λ ⇑(1 : τ.T'.LevelClassGroup →* R₀) := by
    intro E₀ R₀
    refine ⟨Submodule.span E₀.Λ {1}, Submodule.fg_span_singleton _, fun _ => Submodule.subset_span (by simp),
      fun n t => Filter.Eventually.of_forall fun t' => by simp⟩
  have rho : ∀ {E₀ : Scal O} {R₀ : ArtinLocalAlgebra E₀.κ} (y₀ : Tay E₀ B R₀) [IsLocalHom y₀.pt], ∃ ρ : MC.𝕆 B →+* R₀ ⊗[E₀.κ] E₀.W,
      (∀ x, HasCoeff (ρ x) fun k => y₀.f (MC.𝕆.coeff k x)) ∧ ∀ (c : B) x, ρ (c • x) = y₀.f c • ρ x := by
    intro E₀ R₀ y₀ _
    obtain ⟨φ, hφ, -⟩ := y₀.exists_ev (one_cont (E₀ := E₀) (R₀ := R₀))
    exact ArtinAllFieldsProofs.KuranishiAtP.minor_rho y₀ φ hφ
  have expand : ∀ {E₀ : Scal O} {R₀ : ArtinLocalAlgebra E₀.κ} (y₀ : Tay E₀ B R₀) [IsLocalHom y₀.pt] (α₀ : E₀.Λ)
      (_ : Simple (Q.map y₀.f.toRingHom) α₀) (ρ : MC.𝕆 B →+* R₀ ⊗[E₀.κ] E₀.W),
      (∀ x, HasCoeff (ρ x) fun k => y₀.f (MC.𝕆.coeff k x)) → (∀ (c : B) x, ρ (c • x) = y₀.f c • ρ x) →
      (Q.map y₀.f.toRingHom).IsRoot (τ.twist χ (Q.map y₀.f.toRingHom) α₀ (τ.T'.toCl (if k.dual then frob τ.q.1 else (frob τ.q.1)⁻¹)) - 1) ∧
      R₀.r (τ.twist χ (Q.map y₀.f.toRingHom) α₀ (τ.T'.toCl (if k.dual then frob τ.q.1 else (frob τ.q.1)⁻¹))) = algebraMap _ _ α₀ ∧
      τ.der χ (y₀.f ∘ meas θ) (Q.map y₀.f.toRingHom) α₀ τ.ξ * τ.der χ (y₀.f ∘ meas θ') (Q.map y₀.f.toRingHom) α₀ τ.lam -
        τ.der χ (y₀.f ∘ meas θ') (Q.map y₀.f.toRingHom) α₀ τ.ξ * τ.der χ (y₀.f ∘ meas θ) (Q.map y₀.f.toRingHom) α₀ τ.lam =
      ∑ i ∈ Finset.range Q.natDegree, (τ.twist χ (Q.map y₀.f.toRingHom) α₀ (τ.T'.toCl (if k.dual then frob τ.q.1 else (frob τ.q.1)⁻¹)) - 1) ^ i • ρ (z i) := by
    intro E₀ R₀ y₀ _ α₀ s₀ ρ hρ hρs
    obtain ⟨-, -, hr, hres⟩ := (twist_eq_iff τ sm s₀ (τ.twist χ _ α₀)).mp rfl
    have uniq : ∀ ψ : τ.T'.LevelClassGroup →* R₀, IsCont E₀.Λ ψ →
        (∀ g, τ.lam (τ.T'.toCl g) = 1 → ψ (τ.T'.toCl g) = algebraMap O R₀ (χ (τ.T.toCl g))) →
        ψ (τ.T'.toCl (if k.dual then frob τ.q.1 else (frob τ.q.1)⁻¹)) = τ.twist χ (Q.map y₀.f.toRingHom) α₀ (τ.T'.toCl (if k.dual then frob τ.q.1 else (frob τ.q.1)⁻¹)) → τ.twist χ (Q.map y₀.f.toRingHom) α₀ = ψ := by
      intro ψ hc hχψ hv
      refine (twist_eq_iff τ sm s₀ ψ).mpr ⟨hc, hχψ, ?_⟩
      simp only [hv]
      exact ⟨hr, hres⟩
    refine ⟨hr, hres, ?_⟩
    have hd := hJ y₀ α₀ ρ hρ s₀.small hr hres uniq
    rw [hd θ τ.ξ, hd θ' τ.lam, hd θ' τ.ξ, hd θ τ.lam]
    exact hz y₀.f.toRingHom ρ hρs _ hr
  obtain ⟨ρ, hρ, hρs⟩ := rho y
  obtain ⟨ρ', hρ', hρs'⟩ := rho y'
  have hv := ArtinAllFieldsProofs.KuranishiAtP.minor_interp y' d sp (fun α' => τ.twist χ (Q.map y'.f.toRingHom) α' (τ.T'.toCl (if k.dual then frob τ.q.1 else (frob τ.q.1)⁻¹)))
    (fun α' h => by
      obtain ⟨s', -⟩ := hyp α' h
      obtain ⟨hr', hres', -⟩ := expand y' α' s' ρ' hρ' hρs'
      exact ⟨hr', hres', s'.simple⟩)
    (fun i => ρ' (z i))
    (fun α' h => by
      obtain ⟨s', hM⟩ := hyp α' h
      obtain ⟨-, -, he⟩ := expand y' α' s' ρ' hρ' hρs'
      exact he.symm.trans (sub_eq_zero.mpr hM))
  have hz0 : ∀ i < Q.natDegree, ρ (z i) = 0 := by
    intro i hi
    have h0 := hρ' (z i)
    rw [show ρ' (z i) = 0 from hv i hi] at h0
    have hc := ArtinAllFieldsProofs.KuranishiAtP.hasCoeff_zero_right h0
    apply ArtinAllFieldsProofs.KuranishiAtP.hasCoeff_zero
    have h1 : (fun k => y.f (MC.𝕆.coeff k (z i))) = 0 := by
      funext k
      have hk : y'.f (MC.𝕆.coeff k (z i)) = 0 := congrFun hc k
      exact (RingHom.mem_ker).mp (le ((RingHom.mem_ker).mpr hk))
    simpa [h1] using hρ (z i)
  obtain ⟨-, -, he⟩ := expand y α s ρ hρ hρs
  exact sub_eq_zero.mp (he.trans (Finset.sum_eq_zero fun i hi => by rw [hz0 i (Finset.mem_range.mp hi), smul_zero]))

end Line

end ArtinAllFields.EF.LocalAtP
