import Gln.ArtinConjecture.GaloisFields.Statements.FundamentalChain.CoveringAndTranslation
import Gln.ArtinConjecture.GaloisFields.Statements.ChainIndependence.Independence
set_option autoImplicit false
open NumberField Matrix MeasureTheory
open scoped Classical ComplexOrder
noncomputable section
namespace ArtinGalois.FundamentalChainPullback
open ArtinGalois.Z ArtinGalois.FundamentalChainEigenclass ArtinGalois.FundamentalChainRealization ArtinSoluble
variable {K : Type} [Field K] [NumberField K] {N : ℕ}

abbrev IsCMType₂ (Φ : Finset (K →+* ℂ)) : Prop := ∀ σ, σ ∈ Φ ↔ (starRingEnd ℂ).comp σ ∉ Φ

section types
variable {Φ Ψ : Finset (K →+* ℂ)} (h : IsCMType₂ Φ) (h' : IsCMType₂ Ψ)

theorem starRingEnd_comp_starRingEnd_comp (σ : K →+* ℂ) : (starRingEnd ℂ).comp ((starRingEnd ℂ).comp σ) = σ :=
  RingHom.ext fun x => Complex.conj_conj _

def tau (s : Ψ) : Φ :=
  if m : s.1 ∈ Φ then ⟨s.1, m⟩
  else ⟨(starRingEnd ℂ).comp s.1, by_contra fun k => m ((h s.1).2 k)⟩

theorem tau_mem (h' : IsCMType₂ Ψ) (s : Ψ) : (tau h s).1 ∈ Ψ ↔ s.1 ∈ Φ := by
  unfold tau
  split
  next m => simp [m, s.2]
  next m => simp [m, (h' s.1).1 s.2]

theorem tau_tau (s : Ψ) : tau h' (tau h s) = s := by
  apply Subtype.ext
  by_cases m : s.1 ∈ Φ
  · have hm := (tau_mem h h' s).2 m
    simp only [tau, dif_pos m, dif_pos hm]
    simp [s.2]
  · have k := (h' s.1).1 s.2
    simp only [tau, dif_neg m]
    simp [k, starRingEnd_comp_starRingEnd_comp]

def tauEquiv : Ψ ≃ Φ := ⟨tau h, tau h', tau_tau h h', tau_tau h' h⟩

def ec (p : Ψ × Fin N × Fin N) : Φ × Fin N × Fin N :=
  if p.1.1 ∈ Φ then (tau h p.1, p.2.1, p.2.2) else (tau h p.1, p.2.2, p.2.1)

theorem ec_ec_cancel (p : Ψ × Fin N × Fin N) : ec h' (ec h p) = p := by
  obtain ⟨s, a, b⟩ := p
  by_cases m : s.1 ∈ Φ
  · simp [ec, m, tau_mem h h' s, tau_tau h h' s]
  · simp [ec, m, tau_mem h h' s, tau_tau h h' s]

def ecE : Ψ × Fin N × Fin N ≃ Φ × Fin N × Fin N := ⟨ec h, ec h', ec_ec_cancel h h', ec_ec_cancel h' h⟩

def sgn {d d' : ℕ} (o : Fin d ≃ Φ × Fin N × Fin N) (o' : Fin d' ≃ Ψ × Fin N × Fin N) : ℤˣ :=
  Equiv.Perm.sign ((o'.trans ((ecE h h').trans o.symm)).trans
    (finCongr (Fin.equiv_iff_eq.1 ⟨o'.trans ((ecE h h').trans o.symm)⟩).symm))

def cj (Φ : Finset (K →+* ℂ)) (s : Ψ) : ℂ →+* ℂ := if s.1 ∈ Φ then RingHom.id ℂ else starRingEnd ℂ

theorem conjOutsideType_re (s : Ψ) (z : ℂ) : (cj Φ s z).re = z.re := by unfold cj; split <;> simp

theorem conjOutsideType_star (s : Ψ) (z : ℂ) : cj Φ s (star z) = star (cj Φ s z) := by unfold cj; split <;> simp

theorem cj_comp_tau (s : Ψ) : (cj Φ s).comp (tau h s).1 = s.1 := by
  by_cases m : s.1 ∈ Φ
  · simp [cj, tau, m]
  · simp [cj, tau, m, starRingEnd_comp_starRingEnd_comp]

end types

variable (X Y : Setup K N)

def phi : X.H ≃ₗ[ℝ] Y.H where
  toFun x s a b := x (ec X.typ (s, a, b)).1 (ec X.typ (s, a, b)).2.1 (ec X.typ (s, a, b)).2.2
  invFun x s a b := x (ec Y.typ (s, a, b)).1 (ec Y.typ (s, a, b)).2.1 (ec Y.typ (s, a, b)).2.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv x := by funext s a b; simp [ec_ec_cancel Y.typ X.typ]
  right_inv x := by funext s a b; simp [ec_ec_cancel X.typ Y.typ]

theorem card_Φ' (X Y : Setup K N) : Fintype.card Y.Φ = Fintype.card X.Φ := Fintype.card_congr (tauEquiv X.typ Y.typ)
theorem card_eq (X Y : Setup K N) : Fintype.card Y.ι = Fintype.card X.ι := by
  simp only [Setup.ι, Fintype.card_prod, card_Φ' X Y]
def lift (X Y : Setup K N) (σ : Fin (Fintype.card X.ι) → X.Z) (x : FiniteAdelicGeneralLinear₂ K N ⧸ Y.U) :
    Fin (Fintype.card Y.ι) → Y.Z := fun i => (phi X Y (σ (Fin.cast (card_eq X Y) i)).1, x)
def pullbackChain (X Y : Setup K N) (ch : (Fin (Fintype.card X.ι) → X.Z) →₀ ℤ) :
    (Fin (Fintype.card Y.ι) → Y.Z) →₀ ℤ :=
  ch.sum fun σ n => ∑ᶠ x : FiniteAdelicGeneralLinear₂ K N ⧸ Y.U,
    if (X.tag σ).out⁻¹ * x.out ∈ X.U then Finsupp.single (lift X Y σ x) n else 0
def pbL (X Y : Setup K N) (L : X.Z → GL (Fin N) K) : Y.Z → GL (Fin N) K :=
  fun z => L (phi Y X z.1, (QuotientGroup.mk z.2.out : FiniteAdelicGeneralLinear₂ K N ⧸ X.U))
def PullFund : Prop := ∀ (K : Type) [Field K] [NumberField K] (N : ℕ) (X Y : Setup K N)
  (o : Fin (Fintype.card X.ι) ≃ X.ι) (p : Fin (Fintype.card Y.ι) ≃ Y.ι) (c : ℝ)
  (ch : (Fin (Fintype.card X.ι) → X.Z) →₀ ℤ) (L : X.Z → GL (Fin N) K),
  Y.Φ = X.Φ → HEq p o → X.Std → Y.Std → Pkg X o c ch L → Y.U ≤ X.U → Y.IsFund p c (pullbackChain X Y ch)
def CoverJ2 : Prop := PullFund → ArtinGalois.OneLevelIndependence.Indep → ArtinGalois.LabelFubiniReduction.LabelCoveringCompat
end ArtinGalois.FundamentalChainPullback
