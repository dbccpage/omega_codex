import Gln.ArtinConjecture.AllFields.EveryField.Companions.LocalTorus
import Gln.ArtinConjecture.AllFields.EveryField.Analysis.Continuation.IdentityPrinciple
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.FarTorusTwists.Basic
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.CurveJets.Basic
noncomputable section
open scoped Classical Matrix PowerSeries
namespace ArtinAllFields.EF.Companions₂
open ArtinSoluble ArtinSoluble.L ArtinSoluble.CA Filter Topology IsLocalRing MC
open ArtinSoluble.L.Loc (Z2 Curve)
open ArtinSoluble.L.Blk (weilToGalois recip primeUnit₂)
open ArtinSoluble.C.Rec (CompletedUnramifiedIntegers)
open An (HolOn IsPt)
open LocalAtP (OfType IsOrd V2)
variable {p N : ℕ} [Fact p.Prime] [Fact (7 ≤ p)] [NeZero N] {𝔈 : Curve p} {K : PField p} [FiniteDimensional ℚ_[p] K] [HasQuad K] {𝒯 : Torus K} {t : Bool} {C : CompleteFieldOverPadicComplex p}
  {Λ : Type} [CommRing Λ] [IsCNL Λ] [PComplete p Λ] {m : Emb p K → ℤ}
variable {A : Type} [NormedCommRing A] [NormedAlgebra C A] [CompleteSpace A] [IsUltrametricDist A] {f g : Chars 𝒯.G C → A}

namespace Torus
theorem far_le {b} (h : ∀ σ ∈ cmType K t, b ≤ m σ) : 𝒯.far 𝔈 t C m ≤ An.farOn C 𝔈 𝒯.S t b ⊓ An.farOn C 𝔈 𝒯.S₀ t b := ArtinAllFieldsProofs.LocalTorusFarTwists.far_le 𝒯 h
theorem far_near : Tendsto Prod.snd (𝒯.far 𝔈 t C m) (𝒯.E.near C) := ArtinAllFieldsProofs.LocalTorusFarTwists.far_near 𝒯
variable (𝒯 𝔈 t C m) in
theorem far_far : ∃ ζ : Roots p C, Tendsto (fun y => (y.1.n, y.2 / 𝒯.E.θ ζ y.1.n)) (𝒯.far 𝔈 t C m) (𝒯.E.far C) := ArtinAllFieldsProofs.LocalTorusFarTwists.far_far 𝒯
theorem eventually_far_exists_padicComplex_char {Q : _ → Prop} (h : ∀ᶠ y in 𝒯.S.far 𝔈 ℂ_[p], Q y) :
    ∀ᶠ y in 𝒯.far 𝔈 t C m, ∃ χ : Chars 𝒯.G ℂ_[p], (∀ g, y.2 g = algebraMap ℂ_[p] C (χ g)) ∧ Q (y.1, χ) := ArtinAllFieldsProofs.LocalTorusFarTwists.eventually_far_exists_character_padicComplex 𝒯 h
theorem eqOn_of_far (a : HolOn (𝒯.hyp t C m) f) (b : HolOn (𝒯.hyp t C m) g) (h : ∀ᶠ y in 𝒯.far 𝔈 t C m, f y.2 = g y.2) : Set.EqOn f g (𝒯.hyp t C m) := ArtinAllFieldsProofs.LocalTorusFarTwists.eqOn_of_far 𝒯 a b h
theorem holOn_ev {ι : Λ →+* A} (h : IsPoint ι) (a : Iwasawa Λ 𝒯.G) : HolOn (𝒯.hyp t C m) (ev ι a) := 
  letI := NormedAlgebra.restrictScalars ℚ_[p] (PadicAlgCl p) C
  An.HolOn.of_hol (h.hol_ev (p := p) a)
theorem holOn_const (a : A) : HolOn (𝒯.hyp t C m) fun _ => a := An.HolOn.of_hol (Chars.Hol.const a)

variable (𝒯 t C m A) in
def hol : Subalgebra A (Chars 𝒯.G C → A) where
  carrier := {f | HolOn (𝒯.hyp t C m) f}
  add_mem' := An.HolOn.add
  mul_mem' := An.HolOn.mul
  algebraMap_mem' := holOn_const
end Torus

namespace Path
variable (γ : Path 𝒯 t C m)
theorem pt_zero : γ.pt 0 = γ.χ := ArtinAllFieldsProofs.CurveJets.pt_zero γ
theorem pt_mem : ∀ᶠ x in 𝓝 0, γ.pt x ∈ 𝒯.hyp t C m := ArtinAllFieldsProofs.CurveJets.pt_mem γ
theorem mem_hyp : γ.χ ∈ 𝒯.hyp t C m := γ.pt_zero ▸ γ.pt_mem.self_of_nhds
theorem jet_eq {a : A⟦X⟧} (h : ∀ᶠ x : C in 𝓝 0, HasSum (fun n => x ^ n • a.coeff n) (f (γ.pt x))) : γ.jet f = a := ArtinAllFieldsProofs.CurveJets.jet_eq γ h
theorem jet_congr (h : Set.EqOn f g (𝒯.hyp t C m)) : γ.jet f = γ.jet g := ArtinAllFieldsProofs.CurveJets.jet_congr γ h
theorem jet_const (a : A) : γ.jet (fun _ => a) = .C a := ArtinAllFieldsProofs.CurveJets.jet_const γ a
theorem jet_char (g n) : (γ.jet fun χ => (χ g : C)).coeff n = γ.χ g * algebraMap ℂ_[p] C (P.padicLogarithm (γ.κ g).1) ^ n / n.factorial := ArtinAllFieldsProofs.CurveJets.jet_char γ g n
theorem jet_le : ∃ U ⊆ 𝒯.hyp t C m, Chars.Affinoid U ∧ ∃ c : ℝ, ∀ (f : Chars 𝒯.G C → A) M, Chars.Approx U f → (∀ χ ∈ U, ‖f χ‖ ≤ M) →
    ∀ n, ‖(γ.jet f).coeff n‖ ≤ M * c ^ n := ArtinAllFieldsProofs.CurveJets.jet_le γ

variable (a : HolOn (𝒯.hyp t C m) f) (b : HolOn (𝒯.hyp t C m) g)
include a
theorem hasSum_jet : ∀ᶠ x : C in 𝓝 0, HasSum (fun n => x ^ n • (γ.jet f).coeff n) (f (γ.pt x)) := by
  obtain ⟨c, hc⟩ := a.series p (χ₁ := γ.χ) (d := fun g => algebraMap ℂ_[p] C (P.padicLogarithm (γ.κ g).1))
    ((continuous_algebraMap ℂ_[p] C).comp (Chars.continuous_padicLog_char p γ.κ))
    (fun x y => by rw [Chars.padicLog_char_apply_mul p γ.κ, RingHom.map_add]) γ.pt_mem
  have hc' : ∀ᶠ x : C in 𝓝 0, HasSum (fun n => x ^ n • (PowerSeries.mk c).coeff n) (f (γ.pt x)) :=
    hc.mono fun x hx => by simpa only [PowerSeries.coeff_mk, Path.pt] using hx
  rw [γ.jet_eq hc']
  exact hc'
theorem jet_zero : (γ.jet f).constantCoeff = f γ.χ := by
  have h := (γ.hasSum_jet a).self_of_nhds
  rw [γ.pt_zero] at h
  have h0 : HasSum (fun n => (0 : C) ^ n • (γ.jet f).coeff n) ((γ.jet f).coeff 0) := by
    simpa using hasSum_single (f := fun n => (0 : C) ^ n • (γ.jet f).coeff n) 0 fun n hn => by simp [zero_pow hn]
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]
  exact h0.unique h
include b
theorem jet_add : γ.jet (f + g) = γ.jet f + γ.jet g := by
  refine γ.jet_eq ?_
  filter_upwards [γ.hasSum_jet a, γ.hasSum_jet b] with x ha hb
  simpa only [map_add, smul_add, Pi.add_apply] using ha.add hb
theorem jet_mul : γ.jet (f * g) = γ.jet f * γ.jet g := by
  refine γ.jet_eq ?_
  filter_upwards [γ.hasSum_jet a, γ.hasSum_jet b] with x ha hb
  have : NonarchimedeanAddGroup A := IsUltrametricDist.nonarchimedeanAddGroup
  have : NonarchimedeanRing A := ⟨NonarchimedeanAddGroup.is_nonarchimedean⟩
  obtain ⟨u, hu⟩ : ∃ u : ℕ → A, u = fun n => x ^ n • (γ.jet f).coeff n := ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v : ℕ → A, v = fun n => x ^ n • (γ.jet g).coeff n := ⟨_, rfl⟩
  rw [← hu] at ha
  rw [← hv] at hb
  have hm : Summable fun kl : ℕ × ℕ => u kl.1 * v kl.2 := ha.summable.mul_of_nonarchimedean hb.summable
  have hs : Summable fun n => ∑ kl ∈ Finset.HasAntidiagonal.antidiagonal n, u kl.1 * v kl.2 :=
    summable_sum_mul_antidiagonal_of_summable_mul hm
  have he := Summable.tsum_mul_tsum_eq_tsum_sum_antidiagonal ha.summable hb.summable hm
  rw [ha.tsum_eq, hb.tsum_eq] at he
  have hfin : ∀ n, x ^ n • (γ.jet f * γ.jet g).coeff n = ∑ kl ∈ Finset.HasAntidiagonal.antidiagonal n, u kl.1 * v kl.2 := fun n => by
    rw [hu, hv, PowerSeries.coeff_mul, Finset.smul_sum]
    refine Finset.sum_congr rfl fun kl h => ?_
    rw [smul_mul_smul_comm, ← pow_add, Finset.HasAntidiagonal.mem_antidiagonal.1 h]
  rw [funext hfin, Pi.mul_apply, he]
  exact hs.hasSum

omit a b

variable (A) in
def jetHom : 𝒯.hol t C m A →ₐ[A] A⟦X⟧ where
  toFun f := γ.jet f.1
  map_one' := (γ.jet_const 1).trans (map_one _)
  map_zero' := (γ.jet_const 0).trans (map_zero _)
  map_mul' f g := γ.jet_mul f.2 g.2
  map_add' f g := γ.jet_add f.2 g.2
  commutes' := γ.jet_const

def tay {ι : Λ →+* A} (h : IsPoint ι) : Iwasawa Λ 𝒯.G →+* A⟦X⟧ := letI := NormedAlgebra.restrictScalars ℚ_[p] (PadicAlgCl p) C
  (γ.jetHom A).toRingHom.comp ((RingHom.pi fun χ : Chars 𝒯.G C => h.evHom χ).codRestrict (𝒯.hol t C m A) (Torus.holOn_ev h))
end Path

end ArtinAllFields.EF.Companions₂
