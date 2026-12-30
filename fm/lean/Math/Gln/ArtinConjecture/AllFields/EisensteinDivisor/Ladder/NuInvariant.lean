import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Ladder.MassDefs
import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Ladder.NuConjugation
import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Ladder.NuMass
import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Ladder.XiInStep
import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Ladder.Axis
noncomputable section
namespace ArtinAllFields.EisensteinLadder
open ArtinSoluble Gal Iwasawa IsLocalRing Fld.Lev
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F F' : Fld E} {O R : Type} [CommRing O] [IsCoef p O] [CommRing R]
  {n : ℕ} {S T : F.Lev} {Th : Theory E O} {𝔰 : Ideal (S.𝔸 O (n + 1))} {V : F.Lev} {θ Ξ : S.BoundedMeasures 𝔰}
  {γ : 𝔾 p → ℤ_[p]} {j : ℕ} {f : 𝔾 p → ℤ} {x : Pt O (S.Tor (n + 1)) R}
variable [IsLocalRing R] (P : Th.ComplexesTheorems) (P₂ : Th.BaseChangeTheorems) (hA : PartA Th n) (hF : F.F1)
include P P₂ hA hF

theorem nu_eq (hθ : Th.IsKatz θ) (hΞ : IsSelmer Th Ξ) (le : S ≤ T) {x' : Pt O (T.Tor (n + 1)) R} (h' : OnChain Th x')
    (hu : T.Unr S x') (e : x = x'.pull (S.toTor T _ le_rfl)) (hx : Th.IsPointOfSheet x) (hs : x.centre ≤ 𝔰) (hγ : Axis T γ)
    (hf : IsTestFn T f) : nu Th γ j f x' = mass T γ j f θ x - mass T γ j f Ξ x := 
  ArtinAllFieldsProofs.DistinguishedPolynomialComparison.nu_eq' P P₂ hA hF hθ hΞ le h' hu e hx hs hγ hf

theorem mass_level (hθ : Th.IsKatz θ) (hΞ : IsSelmer Th Ξ) (le : S.DeepLE T) (le' : T.DeepLE V) (hx : Th.IsPointOfSheet x)
    (hs : x.centre ≤ 𝔰) (hγ : Axis T γ) (hγ' : Axis V γ) (hf : IsTestFn T f) :
    mass V γ j f θ x - mass V γ j f Ξ x = mass T γ j f θ x - mass T γ j f Ξ x := 
  ArtinAllFieldsProofs.DistinguishedPolynomialComparison.mass_level' P (PartA.carries P (fun {_ _ _} a => hA a) hF hΞ.seed.deep hΞ.seed.large) hθ hΞ le le' hx hs hγ hγ' hf

variable {S' : F'.Lev} {ψ : F.G → ZMod p} (hs : S.HasStep S' ψ) (hx : OnChain Th x) (ht : S.IsTransverse (S.ratios x.centre) ψ)
  (hx' : OnChain Th (x.pull (S'.toTor S _ hs.step.le))) (hγ : Axis S γ) (hγ' : Axis S' γ)
include hx ht hx' hγ hγ'

theorem nu_artin (hf : IsTestFn S f) :
    nu Th γ j f (x.pull (S'.toTor S _ hs.step.le)) = p * nu Th γ j (Set.indicator F'.G f) x := by
  have self {F : Fld E} {S : F.Lev} {x : Pt O (S.Tor (n + 1)) R} (hF : F.F1) (h : OnChain Th x) (hγ : Axis S γ) {f} (hf : IsTestFn S f) :
      Th.Carries S n ∧ ∃ θ Ξ : S.BoundedMeasures x.centre, Th.IsKatz θ ∧ IsSelmer Th Ξ ∧ nu Th γ j f x = mass S γ j f θ x - mass S γ j f Ξ x := by
    have C : Th.Carries S n := PartA.carries P @hA hF h.deep h.large
    obtain ⟨θ, a⟩ := (P.atLevel h.large n).exists_katz _ h.on.near.seed
    obtain ⟨Ξ, b⟩ := exists_selmer P @C ⟨hF, h.deep, h.large, h.on.near.seed, h.chain⟩
    exact ⟨C, Classical.epsilon_spec (p := fun r => ∃ θ Ξ : S.BoundedMeasures x.centre, Th.IsKatz θ ∧ IsSelmer Th Ξ ∧ r = mass S γ j f θ x - mass S γ j f Ξ x)
      ⟨_, θ, Ξ, a, b, rfl⟩⟩
  obtain ⟨U, hU, χ, hχ⟩ : ∃ U, TestBy S f U ∧ ∃ χ : S.LevelClassGroup ⧸ U.toSubgroup →* Multiplicative (ZMod p), ∀ g, ψ g = (χ (S.toCl g)).toAdd := by
    obtain ⟨η, hη, e⟩ := (BaseChange₃.step_lift hs.large.toFull hs.step hs.mem).1
    obtain ⟨U, hU⟩ := hf
    obtain ⟨V, hV⟩ := isTestFn_of_hom (f := Set.indicator F'.G 1) hη (fun a => if a = 0 then 1 else 0) fun g => by
      classical rw [Set.indicator_apply, e]; exact if_congr (hs.step.ker g) rfl rfl
    obtain ⟨χ, hχ⟩ := S.mem_homs_iff.1 hs.mem
    refine ⟨U ⊓ V, ⟨le_inf hU.tors hV.tors, fun g h m => hU.eq g h m.1⟩, QuotientGroup.lift _ χ fun a m => ?_, hχ⟩
    obtain ⟨g, rfl⟩ := toCl_surjective F.G S.set a
    exact (hχ g).symm.trans ((hs.step.ker g).1 (by simpa [Set.indicator] using hV.eq 1 g m.2))
  have e₀ (g : F.G) : Set.indicator F'.G f g = if χ (S.toCl g) = 1 then f g else 0 := by
    classical rw [Set.indicator_apply]; exact if_congr ((hs.step.ker g).trans (by simp [hχ])) rfl rfl
  obtain ⟨k, hk⟩ := WeierstrassPowerSums.exists_bar hU
  obtain ⟨C, θ, Ξ, a, b, e⟩ := self hF hx hγ ⟨_, WeierstrassPowerSums.testBy (f := Set.indicator F'.G f) (.id _) hU.tors (fun a => if χ a = 1 then k a else 0)
    fun g => by rw [e₀, hk]; rfl⟩
  obtain ⟨C', θ', Ξ', a', b', e'⟩ := self hs.step.f1.2 hx' hγ' (hf.mono hs.step.le hs.set_eq.le)
  have N {θ : S.BoundedMeasures x.centre} {θ'} (r : Reduces θ) r' := WeierstrassPowerSums.mass_norm (j := j) (f' := f) (θ' := θ') P hx.large hx.on r r' (.refl _) (.refl _) hγ hγ' hf
    (S'.toTor S _ hs.step.le) (Cl.map hs.step.le hs.set_eq.le) (Subgroup.inclusion hs.step.le) (fun _ => ⟨congrArg S.toCl (Subtype.ext (by simp <;> rfl)), rfl⟩) (fun _ => rfl) le_rfl le_rfl
    (fun l => (P₂.baseChange hs _ l.on (l.centre ▸ ht) _ rfl (l.pull _ ▸ hx'.on.near.seed)).1) hU χ e₀
  rw [e, e', mul_sub, N a.reduces a'.reduces, N b.reduces b'.reduces] <;> intro B _ _ _ v l t z η hz hη
  all_goals
    have c := l.pull (S'.toTor S _ hs.step.le)
    have sd := c ▸ hx'.on.near.seed
    have tr := l.centre ▸ ht
    replace hη (g) : (η (S.toCl g) : B) = z ^ (ψ g).val := by rw [hη, hχ]
  · exact WeierstrassPowerSums.selmer_artin P P₂ @C @C' hs b' ⟨l.on, hx.deep, hx.large, l.centre ▸ hx.chain⟩ tr
      ⟨(P₂.baseChange hs _ l.on tr _ rfl sd).1, hx'.deep, hx'.large, c ▸ hx'.chain⟩ c.le b l.centre.le v rfl z η hz hη
  · exact P₂.artin hs a a' v l.on l.centre.le t tr _ rfl (by rwa [WeierstrassPowerSums.fst_pull]) (by rw [WeierstrassPowerSums.fst_pull, c]) z η hz hη

theorem nu_conj (hf : IsTestFn S' f) {s} (h : s ∈ F.G) : IsTestFn S' (fun g => f (s * g * s⁻¹)) ∧
    nu Th γ j (fun g => f (s * g * s⁻¹)) (x.pull (S'.toTor S _ hs.step.le)) = nu Th γ j f (x.pull (S'.toTor S _ hs.step.le)) := 
  ⟨ArtinAllFieldsProofs.DistinguishedPolynomialComparison.ConjugationInvariance₂.isTestFn_conj (EisensteinContinuation₃.SU.cj hs ⟨s, h⟩) hf, ArtinAllFieldsProofs.DistinguishedPolynomialComparison.ConjugationInvariance₂.nu_conj' P P₂ hA hF hs hx ht hx' hγ hγ' hf h⟩

end ArtinAllFields.EisensteinLadder
