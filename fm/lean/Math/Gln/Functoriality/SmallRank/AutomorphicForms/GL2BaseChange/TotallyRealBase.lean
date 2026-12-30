import Gln.Functoriality.SmallRank.Statements.BaseChange.GL2FiniteExtensions
import Gln.ForMathlib.Compatibility.Statements
import Gln.Functoriality.SmallRank.Statements.IndependentRestatements.GL2BaseChange
open NumberField IsDedekindDomain
noncomputable section
namespace CyclicBaseChange
open RamanujanSelberg
namespace TotallyRealBaseChangeTransport
variable {E : Type} [Field E] [NumberField E]

theorem transport (f : Form E) (m : ℕ) (h : f.n = m) :
    ∃ Φ : G E m → ℂ, IsCuspForm Φ ∧ ∀ (w : Pl E) (a : Multiset ℂ), RamanujanSelberg.Sat w f.φ a → RamanujanSelberg.Sat w Φ a := by
  obtain ⟨n, pos, φ, c⟩ := f
  dsimp only at h
  subst h
  exact ⟨φ, c, fun _ _ h => h⟩

theorem sat_unitary (S : RealIsobaricSum E) (hu : S.Unitary) (w : Pl E) (a : Multiset ℂ) (h : S.HasIsobaricSatakeParameters w a) :
    ∃ b : Fin S.r → Multiset ℂ, (∀ i, RamanujanSelberg.Sat w (S.f i).φ (b i)) ∧ a = ∑ i, b i := by
  obtain ⟨b, hb, rfl⟩ := h
  refine ⟨b, hb, Finset.sum_congr rfl fun i _ => ?_⟩
  rw [hu i]
  simp

theorem r_cases (S : RealIsobaricSum E) (h : S.rank = 2) : S.r = 1 ∨ S.r = 2 := by
  have h1 : S.r ≤ S.rank := by
    have : ∑ _i : Fin S.r, 1 ≤ ∑ i, (S.f i).n := Finset.sum_le_sum fun i _ => (S.f i).pos
    simpa [RealIsobaricSum.rank] using this
  have h0 : S.r ≠ 0 := by
    intro h0
    obtain ⟨r, f, x⟩ := S
    dsimp only at h0
    subst h0
    simp [RealIsobaricSum.rank] at h
  omega

theorem under_inj {F : Type} [Field F] [NumberField F] (hF : IsTotallyReal F) (x y : Pl F)
    (h : x.under (𝓞 (maximalRealSubfield F)) = y.under (𝓞 (maximalRealSubfield F))) : x = y := by
  have surj : Function.Surjective (algebraMap (𝓞 (maximalRealSubfield F)) (𝓞 F)) := by
    intro a
    have mem : (a : F) ∈ maximalRealSubfield F := by
      rw [IsTotallyReal.maximalRealSubfield_eq_top]
      trivial
    have int : IsIntegral ℤ (⟨(a : F), mem⟩ : maximalRealSubfield F) :=
      (CompatibilityTheory.isIntegral_algebraMap_iff (B := F) (algebraMap (maximalRealSubfield F) F).injective).1 a.2
    exact ⟨⟨⟨(a : F), mem⟩, int⟩, Subtype.ext rfl⟩
  have hi : x.asIdeal.comap (algebraMap (𝓞 (maximalRealSubfield F)) (𝓞 F)) =
      y.asIdeal.comap (algebraMap (𝓞 (maximalRealSubfield F)) (𝓞 F)) :=
    congrArg HeightOneSpectrum.asIdeal h
  apply HeightOneSpectrum.ext
  exact Ideal.comap_injective_of_surjective _ surj hi
end TotallyRealBaseChangeTransport

def BaseChangeGLTwoTotallyReal : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], IsTotallyReal F →
  ∀ (E : Type) [Field E] [NumberField E] [Algebra F E] (φ : G F 2 → ℂ), IsCuspForm φ →
    (∃ Φ : G E 2 → ℂ, IsCuspForm Φ ∧
      ∀ (w : Pl E) (a : Multiset ℂ), Sat (w.under (𝓞 F)) φ a →
        Sat w Φ (a.map (· ^ w.asIdeal.inertiaDeg (𝓞 F)))) ∨
    (∃ χ₁ χ₂ : G E 1 → ℂ, IsCuspForm χ₁ ∧ IsCuspForm χ₂ ∧
      ∀ (w : Pl E) (a : Multiset ℂ), Sat (w.under (𝓞 F)) φ a →
        ∃ b₁ b₂ : ℂ, Sat w χ₁ {b₁} ∧ Sat w χ₂ {b₂} ∧
          a.map (· ^ w.asIdeal.inertiaDeg (𝓞 F)) = {b₁, b₂})

theorem baseChangeTotallyReal_of_baseChange2 (h : BaseChangeGL2FiniteExtension) : BaseChangeGLTwoTotallyReal := by
  intro F _ _ hF E _ _ _ φ hφ
  obtain ⟨S, hr, hu, hs, -⟩ := h F E (Or.inl hF) ⟨2, by norm_num, φ, hφ⟩ rfl
  have hs' : ∀ (w : Pl E) (a : Multiset ℂ), RamanujanSelberg.Sat (w.under (𝓞 F)) φ a →
      ∃ b : Fin S.r → Multiset ℂ, (∀ i, RamanujanSelberg.Sat w (S.f i).φ (b i)) ∧
        a.map (· ^ w.asIdeal.inertiaDeg (𝓞 F)) = ∑ i, b i :=
    fun w a ha => TotallyRealBaseChangeTransport.sat_unitary S hu w _ (hs w a ha fun x hx => ⟨a, TotallyRealBaseChangeTransport.under_inj hF x _ hx ▸ ha⟩)
  have hc := TotallyRealBaseChangeTransport.r_cases S hr
  clear hs hu
  obtain ⟨r, f, x⟩ := S
  dsimp only at hc hs'
  rcases hc with rfl | rfl
  · have h0 : (f 0).n = 2 := by simpa [RealIsobaricSum.rank] using hr
    obtain ⟨Φ, c, t⟩ := TotallyRealBaseChangeTransport.transport (f 0) 2 h0
    refine Or.inl ⟨Φ, c, fun w a ha => ?_⟩
    obtain ⟨b, hb, e⟩ := hs' w a ha
    rw [e, Fin.sum_univ_one]
    exact t w _ (hb 0)
  · have h2 : (f 0).n + (f 1).n = 2 := by simpa [RealIsobaricSum.rank, Fin.sum_univ_two] using hr
    have p0 := (f 0).pos
    have p1 := (f 1).pos
    obtain ⟨χ₁, c₁, t₁⟩ := TotallyRealBaseChangeTransport.transport (f 0) 1 (by omega)
    obtain ⟨χ₂, c₂, t₂⟩ := TotallyRealBaseChangeTransport.transport (f 1) 1 (by omega)
    refine Or.inr ⟨χ₁, χ₂, c₁, c₂, fun w a ha => ?_⟩
    obtain ⟨b, hb, e⟩ := hs' w a ha
    have s₁ := t₁ w _ (hb 0)
    have s₂ := t₂ w _ (hb 1)
    obtain ⟨b₁, e₁⟩ := Multiset.card_eq_one.1 s₁.1
    obtain ⟨b₂, e₂⟩ := Multiset.card_eq_one.1 s₂.1
    refine ⟨b₁, b₂, e₁ ▸ s₁, e₂ ▸ s₂, ?_⟩
    rw [e, Fin.sum_univ_two, e₁, e₂]
    rfl
end CyclicBaseChange
