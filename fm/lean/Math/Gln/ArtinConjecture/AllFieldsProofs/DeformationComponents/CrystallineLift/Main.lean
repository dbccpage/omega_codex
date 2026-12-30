import Gln.ArtinConjecture.AllFieldsProofs.DeformationComponents.Families.Statements
import Gln.ArtinConjecture.AllFieldsProofs.DeformationComponents.CrystallineLift.Field
import Gln.ArtinConjecture.AllFieldsProofs.DeformationComponents.CrystallineLift.Characters
import Gln.ArtinConjecture.AllFieldsProofs.DeformationComponents.CrystallineLift.SecondCohomology
import Gln.ArtinConjecture.AllFieldsProofs.DeformationComponents.CrystallineLift.Interpolation
import Gln.ArtinConjecture.AllFieldsProofs.DeformationComponents.CrystallineLift.Filling
import Gln.ArtinConjecture.AllFieldsProofs.DeformationComponents.CrystallineLift.Grading
import Gln.ArtinConjecture.AllFieldsProofs.DeformationComponents.CrystallineLift.Crystalline
import Gln.ArtinConjecture.AllFieldsProofs.DeformationComponents.CrystallineLift.Image
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.CrystallinePath
open ArtinAllFields.EF ArtinAllFields.EF.EveryFieldAutomorphy ArtinSoluble ArtinSoluble.L ArtinAllFields.Gal
variable {p : ℕ} [Fact p.Prime]

theorem lemma8 : ST.lemma8 (p := p) := by
  intro C 𝒦 _ h𝒦 Vinf hV htri hdiag I _ V₀ hV₀ z₀ hz₀
  obtain ⟨E₁, hE₁, hE⟩ := l8field C 𝒦 h𝒦 Vinf hV htri hdiag I V₀ hV₀ z₀ hz₀
  refine ⟨E₁, hE₁, fun E hE₁E ϖ hϖ => ?_⟩
  obtain ⟨D⟩ := hE E hE₁E ϖ hϖ
  haveI : FiniteDimensional ℚ_[p] E := hϖ.1
  obtain ⟨ψ, hψ⟩ := l8chars C 𝒦 h𝒦 Vinf I V₀ z₀ E ϖ hϖ D
  have hU : IsUniformiserCubeDvd ϖ := hϖ.2.2.2
  have hF : ∀ u, ∃ (k : ℕ) (ρ : 𝒦.fixingSubgroup → Mat (2 * C.b) (IntegralPowerSeries₄ E)), TriangularPowerSeriesRep C 𝒦 ϖ (ψ u) D.vi (D.v0 u) k ρ := by
    intro u
    obtain ⟨hc, -, -, -, hat, hr⟩ := hψ u
    refine l8fill C 𝒦 E ϖ hU (ψ u) D.vi (D.v0 u) hc (fun i j hij => ?_) D.rep_map_mul (D.mul0 u) D.conti (D.cont0 u)
      D.rep_upperTriangular (D.tri0 u) (fun g i => (hat i g).1) (fun g i => (hat i g).2)
    obtain ⟨hcont, g, c, hc0, hg⟩ := hr i j hij
    exact ⟨c, hc0, secondCohomologyAnnihilation_holds 𝒦 E D.e D.he _ hcont g c hc0 hg 1,
      l8interp 𝒦 E ϖ hU _ hcont c hc0 (secondCohomologyAnnihilation_holds 𝒦 E D.e D.he _ hcont g c hc0 hg _)⟩
  choose k ρ hρ using hF
  obtain ⟨A, ι, ρA, hιC, hlift, hdiagA, htriA, hpiA, hmA, ⟨a₀, ha₀x, ha₀⟩, ⟨a₁, ha₁x, ha₁⟩⟩ :=
    l8grade C 𝒦 h𝒦 Vinf I V₀ z₀ E ϖ hϖ D ψ k ρ (fun u i => (hψ u).1 i) (fun u i s => (hψ u).2.1 i s) hρ
  obtain ⟨Z, ιZ, wZ, ρZ, zZ, hinj, hw, hρZ, hzZ, hS, hres, hdense⟩ :=
    l8image C 𝒦 I E ϖ hϖ A 0 ρA (fun u i => ι (interpolatedMarks D u i)) hlift (zero_mem _) hmA hpiA
  have hpt : ∀ (a : A.Pt) (b : Z.Pt), b.f = a.f.comp ιZ → ∀ u, pt (ρZ u) b = pt (ρA u) a := by
    intro a b hb u
    funext s
    show (ρZ u s).map b.f = (ρA u s).map a.f
    rw [← hρZ u s, Matrix.map_map, hb]
    rfl
  have hwZ : ∀ (a : A.Pt) (b : Z.Pt), b.f = a.f.comp ιZ → b.f wZ = 0 := by
    intro a b hb
    rw [hb, RingHom.comp_apply, hw, map_zero]
  have hzb : ∀ (a : A.Pt) (b : Z.Pt), b.f = a.f.comp ιZ → ∀ u i, b.f (zZ u i) = a.f (ι (interpolatedMarks D u i)) := by
    intro a b hb u i
    rw [hb, RingHom.comp_apply]
    exact congrArg a.f (hzZ u i)
  have hmark : ∀ (a : A.Pt) (t : IntegerSubring₂ E), a.f (ι xX) = (t : PadicAlgCl p) → ∀ u i,
      a.f (ι (interpolatedMarks D u i)) = ((D.zi i + D.d u i * t : IntegerSubring₂ E) : PadicAlgCl p) := by
    intro a t ht u i
    simp only [interpolatedMarks, map_add, map_mul, hιC, ht, a.lin, Subring.coe_add, Subring.coe_mul]
  refine ⟨Z, wZ, ρZ, zZ, hS, ?_, ?_, ?_⟩
  ·
    refine hdense _ fun a b hb => ?_
    refine ⟨0, by rw [hwZ a b hb]; simp, dvd_zero _, Or.inl rfl, fun u => ?_⟩
    rw [hpt a b hb u]
    have hz : (fun i => b.f (zZ u i)) = fun i => a.f (ι (interpolatedMarks D u i)) := funext fun i => hzb a b hb u i
    rw [hz]
    exact l8crys C 𝒦 h𝒦 E A (ρA u) (fun i => (Units.map ι.toMonoidHom).comp (ψ u i)) D.e (fun i => ι (interpolatedMarks D u i))
      D.he (hlift u) (fun s i => hdiagA u s i) (htriA u)
      (fun s i hs => by simp [(hψ u).2.2.1 i s hs, hιC])
      (fun s i hs => by simp [(hψ u).2.2.2.1 i s hs, hιC]) a
  ·
    obtain ⟨b, hb⟩ := hres a₀
    refine ⟨b, by rw [hwZ a₀ b hb], funext fun u => ?_, fun u i => ?_⟩
    · rw [hpt a₀ b hb u]
      funext s
      exact ha₀ u s
    · rw [hzb a₀ b hb, hmark a₀ 0 (by rw [ha₀x]; rfl) u i]
      simp only [mul_zero, add_zero]
      exact D.hzi i
  ·
    obtain ⟨b, hb⟩ := hres a₁
    refine ⟨b, by rw [hwZ a₁ b hb], funext fun u => ?_, fun u i => ?_⟩
    · rw [hpt a₁ b hb u]
      funext s
      exact ha₁ u s
    · rw [hzb a₁ b hb, hmark a₁ ϖ ha₁x u i, ← D.hz0 u i]
      congr 1
      rw [mul_comm, D.hd u i]
      ring

end ArtinAllFieldsProofs.CrystallinePath
