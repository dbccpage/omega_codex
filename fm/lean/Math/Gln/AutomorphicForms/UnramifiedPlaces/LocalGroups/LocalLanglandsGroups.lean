import Gln.AutomorphicForms.UnramifiedPlaces.LocalGroups.WeilGroupTimesSU2
import Gln.AutomorphicForms.UnramifiedPlaces.Hermite.GaloisCovers
import Gln.GaussianModel.QuaternionForms.LocalFactors.FunctionalEquation
import Gln.GaussianModel.QuaternionForms.Cone.ExplicitFormula.LocalTerms
import Gln.GaussianModel.LanglandsGroup.Group.FrobeniusExistence
import Gln.GaussianModel.LanglandsGroup.Group.FrobeniusClasses

open GaussianFoundations GaussianFoundations.Integers GaussianFoundations.Zeros QuaternionForms QuaternionForms.Cone QuaternionForms.Translations LanglandsGroupTheory Filter MeasureTheory

namespace UnramifiedPlaces
variable {L : Lin} [World L] [Large L] {Z : Flow} {Θ : Theta L} {N : Cover Θ Z}

variable (Θ) in
def HasWeightTwo : Prop := ∀ (K : Type) [CField K] (α : Translations K GaussianFoundations.Flow.line) (φ : OpsIn K L), φ.PresentsCover Θ.cover α → α.HasSpin none

def WeightTwoAll : Prop := ∀ (L : Lin) [World L] [Large L] (Θ : Theta L), Equipped L → HasWeightTwo Θ

variable (N) in
def LocalMaps : Prop :=
  ∃ (ι : QuaternionForms.WeilReal →ₜ* Z) (j : ∀ p : Nat.Primes, haveI := Fact.mk p.2; WeilGroup p × Lie.S3 →ₜ* Z) (κ : Measure Z) (S : Spectrum Z), IsCrossing κ S ∧
    ((∀ w, Z.pos (ι w) = WeilReal.pos w) ∧ ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (f : Z →ₜ* G), Galois.NoSmallSubgroups G →
      ∀ᶠ p : Nat.Primes in cofinite, ∀ k > (0 : ℕ), ∀ᵐ z ∂Motives.Conductors.slice κ p k, IsConj (f (frob N p ^ k)) (f z)) ∧
    (∀ p g, haveI := Fact.mk p.2; Z.pos (j p g) = WeilGroup.deg g.1 * Real.log p) ∧
    (∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G] (f : Z →ₜ* G),
      Galois.NoSmallSubgroups G → ∀ᶠ p : Nat.Primes in cofinite, haveI := Fact.mk p.2
        (∀ g, WeilGroup.deg g.1 = 0 → f (j p g) = 1) ∧ ∀ g, WeilGroup.deg g.1 = 1 → IsConj (f (frob N p)) (f (j p g))) ∧
    ∀ (ρ : URep Z) (b : ℝ → ℂ), IsTerms κ ρ b → (∀ G, FactorOf QuaternionForms.WeilReal.Basic (fun x => ρ.char (ι x)) G → Arch b G) ∧
      ∀ (p : Nat.Primes) M, haveI := Fact.mk p.2
        FactorOf (WeilGroup.Basic p) (fun x => ρ.char (j p x)) M → ∀ s : ℂ, 0 < s.re → M s = GaussianFoundations.Statement.factorAt b p s

variable (N) in
def HasPlaces : Prop :=
    ∃ (ι : WeilReal →ₜ* Z) (j : ∀ p : Nat.Primes, haveI := Fact.mk p.2; WeilGroup p × Lie.S3 →ₜ* Z),
      (∀ w, Z.pos (ι w) = WeilReal.pos w) ∧
      (∀ p g, haveI := Fact.mk p.2; Z.pos (j p g) = WeilGroup.deg g.1 * Real.log p) ∧
      (∀ (M : Type) [Group M] [TopologicalSpace M] [IsTopologicalGroup M] [CompactSpace M] [T2Space M] (f : Z →ₜ* M),
        Galois.NoSmallSubgroups M → ∀ᶠ p : Nat.Primes in cofinite, haveI := Fact.mk p.2
          (∀ g, WeilGroup.deg g.1 = 0 → f (j p g) = 1) ∧ ∀ g, WeilGroup.deg g.1 = 1 → IsConj (f (frob N p)) (f (j p g))) ∧
      ∀ (ρ : URep Z) (gamma : ℂ → ℂ) (M : Nat.Primes → ℂ → ℂ), FactorOf WeilReal.Basic (fun x => ρ.char (ι x)) gamma →
        (∀ p : Nat.Primes, haveI := Fact.mk p.2; FactorOf (WeilGroup.Basic p) (fun x => ρ.char (j p x)) (M p)) →
          ∃ r, HasEquation gamma M r

theorem localMaps_of (spin : HasWeightTwo Θ) (tower : HasTower Θ) (N : Cover Θ Z) : LocalMaps N := by
  obtain ⟨K, _, α, φ, hφ⟩ := exists_presentsCover Θ.cover
  haveI := hφ.integral
  have sp₀ : α.HasSpin none := spin K α φ hφ
  have H : Tower α := tower.tower hφ
  obtain ⟨X, ψ, hψ⟩ := hφ.exists_extension N
  obtain ⟨κ, A, cls⟩ := arithmetic_points hψ
  obtain ⟨κ₀, A₀⟩ := α.arithmetic
  have inf : ∃ ι : QuaternionForms.WeilReal →ₜ* Z, (∀ w, Z.pos (ι w) = WeilReal.pos w) ∧ ∀ (ρ : URep Z) (b : ℝ → ℂ) (G : ℂ → ℂ), IsTerms κ ρ b →
      FactorOf QuaternionForms.WeilReal.Basic (fun x => ρ.char (ι x)) G → Arch b G := by
    obtain ⟨o₀, ov⟩ := A₀.exists_place none
    obtain ⟨C⟩ := A₀.nonempty_completion o₀
    obtain ⟨T, w, im, u⟩ := exists_largest_infinity C sp₀ ov
    have hpos : ∀ σ, QuaternionForms.pos σ = WeilReal.pos (w σ) := fun σ => (Factors.pos_eq (q := T.Y.rot σ) (u σ)).symm
    let l := T.localisation X
    let i := (Cocompact.incl l.o.D).comp l.r
    have ov' : l.o.IsOver none := l.above.isOver.2 ov
    refine ⟨i.toContinuousMonoidHom.comp (w.symm : _ →ₜ* _), fun g => ?_, fun ρ b G hb hG => ?_⟩
    · have := (i.pos_map' (w.symm g)).trans (hpos _)
      rw [w.apply_symm_apply] at this; exact this
    · obtain ⟨D, μ, sp, -, hμ⟩ := A.exists_splits ov' l.B
      have lo := l.local ov T.obeys
      rw [← hμ] at lo
      refine Factors.arch_real hb sp A.full T.bot lo u im hG fun σ => ?_
      show _ = ρ.char (i (w.symm (w σ)))
      rw [w.symm_apply_apply]
  obtain ⟨ι, ιpos, ιL⟩ := inf
  have loc : ∀ p : Nat.Primes, haveI := Fact.mk p.2
      ∃ (j : WeilGroup p × Lie.S3 →ₜ* Z) (o : X.β.Place), o.IsOver (some p) ∧
        (∀ g, Z.pos (j g) = WeilGroup.deg g.1 * Real.log p) ∧ (∀ g, j g ∈ o.D) ∧
        ∀ (ρ : URep Z) (b : ℝ → ℂ) (M : ℂ → ℂ), IsTerms κ ρ b → FactorOf (WeilGroup.Basic p) (fun x => ρ.char (j x)) M →
          ∀ s : ℂ, 0 < s.re → M s = GaussianFoundations.Statement.factorAt b p s := by
    intro p
    haveI := Fact.mk p.2
    obtain ⟨o₀, ov⟩ := A₀.exists_place (some p)
    obtain ⟨C⟩ := A₀.nonempty_completion o₀
    obtain ⟨T⟩ := H.largest C sp₀ ov
    obtain ⟨w, hw⟩ := H.exists_product T ov
    have hp : (0 : ℝ) < (p : ℕ) := by exact_mod_cast p.2.pos
    have hpos : ∀ σ, QuaternionForms.pos σ = WeilGroup.deg (w σ).1 * Real.log p := by
      intro σ
      have e := (hw σ).2
      simp only [WeilGroup.weilToQuaternion, Shape.u, (hw σ).1] at e
      have n : ((T.Y.rot σ : Lie.S3) : Quaternion ℝ) ≠ 0 := by
        intro z; have := (T.Y.rot σ).2; simp [z] at this
      have e2 := smul_left_injective ℝ n e
      have e3 := congrArg Real.log e2
      rw [Real.log_rpow hp, Real.log_exp] at e3
      linarith
    let l := T.localisation X
    let i := (Cocompact.incl l.o.D).comp l.r
    have ov' : l.o.IsOver (some p) := l.above.isOver.2 ov
    refine ⟨i.toContinuousMonoidHom.comp (w.symm : _ →ₜ* _), l.o, ov', fun g => ?_, fun g => (l.r (w.symm g)).2, ?_⟩
    · have := (i.pos_map' (w.symm g)).trans (hpos _)
      rw [w.apply_symm_apply] at this; exact this
    · intro ρ b M hb hM s hs
      obtain ⟨D, μ, sp, -, hμ⟩ := A.exists_splits ov' l.B
      have lo := l.local ov T.obeys
      rw [← hμ] at lo
      refine Factors.factor_prime hb sp A.full T.bot lo w (fun σ => (hw σ).1) hpos hM (fun σ => ?_) hs
      show _ = ρ.char (i (w.symm (w σ)))
      rw [w.symm_apply_apply]
  choose j o ov pos_j_eq_deg_mul_log jD jL using loc
  obtain ⟨Sp, cS⟩ := A.crossing
  refine ⟨ι, j, κ, Sp, cS, ⟨ιpos, ?_⟩, pos_j_eq_deg_mul_log, ?_, fun ρ b hb => ⟨fun G hG => ιL ρ b G hb hG, fun p M => jL p ρ b M hb⟩⟩
  · intro M _ _ _ f nM
    filter_upwards [eventually_unramified N f nM] with p un k pos
    obtain ⟨e₀, Ω, _, x, m, len⟩ := isFrobenius_frob N p
    refine (cls p Ω x len k pos).mono fun _ ⟨a, u, n, q, w⟩ => isConj_iff.2 ⟨f a, ?_⟩
    have := un x len _ (mul_mem (inv_mem (pow_mem m k)) n) (by simp [e₀, q])
    simp only [map_mul, map_inv, map_pow, inv_mul_eq_one] at this
    simp [← w, this]
  · intro M _ _ _ _ _ f nM
    filter_upwards [eventually_unramified N f nM] with p un
    obtain ⟨e₀, Ω, _, x, m, len⟩ := isFrobenius_frob N p
    obtain ⟨k, θ, θD, θp, c⟩ := stabiliser_point hψ f len (un x len) m e₀ (ov p)
    refine ⟨fun g d => k _ (jD p g) (by rw [pos_j_eq_deg_mul_log, d]; simp), fun g d => ?_⟩
    have z : Z.pos (θ⁻¹ * j p g) = 0 := by
      have := Z.pos_mul θ (θ⁻¹ * j p g)
      rw [mul_inv_cancel_left, pos_j_eq_deg_mul_log, d, θp] at this
      rw [Int.cast_one, one_mul] at this; linarith
    have e := k _ (mul_mem (inv_mem θD) (jD p g)) z
    rw [map_mul, map_inv, inv_mul_eq_one] at e
    exact e ▸ c

theorem LocalMaps.places (h : LocalMaps N) : HasPlaces N := by
  obtain ⟨ι, j, κ, S, c, ⟨ιpos, -⟩, pos_j_eq_deg_mul_log, fr, fac⟩ := h
  refine ⟨ι, j, ιpos, pos_j_eq_deg_mul_log, fr, fun ρ gamma M hg hM => ?_⟩
  obtain ⟨b, hb⟩ := c.exists_terms ρ
  obtain ⟨r, -, e⟩ := Factors.hasEquation (M := M) hb ((fac ρ b hb).1 gamma hg) fun p s hs => (fac ρ b hb).2 p (M p) (hM p) s (by linarith)
  exact ⟨r, e⟩

theorem WeightTwoAll.localMaps (W : WeightTwoAll) (h : Equipped L) (N : Cover Θ Z) : LocalMaps N := localMaps_of (W L Θ h) (hasTower h Θ) N

end UnramifiedPlaces
