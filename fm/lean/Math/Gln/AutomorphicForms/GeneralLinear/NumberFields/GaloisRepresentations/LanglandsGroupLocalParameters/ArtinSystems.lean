import Gln.AutomorphicForms.GeneralLinear.NumberFields.GaloisRepresentations.LanglandsGroupLocalParameters.Steps
import Gln.AutomorphicForms.GeneralLinear.NumberFields.Statements.AllNumberFields.ArtinFunctoriality
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.LocalParameters.LabelledFrobenius

open NumberField Filter Complex RamanujanSelberg Matrix Topology
open QuaternionForms (WeilGroup)
open GaussianFoundations.Motives (Qbar GalQ)
open Automorphic.Curve (extend)

namespace GeneralLinearForms.Langlands
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Local GeneralLinearForms.Twisted

theorem same_system {M : Model} (h : AsaiModelHypotheses M) {K : Type} [Field K] [NumberField K] {γ δ : Sys K} (wγ : IsWeaklyAutomorphic γ) (wδ : IsWeaklyAutomorphic δ)
    (e : ∀ (p : Nat.Primes) (t : K →+* PadicAlgCl p), ∀ g ∈ CompletionLanglandsSubgroup t, M.fam t γ g = M.fam t δ g) : γ =ᶠ[cofinite] δ := by
  obtain ⟨Y, hY, -⟩ := (h.rules K).1.full γ wγ
  obtain ⟨Y', hY', -⟩ := (h.rules K).1.full δ wδ
  filter_upwards [hY.2, hY'.2] with v a b
  obtain ⟨p, t, pl⟩ := (h.named K).1 v
  obtain ⟨g, m, d⟩ := (((h.named K).2 p t).2 v pl).1.2
  refine Mod.ps_inj fun j => ?_
  have dj : WeilGroup.deg (g ^ j).1 = primeDegreeK v * j := by
    rw [← d]
    simp [WeilGroup.deg, mul_comm]
  rw [← h.good K Y γ hY p t v _ pl a _ (pow_mem m j) j dj, ← h.good K Y' δ hY' p t v _ pl b _ (pow_mem m j) j dj]
  exact e p t _ (pow_mem m j)

theorem s_artin : St_artin := by
  classical
  intro M A K _ _ h un ar φ γ Y hφ hY r1 inf
  have wγ := ((h.rules K).1.sat Y γ hY).1
  obtain ⟨n, f, x⟩ := Y
  obtain rfl : n = 1 := r1
  have z : x 0 = 0 := hY.1 0
  have hf : Par (f 0) (eventually_cofinite.1 hY.2).toFinset γ := fun v hv => by
    obtain ⟨b, hb, e⟩ : RealIsobaricSum.HasIsobaricSatakeParameters ⟨1, f, x⟩ v (γ v) := by_contra fun h => hv ((Set.Finite.mem_toFinset _).2 h)
    rw [e]
    simpa [z] using hb 0
  obtain ⟨r, fin, -, -, co, -⟩ := ar (f 0) _ γ hf fun τ => by
    obtain ⟨b, hb, e⟩ := inf τ
    have : Multiset.replicate (f 0).n 0 = b 0 := by simpa [z, RealIsobaricSum.rank] using e
    exact this ▸ hb 0
  obtain ⟨E, _, _, r₀, tr, -⟩ := MainTheorems₃.factor r fin
  let := (M.ε K).toAlgebra
  have : Algebra.IsAlgebraic K Qbar := Algebra.IsAlgebraic.tower_top (K := ℚ) K
  have : IsAlgClosure K Qbar := ⟨inferInstance, inferInstance⟩
  let θ : AlgebraicClosure K ≃ₐ[K] Qbar := IsAlgClosure.equiv K _ _
  let s₀ : M.H K →* Gal(Qbar/K) := MonoidHom.mk' (fun u => { (M.gal u).toRingEquiv with commutes' := (M.mem K u).1 u.2 }) fun u w => AlgEquiv.ext fun a => by
    show M.gal (↑u * ↑w) a = M.gal u (M.gal w a)
    rw [map_mul]; rfl
  let s : M.H K →* Gal(AlgebraicClosure K/K) := (AlgEquiv.autCongr θ.symm).toMonoidHom.comp s₀
  have hs (u a) : θ (s u a) = M.gal u (θ a) := θ.apply_symm_apply _
  let π : M.H K →* UnitaryMatrixGroup₂ (f 0).n := (r₀.comp (AlgEquiv.restrictNormalHom E)).comp s
  have : Module.Finite K E := Module.Finite.of_restrictScalars_finite ℚ K E
  let b := Module.finBasis K E
  let B : Finset Qbar := Finset.univ.image fun i => θ (b i)
  have ker (u : M.H K) (hu : ∀ a ∈ B, M.gal u a = a) : π u = 1 := by
    have : AlgEquiv.restrictNormalHom E (s u) = 1 := AlgEquiv.toLinearMap_injective (b.ext fun i => Subtype.ext <|
      (AlgEquiv.restrictNormal_commutes (s u) E (b i)).trans (θ.injective ((hs u _).trans (hu _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))))))
    show r₀ (AlgEquiv.restrictNormalHom E (s u)) = 1
    rw [this, map_one]
  have c : Continuous π := by
    refine continuous_of_continuousAt_one π (continuousAt_const (y := 1).congr ?_)
    have : ∀ᶠ u : M.H K in 𝓝 1, ∀ a ∈ B, M.gal u a = a := (eventually_all_finset B).2 fun a _ =>
      (((stabilizer_isOpen_of_isIntegral (K := ℚ) a).preimage (M.gal.continuous.comp continuous_subtype_val)).mem_nhds (x := (1 : M.H K)) (by simp) :)
    exact this.mono fun u hu => (ker u hu).symm
  let ψ : C(M.H K, ℂ) := ⟨fun u => (π u).val.trace, (continuous_subtype_val.comp c).matrix_trace⟩
  have ch : Automorphic.IsChar (f 0).n ψ := Automorphic.isChar_iff.2 ⟨π, c, fun _ => rfl⟩
  obtain ⟨δ, hδ⟩ := M.sys K ψ _ ch
  have e := same_system h ((M.aut K δ).2 ⟨ψ, hδ⟩) wγ fun p t g hg => by
    have L := ((h.rules K).2.2.2 p).1
    obtain ⟨y, hy⟩ := L.ex t
    have m := (L.mem y t g hy).2 hg
    let e : AlgebraicClosure K →+* PadicAlgCl p := ((M.e p).comp (M.gal y : Qbar →+* Qbar)).comp (θ : _ →+* Qbar)
    have et : e.comp (algebraMap K _) = t := RingHom.ext fun a => (congrArg (fun w => M.e p (M.gal y w)) (θ.commutes a)).trans (hy a)
    have k := co p e g (s ⟨_, m⟩) fun a => by
      show M.e p (M.gal y (θ (s _ a))) = g.1 • M.e p (M.gal y (θ a))
      rw [hs, ← M.usual, ← AlgEquiv.mul_apply, ← map_mul, ← AlgEquiv.mul_apply, ← map_mul]
      simp [mul_assoc]
    rw [et] at k
    rw [h.well K ψ δ hδ, L.eq y t ψ g hy ch.map_conj, extend, dite_eq_left m]
    exact (tr _).trans k.symm
  obtain rfl := un K φ ψ γ hφ (((h.rules K).2.2.1.congr ψ δ γ hδ).2 e)
  exact ⟨B, fun u hu => by show (π u).val.trace = (π 1).val.trace; rw [ker u hu, map_one]⟩

end GeneralLinearForms.Langlands
