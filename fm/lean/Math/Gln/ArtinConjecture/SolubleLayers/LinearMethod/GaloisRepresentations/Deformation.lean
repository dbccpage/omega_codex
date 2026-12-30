import Gln.ArtinConjecture.SolubleLayers.LinearMethod.GaloisRepresentations.GaloisForms.Irreducibility
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.GaloisRepresentations.BoundaryRing.Expansion
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.GaloisRepresentations.SelmerLift.Existence
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.GaloisRepresentations.Frobenius
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.GaloisRepresentations.Nonvanishing.KatzDeterminant
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.GaloisRepresentations.SelmerVanishing
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.GaloisRepresentations.Deformation.LeadingForm
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.GaloisRepresentations.Deformation.FormalPoints
noncomputable section
namespace ArtinSoluble.L.Rep
open IsLocalRing Iwasawa
open Fix (Lev 𝔸 univ chi lower at')
variable {p : ℕ} [Fact p.Prime] {D : Setting p} {X : ArtinSoluble.R.Slice D.toR} [X.Principal]

namespace CharacterDeformation
theorem spans (N : PreRep X) (h : HeckeLaws X) {k : Type} [Field k] {j : N.A →+* k} (inj : Function.Injective j) :
    Submodule.span k (.range (N.ρ.map j)) = ⊤ := by
  obtain ⟨g, G, n, e⟩ := N.exists_gram h
  refine eq_top_mono (Submodule.span_mono (Set.range_comp_subset_range g _)) (Gram.span_eq_top _ (Ne.isUnit ?_))
  refine Eq.trans_ne ?_ ((map_ne_zero_iff (j.comp (algebraMap X.Λ _)) (inj.comp N.injective)).2 fun z : G.det = 0 => n (z ▸ zero_mem _))
  rw [RingHom.map_det]
  congr 1; ext i k
  simp [Gram.gram, ← e, AddMonoidHom.map_trace, Matrix.map_mul]

theorem ties (hX : HeckeLaws X) {Y : SelmerModules X} {M : Y.Lift} {μ} (Φ : Formal μ M) {θ : Sys D X.Λ} (hH : θ.H = X.H) {s}
    (sh : θ.Shears (μ s θ.b)) (N : PreRep X) (j : N.A →+* Φ.k) (inj : Function.Injective j) (sur : ∀ a, ∃ b, j a = algebraMap M.A _ b)
    (alg : ∀ a, j (algebraMap _ _ a) = algebraMap _ _ (toA M a)) (hρ : N.ρ.map j = (rho M).base Φ.k) : N.HasTiesAtWidePoints θ := by
  intro γ piv simple br S k₀ _ x₀ wide
  have : CA.IsCNL M.A := {}
  obtain ⟨F, low, int, hF⟩ := sh
  replace hF {T : Lev D.K} (g : D.IsGoodModulus T.S) := hF T g.R_subset g.deep
  have sF {T : Lev D.K} (g : D.IsGoodModulus T.S) : IsShear (F T) := ⟨int T, (hF g).2.1, (hF g).2.2⟩
  have sS := sF wide.good
  obtain ⟨n, η, E, hE, hη, H⟩ := wide.exists_expand Φ.i Φ.ker _ (F S) sS.F_alg sS.F_univ sS.int
  obtain ⟨ker, frac⟩ := H fun g a => by simp [D.sqrtEps_eq_one (wide.eps g a)]
  have ex : Exp (F S) η E := ⟨sS, fun g => (hE g).1, fun g => (hE g).2⟩
  obtain ⟨k, _, e, ie⟩ : ∃ (k : Type) (_ : Field k) (e : MvPowerSeries (Fin n) Φ.k →+* k), Function.Injective e :=
    have : IsDomain (MvPowerSeries (Fin n) Φ.k) := NoZeroDivisors.to_isDomain _
    ⟨FractionRing (MvPowerSeries (Fin n) Φ.k), inferInstance, _, IsFractionRing.injective _ _⟩
  let _ : Algebra (MvPowerSeries (Fin n) M.A) k := (e.comp (MvPowerSeries.map (algebraMap _ _))).toAlgebra
  obtain ⟨x, hx⟩ : ∃ x : 𝔸 D.B X.Λ S →+* k, ∀ a, x a = e (pt Φ (F S) E a) := ⟨e.comp (pt Φ (F S) E), fun _ => rfl⟩
  let J := (e.comp MvPowerSeries.C).comp j
  have iJ : Function.Injective J := (e.comp MvPowerSeries.C).injective.comp inj
  have eJ : J.comp (algebraMap X.Λ _) = x.comp (algebraMap X.Λ _) := RingHom.ext fun a => by
    simp only [J, RingHom.comp_apply, hx, ex.pt_alg, alg]
  have er : N.ρ.map J = ((rho M).base Φ.k).map (e.comp MvPowerSeries.C) := by rw [← hρ]; rfl
  have ek : RingHom.ker x = RingHom.ker x₀ := Ideal.ext fun a => by rw [RingHom.mem_ker, hx, map_eq_zero_iff e ie]; exact ker a
  have rep₀ := (isLift_rho M).isRep D.isGoodModulus_basePlaces.toIsModulus
  have rep := isRep_series (σ := Fin n) rep₀ (e.comp MvPowerSeries.C) fun a => congrArg e (MvPowerSeries.map_C _ a)
  have gen : Gen (MvPowerSeries (Fin n) M.A) γ x (N.ρ.map J) θ.b := by
    refine ⟨wide_congr ek wide, (ex.based Φ).imp fun _ h => ⟨h.1, fun a => (hx _).trans (congrArg e (h.2 a))⟩, er ▸ rep,
      spans N hX iJ, fun g ne => ?_⟩
    rw [er]
    refine det_series ie (fun _ => rfl) rep.p_mem ((toA M).comp (algebraMap _ _)) _ _ ((hx _).trans (congrArg e (ex.pt_univ Φ g)))
      (by rw [MvPowerSeries.constantCoeff_map, ex.const, map_one]) fun z => ne ((chi_congr ek g).2 ((hη g).1 ?_))
    rw [← (MvPowerSeries.map ((algebraMap _ Φ.k).comp (toA M))).map_one] at z
    exact Units.ext (MvPowerSeries.ext fun d => (injective_iff_map_eq_zero ((algebraMap _ Φ.k).comp (toA M))).2
      (fun _ => eq_zero_of Φ) (congrArg (MvPowerSeries.coeff d) z))
  obtain ⟨l, hl⟩ : ∃ l, IsLineMat 1 (N.ρ.map J γ) l 0 0 := by
    rw [line_iff, MatRep.map_apply, Amitsur.charpolyRev_map, simple_map iJ]; exact ⟨piv.root, simple⟩
  refine ⟨MvPowerSeries (Fin n) M.A, k, inferInstance, inferInstance, inferInstance, inferInstance, x, J, l, ek, iJ, eJ,
    fun a f g g0 h => ?_, gen.sound br hl, Hyp.solves ⟨gen, eJ ▸ iJ.comp N.injective, fun w a b c φ d f => ?_, fun w a b => ?_, ?_, ?_⟩⟩
  · obtain ⟨u, v, v0, h⟩ := frac (j a) f g (fun z => g0 (ek.ge z)) (ie (by
      rw [MvPowerSeries.smul_eq_C_mul, e.map_mul, ← pt_apply, ← pt_apply, ← hx, ← hx]; exact h))
    obtain ⟨b, hb⟩ := sur a
    rw [i_alg, i_alg, hb] at h
    exact (exists_eq Φ v0 h).imp fun c h => inj (by rw [alg, h, hb])
  · rw [MatRep.map_apply, Amitsur.charpolyRev_map, N.frob w a b c φ d f, Polynomial.map_map, eJ, hH]
  · rw [hH] at b ⊢
    exact (hX.H_c w a ▸ (simple_reflect (hX.H_natDegree w a)).2 b).of_mul
  · obtain ⟨w, a, g, d, φ, f, -⟩ := hX.pivot ∅ (isPrimeSet_empty _)
    obtain ⟨G, a, b, -, c, -⟩ := exists_general (a <| .inr ·) g d f
    exact ⟨G, a, b, c⟩
  rw [er]
  refine leads_of e (fun _ => rfl) rep₀ fun τ _ T le hT cT g tame g1 => ?_
  choose a _ a1 a0 using tame
  obtain ⟨η', kl, val⟩ := exists_deform (p := p) (η.comp (Torus.map (Cl.map le_rfl le)).toMonoidHom) (fun i => toTorus _ T.S (g i))
    (fun i => (congrArg η (Fix.torus_map le_rfl le (g i))).trans ((hη _).2 ((chi_congr ek _).1 (g1 i))))
    (fun i => (Torus.lift (a i)).toMonoidHom) (fun i => by simpa using a1 i) fun i j n => by simpa using a0 i j n
  have c (t) : (η' t).1.constantCoeff = 1 := by rw [← const_kill, kl]; exact ex.const _
  obtain ⟨E', hE'⟩ := exists_series (algebraMap X.Λ (BoundaryRing D X.Λ)) η' c
  have ex' : Exp (F T) η' E' := ⟨sF hT.toIsGoodModulus, c, hE'⟩
  refine ⟨pt Φ (F T) E', ex'.based Φ, fun a => ?_, fun i => ⟨_, by
    rw [ex'.pt_univ, val, RingHom.map_add, RingHom.map_one, MvPowerSeries.map_X]⟩, ex'.divides Φ hT cT (hF hT.toIsGoodModulus).1⟩
  rw [hx, pt_apply, pt_apply, kill_map, low, kill_series (Torus.map (Cl.map le_rfl le)) E' E
    (fun t => by rw [ex.E_of, MvPowerSeries.constantCoeff_map, ex.const, map_one]) fun t => by rw [hE', ex.E_of, kill_map, kl]; rfl]
end CharacterDeformation

theorem Imports.exists_preRep {θ : Bool → Bool → Sys D X.Λ} (h : Imports θ) : ∃ M : PreRep X, ∀ s b, M.HasTiesAtWidePoints (θ s b) := by
  obtain ⟨Y, μ, P, sh⟩ := h.bundles
  have hX := (h.laws true).toHeckeLaws
  have kills (s b) : Kills (μ s b) := (h.laws s).kills (P.isSys s b) (sh s b)
  obtain ⟨M⟩ := Y.nonempty_lift
  obtain ⟨Φ⟩ := P.nonempty_formal hX M kills
  obtain ⟨N, j, a, b, c, d⟩ := CharacterDeformation.exists_image Φ fun w n g d φ f l =>
    have m : w ∉ D.pR := (·.elim g.1 n)
    CharacterDeformation.frob_rho M _ (d.2 ⟨f.mem_D, φ.2⟩)
      (P.charpolyRev_frob hX M (kills true) n g d f l (hX.H_coeff_zero w m) (hX.H_natDegree w m) (hX.H_axis w m φ f) _)
  exact ⟨N, fun s t => CharacterDeformation.ties hX Φ ((h.laws s).H_eq t) (s := s) (by rw [(h.laws s).b_eq]; exact sh s t) N j a b c d⟩

end ArtinSoluble.L.Rep
