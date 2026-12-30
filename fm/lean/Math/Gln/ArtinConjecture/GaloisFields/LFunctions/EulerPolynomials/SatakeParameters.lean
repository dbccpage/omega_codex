import Gln.ArtinConjecture.GaloisFields.Statements.HidaSlices.BaseChangeFamilies
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.StrongMultiplicityOne.Main
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.CuspFormSpan.SphericalCuspidal
import Gln.ArtinConjecture.SolubleLayers.Main.LayerFamilies.InitialFormBaseChange
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.FormCusp
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 200000
open Filter Polynomial NumberField ArtinSoluble ArtinSoluble.Z
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.EulerPolynomialBaseChange

theorem smUnr : ArtinGalois.Fam.SatakeIffUnramifiedParameter := (ArtinGalois.Fam.localParametersOfSameSpace_holds ArtinGalois.Fam.nonzeroMembersCuspidalSameSpace_holds).2

variable {π : Form} {w : RamanujanSelberg.Pl π.K}

theorem sat_par {V : LocalCorrespondence.WD (LocalCorrespondence.lf w) π.f.n} (h : π.IsPar w V) (a : Multiset ℂ) :
    ArtinGalois.Fam.SatAt w π.f.φ a ↔ V.Unr ∧ ∀ Φ, LocalCorrespondence.LF.deg Φ = -1 → (V.ρ Φ).charpoly.roots = a := by
  obtain ⟨ar, ε, r, σ, L, l, i⟩ := h
  exact smUnr π.K π.f.n π.f.φ π.f.pos ⟨π.f.cusp, π.sph⟩ ar ε r L w V a ⟨σ, ⟨π.sph, l⟩, i⟩

theorem satAt_of_unr {V : LocalCorrespondence.WD (LocalCorrespondence.lf w) π.f.n} (h : π.IsPar w V) (u : V.Unr) :
    ∃ a, ArtinGalois.Fam.SatAt w π.f.φ a := by
  obtain ⟨Φ0, h0⟩ := Form.FC.exists_frob (LocalCorrespondence.lf w)
  refine ⟨(V.ρ Φ0).charpoly.roots, (sat_par h _).2 ⟨u, fun Φ hΦ => ?_⟩⟩
  have e : V.ρ Φ = V.ρ Φ0 := Matrix.toLin'.injective (LinearMap.ext fun y => by
    simpa [Matrix.toLin'_apply] using
      Form.FC.act_congr (y := y) (V := V) (u.2 ▸ trivial) (hΦ.trans h0.symm))
  rw [e]

theorem euler_satAt (hx : π.x = 0) {a : Multiset ℂ} (h : ArtinGalois.Fam.SatAt w π.f.φ a) :
    (∃ V, π.IsPar w V ∧ V.Unr) ∧ π.euler w = ofRoots a ∧ a.card = π.f.n ∧ (0 : ℂ) ∉ a := by
  obtain ⟨V, hV⟩ := π.exists_isPar w
  obtain ⟨Φ, hΦ⟩ := Form.FC.exists_frob (LocalCorrespondence.lf w)
  obtain ⟨u, e⟩ := (sat_par hV a).1 h
  refine ⟨⟨V, hV, u⟩, Polynomial.funext fun t => ?_, ?_, ?_⟩
  · refine (hV.eval_euler hΦ t).trans ?_
    have top : V.inertiaInvariantsKerMonodromy = ⊤ := eq_top_iff.2 fun y _ =>
      Form.FC.mem_inertiaInvariants_ker_monodromy₂.2 ⟨Form.FC.mem_inv.1 (u.2 ▸ trivial), by simp [u.1]⟩
    have k : (V.ρ Φ ^ 1).charpolyRev = ofRoots ((V.ρ Φ).charpoly.roots.map (· ^ 1)) :=
      Polynomial.map_id.symm.trans (ArtinSoluble.Z.charpolyRev_pow (.id ℂ) _ 1)
    simp only [pow_one, Multiset.map_id', e Φ hΦ] at k
    simp only [hx, Complex.ofReal_zero, neg_zero, Complex.cpow_zero, mul_one]
    have d : (V.ρ Φ).charpolyRev.eval t = (1 - t • V.ρ Φ).det :=
      (RingHom.map_det (evalRingHom t) _).trans (congrArg _ (by
        ext i j; by_cases h : i = j <;> simp [h, mul_comm t]))
    rw [← k, d, ← LinearMap.det_toLin', ← LinearMap.det_conj _ (.ofTop _ top), map_sub, map_smul, Matrix.toLin'_one]
    rfl
  · rw [← e Φ hΦ, ← (IsAlgClosed.splits (V.ρ Φ).charpoly).natDegree_eq_card_roots,
      Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
  · rw [← e Φ hΦ, Polynomial.mem_roots (Matrix.charpoly_monic _).ne_zero, Polynomial.IsRoot]
    intro h0
    have hU : IsUnit (V.ρ Φ).det := (Matrix.isUnit_iff_isUnit_det _).1 ((Group.isUnit Φ).map V.ρ)
    have h1 := Matrix.det_eq_sign_charpoly_coeff (V.ρ Φ)
    rw [Polynomial.coeff_zero_eq_eval_zero, h0, mul_zero] at h1
    exact hU.ne_zero h1

theorem eventually_cofinite_of_almostAll {k : DworkFamily.St.Fld} [NumberField k] {P : QPlace → Prop} (h : ∀ᶠ v in almostAll, P v) :
    ∀ᶠ w in cofinite, ∀ v, ArtinSoluble.Main.LayerFamilies.pl k v = w → P v := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 (eventually_comap.1 h)
  have fin := Ideal.finite_factors (I := Ideal.span {((N.factorial : ℕ) : 𝓞 k)}) (by
    simp [Nat.factorial_ne_zero])
  filter_upwards [fin.compl_mem_cofinite] with w hw v e
  refine hN v.char (le_of_not_gt fun lt => hw ?_) v rfl
  refine Ideal.dvd_span_singleton.2 ?_
  subst e
  obtain ⟨m, hm⟩ := Nat.dvd_factorial v.char_prime.pos lt.le
  rw [hm, Nat.cast_mul]
  exact Ideal.mul_mem_right _ _ (ArtinSoluble.Main.LayerFamilies.natCast_mem_place_iff.2 v.char_mem)

theorem exists_inducedPlace {P : QPlace → Prop} (h : ∀ᶠ v in almostAll, P v) : ∃ v, P v := by
  have h' := eventually_cofinite_of_almostAll (k := ⊥) h
  obtain ⟨w, hw⟩ := h'.exists
  obtain ⟨v, e⟩ := ArtinSoluble.Main.LayerFamilies.place_surjective₃ w
  exact ⟨v, hw v e⟩

end ArtinGaloisProofs.EulerPolynomialBaseChange
