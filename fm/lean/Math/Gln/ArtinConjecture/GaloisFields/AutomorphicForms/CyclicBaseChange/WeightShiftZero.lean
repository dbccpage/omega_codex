import Gln.ArtinConjecture.GaloisFields.Statements.HidaSlices.ApproximantHypotheses
import Gln.ArtinConjecture.GaloisFields.LFunctions.EulerPolynomials.BaseChange
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.InducedAutomorphy.SatakeNormalisation
set_option autoImplicit false
set_option maxHeartbeats 800000
open Filter Polynomial NumberField ArtinSoluble ArtinSoluble.Z
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.BaseChangeConverseProof

theorem euler_gen {π : Form} {w : RamanujanSelberg.Pl π.K} {a : Multiset ℂ} (h : ArtinGalois.Fam.SatAt w π.f.φ a) :
    π.euler w = ofRoots (a.map fun z => ((LocalCorrespondence.lf w).q : ℂ) ^ (-π.x : ℂ) * z) ∧ a.card = π.f.n ∧ (0 : ℂ) ∉ a := by
  obtain ⟨V, hV⟩ := π.exists_isPar w
  obtain ⟨Φ, hΦ⟩ := Form.FC.exists_frob (LocalCorrespondence.lf w)
  obtain ⟨u, e⟩ := (ArtinGaloisProofs.EulerPolynomialBaseChange.sat_par hV a).1 h
  let c : ℂ := ((LocalCorrespondence.lf w).q : ℂ) ^ (-π.x : ℂ)
  refine ⟨Polynomial.funext fun t => (hV.eval_euler hΦ t).trans ?_, ?_, ?_⟩
  · have top : V.inertiaInvariantsKerMonodromy = ⊤ := eq_top_iff.2 fun y _ =>
      Form.FC.mem_inertiaInvariants_ker_monodromy₂.2 ⟨Form.FC.mem_inv.1 (u.2 ▸ trivial), by simp [u.1]⟩
    have k : (V.ρ Φ ^ 1).charpolyRev = ofRoots ((V.ρ Φ).charpoly.roots.map (· ^ 1)) :=
      Polynomial.map_id.symm.trans (ArtinSoluble.Z.charpolyRev_pow (.id ℂ) _ 1)
    simp only [pow_one, Multiset.map_id', e Φ hΦ] at k
    have d : (V.ρ Φ).charpolyRev.eval (t * c) = (1 - (t * c) • V.ρ Φ).det :=
      (RingHom.map_det (evalRingHom (t * c)) _).trans (congrArg _ (by
        ext i j; by_cases h : i = j <;> simp [h, mul_comm (t * c)]))
    refine Eq.trans ?_ (show (ofRoots a).eval (t * c) = _ by
      simp [ofRoots, eval_multiset_prod, Multiset.map_map, mul_comm t c, mul_left_comm, mul_assoc]; rfl)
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


theorem x_zero {π π' : Form} (hx : π.x = 0) (h : π.IsBC π') : π'.x = 0 ∧ π'.f.n = π.f.n := by
  obtain ⟨v, ⟨a0, e0, e1⟩, ⟨a, ha⟩, ⟨b, hb⟩⟩ := ArtinGaloisProofs.EulerPolynomialBaseChange.exists_inducedPlace (h.frob.and
    (((ArtinSoluble.Main.LayerFamilies.tendsto_place_cofinite π.K).eventually π.sph).and ((ArtinSoluble.Main.LayerFamilies.tendsto_place_cofinite π'.K).eventually π'.sph)))
  obtain ⟨-, ea, ca, za⟩ := ArtinGaloisProofs.EulerPolynomialBaseChange.euler_satAt hx (ArtinSoluble.Main.LayerFamilies.satAt π.f.cusp π.sph ha)
  obtain ⟨eb, cb, zb⟩ := euler_gen (ArtinSoluble.Main.LayerFamilies.satAt π'.f.cusp π'.sph hb)
  have hf : resDeg π'.G v / resDeg π.G v ≠ 0 := h.deg_ne_zero v
  set c : ℂ := ((LocalCorrespondence.lf (ArtinSoluble.Main.LayerFamilies.pl π'.K v)).q : ℂ) ^ (-π'.x : ℂ) with hcdef
  have hq := Form.FC.one_lt_q (LocalCorrespondence.lf (ArtinSoluble.Main.LayerFamilies.pl π'.K v))
  have hc : c ≠ 0 := fun e => Form.FC.q_ne _ ((Complex.cpow_eq_zero_iff _ _).1 e).1
  have zc : (0 : ℂ) ∉ b.map fun z => c * z := fun hm => by
    obtain ⟨z, hz, e⟩ := Multiset.mem_map.1 hm
    exact zb ((mul_eq_zero.1 e).resolve_left hc ▸ hz)
  have M := ArtinGaloisProofs.EulerPolynomialBaseChange.eq_of_ofRoots (eb.symm.trans (e1.trans (ofRoots_pow_congr (e0.symm.trans ea) hf))) zc
    (ArtinGaloisProofs.EulerPolynomialBaseChange.filter_pow _ za)
  have hN : π'.f.n = π.f.n := by
    have := congrArg Multiset.card M
    simp only [Multiset.card_map] at this
    rw [← cb, ← ca, this]
  refine ⟨?_, hN⟩
  have P := congrArg (fun s => ‖Multiset.prod s‖) M
  rw [ArtinGaloisProofs.StepWeightsRepresentation.prod_smul_map, Multiset.prod_map_pow, norm_mul, norm_pow, norm_pow, ArtinGaloisProofs.StepWeightsRepresentation.norm_prod_sat π'.f.cusp hb,
    Multiset.map_id', ArtinGaloisProofs.StepWeightsRepresentation.norm_prod_sat π.f.cusp ha, one_pow, mul_one] at P
  have hn : b.card ≠ 0 := by rw [cb]; exact π'.f.pos.ne'
  have h1 : ‖c‖ = 1 := (pow_eq_one_iff_of_nonneg (norm_nonneg _) hn).1 P
  rw [hcdef, Complex.norm_natCast_cpow_of_pos (by omega)] at h1
  have hq' : (1 : ℝ) < ((LocalCorrespondence.lf (ArtinSoluble.Main.LayerFamilies.pl π'.K v)).q : ℝ) := by exact_mod_cast hq
  have h2 : ((LocalCorrespondence.lf (ArtinSoluble.Main.LayerFamilies.pl π'.K v)).q : ℝ) ^ (-π'.x) = 1 := by simpa using h1
  by_contra hx'
  rcases lt_or_gt_of_ne hx' with hlt | hgt
  · exact (Real.one_lt_rpow hq' (by linarith)).ne' h2
  · exact (Real.rpow_lt_one_of_one_lt_of_neg hq' (by linarith)).ne h2

end ArtinGaloisProofs.BaseChangeConverseProof
