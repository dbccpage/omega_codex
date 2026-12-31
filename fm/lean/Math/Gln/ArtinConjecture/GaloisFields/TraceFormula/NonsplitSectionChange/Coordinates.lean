import Gln.ArtinConjecture.GaloisFields.TraceFormula.NonsplitSectionChange.QuadraticDecomposition
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Filter
open scoped Classical Topology
noncomputable section
namespace ArtinGaloisProofs.QuadraticExtensionCoordinates
open LocalCorrespondence LocalCorrespondence.LF ArtinGalois.EllipticWhittakerLocal

variable {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k] {G : Glob F k} (Q : QL G)

def re (z : Q.x.K) : Q.y.K := Classical.choose (decomp Q z)
def im (z : Q.x.K) : Q.y.K := Classical.choose (Classical.choose_spec (decomp Q z))

theorem re_im (z : Q.x.K) : Q.e.f (re Q z) + Q.δv * Q.e.f (im Q z) = z :=
  Classical.choose_spec (Classical.choose_spec (decomp Q z))

theorem sig_ab (a b : Q.y.K) : Q.σ (Q.e.f a + Q.δv * Q.e.f b) = Q.e.f a - Q.δv * Q.e.f b := by
  rw [map_add, map_mul, conj_embedding_eq, conj_embedding_eq, sig_delta]; ring

theorem uniq {a b a' b' : Q.y.K} (h : Q.e.f a + Q.δv * Q.e.f b = Q.e.f a' + Q.δv * Q.e.f b') : a = a' ∧ b = b' := by
  have h2 := congrArg Q.σ h
  rw [sig_ab, sig_ab] at h2
  have e1 : (2 : Q.x.K) * (Q.e.f a - Q.e.f a') = 0 := by linear_combination h + h2
  have e2 : (2 * Q.δv) * (Q.e.f b - Q.e.f b') = 0 := by linear_combination h - h2
  have t1 : Q.e.f a - Q.e.f a' = 0 := (mul_eq_zero.1 e1).resolve_left (two_ne Q)
  have t2 : Q.e.f b - Q.e.f b' = 0 := (mul_eq_zero.1 e2).resolve_left (mul_ne_zero (two_ne Q) (nonsplitDelta_ne_zero Q))
  rw [← map_sub] at t1 t2
  exact ⟨sub_eq_zero.1 ((map_eq_zero_iff _ Q.e.f.injective).1 t1), sub_eq_zero.1 ((map_eq_zero_iff _ Q.e.f.injective).1 t2)⟩

theorem re_ab (a b : Q.y.K) : re Q (Q.e.f a + Q.δv * Q.e.f b) = a := (uniq Q (re_im Q _)).1
theorem im_ab (a b : Q.y.K) : im Q (Q.e.f a + Q.δv * Q.e.f b) = b := (uniq Q (re_im Q _)).2

theorem embedding_re (z : Q.x.K) : Q.e.f (re Q z) = (z + Q.σ z) / 2 := by
  have h := re_im Q z
  have h2 := sig_ab Q (re Q z) (im Q z)
  rw [h] at h2
  rw [h2, eq_div_iff (two_ne Q)]
  nth_rewrite 2 [← h]
  ring

theorem embedding_im (z : Q.x.K) : Q.e.f (im Q z) = (z - Q.σ z) / (2 * Q.δv) := by
  have h := re_im Q z
  have h2 := sig_ab Q (re Q z) (im Q z)
  rw [h] at h2
  rw [h2, eq_div_iff (mul_ne_zero (two_ne Q) (nonsplitDelta_ne_zero Q))]
  nth_rewrite 2 [← h]
  ring

theorem norm_sub_e (a b : Q.y.K) : ‖a - b‖ = Real.sqrt ‖Q.e.f a - Q.e.f b‖ := by
  rw [← map_sub, ArtinGaloisProofs.InertUnramifiedVector.norm_e, Real.sqrt_sq (norm_nonneg _)]

theorem cont_of_e {f : Q.x.K → Q.y.K} {h : Q.x.K → Q.x.K} (hh : Continuous h) (hf : ∀ z, Q.e.f (f z) = h z) :
    Continuous f := by
  rw [continuous_iff_continuousAt]
  intro z0
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  have e : ∀ z, ‖f z - f z0‖ = Real.sqrt ‖h z - h z0‖ := fun z => by rw [norm_sub_e, hf, hf]
  simp only [e]
  have h2 := ((hh.tendsto z0).sub_const (h z0)).norm
  rw [sub_self, norm_zero] at h2
  have h3 := (Real.continuous_sqrt.tendsto 0).comp h2
  rw [Real.sqrt_zero] at h3
  exact h3

theorem re_cont : Continuous (re Q) :=
  cont_of_e Q ((continuous_id.add Q.cont).div_const _) (embedding_re Q)

theorem im_cont : Continuous (im Q) :=
  cont_of_e Q ((continuous_id.sub Q.cont).div_const _) (embedding_im Q)

def iota (v : Fin 2 → Q.y.K) : Q.x.K := Q.e.f (v 0) + Q.δv * Q.e.f (v 1)

theorem iota_cont : Continuous (iota Q) :=
  (Q.e.cont.comp (continuous_apply 0)).add (continuous_const.mul (Q.e.cont.comp (continuous_apply 1)))

def quadraticCoordHomeomorph : (Fin 2 → Q.y.K) ≃ₜ Q.x.K where
  toFun := iota Q
  invFun z := ![re Q z, im Q z]
  left_inv v := by
    funext i
    fin_cases i
    · exact re_ab Q _ _
    · exact im_ab Q _ _
  right_inv z := re_im Q z
  continuous_toFun := iota_cont Q
  continuous_invFun := continuous_pi fun i => by
    fin_cases i
    · exact re_cont Q
    · exact im_cont Q

theorem quadraticCoordHomeomorph_apply (v : Fin 2 → Q.y.K) : quadraticCoordHomeomorph Q v = iota Q v := rfl

theorem iota_add (v w : Fin 2 → Q.y.K) : iota Q (v + w) = iota Q v + iota Q w := by
  simp only [iota, Pi.add_apply, map_add]; ring

theorem psi_iota (v u : Fin 2 → Q.y.K) :
    Q.Dx.ψ (iota Q v * iota Q u) = Q.Dy.ψ (v 0 * u 1 + v 1 * u 0) := by
  obtain ⟨d2, hd2⟩ : ∃ d2 : Q.y.K, Q.e.f d2 = Q.δv * Q.δv := by
    have : Q.σ (Q.δv * Q.δv) = Q.δv * Q.δv := by rw [map_mul, sig_delta]; ring
    obtain ⟨d, hd⟩ := (Q.fix _).1 this
    exact ⟨d, hd⟩
  have e : iota Q v * iota Q u = Q.e.f (v 0 * u 0 + d2 * (v 1 * u 1)) + Q.δv * Q.e.f (v 0 * u 1 + v 1 * u 0) := by
    simp only [iota, map_add, map_mul, hd2]; ring
  rw [e, AddChar.map_add_eq_mul, Q.triv, one_mul, Q.psiF]
  rfl

end ArtinGaloisProofs.QuadraticExtensionCoordinates
