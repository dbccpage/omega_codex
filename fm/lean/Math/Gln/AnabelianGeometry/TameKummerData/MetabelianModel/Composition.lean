import Gln.AnabelianGeometry.TameKummerData.MetabelianModel.ParametrizedPairs

namespace TameKummerData
namespace G5Data

variable {R : Type} [CommRing R] (D : G5Data R)

def g5comp (b c : D.Pr × D.Pr) : D.Pr × D.Pr :=
  ((1, b.1.2 + D.lin b c.1.2), (1, b.2.2 + D.lin b c.2.2))

theorem magnusPair_lin_comp (b c : D.Pr × D.Pr) (m : Fin 2 → R) :
    D.lin (D.g5comp b c) m = D.lin b (D.lin c m) := by
  apply fin_two_vec_ext <;> simp only [g5comp, magnusPair_lin_apply_zero, magnusPair_lin_apply_one, Pi.add_apply] <;> ring

theorem exists_fixesProductOfGenerators_comp (b c : D.Pr × D.Pr) (hb : D.FixesProductOfGenerators b) (hc' : D.FixesProductOfGenerators c) :
    ∃ d, D.FixesProductOfGenerators d ∧ (∀ g, D.be d g = D.be b (D.be c g)) ∧ D.mu d = D.mu b * D.mu c := by
  have hbe : ∀ g, D.be (D.g5comp b c) g = D.be b (D.be c g) := fun g => by
    simp only [be, magnusPair_lin_comp]
  refine ⟨D.g5comp b c, ⟨⟨rfl, ?_⟩, ⟨rfl, ?_⟩, ?_⟩, hbe, ?_⟩
  · show D.pa (b.1.2 + D.lin b c.1.2) = 0
    rw [pa_map_add₂, D.pa_lin_eq_pa b hb.1.2 hb.2.1.2, hb.1.2, hc'.1.2, add_zero]
  · show D.pa (b.2.2 + D.lin b c.2.2) = 0
    rw [pa_map_add₂, D.pa_lin_eq_pa b hb.1.2 hb.2.1.2, hb.2.1.2, hc'.2.1.2, add_zero]
  · rw [hbe, hc'.2.2, hb.2.2]
  · show D.QuotientCoordinate₂ (D.lin (D.g5comp b c) dx) = D.mu b * D.mu c
    rw [magnusPair_lin_comp, D.quotientCoordinate_lin_eq_mu_mul b (congrArg Prod.snd hb.2.2)]; rfl

theorem exists_fixesProductOfGenerators_inverse [IsDomain R] (hc : D.Coprime) (b : D.Pr × D.Pr) (hb : D.FixesProductOfGenerators b) :
    ∃ c, D.FixesProductOfGenerators c ∧ ∀ g, D.be b (D.be c g) = g ∧ D.be c (D.be b g) = g := by
  obtain ⟨s, hs⟩ := D.NN_mu_of_fixesProductOfGenerators hc b hb
  obtain ⟨u, hu⟩ := hc.nn_unit s
  have hui : (u : R) * ((u⁻¹ : Rˣ) : R) = 1 := Units.mul_inv u
  obtain ⟨c, hcX, hcm⟩ := D.exists_fixesProductOfGenerators_mu_eq ((u⁻¹ : Rˣ) : R)
    ⟨-(s * ((u⁻¹ : Rˣ) : R)), by linear_combination hui - ((u⁻¹ : Rˣ) : R) * hu⟩
  obtain ⟨d, hd, hdg, hdm⟩ := D.exists_fixesProductOfGenerators_comp b c hb hcX
  obtain ⟨d', hd', hdg', hdm'⟩ := D.exists_fixesProductOfGenerators_comp c b hcX hb
  have e1 : d = D.parametrizedPair 0 := D.eq_of_fixesProductOfGenerators_of_mu_eq hc _ _ hd (D.fixesProductOfGenerators_parametrizedPair 0)
    (by rw [hdm, mu_parametrizedPair_zero, hs, ← hu, hcm, hui])
  have e2 : d' = D.parametrizedPair 0 := D.eq_of_fixesProductOfGenerators_of_mu_eq hc _ _ hd' (D.fixesProductOfGenerators_parametrizedPair 0)
    (by rw [hdm', mu_parametrizedPair_zero, hs, ← hu, hcm, mul_comm, hui])
  refine ⟨c, hcX, fun g => ⟨?_, ?_⟩⟩
  · rw [← hdg, e1, be_parametrizedPair_zero]
  · rw [← hdg', e2, be_parametrizedPair_zero]

theorem eq_quotientCoordinate_smul_dx_add_smul_xy (m : Fin 2 → R) :
    m = D.QuotientCoordinate₂ m • dx + (((D.T0⁻¹ : Rˣ) : R) * m 1) • D.xy.2 := by
  apply fin_two_vec_ext
  · simp only [QuotientCoordinate₂, Pi.add_apply, Pi.smul_apply, smul_eq_mul, dx_apply_zero, xy_snd_apply_zero]; ring
  · simp only [QuotientCoordinate₂, Pi.add_apply, Pi.smul_apply, smul_eq_mul, dx_apply_one, xy_snd_apply_one]
    linear_combination (-(m 1)) * D.T0_mul_inv_T0

theorem quotientCoordinate_xy : D.QuotientCoordinate₂ D.xy.2 = 0 := by
  simp only [QuotientCoordinate₂, xy_snd_apply_zero, xy_snd_apply_one]; linear_combination (-1 : R) * D.T0_mul_inv_T0

theorem eq_smul_xy_of_quotientCoordinate_eq_zero (m : Fin 2 → R) (h : D.QuotientCoordinate₂ m = 0) :
    m = (((D.T0⁻¹ : Rˣ) : R) * m 1) • D.xy.2 := by
  have := D.eq_quotientCoordinate_smul_dx_add_smul_xy m
  rw [h, zero_smul, zero_add] at this
  exact this

theorem mu_eq_map_mu_of_lin_semiconj [IsDomain R] (σ : R ≃+* R) (L : (Fin 2 → R) ≃+ (Fin 2 → R))
    (hL : ∀ (r : R) (m : Fin 2 → R), L (r • m) = σ r • L m)
    (hv : ∀ m : Fin 2 → R, (∃ r : R, m = r • D.xy.2) ↔ ∃ r : R, L m = r • D.xy.2)
    (b b' : D.Pr × D.Pr) (_hb : D.FixesProductOfGenerators b) (hb' : D.FixesProductOfGenerators b')
    (hcomm : ∀ m : Fin 2 → R, D.lin b' (L m) = L (D.lin b m)) :
    D.mu b' = σ (D.mu b) := by
  obtain ⟨r0, hr0⟩ := (hv D.xy.2).mp ⟨1, (one_smul _ _).symm⟩
  have hML : ∀ m, D.QuotientCoordinate₂ (L m) = σ (D.QuotientCoordinate₂ m) * D.QuotientCoordinate₂ (L dx) := by
    intro m
    have hLm : L m = σ (D.QuotientCoordinate₂ m) • L dx + σ (((D.T0⁻¹ : Rˣ) : R) * m 1) • (r0 • D.xy.2) := by
      rw [← hr0, ← hL, ← hL, ← L.map_add, ← D.eq_quotientCoordinate_smul_dx_add_smul_xy m]
    rw [hLm, quotientCoordinate_add, quotientCoordinate_smul, quotientCoordinate_smul, quotientCoordinate_smul, quotientCoordinate_xy]; ring
  have hl : D.QuotientCoordinate₂ (L dx) ≠ 0 := by
    intro h0
    obtain ⟨r, hr⟩ := (hv dx).mpr ⟨_, D.eq_smul_xy_of_quotientCoordinate_eq_zero _ h0⟩
    have c0 := congrFun hr 0
    have c1 := congrFun hr 1
    simp only [Pi.smul_apply, smul_eq_mul, dx_apply_zero, dx_apply_one, xy_snd_apply_zero, xy_snd_apply_one] at c0 c1
    exact D.T0.ne_zero (by linear_combination -c1 + (D.T0 : R) * c0)
  have k1 := D.quotientCoordinate_lin_eq_mu_mul b' (congrArg Prod.snd hb'.2.2) (L dx)
  rw [hcomm dx, hML] at k1
  exact (mul_right_cancel₀ hl k1).symm

theorem hasZeroSecondCoordinate_of_conj_x [IsDomain R] (hc : D.Coprime) (g : D.Pr) (hg : D.Mem g)
    (h : D.Ix (D.mul (D.mul g D.x) (D.inv g))) : D.Ix g := by
  refine ⟨hg, ?_⟩
  have h1 := h.2
  simp only [mul, inv, x, Pi.add_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul,
    Units.val_mul, dx_apply_one] at h1
  have hu : (g.1 : R) * ((g.1⁻¹ : Rˣ) : R) = 1 := Units.mul_inv _
  have : D.e0 * g.2 1 = 0 := by
    simp only [e0]; linear_combination -h1 - (D.T0 : R) * g.2 1 * hu
  exact (mul_eq_zero.mp this).resolve_left hc.e0_ne

end G5Data
end TameKummerData
