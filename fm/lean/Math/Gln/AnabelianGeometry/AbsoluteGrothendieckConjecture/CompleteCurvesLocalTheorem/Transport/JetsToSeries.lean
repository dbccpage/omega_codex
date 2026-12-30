import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.Transport.ValuesModuloEigensections
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.Transport.SenOperatorEquivariance
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataSplitting.PureWeightJets.VanishingOrder
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TransportRankOne.PolydiscTransport.LatticeMapEquality

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Tr
open AbsoluteGrothendieck.L0 AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.W71.Ch AbsoluteGrothendieck.W71.Js AbsoluteGrothendieck.TransportRankOne.Tra PowerSeries Matrix
noncomputable section
variable {p : ℕ} [Fact p.Prime] {CC CC1 : Type} [NontriviallyNormedField CC] [CharZero CC]
  [NontriviallyNormedField CC1] [CharZero CC1] {R R1 h : ℕ}

def tr_j (io : ℂ_[p] →+* CC) (β : (Fin h → ℤ_[p]) → CC) : padicComplexPowerSeries p h →+* PowerSeries CC :=
  (MvPowerSeries.substAlgHom (R := CC) (hasSubst_es_sub_one₂ β)).toRingHom.comp (MvPowerSeries.map io)

theorem tr_j_apply (io : ℂ_[p] →+* CC) (β : (Fin h → ℤ_[p]) → CC) (f : padicComplexPowerSeries p h) : tr_j io β f = onS io β f := by
  show (MvPowerSeries.substAlgHom (R := CC) (hasSubst_es_sub_one₂ β)) _ = _
  rw [MvPowerSeries.coe_substAlgHom]
  rfl

def tr_k (io : ℂ_[p] →+* CC) (β : (Fin h → ℤ_[p]) → CC) : padicIntMvPowerSeries p h →+* PowerSeries CC :=
  (tr_j io β).comp (MvPowerSeries.map (GaussFieldAbelConverse.zc p))

theorem tr_k_eq (io : ℂ_[p] →+* CC) (β : (Fin h → ℤ_[p]) → CC) : ⇑(tr_k io β) = onZ io β :=
  funext fun _ => tr_j_apply io β _

theorem restrict_eq_add_X_pow_smul_of_mem_Z (io : ℂ_[p] →+* CC) (β : (Fin h → ℤ_[p]) → CC) {n : ℕ} (W : Fin n → Fin R → padicIntMvPowerSeries p h)
    {N : Submodule (PowerSeries CC) (Fin R → PowerSeries CC)} (hW : ∀ f, (fun r => onZ io β (W f r)) ∈ N) (k : ℕ)
    {v : Fin R → padicComplexPowerSeries p h} (hv : v ∈ tr_Z W k) :
    ∃ u ∈ N, ∃ v', (fun r => tr_j io β (v r)) = u + (X : PowerSeries CC) ^ (k + 1) • v' := by
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hv
  obtain ⟨g, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 ha
  choose v' hv' using fun r => (X_pow_dvd_iff (n := k + 1) (φ := tr_j io β (b r))).2 fun m hm => by
    rw [tr_j_apply]; exact onS_Z io β (hb r trivial) m (by omega)
  refine ⟨_, N.sum_mem (t := Finset.univ) fun f _ => N.smul_mem (tr_j io β (g f)) (hW f), v', funext fun r => ?_⟩
  simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_add, map_sum, map_mul, hv', onZ,
    tr_j_apply io β (MvPowerSeries.map _ _)]

theorem restrict_eq_add_X_pow_smul_of_mem_Y (io : ℂ_[p] →+* CC) (β : (Fin h → ℤ_[p]) → CC) {n e : ℕ} (W : Fin n → Fin R → padicIntMvPowerSeries p h)
    {u : Fin e → padicComplexPowerSeries p h} (hu : ∀ l, tr_j io β (u l) = 0)
    {N : Submodule (PowerSeries CC) (Fin R → PowerSeries CC)} (hW : ∀ f, (fun r => onZ io β (W f r)) ∈ N) (k : ℕ)
    {v : Fin R → padicComplexPowerSeries p h} (hv : v ∈ tr_Y W u k) :
    ∃ u ∈ N, ∃ v', (fun r => tr_j io β (v r)) = u + (X : PowerSeries CC) ^ (k + 1) • v' := by
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hv
  have h0 : ∀ r, tr_j io β (b r) = 0 := fun r =>
    (Ideal.span_le (I := RingHom.ker (tr_j io β))).2 (by rintro _ ⟨l, rfl⟩; exact hu l) (hb r trivial)
  simp only [Pi.add_apply, map_add, h0, add_zero]
  exact restrict_eq_add_X_pow_smul_of_mem_Z io β W hW k ha

theorem tr_cyc (Γ : PowerSeries CC →+* PowerSeries CC1) (hΓ : Function.Injective Γ)
    (Ω : Matrix (Fin R1) (Fin R) (PowerSeries CC1)) {T B : Matrix (Fin R1) (Fin R1) (PowerSeries CC1)}
    {N : Submodule (PowerSeries CC1) (Fin R1 → PowerSeries CC1)} (hN : tr_St T N)
    (hT : (1 - T) * T = (X : PowerSeries CC1) • B) {d : Fin R → PowerSeries CC} {r0 : Fin R} (hd : d r0 ≠ 0)
    (h1 : ∀ (k : ℕ) r l, ∃ u ∈ N, ∃ v', tr_G Γ Ω (koszulContraction d (Pi.single r 1) (Pi.single l 1)) =
      u + (X : PowerSeries CC1) ^ (k + 1) • v')
    (h2 : ∀ r, ∃ u ∈ N, ∃ v', (fun i => Ω i r) = u + (X : PowerSeries CC1) ^ (0 + 1) • v')
    {w : Fin R → PowerSeries CC} (hw : w ⬝ᵥ d = 0) : tr_G Γ Ω w ∈ N := by
  have a1 : tr_G Γ Ω (koszulContraction d (Pi.single r0 1) w) ∈ N := by
    rw [kos_exp]
    simp only [map_sum, LinearMap.map_smulₛₗ]
    exact N.sum_mem fun r _ => N.sum_mem fun l _ => N.smul_mem _ (tr_krull fun k => h1 k r l)
  rw [koszulContraction, hw, zero_smul, sub_zero, single_one_dotProduct, LinearMap.map_smulₛₗ] at a1
  choose u hu v' hv' using h2
  have a2 : tr_G Γ Ω w = ∑ r, Γ (w r) • u r + (X : PowerSeries CC1) • ∑ r, Γ (w r) • v' r := by
    rw [tr_G_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun r _ => by rw [hv', zero_add, pow_one, smul_add, smul_comm (Γ (w r)) X]
  have a3 : ∑ r, Γ (w r) • u r ∈ N := N.sum_mem fun r _ => N.smul_mem _ (hu r)
  rw [a2, smul_add, N.add_mem_iff_right (N.smul_mem _ a3), smul_smul] at a1
  rw [a2]
  exact N.add_mem a3 (tr_sat hN hT (mul_ne_zero ((map_ne_zero_iff Γ hΓ).2 hd) X_ne_zero) a1)

theorem semilinear_theta_commutator_series (γ : CC →+* CC1) (c : CC1) (T : Matrix (Fin R) (Fin R) (PowerSeries CC))
    (T1 : Matrix (Fin R1) (Fin R1) (PowerSeries CC1)) (A : Matrix (Fin R1) (Fin R) (PowerSeries CC1))
    (α : PowerSeries CC1) (w : Fin R → PowerSeries CC) :
    tr_G (mapRescaleRingHom γ c) ((A.map fun f => X * derivative (R := CC1) f) + T1 * A - A * T.map (mapRescaleRingHom γ c) - α • A) w =
      tr_Th T1 (tr_G (mapRescaleRingHom γ c) A w) - tr_G (mapRescaleRingHom γ c) A (tr_Th T w) - α • tr_G (mapRescaleRingHom γ c) A w := by
  have e3 : (fun r => mapRescaleRingHom γ c (tr_Th T w r)) = (fun r => X * derivative (R := CC1) (mapRescaleRingHom γ c (w r))) +
      T.map (mapRescaleRingHom γ c) *ᵥ fun r => mapRescaleRingHom γ c (w r) := funext fun r => (Th_map_rescaleMap γ c T w r).symm
  simp only [tr_G_apply, e3, sub_mulVec, add_mulVec, smul_mulVec, ← mulVec_mulVec, mulVec_add]
  funext i
  show _ = X * derivative (R := CC1) _ + _ - _ - _
  simp only [Pi.sub_apply, Pi.add_apply]
  have e2 : X * derivative (R := CC1) ((A *ᵥ fun r => mapRescaleRingHom γ c (w r)) i) =
      ((A.map fun f => X * derivative (R := CC1) f) *ᵥ fun r => mapRescaleRingHom γ c (w r)) i +
        (A *ᵥ fun r => X * derivative (R := CC1) (mapRescaleRingHom γ c (w r))) i := by
    simp only [Matrix.mulVec, dotProduct, map_sum, Derivation.leibniz, smul_eq_mul, Matrix.map_apply, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [e2]
  ring

theorem sum_semilinear_mul_boundary {A A1 : Type} [CommRing A] [CommRing A1] (P : A →+* A1) (Φ : Matrix (Fin R1) (Fin R) A1)
    {d : Fin R → A} {d1 : Fin R1 → A1} (hd : ∀ r, ∑ i, Φ i r * d1 i = P (d r)) (w : Fin R → A) :
    ∑ i, tr_G P Φ w i * d1 i = P (∑ r, w r * d r) := by
  simp only [tr_G_apply, Matrix.mulVec, dotProduct, map_sum, map_mul, ← hd, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

end
end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Tr
