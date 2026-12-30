import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.PlaneJets.JetsModuloVector

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.PlaneJets
open AbsoluteGrothendieck.L0 AbsoluteGrothendieck.ConstantClassPlane AbsoluteGrothendieck.ConstantClassPlane.Jets PowerSeries
noncomputable section
variable {K : Type} [NontriviallyNormedField K] [CharZero K] {k : ℕ}

theorem exists_sub_sum_mem_jetVanishingModulo {A : Type} [CommRing A] {R N : ℕ} (c : Fin R → IteratedPowerSeries K) (j : A →+* IteratedPowerSeries K) (v : Fin N → Fin R → IteratedPowerSeries K)
    (hv : ∀ u : Fin R → A, ∃ a : Fin N → K, (fun r => j (u r)) - ∑ l, (kC (a l) : IteratedPowerSeries K) • v l ∈ jetVanishingModulo k c)
    (v0 : Fin N → Fin R → A) (hv0 : ∀ l, v l = fun r => j (v0 l r))
    {b b' : K} (hb : b ≠ 0) (g0 : A) (he : j g0 = ex b b') (u : Fin R → IteratedPowerSeries K) :
    ∃ a : Fin (k + 1) × Fin N → K,
      u - ∑ l, (kC (a l) : IteratedPowerSeries K) • ((C (X : PowerSeries K) : IteratedPowerSeries K) ^ (l.1 : ℕ) • v l.2) ∈ jetVanishingModulo k c := by
  let W : Submodule K (Fin R → IteratedPowerSeries K) :=
    { carrier := {u | ∃ a : Fin (k + 1) × Fin N → K,
        u - ∑ l, (kC (a l) : IteratedPowerSeries K) • ((C (X : PowerSeries K) : IteratedPowerSeries K) ^ (l.1 : ℕ) • v l.2) ∈ jetVanishingModulo k c}
      add_mem' := by
        rintro x y ⟨a, ha⟩ ⟨b, hb⟩
        refine ⟨a + b, ?_⟩
        convert add_mem ha hb using 1
        simp only [Pi.add_apply, map_add, add_smul, Finset.sum_add_distrib]; abel
      zero_mem' := ⟨0, by simp⟩
      smul_mem' := by
        rintro t x ⟨a, ha⟩
        refine ⟨t • a, ?_⟩
        convert Submodule.smul_mem _ (kC t) ha using 1
        funext r
        simp only [Pi.smul_apply, Pi.sub_apply, Finset.sum_apply, smul_eq_planeConst_mul, smul_eq_mul, map_mul, mul_sub,
          Finset.mul_sum, mul_assoc] }
  have hWD : ∀ x ∈ jetVanishingModulo k c, x ∈ W := fun x hx => ⟨0, by simpa using hx⟩
  have hgen : ∀ (n : ℕ) (x : Fin R → A), ((C (X : PowerSeries K) : IteratedPowerSeries K) ^ n • fun r => j (x r)) ∈ W := by
    intro n x
    by_cases hn : k < n
    · exact hWD _ (smul_mem_jetVanishingModulo_of_Deg (deg_C_X_pow hn) _)
    · obtain ⟨a, ha⟩ := hv x
      refine ⟨fun l => if l.1 = ⟨n, by omega⟩ then a l.2 else 0, ?_⟩
      convert Submodule.smul_mem _ ((C (X : PowerSeries K) : IteratedPowerSeries K) ^ n) ha using 1
      rw [Fintype.sum_prod_type, Finset.sum_eq_single (⟨n, by omega⟩ : Fin (k + 1))]
      · funext r
        simp only [if_true, Pi.smul_apply, Pi.sub_apply, Finset.sum_apply, smul_eq_mul, mul_sub, Finset.mul_sum,
          mul_left_comm]
      · intro b _ hb; simp [hb]
      · simp
  have hst : ∀ (n : ℕ) (g : A), ∀ x ∈ W, ((C (X : PowerSeries K) : IteratedPowerSeries K) ^ n * j g) • x ∈ W := by
    rintro n g x ⟨a, ha⟩
    have : ((C (X : PowerSeries K) : IteratedPowerSeries K) ^ n * j g) • x = ((C (X : PowerSeries K) : IteratedPowerSeries K) ^ n * j g) •
        (x - ∑ l, (kC (a l) : IteratedPowerSeries K) • ((C (X : PowerSeries K) : IteratedPowerSeries K) ^ (l.1 : ℕ) • v l.2)) +
        ∑ l, a l • ((C (X : PowerSeries K) : IteratedPowerSeries K) ^ (n + l.1) • fun r => j (g * v0 l.2 r)) := by
      funext r
      simp only [Pi.smul_apply, Pi.add_apply, Pi.sub_apply, Finset.sum_apply, smul_eq_planeConst_mul, smul_eq_mul, mul_sub,
        Finset.mul_sum, map_mul, pow_add, hv0]
      rw [sub_add, eq_comm, sub_eq_self, sub_eq_zero]
      exact Finset.sum_congr rfl fun _ _ => by ring
    rw [this]
    exact W.add_mem (hWD _ (Submodule.smul_mem _ _ ha)) (W.sum_mem fun l _ => W.smul_mem _ (hgen _ _))
  let S : Subalgebra K (IteratedPowerSeries K) :=
    { carrier := {f | ∀ x ∈ W, f • x ∈ W}
      mul_mem' := fun ha hb x hx => by rw [mul_smul]; exact ha _ (hb x hx)
      add_mem' := fun ha hb x hx => by rw [add_smul]; exact W.add_mem (ha x hx) (hb x hx)
      algebraMap_mem' := fun t x hx => by rw [algebraMap_smul]; exact W.smul_mem t hx }
  have hS : ∀ f, f ∈ S := mem_subalgebra_of_planeExp_mem (k := k) S (fun f hf x _ => hWD _ (smul_mem_jetVanishingModulo_of_Deg hf _))
    (fun x hx => by simpa using hst 1 1 x hx) hb (fun x hx => by simpa [he] using hst 0 g0 x hx)
  have hu : u = ∑ r, u r • ((C (X : PowerSeries K) : IteratedPowerSeries K) ^ 0 • fun r' => j ((Pi.single r 1 : Fin R → A) r')) := by
    funext r'
    simp [Pi.single_apply, apply_ite j]
  show u ∈ W
  rw [hu]
  exact W.sum_mem fun r _ => hS _ _ (hgen 0 _)

end
end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.PlaneJets
