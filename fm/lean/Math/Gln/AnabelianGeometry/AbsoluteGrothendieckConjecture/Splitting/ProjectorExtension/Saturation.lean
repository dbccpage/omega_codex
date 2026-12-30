import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.Splitting.ProjectorExtension.KoszulVanishing
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.Splitting.ProjectorExtension.KoszulModuloVector

namespace AbsoluteGrothendieck.WeightTowerSplitting.Ext
open AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.DeterminantFactorization MvPowerSeries Matrix
open AbsoluteGrothendieck.L0 (dZ)
open AbsoluteGrothendieck.UniformWeightSurfaceGroups (inv)
noncomputable section
variable {p : ℕ} [Fact p.Prime] (A : ChainFormData p)

theorem ex_d_add (y z : A.P) : A.d (y + z) = A.d y + A.d z := by
  simp [ChainFormData.d, dZ, add_mul, Finset.sum_add_distrib]
theorem ex_d_smul (a : padicIntMvPowerSeries p A.h) (y : A.P) : A.d (a • y) = a * A.d y := by
  simp [ChainFormData.d, dZ, Finset.mul_sum, mul_assoc]
theorem ex_d_sub (y z : A.P) : A.d (y - z) = A.d y - A.d z := by
  simp [ChainFormData.d, dZ, sub_mul, Finset.sum_sub_distrib]
theorem ex_b_add (y z w : A.P) : A.b (y + z) w = A.b y w + A.b z w := by
  simp [ChainFormData.b, mulVec_add, dotProduct_add]
theorem ex_b_smul (a : padicIntMvPowerSeries p A.h) (y w : A.P) : A.b (a • y) w = a * A.b y w := by
  simp [ChainFormData.b, mulVec_smul, dotProduct_smul, smul_eq_mul]
theorem ex_b_sub (y z w : A.P) : A.b (y - z) w = A.b y w - A.b z w := by
  simp [ChainFormData.b, mulVec_sub, dotProduct_sub]

def saturationOfJ : Submodule (padicIntMvPowerSeries p A.h) A.P where
  carrier := {z | ∃ a : padicIntMvPowerSeries p A.h, a ≠ 0 ∧ a • z ∈ A.J}
  zero_mem' := ⟨1, one_ne_zero, by simp⟩
  add_mem' := by
    rintro x y ⟨a, ha, hx⟩ ⟨a', ha', hy⟩
    refine ⟨a * a', mul_ne_zero ha ha', ?_⟩
    rw [smul_add]
    exact A.J.add_mem (by rw [mul_comm, mul_smul]; exact A.J.smul_mem _ hx)
      (by rw [mul_smul]; exact A.J.smul_mem _ hy)
  smul_mem' := by
    rintro c z ⟨a, ha, hz⟩
    exact ⟨a, ha, by rw [smul_comm]; exact A.J.smul_mem c hz⟩

def orthogonalOfJ : Submodule (padicIntMvPowerSeries p A.h) A.P where
  carrier := {n | ∀ w ∈ A.J, A.b n w = 0}
  zero_mem' := fun w _ => by simp [ChainFormData.b]
  add_mem' := by
    intro x y hx hy w hw
    rw [ex_b_add, hx w hw, hy w hw, add_zero]
  smul_mem' := by
    intro c x hx w hw
    rw [ex_b_smul, hx w hw, mul_zero]

def ex_Rel (c : ℕ) (y z : A.P) : Prop := z ∈ saturationOfJ A ∧ (p : padicIntMvPowerSeries p A.h) ^ c • y - z ∈ orthogonalOfJ A

theorem ex_inv_zero (h : ℕ) : inv p h (0 : padicIntMvPowerSeries p h) = 0 := by
  obtain ⟨R, hR⟩ := exists_algHom_eq_inv (p := p) h
  rw [← hR, map_zero]

variable {A}

theorem rho_mem_saturationOfJ (hA : A.Ok) : A.ρ ∈ saturationOfJ A := ⟨1, one_ne_zero, by rw [one_smul]; exact hA.2.2.2.2.2.1⟩

theorem rho_mem_orthogonalOfJ (hA : A.Ok) : A.ρ ∈ orthogonalOfJ A := fun w hw => by
  rw [hA.2.2.1 w, hA.2.2.2.2.2.2 w hw, ex_inv_zero]

theorem d_eq_zero_of_mem_saturationOfJ (hA : A.Ok) {z : A.P} (hz : z ∈ saturationOfJ A) : A.d z = 0 := by
  obtain ⟨a, ha, hz⟩ := hz
  have := hA.2.2.2.2.2.2 _ hz
  rw [ex_d_smul] at this
  exact (mul_eq_zero.1 this).resolve_left ha

theorem ex_rho_ne (hA : A.Ok) (hh : 1 ≤ A.h) : ∃ r, A.ρ r ≠ 0 := by
  by_contra hc
  push Not at hc
  obtain ⟨g, hg⟩ := ex_rho_gen p A hA ⟨0, hh⟩
  apply ex_X_ne (K := ℤ_[p]) (⟨0, hh⟩ : Fin A.h)
  rw [← hg]; simp [hc]

theorem ex_rad (hA : A.Ok) (hh : 1 ≤ A.h) (hrk : Module.finrank (padicIntMvPowerSeries p A.h) A.rad = 1) {v : A.P}
    (hv : v ∈ A.rad) : ∃ α β : padicIntMvPowerSeries p A.h, α ≠ 0 ∧ α • v = β • A.ρ := by
  by_contra hcon
  push Not at hcon
  obtain ⟨r0, hr0⟩ := ex_rho_ne hA hh
  have hρ : A.ρ ∈ A.rad := Submodule.mem_inf.2 ⟨hA.2.2.2.2.2.1, Submodule.subset_span (rho_mem_orthogonalOfJ hA)⟩
  have hli : LinearIndependent (padicIntMvPowerSeries p A.h) ![(⟨A.ρ, hρ⟩ : A.rad), ⟨v, hv⟩] := by
    rw [LinearIndependent.pair_iff]
    intro s t hst
    have hst' : s • A.ρ + t • v = 0 := by simpa using congrArg Subtype.val hst
    by_cases ht : t = 0
    · subst ht
      refine ⟨?_, rfl⟩
      simp only [zero_smul, add_zero] at hst'
      rcases smul_eq_zero.1 hst' with h | h
      · exact h
      · exact absurd (congrFun h r0) hr0
    · have e : t • v = (-s) • A.ρ := by
        rw [neg_smul, ← sub_eq_zero, sub_neg_eq_add, add_comm]; exact hst'
      exact absurd e (hcon t (-s) ht)
  have e : Cardinal.toNat (Module.rank (padicIntMvPowerSeries p A.h) A.rad) = 1 := hrk
  have hr := Cardinal.toNat_eq_one.1 e
  have := hli.cardinal_le_rank
  rw [hr] at this
  simp at this

theorem sub_eq_smul_rho_of_rel (hA : A.Ok) (h3 : 3 ≤ A.h) (hrk : Module.finrank (padicIntMvPowerSeries p A.h) A.rad = 1) {c : ℕ}
    {y z z' : A.P} (hz : ex_Rel A c y z) (hz' : ex_Rel A c y z') : ∃ e : padicIntMvPowerSeries p A.h, z - z' = e • A.ρ := by
  have hK := ex_Kos p A hA h3
  obtain ⟨a, ha, haJ⟩ := (saturationOfJ A).sub_mem hz.1 hz'.1
  have hP : z - z' ∈ orthogonalOfJ A := by
    have := (orthogonalOfJ A).sub_mem hz'.2 hz.2
    convert this using 1; abel
  have hrad : a • (z - z') ∈ A.rad :=
    Submodule.mem_inf.2 ⟨haJ, Submodule.subset_span ((orthogonalOfJ A).smul_mem a hP)⟩
  obtain ⟨α, β, hα, hαβ⟩ := ex_rad hA (by omega) hrk hrad
  apply hK.2.1
  intro i j
  apply mul_left_cancel₀ (mul_ne_zero hα ha)
  have hi := congrFun hαβ i
  have hj := congrFun hαβ j
  simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul] at hi hj ⊢
  linear_combination A.ρ i * hj - A.ρ j * hi

theorem ex_Rel_add_rho (hA : A.Ok) {c : ℕ} {y z : A.P} (e : padicIntMvPowerSeries p A.h) (h : ex_Rel A c y z) :
    ex_Rel A c y (z + e • A.ρ) :=
  ⟨add_mem h.1 (Submodule.smul_mem _ _ (rho_mem_saturationOfJ hA)),
    by rw [sub_add_eq_sub_sub]; exact sub_mem h.2 (Submodule.smul_mem _ _ (rho_mem_orthogonalOfJ hA))⟩

theorem rel_pow_smul_of_mem_saturationOfJ {z : A.P} (hz : z ∈ saturationOfJ A) (c : ℕ) : ex_Rel A c z ((p : padicIntMvPowerSeries p A.h) ^ c • z) :=
  ⟨Submodule.smul_mem _ _ hz, by rw [sub_self]; exact zero_mem _⟩

theorem rel_zero_of_mem_orthogonalOfJ {n : A.P} (hn : n ∈ orthogonalOfJ A) (c : ℕ) : ex_Rel A c n 0 :=
  ⟨zero_mem _, by rw [sub_zero]; exact Submodule.smul_mem _ _ hn⟩

theorem ex_Rel_sub {c : ℕ} {y z y' z' : A.P} (h : ex_Rel A c y z) (h' : ex_Rel A c y' z') :
    ex_Rel A c (y - y') (z - z') :=
  ⟨sub_mem h.1 h'.1, by convert sub_mem h.2 h'.2 using 1; rw [smul_sub]; abel⟩

theorem ex_Rel_smul {c : ℕ} {y z : A.P} (a : padicIntMvPowerSeries p A.h) (h : ex_Rel A c y z) :
    ex_Rel A c (a • y) (a • z) :=
  ⟨Submodule.smul_mem _ _ h.1, by rw [smul_comm, ← smul_sub]; exact Submodule.smul_mem _ _ h.2⟩

theorem ex_Rel_sum {c : ℕ} {ι : Type} (s : Finset ι) (f g : ι → A.P) (a : ι → padicIntMvPowerSeries p A.h)
    (h : ∀ i, ex_Rel A c (f i) (g i)) : ex_Rel A c (∑ i ∈ s, a i • f i) (∑ i ∈ s, a i • g i) :=
  ⟨Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (h i).1, by
    rw [Finset.smul_sum, ← Finset.sum_sub_distrib]
    exact Submodule.sum_mem _ fun i _ => by
      rw [smul_comm, ← smul_sub]; exact Submodule.smul_mem _ _ (h i).2⟩

end
end AbsoluteGrothendieck.WeightTowerSplitting.Ext
