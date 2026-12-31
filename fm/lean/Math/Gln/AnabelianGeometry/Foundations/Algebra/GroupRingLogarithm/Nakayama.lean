import Gln.AnabelianGeometry.Foundations.Algebra.GroupRingLogarithm.FiniteDifferences
import Gln.AnabelianGeometry.Foundations.Algebra.GroupRingUnits.IntegralLogarithm
noncomputable section
open Classical Pointwise
namespace PadicSections.G.AugmentationPowerNakayama
open PadicSections.G.FunctionFieldLanglands.GroupRingUnramifiedFrobenius PadicSections.G.IteratedDifferences PadicSections.G.FiniteDifferences PadicSections.G.AugmentationDecomposition
variable {O : Type} [CommRing O] {Γ T : Type} [Group Γ] [Ring T] [Algebra O T] {m : Γ →* Tˣ} {n : ℕ} {si : O ≃+* O} {N : ℕ} {Φ : T →+ T}
theorem ik_induction (k : ℕ) : ∀ W : AddSubgroup T, (∀ (c : O) (L : List Γ), L.length = k → c • (L.map fun g => (m g : T) - 1).prod ∈ W) → ∀ z ∈ AugmentationPower O m k, z ∈ W := by
  have h : AugmentationPower O m k ≤ Submodule.span O {z | ∃ L : List Γ, L.length = k ∧ z = (L.map fun g => (m g : T) - 1).prod} := by
    rw [AugmentationPower, Submodule.span_pow]
    apply Submodule.span_mono
    induction k with
    | zero => rintro z rfl; exact ⟨[], rfl, rfl⟩
    | succ k ih =>
      rw [pow_succ']
      rintro _ ⟨_, ⟨g, rfl⟩, y, hy, rfl⟩
      obtain ⟨L, hL, rfl⟩ := ih hy
      exact ⟨g :: L, by simp [hL], rfl⟩
  intro W hW z hz
  have : ∀ c : O, c • z ∈ W := by
    replace hz := h hz
    induction hz using Submodule.span_induction with
    | mem z hz => obtain ⟨L, hL, rfl⟩ := hz; exact fun c => hW c L hL
    | zero => simp
    | add a b _ _ ha hb => intro c; rw [smul_add]; exact add_mem (ha c) (hb c)
    | smul a b _ hb => intro c; rw [smul_smul]; exact hb _
  simpa using this 1
theorem T_ind (hT : IsTruncatedGroupRing O m n) (W : AddSubgroup T) (h : ∀ (c : O) g, c • (m g : T) ∈ W) (t : T) : t ∈ W := by
  obtain ⟨u, rfl⟩ := surj hT t
  induction u using MonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb => rw [map_add]; exact add_mem ha hb
  | single g c => simpa using h c g
variable (si N m Φ) in
def IsSemilinearPowerMap : Prop := ∀ (c : O) g, Φ (c • (m g : T)) = si c • (m g : T) ^ N
theorem IsSemilinearPowerMap.prod (h : IsSemilinearPowerMap m si N Φ) (c : O) (L : List Γ) : Φ (c • (L.map fun g => (m g : T) - 1).prod) = si c • D L fun g => (m g : T) ^ N := by
  have h1 := D_map (Φ.comp (DistribSMul.toAddMonoidHom T c)) L fun g => (m g : T)
  have h2 := D_map (DistribSMul.toAddMonoidHom T (si c)) L fun g => (m g : T) ^ N
  rw [← D_m]
  refine h1.trans (Eq.trans ?_ h2.symm)
  congr 1; ext g; exact h c g
theorem IsSemilinearPowerMap.mem (h : IsSemilinearPowerMap m si N Φ) {k : ℕ} (hk : 1 ≤ k) {z : T} (hz : z ∈ AugmentationPower O m k) : Φ z ∈ AugmentationPower O m k := by
  refine ik_induction k ((AugmentationPower O m k).toAddSubgroup.comap Φ) (fun c L hL => ?_) z hz
  obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  have := z_mem (O := O) m L N
  rw [hL, J_succ] at this
  change Φ _ ∈ AugmentationPower O m (k + 1)
  rw [h.prod]; exact Submodule.smul_mem _ _ this
theorem IsSemilinearPowerMap.mp (h : IsSemilinearPowerMap m si N Φ) (u : MonoidAlgebra O Γ) : Φ (monoidAlgebraLiftUnits O m u) = monoidAlgebraLiftUnits O m (MonoidAlgebraFrobeniusPower O si N u) := by
  induction u using MonoidAlgebra.induction_linear with
  | zero => simp [MonoidAlgebraFrobeniusPower]
  | add a b ha hb => rw [groupRingFrobenius_add, map_add, map_add, map_add, ha, hb]
  | single g c => rw [groupRingFrobenius_single, monoidAlgebraLiftUnits_single, monoidAlgebraLiftUnits_single, h]; simp
theorem exists_semilinearPowerMap (hT : IsTruncatedGroupRing O m n) (si : O ≃+* O) (N : ℕ) : ∃ Φ : T →+ T, IsSemilinearPowerMap m si N Φ := by
  let P : MonoidAlgebra O Γ →+ MonoidAlgebra O Γ := AddMonoidHom.mk' (MonoidAlgebraFrobeniusPower O si N) (groupRingFrobenius_add si N)
  have hP : IsSemilinearPowerMap (MonoidAlgebra.of O Γ).toHomUnits si N P := fun c g => by
    simpa [P, MonoidAlgebra.single_pow] using groupRingFrobenius_single si N g c
  let f : MonoidAlgebra O Γ →+ T := (monoidAlgebraLiftUnits O m).toLinearMap.toAddMonoidHom
  have hf : Function.Surjective f := surj hT
  refine ⟨f.liftOfSurjective hf ⟨f.comp P, fun u hu => ?_⟩, fun c g => ?_⟩
  · have h1 := (hT.2.2.2.1 u).1 (by rw [mp_eq]; exact hu)
    have h2 := (hT.2.2.2.1 _).2 (hP.mem (by have := hT.1; omega) h1)
    rw [mp_eq] at h2; exact h2
  · have : c • (m g : T) = f (MonoidAlgebra.single g c) := by simp [f]
    rw [this, AddMonoidHom.liftOfRightInverse_comp_apply]
    simp [f, P, groupRingFrobenius_single]
theorem IsSemilinearPowerMap.smul (h : IsSemilinearPowerMap m si N Φ) (hT : IsTruncatedGroupRing O m n) (c : O) (t : T) : Φ (c • t) = si c • Φ t :=
  T_ind hT ((Φ.comp (DistribSMul.toAddMonoidHom T c)).eqLocus ((DistribSMul.toAddMonoidHom T (si c)).comp Φ)) (fun a g => by
    change Φ (c • a • _) = si c • Φ _
    rw [smul_smul, h, h, smul_smul, map_mul]) t
theorem IsSemilinearPowerMap.one (h : IsSemilinearPowerMap m si N Φ) : Φ 1 = 1 := by simpa using h 1 1
theorem IsSemilinearPowerMap.cm (h : IsSemilinearPowerMap m si N Φ) (hT : IsTruncatedGroupRing O m n) {z : T} (hz : z ∈ CommutatorSubmodule O T) : Φ z ∈ CommutatorSubmodule O T := by
  induction hz using Submodule.span_induction with
  | zero => simp
  | add a b _ _ ha hb => rw [map_add]; exact add_mem ha hb
  | smul a b _ hb => rw [h.smul hT]; exact Submodule.smul_mem _ _ hb
  | mem z hz =>
    obtain ⟨a, b, rfl⟩ := hz
    refine T_ind hT (((CommutatorSubmodule O T).toAddSubgroup.comap Φ).comap (AddMonoidHom.mulRight b - AddMonoidHom.mulLeft b)) (fun c g => ?_) a
    refine T_ind hT (((CommutatorSubmodule O T).toAddSubgroup.comap Φ).comap (AddMonoidHom.mulLeft (c • (m g : T)) - AddMonoidHom.mulRight (c • (m g : T)))) (fun d k => ?_) b
    change Φ (c • (m g : T) * d • (m k : T) - d • (m k : T) * c • (m g : T)) ∈ CommutatorSubmodule O T
    rw [smul_mul_smul_comm, smul_mul_smul_comm, ← Units.val_mul, ← Units.val_mul, ← map_mul, ← map_mul, map_sub, h, h, mul_comm d, ← smul_sub]
    apply Submodule.smul_mem
    simp only [map_mul, Units.val_mul]
    cases N with
    | zero => simp
    | succ N =>
      have := FiniteDifferences.cm (O := O) (((m g : T) * m k) ^ N * m g) (m k)
      rwa [← mul_assoc (m k : T), ← mul_pow_mul, mul_assoc, mul_assoc, ← pow_succ, ← pow_succ] at this
theorem IsSemilinearPowerMap.sup (h : IsSemilinearPowerMap m si N Φ) (hT : IsTruncatedGroupRing O m n) {k : ℕ} (hk : 1 ≤ k) {z : T} (hz : z ∈ AugmentationPower O m k ⊔ CommutatorSubmodule O T) : Φ z ∈ AugmentationPower O m k ⊔ CommutatorSubmodule O T := by
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hz
  rw [map_add]; exact Submodule.add_mem_sup (h.mem hk ha) (h.cm hT hb)
theorem all_J (hT : IsTruncatedGroupRing O m n) (t : T) : t ∈ J O m 0 :=
  T_ind hT (J O m 0).toAddSubgroup (fun c g => Submodule.smul_mem _ c (by simpa [D] using (good_m (O := O) (m := m)).shift g [])) t
theorem mem_map {k : ℕ} {z : T} : (CommutatorSubmodule O T).mkQ z ∈ (AugmentationPower O m k).map (CommutatorSubmodule O T).mkQ ↔ z ∈ AugmentationPower O m k ⊔ CommutatorSubmodule O T := by
  rw [← Submodule.mem_comap, Submodule.comap_map_mkQ, sup_comm]
theorem le_of_nakayama_approximation {l : ℕ} [Fact l.Prime] [Algebra ℤ_[l] O] (hU : IsUnramifiedWithFrobenius l O si) {V : Type} [AddCommGroup V] [Module O V] [Module.Finite O V] (K W : AddSubgroup V)
    (hK : ∀ a : ℤ_[l], ∀ x ∈ K, algebraMap _ O a • x ∈ K) (hW : ∀ a : ℤ_[l], ∀ x ∈ W, algebraMap _ O a • x ∈ W)
    (h : ∀ x ∈ K, ∃ y ∈ K, x - (l : O) • y ∈ W) : K ≤ W := by
  have := hU.2.1
  let _ : Module ℤ_[l] V := Module.compHom V (algebraMap _ O)
  have : IsScalarTower ℤ_[l] O V := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  have : Module.Finite ℤ_[l] V := Module.Finite.trans O V
  let K' : Submodule ℤ_[l] V := { K with smul_mem' := hK }
  let W' : Submodule ℤ_[l] V := { W with smul_mem' := hW }
  have : K' ≤ W' := Submodule.le_of_le_smul_of_le_jacobson_bot (I := IsLocalRing.maximalIdeal _) (IsNoetherian.noetherian _)
    (IsLocalRing.maximalIdeal_le_jacobson _) fun x hx => by
      obtain ⟨y, hy, e⟩ := h x hx
      have h2 : (l : ℤ_[l]) • y ∈ IsLocalRing.maximalIdeal ℤ_[l] • K' :=
        Submodule.smul_mem_smul (by rw [PadicInt.maximalIdeal_eq_span_p]; exact Ideal.mem_span_singleton_self _) hy
      have := Submodule.add_mem_sup (S := W') e h2
      rwa [Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul, sub_add_cancel] at this
  exact this
end PadicSections.G.AugmentationPowerNakayama
