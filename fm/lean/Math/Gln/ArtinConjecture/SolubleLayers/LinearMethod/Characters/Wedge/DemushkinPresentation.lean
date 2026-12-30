import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.FlippedTypes.LocalDuality.TateDuality
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.GaloisForms
noncomputable section
namespace ArtinSoluble.L.CharacterCase.CocycleWedge
open IsLocalRing Demushkin C.FamDual
variable {G Λ k k' : Type} [Group G] [TopologicalSpace G] [CommRing Λ] [CA.IsCNL Λ] [Fintype k] [DecidableEq k]
  [Fintype k'] [DecidableEq k'] {χ : G →* Λ} {I : Ideal Λ}

theorem mem_cocycleFam {ψ : G →* Λˣ} (e : ∀ g, ψ g = χ g) {M : Type} [AddCommGroup M] [Module Λ M] (h : G → Unit → M) :
    h ∈ (MatRep.ofChar ψ).cocycleFam Λ ∅ M ↔ IsContinuousCocycle₂ χ (h · ()) := by
  have t (g) (v : Unit → M) : (MatRep.ofChar ψ).tensor M g v = χ g • v := by
    funext i; change mvec _ v i = _; simp [mvec, MatRep.ofChar, e]
  exact ⟨fun c => ⟨fun a b => by rw [c.mul, t]; rfl, c.cont.map (LinearMap.proj ())⟩,
    fun c => ⟨fun a b => by rw [t]; exact funext fun _ => c.mul a b, (c.map (LinearMap.pi fun _ : Unit => .id)).cont, by simp⟩⟩

variable (k χ I) in
structure Mod where
  x : k → G
  r : k → Λ
  u : G → k → Λ
  one : ∀ i, u (x i) = Pi.single i 1
  span : Ideal.span (Set.range r) = I
  iff : ∀ (M : Type) [AddCommGroup M] [Module Λ M], (∀ m : M, ∀ a ∈ maximalIdeal Λ, ∃ j : ℕ, a ^ j • m = 0) →
    ∀ h : G → M, Coc χ h ↔ Demushkin.Sol x r u h

namespace Mod
variable (P : Mod k χ I)

abbrev pr : DemushkinPresentation k χ := ⟨P.x, P.r, P.u, P.one, fun M _ _ k => P.iff M fun v a h =>
  k.imp fun n k => k _ (Ideal.pow_mem_pow (by rwa [ringJacobson_eq_maximalIdeal]) n) v⟩

def move (q : k' ≃ k) (c : Λˣ) : Mod k' χ I where
  x i := P.x (q i)
  r i := c * P.r (q i)
  u g i := P.u g (q i)
  one i := by ext; simp [P.one, Pi.single_apply]
  span := by
    simp only [← P.span, Ideal.span_range_eq_iSup, Ideal.span_singleton_mul_left_unit c.isUnit]
    exact q.iSup_comp (g := fun i => Ideal.span {P.r i})
  iff M _ _ t h := by
    simp only [P.iff M t, Demushkin.Sol, ← smul_smul, ← Finset.smul_sum, c.isUnit.smul_eq_zero, ← q.sum_comp]

theorem field {F : Type} [NormedField F] [IsUltrametricDist F] (φ : Λ →+* F) (h1 : ∀ a, ‖φ a‖ ≤ 1) (h2 : ∀ a ∈ maximalIdeal Λ, ‖φ a‖ < 1)
    (h : G → F) : ((∀ a b, h (a * b) = h a + φ (χ a) * h b) ∧ Continuous h) ↔
      ∑ i, φ (P.r i) * h (P.x i) = 0 ∧ ∀ g, h g = ∑ i, φ (P.u g i) * h (P.x i) := by
  have H := P.iff
  let _ : Module Λ F := φ.toModule
  have hs (a : Λ) (y : F) : φ a * y = a • y := rfl
  let T (δ : {δ : ℝ // 0 < δ}) : Submodule Λ F :=
    { carrier := {y | ‖y‖ < δ}
      zero_mem' := by simpa using δ.2
      add_mem' := fun a b => (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt a b)
      smul_mem' := fun a y hy => (norm_mul_le_of_le (h1 a) le_rfl).trans_lt (by simpa using hy) }
  have hT (δ y z) : (T δ).mkQ y = (T δ).mkQ z ↔ dist y z < δ := by rw [dist_eq_norm]; exact Submodule.Quotient.eq _
  have he (y z : F) : y = z ↔ ∀ δ, (T δ).mkQ y = (T δ).mkQ z :=
    ⟨fun e _ => e ▸ rfl, fun e => eq_of_forall_dist_le fun δ hδ => ((hT ⟨δ, hδ⟩ _ _).1 (e _)).le⟩
  have hc : Continuous h ↔ ∀ δ, IsLocallyConstant fun g => (T δ).mkQ (h g) := by
    simp only [IsLocallyConstant.iff_eventually_eq, hT, Metric.continuous_iff']
    exact ⟨fun h δ g => h g δ δ.2, fun h g δ hδ => h ⟨δ, hδ⟩ g⟩
  have K (δ) := H (F ⧸ T δ) (fun m a ha => by
    obtain ⟨y, rfl⟩ := (T δ).mkQ_surjective m
    obtain ⟨j, hj⟩ := (Metric.tendsto_nhds.1 ((tendsto_pow_atTop_nhds_zero_of_norm_lt_one (h2 a ha)).mul_const y) δ δ.2).exists
    exact ⟨j, by rwa [← hT, ← map_pow, hs, map_smul, zero_mul, map_zero] at hj⟩) fun g => (T δ).mkQ (h g)
  simp only [hs, he, hc, map_add, map_sum, map_smul, map_zero]
  exact ⟨fun c => have k δ := (K δ).1 ⟨fun a b => c.1 a b δ, c.2 δ⟩; ⟨fun δ => (k δ).1, fun g δ => (k δ).2 g⟩,
    fun s => have k δ := (K δ).2 ⟨s.1 δ, fun g => s.2 g δ⟩; ⟨fun a b δ => (k δ).1 a b, fun δ => (k δ).2⟩⟩

theorem presents {ψ : G →* Λˣ} (e : ∀ g, ψ g = χ g) :
    Presents ((MatRep.ofChar ψ).cocycleFam Λ ∅) (.of fun _ : Unit => P.r) fun g => .of fun _ => P.u g := by
  intro M _ i j t
  obtain rfl : i = j := Module.ext' _ _ fun r m => by
    have := @IsScalarTower.smul_assoc _ _ _ (_) (_) (_) t r 1 m
    rwa [smul_eq_mul, mul_one, i.one_smul] at this
  refine ⟨fun v h => (mem_cocycleFam e _).2 (P.pr.cc_sum v (congrFun h ())), fun v _ w _ h => funext fun i => ?_, fun h c => ?_⟩
  · simpa [mvec, P.one, Pi.single_apply] using congrFun₂ h (P.x i) ()
  · have := P.pr.sol ((mem_cocycleFam e _).1 c)
    exact ⟨fun i => h (P.x i) (), funext fun _ => this.1, funext₂ fun g _ => (this.2 g).symm⟩

theorem exists_det (P : Mod (Unit ⊕ Option k) χ I) {ψ : G →* Λˣ} (e : ∀ g, ψ g = χ g) {d} (hd : C.Gal.IsLocDet Λ (.ofChar ψ) d) :
    ∃ P : Mod (Unit ⊕ Option k) χ I, ∀ g, d g = (Matrix.fromRows (.of fun _ => P.r) (.of fun i => P.u (g i))).det := by
  obtain ⟨c, rfl⟩ := C.Gal.IsDet.unique (e := id) ⟨Unit, inferInstance, inferInstance, _, _, P.presents e, fun _ => rfl⟩ hd
  refine ⟨P.move (.refl _) c, fun g => ?_⟩
  convert (Matrix.det_mul_column (Sum.elim (fun _ => c.1) 1) (.fromRows (.of fun _ : Unit => P.r) (.of fun i => P.u (g i)))).symm using 1
  · simp; rfl
  · congr 1; ext (i | i) j <;> simp [move]

theorem exists_minor (P : Mod (Unit ⊕ k) χ I) (j) :
    ∃ (g : k → G) (w : Λ), P.r j = w * (Matrix.fromRows (.of fun _ => P.r) (.of fun i => P.u (g i))).det := by
  obtain ⟨q, rfl⟩ : ∃ q : Equiv.Perm (Unit ⊕ k), q (.inl ()) = j := ⟨_, Equiv.swap_apply_left _ _⟩
  refine ⟨fun i => P.x (q (.inr i)), _, Eq.trans ?_ (Matrix.det_permute' q _)⟩
  trans (Matrix.fromBlocks (.of fun _ _ : Unit => P.r (q (.inl ()))) (.of fun _ j => P.r (q (.inr j))) 0 1).det
  · simp
  · congr 1; ext (i | i) (j | j) <;> simp [P.one, Pi.single_apply, Matrix.one_apply, eq_comm]

end ArtinSoluble.L.CharacterCase.CocycleWedge.Mod
