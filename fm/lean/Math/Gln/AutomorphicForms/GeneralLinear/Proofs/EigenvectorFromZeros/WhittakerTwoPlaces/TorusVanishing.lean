import Gln.AutomorphicForms.GeneralLinear.Proofs.EigenvectorFromZeros.WhittakerTwoPlaces.LastRowFactorisation
import Gln.AutomorphicForms.GeneralLinear.Proofs.ReductionTheory.EulerProduct.IwasawaCells

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.Proofs₂.WhittakerTwoPlaces
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.EigenvectorFromZeros GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.MirabolicExpansion GeneralLinearForms.Proofs₂.BandIdentitySeriesBounds

variable {k : Type} [Field k] [NumberField k] {n m : ℕ}

theorem centreMirabolic_mul_blockEmbed {R : Type} [CommRing R] (M : MatApi R (m + 1)) {x : GL (Fin (m + 1)) R} (hx : HasLastRowZeroOffDiagonal x) (a : GL (Fin m) R) : HasLastRowZeroOffDiagonal (x * up m.le_succ a) := fun b hb => by
  rw [Units.val_mul, Matrix.mul_apply, Finset.sum_eq_single (Fin.last m)]
  · rw [(M.up m m.le_succ a).2.2.2.2, dif_neg (fun e => by simp at e), if_neg (fun e => by rw [← e] at hb; simp at hb), mul_zero]
  · intro c _ hc; rw [hx c (Fin.val_lt_last hc), zero_mul]
  · simp

theorem mul_adelicBlockEmbed_mem_centreMirabolicSet (hm : St_mat) {S : Finset (Pl k)} {y : G k (m + 1)} (hy : y ∈ CentreMirabolicLocus S) (h : G k m) : y * uh h ∈ CentreMirabolicLocus S :=
  ⟨by rw [map_mul, archComponent_adelicBlockEmbed]; exact centreMirabolic_mul_blockEmbed (hm _ _) hy.1 _, fun u hu => by rw [map_mul, localComponent_adelicBlockEmbed₂]; exact centreMirabolic_mul_blockEmbed (hm _ _) (hy.2 u hu) _⟩

theorem one_mem_centreMirabolicSet (S : Finset (Pl k)) : (1 : G k (m + 1)) ∈ CentreMirabolicLocus S :=
  ⟨fun b hb => by rw [map_one, Units.val_one, Matrix.one_apply_ne (fun e => by rw [← e] at hb; simp at hb)],
    fun u _ b hb => by rw [map_one, Units.val_one, Matrix.one_apply_ne (fun e => by rw [← e] at hb; simp at hb)]⟩

theorem comm_v (hc : AdelicGLComponentProperties k m) (v : Pl k) (d : GL (Fin m) (v.adicCompletion k)) (h : G k m) (hh : gv v h = 1) : finitePlaceEmbedding v d * h = h * finitePlaceEmbedding v d := by
  refine hc.ext _ _ (by rw [map_mul, map_mul, (hc.jF v d).1, one_mul, mul_one]) fun w => ?_
  rw [map_mul, map_mul]
  by_cases hw : w = v
  · subst hw; rw [hh, one_mul, mul_one]
  · rw [(hc.jF v d).2.2 w hw, one_mul, mul_one]

theorem diagonal_zpow_ne_unipotent_mul_compact (hi : LocalIwasawaDecomposition₃) (hm : St_mat) (v : Pl k) (ϖ : (v.adicCompletion k)ˣ) (hϖ : Unif v ϖ) (l : Fin m → ℤ) (hl : l ≠ 0) :
    ¬ ∃ y, ∃ κ ∈ KO v m, Uni y ∧ (dg fun i => ϖ ^ l i) = y * κ := by
  rintro ⟨y, κ, hκ, hy, e⟩
  apply hl
  refine (hi k v m ϖ hϖ (dg fun i => ϖ ^ l i)).unique ⟨1, 1, GeneralLinearForms.Proofs₂.EulerProductOnePlace.uni_one (hm _ _), one_mem _, by simp⟩ ⟨y, κ, hy, hκ, ?_⟩
  have : (dg fun j : Fin m => ϖ ^ ((0 : Fin m → ℤ) j)) = 1 := by simpa using GeneralLinearForms.Proofs₂.EulerProductOnePlace.diagonalGL_fun_one₂
  rw [this, mul_one]; exact e

theorem act_sum {H ι : Type} [Group H] (J : Finset ι) (t : ι → H) (e : ι → ℂ) (φ : H → ℂ) (g : H) :
    act (∑ j ∈ J, Finsupp.single (t j) (e j)) φ g = ∑ j ∈ J, e j * φ (g * t j) := by
  unfold act
  rw [← Finsupp.sum_finset_sum_index (by simp) (by intros; ring)]
  simp [Finsupp.sum_single_index]

theorem act_cont {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] (μ : H →₀ ℂ) {φ : H → ℂ} (hφ : Continuous φ) : Continuous (act μ φ) := by
  unfold act Finsupp.sum
  exact continuous_finset_sum _ fun y _ => continuous_const.mul (hφ.comp (continuous_id.mul continuous_const))

theorem fold_T {X Y ι : Type} (𝒞 : (X → ℂ) → Prop) (T : (X → ℂ) → Y → ℂ) (e : ι → (X → ℂ) → X → ℂ) (E : ι → (Y → ℂ) → Y → ℂ)
    (h : ∀ i F, 𝒞 F → 𝒞 (e i F) ∧ T (e i F) = E i (T F)) (L : List ι) (n : ι → ℕ) (F : X → ℂ) (hF : 𝒞 F) :
    𝒞 (L.foldr (fun i G => (e i)^[n i] G) F) ∧ T (L.foldr (fun i G => (e i)^[n i] G) F) = L.foldr (fun i G => (E i)^[n i] G) (T F) := by
  have it : ∀ i (N : ℕ) G, 𝒞 G → 𝒞 ((e i)^[N] G) ∧ T ((e i)^[N] G) = (E i)^[N] (T G) := by
    intro i N G hG
    induction N with
    | zero => exact ⟨hG, rfl⟩
    | succ N ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      exact ⟨(h i _ ih.1).1, by rw [(h i _ ih.1).2, ih.2]⟩
  induction L with
  | nil => exact ⟨hF, rfl⟩
  | cons i L ih =>
    simp only [List.foldr_cons]
    exact ⟨(it i _ _ ih.1).1, by rw [(it i _ _ ih.1).2, ih.2]⟩

theorem Es_mul_const (i : ℕ) (s : (Fin m → ℤ) → ℂ) (C : ℂ) (l : Fin m → ℤ) : ElementaryShiftOnSequences i (fun x => s x * C) l = ElementaryShiftOnSequences i s l * C := by
  unfold ElementaryShiftOnSequences
  split_ifs
  · rw [Finset.sum_mul]
  · simp

theorem unramified_compl_singleton_of_notMem {c : k} {A : Set (Pl k)} (h : IsUnramifiedCharacterOff c A) {u : Pl k} (hu : u ∉ A) : IsUnramifiedCharacterOff c {u}ᶜ :=
  ⟨h.1, fun D hD w hw => by
    have : w = u := by simpa using hw
    rw [this]; exact h.2 D hD u hu⟩

variable [AdeleTopologyProperties k]

theorem blockCompact_invariant_whittakerCoeff {c : k} (h1 : CoefficientOperatorProperties k (m + 1) c) {u : Pl k} {F : G k (m + 1) → ℂ} (h : IsSmallerCompactInvariant u F) : IsSmallerCompactInvariant u (co c 0 F) := fun κ hκ g => by
  rw [← h1.rt 0 F _ g]; congr 1; exact funext fun x => h κ hκ x

section
variable {c : k} {S T : Finset (Pl k)} {u₀ : Pl k} {δ ϖ₀ : (u₀.adicCompletion k)ˣ} {M : (Ad k)ˣ} {a : Sys k} {Θ Θβ : G k (m + 1) → ℂ} {aw : G k m → ℂ}

theorem whittakerCoeff_eq_zero_of_not_unipotent_compact (hk : AdelicBasicFacts) (hC : EisensteinSums.MirabolicCoefficientProperties) (V : PrescribedWeightTypedVector c S T u₀ δ ϖ₀ M a Θ Θβ aw) {v : Pl k} (hv : v ∈ T) {y : G k (m + 1)} (hy : y ∈ CentreMirabolicLocus S) (hyv : gv v y = 1)
    (d : GL (Fin m) (v.adicCompletion k)) (hd : ¬ ∃ y, ∃ κ ∈ KO v m, Uni y ∧ d = y * κ) : co c 0 Θ (y * uh (finitePlaceEmbedding v d)) = 0 := by
  have hvS : v ∈ S := V.sub hv
  obtain ⟨r, hr, -⟩ := V.mg
  obtain ⟨w, h₁, y₀, a1, a2, a3, a4, H⟩ := fact (hk.bas k) (hk.cmp k (m + 1)) (hk.cmp k m) hk.psi hC (hk.mat _ _) (hk.mat _ _) (hk.co1 k (m + 1) c) hr.1 V.inv V.cen hy
  have o1 : OnI S (finitePlaceEmbedding v d : G k m) := fun u hu => ((hk.cmp k m).jF v d).2.2 u (fun e => hu (e ▸ hvS))
  have o2 : OnI S ((finitePlaceEmbedding v d : G k m) * h₁) := fun u hu => by rw [map_mul, o1 u hu, a1 u hu, mul_one]
  rw [commute_adelicBlockEmbed_localEmbed hk.cmp (S := {v}) (fun u hu => by rw [Finset.mem_singleton.1 hu]; exact hyv) (Finset.mem_singleton_self v), ← norm_eq_zero, H _ o1, V.w _ _ o2 a2 a3]
  have : aw ((finitePlaceEmbedding v d : G k m) * h₁) = 0 := by
    by_contra h
    obtain ⟨y', κ, hκ, hy', e⟩ := V.aT v hv _ o2 h
    rw [map_mul, a4 v hvS hyv, mul_one, ((hk.cmp k m).jF v d).2.1] at e
    exact hd ⟨y', κ, hκ, hy', e⟩
  rw [this]; simp

theorem whittakerCoeff_uniformiserPower_eq_zero (hk : AdelicBasicFacts) (hC : EisensteinSums.MirabolicCoefficientProperties) (V : PrescribedWeightTypedVector c S T u₀ δ ϖ₀ M a Θ Θβ aw) {v : Pl k} (hv : v ∈ T) (ϖ : (v.adicCompletion k)ˣ) (hϖ : Unif v ϖ)
    {y : G k (m + 1)} (hy : y ∈ CentreMirabolicLocus S) (hyv : gv v y = 1) (l : Fin m → ℤ) (hl : l ≠ 0) : co c 0 Θ (y * pw v ϖ l) = 0 :=
  whittakerCoeff_eq_zero_of_not_unipotent_compact hk hC V hv hy hyv _ (diagonal_zpow_ne_unipotent_mul_compact hk.iwasawaStatement hk.mat v ϖ hϖ l hl)
end

end GeneralLinearForms.Proofs₂.WhittakerTwoPlaces
