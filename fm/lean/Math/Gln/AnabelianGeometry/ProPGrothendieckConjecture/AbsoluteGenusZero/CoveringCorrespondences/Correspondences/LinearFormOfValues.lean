import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.CoveringCorrespondences.Correspondences.CorrespondenceParts

noncomputable section
namespace ProPGrothendieck.AbsoluteGenusZero.N
open IntermediateField Module Filter Polynomial AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
open AbsoluteGrothendieck.L0 (Qb chi)
open scoped Classical
variable {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (Qb p) F] {k : IntermediateField ℚ_[p] (Qb p)} {u y : F} {π : GaloisGroupOverLine k u →* padicAbsGaloisGroup p} {d : GaloisGroupOverLine k u} {m : ℕ}
  {V : Type} [AddCommGroup V] [Module ℚ_[p] V] {ι : V →ₗ[ℚ_[p]] Ge (Qb p)⟮u, y⟯ → ℚ_[p]} {g : GaloisGroupOverLine k u →* End ℚ_[p] V} {H : Type} [AddCommGroup H] [Module ℂ_[p] H] {η : GaloisGroupOverLine k u →* End ℂ_[p] H}
  {Ω' : Type} [Field Ω'] [Algebra (Qb p) Ω'] {r : ℕ} {C : Fin r → IntermediateField (Qb p) Ω'} (P : V →ₛₗ[algebraMap ℚ_[p] ℂ_[p]] H) (B : Set (H →ₗ[ℂ_[p]] CurveHomProduct p C))
attribute [local instance] cpDistribMulAction cpMulAction cpModuleAddMonoid cpModuleAddZeroClass cpDistribSMul qpDistribMulAction qpMulAction
set_option synthInstance.maxHeartbeats 100000
def linearFormOfValues (f : ℂ_[p] →ₗ[ℚ_[p]] ℚ_[p]) (T : H →ₗ[ℂ_[p]] CurveHomProduct p C) : V →ₗ[ℚ_[p]] Fin r → PadicGermSpace p (Qb p) Ω' where
  toFun v := linearFormGerms C f (T (P v))
  map_add' _ _ := by rw [map_add, map_add, map_add]
  map_smul' _ _ := by rw [map_smulₛₗ, map_smul, algebraMap_smul, map_smul]; rfl
def linearFormOfValuesSpan : Submodule ℚ_[p] (V →ₗ[ℚ_[p]] Fin r → PadicGermSpace p (Qb p) Ω') := Submodule.span _ {ψ | ∃ f, ∃ T ∈ B, ψ = linearFormOfValues P f T}
variable {P B}
theorem linearFormOfValuesSpan_apply_comm {D : End ℚ_[p] V} {A : End ℚ_[p] (Fin r → PadicGermSpace p (Qb p) Ω')} (h : ∀ f, ∀ T ∈ B, ∀ v, linearFormGerms C f (T (P (D v))) = A (linearFormGerms C f (T (P v)))) {ψ} (m : ψ ∈ linearFormOfValuesSpan P B) (v) : ψ (D v) = A (ψ v) := by
  induction m using Submodule.span_induction with
  | mem _ m => obtain ⟨f, T, m, rfl⟩ := m; exact h f T m v
  | zero => simp
  | add _ _ _ _ a b => simp [a, b]
  | smul _ _ _ a => simp [a]
theorem comp_mem_linearFormOfValuesSpan {D : End ℚ_[p] V} {θ : ℂ_[p]} (h : ∀ v, P (D v) = θ • P v) {ψ} (m : ψ ∈ linearFormOfValuesSpan P B) : ψ ∘ₗ D ∈ linearFormOfValuesSpan P B := by
  induction m using Submodule.span_induction with
  | mem _ m =>
    obtain ⟨f, T, m, rfl⟩ := m
    exact Submodule.subset_span ⟨_, T, m, LinearMap.ext fun v => (congrArg (linearFormGerms C f) (by rw [h, map_smul])).trans (linearFormGerms_smul f θ _)⟩
  | zero => simp
  | add _ _ _ _ a b => exact add_mem a b
  | smul c _ _ a => exact Submodule.smul_mem _ c a
theorem linearFormGerms_mem_iSup_range (sp : Submodule.span ℂ_[p] (Set.range P) = ⊤) {w} (h : w ∈ ⨆ T ∈ B, T.range) (f) : linearFormGerms C f w ∈ ⨆ ψ ∈ linearFormOfValuesSpan P B, ψ.range := by
  rw [iSup_subtype'] at h
  induction h using Submodule.iSup_induction' with
  | mem T _ m =>
    obtain ⟨x, rfl⟩ := m
    have hx : x ∈ Submodule.span ℂ_[p] (Set.range P) := sp ▸ trivial
    induction hx using Submodule.span_induction generalizing f with
    | mem _ m =>
      obtain ⟨v, rfl⟩ := m
      exact Submodule.mem_iSup_of_mem (linearFormOfValues P f T.1) (Submodule.mem_iSup_of_mem (Submodule.subset_span ⟨f, T.1, T.2, rfl⟩) ⟨v, rfl⟩)
    | zero => simp
    | add _ _ _ _ a b => rw [map_add, map_add]; exact add_mem (a f) (b f)
    | smul c _ _ a => rw [map_smul, linearFormGerms_smul]; exact a _
  | zero => simp
  | add _ _ _ _ a b => rw [map_add]; exact add_mem a b
variable [IsAlgClosed Ω']
theorem linearFormOfValuesSpan_apply_mem_germSpan (rb : CompleteCurveMapsFreeValues) (cv : ∀ i, Cv (C i) ∅) {ψ} (m : ψ ∈ linearFormOfValuesSpan P B) (v i) : ψ v i ∈ GermSpanOfClasses p (C i) := by
  induction m using Submodule.span_induction with
  | mem _ m => obtain ⟨f, T, m, rfl⟩ := m; exact linearFormGerms_mem_germSpanOfClasses rb cv _ _ _
  | zero => simp
  | add _ _ _ _ a b => exact add_mem a b
  | smul c _ _ a => exact Submodule.smul_mem _ c a
variable {σ : GaloisGroupOverLine k u →* Equiv.Perm (Fin r)} {a : GaloisGroupOverLine k u → Fin r → RingAut Ω'} {ρ : GaloisGroupOverLine k u → End ℂ_[p] (CurveHomProduct p C)}
theorem commutesWithFiniteFixingPairs_of_mem_span (rb : CompleteCurveMapsFreeValues) (ge : GermsNatural) (hπ : ∀ γ c, γ (algebraMap _ F c) = algebraMap _ F (π γ c)) (mv : ∀ (γ : GaloisGroupOverLine k u) v v', CarriesFunctionTo γ (ι v) (ι v') → v' = g γ v)
    (h1 : ∀ i, Cv (C i) ∅ ∧ ∀ z ∈ C i, IsOpen {e | σ e i = i ∧ a e i z = z} ∧ ∀ e e', a (e' * e) i z = a e' (σ e i) (a e i z)) (h2 : ∀ e, IsCurvePermutingAction C (π e) (σ e) (a e) (ρ e))
    (ev : ∀ e, ∀ T ∈ B, ∀ v, T (P (g e v)) = ρ e (T (P v))) {ψ} (m : ψ ∈ linearFormOfValuesSpan P B) : CommutesWithFiniteFixingPairs ι {s | ∀ c ∈ k, s.1.2 c = c} ψ := by
  have cv := fun i => (h1 i).1
  choose t ht using fun i => (cv i).1
  have o : ∀ i, ∀ z ∈ C i, ∀ᶠ e in nhds 1, σ e i = i ∧ a e i z = z := fun i z m => ((h1 i).2 z m).1.mem_nhds ⟨by simp, (a 1 i).injective (by simpa using (((h1 i).2 z m).2 1 1).symm)⟩
  obtain ⟨J, hJ⟩ := exists_finset_fixing_subset_of_mem_nhds (s := {e | ∀ i, σ e i = i ∧ ∀ z ∈ t i, a e i z = z}) (eventually_all.2 fun i => ((o i 0 (zero_mem _)).mono fun _ h => h.1).and
    ((eventually_all_finset _).2 fun z m => (o i z (ht i ▸ subset_adjoin _ _ m)).mono fun _ h => h.2))
  refine ⟨insert u J, Finset.univ.biUnion t, fun s hs s' e a1 a2 v v' h i => ?_⟩
  let γ : GaloisGroupOverLine k u := AlgEquiv.ofRingEquiv (f := s.1.1) fun z => ringAut_eq_of_mem_adjoin (k' := k) s.1.1 1 {u} (fun z m => m ▸ a1 u (Finset.mem_insert_self _ _))
    (fun c => (s.2 c.1).trans (congrArg _ (hs c c.2))) z.1 z.2
  have n := hJ γ fun z m => a1 z (Finset.mem_insert_of_mem m)
  rw [mv γ v v' h]
  refine congrFun (linearFormOfValuesSpan_apply_comm (A := LinearMap.pi fun i => ac p s' ∘ₗ LinearMap.proj i) (fun f T m v => funext fun i => ?_) m v) i
  have := linearFormGerms_symmetry_apply rb ge cv (h2 γ) (b := ⟨(a γ i, (π γ).toRingEquiv), (h2 γ i).1⟩) rfl f (T (P v))
  rw [ev γ T m, (congrArg _ (n i).1.symm).trans this]
  refine germ_action_eq_of_agree ge (cv i) (fun z m => ringAut_eq_of_mem_adjoin (k' := Qb p) _ _ (t i) (fun z m => ((n i).2 z m).trans (a2 z (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, m⟩)).symm) (fun c => ?_) z (ht i ▸ m)) (linearFormGerms_mem_germSpanOfClasses rb cv _ _ _)
  rw [s'.2 c, ← e, ← show π γ c = s.1.2 c from (algebraMap _ F).injective ((hπ γ c).symm.trans (s.2 c))]
  exact (h2 γ i).1 c
omit [IsAlgClosed Ω'] in
theorem sum_pow_smul_apply_of_eigenvector {L M : Type} [Field L] [AddCommGroup M] [Module L M] {N : ℕ} (α : Fin N → End L M) (D : End L M) (θ : L) (w : M) (h : D w = θ • w) : (∑ t, θ ^ t.1 • α t) w = (∑ t, α t * D ^ t.1) w := by
  have : ∀ n : ℕ, (D ^ n) w = θ ^ n • w := fun n => by
    induction n with
    | zero => simp
    | succ n e => rw [pow_succ', End.mul_apply, e, map_smul, h, smul_smul, pow_succ]
  simp only [LinearMap.sum_apply, End.mul_apply, this, map_smul, LinearMap.smul_apply]
set_option maxHeartbeats 800000 in
theorem exists_matrix_id_on_images (rb : CompleteCurveMapsFreeValues) (cv : ∀ i, Cv (C i) ∅) (sp : Submodule.span ℂ_[p] (Set.range P) = ⊤) {θ : ℂ_[p]} (hθ : IsPrimitiveRoot θ (p ^ (m + 1))) {D ε : End ℂ_[p] (CurveHomProduct p C)} (hD : actsOnGermsByMatrix C id D)
    (h3 : ε ∈ Submodule.span (Subfield.closure {θ}) (CurveCorrespondenceOperators p C)) (h6 : ε.range = ⨆ T ∈ B, T.range) :
    ∃ A, j1M id A ∧ (∀ f w, D w = θ • w → linearFormGerms C f (ε w) = A (linearFormGerms C f w)) ∧ ∀ f w, A (linearFormGerms C f w) ∈ ⨆ ψ ∈ linearFormOfValuesSpan P B, ψ.range := by
  obtain ⟨N, l, hl, hZ⟩ := rootOfUnity_pow_span_and_linearIndependent hθ
  obtain ⟨α, hα, hε⟩ := exists_correspondence_parts_sum_pow_smul cv hZ h3
  obtain ⟨A, mA, eA⟩ : actsOnGermsByMatrix C id (∑ t, α t * D ^ t.1) := (Finset.sum_congr rfl fun t _ => by rw [Rat.cast_one, one_smul] : ∑ t, ((1 : ℚ) : ℂ_[p]) • (α t * D ^ t.1) = _) ▸ actsOnGermsByMatrix_sum_smul Finset.univ (fun _ => 1) fun t => (hα t).pw hD t.1
  refine ⟨A, mA, fun f w h => ?_, fun f w => ?_⟩
  · exact (congrArg _ ((LinearMap.congr_fun hε w).trans (sum_pow_smul_apply_of_eigenvector α D θ w h))).trans (eA f w)
  rw [← eA, LinearMap.sum_apply, map_sum]
  refine sum_mem fun s _ => ?_
  choose M _ hM using hα
  obtain ⟨w', hw⟩ := exists_linearFormGerms_eq_smul cv (linearFormGerms_mem_germSpanOfClasses rb cv f ((D ^ s.1) w))
  have k := linearFormGerms_mem_iSup_range sp (h6.le ⟨w', rfl⟩) (l s)
  rw [hε, LinearMap.sum_apply, map_sum, Finset.sum_eq_single s (fun t _ n => ?_) fun h => (h (Finset.mem_univ _)).elim] at k
  · rwa [LinearMap.smul_apply, linearFormGerms_smul, hM, hw, LinearMap.comp_apply, LinearMap.mulLeft_apply, mul_one, hl, if_pos rfl, one_smul, ← hM] at k
  · rw [LinearMap.smul_apply, linearFormGerms_smul, hM, hw, LinearMap.comp_apply, LinearMap.mulLeft_apply, mul_one, hl, if_neg n, zero_smul, map_zero]
theorem inertiaActsByCorrespondences_linearFormOfValuesSpan (rb : CompleteCurveMapsFreeValues) (ge : GermsNatural) (tf : AveragingOperatorExists) (xt : CurveAutomorphismExtensionFacts) (hπ : ∀ γ c, γ (algebraMap _ F c) = algebraMap _ F (π γ c)) (mv : ∀ (γ : GaloisGroupOverLine k u) v v', CarriesFunctionTo γ (ι v) (ι v') → v' = g γ v)
    (h1 : ∀ i, Cv (C i) ∅ ∧ ∀ z ∈ C i, IsOpen {e | σ e i = i ∧ a e i z = z} ∧ ∀ e e', a (e' * e) i z = a e' (σ e i) (a e i z)) (h2 : ∀ e, IsCurvePermutingAction C (π e) (σ e) (a e) (ρ e))
    (ev : ∀ e, ∀ T ∈ B, ∀ v, T (P (g e v)) = ρ e (T (P v))) (sp : Submodule.span ℂ_[p] (Set.range P) = ⊤) {θ : ℂ_[p]} (hd : ∀ v, P (g d v) = θ • P v) {ε : End ℂ_[p] (CurveHomProduct p C)} (h5 : ε ≠ 0)
    (h6 : ε.range = ⨆ T ∈ B, T.range) {A} (mA : j1M id A) (a1 : ∀ ψ ∈ linearFormOfValuesSpan P B, ∀ v, ψ v = A (ψ v)) (a2 : ∀ f w, A (linearFormGerms C f w) ∈ ⨆ ψ ∈ linearFormOfValuesSpan P B, ψ.range) : InertiaActsByCorrespondences π d ι g (linearFormOfValuesSpan P B) := by
  have cv := fun i => (h1 i).1
  refine ⟨fun o => h5 (LinearMap.ext fun w => eq_of_linearFormGerms_eq rb ge cv fun f => ?_), ?_, fun ψ m => ⟨comp_mem_linearFormOfValuesSpan hd m, commutesWithFiniteFixingPairs_of_mem_span rb ge hπ mv h1 h2 ev m⟩, fun X cx γ _ => ?_⟩
  · simpa [o] using linearFormGerms_mem_iSup_range sp (h6 ▸ ⟨w, rfl⟩ : ε w ∈ ⨆ T ∈ B, T.range) f
  · obtain ⟨i₀⟩ : Nonempty (Fin r) := not_isEmpty_iff.1 fun _ => h5 (LinearMap.ext fun _ => funext isEmptyElim)
    choose t ht using fun i => (cv i).1
    have cx := (xt p Ω' _ (cv i₀)).2.1 (Finset.univ.biUnion t)
    exact ⟨_, cx, fun ψ m v i => j1_le ge (cv i) cx (le_sup_of_le_right (ht i ▸ adjoin.mono _ _ _ (Finset.coe_subset.2 (Finset.subset_biUnion_of_mem t (Finset.mem_univ i))))) (linearFormOfValuesSpan_apply_mem_germSpan rb cv m v i)⟩
  choose E e1 e2 e3 using fun i => tf p Ω' _ (cv i) X cx
  obtain ⟨R, mR, eR⟩ := actsOnGermsByMatrix_of_symmetry rb ge cv (h2 γ) (b := fun i => ⟨(a γ i, (π γ).toRingEquiv), (h2 γ i).1⟩) fun _ => ⟨rfl, rfl⟩
  obtain ⟨M, m1, m2⟩ := (mA.mul mR).mul (matrix_entries_pi_comp_proj id e1)
  refine ⟨fun i j => ⟨M i j, m1 i j⟩, fun ψ m v i => ?_, fun x hx j => ?_⟩
  · rw [← m2, a1 ψ m, linearFormOfValuesSpan_apply_comm (A := R) (fun f T m v => by rw [ev γ T m, eR]) m]
    exact congrArg (fun x => A (R x) i) (funext fun j => (e3 j _ (linearFormOfValuesSpan_apply_mem_germSpan rb cv m v j)).symm)
  · obtain ⟨w, hw⟩ := exists_linearFormGerms_eq_smul cv (x := fun i => E i ((Pi.single j x : Fin r → _) i)) fun i => e2 i _ (by
      rw [Pi.single_apply]; split_ifs; exacts [hx, zero_mem _])
    obtain ⟨f, hf⟩ := Module.Projective.exists_dual_eq_one ℚ_[p] (one_ne_zero : (1 : ℂ_[p]) ≠ 0)
    convert a2 f (ρ γ w) using 1
    rw [eR, hw, hf, one_smul]
    refine funext fun i => Eq.trans ?_ (m2 (Pi.single j x) i).symm
    rw [Finset.sum_eq_single j (fun b _ n => by rw [Pi.single_eq_of_ne n, map_zero]) (by simp), Pi.single_eq_same]
end ProPGrothendieck.AbsoluteGenusZero.N
