import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.BoundedFunctions.StableFamilies.CharacteristicSubgroup

noncomputable section
namespace ProPGrothendieck.VirtuallySolubleAction
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions ProPGrothendieck.IR Submodule LinearMap Module Matrix
open scoped Classical
theorem forall_mem_union_iff_and {A : Type} {s t : Set A} {q : A → Prop} : (∀ a ∈ s ∪ t, q a) ↔ (∀ a ∈ s, q a) ∧ ∀ a ∈ t, q a := by simp only [Set.mem_union, or_imp, forall_and]
section
variable {p : ℕ} [Fact p.Prime] {W O Γ I J X : Type} [Fintype I] [Fintype J] (z : I → W) (x : J → O) (α : O → J → X → ℂ_[p]) (β : O → J → J → X → ℂ_[p]) (μ : J → X → ℂ_[p]) (κ : J → J → X → ℂ_[p])
  (P : Fin 2 → X → Matrix I I ℂ_[p]) (P' : Fin 4 → X → Matrix J J ℂ_[p])
def functionCoordinates (Ψ : X) : PointCoordinates p W O I J := ⟨z, x, (of fun y i => α y i Ψ).mulVecLin, ∑ i, ∑ j, (proj (x i) : _ →ₗ[ℂ_[p]] _).smulRight ((proj (x j) : _ →ₗ[ℂ_[p]] _).smulRight (β · i j Ψ)), dotProductBilin ℂ_[p] ℂ_[p] (μ · Ψ),
  ∑ i, ∑ j, (proj (x i) : _ →ₗ[ℂ_[p]] _).smulRight (κ i j Ψ • proj (x j)), (P 0 Ψ).mulVecLin, (P 1 Ψ).mulVecLin, (P' 0 Ψ).mulVecLin, (P' 1 Ψ).mulVecLin, (P' 2 Ψ).mulVecLin, (P' 3 Ψ).mulVecLin⟩
theorem functionCoordinates_Q_apply (Ψ v c y) : (functionCoordinates z x α β μ κ P P' Ψ).Q v c y = ∑ i, ∑ j, β y i j Ψ * v (x i) * c (x j) := by simp [functionCoordinates, mul_comm, mul_left_comm, mul_assoc]
theorem functionCoordinates_kappa_apply (Ψ v c) : (functionCoordinates z x α β μ κ P P' Ψ).κ v c = ∑ i, ∑ j, κ i j Ψ * v (x i) * c (x j) := by simp [functionCoordinates, mul_comm, mul_left_comm, mul_assoc]
theorem functionCoordinates_Phi_mem_subring {S : Subring (X → ℂ_[p])} (j : O → W) (r1 : ∀ y i, α y i ∈ S) (r2 : ∀ y i j, β y i j ∈ S) {σ : X → CoordinateBilinearMap₂ p I J} {ε} (g1 : ∀ a b i, (fun Ψ => σ Ψ (Pi.single a 1) (Pi.single b 1) i) ∈ S) (g2 : (fun _ => ε) ∈ S)
    {v : X → W → ℂ_[p]} {c : X → O → ℂ_[p]} (u : ∀ y, (v · y) ∈ S) (w : ∀ y, (c · y) ∈ S) (y) : (fun Ψ => (functionCoordinates z x α β μ κ P P' Ψ).Φ (σ Ψ) ε j (v Ψ) (c Ψ) y) ∈ S :=
  add_mem (mulVec_apply_mem_functionSubring r1 (bilinear_apply_mem_subring g1 (fun i => u (z i)) fun i => w (x i)) y) (mul_mem g2 (Set.mem_of_eq_of_mem (funext fun _ => functionCoordinates_Q_apply ..) (sum_fun_mem_subring fun i => sum_fun_mem_subring fun l => mul_mem (mul_mem (r2 y i l) (u _)) (w _))))
omit [Fintype I] [Fintype J] in
theorem PointCoordinates.f1 (Z : PointCoordinates p W O I J) (j σ σ' ε ε' v c) : Z.Φ (σ + σ') (ε + ε') j v c = Z.Φ σ ε j v c + Z.Φ σ' ε' j v c := by simp [PointCoordinates.Φ, add_smul]; abel
omit [Fintype I] [Fintype J] in
theorem PointCoordinates.f2 (Z : PointCoordinates p W O I J) (j) (r : ℂ_[p]) (σ ε v c) : Z.Φ (r • σ) (r • ε) j v c = r • Z.Φ σ ε j v c := by simp [PointCoordinates.Φ, mul_smul]
omit [Fintype I] [Fintype J] in
theorem isLinearMap_end_apply_comp (A : End ℂ_[p] (J → ℂ_[p])) (G : CoordinateBilinearMap₂ p I J × ℂ_[p] → O → ℂ_[p]) (i) (l : ∀ y, IsLinearMap ℂ_[p] (G · y)) : IsLinearMap ℂ_[p] fun w => A (G w ∘ x) i :=
  ⟨fun u v => by rw [show G (u + v) ∘ x = G u ∘ x + G v ∘ x from funext fun _ => (l _).1 u v, map_add]; rfl, fun c u => by rw [show G (c • u) ∘ x = c • G u ∘ x from funext fun _ => (l _).2 c u, map_smul]; rfl⟩
theorem const_single_mem_subring {S : Subring (X → ℂ_[p])} {K : Type} (i j : K) : (fun _ => (Pi.single i 1 : K → ℂ_[p]) j) ∈ S := by rw [Pi.single_apply]; split_ifs; exacts [one_mem _, zero_mem _]
variable (p I J) in
abbrev bilinearMapBasis := (Pi.basisFun ℂ_[p] I).linearMap ((Pi.basisFun ℂ_[p] J).linearMap (Pi.basisFun ℂ_[p] J))
theorem const_bilinearMapBasis_mem_subring {S : Subring (X → ℂ_[p])} (i a b l) : (fun _ => bilinearMapBasis p I J i (Pi.single a 1) (Pi.single b 1) l) ∈ S := by
  rw [← Pi.basisFun_apply, Basis.linearMap_apply_apply]
  split_ifs
  · rw [← Pi.basisFun_apply, Basis.linearMap_apply_apply]
    split_ifs
    exacts [Pi.basisFun_apply ℂ_[p] J _ ▸ const_single_mem_subring _ _, zero_mem _]
  exact zero_mem _
variable [Group W] [TopologicalSpace W] [Group O] [TopologicalSpace O] {R : Subring (X → ℂ_[p])}
theorem functionCoordinates_iff_linear_system {d : R} (j : O →* W) (a : Γ → W →* W) (k : Γ → O →* O) (ω : X → Pt p W) (χ : X → Pt p O) {T T' T'' : Type} (s : T → X → W → ℂ_[p]) (t' : T' → X → O → ℂ_[p]) (t : T'' → X → O → ℂ_[p])
    (r1 : ∀ y i, α y i ∈ RegularAwayFromZeros R d) (r2 : ∀ y i j, β y i j ∈ RegularAwayFromZeros R d) (r3 : ∀ i, μ i ∈ RegularAwayFromZeros R d) (r4 : ∀ i j, κ i j ∈ RegularAwayFromZeros R d) (r5 : ∀ n i j, (P n · i j) ∈ RegularAwayFromZeros R d) (r6 : ∀ n i j, (P' n · i j) ∈ RegularAwayFromZeros R d) (r7 : ∀ y, (ω · y) ∈ RegularAwayFromZeros R d) (r8 : ∀ y, (χ · y) ∈ RegularAwayFromZeros R d)
    (m : ∀ b y, (s b · y) ∈ RegularAwayFromZeros R d) (m' : ∀ b y, (t' b · y) ∈ RegularAwayFromZeros R d) (n : ∀ b y, (t b · y) ∈ RegularAwayFromZeros R d) : ∃ E : Set (X → CoordinateBilinearMap₂ p I J → ℂ_[p] → ℂ_[p]), (∀ e ∈ E, (∀ x, IsLinearMap ℂ_[p] fun w : _ × _ => e x w.1 w.2) ∧ (e · 0 1) ∈ RegularAwayFromZeros R d ∧
      ∀ i, (e · (bilinearMapBasis p I J i) 0) ∈ RegularAwayFromZeros R d) ∧ ∀ Ψ (Y : SplittingPointData p W O Γ), (functionCoordinates z x α β μ κ P P' Ψ).CoordinatesDeterminePrimitives Y → j = Y.j → a = Y.a → k = Y.k → ω Ψ = Y.ω → χ Ψ = Y.χ → Continuous Y.χ → Y.A = span _ (Set.range (s · Ψ)) → Y.C' = span _ (Set.range (t' · Ψ)) →
        Y.C = span _ (Set.range (t · Ψ)) → ∀ σ ε, (functionCoordinates z x α β μ κ P P' Ψ).Gd Y σ ε ∧ (functionCoordinates z x α β μ κ P P' Ψ).ProjectedBilinearMap σ = 0 ↔ ∀ e ∈ E, e Ψ σ ε = 0 := by
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = functionCoordinates z x α β μ κ P P' := ⟨_, rfl⟩
  let E : Set (X → CoordinateBilinearMap₂ p I J → ℂ_[p] → ℂ_[p]) := (Set.range fun b : T × T'' => fun Ψ σ ε => (Z Ψ).μ (σ (s b.1 Ψ ∘ z) (t b.2 Ψ ∘ x)) - ε * (Z Ψ).κ (s b.1 Ψ ∘ j) (t b.2 Ψ)) ∪
    ((Set.range fun b : T'' × J => fun Ψ σ ε => (1 - (Z Ψ).PB) (((Z Ψ).Φ σ ε j (⇑(ω Ψ) - 1) (t b.1 Ψ) + ε • t b.1 Ψ) ∘ x) b.2) ∪
    ((Set.range fun b : T × J => fun Ψ σ ε => (1 - (Z Ψ).PB) (((Z Ψ).Φ σ ε j (s b.1 Ψ) (⇑(χ Ψ) - 1) - ε • (s b.1 Ψ ∘ j * ⇑(χ Ψ))) ∘ x) b.2) ∪
    ((Set.range fun b : Γ × T × T'' × J => fun Ψ σ ε => (1 - (Z Ψ).PD) (((Z Ψ).Φ σ ε j (s b.2.1 Ψ ∘ a b.1) (t b.2.2.1 Ψ ∘ k b.1) - (Z Ψ).Φ σ ε j (s b.2.1 Ψ) (t b.2.2.1 Ψ) ∘ k b.1) ∘ x) b.2.2.2) ∪
    (Set.range fun b : Γ × T × T' × J => fun Ψ σ ε => (1 - (Z Ψ).PB) (((Z Ψ).Φ σ ε j (s b.2.1 Ψ ∘ a b.1) (t' b.2.2.1 Ψ ∘ k b.1) - (Z Ψ).Φ σ ε j (s b.2.1 Ψ) (t' b.2.2.1 Ψ) ∘ k b.1) ∘ x) b.2.2.2)))) ∪
    Set.range fun b : I × J × J => fun Ψ σ _ => (Z Ψ).ProjectedBilinearMap σ (Pi.single b.1 1) (Pi.single b.2.1 1) b.2.2
  have rg : ∀ σ ε, (∀ a b i, (fun _ => σ (Pi.single a 1) (Pi.single b 1) i) ∈ RegularAwayFromZeros R d) → (fun _ => ε) ∈ RegularAwayFromZeros R d → ∀ e ∈ E, (e · σ ε) ∈ RegularAwayFromZeros R d := fun σ ε g1 g2 => by
    subst hZ
    have f := fun {v c} => functionCoordinates_Phi_mem_subring z x α β μ κ P P' (v := v) (c := c) j r1 r2 g1 g2
    have q : ∀ {K : Type} [Fintype K] {A : X → Matrix K K ℂ_[p]} {v : X → K → ℂ_[p]}, (∀ i j, (A · i j) ∈ RegularAwayFromZeros R d) → (∀ y, (v · y) ∈ RegularAwayFromZeros R d) → ∀ i, (fun Ψ => (1 - (A Ψ).mulVecLin) (v Ψ) i) ∈ RegularAwayFromZeros R d := fun u w i => sub_mem (w i) (mulVec_apply_mem_functionSubring u w i)
    rintro _ ((⟨b, rfl⟩ | ⟨b, rfl⟩ | ⟨b, rfl⟩ | ⟨b, rfl⟩ | ⟨b, rfl⟩) | ⟨b, rfl⟩)
    · exact sub_mem (sum_fun_mem_subring fun i => mul_mem (r3 i) (bilinear_apply_mem_subring g1 (fun i => m _ (z i)) (fun i => n _ (x i)) i)) (mul_mem g2 (Set.mem_of_eq_of_mem (funext fun Ψ => functionCoordinates_kappa_apply ..) (sum_fun_mem_subring fun i => sum_fun_mem_subring fun l => mul_mem (mul_mem (r4 i l) (m _ _)) (n _ _))))
    · exact q (r6 2) (fun i => add_mem (f (fun y => sub_mem (r7 y) (one_mem _)) (n _) _) (mul_mem g2 (n _ _))) _
    · exact q (r6 2) (fun i => sub_mem (f (m _) (fun y => sub_mem (r8 y) (one_mem _)) _) (mul_mem g2 (mul_mem (m _ _) (r8 _)))) _
    · exact q (r6 3) (fun i => sub_mem (f (fun y => m _ _) (fun y => n _ _) _) (f (m _) (n _) _)) _
    · exact q (r6 2) (fun i => sub_mem (f (fun y => m _ _) (fun y => m' _ _) _) (f (m _) (m' _) _)) _
    have u := mulVec_apply_mem_functionSubring (r5 1) (const_single_mem_subring b.1)
    have w := mulVec_apply_mem_functionSubring (r6 1) (const_single_mem_subring b.2.1)
    have v := bilinear_apply_mem_subring g1 (q (r5 0) u) (q (r6 0) w)
    exact add_mem (sub_mem (g1 _ _ _) (q (r6 2) (bilinear_apply_mem_subring g1 u w) _)) (sub_mem (mulVec_apply_mem_functionSubring (r6 3) v _) (mulVec_apply_mem_functionSubring (r6 2) v _))
  refine ⟨E, fun e q => ⟨fun Ψ => ?_, rg 0 1 (fun _ _ _ => zero_mem _) (one_mem _) e q, fun i => rg _ 0 (const_bilinearMapBasis_mem_subring i) (zero_mem _) e q⟩, ?_⟩
  · clear hZ
    rcases q with (⟨b, rfl⟩ | ⟨b, rfl⟩ | ⟨b, rfl⟩ | ⟨b, rfl⟩ | ⟨b, rfl⟩) | ⟨b, rfl⟩
    · constructor <;> intros <;> simp <;> ring
    iterate 4 refine isLinearMap_end_apply_comp _ _ _ _ fun y => ⟨fun u v => ?_, fun c u => ?_⟩ <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, PointCoordinates.f1, PointCoordinates.f2] <;> simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Function.comp_apply, smul_eq_mul] <;> ring
    constructor <;> intros <;> simp [PointCoordinates.ProjectedBilinearMap] <;> ring
  rintro Ψ Y ok rfl rfl rfl e1 e2 c e3 e4 e5 σ ε
  subst hZ
  simp only [E, forall_mem_union_iff_and, Set.forall_mem_range, Prod.forall, e1, e2]
  exact and_congr ((PointCoordinates.gd ok c e3 e4 e5).trans (by simp only [funext_iff]; rfl)) ⟨fun w _ _ _ => by rw [w]; rfl, fun w => LinearMap.ext_basis (Pi.basisFun _ I) (Pi.basisFun _ J) fun a b => funext fun i => by simpa using w a b i⟩
theorem coordinates_linear_system_spread [IsDomain R] (uf : UniqueFactorizationMonoid R) {d : R} (j : O →* W) (a : Γ → W →* W) (k : Γ → O →* O) (ω : X → Pt p W) (χ : X → Pt p O) {T T' T'' : Type} (s : T → X → W → ℂ_[p]) (t' : T' → X → O → ℂ_[p]) (t : T'' → X → O → ℂ_[p])
    (r1 : ∀ y i, α y i ∈ RegularAwayFromZeros R d) (r2 : ∀ y i j, β y i j ∈ RegularAwayFromZeros R d) (r3 : ∀ i, μ i ∈ RegularAwayFromZeros R d) (r4 : ∀ i j, κ i j ∈ RegularAwayFromZeros R d) (r5 : ∀ n i j, (P n · i j) ∈ RegularAwayFromZeros R d) (r6 : ∀ n i j, (P' n · i j) ∈ RegularAwayFromZeros R d) (r7 : ∀ y, (ω · y) ∈ RegularAwayFromZeros R d) (r8 : ∀ y, (χ · y) ∈ RegularAwayFromZeros R d)
    (m : ∀ b y, (s b · y) ∈ RegularAwayFromZeros R d) (m' : ∀ b y, (t' b · y) ∈ RegularAwayFromZeros R d) (n : ∀ b y, (t b · y) ∈ RegularAwayFromZeros R d) {S U : X → Prop} (h : ∀ Ψ, d.1 Ψ ≠ 0 → ∃ Y : SplittingPointData p W O Γ, (functionCoordinates z x α β μ κ P P' Ψ).CoordinatesDeterminePrimitives Y ∧ j = Y.j ∧ a = Y.a ∧ k = Y.k ∧ ω Ψ = Y.ω ∧ χ Ψ = Y.χ ∧
      Continuous Y.χ ∧ Y.A = span _ (Set.range (s · Ψ)) ∧ Y.C' = span _ (Set.range (t' · Ψ)) ∧ Y.C = span _ (Set.range (t · Ψ)) ∧ (S Ψ ↔ ∃ S, Y.IsPrimitiveSection 1 S) ∧ (U Ψ ↔ ∀ S, Y.IsPrimitiveSection 0 S → Y.RespectsSubspacesAndBoundaries S)) {y} (o : d.1 y ≠ 0) :
    (∃ (φ : R) (z : X), φ.1 z ≠ 0 ∧ ((∀ x, φ.1 x ≠ 0 → S x) ∨ ∀ x, φ.1 x ≠ 0 → ¬ S x)) ∧ (U y → ∃ φ : R, φ.1 y ≠ 0 ∧ ∀ x, φ.1 x ≠ 0 → U x) ∧
      ∀ (φ : R) z, φ.1 z ≠ 0 → (∀ x, φ.1 x ≠ 0 → S x) → (∀ f : R, Prime f → f.1 y = 0 → ∃ x, f.1 x = 0 ∧ d.1 x ≠ 0 ∧ U x) → S y := by
  obtain ⟨E, e, f⟩ := functionCoordinates_iff_linear_system z x α β μ κ P P' j a k ω χ s t' t r1 r2 r3 r4 r5 r6 r7 r8 m m' n
  refine parametric_linear_system_spread_basis uf _ E e (fun Ψ q => ?_) o
  obtain ⟨Y, ok, a1, a2, a3, e1, e2, c, e3, e4, e5, e6, e7⟩ := h Ψ q
  simpa only [e6, e7, ← f Ψ Y ok a1 a2 a3 e1 e2 c e3 e4 e5] using PointCoordinates.su ok
end
end ProPGrothendieck.VirtuallySolubleAction
