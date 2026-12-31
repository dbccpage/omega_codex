import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.InertiaCoinvariants.UnramifiedQuotient
import Gln.ForMathlib.Compatibility.MemLp
set_option autoImplicit false
open DworkFamily.St ArtinGalois.Data Matrix Module

noncomputable section
namespace ArtinGaloisProofs.ArtinianInertiaCoinvariants
variable {p : ℕ} [Fact p.Prime]

set_option maxSynthPendingDepth 3 in
set_option synthInstance.maxSize 512 in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem unr_bound {k : LocalLiftingRing.Cf p} {A : Type} [CommRing A] [Algebra k A] {m ℓk : ℕ} (bk : Basis (Fin ℓk) k A)
    (H : Subgroup (Γ p)) (W : Γ p → GL (Fin m) A) (σk : LocalGaloisMatrixFunction p (m * ℓk))
    (hσk : ∀ g ∈ H, (σk g).val = rl k bk (W g).val) :
    UnrQuot H σk ≤ finrank k ((Fin m → A) ⧸ Submodule.span A (gens H W)) := by
  set N := Submodule.span A (gens H W)
  have : Module.Finite k A := Module.Finite.of_basis bk
  let c0 : (Fin m → A) →ₗ[k] (Fin (m * ℓk) → k) :=
    { toFun := fun v x => bk.repr (v (finProdFinEquiv.symm x).1) (finProdFinEquiv.symm x).2
      map_add' := fun v w => by ext x; simp
      map_smul' := fun c v => by ext x; simp }
  have hc0 : Function.Injective c0 := by
    intro v w h
    ext i
    apply bk.repr.injective
    ext a
    have := congrFun h (finProdFinEquiv (i, a))
    simp only [c0, LinearMap.coe_mk, AddHom.coe_mk, Equiv.symm_apply_apply] at this
    rw [this]
  let ι : (Fin (m * ℓk) → k) → (Fin (m * ℓk) → PadicAlgClosure p) := fun v x => (v x : PadicAlgClosure p)
  have hrel : ∀ (M : Matrix (Fin m) (Fin m) A) v, rl k bk M *ᵥ ι (c0 v) = ι (c0 (M *ᵥ v)) := by
    intro M v
    ext x
    obtain ⟨⟨i, a⟩, rfl⟩ := finProdFinEquiv.surjective x
    simp only [Matrix.mulVec, dotProduct]
    rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
    simp only [restrictScalarsMatrix_apply₇, ι, c0, LinearMap.coe_mk, AddHom.coe_mk, Equiv.symm_apply_apply, map_sum, Finsupp.coe_finset_sum,
      Finset.sum_apply]
    rw [show (M *ᵥ v) i = ∑ j, M i j * v j from rfl, map_sum, Finsupp.coe_finset_sum, Finset.sum_apply]
    push_cast
    refine Finset.sum_congr rfl fun j _ => ?_
    have h2 := congrFun (Algebra.leftMulMatrix_mulVec_repr bk (M i j) (v j)) a
    simp only [Matrix.mulVec, dotProduct] at h2
    rw [← h2]
    push_cast
    rfl
  have hsub : ∀ v w, ι (c0 (v - w)) = ι (c0 v) - ι (c0 w) := fun v w => by
    ext x; simp [ι, map_sub]
  have hsmul : ∀ (c : k) w, ι (c0 (c • w)) = (c : PadicAlgClosure p) • ι (c0 w) := fun c w => by
    ext x; simp [ι, map_smul]
  have hA : ∀ v ∈ N, v ∈ Submodule.span k (gens H W) := by
    intro v hv
    induction hv using Submodule.span_induction with
    | mem x hx => exact Submodule.subset_span hx
    | zero => exact zero_mem _
    | add x y _ _ hx hy => exact add_mem hx hy
    | smul a x hxN hx =>
      clear hxN
      induction hx using Submodule.span_induction with
      | mem z hz =>
        obtain ⟨g, hg, hd, y, rfl⟩ := hz
        apply Submodule.subset_span
        exact ⟨g, hg, hd, a • y, by rw [Matrix.mulVec_smul, smul_sub]⟩
      | zero => rw [smul_zero]; exact zero_mem _
      | add z z' _ _ hz hz' => rw [smul_add]; exact add_mem hz hz'
      | smul c z _ hz =>
        rw [← algebraMap_smul A c z, smul_smul, mul_comm, ← smul_smul, algebraMap_smul]
        exact Submodule.smul_mem _ c hz
  have hV : ∀ V : Submodule (PadicAlgClosure p) (Fin (m * ℓk) → PadicAlgClosure p),
      (∀ g ∈ H, PadicHodge.Deg g 0 0 → ∀ x, (σk g).val *ᵥ x - x ∈ V) → ∀ v ∈ Submodule.span k (gens H W), ι (c0 v) ∈ V := by
    intro V hV v hv
    induction hv using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨g, hg, hd, y, rfl⟩ := hx
      rw [hsub, ← hrel, ← hσk g hg]
      exact hV g hg hd _
    | zero =>
      have : ι (c0 0) = 0 := by ext; simp [ι]
      rw [this]; exact zero_mem _
    | add x y _ _ hx hy =>
      rw [show ι (c0 (x + y)) = ι (c0 x) + ι (c0 y) by ext; simp [ι]]
      exact add_mem hx hy
    | smul c x _ hx =>
      rw [hsmul]; exact V.smul_mem _ hx
  let T : Submodule k (Fin (m * ℓk) → k) := Submodule.map c0 (N.restrictScalars k)
  have hT : finrank k T = finrank k (N.restrictScalars k) :=
    (LinearEquiv.finrank_eq (Submodule.equivMapOfInjective c0 hc0 _)).symm
  have : Module.Free k T := Module.Free.of_divisionRing k T
  have : Module.Finite k T := inferInstance
  let bT := Module.finBasis k T
  have li : LinearIndependent k (fun j => (bT j : Fin (m * ℓk) → k)) :=
    bT.linearIndependent.map' T.subtype (Submodule.ker_subtype T)
  have li' : LinearIndependent (PadicAlgClosure p) (fun j => algebraMap k (PadicAlgClosure p) ∘ (bT j : Fin (m * ℓk) → k)) :=
    linearIndependent_algebraMap_comp_iff.2 li
  have hmemT : ∀ j, ∃ w ∈ N, c0 w = bT j := fun j => by
    obtain ⟨w, hw, e⟩ := (bT j).2
    exact ⟨w, hw, e⟩
  have hqA := Submodule.finrank_quotient_add_finrank (N.restrictScalars k)
  rw [(Submodule.Quotient.restrictScalarsEquiv k N).finrank_eq, Module.finrank_pi_fintype] at hqA
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, finrank_eq_card_basis bk] at hqA
  unfold UnrQuot
  refine csSup_le ?_ ?_
  · exact ⟨_, ⊤, fun _ _ _ _ => Submodule.mem_top, fun _ _ _ _ => Submodule.mem_top, rfl⟩
  rintro e ⟨V, -, hV', rfl⟩
  have hspan : Submodule.span (PadicAlgClosure p) (Set.range fun j => algebraMap k (PadicAlgClosure p) ∘ (bT j : Fin (m * ℓk) → k)) ≤ V := by
    rw [Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    obtain ⟨w, hw, e⟩ := hmemT j
    have := hV V hV' w (hA w hw)
    rw [e] at this
    exact this
  have h1 := Submodule.finrank_mono hspan
  rw [finrank_span_eq_card li', Fintype.card_fin] at h1
  have hqV := Submodule.finrank_quotient_add_finrank V
  simp only [Module.finrank_fin_fun] at hqV
  omega

end ArtinGaloisProofs.ArtinianInertiaCoinvariants
