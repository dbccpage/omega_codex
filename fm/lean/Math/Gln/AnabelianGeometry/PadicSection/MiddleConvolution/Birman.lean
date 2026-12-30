import Gln.AnabelianGeometry.PadicSection.MiddleConvolution.Specialisation

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.PadicSection.Convolution.Square
open SectionsAndComplements.FunctionField₂ Curve
open scoped Pointwise IntermediateField

variable {p : ℕ} [Fact p.Prime] {X : Curve p} (S : Square X)

def kernel : Subgroup S.Galois := (S.fibreKernel ⊔ S.swap.fibreKernel).topologicalClosure

theorem swap_kernel : S.swap.kernel = S.kernel := congrArg Subgroup.topologicalClosure (sup_comm _ _)

theorem fibreKernel_le_kernel : S.fibreKernel ≤ S.kernel :=
  le_sup_left.trans (Subgroup.le_topologicalClosure _)

instance normal_kernel : S.kernel.Normal :=
  have := S.swap.normal_fibreKernel
  Subgroup.is_normal_topologicalClosure _

variable {S} {g : S.Galois}

theorem IsGauss.mem_swap_fibreKernel {η : ValuationSubring X.Ω} {V : ValuationSubring S.Ω}
    (hV : S.IsGauss η V) (h : Inertial V g) : g ∈ S.swap.fibreKernel := by
  have hη : ¬ ∀ a, S.left a ∈ V := fun h => hV.isPlace.ne (top_unique fun a _ => (hV.left_mem a).1 (h a))
  exact Subgroup.le_topologicalClosure _ (Subgroup.subset_closure
    ⟨V, ⟨fun e => hη fun _ => e ▸ trivial, hV.right_mem⟩, fun d => hη d.swap.left_mem, h⟩)

variable (S) in
theorem map_fst_kernel : S.kernel.map S.fst = X.universalCover.fixingSubgroup := by
  apply le_antisymm
  · refine Subgroup.map_le_iff_le_comap.2 (Subgroup.topologicalClosure_minimal _
      (sup_le (fun g hg => ?_) fun g hg => snd_of_mem_fibreKernel (S := S.swap) hg)
      ((InfiniteGalois.fixingSubgroup_isClosed _).preimage S.continuous_fst))
    rw [Subgroup.mem_comap, fst_of_mem_fibreKernel hg]
    exact one_mem _
  · refine le_trans (IntermediateField.fixingSubgroup_le (le_universalCover_iff.2 fun η δ hη hδ => ?_))
      (InfiniteGalois.fixingSubgroup_fixedField ⟨S.kernel.map S.fst,
        S.continuous_fst.isClosedMap _ (Subgroup.isClosed_topologicalClosure _)⟩).le
    obtain ⟨V, hV⟩ := S.exists_isGauss hη
    obtain ⟨h₁, h₂⟩ := (inertial_iff hη).1 hδ
    obtain ⟨g, hg, rfl, hg'⟩ := hV.exists_lift (γ := 1) h₁
      fun a ha => (mem_fixingSubgroup_geometric.1 h₂ a ha).symm
    exact fun x => x.2 ⟨_, g, Subgroup.le_topologicalClosure _
      (Subgroup.mem_sup_right (hV.mem_swap_fibreKernel (hV.inertial_iff.2 ⟨hg, hg'⟩))), rfl⟩

variable [CurveTheory]

theorem commute_of_mem_kernel (h : g ∈ S.kernel) {x : S.Galois} (hx : S.fst x = 1) :
    Commute (g : S.Galois ⧸ S.fibreKernel) x := by
  have := S.isClosed_fibreKernel
  let C := (Subgroup.centralizer {(x : S.Galois ⧸ S.fibreKernel)}).comap (QuotientGroup.mk' _)
  have hC : IsClosed (C : Set S.Galois) :=
    (Set.isClosed_centralizer {(x : S.Galois ⧸ S.fibreKernel)}).preimage QuotientGroup.continuous_mk
  have hle : S.fibreKernel ≤ C := (QuotientGroup.ker_mk' _).ge.trans (Subgroup.ker_le_comap _ _)
  suffices S.swap.fibreKernel ≤ C from
    (Subgroup.topologicalClosure_minimal _ (sup_le hle this) hC h _ rfl).symm
  refine Subgroup.topologicalClosure_minimal _ ((Subgroup.closure_le _).2 ?_) hC
  rintro (σ : S.Galois) ⟨V, hV, hd, hσ⟩
  by_cases hl : ∀ a, S.left a ∈ V
  · exact hle (Subgroup.le_topologicalClosure _
      (Subgroup.subset_closure ⟨V, ⟨hV.ne_top, hl⟩, fun d => hd d.swap, hσ⟩))
  have hV : S.IsGauss (V.comap S.left) V := ⟨⟨fun e => hl fun a => e.ge (trivial : a ∈ ⊤), fun c => by
    rw [ValuationSubring.mem_comap, S.agree _ (isAlgebraic_algebraMap c)]
    exact hV.left_mem _⟩, fun _ => Iff.rfl, hV.left_mem⟩
  obtain ⟨hσ, hσ'⟩ := hV.inertial_iff.1 hσ
  obtain ⟨d, hd, hd', hdx⟩ := hV.exists_decomposition hx
  have : d * σ = σ * d := hV.eq_of_fst_snd (by rw [mul_smul, hσ, hd]) (by rw [mul_smul, hd, hσ])
    (by simp [hd']) (by simp [hσ'])
  rintro _ rfl
  rw [← QuotientGroup.eq.2 hdx]
  exact congrArg QuotientGroup.mk this

theorem mem_fibreKernel_of_fst (h : g ∈ S.kernel) (h₁ : S.fst g = 1) : g ∈ S.fibreKernel := by
  obtain ⟨η, hη⟩ := X.exists_isPlace
  obtain ⟨V, hV⟩ := S.exists_isGauss hη
  obtain ⟨d, hd, hd', hdg⟩ := hV.exists_decomposition h₁
  suffices d ∈ S.fibreKernel by simpa using mul_mem this hdg
  refine (hV.mem_fibreKernel_iff hd hd').2 (mem_puncturedKernel_of_central hη
    (mem_fixingSubgroup_geometric.2 fun a ha => by rw [S.snd_apply_eq d ha, hd']; rfl) fun σ hσ => ?_)
  obtain ⟨x, hx, hx', rfl⟩ := hV.exists_lift (one_smul _ η) (mem_fixingSubgroup_geometric.1 hσ)
  have hc : d * x * d⁻¹ * x⁻¹ ∈ MulAction.stabilizer S.Galois V :=
    mul_mem (mul_mem (mul_mem hd hx) (inv_mem hd)) (inv_mem hx)
  simp only [← map_inv, ← map_mul]
  rw [← hV.mem_fibreKernel_iff hc (by simp [hd', hx']), ← QuotientGroup.eq_one_iff]
  simp [QuotientGroup.eq.2 hdg, (commute_of_mem_kernel h hx').eq]

end MainClauses.AnabelianReciprocity.PadicSection.Convolution.Square
