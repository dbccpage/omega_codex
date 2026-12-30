import Gln.Functoriality.SmallRank.PadicGroups.WhittakerFunctionals.BruhatCells
import Gln.Functoriality.SmallRank.LFunctions.LocalZetaIntegrals.LaurentMatrices
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
open scoped Pointwise
set_option linter.unusedSectionVars false
noncomputable section
namespace WhittakerFunctionals
open SymplecticTransfer SymplecticTransfer.GeometricLemmaDoubleCoset SymplecticTransfer.G2 SymplecticTransfer.G1 SymplecticTransfer.G4 AdelicSymplecticBasics
variable {F : Type} [Field F] [NumberField F] {n : ℕ} {v : Pl F} {β : Blocks n}
def IsUpperUnitriangular₄ {ι : Type} [Fintype ι] [DecidableEq ι] [LinearOrder ι] (u : GL ι (Fv F v)) : Prop :=
  ∀ a b, b ≤ a → u.val a b = (1 : Matrix ι ι (Fv F v)) a b
theorem IsUpperUnitriangular₄.det {ι : Type} [Fintype ι] [DecidableEq ι] [LinearOrder ι] {u : GL ι (Fv F v)} (h : IsUpperUnitriangular₄ u) :
    u.val.det = 1 := by
  rw [det_of_isUpperTriangular (M := u.val) fun a b c => by
    rw [h a b (le_of_lt c)]; exact one_apply_ne (ne_of_gt c)]
  exact Finset.prod_eq_one fun a _ => by rw [h a a le_rfl, one_apply_eq]
theorem pi0_cov {i : Fin β.r} (a b : β.B i) : pi0 β a.1 ⋖ pi0 β b.1 ↔ a ⋖ b := by
  have lt : ∀ a b : β.B i, pi0 β a.1 < pi0 β b.1 ↔ a < b := fun a b => by simp [pi0_lt, a.2, b.2]
  refine ⟨fun h => ⟨(lt a b).1 h.1, fun c x y => h.2 ((lt a c).2 x) ((lt c b).2 y)⟩,
    fun h => ⟨(lt a b).2 h.1, fun k x y => ?_⟩⟩
  obtain ⟨c, rfl⟩ := (pi0 β).surjective k
  have e : β.blk c = i := by
    have x := (pi0_lt β _ _).1 x
    have y := (pi0_lt β _ _).1 y
    rw [a.2] at x; rw [b.2] at y; omega
  exact h.2 ((lt a ⟨c, e⟩).1 x) ((lt ⟨c, e⟩ b).1 y)
theorem W1 {r : GL (Fin n) (Fv F v)} (hr : r ∈ UpperUnipotentGroup n v) {l} (h : β.HasLeviComponent l (blockPermutationMatrix₃ β v * r * (blockPermutationMatrix₃ β v)⁻¹)) :
    (∀ i, IsUpperUnitriangular₄ (l i)) ∧ supA r.val = ∑ i, supA (l i).val := by
  have e : ∀ i (a b : β.B i), (l i).val a b = r.val (pi0 β a.1) (pi0 β b.1) := fun i a b => by
    rw [← h.2, wQ_conj_val_eq_pi0]
  refine ⟨fun i a b c => ?_, ?_⟩
  · rw [e, hr _ _ (not_lt.1 fun k => ?_)]
    · simp [one_apply, Subtype.ext_iff]
    · have := (pi0_lt β _ _).1 k
      rw [a.2, b.2] at this; simp at this; exact absurd this (not_lt.2 c)
  · unfold supA
    rw [← Equiv.sum_comp (pi0 β), ← Fintype.sum_fiberwise β.blk]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun a _ => ?_
    rw [← Equiv.sum_comp (pi0 β), ← Fintype.sum_fiberwise β.blk, Finset.sum_eq_single i]
    · exact Finset.sum_congr rfl fun b _ => by
        rw [e]; by_cases k : a ⋖ b
        · rw [if_pos k, if_pos ((pi0_cov a b).2 k)]
        · rw [if_neg k, if_neg (mt (pi0_cov a b).1 k)]
    · refine fun j _ c => Finset.sum_eq_zero fun b _ => ?_
      split_ifs with k
      · rw [← wQ_conj_val_eq_pi0]
        exact h.1 _ _ (((pi0_lt β _ _).1 k.lt).resolve_right fun x => c (by rw [← b.2, ← x.1, a.2]))
      · rfl
    · simp
theorem W2 {l : ∀ i, GL (β.B i) (Fv F v)} (h : ∀ i, IsUpperUnitriangular₄ (l i)) : (blockPermutationMatrix₃ β v)⁻¹ * β.levi l * blockPermutationMatrix₃ β v ∈ UpperUnipotentGroup n v := by
  intro x y c
  obtain ⟨a, rfl⟩ := (pi0 β).surjective x
  obtain ⟨b, rfl⟩ := (pi0 β).surjective y
  rw [← wQ_conj_val_eq_pi0, show blockPermutationMatrix₃ β v * ((blockPermutationMatrix₃ β v)⁻¹ * β.levi l * blockPermutationMatrix₃ β v) * (blockPermutationMatrix₃ β v)⁻¹ = β.levi l by group]
  by_cases e : β.blk b = β.blk a
  · have := h (β.blk a) ⟨a, rfl⟩ ⟨b, e⟩ (not_lt.1 fun k => c.not_gt ((pi0_lt β _ _).2 (.inr ⟨e.symm, k⟩)))
    rw [(Blocks.hasLeviComponent_levi l).2 _ ⟨a, rfl⟩ ⟨b, e⟩, this]; simp [one_apply]
  · rw [one_apply_ne (by intro k; exact e (by rw [(pi0 β).injective k]))]
    simp [Blocks.levi_val, Blocks.leviMatrix, e]
theorem multi_uniq {ι : Type} [Fintype ι] [DecidableEq ι] {M : ι → Type} [∀ i, AddCommGroup (M i)]
    [∀ i, Module ℂ (M i)] (m : MultilinearMap ℂ M ℂ) (lam : ∀ i, M i →ₗ[ℂ] ℂ) (e : ∀ i, M i)
    (he : ∀ i, lam i (e i) = 1) (h : ∀ x i, ∃ c : ℂ, ∀ y, m (Function.update x i y) = c * lam i y) (x) :
    m x = m e * ∏ i, lam i (x i) := by
  have : ∀ s : Finset ι, m (s.piecewise x e) = m e * ∏ i ∈ s, lam i (x i) := fun s => by
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s hi ih =>
      obtain ⟨c, hc⟩ := h (s.piecewise x e) i
      have := hc (e i)
      rw [he, mul_one, ← Finset.piecewise_eq_of_notMem s x e hi, Function.update_eq_self] at this
      rw [Finset.piecewise_insert, hc, Finset.prod_insert hi, ← this, ih]; ring
  simpa using this Finset.univ
variable {𝔣 : Fam n v} {ψ : AddChar (Fv F v) Circle}
theorem EG_eq_prod_det_smul_of_inQ {l p} (h : 𝔣.β.HasLeviComponent l p) (z) (hp : p ∈ BlockParabolic₂ 𝔣) :
    InducingRepresentation₂ 𝔣 z ⟨p, hp⟩ = (∏ i, ((‖(l i).val.det‖ : ℝ) : ℂ) ^ z i) • dl 𝔣 l := by
  rw [EG_eq_ch_smul_dl, ch_eq_prod_norm_det_bl_cpow (regular_baseChamber 𝔣) (siegelLevi_mem_parabolicSp_of_blockParabolic h), bl_mS_eq_of_inQ h]
theorem EG_eq_dl_of_UT {l p} (h : 𝔣.β.HasLeviComponent l p) (hl : ∀ i, IsUpperUnitriangular₄ (l i)) (z) (hp : p ∈ BlockParabolic₂ 𝔣) : InducingRepresentation₂ 𝔣 z ⟨p, hp⟩ = dl 𝔣 l := by
  simp [EG_eq_prod_det_smul_of_inQ h, fun i => (hl i).det]
theorem psi_sum {ι : Type} (s : Finset ι) (f : ι → Fv F v) : (ψ (∑ i ∈ s, f i) : ℂ) = ∏ i ∈ s, (ψ (f i) : ℂ) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.prod_insert hi, AddChar.map_add_eq_mul, Circle.coe_mul, ih]
def tensorFunctional₂ (lam : ∀ i, (𝔣.δ i).V →ₗ[ℂ] ℂ) : 𝔣.Y →ₗ[ℂ] ℂ :=
  PiTensorProduct.lift ((MultilinearMap.mkPiAlgebra ℂ (Fin 𝔣.β.r) ℂ).compLinearMap lam)
theorem tensorFunctional_tprod (lam : ∀ i, (𝔣.δ i).V →ₗ[ℂ] ℂ) (x) :
    tensorFunctional₂ lam (PiTensorProduct.tprod ℂ x) = ∏ i, lam i (x i) := by simp [tensorFunctional₂]
variable {κ : GL (Fin n) (Fv F v) → ℂ} {lam : ∀ i, (𝔣.δ i).V →ₗ[ℂ] ℂ}
theorem twisted_tensorFunctional_openCell (hκ : ∀ a ∈ UpperUnipotentGroup n v, κ a = (ψ (supA a.val) : ℂ)⁻¹) (h : ∀ i, IsWhittakerFunctionalSqInt ψ (𝔣.δ i) (lam i)) (z) :
    TW (UpperUnipotentGroup n v) κ (InducingRepresentation₂ 𝔣 z) (blockPermutationMatrix₃ 𝔣.β v) (tensorFunctional₂ lam) := fun r hr hp y => by
  have hl := blockParabolic_of_siegelLevi_mem_parabolicSp hp
  obtain ⟨a, b⟩ := W1 hr hl
  rw [EG_eq_dl_of_UT hl a, hκ r hr, b, psi_sum]
  induction y using PiTensorProduct.induction_on with
  | add x y hx hy => rw [map_add, map_add, mul_add, hx, hy, map_add]
  | smul_tprod c x =>
    have : (∏ i, (ψ (supA (bl 𝔣 (mS (blockPermutationMatrix₃ 𝔣.β v * r * (blockPermutationMatrix₃ 𝔣.β v)⁻¹)) i).val) : ℂ)) ≠ 0 :=
      Finset.prod_ne_zero_iff.2 fun i _ => Circle.coe_ne_zero _
    simp only [map_smul, dl_tprod_eq_tprod_apply, tensorFunctional_tprod, fun i => h i _ (a i), Finset.prod_mul_distrib, smul_eq_mul]
    field_simp
theorem tw_uniq (hκ : ∀ a ∈ UpperUnipotentGroup n v, κ a = (ψ (supA a.val) : ℂ)⁻¹) {e : ∀ i, (𝔣.δ i).V} (he : ∀ i, lam i (e i) = 1)
    (h : ∀ i lam', IsWhittakerFunctionalSqInt ψ (𝔣.δ i) lam' → ∃ c : ℂ, lam' = c • lam i) (z) (ℓ)
    (hℓ : TW (UpperUnipotentGroup n v) κ (InducingRepresentation₂ 𝔣 z) (blockPermutationMatrix₃ 𝔣.β v) ℓ) : ∃ c : ℂ, ℓ = c • tensorFunctional₂ lam := by
  refine ⟨ℓ (PiTensorProduct.tprod ℂ e), PiTensorProduct.ext (MultilinearMap.ext fun x => ?_)⟩
  have := multi_uniq (ℓ.compMultilinearMap (PiTensorProduct.tprod ℂ)) lam e he (fun x i => ?_) x
  · simpa [tensorFunctional_tprod] using this
  obtain ⟨c, hc⟩ := h i (ℓ ∘ₗ (PiTensorProduct.tprod ℂ (s := fun j => (𝔣.δ j).V)).toLinearMap x i) fun u hu y => by
    have ut : ∀ j, IsUpperUnitriangular₄ ((Pi.mulSingle i u : LL 𝔣) j) := fun j => by
      by_cases k : j = i
      · subst k; rw [Pi.mulSingle_eq_same]; exact hu
      · rw [Pi.mulSingle_eq_of_ne k]; exact fun _ _ _ => rfl
    have hr := W2 ut
    have e1 : blockPermutationMatrix₃ 𝔣.β v * ((blockPermutationMatrix₃ 𝔣.β v)⁻¹ * 𝔣.β.levi (Pi.mulSingle i u) * blockPermutationMatrix₃ 𝔣.β v) * (blockPermutationMatrix₃ 𝔣.β v)⁻¹ =
      𝔣.β.levi (Pi.mulSingle i u) := by group
    have hl : 𝔣.β.HasLeviComponent (Pi.mulSingle i u) _ := e1 ▸ Blocks.hasLeviComponent_levi _
    have hp : _ ∈ BlockParabolic₂ 𝔣 := siegelLevi_mem_parabolicSp_of_blockParabolic hl
    have := hℓ _ hr hp (PiTensorProduct.tprod ℂ (Function.update x i y))
    rw [EG_eq_dl_of_UT hl ut, hκ _ hr, (W1 hr hl).2, tensorRep_mulSingle_tprod_update, Finset.sum_eq_single i (fun j _ k => by
      rw [Pi.mulSingle_eq_of_ne k]; convert superdiagonalSum_one (A := Fv F v) (ι := 𝔣.β.B j); rfl) (by simp),
      Pi.mulSingle_eq_same, inv_mul_eq_iff_eq_mul₀ (Circle.coe_ne_zero _)] at this
    simpa using this
  exact ⟨c, fun y => by simpa using LinearMap.congr_fun hc y⟩
end WhittakerFunctionals
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
open scoped Pointwise
set_option linter.unusedSectionVars false
noncomputable section
namespace WhittakerFunctionals
open SymplecticTransfer SymplecticTransfer.GeometricLemmaDoubleCoset SymplecticTransfer.G2 SymplecticTransfer.G1 SymplecticTransfer.G4 AdelicSymplecticBasics
theorem exists_haarMeasure_of_closed_subgroup {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    [LocallyCompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] {V : Subgroup G}
    (hV : IsClosed (V : Set G)) (hB : Big V) : ∃ ν, IsSubgroupHaarMeasure V ν := by
  have : LocallyCompactSpace V := hV.locallyCompactSpace
  exact ⟨_, isSubgroupHaarMeasure_map_val hV hB Measure.haar⟩
variable {F : Type} [Field F] [NumberField F] {n : ℕ} {v : Pl F} {ψ : AddChar (Fv F v) Circle}
theorem exists_kappa (hc : Continuous ψ) : ∃ κ, Ch (UpperUnipotentGroup n v) κ ∧ ∀ a ∈ UpperUnipotentGroup n v, κ a = (ψ (supA a.val) : ℂ)⁻¹ := by
  obtain ⟨η, hη, h⟩ := char_triv' ψ hc
  have c : Continuous fun g : GL (Fin n) (Fv F v) => ‖supA g.val‖ := (continuous_superdiagonalSum.comp Units.continuous_val).norm
  obtain ⟨m, hm⟩ := exists_principalCongruenceSubgroupGL (U := {g : GL (Fin n) (Fv F v) | ‖supA g.val‖ < η})
    ((isOpen_lt c continuous_const).mem_nhds (by simpa using hη))
  exact exists_smoothCharacter_extension _ (fun a ha b hb => by rw [superdiagonalSum_mul ha hb, AddChar.map_add_eq_mul, Circle.coe_mul, mul_inv])
    _ (principalCongruenceSubgroupGL_open m) fun a _ ha => by rw [h _ (le_of_lt (hm a ha))]; simp
theorem exists_setup (hc : Continuous ψ) (hψ : ψ ≠ 1) (bru : LeviBruhatDecomposition v n) (𝔣 : Fam n v) :
    ∃ (ν ν₁ : Measure _) (κ : _) (N : ℕ) (w : Fin N → GL (Fin n) (Fv F v)) (j0 : Fin N),
      Setup (BlockParabolic₂ 𝔣) (UpperUnipotentGroup n v) ν ν₁ κ w j0 ∧ w j0 = blockPermutationMatrix₃ 𝔣.β v ∧ (∀ a ∈ UpperUnipotentGroup n v, κ a = (ψ (supA a.val) : ℂ)⁻¹) ∧
      ∀ j ≠ j0, ∃ r ∈ UpperUnipotentGroup n v, 𝔣.β.HasLeviComponent (fun _ => 1) (w j * r * (w j)⁻¹) ∧ κ r ≠ 1 := by
  obtain ⟨κ, hκ, eκ⟩ := exists_kappa (n := n) hc
  obtain ⟨N, w, C, mw⟩ := cells_GL bru 𝔣
  obtain ⟨j0, h0⟩ := C.cov (blockPermutationMatrix₃ 𝔣.β v)
  have cV : IsClosed (UpperUnipotentGroup n v : Set (GL (Fin n) (Fv F v))) := isClosed_unitriangularGroup
  have cP : IsClosed (BlockParabolic₂ 𝔣 : Set (GL (Fin n) (Fv F v))) := (parabolicSp_closed _).preimage continuous_siegelLevi₂
  have hB : Big (UpperUnipotentGroup n v) := big_of cV (by rw [upperUnipotentGroup_eq_comap_siegelLevi]; exact exh isClosedEmbedding_mSH _)
  have cW : IsClosed ((UpperUnipotentGroup n v ⊓ Pw (BlockParabolic₂ 𝔣) (blockPermutationMatrix₃ 𝔣.β v) : Subgroup _) : Set (GL (Fin n) (Fv F v))) :=
    cV.inter (cP.preimage (f := fun x => blockPermutationMatrix₃ 𝔣.β v * x * (blockPermutationMatrix₃ 𝔣.β v)⁻¹) (by fun_prop))
  obtain ⟨ν, hν⟩ := exists_haarMeasure_of_closed_subgroup cV hB
  obtain ⟨ν₁, hν₁⟩ := exists_haarMeasure_of_closed_subgroup cW (hB.sub cW inf_le_left)
  obtain ⟨c, hc⟩ : ∃ c, ψ c ≠ 1 := by
    by_contra h; push Not at h; exact hψ (DFunLike.ext _ _ h)
  refine ⟨ν, ν₁, κ, N, Function.update w j0 (blockPermutationMatrix₃ 𝔣.β v), j0, ⟨hB, hν, by simpa using hν₁, hκ, cP, cV,
    C.congr fun j => ?_⟩, by simp, eκ, fun j hj => ?_⟩
  · by_cases e : j = j0
    · subst e; simpa using h0
    · rw [Function.update_of_ne e]; exact self_mem_doubleCoset₂ _
  · rw [Function.update_of_ne hj]
    obtain ⟨π, ε, m⟩ := mw j
    rcases good_or_bad (𝔣 := 𝔣) m c with h | ⟨r, hr, a, b⟩
    · refine (C.ne j j0 hj ?_).elim
      rw [← doubleCoset_eq_of_mem₂ h0]; exact mem_Z.2 ⟨_, h, 1, one_mem _, by simp⟩
    · exact ⟨r, hr, a, by rw [eκ r hr, b]; simpa [Circle.coe_eq_one] using hc⟩
def EF (𝔣 : Fam n v) : Representation ℂ (BlockParabolic₂ 𝔣) (𝔣.Z → 𝔣.Y) where
  toFun p := LinearMap.pi fun z => InducingRepresentation₂ 𝔣 (z + 𝔣.β.rho) p ∘ₗ LinearMap.proj z
  map_one' := by ext y z; simp
  map_mul' a b := by ext y z; simp
theorem mem_compactInduction_iff_mem_Pi {𝔣 : Fam n v} {z f} : f ∈ compactInductionSubmodule (InducingRepresentation₂ 𝔣 (z + 𝔣.β.rho)) Set.univ ↔ f ∈ 𝔣.InducedFamilySpace z :=
  (Set.ext_iff.1 (coe_Pi_eq_cind_EG z) f).symm
theorem lemmaD1 : WhittakerFunctionalOfInduced := by
  intro F _ _ n v ψ 𝔣 hc hψ bru hW
  obtain ⟨ν, ν₁, κ, N, w, j0, S, e0, eκ, hb⟩ := exists_setup hc hψ bru 𝔣
  choose lam l0 l1 l2 using hW
  have he : ∀ i, ∃ e, lam i e = 1 := fun i => by
    obtain ⟨y, hy⟩ : ∃ y, lam i y ≠ 0 := by
      by_contra c; push Not at c; exact l0 i (LinearMap.ext c)
    exact ⟨(lam i y)⁻¹ • y, by simp [hy]⟩
  choose e he using he
  have b1 : ∀ z, ∀ j ≠ j0, Bad (UpperUnipotentGroup n v) κ (InducingRepresentation₂ 𝔣 z) (w j) := fun z j hj =>
    let ⟨r, hr, a, b⟩ := hb j hj
    ⟨r, hr, siegelLevi_mem_parabolicSp_of_blockParabolic a, (EG_eq_dl_of_UT a (fun _ _ _ _ => rfl) z _).trans (map_one _), b⟩
  have b2 : ∀ j ≠ j0, Bad (UpperUnipotentGroup n v) κ (EF 𝔣) (w j) := fun j hj =>
    let ⟨r, hr, a, b⟩ := hb j hj
    ⟨r, hr, siegelLevi_mem_parabolicSp_of_blockParabolic a, LinearMap.ext fun y => funext fun z =>
      LinearMap.congr_fun ((EG_eq_dl_of_UT a (fun _ _ _ _ => rfl) _ (siegelLevi_mem_parabolicSp_of_blockParabolic a)).trans (map_one _)) (y z), b⟩
  have tw : ∀ z, TW (UpperUnipotentGroup n v) κ (InducingRepresentation₂ 𝔣 z) (w j0) (tensorFunctional₂ lam) := fun z => e0 ▸ twisted_tensorFunctional_openCell eκ l1 z
  obtain ⟨Λ, hΛ⟩ := exists_Lam (P := BlockParabolic₂ 𝔣) (ν₁ := ν₁) S.big S.hν S.ch (w j0) (tensorFunctional₂ lam)
  have wh : ∀ z (Λ' : 𝔣.Fn →ₗ[ℂ] ℂ), 𝔣.IsWhittakerFunctional₂ ψ z Λ' ↔
      ∀ u ∈ UpperUnipotentGroup n v, ∀ f ∈ compactInductionSubmodule (InducingRepresentation₂ 𝔣 (z + 𝔣.β.rho)) Set.univ, κ u * Λ' (rt u f) = Λ' f := fun z Λ' =>
    forall₂_congr fun u hu => forall_congr' fun f => by
      rw [mem_compactInduction_iff_mem_Pi, eκ u hu, inv_mul_eq_iff_eq_mul₀ (Circle.coe_ne_zero _)]
  refine ⟨fun _ => Λ, fun z => ?_, fun ξ hξ a => ?_, fun z s ξ hξ => ?_⟩
  · obtain ⟨a, ⟨f, hf, b⟩, c⟩ := S.main (b1 (z + 𝔣.β.rho)) (smooth_EG _)
      (fun s hs => let ⟨m, h⟩ := exists_principalCongruenceSubgroupGL hs; ⟨_, principalCongruenceSubgroupGL_open m, principalCongruenceSubgroupGL_compact m, h⟩) (tw _)
      (fun h => by simpa [tensorFunctional_tprod, he] using LinearMap.congr_fun h (PiTensorProduct.tprod ℂ e))
      (fun ℓ h => tw_uniq eκ he l2 _ ℓ (e0 ▸ h)) hΛ
    exact ⟨(wh z Λ).2 a, ⟨f, mem_compactInduction_iff_mem_Pi.1 hf, b⟩, fun Λ' h =>
      let ⟨x, hx⟩ := c Λ' ((wh z Λ').1 h); ⟨x, fun f hf => hx f (mem_compactInduction_iff_mem_Pi.2 hf)⟩⟩
  · let f : GL (Fin n) (Fv F v) → 𝔣.Z → 𝔣.Y := fun g z => ξ z g
    have hf : f ∈ compactInductionSubmodule (EF 𝔣) Set.univ := by
      refine ⟨?_, fun p g => funext fun z => (mem_compactInduction_iff_mem_Pi.2 (hξ.1 z)).2.1 p g, ⟨_, integralGLSubgroup_compact, fun g _ => ?_⟩,
        fun _ _ => trivial⟩
      · unfold FSmooth
        convert LA.flat_open hξ using 2 with j
        ext j
        exact ⟨fun h z => funext fun g => congrFun (congrFun h g) z,
          fun h => funext fun g => funext fun z => congrFun (h z) g⟩
      · obtain ⟨l, p, k, hk, h, rfl⟩ := LA.exists_parabolic_mul_integral 𝔣.β g
        exact ⟨p, siegelLevi_mem_parabolicSp_of_blockParabolic h, k, hk, rfl⟩
    have hf' := rt_mem_compactInductionSubmodule (q := a) hf fun _ _ => trivial
    obtain ⟨J, hJ, H⟩ := S.stab b2 hf'
    have := S.hν.fin
    obtain ⟨s, r, c, -, -, h3⟩ := exists_finite_sum_twisted_average hf'.1 S.ch.lc ν J hJ.2.1
    have e1 : ∀ z, Λ (rt a (ξ z)) = TwistedAverage ν κ J (tensorFunctional₂ lam ∘ₗ LinearMap.proj z) (rt a f) (w j0) /
        (ν₁.real (J ⊓ (UpperUnipotentGroup n v ⊓ Pw (BlockParabolic₂ 𝔣) (w j0)) : Subgroup _) : ℝ) := fun z =>
      hΛ _ ((Fam.smooth_of_mem_inducedFamilySpace (hξ.1 z)).rt a).isLocallyConstant _ (H.mono fun J' _ h =>
        h (tensorFunctional₂ lam ∘ₗ LinearMap.proj z) fun r hr hp y => tw (z + 𝔣.β.rho) r hr hp (y z))
    simp only [e1, h3, map_sum, Finset.sum_apply, Finset.sum_div]
    refine LC.lsum _ fun m _ => ?_
    simp only [Pi.smul_apply, map_smul, LinearMap.comp_apply, LinearMap.proj_apply, rt, f, smul_eq_mul]
    have := ((LocalFactorsTheory.Laurent.const (q := qv v) (c m * κ (r m) * tensorFunctional₂ lam (ξ 0 (w j0 * r m * a)) /
      (ν₁.real (J ⊓ (UpperUnipotentGroup n v ⊓ Pw (BlockParabolic₂ 𝔣) (w j0)) : Subgroup _) : ℝ))).mul
      (LA.mono_laurent (LA.ee 𝔣.β (w j0 * r m * a))))
    convert this using 2 with z
    rw [LA.flat_eq hξ 0 z, sub_zero, map_smul, smul_eq_mul]
    ring
  · have h1 := mem_compactInduction_iff_mem_Pi.2 hξ
    obtain ⟨J, hJ, H⟩ := S.stab (b1 _) h1
    have H1 := H.mono fun J' _ h => h _ (tw _)
    rw [hΛ ξ h1.1.isLocallyConstant _ H1]
    refine hΛ _ ?_ _ (H1.mono fun J' hJ' h => ?_)
    · refine (LA.smooth_function_smul (smooth_iff_exists_open_subgroup.2 ⟨_, integralGLSubgroup_open, fun k hk => funext fun g => ?_⟩) h1.1).isLocallyConstant
      simp [rt, norm_det_integralGLSubgroup hk]
    · rw [← h, AA, AA, TwistedAverage, TwistedAverage]
      congr 1
      refine setIntegral_congr_fun hJ'.meas fun x hx => ?_
      have : ‖(w j0 * x).val.det‖ = 1 := by
        rw [Units.val_mul, det_mul, UniT.det (hJ'.1 hx), e0, mul_one]
        simp only [blockPermutationMatrix₃, det_permutation]
        rcases Int.units_eq_one_or (Equiv.Perm.sign (pi0 𝔣.β)) with h | h <;> simp [h]
      simp only [this]; simp
end WhittakerFunctionals
end
end
