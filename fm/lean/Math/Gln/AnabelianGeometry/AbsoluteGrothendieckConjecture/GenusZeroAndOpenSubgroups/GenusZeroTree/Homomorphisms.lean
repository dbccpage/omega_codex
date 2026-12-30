import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZeroAndOpenSubgroups.GenusZeroTree.Valences

namespace AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.OrthogonalTreeFlows
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.ProcyclicUniformWeights.OrthogonalProcyclicFiniteness₂ AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights.SharpEdgeCount AbsoluteGrothendieck.GenusZeroAndOpenSubgroups
noncomputable section
variable (p : ℕ) [Fact p.Prime]

section genus0
variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] {n : ℕ}
  (α β : Fin 0 → F) (x : Fin n → F)

theorem markSys_sum_cusps_eq_zero (hM : MarkSys p α β x) (φ : F → ZMod p) (hφ : ∀ a b, φ (a * b) = φ a + φ b) :
    ∑ b, φ (x b) = 0 := by
  obtain ⟨-, -, hrel, -⟩ := hM
  have h1 : (List.ofFn x).prod = 1 := by simpa [rel] using hrel
  have hφ1 : φ 1 = 0 := by
    have := hφ 1 1
    rw [mul_one] at this
    linear_combination -this
  let ψ : F →* Multiplicative (ZMod p) :=
    { toFun := fun z => Multiplicative.ofAdd (φ z)
      map_one' := by rw [hφ1]; rfl
      map_mul' := fun a b => by rw [hφ]; rfl }
  have h2 := congrArg ψ h1
  rw [map_list_prod, List.map_ofFn, List.prod_ofFn, map_one] at h2
  have h3 : Multiplicative.toAdd (∏ b, (ψ ∘ x) b) = ∑ b, φ (x b) := by rw [toAdd_prod]; rfl
  rw [← h3, h2]; rfl

theorem exists_hom_cusp_values_of_sum_eq_zero (hM : MarkSys p α β x) (a : Fin n → ZMod p) (ha : ∑ b, a b = 0) :
    ∃ m : F → ZMod p, IsLocallyConstant m ∧ (∀ y z, m (y * z) = m y + m z) ∧
      ∀ b, m (x b) = a b := by
  obtain ⟨-, -, -, hU⟩ := hM
  have hp : IsPGroup p (Multiplicative (ZMod p)) := by
    apply IsPGroup.of_card (n := 1)
    rw [pow_one]
    exact (Nat.card_congr Multiplicative.toAdd).trans (Nat.card_zmod p)
  obtain ⟨T, ⟨hlc, -, -, hx⟩, -⟩ := hU (Multiplicative (ZMod p)) hp (fun _ => 1) (fun _ => 1)
    (fun b => Multiplicative.ofAdd (a b)) (by simp [rel, List.prod_ofFn, ← ofAdd_sum, ha])
  exact ⟨fun z => Multiplicative.toAdd (T z), hlc.comp _, fun y z => by
      show Multiplicative.toAdd (T (y * z)) = _
      rw [map_mul]; rfl,
    fun b => by
      show Multiplicative.toAdd (T (x b)) = _
      rw [hx]; rfl⟩
end genus0

section tree
variable {D : Type} [Group D] [TopologicalSpace D] [IsTopologicalGroup D] [CompactSpace D]
  [T2Space D] [TotallyDisconnectedSpace D] {G : ℕ} {A B : Fin G → (⊤ : Subgroup D)}
  {k : ℕ} {c : Fin k → D}
  {V : Type} [TopologicalSpace V] [CompactSpace V] [T2Space V] [MulAction D V] [ContinuousSMul D V]
  {o t : procyclicCosetSpace c → V}
  [Fintype (MulAction.orbitRel.Quotient D V)] [DecidableEq (MulAction.orbitRel.Quotient D V)]

theorem hom_vanishes_on_vertex_groups_of_classes (hK : orthogonalProcyclicHypotheses p G A B c) (hT : isProfiniteTreeModP p c V o t) {n : ℕ} (hGn : G + 1 = n)
    (c0 : Fin n) (ι : Fin n → Fin k)
    (hex : ∀ a : Fin n → ZMod p, ∑ b, a b = 0 → ∃ l ∈ locallyConstantHomsZMod p D, ∀ b, l (c (ι b)) = a b)
    (u : Fin k → ZMod p) (hu0 : ∀ s, u s ≠ 0)
    (hfl : ∀ l ∈ locallyConstantHomsZMod p D, Flow p (edgeEndOrbit o) (edgeEndOrbit t) (fun s => u s * l (c s))) :
    ∀ χ ∈ locallyConstantHomsZMod p D, (∀ b, χ (c (ι b)) = 0) → ∀ (v : V) (y : D), y • v = v → χ y = 0 := by
  have hS := hK.2.1
  have hfd : FiniteDimensional (ZMod p) (locallyConstantHomsZMod p D) := finiteDimensional_surfaceHoms p D G A B hS
  have hfd0 : FiniteDimensional (ZMod p) (homsVanishingOnStabilizers p D V) :=
    Submodule.finiteDimensional_of_le (vanishingHoms_le_homs p D V)
  have eB := succ_le_finrank_vanishingHoms_add_card_orbits p c o t hT (ι c0)
  rw [Nat.card_eq_fintype_card] at eB
  have hhelp : ∀ v : {b : Fin n // b ≠ c0} → ZMod p, ∃ l ∈ locallyConstantHomsZMod p D,
      ∀ b : {b : Fin n // b ≠ c0}, l (c (ι b)) = v b := by
    intro v
    obtain ⟨l, hl, hlv⟩ := hex (fun b => if h : b = c0 then -(∑ b', v b') else v ⟨b, h⟩) (by
      rw [Fintype.sum_eq_add_sum_subtype_ne _ c0]
      simp only [dif_pos]
      have : ∀ b : {b : Fin n // b ≠ c0},
          (if h : (b : Fin n) = c0 then -(∑ b', v b') else v ⟨b, h⟩) = v b := fun b => by
        rw [dif_neg b.2]
      rw [Finset.sum_congr rfl (fun b _ => this b)]
      ring)
    refine ⟨l, hl, fun b => ?_⟩
    rw [hlv, dif_neg b.2]
  let evC : locallyConstantHomsZMod p D →ₗ[ZMod p] ({b : Fin n // b ≠ c0} → ZMod p) :=
    { toFun := fun l b => (l : D → ZMod p) (c (ι b))
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let Φ : locallyConstantHomsZMod p D →ₗ[ZMod p] (Fin k → ZMod p) :=
    { toFun := fun l s => u s * (l : D → ZMod p) (c s)
      map_add' := fun l l' => by
        funext s
        show u s * ((l : D → ZMod p) (c s) + (l' : D → ZMod p) (c s)) = _
        rw [mul_add]; rfl
      map_smul' := fun a l => by
        funext s
        show u s * (a * (l : D → ZMod p) (c s)) = a * (u s * (l : D → ZMod p) (c s))
        ring }
  let proj : (Fin k → ZMod p) →ₗ[ZMod p] ({b : Fin n // b ≠ c0} → ZMod p) :=
    LinearMap.funLeft (ZMod p) (ZMod p) (fun b : {b : Fin n // b ≠ c0} => ι b)
  have hcard : Fintype.card {b : Fin n // b ≠ c0} = G := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_subtype_eq]
    omega
  have hsC : LinearMap.range evC = ⊤ := by
    rw [LinearMap.range_eq_top]
    intro v
    obtain ⟨l, hl, hlv⟩ := hhelp v
    exact ⟨⟨l, hl⟩, funext hlv⟩
  have hsP : LinearMap.range (proj ∘ₗ Φ) = ⊤ := by
    rw [LinearMap.range_eq_top]
    intro v
    obtain ⟨l, hl, hlv⟩ := hhelp (fun b => (u (ι b))⁻¹ * v b)
    refine ⟨⟨l, hl⟩, funext fun b => ?_⟩
    show u (ι b) * l (c (ι b)) = v b
    rw [hlv, mul_inv_cancel_left₀ (hu0 _)]
  have eK := LinearMap.finrank_range_add_finrank_ker evC
  rw [hsC, finrank_top, Module.finrank_fintype_fun_eq_card, hcard] at eK
  have eH := finrank_surfaceHoms_le_two_mul_genus p D G A B hS
  have eW : G ≤ Module.finrank (ZMod p) (LinearMap.range Φ) := by
    have h1 := Submodule.finrank_map_le proj (LinearMap.range Φ)
    rw [← LinearMap.range_comp, hsP, finrank_top, Module.finrank_fintype_fun_eq_card, hcard] at h1
    exact h1
  have eF := finrank_flows_add_card_le p (edgeEndOrbit o) (edgeEndOrbit t)
    (fun ξ hξ => quotient_graph_connected p hT ξ hξ) (LinearMap.range Φ) (by
      rintro _ ⟨l, rfl⟩
      exact hfl l l.2)
  have eZ := (Submodule.comapSubtypeEquivOfLe (vanishingHoms_le_homs p D V)).finrank_eq
  have hle : (homsVanishingOnStabilizers p D V).comap (locallyConstantHomsZMod p D).subtype ≤ LinearMap.ker evC := by
    intro l hl
    rw [LinearMap.mem_ker]
    funext b
    exact hl.2 _ _ (edge_generator_smul_endpoint p hT (ι b, false))
  have hEq := Submodule.eq_of_le_of_finrank_le hle (by omega)
  intro χ hχ hχc v y hy
  have hmem : (⟨χ, hχ⟩ : locallyConstantHomsZMod p D) ∈ LinearMap.ker evC := by
    rw [LinearMap.mem_ker]
    funext b
    exact hχc b
  rw [← hEq] at hmem
  exact hmem.2 v y hy
end tree
end
end AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.OrthogonalTreeFlows
