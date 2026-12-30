import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceWeights.OrthogonalProcyclicFiniteness.EdgeCount.VanishingHomomorphisms

namespace AbsoluteGrothendieck.ProcyclicUniformWeights.OrthogonalProcyclicFiniteness₂
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.ProcyclicUniformWeights
noncomputable section
variable (p : ℕ) [Fact p.Prime]

section
variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F]
  [T2Space F] [TotallyDisconnectedSpace F] {k : ℕ} (c : Fin k → F)
  {V : Type} [TopologicalSpace V] [CompactSpace V] [T2Space V] [MulAction F V] [ContinuousSMul F V]
  (o t : procyclicCosetSpace c → V)

theorem twoIndependentHoms_stabilizer_edgeEnd
    (hTwo : ∀ i, hasTwoIndependentHomsZMod p (MulAction.stabilizer F (o (baseEdge c i))) ∧
        hasTwoIndependentHomsZMod p (MulAction.stabilizer F (t (baseEdge c i))))
    (s : Fin k × Bool) : hasTwoIndependentHomsZMod p (MulAction.stabilizer F (baseEdgeEndpoint c o t s)) := by
  rcases s with ⟨i, _ | _⟩
  · exact (hTwo i).1
  · exact (hTwo i).2

theorem card_orbits_add_finrank_vanishingHoms_le (hE : vertexGroupHomExtension p) (hT : isProfiniteTreeModP p c V o t)
    (hTwo : ∀ i, hasTwoIndependentHomsZMod p (MulAction.stabilizer F (o (baseEdge c i))) ∧
        hasTwoIndependentHomsZMod p (MulAction.stabilizer F (t (baseEdge c i))))
    [Finite (MulAction.orbitRel.Quotient F V)] [FiniteDimensional (ZMod p) (locallyConstantHomsZMod p F)] :
    2 * Nat.card (MulAction.orbitRel.Quotient F V) + Module.finrank (ZMod p) (homsVanishingOnStabilizers p F V) ≤
      k + Module.finrank (ZMod p) (locallyConstantHomsZMod p F) := by
  classical
  have : Fintype (MulAction.orbitRel.Quotient F V) := Fintype.ofFinite _
  choose sl hsl using exists_orbitClass_edgeEnd_eq p c o t hT
  let r : MulAction.orbitRel.Quotient F V → V := fun ω => baseEdgeEndpoint c o t (sl ω)
  have hr : ∀ ω, vertexOrbitClass F (r ω) = ω := hsl
  have hTwo' : ∀ ω, hasTwoIndependentHomsZMod p (MulAction.stabilizer F (r ω)) := fun ω =>
    twoIndependentHoms_stabilizer_edgeEnd p c o t hTwo (sl ω)
  choose l l' hl hl' hind using hTwo'
  have hxs : ∀ s : Fin k × Bool, ∃ x : F,
      x • r (vertexOrbitClass F (baseEdgeEndpoint c o t s)) = baseEdgeEndpoint c o t s := fun s =>
    (orbitClass_eq_iff_exists_smul F _ _).mp (hr _).symm
  choose xs hxs using hxs
  let hs : (MulAction.orbitRel.Quotient F V → ZMod p × ZMod p) →
      MulAction.orbitRel.Quotient F V → F → ZMod p :=
    fun σ ω y => (σ ω).1 * l ω y + (σ ω).2 * l' ω y
  let Φ : (MulAction.orbitRel.Quotient F V → ZMod p × ZMod p) →ₗ[ZMod p] (Fin k → ZMod p) :=
    { toFun := fun σ i =>
        hs σ (vertexOrbitClass F (t (baseEdge c i))) ((xs (i, true))⁻¹ * c i * xs (i, true)) -
          hs σ (vertexOrbitClass F (o (baseEdge c i))) ((xs (i, false))⁻¹ * c i * xs (i, false))
      map_add' := by
        intro σ τ; ext i
        simp only [hs, Pi.add_apply, Prod.fst_add, Prod.snd_add]; ring
      map_smul' := by
        intro s σ; ext i
        simp only [hs, Pi.smul_apply, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, RingHom.id_apply]
        ring }
  let M : Submodule (ZMod p) (F → ZMod p) :=
    { carrier := {χ | χ ∈ locallyConstantHomsZMod p F ∧ ∀ ω, ∃ z : ZMod p × ZMod p,
          ∀ y ∈ MulAction.stabilizer F (r ω), χ y = z.1 * l ω y + z.2 * l' ω y}
      add_mem' := by
        rintro f g ⟨hf, hf'⟩ ⟨hg, hg'⟩
        refine ⟨(locallyConstantHomsZMod p F).add_mem hf hg, fun ω => ?_⟩
        obtain ⟨z, hz⟩ := hf' ω
        obtain ⟨z', hz'⟩ := hg' ω
        exact ⟨z + z', fun y hy => by
          simp only [Pi.add_apply, hz y hy, hz' y hy, Prod.fst_add, Prod.snd_add]; ring⟩
      zero_mem' := ⟨(locallyConstantHomsZMod p F).zero_mem, fun ω => ⟨0, fun y _ => by simp⟩⟩
      smul_mem' := by
        rintro s f ⟨hf, hf'⟩
        refine ⟨(locallyConstantHomsZMod p F).smul_mem s hf, fun ω => ?_⟩
        obtain ⟨z, hz⟩ := hf' ω
        exact ⟨s • z, fun y hy => by
          simp only [Pi.smul_apply, hz y hy, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring⟩ }
  have hM : ∀ χ : F → ZMod p, χ ∈ M ↔ (χ ∈ locallyConstantHomsZMod p F ∧ ∀ ω, ∃ z : ZMod p × ZMod p,
      ∀ y ∈ MulAction.stabilizer F (r ω), χ y = z.1 * l ω y + z.2 * l' ω y) := fun _ => Iff.rfl
  have huniq : ∀ ω (z z' : ZMod p × ZMod p), (∀ y ∈ MulAction.stabilizer F (r ω),
      z.1 * l ω y + z.2 * l' ω y = z'.1 * l ω y + z'.2 * l' ω y) → z = z' := by
    intro ω z z' h
    obtain ⟨h1, h2⟩ := hind ω (z.1 - z'.1) (z.2 - z'.2) (fun y hy => by
      linear_combination h y hy)
    exact Prod.ext (sub_eq_zero.mp h1) (sub_eq_zero.mp h2)
  let πf : M → (MulAction.orbitRel.Quotient F V → ZMod p × ZMod p) :=
    fun χ ω => (((hM χ).mp χ.2).2 ω).choose
  have hπ : ∀ (χ : M) ω, ∀ y ∈ MulAction.stabilizer F (r ω),
      (χ : F → ZMod p) y = (πf χ ω).1 * l ω y + (πf χ ω).2 * l' ω y :=
    fun χ ω => (((hM χ).mp χ.2).2 ω).choose_spec
  let π : M →ₗ[ZMod p] (MulAction.orbitRel.Quotient F V → ZMod p × ZMod p) :=
    { toFun := πf
      map_add' := by
        intro χ ψ; funext ω
        apply huniq ω
        intro y hy
        have h1 := hπ (χ + ψ) ω y hy
        have h2 := hπ χ ω y hy
        have h3 := hπ ψ ω y hy
        simp only [Submodule.coe_add, Pi.add_apply, Prod.fst_add, Prod.snd_add] at h1 ⊢
        linear_combination -h1 + h2 + h3
      map_smul' := by
        intro s χ; funext ω
        apply huniq ω
        intro y hy
        have h1 := hπ (s • χ) ω y hy
        have h2 := hπ χ ω y hy
        simp only [Submodule.coe_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Prod.smul_fst,
          Prod.smul_snd] at h1 ⊢
        linear_combination -h1 + s * h2 }
  have hπ' : ∀ (χ : M) ω, ∀ y ∈ MulAction.stabilizer F (r ω),
      (χ : F → ZMod p) y = (π χ ω).1 * l ω y + (π χ ω).2 * l' ω y := hπ
  have hMH : M ≤ locallyConstantHomsZMod p F := fun χ hχ => ((hM χ).mp hχ).1
  have hH0M : homsVanishingOnStabilizers p F V ≤ M := by
    intro χ hχ
    obtain ⟨hH, h0⟩ := hχ
    exact (hM χ).mpr ⟨hH, fun ω => ⟨0, fun y hy => by
      simp [h0 (r ω) y (MulAction.mem_stabilizer_iff.mp hy)]⟩⟩
  have : FiniteDimensional (ZMod p) M :=
    Module.Finite.of_injective (Submodule.inclusion hMH) (Submodule.inclusion_injective hMH)
  have hH0π : ∀ χ : M, (χ : F → ZMod p) ∈ homsVanishingOnStabilizers p F V → π χ = 0 := by
    intro χ hχ; funext ω
    apply huniq ω
    intro y hy
    have h1 := hπ' χ ω y hy
    have h0 : (χ : F → ZMod p) y = 0 := hχ.2 (r ω) y (MulAction.mem_stabilizer_iff.mp hy)
    simp only [Pi.zero_apply, Prod.fst_zero, Prod.snd_zero, zero_mul, add_zero]
    rw [← h1, h0]
  let ι : homsVanishingOnStabilizers p F V →ₗ[ZMod p] LinearMap.ker π :=
    LinearMap.codRestrict (LinearMap.ker π) (Submodule.inclusion hH0M) (fun χ => by
      rw [LinearMap.mem_ker]; exact hH0π _ χ.2)
  have hι : Function.Injective ι := by
    intro χ ψ h
    have := congrArg (fun z : LinearMap.ker π => ((z : M) : F → ZMod p)) h
    exact Subtype.ext this
  have hfix : ∀ i, ∀ w : V, (w = t (baseEdge c i) ∨ w = o (baseEdge c i)) → c i • w = w := by
    obtain ⟨-, -, heo, het, -, -, -⟩ := hT
    intro i w hw
    have hc : c i • baseEdge c i = baseEdge c i :=
      smul_baseEdge_of_mem_cyc c i (c i) (Subgroup.le_topologicalClosure _ (Subgroup.mem_zpowers _))
    rcases hw with rfl | rfl
    · rw [← het, hc]
    · rw [← heo, hc]
  have hΦπ : LinearMap.ker Φ ≤ LinearMap.range π := by
    intro σ hσ
    rw [LinearMap.mem_ker] at hσ
    have hcomp : ∀ i, hs σ (vertexOrbitClass F (t (baseEdge c i))) ((xs (i, true))⁻¹ * c i * xs (i, true)) =
        hs σ (vertexOrbitClass F (o (baseEdge c i))) ((xs (i, false))⁻¹ * c i * xs (i, false)) := by
      intro i
      have h0 : hs σ (vertexOrbitClass F (t (baseEdge c i))) ((xs (i, true))⁻¹ * c i * xs (i, true)) -
          hs σ (vertexOrbitClass F (o (baseEdge c i))) ((xs (i, false))⁻¹ * c i * xs (i, false)) = 0 :=
        congrFun hσ i
      exact sub_eq_zero.mp h0
    have hhs : ∀ ω, isLocallyConstantHomZMod p (MulAction.stabilizer F (r ω)) (hs σ ω) := by
      intro ω
      obtain ⟨hl1, hl2⟩ := hl ω
      obtain ⟨hl1', hl2'⟩ := hl' ω
      refine ⟨(hl1.comp (fun z => (σ ω).1 * z)).add (hl1'.comp (fun z => (σ ω).2 * z)),
        fun x hx y hy => ?_⟩
      show (σ ω).1 * l ω (x * y) + (σ ω).2 * l' ω (x * y) =
        ((σ ω).1 * l ω x + (σ ω).2 * l' ω x) + ((σ ω).1 * l ω y + (σ ω).2 * l' ω y)
      rw [hl2 x hx y hy, hl2' x hx y hy]; ring
    have hcover : ∀ w : V, ∃ ω, ∃ x : F, x • r ω = w := fun w =>
      ⟨vertexOrbitClass F w, (orbitClass_eq_iff_exists_smul F _ _).mp (hr _).symm⟩
    have hdist : ∀ ω ω' (x : F), x • r ω = r ω' → ω = ω' := by
      intro ω ω' x h
      calc ω = vertexOrbitClass F (r ω) := (hr ω).symm
        _ = vertexOrbitClass F (x • r ω) := (orbitClass_smul F x (r ω)).symm
        _ = vertexOrbitClass F (r ω') := by rw [h]
        _ = ω' := hr ω'
    have hcompat : ∀ i ω ω' (x x' : F), x • r ω = t (baseEdge c i) → x' • r ω' = o (baseEdge c i) →
        hs σ ω (x⁻¹ * c i * x) = hs σ ω' (x'⁻¹ * c i * x') := by
      intro i ω ω' x x' hx hx'
      have hω : ω = vertexOrbitClass F (t (baseEdge c i)) := by rw [← hx, orbitClass_smul, hr]
      have hω' : ω' = vertexOrbitClass F (o (baseEdge c i)) := by rw [← hx', orbitClass_smul, hr]
      subst hω hω'
      rw [stabilizerHom_conj_eq_of_smul_eq p (hs σ (vertexOrbitClass F (t (baseEdge c i)))) _ _ (hhs _).2 x (xs (i, true)) (c i)
          hx (hxs (i, true)) (hfix i _ (Or.inl rfl)), hcomp i,
        stabilizerHom_conj_eq_of_smul_eq p (hs σ (vertexOrbitClass F (o (baseEdge c i)))) _ _ (hhs _).2 (xs (i, false)) x' (c i)
          (hxs (i, false)) hx' (hfix i _ (Or.inr rfl))]
    obtain ⟨χ, hlc, hadd, hres⟩ :=
      hE F k c V o t hT (MulAction.orbitRel.Quotient F V) r hcover hdist (hs σ) hhs hcompat
    have hχM : χ ∈ M := (hM χ).mpr ⟨⟨hlc, hadd⟩, fun ω => ⟨σ ω, fun y hy => hres ω y hy⟩⟩
    refine ⟨⟨χ, hχM⟩, ?_⟩
    funext ω
    apply huniq ω
    intro y hy
    rw [← hπ' ⟨χ, hχM⟩ ω y hy]
    exact hres ω y hy
  have e1 := LinearMap.finrank_range_add_finrank_ker Φ
  have e2 : Module.finrank (ZMod p) (MulAction.orbitRel.Quotient F V → ZMod p × ZMod p) =
      2 * Nat.card (MulAction.orbitRel.Quotient F V) := by
    rw [Module.finrank_pi_fintype]
    simp [Module.finrank_prod, Nat.card_eq_fintype_card, mul_comm]
  have e3 : Module.finrank (ZMod p) (LinearMap.range Φ) ≤ k :=
    (Submodule.finrank_le (LinearMap.range Φ)).trans (Module.finrank_fin_fun _).le
  have e4 : Module.finrank (ZMod p) (LinearMap.ker Φ) ≤ Module.finrank (ZMod p) (LinearMap.range π) :=
    Submodule.finrank_mono hΦπ
  have e5 := LinearMap.finrank_range_add_finrank_ker π
  have e6 : Module.finrank (ZMod p) M ≤ Module.finrank (ZMod p) (locallyConstantHomsZMod p F) :=
    LinearMap.finrank_le_finrank_of_injective (Submodule.inclusion_injective hMH)
  have e7 : Module.finrank (ZMod p) (homsVanishingOnStabilizers p F V) ≤ Module.finrank (ZMod p) (LinearMap.ker π) :=
    LinearMap.finrank_le_finrank_of_injective hι
  omega
end

theorem countOfTwoIndependentHoms_of_extension (hE : vertexGroupHomExtension p) : countOfTwoIndependentHoms p := by
  intro F _ _ _ _ _ _ g a b k c H V _ _ _ _ _ _ o t hT hr hTwo
  have hS := H.2.1
  have hg2 : 2 ≤ g := hS.1
  rcases Nat.eq_zero_or_pos k with hk | hk
  · omega
  have := finiteDimensional_surfaceHoms p F g a b hS
  have hH := finrank_surfaceHoms_le_two_mul_genus p F g a b hS
  have := finite_vertex_orbits_of_tree p c o t hT
  have : FiniteDimensional (ZMod p) (homsVanishingOnStabilizers p F V) :=
    Module.Finite.of_injective (Submodule.inclusion (vanishingHoms_le_homs p F V))
      (Submodule.inclusion_injective _)
  have hB := succ_le_finrank_vanishingHoms_add_card_orbits p c o t hT ⟨0, hk⟩
  have hC := card_orbits_add_finrank_vanishingHoms_le p c o t hE hT hTwo
  have hH0 : Module.finrank (ZMod p) (homsVanishingOnStabilizers p F V) ≤ Module.finrank (ZMod p) (locallyConstantHomsZMod p F) :=
    LinearMap.finrank_le_finrank_of_injective (Submodule.inclusion_injective (vanishingHoms_le_homs p F V))
  omega
end
end AbsoluteGrothendieck.ProcyclicUniformWeights.OrthogonalProcyclicFiniteness₂
