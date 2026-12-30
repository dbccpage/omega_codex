import Gln.ArtinConjecture.GaloisFields.PadicGroups.PrincipalSeriesSupport.CellFunctional
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField IsDedekindDomain Filter Topology Matrix MeasureTheory
open scoped Classical Pointwise NNReal
noncomputable section
namespace ArtinGaloisProofs.BlockSatakeValues
open SymplecticTransfer AdelicSymplecticBasics SymplecticTransfer.LB SymplecticTransfer.GeometricLemmaDoubleCoset LocalHarmonicAnalysis.Jac
variable {F : Type} [Field F] [NumberField F] {v : Pl F} {n : ℕ}
  {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {D : JD v (Fin n) G}
  [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]

def cst (v : Pl F) (μ' l z : Fin n → ℤ) : ℂ :=
  ((qv v ^ (-(SS' 0 μ' 0 z : ℝ)) : ℝ) : ℂ) / ((qv v ^ (-(SS' 0 μ' l z : ℝ)) : ℝ) : ℂ)

theorem exists_cuspidalDatum_eigenvector {M : Type} [Group M] [TopologicalSpace M] [IsTopologicalGroup M] {DM : JD v (Fin n) M}
    {j : M →* G} {lam μ : Fin n → ℤ} (L : IsLeviIdentification D DM j 0 lam μ)
    {W : Type} [AddCommGroup W] [Module ℂ W] {σ : Representation ℂ M W} (hs : Smooth σ) (hc : DM.Cusp σ)
    {V : Type} [AddCommGroup V] [Module ℂ V] {π : Representation ℂ G V}
    (T : V →ₗ[ℂ] leviInductionSpace j (D.U μ) σ) (hT : ∀ g a, T (π g a) = leviInducedRepresentation j (D.U μ) σ g (T a))
    (μ' : Fin n → ℤ) {a0 : V} (h0 : T a0 ∉ cv (leviInducedRepresentation j (D.U μ) σ) (D.U μ'))
    (ψ : G → ℂ) (hψ : ∀ k ∈ D.K ⊓ D.L μ', π k a0 - ψ k • a0 ∈ cv π (D.U μ')) :
    ∃ s : Equiv.Perm (Fin n), (∀ a b, μ (s a) = μ (s b) → μ' a = μ' b) ∧
      ∃ (S : Submodule ℂ V) (Λ : V →ₗ[ℂ] W), a0 ∈ S ∧ Λ a0 ≠ 0 ∧
        (∀ q ∈ D.P μ', ∀ a ∈ S, π q a ∈ S) ∧
        cv π (D.U μ') ≤ S ⊓ LinearMap.ker Λ ∧
        (∀ u ∈ D.U (μ ∘ s) ⊓ D.L μ', ∀ a ∈ S, Λ (π u a) = Λ a) ∧
        (∀ m ∈ DM.K, (D.w s)⁻¹ * j m * D.w s ∈ D.K ⊓ D.L μ' ∧
          σ m (Λ a0) = ψ ((D.w s)⁻¹ * j m * D.w s) • Λ a0) ∧
        (∀ z, ∀ a ∈ S, Λ (π (D.t z) a) = cst v μ' (μ ∘ s) z • σ (DM.t (z ∘ s.symm)) (Λ a)) := by
  obtain ⟨s, fine, S, Λ, hS0, st, kc, ⟨q, hq, hne⟩, inv', kpt, tor⟩ := cell L hs hc T hT μ' h0
  have hw : ∀ a, (0 : Fin n → ℤ) (s a) = (0 : Fin n → ℤ) a := fun _ => rfl
  have kc' : ∀ {r}, r ∈ cv π (D.U μ') → Λ r = 0 := fun h => LinearMap.mem_ker.1 (kc h).2
  have lev : ∀ m, (D.w s)⁻¹ * j m * D.w s ∈ D.L μ' := fun m => mem_weightLeviGL.2 fun a b e =>
    (L.gt.w_conj hw _ a b).trans (mem_weightLeviGL.1 (L.mem m) _ _ fun e' => e (fine a b e'))
  have cmp : ∀ m ∈ DM.K, (D.w s)⁻¹ * j m * D.w s ∈ D.K ⊓ D.L μ' := fun m hm =>
    ⟨D.K.mul_mem (D.K.mul_mem (D.K.inv_mem (L.gt.w_K hw)) (L.K.2 hm)) (L.gt.w_K hw), lev m⟩
  have cj : ∀ m, D.w s * ((D.w s)⁻¹ * j m * D.w s) * (D.w s)⁻¹ = j m := fun m => by group
  have tor' : ∀ z, ∀ a ∈ S, Λ (π (D.t z) a) = cst v μ' (μ ∘ s) z • σ (DM.t (z ∘ s.symm)) (Λ a) := fun z =>
    tor z _ (by
      have h := L.gt.w_t hw (z ∘ s.symm)
      rw [show (z ∘ s.symm) ∘ s = z from funext fun a => by simp] at h
      rw [L.t, ← h]; group)
  have val : ∀ k ∈ D.K ⊓ D.L μ', ∀ l ∈ D.L μ', Λ (π l (π k a0)) = ψ k • Λ (π l a0) := fun k hk l hl => by
    have h := kc' (action_mem_coinvariantsKer_of_conj (g := l) (fun u hu => D.conj_mem_unipotentRadical₂ μ' l (D.L_le _ hl) u hu) (hψ k hk))
    rwa [map_sub, map_sub, map_smul, map_smul, sub_eq_zero] at h
  have n0 : Λ a0 ≠ 0 := fun hz => by
    refine hne ?_
    obtain ⟨lam', L'⟩ := L.gt.lv μ'
    obtain ⟨p, k, hp, hk, e⟩ := (D.levi μ' (L.gt.all μ')).iwa (μ ∘ s) (L.gt.all _) ⟨q, hq⟩
    have e0 : q = p.1 * k.1 := congrArg Subtype.val e
    obtain ⟨u, hu, l, hl, ep, -, -⟩ := D.dec (L.gt.all (μ ∘ s)) (p := p.1) hp
    have hlev : l ∈ D.L μ' := mem_weightLeviGL.2 fun a b c =>
      mem_weightLeviGL.1 hl a b fun c' => c (fine a b c')
    have hul : u ∈ D.L μ' := by
      rw [show u = p.1 * l⁻¹ by rw [ep]; group]; exact mul_mem p.2 (inv_mem hlev)
    obtain ⟨m, em⟩ := L.sur (g := D.w s * l * (D.w s)⁻¹) (mem_weightLeviGL.2 fun a b c => by
      obtain ⟨a, rfl⟩ := s.surjective a; obtain ⟨b, rfl⟩ := s.surjective b
      exact (L.gt.w_conj' hw l a b).trans (mem_weightLeviGL.1 hl a b c))
    obtain ⟨k1, hk1, z, hz', k2, hk2, e2⟩ := DM.cartan m
    have el : l = (D.w s)⁻¹ * j k1 * D.w s * (D.t (z ∘ s)) * ((D.w s)⁻¹ * j k2 * D.w s) := by
      rw [← L.gt.w_t hw, ← L.t, show l = (D.w s)⁻¹ * j m * D.w s by rw [em]; group, e2, map_mul, map_mul]; group
    have h1 := (st _ (D.L_le _ (cmp k2 hk2).2) a0 hS0)
    have h2 := st _ (D.L_le _ (t_lev L.gt μ' (z ∘ s))) _ h1
    have hkk : (⟨k.1, k.2⟩ : D.L μ').1 ∈ D.K ⊓ D.L μ' := ⟨hk, k.2⟩
    rw [e0, ep, map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply,
      inv' u ⟨hu, hul⟩ _ (st _ (D.L_le _ hlev) _ (st _ (D.L_le _ k.2) _ hS0)), val _ hkk l hlev,
      el, map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply,
      kpt _ (cmp k1 hk1) k1 (cj k1) _ h2, tor' _ _ h1, kpt _ (cmp k2 hk2) k2 (cj k2) _ hS0, hz]
    simp
  refine ⟨s, fine, S, Λ, hS0, n0, st, kc, inv', fun m hm => ⟨cmp m hm, ?_⟩, tor'⟩
  have h := val _ (cmp m hm) 1 (one_mem _)
  rw [map_one, Module.End.one_apply, Module.End.one_apply, kpt _ (cmp m hm) m (cj m) _ hS0] at h
  exact h

end ArtinGaloisProofs.BlockSatakeValues
