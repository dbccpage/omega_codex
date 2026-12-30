import Gln.Functoriality.TensorProducts.SphericalComponent.FiniteDimensional
open Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace FontaineMazurTheory
open SymplecticTransfer SymplecticTransfer.LB LocalHarmonicAnalysis.Jac InducedModule.IsotypicModuleQuotient CompactSubgroupAverage
namespace ProductAverageKernel
variable {ι : Type} [Fintype ι] [DecidableEq ι] {G : ι → Type} [∀ i, Group (G i)] [∀ i, TopologicalSpace (G i)]
  [∀ i, IsTopologicalGroup (G i)] {X : Type} [AddCommGroup X] [Module ℂ X] {τ : Representation ℂ (∀ i, G i) X}
  {T : Submodule ℂ X} {C : ∀ i, Subgroup (G i)}
def KilledByAverages (τ : Representation ℂ (∀ i, G i) X) (T : Submodule ℂ X) (C : ∀ i, Subgroup (G i)) (A : Finset ι) : Submodule ℂ X :=
  Submodule.span ℂ {z | ∃ i ∈ A, ∃ c ∈ C i, ∃ Θ ∈ T, z = τ (Pi.mulSingle i c) Θ - Θ}
theorem killedByAverages_mono {A A' : Finset ι} (h : A ⊆ A') : KilledByAverages τ T C A ≤ KilledByAverages τ T C A' :=
  Submodule.span_mono fun _ ⟨i, hi, c, hc, Θ, hΘ, e⟩ => ⟨i, h hi, c, hc, Θ, hΘ, e⟩
theorem gen_mem {A : Finset ι} {i} (hi : i ∈ A) {c} (hc : c ∈ C i) {Θ} (hΘ : Θ ∈ T) :
    τ (Pi.mulSingle i c) Θ - Θ ∈ KilledByAverages τ T C A := Submodule.subset_span ⟨i, hi, c, hc, Θ, hΘ, rfl⟩
theorem rep_mulSingle_comm {i j : ι} (h : i ≠ j) (a : G i) (b : G j) (x : X) :
    τ (Pi.mulSingle i a) (τ (Pi.mulSingle j b) x) = τ (Pi.mulSingle j b) (τ (Pi.mulSingle i a) x) := by
  rw [← Module.End.mul_apply, ← map_mul, (Pi.mulSingle_commute h a b).eq, map_mul, Module.End.mul_apply]
theorem rep_mulSingle_mem_killedByAverages (hT : Inv τ T) {A : Finset ι} {j} (hj : j ∉ A) (g : G j) {z} (hz : z ∈ KilledByAverages τ T C A) :
    τ (Pi.mulSingle j g) z ∈ KilledByAverages τ T C A := by
  have : KilledByAverages τ T C A ≤ (KilledByAverages τ T C A).comap (τ (Pi.mulSingle j g)) := Submodule.span_le.2 (by
    rintro _ ⟨i, hi, c, hc, Θ, hΘ, rfl⟩
    show τ (Pi.mulSingle j g) (τ (Pi.mulSingle i c) Θ - Θ) ∈ KilledByAverages τ T C A
    rw [map_sub, rep_mulSingle_comm (fun e : j = i => hj (e ▸ hi))]
    exact gen_mem hi hc (hT _ Θ hΘ))
  exact this hz
theorem tend (j : ι) : Tendsto (Pi.mulSingle j : G j → ∀ i, G i) (𝓝 1) (𝓝 1) := by
  have := (continuous_mulSingle j : Continuous fun x : G j => (Pi.mulSingle j x : ∀ i, G i)).tendsto 1
  rwa [Pi.mulSingle_one] at this
theorem le_smoothVectors_comp_mulSingle (hs : T ≤ SmV τ) (j : ι) : T ≤ SmV (τ.comp (MonoidHom.mulSingle G j)) := fun x hx =>
  show ∀ᶠ g in 𝓝 (1 : G j), τ (Pi.mulSingle j g) x = x from (tend j).eventually (hs hx)
theorem inv_j (hT : Inv τ T) (j : ι) : Inv (τ.comp (MonoidHom.mulSingle G j)) T := fun g x hx => hT _ x hx
theorem comp_ap (j : ι) (g : G j) (x : X) : τ.comp (MonoidHom.mulSingle G j) g x = τ (Pi.mulSingle j g) x := rfl
theorem av_mulSingle_comm_of_ne (hs : T ≤ SmV τ) (hT : Inv τ T) {j i : ι} (h : i ≠ j) (hCj : IsCompact (C j : Set (G j))) (a : G i) {x}
    (hx : x ∈ T) : τ (Pi.mulSingle i a) (av (τ.comp (MonoidHom.mulSingle G j)) hCj x) =
      av (τ.comp (MonoidHom.mulSingle G j)) hCj (τ (Pi.mulSingle i a) x) :=
  map_compactAverage_of_equivariant hCj (A := T) (linOn_lin T (τ (Pi.mulSingle i a))) (fun c _ y hy => inv_j hT j c y hy) (le_smoothVectors_comp_mulSingle hs j)
    (fun y hy => le_smoothVectors_comp_mulSingle hs j (hT _ y hy)) (fun c _ y _ => (rep_mulSingle_comm h a c y)) hx
theorem fix_pi {Θ : X} (h : ∀ i, ∀ c ∈ C i, τ (Pi.mulSingle i c) Θ = Θ) :
    ∀ k ∈ Subgroup.pi Set.univ C, τ k Θ = Θ := by
  suffices H : ∀ A : Finset ι, ∀ k : ∀ i, G i, (∀ i, k i ∈ C i) → (∀ i ∉ A, k i = 1) → τ k Θ = Θ from
    fun k hk => H Finset.univ k (fun i => hk i (Set.mem_univ i)) (fun i hi => absurd (Finset.mem_univ i) hi)
  intro A
  induction A using Finset.induction_on with
  | empty => intro k _ h1; rw [show k = 1 from funext fun i => h1 i (Finset.notMem_empty i), map_one]; rfl
  | insert j A hj ih =>
    intro k hk h1
    have e : k = Pi.mulSingle j (k j) * Function.update k j 1 := funext fun i => by
      by_cases e : i = j
      · subst e; simp
      · simp [e]
    rw [e, map_mul, Module.End.mul_apply, ih _ (fun i => by
        by_cases e : i = j
        · subst e; simp [(C i).one_mem]
        · rw [Function.update_of_ne e]; exact hk i) (fun i hi => by
        by_cases e : i = j
        · subst e; simp
        · rw [Function.update_of_ne e]; exact h1 i (by simp [e, hi])), h j _ (hk j)]
end ProductAverageKernel
end FontaineMazurTheory
