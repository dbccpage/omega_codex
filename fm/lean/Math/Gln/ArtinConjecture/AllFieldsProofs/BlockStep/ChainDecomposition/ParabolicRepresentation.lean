import Gln.ArtinConjecture.AllFields.EveryField.BlockStep.BasicTestDefs
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.ParabolicInduction.CompactSection
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.ChainsExact
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Classical
namespace ArtinAllFieldsProofs.CoefficientDirectSum
open CategoryTheory Function Topology ArtinAllFields.Cx ArtinAllFields.Cx.Lc ArtinAllFields.EF.Sh ArtinAllFields.EF.BlockStep₂
variable {p n M N : ℕ} [Fact p.Prime] {K R : Type} [Field K] [NumberField K] [CommRing R] [Algebra ℤ_[p] R]
  (X : Side p K) {S : Set (Pl K)} (B : Blk N M K) (δ : Fin N → (Af K)ˣ →* Rˣ) (ι : Fin n → Fin N)

theorem off_tor (b : GA K N) : (part Sᶜ b, 1, 1) ∈ torRel X S δ B ι :=
  ⟨ExactFreeChains.off_par X δ B b, 1, by simp [part_part, Par.tri_one], rfl⟩

omit [Fact p.Prime] [Algebra ℤ_[p] R] in
theorem lc_orbit_tor {V : Rep.{0} R (GroupTimesTorus n M K)} (h : IsSmoothRep V) (w : V) : IsLocallyConstant (V.ρ · w) :=
  (IsLocallyConstant.iff_eventually_eq _).2 fun g => by
    rw [← map_mul_left_nhds_one, Filter.eventually_map]; exact (h w).mono fun x e => by simp [e]

theorem exists_rep_tor (fin : S.Finite) (nil : IsNilpotent (p : R)) (sm : ∀ i, IsLocallyConstant (δ i ∘ part S)) (le : B.V ⊆ S)
    {V : Rep.{0} R (GroupTimesTorus n M K)} (h : IsSmoothRep V) :
    ∃ A : Representation R ((Par.blockParabolicSubgroup₃ B).comap (part S)) V, (∀ w, IsLocallyConstant (A · w)) ∧
      (∀ b ∈ torRel X S δ B ι, ∃ m, ∀ w, b.2.2 • V.ρ b.2.1 w = A ⟨b.1, m⟩ w) ∧
      ∀ b ∈ (Par.blockParabolicSubgroup₃ B).comap (part S), ∃ x, (b, x) ∈ torRel X S δ B ι := by
  replace fin' := fin.subset le
  obtain ⟨π, τ, cπ, cτ, k⟩ := Par.exists_proj X (B := B) fin'
  obtain ⟨χ, lc, e⟩ : ∃ χ : Par.blockParabolicSubgroup₃ B →* Rˣ, IsLocallyConstant χ ∧ ∀ b, (X.wt S δ (τ b))⁻¹ * Par.nu R X B (π b) = χ b :=
    ⟨((X.wt S δ).comp τ)⁻¹ * (Par.nu R X B).comp π, ((Par.wt_smooth X nil sm).comp_continuous cτ).inv.mul ((Par.nu_smooth X fin' nil).comp_continuous cπ), fun _ => rfl⟩
  let pj : Par.blockParabolicSubgroup₃ B →* GroupTimesTorus n M K := π.prod
    { toFun := fun b => τ b ∘ ι, map_one' := by simp [Pi.one_def, comp_def], map_mul' := fun _ _ => by simp only [map_mul]; rfl }
  have cj : Continuous pj := cπ.prodMk (continuous_pi fun i => (continuous_apply (ι i)).comp cτ)
  let A : Representation R (Par.blockParabolicSubgroup₃ B) V :=
    ⟨⟨fun b => (χ b).val • V.ρ (pj b), by simp⟩, by simp only [map_mul, Units.val_mul, smul_mul_smul_comm, implies_true]⟩
  refine ⟨A.comp ((part S).subgroupComap _), fun w => ?_, fun ⟨b, ⟨g, a⟩, r⟩ m => ?_, fun b m => ?_⟩
  · exact (lc.comp₂ ((lc_orbit_tor h w).comp_continuous cj) fun r w => r.val • w).comp_continuous (f := (part S).subgroupComap (Par.blockParabolicSubgroup₃ B))
      (((continuous_part S).comp continuous_subtype_val).subtype_mk _)
  · obtain ⟨m₁, u, hu, ha⟩ := m
    obtain ⟨t, ht, hr⟩ := (Par.mem_rel fin').1 m₁
    have m := Par.tri_mem ht
    dsimp only at hu ht ha hr m ⊢
    refine ⟨m, fun w => ?_⟩
    obtain ⟨hg, ht⟩ := Par.tri_unique ht (k ⟨_, m⟩)
    obtain ⟨-, hu⟩ := Par.tri_unique hu (k ⟨_, m⟩)
    rw [hr, ht, hg, e, ha, hu]
    rfl
  · exact ⟨⟨pj ⟨_, m⟩, ((X.wt S δ (τ ⟨_, m⟩))⁻¹ * Par.nu R X B (π ⟨_, m⟩)).val⟩, (Par.mem_rel fin').2 ⟨_, k ⟨_, m⟩, rfl⟩, _, k ⟨_, m⟩, rfl⟩

variable (S)

theorem exists_trans : ∃ (C : Set (GA K N)) (l : GA K N → (Par.blockParabolicSubgroup₃ B).comap (part S)),
    IsCompact C ∧ Continuous l ∧ (∀ a, a * (l a).1 ∈ C) ∧
      ∀ a (h : (Par.blockParabolicSubgroup₃ B).comap (part S)), h * l (a * h.1) = l a := by
  have cl : IsClosed ((Par.blockParabolicSubgroup₃ B).comap (part S) : Set (GA K N)) := Par.isClosed_parabolic.preimage (continuous_part S)
  obtain ⟨σ, s⟩ := BorelIwasawa.tower.exists_sec cl
  refine ⟨σ '' cong 1 K N, fun a => ⟨_, s.mem a⟩⁻¹, isCompact_cong.image s.cont,
    ((s.cont.inv.mul continuous_id).subtype_mk _).inv, fun a => ?_, fun a h => by simp [Subtype.ext_iff, s.inv a _ h.2, mul_assoc]⟩
  obtain ⟨b, m, k⟩ := BorelIwasawa.iwasawa a
  exact ⟨_, k, by simpa using s.inv a b (Par.borel_le_parabolic (BorelIwasawa.part_mem_borel m S))⟩

end ArtinAllFieldsProofs.CoefficientDirectSum
