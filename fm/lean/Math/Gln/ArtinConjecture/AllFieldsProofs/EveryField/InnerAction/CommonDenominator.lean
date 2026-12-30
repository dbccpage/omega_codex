import Gln.ArtinConjecture.AllFieldsProofs.EveryField.InnerAction.HomologySplitting
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.InnerAction.DenominatorLattice
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.InnerAction.CycleLattice
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.ComplexesToMatrices
open CategoryTheory

theorem split_at {K0 : Type} {O : Type*} [Field K0] (D : Subring K0) [IsNoetherianRing D]
    (frac : ∀ z : K0, ∃ a ∈ D, ∃ b ∈ D, b ≠ 0 ∧ z * b = a) (W : ArtinAllFields.OperatorCalculus.Cx D) (ΦW : O → End W) (u : D) (hu : u ≠ 0)
    (i : ℤ) (r N : ℕ) (hR : ArtinAllFields.OperatorCalculus.RankAt (RingHom.id D) (u ^ N • 𝟙 W) i r) :
    ∃ (m : ℕ) (S : Split ((ArtinAllFields.OperatorCalculus.tens D.subtype).cx.obj W) i m) (c : K0), c ∈ D ∧ c ≠ 0 ∧
      (∀ T j l, c * S.mat ((ArtinAllFields.OperatorCalculus.tens D.subtype).cx.map (ΦW T)) j l ∈ D) ∧ (r = 0 → m = 0) := by
  classical
  obtain ⟨h, hh, a, b, s, t, hmem⟩ := hR
  have hker : RingHom.ker (RingHom.id D) = ⊥ := (RingHom.injective_iff_ker_eq_bot _).mp (fun _ _ hxy => hxy)
  rw [hker, Submodule.bot_smul, Submodule.mem_bot] at hmem
  have hid : (h * u ^ N) • (LinearMap.id : W.X i →ₗ[D] W.X i) =
      (W.d (i - 1) i).hom ∘ₗ a.hom + b.hom ∘ₗ (W.d i (i + 1)).hom + t.hom ∘ₗ s.hom := by
    have h1 := congrArg ModuleCat.Hom.hom hmem
    simp only [ModuleCat.hom_sub, ModuleCat.hom_smul, ModuleCat.hom_comp, ModuleCat.hom_zero,
      HomologicalComplex.smul_f_apply, HomologicalComplex.id_f, ModuleCat.hom_id] at h1
    rw [sub_eq_zero, sub_eq_iff_eq_add, sub_eq_iff_eq_add] at h1
    rw [mul_smul, h1]
    abel
  have hh' : IsUnit h := hh
  have hu0 : h * u ^ N ≠ 0 := mul_ne_zero hh'.ne_zero (pow_ne_zero _ hu)
  letI := D.subtype.toAlgebra
  have inj : Function.Injective (algebraMap D K0) := Subtype.val_injective
  have frac' : ∀ z : K0, ∃ a b : D, b ≠ 0 ∧ z * algebraMap D K0 b = algebraMap D K0 a := fun z => by
    obtain ⟨a, ha, b, hb, hb0, hz⟩ := frac z
    exact ⟨⟨a, ha⟩, ⟨b, hb⟩, fun h0 => hb0 (congrArg Subtype.val h0), hz⟩
  obtain ⟨hmul, q, ζ, hζ, hfin⟩ := lattice_of_rank inj frac' (W.d (i - 1) i).hom (W.d i (i + 1)).hom a.hom b.hom
    s.hom t.hom (h * u ^ N) hu0 hid
  let d0K := (W.d (i - 1) i).hom.baseChange K0
  let d1K := (W.d i (i + 1)).hom.baseChange K0
  have h01 : d1K ∘ₗ d0K = 0 := by
    have h2 : (W.d i (i + 1)).hom ∘ₗ (W.d (i - 1) i).hom = 0 := by
      ext v
      exact congrArg (fun f => f.hom v) (W.d_comp_d (i - 1) i (i + 1))
    simp only [d0K, d1K]
    rw [← LinearMap.baseChange_comp, h2, LinearMap.baseChange_zero]
  let ΦK : O → TensorProduct D K0 (W.X i) →ₗ[K0] TensorProduct D K0 (W.X i) := fun T => ((ΦW T).f i).hom.baseChange K0
  let Φ0K : O → TensorProduct D K0 (W.X (i - 1)) →ₗ[K0] TensorProduct D K0 (W.X (i - 1)) :=
    fun T => ((ΦW T).f (i - 1)).hom.baseChange K0
  let Φ1K : O → TensorProduct D K0 (W.X (i + 1)) →ₗ[K0] TensorProduct D K0 (W.X (i + 1)) :=
    fun T => ((ΦW T).f (i + 1)).hom.baseChange K0
  have comm0 : ∀ T, ΦK T ∘ₗ d0K = d0K ∘ₗ Φ0K T := by
    intro T
    simp only [ΦK, d0K, Φ0K]
    rw [← LinearMap.baseChange_comp, ← LinearMap.baseChange_comp]
    congr 1
    ext v
    exact (congrArg (fun f => f.hom v) ((ΦW T).comm (i - 1) i)).symm
  have comm1 : ∀ T, d1K ∘ₗ ΦK T = Φ1K T ∘ₗ d1K := by
    intro T
    simp only [ΦK, d1K, Φ1K]
    rw [← LinearMap.baseChange_comp, ← LinearMap.baseChange_comp]
    congr 1
    ext v
    exact congrArg (fun f => f.hom v) ((ΦW T).comm i (i + 1))
  let 𝒱 : Set (TensorProduct D K0 (W.X i)) := LinearMap.range (TensorProduct.mk D K0 (W.X i) 1)
  have hmulK : ∀ v, ∃ c ∈ D, c ≠ 0 ∧ c • v ∈ 𝒱 := fun v => by
    obtain ⟨c, hc0, hcv⟩ := hmul v
    refine ⟨(c : K0), c.2, fun h0 => hc0 (Subtype.ext h0), ?_⟩
    show (algebraMap D K0 c) • v ∈ 𝒱
    rw [algebraMap_smul]
    exact hcv
  have hstab : ∀ T, ∀ v ∈ 𝒱, ΦK T v ∈ 𝒱 := by
    rintro T v ⟨w, rfl⟩
    exact ⟨((ΦW T).f i).hom w, by simp [ΦK, LinearMap.baseChange_tmul]⟩
  have hfinK : ∀ y ∈ 𝒱, d1K y = 0 → ∃ e : Fin q → K0, (∀ j, e j ∈ D) ∧
      (((h * u ^ N : D) : K0)) • y - ∑ j, e j • ζ j ∈ LinearMap.range d0K := by
    intro y hy hd
    obtain ⟨e, he⟩ := hfin y hy hd
    refine ⟨fun j => (e j : K0), fun j => (e j).2, ?_⟩
    have h1 : (((h * u ^ N : D) : K0)) • y = (h * u ^ N) • y := algebraMap_smul K0 (h * u ^ N) y
    have h2 : ∀ j, ((e j : D) : K0) • ζ j = e j • ζ j := fun j => algebraMap_smul K0 (e j) (ζ j)
    simp only [h1, h2]
    exact he
  have hc0' : (((h * u ^ N : D) : K0)) ≠ 0 := fun h0 => hu0 (Subtype.ext h0)
  obtain ⟨m, z, π, σ, τ, c0, hz, hπd, hπz, hidK, hc0D, hc00, hden⟩ :=
    split_den D frac d0K d1K h01 ΦK Φ0K Φ1K comm0 comm1 𝒱 hmulK hstab ζ hζ _ (h * u ^ N).2 hc0' hfinK
  refine ⟨m, ⟨z, π, σ, τ, hz, hπd, hπz, hidK⟩, c0, hc0D, hc00, fun T j l => hden T j l, ?_⟩
  intro hr0
  subst hr0
  by_contra hm
  have hm' : 0 < m := Nat.pos_of_ne_zero hm
  let j0 : Fin m := ⟨0, hm'⟩
  have hts : t.hom ∘ₗ s.hom = 0 := by
    ext v
    simp [Subsingleton.elim (s.hom v) 0]
  have hK : ∀ y, (h * u ^ N) • y = d0K (a.hom.baseChange K0 y) + b.hom.baseChange K0 (d1K y) := by
    intro y
    have h1 := congrArg (fun f => (f.baseChange K0) y) hid
    simp only [LinearMap.baseChange_smul, LinearMap.baseChange_add, LinearMap.baseChange_comp, LinearMap.baseChange_id,
      hts, LinearMap.baseChange_zero, add_zero, LinearMap.smul_apply, LinearMap.add_apply, LinearMap.comp_apply,
      LinearMap.id_apply] at h1
    exact h1
  have h1 := hK (z j0)
  rw [hz j0, map_zero, add_zero, ← algebraMap_smul K0] at h1
  have h2 := congrArg (π j0) h1
  rw [map_smul, hπz, if_pos rfl, smul_eq_mul, mul_one] at h2
  have h3 := LinearMap.congr_fun (hπd j0) (a.hom.baseChange K0 (z j0))
  simp only [LinearMap.comp_apply, LinearMap.zero_apply] at h3
  rw [h3] at h2
  exact hc0' h2

end ArtinAllFieldsProofs.ComplexesToMatrices
