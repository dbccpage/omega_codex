import Gln.AnabelianGeometry.Foundations.Statements.KummerTheory.CommonFrobenius

noncomputable section

namespace PadicSections
namespace G
namespace CentralSeriesStep

open AffineCurveCorrespondences B HR OrderBoundAtPoint RamifiedWittVectors FunctionFieldLFunctionRoots EulerProductAndPowerSums
open scoped commutatorElement

variable {K : Type} [Field K] {p l : ℕ}

theorem map_mem_constants₃ (σ : HE.GK K) {c : HE.Cl K} (hc : c ∈ HE.kSet (K := K) p) : σ c ∈ HE.kSet (K := K) p := by
  obtain ⟨n, hn, h⟩ := hc
  exact ⟨n, hn, by rw [← map_pow, h]⟩

theorem apply_eq_of_mem_Gb_of_mem_kSet {X : Cv K} {x : HE.GK K} (hx : x ∈ GeometricGaloisSubgroup₃ p X) {c : HE.Cl K} (hc : c ∈ HE.kSet (K := K) p) :
    x c = c := by
  have h := (Subgroup.mem_inf.1 hx).2
  rw [mem_fixingSubgroup_iff] at h
  have := h c hc
  rwa [AlgEquiv.smul_def] at this

theorem mem_geometricGroup_of_fixes_constants {X : Cv K} {x : HE.GK K} (h1 : x ∈ X.G) (h2 : ∀ c ∈ HE.kSet (K := K) p, x c = c) :
    x ∈ GeometricGaloisSubgroup₃ p X := by
  refine Subgroup.mem_inf.2 ⟨h1, ?_⟩
  rw [mem_fixingSubgroup_iff]
  intro c hc
  rw [AlgEquiv.smul_def]
  exact h2 c hc

theorem gbY {X Y : Cv K} {C : Subgroup (HE.GK K × HE.GK K)} (hC : Cor p l X Y C) {x u : HE.GK K}
    (hx : x ∈ GeometricGaloisSubgroup₃ p X) (hu : (x, u) ∈ C) : u ∈ GeometricGaloisSubgroup₃ p Y := by
  have h' : u ∈ Y.G ∧ ∀ c ∈ HE.kSet (K := K) p, x c = u c := hC.2.2.1 _ hu
  exact mem_geometricGroup_of_fixes_constants h'.1 fun c hc => (h'.2 c hc).symm.trans (apply_eq_of_mem_Gb_of_mem_kSet hx hc)

theorem conj_mem_geometricGroup₄ {X : Cv K} {F g : HE.GK K} (hFX : F ∈ X.G) (hg : g ∈ GeometricGaloisSubgroup₃ p X) : F * g * F⁻¹ ∈ GeometricGaloisSubgroup₃ p X := by
  refine mem_geometricGroup_of_fixes_constants (X.G.mul_mem (X.G.mul_mem hFX (Subgroup.mem_inf.1 hg).1) (X.G.inv_mem hFX)) ?_
  intro c hc
  rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply, apply_eq_of_mem_Gb_of_mem_kSet hg (map_mem_constants₃ F⁻¹ hc), ← AlgEquiv.mul_apply,
    mul_inv_cancel, AlgEquiv.one_apply]


theorem step {X Y : Cv K} {C C₀ : Subgroup (HE.GK K × HE.GK K)} (hC : Cor p l X Y C) (hC₀ : Cor p l X Y C₀)
    {D : ℕ → Subgroup (HE.GK K)} (hD0 : D 0 = GeometricGaloisSubgroup₃ p Y) (hA : Antitone D)
    (hcj : ∀ m, ∀ σ ∈ Y.G, ∀ g ∈ D m, σ * g * σ⁻¹ ∈ D m)
    (hNn : ∀ g, (∀ m, g ∈ D m) ↔ g ∈ GeometricProLKernelSet p l Y) (hcm : ∀ m, ⁅D 0, D m⁆ ≤ D (m + 1))
    (hNX : ∀ g ∈ GeometricProLKernelSet p l X, (g, (1 : HE.GK K)) ∈ C ∧ (g, (1 : HE.GK K)) ∈ C₀)
    (hNXb : GeometricProLKernelSet p l X ⊆ HE.barPart (K := K) p X.G)
    (hop : ∀ U : Subgroup (HE.GK K), IsOpen (U : Set (HE.GK K)) →
      IsOpen {g | ∃ g' ∈ U, (g, g') ∈ C} ∧ IsOpen {g | ∃ g' ∈ U, (g, g') ∈ C₀})
    {F F' : HE.GK K} {n : ℕ} (hF : (F, F') ∈ C) (hF₀ : (F, F') ∈ C₀) (hDg : HasFrobeniusDegree₃ p F n)
    (m : ℕ) (hP : ∀ x ∈ GeometricGaloisSubgroup₃ p X, ∀ u v, (x, u) ∈ C → (x, v) ∈ C₀ → u * v⁻¹ ∈ D m)
    {R : Type} [CommRing R] [TopologicalSpace R] {N : ℕ} {e : HE.GK K → Fin N → R} (hec : ContinuousOn e (D m))
    (he : ∀ g ∈ D m, (∀ h ∈ D m, e (g * h) = e g + e h) ∧ (e g = 0 ↔ g ∈ D (m + 1)) ∧
      ∀ σ ∈ Y.G, ∀ n, HasFrobeniusDegree₃ p σ n → e (σ * g * σ⁻¹) = ((p : R) ^ n) ^ (m + 1) • e g) :
    ∃ E : HE.GK K → Fin N → R, ContinuousOn E (GeometricGaloisSubgroup₃ p X) ∧ (∀ g ∈ GeometricProLKernelSet p l X, E g = 0) ∧
      (∀ g ∈ GeometricGaloisSubgroup₃ p X, (∀ h ∈ GeometricGaloisSubgroup₃ p X, E (g * h) = E g + E h) ∧
        E (F * g * F⁻¹) = ((p : R) ^ n) ^ (m + 1) • E g) ∧
      ∀ x ∈ GeometricGaloisSubgroup₃ p X, ∀ u v, (x, u) ∈ C → (x, v) ∈ C₀ → E x = e (u * v⁻¹) := by
  classical
  have hm1 : D (m + 1) ≤ D m := hA (Nat.le_succ m)
  have he0 : ∀ g ∈ D m, g ∈ D (m + 1) → e g = 0 := fun g hg h => ((he g hg).2.1).2 h
  have hwd : ∀ s ∈ D m, ∀ t ∈ D m, s⁻¹ * t ∈ D (m + 1) → e t = e s := by
    intro s hs t ht hst
    have hmem : s⁻¹ * t ∈ D m := hm1 hst
    calc e t = e (s * (s⁻¹ * t)) := by rw [mul_inv_cancel_left]
      _ = e s + e (s⁻¹ * t) := (he s hs).1 _ hmem
      _ = e s := by rw [he0 _ hmem hst, add_zero]
  have hdiff : ∀ x u u' v v', (x, u) ∈ C → (x, u') ∈ C → (x, v) ∈ C₀ → (x, v') ∈ C₀ →
      (u * v⁻¹)⁻¹ * (u' * v'⁻¹) ∈ D (m + 1) := by
    intro x u u' v v' hu hu' hv hv'
    have h1 : ((1 : HE.GK K), u⁻¹ * u') ∈ C := by simpa using C.mul_mem (C.inv_mem hu) hu'
    have h2 : ((1 : HE.GK K), v⁻¹ * v') ∈ C₀ := by simpa using C₀.mul_mem (C₀.inv_mem hv) hv'
    have n1 := (hNn _).2 ((hC.2.2.2.2.1 _).1 h1) (m + 1)
    have n2 := (hNn _).2 ((hC₀.2.2.2.2.1 _).1 h2) (m + 1)
    have hvY : v ∈ Y.G := (hC₀.2.2.1 _ hv).1
    have := hcj (m + 1) v hvY _ ((D (m + 1)).mul_mem n1 ((D (m + 1)).inv_mem n2))
    have eq : v * (u⁻¹ * u' * (v⁻¹ * v')⁻¹) * v⁻¹ = (u * v⁻¹)⁻¹ * (u' * v'⁻¹) := by group
    rwa [eq] at this
  obtain ⟨E, hE⟩ : ∃ E : HE.GK K → Fin N → R, ∀ x ∈ GeometricGaloisSubgroup₃ p X, ∀ u v, (x, u) ∈ C → (x, v) ∈ C₀ →
      E x = e (u * v⁻¹) := by
    refine ⟨fun x => if h : ∃ t, ∃ u v, (x, u) ∈ C ∧ (x, v) ∈ C₀ ∧ t = u * v⁻¹ then e h.choose else 0, ?_⟩
    intro x hx u v hu hv
    have h : ∃ t, ∃ u v, (x, u) ∈ C ∧ (x, v) ∈ C₀ ∧ t = u * v⁻¹ := ⟨_, u, v, hu, hv, rfl⟩
    show (if h : ∃ t, ∃ u v, (x, u) ∈ C ∧ (x, v) ∈ C₀ ∧ t = u * v⁻¹ then e h.choose else 0) = _
    rw [dif_pos h]
    obtain ⟨u', v', hu', hv', heq⟩ := h.choose_spec
    rw [heq]
    exact (hwd _ (hP x hx u' v' hu' hv') _ (hP x hx u v hu hv) (hdiff x u' u v' v hu' hu hv' hv)).symm
  have hFX : F ∈ X.G := (hC.2.1 F).2 ⟨F', hF⟩
  have hF'Y : F' ∈ Y.G ∧ ∀ c ∈ HE.kSet (K := K) p, F c = F' c := hC.2.2.1 _ hF
  have hDg' : HasFrobeniusDegree₃ p F' n := fun c hc => (hF'Y.2 c hc).symm.trans (hDg c hc)
  refine ⟨E, ?_, ?_, ?_, hE⟩
  · rw [continuousOn_iff]
    intro x₀ hx₀ t ht hxt
    obtain ⟨u0, hu0⟩ := (hC.2.1 x₀).1 (Subgroup.mem_inf.1 hx₀).1
    obtain ⟨v0, hv0⟩ := (hC₀.2.1 x₀).1 (Subgroup.mem_inf.1 hx₀).1
    rw [hE _ hx₀ _ _ hu0 hv0] at hxt
    have hs0 := hP x₀ hx₀ u0 v0 hu0 hv0
    obtain ⟨W, hW, hsW, hWt⟩ := mem_nhdsWithin.1 ((hec _ hs0).preimage_mem_nhdsWithin (ht.mem_nhds hxt))
    have hW1 : {w : HE.GK K | u0 * w * v0⁻¹ ∈ W} ∈ nhds (1 : HE.GK K) := by
      apply IsOpen.mem_nhds
      · exact hW.preimage ((continuous_const.mul continuous_id).mul continuous_const)
      · simpa using hsW
    obtain ⟨L, hL, hLW⟩ := (krullTopology_mem_nhds_one_iff _ _ _).1 hW1
    have := hL
    have hU : IsOpen (L.fixingSubgroup : Set (HE.GK K)) := L.fixingSubgroup_isOpen
    refine ⟨(fun x => x₀⁻¹ * x) ⁻¹' ({g | ∃ g' ∈ L.fixingSubgroup, (g, g') ∈ C} ∩
      {g | ∃ g' ∈ L.fixingSubgroup, (g, g') ∈ C₀}), ((hop _ hU).1.inter (hop _ hU).2).preimage
        (continuous_const.mul continuous_id), ?_, ?_⟩
    · simp only [Set.mem_preimage, inv_mul_cancel]
      exact ⟨⟨1, one_mem _, one_mem C⟩, ⟨1, one_mem _, one_mem C₀⟩⟩
    · rintro x ⟨⟨⟨w1, hw1, hxw1⟩, ⟨w2, hw2, hxw2⟩⟩, hx⟩
      have hxa : (x, u0 * w1) ∈ C := by simpa using C.mul_mem hu0 hxw1
      have hxb : (x, v0 * w2) ∈ C₀ := by simpa using C₀.mul_mem hv0 hxw2
      show E x ∈ t
      rw [hE _ hx _ _ hxa hxb]
      apply hWt
      refine ⟨?_, hP x hx _ _ hxa hxb⟩
      have eq : u0 * w1 * (v0 * w2)⁻¹ = u0 * (w1 * w2⁻¹) * v0⁻¹ := by group
      rw [eq]
      exact hLW (L.fixingSubgroup.mul_mem hw1 (L.fixingSubgroup.inv_mem hw2))
  · intro g hg
    obtain ⟨h1, h2⟩ := hNX g hg
    have hb : g ∈ X.G ∧ ∀ c ∈ HE.kSet (K := K) p, g c = c := hNXb hg
    rw [hE _ (mem_geometricGroup_of_fixes_constants hb.1 hb.2) _ _ h1 h2, inv_one, mul_one]
    exact he0 _ (one_mem _) (one_mem _)
  · intro g hg
    obtain ⟨u, hu⟩ := (hC.2.1 g).1 (Subgroup.mem_inf.1 hg).1
    obtain ⟨v, hv⟩ := (hC₀.2.1 g).1 (Subgroup.mem_inf.1 hg).1
    have hs := hP g hg u v hu hv
    refine ⟨fun h hh => ?_, ?_⟩
    · obtain ⟨u', hu'⟩ := (hC.2.1 h).1 (Subgroup.mem_inf.1 hh).1
      obtain ⟨v', hv'⟩ := (hC₀.2.1 h).1 (Subgroup.mem_inf.1 hh).1
      have hab : (g * h, u * u') ∈ C := by simpa using C.mul_mem hu hu'
      have hbb : (g * h, v * v') ∈ C₀ := by simpa using C₀.mul_mem hv hv'
      rw [hE _ ((GeometricGaloisSubgroup₃ p X).mul_mem hg hh) _ _ hab hbb, hE _ hg _ _ hu hv, hE _ hh _ _ hu' hv']
      have ht := hP h hh u' v' hu' hv'
      have haY : u ∈ D 0 := by rw [hD0]; exact gbY hC hg hu
      have hc : ⁅u, u' * v'⁻¹⁆ ∈ D (m + 1) := hcm m (Subgroup.commutator_mem_commutator haY ht)
      have hcD : ⁅u, u' * v'⁻¹⁆ ∈ D m := hm1 hc
      have eq1 : u * u' * (v * v')⁻¹ = ⁅u, u' * v'⁻¹⁆ * (u' * v'⁻¹) * (u * v⁻¹) := by
        rw [commutatorElement_def]; group
      rw [eq1, (he _ ((D m).mul_mem hcD ht)).1 _ hs, (he _ hcD).1 _ ht, he0 _ hcD hc, zero_add, add_comm]
    · have h1 : (F * g * F⁻¹, F' * u * F'⁻¹) ∈ C := by
        simpa using C.mul_mem (C.mul_mem hF hu) (C.inv_mem hF)
      have h2 : (F * g * F⁻¹, F' * v * F'⁻¹) ∈ C₀ := by
        simpa using C₀.mul_mem (C₀.mul_mem hF₀ hv) (C₀.inv_mem hF₀)
      rw [hE _ (conj_mem_geometricGroup₄ hFX hg) _ _ h1 h2, hE _ hg _ _ hu hv]
      have eq : F' * u * F'⁻¹ * (F' * v * F'⁻¹)⁻¹ = F' * (u * v⁻¹) * F'⁻¹ := by group
      rw [eq]
      exact (he _ hs).2.2 F' hF'Y.1 n hDg'

end CentralSeriesStep
end G
end PadicSections
