import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.MainRepresentation.UniversalTwist
import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.MainRepresentation.NoetherianDomain

namespace ArtinSoluble.R.Main

open IsLocalRing Iwasawa Topology

variable {p : ℕ} [Fact p.Prime] (D : Setting p) {A C : Type} [CommRing A] [CommRing C]

structure IsLift (𝔫 : Ideal C) (V : MatRep D.GK (ZMod p) C) : Prop where
  cont : ∀ n : ℕ, ∀ᶠ g in 𝓝 (1 : D.GK), ∀ i j, (V g - 1) i j ∈ 𝔫 ^ n
  N : ∀ g : D.GK, (g : 𝔾 p) ∈ D.N → V g = 1
  unr : ∀ g ∈ inertiaOff D.K.toSubgroup D.pR, V g = 1
  lift : ∀ g i j, V g i j - D.PermutationModuleBar C g i j ∈ 𝔫

theorem map_permutationModuleBar (f : A →+* C) (g i j) : f (D.PermutationModuleBar A g i j) = D.PermutationModuleBar C g i j := by
  rw [← permutationModuleBar_map D f]; rfl

variable {D} {𝔫 : Ideal C} {V : MatRep D.GK (ZMod p) C}

theorem map_sub_one (f : C →+* A) (g i j) : (V.map f g - 1) i j = f ((V g - 1) i j) := by
  simp [Matrix.one_apply]

namespace IsLift

theorem map (h : IsLift D 𝔫 V) (f : C →+* A) {J : Ideal A} (hf : 𝔫 ≤ J.comap f) : IsLift D J (V.map f) where
  cont n := (h.cont n).mono fun g hg i j => by
    rw [map_sub_one]; exact Ideal.le_comap_pow f n (Ideal.pow_right_mono hf n (hg i j))
  N g hg := by simp [h.N g hg]
  unr g hg := by simp [h.unr g hg]
  lift g i j := by simpa [map_permutationModuleBar] using hf (h.lift g i j)

section
variable [IsLocalRing C] (h : IsLift D (maximalIdeal C) V)
include h

theorem isRep [PComplete p C] {S : Set (Place p)} (hS : D.IsModulus S) : V.IsRep C S :=
  MatRep.IsRep.mono ⟨PComplete.mem_maximalIdeal p C, MatRep.cont_iff.2 h.cont, h.unr⟩
    (Set.union_subset hS.pPlaces_subset hS.R_subset)

theorem residual : V.map (residue C) = D.PermutationModuleBar _ := by
  rw [← permutationModuleBar_map D (residue C)]
  exact MonoidHom.ext fun g => Matrix.ext fun i j => Ideal.Quotient.eq.2 (h.lift g i j)

theorem twist_inv {χ : D.GK →* Cˣ} (hc : IsCont C fun g => (χ g : C)) (hN : ∀ g : D.GK, (g : 𝔾 p) ∈ D.N → χ g = 1)
    (hu : ∀ g ∈ inertiaOff D.K.toSubgroup (pPlaces p), χ g = 1) (h1 : ∀ g, (χ g : C) - 1 ∈ maximalIdeal C) :
    IsLift D (maximalIdeal C) (V.twist χ⁻¹) where
  cont := MatRep.cont_iff.1 ((MatRep.cont_iff.2 h.cont).twist (by simpa using hc.comp continuous_inv))
  N g hg := by simp [h.N g hg, hN g hg]
  unr g hg := by simp [h.unr g hg, hu g (inertiaOff_anti Set.subset_union_left hg)]
  lift g i j := by
    convert add_mem (Ideal.mul_mem_right (V g i j) _ (h1 g⁻¹)) (h.lift g i j) using 1
    simp only [MatRep.twist_apply, MonoidHom.inv_apply, Matrix.smul_apply, smul_eq_mul, map_inv]; ring

end

theorem exists_generators (h : IsLift D 𝔫 V) : ∃ s : Set D.GK, s.Finite ∧
    ∀ n g, ∃ x ∈ Subgroup.closure s, ∀ i k, V x i k - V g i k ∈ 𝔫 ^ n := by
  obtain ⟨s, hs, H⟩ := D.exists_generators D.isGoodModulus_basePlaces.toIsPrimeSet
  refine ⟨Subtype.val ⁻¹' (s : Set (𝔾 p)), s.finite_toSet.preimage Subtype.val_injective.injOn, fun n g => ?_⟩
  let W := V.map (Ideal.Quotient.mk (𝔫 ^ n))
  let U : Subgroup D.GK := Subgroup.closure (Subtype.val ⁻¹' (s : Set (𝔾 p))) ⊔ MonoidHom.ker W
  have hU : IsOpen (U : Set D.GK) := U.isOpen_of_mem_nhds (g := 1) <| (h.cont n).mono fun x hx =>
    Subgroup.mem_sup_right (MonoidHom.mem_ker.2 (sub_eq_zero.1 (Matrix.ext fun i j => by
      rw [map_sub_one]; exact Ideal.Quotient.eq_zero_iff_mem.2 (hx i j))))
  have h1 (x : D.GK) (hx : V x = 1) : (x : 𝔾 p) ∈ U.map D.K.toSubgroup.subtype :=
    ⟨x, Subgroup.mem_sup_right (by simp [W, hx]), rfl⟩
  obtain ⟨g', hg, e⟩ := H (U.map D.K.toSubgroup.subtype) (isClosed_map_subtype (U.isClosed_of_isOpen hU))
    (fun x hx => ⟨⟨x, hs x hx⟩, Subgroup.mem_sup_left (Subgroup.subset_closure hx), rfl⟩)
    (fun x hx => h1 ⟨x, D.Kω_le_K (D.N_le_Kω hx)⟩ (h.N _ hx))
    (fun w hw x hx => h1 ⟨x, hx.2⟩ (h.unr _ ⟨w, hw, hx.1⟩)) g.2
  obtain rfl : g' = g := Subtype.ext e
  obtain ⟨x, hx, y, hy, rfl⟩ := Subgroup.mem_sup_of_normal_right.1 hg
  have : W x = W (x * y) := by rw [map_mul, MonoidHom.mem_ker.1 hy, mul_one]
  exact ⟨x, hx, fun i k => Ideal.Quotient.eq.1 (congrFun₂ this i k)⟩

theorem descend [IsLocalRing A] [IsNoetherianRing A] [IsAdicComplete (maximalIdeal A) A] [Algebra A C]
    [IsAdicComplete 𝔫 C] (h : IsLift D 𝔫 V) (hinj : Function.Injective (algebraMap A C))
    (hI : maximalIdeal A ≤ (𝔫.comap (algebraMap A C)).radical) :
    ∃ (E : LocalExt A) (j : E.A →ₐ[A] C) (W : MatRep D.GK (ZMod p) E.A), IsLift D (maximalIdeal E.A) W ∧
      W.map j.toRingHom = V ∧ ∀ a ∈ maximalIdeal E.A, j a ∈ 𝔫.radical := by
  obtain ⟨s, hs, hgen⟩ := h.exists_generators
  obtain ⟨E, j, W, hj, hW, hr, hc⟩ := exists_descent 𝔫 hinj hI V
    (fun g i k => ⟨D.PermutationModuleBar A g i k, by rw [map_permutationModuleBar]; exact h.lift g i k⟩) hs hgen
  have e : MatRep.map W j.toRingHom = V := MonoidHom.ext fun g => Matrix.ext (hW g)
  have h1 (g) (hg : V g = 1) : W g = 1 := Matrix.ext fun i k => hj (by simp [hW, hg, Matrix.one_apply])
  refine ⟨E, j, W, ⟨fun n => ?_, fun g hg => h1 g (h.N g hg), fun g hg => h1 g (h.unr g hg), fun g i k => ?_⟩, e,
    fun a ha => (Ideal.comap_radical _ _).ge (hr ha)⟩
  · obtain ⟨m, hm⟩ := hc n
    refine (h.cont m).mono fun g hg i k => hm ?_
    rw [Ideal.mem_comap, ← map_sub_one, e]; exact hg i k
  · have := hinj.nontrivial
    have hn : 𝔫 ≠ ⊤ := fun ht => one_ne_zero (eq_zero_of_mem_pow 𝔫 (b := 1) fun n => by simp [ht, Ideal.top_pow])
    refine le_maximalIdeal (Ideal.comap_ne_top j.toRingHom hn) ?_
    rw [Ideal.mem_comap, map_sub, map_permutationModuleBar]
    simpa [hW] using h.lift g i k

end IsLift

end ArtinSoluble.R.Main
