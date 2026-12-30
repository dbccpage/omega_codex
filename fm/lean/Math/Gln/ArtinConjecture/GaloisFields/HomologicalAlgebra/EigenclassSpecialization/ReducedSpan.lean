import Mathlib.RingTheory.Valuation.ValuationSubring
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
set_option autoImplicit false
noncomputable section
namespace ArtinGaloisProofs.CommutingStableLattice

variable {K : Type} [Field K] (V : ValuationSubring K) {L : Type} [Field L] (ρ : V →+* L) {n : ℕ}

def vectorCoeToField (w : Fin n → V) : Fin n → K := fun i => (w i : K)

def vectorReduction (w : Fin n → V) : Fin n → L := fun i => ρ (w i)

def RedSpan (S : Submodule K (Fin n → K)) : Submodule L (Fin n → L) :=
  Submodule.span L (vectorReduction V ρ '' {w | vectorCoeToField V w ∈ S})

theorem exists_scale {ι : Type} (s : Finset ι) (g : ι → K) (h : ∃ i ∈ s, g i ≠ 0) :
    ∃ i0 ∈ s, g i0 ≠ 0 ∧ ∀ i ∈ s, g i / g i0 ∈ V := by
  obtain ⟨i1, hi1, hg1⟩ := h
  obtain ⟨i0, hi0, hmax⟩ := s.exists_max_image (fun i => V.valuation (g i)) ⟨i1, hi1⟩
  have h1 : V.valuation (g i1) ≠ 0 := by rwa [Ne, Valuation.zero_iff]
  have h0 : V.valuation (g i0) ≠ 0 := fun h => h1 (le_antisymm (h ▸ hmax i1 hi1) zero_le)
  have hg0 : g i0 ≠ 0 := fun h => h0 (by rw [h, map_zero])
  refine ⟨i0, hi0, hg0, fun i hi => ?_⟩
  rw [← V.valuation_le_one_iff, map_div₀]
  exact div_le_one_of_le₀ (hmax i hi) zero_le

theorem finrank_redSpan_le (S : Submodule K (Fin n → K)) :
    Module.finrank L (RedSpan V ρ S) ≤ Module.finrank K S := by
  classical
  obtain ⟨b, hbsub, hbspan, hbli⟩ := exists_linearIndependent L (vectorReduction V ρ '' {w | vectorCoeToField V w ∈ S})
  have hpre : ∀ z : b, ∃ w : Fin n → V, vectorCoeToField V w ∈ S ∧ vectorReduction V ρ w = z := fun z => hbsub z.2
  choose w hwS hwz using hpre
  let f : b → S := fun z => ⟨vectorCoeToField V (w z), hwS z⟩
  have hf : LinearIndependent K f := by
    rw [linearIndependent_iff']
    intro s g hsum
    by_contra hne
    push Not at hne
    obtain ⟨i0, hi0, hg0, hV⟩ := exists_scale V s g hne
    let h' : b → V := fun i => if hi : i ∈ s then ⟨g i / g i0, hV i hi⟩ else 0
    have hK : ∀ j, ∑ i ∈ s, (g i / g i0) * (w i j : K) = 0 := by
      intro j
      have := congrArg (fun x : S => (x : Fin n → K) j) hsum
      simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        Submodule.coe_zero, Pi.zero_apply, f, vectorCoeToField] at this
      simp_rw [div_eq_mul_inv, mul_right_comm _ (g i0)⁻¹, ← Finset.sum_mul, this, zero_mul]
    have hVs : ∀ j, ∑ i ∈ s, h' i * w i j = 0 := by
      intro j
      apply Subtype.ext
      rw [show ((0 : V) : K) = 0 from rfl, ← hK j]
      push_cast
      refine Finset.sum_congr rfl fun i hi => ?_
      have : ((h' i : V) : K) = g i / g i0 := by simp only [h', dif_pos hi]
      rw [this]
    have hL : ∑ i ∈ s, ρ (h' i) • (i : Fin n → L) = 0 := by
      funext j
      have := congrArg ρ (hVs j)
      rw [map_sum, map_zero] at this
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      rw [← this]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_mul, ← hwz i]
      rfl
    have h0 := linearIndependent_iff'.mp hbli s (fun i => ρ (h' i)) hL i0 hi0
    simp only [h', hi0, dif_pos, div_self hg0] at h0
    have : (⟨1, V.one_mem⟩ : V) = 1 := rfl
    rw [this, map_one] at h0
    exact one_ne_zero h0
  have hfin : b.Finite := hbli.setFinite
  let _ : Fintype b := hfin.fintype
  unfold RedSpan
  rw [← hbspan, finrank_span_set_eq_card hbli, Set.toFinset_card]
  exact hf.fintype_card_le_finrank


theorem le_finrank_redSpan (S : Submodule K (Fin n → K)) :
    Module.finrank K S ≤ Module.finrank L (RedSpan V ρ S) := by
  classical
  induction hd : Module.finrank K S using Nat.strong_induction_on generalizing S with
  | _ d ih =>
  rcases Nat.eq_zero_or_pos d with h0 | hpos
  · rw [h0]; exact Nat.zero_le _
  have hne : S ≠ ⊥ := by
    intro h; rw [h, finrank_bot] at hd; omega
  obtain ⟨s, hsS, hs0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  have hex : ∃ i ∈ (Finset.univ : Finset (Fin n)), s i ≠ 0 := by
    by_contra h
    push Not at h
    exact hs0 (funext fun i => h i (Finset.mem_univ i))
  obtain ⟨i0, -, hsi0, hV⟩ := exists_scale V Finset.univ s hex
  let u : Fin n → V := fun i => ⟨s i / s i0, hV i (Finset.mem_univ i)⟩
  have hlu : vectorCoeToField V u = (s i0)⁻¹ • s := by
    funext i; simp [vectorCoeToField, u, div_eq_inv_mul]
  have huS : vectorCoeToField V u ∈ S := by rw [hlu]; exact S.smul_mem _ hsS
  have hu0 : u i0 = 1 := Subtype.ext (by simp [u, div_self hsi0])
  let S' := S ⊓ LinearMap.ker (LinearMap.proj i0 : (Fin n → K) →ₗ[K] K)
  have hS'le : S' ≤ S := inf_le_left
  have huS' : vectorCoeToField V u ∉ S' := by
    intro h
    have h2 := LinearMap.mem_ker.mp (Submodule.mem_inf.mp h).2
    rw [LinearMap.proj_apply] at h2
    have : ((u i0 : V) : K) = 0 := h2
    rw [hu0] at this
    exact one_ne_zero this
  have hlt : S' < S := lt_of_le_of_ne hS'le fun h => huS' (h ▸ huS)
  have hup : S ≤ S' ⊔ Submodule.span K {vectorCoeToField V u} := by
    intro z hz
    have e : z = (z - z i0 • vectorCoeToField V u) + z i0 • vectorCoeToField V u := by abel
    rw [e]
    refine Submodule.add_mem_sup (Submodule.mem_inf.mpr ⟨S.sub_mem hz (S.smul_mem _ huS), ?_⟩)
      (Submodule.smul_mem _ _ (Submodule.subset_span rfl))
    rw [LinearMap.mem_ker, LinearMap.proj_apply]
    have : vectorCoeToField V u i0 = 1 := by simp [vectorCoeToField, hu0]
    simp [this]
  have h1 : d ≤ Module.finrank K S' + 1 := by
    rw [← hd]
    calc Module.finrank K S ≤ Module.finrank K (S' ⊔ Submodule.span K {vectorCoeToField V u} : Submodule K _) :=
          Submodule.finrank_mono hup
      _ ≤ Module.finrank K S' + Module.finrank K (Submodule.span K {vectorCoeToField V u}) :=
          Submodule.finrank_add_le_finrank_add_finrank _ _
      _ ≤ Module.finrank K S' + 1 := by
          gcongr
          exact (finrank_span_le_card ({vectorCoeToField V u} : Set (Fin n → K))).trans (by simp)
  have h2 : Module.finrank K S' < d := hd ▸ Submodule.finrank_lt_finrank_of_lt hlt
  have h3 := ih _ h2 S' rfl
  have hRle : RedSpan V ρ S' ≤ RedSpan V ρ S :=
    Submodule.span_mono (Set.image_mono fun w hw => hS'le hw)
  have hRker : RedSpan V ρ S' ≤ LinearMap.ker (LinearMap.proj i0 : (Fin n → L) →ₗ[L] L) := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨w, hw, rfl⟩
    have h := LinearMap.mem_ker.mp (Submodule.mem_inf.mp hw).2
    rw [LinearMap.proj_apply] at h
    have hw0 : w i0 = 0 := Subtype.ext h
    rw [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.proj_apply]
    simp [vectorReduction, hw0]
  have hmem : vectorReduction V ρ u ∈ RedSpan V ρ S := Submodule.subset_span ⟨u, huS, rfl⟩
  have hnmem : vectorReduction V ρ u ∉ RedSpan V ρ S' := by
    intro h
    have := LinearMap.mem_ker.mp (hRker h)
    rw [LinearMap.proj_apply] at this
    simp [vectorReduction, hu0] at this
  have hlt2 : RedSpan V ρ S' < RedSpan V ρ S := lt_of_le_of_ne hRle fun h => hnmem (h ▸ hmem)
  have h4 := Submodule.finrank_lt_finrank_of_lt hlt2
  omega

end ArtinGaloisProofs.CommutingStableLattice
