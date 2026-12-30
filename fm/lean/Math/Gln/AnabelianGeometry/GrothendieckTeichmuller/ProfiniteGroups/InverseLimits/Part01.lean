import Gln.AnabelianGeometry.GrothendieckTeichmuller.ProfiniteGroups.InverseLimits.Basic
import Gln.AnabelianGeometry.GrothendieckTeichmuller.Statements.GrothendieckTeichmuller.Properties
import Gln.AnabelianGeometry.GrothendieckTeichmuller.FundamentalGroups.GrothendieckTeichmuller.Lemmas
noncomputable section
namespace PadicSections.GrothendieckTeichmullerTheory

section
variable {K : Type} [Field K] (ι σ : K →+* ℂ) (B : Fam)

open Classical in
def GaugeAtPoint (γ : GaugeType K) (I : Type) (x : M I) : G (M I) :=
  if h : Finite I ∧ ∃ a : I ↪ K, pt ι a = x then γ I (Classical.choose h.2) else 1

theorem gaugeAtPoint_pt {γ : GaugeType K} (hγ : IsCompatibleGauge ι σ B γ) (I : Type) [Finite I] (a : I ↪ K) :
    GaugeAtPoint ι γ I (pt ι a) = γ I a := by
  have h : Finite I ∧ ∃ a' : I ↪ K, pt ι a' = pt ι a := ⟨inferInstance, a, rfl⟩
  rw [GaugeAtPoint, dif_pos h]
  exact hγ.aff I _ _ (Classical.choose_spec h.2)

def StructureOfGauge (γ : GaugeType K) : Fam := fun I => gauge (B I) (GaugeAtPoint ι γ I)

theorem Gv_structureOfGauge {γ : GaugeType K} (hγ : IsCompatibleGauge ι σ B γ) : IsGaugeBetween ι B (StructureOfGauge ι B γ) γ := by
  intro I _ a b p hp
  rw [StructureOfGauge, gauge_P _ _ hp, gaugeAtPoint_pt ι σ B hγ, gaugeAtPoint_pt ι σ B hγ]
  rfl

theorem bijOn_conj_profinitePaths {X : Type} [TopologicalSpace X] {x y x' y' : X} {c d : G X}
    (hc : c ∈ P x x') (hd : d ∈ P y y') :
    Set.BijOn (fun q => d * q * c⁻¹) (P x y) (P x' y') := by
  refine Set.InvOn.bijOn (f' := fun q => d⁻¹ * q * c)
    ⟨fun q _ => by simp [mul_assoc], fun q _ => by simp [mul_assoc]⟩ ?_ ?_
  · intro q hq; exact P.mul (P.mul hd hq) (P.inv hc)
  · intro q hq; exact P.mul (P.mul (P.inv hd) hq) hc

theorem pre_structureOfGauge {m : ProfiniteInt₃} (hB : Sys m B) (hpu : GaugePushforward) {γ : GaugeType K} (hγ : IsCompatibleGauge ι σ B γ) :
    Pre ι σ (StructureOfGauge ι B γ) B where
  bij I _ a b := by
    have h := (bijOn_conj_profinitePaths (hγ.mem I a) (hγ.mem I b)).comp (hB.bij I (pt ι a) (pt ι b))
    exact h.congr fun p hp => (Gv_structureOfGauge ι σ B hγ I a b p hp).symm
  cl I _ a := ⟨γ I a, hγ.mem I a, fun g hg => Gv_structureOfGauge ι σ B hγ I a a g (mem_Pi.1 hg)⟩
  forgetAux I J _ j a b p hp := by
    have : Finite J := Finite.of_injective j j.injective
    have hp' : profinitePathMap (fg j) p ∈ P (pt ι (j.trans a)) (pt ι (j.trans b)) := by
      rw [← fg_pt, ← fg_pt]; exact P.map (fg j) hp
    have hc' : γ J (j.trans a) ∈ P (fg j (pt ι a)) (fg j (pt σ a)) := by
      rw [fg_pt, fg_pt]; exact hγ.mem J (j.trans a)
    have hd' : γ J (j.trans b) ∈ P (fg j (pt ι b)) (fg j (pt σ b)) := by
      rw [fg_pt, fg_pt]; exact hγ.mem J (j.trans b)
    rw [Gv_structureOfGauge ι σ B hγ I a b p hp, Gv_structureOfGauge ι σ B hγ J (j.trans a) (j.trans b) _ hp']
    exact (hpu m B hB I J j (pt ι a) (pt σ a) (pt ι b) (pt σ b)).2.1 _ (hγ.mem I a) _ (hγ.mem I b)
      _ hc' _ hd' (hγ.gaugeLiesOverRestrict I J j a) (hγ.gaugeLiesOverRestrict I J j b) p hp

open Classical in
def GaugeOfStructure {E : Fam} (hE : Pre ι σ E B) : GaugeType K := fun I a =>
  if h : Finite I then (haveI := h; Classical.choose (hE.cl I a)) else 1

theorem gaugeOfStructure_spec {E : Fam} (hE : Pre ι σ E B) (I : Type) [Finite I] (a : I ↪ K) :
    GaugeOfStructure ι σ B hE I a ∈ P (pt ι a) (pt σ a) ∧
      ∀ g ∈ ProfiniteFundamentalGroup (pt ι a), E I g = GaugeOfStructure ι σ B hE I a * B I g * (GaugeOfStructure ι σ B hE I a)⁻¹ := by
  have h : GaugeOfStructure ι σ B hE I a = Classical.choose (hE.cl I a) := by
    rw [GaugeOfStructure, dif_pos ‹Finite I›]
  rw [h]; exact Classical.choose_spec (hE.cl I a)

theorem commute_conj_of_conj_eq {H : Type} [Group H] (X Q R ca cb : H)
    (h : X * (ca * R * ca⁻¹) * X⁻¹ = cb * (Q * R * Q⁻¹) * cb⁻¹) :
    Commute ((cb * Q * ca⁻¹)⁻¹ * X) (ca * R * ca⁻¹) := by
  have h' : X * (ca * R * ca⁻¹) = cb * (Q * R * Q⁻¹) * cb⁻¹ * X := by
    rw [← h]; group
  show (cb * Q * ca⁻¹)⁻¹ * X * (ca * R * ca⁻¹) = (ca * R * ca⁻¹) * ((cb * Q * ca⁻¹)⁻¹ * X)
  rw [mul_assoc _ X, h']; group

theorem eq_conj_on_paths_of_eq_conj_on_loops (hcf : InverseLimitAuxStatement) {m : ProfiniteInt₃} (hB : Sys m B) {E : Fam} (hE : Pre ι σ E B)
    (I : Type) [Finite I] (a b : I ↪ K) (ca cb : G (M I))
    (hca : ca ∈ P (pt ι a) (pt σ a)) (hEa : ∀ g ∈ ProfiniteFundamentalGroup (pt ι a), E I g = ca * B I g * ca⁻¹)
    (hcb : cb ∈ P (pt ι b) (pt σ b)) (hEb : ∀ g ∈ ProfiniteFundamentalGroup (pt ι b), E I g = cb * B I g * cb⁻¹)
    (p : G (M I)) (hp : p ∈ P (pt ι a) (pt ι b)) : E I p = cb * B I p * ca⁻¹ := by
  have hX : E I p ∈ P (pt σ a) (pt σ b) := (hE.bij I a b).mapsTo hp
  have hY : cb * B I p * ca⁻¹ ∈ P (pt σ a) (pt σ b) :=
    P.mul (P.mul hcb ((hB.bij I _ _).mapsTo hp)) (P.inv hca)
  have hz : (cb * B I p * ca⁻¹)⁻¹ * E I p ∈ ProfiniteFundamentalGroup (pt σ a) := mem_Pi.2 (P.mul (P.inv hY) hX)
  refine (inv_mul_eq_one.1 (hcf I (pt σ a) _ hz fun w hw => ?_)).symm
  obtain ⟨g, hg, rfl⟩ := (hE.bij I a a).surjOn (mem_Pi.1 hw)
  have hpg : p * g * p⁻¹ ∈ ProfiniteFundamentalGroup (pt ι b) := mem_Pi.2 (P.mul (P.mul hp hg) (P.inv hp))
  have h1 := hEb _ hpg
  simp only [map_mul, map_inv] at h1
  rw [hEa g (mem_Pi.2 hg)] at h1 ⊢
  exact commute_conj_of_conj_eq _ _ _ _ _ h1

theorem isCompatibleGauge_gaugeOfStructure (hcf : InverseLimitAuxStatement) {m : ProfiniteInt₃} (hB : Sys m B) {E : Fam} (hE : Pre ι σ E B) :
    IsCompatibleGauge ι σ B (GaugeOfStructure ι σ B hE) where
  mem I _ a := (gaugeOfStructure_spec ι σ B hE I a).1
  aff I _ a b hab := by
    have h1 : (1 : G (M I)) ∈ P (pt ι a) (pt ι b) := by rw [← hab]; exact P.one _
    have h := eq_conj_on_paths_of_eq_conj_on_loops ι σ B hcf hB hE I a b _ _ (gaugeOfStructure_spec ι σ B hE I a).1
      (gaugeOfStructure_spec ι σ B hE I a).2 (gaugeOfStructure_spec ι σ B hE I b).1 (gaugeOfStructure_spec ι σ B hE I b).2 1 h1
    rw [map_one, map_one, mul_one] at h
    exact (mul_inv_eq_one.1 h.symm).symm
  gaugeLiesOverRestrict I J _ j a g hg := by
    have : Finite J := Finite.of_injective j j.injective
    have hm : profinitePathMap (fg j) g ∈ ProfiniteFundamentalGroup (pt ι (j.trans a)) := by
      rw [← fg_pt]; exact mem_Pi.2 (P.map (fg j) (mem_Pi.1 hg))
    have h1 := (gaugeOfStructure_spec ι σ B hE I a).2 g hg
    have h2 := (gaugeOfStructure_spec ι σ B hE J (j.trans a)).2 _ hm
    unfold tr
    rw [← h1, hE.forgetAux I J j a a g (mem_Pi.1 hg), h2]

theorem isGaugeBetween_gaugeOfStructure (hcf : InverseLimitAuxStatement) {m : ProfiniteInt₃} (hB : Sys m B) {E : Fam} (hE : Pre ι σ E B) :
    IsGaugeBetween ι B E (GaugeOfStructure ι σ B hE) := fun I _ a b p hp =>
  eq_conj_on_paths_of_eq_conj_on_loops ι σ B hcf hB hE I a b _ _ (gaugeOfStructure_spec ι σ B hE I a).1
    (gaugeOfStructure_spec ι σ B hE I a).2 (gaugeOfStructure_spec ι σ B hE I b).1 (gaugeOfStructure_spec ι σ B hE I b).2 p hp

end

theorem gauge_structure_equiv_of (hcf : InverseLimitAuxStatement) (hpu : GaugePushforward) : StructureGaugeEquivalence := by
  intro m B hB K _ ι σ
  exact ⟨fun γ hγ => ⟨StructureOfGauge ι B γ, pre_structureOfGauge ι σ B hB hpu hγ, Gv_structureOfGauge ι σ B hγ⟩,
    fun E hE => ⟨GaugeOfStructure ι σ B hE, isCompatibleGauge_gaugeOfStructure ι σ B hcf hB hE, isGaugeBetween_gaugeOfStructure ι σ B hcf hB hE⟩⟩

end PadicSections.GrothendieckTeichmullerTheory
