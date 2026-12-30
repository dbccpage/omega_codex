import Gln.ArtinConjecture.AllFieldsProofs.PatchedComplexes.ArithmeticHomologyFiniteness.Parabolic.Defs
import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.Local
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Classical
open CategoryTheory Limits Topology

namespace ArtinAllFieldsProofs.NeatLevelResolution.ParabolicShapiro
open ArtinAllFields.EF.Sh ArtinAllFields.Cx ArtinAllFields.Ch ArtinAllFields.Cx.Lc

variable {p N : ℕ} {K : Type} [Field K] [NumberField K]

def LevelMulCongruenceOff (p : ℕ) (S : Set (Pl K)) (J : Subgroup (GA K N)) : Subgroup (GA K N) :=
  J.comap (part S) ⊓ (cong p K N).comap (part Sᶜ)

theorem mem_levelGroup_iff₂ {S : Set (Pl K)} {J : Subgroup (GA K N)} {l : GA K N} :
    l ∈ LevelMulCongruenceOff p S J ↔ part S l ∈ J ∧ part Sᶜ l ∈ cong p K N := Iff.rfl

theorem pSS (S : Set (Pl K)) (x : GA K N) : part S (part S x) = part S x := by rw [part_part, Set.inter_self]
theorem pSSc (S : Set (Pl K)) (x : GA K N) : part S (part Sᶜ x) = 1 := by rw [part_part, Set.inter_compl_self, part_empty]
theorem pScS (S : Set (Pl K)) (x : GA K N) : part Sᶜ (part S x) = 1 := by rw [part_part, Set.compl_inter_self, part_empty]

theorem part_compl_mem_map_iff {S : Set (Pl K)} (x : GA K N) :
    part Sᶜ x ∈ (cong p K N).map (part Sᶜ) ↔ part Sᶜ x ∈ cong p K N := by
  constructor
  · rintro ⟨u, hu, e⟩; rw [← e]; exact part_mem_cong _ hu
  · intro hx; exact ⟨_, hx, pSS Sᶜ x⟩

theorem conjEmb_apply (X : Side p K) (H : Subgroup (GeneralLinearOver K N)) (g : GA K N) (γ : H) :
    conjEmb X H g γ = g⁻¹ * X.emb γ * g := by simp [conjEmb]

theorem mem_lvl (X : Side p K) {S : Set (Pl K)} {J : Subgroup (GA K N)} {H : Subgroup (GeneralLinearOver K N)} {g : GA K N} {γ : H} :
    γ ∈ lvl X S J H g ↔ g⁻¹ * X.emb γ * g ∈ LevelMulCongruenceOff p S J := by
  simp only [lvl, Subgroup.mem_inf, Subgroup.mem_comap, MonoidHom.coe_comp, Function.comp_apply, conjEmb_apply, mem_levelGroup_iff₂,
    part_compl_mem_map_iff]

theorem part_compl_mem_Lg_of_mem_cong {S : Set (Pl K)} {J : Subgroup (GA K N)} {u : GA K N} (hu : u ∈ cong p K N) : part Sᶜ u ∈ LevelMulCongruenceOff p S J :=
  mem_levelGroup_iff₂.2 ⟨by rw [pSSc]; exact one_mem _, by rw [pSS]; exact part_mem_cong _ hu⟩

theorem mem_levelGroup_of_mem {S : Set (Pl K)} {J : Subgroup (GA K N)} (hJ : ∀ j ∈ J, part S j = j) {j : GA K N} (hj : j ∈ J) :
    j ∈ LevelMulCongruenceOff p S J :=
  mem_levelGroup_iff₂.2 ⟨by rw [hJ j hj]; exact hj, by rw [← hJ j hj, pScS]; exact one_mem _⟩

variable {R : Type} [CommRing R] {S : Set (Pl K)} {J : Subgroup (GA K N)} {W : Rep.{0} R J}

theorem equiv_mem {f : GA K N → W} (hf : f ∈ coef S (cong p K N) (typedJ S J W)) (a l : GA K N) (hl : l ∈ LevelMulCongruenceOff p S J) :
    f (a * l) = W.ρ ⟨part S l, hl.1⟩⁻¹ (f a) := by
  obtain ⟨h1, h2, -, -⟩ := hf
  have e1 : f (a * l) = f (a * part S l) := by
    have := h2 (part Sᶜ l) hl.2 (a * part S l)
    rw [pSS, mul_assoc, part_mul_compl] at this
    exact this
  rw [e1]
  have := (h1 (a * (part S a)⁻¹)).1 a ⟨part S l, hl.1⟩
  simpa only [map_mul, pSS, mul_assoc, inv_mul_cancel, mul_one, inv_mul_cancel_left] using this

theorem isOpen_levelGroup [NeZero p] (hJ : IsOpen (part S ⁻¹' (J : Set (GA K N)))) : IsOpen (LevelMulCongruenceOff p S J : Set (GA K N)) :=
  hJ.inter ((isOpen_cong (p := p) (K := K) (N := N)).preimage (continuous_part Sᶜ))

theorem eventually_mem_levelGroup_iff [NeZero p] (hJ : IsOpen (part S ⁻¹' (J : Set (GA K N)))) (g : GA K N) :
    ∀ᶠ x in 𝓝 (1 : GA K N), ∀ a, g⁻¹ * (x * a) ∈ LevelMulCongruenceOff p S J ↔ g⁻¹ * a ∈ LevelMulCongruenceOff p S J := by
  filter_upwards [(IsTopologicalGroup.continuous_conj g⁻¹).tendsto' 1 1 (by simp) ((isOpen_levelGroup (p := p) hJ).mem_nhds (one_mem _))] with t h a
  have h' : g⁻¹ * t * g ∈ LevelMulCongruenceOff p S J := by simpa using h
  have e : g⁻¹ * (t * a) = (g⁻¹ * t * g) * (g⁻¹ * a) := by group
  rw [e]; exact mul_mem_cancel_left h'

variable (p S J) in
def cut (g : GA K N) (f : GA K N → W) : GA K N → W := fun a => if g⁻¹ * a ∈ LevelMulCongruenceOff p S J then f a else 0

theorem cut_mem [NeZero p] (h : IsCompactOpenSubgroupAt S J) {f : GA K N → W} (hf : f ∈ coef S (cong p K N) (typedJ S J W)) (g : GA K N) :
    cut p S J g f ∈ coef S (cong p K N) (typedJ S J W) := by
  show (fun a => (fun a w => if g⁻¹ * a ∈ LevelMulCongruenceOff p S J then w else 0) a (f a)) ∈ _
  refine coef_pointwise hf (fun a w => if g⁻¹ * a ∈ LevelMulCongruenceOff p S J then w else 0) (fun a => ite_self 0) (fun u hu a => ?_)
    ((eventually_mem_levelGroup_iff (p := p) h.isOpen g).mono fun x e a => by simp only [e]) (fun x φ hφ => ?_)
  · have e : g⁻¹ * (a * part Sᶜ u) = g⁻¹ * a * part Sᶜ u := by group
    simp only [e, mul_mem_cancel_right (part_compl_mem_Lg_of_mem_cong (S := S) (J := J) hu)]
  · refine ⟨fun b j => ?_, hφ.2.imp fun C hC => ⟨hC.1, fun b hb => by simp [hC.2 b hb]⟩⟩
    have e : g⁻¹ * (x * part S (b * (j : GA K N))) = g⁻¹ * (x * part S b) * (j : GA K N) := by
      rw [map_mul, h.at_ j j.2]; group
    simp only [e, mul_mem_cancel_right (mem_levelGroup_of_mem h.at_ j.2)]
    split_ifs
    · exact hφ.1 b j
    · simp

theorem finite_cosets [NeZero p] (h : IsCompactOpenSubgroupAt S J) {f : GA K N → W} (hf : f ∈ coef S (cong p K N) (typedJ S J W)) :
    ∃ F : Finset (GA K N ⧸ LevelMulCongruenceOff p S J), ∀ a, f a ≠ 0 → (a : GA K N ⧸ LevelMulCongruenceOff p S J) ∈ F := by
  obtain ⟨T, hT⟩ := coef_finite hf (isOpen_cong (p := p) (N := N))
  have hC : ∀ t : GA K N, ∃ D : Finset (GA K N), ∀ b, f (part Sᶜ t * part S b) ≠ 0 →
      ∃ c ∈ D, part S (c⁻¹ * part S b) ∈ J := by
    intro t
    obtain ⟨-, C, cC, zC⟩ := hf.1 (part Sᶜ t)
    obtain ⟨D, hD⟩ := cC.elim_finite_subcover (fun c : GA K N => (fun y => c⁻¹ * y) ⁻¹' (part S ⁻¹' (J : Set (GA K N))))
      (fun c => h.isOpen.preimage (continuous_const_mul c⁻¹)) (fun y _ => Set.mem_iUnion.2 ⟨y, by simp [one_mem]⟩)
    refine ⟨D, fun b hb => ?_⟩
    have : part S b ∈ C := by by_contra k; exact hb (zC b k)
    simpa using hD this
  choose D hD using hC
  refine ⟨T.biUnion fun t => (D t).image fun c => ((part Sᶜ t * part S c : GA K N) : GA K N ⧸ LevelMulCongruenceOff p S J), fun a ha => ?_⟩
  obtain ⟨t, ht, hu⟩ := hT a ha
  have cm := (part_commute Sᶜ S disjoint_compl_left t a).eq
  have a_eq : a = part Sᶜ t * part S a * part Sᶜ (t⁻¹ * part Sᶜ a) := by
    rw [map_mul, map_inv, pSS, cm, mul_assoc, mul_inv_cancel_left, part_mul_compl]
  have e : f a = f (part Sᶜ t * part S a) := by
    conv_lhs => rw [a_eq]
    exact hf.2.1 _ hu _
  obtain ⟨c, hc, hcJ⟩ := hD t a (e ▸ ha)
  refine Finset.mem_biUnion.2 ⟨t, ht, Finset.mem_image.2 ⟨c, hc, QuotientGroup.eq.2 ?_⟩⟩
  rw [a_eq]
  refine ⟨?_, ?_⟩
  · simpa [map_mul, map_inv, pSS, pSSc, pScS, mul_assoc] using hcJ
  · simpa [map_mul, map_inv, pSS, pSSc, pScS, mul_assoc] using part_mem_cong Sᶜ hu

end ArtinAllFieldsProofs.NeatLevelResolution.ParabolicShapiro
