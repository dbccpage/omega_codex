import Gln.ArtinConjecture.AllFieldsProofs.PatchedComplexes.ArithmeticHomologyFiniteness.CompactInduction.Defs
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.ChainsExact
import Gln.ArtinConjecture.AllFieldsProofs.PatchedComplexes.ArithmeticHomologyFiniteness.DimensionShifting.ShapiroMap
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Classical
open CategoryTheory Limits
namespace ArtinAllFieldsProofs.NeatLevelResolution
open ArtinAllFields.EF.Sh ArtinAllFields.Cx ArtinAllFields.Ch

open Topology

variable {p N : ℕ} [Fact p.Prime] {K R : Type} [Field K] [NumberField K] [CommRing R] {S : Set (Pl K)} {J J' : Subgroup (GA K N)}

def kS (J : Subgroup (GA K N)) (g : GA K N) : J :=
  ⟨g⁻¹ * (QuotientGroup.mk g : GA K N ⧸ J).out, QuotientGroup.eq.1 (QuotientGroup.out_eq' _).symm⟩

theorem kS_mul_eq_inv_mul (g : GA K N) (j : J) : kS J (g * j) = j⁻¹ * kS J g := by
  apply Subtype.ext
  simp only [kS, Subgroup.coe_mul, Subgroup.coe_inv, QuotientGroup.mk_mul_of_mem g j.2, mul_inv_rev, mul_assoc]

def cS (J J' : Subgroup (GA K N)) (g : GA K N) : J ⧸ J'.subgroupOf J := (kS J g : J ⧸ J'.subgroupOf J)

theorem cS_mul (g : GA K N) (j : J) : cS J J' (g * j) = j⁻¹ • cS J J' g := by
  rw [cS, cS, kS_mul_eq_inv_mul, smul_mk']

theorem cS_fix (nor : (J'.subgroupOf J).Normal) (g : GA K N) (j : J) (hj : (j : GA K N) ∈ J') : cS J J' (g * j) = cS J J' g := by
  rw [cS_mul, cS, smul_mk', QuotientGroup.eq]
  have := nor.conj_mem _ (Subgroup.mem_subgroupOf.2 hj) (kS J g)⁻¹
  simpa [mul_assoc] using this

theorem support_compact {W : Rep.{0} R J} {F : GA K N → W} (m : F ∈ coef S (cong p K N) (typedJ S J W)) :
    ∃ C : Set (GA K N), IsCompact C ∧ ∀ a, F a ≠ 0 → part S a ∈ C := by
  obtain ⟨T, hT⟩ := Lc.coef_finite m (isLv_congruence_group (p := p) (K := K) (N := N)).isOpen
  choose C hC z using fun x => (m.1 x).2
  refine ⟨⋃ t ∈ T, C (part Sᶜ t), T.isCompact_biUnion fun t _ => hC _, fun a ha => ?_⟩
  obtain ⟨t, ht, hu⟩ := hT a ha
  refine Set.mem_biUnion ht (by_contra fun n => ha ?_)
  have z' : F (part Sᶜ t * part S a) = 0 := z (part Sᶜ t) a n
  have e : a = part Sᶜ t * part S a * part Sᶜ (t⁻¹ * part Sᶜ a) :=
    Lc.ga_ext fun v => by by_cases hv : v ∈ S <;> simp [hv]
  rw [e, m.2.1 _ hu]
  exact z'

theorem conj_uniform (hJ' : IsCompactOpenSubgroupAt S J') {C : Set (GA K N)} (hC : IsCompact C) :
    ∀ᶠ x in 𝓝 (1 : GA K N), ∀ c ∈ C, part S (c⁻¹ * x * c) ∈ J' := by
  refine hC.eventually_forall_of_forall_eventually fun c _ => ?_
  have hc : Continuous fun z : GA K N × GA K N => z.2⁻¹ * z.1 * z.2 := by fun_prop
  exact (hc.tendsto (1, c)).eventually (hJ'.isOpen.mem_nhds (by simp))

theorem coef_pointwise' {W W' : Type} [AddCommGroup W] [Module R W] [AddCommGroup W'] [Module R W']
    {π : Submodule R (GA K N → W)} {π' : Submodule R (GA K N → W')} {U : Subgroup (GA K N)} {f : GA K N → W}
    (h : f ∈ coef S U π) (φ : GA K N → W → W') (zero : ∀ a, φ a 0 = 0)
    (right : ∀ u ∈ U, ∀ a, φ (a * part Sᶜ u) = φ a) (left : ∀ᶠ x in 𝓝 1, ∀ a, f a ≠ 0 → φ (x * a) = φ a)
    (mem : ∀ x, ∀ g ∈ π, (fun a => φ (x * part S a) (g a)) ∈ π') : (fun a => φ a (f a)) ∈ coef S U π' := by
  obtain ⟨h1, h2, h3, C, c, h4⟩ := h
  refine ⟨fun x => mem x _ (h1 x), fun u m a => by simp only [right u m, h2 u m], (left.and h3).mono fun x e a => ?_,
    C, c, fun a k => by simp only [h4 a k, zero]⟩
  by_cases hf : f a = 0
  · simp only [e.2 a, hf, zero]
  · simp only [e.1 a hf, e.2 a]

variable [Fintype (J ⧸ J'.subgroupOf J)]

theorem lift_sig (hJ : IsCompactOpenSubgroupAt S J) (hJ' : IsCompactOpenSubgroupAt S J') (le : J' ≤ J) (nor : (J'.subgroupOf J).Normal) {W : Rep.{0} R J}
    {F : GA K N → W} (m : F ∈ coef S (cong p K N) (typedJ S J W)) :
    ∃ G ∈ coef S (cong p K N) (typedJ S J (inducedModule₃ (J'.subgroupOf J) W)), (fun a => sig (J'.subgroupOf J) W (G a)) = F := by
  obtain ⟨C, hC, hsupp⟩ := support_compact m
  refine ⟨fun a => (Pi.single (cS J J' (part S a)) (F a) : J ⧸ J'.subgroupOf J → W), ?_, funext fun a => sig_single _ _ _ _⟩
  refine coef_pointwise' m (fun a (w : W) => (Pi.single (cS J J' (part S a)) w : J ⧸ J'.subgroupOf J → W)) (fun a => Pi.single_zero _)
    (fun u hu a => by rw [map_mul, part_off, mul_one]) ?_ ?_
  · refine (conj_uniform hJ' hC).mono fun x hx a ha => ?_
    have hy := hx _ (hsupp a ha)
    rw [show part S ((part S a)⁻¹ * x * part S a) = (part S a)⁻¹ * part S x * part S a by
      simp only [map_mul, map_inv, part_part, Set.inter_self]] at hy
    have e : part S (x * a) = part S a * (((⟨_, le hy⟩ : J)) : GA K N) := by
      rw [map_mul]; simp only; group
    have : cS J J' (part S (x * a)) = cS J J' (part S a) := by rw [e]; exact cS_fix nor _ _ hy
    funext w
    rw [this]
  · rintro x g ⟨hg, C', hC', z⟩
    refine ⟨fun a j => ?_, C', hC', fun a h => by simp only [z a h, Pi.single_zero]⟩
    have ej : part S (x * part S (a * (j : GA K N))) = part S (x * part S a) * (j : GA K N) := by
      simp only [map_mul, part_part, Set.inter_self, hJ.at_ _ j.2, mul_assoc]
    dsimp only
    rw [ej, cS_mul, hg a j]
    funext q
    change _ = W.ρ j⁻¹ ((Pi.single (cS J J' (part S (x * part S a))) (g a) : J ⧸ J'.subgroupOf J → W) (j⁻¹⁻¹ • q))
    rw [inv_inv]
    by_cases hq : q = j⁻¹ • cS J J' (part S (x * part S a))
    · subst hq
      simp
    · have : j • q ≠ cS J J' (part S (x * part S a)) := fun h => hq (by rw [← h, inv_smul_smul])
      rw [Pi.single_apply, Pi.single_apply, if_neg hq, if_neg this, map_zero]

end ArtinAllFieldsProofs.NeatLevelResolution
