import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.SpectralMeasure.Support
set_option autoImplicit false
open NumberField Filter MeasureTheory Topology
open scoped Classical ENNReal
noncomputable section
namespace ArtinGaloisProofs.HeckeSpectralMeasurePair
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AutomorphicHeckeAnalysis

section sw
variable {k : Type} [Field k] [NumberField k] {r : ℕ} {Sg : Finset (RamanujanSelberg.Pl k)}

instance cpt : CompactSpace (SpectralCarrier Sg r) := isCompact_iff_compactSpace.1 (isCompact_spectralCarrier Sg)

def RestrictedWordProducts (Sg : Finset (RamanujanSelberg.Pl k)) (r : ℕ) : Set C(SpectralCarrier Sg r, ℂ) := {a | ∃ l l' : LocalElementWord k r,
  (∀ p ∈ l ++ l', p.1 ∉ Sg) ∧ ∀ x : SpectralCarrier Sg r, a x = evW l x.1 * star (evW l' x.1)}

theorem evalHeckeWord_append (l l' : LocalElementWord k r) (x : Dat k) : evW (l ++ l') x = evW l x * evW l' x := by
  simp [evW, List.map_append, List.prod_append]

theorem M_one : (1 : C(SpectralCarrier Sg r, ℂ)) ∈ RestrictedWordProducts Sg r := ⟨[], [], by simp, fun x => by simp [evW]⟩

theorem M_mul {a b : C(SpectralCarrier Sg r, ℂ)} (ha : a ∈ RestrictedWordProducts Sg r) (hb : b ∈ RestrictedWordProducts Sg r) : a * b ∈ RestrictedWordProducts Sg r := by
  obtain ⟨l1, l1', h1, e1⟩ := ha
  obtain ⟨l2, l2', h2, e2⟩ := hb
  refine ⟨l1 ++ l2, l1' ++ l2', fun p hp => ?_, fun x => ?_⟩
  · simp only [List.mem_append] at hp
    rcases hp with (hp | hp) | hp | hp
    · exact h1 p (List.mem_append_left _ hp)
    · exact h2 p (List.mem_append_left _ hp)
    · exact h1 p (List.mem_append_right _ hp)
    · exact h2 p (List.mem_append_right _ hp)
  · rw [ContinuousMap.mul_apply, e1, e2, evalHeckeWord_append, evalHeckeWord_append, star_mul']; ring

theorem M_star {a : C(SpectralCarrier Sg r, ℂ)} (ha : a ∈ RestrictedWordProducts Sg r) : star a ∈ RestrictedWordProducts Sg r := by
  obtain ⟨l, l', h, e⟩ := ha
  refine ⟨l', l, fun p hp => h p (by rw [List.mem_append] at hp ⊢; exact hp.symm), fun x => ?_⟩
  rw [ContinuousMap.star_apply, e, star_mul', star_star, mul_comm]

theorem span_mul {x y : C(SpectralCarrier Sg r, ℂ)} (hx : x ∈ Submodule.span ℂ (RestrictedWordProducts Sg r))
    (hy : y ∈ Submodule.span ℂ (RestrictedWordProducts Sg r)) : x * y ∈ Submodule.span ℂ (RestrictedWordProducts Sg r) := by
  have := Submodule.mul_mem_mul hx hy
  rw [Submodule.span_mul_span] at this
  exact Submodule.span_mono (fun z hz => by
    obtain ⟨a, ha, b, hb, rfl⟩ := Set.mem_mul.1 hz
    exact M_mul ha hb) this

theorem span_star {x : C(SpectralCarrier Sg r, ℂ)} (hx : x ∈ Submodule.span ℂ (RestrictedWordProducts Sg r)) :
    star x ∈ Submodule.span ℂ (RestrictedWordProducts Sg r) := by
  induction hx using Submodule.span_induction with
  | mem y hy => exact Submodule.subset_span (M_star hy)
  | zero => simp
  | add a b _ _ ha hb => rw [star_add]; exact add_mem ha hb
  | smul z a _ ha => rw [star_smul]; exact Submodule.smul_mem _ _ ha

def WordProductStarSubalgebra (Sg : Finset (RamanujanSelberg.Pl k)) (r : ℕ) : StarSubalgebra ℂ C(SpectralCarrier Sg r, ℂ) :=
  { (Submodule.span ℂ (RestrictedWordProducts Sg r)).toSubalgebra (Submodule.subset_span M_one) (fun _ _ hx hy => span_mul hx hy) with
    star_mem' := fun hx => span_star hx }

theorem mem_wordProductStarSubalgebra {a : C(SpectralCarrier Sg r, ℂ)} : a ∈ WordProductStarSubalgebra Sg r ↔ a ∈ Submodule.span ℂ (RestrictedWordProducts Sg r) := Iff.rfl

theorem wordProductStarSubalgebra_separatesPoints [NeZero r] : (WordProductStarSubalgebra Sg r).SeparatesPoints := by
  intro x y hxy
  obtain ⟨v, hv, g, hg⟩ := sep x.2 y.2 (fun h => hxy (Subtype.ext h))
  let a : C(SpectralCarrier Sg r, ℂ) := ⟨fun x => evX x.1 v g, (continuousOn_evalDatum_spectralCarrier Sg v g).domRestrict⟩
  have ha : a ∈ RestrictedWordProducts Sg r := by
    refine ⟨[⟨v, g⁻¹⟩], [], fun p hp => ?_, fun x => ?_⟩
    · simp only [List.append_nil, List.mem_singleton] at hp
      rw [hp]; exact hv
    · simp [a, evW]; rfl
  exact ⟨a, ⟨a, Submodule.subset_span ha, rfl⟩, hg⟩

end sw

section stepb
variable {k : Type} [Field k] [NumberField k] {r : ℕ} {Sg : Finset (RamanujanSelberg.Pl k)} {n : ℕ} {c : Fin n → ℂ}
  {ν : Fin n → Measure (Dat k)} {d : Fin n → Dat k → ℂ}

theorem LL_eq_zero_of_continuousOn [NeZero r] (hy : Hyp r Sg ν d)
    (hmom : ∀ l l' : LocalElementWord k r, (∀ p ∈ l ++ l', p.1 ∉ Sg) → ∑ j, c j * ∫ x, evW l x * star (evW l' x) * d j x ∂ν j = 0)
    {φ : Dat k → ℂ} (hφ : ContinuousOn φ (SpectralCarrier Sg r)) : LL c ν d φ = 0 := by
  have rep : ∀ a ∈ Submodule.span ℂ (RestrictedWordProducts Sg r), ∃ G : Dat k → ℂ, ContinuousOn G (SpectralCarrier Sg r) ∧
      (∀ x : SpectralCarrier Sg r, a x = G x) ∧ LL c ν d G = 0 := by
    intro a ha
    induction ha using Submodule.span_induction with
    | mem a ha =>
      obtain ⟨l, l', h, e⟩ := ha
      exact ⟨fun x => evW l x * star (evW l' x), (continuousOn_evalHeckeWord_spectralCarrier Sg l).mul (continuousOn_evalHeckeWord_spectralCarrier Sg l').star, e, hmom l l' h⟩
    | zero => exact ⟨fun _ => 0, continuousOn_const, fun x => rfl, by simp [LL]⟩
    | add a b _ _ ha hb =>
      obtain ⟨G₁, c1, e1, l1⟩ := ha
      obtain ⟨G₂, c2, e2, l2⟩ := hb
      refine ⟨fun x => G₁ x + G₂ x, c1.add c2, fun x => by simp [e1, e2], ?_⟩
      rw [LL_add_of_integrable (int_of_cont hy c1) (int_of_cont hy c2), l1, l2, add_zero]
    | smul z a _ ha =>
      obtain ⟨G, c1, e1, l1⟩ := ha
      refine ⟨fun x => z * G x, continuousOn_const.mul c1, fun x => by simp [e1], ?_⟩
      rw [LL_const_mul, l1, mul_zero]
  set K := ∑ j, ‖c j‖ * (ν j).real Set.univ with hKdef
  have hK : 0 ≤ K := Finset.sum_nonneg fun j _ => mul_nonneg (norm_nonneg _) measureReal_nonneg
  refine norm_le_zero_iff.1 (le_of_forall_pos_le_add fun ε hε => ?_)
  have top := ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints (WordProductStarSubalgebra Sg r) wordProductStarSubalgebra_separatesPoints
  let φr : C(SpectralCarrier Sg r, ℂ) := ⟨fun x => φ x, hφ.domRestrict⟩
  have hmem : φr ∈ ((WordProductStarSubalgebra Sg r).topologicalClosure : Set C(SpectralCarrier Sg r, ℂ)) := by rw [top]; trivial
  rw [StarSubalgebra.topologicalClosure_coe] at hmem
  have δpos : 0 < ε / (K + 1) := div_pos hε (by linarith)
  obtain ⟨a, ha, hd⟩ := Metric.mem_closure_iff.1 hmem _ δpos
  obtain ⟨G, cG, eG, lG⟩ := rep a ha
  have hb : ∀ x ∈ SpectralCarrier Sg r, ‖(fun x => φ x - G x) x‖ ≤ ε / (K + 1) := fun x hx => by
    have h1 := ContinuousMap.dist_apply_le_dist (f := φr) (g := a) ⟨x, hx⟩
    rw [dist_eq_norm, eG] at h1
    exact h1.trans hd.le
  have h2 := norm_LL_le hy (c := c) hb
  rw [integralFunctional_sub (int_of_cont hy hφ) (int_of_cont hy cG), lG, sub_zero] at h2
  have h3 : K * (ε / (K + 1)) ≤ ε := by
    rw [mul_div_assoc', div_le_iff₀ (by linarith)]; nlinarith
  linarith

end stepb
end ArtinGaloisProofs.HeckeSpectralMeasurePair
