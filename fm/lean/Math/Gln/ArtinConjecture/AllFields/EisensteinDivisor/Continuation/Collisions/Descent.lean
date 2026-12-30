import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Continuation.Regularity
import Gln.ForMathlib.Compatibility.MemLp
import Gln.ArtinConjecture.AllFields.RigidSpaces.Stalk
import Gln.ArtinConjecture.SolubleLayers.Algebra.CompleteLocalRings.Completeness
namespace ArtinAllFields.EisensteinContinuation₃.CollisionDescent
open IsLocalRing ArtinSoluble.CA Polynomial
variable {p : ℕ} {A B W R ι : Type} [CommRing A] [CommRing B] [CommRing W] [CommRing R]

theorem complete [IsCNL W] {I : Ideal W} [I.IsPrime] : IsAdicComplete I W := by
  simpa using Stalk.complete_ker (algebraMap W I.ResidueField)

theorem exists_factor {c : W →+* R} (inj : Function.Injective c) (h : B →+* R) (m : ∀ b, ∃ w, c w = h b) :
    ∃ g : B →+* W, ∀ b, c (g b) = h b := by
  choose g hg using m
  exact ⟨⟨⟨⟨g, inj (by simp [hg])⟩, fun _ _ => inj (by simp [hg])⟩, inj (by simp [hg]), fun _ _ => inj (by simp [hg])⟩, hg⟩

theorem lift_through {δ : A →+* B} (et : PEtale p δ) (c : W →+* R) (I : Ideal R) [IsHausdorff I R]
    (co : IsAdicComplete (I.comap c) W) (hp : (p : R) ∈ I) (h : B →+* R) (x : A →+* W) (e : c.comp x = h.comp δ)
    (m : ∀ b, ∃ w, h b - c w ∈ I) : ∃ g : B →+* W, g.comp δ = x ∧ c.comp g = h := by
  have inj := Ideal.quotientMap_injective (I := I) (f := c)
  obtain ⟨β, hβ⟩ := exists_factor inj ((Ideal.Quotient.mk I).comp h) fun b =>
    let ⟨w, hw⟩ := m b; ⟨w, (Ideal.Quotient.eq.2 hw).symm⟩
  rw [← Ideal.mk_ker (I := I.comap c)] at co
  obtain ⟨g, ⟨g1, rfl⟩, -⟩ := et.lift (Ideal.Quotient.mk (I.comap c)) Ideal.Quotient.mk_surjective
    ⟨1, by rw [pow_one]; exact (Ideal.Quotient.eq_zero_iff_mem (a := (p : W))).2 (by simpa)⟩ x β
    (RingHom.ext fun a => inj ((hβ _).trans (congrArg (Ideal.Quotient.mk I) (RingHom.congr_fun e a).symm)))
  exact ⟨g, g1, et.ext I (Ideal.le_radical hp) (by rw [RingHom.comp_assoc, g1, e]) fun b => Ideal.Quotient.eq.1 (hβ b)⟩

theorem mem_max (c : W →+* R) [IsLocalRing W] [IsLocalRing R] [IsLocalHom c] {x : W} :
    c x ∈ maximalIdeal R ↔ x ∈ maximalIdeal W := by simp

theorem eval_derivative_prod [DecidableEq ι] {s : Finset ι} (r : ι → R) {a : ι} (ha : a ∈ s) :
    (∏ i ∈ s, (X - C (r i))).derivative.eval (r a) = ∏ i ∈ s.erase a, (r a - r i) := by
  simp [← Finset.mul_prod_erase _ _ ha, eval_prod]

theorem eq_root [IsLocalRing R] {s : Finset ι} {r : ι → R} {a : ι} (ha : a ∈ s) {x : R}
    (h : (∏ i ∈ s, (X - C (r i))).IsRoot x) (ne : ∀ i ∈ s, i ≠ a → residue R x ≠ residue R (r i)) : x = r a := by
  classical
  simp only [IsRoot, eval_prod, eval_sub, eval_X, eval_C] at h
  rwa [← Finset.mul_prod_erase _ _ ha, IsUnit.mul_left_eq_zero, sub_eq_zero] at h
  refine IsUnit.prod_iff.2 fun i hi => ?_
  rw [← residue_ne_zero_iff_isUnit, map_sub, sub_ne_zero]
  exact ne i (Finset.mem_of_mem_erase hi) (Finset.ne_of_mem_erase hi)

theorem root_mem [IsCNL W] [IsLocalRing R] (c : W →+* R) {r : ι → R} {χ : ι → W}
    (near : ∀ i, residue R (r i) = residue R (c (χ i))) {a : ι} (H : ∀ i ≠ a, IsUnit (χ a - χ i) ∨ ∃ w, c w = r i)
    {s : Finset ι} (ha : a ∈ s) {Q : W[X]} (e : Q.map c = ∏ i ∈ s, (X - C (r i))) : ∃ w, c w = r a := by
  classical
  induction s using Finset.eraseInduction generalizing Q with | H s ih => ?_
  by_cases! u : ∃ i ∈ s, i ≠ a ∧ ¬ IsUnit (χ a - χ i)
  · obtain ⟨i, hi, ne, u⟩ := u
    obtain ⟨w, hw⟩ := (H i ne).resolve_left u
    refine ih i hi (by simp [ha, ne.symm]) (Q := Q /ₘ (X - C w)) ?_
    rw [map_divByMonic _ (monic_X_sub_C _), e, ← Finset.mul_prod_erase _ _ hi, Polynomial.map_sub, map_X, map_C, hw,
      mul_divByMonic_cancel_left _ (monic_X_sub_C _)]
  obtain ⟨Q, e, -, mon⟩ := lifts_and_natDegree_eq_and_monic ((mem_lifts _).2 ⟨Q, e⟩) (monic_prod_of_monic _ _ fun i _ => monic_X_sub_C _)
  let κ := (residue R).comp c
  have := Stalk.complete_ker κ
  have eκ : Q.map κ = ∏ i ∈ s, (X - C (κ (χ i))) := by simp [κ, ← Polynomial.map_map, e, Polynomial.map_prod, near]
  obtain ⟨w, root, hw⟩ := HenselianRing.is_henselian (I := RingHom.ker κ) Q mon (χ a)
    (by rw [RingHom.mem_ker, ← eval_map_apply, eκ, eval_prod]; exact Finset.prod_eq_zero ha (by simp)) (by
      rw [(Ideal.Quotient.eq (y := ∏ i ∈ s.erase a, (χ a - χ i))).2]
      · exact (IsUnit.prod_iff.2 fun i hi => u i (Finset.mem_of_mem_erase hi) (Finset.ne_of_mem_erase hi)).map _
      · rw [RingHom.sub_mem_ker_iff, ← eval_map_apply, ← derivative_map, eκ, eval_derivative_prod (fun i => κ (χ i)) ha]; simp)
  refine ⟨w, eq_root ha (e ▸ root.map) fun i hi ne h => ((u i hi ne).map κ).ne_zero ?_⟩
  rw [map_sub, sub_eq_zero, ← (RingHom.sub_mem_ker_iff κ).1 hw]
  exact h.trans (near i)

theorem memAt_of_flat [IsLocalRing W] {g : A →+* W} (flat : g.Flat) {I : Ideal A} {x : A} (h : g x ∈ I.map g) :
    MemAt ((maximalIdeal W).comap g) I x := by
  algebraize [g]
  let P := (maximalIdeal W).comap g
  let g' : Localization.AtPrime P →+* W := IsLocalization.lift (M := P.primeCompl) (g := g) fun y => not_not.1 y.2
  algebraize [g']
  have e : g'.comp (algebraMap A _) = g := IsLocalization.lift_comp _
  have : IsScalarTower A (Localization.AtPrime P) W := .of_algebraMap_eq' e.symm
  have : Module.Flat (Localization.AtPrime P) W := (Module.flat_iff_of_isLocalization _ P.primeCompl _).2 ‹_›
  have : IsLocalHom (algebraMap (Localization.AtPrime P) W) := ((local_hom_TFAE g').out 1 3).2 (by
    rw [← Localization.AtPrime.map_eq_maximalIdeal, Ideal.map_map, e]; exact Ideal.map_comap_le)
  have : Module.FaithfullyFlat (Localization.AtPrime P) W := .of_flat_of_isLocalHom
  refine (IsLocalization.algebraMap_mem_map_algebraMap_iff P.primeCompl (Localization.AtPrime P) _ _).1 ?_
  rw [← e, ← Ideal.map_map] at h
  exact (Ideal.comap_map_eq_self_of_faithfullyFlat (B := W) _).le h

theorem comap_map_of_dense [IsNoetherianRing W] {c : W →+* R} {𝔪 : Ideal R} {𝔫 I : Ideal W} [pr : 𝔫.IsPrime]
    (pow : ∀ k : ℕ, (𝔪 ^ k).comap c = 𝔫 ^ k) (dense : ∀ r, RegAt c 𝔪 𝔫 r) (hI : I.IsPrime) (le : I ≤ 𝔫) :
    (I.map c).comap c = I := by
  refine le_antisymm (fun w hw => ?_) Ideal.le_comap_map
  have app (x) (hx : x ∈ I.map c) : InAt c 𝔪 𝔫 I x := fun k => by
    induction hx using Submodule.span_induction with
    | mem x h => obtain ⟨x, h, rfl⟩ := h; exact ⟨1, pr.one_notMem, x, h, by simp⟩
    | zero => exact ⟨1, pr.one_notMem, 0, by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨s, hs, r, hr, e⟩ := hx
      obtain ⟨s', hs', r', hr', e'⟩ := hy
      refine ⟨_, pr.mul_notMem hs hs', _, add_mem (I.mul_mem_left s' hr) (I.mul_mem_left s hr'), ?_⟩
      convert add_mem (Ideal.mul_mem_left _ (c s') e) (Ideal.mul_mem_left _ (c s) e') using 1
      simp only [map_add, map_mul]; ring
    | smul y x _ hx =>
      obtain ⟨s, hs, r, hr, e⟩ := hx
      obtain ⟨s', hs', r', e'⟩ := dense y k
      refine ⟨_, pr.mul_notMem hs hs', _, I.mul_mem_left r' hr, ?_⟩
      convert add_mem (Ideal.mul_mem_left _ (c s' * y) e) (Ideal.mul_mem_left _ (c r) e') using 1
      simp only [map_mul, smul_eq_mul]; ring
  have iff := IsLocalization.algebraMap_mem_map_algebraMap_iff 𝔫.primeCompl (Localization.AtPrime 𝔫)
  have krull {R : Type} [CommRing R] [IsLocalRing R] [IsNoetherianRing R] {I : Ideal R} {x}
      (h : ∀ k : ℕ, x ∈ maximalIdeal R ^ k ⊔ I) : x ∈ I := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, ← Submodule.mem_bot R,
      ← Ideal.iInf_pow_smul_eq_bot_of_isLocalRing _ (maximalIdeal.isMaximal R).ne_top, Submodule.mem_iInf]
    intro k
    rw [Ideal.smul_top_eq_map, Submodule.restrictScalars_mem, Ideal.Quotient.algebraMap_eq, Ideal.mem_quotient_iff_mem_sup]
    exact h k
  obtain ⟨s, hs, m⟩ := (iff I w).1 (krull fun k => by
    obtain ⟨s, hs, r, hr, e⟩ := app _ hw k
    rw [← Localization.AtPrime.map_eq_maximalIdeal, ← Ideal.map_pow, ← Ideal.map_sup, iff]
    exact ⟨s, hs, Submodule.mem_sup.2 ⟨s * w - r, (pow k).le (by simpa using e), r, hr, by ring⟩⟩)
  exact (hI.mem_or_mem m).resolve_left fun h => hs (le h)

end ArtinAllFields.EisensteinContinuation₃.CollisionDescent
