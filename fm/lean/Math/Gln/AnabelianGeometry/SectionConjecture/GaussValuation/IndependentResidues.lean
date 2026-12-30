import Gln.AnabelianGeometry.SectionConjecture.GaussValuation.ValuationRings

set_option autoImplicit false

noncomputable section
namespace SectionsAndComplements.FunctionField₂.GaussValuationExtension
open scoped Classical IntermediateField
open Module Polynomial

section ortho
variable {K L ι Λ : Type} [Field K] [Field L] [Algebra K L] [Fintype Λ]

structure Ortho (V : ValuationSubring K) (W : ι → ValuationSubring L) (b : Λ → L) : Prop where
  comap (i) : (W i).comap (algebraMap K L) = V
  mem (l i) : b l ∈ W i
  ind (c : Λ → K) : (∀ l, c l ∈ V) → (∀ i, ∑ l, c l • b l ∈ (W i).nonunits) → ∀ l, c l ∈ V.nonunits

variable {V : ValuationSubring K} {W : ι → ValuationSubring L} {b : Λ → L} (h : Ortho V W b)
include h

lemma Ortho.sum_mem {c : Λ → K} (hc : ∀ l, c l ∈ V) (i) : ∑ l, c l • b l ∈ W i :=
  _root_.sum_mem fun l _ => by
    rw [Algebra.smul_def]
    exact mul_mem (by rw [← h.comap i] at hc; exact hc l) (h.mem l i)

lemma Ortho.coeff_mem {c : Λ → K} (hc : ∀ i, ∑ l, c l • b l ∈ W i) (l) : c l ∈ V := by
  by_cases h0 : c l = 0
  · simp [h0]
  obtain ⟨s, hs, hm⟩ := exists_max V c (Set.toFinite _) ⟨l, h0⟩
  have : c s ∈ V := by
    by_contra hn
    have h1 : (c s)⁻¹ ∈ V.nonunits := V.inv_mem_nonunits_iff.2 (Or.inr hn)
    have := h.ind _ hm (fun i => by
      simp only [mul_smul, ← Finset.smul_sum]
      rw [Algebra.smul_def]
      rw [← h.comap i, nu_comap] at h1
      exact nu_mul _ h1 (hc i)) s
    rw [inv_mul_cancel₀ hs] at this
    exact one_not_nu _ this
  simpa [hs] using mul_mem this (hm l)

lemma Ortho.coeff_nu {c : Λ → K} (hc : ∀ i, ∑ l, c l • b l ∈ (W i).nonunits) (l) : c l ∈ V.nonunits :=
  h.ind c (h.coeff_mem fun i => mem_of_nu _ (hc i)) hc l

lemma Ortho.linearIndependent : LinearIndependent K b := by
  rw [Fintype.linearIndependent_iff]
  intro c hc l
  by_contra h0
  have := h.coeff_nu (c := fun s => (c l)⁻¹ * c s) (fun i => by
    simp only [mul_smul, ← Finset.smul_sum, hc, smul_zero]; exact zero_mem _) l
  rw [inv_mul_cancel₀ h0] at this
  exact one_not_nu _ this

lemma Ortho.span [FiniteDimensional K L] (hcard : Fintype.card Λ = finrank K L) (y : L) : ∃ c : Λ → K, ∑ l, c l • b l = y := by
  rw [← Submodule.mem_span_range_iff_exists_fun, h.linearIndependent.span_eq_top_of_card_eq_finrank' hcard]
  trivial

lemma Ortho.isIntegral [FiniteDimensional K L] (hcard : Fintype.card Λ = finrank K L) {y : L} (hy : ∀ i, y ∈ W i) :
    IsIntegral V y := by
  have hN : ∀ x, x ∈ Submodule.span V (Set.range b) ↔ ∀ i, x ∈ W i := fun x => by
    rw [Submodule.mem_span_range_iff_exists_fun]
    constructor
    · rintro ⟨c, rfl⟩
      exact h.sum_mem fun l => (c l).2
    · intro hx
      obtain ⟨c, rfl⟩ := h.span hcard x
      exact ⟨fun l => ⟨c l, h.coeff_mem hx l⟩, rfl⟩
  refine isIntegral_of_smul_mem_submodule (Submodule.span V (Set.range b)) ?_
    (Submodule.fg_span (Set.finite_range b)) y fun n hn => (hN _).2 fun i => mul_mem (hy i) ((hN _).1 hn i)
  exact (Submodule.ne_bot_iff _).2 ⟨1, (hN _).2 fun _ => one_mem _, one_ne_zero⟩

omit h in
lemma mem_of_isIntegral {U : ValuationSubring L} (hU : U.comap (algebraMap K L) = V) {y : L} (hy : IsIntegral V y) : y ∈ U := by
  subst hU
  let f : U.comap (algebraMap K L) →+* U := ((algebraMap K L).comp (U.comap (algebraMap K L)).subtype).codRestrict U fun x => x.2
  have : IsIntegral U y := hy.map_of_comp_eq f (RingHom.id L) rfl
  obtain ⟨z, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.1 this
  exact z.2

lemma Ortho.all [Fintype ι] [FiniteDimensional K L] (hcard : Fintype.card Λ = finrank K L) (hW : Function.Injective W)
    (c : ℕ → K) (hc : ∀ m, c m ∈ V) (hc' : ∀ m n, c m - c n ∈ V.nonunits → m = n)
    (U : ValuationSubring L) (hU : U.comap (algebraMap K L) = V) : ∃ j, U = W j := by
  by_contra hn
  push Not at hn
  let W' : Option ι → ValuationSubring L := fun o => o.elim U W
  have h1 : ∀ o, (W' o).comap (algebraMap K L) = V := fun o => by cases o; exacts [hU, h.comap _]
  have h2 : Function.Injective W' := by
    rintro (_ | i) (_ | j) hij
    exacts [rfl, (hn j hij).elim, (hn i hij.symm).elim, congrArg _ (hW hij)]
  obtain ⟨x, hx, hx'⟩ := approx W' (fun m => algebraMap K L (c m)) (fun o m => by rw [← h1 o] at hc; exact hc m)
    (fun o m n hmn => hc' m n (by rwa [← h1 o, nu_comap, map_sub]))
    (fun i j hij => h2 (eq_of_le hij ((h1 i).trans (h1 j).symm))) none 1 (one_mem _)
  obtain ⟨a, rfl⟩ := h.span hcard x
  have h3 := h.coeff_nu fun i => hx' (some i) (by simp)
  have h4 : ∑ l, a l • b l ∈ U.nonunits := _root_.sum_mem fun l _ => by
    rw [Algebra.smul_def]
    exact nu_mul _ (by rw [← nu_comap, hU]; exact h3 l) (mem_of_isIntegral hU (h.isIntegral hcard (h.mem l)))
  exact one_not_nu U (by simpa using sub_mem h4 hx)
end ortho

section red
variable {L L' : Type} [Field L] [Field L'] {R : Red L L'} {x y : L} {x' y' : L'}

lemma s_mem (h : R.Sends x x') : x ∈ R.W := h.1
lemma s_of_mem (h : x ∈ R.W) : ∃ x', R.Sends x x' := ⟨_, h, rfl⟩
lemma s_unique (h : R.Sends x x') (h' : R.Sends x y') : x' = y' := h.2.symm.trans h'.2
lemma s_zero_iff : R.Sends x 0 ↔ x ∈ R.W.nonunits :=
  ⟨fun h => (R.ker _).1 h.2, fun h => ⟨mem_of_nu _ h, (R.ker _).2 h⟩⟩
lemma s_nu_iff (h : R.Sends x x') : x ∈ R.W.nonunits ↔ x' = 0 :=
  ⟨fun h' => s_unique h (s_zero_iff.2 h'), fun h' => s_zero_iff.1 (h' ▸ h)⟩
lemma s_zero : R.Sends 0 0 := s_zero_iff.2 (zero_mem _)
lemma s_one : R.Sends 1 1 := ⟨one_mem _, map_one R.r⟩
lemma s_add (h : R.Sends x x') (h' : R.Sends y y') : R.Sends (x + y) (x' + y') :=
  ⟨add_mem h.1 h'.1, by rw [← h.2, ← h'.2, ← map_add]; rfl⟩
lemma s_sub (h : R.Sends x x') (h' : R.Sends y y') : R.Sends (x - y) (x' - y') :=
  ⟨sub_mem h.1 h'.1, by rw [← h.2, ← h'.2, ← map_sub]; rfl⟩
lemma s_mul (h : R.Sends x x') (h' : R.Sends y y') : R.Sends (x * y) (x' * y') :=
  ⟨mul_mem h.1 h'.1, by rw [← h.2, ← h'.2, ← map_mul]; rfl⟩
lemma s_pow (h : R.Sends x x') (n : ℕ) : R.Sends (x ^ n) (x' ^ n) := by
  induction n with
  | zero => simpa using s_one
  | succ n ih => simpa [pow_succ] using s_mul ih h
lemma s_sum {ι : Type} (s : Finset ι) {f : ι → L} {f' : ι → L'} (h : ∀ i ∈ s, R.Sends (f i) (f' i)) :
    R.Sends (∑ i ∈ s, f i) (∑ i ∈ s, f' i) := by
  induction s using Finset.induction_on with
  | empty => simpa using s_zero
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact s_add (h a (Finset.mem_insert_self _ _)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))
lemma s_inv (h : R.Sends x x') (h0 : x' ≠ 0) : R.Sends x⁻¹ x'⁻¹ := by
  have h1 : x ∉ R.W.nonunits := fun h' => h0 ((s_nu_iff h).1 h')
  obtain ⟨z, hz⟩ := s_of_mem (inv_mem _ h1)
  have hx : x ≠ 0 := by rintro rfl; exact h1 (zero_mem _)
  have := s_mul h hz
  rw [mul_inv_cancel₀ hx] at this
  rwa [← eq_inv_of_mul_eq_one_right (s_unique this s_one)]
lemma s_onto (h : Function.Surjective R.r) (x' : L') : ∃ x, R.Sends x x' := by
  obtain ⟨x, rfl⟩ := h x'
  exact ⟨x, x.2, rfl⟩

lemma isAlgClosed [IsAlgClosed L] (h : Function.Surjective R.r) : IsAlgClosed L' := by
  refine IsAlgClosed.of_exists_root _ fun p hp hirr => ?_
  obtain ⟨q, rfl, hd, hq⟩ := lifts_and_degree_eq_and_monic (p := p) (f := R.r)
    ((mem_lifts _).2 (map_surjective _ h p)) hp
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_aeval_eq_zero L q (by rw [hd]; exact (degree_pos_of_irreducible hirr).ne')
  obtain ⟨z, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.1 (⟨q, hq, hx⟩ : IsIntegral R.W x)
  refine ⟨R.r z, ?_⟩
  rw [aeval_algebraMap_apply, map_eq_zero_iff _ (IsFractionRing.injective R.W L), coe_aeval_eq_eval] at hx
  rw [eval_map, eval₂_hom, hx, map_zero]
end red

lemma exists_ortho {K L ι : Type} [Field K] [Field L] [Algebra K L] [Algebra.IsAlgebraic K L] [Fintype ι]
    (V : ValuationSubring K) (L' : ι → Type) [∀ i, Field (L' i)] (R : ∀ i, Red L (L' i))
    (k : ι → Type) [∀ i, Field (k i)] [∀ i, Algebra (k i) (L' i)]
    (hV : ∀ i, (R i).W.comap (algebraMap K L) = V) (hW : Function.Injective fun i => (R i).W)
    (hon : ∀ i, Function.Surjective (R i).r)
    (hk : ∀ i, ∀ a ∈ V, ∃ a' : k i, (R i).Sends (algebraMap K L a) (algebraMap _ _ a'))
    (c : ℕ → K) (hc : ∀ m, c m ∈ V) (hc' : ∀ m n, c m - c n ∈ V.nonunits → m = n)
    (J : ι → Type) [∀ i, Fintype (J i)] (e : ∀ i, J i → L' i) (he : ∀ i, LinearIndependent (k i) (e i)) :
    ∃ b : (Σ i, J i) → L, Ortho V (fun i => (R i).W) b := by
  have : ∀ l : Σ i, J i, ∃ x, (R l.1).Sends x (e l.1 l.2) ∧ ∀ j, j ≠ l.1 → x ∈ (R j).W.nonunits := fun l => by
    obtain ⟨a, ha⟩ := s_onto (hon l.1) (e l.1 l.2)
    obtain ⟨x, hx, hx'⟩ := approx (fun i => (R i).W) (fun m => algebraMap K L (c m)) (fun o m => by rw [← hV o] at hc; exact hc m)
      (fun o m n hmn => hc' m n (by rwa [← hV o, nu_comap, map_sub]))
      (fun i j hij => hW (eq_of_le hij ((hV i).trans (hV j).symm))) l.1 a ha.1
    exact ⟨x, by simpa using s_add (s_zero_iff.2 hx) ha, hx'⟩
  choose b hb hb' using this
  refine ⟨b, hV, fun l i => ?_, fun a ha hs ⟨i, j⟩ => ?_⟩
  · by_cases h : i = l.1
    · subst h; exact (hb l).1
    · exact mem_of_nu _ (hb' l i h)
  · have h1 := hs i
    rw [Fintype.sum_sigma, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at h1
    have h2 : ∑ l ∈ Finset.univ.erase i, ∑ j, a ⟨l, j⟩ • b ⟨l, j⟩ ∈ (R i).W.nonunits :=
      sum_mem fun l hl => sum_mem fun j _ => by
        rw [Algebra.smul_def]
        exact mul_nu _ (by rw [← hV i] at ha; exact ha _) (hb' ⟨l, j⟩ i (Finset.ne_of_mem_erase hl).symm)
    have h3 := sub_mem h1 h2
    rw [add_sub_cancel_right] at h3
    choose a' ha' using fun j => hk i _ (ha ⟨i, j⟩)
    have h4 : (R i).Sends (∑ j, a ⟨i, j⟩ • b ⟨i, j⟩) (∑ j, a' j • e i j) := s_sum _ fun j _ => by
      rw [Algebra.smul_def, Algebra.smul_def]; exact s_mul (ha' j) (hb ⟨i, j⟩)
    have h5 := Fintype.linearIndependent_iff.1 (he i) a' ((s_nu_iff h4).1 h3) j
    rw [← hV i, nu_comap, s_nu_iff (ha' j), h5, map_zero]

lemma finite_of_isCurve {k F : Type} [Field k] [Field F] [Algebra k F] (h : IsCurve k F) {t : F} (ht : Transcendental k t) :
    FiniteDimensional k⟮t⟯ F := by
  obtain ⟨s, hs, hfin⟩ := h.finite
  let e := RatFunc.algEquivOfTranscendental s hs
  let _ : Algebra (RatFunc k) F := ((algebraMap k⟮s⟯ F).comp (e : RatFunc k →+* k⟮s⟯)).toAlgebra
  have : IsScalarTower k (RatFunc k) F := .of_algebraMap_eq fun a => by
    change _ = algebraMap k⟮s⟯ F (e _)
    rw [e.commutes]; rfl
  have : FunctionField k F := Module.Finite.of_equiv_equiv (A₁ := k⟮s⟯) (B₁ := F) e.symm.toRingEquiv (RingEquiv.refl F) (by
    ext a
    change algebraMap k⟮s⟯ F (e (e.symm a)) = _
    rw [e.apply_symm_apply]; rfl)
  exact FunctionField.finiteDimensional_of_adjoin_transcendental ht

end SectionsAndComplements.FunctionField₂.GaussValuationExtension
