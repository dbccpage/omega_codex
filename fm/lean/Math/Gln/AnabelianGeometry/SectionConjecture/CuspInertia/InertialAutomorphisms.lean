import Gln.AnabelianGeometry.SectionConjecture.Statement.FundamentalGroups

set_option autoImplicit false

noncomputable section
namespace SectionsAndComplements.FunctionField₂.BCu
open scoped IntermediateField
open Module

theorem exists_comap {F L : Type} [Field F] [Field L] (i : F →+* L) (v : ValuationSubring F) :
    ∃ w : ValuationSubring L, w.comap i = v := by
  obtain ⟨A, h, hl⟩ := IsLocalRing.exists_factor_valuationRing (i.comp v.subtype)
  refine ⟨A, le_antisymm (fun x hx => ?_) fun x hx => h ⟨x, hx⟩⟩
  rcases v.mem_or_inv_mem x with h1 | h1
  · exact h1
  by_cases h0 : x = 0
  · exact h0 ▸ v.zero_mem
  have hu : IsUnit (((i.comp v.subtype).codRestrict A.toSubring h) ⟨x⁻¹, h1⟩) :=
    IsUnit.of_mul_eq_one ⟨i x, hx⟩ (Subtype.ext (by simp [h0]))
  obtain ⟨b, hb⟩ := (hl.1 _ hu).exists_right_inv
  have hb' : x⁻¹ * b.1 = 1 := congrArg Subtype.val hb
  have : x = b.1 := by field_simp at hb'; exact hb'.symm
  exact this ▸ b.2

theorem mem_nonunits_comap {F L : Type} [Field F] [Field L] (i : F →+* L) (w : ValuationSubring L) (x : F) :
    x ∈ (w.comap i).nonunits ↔ i x ∈ w.nonunits := by
  simp [ValuationSubring.mem_nonunits_iff_or]

theorem sends_unique {L L' : Type} [Field L] [Field L'] {T : Red L L'} {x : L} {y z : L'} (h : T.Sends x y) (h' : T.Sends x z) :
    y = z := h.2.symm.trans h'.2

theorem exists_sends {L L' : Type} [Field L] [Field L'] {T : Red L L'} (h : Function.Surjective T.r) (y : L') :
    ∃ x, T.Sends x y := by
  obtain ⟨x, hx⟩ := h y
  exact ⟨x.1, x.2, hx⟩

theorem exists_over {M M' L L' : Type} [Field M] [Field M'] [Field L] [Field L'] (S : Red M M') (T : Red L L') (i : M →+* L)
    (hS : Function.Surjective S.r) (h : T.W.comap i = S.W) : ∃ j : M' →+* L', T.Over S i j := by
  have hm : ∀ x : S.W, i x ∈ T.W := fun x => (h.ge x.2 :)
  let g : S.W →+* L' := T.r.comp ((i.comp S.W.subtype).codRestrict T.W hm)
  have hg : RingHom.ker S.r ≤ RingHom.ker g := fun x hx => by
    have h1 := (S.ker x).1 hx
    have h2 : x.1 ∈ (T.W.comap i).nonunits := by rw [h]; exact h1
    exact (T.ker ⟨i x, hm x⟩).2 ((mem_nonunits_comap _ _ _).1 h2)
  refine ⟨S.r.liftOfSurjective hS ⟨g, hg⟩, h, ?_⟩
  rintro a b ⟨ha, rfl⟩
  exact ⟨hm ⟨a, ha⟩, (S.r.liftOfSurjective_comp_apply hS ⟨g, hg⟩ ⟨a, ha⟩).symm⟩

def resRed {L : Type} [Field L] (W : ValuationSubring L) : Red L (IsLocalRing.ResidueField W) where
  W := W
  r := IsLocalRing.residue W
  ker x := by rw [IsLocalRing.residue_eq_zero_iff, ValuationSubring.coe_mem_nonunits_iff]

theorem resRed_onto {L : Type} [Field L] (W : ValuationSubring L) : Function.Surjective (resRed W).r :=
  IsLocalRing.residue_surjective

theorem isAlgClosed_residue {Ω : Type} [Field Ω] [IsAlgClosed Ω] (O : ValuationSubring Ω) :
    IsAlgClosed (IsLocalRing.ResidueField O) := by
  refine .of_exists_root _ fun p hp hi => ?_
  obtain ⟨q, rfl, hd, hq⟩ := Polynomial.lifts_and_degree_eq_and_monic (f := IsLocalRing.residue O)
    (Polynomial.map_surjective _ IsLocalRing.residue_surjective p) hp
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_aeval_eq_zero Ω q (hd ▸ (Polynomial.degree_pos_of_irreducible hi).ne')
  obtain ⟨y, rfl⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral (R := O) (K := Ω) (x := x) ⟨q, hq, hx⟩
  rw [Polynomial.aeval_algebraMap_eq_zero_iff_of_injective Subtype.val_injective] at hx
  refine ⟨IsLocalRing.residue O y, ?_⟩
  rw [Polynomial.eval_map, Polynomial.eval₂_hom]
  rw [Polynomial.coe_aeval_eq_eval] at hx
  rw [hx, map_zero]

section red
variable {L L' : Type} [Field L] [Field L'] {T : Red L L'}

theorem sends_congr {x x' : L} {y : L'} (h : T.Sends x y) (h' : x' - x ∈ T.W.nonunits) : T.Sends x' y := by
  obtain ⟨hx, rfl⟩ := h
  have h1 : x' - x ∈ T.W := ValuationSubring.nonunits_subset h'
  have h2 : x' ∈ T.W := by simpa using T.W.add_mem _ _ h1 hx
  refine ⟨h2, sub_eq_zero.1 ?_⟩
  rw [← map_sub]
  exact (T.ker _).2 h'

theorem sends_inv {x : L} {y : L'} (h : T.Sends x y) (hy : y ≠ 0) : T.Sends x⁻¹ y⁻¹ := by
  obtain ⟨hx, rfl⟩ := h
  have h1 := mt (T.ker _).2 hy
  rw [ValuationSubring.mem_nonunits_iff_or, not_or, not_not] at h1
  refine ⟨h1.2, eq_inv_of_mul_eq_one_left ?_⟩
  rw [← map_mul, ← map_one T.r]
  exact congrArg _ (Subtype.ext (inv_mul_cancel₀ h1.1))

def pull (T : Red L L') (g : L ≃+* L) : Red L L' where
  W := T.W.comap (g : L →+* L)
  r := T.r.comp ((((g : L →+* L)).comp (T.W.comap (g : L →+* L)).subtype).codRestrict T.W fun x => x.2)
  ker x := (T.ker ⟨g x.1, x.2⟩).trans (mem_nonunits_comap (g : L →+* L) T.W x.1).symm

theorem pull_sends (g : L ≃+* L) (x : L) (y : L') : (pull T g).Sends x y ↔ T.Sends (g x) y := Iff.rfl
end red

theorem adjoin_inv {k F : Type} [Field k] [Field F] [Algebra k F] (t : F) : k⟮t⁻¹⟯ = k⟮t⟯ := by
  have h : ∀ s : F, k⟮s⁻¹⟯ ≤ k⟮s⟯ := fun s =>
    IntermediateField.adjoin_simple_le_iff.2 (inv_mem (IntermediateField.mem_adjoin_simple_self k s))
  exact le_antisymm (h t) (by simpa using h t⁻¹)

section good
variable {Ω κ F F' : Type} [Field Ω] [Field κ] [Field F] [Field F'] [Algebra Ω F] [Algebra κ F']
  {ρ : Red Ω κ} {R : Red F F'} {t : F} {t' : F'}

theorem good_inv (h : R.Good ρ t t') : R.Good ρ t⁻¹ t'⁻¹ where
  onto₀ := h.onto₀
  onto := h.onto
  above := h.above
  curve := h.curve
  sends := sends_inv h.sends (by rintro rfl; exact h.transcendental isAlgebraic_zero)
  transcendental := fun ha => h.transcendental (by simpa using ha.inv)
  degree := by rw [adjoin_inv, adjoin_inv]; exact h.degree
  genus := h.genus

theorem const_transcendental (h : R.Const ρ t t') : Transcendental Ω t := fun ha => by
  obtain ⟨a, rfl⟩ := h.curve.const t ha
  have h1 : a ∈ ρ.W := h.above.1.le h.sends.1
  have h2 := sends_unique h.sends (h.above.2 a _ ⟨h1, rfl⟩)
  exact h.transcendental (h2 ▸ isAlgebraic_algebraMap _)

theorem inertial_of_good [IsAlgClosed Ω] (h0 : I0) (h : R.Good ρ t t') {y : F} {y' : F'} (hy : R.Sends y y') (htop : κ⟮t', y'⟯ = ⊤)
    (g : F ≃+* F) (σ : Ω → Ω) (hg : ∀ a, g (algebraMap Ω F a) = algebraMap Ω F (σ a)) (h1 : ∀ a, σ a ∈ ρ.W ↔ a ∈ ρ.W)
    (h2 : ∀ a ∈ ρ.W, σ a - a ∈ ρ.W.nonunits) (gt : g t = t) (gy : g y = y) :
    R.W.comap (g : F →+* F) = R.W ∧ ∀ f f', R.Sends f f' → R.Sends (g f) f' := by
  have hc : ∀ a b, ρ.Sends a b → R.Sends (g (algebraMap Ω F a)) (algebraMap κ F' b) := fun a b hab => by
    rw [hg]; exact h.above.2 _ _ (sends_congr hab (h2 a hab.1))
  have hW : R.W.comap (g : F →+* F) = R.W := by
    by_contra hne
    have hp : (pull R g).Const ρ t t' :=
      { onto₀ := h.onto₀
        onto := fun z => by
          obtain ⟨x, hx⟩ := exists_sends h.onto z
          obtain ⟨x, rfl⟩ := g.surjective x
          obtain ⟨m, hm⟩ := (pull_sends g x z).2 hx
          exact ⟨_, hm⟩
        above := ⟨by
          ext a
          change g (algebraMap Ω F a) ∈ R.W ↔ _
          rw [hg, ← h1, ← h.above.1]; rfl, hc⟩
        curve := h.curve
        sends := by rw [pull_sends, gt]; exact h.sends
        transcendental := h.transcendental }
    have hI := h0 Ω κ F ρ t 2 (fun _ => F') ![R, pull R g] (fun _ => t') h.curve (const_transcendental h.toConst)
      (fun i => by fin_cases i; exacts [h.toConst, hp]) (fun i j hij => by
        fin_cases i <;> fin_cases j
        exacts [rfl, (hne hij.symm).elim, (hne hij).elim, rfl])
    have h3 := hI.le
    have := (hI.curve 0).2
    have h4 : 0 < finrank κ⟮t'⟯ F' := finrank_pos
    rw [Fin.sum_univ_two, ← h.degree] at h3
    omega
  refine ⟨hW, fun f f' hf => ?_⟩
  obtain ⟨j, -, hj⟩ := exists_over R R (g : F →+* F) h.onto hW
  have hid : ∀ z ∈ κ⟮t', y'⟯, j z = z := fun z hz => by
    induction hz using IntermediateField.adjoin_induction with
    | mem x hx =>
      rcases hx with rfl | rfl
      · exact sends_unique (hj _ _ h.sends) (gt.symm ▸ h.sends : R.Sends (g t) _)
      · exact sends_unique (hj _ _ hy) (gy.symm ▸ hy : R.Sends (g y) _)
    | algebraMap b =>
      obtain ⟨a, ha⟩ := exists_sends h.onto₀ b
      exact sends_unique (hj _ _ (h.above.2 _ _ ha)) (hc a b ha)
    | add _ _ _ _ a b => rw [map_add, a, b]
    | inv _ _ a => rw [map_inv₀, a]
    | mul _ _ _ _ a b => rw [map_mul, a, b]
  have := hj _ _ hf
  rwa [hid f' (htop ▸ IntermediateField.mem_top)] at this

theorem inner_of_lifts {L L' : Type} [Field L] [Field L'] [Algebra F L] [Algebra F' L'] {S : Red L L'}
    {e : (L ≃ₐ[F] L) ≃* (L' ≃ₐ[F'] L')} (h : Lifts R L L' S e) (hR : Function.Surjective R.r) (g₀ : F →+* F) (g : L →+* L)
    (hs : Function.Surjective g) (hg : ∀ a, g (algebraMap F L a) = algebraMap F L (g₀ a)) (hW : R.W.comap g₀ = R.W)
    (hi : ∀ f f', R.Sends f f' → R.Sends (g₀ f) f') :
    ∃ δ : L ≃ₐ[F] L, ∀ x y : L ≃ₐ[F] L, (∀ z, y (g z) = g (x z)) → y = δ * x * δ⁻¹ := by
  have hS : S.W.comap g = S.W := h.unique _ (by
    ext a
    change g (algebraMap F L a) ∈ S.W ↔ _
    rw [hg, ← hW]
    exact SetLike.ext_iff.1 h.above.1 (g₀ a))
  obtain ⟨j, -, hj⟩ := exists_over S S g h.onto hS
  have hc : ∀ b, j (algebraMap F' L' b) = algebraMap F' L' b := fun b => by
    obtain ⟨a, ha⟩ := exists_sends hR b
    refine sends_unique (hj _ _ (h.above.2 _ _ ha)) ?_
    rw [hg]
    exact h.above.2 _ _ (hi _ _ ha)
  have hb : Function.Surjective j := fun z => by
    obtain ⟨x, hx⟩ := exists_sends h.onto z
    obtain ⟨x, rfl⟩ := hs x
    exact ⟨_, sends_unique (hj x _ ⟨hS.le hx.1, rfl⟩) hx⟩
  let j' : L' ≃ₐ[F'] L' := .ofBijective ⟨j, hc⟩ ⟨j.injective, hb⟩
  refine ⟨e.symm j', fun x y hxy => e.injective ?_⟩
  rw [map_mul, map_mul, map_inv, e.apply_symm_apply, eq_mul_inv_iff_mul_eq]
  ext z'
  obtain ⟨z, hz⟩ := exists_sends h.onto z'
  have h1 := h.act y _ _ (hj _ _ hz)
  rw [hxy] at h1
  exact sends_unique h1 (hj _ _ (h.act x _ _ hz))
end good

end SectionsAndComplements.FunctionField₂.BCu
