import Gln.ArtinConjecture.AllFieldsProofs.PatchedComplexes.ChartFiniteness.BlockDefs
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Classical

namespace ArtinAllFieldsProofs.CompactInductionRetract
open CategoryTheory Pointwise _root_.ArtinAllFields.Cx _root_.ArtinAllFields.EF.Sh

variable {K : Type} [Field K] [NumberField K] {M : ℕ} {T : Set (Pl K)} {J J' : Subgroup (GA K M)} {A : Type} [CommRing A]

abbrev restrictToSubgroupRep (sub : J' ≤ J) (W : Rep.{0} A J) : Rep.{0} A J' := (Rep.resFunctor (Subgroup.inclusion sub)).obj W

theorem finite_quot (hJ : IsCompactOpenSubgroupAt T J) (hJ' : IsCompactOpenSubgroupAt T J') : Finite (J ⧸ J'.subgroupOf J) := by
  have : CompactSpace J := isCompact_iff_compactSpace.mp hJ.compact
  refine Subgroup.quotient_finite_of_isOpen _ ?_
  have e : ((J'.subgroupOf J : Subgroup J) : Set J) = Subtype.val ⁻¹' (⇑(part T) ⁻¹' (J' : Set (GA K M))) := by
    ext j
    simp [Subgroup.mem_subgroupOf, hJ.at_ j.1 j.2]
  rw [e]
  exact hJ'.isOpen.preimage continuous_subtype_val

def inc (hJ : IsCompactOpenSubgroupAt T J) (sub : J' ≤ J) (W : Rep.{0} A J) : (compactInductionFunctor A T J).obj W ⟶ (compactInductionFunctor A T J').obj (restrictToSubgroupRep sub W) :=
  Rep.ofHom
    { toLinearMap :=
        { toFun := fun f => ⟨f.1, by
            obtain ⟨h₁, h₂, C, hC, h₃⟩ := f.2
            refine ⟨?_, h₂, C * (J : Set (GA K M)), hC.mul hJ.compact, ?_⟩
            · rintro ⟨b, j, r⟩ ⟨hb, hr⟩ g
              exact h₁ ⟨b, Subgroup.inclusion sub j, r⟩ ⟨hb, hr⟩ g
            · intro g hg
              refine h₃ g ?_
              rintro ⟨b, j, r⟩ ⟨hb, hr⟩ hC'
              refine hg ⟨b * (j.1 : GA K M)⁻¹, 1, 1⟩ ⟨?_, rfl⟩ ?_
              · simp only [map_mul, map_inv, hJ.at_ j.1 j.2, OneMemClass.coe_one] at hb ⊢
                rw [hb, mul_inv_cancel]
              · rw [← mul_assoc]
                exact Set.mul_mem_mul hC' (J.inv_mem j.2)⟩
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      isIntertwining' := fun _ => rfl }

def term (hJ : IsCompactOpenSubgroupAt T J) (sub : J' ≤ J) (W : Rep.{0} A J) (f : indSub {b : GA K M × J' × A | part T b.1 = b.2.1.1 ∧ b.2.2 = 1} (restrictToSubgroupRep sub W))
    (g : GA K M) (q : J ⧸ J'.subgroupOf J) : W :=
  Quotient.liftOn' q (fun j => W.ρ j (f.1 (g * (j : GA K M)))) fun a b hab => by
    rw [QuotientGroup.leftRel_apply, Subgroup.mem_subgroupOf] at hab
    have e : ∀ v, W.ρ (Subgroup.inclusion sub ⟨_, hab⟩) v = W.ρ (a⁻¹ * b) v := fun _ => rfl
    have h := f.2.1 ⟨((a⁻¹ * b : J) : GA K M), ⟨_, hab⟩, 1⟩ ⟨hJ.at_ _ (a⁻¹ * b).2, rfl⟩ (g * (a : GA K M))
    simp only [one_smul] at h
    change W.ρ (a⁻¹ * b) (f.1 _) = f.1 _ at h
    show W.ρ a (f.1 (g * (a : GA K M))) = W.ρ b (f.1 (g * (b : GA K M)))
    rw [← h, ← Module.End.mul_apply, ← map_mul, mul_inv_cancel_left]
    simp [mul_assoc]

theorem term_mk (hJ : IsCompactOpenSubgroupAt T J) (sub : J' ≤ J) (W : Rep.{0} A J) (f) (g : GA K M) (j : J) :
    term hJ sub W f g (QuotientGroup.mk j) = W.ρ j (f.1 (g * (j : GA K M))) := rfl

def avg (hJ : IsCompactOpenSubgroupAt T J) (sub : J' ≤ J) [Fintype (J ⧸ J'.subgroupOf J)] (c : A) (W : Rep.{0} A J) :
    (compactInductionFunctor A T J').obj (restrictToSubgroupRep sub W) ⟶ (compactInductionFunctor A T J).obj W :=
  Rep.ofHom
    { toLinearMap :=
        { toFun := fun f => ⟨fun g => c • ∑ q, term hJ sub W f g q, by
            obtain ⟨h₁, h₂, C, hC, h₃⟩ := f.2
            refine ⟨?_, ?_, C, hC, ?_⟩
            · rintro ⟨b, j₀, r⟩ ⟨hb, hr⟩ g
              change r = 1 at hr
              subst hr
              show (1 : A) • W.ρ j₀ (c • _) = c • _
              rw [one_smul, map_smul, map_sum]
              congr 1
              refine Fintype.sum_equiv (MulAction.toPerm j₀) _ _ fun q => ?_
              induction q using QuotientGroup.induction_on with
              | H j =>
                show _ = term hJ sub W f g (QuotientGroup.mk (j₀ * j))
                rw [term_mk, term_mk, ← Module.End.mul_apply, ← map_mul]
                congr 1
                have hx : part T (((j₀ * j : J) : GA K M)⁻¹ * (b * (j : GA K M))) = ((1 : J') : GA K M) := by
                  simp only [map_mul, map_inv, hJ.at_ _ (j₀ * j).2, hJ.at_ _ j.2, OneMemClass.coe_one] at hb ⊢
                  rw [hb, Subgroup.coe_mul, inv_mul_cancel]
                have h := h₁ ⟨_, 1, 1⟩ ⟨hx, rfl⟩ (g * ((j₀ * j : J) : GA K M))
                simp only [one_smul, map_one, Module.End.one_apply] at h
                rw [← h, mul_assoc g b, mul_assoc g, mul_inv_cancel_left]
            · filter_upwards [h₂] with x hx g
              refine congrArg (c • ·) (Finset.sum_congr rfl fun q _ => ?_)
              induction q using QuotientGroup.induction_on with
              | H j => rw [term_mk, term_mk, mul_assoc, hx]
            · intro g hg
              show c • _ = _
              rw [Finset.sum_eq_zero fun q _ => ?_, smul_zero]
              induction q using QuotientGroup.induction_on with
              | H j =>
                rw [term_mk, h₃ _ ?_, map_zero]
                rintro ⟨b, j', r⟩ ⟨hb, hr⟩ hC'
                refine hg ⟨(j : GA K M) * b, j * Subgroup.inclusion sub j', 1⟩ ⟨?_, rfl⟩ (by rwa [← mul_assoc])
                simp only [map_mul, hJ.at_ j.1 j.2] at hb ⊢
                rw [hb]
                rfl⟩
          map_add' := fun f f' => Subtype.ext (funext fun g => by
            show c • ∑ q, term hJ sub W (f + f') g q = c • ∑ q, term hJ sub W f g q + c • ∑ q, term hJ sub W f' g q
            rw [← smul_add, ← Finset.sum_add_distrib]
            refine congrArg (c • ·) (Finset.sum_congr rfl fun q _ => ?_)
            induction q using QuotientGroup.induction_on with
            | H j => exact map_add (W.ρ j) _ _)
          map_smul' := fun a f => Subtype.ext (funext fun g => by
            show c • ∑ q, term hJ sub W (a • f) g q = a • c • ∑ q, term hJ sub W f g q
            rw [smul_comm a c, Finset.smul_sum (r := a)]
            refine congrArg (c • ·) (Finset.sum_congr rfl fun q _ => ?_)
            induction q using QuotientGroup.induction_on with
            | H j => exact map_smul (W.ρ j) a _) }
      isIntertwining' := fun x => LinearMap.ext fun f => Subtype.ext (funext fun g => by
        show c • ∑ q, term hJ sub W ((indRho _ (restrictToSubgroupRep sub W)) x f) g q = c • ∑ q, term hJ sub W f (x⁻¹ * g) q
        refine congrArg (c • ·) (Finset.sum_congr rfl fun q _ => ?_)
        induction q using QuotientGroup.induction_on with
        | H j =>
          rw [term_mk, term_mk]
          show W.ρ j (f.1 (x⁻¹ * (g * (j : GA K M)))) = W.ρ j (f.1 (x⁻¹ * g * (j : GA K M)))
          rw [mul_assoc]) }

theorem inc_avg (hJ : IsCompactOpenSubgroupAt T J) (sub : J' ≤ J) [Fintype (J ⧸ J'.subgroupOf J)] (c : A)
    (hc : c * ((J'.relIndex J : ℕ) : A) = 1) (W : Rep.{0} A J) : inc hJ sub W ≫ avg hJ sub c W = 𝟙 _ := by
  ext f : 3
  refine Subtype.ext (funext fun g => ?_)
  show c • (∑ q, term hJ sub W _ g q) = f.1 g
  rw [Finset.sum_congr rfl (g := fun _ => f.1 g) fun q _ => ?_]
  · rw [Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul A, smul_smul, ← Nat.card_eq_fintype_card]
    exact (congrArg (· • f.1 g) hc).trans (one_smul A _)
  · induction q using QuotientGroup.induction_on with
    | H j =>
      have h := f.2.1 ⟨(j : GA K M), j, 1⟩ ⟨hJ.at_ _ j.2, rfl⟩ g
      rw [one_smul] at h
      exact h

theorem inc_nat (hJ : IsCompactOpenSubgroupAt T J) (sub : J' ≤ J) (W W' : Rep.{0} A J) (κ : W ⟶ W') :
    (compactInductionFunctor A T J).map κ ≫ inc hJ sub W' = inc hJ sub W ≫ (compactInductionFunctor A T J').map ((Rep.resFunctor (Subgroup.inclusion sub)).map κ) := rfl

theorem avg_nat (hJ : IsCompactOpenSubgroupAt T J) (sub : J' ≤ J) [Fintype (J ⧸ J'.subgroupOf J)] (c : A) (W W' : Rep.{0} A J) (κ : W ⟶ W') :
    (compactInductionFunctor A T J').map ((Rep.resFunctor (Subgroup.inclusion sub)).map κ) ≫ avg hJ sub c W' = avg hJ sub c W ≫ (compactInductionFunctor A T J).map κ := by
  ext f : 3
  refine Subtype.ext (funext fun g => ?_)
  show c • (∑ q, term hJ sub W' _ g q) = κ.hom (c • ∑ q, term hJ sub W f g q)
  rw [map_smul, map_sum]
  refine congrArg (c • ·) (Finset.sum_congr rfl fun q _ => ?_)
  induction q using QuotientGroup.induction_on with
  | H j => exact (LinearMap.congr_fun (κ.hom.isIntertwining' j) _).symm

end ArtinAllFieldsProofs.CompactInductionRetract
