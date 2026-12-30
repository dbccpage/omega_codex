import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Statements.PeriodBound.EqualityCaseToChain
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.MeasureTheory.HullPoints.Renamings
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Analysis.Jets.ThinScales
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Analysis.Carriers.RiseAndFall
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Parts.Part02

open Filter Topology Matrix Fintype NumberField
noncomputable section
namespace TranscendenceDegreeOne.E.Fsp
open AbcFoundations HeightLimitLattices PeriodBoundConeSystems JetModuleSystems Classical
open JetModuleSystems.S MumfordTateTateForms.LG Rc Cx TN
open JetTheory (NameSampleSpace Ren iv nm Loc)
variable {K₀ : IntermediateField ℚ ℂ} {n g : ℕ} {Φ : Raw K₀ n g} {K : IntermediateField ℚ ℂ} [NumberField K]
  {A : Arith} {l k δ : ℕ} {Ax : Type} [Fintype Ax] [DecidableEq Ax] {c : Cx A Φ K l k δ Ax} {j : ℕ}
theorem rn_comm {r r' : Ren} {I J : Finset Name} (a : Renaming r.1 I) (a' : Renaming r'.1 J) (d : Disjoint I J) : Commute r r' :=
  Subtype.ext (Equiv.ext fun ω => funext fun x => show r.1 (r'.1 ω) x = r'.1 (r.1 ω) x by
    rw [rn_iff] at a a'
    by_cases m : x ∈ I
    · rw [a'.1 _ x (Finset.disjoint_left.1 d m)]; exact a.2 _ _ (fun y h => a'.1 _ y (Finset.disjoint_left.1 d h)) x m
    · rw [a.1 _ x m]
      by_cases m' : x ∈ J
      · exact a'.2 _ _ (fun y h => (a.1 _ y (Finset.disjoint_right.1 d h)).symm) x m'
      · rw [a'.1 _ x m', a'.1 _ x m', a.1 _ x m])
theorem two : ∀ᶠ j in c.UU, 2 ≤ l ^ c.ν j := by
  filter_upwards [c.ν_eq, c.Q_top.eventually_ge_atTop 2] with j N Q
  have := (Q.trans (Nat.le_self_pow (by have := c.CE.2.2.2; omega) _)).trans N.1
  rw [mul_comm, pow_mul] at this
  exact by_contra fun z => absurd (this.trans (Nat.pow_le_pow_left (show _ ≤ 1 by omega) 2)) (by simp)
theorem π_rn (two : 2 ≤ l ^ c.ν j) (h : (c.AffineMapsAtLevel j)ˣ) {I : Finset Name} (m₁ : ∀ y, nm (l ^ c.ν j) (c.nl j (.inl y)) ∈ I)
    (m : h.1.b = 0 ∨ (∀ y, nm (c.μ' j) (c.nl j (.inr y)) ∈ I) ∧ ∀ y, nm (c.μ () j) (c.nc j y) ∈ I) : Renaming (c.π j h).1 I := by
  refine rn_iff.2 ⟨fun ω x u => (c.π_eq j h ω).2 x fun y e => u (e ▸ m₁ y), fun ω ω' z x mx => ?_⟩
  by_cases u : ∃ y, x = nm (l ^ c.ν j) (c.nl j (.inl y))
  · obtain ⟨y, rfl⟩ := u
    refine coord_inj two (congrFun ((c.π_eq j h ω).1.trans (Eq.trans ?_ (c.π_eq j h ω').1.symm)) y)
    rcases m with m | m
    · simp only [Aff.app, m, zero_mulVec, JetTheory.coord, z _ (m₁ _)]
    · simp only [Rc.ξ, iv, JetTheory.coord, z _ (m₁ _), z _ (m.1 _), z _ (m.2 _)]
  · rw [(c.π_eq j h ω).2 x (not_exists.1 u), (c.π_eq j h ω').2 x (not_exists.1 u), z x mx]
theorem shortName_mem_base (y) : nm (c.μ' j) (c.nl j (.inr y)) ∈ c.Base j := Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ y)))
theorem π_base : ∀ᶠ j in c.UU, ∀ h, Renaming (c.π j h).1 (c.Base j) := two.mono fun _ t h => π_rn t h
  (fun y => Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ y))))
  (.inr ⟨shortName_mem_base, fun y => Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ y))⟩)
theorem letter_name_mem_base (y) : nm (l ^ c.ν j) (c.nl j (.inl y)) ∈ c.Bas j := Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ y))
theorem π_θ : ∀ᶠ j in c.UU, ∀ σ, Renaming (c.π j (PeriodBoundGradedLattices.unitOrOne₂ (θ j σ))).1 (c.Bas j) := two.mono fun _ t σ => π_rn t _ letter_name_mem_base (.inl (by rw [coe_toUnit_of_isUnit (θ_unit _ _)]; rfl))
theorem short_name_notMem_base (y) : nm (c.μ' j) (c.nl j (.inr y)) ∉ c.Bas j := fun h => by
  rcases Finset.mem_union.1 h with h | h <;> obtain ⟨x, -, e⟩ := Finset.mem_image.1 h
  · exact Sum.inl_ne_inr ((c.nl j).injective (congrArg Prod.snd e))
  · exact c.nl_ne_nc j _ _ (congrArg Prod.snd e).symm
theorem levelMap_dependsOn (N : ℕ → ℕ) : DependsOn (fun ω α => letterCount₂ (c := c) N (Uz δ) j α ω) (c.Bas j : Set Name) := fun _ _ z => funext fun _ => by
  simp only [letterCount₂, LetterResidueMap, JetTheory.coord, z _ (letter_name_mem_base _)]
theorem smallness_lemma (N : ℕ → ℕ) {Γ : ℕ → Type} (t : ∀ j, _ → Γ j) : ∀ᶠ j in c.UU, Loc (fun ω => t j fun α => letterCount₂ (c := c) N (Uz δ) j α ω) ∧
    JetTheory.H (fun ω => t j fun α => letterCount₂ (c := c) N (Uz δ) j α ω) ≤ (card ((Uz δ).σ g δ) * (3 * c.lam) : ℕ) * c.lg j := c.ν_eq.mono fun j e => by
  have a : Loc fun ω => t j fun α => letterCount₂ (c := c) N (Uz δ) j α ω := ⟨_, fun _ _ z => congrArg _ (levelMap_dependsOn N z)⟩
  refine ⟨a, (Ca.H_le_log a (m := c.Q j ^ (card ((Uz δ).σ g δ) * (3 * c.lam))) ?_).trans_eq (by rw [Nat.cast_pow, Real.log_pow]; rfl)⟩
  refine (Set.ncard_le_ncard (t := (fun z : (Uz δ).σ g δ → c.Zn j => t j fun α => (z α).val % N j) '' Set.univ) ?_).trans ((Set.ncard_image_le).trans ?_)
  · rintro _ ⟨ω, rfl⟩; exact ⟨_, trivial, rfl⟩
  · rw [Set.ncard_univ, Nat.card_fun, Nat.card_zmod, Nat.card_eq_fintype_card, pow_mul']
    exact Nat.pow_le_pow_left e.2.1 _
theorem val_mod {M N : ℕ} [NeZero M] (d : N ∣ M) {x y : ZMod M} : x.val % N = y.val % N ↔ ZMod.castHom d (ZMod N) x = ZMod.castHom d (ZMod N) y := by
  rw [ZMod.castHom_apply, ZMod.castHom_apply, ZMod.cast_eq_val, ZMod.cast_eq_val, ZMod.natCast_eq_natCast_iff']
theorem letter_value_action_eq_mulVec_add (h : (c.AffineMapsAtLevel j)ˣ) (ω) : ∃ ξ, ∀ x, c.LetterResidueMap j x ((c.π j h).1 ω) = (h.1.a *ᵥ (c.LetterResidueMap j · ω) + h.1.b *ᵥ ξ) x := ⟨_, congrFun (c.π_eq j h ω).1⟩
theorem isUnit_translation (i σ v) : IsUnit (trs (c := c) (j := j) i σ v) := (Aff.tr _).isUnit
theorem cast_tr {M N : ℕ} (d : N ∣ M) {L C σ : Type} [Fintype L] [DecidableEq L] [Fintype C] [DecidableEq C] [Fintype σ] (t : Matrix L L (ZMod M)) (f : σ → L) (i : C)
    (v : σ → ZMod M) (z ξ x) : ZMod.castHom d (ZMod N) (((1 : Matrix L L (ZMod M)) *ᵥ z + (t * ∑ α, single (f α) i ((N • v) α)) *ᵥ ξ) x) = ZMod.castHom d (ZMod N) (z x) := by
  rw [show ∑ α, single (f α) i ((N • v) α) = N • ∑ α, single (f α) i (v α) by rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun α _ => (smul_single N (f α) i (v α)).symm,
    Matrix.mul_smul, one_mulVec, smul_mulVec, Pi.add_apply, map_add, Pi.smul_apply, map_nsmul, nsmul_eq_mul, ZMod.natCast_self, zero_mul, add_zero]
theorem levelMap_translation {N : ℕ → ℕ} (d : N j ∣ l ^ c.ν j) (i σ v ω α) :
    letterCount₂ (c := c) N (Uz δ) j α ((c.π j (PeriodBoundGradedLattices.unitOrOne₂ (trs i σ (N j • v)))).1 ω) = letterCount₂ (c := c) N (Uz δ) j α ω := by
  obtain ⟨ξ, e⟩ := letter_value_action_eq_mulVec_add (PeriodBoundGradedLattices.unitOrOne₂ (trs i σ (N j • v))) ω
  rw [letterCount₂, letterCount₂, val_mod d, e, coe_toUnit_of_isUnit (isUnit_translation _ _ _)]
  exact cast_tr d _ _ _ v _ _ _
theorem levelMap_theta_congr {N : ℕ → ℕ} (d : N j ∣ l ^ c.ν j) (σ) {ω ω'} (h : ∀ α, letterCount₂ (c := c) N (Uz δ) j α ω = letterCount₂ (c := c) N (Uz δ) j α ω') (α) :
    letterCount₂ (c := c) N (Uz δ) j α ((c.π j (PeriodBoundGradedLattices.unitOrOne₂ (θ j σ))).1 ω) = letterCount₂ (c := c) N (Uz δ) j α ((c.π j (PeriodBoundGradedLattices.unitOrOne₂ (θ j σ))).1 ω') := by
  obtain ⟨ξ, e⟩ := letter_value_action_eq_mulVec_add (PeriodBoundGradedLattices.unitOrOne₂ (θ j σ)) ω
  obtain ⟨ξ', e'⟩ := letter_value_action_eq_mulVec_add (PeriodBoundGradedLattices.unitOrOne₂ (θ j σ)) ω'
  rw [letterCount₂, letterCount₂, val_mod d, e, e', coe_toUnit_of_isUnit (θ_unit _ _), show (θ j σ).b = 0 from rfl]
  simp only [zero_mulVec, add_zero, mulVec, dotProduct, map_sum, map_mul]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases z : (θ j σ).a ((Uz δ).at _ α) x = 0
  · rw [z, map_zero, zero_mul, zero_mul]
  · have := Ca.tens_ne (y := Uz δ) z
    obtain ⟨β, rfl⟩ : ∃ β, x = (Uz δ).at _ β := ⟨⟨x.1, this.2.1 α.2⟩, Prod.ext rfl this.1.symm⟩
    exact congrArg _ ((val_mod d).1 (h _))
abbrev th (σ : (c.X j).G) : c.AffineMapsAtLevel j := θ j ((c.eG j).symm σ)
theorem th_mul (σ σ' : (c.X j).G) : th σ * th σ' = th (σ' * σ) := by
  simp only [θ, ← tens_mul, Equiv.apply_symm_apply, _root_.mul_inv_rev, map_mul, mul_comm ((c.X j).χ σ)]
theorem th_one : th (1 : (c.X j).G) = 1 := by simp only [θ, Equiv.apply_symm_apply, inv_one, map_one, tens_one]
theorem th_inv (σ : (c.X j).G) : PeriodBoundGradedLattices.unitOrOne₂ (th σ) * PeriodBoundGradedLattices.unitOrOne₂ (th σ⁻¹) = 1 :=
  Units.ext (by rw [Units.val_mul, coe_toUnit_of_isUnit (θ_unit _ _), coe_toUnit_of_isUnit (θ_unit _ _), th_mul, inv_mul_cancel, th_one]; rfl)
theorem translation_mul_comm_conj (i) (σ : (c.X j).G) (v) : PeriodBoundGradedLattices.unitOrOne₂ (trs i σ v) * PeriodBoundGradedLattices.unitOrOne₂ (th σ) = PeriodBoundGradedLattices.unitOrOne₂ (th σ) * PeriodBoundGradedLattices.unitOrOne₂ (trs i 1 v) := toUnit_semiconj (θ_unit _ _) (by
  have : trs (c := c) i (1 : (c.X j).G) v = ⟨1, ∑ α, single ((Uz δ).at _ α) (false, Fin.ofNat _ i) (v α)⟩ := by
    rw [trs, show θ j _ = 1 from th_one]; exact congrArg _ (Matrix.one_mul _)
  rw [this]
  exact Aff.ext ((one_mul _).trans (mul_one _).symm) ((congrArg (· + _) (Matrix.one_mul _)).trans (add_comm _ _)))
def rtE (h : c.AffineMapsAtLevel j) : Equiv.Perm (c.F₁.ι j) := ((c.eF j).trans ((Equiv.mulRight (PeriodBoundGradedLattices.unitOrOne₂ h)).trans (c.eF j).symm)).prodCongr (.refl _)
theorem right_translate_eq_mul (h : c.AffineMapsAtLevel j) (x) : c.eF j (rtE h x).1 = c.eF j x.1 * PeriodBoundGradedLattices.unitOrOne₂ h := Equiv.apply_symm_apply _ _
theorem letter_perm_ext {e e' : Equiv.Perm (c.F₁.ι j)} (h : ∀ x, c.eF j (e x).1 = c.eF j (e' x).1) : e = e' := Equiv.ext fun x => Prod.ext ((c.eF j).injective (h x)) rfl

end TranscendenceDegreeOne.E.Fsp
