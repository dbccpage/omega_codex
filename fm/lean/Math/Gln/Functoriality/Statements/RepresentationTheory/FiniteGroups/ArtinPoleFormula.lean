import Gln.Functoriality.Statements.Statements.Cuspidality.PrimeBaseChange
import Gln.ForMathlib.Compatibility.Lemmas
import Gln.Functoriality.SmallRank.GaloisRepresentations.WeilDeligne.Statement
section
open NumberField IsDedekindDomain Filter RamanujanSelberg CyclicBaseChange
open scoped Classical Pointwise
noncomputable section
namespace TransferCuspidality.ArtinPoleGroupLemmas
section
variable {G : Type} [Group G] [Fintype G]

theorem sum_coset (H : Subgroup G) (f : G → ℂ) (hf : ∀ x, ∀ h ∈ H, f (x * h) = f x) :
    ∑ x, f x = Nat.card H * ∑ q : G ⧸ H, f q.out := by
  have hb : Function.Bijective (fun p : (G ⧸ H) × H => p.1.out * (p.2 : G)) := by
    constructor
    · rintro ⟨q, h⟩ ⟨q', h'⟩ e
      simp only at e
      have hq : q = q' := by
        have := congrArg (fun y : G => (y : G ⧸ H)) e
        simp only [QuotientGroup.mk_mul_of_mem _ h.2, QuotientGroup.mk_mul_of_mem _ h'.2,
          QuotientGroup.out_eq'] at this
        exact this
      subst hq
      simp only [Prod.mk.injEq, true_and]
      exact Subtype.ext (mul_left_cancel e)
    · intro x
      obtain ⟨h, hh⟩ := QuotientGroup.mk_out_eq_mul H x
      refine ⟨((x : G ⧸ H), h⁻¹), ?_⟩
      simp [hh]
  rw [← Function.Bijective.sum_comp hb, Fintype.sum_prod_type]
  simp only [fun (q : G ⧸ H) (h : H) => hf q.out h h.2]
  rw [Finset.mul_sum]
  simp [Finset.sum_const, Finset.card_univ, Nat.card_eq_fintype_card]

omit [Fintype G] in
theorem sum_single {Y : Type} [Fintype Y] (H : Subgroup G) (e : H ≃ Y) (r : Y → G) (hr : ∀ h, r (e h) = h)
    (φ : Y → ℂ) (z : G) :
    ∑ y, (if r y = z then φ y else 0) = if hz : z ∈ H then φ (e ⟨z, hz⟩) else 0 := by
  split_ifs with hz
  · rw [Finset.sum_eq_single (e ⟨z, hz⟩)]
    · simp [hr]
    · intro b _ hb
      rw [if_neg]
      intro e'
      apply hb
      rw [← e.apply_symm_apply b]
      congr 1
      apply Subtype.ext
      show ((e.symm b : H) : G) = z
      rw [← e', ← hr (e.symm b), e.apply_symm_apply]
    · simp
  · apply Finset.sum_eq_zero
    intro y _
    rw [if_neg]
    intro e'
    apply hz
    rw [← e', ← e.apply_symm_apply y, hr]
    exact (e.symm y).2

theorem indChar_eq (H : Subgroup G) (χ : H →* ℂˣ) (g : G) :
    SymmetricPowerDeduction.indChar H χ g = (Nat.card H : ℂ)⁻¹ * ∑ x, (if h : x⁻¹ * g * x ∈ H then (χ ⟨_, h⟩ : ℂ) else 0) := by
  have hf : ∀ x, ∀ h ∈ H, (fun x : G => if h : x⁻¹ * g * x ∈ H then (χ ⟨_, h⟩ : ℂ) else 0) (x * h) =
      (fun x : G => if h : x⁻¹ * g * x ∈ H then (χ ⟨_, h⟩ : ℂ) else 0) x := by
    intro x h hh
    have e1 : (x * h)⁻¹ * g * (x * h) = h⁻¹ * (x⁻¹ * g * x) * h := by group
    simp only [e1]
    by_cases hm : x⁻¹ * g * x ∈ H
    · have hm' : h⁻¹ * (x⁻¹ * g * x) * h ∈ H := H.mul_mem (H.mul_mem (H.inv_mem hh) hm) hh
      rw [dif_pos hm', dif_pos hm]
      have : (⟨h⁻¹ * (x⁻¹ * g * x) * h, hm'⟩ : H) = (⟨h, hh⟩ : H)⁻¹ * ⟨_, hm⟩ * ⟨h, hh⟩ := rfl
      rw [this]
      congr 1
      simp only [map_mul, map_inv]
      rw [mul_comm (χ ⟨h, hh⟩)⁻¹, inv_mul_cancel_right]
    · have hm' : h⁻¹ * (x⁻¹ * g * x) * h ∉ H := fun hc => hm (by
        have := H.mul_mem (H.mul_mem hh hc) (H.inv_mem hh); simpa [mul_assoc] using this)
      rw [dif_neg hm', dif_neg hm]
  rw [sum_coset H _ hf, SymmetricPowerDeduction.indChar, finsum_eq_sum_of_fintype]
  have : (Nat.card H : ℂ) ≠ 0 := by exact_mod_cast Nat.card_pos.ne'
  rw [← mul_assoc, inv_mul_cancel₀ this, one_mul]

theorem sum_indChar (H : Subgroup G) (χ : H →* ℂˣ) :
    ∑ g, SymmetricPowerDeduction.indChar H χ g = Nat.card G * (if χ = 1 then 1 else 0) := by
  simp_rw [indChar_eq]
  rw [← Finset.mul_sum, Finset.sum_comm]
  have hc : ∀ x : G, ∑ g, (if h : x⁻¹ * g * x ∈ H then (χ ⟨_, h⟩ : ℂ) else 0) =
      ∑ g, (if h : g ∈ H then (χ ⟨g, h⟩ : ℂ) else 0) := fun x =>
    Fintype.sum_equiv (MulAut.conj x⁻¹).toEquiv _ _ (fun g => by
      simp only [MulEquiv.toEquiv_eq_coe, MulEquiv.coe_toEquiv, MulAut.conj_apply, inv_inv])
  simp_rw [hc]
  have hs : ∑ g, (if h : g ∈ H then (χ ⟨g, h⟩ : ℂ) else 0) = ∑ h : H, (χ h : ℂ) := by
    rw [show (∑ g, (if h : g ∈ H then (χ ⟨g, h⟩ : ℂ) else 0)) = ∑ g, ∑ y : H, (if (y : G) = g then (χ y : ℂ) else 0) from
      Finset.sum_congr rfl (fun g _ => (sum_single H (Equiv.refl H) (fun y : H => (y : G)) (fun _ => rfl)
        (fun y => (χ y : ℂ)) g).symm)]
    rw [Finset.sum_comm]
    simp
  have hu : ∑ h : H, (χ h : ℂ) = ((if (Units.coeHom ℂ).comp χ = 1 then Fintype.card H else 0 : ℕ) : ℂ) :=
    sum_hom_units ((Units.coeHom ℂ).comp χ)
  have he : ((Units.coeHom ℂ).comp χ = 1) ↔ χ = 1 := by
    constructor
    · intro e; ext y; exact congrArg (fun f => f y) e
    · intro e; subst e; ext y; simp
  rw [hs, hu, Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card]
  have : (Nat.card H : ℂ) ≠ 0 := by exact_mod_cast Nat.card_pos.ne'
  by_cases h1 : χ = 1
  · rw [if_pos (he.2 h1), if_pos h1]; field_simp; rw [nsmul_eq_mul]; ring
  · rw [if_neg (fun e => h1 (he.1 e)), if_neg h1]; simp
end
end TransferCuspidality.ArtinPoleGroupLemmas
end
end
section
open NumberField IsDedekindDomain Filter RamanujanSelberg CyclicBaseChange
open scoped Classical Pointwise
noncomputable section
namespace TransferCuspidality.ArtinPoleGroupLemmas
section
variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]

theorem restrictScalars_subgroupEquivAlgEquiv (Hs : Subgroup Gal(L/F)) (h : Hs) :
    (IntermediateField.subgroupEquivAlgEquiv Hs h).restrictScalars F = (h : Gal(L/F)) := by
  ext x; rfl

theorem ind_fn [IsGalois F L] (Hs : Subgroup Gal(L/F)) (θ : Gal(L/IntermediateField.fixedField Hs) → ℂ) (g : Gal(L/F)) :
    (Module.finrank (IntermediateField.fixedField Hs) L : ℂ)⁻¹ * ∑ x : Gal(L/F), ∑ y : Gal(L/IntermediateField.fixedField Hs),
      (if y.restrictScalars F = x⁻¹ * g * x then θ y else 0) =
    (Nat.card Hs : ℂ)⁻¹ * ∑ x, (if h : x⁻¹ * g * x ∈ Hs then θ (IntermediateField.subgroupEquivAlgEquiv Hs ⟨_, h⟩) else 0) := by
  rw [IntermediateField.finrank_fixedField_eq_card]
  congr 1
  refine Finset.sum_congr rfl (fun x _ => ?_)
  exact sum_single Hs (IntermediateField.subgroupEquivAlgEquiv Hs).toEquiv (fun y => y.restrictScalars F)
    (fun h => restrictScalars_subgroupEquivAlgEquiv Hs h) θ _
end

section
variable (kit : CuspidalityInputs) {K : Type} [Field K] [NumberField K]
include kit

theorem aut_triv : Aut (triv : Fam K) := (kit.dec K).ofCusp _ (kit.ops K).1

theorem hom_sing_triv (c : Pl K → ℂ) : hom (sing c) triv = sing c := by
  rw [(kit.l0 K).homE, (kit.l0 K).dual1, (kit.l0 K).comm, (kit.l0 K).oneL]

theorem pole_sing (c : Pl K → ℂ) (hc : IsUnitaryHeckeCharacter₂ c) : Pole (sing c) (if Iso (sing c) triv then 1 else 0) := by
  have h := (kit.pr K).pole (sing c) triv ((kit.dec K).ofCusp _ hc) (aut_triv kit)
  rw [hom_sing_triv kit, (kit.pr K).cusp (sing c) triv hc (kit.ops K).1] at h
  exact h

theorem pole_triv : Pole (triv : Fam K) 1 := by
  have h := pole_sing kit (fun _ => 1) (kit.ops K).1
  have e : (sing fun _ => (1 : ℂ) : Fam K) = triv := rfl
  rw [e, if_pos ((kit.l0 K).refl _)] at h
  exact h

theorem pole_nsmul (n : ℕ) : Pole (n • (triv : Fam K)) n := by
  induction n with
  | zero => rw [zero_nsmul]; exact (kit.poleOrderCalculus₂ K).2.2.2.1
  | succ n ih => rw [succ_nsmul]; exact (kit.poleOrderCalculus₂ K).2.2.1 _ _ _ _ ih (pole_triv kit)

theorem match_pow_triv (h0 : ClassFunctionMatching) {L : Type} [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
    (θ : Gal(L/K) → ℂ) (hθ : MatchesFrobeniusPowers θ triv) (j : ℕ) : MatchesFrobeniusPowers (fun g => θ g ^ j) triv := by
  induction j with
  | zero => simp only [pow_zero]; exact (h0 K L ‹_›).one
  | succ j ih =>
    have := (h0 K L ‹_›).mul _ _ _ _ ih hθ
    rw [(kit.l0 K).oneL] at this
    convert this using 1
    funext g; simp [pow_succ]

theorem match_geom_sum_nsmul_triv (h0 : ClassFunctionMatching) {L : Type} [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
    (θ : Gal(L/K) → ℂ) (hθ : MatchesFrobeniusPowers θ triv) (n : ℕ) :
    MatchesFrobeniusPowers (fun g => ∑ j ∈ Finset.range n, θ g ^ j) (n • (triv : Fam K)) := by
  induction n with
  | zero => simp only [Finset.range_zero, Finset.sum_empty, zero_nsmul]; exact (h0 K L ‹_›).zero
  | succ n ih =>
    have := (h0 K L ‹_›).add _ _ _ _ ih (match_pow_triv kit h0 θ hθ n)
    rw [succ_nsmul]
    convert this using 1
    funext g; simp [Finset.sum_range_succ]

omit kit in
theorem geom_chr {L : Type} [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
    (χ : Gal(L/K) →* ℂˣ) (g : Gal(L/K)) :
    (Nat.card χ.ker : ℂ)⁻¹ * ∑ x : Gal(L/K), (if _h : x⁻¹ * g * x ∈ χ.ker then (1 : ℂ) else 0) =
      ∑ j ∈ Finset.range χ.ker.index, (χ g : ℂ) ^ j := by
  have hx : ∀ x, (χ x)⁻¹ * χ g * χ x = χ g := fun x => by rw [mul_comm (χ x)⁻¹, inv_mul_cancel_right]
  have hs : ∀ x, (if _h : x⁻¹ * g * x ∈ χ.ker then (1 : ℂ) else 0) = if χ g = 1 then 1 else 0 := fun x => by
    simp only [dite_eq_ite, MonoidHom.mem_ker, map_mul, map_inv, hx]
  rw [Finset.sum_congr rfl (fun x _ => hs x), Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card]
  have hk : (Nat.card χ.ker : ℂ) ≠ 0 := by exact_mod_cast Nat.card_pos.ne'
  have hci : (Nat.card χ.ker : ℂ) * χ.ker.index = Nat.card Gal(L/K) := by exact_mod_cast χ.ker.card_mul_index
  by_cases hg : χ g = 1
  · simp only [hg, if_true, Units.val_one, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    rw [← hci]; field_simp
  · simp only [hg, if_false, smul_zero, mul_zero]
    have hne : (χ g : ℂ) ≠ 1 := fun e => hg (Units.val_eq_one.1 e)
    have hp : (χ g) ^ χ.ker.index = 1 := by
      rw [Subgroup.index_ker]
      have := congrArg Subtype.val (pow_card_eq_one' (x := (⟨χ g, g, rfl⟩ : χ.range)))
      simpa using this
    rw [geom_sum_eq hne, ← Units.val_pow_eq_pow_val, hp]
    simp

theorem crit (h0 : ClassFunctionMatching) (h1 : MatchingFunctoriality) {L : Type} [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
    (χ : Gal(L/K) →* ℂˣ) (c : Pl K → ℂ) (hc : MatchesFrobeniusPowers (fun g => (χ g : ℂ)) (sing c)) :
    Iso (sing c) triv ↔ χ = 1 := by
  have M0 := h0 K L ‹_›
  constructor
  · intro hI
    have hθ : MatchesFrobeniusPowers (fun g => (χ g : ℂ)) triv := (M0.uniq _ _ _ hc).2 hI
    have hM := (h1 K (IntermediateField.fixedField χ.ker) L ‹_›).2.1 (fun _ => (1 : ℂ)) triv (fun _ _ => rfl)
      (h0 (IntermediateField.fixedField χ.ker) L inferInstance).one
    have hfun : (fun g : Gal(L/K) => (Module.finrank (IntermediateField.fixedField χ.ker) L : ℂ)⁻¹ *
        ∑ x : Gal(L/K), ∑ y : Gal(L/IntermediateField.fixedField χ.ker),
        (if y.restrictScalars K = x⁻¹ * g * x then (fun _ => (1 : ℂ)) y else 0)) =
        fun g => ∑ j ∈ Finset.range χ.ker.index, (χ g : ℂ) ^ j := by
      funext g
      rw [ind_fn]
      convert geom_chr χ g
    rw [hfun] at hM
    have hiso := (M0.uniq _ _ _ hM).1 (match_geom_sum_nsmul_triv kit h0 _ hθ χ.ker.index)
    have p1 : Pole (automorphicInductionSatake K (triv : Fam (IntermediateField.fixedField χ.ker))) 1 := kit.grp K _ _ _ (pole_triv kit)
    have p2 := (kit.poleOrderCalculus₂ K).2.1 _ _ _ hiso p1
    have hd1 : χ.ker.index = 1 := ((kit.poleOrderCalculus₂ K).1 _ _ _ p2 (pole_nsmul kit _)).symm
    have htop : χ.ker = ⊤ := Subgroup.index_eq_one.1 hd1
    refine MonoidHom.ext fun g => ?_
    have : g ∈ χ.ker := htop ▸ Subgroup.mem_top g
    rw [MonoidHom.one_apply]
    exact MonoidHom.mem_ker.1 this
  · intro e
    subst e
    have h1' : MatchesFrobeniusPowers (1 : Gal(L/K) → ℂ) (sing c) := by
      convert hc using 1
      skip
    exact (kit.l0 K).symm _ _ ((M0.uniq _ _ _ M0.one).1 h1')
end
end TransferCuspidality.ArtinPoleGroupLemmas
end
end
section
open NumberField IsDedekindDomain Filter RamanujanSelberg CyclicBaseChange
open scoped Classical Pointwise
noncomputable section
namespace TransferCuspidality.ArtinPoleGroupLemmas
section
variable (kit : CuspidalityInputs) (h0 : ClassFunctionMatching) {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]
  [IsGalois F L]

include h0 in
theorem match_nsmul (θ : Gal(L/F) → ℂ) (b : Fam F) (hb : MatchesFrobeniusPowers θ b) (n : ℕ) :
    MatchesFrobeniusPowers (fun g => (n : ℂ) * θ g) (n • b) := by
  induction n with
  | zero => simp only [Nat.cast_zero, zero_mul, zero_nsmul]; exact (h0 F L ‹_›).zero
  | succ n ih =>
    rw [succ_nsmul]
    convert (h0 F L ‹_›).add _ _ _ _ ih hb using 1
    funext g; simp; ring

include h0 in
theorem match_sum₂ {I : Type} [Fintype I] (θ : I → Gal(L/F) → ℂ) (b : I → Fam F) (hb : ∀ i, MatchesFrobeniusPowers (θ i) (b i)) :
    MatchesFrobeniusPowers (fun g => ∑ i, θ i g) (∑ i, b i) := by
  have key : ∀ s : Finset I, MatchesFrobeniusPowers (fun g => ∑ i ∈ s, θ i g) (∑ i ∈ s, b i) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp only [Finset.sum_empty]; exact (h0 F L ‹_›).zero
    | insert j s hj ih =>
      rw [Finset.sum_insert hj]
      convert (h0 F L ‹_›).add _ _ _ _ (hb j) ih using 1
      funext g; simp [Finset.sum_insert hj]
  exact key Finset.univ
end

section
variable (kit : CuspidalityInputs) {F : Type} [Field F] [NumberField F]
include kit

theorem pole_nsmul' (b : Fam F) (k : ℕ) (hb : Pole b k) (n : ℕ) : Pole (n • b) (n * k) := by
  induction n with
  | zero => simp only [zero_nsmul, zero_mul]; exact (kit.poleOrderCalculus₂ F).2.2.2.1
  | succ n ih => rw [succ_nsmul, Nat.succ_mul]; exact (kit.poleOrderCalculus₂ F).2.2.1 _ _ _ _ ih hb

theorem pole_sum {I : Type} [Fintype I] (b : I → Fam F) (k : I → ℕ) (hb : ∀ i, Pole (b i) (k i)) :
    Pole (∑ i, b i) (∑ i, k i) := by
  have key : ∀ s : Finset I, Pole (∑ i ∈ s, b i) (∑ i ∈ s, k i) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp only [Finset.sum_empty]; exact (kit.poleOrderCalculus₂ F).2.2.2.1
    | insert j s hj ih =>
      rw [Finset.sum_insert hj, Finset.sum_insert hj]
      exact (kit.poleOrderCalculus₂ F).2.2.1 _ _ _ _ (hb j) ih
  exact key Finset.univ
end

end TransferCuspidality.ArtinPoleGroupLemmas
end
end
section
open NumberField IsDedekindDomain Filter RamanujanSelberg CyclicBaseChange
open scoped Classical Pointwise Kronecker
noncomputable section
namespace TransferCuspidality.ArtinPoleGroupLemmas
section
variable (kit : CuspidalityInputs) (h0 : ClassFunctionMatching) (h1 : MatchingFunctoriality) {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L]
  [Algebra F L] [IsGalois F L]

def fixedFieldCharacter (Hs : Subgroup Gal(L/F)) (χ : Hs →* ℂˣ) : Gal(L/IntermediateField.fixedField Hs) →* ℂˣ :=
  χ.comp (IntermediateField.subgroupEquivAlgEquiv Hs).symm.toMonoidHom

omit [IsGalois F L] in
theorem fixedFieldCharacter_eq_one_iff (Hs : Subgroup Gal(L/F)) (χ : Hs →* ℂˣ) : fixedFieldCharacter Hs χ = 1 ↔ χ = 1 := by
  constructor
  · intro e
    refine MonoidHom.ext fun h => ?_
    have := congrArg (fun f => f (IntermediateField.subgroupEquivAlgEquiv Hs h)) e
    simpa [fixedFieldCharacter] using this
  · intro e; subst e; rfl

include h1 in
theorem match_indChar_ai (Hs : Subgroup Gal(L/F)) (χ : Hs →* ℂˣ) (c : Pl (IntermediateField.fixedField Hs) → ℂ)
    (hc : MatchesFrobeniusPowers (fun g => (fixedFieldCharacter Hs χ g : ℂ)) (sing c)) : MatchesFrobeniusPowers (SymmetricPowerDeduction.indChar Hs χ) (automorphicInductionSatake F (sing c)) := by
  have hcl : ∀ x g, (fixedFieldCharacter Hs χ (x * g * x⁻¹) : ℂ) = fixedFieldCharacter Hs χ g := fun x g => by
    rw [map_mul, map_mul, map_inv, mul_comm (fixedFieldCharacter Hs χ x), mul_inv_cancel_right]
  have h := (h1 F (IntermediateField.fixedField Hs) L ‹_›).2.1 _ (sing c) hcl hc
  convert h using 1
  funext g
  rw [ind_fn, indChar_eq]
  congr 1

include kit h0 h1 in
theorem ind_pole (Hs : Subgroup Gal(L/F)) (χ : Hs →* ℂˣ) (c : Pl (IntermediateField.fixedField Hs) → ℂ)
    (hC : IsUnitaryHeckeCharacter₂ c) (hc : MatchesFrobeniusPowers (fun g => (fixedFieldCharacter Hs χ g : ℂ)) (sing c)) :
    Pole (automorphicInductionSatake F (sing c)) (if χ = 1 then 1 else 0) := by
  have hp := pole_sing kit c hC
  have hiff := (crit kit h0 h1 (fixedFieldCharacter Hs χ) c hc).trans (fixedFieldCharacter_eq_one_iff Hs χ)
  have : (if Iso (sing c) triv then 1 else 0) = (if χ = 1 then 1 else 0) := by
    by_cases h : χ = 1
    · rw [if_pos (hiff.2 h), if_pos h]
    · rw [if_neg (fun e => h (hiff.1 e)), if_neg h]
  rw [this] at hp
  exact kit.grp F _ _ _ hp
end

theorem trace_reindex {m n : Type} [Fintype m] [Fintype n] (e : m ≃ n) (A : Matrix m m ℂ) :
    (Matrix.reindex e e A).trace = A.trace := by
  simp only [Matrix.trace, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.diag_apply]
  exact Equiv.sum_comp e.symm (fun j => A j j)
end TransferCuspidality.ArtinPoleGroupLemmas

namespace TransferCuspidality
theorem artin_poleOrder_eq_dim_invariants : TransferCuspidality.CuspidalityInputs → TransferCuspidality.ClassFunctionMatching → TransferCuspidality.MatchingFunctoriality → TransferCuspidality.FiniteGaloisCharacterReciprocity → TransferCuspidality.ArtinPoleOrderFormula := by
  intro kit h0 h1 hR F L _ _ _ _ _ hG N ρ x m hx hp
  obtain ⟨I, hI, mc, H, χ, hB⟩ := WeilDeligneTheory.brauer Gal(L/F) N ((Units.coeHom _).comp ρ)
  have hB' : ∀ g, trc ρ g = ∑ i, (mc i : ℂ) * SymmetricPowerDeduction.indChar (H i) (χ i) g := fun g => by
    rw [hB g]; rfl
  have hex : ∀ i, ∃ c : Pl (IntermediateField.fixedField (H i)) → ℂ, IsUnitaryHeckeCharacter₂ c ∧
      MatchesFrobeniusPowers (fun g => (ArtinPoleGroupLemmas.fixedFieldCharacter (H i) (χ i) g : ℂ)) (sing c) := fun i =>
    hR _ L inferInstance (ArtinPoleGroupLemmas.fixedFieldCharacter (H i) (χ i))
  choose c hcC hcM using hex
  have M0 := h0 F L hG
  have hmi : ∀ i, (mc i : ℂ) = ((mc i).toNat : ℂ) - ((-mc i).toNat : ℂ) := fun i => by
    have : (mc i) = ((mc i).toNat : ℤ) - ((-mc i).toNat : ℤ) := by omega
    exact_mod_cast this
  have hind : ∀ i, MatchesFrobeniusPowers (SymmetricPowerDeduction.indChar (H i) (χ i)) (automorphicInductionSatake F (sing (c i))) := fun i =>
    ArtinPoleGroupLemmas.match_indChar_ai h1 _ _ _ (hcM i)
  have polarization_condition : ∀ i, Pole (automorphicInductionSatake F (sing (c i))) (if χ i = 1 then 1 else 0) := fun i =>
    ArtinPoleGroupLemmas.ind_pole kit h0 h1 _ _ _ (hcC i) (hcM i)
  have mA := ArtinPoleGroupLemmas.match_sum₂ h0 (fun i g => ((mc i).toNat : ℂ) * SymmetricPowerDeduction.indChar (H i) (χ i) g)
    (fun i => (mc i).toNat • automorphicInductionSatake F (sing (c i))) (fun i => ArtinPoleGroupLemmas.match_nsmul h0 _ _ (hind i) _)
  have mB := ArtinPoleGroupLemmas.match_sum₂ h0 (fun i g => ((-mc i).toNat : ℂ) * SymmetricPowerDeduction.indChar (H i) (χ i) g)
    (fun i => (-mc i).toNat • automorphicInductionSatake F (sing (c i))) (fun i => ArtinPoleGroupLemmas.match_nsmul h0 _ _ (hind i) _)
  have mxB := M0.add _ _ _ _ hx mB
  have hfun : trc ρ + (fun g => ∑ i, ((-mc i).toNat : ℂ) * SymmetricPowerDeduction.indChar (H i) (χ i) g) =
      fun g => ∑ i, ((mc i).toNat : ℂ) * SymmetricPowerDeduction.indChar (H i) (χ i) g := by
    funext g
    simp only [Pi.add_apply]
    rw [hB' g, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [hmi]; ring
  rw [hfun] at mxB
  have hiso := (M0.uniq _ _ _ mxB).1 mA
  have pB := ArtinPoleGroupLemmas.pole_sum kit _ _ (fun i => ArtinPoleGroupLemmas.pole_nsmul' kit _ _ (polarization_condition i) ((-mc i).toNat))
  have pA := ArtinPoleGroupLemmas.pole_sum kit _ _ (fun i => ArtinPoleGroupLemmas.pole_nsmul' kit _ _ (polarization_condition i) ((mc i).toNat))
  have pxB := (kit.poleOrderCalculus₂ F).2.2.1 _ _ _ _ hp pB
  have pA' := (kit.poleOrderCalculus₂ F).2.1 _ _ _ hiso pxB
  have heq := (kit.poleOrderCalculus₂ F).1 _ _ _ pA' pA
  have hsum : ∑ g, trc ρ g = ∑ i, (mc i : ℂ) * (Nat.card Gal(L/F) * (if χ i = 1 then 1 else 0)) := by
    simp_rw [hB']
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [← Finset.mul_sum, ArtinPoleGroupLemmas.sum_indChar]
  have hm : (m : ℂ) = ∑ i, (mc i : ℂ) * (if χ i = 1 then 1 else 0) := by
    have := congrArg (Nat.cast (R := ℂ)) heq
    push_cast at this
    simp_rw [hmi, sub_mul, Finset.sum_sub_distrib]
    linear_combination this
  rw [hsum, hm, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  ring

theorem artin_galoisType_pairing_formula : TransferCuspidality.CuspidalityInputs → TransferCuspidality.ClassFunctionMatching → TransferCuspidality.ArtinPoleOrderFormula → TransferCuspidality.ArtinGaloisTypePairing := by
  intro kit h0 hP F L _ _ _ _ _ hG N N' ρ ρ' a b ha hb hAa hAb
  have M0 := h0 F L hG
  let fm : Gal(L/F) →* Matrix (Fin (N * N')) (Fin (N * N')) ℂ :=
    { toFun := fun g => Matrix.reindexAlgEquiv ℂ ℂ finProdFinEquiv
        ((ρ g).val ⊗ₖ (ρ' g⁻¹).val.transpose)
      map_one' := by simp
      map_mul' := fun g h => by
        rw [← map_mul, ← Matrix.mul_kronecker_mul, mul_inv_rev, map_mul, map_mul, Units.val_mul,
          Units.val_mul, Matrix.transpose_mul] }
  have htr : ∀ g, trc fm.toHomUnits g = trc ρ g * trc ρ' g⁻¹ := fun g => by
    show (Matrix.reindexAlgEquiv ℂ ℂ finProdFinEquiv _).trace = _
    rw [Matrix.coe_reindexAlgEquiv, ArtinPoleGroupLemmas.trace_reindex, Matrix.trace_kronecker, Matrix.trace_transpose]
    rfl
  have hm : MatchesFrobeniusPowers (trc fm.toHomUnits) (hom a b) := by
    rw [(kit.l0 F).homE]
    have := M0.mul _ _ _ _ ha (M0.du N' ρ' b hb).1
    convert this using 1
    funext g; exact htr g
  have := hP F L hG _ fm.toHomUnits (hom a b) (homPoleOrder a b) hm ((kit.pr F).pole a b hAa hAb)
  rw [this]
  exact Finset.sum_congr rfl (fun g _ => htr g)
end TransferCuspidality

end
end
