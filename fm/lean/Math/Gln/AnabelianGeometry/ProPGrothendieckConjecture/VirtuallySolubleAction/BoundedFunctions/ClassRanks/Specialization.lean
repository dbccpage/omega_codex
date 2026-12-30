import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.BoundedFunctions.ClassRanks.ConjugateEigenvalues

noncomputable section
namespace ProPGrothendieck.VirtuallySolubleAction
open Function Polynomial MatrixRepresentation MonoidAlgebra
open scoped Classical
variable {Γ R₁ R₀ R Ω₁ Ω₀ Λ ι ι' : Type} [Monoid Γ] [CommRing R₁] [CommRing R₀] [CommRing R] [Field Ω₁] [Field Ω₀] [Fintype Λ] [Fintype ι] [Fintype ι'] [IsDomain R₁] [IsDomain R₀] [IsDomain R] [IsNoetherianRing R]
  [Algebra R₁ Ω₁] [FaithfulSMul R₁ Ω₁] [Algebra.IsAlgebraic R₁ Ω₁] [Algebra R₀ Ω₀] [FaithfulSMul R₀ Ω₀] [Algebra.IsAlgebraic R₀ Ω₀] [CharZero Ω₁] [CharZero Ω₀]
  {t : R} {φ : R₁ →+* R} {ψ : R₁ →+* R₀} {s : R₀ →+* R} (pt : Prime t) (iφ : Injective φ) (c1 : ∀ r, t ∣ φ r - s (ψ r)) (c2 : ∀ r, t ∣ s r → r = 0) {D₁ : Λ → R₁ → R₁} {D₀ : Λ → R₀ → R₀}
  (hD : ∀ a, ∃ D : R →+ R, isDerivationAlong₃ (.id R) D ∧ (∀ r, φ (D₁ a r) = D (φ r)) ∧ (∀ r, s (D₀ a r) = D (s r)) ∧ t ∣ D t) {E₁ : Λ → Ω₁ →+ Ω₁} {E₀ : Λ → Ω₀ →+ Ω₀}
  (e₁ : ∀ a, isDerivationAlong₃ (.id _) (E₁ a) ∧ ∀ r, E₁ a (algebraMap R₁ Ω₁ r) = algebraMap R₁ Ω₁ (D₁ a r)) (e₀ : ∀ a, isDerivationAlong₃ (.id _) (E₀ a) ∧ ∀ r, E₀ a (algebraMap R₀ Ω₀ r) = algebraMap R₀ Ω₀ (D₀ a r))
  {T : Γ → R₁} {ρ : ι → MatrixRepresentation Γ Ω₁} {ρ' : ι' → MatrixRepresentation Γ Ω₀} (I : ∀ j, (ρ j).IsAbsolutelyIrreducible₂) (I' : ∀ j, (ρ' j).IsAbsolutelyIrreducible₂) (h : algebraMap R₁ Ω₁ ∘ T = ∑ j, (ρ j).ch) (h' : algebraMap R₀ Ω₀ ∘ ψ ∘ T = ∑ j, (ρ' j).ch)
include pt iφ c1 c2 hD e₁ e₀ I I' h h'
theorem t0_s1 : ∃ (B Ω k : Type) (_ : CommRing B) (_ : Field Ω) (_ : Field k) (_ : IsAlgClosed Ω) (_ : IsAlgClosed k) (_ : CharZero Ω) (_ : CharZero k) (i : Ω₁ →+* Ω) (j : B →+* Ω) (f : R₁ →+* B) (π : B →+* k) (j₀ : Ω₀ →+* k)
    (σ : ι → MatrixRepresentation Γ B) (κ : ι → Type) (_ : ∀ i, Fintype (κ i)) (u : (Σ i, κ i) → ι'), Injective j ∧ j.comp f = i.comp (algebraMap _ _) ∧ π.comp f = j₀.comp ((algebraMap _ _).comp ψ) ∧ ∑ z, ((ρ' (u z)).mp j₀).ch = ∑ z, ((ρ' z).mp j₀).ch ∧
    ∀ a, ((σ a).mp j).ch = ((ρ a).mp i).ch ∧ ((σ a).mp π).ch = ∑ m, ((ρ' (u ⟨a, m⟩)).mp j₀).ch ∧ (¬ derivedCharacterRelation E₁ (ρ a).ch → ∀ m, ¬ derivedCharacterRelation E₀ (ρ' (u ⟨a, m⟩)).ch) := by
  obtain ⟨A, _, _, _, f, fi, mx, fd, fD⟩ := t0_loc pt
  have := (algebraMap R₀ Ω₀).charZero
  have c : ∀ n : ℕ, f t ∣ n → n = 0 := fun n o => Nat.cast_eq_zero.1 (c2 n (by simpa using (fd n).1 (by simpa using o)))
  have : CharZero A := charZero_of_inj_zero fun n o => c n (o ▸ dvd_zero _)
  have ai : Injective (algebraMap A (AlgebraicClosure (FractionRing A))) := (algebraMap (FractionRing A) _).injective.comp (IsFractionRing.injective A _)
  obtain ⟨i, hi⟩ := exists_ringHom_extension_of_isAlgClosed (Ω := Ω₁) (e := (algebraMap A _).comp (f.comp φ)) (ai.comp (fi.comp iφ))
  obtain ⟨F, ff, q⟩ := entries_mem_of_sum_character_mem fun a => (I a).mp i
  obtain ⟨B, _, _, _, _, _, j, n, ji, ja, n0, hn⟩ := t0_fin F ff
  have : FaithfulSMul A B := (faithfulSMul_iff_algebraMap_injective ..).2 (.of_comp (f := j) (by rwa [show j ∘ algebraMap A B = algebraMap A _ from funext ja]))
  obtain ⟨k, _, _, _, π, p0, pD⟩ := exists_logDerivation_extension_tame (B := B) ((map_ne_zero_iff _ fi).2 pt.ne_zero) mx c
  let f' := (algebraMap A B).comp (f.comp φ)
  let f₀ := (algebraMap A B).comp (f.comp s)
  have jf : ∀ r, j (f' r) = i (algebraMap _ _ r) := fun r => (ja _).trans (hi r).symm
  have sm : ∀ g, (∑ a, ((ρ a).mp i).ch) g = j (f' (T g)) := fun g => by rw [jf]; simp only [Finset.sum_apply, ch_mp_apply, ← map_sum]; rw [← Finset.sum_apply, ← h]; rfl
  choose σ hσ using fun a => t0_lt ji n0 ((ρ a).mp i) (q (j.range.toAddSubgroup.comap (.mulLeft (j n))) (fun x m g => show j n * _ ∈ j.range by rw [sm, ← mul_assoc]; exact mul_mem (hn x m) ⟨_, rfl⟩) a)
  obtain ⟨j₀, hj⟩ := exists_ringHom_extension_of_isAlgClosed (Ω := Ω₀) (e := π.comp f₀) ((injective_iff_map_eq_zero _).2 fun r o => c2 r ((fd _).1 ((p0 _).1 o)))
  have pf : ∀ r, π (f' r) = j₀ (algebraMap _ _ (ψ r)) := fun r => by
    have := (p0 _).2 ((fd _).2 (c1 r))
    simp only [map_sub, sub_eq_zero] at this
    exact this.trans (hj _).symm
  choose κ _ τ h1 h2 h3 using fun a => exists_irreducible_constituents ((σ a).mp π)
  have e : ∑ z : Σ a, κ a, (τ z.1 z.2).ch = ∑ z, ((ρ' z).mp j₀).ch := funext fun g => by
    rw [Fintype.sum_sigma]
    simp only [← h2, Finset.sum_apply, ch_mp_apply, ← map_sum]
    rw [← Finset.sum_apply g _ fun z => (ρ' z).ch, ← h', ji (a₁ := ∑ a, (σ a).ch g) (by rw [← sm g]; simp only [map_sum, ← ch_mp_apply, hσ, Finset.sum_apply]), pf]; rfl
  choose u hu using t0_mem (ρ := fun z : Σ a, κ a => τ z.1 z.2) (fun z => h1 _ _) (fun z => (I' z).mp j₀) e
  refine ⟨B, _, k, _, _, _, inferInstance, ‹_›, inferInstance, ‹_›, i, j, f', π, j₀, σ, κ, ‹_›, u, ji, RingHom.ext jf, RingHom.ext pf, by simp only [hu, e], fun a => ⟨hσ a, by simp only [hu, h2], fun n m => ?_⟩⟩
  choose D d1 d2 d3 d4 using hD
  choose D' d5 d6 using fun a => fD _ (d1 a)
  choose d d7 d8 d9 using fun a => pD _ (d5 a) (d6 a t ▸ _root_.map_dvd f (d4 a))
  refine not_derivedCharacterRelation_of_sum (fun a => (e₀ a).1) j₀ (ρ := fun m => ρ' (u ⟨a, m⟩)) (fun m => I' _) (fun o => n ?_) m
  have k1 : ∀ b g, j (d b ((σ a).ch g)) = i (E₁ b ((ρ a).ch g)) := fun b g => derivation_eq_of_isAlgebraic (f := f') ((d7 b).cp j (.id B)) ((e₁ b).1.cp i (.id _)) jf (fun r => by simp [(e₁ b).2, ← jf, f', d8, d6, d2])
    (fun x o => by simp [(map_eq_zero_iff _ ji).1 o]) (show j _ = i _ by simpa only [ch_mp_apply] using congrFun (hσ a) g)
  have k2 : ∀ b g, π (d b ((σ a).ch g)) = j₀ (E₀ b (∑ m, (ρ' (u ⟨a, m⟩)).ch g)) := fun b g => derivation_eq_of_isAlgebraic (f := f₀) ((d7 b).cp π (.id B)) ((e₀ b).1.cp j₀ (.id _)) (fun r => (hj r).symm) (fun r => by simp [(e₀ b).2, hj, f₀, d8, d6, d3])
    (d9 b) (show π _ = j₀ _ by rw [← ch_mp_apply, h2, map_sum, Finset.sum_apply]; exact Finset.sum_congr rfl fun m _ => (congrFun (hu ⟨a, m⟩) g).symm.trans (ch_mp_apply ..))
  simp only [map_sum] at k2
  simp only [← k2] at o
  rw [derivedCharacterRelation, ← relation_map_iff_of_injective i.injective]
  simpa only [← k1, relation_map_iff_of_injective ji] using relation_of_relation_map π o
theorem t0_sc [IsNoetherianRing R₁] [IsIntegrallyClosed R₁] [IsAlgClosed Ω₁] : dimOfCharacterType (derivedCharacterRelation E₀) ρ' ≤ dimOfCharacterType (derivedCharacterRelation E₁) ρ ∧ (dimOfCharacterType (derivedCharacterRelation E₁) ρ ≤ dimOfCharacterType (derivedCharacterRelation E₀) ρ' → ∀ τ : Prop, ∃ b : R₁[Γ], (∀ a, (derivedCharacterRelation E₁ (ρ a).ch ↔ τ) → (ρ a).ev (algebraMap _ _) b = 0) ∧
    ∀ u, ¬ (derivedCharacterRelation E₀ (ρ' u).ch ↔ τ) → ((ρ' u).ev ((algebraMap _ _).comp ψ) b).det ≠ 0) := by
  obtain ⟨B, Ω, k, _, _, _, _, _, _, _, i, j, f, π, j₀, σ, κ, _, u, ji, jf, pf, e, q⟩ := t0_s1 pt iφ c1 c2 hD e₁ e₀ I I' h h'
  have a : ∀ z, (∃ v, ((ρ' v).mp j₀).ch = ((ρ' z).mp j₀).ch ∧ derivedCharacterRelation E₀ (ρ' v).ch) ↔ derivedCharacterRelation E₀ (ρ' z).ch := fun z => ⟨fun ⟨v, o, r⟩ => t0_ci j₀.injective o ▸ r, fun r => ⟨z, rfl, r⟩⟩
  have e1 := dimOfCharacterType_eq_of_sum_character_eq (fun z => (I' (u z)).mp j₀) (fun z => (I' z).mp j₀) e fun χ => ∃ v, ((ρ' v).mp j₀).ch = χ ∧ derivedCharacterRelation E₀ (ρ' v).ch
  simp only [dimOfCharacterType, a, Fintype.sum_sigma] at e1
  have d : ∀ a, (ρ a).d = ∑ m, (ρ' (u ⟨a, m⟩)).d := fun a => by
    have e2 := congrFun (q a).1 1
    have e3 := congrFun (q a).2.1 1
    simp only [character_one_eq_dim₄, Finset.sum_apply, Nat.cast_inj, ← Nat.cast_sum] at e2 e3
    exact e2.symm.trans e3
  have l : ∀ a ∈ Finset.univ, ∑ m, (if derivedCharacterRelation E₀ (ρ' (u ⟨a, m⟩)).ch then (ρ' (u ⟨a, m⟩)).d else 0) ≤ if derivedCharacterRelation E₁ (ρ a).ch then (ρ a).d else 0 := fun a _ => by
    split_ifs with o
    · exact d a ▸ Finset.sum_le_sum fun m _ => by split_ifs <;> simp
    · simp [(q a).2.2 o]
  refine ⟨e1.ge.trans (Finset.sum_le_sum l), fun o τ => ?_⟩
  have cl : ∀ a m, derivedCharacterRelation E₁ (ρ a).ch ↔ derivedCharacterRelation E₀ (ρ' (u ⟨a, m⟩)).ch := fun a m => ⟨fun r => by_contra fun n => (I' (u ⟨a, m⟩)).1 (by
    have := (Finset.sum_eq_sum_iff_of_le l).1 ((Finset.sum_le_sum l).antisymm (o.trans e1.ge)) a (Finset.mem_univ a)
    rw [if_pos r, d, Finset.sum_eq_sum_iff_of_le fun m _ => by split_ifs <;> simp] at this
    simpa [n, eq_comm] using this m), fun r => by_contra fun n => (q a).2.2 n m r⟩
  obtain ⟨b, hb⟩ := t0_zd I' (derivedCharacterRelation E₀ · ↔ τ) ((algebraMap _ _).comp ψ)
  let P : R₁[X] := ∏ a, if derivedCharacterRelation E₁ (ρ a).ch ↔ τ then (((ρ a).ev (algebraMap _ _) b).charpoly.roots.map (minpoly R₁)).prod else 1
  refine ⟨P.aeval b, fun a o => ?_, fun v n => ?_⟩
  · rw [matrixRepresentation_ev_aeval]
    refine aeval_eq_zero_of_dvd_aeval_eq_zero (.trans ?_ (Polynomial.map_dvd _ (Finset.dvd_prod_of_mem _ (Finset.mem_univ a)))) (Matrix.aeval_self_charpoly _)
    rw [if_pos o, Polynomial.map_multiset_prod, Multiset.map_map]
    conv_lhs => rw [(IsAlgClosed.splits _).eq_prod_roots_of_monic (Matrix.charpoly_monic ((ρ a).ev _ b))]
    exact Multiset.prod_dvd_prod_of_dvd _ _ fun μ _ => dvd_iff_isRoot.2 ((eval_map_algebraMap ..).trans (minpoly.aeval ..))
  rw [matrixRepresentation_ev_aeval]
  suffices IsCoprime (P.map ((algebraMap _ _).comp ψ)) ((ρ' v).ev ((algebraMap _ _).comp ψ) b).charpoly by
    obtain ⟨x, y, z⟩ := this
    have := congrArg (fun r => (aeval ((ρ' v).ev ((algebraMap _ _).comp ψ) b) r).det) z
    simp only [map_add, map_mul, Matrix.aeval_self_charpoly, mul_zero, add_zero, map_one, Matrix.det_mul, Matrix.det_one] at this
    exact right_ne_zero_of_mul_eq_one this
  let := j₀.toAlgebra
  have rt : ∀ (r : Ω₀[X]) μ, aeval μ r = 0 ↔ (r.map j₀).IsRoot μ := fun r μ => by rw [← eval_map_algebraMap]; rfl
  refine (isCoprime_iff_aeval_ne_zero_of_isAlgClosed _ k _ _).2 fun μ => or_iff_not_imp_left.2 fun r r' => r fun r => ?_
  rw [rt, Polynomial.map_map, ← pf, Polynomial.map_prod, IsRoot, eval_prod, Finset.prod_eq_zero_iff] at r
  obtain ⟨a, -, r⟩ := r
  split_ifs at r with o
  swap
  · simp at r
  rw [Polynomial.map_multiset_prod, eval_multiset_prod, Multiset.map_map, Multiset.map_map, Multiset.prod_eq_zero_iff, Multiset.mem_map] at r
  obtain ⟨ν, m, r⟩ := r
  have mi := minpoly.monic (t0_in I h a b (isRoot_of_mem_roots m))
  have := isRoot_map_of_isRoot_map_injective ji (g := ∏ a, if derivedCharacterRelation E₁ (ρ a).ch ↔ τ then ((σ a).ev f b).charpoly else 1) (mi.map f) (fun x w => ?_) π (μ := μ) (by rwa [Polynomial.map_map])
  · rw [Polynomial.map_prod, IsRoot, eval_prod, Finset.prod_eq_zero_iff] at this
    obtain ⟨a, -, w⟩ := this
    split_ifs at w with o
    swap
    · simp at w
    rw [← charpoly_ev_map] at w
    obtain ⟨z, w⟩ := isRoot_charpoly_of_character_eq_sum (q a).2.1 _ _ w
    rw [pf, charpoly_ev_map, ← rt] at w
    exact ((isCoprime_iff_aeval_ne_zero_of_isAlgClosed _ k _ _).1 (hb v _ n ((cl a z).symm.trans o)) μ).elim (· r') (· w)
  rw [Polynomial.map_map, jf, ← Polynomial.map_map] at w
  obtain ⟨y, rfl⟩ := (IsAlgClosed.splits _).mem_range_of_isRoot (mi.map _).ne_zero w
  obtain ⟨a', w1, w2⟩ := exists_isRoot_charpoly_conjugate (fun a => (e₁ a).1) (fun a => (e₁ a).2) I h a b (isRoot_of_mem_roots m) ((isRoot_map_iff i.injective).1 w)
  rw [Polynomial.map_prod, IsRoot, eval_prod]
  refine Finset.prod_eq_zero (Finset.mem_univ a') ?_
  rw [if_pos (w1.trans o), ← charpoly_ev_map]
  refine t0_e1 (q a').1.symm ?_
  rw [jf, charpoly_ev_map]
  exact w2.map
end ProPGrothendieck.VirtuallySolubleAction
