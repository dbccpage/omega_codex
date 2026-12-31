import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowersAndLogarithmicForms.CuspsOfOpenSubgroups.PrescribedValues
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZeroAndOpenSubgroups.RelatorNormalForm.Free

namespace AbsoluteGrothendieck.CrossedProductTowers.CP
open AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions

noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem monoidHom_ext_of_isLocallyConstant_of_isPGroup {W : Type} [Group W] [TopologicalSpace W] {m : ℕ} (b : Fin m → W)
    (hG : ∀ (P : Type) [Group P] [Finite P], IsPGroup p P → ∀ t : W →* P, IsLocallyConstant t →
      (∀ i, t (b i) = 1) → t = 1)
    (P : Type) [Group P] [Finite P] (hP : IsPGroup p P) (t1 t2 : W →* P) (h1 : IsLocallyConstant t1)
    (h2 : IsLocallyConstant t2) (h : ∀ i, t1 (b i) = t2 (b i)) : t1 = t2 := by
  let T : W →* P × P := t1.prod t2
  have hPP : IsPGroup p (P × P) := fun g => by
    obtain ⟨k, hk⟩ := hP g.1
    obtain ⟨k', hk'⟩ := hP g.2
    refine ⟨k + k', Prod.ext ?_ ?_⟩
    · rw [Prod.pow_fst, pow_add, pow_mul, hk, one_pow]; rfl
    · rw [Prod.pow_snd, add_comm, pow_add, pow_mul, hk', one_pow]; rfl
  have hQ : IsPGroup p T.range := hPP.to_subgroup _
  have hT : IsLocallyConstant T.rangeRestrict :=
    IsLocallyConstant.desc _ Subtype.val (h1.prodMk h2) Subtype.val_injective
  let D : Subgroup T.range := ((MonoidHom.fst P P).comp T.range.subtype).eqLocus
    ((MonoidHom.snd P P).comp T.range.subtype)
  rcases eq_top_or_exists_le_coatom D with hD | ⟨M, hM, hDM⟩
  · ext w
    have : T.rangeRestrict w ∈ D := hD ▸ Subgroup.mem_top _
    exact this
  · exfalso
    have := hQ.isNilpotent
    have hn : M.Normal := Subgroup.NormalizerCondition.normal_of_coatom M normalizerCondition_of_isNilpotent hM
    have h3 := hG _ (hQ.to_quotient M) ((QuotientGroup.mk' M).comp T.rangeRestrict)
      (hT.comp (QuotientGroup.mk' M)) fun i => (QuotientGroup.eq_one_iff _).2 (hDM (h i))
    apply hM.1
    rw [eq_top_iff]
    intro z _
    obtain ⟨w, rfl⟩ := T.rangeRestrict_surjective z
    exact (QuotientGroup.eq_one_iff _).1 (DFunLike.congr_fun h3 w)

theorem isFreeProPBasis_of_exists_character_apply_eq {F : Type} [Group F] [TopologicalSpace F] (V : Subgroup F) {h m : ℕ} (a : Fin h → V)
    (ha : FreeSys p V h a) (b : Fin m → V)
    (hG : ∀ (P : Type) [Group P] [Finite P], IsPGroup p P → ∀ t : V →* P, IsLocallyConstant t →
      (∀ i, t (b i) = 1) → t = 1)
    (hS : ∀ α : Fin m → Multiplicative (ZMod p), ∃ t : V →* Multiplicative (ZMod p),
      IsLocallyConstant t ∧ ∀ i, t (b i) = α i) : IsFreeProPBasis p V m b := by
  have hA : ∀ (P : Type) [Group P] [Finite P], IsPGroup p P →
      Function.Bijective fun (t : {t : V →* P // IsLocallyConstant t}) (i : Fin h) => t.1 (a i) := by
    intro P _ _ hP
    refine ⟨fun t t' e => Subtype.ext ?_, fun α => ?_⟩
    · exact (ha P hP _).unique ⟨t.2, fun i => congrFun e i⟩ ⟨t'.2, fun _ => rfl⟩
    · obtain ⟨t, ⟨h1, h2⟩, -⟩ := ha P hP α
      exact ⟨⟨t, h1⟩, funext h2⟩
  have hB : ∀ (P : Type) [Group P] [Finite P], IsPGroup p P →
      Function.Injective fun (t : {t : V →* P // IsLocallyConstant t}) (i : Fin m) => t.1 (b i) :=
    fun P _ _ hP t t' e => Subtype.ext (monoidHom_ext_of_isLocallyConstant_of_isPGroup p b hG P hP _ _ t.2 t'.2 fun i => congrFun e i)
  have hp := (Fact.out : p.Prime)
  have hhm : h = m := by
    have hZ := AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.RelatorNormalForm.isPGroup_multiplicative_zmod_prime₂ p
    have e1 := Nat.card_eq_of_bijective _ (hA _ hZ)
    have e2 := Nat.card_eq_of_bijective _ ⟨hB _ hZ, fun α => by
      obtain ⟨t, h1, h2⟩ := hS α
      exact ⟨⟨t, h1⟩, funext h2⟩⟩
    rw [e1, Nat.card_fun, Nat.card_fun] at e2
    have hc : Nat.card (Multiplicative (ZMod p)) = p := (Nat.card_congr Multiplicative.toAdd).trans (Nat.card_zmod p)
    rw [hc, Nat.card_fin, Nat.card_fin] at e2
    exact Nat.pow_right_injective hp.two_le e2
  subst hhm
  intro P _ _ hP α
  let E := Equiv.ofBijective _ (hA P hP)
  have : Finite {t : V →* P // IsLocallyConstant t} := Finite.of_equiv _ E.symm
  obtain ⟨t, ht⟩ := (Finite.injective_iff_surjective_of_equiv E).1 (hB P hP) α
  exact ⟨t.1, ⟨t.2, congrFun ht⟩, fun t' h' => monoidHom_ext_of_isLocallyConstant_of_isPGroup p b hG P hP _ _ h'.1 t.2
    fun i => (h'.2 i).trans (congrFun ht i).symm⟩

theorem exists_coset_representatives_with_one {F : Type} [Group F] (U V : Subgroup F) [V.FiniteIndex] :
    ∃ (q : ℕ) (f : Fin (q + 1) → F), f 0 = 1 ∧ (∀ k, f k ∈ U) ∧ ∀ u ∈ U, ∃! k, u * (f k)⁻¹ ∈ V := by
  classical
  let Q := U ⧸ V.subgroupOf U
  obtain ⟨q, hq⟩ : ∃ q, Nat.card Q = q + 1 := ⟨Nat.card Q - 1, by have : 0 < Nat.card Q := Nat.card_pos; omega⟩
  let e0 : Q ≃ Fin (q + 1) := Finite.equivFinOfCardEq hq
  let e : Q ≃ Fin (q + 1) := e0.trans (Equiv.swap (e0 ((1 : U) : Q)) 0)
  have he : e ((1 : U) : Q) = 0 := by simp [e]
  let g : Fin (q + 1) → U := fun k => if k = 0 then 1 else (e.symm k).out
  have hg : ∀ k, e (g k : Q) = k := fun k => by
    by_cases hk : k = 0
    · simp only [g, if_pos hk]
      rw [he, hk]
    · simp only [g, if_neg hk]
      rw [QuotientGroup.out_eq', Equiv.apply_symm_apply]
  refine ⟨q, fun k => ((g k : F))⁻¹, by simp [g], fun k => U.inv_mem (g k).2, fun u hu => ?_⟩
  have key : ∀ k, u * ((g k : F))⁻¹⁻¹ ∈ V ↔ k = e (((⟨u, hu⟩ : U)⁻¹ : U) : Q) := fun k => by
    conv_rhs => rw [← hg k]
    rw [e.apply_eq_iff_eq, eq_comm, QuotientGroup.eq, Subgroup.mem_subgroupOf]
    simp
  exact ⟨_, (key _).2 rfl, fun k hk => (key k).1 hk⟩

end
end AbsoluteGrothendieck.CrossedProductTowers.CP
