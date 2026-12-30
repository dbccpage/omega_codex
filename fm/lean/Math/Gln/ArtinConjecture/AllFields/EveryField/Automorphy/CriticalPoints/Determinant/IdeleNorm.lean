import Gln.ArtinConjecture.AllFields.EveryField.Analysis.Block.Existence
import Gln.ArtinConjecture.AllFields.EveryField.Analysis.WeightCharacter.SmallLattice
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Multivectors.Boundary.AnalyticCoordinates
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.ZetaOperator.GaloisCentralCharacter
noncomputable section
open scoped Classical
namespace ArtinAllFields.EF.LocalAtP.CriticalPoints₂.CriticalDeterminant
open ArtinSoluble ArtinSoluble.L ArtinSoluble.L.Loc An
open _root_.ArtinAllFields.Cx (Af)
variable {p : ℕ} [Fact p.Prime] {K M : PField p} [FiniteDimensional ℚ_[p] K] [FiniteDimensional ℚ_[p] M]

def nm (t : Bool) (z : K) : ℂ_[p] := ∏ σ ∈ cmType K t, embIn ℂ_[p] σ z

section
variable (B : Base p)

theorem side_iff [HasQuad K] {τ : Emb p K} {a : PadicAbsoluteGaloisGroup₂ p} (h : ∀ x, τ x = a x) : L.side τ ↔ B.dec₀ a ∈ B.E₀ := by
  rw [← B.dec_one, B.dec_mem_E₀, L.side, decide_eq_true_iff]
  exact ⟨fun k z e => (h ⟨z, HasQuad.mem z e⟩).symm.trans (k _ (Subtype.ext e)), fun k x e => (h x).trans (k _ (congrArg Subtype.val e))⟩

theorem mul_E₀ {a b : 𝔾 p} : a * b ∈ B.E₀ ↔ (a ∈ B.E₀ ↔ b ∈ B.E₀) := Subgroup.mul_mem_iff_of_index_two B.index_E₀
theorem mul_mem_indexTwoSubgroup_iff {a b : 𝔾 p} : a * b ∈ B.LimitFieldOfE ↔ (a ∈ B.LimitFieldOfE ↔ b ∈ B.LimitFieldOfE) := Subgroup.mul_mem_iff_of_index_two B.index_EL_eq_two

def tp (g : 𝔾 p) : Bool := g ∈ B.LimitFieldOfE ↔ g ∉ B.E₀

theorem movingNorm_conj [HasQuad K] [HasQuad M] {a : PadicAbsoluteGaloisGroup₂ p} (e : K ≃ₐ[ℚ_[p]] M) (h : ∀ x, (e x).1 = a x) (g z) : nm (tp B (B.dec₀ a * g)) (e z) = nm (tp B g) z := by
  refine Finset.prod_equiv (e.symm.arrowCongr .refl) (fun τ => ?_) fun _ _ => rfl
  obtain ⟨b, hb⟩ := Op.CentralCharacterReciprocity.exists_galois_extending_embedding τ
  have k (x) : τ x = b x := congr($hb x)
  have m : B.dec₀ a ∈ B.LimitFieldOfE := B.dec_one ▸ B.auxElement_mem_limitFieldOfE
  have u := side_iff B k
  have v := side_iff B (τ := e.symm.arrowCongr .refl τ) (a := b * a) fun x => (k (e x)).trans (congrArg b (h x))
  rw [cmType, cmType, Finset.mem_filter_univ, Finset.mem_filter_univ, Bool.eq_iff_iff, u, Bool.eq_iff_iff (b := tp B g), v, tp, tp, decide_eq_true_iff, decide_eq_true_iff,
    map_mul, mul_E₀, mul_E₀, mul_mem_indexTwoSubgroup_iff]
  exact (by grind : ∀ a b c d e : Prop, e → ((b ↔ ((e ↔ c) ↔ ¬ (a ↔ d))) ↔ ((b ↔ a) ↔ (c ↔ ¬ d)))) _ _ _ _ _ m

theorem dec_left (a s g) : B.dec (B.dec₀ a * g) s = B.dec g (a⁻¹ * s * a) := by simp only [B.dec_apply, map_mul, map_inv, mul_inv_rev, mul_assoc]
theorem dec_right (g γ s) : B.dec (g * γ) s = γ⁻¹ * B.dec g s * γ := by simp only [B.dec_apply, mul_inv_rev, mul_assoc]

theorem fld_left (F a g) : (B.fld F g).map (AlgEquiv.toAlgHom a) = B.fld F (B.dec₀ a * g) := by
  refine (InfiniteGalois.fixedField_fixingSubgroup _).symm.trans (congrArg IntermediateField.fixedField ((IsGalois.map_fixingSubgroup _ a).trans ?_))
  ext s
  rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem, B.fixingSubgroup_fld]
  exact iff_of_eq (congrArg (· ∈ F) (dec_left B a s g).symm)

theorem fld_right {F : LimitField p} {γ} (m : γ ∈ F) (g) : B.fld F (g * γ) = B.fld F g := congrArg IntermediateField.fixedField <| Subgroup.ext fun s =>
  show B.dec _ s ∈ F ↔ B.dec _ s ∈ F by rw [dec_right, mul_mem_cancel_right m, mul_mem_cancel_left (inv_mem m)]
end

section
variable {B : Z.Base p} {k : IntermediateField ℚ Qb} [NumberField k] {x : GQ} {z : Kˣ} {s : K.fixingSubgroup}

theorem exists_sym {E : (C.Zeta.pl k (B.inducedPlace x)).adicCompletion k ≃+* K} (h : X.PlacesAboveP₂.DoubleCosetPlaces.IsCompletionIso (B := B) (x := x) E) (a : artin K z = QuotientGroup.mk s) :
    ∃ w : (Z.PadicHeckeCharacter.pt k (B.inducedPlace x)).W, w.1 = B.loc x s ∧ E (Z.PadicHeckeCharacter.recip k _ w).val = z := by
  have e : ClassFieldsTheory.T.Emb (Z.PadicHeckeCharacter.pt k (B.inducedPlace x)) (B.emb x) (K.val.toRingHom.comp E.toRingHom) := ⟨B.ind_inducedPlace x, continuous_subtype_val.comp h.homeo.continuous, h.eq⟩
  let X : ClassFieldTheory₃.Model K (B.emb x) := ⟨_, _, e, Subgroup.ext fun s => (ClassFieldsTheory.LT.mem_decompositionSubgroup_iff_fixes e).trans (E.surjective.forall (p := fun x : K => s x = x)).symm⟩
  obtain ⟨w, h, k⟩ := X.artin_eq_iff.1 a
  exact ⟨w, h.trans (congrFun (B.loc_eq_res x) _).symm, Subtype.ext k⟩

theorem exists_idele {F : Type} [NormedField F] {v : ArtinAllFields.Cx.Pl k} {π : Af k → F} {E : v.adicCompletion k → F} (c : Continuous π) (c' : Continuous E)
    (e : ∀ y : k, π (algebraMap k _ y) = E (algebraMap k _ y)) (u : (v.adicCompletion k)ˣ) :
    ∃ a : (Af k)ˣ, ArtinAllFields.Cx.part {v} a = a ∧ ArtinAllFields.Cx.ev v a.val = u.val ∧ π a.val = E u.val := by
  have key (a) : π a = E (ArtinAllFields.Cx.ev v a) := Z.K.Ad.denseRange_algebraMap.induction_on a (isClosed_eq c (c'.comp (RestrictedProduct.continuous_eval v))) e
  have : ArtinAllFields.Cx.ev v (ArtinAllFields.Cx.part {v} (L.Op.idele v u)).val = u.val :=
    ((BlockExistence.IsCompletionAt.of_equiv (.refl (v.adicCompletion k)) continuous_id).part _).trans (L.Op.AdelicRules.ev_idele u)
  exact ⟨_, by rw [ArtinAllFields.Cx.part_part, Set.inter_self], this, by rw [key, this]⟩

theorem exists_weil (fix : ∀ s, s ∈ K.fixingSubgroup ↔ B.loc x s ∈ k.fixingSubgroup) {π : Af (Sh.FieldType₂ k) → K} (c : Continuous π)
    (e : ∀ y : k, (π (algebraMap (Sh.FieldType₂ k) _ y)).1 = B.emb x y) (a : artin K z = QuotientGroup.mk s) :
    ∃ a : (Af (Sh.FieldType₂ k))ˣ, Sh.IsWeil (B.inducedPlace x) (B.loc x s) a ∧ π a.val = z := by
  obtain ⟨E, h⟩ := X.PlacesAboveP₂.DoubleCosetPlaces.exists_completionIso fix
  obtain ⟨w, i, j⟩ := exists_sym h a
  obtain ⟨a, m, n, o⟩ := exists_idele (k := k) (π := π) c h.homeo.continuous (fun y => Subtype.ext ((e y).trans (h.eq y).symm)) (Z.PadicHeckeCharacter.recip k _ w)
  exact ⟨a, ⟨m, w, i, n⟩, o.trans j⟩
end

variable {D : Setting p} {𝔫 : Sh.Num D.K} (V : An.Block D 𝔫) (S : D.K.Lev) {g γ : 𝔾 p}

theorem tp_mul_right_of_mem (m : γ ∈ D.F) : tp D.B (g * γ) = tp D.B g := by
  have k {γ} (m : γ ∈ D.F) (e : γ ∈ D.B.LimitFieldOfE) : γ ∈ D.B.E₀ := D.k_le_E₀ ⟨m, D.E_eq.ge e⟩
  have := k (mul_mem m D.c_mem)
  rw [mul_E₀, mul_mem_indexTwoSubgroup_iff] at this
  rw [tp, tp, decide_eq_decide, mul_E₀, mul_mem_indexTwoSubgroup_iff]
  exact (by grind : ∀ a b c d e f : Prop, ((c ↔ e) → (d ↔ f)) → (c → d) → ¬ e → ¬ f → (((a ↔ c) ↔ ¬ (b ↔ d)) ↔ (a ↔ ¬ b))) _ _ _ _ _ _ this (k m)
    (fun e => D.c_notMem ⟨D.c_mem, D.E_eq.ge e⟩) D.B.complexConjugation_notMem_E₀

theorem loc_right (m : γ ∈ D.K.G) (g s) : S.loc (D.B.place (g * γ)) (D.B.dec (g * γ) s) = S.loc (D.B.place g) (D.B.dec g s) := by
  rw [D.B.place_mul, dec_right, eq_comm, ← S.loc_smul (inv_mem m), inv_inv]

theorem exists_toH₀ (hK : K = D.B.fld D.K.K g) {π : Af 𝔫.K → K} (c : Continuous π) (e : ∀ y : 𝔫.fld, (π (algebraMap 𝔫.K _ y)).1 = D.B.j (toAbsoluteGalois p g y.1))
    {z : Kˣ} {s : K.fixingSubgroup} (a : artin K z = QuotientGroup.mk s) : ∃ a, S.loc (D.B.place g) (D.B.dec g s) = 𝔫.toH S a ∧ π a.val = z := by
  have fix (s) : s ∈ K.fixingSubgroup ↔ D.B.toZ.loc (toAbsoluteGalois p g) s ∈ 𝔫.fld.fixingSubgroup := by
    rw [hK, D.B.fixingSubgroup_fld]
    show D.B.dec _ s ∈ D.K.G ↔ _
    rw [BlockExistence.mem_G 𝔫, D.B.dec_apply, map_mul, map_mul, map_inv, Op.CentralCharacterReciprocity.loc_eq]
  obtain ⟨a, w, e⟩ := exists_weil fix c (fun y => (e y).trans (Op.CentralCharacterReciprocity.emb_eq ..).symm) a
  refine ⟨a, ?_, e⟩
  rw [← loc_right S (γ := g⁻¹ * ofAbsGaloisRat p (toAbsoluteGalois p g)) (by rw [BlockExistence.mem_G 𝔫, map_mul, map_inv, toAbsGaloisRat_ofAbsGaloisRat, inv_mul_cancel]; exact one_mem _), mul_inv_cancel_left]
  generalize toAbsoluteGalois p g = x at w
  have wi : ArtinAllFields.Cx.part (ArtinAllFields.Cx.wild p 𝔫.K) a = a := by
    rw [← w.1, ArtinAllFields.Cx.part_part, Set.inter_singleton_of_mem (by exact (StageFunctoriality.place_mem_wild_iff 𝔫.fld _).2 (D.B.toZ.char_inducedPlace x))]
  refine .trans (congrArg₂ _ ?_ ?_) (𝔫.lim_weil S (fun _ => D.B.toZ.inducedPlace x) (fun _ => D.B.toZ.loc x s) (fun _ => ArtinAllFields.Cx.part (ArtinAllFields.Cx.wild p 𝔫.K) a) fun _ => wi.symm ▸ w).symm
  · rw [D.B.place_eq, ← D.B.toZ.place_mul, one_mul]; rfl
  · rw [D.B.dec_apply, D.B.dec₀_eq, ← D.B.toZ.dec_mul_left, one_mul, D.B.toZ.dec_apply]; rfl

theorem exists_local_global_reciprocity {u} (hg : D.B.place g = (V.idx u).1.1.place) (hK : D.𝒦 g = K) {z : Kˣ} {s : K.fixingSubgroup} (h : artin K z = QuotientGroup.mk s) :
    ∃ a, S.loc (D.B.place g) (D.B.dec g s) = 𝔫.toH S a ∧ nm (!V.s u) (V.π u a.val) = nm (tp D.B g) z.val := by
  obtain ⟨v, pr, fl, em⟩ := V.eqCompletion u
  have : HasQuad K := hK ▸ inferInstance
  obtain ⟨a, γ, m, E⟩ := D.B.pr_eq_iff_exists_mul.1 ((BlockExistence.prime_iff (b := g)).1 (pr.trans (by rw [hg, D.K.prime_place])))
  have mp : K.map a.toAlgHom = V.𝒦 u := by rw [fl, Base.PrimesAboveP.K, E, fld_right _ m, ← fld_left, D.fld_eq D.L_le_K D.K_le_F, hK]
  obtain ⟨e, he⟩ : ∃ e : K ≃ₐ[ℚ_[p]] V.𝒦 u, ∀ x, (e x).1 = a x := ⟨(K.equivMap a.toAlgHom).trans (IntermediateField.equivOfEq mp), fun _ => rfl⟩
  obtain ⟨t, et, ht⟩ := ClassFieldTheory₃.artin_conj (v := Units.mk0 (e z) ((map_ne_zero e).2 z.ne_zero)) a mp h (he z)
  obtain ⟨b, i, j⟩ := exists_toH₀ S fl (V.cont u) em ht
  refine ⟨b, ?_, ?_⟩
  · rw [← i, E, loc_right S m, D.B.place_eq_iff.2 ⟨a, rfl (a := D.B.dec₀ a * g)⟩, dec_left, et, mul_assoc a, inv_mul_cancel_left, inv_mul_cancel_right]
  have k : v.emb ∈ D.B.LimitFieldOfE ↔ g ∈ D.B.LimitFieldOfE := by
    rw [E, mul_mem_cancel_right (D.E_eq.le (D.K.le m)), ← D.B.dec_one, mul_mem_cancel_left D.B.auxElement_mem_limitFieldOfE]
  rw [j, ← movingNorm_conj D.B e he, ← tp_mul_right_of_mem (D.K_le_F m), ← E, Units.val_mk0]
  refine congrArg (nm · _) ?_
  simp only [V.s_eq, Gal.up, ← hg, D.place_mem_P, D.E_eq, tp, k, v.emb_mem, not_true_eq_false, iff_false, decide_not]

variable [HasQuad K] (w : Blk.weil K)

theorem chi_eq (C : Const p) : (EveryFieldAutomorphy.chi C w : ℂ_[p]) = nm true (Blk.recip w).val * (p : ℂ_[p]) ^ (-(Blk.deg w.1 / 2)) := by
  have m : C.B.j C.B.root ∈ K := ClassFieldTheory₃.mem_of_fix fun a h => by
    rw [← C.B.dec₀_mem_E₀, ← C.B.dec_one, C.B.dec_mem_E₀]; exact fun z e => h ⟨z, HasQuad.mem z e⟩
  have k (τ : Emb p K) : (∀ x : K, ↑x = C.B.j C.B.root → τ x = x) ↔ L.side τ := by
    obtain ⟨b, hb⟩ := Op.CentralCharacterReciprocity.exists_galois_extending_embedding τ
    have k (x) : τ x = b x := congr($hb x)
    simp only [side_iff C.B k, C.B.dec₀_mem_E₀, k]
    exact ⟨fun h => h ⟨_, m⟩ rfl, fun h x e => e ▸ h⟩
  change algebraMap (PadicAlgCl p) ℂ_[p] (EveryFieldAutomorphy.chi C w) = _
  unfold EveryFieldAutomorphy.chi
  rw [map_mul, map_zpow₀, map_natCast, Blk.mono, map_prod, nm, cmType, Finset.prod_filter]
  refine congrArg (· * _) (Finset.prod_congr rfl fun τ _ => ?_)
  by_cases h : L.side τ
  · rw [if_pos h, if_pos ((k τ).2 h), zpow_one]; rfl
  · rw [if_neg h, if_neg (mt (k τ).1 h), zpow_zero, map_one]

theorem norm_movingNorm_recip_sq : ‖nm true (Blk.recip w).val‖ ^ 2 = (p : ℝ) ^ (-Blk.deg w.1) := by
  have e := (cmType K true).card_add_card_compl
  rw [show (cmType K true)ᶜ = cmType K false by ext; simp [cmType], AlgHom.card, Multivectors.AnalyticCoordinates.card_cmType K false, ← Multivectors.AnalyticCoordinates.card_cmType K true] at e
  rw [← Blk.norm_recip, nm, norm_prod, Finset.prod_congr rfl fun σ _ => WeightCharacter.norm_embIn σ _, Finset.prod_const, ← e, pow_add, sq]

end ArtinAllFields.EF.LocalAtP.CriticalPoints₂.CriticalDeterminant
