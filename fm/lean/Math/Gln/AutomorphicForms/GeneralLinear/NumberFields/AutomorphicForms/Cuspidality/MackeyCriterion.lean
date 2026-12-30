import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.Cuspidality.MackeyStatement
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.Cuspidality.BaseChangeInductionRules

open NumberField Filter RamanujanSelberg
open scoped Classical ComplexConjugate

noncomputable section
namespace GeneralLinearForms.Cuspidal.MackeyCriterion
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Local GeneralLinearForms.Twisted GeneralLinearForms.Descent GeneralLinearForms.Cuspidal.Mem GeneralLinearForms.Main.Top

variable {K E N : Type} [Field K] [NumberField K] [Field E] [NumberField E] [Field N] [NumberField N] [Algebra K E] [Algebra K N]

def term (Q : Pl N) (σ : Gal(N/K)) (δ : Sys E) (x : E →ₐ[K] N) : ℂ := if σ.toAlgHom.comp x = x then LanglandsGroupStatements.tr δ (below x.toRingHom Q) else 0

variable (K N) in
theorem trace_automorphicInduction_eq_sum_term [IsGalois K N] (F : Type) [Field F] [NumberField F] [Algebra K F] (h : Nonempty (F →ₐ[K] N)) :
    ∀ᶠ v in cofinite, ∀ (Q : Pl N) (σ : Gal(N/K)), Q.under (𝓞 K) = v → IsFr Q (placeAbsNorm₂ v) σ → ∀ α : Sys F, LanglandsGroupStatements.tr (automorphicInduction K F α) v = ∑ z, term Q σ α z :=
  (fixed h.some).mono fun v h Q σ a b α => by rw [trace_automorphicInduction, (h Q σ a b).2, Finset.sum_filter]; rfl

theorem sum_gal [IsGalois K N] (z : E →ₐ[K] N) : ∃ c, 0 < c ∧ ∀ G : (E →ₐ[K] N) → ℂ, ∑ τ : Gal(N/K), G (τ.toAlgHom.comp z) = ∑ _i : Fin c, ∑ y, G y := by
  refine ⟨(Finset.univ.filter fun τ : Gal(N/K) => τ.toAlgHom.comp z = z).card, Finset.card_pos.2 ⟨1, by simp [AlgHom.ext_iff]⟩, fun G => ?_⟩
  rw [Finset.sum_comm, ← Finset.sum_fiberwise' Finset.univ (fun τ : Gal(N/K) => τ.toAlgHom.comp z) G]
  refine Finset.sum_congr rfl fun y _ => ?_
  let := z.toAlgebra
  have : IsScalarTower K E N := .of_algebraMap_eq fun a => (z.commutes a).symm
  let π : Gal(N/K) := AlgEquiv.ofBijective (y.liftNormal N) (AlgHom.normal_bijective K N N _)
  have e (a) : π (z a) = y a := y.liftNormal_commutes N a
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  congr 1
  refine (Finset.card_equiv (Equiv.mulLeft π) fun τ => ?_).symm
  simp [AlgHom.ext_iff, ← e]

theorem sum_move (τ : Gal(N/K)) (G : (E →ₐ[K] N) → ℂ) : ∑ x, G (τ.toAlgHom.comp x) = ∑ x, G x :=
  Fintype.sum_bijective _ (Finite.injective_iff_bijective.1 fun _ _ h => AlgHom.ext fun a => τ.injective (DFunLike.congr_fun h a)) _ _ fun _ => rfl

theorem term_hom [IsGalois K N] {F : Type} [Field F] [NumberField F] [Algebra K F] {x y : E →ₐ[K] F} (g : x.fieldRange ⊔ y.fieldRange = ⊤) {Q : Pl N} {σ : Gal(N/K)}
    (h : IsFr Q (placeAbsNorm₂ (Q.under (𝓞 K))) σ) (δ : Sys E) (z : F →ₐ[K] N) :
    term Q σ (hom (along x.toRingHom δ) (along y.toRingHom δ)) z = term Q σ δ (z.comp x) * conj (term Q σ δ (z.comp y)) := by
  unfold term
  split_ifs with a b c
  · have d := Nat.dvd_one.1 (FrobeniusCycles₂.dvd (by rwa [pow_one]) a)
    have (x : E →ₐ[K] F) : LanglandsGroupStatements.tr (along x.toRingHom δ) (below z.toRingHom Q) = LanglandsGroupStatements.tr δ (below (z.comp x).toRingHom Q) := by
      have t := s_PlacesAndEmbeddings_placesAlongEmbeddingTower K E F x
      have f := Nat.eq_one_of_mul_eq_one_left ((t.1 _).2.1.symm.trans d)
      refine Eq.trans ?_ (congrArg (LanglandsGroupStatements.tr δ) (t.2.2 N z Q)).symm
      refine (congrArg (fun j => (Multiset.map (· ^ j) _).sum) f).trans ?_
      simp only [pow_one, Multiset.map_id']
      rfl
    rw [tr_hom, this, this]
  · exact absurd (congrArg (·.comp y) a) c
  · exact absurd (congrArg (·.comp x) a) ‹¬ σ.toAlgHom.comp (z.comp x) = _›
  · exact absurd (congrArg (·.comp x) a) ‹¬ σ.toAlgHom.comp (z.comp x) = _›
  · let S := (AlgHom.equalizer (σ.toAlgHom.comp z) z).toIntermediateField fun a (h : _ = _) => show _ = _ by rw [map_inv₀, map_inv₀, h]
    have : ⊤ ≤ S := g ▸ sup_le (by rintro _ ⟨a, rfl⟩; exact DFunLike.congr_fun ‹σ.toAlgHom.comp (z.comp x) = _› a)
      (by rintro _ ⟨a, rfl⟩; exact DFunLike.congr_fun ‹σ.toAlgHom.comp (z.comp y) = _› a)
    exact absurd (AlgHom.ext fun a => this IntermediateField.mem_top) a
  all_goals simp

variable (m : CuspidalMembershipAllFields) (r : Recip)
include m r

theorem pairing_automorphicInduction_hom {a b : Sys E} (h : IsWeaklyAutomorphic a) (h' : IsWeaklyAutomorphic b) : IsWeaklyAutomorphic (automorphicInduction K E (hom a b)) ∧ pr (automorphicInduction K E (hom a b)) (ch 1) = pr a b := by
  have w := cuspidalSum_hom (m E) h h'
  obtain ⟨-, i, p, -⟩ := (r K E).2.2 (ch 1) _ (wa_of_cuspidal isCuspidalSystem_one) w
  refine ⟨i, pairing_eq_of_pair ((p _).2 ?_)⟩
  rw [show res E (ch 1 : Sys K) = ch 1 from funext fun v => by simp [res, ch], pair_iff w (wa_of_cuspidal isCuspidalSystem_one), pairing_comm₄, pairing_one_hom h' h, pairing_comm₄]

omit m in
theorem cuspidalSum_along {F : Type} [Field F] [NumberField F] (x : E →+* F) {δ : Sys E} (h : IsWeaklyAutomorphic δ) : IsWeaklyAutomorphic (along x δ) :=
  letI := x.toAlgebra
  ((r E F).2.2 δ 0 h cuspidalSum_zero).1

theorem mackey : Mackey := by
  intro K E N _ _ _ _ _ _ _ _ _ ne δ w
  have fx := trace_automorphicInduction_eq_sum_term K N
  choose Q hQ using (s_fr K N).onto
  choose σ hσ using fun v => (s_fr K N).ex (Q v)
  have o : IsWeaklyAutomorphic (ch 1 : Sys K) := wa_of_cuspidal isCuspidalSystem_one
  let U (p : (E →ₐ[K] N) × (E →ₐ[K] N)) (v) := ∑ τ : Gal(N/K), term (Q v) (σ v) δ (τ.toAlgHom.comp p.1) * conj (term (Q v) (σ v) δ (τ.toAlgHom.comp p.2))
  have key (F : IntermediateField K N) (x y : E →ₐ[K] F) (g : x.fieldRange ⊔ y.fieldRange = ⊤) : ∃ β, IsWeaklyAutomorphic β ∧ LanglandsGroupStatements.tr β =ᶠ[cofinite] U (F.val.comp x, F.val.comp y) ∧
      (pr β (ch 1) = 0 ↔ ¬ ∃ α, Member α (along x.toRingHom δ) ∧ Member α (along y.toRingHom δ)) := by
    obtain ⟨c, pos, hc⟩ := sum_gal F.val
    have wx := cuspidalSum_along r x.toRingHom w
    have wy := cuspidalSum_along r y.toRingHom w
    obtain ⟨a, b⟩ := pairing_automorphicInduction_hom (K := K) m r wx wy
    refine ⟨∑ _i : Fin c, _, IsWeaklyAutomorphic.sum _ _ fun _ _ => a, (fx F ⟨F.val⟩).mono fun v h => ?_, ?_⟩
    · rw [tr_sum, Finset.sum_apply, h _ _ (hQ v) (hQ v ▸ hσ v), ← hc]
      exact Finset.sum_congr rfl fun τ _ => term_hom g (hσ v) δ _
    · rw [pairing_sum_left _ _ (fun _ _ => a) o, b, ← pairing_pos_iff_exists_member wx wy]
      simp [pos.ne']
  have all (p : (E →ₐ[K] N) × (E →ₐ[K] N)) : ∃ (F : IntermediateField K N) (x y : E →ₐ[K] F), x.fieldRange ⊔ y.fieldRange = ⊤ ∧ (F.val.comp x, F.val.comp y) = p := by
    refine ⟨p.1.fieldRange ⊔ p.2.fieldRange, p.1.codRestrict (IntermediateField.toSubalgebra _) fun a => le_sup_left (a := p.1.fieldRange) ⟨a, rfl⟩,
      p.2.codRestrict (IntermediateField.toSubalgebra _) fun a => le_sup_right (b := p.2.fieldRange) ⟨a, rfl⟩, IntermediateField.map_injective (IntermediateField.val _) ?_, rfl⟩
    rw [IntermediateField.map_sup, AlgHom.map_fieldRange, AlgHom.map_fieldRange, ← AlgHom.fieldRange_eq_map, IntermediateField.fieldRange_val]
    rfl
  choose F x y g e using all
  choose β wβ tβ zβ using fun p => key (F p) (x p) (y p) (g p)
  have wa := ((r K E).2.2 0 δ cuspidalSum_zero w).2.1
  have wh := cuspidalSum_hom (m K) wa wa
  obtain ⟨wd, pd⟩ := pairing_automorphicInduction_hom (K := K) m r w w
  have s : pr (∑ _τ : Gal(N/K), hom (automorphicInduction K E δ) (automorphicInduction K E δ)) (ch 1) = pr (∑ _τ : Gal(N/K), automorphicInduction K E (hom δ δ) + ∑ p ∈ Finset.univ.offDiag, β p) (ch 1) := by
    refine pairing_eq_of_tr_mul_conj_eq (IsWeaklyAutomorphic.sum _ _ fun _ _ => wh) o ?_
    filter_upwards [fx E ne, eventually_all.2 tβ] with v h t
    have h := h _ _ (hQ v) (hQ v ▸ hσ v)
    congr 1
    simp only [tr_add, tr_sum, Pi.add_apply, Finset.sum_apply, tr_hom, h, t, e, U]
    rw [Finset.sum_comm (s := Finset.univ.offDiag), ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun τ _ => ?_
    rw [← sum_move τ, ← sum_move τ (term _ _ (hom δ δ)), map_sum, Finset.sum_mul_sum, ← Finset.sum_product', ← Finset.diag_union_offDiag,
      Finset.sum_union (Finset.disjoint_diag_offDiag _), Finset.sum_diag]
    congr 2
    funext z
    unfold term
    split_ifs <;> simp [tr_hom]
  rw [pairing_add_left₆ (IsWeaklyAutomorphic.sum _ _ fun _ _ => wd) (IsWeaklyAutomorphic.sum _ _ fun p _ => wβ p) o, pairing_sum_left _ _ (fun _ _ => wh) o, pairing_sum_left _ _ (fun _ _ => wd) o, pairing_sum_left _ _ (fun p _ => wβ p) o,
    pd, pairing_comm₄, pairing_one_hom wa wa] at s
  simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul] at s
  have z : ∑ p ∈ Finset.univ.offDiag, pr (β p) (ch 1) = 0 ↔ ∀ (F : IntermediateField K N) (x y : E →ₐ[K] F), x ≠ y → x.fieldRange ⊔ y.fieldRange = ⊤ →
      ¬ ∃ α, Member α (along x.toRingHom δ) ∧ Member α (along y.toRingHom δ) := by
    rw [Finset.sum_eq_zero_iff]
    refine ⟨fun h F' x' y' n g' => ?_, fun h p hp => (zβ p).2 (h _ _ _ (fun n => (Finset.mem_offDiag.1 hp).2.2 (by rw [← e p, n])) (g p))⟩
    obtain ⟨β', a, b, c⟩ := key F' x' y' g'
    refine c.1 ((pairing_eq_of_tr_mul_conj_eq a o ?_).trans (h (F'.val.comp x', F'.val.comp y') (Finset.mem_offDiag.2 ⟨by simp, by simp, fun k => n (AlgHom.ext fun a => Subtype.ext (DFunLike.congr_fun k a))⟩)))
    filter_upwards [b, tβ (F'.val.comp x', F'.val.comp y')] with v b t
    rw [b, t, e]
  rw [← z, isCuspidalSystem_iff_pairing_eq_one wa, isCuspidalSystem_iff_pairing_eq_one w]
  have pos := Fintype.card_pos (α := Gal(N/K))
  refine ⟨fun h => ?_, fun h => by simpa [h.1, h.2, pos.ne'] using s⟩
  have : pr δ δ ≠ 0 := fun k => by
    have := ((r K E).2.2 _ δ wa w)
    rw [pairing_eq_of_pair ((this.2.2.1 _).2 (pair_pairing w this.1)), pairing_eq_zero_of_left_eventuallyEq_zero this.1 ((pairing_self_eq_zero_iff w).1 k)] at h
    omega
  have k : pr δ δ = 1 := by
    have : Fintype.card Gal(N/K) * pr δ δ ≤ Fintype.card Gal(N/K) * 1 := by rw [← h]; omega
    have := Nat.le_of_mul_le_mul_left this pos
    omega
  exact ⟨k, by rw [h, k] at s; omega⟩

omit r in
theorem products : Products := by
  intro K _ _ γ γ' c c'
  have o : IsWeaklyAutomorphic (ch 1 : Sys K) := wa_of_cuspidal isCuspidalSystem_one
  have sp (γ : Sys K) (c : IsCuspidalSystem γ) : ∃ ε, IsWeaklyAutomorphic ε ∧ tensorDualSystem γ =ᶠ[cofinite] ch 1 + ε ∧ pr (ch 1) ε = 0 ∧ ∀ α, Member α ε ↔ Member α (tensorDualSystem γ) ∧ ¬ α =ᶠ[cofinite] ch 1 := by
    have w := cuspidalSum_hom (m K) (wa_of_cuspidal c) (wa_of_cuspidal c)
    have p := (pairing_one_hom (wa_of_cuspidal c) (wa_of_cuspidal c)).trans (pairing_self_of_cuspidal c)
    obtain ⟨-, ε, a, b⟩ := (member_iff isCuspidalSystem_one w).2 (by omega)
    rw [pairing_congr₂ o w .rfl b, pairing_add_right₅ o o a, pairing_self_of_cuspidal isCuspidalSystem_one] at p
    refine ⟨ε, a, b, by omega, fun α => ⟨fun h => ⟨member_congr ((member_add o a).2 (.inr h)) .rfl b.symm, fun k => ?_⟩,
      fun h => ((member_add o a).1 (member_congr h.1 .rfl b)).resolve_left fun k => h.2 ((member_iff_of_isCuspidalSystem isCuspidalSystem_one).1 k)⟩⟩
    have := (member_iff isCuspidalSystem_one a).1 (member_congr h k .rfl)
    omega
  obtain ⟨ε, a, b, p, h⟩ := sp γ c
  obtain ⟨ε', a', b', p', h'⟩ := sp γ' c'
  have w := ((m K).ring γ γ' (wa_of_cuspidal c) (wa_of_cuspidal c')).2.1
  have t (v) : LanglandsGroupStatements.tr (fun v => ten (γ v) (γ' v)) v = LanglandsGroupStatements.tr γ v * LanglandsGroupStatements.tr γ' v := by
    simpa [hom, cj, LanglandsGroupStatements.tr, map_multiset_sum] using tr_hom γ (cj γ') v
  rw [isCuspidalSystem_iff_pairing_eq_one w, pairing_eq_of_tr_mul_conj_eq (γ' := tensorDualSystem γ) (δ' := tensorDualSystem γ') w w (.of_forall fun v => by simp only [t, endo_eq, tr_hom, map_mul, Complex.conj_conj]; ring),
    ← pairing_congr₂ (o.add a) (o.add a') b.symm b'.symm, pairing_add_left₆ o a (o.add a'), pairing_add_right₅ o o a', pairing_add_right₅ a o a', pairing_self_of_cuspidal isCuspidalSystem_one, pairing_comm₄ ε, p, p',
    show 1 + 0 + (0 + pr ε ε') = 1 ↔ ¬ 0 < pr ε ε' by omega, pairing_pos_iff_exists_member a a']
  simp only [h, h']
  exact ⟨fun k α x y => by_contra fun n => k ⟨α, ⟨x, n⟩, y, n⟩, fun k ⟨α, x, y⟩ => x.2 (k α x.1 y.1)⟩

end GeneralLinearForms.Cuspidal.MackeyCriterion
