import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Reduction.Part08
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part07.Lemmas.Part09
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part24.SecondLemmas.Part03
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.GoodReduction.FreeActionCyclic

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.T1.GoodReductionTowerFrames
open Filter Topology
open ProPGrothendieck.MotivicMarkedExtensions.T1.B (ProPQuotientKernel)
section
variable {p : ℕ} [hp : Fact p.Prime] {P : Type} [Group P] [TopologicalSpace P]
def classModPrimePow {E : P → ℤ_[p]} (h : E ∈ HomClassModule p) (r : ℕ) : P →* Multiplicative (ZMod (p ^ r)) :=
  .mk' (fun d => .ofAdd (PadicInt.toZModPow r (E d))) fun a b => by rw [(mem_homClassModule_iff.1 h).2, map_add, ofAdd_add]
theorem isLocallyConstant_classModPrimePow {E : P → ℤ_[p]} (h : E ∈ HomClassModule p) (r : ℕ) : IsLocallyConstant (classModPrimePow h r) :=
  (((IsLocallyConstant.iff_continuous _).2 (CurveFamilyReduction.continuous_padicInt_toZModPow p r)).comp_continuous (mem_homClassModule_iff.1 h).1).comp Multiplicative.ofAdd
theorem classModPrimePow_eq_one_of_eq_zero {E : P → ℤ_[p]} (h : E ∈ HomClassModule p) (r : ℕ) {d : P} (e : E d = 0) : classModPrimePow h r d = 1 := by simp [classModPrimePow, e]
theorem g1_z {E : P → ℤ_[p]} (h : E ∈ HomClassModule p) {d : P} (e : ∀ r, classModPrimePow h r d = 1) : E d = 0 :=
  PadicInt.ext_of_toZModPow.1 fun r => by rw [map_zero]; exact Multiplicative.ofAdd.injective (e r)
theorem isPGroup_multiplicative_zmod_pow₈ (r : ℕ) : IsPGroup p (Multiplicative (ZMod (p ^ r))) := .of_card (n := r) (by simp)
omit hp in
theorem g1_fin {g : ℕ} {a b : Fin g → P} (s : IsProPSurfaceGroup p a b) (H : Type) [Group H] [Finite H] (hH : IsPGroup p H) : {t : P →* H | IsLocallyConstant t}.Finite := by
  refine Set.Finite.of_finite_image (f := fun t => (t ∘ a, t ∘ b)) (Set.toFinite _) fun t ht u hu e => ?_
  have hr : rel (t ∘ a) (t ∘ b) = 1 := by rw [← ProSigmaSurfaceGroups.map_surfaceRel, s.2.1, map_one]
  exact (s.2.2 _ hH _ _ hr).unique ⟨ht, rfl, rfl⟩ ⟨hu, (congrArg Prod.fst e).symm, (congrArg Prod.snd e).symm⟩
variable [IsTopologicalGroup P] [CompactSpace P]
theorem g1_sep (kn : ProPQuotientKernel p (⊤ : Subgroup P) = ⊥) {N : Subgroup P} (nN : N.Normal) (cN : IsClosed (N : Set P)) {d : P} (h : d ∉ N) :
    ∃ (H : Type) (_ : Group H) (_ : Finite H) (t : P →* H), IsPGroup p H ∧ IsLocallyConstant t ∧ N ≤ t.ker ∧ t d ≠ 1 := by
  obtain ⟨Q, ⟨oQ, nQ, e, iQ⟩, hQ⟩ := G.exists_layer_disjoint_of_isClosed (p := p) (U := (⊤ : Subgroup P)) isClosed_univ (C := {y | y * d⁻¹ ∈ N}) (cN.preimage (continuous_id.mul continuous_const)) fun k hk m => by
    rw [kn, Subgroup.mem_bot] at hk
    subst hk
    exact h (by simpa using inv_mem (show 1 * d⁻¹ ∈ N from m))
  have nQ' : (Q.map (⊤ : Subgroup P).subtype).Normal := nQ.map _ fun y => ⟨⟨y, trivial⟩, rfl⟩
  have oQ' : IsOpen (Q.map (⊤ : Subgroup P).subtype : Set P) := (isOpen_univ (X := P)).isOpenMap_subtype_val _ oQ
  let O : Subgroup P := N ⊔ Q.map (⊤ : Subgroup P).subtype
  have oO : IsOpen (O : Set P) := Subgroup.isOpen_mono le_sup_right oQ'
  have := O.quotient_finite_of_isOpen oO
  have := QuotientGroup.discreteTopology oO
  refine ⟨P ⧸ O, inferInstance, inferInstance, QuotientGroup.mk' O, fun q => QuotientGroup.induction_on q fun u => ⟨e, (QuotientGroup.eq_one_iff (u ^ p ^ e)).2
    (Subgroup.mem_sup_right ⟨⟨u, trivial⟩ ^ p ^ e, iQ ▸ Q.pow_index_mem _, rfl⟩)⟩, (IsLocallyConstant.iff_continuous _).2 QuotientGroup.continuous_mk,
    fun y hy => (QuotientGroup.eq_one_iff y).2 (Subgroup.mem_sup_left hy), fun e1 => ?_⟩
  have m' : d ∈ (↑(N ⊔ Q.map (⊤ : Subgroup P).subtype) : Set P) := (QuotientGroup.eq_one_iff d).1 e1
  rw [Subgroup.mul_normal] at m'
  obtain ⟨y, hy, _, ⟨q, hq, rfl⟩, e2⟩ := Set.mem_mul.1 m'
  exact hQ q hq (show q.1 * d⁻¹ ∈ N by rw [← e2]; simpa using hy)
omit [IsTopologicalGroup P] in
theorem g1_cpt {K : ℕ → Subgroup P} (an : Antitone K) (cl : ∀ i, IsClosed (K i : Set P)) {O : Subgroup P} (o : IsOpen (O : Set P)) (h : ⨅ i, K i ≤ O) : ∃ j, K j ≤ O := by
  by_contra! n
  obtain ⟨y, hy⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed (fun i => (K i : Set P) ∩ (O : Set P)ᶜ) (fun i => Set.inter_subset_inter_left _ (an (Nat.le_succ i)))
    (fun i => by obtain ⟨y, a, b⟩ := SetLike.not_le_iff_exists.1 (n i); exact ⟨y, a, b⟩) ((cl 0).inter o.isClosed_compl).isCompact fun i => (cl i).inter o.isClosed_compl
  exact (Set.mem_iInter.1 hy 0).2 (h (Subgroup.mem_iInf.2 fun i => (Set.mem_iInter.1 hy i).1))
end
section
variable {p : ℕ} [hp : Fact p.Prime] {P : Type} [Group P] [TopologicalSpace P] {m n : ℕ}
abbrev auxiliaryGroupType (m n : ℕ) : Type := FreeGroup (Fin m ⊕ Fin n)
def g1L (m n : ℕ) : Subgroup (auxiliaryGroupType m n) := ⁅(⊤ : Subgroup (auxiliaryGroupType m n)), Subgroup.normalClosure (Set.range (FreeGroup.of ∘ Sum.inr))⁆
def g1R (A : Subgroup (MulAut P)) (M : Set P) (x : Fin m ⊕ Fin n → P) (V : Subgroup (auxiliaryGroupType m n)) [V.Normal] (ψ : P →* auxiliaryGroupType m n ⧸ V) : Prop :=
  IsLocallyConstant ψ ∧ (∀ i, ∃ v ∈ g1L m n, ψ (x i) = ((FreeGroup.of i * v : auxiliaryGroupType m n) : auxiliaryGroupType m n ⧸ V)) ∧ (∀ d ∈ M, ∃ v ∈ g1L m n, ψ d = (v : auxiliaryGroupType m n ⧸ V)) ∧
    ∀ e ∈ A, ∃ f : auxiliaryGroupType m n →* auxiliaryGroupType m n, ∀ y (u : auxiliaryGroupType m n), ψ y = (u : auxiliaryGroupType m n ⧸ V) → ψ (e y) = (f u : auxiliaryGroupType m n ⧸ V)
theorem closure_range_mk_freeGroup_of_eq_top (V : Subgroup (auxiliaryGroupType m n)) [V.Normal] : Subgroup.closure (Set.range (QuotientGroup.mk' V ∘ FreeGroup.of)) = ⊤ := by
  rw [Set.range_comp, ← MonoidHom.map_closure, FreeGroup.closure_range_of, Subgroup.map_top_of_surjective _ (QuotientGroup.mk'_surjective V)]
theorem g1_lev [IsTopologicalGroup P] [CompactSpace P] [TotallyDisconnectedSpace P] (q8 : Q8) {g : ℕ} {a b : Fin g → P} (p2 : p ≠ 2) (s : IsProPSurfaceGroup p a b) {N₀ : Subgroup P} {Λ : Submodule ℤ_[p] (P → ℤ_[p])} {M : Set P}
    {x : Fin m ⊕ Fin n → P} {E : Fin m ⊕ Fin n → P → ℤ_[p]} (is : IsSaturatedIsotropic Λ) (bs : AreDualBases₂ N₀ Λ M x E) {A : Subgroup (MulAut P)} (cA : ¬ p ∣ Nat.card A) (hA : ∀ e ∈ A, Continuous e ∧ (∀ d ∈ N₀, e d ∈ N₀) ∧ ∀ d ∈ M, e d ∈ M)
    (V : Subgroup (auxiliaryGroupType m n)) [V.Normal] {k : ℕ} (iV : V.index = p ^ k) (fi : ∀ f : auxiliaryGroupType m n →* auxiliaryGroupType m n, ∀ u ∈ V, f u ∈ V) : ∃ ψ, g1R A M x V ψ := by
  have sj : Function.Surjective (QuotientGroup.mk' V) := QuotientGroup.mk'_surjective V
  have : Finite (auxiliaryGroupType m n ⧸ V) := Nat.finite_of_card_ne_zero (iV.trans_ne (pow_ne_zero _ hp.out.ne_zero))
  have nL : ((g1L m n).map (QuotientGroup.mk' V)).Normal := Subgroup.Normal.map (by unfold g1L; infer_instance) _ sj
  have lf : ∀ w : Fin m ⊕ Fin n → auxiliaryGroupType m n ⧸ V, ∃ f : auxiliaryGroupType m n →* auxiliaryGroupType m n, ∀ i, (f (FreeGroup.of i) : auxiliaryGroupType m n ⧸ V) = w i := fun w => by
    choose w' hw using fun i => sj (w i)
    exact ⟨FreeGroup.lift w', fun i => by rw [FreeGroup.lift_apply_of]; exact hw i⟩
  obtain ⟨ψ, lc, h1, h2, h3⟩ := q8 p P g a b p2 s N₀ Λ M m n x E (auxiliaryGroupType m n ⧸ V) (QuotientGroup.mk' V ∘ FreeGroup.of) ((Subgroup.normalClosure (Set.range (FreeGroup.of ∘ Sum.inr))).map (QuotientGroup.mk' V)) ((g1L m n).map (QuotientGroup.mk' V))
    is bs (.of_card iV) (closure_range_mk_freeGroup_of_eq_top V) (by rw [Subgroup.map_normalClosure _ _ sj, ← Set.range_comp]; rfl) (by rw [g1L, Subgroup.map_commutator, Subgroup.map_top_of_surjective _ sj]) A cA hA fun w => by
      obtain ⟨f, hf⟩ := lf w
      exact ⟨QuotientGroup.map V V f (fi f), funext fun i => hf i⟩
  refine ⟨ψ, lc, fun i => ?_, fun d hd => ?_, fun e he => ?_⟩
  · obtain ⟨v, hv, e⟩ := h1 i
    exact ⟨v, hv, by rw [QuotientGroup.mk_mul]; exact eq_mul_of_inv_mul_eq e.symm⟩
  · obtain ⟨v, hv, e⟩ := h2 d hd
    exact ⟨v, hv, e.symm⟩
  · obtain ⟨α, hα⟩ := h3 e he
    obtain ⟨f, hf⟩ := lf fun i => α (QuotientGroup.mk' V (FreeGroup.of i))
    have k : α.comp (QuotientGroup.mk' V) = (QuotientGroup.mk' V).comp f := FreeGroup.ext_hom _ _ fun i => (hf i).symm
    exact ⟨f, fun y u e => by rw [hα, e]; exact DFunLike.congr_fun k u⟩
theorem exists_compatible_homs_through_levels {g : ℕ} {a b : Fin g → P} (s : IsProPSurfaceGroup p a b) {A : Subgroup (MulAut P)} {M : Set P} {x : Fin m ⊕ Fin n → P} (U : ℕ → Subgroup (auxiliaryGroupType m n)) [∀ j, (U j).Normal] (an : Antitone U) (iU : ∀ j, ∃ k, (U j).index = p ^ k)
    (fi : ∀ j (f : auxiliaryGroupType m n →* auxiliaryGroupType m n), ∀ u ∈ U j, f u ∈ U j) (ex : ∀ j, ∃ ψ, g1R A M x (U j) ψ) :
    ∃ χ : ∀ i, P →* auxiliaryGroupType m n ⧸ U i, (∀ i, g1R A M x (U i) (χ i)) ∧ ∀ i i', i ≤ i' → ∀ y (u : auxiliaryGroupType m n), χ i' y = u → χ i y = u := by
  choose ψ hψ using ex
  let W : Ultrafilter ℕ := Ultrafilter.of atTop
  have le : (W : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  have key : ∀ i, ∃ χ : P →* auxiliaryGroupType m n ⧸ U i, IsLocallyConstant χ ∧ ∀ᶠ j in (W : Filter ℕ), ∀ y (u : auxiliaryGroupType m n), ψ j y = u → χ y = u := fun i => by
    obtain ⟨k, hk⟩ := iU i
    have : Finite (auxiliaryGroupType m n ⧸ U i) := Nat.finite_of_card_ne_zero (hk.trans_ne (pow_ne_zero _ hp.out.ne_zero))
    have ev : ∀ᶠ j in (W : Filter ℕ), ∃ χ ∈ {t : P →* auxiliaryGroupType m n ⧸ U i | IsLocallyConstant t}, ∀ y (u : auxiliaryGroupType m n), ψ j y = u → χ y = u :=
      ((eventually_ge_atTop i).filter_mono le).mono fun j hj => ⟨(QuotientGroup.map (U j) (U i) (.id _) (an hj)).comp (ψ j), (hψ j).1.comp _, fun y u e => by rw [MonoidHom.comp_apply, e]; rfl⟩
    obtain ⟨χ, c, h⟩ := (Ultrafilter.eventually_exists_mem_iff (g1_fin s _ (.of_card hk))).1 ev
    exact ⟨χ, c, h⟩
  choose χ c1 c2 using key
  refine ⟨χ, fun i => ?_, fun i i' h y u e => ?_⟩
  · obtain ⟨j, hj⟩ := (c2 i).exists
    obtain ⟨-, r1, r2, r3⟩ := hψ j
    refine ⟨c1 i, fun k => (r1 k).imp fun v a => ⟨a.1, hj _ _ a.2⟩, fun d hd => (r2 d hd).imp fun v a => ⟨a.1, hj _ _ a.2⟩, fun e he => ?_⟩
    obtain ⟨f, hf⟩ := r3 e he
    refine ⟨f, fun y u eq => ?_⟩
    obtain ⟨u', hu'⟩ := QuotientGroup.mk_surjective (ψ j y)
    have e1 := hj y u' hu'.symm
    rw [hj (e y) (f u') (hf y u' hu'.symm)]
    exact (QuotientGroup.eq.2 (by simpa using fi i f _ (QuotientGroup.eq.1 (eq.symm.trans e1)))).symm
  · obtain ⟨j, h1, h2⟩ := ((c2 i).and (c2 i')).exists
    obtain ⟨u', hu'⟩ := QuotientGroup.mk_surjective (ψ j y)
    rw [h1 y u' hu'.symm]
    exact (QuotientGroup.eq.2 (an h (QuotientGroup.eq.1 (e.symm.trans (h2 y u' hu'.symm))))).symm
end
end ProPGrothendieck.MotivicMarkedExtensions.T1.GoodReductionTowerFrames
