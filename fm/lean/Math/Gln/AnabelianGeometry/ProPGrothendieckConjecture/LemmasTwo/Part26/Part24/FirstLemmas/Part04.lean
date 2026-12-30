import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part24.FirstLemmas.Part05

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.T1.GoodReductionTowerFrames
open Filter Topology
open ProPGrothendieck.MotivicMarkedExtensions.T1.B (ProPQuotientKernel)
section
variable {p : ℕ} [hp : Fact p.Prime] {P : Type} [Group P] [TopologicalSpace P] [IsTopologicalGroup P] [CompactSpace P] {m n : ℕ}
theorem g1_end (q5 : Q5) (kn : ProPQuotientKernel p (⊤ : Subgroup P) = ⊥) {N₀ : Subgroup P} {Λ : Submodule ℤ_[p] (P → ℤ_[p])} {M : Set P} {x : Fin m ⊕ Fin n → P} {E : Fin m ⊕ Fin n → P → ℤ_[p]} (fq : QuotientIsFreeProP p N₀) (is : IsSaturatedIsotropic Λ) (bs : AreDualBases₂ N₀ Λ M x E)
    {A : Subgroup (MulAut P)} (U : ℕ → Subgroup (auxiliaryGroupType m n)) [∀ j, (U j).Normal] (iU : ∀ j, ∃ k, (U j).index = p ^ k) (fi : ∀ j (f : auxiliaryGroupType m n →* auxiliaryGroupType m n), ∀ u ∈ U j, f u ∈ U j)
    (cof : ∀ (H : Type) [Group H] [Finite H], IsPGroup p H → ∃ j, ∀ f : auxiliaryGroupType m n →* H, U j ≤ f.ker) (χ : ∀ i, P →* auxiliaryGroupType m n ⧸ U i) (hχ : ∀ i, g1R A M x (U i) (χ i))
    (cmp : ∀ i i', i ≤ i' → ∀ y (u : auxiliaryGroupType m n), χ i' y = u → χ i y = u) : ∃ N ≤ N₀, QuotientIsFreeProP p N ∧ IsClassesKilling N Λ ∧ ∀ e ∈ A, ∀ d ∈ N, e d ∈ N := by
  have hM : ∀ d, d ∈ M ↔ d ∈ N₀ ∧ ∀ F ∈ Λ, F d = 0 := fun d => by rw [bs.1]; rfl
  have fG : ∀ j, Finite (auxiliaryGroupType m n ⧸ U j) := fun j => let ⟨_, hk⟩ := iU j; Nat.finite_of_card_ne_zero (hk.trans_ne (pow_ne_zero _ hp.out.ne_zero))
  have pG : ∀ j, IsPGroup p (auxiliaryGroupType m n ⧸ U j) := fun j => let ⟨_, hk⟩ := iU j; .of_card hk
  have cm : ∀ j, ∀ v ∈ g1L m n, (v : auxiliaryGroupType m n ⧸ U j) ∈ commutator (auxiliaryGroupType m n ⧸ U j) := fun j v hv => by
    have : (g1L m n).map (QuotientGroup.mk' (U j)) ≤ ⁅(⊤ : Subgroup (auxiliaryGroupType m n ⧸ U j)), ⊤⁆ := by
      rw [g1L, Subgroup.map_commutator]
      exact Subgroup.commutator_mono le_top le_top
    exact this ⟨v, hv, rfl⟩
  have fr : ∀ j (H : Subgroup (auxiliaryGroupType m n ⧸ U j)), (∀ i, χ j (x i) ∈ H) → H = ⊤ := fun j H h => (q5 p _ (pG j)).1 H (eq_top_iff.2 (by
    rw [← closure_range_mk_freeGroup_of_eq_top (U j), Subgroup.closure_le]
    rintro _ ⟨i, rfl⟩
    obtain ⟨v, hv, e⟩ := (hχ j).2.1 i
    have e' : (QuotientGroup.mk' (U j) ∘ FreeGroup.of) i = χ j (x i) * (v : auxiliaryGroupType m n ⧸ U j)⁻¹ := by rw [e, QuotientGroup.mk_mul, mul_inv_cancel_right]; rfl
    rw [SetLike.mem_coe, e']
    exact mul_mem (Subgroup.mem_sup_left (h i)) (inv_mem (Subgroup.mem_sup_right (cm j v hv)))))
  have uq : ∀ j (H : Type) [Group H] (t t' : P →* H), (χ j).ker ≤ t.ker → (χ j).ker ≤ t'.ker → (∀ i, t (x i) = t' (x i)) → t = t' := fun j H _ t t' k k' e => MonoidHom.ext fun y => by
    obtain ⟨y', hy', e'⟩ := (fr j ((t.eqLocus t').map (χ j)) fun i => ⟨x i, e i, rfl⟩).ge (Subgroup.mem_top (χ j y))
    have kk : y'⁻¹ * y ∈ (χ j).ker := by rw [MonoidHom.mem_ker, map_mul, map_inv, e', inv_mul_cancel]
    have e1 := k kk
    have e2 := k' kk
    rw [MonoidHom.mem_ker, map_mul, map_inv, inv_mul_eq_one] at e1 e2
    rw [← e1, ← e2]
    exact hy'
  have fa : ∀ (H : Type) [Group H] [Finite H], IsPGroup p H → ∀ t : P →* H, IsLocallyConstant t → M ⊆ t.ker → (∀ v ∈ g1L m n, FreeGroup.lift (t ∘ x) v = 1) → ∃ j, (χ j).ker ≤ t.ker := fun H _ _ pH t lc mk kl => by
    obtain ⟨j, hj⟩ := cof H pH
    have e : t = (QuotientGroup.lift (U j) (FreeGroup.lift (t ∘ x)) (hj _)).comp (χ j) := (bs.2.2.2.2.2 H pH).2 t _ lc ((hχ j).1.comp _) mk (fun d hd => by
        obtain ⟨v, hv, e⟩ := (hχ j).2.2.1 d hd
        rw [SetLike.mem_coe, MonoidHom.mem_ker, MonoidHom.comp_apply, e]
        exact kl v hv) (funext fun i => by
        obtain ⟨v, hv, e⟩ := (hχ j).2.1 i
        rw [Function.comp_apply, Function.comp_apply, MonoidHom.comp_apply, e]
        exact ((map_mul (FreeGroup.lift (t ∘ x)) _ _).trans (by rw [kl v hv, mul_one, FreeGroup.lift_apply_of]; rfl)).symm)
    exact ⟨j, fun d hd => by rw [MonoidHom.mem_ker, DFunLike.congr_fun e d, MonoidHom.comp_apply, MonoidHom.mem_ker.1 hd, map_one]⟩
  have aK : Antitone fun i => (χ i).ker := fun i i' h y hy => (cmp i i' h y 1 hy).trans (QuotientGroup.mk_one _)
  have oK : ∀ i, IsOpen ((χ i).ker : Set P) := fun i => (hχ i).1.isOpen_fiber 1
  have cK : ∀ i, IsClosed ((χ i).ker : Set P) := fun i => (χ i).ker.isClosed_of_isOpen (oK i)
  have dn : ∀ (H : Type) [Group H] (t : P →* H), IsLocallyConstant t → ⨅ i, (χ i).ker ≤ t.ker → ∃ j, (χ j).ker ≤ t.ker := fun H _ t lc h => g1_cpt aK cK (lc.isOpen_fiber 1) h
  have kf : ∀ F ∈ Λ, ∀ d ∈ ⨅ i, (χ i).ker, F d = 0 := fun F hF d hd => g1_z (is.1 hF) fun r => by
    have : NeZero (p ^ r) := ⟨pow_ne_zero _ hp.out.ne_zero⟩
    obtain ⟨j, hj⟩ := fa _ (isPGroup_multiplicative_zmod_pow₈ r) (classModPrimePow (is.1 hF) r) (isLocallyConstant_classModPrimePow _ r) (fun y hy => classModPrimePow_eq_one_of_eq_zero _ r (((hM y).1 hy).2 F hF)) fun v hv =>
      Abelianization.commutator_subset_ker _ (Subgroup.commutator_mono le_rfl le_top hv)
    exact hj (Subgroup.mem_iInf.1 hd j)
  refine ⟨⨅ i, (χ i).ker, fun d hd => by_contra fun nd => ?_, ⟨Subgroup.normal_iInf_normal fun _ => inferInstance, ?_, kn ▸ bot_le, m + n, x ∘ finSumFinEquiv.symm, fun G _ _ pGG α => ?_⟩,
    fun F => ⟨fun h => ⟨is.1 h, kf F h⟩, fun ⟨h, z⟩ => ?_⟩, fun e he d hd => Subgroup.mem_iInf.2 fun i => ?_⟩
  · obtain ⟨H, _, _, t, pH, lc, k, ne⟩ := g1_sep kn fq.1 fq.2.1 nd
    have nc : Subgroup.normalClosure (Set.range (FreeGroup.of ∘ Sum.inr)) ≤ (FreeGroup.lift (t ∘ x)).ker := Subgroup.normalClosure_le_normal (by
      rintro _ ⟨i, rfl⟩
      simpa using k (bs.2.2.2.1 i))
    obtain ⟨j, hj⟩ := fa H pH t lc (fun y hy => k ((hM y).1 hy).1) fun v hv => nc (Subgroup.commutator_le_right _ _ hv)
    exact ne (hj (Subgroup.mem_iInf.1 hd j))
  · rw [Subgroup.coe_iInf]
    exact isClosed_iInter cK
  · obtain ⟨j, hj⟩ := cof G pGG
    choose v hv ev using (hχ j).2.1
    have θz : ∀ i, QuotientGroup.map (U j) (U j) (FreeGroup.lift fun i => FreeGroup.of i * v i) (fi j _) (QuotientGroup.mk' (U j) (FreeGroup.of i)) = χ j (x i) := fun i => by
      rw [ev i]
      exact congrArg (QuotientGroup.mk' (U j)) FreeGroup.lift_apply_of
    have sθ : Function.Surjective (QuotientGroup.map (U j) (U j) (FreeGroup.lift fun i => FreeGroup.of i * v i) (fi j _)) := MonoidHom.range_eq_top.1 (fr j _ fun i => ⟨_, θz i⟩)
    let θ := MulEquiv.ofBijective _ ⟨Finite.injective_iff_surjective.2 sθ, sθ⟩
    have tx : ∀ i, (QuotientGroup.lift (U j) (FreeGroup.lift (α ∘ finSumFinEquiv)) (hj _)).comp (θ.symm.toMonoidHom.comp (χ j)) (x i) = α (finSumFinEquiv i) := fun i => by
      have : θ.symm (χ j (x i)) = QuotientGroup.mk' (U j) (FreeGroup.of i) := θ.symm_apply_eq.2 (θz i).symm
      rw [MonoidHom.comp_apply, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, this]
      exact FreeGroup.lift_apply_of
    have kt : (χ j).ker ≤ ((QuotientGroup.lift (U j) (FreeGroup.lift (α ∘ finSumFinEquiv)) (hj _)).comp (θ.symm.toMonoidHom.comp (χ j))).ker := fun d hd => by
      rw [MonoidHom.mem_ker, MonoidHom.comp_apply, MonoidHom.comp_apply, MonoidHom.mem_ker.1 hd, map_one, map_one]
    refine ⟨_, ⟨((hχ j).1.comp θ.symm.toMonoidHom).comp _, (iInf_le _ j).trans kt, funext fun k => by rw [Function.comp_apply, Function.comp_apply, tx, Equiv.apply_symm_apply]⟩, fun t2 ⟨lc2, k2, v2⟩ => ?_⟩
    obtain ⟨j', hj'⟩ := dn G t2 lc2 k2
    exact uq (max j j') G _ _ ((aK (le_max_right j j')).trans hj') ((aK (le_max_left j j')).trans kt) fun i => by
      rw [tx, ← v2, Function.comp_apply, Function.comp_apply, Equiv.symm_apply_apply]
  · have sΛ : ∑ i, F (x i) • E i ∈ Λ := Submodule.sum_mem _ fun i _ => Λ.smul_mem _ (bs.2.1 ▸ Submodule.subset_span ⟨i, rfl⟩)
    have h' : F - ∑ i, F (x i) • E i ∈ HomClassModule p := sub_mem h (is.1 sΛ)
    have zx : ∀ k, (F - ∑ i, F (x i) • E i) (x k) = 0 := fun k => by
      simp only [Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rw [Finset.sum_eq_single k (fun i _ ne => by rw [(bs.2.2.1 i).2 k ne.symm, mul_zero]) (by simp), (bs.2.2.1 k).1, mul_one, sub_self]
    have zN : ∀ d ∈ ⨅ i, (χ i).ker, (F - ∑ i, F (x i) • E i) d = 0 := fun d hd => by rw [Pi.sub_apply, z d hd, kf _ sΛ d hd, sub_zero]
    have z' : F - ∑ i, F (x i) • E i = 0 := funext fun y => g1_z h' fun r => by
      obtain ⟨j, hj⟩ := dn _ (classModPrimePow h' r) (isLocallyConstant_classModPrimePow _ r) fun d hd => classModPrimePow_eq_one_of_eq_zero _ r (zN d hd)
      rw [uq j _ (classModPrimePow h' r) 1 hj (fun _ _ => rfl) fun i => classModPrimePow_eq_one_of_eq_zero _ r (zx i)]
      rfl
    rw [sub_eq_zero.1 z']
    exact sΛ
  · obtain ⟨f, hf⟩ := (hχ i).2.2.2 e he
    rw [MonoidHom.mem_ker, hf d 1 (Subgroup.mem_iInf.1 hd i), map_one]
    rfl
end
theorem g1_of (q5 : Q5) (q6 : Q6) (q8 : Q8) (q9 : Q9) : G1 := by
  intro p _ P _ _ _ _ _ g a b p2 s kn A cA nA N₀ Λ₀ Λ fq kd l0 is st
  obtain ⟨m, n, M, x, E, bs⟩ := q6 p P g a b p2 s kn N₀ Λ₀ Λ fq kd l0 is
  obtain ⟨U, an, hU, cof⟩ := q9 p (Fin m ⊕ Fin n)
  have nU : ∀ j, (U j).Normal := fun j => (hU j).1
  have hM : ∀ d, d ∈ M ↔ d ∈ N₀ ∧ ∀ F ∈ Λ, F d = 0 := fun d => by rw [bs.1]; rfl
  obtain ⟨χ, hχ, cmp⟩ := exists_compatible_homs_through_levels (A := A) (M := M) (x := x) s U an (fun j => (hU j).2.1) (fun j => (hU j).2.2) fun j => by
    obtain ⟨k, hk⟩ := (hU j).2.1
    exact g1_lev q8 p2 s is bs nA (fun e he => ⟨cA e he, (st e he).1, fun d hd => (hM _).2 ⟨(st e he).1 d ((hM d).1 hd).1, fun F hF => ((hM d).1 hd).2 _ ((st e he).2 F hF)⟩⟩) (U j) hk ((hU j).2.2)
  exact g1_end q5 kn fq is bs U (fun j => (hU j).2.1) (fun j => (hU j).2.2) cof χ hχ cmp
end ProPGrothendieck.MotivicMarkedExtensions.T1.GoodReductionTowerFrames
