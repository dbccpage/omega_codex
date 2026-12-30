import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part24.Lemmas.Part01
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyThree.Part19.Part49
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwenty.Section02.Part05

noncomputable section
namespace ProPGrothendieck.CurveTowers.X
open Multiplicative ProPGrothendieck.CurveTowers.T
open ProPGrothendieck.CurveTowers.W (Lw)
open ProPGrothendieck.CurveTowers.V (HasRamifiedLayersOver)
open ProPGrothendieck.CurveTowers.X.E (NormsSupportedOn SurjectsOntoAllLevelsOver FreeClassesOnHighLevels LevelSubgroupAt ConjugatesIndependentOn)
theorem gr_tr {G A : Type*} [Group G] [CommGroup A] {N : Subgroup G} [N.Normal] [N.FiniteIndex] (φ : N →* A) (x : N) :
    ∃ (s : Finset (G ⧸ N)) (r : G ⧸ N → G), (∀ q, q ∈ s) ∧ (∀ q, ((r q : G) : G ⧸ N) = q) ∧ φ.transfer (x : G) = ∏ q ∈ s, φ (MulAut.conjNormal (r q)⁻¹ x) := by
  classical
  let T : N.LeftTransversal := default
  refine ⟨@Finset.univ _ N.fintypeQuotientOfFiniteIndex, fun q => (T.2.leftQuotientEquiv q : G), fun q => @Finset.mem_univ _ N.fintypeQuotientOfFiniteIndex q, fun q => T.2.quotientGroupMk_leftQuotientEquiv q, ?_⟩
  rw [MonoidHom.transfer_def φ T, Subgroup.leftTransversals.diff]
  refine Finset.prod_congr rfl fun q _ => congrArg φ (Subtype.ext ?_)
  have hq : (x : G)⁻¹ • q = q := by
    induction q using QuotientGroup.induction_on with
    | H g => exact QuotientGroup.eq.2 (by simpa [mul_assoc] using (inferInstance : N.Normal).conj_mem x x.2 g⁻¹)
  show ((T.2.leftQuotientEquiv q : G))⁻¹ * (((x : G) • T).2.leftQuotientEquiv q : G) = ((T.2.leftQuotientEquiv q : G))⁻¹ * x * ((T.2.leftQuotientEquiv q : G))⁻¹⁻¹
  rw [Subgroup.smul_apply_eq_smul_apply_inv_smul, hq, inv_inv, smul_eq_mul, mul_assoc]
section
variable {p : ℕ} [Fact p.Prime] {G : Type*} [Group G] {N : Subgroup G} [N.Normal] [N.FiniteIndex] (φ : N →* Multiplicative ℤ_[p]) (x : N)
theorem gr_d0 (h : ∀ g : G, (p : ℤ_[p]) ∣ (φ (MulAut.conjNormal g x)).toAdd) : (p : ℤ_[p]) ∣ (φ.transfer (x : G)).toAdd := by
  obtain ⟨s, r, -, -, e⟩ := gr_tr φ x
  rw [e]
  exact Finset.prod_induction _ (fun a : Multiplicative ℤ_[p] => (p : ℤ_[p]) ∣ a.toAdd) (fun _ _ u v => dvd_add u v) (dvd_zero _) fun q _ => h _
theorem gr_d1 (h : ∀ g : G, (p : ℤ_[p]) ∣ (φ (MulAut.conjNormal g x)).toAdd ↔ g ∉ N) : ¬ (p : ℤ_[p]) ∣ (φ.transfer (x : G)).toAdd := by
  classical
  obtain ⟨s, r, m, q, e⟩ := gr_tr φ x
  have hd : (p : ℤ_[p]) ∣ (∏ i ∈ s.erase ((1 : G) : G ⧸ N), φ (MulAut.conjNormal (r i)⁻¹ x)).toAdd :=
    Finset.prod_induction _ (fun a : Multiplicative ℤ_[p] => (p : ℤ_[p]) ∣ a.toAdd) (fun _ _ u v => dvd_add u v) (dvd_zero _) fun i hi =>
      (h _).2 fun c => (Finset.mem_erase.1 hi).1 ((q i).symm.trans ((QuotientGroup.eq_one_iff _).2 (inv_mem_iff.1 c)))
  rw [e, ← Finset.mul_prod_erase s _ (m ((1 : G) : G ⧸ N)), toAdd_mul, dvd_add_left hd, h, not_not]
  exact inv_mem ((QuotientGroup.eq_one_iff _).1 (q _))
end
theorem gr_of (fi : FreeClassesOnHighLevels) : CompleteLayerLemma := by
  classical
  rintro p _ Y a b ⟨U₀, K, τ₀, Nn, a', cl⟩ I τ sf (rfl : U₀ = ⊤) ht cI bg H rd
  have lv : ∀ k x, x ∈ LevelSubgroupAt τ k ↔ (p : ℤ_[p]) ^ k ∣ (τ x).toAdd := fun k x => (Ideal.mem_span_singleton : (τ x).toAdd ∈ Ideal.span {(p : ℤ_[p]) ^ k} ↔ _)
  have lk : ∀ k, B.CharacterLevelSubgroup₂ τ₀ k = LevelSubgroupAt τ k := fun k => Subgroup.ext fun x => (B.mem_Lk_iff τ₀ k x).trans ⟨fun ⟨h, o⟩ => (lv k x).2 (by
    have e : τ₀ ⟨x, h⟩ = τ x := ht ⟨x, h⟩
    rw [← e]; exact o), fun o => ⟨trivial, by
    have e : τ₀ ⟨x, trivial⟩ = τ x := ht ⟨x, trivial⟩
    rw [e]; exact (lv k x).1 o⟩⟩
  refine ⟨fun b u _ => by
    show ∃ d ∈ (I : Set Y.Q), u * d⁻¹ ∈ H.toSubgroup ⊓ B.CharacterLevelSubgroup₂ τ₀ b
    rw [lk]; exact rd b u, ?_⟩
  rintro _ rfl _ ⟨gI, γ, hγ, rfl⟩ gH
  have tg : τ γ.1 = 1 := (ht γ).symm.trans hγ
  have fiH : ∀ V : Subgroup Y.Q, IsOpen (V : Set Y.Q) → V.FiniteIndex := fun V o => have := V.quotient_finite_of_isOpen o; Subgroup.finiteIndex_of_finite_quotient
  have := fiH _ H.isOpen
  have oC : IsOpen (H.toSubgroup.normalCore : Set Y.Q) := Subgroup.isOpen_of_isClosed_of_finiteIndex _ (H.toSubgroup.normalCore_isClosed H.isClosed)
  have oL : ∀ k, IsOpen (LevelSubgroupAt τ k : Set Y.Q) := fun k => lk k ▸ B.isOpen_Lk cl.1.2.1 k
  obtain ⟨k, hk⟩ := (fi p ⟨Y.Q, Y.g, a, b, Y.odd, Y.pro, sf⟩ I τ ⟨⟨H.toSubgroup.normalCore, oC⟩, inferInstance⟩ bg).exists
  have nL : (LevelSubgroupAt τ k).Normal := by unfold LevelSubgroupAt; infer_instance
  have l0 : ∀ y, τ y = 1 → y ∈ LevelSubgroupAt τ k := fun y e => (lv k y).2 (by rw [e, toAdd_one]; exact dvd_zero _)
  obtain ⟨l, cl', id⟩ := hk ⟨⟨H.toSubgroup.normalCore ⊓ LevelSubgroupAt τ k, oC.inter (oL k)⟩, inferInstance⟩ rfl
  obtain ⟨x, xJ, hx⟩ := id 1 (one_mem _)
  have le : H.toSubgroup.normalCore ⊓ LevelSubgroupAt τ k ≤ H.toSubgroup ⊓ LevelSubgroupAt τ k := inf_le_inf_right _ (Subgroup.normalCore_le _)
  have := fiH (H.toSubgroup.normalCore ⊓ LevelSubgroupAt τ k) (oC.inter (oL k))
  let φ : (H.toSubgroup.normalCore ⊓ LevelSubgroupAt τ k).subgroupOf (H.toSubgroup ⊓ LevelSubgroupAt τ k) →* Multiplicative ℤ_[p] := l.comp (Subgroup.subgroupOfEquivOfLe le).toMonoidHom
  have cφ : Continuous φ := cl'.comp (Continuous.subtype_mk (continuous_subtype_val.comp continuous_subtype_val) _)
  have ct : Continuous φ.transfer := W.part19_lemma3 ((oC.inter (oL k)).preimage continuous_subtype_val) cφ
  let E : Y.Q → ℤ_[p] := fun y => if h : y ∈ H.toSubgroup ⊓ LevelSubgroupAt τ k then (φ.transfer ⟨y, h⟩).toAdd else 0
  have Ev : ∀ y (h : y ∈ H.toSubgroup ⊓ LevelSubgroupAt τ k), E y = (φ.transfer ⟨y, h⟩).toAdd := fun y h => dif_pos h
  have e1 : ¬ (p : ℤ_[p]) ∣ E x.1 := by
    rw [Ev _ (le x.2)]
    exact gr_d1 φ ⟨⟨x.1, le x.2⟩, x.2⟩ fun g => (hx g.1 g.2.2).trans (by rw [inv_one, mul_one]; rfl)
  have m2 : γ.1 * x.1 * γ.1⁻¹ ∈ H.toSubgroup.normalCore ⊓ LevelSubgroupAt τ k := (inferInstance : (H.toSubgroup.normalCore ⊓ LevelSubgroupAt τ k).Normal).conj_mem _ x.2 _
  have e2 : (p : ℤ_[p]) ∣ E (γ.1 * x.1 * γ.1⁻¹) := by
    rw [Ev _ (le m2)]
    refine gr_d0 φ ⟨⟨_, le m2⟩, m2⟩ fun g => ?_
    have := (hx (g.1 * γ.1) (mul_mem g.2.2 (l0 _ tg))).2 fun c => gH (by
      rw [inv_one, mul_one] at c
      exact (Subgroup.mul_mem_cancel_left H.toSubgroup g.2.1).1 (Subgroup.normalCore_le _ c.1))
    convert this using 3
    exact congrArg l (Subtype.ext (by simp [mul_assoc]))
  refine ⟨k, E, x.1, ⟨xJ.1, ⟨x.1, trivial⟩, (ht _).trans xJ.2, rfl⟩, ?_, x.2.1, fun c => e1 (c ▸ e2)⟩
  show B.IsClassKillingSubgroup ⊥ (H.toSubgroup ⊓ B.CharacterLevelSubgroup₂ τ₀ k) E
  rw [lk]
  refine ⟨bot_le, ⟨continuousOn_iff_continuous_domRestrict.2 ((continuous_toAdd.comp ct).congr fun y => (Ev y.1 y.2).symm), fun a ha b hb => ?_⟩, fun d hd => ?_⟩
  · rw [Ev _ (mul_mem ha hb), Ev a ha, Ev b hb, ← toAdd_mul, ← map_mul]; rfl
  · rw [Subgroup.mem_bot.1 hd, Ev 1 (one_mem _), show (⟨1, one_mem _⟩ : ↥(H.toSubgroup ⊓ LevelSubgroupAt τ k)) = 1 from rfl, map_one]; rfl
end ProPGrothendieck.CurveTowers.X
