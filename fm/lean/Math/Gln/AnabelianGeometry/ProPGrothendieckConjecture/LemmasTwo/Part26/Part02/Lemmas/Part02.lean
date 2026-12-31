import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part13.Basic
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part08.FirstLemmas.Part01
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwenty.Section02.Part01
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwenty.Section12.Part26

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.T1.B
open Filter IntermediateField ProPGrothendieck.CurveTowers ProPGrothendieck.CurveTowers.F AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
open ProPGrothendieck.CurveTowers.T.L (ResidueDisc₂ IsDiscParameter₂ LocalGaloisTower section12_lemma19 section12_lemma24 tower_isAlgebraic_adjoin_transcendental)
open ProPGrothendieck.CurveTowers.T.B (InertialCentralizer InertialCentralizerPResidual discComap)
open AbsoluteGrothendieck.L0 (Qb)
theorem b1_res {k E F : Type} [Field k] [Field E] [Field F] [Algebra k E] [Algebra k F] (ι : E →ₐ[k] F) (σ : RingAut F) (h : ∀ a, σ a ∈ ι.fieldRange ↔ a ∈ ι.fieldRange) : ∃ γ : RingAut E, ∀ a, ι (γ a) = σ (ι a) := by
  choose f hf using fun a => show ∃ b, ι b = σ (ι a) from (h _).2 ⟨a, rfl⟩
  have i : Function.Injective ι := ι.injective
  refine ⟨.ofBijective (⟨⟨⟨f, i (by simp [hf])⟩, fun a b => i (by simp [hf])⟩, i (by simp [hf]), fun a b => i (by simp [hf])⟩ : E →+* E) ⟨RingHom.injective _, fun b => ?_⟩, hf⟩
  obtain ⟨a, e⟩ := (h (σ.symm (ι b))).1 ⟨b, by simp⟩
  exact ⟨a, i ((hf a).trans (by rw [show ι a = _ from e]; simp))⟩
variable {p : ℕ} [hp : Fact p.Prime]
section
variable {F : Type} [Field F] [Algebra (Qb p) F] {σ τ : RingAut F} {A : Set F}
theorem apply_eq_on_adjoin_of_eq_on_generators (c : ∀ c, σ (algebraMap (Qb p) F c) = τ (algebraMap _ F c)) (h : ∀ a ∈ A, σ a = τ a) : ∀ a ∈ adjoin (Qb p) A, σ a = τ a :=
  (Subfield.closure_le (t := σ.toRingHom.eqLocusField τ.toRingHom)).2 (Set.union_subset (Set.range_subset_iff.2 c) h)
theorem b1_st {g : padicAbsGaloisGroup p} (c : ∀ c, σ (algebraMap (Qb p) F c) = algebraMap _ F (g c)) (h : ∀ a ∈ A, σ a = a) (a) : σ a ∈ adjoin (Qb p) A ↔ a ∈ adjoin (Qb p) A := by
  have k {σ : RingAut F} {g : padicAbsGaloisGroup p} (c : ∀ c, σ (algebraMap (Qb p) F c) = algebraMap _ F (g c)) (h : ∀ a ∈ A, σ a = a) : ∀ a ∈ adjoin (Qb p) A, σ a ∈ adjoin (Qb p) A :=
    (Subfield.closure_le (t := (adjoin (Qb p) A).toSubfield.comap σ.toRingHom)).2 (Set.union_subset (Set.range_subset_iff.2 fun x => show σ _ ∈ adjoin _ A from c x ▸ IntermediateField.algebraMap_mem _ _)
      fun a m => show σ _ ∈ adjoin _ A from (h a m).symm ▸ subset_adjoin _ _ m)
  exact ⟨fun m => by simpa using k (σ := σ.symm) (g := g.symm) (fun x => σ.injective (by simp [c])) (fun a m => σ.injective (by simp [h a m])) _ m, k c h a⟩
theorem b1_g (h : ∀ c : ℚ_[p], σ (algebraMap (Qb p) F (algebraMap _ _ c)) = algebraMap (Qb p) F (algebraMap _ _ c)) : ∃ g : padicAbsGaloisGroup p, ∀ c, σ (algebraMap (Qb p) F c) = algebraMap _ F (g c) := by
  let _ : Algebra ℚ_[p] F := ((algebraMap (Qb p) _).comp (algebraMap ℚ_[p] (Qb p))).toAlgebra
  have : IsScalarTower ℚ_[p] (Qb p) F := .of_algebraMap_eq fun _ => rfl
  exact ⟨(AlgEquiv.ofRingEquiv (f := σ) h).restrictNormal (Qb p), fun c => (AlgEquiv.restrictNormal_commutes (AlgEquiv.ofRingEquiv (f := σ) h) (Qb p) c).symm⟩
end
section
variable {Y : A.P.Su p} {T : BranchedGaloisCover (Qb p) Y.Q} {N : Subfield T.KK} {B B' : Set T.KK}
theorem conj_mem_smallGroup_of_conj_mem (ψ : RingAut T.KK) (h : ∀ θ ∈ InertialCentralizer T N B', ψ * θ * ψ⁻¹ ∈ InertialCentralizer T N B) : ∀ θ ∈ InertialCentralizerPResidual T N B', ψ * θ * ψ⁻¹ ∈ InertialCentralizerPResidual T N B := fun θ m => Subgroup.mem_sInf.2 fun H ⟨_, a, ⟨e, b⟩, S, c⟩ => by
  classical
  let f : InertialCentralizer T N B' →* InertialCentralizer T N B := ((MulAut.conj ψ).toMonoidHom.comp (InertialCentralizer T N B').subtype).codRestrict _ fun θ => h θ θ.2
  have an : InertialCentralizer T N (B' ∪ S.image ψ.symm) ≤ InertialCentralizer T N B' := inf_le_inf_left _ (fixingSubgroup_antitone _ _ (Set.union_subset_union_left _ (Set.union_subset_union_right _ Set.subset_union_left)))
  refine (Subgroup.mem_sInf.1 m (H.comap (MulAut.conj ψ).toMonoidHom ⊓ InertialCentralizer T N B') ⟨inf_le_right, ?_, ?_, S.image ψ.symm, fun τ o => ⟨c ⟨(h τ (an o)).1, (_root_.mem_fixingSubgroup_iff _).2 fun x q => ?_⟩, an o⟩⟩).1
  · rw [Subgroup.inf_subgroupOf_right]
    exact a.comap f
  · rw [Subgroup.inf_relIndex_right]
    exact ((Nat.dvd_prime_pow hp.out).1 ((((H.subgroupOf _).index_comap f).dvd.trans (Subgroup.relIndex_dvd_index_of_normal _ _)).trans b.dvd)).imp fun _ => And.right
  · have k := (_root_.mem_fixingSubgroup_iff _).1 (h τ (an o)).2 x
    rcases q with (q | q | q) | q
    exacts [k (.inl (.inl q)), k (.inl (.inr q)), (congrArg ψ (CurveTowers.T.B.apply_eq_of_mem_inertialCentralizer o (.inr (Finset.mem_image_of_mem _ q)))).trans (ψ.apply_symm_apply x), k (.inr q)]
end
section
variable {Y : T.L.Su p} {T : LocalGaloisTower (Qb p) Y.Q} {v : AbsoluteValue T.KK ℝ} {D : Derivation (Qb p) T.KK T.KK} {Γ : Subgroup (RingAut T.KK)} {φ : RingAut T.KK} {c : MulAut Y.Q} (h : L.ActsOnGroupBy T v Γ φ c)
include h
theorem actsOnGroupBy_pow (j : ℕ) : L.ActsOnGroupBy T v Γ (φ ^ j) (c ^ j) := by
  induction j with
  | zero => exact ⟨continuous_id, fun d => by simp, fun _ => rfl, fun _ _ _ => rfl, fun σ m => by simpa, 1, fun _ => rfl⟩
  | succ j i =>
    obtain ⟨a1, a2, a3, a4, a5, g, a6⟩ := h
    obtain ⟨b1, b2, b3, b4, b5, g', b6⟩ := i
    rw [pow_succ, pow_succ]
    exact ⟨b1.comp a1, fun d => by rw [mul_assoc, a2, ← mul_assoc, b2, mul_assoc]; rfl, fun a => (b3 _).trans (a3 a), fun a k o => (congrArg _ (a4 a k o)).trans (b4 a k o),
      fun σ m => by simpa only [mul_assoc, mul_inv_rev] using b5 _ (a5 σ m), g' * g, fun a => (congrArg _ (a6 a)).trans (b6 _)⟩
theorem b1_mv {x s W} (dx : D x = 1) (co : CurveTowers.T.L.IsUnbranchedDiscParameter₂ T v D W s) : ∃ V, CurveTowers.T.L.IsUnbranchedDiscParameter₂ T v D V (φ.symm s) ∧ φ '' CurveTowers.T.L.LocalDiscRegularFunctions T V = CurveTowers.T.L.LocalDiscRegularFunctions T W ∧ ∀ a, a ∈ V.A ↔ φ a ∈ W.A := by
  obtain ⟨-, hc, ab, -, -, g, cs⟩ := h
  have cm : ∀ d a, T.af (c d) (φ a) = φ (T.af d a) := fun d a => (RingEquiv.congr_fun (hc d) a).symm
  have Z : O.eq_Z v (fx (Qb p) T.af ⊤) φ g.toRingEquiv := ⟨fun a => by simp only [section12_lemma24, c.surjective.forall (p := fun d => T.af d (φ a) = φ a), cm, φ.injective.eq_iff], ab, cs, isom_bar g⟩
  obtain ⟨V, hV, l1⟩ : ∃ V : ResidueDisc₂ T.KK, (∀ a, φ.symm a ∈ V.W ↔ a ∈ W.W) ∧ ∀ a, φ.symm a ∈ V.A ↔ a ∈ W.A := ⟨⟨W.W.comap φ.toRingHom, W.A.comap φ.toRingHom⟩, fun a => by simp, fun a => by simp⟩
  have l0 : ∀ {σ g} {W V : ResidueDisc₂ T.KK}, O.eq_Z v (fx (Qb p) T.af ⊤) σ g → (∀ a, σ a ∈ V.A ↔ a ∈ W.A) → ∀ a ∈ CurveTowers.T.L.LocalDiscRegularFunctions T W, σ a ∈ CurveTowers.T.L.LocalDiscRegularFunctions T V := fun {σ g W V} Z h a ⟨c, c0, i⟩ => by
    refine ⟨g c, by simpa using c0, ?_⟩
    rw [Algebra.smul_def, ← Z.cst, ← map_mul, ← Algebra.smul_def]
    exact i.map_of_comp_eq (σ.toRingHom.restrict _ _ fun b m => (h b).2 m) σ.toRingHom rfl
  refine ⟨V, ⟨CurveTowers.T.L.isDiscParameter_map (g := g.symm) Z.symm hV l1 (O.eq_d1 (tower_isAlgebraic_adjoin_transcendental T (CurveTowers.T.B.b1_tr (D := D) (by simp [dx]))) dx Z.symm) co.1, fun U d u k => c.injective ?_⟩,
    Set.Subset.antisymm (Set.image_subset_iff.2 (l0 Z fun a => by simp [← l1])) fun a m => ⟨_, l0 Z.symm l1 a m, φ.apply_symm_apply a⟩, fun a => by simp [← l1]⟩
  have hU : ∀ a, φ.symm a ∈ U ↔ a ∈ U.comap φ.symm.toRingHom := fun _ => .rfl
  rw [co.2 _ (c d) (CurveTowers.T.L.eq_sz Z.symm hV l1 hU u) (φ.surjective.forall.2 fun a => by rw [← hU, ← hU, cm, φ.symm_apply_apply, φ.symm_apply_apply, k]), map_one]
end
variable {X : Fr p} {σ : RingAut X.T.KK} {κ : MulAut X.P} {K : Subgroup X.P} {N : Subfield X.T.KK}
theorem map_mem_proPQuotientKernel_iff (c : Continuous κ) (h : ∀ d, κ d ∈ K ↔ d ∈ K) (d) : κ d ∈ ProPQuotientKernel p K ↔ d ∈ ProPQuotientKernel p K := by
  have k {κ : MulAut X.P} (c : Continuous κ) (h : ∀ d ∈ K, κ d ∈ K) : ∀ d ∈ ProPQuotientKernel p K, κ d ∈ ProPQuotientKernel p K := by
    rintro _ ⟨d, m, rfl⟩
    exact ⟨⟨_, h d d.2⟩, Subgroup.mem_sInf.2 fun A n => Subgroup.mem_sInf.1 m _ (M.mk_lq ((κ.toMonoidHom.comp K.subtype).codRestrict K fun d => h d d.2) ((c.comp continuous_subtype_val).subtype_mk _) n), rfl⟩
  exact ⟨fun m => by simpa using k (κ := κ.symm) (Continuous.continuous_symm_of_equiv_compact_to_t2 (f := κ.toEquiv) c) (fun d m => (h _).1 (by simpa)) _ m, k c (fun d => (h d).2) d⟩
theorem b1_cl (U : OpenSubgroup X.P) : IsClosed (ProPQuotientKernel p U.toSubgroup : Set X.P) := U.isClosed.isClosedMap_subtype_val _ (by
  rw [Subgroup.coe_sInf]; exact isClosed_biInter fun A n => A.isClosed_of_isOpen n.1)
section
variable (h : ∀ d, σ * X.T.af d = X.T.af (κ d) * σ)
include h
theorem b1_ap (d a) : X.T.af (κ d) (σ a) = σ (X.T.af d a) := (RingEquiv.congr_fun (h d) a).symm
theorem map_mem_fixedField_iff_of_map_mem_iff (k : ∀ d, κ d ∈ K ↔ d ∈ K) (a) : σ a ∈ fx (Qb p) X.T.af K ↔ a ∈ fx (Qb p) X.T.af K := by
  simp only [tower_mem_fixedField_iff, κ.surjective.forall (p := fun d => d ∈ K → X.T.af d (σ a) = σ a), b1_ap h, k, σ.injective.eq_iff]
theorem map_mem_iff_of_map_mem_fixedField_iff (c : IsClosed (K : Set X.P)) (k : ∀ a, σ a ∈ fx (Qb p) X.T.af K ↔ a ∈ fx (Qb p) X.T.af K) (d) : κ d ∈ K ↔ d ∈ K :=
  ⟨fun m => MetabelianQuotients.tw_m X.T c fun z => σ.injective (by rw [← b1_ap h, (tower_mem_fixedField_iff X.T _ _).1 ((k _).2 z.2) _ m]), fun m => MetabelianQuotients.tw_m X.T c fun ⟨z, o⟩ => by
    obtain ⟨z, rfl⟩ := σ.surjective z
    exact (b1_ap h d z).trans (congrArg σ ((tower_mem_fixedField_iff X.T _ _).1 ((k _).1 o) d m))⟩
end
theorem b1_q (md : X.IsModelOverPadicField N) (c : ℚ_[p]) : algebraMap (Qb p) _ (algebraMap _ _ c) ∈ N := let ⟨_, e⟩ := md.2.1; e.ge (Subfield.subset_closure (.inr ⟨c, rfl⟩))
theorem exists_continuous_mulAut_intertwining (md : X.IsModelOverPadicField N) (h : ∀ a ∈ N, σ a = a) : ∃ κ : MulAut X.P, Continuous κ ∧ ∀ d, σ * X.T.af d = X.T.af (κ d) * σ := by
  obtain ⟨g, e⟩ := b1_g fun c => h _ (b1_q md c)
  obtain ⟨κ, k⟩ := (towerGaloisCorrespondence_holds _ _ X.T).2.2.2 σ (md.2.2.1 ▸ b1_st e h)
  exact ⟨κ, (towerGaloisCorrespondence_holds _ _ X.T).2.2.1 g σ κ ∅ ⟨e, k, by simp⟩, fun d => RingEquiv.ext (k d)⟩
theorem inv_mul_map_mem_proPQuotientKernel (st : ST) (C : OpenSubgroup X.P) (n : C.toSubgroup.Normal) (h : ∀ u ∈ C, u⁻¹ * κ u ∈ ProPQuotientKernel p C.toSubgroup) (d) : d⁻¹ * κ d ∈ ProPQuotientKernel p C.toSubgroup := (st p X C).2.2 _ n fun u m => by
  have : (ProPQuotientKernel p C.toSubgroup).Normal := ⟨fun a o g => (map_mem_proPQuotientKernel_iff (κ := MulAut.conj g) (by show Continuous fun x => g * x * g⁻¹; fun_prop) (fun x => (n.mem_comm_iff.trans (by simp) : g * x * g⁻¹ ∈ _ ↔ _)) a).2 o⟩
  have := QuotientGroup.eq.2 (h _ (n.conj_mem u m d))
  simp only [map_mul, map_inv, QuotientGroup.mk_mul, QuotientGroup.mk_inv, ← QuotientGroup.eq.2 (h u m)] at this
  rw [← QuotientGroup.eq_one_iff, show d⁻¹ * κ d * u * (d⁻¹ * κ d)⁻¹ * u⁻¹ = d⁻¹ * (κ d * u * (κ d)⁻¹) * d * u⁻¹ by group]
  simp only [QuotientGroup.mk_mul, QuotientGroup.mk_inv, ← this]
  group
theorem map_pPowerRootOfUnity_eq_self (st : ST) (h : IsTameInertialTrivialOnProP X N σ κ) (x : Qb p) (k : ℕ) (o : x ^ p ^ k = 1) : σ (algebraMap _ _ x) = algebraMap _ _ x := by
  obtain ⟨s⟩ := (st p X ⊤).1
  obtain ⟨-, s0, -, s1, s2, -, s4, -⟩ := s.ok
  obtain ⟨γ, e⟩ := b1_res s.ι σ (s1 ▸ map_mem_fixedField_iff_of_map_mem_iff h.2.1.2.2.1 (map_mem_proPQuotientKernel_iff h.2.1.2.1 fun _ => .rfl))
  rw [← s.ι.commutes, ← e, s4 γ (s0.forall.2 fun u => RingEquiv.ext fun a => s.ι.injective ?_) _ k (by rw [← map_pow, o, map_one])]
  show s.ι (γ (s.T.af _ a)) = s.ι (s.T.af _ (γ a))
  rw [e, s2, ← b1_ap h.2.1.2.2.1, ← e, ← inv_mul_cancel_right (κ u) u, H.tower_action_mul_apply, ← s2]
  exact (tower_mem_fixedField_iff X.T _ _).1 (s1.le ⟨_, rfl⟩) _ (h.2.2.2 u)
theorem map_mem_normalCore_iff {H : Subgroup X.P} [H.FiniteIndex] (h : ∀ d ∈ H, κ d ∈ H) (d) : κ d ∈ H.normalCore ↔ d ∈ H.normalCore := by
  have le : H ≤ H.comap κ.toMonoidHom := h
  have := Subgroup.relIndex_mul_index le
  rw [H.index_comap_of_surjective κ.surjective, mul_eq_right₀ Subgroup.FiniteIndex.index_ne_zero, Subgroup.relIndex_eq_one] at this
  exact κ.surjective.forall.trans (forall_congr' fun b => by rw [← map_inv, ← map_mul, ← map_mul]; exact ⟨fun m => this m, h _⟩)
variable {E : Type} [Field E] [Algebra (Qb p) E] {ι : E →ₐ[Qb p] X.T.KK} {U : OpenSubgroup X.P} (hι : ι.fieldRange = fx (Qb p) X.T.af (ProPQuotientKernel p U.toSubgroup))
include hι
theorem exists_preimage_of_mem_fixedField {a} (m : a ∈ fx (Qb p) X.T.af U) : ∃ b, ι b = a := hι.ge (H.tower_fixedField_antitone₂ (Subgroup.map_subtype_le _) m)
theorem exists_normal_form_of_layer (md : X.IsModelOverPadicField N) : ∃ (G : Finset E) (N₁ : Subfield E), N₁ = Subfield.closure (G ∪ Set.range fun c : ℚ_[p] => algebraMap (Qb p) _ (algebraMap _ _ c)) ∧ adjoin (Qb p) (ι '' G) = fx (Qb p) X.T.af U ∧
    (adjoin (Qb p) (N₁ : Set E)).map ι = fx (Qb p) X.T.af U ∧ Normal N₁ E ∧ ∀ τ : RingAut E, (∀ a ∈ N₁, τ a = a) → ∃ σ : RingAut X.T.KK, (∀ a ∈ N, σ a = a) ∧ ∀ a, ι (τ a) = σ (ι a) := by
  classical
  obtain ⟨B, e⟩ := md.2.1
  obtain ⟨Z, z⟩ := H.fg_fixedField_openSubgroup X U
  have nU : ∀ a ∈ N, a ∈ fx (Qb p) X.T.af U := fun a m => tower_fixedField_top_le X.T _ (md.2.2.1.le (subset_adjoin _ _ m))
  have u : ∀ a ∈ B ∪ Z, a ∈ fx (Qb p) X.T.af U := fun a m => (Finset.mem_union.1 m).elim (fun o => nU a (e.ge (Subfield.subset_closure (.inl o)))) fun o => z.le (subset_adjoin _ _ o)
  obtain ⟨G, g⟩ : ∃ G : Finset E, ι '' G = ↑(B ∪ Z) := ⟨(B ∪ Z).preimage ι ι.injective.injOn, by rw [Finset.coe_preimage]; exact Set.image_preimage_eq_of_subset fun a m => exists_preimage_of_mem_fixedField hι (u a m)⟩
  obtain ⟨N₁, n⟩ : ∃ N₁, N₁ = Subfield.closure (G ∪ Set.range fun c : ℚ_[p] => algebraMap (Qb p) E (algebraMap _ _ c)) := ⟨_, rfl⟩
  have g1 : ∀ a ∈ G, a ∈ N₁ := fun a m => n.ge (Subfield.subset_closure (.inl m))
  have g2 : adjoin (Qb p) (ι '' G) = fx (Qb p) X.T.af U := g ▸ le_antisymm (adjoin_le_iff.2 u) (z.ge.trans (adjoin.mono _ _ _ (by simp)))
  have n1 : N ≤ N₁.map ι.toRingHom := e.le.trans (Subfield.closure_le.2 (Set.union_subset (fun a m => (g.ge (Finset.mem_union_left _ m)).imp fun b o => ⟨g1 b o.1, o.2⟩)
    (Set.range_subset_iff.2 fun c => ⟨_, n.ge (Subfield.subset_closure (.inr ⟨c, rfl⟩)), ι.commutes _⟩)))
  choose f f1 f2 using fun a : N => show ∃ b ∈ N₁, ι b = a from n1 a.2
  have i : Function.Injective fun a : N₁ => ι a := ι.injective.comp Subtype.val_injective
  let _ : Algebra N N₁ := RingHom.toAlgebra ⟨⟨⟨fun a => ⟨_, f1 a⟩, i (by simp [f2])⟩, fun a b => i (by simp [f2])⟩, i (by simp [f2]), fun a b => i (by simp [f2])⟩
  let _ := ι.toRingHom.toAlgebra
  have : IsScalarTower N N₁ X.T.KK := .of_algebraMap_eq fun a => (f2 a).symm
  have := md.2.2.2
  have := Normal.tower_top_of_normal N N₁ X.T.KK
  have fN (σ : X.T.KK ≃ₐ[N₁] X.T.KK) : ∀ a ∈ N, σ.toRingEquiv a = a := fun a m => (show ι _ = a from f2 ⟨a, m⟩) ▸ σ.commutes ⟨_, f1 ⟨a, m⟩⟩
  have : Normal N₁ (IsScalarTower.toAlgHom N₁ E X.T.KK).fieldRange := normal_iff_forall_map_le'.2 fun σ _ ⟨a, m, o⟩ => by
    obtain ⟨κ, c, k⟩ := exists_continuous_mulAut_intertwining md (fN σ)
    obtain ⟨γ, q⟩ := b1_g fun c => fN σ _ (b1_q md c)
    exact o ▸ hι.ge ((map_mem_fixedField_iff_of_map_mem_iff k (map_mem_proPQuotientKernel_iff c (map_mem_iff_of_map_mem_fixedField_iff k U.isClosed (g2 ▸ b1_st q fun _ ⟨b, m, o⟩ => o ▸ σ.commutes ⟨b, g1 b m⟩))) a).2 (hι.le m))
  refine ⟨G, N₁, n, g2, le_antisymm (map_le_iff_le_comap.2 (adjoin_le_iff.2 (n.le.trans ((Subfield.closure_le (t := ((fx (Qb p) X.T.af U).comap ι).toSubfield)).2 (Set.union_subset (fun a m => u _ (g.le ⟨a, m, rfl⟩))
    (Set.range_subset_iff.2 fun c => IntermediateField.algebraMap_mem _ _)))))) (g2.ge.trans (adjoin_le_iff.2 (Set.image_mono fun a m => subset_adjoin _ _ (g1 a m)))),
    .of_algEquiv (h := this) (AlgEquiv.ofInjectiveField (IsScalarTower.toAlgHom N₁ E X.T.KK)).symm, fun τ h => ⟨_, fN ((AlgEquiv.ofRingEquiv (f := τ) fun a : N₁ => h a a.2).liftNormal _), fun a => ((AlgEquiv.ofRingEquiv (f := τ) fun a : N₁ => h a a.2).liftNormal_commutes X.T.KK a).symm⟩⟩
theorem b1_tw (s : LayerProPTower X U.toSubgroup) : ∃ (af : s.Y.Q →* RingAut E) (a : _) (b : _) (c : _) (d : _), (∀ u z, ι (af (s.r u) z) = X.T.af u (ι z)) ∧ A.P.CentralizerFixesRootsOfUnity (⟨E, af, a, b, c, d⟩ : BranchedGaloisCover (Qb p) s.Y.Q) ∧
    ∀ V q, IsPlaceTrivialOnConstants (Qb p) V → (∀ z, af q z ∈ V ↔ z ∈ V) → q = 1 := by
  obtain ⟨-, -, -, s1, s2, s3, s4, -⟩ := s.ok
  let j : s.T.KK ≃ₐ[Qb p] E := ((AlgEquiv.ofInjectiveField s.ι).trans (equivOfEq (s1.trans hι.symm))).trans (AlgEquiv.ofInjectiveField ι).symm
  have hj (z) : ι (j z) = s.ι z := congrArg Subtype.val ((AlgEquiv.ofInjectiveField ι).apply_symm_apply _)
  let af : s.Y.Q →* RingAut E := .mk' (fun q => (j.symm.toRingEquiv.trans (s.T.af q)).trans j.toRingEquiv) fun q r => RingEquiv.ext fun z => by simp
  have e (q z) : af q (j z) = j (s.T.af q z) := by simp [af]
  have ur : ∀ (V : ValuationSubring E) q, (∀ c, algebraMap (Qb p) E c ∈ V) → V ≠ ⊤ → (∀ z, af q z ∈ V ↔ z ∈ V) → q = 1 := fun V q c n h =>
    s3.2 ⟨V.comap j.toRingEquiv.toRingHom, fun x => show j _ ∈ V from j.commutes x ▸ c x, fun o => n (top_unique (j.surjective.forall.2 fun z _ => o.ge (ValuationSubring.mem_top z)))⟩ q fun z =>
      show j z ∈ V ↔ j _ ∈ V by rw [← e, h]
  have m : (fx (Qb p) s.T.af ⊤).map j.toAlgHom = fx (Qb p) af ⊤ := by
    rw [fx, adjoin_map]
    exact congrArg _ (Set.ext (j.surjective.forall.2 fun z => j.injective.mem_set_image.trans (by simp only [Set.mem_ofPred_eq, e, j.injective.eq_iff])))
  refine ⟨af, ⟨fun q c => by rw [← j.commutes, e, s.T.lin.1], j.surjective.forall.2 fun z => by simpa only [e, j.injective.eq_iff] using s.T.lin.2 z⟩,
    fun q r o => s.T.inj (RingEquiv.ext fun z => j.injective (by rw [← e, o, e])), ?_, ⟨∅, fun O q n o => absurd (ur _ q O.2.1 O.2.2 fun z => (o z).symm) n⟩,
    fun u => j.surjective.forall.2 fun z => by rw [e, hj, hj, s2], fun σ h => j.surjective.forall.2 fun z k o => ?_, fun V q l => ur V q (SurfaceActionLimitTower.A.place_algebraMap_mem l) l.1⟩
  · let i := ((fx (Qb p) s.T.af ⊤).equivMap j.toAlgHom).trans (equivOfEq m)
    let _ := i.toRingEquiv.toRingHom.toAlgebra
    have : IsScalarTower (Qb p) (fx (Qb p) s.T.af ⊤) (fx (Qb p) af ⊤) := .of_algebraMap_eq fun c => (i.commutes c).symm
    have : FiniteDimensional (fx (Qb p) s.T.af ⊤) (fx (Qb p) af ⊤) := .of_surjective (Algebra.linearMap _ _) i.surjective
    exact exists_genus_of_finite_extension s3.1
  · exact j.symm_apply_eq.1 (s4 ((j.toRingEquiv.trans σ).trans j.symm.toRingEquiv) (fun q => RingEquiv.ext fun y => j.injective (by
      simpa [← e] using RingEquiv.congr_fun (h q).eq (j y))) z k (j.injective (by simpa using o)))
end ProPGrothendieck.MotivicMarkedExtensions.T1.B
