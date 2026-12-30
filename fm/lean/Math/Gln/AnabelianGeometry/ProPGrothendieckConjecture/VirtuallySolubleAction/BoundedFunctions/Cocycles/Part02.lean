import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.BoundedFunctions.Cocycles.FixedVector
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.UniversalCharacter.DeckGroupFaithful
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.UniversalCharacter.ValueSpan
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.JumpDivisors.Walls
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.Logarithms.LeafAction.Cocycles
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.SurfaceGroupCase.Cohomology.StableSubspaces

noncomputable section
namespace ProPGrothendieck.VirtuallySolubleAction
open ProPGrothendieck.IR Module Submodule Finsupp Matrix Filter
open scoped Kronecker
section
variable {p : ℕ} [Fact p.Prime] {U K n A : Type} [Group U] [TopologicalSpace U] [Group K] [Fintype n] [DecidableEq n] [CommRing A] (r : K →* MulAut U) (x : n → U) (J : K → Matrix n n A)
def ulH (e : A →+* ℂ_[p]) (ψ : Pt p U) : Prop := Continuous ψ ∧ (∀ k y, ψ (r k y) = ψ y) ∧ ∀ c ∈ ContinuousTwistedCocycles ψ, (c ∘ x = 0 → c = 0) ∧ ∀ k, c ∘ r k ∈ ContinuousTwistedCocycles ψ ∧ (J k).map e *ᵥ (c ∘ x) = (c ∘ r k) ∘ x
variable {r x J} {e e' : A →+* ℂ_[p]} {ψ χ : Pt p U}
omit [Group K] in
theorem specialisedRepresentation_of_apply (k v) : specialisedRepresentation (FreeMonoid.lift J) e (.of k) v = (J k).map e *ᵥ v := by simp [specialisedRepresentation]
theorem dj_range_of_exists_linearCombination (h : ulH r x J e ψ) (h' : ulH r x J e' χ) (b : ∃ b, linearCombination ℂ_[p] (specialisedRepresentation (FreeMonoid.lift J) e') b = 0 ∧ hasFixedVectorOnSteps (specialisedRepresentation (FreeMonoid.lift J) e) b ⊤) : OnlyTrivialCommonConstituent (Set.range fun k => ⇑(r k)) ψ χ := by
  classical
  obtain ⟨b, b1, b2⟩ := b
  let τ : FreeMonoid K →* End ℂ_[p] (U → ℂ_[p]) := FreeMonoid.lift fun k => LinearMap.funLeft _ _ (r k)
  choose t ht using show ∀ w, ∃ k, ∀ c, τ w c = c ∘ r k from fun w => by
    induction w using FreeMonoid.inductionOn' with
    | one => exact ⟨1, fun c => by simp⟩
    | of_mul k w ih => exact ih.elim fun k' o => ⟨k' * k, fun c => by rw [map_mul, End.mul_apply, o, map_mul]; rfl⟩
  have tr := fun e ψ (h : ulH r x J e ψ) => hasFixedVectorOnSteps_transfer_snd ((ContinuousTwistedCocycles ψ).map ((LinearMap.funLeft ℂ_[p] ℂ_[p] x).prod .id)) (fun c ⟨d, m, o⟩ => (congrArg Prod.snd o).symm.trans ((h.2.2 d m).1 (congrArg Prod.fst o)))
    (prod_stable_freeMonoid_of_generators (specialisedRepresentation (FreeMonoid.lift J) e) τ _ (by rintro k _ ⟨c, m, rfl⟩; exact ⟨_, ((h.2.2 c m).2 k).1, Prod.ext (((h.2.2 c m).2 k).2.symm.trans (specialisedRepresentation_of_apply k _).symm) rfl⟩)) b
  have key : ∀ S' S, b.mapDomain (fun w => ⇑(r (t w))) ∈ an (Set.range fun k => ⇑(r k)) S' S ↔ ∀ c ∈ S, linearCombination ℂ_[p] τ b c ∈ S' := fun S' S => (and_iff_right fun k m =>
    (Finset.mem_image.1 (mapDomain_support m)).elim fun w o => ⟨_, o.2⟩).trans (forall₂_congr fun c _ => by
      rw [sum_mapDomain_index (by simp) (by simp [add_smul]), linearCombination_apply, LinearMap.finsupp_sum_apply]; simp only [LinearMap.smul_apply, ht])
  rintro S' S T' T ⟨s1, s2, s3, s4⟩ ⟨-, t2, -⟩ o
  obtain ⟨v, v1, v2, v3⟩ := (tr e ψ h).2 b2 S' S (fun c m => ⟨_, ⟨c, s2.2.1 m, rfl⟩, rfl⟩) (fun w => by simp only [ht]; exact ⟨s2.2.2 _ ⟨_, rfl⟩, s1.2.2 _ ⟨_, rfl⟩⟩) s3
    ((key _ _).1 (o ▸ (key _ _).2 fun c m => ((tr e' χ h').1 b1 _ ⟨c, t2.2.1 m, rfl⟩).symm ▸ zero_mem T'))
  have le : S' ≤ S ⊓ ⨅ k, S'.comap (τ (.of k) - 1) := le_inf s3.le (le_iInf fun k c m => sub_mem (s1.2.2 _ ⟨k, rfl⟩ c m) m)
  have := s4 _ ⟨s1.1.trans le, inf_le_left.trans s2.2.1, by
    rintro _ ⟨k, rfl⟩ c m
    convert add_mem (le ((mem_iInf _).1 m.2 k)) m using 1
    exact (sub_add_cancel _ c).symm⟩ (SetLike.lt_iff_le_and_exists.2 ⟨le, v, mem_inf.2 ⟨v1, (mem_iInf _).2 fun k => v3 _⟩, v2⟩) inf_le_left
  refine sup_le s1.1 (span_le.2 ?_)
  rintro _ ⟨_, ⟨k, rfl⟩, c, m, rfl⟩
  exact (mem_iInf _).1 (this.ge m).2 k
variable {Γ : Type} [Group Γ] {k : Γ → U → U} {s : K → Γ} {d : ℕ}
def ulD (ρ : Γ →* Matrix (Fin d) (Fin d) ℂ_[p]) : Γ →* End ℂ_[p] (Matrix (Fin d) (Fin d) ℂ_[p]) :=
  ⟨⟨fun g => LinearMap.mulLeftRight _ (ρ g, ρ g⁻¹), LinearMap.ext (by simp)⟩, fun _ _ => LinearMap.ext (by simp [mul_assoc])⟩
theorem hasFixedVectorOnSteps_adjoint_transfer (h : ulH r x J e ψ) (hk : Set.range k = Set.range fun κ => ⇑(r κ)) (hs : ∀ κ, k (s κ) = r κ) (ρ : Γ →* Matrix (Fin d) (Fin d) ℂ_[p]) (l : Fin d → ContinuousTwistedCocycles ψ) (li : LinearIndependent ℂ_[p] ((TwistedCoboundaries ψ).mkQ ∘ (↑) ∘ l))
    (ac : ∀ g i, (l i).1 ∘ k g - ∑ j, ρ g i j • (l j).1 ∈ TwistedCoboundaries ψ) (b) : (∀ g, ∃ κ, ulD ρ g = ulD ρ (s κ)) ∧ (linearCombination ℂ_[p] (specialisedRepresentation (FreeMonoid.lift fun κ => (J κ)ᵀ ⊗ₖ J κ⁻¹) e) b = 0 →
      ∀ a, linearCombination ℂ_[p] ((ulD ρ).comp (FreeMonoid.lift s)) b a = 0) ∧ (hasFixedVectorOnSteps (specialisedRepresentation (FreeMonoid.lift fun κ => (J κ)ᵀ ⊗ₖ J κ⁻¹) e) b ⊤ → hasFixedVectorOnSteps ((ulD ρ).comp (FreeMonoid.lift s)) b ⊤) := by
  have bz := twistedCoboundaries_le_cocycles h.1
  let L : Matrix (Fin d) n ℂ_[p] := .of fun i => (l i).1 ∘ x
  have vL : ∀ u, u ᵥ* L = (∑ i, u i • (l i).1) ∘ x := fun u => funext fun j => by simp [L, vecMul, dotProduct]
  have mz : ∀ u : Fin d → ℂ_[p], ∑ i, u i • (l i).1 ∈ ContinuousTwistedCocycles ψ := fun u => sum_mem fun i _ => smul_mem _ _ (l i).2
  have i : ∀ u, u ᵥ* L ∈ (TwistedCoboundaries ψ).map (LinearMap.funLeft ℂ_[p] ℂ_[p] x) → u = 0 := fun u ⟨c, m, o⟩ => funext (Fintype.linearIndependent_iff.1 li u (by
    rw [sub_eq_zero.1 ((h.2.2 _ (sub_mem (bz m) (mz u))).1 (sub_eq_zero.2 (o.trans (vL u))))] at m
    simpa only [map_sum, map_smul, Function.comp_apply] using (show (TwistedCoboundaries ψ).mkQ _ = 0 from (Quotient.mk_eq_zero _).2 m)))
  have R : ∀ g κ, k g = r κ → ulR ((TwistedCoboundaries ψ).map (LinearMap.funLeft ℂ_[p] ℂ_[p] x)) L ((J κ).map e) (ρ g) := by
    rintro g κ o u _ ⟨c, m, rfl⟩
    refine ⟨_, add_mem (sum_mem (t := .univ) fun i _ => smul_mem _ (u i) (ac g i)) m, ?_⟩
    rw [vL, vL, show (∑ i, u i • (l i).1) ∘ x + LinearMap.funLeft ℂ_[p] ℂ_[p] x c = (∑ i, u i • (l i).1 + c) ∘ x from rfl, ((h.2.2 _ (add_mem (mz u) (bz m))).2 κ).2, o]
    obtain ⟨a, rfl⟩ := mem_span_singleton.1 m
    funext j
    simp only [LinearMap.funLeft_apply, Pi.add_apply, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, Function.comp_apply, h.2.1, smul_eq_mul, mul_sub, Finset.sum_sub_distrib, vecMul, dotProduct, Finset.sum_mul, Finset.mul_sum, mul_assoc]
    rw [Finset.sum_comm]; ring
  have iv : ∀ g g', ρ g * ρ g' = 1 → ρ g⁻¹ = ρ g' := fun g g' o => by rw [← mul_one (ρ g⁻¹), ← o, ← mul_assoc, ← map_mul]; simp
  have R' : ∀ g κ, k g = r κ → ρ g⁻¹ = ρ (s κ⁻¹) := fun g κ o => iv _ _ (((R _ _ o).mul (R _ _ (hs κ⁻¹))).uq i (Z' := 1) (fun u v m => by simpa using m) fun u => by
    rw [← mulVec_mulVec, vL, ((h.2.2 _ (mz u)).2 κ).2, ((h.2.2 _ ((h.2.2 _ (mz u)).2 κ).1).2 κ⁻¹).2, one_mulVec]
    funext j; simp only [Function.comp_apply, map_inv, MulAut.apply_inv_self])
  obtain ⟨Y, y1, y2, y3⟩ := exists_kronecker_stable_submodule i
  have := hasFixedVectorOnSteps_transfer_snd Y y1 (prod_stable_freeMonoid_of_generators (specialisedRepresentation (FreeMonoid.lift fun κ => (J κ)ᵀ ⊗ₖ J κ⁻¹) e) ((ulD ρ).comp (FreeMonoid.lift s)) Y fun κ z m => by
    convert y3 _ _ _ _ (R _ _ (hs κ)) (R _ _ (hs κ⁻¹)) z m using 2
    · rw [specialisedRepresentation_of_apply]; congr 1; ext; simp
    · rw [← R' _ _ (hs κ)]; rfl) b
  refine ⟨fun g => (hk.le ⟨g, rfl⟩).imp fun κ o => congrArg (LinearMap.mulLeftRight _) (Prod.ext ((R _ _ o.symm).uq i (R _ _ (hs κ)) fun _ => rfl) ((R' _ _ o.symm).trans (R' _ _ (hs κ)).symm)), fun o a => ?_, y2 ▸ this.2⟩
  obtain ⟨z, m, rfl⟩ := y2.ge (mem_top (x := a))
  exact this.1 o z m
variable {V : Type} [Group V] [TopologicalSpace V]
def pointMapCondition (ω : Pt p V → Pt p U) : Prop := ∃ j : U → V, ∃ ζ ∈ FiniteOrderCharacters₂ p U, Continuous j ∧ ∀ Ψ y, ω Ψ y = Ψ (j y) * ζ y
theorem exists_finiteOrderCharacter_satisfying {R : Pt p V → Prop} (h : HoldsAtGeneralFiniteOrderPoints R) : ∃ ψ ∈ FiniteOrderCharacters₂ p V, R ψ := by
  obtain ⟨S, a, b⟩ := h
  obtain ⟨l, c, o⟩ := exists_padicInt_hom_ne_one_on_finset S a
  obtain ⟨m, hm⟩ := ((eventually_all_finset S).2 fun y w => eventually_dvd_prime_pow_padicInt (a := (l y).toAdd) (o y w)).exists
  obtain ⟨E, u, -, v⟩ := exists_padicInt_character_isPrimitiveRoot (p := p) (m + 1)
  have w : E.comp l ∈ FiniteOrderCharacters₂ p V := IsLocallyConstant.comp_continuous (f := l) u c
  exact ⟨_, w, b _ w (fun y q => (congrArg E (q l c)).trans (map_one E)) fun y q z => by
    simpa using (pow_dvd_pow_iff PadicInt.prime_p.ne_zero PadicInt.prime_p.not_isUnit).1 (((v _).1 z).trans (hm y q))⟩
variable [CompactSpace U]
theorem exists_boundedFunctionRing_pullback [IsTopologicalGroup V] (fv : HasFreeFiniteRankHomology p V) {ω : Pt p V → Pt p U} (h : pointMapCondition ω) : ∃ π : Br p U →+* Br p V, ∀ Ψ : ContinuousCharacterPoint p V, ∃ c, (vl Ψ).comp π = vl ⟨ω Ψ.1, c⟩ := by
  obtain ⟨j, ζ, z, c, o⟩ := h
  have cω : ∀ Ψ : ContinuousCharacterPoint p V, Continuous (ω Ψ.1) := fun Ψ => ((Ψ.2.comp c).mul (IsLocallyConstant.continuous z)).congr fun y => (o _ y).symm
  refine ⟨(RingHom.pi fun Ψ => vl ⟨ω Ψ.1, cω Ψ⟩).codRestrict _ fun f => ?_, fun Ψ => ⟨cω Ψ, rfl⟩⟩
  obtain ⟨φ, m, q⟩ := exists_boundedFunction_eq_value f
  convert (mem_Bf_iff_comp_val_mem_Br _).1 ((boundedRingNoetherianFactorial_holds p V fv).2.2.2.2.2 U j ω ζ z c o φ m) using 1
  exact funext fun Ψ => (q ⟨_, cω Ψ⟩).symm
omit [Group K] in
theorem exists_kills_and_hasFixedVectorOnSteps_family (J : K → Matrix n n (Br p U)) (o : ∀ κ, (J κ).map (vl ⟨1, continuous_const⟩) = 1) (P : Set (ContinuousCharacterPoint p U)) (ne : P.Nonempty) : ∃ Φ : Pt p U → Pt p U → Prop, (∃ ψ ∈ P, Φ ψ.1 1) ∧
    (∀ (V : Type) [Group V] [TopologicalSpace V] [IsTopologicalGroup V] (ω ω' : Pt p V → Pt p U) (Ψ : Pt p V), HasFreeFiniteRankHomology p V → pointMapCondition ω → pointMapCondition ω' → Continuous Ψ → Φ (ω Ψ) (ω' Ψ) → HoldsOffThinSet fun Ψ => Φ (ω Ψ) (ω' Ψ)) ∧
    ∀ ψ ∈ P, ∀ χ : ContinuousCharacterPoint p U, Φ ψ.1 χ.1 → ∃ b, linearCombination ℂ_[p] (specialisedRepresentation (FreeMonoid.lift J) (vl χ)) b = 0 ∧ hasFixedVectorOnSteps (specialisedRepresentation (FreeMonoid.lift J) (vl ψ)) b ⊤ := by
  obtain ⟨q, g, a, b, ⟨_, ⟨ψ, m, rfl⟩, c⟩, h⟩ := exists_kills_and_hasFixedVectorOnSteps_of_coprime (FreeMonoid.lift J) (vl '' P) (ne.image _)
  refine ⟨fun ψ χ => ∀ c c', IsCoprime (q.map (vl ⟨ψ, c⟩)) (g.map (vl ⟨χ, c'⟩)), ⟨ψ, m, fun _ _ => c _ fun w => ?_⟩, fun V _ _ _ ω ω' Ψ fv u u' c t => ?_, fun ψ m χ t => h _ ⟨ψ, m, rfl⟩ _ (t ψ.2 χ.2)⟩
  · induction w using FreeMonoid.inductionOn' with
    | one => simp
    | of_mul k w ih => rw [map_mul, Matrix.map_mul, ih, FreeMonoid.lift_eval_of, o, mul_one]
  obtain ⟨π, v⟩ := exists_boundedFunctionRing_pullback fv u
  obtain ⟨π', v'⟩ := exists_boundedFunctionRing_pullback fv u'
  have := fun Ψ => map_resultant_ne_zero_iff_isCoprime₂ (a.map π) (b.map π') (vl Ψ)
  simp only [Polynomial.map_map, fun Ψ => (v Ψ).2, fun Ψ => (v' Ψ).2] at this
  exact Th_iff_exists_ne_zero_function.2 ⟨_, Br_ne_zero_iff_exists_value_ne_zero.2 ⟨⟨Ψ, c⟩, (this _).2 (t _ _)⟩, fun Ψ w _ _ => (this Ψ).1 w⟩
theorem map_trivial_point_eq_one [IsTopologicalGroup U] [TotallyDisconnectedSpace U] {J : K → Matrix n n (Br p U)} (hJ : ∀ Ψ : ContinuousCharacterPoint p U, ulH r x J (vl Ψ) Ψ.1) (z2 : ∀ w, ∃ c ∈ ContinuousTwistedCocycles (1 : Pt p U), c ∘ x = w) : ∀ k, (J k).map (vl ⟨1, continuous_const⟩) = 1 := fun k => toLin'.injective (LinearMap.ext fun w => by
    obtain ⟨c, m, rfl⟩ := z2 w
    rw [toLin'_apply, toLin'_apply, (((hJ ⟨1, continuous_const⟩).2.2 c m).2 k).2, one_mulVec]
    have ad : ∀ s t, c (s * t) = c s + c t := by simpa using (mem_Zc_iff_continuous_cocycle.1 m).2
    refine funext fun i => show c (r k (x i)) = c (x i) from ?_
    rw [← inv_mul_cancel_right (r k (x i)) (x i), ad, add_eq_right]
    by_contra n
    obtain ⟨s, o, n, -⟩ := exists_mem_ch_ne_one_of_additive (mem_Zc_iff_continuous_cocycle.1 m).1 ad n
    exact n (by rw [map_mul, (hJ ⟨s, IsLocallyConstant.continuous o⟩).2.1, ← map_mul, mul_inv_cancel, map_one]))
omit [CompactSpace U] in
theorem exists_not_killedByPadicCharacters_mul_pow (S : Finset (U × U)) (s1 : ∀ z ∈ S, ¬ killedByPadicCharacters p z) : ∃ m, ∀ z ∈ S, ¬ killedByPadicCharacters p (z.1 * z.2 ^ (p * m + 1)) := by
  have hp : Fact p.Prime := inferInstance
  obtain ⟨m, hm⟩ := (S.finite_toSet.biUnion (t := fun z => {m : ℕ | killedByPadicCharacters p (z.1 * z.2 ^ (p * m + 1))}) fun z w => Set.Subsingleton.finite fun i v j v' => by_contra fun n => s1 z w fun l c => by
    have q : ∀ l : U →* Multiplicative ℤ_[p], Continuous l → l z.1 = 1 ∧ l z.2 = 1 := fun l c => by
      have v := v l c
      have v' := v' l c
      rw [map_mul, map_pow] at v v'
      have : l z.2 = 1 := IsOfFinOrder.eq_one' (by_contra fun o => n (by simpa [hp.out.ne_zero] using injective_pow_iff_not_isOfFinOrder.2 o (mul_left_cancel (v.trans v'.symm))))
      exact ⟨by simpa [this] using v, this⟩
    rw [← Prod.fst_mul_snd z, map_mul, show l (z.1, 1) = 1 from (q (l.comp (.inl U U)) (c.comp (.prodMk_left 1))).1, one_mul]
    exact (q (l.comp (.inr U U)) (c.comp (.prodMk_right 1))).2).exists_notMem
  exact ⟨m, fun z w o => hm (Set.mem_biUnion w o)⟩
omit [CompactSpace U] in
theorem ul_of_action_mod_coboundaries (h : ulH r x J e ψ) (h' : ulH r x J e' χ) (b : ∃ b, linearCombination ℂ_[p] (specialisedRepresentation (FreeMonoid.lift fun κ => (J κ)ᵀ ⊗ₖ J κ⁻¹) e') b = 0 ∧ hasFixedVectorOnSteps (specialisedRepresentation (FreeMonoid.lift fun κ => (J κ)ᵀ ⊗ₖ J κ⁻¹) e) b ⊤)
    (Γ : Type) [Group Γ] (k : Γ → U → U) (d d') (ρ : Γ →* Matrix (Fin d) (Fin d) ℂ_[p]) (ρ' : Γ →* Matrix (Fin d') (Fin d') ℂ_[p]) (l : Fin d → ContinuousTwistedCocycles ψ) (l' : Fin d' → ContinuousTwistedCocycles χ) (hk : Set.range k = Set.range fun k => ⇑(r k))
    (li : LinearIndependent ℂ_[p] ((TwistedCoboundaries ψ).mkQ ∘ (↑) ∘ l)) (li' : LinearIndependent ℂ_[p] ((TwistedCoboundaries χ).mkQ ∘ (↑) ∘ l')) (ac : ∀ g i, (l i).1 ∘ k g - ∑ j, ρ g i j • (l j).1 ∈ TwistedCoboundaries ψ) (ac' : ∀ g i, (l' i).1 ∘ k g - ∑ j, ρ' g i j • (l' j).1 ∈ TwistedCoboundaries χ) : HasNoCommonFactor ρ ρ' := by
  choose s hs using fun κ => hk.ge ⟨κ, rfl⟩
  obtain ⟨β, β1, β2⟩ := b
  obtain ⟨u1, -, u2⟩ := hasFixedVectorOnSteps_adjoint_transfer h hk hs ρ l li ac β
  have key : ∀ {d} (ρ : Γ →* Matrix (Fin d) (Fin d) ℂ_[p]) a, ((β.mapDomain (FreeMonoid.lift s)).sum fun k c => c • (ρ k * a * ρ k⁻¹)) = linearCombination ℂ_[p] ((ulD ρ).comp (FreeMonoid.lift s)) β a := fun ρ a => by
    rw [sum_mapDomain_index (by simp) (by simp [add_smul]), linearCombination_apply, LinearMap.finsupp_sum_apply]; rfl
  refine ⟨_, fun a => (key ρ' a).trans ((hasFixedVectorOnSteps_adjoint_transfer h' hk hs ρ' l' li' ac' β).2.1 β1 a), fun S S' st lt o => (u2 β2 S' S le_top (fun w => st _) lt fun a m => key ρ a ▸ o a m).imp fun a q => ⟨q.1, q.2.1, fun g => ?_⟩⟩
  obtain ⟨κ, i⟩ := u1 g
  exact (show ulD ρ g a - a ∈ S' from i ▸ q.2.2 (.of κ))
theorem ul_of_action_mod_coboundaries_pow [IsTopologicalGroup U] (bf : BoundedFunctionRingProperties) (f1 : HasFreeFiniteRankHomology p U) (f2 : HasFreeFiniteRankHomology p (U × U)) {J : K → Matrix n n (Br p U)} (hJ : ∀ Ψ : ContinuousCharacterPoint p U, ulH r x J (vl Ψ) Ψ.1) (z2 : ∀ w, ∃ c ∈ ContinuousTwistedCocycles (1 : Pt p U), c ∘ x = w) {N} (hN : N = Set.range fun k => ⇑(r k)) :
    (HoldsAtGeneralFiniteOrderPoints fun ζ => HoldsOffThinSet fun ψ : Pt p U => OnlyTrivialCommonConstituent N ψ (ψ * ζ)) ∧ (∀ ψ ∈ FiniteOrderCharacters₂ p U, HoldsOffThinSet (OnlyTrivialCommonConstituent N ψ)) ∧ ∃ a : ℕ, ¬ p ∣ a ∧ HoldsAtGeneralFiniteOrderPoints fun ψ : Pt p U => OnlyTrivialCommonConstituent N ψ (ψ ^ a) ∧
    ∀ (Γ : Type) [Group Γ] (k : Γ → U → U) r s (ρ : Γ →* Matrix (Fin r) (Fin r) ℂ_[p]) (ρ' : Γ →* Matrix (Fin s) (Fin s) ℂ_[p]) (l : Fin r → ContinuousTwistedCocycles ψ) (l' : Fin s → ContinuousTwistedCocycles (ψ ^ a)), Set.range k = N →
    LinearIndependent ℂ_[p] ((TwistedCoboundaries ψ).mkQ ∘ (↑) ∘ l) → LinearIndependent ℂ_[p] ((TwistedCoboundaries (ψ ^ a)).mkQ ∘ (↑) ∘ l') → (∀ g i, (l i).1 ∘ k g - ∑ j, ρ g i j • (l j).1 ∈ TwistedCoboundaries ψ) → (∀ g i, (l' i).1 ∘ k g - ∑ j, ρ' g i j • (l' j).1 ∈ TwistedCoboundaries (ψ ^ a)) → HasNoCommonFactor ρ ρ' := by
  classical
  subst hN
  have hp : Fact p.Prime := inferInstance
  have c1 : (1 : Pt p U) ∈ FiniteOrderCharacters₂ p U := IsLocallyConstant.const _
  have tg : ∀ (V : Type) [Group V] [TopologicalSpace V] [IsTopologicalGroup V], HasFreeFiniteRankHomology p V → ∀ R : Pt p V → Prop, HoldsOffThinSet R → HoldsAtGeneralFiniteOrderPoints R := fun V _ _ _ ⟨_, _, s, _, y, θ, t⟩ => (bf p V _ y θ s t.1 t.2.1 t.2.2).2.1
  have := f1.2.1
  have J1 := map_trivial_point_eq_one hJ z2
  have o1 : ∀ ζ ∈ FiniteOrderCharacters₂ p U, pointMapCondition fun _ : Pt p U => ζ := fun ζ m => ⟨1, ζ, m, continuous_const, by simp⟩
  have o2 : pointMapCondition fun ψ : Pt p U => ψ := ⟨id, 1, c1, continuous_id, by simp⟩
  obtain ⟨Φ, ⟨ψ₀, -, a1⟩, a2, a3⟩ := exists_kills_and_hasFixedVectorOnSteps_family J J1 .univ ⟨⟨1, continuous_const⟩, trivial⟩
  replace a3 : ∀ ψ χ : Pt p U, Continuous ψ → Continuous χ → Φ ψ χ → OnlyTrivialCommonConstituent (Set.range fun k => ⇑(r k)) ψ χ := fun ψ χ c c' o => dj_range_of_exists_linearCombination (hJ ⟨ψ, c⟩) (hJ ⟨χ, c'⟩) (a3 ⟨ψ, c⟩ trivial ⟨χ, c'⟩ o)
  refine ⟨?_, fun ψ m => ?_, ?_⟩
  · obtain ⟨ψ, m, o⟩ := exists_finiteOrderCharacter_satisfying (tg U f1 _ (a2 U _ _ ψ₀.1 f1 o2 (o1 1 c1) ψ₀.2 a1))
    have c := IsLocallyConstant.continuous m
    obtain ⟨t, ht⟩ := exists_pow_succ_eq_one_of_mem_finiteOrderCharacters m
    obtain ⟨S, s1, s2⟩ := tg U f1 _ (a2 U _ (ψ * ·) (ψ ^ t) f1 (o1 ψ m) ⟨id, ψ, m, continuous_id, fun _ _ => mul_comm _ _⟩ ((c.pow t).congr fun y => (MonoidHom.pow_apply ..).symm) (by rwa [← pow_succ', ht]))
    exact ⟨S, s1, fun ζ z v w => holdsOffThinSubset_mono (a2 U _ (· * ζ) ψ f1 o2 ⟨id, ζ, z, continuous_id, fun _ _ => rfl⟩ c (s2 ζ z v w)) fun θ _ c => a3 _ _ c (c.mul (IsLocallyConstant.continuous z))⟩
  · obtain ⟨Φ, ⟨_, rfl, a1⟩, a2, a3⟩ := exists_kills_and_hasFixedVectorOnSteps_family J J1 {⟨ψ, IsLocallyConstant.continuous m⟩} ⟨_, rfl⟩
    exact holdsOffThinSubset_mono (a2 U _ _ 1 f1 (o1 ψ m) o2 continuous_const a1) fun θ _ c o => dj_range_of_exists_linearCombination (hJ ⟨ψ, IsLocallyConstant.continuous m⟩) (hJ ⟨θ, c⟩) (a3 _ rfl ⟨θ, c⟩ o)
  obtain ⟨Φ', ⟨ψ₁, -, b1⟩, b2, b3⟩ := exists_kills_and_hasFixedVectorOnSteps_family (fun k => (J k)ᵀ ⊗ₖ J k⁻¹) (fun k => by
    refine .trans (Matrix.ext fun _ _ => map_mul (vl _) _ _) ((congrArg₂ (·ᵀ ⊗ₖ ·) (J1 k) (J1 k⁻¹)).trans ?_)
    simp only [transpose_one, one_kronecker_one]) .univ ⟨ψ₀, trivial⟩
  have o3 : pointMapCondition fun Ψ : Pt p (U × U) => Ψ.comp (.inl U U) := ⟨fun y => (y, 1), 1, c1, by fun_prop, by simp⟩
  have o4 : pointMapCondition fun Ψ : Pt p (U × U) => Ψ.comp (.inr U U) := ⟨fun y => (1, y), 1, c1, by fun_prop, by simp⟩
  obtain ⟨-, ⟨_, -⟩, -⟩ := boundedRingNoetherianFactorial_holds p _ f2
  obtain ⟨S, s1, s2⟩ := tg _ f2 _ (Th_and_of_isDomain (a2 _ _ _ (ψ₀.1.coprod 1) f2 o3 o4 ((ψ₀.2.comp continuous_fst).mul continuous_const) (by simpa using a1))
    (b2 _ _ _ (ψ₁.1.coprod 1) f2 o3 o4 ((ψ₁.2.comp continuous_fst).mul continuous_const) (by simpa using b1)))
  obtain ⟨m, hm⟩ := exists_not_killedByPadicCharacters_mul_pow S s1
  refine ⟨p * m + 1, fun o => hp.out.not_dvd_one ((Nat.dvd_add_right (dvd_mul_right p m)).1 o), S.image fun z : U × U => z.1 * z.2 ^ (p * m + 1), Finset.forall_mem_image.2 hm, fun ψ z v w => ?_⟩
  generalize p * m + 1 = m at w
  have z' : ψ ^ m ∈ FiniteOrderCharacters₂ p U := show IsLocallyConstant _ from funext (MonoidHom.pow_apply ψ m) ▸ IsLocallyConstant.comp z (· ^ m)
  have c := IsLocallyConstant.continuous z
  have c' := IsLocallyConstant.continuous z'
  obtain ⟨t1, t2⟩ := s2 (ψ.coprod (ψ ^ m)) ((IsLocallyConstant.comp_continuous (f := Prod.fst) z continuous_fst).mul (IsLocallyConstant.comp_continuous (f := Prod.snd) (g := ⇑(ψ ^ m)) z' continuous_snd)) (fun y o => by
    simp [v y.1 fun l c => o (l.comp (.fst U U)) (c.comp continuous_fst), v y.2 fun l c => o (l.comp (.snd U U)) (c.comp continuous_snd)]) fun y o => by simpa using w _ (Finset.mem_image_of_mem _ o)
  rw [MonoidHom.coprod_comp_inl, MonoidHom.coprod_comp_inr] at t1 t2
  exact ⟨a3 _ _ c c' t1, ul_of_action_mod_coboundaries (hJ ⟨ψ, c⟩) (hJ ⟨_, c'⟩) (b3 ⟨ψ, c⟩ trivial ⟨_, c'⟩ t2)⟩
end
theorem commonConstituentsAreRare_of_boundedFunctionRing (bf : BoundedFunctionRingProperties) (_un : SpansStabiliseUniformly) : CommonConstituentsAreRare := by
  intro p hp Q _ _ _ _ _ _ g a b G₀ p2 hQ h3 h4 h5 E _ _ _ _ κ h6 h7 U₀ h8 h9 U le oU
  classical
  obtain ⟨O, l, cr⟩ := exists_characteristic_le_of_isProPSurfaceGroup hQ h3 U oU
  refine ⟨O, 0, cr, fun O' l' d _ cr' => ?_⟩
  obtain ⟨k1, -, k2⟩ := (deepGroupProperties_holds p Q g a b G₀ p2 hQ h3 h4 h5 E κ h6 h7 U₀ h8 h9 U le oU).2 O' (l'.trans l) cr'
  obtain ⟨r, e, hr⟩ := k2 _ ((dr_le_self d).trans k1)
  obtain ⟨h, x, χ, u⟩ := universalStatement_holds p Q g a b G₀ p2 hQ h3 h4 h5 U oU
  obtain ⟨f1, f2, -⟩ := kf_holds p Q g a b G₀ p2 hQ h3 h4 h5 U U oU oU
  obtain ⟨-, z1, z2⟩ := sectionsFoxVectorsFibres_holds p Q g a b G₀ p2 hQ h3 h4 h5 U h x χ U u f1 (uc p U) ⟨id, 1, continuous_id, IsLocallyConstant.const _, fun _ _ => (mul_one _).symm⟩
  have := f1.1
  choose α _ hα using z1
  obtain ⟨J, hJ⟩ : ∃ J : _ → Matrix _ _ (Br p U), ∀ Ψ : ContinuousCharacterPoint p U, ulH r x J (vl Ψ) Ψ.1 := ⟨fun k => .of fun i => α (r k (x i)), fun Ψ => ⟨Ψ.2, fun k => (hr k).2.2 _ Ψ.2, fun c m =>
    ⟨fun o => funext fun y => by simp [hα y Ψ c m, show ∀ i, c (x i) = 0 from congrFun o], fun k => ⟨mem_Zc_iff_continuous_cocycle.2 ⟨(mem_Zc_iff_continuous_cocycle.1 m).1.comp (hr k).1, fun s t => by
      simp only [Function.comp_apply, map_mul, (mem_Zc_iff_continuous_cocycle.1 m).2, (hr k).2.2 _ Ψ.2]⟩, funext fun i => (hα _ Ψ c m).symm⟩⟩⟩⟩
  exact ul_of_action_mod_coboundaries_pow bf f1 f2 hJ (fun w => ((z2 ⟨1, continuous_const⟩ 1 rfl).2.2 w).1 (by simp [SurfaceGroupOuterActions.mu])) e
end ProPGrothendieck.VirtuallySolubleAction
