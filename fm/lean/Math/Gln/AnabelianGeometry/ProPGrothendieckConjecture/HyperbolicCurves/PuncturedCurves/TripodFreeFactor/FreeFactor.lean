import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.PuncturedCurves.TripodFreeFactor.ResidueCurveGroup

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open IntermediateField
open ProPGrothendieck.CurveFamilyReduction (Ine)
theorem surjective_of_injective_of_card_le_of_bijective {X T α β : Type} [Finite T] [Nonempty T] [Finite α] [Finite β] {f : X → α → T} (a : f.Bijective) {g : X → β → T} (b : g.Injective) (c : Nat.card β ≤ Nat.card α) : g.Surjective :=
  (b.bijective_of_nat_card_le (by rw [Nat.card_eq_of_bijective f a, Nat.card_fun, Nat.card_fun]; exact Nat.pow_le_pow_right Nat.card_pos c)).2
variable {K Ω Ω' : Type} [Field K] [Field Ω] [Algebra K Ω] [Field Ω'] [Algebra Ω Ω'] {L : IntermediateField K Ω} {C : Set (ValuationSubring L)}
  {F : IntermediateField K Ω} {J : Ω →+* Ω'} {M : IntermediateField F Ω'} {D : Set (ValuationSubring M)} {V : ValuationSubring Ω} {x u : Ω} {n : ℕ} {S B : Finset Ω}
theorem bijective_comp_freeBasis {m : ℕ} {z : Fin m → ProPGrothendieck.Ge L} (b : isFreeBasisUnramifiedOutside L C z) (Q : Type) [Group Q] [Finite Q] : Function.Bijective fun t : {t : ProPGrothendieck.Ge L →* Q // openKernelUnramifiedOutside L C t} => t.1 ∘ z :=
  ⟨fun s t e => Subtype.ext ((b Q _).unique ⟨s.2, e⟩ ⟨t.2, rfl⟩), fun a => let ⟨t, o, e⟩ := (b Q a).exists; ⟨⟨t, o⟩, e⟩⟩
theorem openKernelUnramifiedOutside_comp_conj {Q : Type} [Group Q] {t : ProPGrothendieck.Ge L →* Q} (a : openKernelUnramifiedOutside L C t) (q : ProPGrothendieck.Ge L) : openKernelUnramifiedOutside L C (t.comp (MulAut.conj q).toMonoidHom) := by
  have : (t.comp (MulAut.conj q).toMonoidHom).ker = t.ker := Subgroup.ext fun s => by
    rw [MonoidHom.mem_ker, MonoidHom.mem_ker]
    exact (congrArg (· = 1) (show t (q * s * q⁻¹) = _ by rw [map_mul, map_mul, map_inv])).to_iff.trans conj_eq_one_iff
  exact ⟨this ▸ a.1, fun V b c s d => this.ge (a.2 V b c s d)⟩
variable [Algebra.IsAlgebraic L Ω] [IsAlgClosed Ω] (h : IsGenericPuncture L C F J M D)
include h
theorem freeBasis_rank_le {r : ProPGrothendieck.Ge M →* ProPGrothendieck.Ge L} (rs : Function.Surjective r) (hr : ∀ u x, u.1 (J x) = J ((r u).1 x)) {l m : ℕ} {z : Fin l → ProPGrothendieck.Ge L} (b : isFreeBasisUnramifiedOutside L C z) {y : Fin (m + 1) → ProPGrothendieck.Ge M} (c : isFreeBasisUnramifiedOutside M D y)
    {P : ValuationSubring Ω'} (p : ∀ z, J z ∈ P) (i : Ine (y 0).1 P) : l ≤ m := by
  classical
  have := h.2.2.2.2.1
  have ie : ∀ (s : ProPGrothendieck.Ge M) P, Ine s.1 P → Ine (r s).1 (P.comap J) := fun s P i z m => by rw [u1_cm, map_sub, ← hr]; exact i _ m
  have tp : ∀ (s : ProPGrothendieck.Ge M) P, Ine s.1 P → P.comap J = ⊤ → r s = 1 := fun s P i o => Subtype.ext (AlgEquiv.ext fun z =>
    sub_eq_zero.1 (((FinitelyGeneratedFields.valuation_lt_one_iff_eq_zero_or_inv_not_mem₁₂ _ _).1 (ie s P i z (o.ge trivial))).resolve_right (· (o.ge trivial))))
  have ad : ∀ t : ProPGrothendieck.Ge L →* Multiplicative (ZMod 2), openKernelUnramifiedOutside L C t → openKernelUnramifiedOutside M D (t.comp r) := fun t a => by
    obtain ⟨A, f⟩ := (isOpen_subgroup_iff_exists_finset_fixing _).1 a.1
    refine ⟨(isOpen_subgroup_iff_exists_finset_fixing _).2 ⟨A.image J, fun s m => f _ fun z o => J.injective ((hr s z).symm.trans (m _ (Finset.mem_image_of_mem _ o)))⟩, fun P p o s i => ?_⟩
    by_cases e : P.comap J = ⊤
    · rw [MonoidHom.comp_apply, tp s P i e, map_one]
    · exact a.2 _ ⟨e, fun z q => show J z ∈ P from h.2.1 z q ▸ ((pl_iff_ne_top_and_mem_of_pu h).1 p).2 z⟩ (fun q => o ((h.2.2.2.2.2.2 P p).2 (.inl ⟨e, q⟩))) _ (ie s P i)
  by_contra! lt
  obtain ⟨t, e⟩ := surjective_of_injective_of_card_le_of_bijective (bijective_comp_freeBasis b (Multiplicative (ZMod 2))) (g := fun t => t.1.comp r ∘ y) (fun s t e => Subtype.ext ((MonoidHom.cancel_right rs).1
    (congrArg Subtype.val ((bijective_comp_freeBasis c _).1 (a₁ := ⟨_, ad _ s.2⟩) (a₂ := ⟨_, ad _ t.2⟩) e)))) (by simpa using lt) fun _ => .ofAdd 1
  have := congrFun e 0
  simp only [Function.comp_apply, MonoidHom.comp_apply, tp _ P i (top_unique fun z _ => p z), map_one] at this
  exact absurd this (by decide)
variable [CharZero K] [IsAlgClosed Ω'] (G : djG C V x u n S B) {I : Ω →+* Ω'} (i : ∀ x, IsAlgebraic K x → I x = algebraMap Ω Ω' x) {t : Ω} (it : I t = J u / algebraMap Ω Ω' u)
include G i it
theorem tripod_group_free_factor (da : DJa) (dn : DJn) (vc : V.comap (algebraMap L Ω) ∈ C) {l m : ℕ} {z : Fin (l + 1) → ProPGrothendieck.Ge L} (b : isFreeBasisUnramifiedOutside L C z) (z0 : Ine (z 0).1 V) {y : Fin m → ProPGrothendieck.Ge M} (c : isFreeBasisUnramifiedOutside M D y) (lm : 2 + l ≤ m)
    {E} {a : Fin 2 → ProPGrothendieck.Ge K⟮t⟯} (ba : isFreeBasisUnramifiedOutside _ E a) {R₁ : ValuationSubring Ω'} (g₁ : SurfaceActionWeightCriterion.LiesOverGaussPoint V (J x / algebraMap Ω Ω' x) R₁) {j₁} (s₁ : mapsResidueCurveGroupOnto D E I R₁ j₁)
    {Q : Type} [Group Q] [Finite Q] {π : ProPGrothendieck.Ge K⟮t⟯ →* Q} (ap : openKernelUnramifiedOutside _ E π) : ∃ ρ, openKernelUnramifiedOutside M D ρ ∧ ρ.comp j₁ = π := by
  obtain ⟨ε, e⟩ := exists_monoidHom_algEquiv_of_pu h
  have ke : ∀ s R, SurfaceActionWeightCriterion.PreservesValuationSubring₃ (ε s) R ↔ SurfaceActionWeightCriterion.PreservesValuationSubring₃ s.1 R := fun s R => by simp only [SurfaceActionWeightCriterion.PreservesValuationSubring₃, e]
  have ei : Function.Injective ε := fun s t o => Subtype.ext (AlgEquiv.ext fun z => by rw [← e, o, e])
  obtain ⟨R, W, j, y₂, s₂, k₂, tr⟩ := exists_conj_valuationSubring_pair h G da vc
  have := Finite.of_injective _ (bijective_comp_freeBasis c Q).1
  obtain ⟨R', g', k1, k2⟩ := inertiaTrivial_K h G e (⨅ t : {t : ProPGrothendieck.Ge M →* Q // openKernelUnramifiedOutside M D t}, t.1.ker) (by rw [Subgroup.coe_iInf]; exact isOpen_iInter_of_finite fun t => t.2.1)
    (fun P p o s q => Subgroup.mem_iInf.2 fun t => t.2.2 P p o s q) dn ε.range _ R W (fun _ _ => Iff.rfl) (Subgroup.map_le_range _ _)
    (by rintro _ ⟨s, rfl⟩; exact (e _ _).trans (fixes_map_of_mem_closure_of_pu h s G.aS G.mx)) y₂ fun R' W' o => let ⟨q, f⟩ := tr R' W' o; ⟨ε q, ⟨q, rfl⟩, fun z => by rw [e]; exact f z⟩
  obtain ⟨q, hq⟩ := exists_conj_of_gs_div h G i it g₁ g'
  have ad := fun t : {t : ProPGrothendieck.Ge M →* Q // openKernelUnramifiedOutside M D t} => s₁.2.2 Q _ (openKernelUnramifiedOutside_comp_conj t.2 q)
  obtain ⟨ρ, f⟩ := surjective_of_injective_of_card_le_of_bijective (bijective_comp_freeBasis c Q) (g := fun t => Sum.elim ((t.1.comp (MulAut.conj q).toMonoidHom).comp j₁ ∘ a) fun k : Fin l => t.1 (j (z k.succ))) (fun φ ψ o => by
    have e1 := congrArg Subtype.val ((bijective_comp_freeBasis ba Q).1 (a₁ := ⟨_, ad φ⟩) (a₂ := ⟨_, ad ψ⟩) (funext fun k => congrFun o (.inl k)))
    have e2 : ∀ s : ProPGrothendieck.Ge M, SurfaceActionWeightCriterion.PreservesValuationSubring₃ s.1 R' → φ.1 s = ψ.1 s := fun s k => by
      obtain ⟨w, f⟩ := s₁.2.1 (q⁻¹ * s * q) fun z => by
        rw [← hq, ← hq z, ← k (q.1 z)]
        exact iff_of_eq (congrArg (· ∈ R') (q.1.apply_symm_apply _))
      have : φ.1 (q * j₁ w * q⁻¹) = ψ.1 (q * j₁ w * q⁻¹) := DFunLike.congr_fun e1 w
      rwa [f, show q * (q⁻¹ * s * q) * q⁻¹ = s by group] at this
    have e3 := congrArg Subtype.val ((bijective_comp_freeBasis b Q).1 (a₁ := ⟨_, s₂.2.2 Q _ φ.2⟩) (a₂ := ⟨_, s₂.2.2 Q _ ψ.2⟩) (funext (Fin.cases (by
      obtain ⟨_, ⟨v, m, rfl⟩, k⟩ := k1 (ε (j (z 0))) ((e _ _).trans (fixes_map_of_mem_closure_of_pu h _ G.aS G.mx)) ((ke _ _).2 (s₂.1 _).1) ((ke _ _).2 (k₂ _ (kp_of_ine ((z 0).1 : Ω →+* Ω) z0)))
      rw [← map_mul, ke] at k
      have := e2 _ k
      rwa [map_mul, map_mul, show φ.1 v = 1 from Subgroup.mem_iInf.1 m φ, show ψ.1 v = 1 from Subgroup.mem_iInf.1 m ψ, mul_one, mul_one] at this) fun k => congrFun o (.inr k))))
    refine Subtype.ext (MonoidHom.ext fun s => (Subgroup.mem_map_iff_mem ei (K := φ.1.eqLocus ψ.1)).1 (k2 _ (Subgroup.map_mono fun v m =>
      (show φ.1 v = 1 from Subgroup.mem_iInf.1 m φ).trans (show ψ.1 v = 1 from Subgroup.mem_iInf.1 m ψ).symm) ?_ ⟨s, rfl⟩))
    rintro _ ⟨s, rfl⟩ k
    refine ⟨s, k.elim (fun k => ?_) fun k => e2 s ((ke _ _).1 k), rfl⟩
    obtain ⟨w, rfl⟩ := s₂.2.1 s ((ke _ _).1 k)
    exact DFunLike.congr_fun e3 w) (by simpa using lm) (Sum.elim (π ∘ a) 1)
  exact ⟨_, openKernelUnramifiedOutside_comp_conj ρ.2 q, congrArg Subtype.val ((bijective_comp_freeBasis ba Q).1 (a₁ := ⟨_, ad ρ⟩) (a₂ := ⟨_, ap⟩) (funext fun k => congrFun f (.inl k)))⟩
end ProPGrothendieck.HyperbolicCurves
