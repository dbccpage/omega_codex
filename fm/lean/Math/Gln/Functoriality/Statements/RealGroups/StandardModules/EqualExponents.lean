import Gln.Functoriality.Statements.RealGroups.StandardModules.HermitianDual
import Gln.Functoriality.Statements.Statements.LanglandsQuotients.Duality
import Gln.Functoriality.Statements.RealGroups.PrincipalSeries.ComplexMaximalSubmodule
import Gln.Functoriality.SmallRank.RealGroups.LanglandsClassification.KSections
section
open Matrix
open scoped ComplexConjugate
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
noncomputable section
namespace InducedModule.SimpleHermitianDual
open SymplecticTransfer (rt)
open AutomorphicRepresentationsGL AutomorphicRepresentationsGL.BadulescuRenardClassification AutomorphicRepresentationsGL.Loc
open LocalHarmonicAnalysis.Lr.G (InducingCharacterData realInducingCharacter_eq_realCharacter)
open InducedModule.DiscreteSeriesFourierCoeff (cw detNormTwist_eq_one_of_mem_compact detNormTwist_ne_zero)
variable {n : ℕ} {β : SymplecticTransfer.Blocks n} {a : Fin β.r → SymmetricPowerDeduction.RI × ℝ} {ε : Fin β.r → ℕ} {x : ℝ}
theorem EU_hermitianDual_of_equal_exponents (hx : ∀ s, (a s).2 = x) (ε) (i) :
    InducingCharacterData β (hermitianDual a) ε i = ((InducingCharacterData β a ε i).1, (InducingCharacterData β a ε i).2 - 2 * x) := by
  have h := hx (β.blk i)
  simp only [InducingCharacterData, hermitianDual]
  rcases e : a (β.blk i) with ⟨c | c, w⟩
  · obtain rfl : w = x := by simpa [e] using h
    simp only [Prod.mk.injEq, true_and]; push_cast; ring
  · obtain rfl : w = x := by simpa [e] using h
    dsimp only
    split_ifs <;> simp only [Prod.mk.injEq, true_and] <;> push_cast <;> ring
theorem tw_std (hx : ∀ s, (a s).2 = x) {f} (hf : f ∈ realStandardModule β a ε) : mulFn (cw (2 * x)) f ∈ realStandardModule β (hermitianDual a) ε := by
  rw [realStandardModule_eq_span] at hf ⊢
  have : Submodule.span ℂ (stdS (realInducingCharacter β a ε) (Qb β a)) ≤
      (Submodule.span ℂ (stdS (realInducingCharacter β (hermitianDual a) ε) (Qb β (hermitianDual a)))).comap (mulFn (cw (2 * x))) :=
    Submodule.span_le.2 fun f hf => Submodule.subset_span ⟨mem_prin_congr (fun i y hy => by
        rw [realInducingCharacter_eq_realCharacter, realInducingCharacter_eq_realCharacter, EU_hermitianDual_of_equal_exponents hx, realCharHom_apply, chR_mul _ _ _ _ hy, zero_add, neg_add_eq_sub]
        push_cast; rfl) (cdet_mul_mem_prin (contDiffOn_realCharHom 0 (-((2 * x : ℝ) : ℂ))) hf.1),
      fun s t k l q => by
        obtain ⟨h1, c, w, e, rfl⟩ := q
        have e1 : (a (β.blk s)).1 = Sum.inr c := congrArg Prod.fst e
        have e2 : -(a (β.blk s)).2 = w := congrArg Prod.snd e
        exact four_mul l.ne _ (hf.2 s t _ l ⟨h1, c, -w, Prod.ext e1 (by simp [← e2]), rfl⟩)⟩
  exact this hf
theorem same_tw {y : ℝ} (f : GLFunction n ℝ) : EqOnMaximalCompact (mulFn (cw y) f) f := fun k hk => by
  simp [mulFn, detNormTwist_eq_one_of_mem_compact y hk]
theorem mulFn_cw_rt {y : ℝ} {k} (hk : k ∈ UnitaryMaximalCompact ℝ (Fin n)) (f : GLFunction n ℝ) : mulFn (cw y) (rt k f) = rt k (mulFn (cw y) f) :=
  funext fun g => by simp [mulFn, rt, map_mul, detNormTwist_eq_one_of_mem_compact y hk]
theorem smoothG_cw (y : ℝ) : SmoothG (cw (n := n) y) := smoothG_cdet (contDiffOn_realCharHom _ _)
theorem lie_tw (y : ℝ) {f : GLFunction n ℝ} (hf : SmoothG f) (X) :
    mulFn (cw y) (lD X (cw y) 1 • f + lD X f) = lD X (mulFn (cw y) f) := by
  refine funext fun x => (lD_eq_of_hasDerivAt ?_).symm
  refine ((((hasDerivAt_lD_of_smoothG (smoothG_cw y) X 1).const_mul (cw y x)).mul (hasDerivAt_lD_of_smoothG hf X x)).congr_of_eventuallyEq
    (.of_forall fun t => ?_)).congr_deriv ?_
  · simp [mulFn]
  · simp [mulFn, expG_zero]; ring
theorem part2 (pg : HermitianDualPairing) (h : Card β a) (hx : ∀ s, (a s).2 = x) (hU : HasUniqueMaximalSubmodule (realStandardModule β a ε)) : Simp (realStandardModule β a ε) := by
  obtain ⟨R, lt, gR, mx⟩ := hU
  obtain ⟨-, B, hB⟩ := pg n β a ε h
  have gP := gkS β a ε
  have D : ∀ f ∈ realStandardModule β a ε, mulFn (cw (2 * x)) f ∈ realStandardModule β (hermitianDual a) ε := fun f hf => tw_std hx hf
  let BD : GLFunction n ℝ →ₗ⋆[ℂ] GLFunction n ℝ →ₗ[ℂ] ℂ := B.comp (mulFn (cw (2 * x)))
  have z := InducedModule.ArchimedeanSimplicity.eq_zero_on_radical_of_invariant_form _ (stdR_le_PR_ch h) gP lt gR mx LinearMap.id BD
    (fun b hb z => by
      by_contra c
      have := ((hB _ (D b hb) b hb).2.2 (same_tw b)).1 c
      rw [show B (mulFn (cw (2 * x)) b) b = 0 from z] at this
      simp at this)
    (fun k hk u hu v hv => by
      show B (mulFn (cw (2 * x)) (rt k u)) (rt k v) = B (mulFn (cw (2 * x)) u) v
      rw [mulFn_cw_rt hk]; exact (hB _ (D u hu) v hv).1 k hk)
    fun X => ⟨-conj (lD X (cw (2 * x)) 1), fun u hu v hv => by
      show B (mulFn (cw (2 * x)) (lD X u)) v + B (mulFn (cw (2 * x)) u) (lD X v) = _ * B (mulFn (cw (2 * x)) u) v
      have e := (hB _ (D u hu) v hv).2.1 X
      rw [show lieDerivativeAlong (MonoidHom.id _) X (mulFn (cw (2 * x)) u) = _ from (lie_tw (2 * x) (gP u hu).1 X).symm, map_add, map_smul, map_add, map_smulₛₗ] at e
      simp only [LinearMap.add_apply, LinearMap.smul_apply, RingHom.id_apply, smul_eq_mul] at e
      linear_combination e⟩
  have rb : R = ⊥ := (Submodule.eq_bot_iff _).2 z
  refine ⟨fun c => ?_, fun N hN gN => ?_⟩
  · rw [c, rb] at lt; exact lt_irrefl _ lt
  · by_cases e : N = realStandardModule β a ε
    · exact .inr e
    · exact .inl (le_bot_iff.1 (rb ▸ mx N (lt_of_le_of_ne hN e) gN))
end InducedModule.SimpleHermitianDual
namespace InducedModule
theorem asSd : AsSd := fun pg n β a ε h => ⟨SimpleHermitianDual.part1 pg h, fun he hU => by
  obtain ⟨x, hx⟩ : ∃ x, ∀ s, (a s).2 = x := by
    by_cases c : Nonempty (Fin β.r)
    · obtain ⟨t⟩ := c; exact ⟨_, fun s => he s t⟩
    · exact ⟨0, fun s => (c ⟨s⟩).elim⟩
  exact SimpleHermitianDual.part2 pg h hx hU⟩
end InducedModule
end
end
section
open Matrix
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace InducedModule.SimpleHermitianDual
open SymplecticTransfer (rt)
open AutomorphicRepresentationsGL AutomorphicRepresentationsGL.BadulescuRenardClassification AutomorphicRepresentationsGL.Loc AutomorphicRepresentationsGL.ShintaniLocalBaseChange LocalHarmonicAnalysis.Lr.B
open LocalHarmonicAnalysis.Lr.P
variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}
theorem glD {P L : Submodule ℂ (GLFunction n 𝕜)} {Φ'} (h : IsGKModuleMap (.id _) P L Φ') {f} (hf : f ∈ P) (X) :
    Φ' (lD X f) = lD X (Φ' f) := funext fun g => ((h f hf).2.2 X g).deriv.symm
theorem onto_refl {P : Submodule ℂ (GLFunction n 𝕜)} (g : IsGK P) : Onto P P :=
  ⟨LinearMap.id, fun f hf => ⟨hf, fun _ _ => rfl, fun X x => hasDerivAt_lD_of_smoothG (g f hf).1 X x⟩, fun f hf => ⟨f, hf, rfl⟩⟩
theorem onto_trans {P P' P'' : Submodule ℂ (GLFunction n 𝕜)} (h₁ : Onto P'' P') (h₂ : Onto P' P) : Onto P'' P := by
  obtain ⟨A, hA, sA⟩ := h₁
  obtain ⟨C, hC, sC⟩ := h₂
  refine ⟨C ∘ₗ A, fun f hf => ⟨(hC _ (hA f hf).1).1, fun k hk => ?_, fun X g => ?_⟩, fun f hf => ?_⟩
  · simp only [LinearMap.comp_apply]
    rw [(hA f hf).2.1 k hk, MonoidHom.id_apply, (hC _ (hA f hf).1).2.1 k hk]; rfl
  · simp only [LinearMap.comp_apply]
    rw [glD hA hf X]; exact (hC _ (hA f hf).1).2.2 X g
  · obtain ⟨f', a, rfl⟩ := sC f hf
    obtain ⟨f'', b, rfl⟩ := sA f' a
    exact ⟨f'', b, rfl⟩
theorem isGK_inf_comap {P L N : Submodule ℂ (GLFunction n 𝕜)} {A} (gP : IsGK P) (hA : IsGKModuleMap (.id _) P L A) (gN : IsGK N) :
    IsGK (P ⊓ N.comap A) := fun f hf => ⟨(gP f hf.1).1, (gP f hf.1).2.1, fun k hk => ⟨(gP f hf.1).2.2.1 k hk, by
    show A _ ∈ N
    rw [(hA f hf.1).2.1 k hk]; exact (gN _ hf.2).2.2.1 k hk⟩, fun X => ⟨(gP f hf.1).2.2.2 X, by
    show A (lD X f) ∈ N
    rw [glD hA hf.1]; exact (gN _ hf.2).2.2.2 X⟩⟩
theorem hasUniqueMaximalSubmodule_of_onto {P P' : Submodule ℂ (GLFunction n 𝕜)} (gP : IsGK P) (gP' : IsGK P') (h : Onto P' P) (ne : P ≠ ⊥)
    (hU : HasUniqueMaximalSubmodule P') : HasUniqueMaximalSubmodule P := by
  obtain ⟨A, hA, sA⟩ := h
  obtain ⟨R, lt, gR, mx⟩ := hU
  have pre : ∀ N < P, IsGK N → P' ⊓ N.comap A ≤ R := fun N hN gN => mx _ (lt_of_le_of_ne inf_le_left fun e => by
    refine hN.not_ge fun y hy => ?_
    obtain ⟨f, hf, rfl⟩ := sA y hy
    rw [← e] at hf
    exact hf.2) (isGK_inf_comap gP' hA gN)
  have kr := pre (⊥ : Submodule ℂ (GLFunction n 𝕜)) (bot_lt_iff_ne_bot.2 ne) InducedModule.LocalUniqueMaximal.isGK_bot
  refine ⟨R.map A, lt_of_le_of_ne ?_ fun e => ?_, ?_, fun N hN gN y hy => ?_⟩
  · rintro _ ⟨f, hf, rfl⟩; exact (hA f (lt.le hf)).1
  · refine lt.not_ge fun f hf => ?_
    have : A f ∈ R.map A := e ▸ (hA f hf).1
    obtain ⟨r, hr, z⟩ := this
    have m : f - r ∈ P' ⊓ (⊥ : Submodule ℂ (GLFunction n 𝕜)).comap A := ⟨sub_mem hf (lt.le hr), by
      show A (f - r) ∈ (⊥ : Submodule ℂ (GLFunction n 𝕜))
      rw [map_sub, z, sub_self]; exact zero_mem _⟩
    simpa using add_mem (kr m) hr
  · rintro _ ⟨f, hf, rfl⟩
    have a := hA f (lt.le hf)
    exact ⟨(gP _ a.1).1, (gP _ a.1).2.1, fun k hk => ⟨_, (gR f hf).2.2.1 k hk, a.2.1 k hk⟩,
      fun X => ⟨_, (gR f hf).2.2.2 X, glD hA (lt.le hf) X⟩⟩
  · obtain ⟨f, hf, rfl⟩ := sA y (hN.le hy)
    exact ⟨f, pre N hN gN ⟨hf, hy⟩, rfl⟩
variable {β : SymplecticTransfer.Blocks n} {m : Fin β.r → ℕ} (o : ∀ i, Fin (m i) ≃o β.B i)
theorem onto_induced_tensor {P Q : ∀ i, Submodule ℂ (GLFunction (m i) 𝕜)} (h : ∀ i, IsGK (P i) ∧ IsGK (Q i) ∧ Onto (Q i) (P i)) :
    Onto (InducedFromLeviSubmodule o (tn Q)) (InducedFromLeviSubmodule o (tn P)) := by
  choose T t on using fun i => (h i).2.2
  have hP := fun i => (h i).1
  have hQ := fun i => (h i).2.1
  choose S s using fun i => sec (hQ i) (hP i) (t i) (on i)
  obtain ⟨TT, e⟩ := exists_tensor_operator_pi T
  obtain ⟨SS, e'⟩ := exists_tensor_operator_pi S
  have D := dat o hP (fun i f hf => ⟨(t i f hf).1, (t i f hf).2.1⟩) e
  have D' := dat o hQ (fun i f hf => ⟨(s i f hf).1, (s i f hf).2.2⟩) e'
  have H := lie hQ t e
  refine ⟨_, isLieCompactModuleMap_inducedMap D H, fun y hy => ⟨_, Φ_mem D' hy, ?_⟩⟩
  refine (Φ_mem D (Φ_mem D' hy)).2.2.1.ext hy.2.2.1 fun k hk => ?_
  rw [E_Φ D (Φ_mem D' hy) hk, E_Φ D' hy hk]
  exact tn_induction (p := fun F => TT (SS F) = F) (fun φ a => by
      rw [e', e]; exact funext fun l => Finset.prod_congr rfl fun i _ => by rw [(s i _ (a i)).2.1]) (by simp)
    (fun x y a b => by simp only [map_add, a, b]) (fun c x a => by simp only [map_smul, a]) _ (hy.2.2.2 k hk)
end InducedModule.SimpleHermitianDual
end
end
section
open Matrix MeasureTheory Complex
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
noncomputable section
namespace InducedModule.SimpleHermitianDual
open SymplecticTransfer (rt)
open AutomorphicRepresentationsGL AutomorphicRepresentationsGL.BadulescuRenardClassification AutomorphicRepresentationsGL.Loc LocalHarmonicAnalysis.Lr.D
open LocalHarmonicAnalysis.Lr.G (InducingCharacterData realInducingCharacter_eq_realCharacter)
open InducedModule.Flat (standardModule_eq_discreteSubmodule good AA kap dj isLieCompactModuleMap_id three succ EU_pair_eq_add_sub_half)
variable {n : ℕ}
open Classical in
def cs (k : ℕ) (m : ℤ) : ℂ := if (k : ℤ) < m then 1 else if m < -(k : ℤ) then -1 else 0
theorem cs0 {k : ℕ} {m : ℤ} (h : |m| ≤ k) : cs k m = 0 := by
  have := abs_le.1 h
  rw [cs, if_neg (by omega), if_neg (by omega)]
theorem cs_ne {k : ℕ} {m : ℤ} (h : ¬ |m| ≤ k) : cs k m ≠ 0 := by
  rw [abs_le, not_and_or] at h
  unfold cs
  split_ifs <;> first | omega | simp
theorem cs_neg (k : ℕ) (m : ℤ) : cs k (-m) = -cs k m := by
  unfold cs
  split_ifs <;> first | omega | simp
theorem d1s {k : ℕ} {m : ℤ} (o : Even (m + k + 1)) (h : ¬ |m - 2| ≤ k) : d1 (cs k) k k m = 0 := by
  by_cases z : m = 1 - k
  · have : (k : ℂ) - 1 + m = 0 := by rw [z]; push_cast; ring
    simp [d1, this]
  obtain ⟨r, hr⟩ := o
  rw [abs_le, not_and_or] at h
  have e : cs k (m - 2) = cs k m := by
    unfold cs
    split_ifs <;> first | omega | rfl
  simp only [d1, e]; ring
theorem d2s {k : ℕ} {m : ℤ} (o : Even (m + k + 1)) (h : ¬ |m + 2| ≤ k) : d2 (cs k) k k m = 0 := by
  by_cases z : m = k - 1
  · have : (k : ℂ) - 1 - m = 0 := by rw [z]; push_cast; ring
    simp [d2, this]
  obtain ⟨r, hr⟩ := o
  rw [abs_le, not_and_or] at h
  have e : cs k (m + 2) = cs k m := by
    unfold cs
    split_ifs <;> first | omega | rfl
  simp only [d2, e]; ring
variable {p : Adj n} {e e' : Fin n → ℕ} {u : Fin n → ℂ} {D : Set (Adj n)} {κ : Adj n → ℕ}
theorem PD_eq_of_mod_two_eq (h : ∀ i, e i % 2 = e' i % 2) : PD e u D κ = PD e' u D κ := by
  ext f
  exact and_congr ⟨mem_prin_congr fun i x hx => realChar_congr_mod_two (h i) rfl hx, mem_prin_congr fun i x hx => realChar_congr_mod_two (h i).symm rfl hx⟩
    Iff.rfl
theorem exists_surjective_PD_of_sign_flip (X : LocalHarmonicAnalysis.Lr.Ext ℝ) (pD : p ∈ D) (g : Good e u D κ) (g' : Good e' u D κ) (cm : ∀ q ∈ D, q ≠ p → RotationsCommute q p)
    (off : ∀ i, i ≠ p.a → i ≠ p.b → e i = e' i) (ev : Even (e p.a + e' p.a + (e p.b + e' p.b)))
    (od : Odd (e p.b + e' p.b)) : ∃ T, IsGKModuleMap (MonoidHom.id _) (PD e' u D κ) (PD e u D κ) T ∧
      ∀ f ∈ PD e u D κ, ∃ f' ∈ PD e' u D κ, T f' = f := by
  have sy : AdjacentFourierRelation p e e' (cs (κ p)) := ⟨off, ev, fun m => by rw [cs_neg, Odd.neg_one_pow od]; ring⟩
  have s := (g p pD).1
  have o := (g p pD).2
  obtain ⟨T', t, -, s3, -⟩ := move (c := cs (κ p)) (p := p) (u' := u) (e' := e') X sy ⟨fun _ _ _ => rfl, rfl⟩
    (P := PD e u D κ) (P' := PD e' u D κ) (fun _ a => a.1) (fun _ a => a.1) (isGK_PD g) (isGK_PD g')
    (fun f' a f b G => ⟨b, fun q x m y => by
      by_cases c : q = p
      · subst c
        intro k hk
        rw [G m k hk, cs0 y, zero_mul]
      · exact gr_van X sy a.1 b G (cm q x c) (a.2 q x m y)⟩)
    (fun f a f' b G => ⟨b, fun q x m y => by
      by_cases c : q = p
      · subst c
        intro k hk
        rw [G m k hk]; simp [cs0 y]
      · exact gr_van X sy.inv a.1 b G (cm q x c) (a.2 q x m y)⟩) (isLieCompactModuleMap_id (isGK_PD g))
    fun f' a h hh v => by
      have par : ∀ m : ℤ, Even (m + (e p.a + e p.b : ℕ)) → Even (m + κ p + 1) := fun m q => by
        obtain ⟨r, hr⟩ := q
        obtain ⟨t, ht⟩ := o
        exact ⟨r + t - (e p.a + e p.b : ℕ) + 1 - 0, by push_cast at hr ⊢; omega⟩
      rw [van_zero (p := p) hh.1 fun m => van_par hh.1 fun q => v m ?_ ?_, map_zero]
      · by_cases l : |m - 2| ≤ κ p
        · exact .inr (a.2 p pD _ l)
        · exact .inl (by rw [s]; exact d1s (par m q) l)
      · by_cases l : |m + 2| ≤ κ p
        · exact .inr (a.2 p pD _ l)
        · exact .inl (by rw [s]; exact d2s (par m q) l)
  refine ⟨T', t, fun f hf => ?_⟩
  obtain ⟨f', a', b'⟩ := s3 f hf fun m z => hf.2 p pD m (by_contra fun c => cs_ne c z)
  exact ⟨f', a', b'⟩
end InducedModule.SimpleHermitianDual
end
end
section
open Matrix
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
noncomputable section
namespace InducedModule.SimpleHermitianDual
open SymplecticTransfer (rt)
open AutomorphicRepresentationsGL AutomorphicRepresentationsGL.BadulescuRenardClassification AutomorphicRepresentationsGL.Loc LocalHarmonicAnalysis.Lr.D
open LocalHarmonicAnalysis.Lr.G (InducingCharacterData realInducingCharacter_eq_realCharacter)
open InducedModule.Flat (standardModule_eq_discreteSubmodule good AA kap dj isLieCompactModuleMap_id three succ EU_pair_eq_add_sub_half)
variable {n : ℕ} {β : SymplecticTransfer.Blocks n} {a : Fin β.r → SymmetricPowerDeduction.RI × ℝ} {ε₁ ε₂ : Fin β.r → ℕ}
theorem EU_eq_of_eq_at_blk (h : ε₁ (β.blk i) = ε₂ (β.blk i)) : InducingCharacterData β a ε₁ i = InducingCharacterData β a ε₂ i := by
  simp only [InducingCharacterData, h]
theorem EU_snd_eq_EU_snd (ε₁ ε₂ : Fin β.r → ℕ) (i) : (InducingCharacterData β a ε₂ i).2 = (InducingCharacterData β a ε₁ i).2 := by
  simp only [InducingCharacterData]
  rcases a (β.blk i) with ⟨c | c, w⟩
  · rfl
  · dsimp only; split_ifs <;> rfl
theorem EU_fst_mod_two_eq {t} (o : ∀ s, s ≠ t → ε₁ s = ε₂ s) (H : ∀ c w, a t = (Sum.inr c, w) → ε₁ t % 2 = ε₂ t % 2) (i) :
    (InducingCharacterData β a ε₁ i).1 % 2 = (InducingCharacterData β a ε₂ i).1 % 2 := by
  by_cases b : β.blk i = t
  · subst b
    simp only [InducingCharacterData]
    rcases e : a (β.blk i) with ⟨c | c, w⟩
    · rfl
    · have := H c w e
      dsimp only
      split_ifs <;> dsimp only <;> omega
  · rw [EU_eq_of_eq_at_blk (o _ b)]
theorem exAdj (h : Card β a) {t c w} (e : a t = (Sum.inr c, w)) : ∃ p : Adj n, β.blk p.a = t ∧ β.blk p.b = t := by
  have c2 : 1 < Fintype.card (β.B t) := by rw [h t, e]; simp [SymmetricPowerDeduction.RI.dim]
  obtain ⟨⟨x, hx⟩, ⟨y, hy⟩, ne⟩ := Fintype.one_lt_card_iff.1 c2
  have hx' : β.blk x = t := hx
  have hy' : β.blk y = t := hy
  have ne' : x ≠ y := fun z => ne (Subtype.ext z)
  rcases lt_or_gt_of_ne ne' with l | l
  · exact ⟨⟨x, y, succ h l (hx'.trans hy'.symm)⟩, hx', hy'⟩
  · exact ⟨⟨y, x, succ h l (hy'.trans hx'.symm)⟩, hy', hx'⟩
theorem off3 (h : Card β a) {p : Adj n} {t} (ha : β.blk p.a = t) (hb : β.blk p.b = t) {i : Fin n} (i1 : i ≠ p.a)
    (i2 : i ≠ p.b) : β.blk i ≠ t := fun e => by
  have q := p.h
  rcases lt_or_gt_of_ne i1 with l | l
  · exact three h (x := i) (y := p.a) (z := p.b) (e.trans ha.symm) (e.trans hb.symm) l (by omega)
  · have l' : i.val ≠ p.b.val := fun z => i2 (Fin.ext z)
    have l2 : p.a.val < i.val := l
    exact three h (x := p.a) (y := p.b) (z := i) (ha.trans hb.symm) (ha.trans e.symm) (by omega) (by omega)
theorem onto_stdR_of_eq_off_block (h : Card β a) (t) (o : ∀ s, s ≠ t → ε₁ s = ε₂ s) : Onto (realStandardModule β a ε₂) (realStandardModule β a ε₁) := by
  by_cases H : ∀ c w, a t = (Sum.inr c, w) → ε₁ t % 2 = ε₂ t % 2
  · rw [standardModule_eq_discreteSubmodule h ε₁, standardModule_eq_discreteSubmodule h ε₂, show (fun i => (InducingCharacterData β a ε₂ i).2) = fun i => (InducingCharacterData β a ε₁ i).2 from funext (EU_snd_eq_EU_snd ε₁ ε₂),
      PD_eq_of_mod_two_eq (EU_fst_mod_two_eq o H)]
    exact onto_refl (isGK_PD (by have := good h ε₂; rwa [show (fun i => (InducingCharacterData β a ε₂ i).2) = fun i => (InducingCharacterData β a ε₁ i).2 from
      funext (EU_snd_eq_EU_snd ε₁ ε₂)] at this))
  · push Not at H
    obtain ⟨c, w, e, ne⟩ := H
    obtain ⟨p, ha, hb⟩ := exAdj h e
    have pA : p ∈ AA β := ha.trans hb.symm
    have g₂ := good h ε₂
    rw [show (fun i => (InducingCharacterData β a ε₂ i).2) = fun i => (InducingCharacterData β a ε₁ i).2 from funext (EU_snd_eq_EU_snd ε₁ ε₂)] at g₂
    obtain ⟨c₁, w₁, e₁, -, a₁, b₁⟩ := EU_pair_eq_add_sub_half h ε₁ pA
    obtain ⟨c₂, w₂, e₂, -, a₂, b₂⟩ := EU_pair_eq_add_sub_half h ε₂ pA
    obtain ⟨rfl, rfl⟩ : c₁ = c₂ ∧ w₁ = w₂ := by
      have := e₁.symm.trans e₂
      simpa using this
    rw [standardModule_eq_discreteSubmodule h ε₁, standardModule_eq_discreteSubmodule h ε₂, show (fun i => (InducingCharacterData β a ε₂ i).2) = fun i => (InducingCharacterData β a ε₁ i).2 from funext (EU_snd_eq_EU_snd ε₁ ε₂)]
    rw [ha] at a₁ a₂
    rw [ha] at b₁ b₂
    obtain ⟨T, tt, ss⟩ := exists_surjective_PD_of_sign_flip (p := p) LocalHarmonicAnalysis.Lr.ext pA (good h ε₁) g₂
      (fun q x z => (dj h q x p pA z).cm)
      (fun i i1 i2 => congrArg Prod.fst (EU_eq_of_eq_at_blk (o _ (off3 h ha hb i1 i2))))
      (by simp only [a₁, a₂, b₁, b₂]; exact ⟨(c₁.1 : ℕ) + 1 + ε₁ t + ε₂ t, by ring⟩)
      (by simp only [b₁, b₂]; exact Nat.odd_iff.2 (by omega))
    exact ⟨T, tt, ss⟩
theorem chainE (h : Card β a) (ε ε' : Fin β.r → ℕ) (S : Finset (Fin β.r)) :
    Onto (realStandardModule β a fun t => if t ∈ S then ε' t else ε t) (realStandardModule β a ε) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using onto_refl (gkS β a ε)
  | @insert t S nt ih =>
    refine onto_trans (onto_stdR_of_eq_off_block h t fun s hs => ?_) ih
    simp [Finset.mem_insert, hs]
end InducedModule.SimpleHermitianDual
namespace InducedModule
theorem discreteSeriesSignFlip_holds : DiscreteSeriesSignFlip := ⟨fun n β a ε ε' h => by simpa using SimpleHermitianDual.chainE h ε ε' Finset.univ,
  fun 𝕜 _ n => ⟨fun P P' P'' h₁ h₂ => SimpleHermitianDual.onto_trans h₁ h₂, fun P P' g g' h ne u => SimpleHermitianDual.hasUniqueMaximalSubmodule_of_onto g g' h ne u,
    fun β m o P Q h => SimpleHermitianDual.onto_induced_tensor o h⟩⟩
end InducedModule
end
end
