import Gln.Functoriality.Statements.AutomorphicForms.Cuspidality.LocalIdentities
open NumberField IsDedekindDomain Filter RamanujanSelberg CyclicBaseChange
open scoped Classical Pointwise
noncomputable section
namespace TransferCuspidality.TensorCuspidalityCriteria
section
variable {F : Type} [Field F] [NumberField F]

theorem mulSwap (x y : Multiset ℂ) : (x.bind fun z => y.map (z * ·)) = y.bind fun z => x.map (z * ·) := by
  rw [Multiset.bind_map_comm]
  congr 1
  funext b
  exact Multiset.map_congr rfl fun c _ => mul_comm _ _

theorem addSwap (x y : Multiset ℂ) : (x.bind fun z => y.map (z + ·)) = y.bind fun z => x.map (z + ·) := by
  rw [Multiset.bind_map_comm]
  congr 1
  funext b
  exact Multiset.map_congr rfl fun c _ => add_comm _ _

theorem pairMap (g : ℂ → ℂ) (hg : ∀ x y, g (x * y) = g x * g y) (x y : Multiset ℂ) :
    (pairs (· * ·) x y).map g = pairs (· * ·) (x.map g) (y.map g) := by
  unfold pairs
  rw [Multiset.map_bind, Multiset.bind_map]
  congr 1
  funext b
  rw [Multiset.map_map, Multiset.map_map]
  exact Multiset.map_congr rfl fun c _ => hg _ _

theorem cusp_ten_of_tenX {f f' : Form F} {a a' : Fam F} (hf : Par f a) (hf' : Par f' a') :
    HasCuspidalTensorProduct f f' → IsCuspidalFamily (tensorSatake a a') := by
  rintro ⟨g, -, hs, -⟩
  refine ⟨g, ?_⟩
  filter_upwards [hf, hf'] with v h1 h2
  exact hs v _ _ h1 h2

theorem tensorSatake_tensorSatake_four (L : SatakeFamilyIdentities₂ F) (A B C D : Fam F) : tensorSatake (tensorSatake A B) (tensorSatake C D) = tensorSatake A (tensorSatake C (tensorSatake D B)) := by
  rw [L.assoc, ← L.assoc C D B, L.comm (tensorSatake C D) B]

theorem hom_tensor_self_eq_hom_tensor_hom (L : SatakeFamilyIdentities₂ F) (a b : Fam F) : hom (tensorSatake a b) (tensorSatake a b) = hom a (tensorSatake a (hom b b)) := by
  rw [L.homE, L.homE a, L.homE b, L.dualT, L.dualT a, L.dualT b, L.dualD, tensorSatake_tensorSatake_four L]

theorem hom_tensor_self_eq_hom_hom (L : SatakeFamilyIdentities₂ F) (a b : Fam F) : hom (tensorSatake a b) (tensorSatake a b) = hom (hom a a) (hom b b) := by
  rw [L.homE, L.homE (hom a a), L.homE a, L.homE b, L.dualT, L.dualT b, L.dualD, tensorSatake_tensorSatake_four L, L.assoc]

theorem crit_norm (L : SatakeFamilyIdentities₂ F) (D : DecompositionFacts F) (P : Pairing F) (A : ∀ a b : Fam F, Aut a → IsTemperedAutomorphic b → Aut (tensorSatake a b))
    {a x y : Fam F} (ca : IsCuspidalFamily a) (tx : IsTemperedAutomorphic x) (h : Iso y (triv + x)) :
    homPoleOrder a (tensorSatake a y) = 1 + homPoleOrder a (tensorSatake a x) := by
  have e : Iso (tensorSatake a y) (a + tensorSatake a x) := by
    have := L.tensorIso₂ a a _ _ (L.refl a) h
    rwa [L.addR, L.comm a triv, L.oneL] at this
  have aa := D.ofCusp a ca
  rw [P.iso _ _ _ _ (L.refl a) e, P.addR a a (tensorSatake a x) aa aa (A a x aa tx), P.cusp a a ca ca, if_pos (L.refl a)]

theorem aut_sum (D : DecompositionFacts F) (m : List (Fam F)) : (∀ d ∈ m, IsCuspidalFamily d) → Aut m.sum := by
  induction m with
  | nil => intro _; exact D.zero
  | cons e m ih =>
    intro h
    rw [List.sum_cons]
    exact D.add _ _ (D.ofCusp _ (h e (by simp))) (ih fun x hx => h x (by simp [hx]))

theorem homPoleOrder_tensor_sum_eq_zero (L : SatakeFamilyIdentities₂ F) (D : DecompositionFacts F) (P : Pairing F) (A : ∀ a b : Fam F, Aut a → IsTemperedAutomorphic b → Aut (tensorSatake a b))
    {a : Fam F} (aa : Aut a) (m : List (Fam F)) : (∀ d ∈ m, IsCuspidalFamily d) → IsTemperedFamily₂ m.sum →
    (∀ d ∈ m, homPoleOrder a (tensorSatake a d) = 0) → homPoleOrder a (tensorSatake a m.sum) = 0 := by
  induction m with
  | nil =>
    intro _ _ _
    rw [List.sum_nil, L.comm, L.zeroL]
    exact P.zeroR a
  | cons e m ih =>
    intro hc t hz
    rw [List.sum_cons] at t ⊢
    obtain ⟨t1, t2⟩ := (L.tempered_add_iff _ _).1 t
    have hc' : ∀ x ∈ m, IsCuspidalFamily x := fun x hx => hc x (by simp [hx])
    rw [L.addR, P.addR a _ _ aa (A a e aa ⟨D.ofCusp _ (hc e (by simp)), t1⟩) (A a _ aa ⟨aut_sum D m hc', t2⟩),
      hz e (by simp), ih hc' t2 fun x hx => hz x (by simp [hx])]

theorem homPoleOrder_tensor_eq_zero_iff (L : SatakeFamilyIdentities₂ F) (D : DecompositionFacts F) (P : Pairing F) (A : ∀ a b : Fam F, Aut a → IsTemperedAutomorphic b → Aut (tensorSatake a b))
    (C : ∀ d b : Fam F, IsCuspidalConstituent d b → IsTemperedFamily₂ b → IsTemperedFamily₂ d) {a x : Fam F} (ca : IsCuspidalFamily a) (tx : IsTemperedAutomorphic x) :
    homPoleOrder a (tensorSatake a x) = 0 ↔ ∀ d, IsCuspidalConstituent d x → ¬ IsCuspidalConstituent a (tensorSatake a d) := by
  have aa := D.ofCusp a ca
  constructor
  · intro h d hd ho
    have td : IsTemperedFamily₂ d := C d x hd tx.2
    obtain ⟨cd, r, hr, e⟩ := hd
    have tr : IsTemperedFamily₂ r := ((L.tempered_add_iff d r).1 (L.tempered_of_iso₃ _ _ e tx.2)).2
    have e2 : Iso (tensorSatake a x) (tensorSatake a d + tensorSatake a r) := by
      have := L.tensorIso₂ a a _ _ (L.refl a) e
      rwa [L.addR] at this
    have ad := A a d aa ⟨D.ofCusp d cd, td⟩
    have ar := A a r aa ⟨hr, tr⟩
    rw [P.iso _ _ _ _ (L.refl a) e2, P.addR a _ _ aa ad ar] at h
    have := (P.occ a (tensorSatake a d) ca ad).1 ho
    omega
  · intro h
    obtain ⟨l, hl, e⟩ := D.list x tx.1
    rw [P.iso _ _ _ _ (L.refl a) (L.tensorIso₂ _ _ _ _ (L.refl a) e)]
    refine homPoleOrder_tensor_sum_eq_zero L D P A aa l hl (L.tempered_of_iso₃ _ _ e tx.2) fun d hd => ?_
    by_contra ne
    have oc : IsCuspidalConstituent d x := by
      refine ⟨hl d hd, (l.erase d).sum, aut_sum D _ fun y hy => hl y (List.mem_of_mem_erase hy), ?_⟩
      rw [List.sum_erase hd]
      exact e
    have td := C d x oc tx.2
    exact h d oc ((P.occ a (tensorSatake a d) ca (A a d aa ⟨D.ofCusp d (hl d hd), td⟩)).2 (Nat.pos_of_ne_zero ne))

theorem crit_one (K : CuspidalityInputs) (R : TransfersOverField F) {f f' : Form F} {a a' : Fam F} (hf : Par f a) (hf' : Par f' a')
    (t : f'.IsTemperedAtAlmostAllPlaces ∨ f'.n ≤ 6) : (HasCuspidalTensorProduct f f' ↔ IsCuspidalFamily (tensorSatake a a')) ∧
      (IsCuspidalFamily (tensorSatake a a') ↔ Pole (hom (tensorSatake a a') (tensorSatake a a')) 1) ∧ Aut (ad a') ∧
      (IsCuspidalFamily (tensorSatake a a') ↔ ∀ d, IsCuspidalConstituent d (ad a') → ¬ IsCuspidalConstituent a (tensorSatake a d)) ∧
      (f.IsTemperedAtAlmostAllPlaces ∨ f.n ≤ 6 → (IsCuspidalFamily (tensorSatake a a') ↔ NoCommonConstituent (ad a) (ad a'))) := by
  have L : SatakeFamilyIdentities₂ F := K.l0 F
  have D : DecompositionFacts F := K.dec F
  have P : Pairing F := K.pr F
  obtain ⟨A, B, C, Dq, -, -⟩ := K.tena F R
  have ca : IsCuspidalFamily a := ⟨f, hf⟩
  have ca' : IsCuspidalFamily a' := ⟨f', hf'⟩
  have ta' : IsTemperedFamily₂ a' := Dq f' a' hf' t
  have tf' : f'.IsTemperedAtAlmostAllPlaces := by
    filter_upwards [hf', ta'] with v hv ht
    exact ⟨a' v, hv, ht⟩
  have TA' : IsTemperedAutomorphic a' := ⟨D.ofCusp _ ca', ta'⟩
  have hh := (B a' a' TA' TA').2
  obtain ⟨adA, adI, ad0⟩ := P.adj a' ca' hh.1
  have tad : IsTemperedFamily₂ (ad a') := ((L.tempered_add_iff _ _).1 (L.tempered_of_iso₃ _ _ adI hh.2)).2
  have TAd : IsTemperedAutomorphic (ad a') := ⟨adA, tad⟩
  obtain ⟨S, hr, hu, hs, hi⟩ := R.1 f' f tf'
  have sat : ∀ᶠ v in cofinite, S.HasIsobaricSatakeParameters v (tensorSatake a a' v) := by
    filter_upwards [hf, hf'] with v h1 h2
    have := hs v _ _ h2 h1
    rw [mulSwap] at this
    exact this
  have au : Aut (tensorSatake a a') := ⟨S, hu, sat⟩
  have n1 : homPoleOrder (tensorSatake a a') (tensorSatake a a') = 1 + homPoleOrder a (tensorSatake a (ad a')) := by
    rw [P.congr _ _ a (tensorSatake a (hom a' a')) (by rw [hom_tensor_self_eq_hom_tensor_hom L]; exact L.refl _), crit_norm L D P A ca TAd adI]
  have c1 : IsCuspidalFamily (tensorSatake a a') ↔ homPoleOrder a (tensorSatake a (ad a')) = 0 := by
    rw [P.crit _ au, n1]
    omega
  refine ⟨⟨cusp_ten_of_tenX hf hf', fun c => ?_⟩, P.critP _ au, adA, c1.trans (homPoleOrder_tensor_eq_zero_iff L D P A C ca TAd), fun t2 => ?_⟩
  · obtain ⟨g, hn, hgs, hgi⟩ := K.exa F S _ sat c
    refine ⟨g, by rw [hn, hr, mul_comm], fun v x y h1 h2 => hgs v _ ?_, fun τ l l' h1 h2 => hgi τ _ ?_⟩
    · rw [mulSwap]; exact hs v _ _ h2 h1
    · rw [addSwap]; exact hi τ _ _ h2 h1
  · have ta : IsTemperedFamily₂ a := Dq f a hf t2
    have TA : IsTemperedAutomorphic a := ⟨D.ofCusp _ ca, ta⟩
    have hha := (B a a TA TA).2
    obtain ⟨adA2, adI2, ad02⟩ := P.adj a ca hha.1
    have ct : IsCuspidalFamily (triv : Fam F) := (K.ops F).1
    have at1 := D.ofCusp _ ct
    have n2 : homPoleOrder (tensorSatake a a') (tensorSatake a a') = 1 + homPoleOrder (ad a) (ad a') := by
      rw [P.congr _ _ (hom a a) (hom a' a') (by rw [hom_tensor_self_eq_hom_hom L]; exact L.refl _), P.iso _ _ _ _ adI2 adI,
        P.addL _ _ _ at1 adA2 (D.add _ _ at1 adA), P.addR _ _ _ at1 at1 adA, P.addR _ _ _ adA2 at1 adA,
        P.cusp _ _ ct ct, if_pos (L.refl _), ad0, P.symm _ _ adA2 at1, ad02]
      omega
    rw [P.crit _ au, n2, P.disj _ _ adA2 adA]
    omega

theorem any_one (K : CuspidalityInputs) (C : C2 F) {f f' : Form F} {a a' : Fam F} (hf : Par f a) (hf' : Par f' a')
    (I : ∀ g : Form F, Par g (tensorSatake a a') → ∃ g' : Form F, g'.n = g.n ∧ (∀ v c, Sat v g.φ c → Sat v g'.φ c) ∧
      ∀ τ l l', HasInfinitesimalCharacter τ f.φ l → HasInfinitesimalCharacter τ f'.φ l' → HasInfinitesimalCharacter τ g'.φ (l.bind fun z => l'.map (z + ·))) :
    (HasCuspidalTensorProduct f f' ↔ IsCuspidalFamily (tensorSatake a a')) ∧ (IsCuspidalFamily (tensorSatake a a') ↔ Pole (hom (tensorSatake a a') (tensorSatake a a')) 1) := by
  obtain ⟨S, hr, hs, -⟩ := C f f'
  have sat : ∀ᶠ v in cofinite, S.HasIsobaricSatakeParameters v (tensorSatake a a' v) := by
    filter_upwards [hf, hf'] with v h1 h2
    exact hs v _ _ h1 h2
  have ca : IsCuspidalFamily a := ⟨f, hf⟩
  have ca' : IsCuspidalFamily a' := ⟨f', hf'⟩
  have O := (K.ops F).2.2
  have un : ∀ᶠ v in cofinite, (tensorSatake a a' v).map star = (tensorSatake a a' v).map (·⁻¹) := by
    filter_upwards [(O a ca).2.2.2, (O a' ca').2.2.2] with v h1 h2
    show (pairs (· * ·) (a v) (a' v)).map star = (pairs (· * ·) (a v) (a' v)).map (·⁻¹)
    rw [pairMap star (fun x y => star_mul' x y), pairMap (·⁻¹) (fun x y => mul_inv x y), h1.2, h2.2]
  refine ⟨⟨cusp_ten_of_tenX hf hf', fun c => ?_⟩, ((K.jacquetShalikaCriterion₂ F) S _ sat (Or.inr un)).2.1⟩
  obtain ⟨g, hn, hgs, -⟩ := K.exa F S _ sat c
  have pg : Par g (tensorSatake a a') := by
    filter_upwards [sat] with v h
    exact hgs v _ h
  obtain ⟨g', e, h1, h2⟩ := I g pg
  exact ⟨g', by rw [e, hn, hr], fun v x y u w => h1 v _ (hgs v _ (hs v _ _ u w)), h2⟩

end
end TransferCuspidality.TensorCuspidalityCriteria
namespace TransferCuspidality

theorem tenCrit : CuspidalityInputs → AdmissibleTransfers → TemperedTensorCuspCriterion := by
  intro K T F _ _ hA f f' a a' hf hf' t
  exact TensorCuspidalityCriteria.crit_one K (T.1 F hA) hf hf' t

theorem tenAny : CuspidalityInputs → AdmissibleSecondCondition → InfinityTypeOfTensor → GeneralTensorCuspCriterion := by
  intro K T I F _ _ hA f f' a a' hf hf'
  exact TensorCuspidalityCriteria.any_one K (T F hA) hf hf' (I F hA f f' a a' hf hf')

end TransferCuspidality
