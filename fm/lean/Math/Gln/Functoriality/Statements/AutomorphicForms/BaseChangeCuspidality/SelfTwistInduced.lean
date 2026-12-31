import Gln.Functoriality.Statements.AutomorphicForms.Cuspidality.LocalIdentities
open NumberField IsDedekindDomain Filter RamanujanSelberg CyclicBaseChange
open scoped Classical Pointwise
noncomputable section
namespace TransferCuspidality
namespace SelfTwistInduction

section
variable {F : Type} [Field F] [NumberField F]

theorem cuspTriv (k : CuspidalityInputs) : IsCuspidalFamily (triv : Fam F) := (k.ops F).1

theorem autTriv (k : CuspidalityInputs) : Aut (triv : Fam F) := (k.dec F).ofCusp _ (cuspTriv k)

theorem autSum (k : CuspidalityInputs) {ι : Type} (s : Finset ι) (y : ι → Fam F) (h : ∀ i ∈ s, Aut (y i)) :
    Aut (∑ i ∈ s, y i) := by
  induction s using Finset.induction_on with
  | empty => simpa using (k.dec F).zero
  | insert j s hj ih =>
    rw [Finset.sum_insert hj]
    exact (k.dec F).add _ _ (h j (by simp)) (ih fun i hi => h i (by simp [hi]))

theorem iprod_finset_sum_right (k : CuspidalityInputs) {ι : Type} (s : Finset ι) (x : Fam F) (y : ι → Fam F) (hx : Aut x)
    (h : ∀ i ∈ s, Aut (y i)) : homPoleOrder x (∑ i ∈ s, y i) = ∑ i ∈ s, homPoleOrder x (y i) := by
  induction s using Finset.induction_on with
  | empty => simpa using (k.pr F).zeroR x
  | insert j s hj ih =>
    rw [Finset.sum_insert hj, Finset.sum_insert hj, (k.pr F).addR _ _ _ hx (h j (by simp))
      (autSum k s y fun i hi => h i (by simp [hi])), ih fun i hi => h i (by simp [hi])]

theorem iprod_finset_sum_left (k : CuspidalityInputs) {ι : Type} (s : Finset ι) (x : Fam F) (y : ι → Fam F) (hx : Aut x)
    (h : ∀ i ∈ s, Aut (y i)) : homPoleOrder (∑ i ∈ s, y i) x = ∑ i ∈ s, homPoleOrder (y i) x := by
  induction s using Finset.induction_on with
  | empty => simpa using (k.pr F).zeroL x
  | insert j s hj ih =>
    rw [Finset.sum_insert hj, Finset.sum_insert hj, (k.pr F).addL _ _ _ (h j (by simp))
      (autSum k s y fun i hi => h i (by simp [hi])) hx, ih fun i hi => h i (by simp [hi])]

theorem tensor_finset_sum (k : CuspidalityInputs) {ι : Type} (s : Finset ι) (a : Fam F) (y : ι → Fam F) :
    tensorSatake (∑ i ∈ s, y i) a = ∑ i ∈ s, tensorSatake (y i) a := by
  induction s using Finset.induction_on with
  | empty => simpa using (k.l0 F).zeroL a
  | insert j s hj ih => rw [Finset.sum_insert hj, Finset.sum_insert hj, (k.l0 F).addL, ih]

theorem famSum {ι : Type} [Fintype ι] (c : ι → Pl F → ℂ) :
    (fun v => Finset.univ.val.map (c · v)) = ∑ i, sing (c i) := by
  funext v
  rw [Finset.sum_apply]
  simp only [sing]
  rw [Finset.sum_eq_multiset_sum]
  have h := Multiset.sum_map_singleton (Finset.univ.val.map (c · v))
  rw [Multiset.map_map] at h
  exact h.symm

end

section
variable {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K]

theorem iprod_sing_zeta (k : CuspidalityInputs) (hA : Adj F K) (h6 : BaseChangeExists F K) (η : Pl F → ℂ) (hη : IsUnitaryHeckeCharacter₂ η) :
    homPoleOrder (sing η) (zeta F K) = if Iso (bc K (sing η)) triv then 1 else 0 := by
  have l1 := k.l1 F K
  have l0 := k.l0 K
  have hb : Aut (bc K (sing η)) := hA.bc h6 _ ((k.dec F).ofCusp _ hη)
  obtain ⟨c', hc', hi⟩ := (k.dec K).rank1 _ hb (l1.rank_baseChangeSatake _ 1 ((k.l0 F).rankS η))
  rw [l1.zetaE, (hA.left (sing η) triv (autTriv k) hb).2, (k.pr K).iso _ _ _ _ hi (l0.refl _),
    (k.pr K).cusp (sing c') triv hc' (cuspTriv k)]
  have e : Iso (sing c') triv ↔ Iso (bc K (sing η)) triv :=
    ⟨fun h => l0.trans _ _ _ hi h, fun h => l0.trans _ _ _ (l0.symm _ _ hi) h⟩
  simp only [e]

theorem iprod_sing_sum_sing (k : CuspidalityInputs) {ι : Type} [Fintype ι] (c : ι → Pl F → ℂ) (hc : ∀ i, IsUnitaryHeckeCharacter₂ (c i))
    (d : Pl F → ℂ) (hd : IsUnitaryHeckeCharacter₂ d) :
    homPoleOrder (sing d) (∑ i, sing (c i)) = ∑ i, if Iso (sing d) (sing (c i)) then 1 else 0 := by
  rw [iprod_finset_sum_right k _ (sing d) (fun i => sing (c i)) ((k.dec F).ofCusp _ hd) fun i _ => (k.dec F).ofCusp _ (hc i)]
  exact Finset.sum_congr rfl fun i _ => (k.pr F).cusp (sing d) (sing (c i)) hd (hc i)

theorem key (k : CuspidalityInputs) (hA : Adj F K) (h6 : BaseChangeExists F K) {ι : Type} [Fintype ι] (c : ι → Pl F → ℂ)
    (hc : ∀ i, IsUnitaryHeckeCharacter₂ (c i)) (hz : Iso (zeta F K) (∑ i, sing (c i))) (d : Pl F → ℂ) (hd : IsUnitaryHeckeCharacter₂ d) :
    (if Iso (bc K (sing d)) triv then 1 else 0 : ℕ) = ∑ i, if Iso (sing d) (sing (c i)) then 1 else 0 := by
  rw [← iprod_sing_zeta k hA h6 d hd, ← iprod_sing_sum_sing k c hc d hd]
  exact (k.pr F).iso _ _ _ _ ((k.l0 F).refl _) hz

theorem baseChange_sing_one (k : CuspidalityInputs) : bc K (sing (fun _ : Pl F => (1 : ℂ))) = triv := by
  rw [(k.l0 F).sing1, (k.l1 F K).bcOne]

theorem iprod_baseChange_self (k : CuspidalityInputs) (hA : Adj F K) (a : Fam F) (hb : Aut (bc K a)) :
    homPoleOrder (bc K a) (bc K a) = homPoleOrder (tensorSatake (zeta F K) a) a := by
  have l1 := k.l1 F K
  rw [← (hA.left a (bc K a) hb hb).1, l1.zetaE, l1.proj, (k.l0 K).oneL]

end

section
variable {F : Type} [Field F] [NumberField F]

theorem isoSing (c c' : Pl F → ℂ) : Iso (sing c) (sing c') ↔ ∀ᶠ v in cofinite, c v = c' v := by
  simp only [Iso, sing, Multiset.singleton_inj]

theorem twOne (a : Fam F) : tw (fun _ => (1 : ℂ)) a = a := by
  funext v; simp [tw]

theorem twIso (c c' : Pl F → ℂ) (a : Fam F) (h : Iso (sing c) (sing c')) : Iso (tw c a) (tw c' a) := by
  rw [isoSing] at h
  unfold Iso
  filter_upwards [h] with v hv
  simp [tw, hv]

theorem twPow (k : CuspidalityInputs) (c : Pl F → ℂ) (a : Fam F) (h : Iso (tw c a) a) : ∀ j : ℕ, Iso (tw (c ^ j) a) a
  | 0 => by
    have e : tw (c ^ 0) a = a := by funext v; simp [tw]
    rw [e]; exact (k.l0 F).refl a
  | j + 1 => by
    have e : tw (c ^ (j + 1)) a = tw (c ^ j) (tw c a) := by
      funext v; simp [tw, pow_succ, Multiset.map_map, mul_assoc]
    rw [e]
    exact (k.l0 F).trans _ _ _ ((k.l0 F).twI _ _ _ h) (twPow k c a h j)

theorem cuspTw (k : CuspidalityInputs) (a : Fam F) (ha : IsCuspidalFamily a) (c : Pl F → ℂ) (hc : IsUnitaryHeckeCharacter₂ c) : IsCuspidalFamily (tw c a) :=
  ((k.ops F).2.2 a ha).2.2.1 c hc

end

section
variable {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K]

theorem exists_iso_induction_of_isAI (k : CuspidalityInputs) (f : Form F) (a : Fam F) (hf : Par f a) (g : Form K) (h : SolubleTowers.IsWeakAutomorphicInduction₂ g f) :
    ∃ b, Par g b ∧ Iso a (automorphicInductionSatake F b) := by
  obtain ⟨b, hb, hs⟩ := h
  refine ⟨b, hb, ?_⟩
  unfold Iso
  filter_upwards [hf, hs] with v h1 h2
  exact (k.ops F).2.1 f v _ _ h1 h2

theorem back (k : CuspidalityInputs) (hA : Adj F K) (h6 : BaseChangeExists F K) (hp : (Module.finrank F K).Prime)
    (hab : IsAbelianGalois F K) (a : Fam F) (b : Fam K) (h : Iso a (automorphicInductionSatake F b)) : SelfTw a := by
  have l0 := k.l0 F
  obtain ⟨c, hc, hz⟩ := k.cf2 F K hab
  rw [famSum] at hz
  have h1 := key k hA h6 c hc hz (fun _ => 1) (k.ops F).1
  rw [baseChange_sing_one k, if_pos ((k.l0 K).refl _)] at h1
  have : ∃ i, ¬ Iso (sing fun _ => (1 : ℂ)) (sing (c i)) := by
    by_contra hn
    push Not at hn
    simp only [hn, if_true, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
      mul_one] at h1
    exact hp.one_lt.ne h1
  obtain ⟨i, hi⟩ := this
  have h2 := key k hA h6 c hc hz (c i) (hc i)
  have hb : Iso (bc K (sing (c i))) triv := by
    by_contra hn
    rw [if_neg hn] at h2
    have := Finset.single_le_sum (f := fun j => if Iso (sing (c i)) (sing (c j)) then 1 else 0)
      (fun j _ => Nat.zero_le _) (Finset.mem_univ i)
    rw [← h2, if_pos (l0.refl _)] at this
    omega
  refine ⟨c i, ⟨hc i, fun ht => hi ?_⟩, ?_⟩
  · rw [isoSing]
    filter_upwards [ht] with v hv
    exact hv.symm
  · exact l0.trans _ _ _ (l0.twI _ _ _ h) (l0.trans _ _ _ ((k.l1 F K).fix _ b hb) (l0.symm _ _ h))

end

section
variable {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K]

theorem fwd (k : CuspidalityInputs) (hA : Adj F K) (h6 : BaseChangeExists F K) (hab : IsAbelianGalois F K) (a : Fam F)
    (ha : IsCuspidalFamily a) (η : Pl F → ℂ) (hη : IsNontrivialHeckeCharacter η) (hb : Iso (bc K (sing η)) triv) (ht : Iso (tw η a) a) :
    ¬ IsCuspidalFamily (bc K a) := by
  have l0 := k.l0 F
  have pr := k.pr F
  have aA := (k.dec F).ofCusp _ ha
  obtain ⟨c, hc, hz⟩ := k.cf2 F K hab
  rw [famSum] at hz
  have h1 := key k hA h6 c hc hz (fun _ => 1) (k.ops F).1
  rw [baseChange_sing_one k, if_pos ((k.l0 K).refl _)] at h1
  have h2 := key k hA h6 c hc hz η hη.1
  rw [if_pos hb] at h2
  obtain ⟨i0, -, hi0⟩ : ∃ i ∈ Finset.univ,
      (if Iso (sing fun _ => (1 : ℂ)) (sing (c i)) then 1 else 0 : ℕ) ≠ 0 :=
    Finset.exists_ne_zero_of_sum_ne_zero (by rw [← h1]; exact one_ne_zero)
  obtain ⟨i1, -, hi1⟩ : ∃ i ∈ Finset.univ, (if Iso (sing η) (sing (c i)) then 1 else 0 : ℕ) ≠ 0 :=
    Finset.exists_ne_zero_of_sum_ne_zero (by rw [← h2]; exact one_ne_zero)
  have e0 : Iso (sing fun _ => (1 : ℂ)) (sing (c i0)) := by
    by_contra hn; exact hi0 (if_neg hn)
  have e1 : Iso (sing η) (sing (c i1)) := by
    by_contra hn; exact hi1 (if_neg hn)
  have hne : i0 ≠ i1 := by
    rintro rfl
    apply hη.2
    have := l0.trans _ _ _ e1 (l0.symm _ _ e0)
    rw [isoSing] at this
    exact this
  have t0 : homPoleOrder (tw (c i0) a) a = 1 := by
    rw [pr.cusp _ _ (cuspTw k a ha _ (hc i0)) ha, if_pos]
    have := twIso (c i0) (fun _ => 1) a (l0.symm _ _ e0)
    rwa [twOne] at this
  have t1 : homPoleOrder (tw (c i1) a) a = 1 := by
    rw [pr.cusp _ _ (cuspTw k a ha _ (hc i1)) ha, if_pos]
    exact l0.trans _ _ _ (twIso _ _ a (l0.symm _ _ e1)) ht
  have hBc : Aut (bc K a) := hA.bc h6 a aA
  intro hC
  have e := ((k.pr K).crit _ hBc).1 hC
  have hs : tensorSatake (∑ i, sing (c i)) a = ∑ i, tw (c i) a := by
    rw [tensor_finset_sum k]; simp only [l0.twE]
  have hI : Iso (tensorSatake (zeta F K) a) (∑ i, tw (c i) a) := hs ▸ l0.tensorIso₂ _ _ _ _ hz (l0.refl a)
  rw [iprod_baseChange_self k hA a hBc, pr.iso _ _ _ _ hI (l0.refl a),
    iprod_finset_sum_left k _ a _ aA (fun i _ => (k.dec F).twA a (c i) (hc i) aA)] at e
  have := Finset.sum_le_sum_of_subset (f := fun i => homPoleOrder (tw (c i) a) a)
    (Finset.subset_univ {i0, i1})
  rw [Finset.sum_pair hne, t0, t1, e] at this
  omega

end

theorem abel {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K]
    (hG : IsGalois F K) (hp : (Module.finrank F K).Prime) : IsAbelianGalois F K := by
  have : Fact (Module.finrank F K).Prime := ⟨hp⟩
  have : IsCyclic Gal(K/F) := isCyclic_of_prime_card (IsGalois.card_aut_eq_finrank F K)
  exact IsAbelianGalois.of_isCyclic F K

theorem selfIndF (k : CuspidalityInputs) (hA : AdjunctionInExtensions) (hY : PrimeCyclicExtensions) : SelfInd := by
  intro F _ _ hAdm f a hf
  constructor
  · rintro ⟨c, hc, ht⟩
    have ha : IsCuspidalFamily a := ⟨f, hf⟩
    have aA := (k.dec F).ofCusp _ ha
    have hst := (k.dec F).stw a c f.n aA ((k.dec F).rankP f a hf) ht
    obtain ⟨K, iK, nK, alg, j, hG, hp, hNT, hbc⟩ := k.cf1 F c f.n hc f.pos hst
    obtain ⟨-, h6, hCr, -⟩ := hY F K hAdm hG hp
    have hab := abel hG hp
    have hnc := fwd k (hA F K) h6 hab a ha (c ^ j) hNT hbc (twPow k c a ht j)
    have hU : SolubleTowers.IsAlmostEverywhereUnramifiedForm f := by
      unfold SolubleTowers.IsAlmostEverywhereUnramifiedForm
      filter_upwards [hf] with v hv
      exact ⟨_, hv⟩
    rcases hCr.1 f hU with ⟨⟨g, hg⟩, -⟩ | ⟨⟨g, hg⟩, -⟩
    · exfalso
      apply hnc
      refine ⟨g, ?_⟩
      unfold Par
      filter_upwards [hg, (k.l1 F K).up (fun v => Sat v f.φ (a v)) hf] with w h1 h3
      obtain ⟨a', h1, h2⟩ := h1
      have := (k.ops F).2.1 f _ _ _ h1 h3
      subst this
      exact h2
    · exact ⟨K, iK, nK, alg, g, hG, hp, hg⟩
  · rintro ⟨K, iK, nK, alg, g, hG, hp, hAI⟩
    obtain ⟨b, -, hI⟩ := exists_iso_induction_of_isAI k f a hf g hAI
    obtain ⟨-, h6, -, -⟩ := hY F K hAdm hG hp
    have hab := abel hG hp
    exact back k (hA F K) h6 hp hab a b hI

theorem dihedral_induced_of_selfTwist_induced (k : CuspidalityInputs) (hS : SelfInd) : DihedralIffInduced := by
  intro F _ _ hAdm f α β hf
  unfold IsDihedral₂
  rw [hS F hAdm f _ hf]
  have r2 : Rank (two α β) 2 := Filter.Eventually.of_forall fun v => by simp [two]
  constructor
  · rintro ⟨K, iK, nK, alg, g, hG, hp, hAI⟩
    obtain ⟨b, hb, hI⟩ := exists_iso_induction_of_isAI k f _ hf g hAI
    have r := (k.l0 F).rankI _ _ _ ((k.l0 F).symm _ _ hI)
      ((k.l1 F K).rank_induction b g.n ((k.dec K).rankP g b hb))
    have e := (k.dec F).rankU _ _ _ r r2
    have h2 := hp.two_le
    have hg := g.pos
    have hg1 : g.n = 1 := by
      rcases Nat.lt_or_ge g.n 2 with h | h
      · omega
      · nlinarith
    refine ⟨K, iK, nK, alg, g, ?_, hg1, hAI⟩
    rw [hg1, one_mul] at e
    exact e
  · rintro ⟨K, iK, nK, alg, μ, h2, -, hAI⟩
    have : Algebra.IsQuadraticExtension F K := { toFree := inferInstance, finrank_eq_two' := h2 }
    exact ⟨K, iK, nK, alg, μ, inferInstance, h2 ▸ Nat.prime_two, hAI⟩

end SelfTwistInduction

theorem selfInd : CuspidalityInputs → AdjunctionInExtensions → PrimeCyclicExtensions → SelfInd ∧ DihedralIffInduced := fun k hA hY =>
  ⟨SelfTwistInduction.selfIndF k hA hY, SelfTwistInduction.dihedral_induced_of_selfTwist_induced k (SelfTwistInduction.selfIndF k hA hY)⟩

end TransferCuspidality
