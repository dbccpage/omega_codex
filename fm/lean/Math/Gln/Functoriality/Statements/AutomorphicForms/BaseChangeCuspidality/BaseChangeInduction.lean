import Gln.Functoriality.Statements.AutomorphicForms.Cuspidality.LocalIdentities
open NumberField IsDedekindDomain Filter RamanujanSelberg CyclicBaseChange
open scoped Classical Pointwise
noncomputable section
namespace TransferCuspidality.BaseChangeAndInduction₂
section
variable {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K]

theorem sumAut (D : DecompositionFacts F) (l : List (Fam F)) (h : ∀ d ∈ l, IsCuspidalFamily d) : Aut l.sum := by
  induction l with
  | nil => simpa using D.zero
  | cons d t ih =>
    rw [List.sum_cons]
    exact D.add _ _ (D.ofCusp _ (h d (by simp))) (ih fun e he => h e (by simp [he]))

theorem occurs_of_mem_list (D : DecompositionFacts F) {l : List (Fam F)} {d x : Fam F} (h : ∀ e ∈ l, IsCuspidalFamily e) (hd : d ∈ l)
    (hx : Iso x l.sum) : IsCuspidalConstituent d x := by
  refine ⟨h d hd, (l.erase d).sum, sumAut D _ fun e he => h e (List.mem_of_mem_erase he), ?_⟩
  rw [List.sum_erase hd]; exact hx

theorem tempered_zero : IsTemperedFamily₂ (0 : Fam F) := Eventually.of_forall fun v z hz => by simp at hz

theorem tempered_list_sum (L : SatakeFamilyIdentities₂ F) (l : List (Fam F)) (h : ∀ d ∈ l, IsTemperedFamily₂ d) : IsTemperedFamily₂ l.sum := by
  induction l with
  | nil => simpa using tempered_zero
  | cons d t ih =>
    rw [List.sum_cons]
    exact (L.tempered_add_iff _ _).2 ⟨h d (by simp), ih fun e he => h e (by simp [he])⟩

theorem exists_mem_iprod_tensor_pos (D : DecompositionFacts F) (P : Pairing F) (L : SatakeFamilyIdentities₂ F) (a : Fam F) (ha : Aut a)
    (hT : ∀ x : Fam F, Aut x → IsTemperedFamily₂ x → Aut (tensorSatake a x)) (l : List (Fam F)) (h : ∀ d ∈ l, IsCuspidalFamily d ∧ IsTemperedFamily₂ d)
    (hp : 0 < homPoleOrder a (tensorSatake a l.sum)) : ∃ d ∈ l, 0 < homPoleOrder a (tensorSatake a d) := by
  induction l with
  | nil =>
    exfalso
    have h0 : tensorSatake a (0 : Fam F) = 0 := by rw [L.comm, L.zeroL]
    simp only [List.sum_nil] at hp
    rw [h0, P.zeroR] at hp; omega
  | cons d t ih =>
    have ht : ∀ e ∈ t, IsCuspidalFamily e ∧ IsTemperedFamily₂ e := fun e he => h e (by simp [he])
    have hd := h d (by simp)
    have hs : Aut t.sum := sumAut D t fun e he => (ht e he).1
    have hst : IsTemperedFamily₂ t.sum := tempered_list_sum L t fun e he => (ht e he).2
    rw [List.sum_cons, L.addR, P.addR _ _ _ ha (hT _ (D.ofCusp _ hd.1) hd.2) (hT _ hs hst)] at hp
    by_cases h0 : 0 < homPoleOrder a (tensorSatake a d)
    · exact ⟨d, by simp, h0⟩
    · obtain ⟨e, he, h1⟩ := ih ht (by omega)
      exact ⟨e, by simp [he], h1⟩

theorem tempered_zeta (L1 : BaseChangeSatakeIdentities F K) : IsTemperedFamily₂ (zeta F K) :=
  Eventually.of_forall fun v z hz =>
    Complex.norm_eq_one_of_pow_eq_one (L1.zetaR v z hz) (Nat.factorial_ne_zero _)

theorem zDual (L0 : SatakeFamilyIdentities₂ K) (L1 : BaseChangeSatakeIdentities F K) : dual (zeta F K) = zeta F K := by
  rw [L1.zetaE, ← L1.induction_dual, L0.dual1]

theorem isCuspidalFamily_triv (k : CuspidalityInputs) : IsCuspidalFamily (triv : Fam F) := (k.ops F).1

theorem zAut (k : CuspidalityInputs) (A : Adj F K) (h1 : C1 F K) : Aut (zeta F K) := by
  rw [(k.l1 F K).zetaE]; exact A.ai h1 _ ((k.dec K).ofCusp _ (isCuspidalFamily_triv k))

theorem zOne (k : CuspidalityInputs) (A : Adj F K) : homPoleOrder (triv : Fam F) (zeta F K) = 1 := by
  have L := k.l0 F
  have L1 := k.l1 F K
  have hAut : Aut (bc K (sing (fun _ : Pl F => (1 : ℂ)))) := by
    rw [L.sing1, L1.bcOne]; exact (k.dec K).ofCusp _ (isCuspidalFamily_triv k)
  have z1 := A.zeta1 (fun _ => 1) (k.ops F).1 hAut
  rw [L.twE, L.sing1, L.oneL, L1.bcOne, if_pos ((k.l0 K).refl _)] at z1
  show pord _ = 1
  rw [L.homE, L.oneL, zDual (k.l0 K) L1]
  exact (k.poleOrderCalculus₂ F).2.2.2.2.1 _ _ z1

theorem hom_tensor_of_selfDual (L : SatakeFamilyIdentities₂ F) (a z : Fam F) (hz : dual z = z) : hom a (tensorSatake a z) = tensorSatake (hom a a) z := by
  rw [L.homE, L.dualT, hz, L.homE a a, L.assoc]

theorem homPoleOrder_baseChange_self (k : CuspidalityInputs) (A : Adj F K) (a : Fam F) (hA : Aut (bc K a)) (ha : Aut a)
    (hz : Aut (tensorSatake a (zeta F K))) : homPoleOrder (bc K a) (bc K a) = homPoleOrder a (tensorSatake a (zeta F K)) := by
  have h1 := A.norm a a hA hA
  have h2 := (k.pr F).pole a _ ha hz
  rw [hom_tensor_of_selfDual (k.l0 F) _ _ (zDual (k.l0 K) (k.l1 F K))] at h2
  exact (k.poleOrderCalculus₂ F).1 _ _ _ h1 h2

theorem cuspidal_baseChange_iff_constituents_zeta (k : CuspidalityInputs) (A : Adj F K) (hT : TransfersOverField F) (h1 : C1 F K) (a : Fam F) (hc : IsCuspidalFamily a) (hA : Aut (bc K a)) :
    IsCuspidalFamily (bc K a) ↔ ∀ d, IsCuspidalConstituent d (zeta F K) → ¬ Iso d (fun _ => {1}) → ¬ IsCuspidalConstituent a (tensorSatake a d) := by
  have D := k.dec F
  have P := k.pr F
  have L := k.l0 F
  have T := k.tena F hT
  have hz := zAut k A h1
  have hzt := tempered_zeta (k.l1 F K)
  have ha := D.ofCusp a hc
  have hat : ∀ x : Fam F, Aut x → IsTemperedFamily₂ x → Aut (tensorSatake a x) := fun x h h' => T.1 a x ha ⟨h, h'⟩
  obtain ⟨r, hr, hzr⟩ : ∃ r, Aut r ∧ Iso (zeta F K) (triv + r) :=
    ((P.occ triv _ (isCuspidalFamily_triv k) hz).2 (by rw [zOne k A]; omega)).2
  have hrt : IsTemperedFamily₂ r := ((L.tempered_add_iff _ _).1 (L.tempered_of_iso₃ _ _ hzr hzt)).2
  have htr : homPoleOrder (triv : Fam F) r = 0 := by
    have e1 := P.iso triv _ triv _ (L.refl _) hzr
    rw [zOne k A, P.addR _ _ _ (D.ofCusp _ (isCuspidalFamily_triv k)) (D.ofCusp _ (isCuspidalFamily_triv k)) hr,
      P.cusp _ _ (isCuspidalFamily_triv k) (isCuspidalFamily_triv k), if_pos (L.refl _)] at e1
    omega
  have hN : homPoleOrder a (tensorSatake a (zeta F K)) = 1 + homPoleOrder a (tensorSatake a r) := by
    have e1 := P.iso a _ a _ (L.refl _) (L.tensorIso₂ a a _ _ (L.refl _) hzr)
    have e2 : tensorSatake a (triv : Fam F) = a := by rw [L.comm, L.oneL]
    rw [e1, L.addR, e2, P.addR _ _ _ ha ha (hat r hr hrt), P.cusp _ _ hc hc, if_pos (L.refl _)]
  rw [(k.pr K).crit _ hA, homPoleOrder_baseChange_self k A a hA ha (hat _ hz hzt), hN]
  constructor
  · intro h0 d hd hn ho
    have hdz := (P.occ d _ hd.1 hz).1 hd
    have e1 := P.iso d _ d _ (L.refl _) hzr
    have hdA := D.ofCusp _ hd.1
    rw [e1, P.addR _ _ _ hdA (D.ofCusp _ (isCuspidalFamily_triv k)) hr, P.cusp _ _ hd.1 (isCuspidalFamily_triv k), if_neg (show ¬ Iso d triv from hn)] at hdz
    obtain ⟨_, r', hr', hrr⟩ := (P.occ d r hd.1 hr).2 (by omega)
    have ht := (L.tempered_add_iff _ _).1 (L.tempered_of_iso₃ _ _ hrr hrt)
    have e2 := P.iso a _ a _ (L.refl _) (L.tensorIso₂ a a _ _ (L.refl _) hrr)
    rw [L.addR, P.addR _ _ _ ha (hat _ hdA ht.1) (hat _ hr' ht.2)] at e2
    have := (P.occ a _ hc (hat _ hdA ht.1)).1 ho
    omega
  · intro h
    by_contra hne
    have hpos : 0 < homPoleOrder a (tensorSatake a r) := by omega
    obtain ⟨l, hl, hrl⟩ := D.list r hr
    have e := P.iso a _ a _ (L.refl _) (L.tensorIso₂ a a _ _ (L.refl _) hrl)
    have hT' : ∀ d ∈ l, IsCuspidalFamily d ∧ IsTemperedFamily₂ d := fun d hd => ⟨hl d hd, T.2.2.1 d r (occurs_of_mem_list D hl hd hrl) hrt⟩
    obtain ⟨d, hd, hp⟩ := exists_mem_iprod_tensor_pos D P L a ha hat l hT' (e ▸ hpos)
    have ho := occurs_of_mem_list D hl hd hrl
    obtain ⟨hdc, r', hr', hrr⟩ := occurs_of_mem_list D hl hd hrl
    refine h d ⟨hdc, triv + r', D.add _ _ (D.ofCusp _ (isCuspidalFamily_triv k)) hr', ?_⟩ ?_
      ((P.occ a _ hc (hat _ (D.ofCusp _ hdc) (hT' d hd).2)).2 hp)
    · rw [add_left_comm]; exact L.trans _ _ _ hzr (L.addI _ _ _ _ (L.refl _) hrr)
    · intro hi
      have h3 := (P.occ d r hdc hr).1 ho
      rw [P.iso d r triv r hi (L.refl _)] at h3; omega

theorem cuspidal_baseChange_iff_homPoleOrder_ad_zeta (k : CuspidalityInputs) (A : Adj F K) (hT : TransfersOverField F) (h1 : C1 F K) (a : Fam F) (hc : IsCuspidalFamily a) (hA : Aut (bc K a))
    (hta : IsTemperedFamily₂ a) : Aut (ad a) ∧ homPoleOrder (triv : Fam F) (ad a) = 0 ∧
      (IsCuspidalFamily (bc K a) ↔ homPoleOrder (ad a) (zeta F K) = 0) := by
  have D := k.dec F
  have P := k.pr F
  have L := k.l0 F
  have T := k.tena F hT
  have hz := zAut k A h1
  have hzt := tempered_zeta (k.l1 F K)
  have hzd := zDual (k.l0 K) (k.l1 F K)
  have ha := D.ofCusp a hc
  have ta : IsTemperedAutomorphic a := ⟨ha, hta⟩
  have hh := (T.2.1 a a ta ta).2.1
  obtain ⟨hd, hi, h0⟩ := P.adj a hc hh
  refine ⟨hd, h0, ?_⟩
  have e := P.congr a (tensorSatake a (zeta F K)) (hom a a) (zeta F K)
    (by rw [hom_tensor_of_selfDual L a _ hzd, L.homE (hom a a), hzd]; exact L.refl _)
  have e2 := P.iso (hom a a) (zeta F K) _ (zeta F K) hi (L.refl _)
  rw [P.addL _ _ _ (D.ofCusp _ (isCuspidalFamily_triv k)) hd hz, zOne k A] at e2
  rw [(k.pr K).crit _ hA, homPoleOrder_baseChange_self k A a hA ha (T.1 a _ ha ⟨hz, hzt⟩), e, e2]
  omega

theorem rank_zero_family : Rank (0 : Fam F) 0 := Eventually.of_forall fun _ => by simp

theorem sumRank (D : DecompositionFacts F) (L : SatakeFamilyIdentities₂ F) (x : Fam F) (hx : Aut x) (hr : Rank x 3) (hn : ¬ IsCuspidalFamily x) :
    ∃ c, IsUnitaryHeckeCharacter₂ c ∧ IsCuspidalConstituent (sing c) x := by
  obtain ⟨l, hl, hxl⟩ := D.list x hx
  have fin : ∀ d, d ∈ l → Rank d 1 → ∃ c, IsUnitaryHeckeCharacter₂ c ∧ IsCuspidalConstituent (sing c) x := by
    intro d hd h1
    obtain ⟨c, hc, hi⟩ := D.rank1 d (D.ofCusp _ (hl d hd)) h1
    obtain ⟨_, r, hr', hxr⟩ := occurs_of_mem_list D hl hd hxl
    exact ⟨c, hc, hc, r, hr', L.trans _ _ _ hxr (L.addI _ _ _ _ hi (L.refl _))⟩
  match l, hl, hxl, fin with
  | [], _, hxl, _ =>
    have h0 : Rank x 0 := L.rankI _ _ _ (L.symm _ _ hxl) (by simpa using rank_zero_family)
    have := D.rankU x _ _ hr h0
    omega
  | [d], hl, hxl, _ =>
    exact absurd (D.isoC _ _ (L.symm _ _ (by simpa using hxl)) (hl d (by simp))) hn
  | d :: e :: t, hl, hxl, fin =>
    obtain ⟨n, hn0, hdn⟩ := D.rankC d (hl d (by simp))
    obtain ⟨m, hm0, hem⟩ := D.rankC e (hl e (by simp))
    obtain ⟨p, hp⟩ := D.rankA _ (sumAut D t fun u hu => hl u (by simp [hu]))
    have hs : Rank (d + (e + t.sum)) (n + (m + p)) := L.rankAdd _ _ _ _ hdn (L.rankAdd _ _ _ _ hem hp)
    have h3 := D.rankU x _ _ hr (L.rankI _ _ _ (L.symm _ _ (by simpa using hxl)) hs)
    have : n = 1 ∨ m = 1 := by omega
    rcases this with rfl | rfl
    · exact fin d (by simp) hdn
    · exact fin e (by simp) hem

theorem adRank (D : DecompositionFacts F) (L : SatakeFamilyIdentities₂ F) (a : Fam F) (ha : Aut a) (hr : Rank a 2) (hd : Aut (ad a)) : Rank (ad a) 3 := by
  have hz : ∀ᶠ v in cofinite, 0 ∉ a v := (D.nz a ha).mono fun _ h => h.1
  have hi := (L.adE a 2 hr (by norm_num) hz).1
  obtain ⟨n, hn⟩ := D.rankA _ hd
  have h4 : Rank (hom a a) (2 * 2) := by rw [L.homE]; exact L.rank_tensorSatake _ _ _ _ hr (L.rankDual _ _ hr)
  have h1 : Rank (triv : Fam F) 1 := Eventually.of_forall fun _ => by simp [triv]
  have := D.rankU _ _ _ (L.rankI _ _ _ hi h4) (L.rankAdd _ _ _ _ h1 hn)
  have e : n = 3 := by omega
  exact e ▸ hn

theorem dihedral_of_selfTwist (k : CuspidalityInputs) (f : Form F) (a : Fam F) (hp : Par f a) (c : Pl F → ℂ) (hc : IsNontrivialHeckeCharacter c) (hi : Iso (tw c a) a) :
    Dihedral f := by
  have D := k.dec F
  have L := k.l0 F
  obtain ⟨η, hη⟩ := hc.1
  refine ⟨η, D.rankU (sing c) _ _ (D.rankP η _ hη) (L.rankS c), fun h => hc.2 ?_, ?_⟩
  · refine (h.and hη).mono fun v hv => ?_
    have := (k.ops F).2.1 η v _ _ hv.1 hv.2
    exact (Multiset.singleton_inj.1 this).symm
  · exact (hp.and (hη.and hi)).mono fun v hv => ⟨a v, c v, hv.1, hv.2.1, hv.2.2⟩

theorem noChr (k : CuspidalityInputs) (f : Form F) (a : Fam F) (hp : Par f a) (hd : Aut (ad a))
    (hi : Iso (hom a a) (triv + ad a)) (h0 : homPoleOrder (triv : Fam F) (ad a) = 0) (hnd : ¬ Dihedral f)
    (c : Pl F → ℂ) (hc : IsUnitaryHeckeCharacter₂ c) (ho : IsCuspidalConstituent (sing c) (ad a)) : False := by
  have D := k.dec F
  have P := k.pr F
  have L := k.l0 F
  have hac : IsCuspidalFamily a := ⟨f, hp⟩
  have hcs : IsCuspidalFamily (sing c) := hc
  have hpos := (P.occ _ _ hcs hd).1 ho
  have hnt : IsNontrivialHeckeCharacter c := by
    refine ⟨hc, fun h => ?_⟩
    have e : Iso (sing c) triv := h.mono fun v hv => by simp [sing, triv, hv]
    rw [P.iso _ _ triv _ e (L.refl _)] at hpos
    omega
  have e1 := P.iso (sing c) _ (sing c) _ (L.refl _) hi
  rw [P.addR _ _ _ (D.ofCusp _ hcs) (D.ofCusp _ (isCuspidalFamily_triv k)) hd] at e1
  have e2 : hom (tw c a) a = hom (sing c) (hom a a) := by
    rw [L.homE, L.twE, L.assoc, L.homE (sing c), L.homE a a, L.dualT, L.dualD, L.comm (dual a) a]
  have e3 : homPoleOrder (tw c a) a = homPoleOrder (sing c) (hom a a) := P.congr _ _ _ _ (by rw [e2]; exact L.refl _)
  have hct : IsCuspidalFamily (tw c a) := ((k.ops F).2.2 a hac).2.2.1 c hc
  rw [P.cusp _ _ hct hac] at e3
  by_cases h : Iso (tw c a) a
  · exact hnd (dihedral_of_selfTwist k f a hp c hnt h)
  · rw [if_neg h] at e3
    omega

theorem bddOf (k : CuspidalityInputs) (L1 : BaseChangeSatakeIdentities F K) (f : Form F) (a : Fam F) (hp : Par f a) (hr : Rank a 2)
    (h : ∃ r, Iso (zeta F K) (ad a + r)) : Bounded f := by
  obtain ⟨r, hz⟩ := h
  have hnz := (k.dec F).nz a ((k.dec F).ofCusp a ⟨f, hp⟩)
  refine ⟨(Module.finrank F K).factorial, Nat.factorial_pos _, ?_⟩
  refine (hp.and (hr.and (hnz.and hz))).mono fun v hv => ?_
  obtain ⟨hs, hc, hn, he⟩ := hv
  obtain ⟨x, y, hxy⟩ := Multiset.card_eq_two.1 hc
  refine ⟨x, y, hxy ▸ hs, ?_⟩
  have hy : y ≠ 0 := fun h0 => hn.1 (by simp [hxy, h0])
  by_cases hne : x = y
  · rw [hne]
  have h1 : x / y ≠ 1 := fun h => hne ((div_eq_one_iff_eq hy).1 h)
  have h2 : x / y ∈ hom a a v := by simp [hom, pairs, hxy]
  have h3 : x / y ∈ ad a v := (Multiset.mem_erase_of_ne h1).2 h2
  have h4 : x / y ∈ zeta F K v := by
    rw [he]; exact Multiset.mem_add.2 (Or.inl h3)
  have h5 := L1.zetaR v _ h4
  rw [div_pow] at h5
  exact (div_eq_one_iff_eq (pow_ne_zero _ hy)).1 h5
end
end TransferCuspidality.BaseChangeAndInduction₂
namespace TransferCuspidality
open BaseChangeAndInduction₂
theorem baseChange_and_automorphic_induction : CuspidalityInputs → AdjunctionInExtensions → AdmissibleTransfers → BaseChangeInductionCriteria := by
  intro k hA hT F K _ _ _ _ _ hG
  have A := hA F K
  have D := k.dec F
  have DK := k.dec K
  have P := k.pr F
  have L := k.l0 F
  have L1 := k.l1 F K
  have hT1 := hT.1 F hG.1
  obtain ⟨h1, h6⟩ := hT.2 F K hG
  have T := k.tena F hT1
  refine ⟨zAut k A h1, ?_, ?_⟩
  · intro f a hp
    have hc : IsCuspidalFamily a := ⟨f, hp⟩
    have ha := D.ofCusp a hc
    have hB : Aut (bc K a) := A.bc h6 a ha
    have hr : Rank a f.n := D.rankP f a hp
    refine ⟨hB, ⟨?_, ?_⟩, cuspidal_baseChange_iff_constituents_zeta k A hT1 h1 a hc hB, ?_, ?_⟩
    · rintro ⟨g, -, hg, -⟩
      exact ⟨g, (L1.up _ hp).mono fun w hw => hg w _ hw⟩
    · intro hcb
      obtain ⟨S, hS, -, hs, hi⟩ := h6 f
      obtain ⟨g, hg, hs', hi'⟩ := k.exa K S (bc K a) ((L1.up _ hp).mono fun w hw => hs w _ hw) hcb
      exact ⟨g, hg.trans hS, fun w b h => hs' _ _ (hs w b h), fun τ l h => hi' τ l (hi τ l h)⟩
    · intro htm
      obtain ⟨hd, -, hcr⟩ := cuspidal_baseChange_iff_homPoleOrder_ad_zeta k A hT1 h1 a hc hB (T.2.2.2.1 f a hp htm)
      exact hcr.trans (P.disj _ _ hd (zAut k A h1)).symm
    · intro h2 hnd hnb
      by_contra hnc
      rw [h2] at hr
      have hta : IsTemperedFamily₂ a := T.2.2.2.1 f a hp (Or.inr (by omega))
      have ta : IsTemperedAutomorphic a := ⟨ha, hta⟩
      have hh := (T.2.1 a a ta ta).2.1
      obtain ⟨hd, h0, hcr⟩ := cuspidal_baseChange_iff_homPoleOrder_ad_zeta k A hT1 h1 a hc hB hta
      obtain ⟨hd', hi, -⟩ := P.adj a hc hh
      have hpos : 0 < homPoleOrder (ad a) (zeta F K) := Nat.pos_of_ne_zero fun h => hnc (hcr.2 h)
      obtain ⟨d, hda, hdz⟩ := P.common _ _ hd (zAut k A h1) hpos
      have hcad : IsCuspidalFamily (ad a) := by
        by_contra hn
        obtain ⟨c, hc', ho⟩ := sumRank D L (ad a) hd (adRank D L a ha hr hd) hn
        exact noChr k f a hp hd hi h0 hnd c hc' ho
      have hdi := P.iso_of_cuspidalConstituent d _ hda hcad
      obtain ⟨-, r, -, hzr⟩ := hdz
      exact hnb (bddOf k L1 f a hp hr ⟨r, L.trans _ _ _ hzr (L.addI _ _ _ _ hdi (L.refl _))⟩)
  · intro g b hp
    have hc : IsCuspidalFamily b := ⟨g, hp⟩
    refine ⟨A.ai h1 b (DK.ofCusp b hc), ?_, ?_⟩
    · rintro ⟨f, -, hf, -⟩
      refine ⟨f, ?_⟩
      exact ((L1.down _ hp).and L1.unr).mono fun v hv => hf v b fun w hw => ⟨hv.2 w hw, hv.1 w hw⟩
    · intro hca
      obtain ⟨S, hS, -, hs, hi⟩ := h1 g
      obtain ⟨f, hf, hs', hi'⟩ := k.exa F S (automorphicInductionSatake F b)
        (((L1.down _ hp).and L1.unr).mono fun v hv => hs v b fun w hw => ⟨hv.2 w hw, hv.1 w hw⟩) hca
      exact ⟨f, hf.trans hS, fun v b' h => hs' _ _ (hs v b' h), fun τ l h => hi' τ _ (hi τ l h)⟩
end TransferCuspidality
