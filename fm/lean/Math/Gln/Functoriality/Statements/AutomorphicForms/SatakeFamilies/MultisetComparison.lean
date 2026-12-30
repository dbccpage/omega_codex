import Gln.Functoriality.Statements.Statements.Cuspidality.MultisetFamilies
import Gln.Functoriality.Statements.Statements.Cuspidality.FamilyStatements
section
open NumberField IsDedekindDomain Filter RamanujanSelberg CyclicBaseChange
open scoped Classical Pointwise
noncomputable section
namespace TransferCuspidality
namespace MultisetFamilyDictionary
section
variable {F : Type} [Field F] [NumberField F]

theorem isCuspidalOfRank_iff (k : CuspidalityInputs) {n : ℕ} {A : Fam F} : SatakeCuspidality.IsCuspidalOfRank n A ↔ IsCuspidalFamily A ∧ Rank A n := by
  constructor
  · rintro ⟨f, hn, hf⟩
    exact ⟨⟨f, hf⟩, hn ▸ (k.dec F).rankP f A hf⟩
  · rintro ⟨⟨f, hf⟩, hr⟩
    exact ⟨f, (k.dec F).rankU A _ _ ((k.dec F).rankP f A hf) hr, hf⟩

theorem tens {A B C : Fam F} : SatakeCuspidality.Tens A B C ↔ Iso C (tensorSatake A B) := Iff.rfl

theorem chrOf (k : CuspidalityInputs) {η : Fam F} (h : SatakeCuspidality.IsCuspidalOfRank 1 η) : ∃ c, IsUnitaryHeckeCharacter₂ c ∧ Iso η (sing c) := by
  obtain ⟨hc, hr⟩ := (isCuspidalOfRank_iff k).1 h
  obtain ⟨c, h1, h2⟩ := (k.dec F).rank1 η ((k.dec F).ofCusp η hc) hr
  exact ⟨c, h1, h2⟩

theorem isCuspidalOfRank_one_sing (k : CuspidalityInputs) {c : Pl F → ℂ} (h : IsUnitaryHeckeCharacter₂ c) : SatakeCuspidality.IsCuspidalOfRank 1 (sing c) :=
  (isCuspidalOfRank_iff k).2 ⟨h, (k.l0 F).rankS c⟩

theorem tensor_sing_eq_twist (k : CuspidalityInputs) (c : Pl F → ℂ) (A : Fam F) : tensorSatake A (sing c) = tw c A := by
  rw [(k.l0 F).comm, (k.l0 F).twE]

theorem iso_twist_of_iso_tensor (k : CuspidalityInputs) {A η B : Fam F} {c : Pl F → ℂ} (h : Iso η (sing c)) (hB : Iso B (tensorSatake A η)) :
    Iso B (tw c A) := by
  have l0 := k.l0 F
  rw [← tensor_sing_eq_twist k]
  exact l0.trans _ _ _ hB (l0.tensorIso₂ _ _ _ _ (l0.refl A) h)

theorem selfTw (k : CuspidalityInputs) {A : Fam F} : SatakeCuspidality.SelfTw A ↔ SelfTw A := by
  have l0 := k.l0 F
  constructor
  · rintro ⟨η, h1, h2, h3⟩
    obtain ⟨c, hc, hi⟩ := chrOf k h1
    refine ⟨c, ⟨hc, fun ht => h2 ?_⟩, l0.symm _ _ (iso_twist_of_iso_tensor k hi ((tens).1 h3))⟩
    filter_upwards [hi, ht] with v h4 h5
    rw [h4]
    simp [sing, h5]
  · rintro ⟨c, ⟨hc, hn⟩, h⟩
    refine ⟨sing c, isCuspidalOfRank_one_sing k hc, fun ht => hn ?_, ?_⟩
    · filter_upwards [ht] with v hv
      simpa [sing] using hv
    · apply (tens).2
      rw [tensor_sing_eq_twist k]
      exact l0.symm _ _ h

theorem selfIso (k : CuspidalityInputs) {a b : Fam F} (h : Iso a b) (ha : SelfTw a) : SelfTw b := by
  have l0 := k.l0 F
  obtain ⟨c, hc, hi⟩ := ha
  exact ⟨c, hc, l0.trans _ _ _ (l0.twI _ _ _ (l0.symm _ _ h)) (l0.trans _ _ _ hi h)⟩

theorem twComm (c d : Pl F → ℂ) (a : Fam F) : tw c (tw d a) = tw d (tw c a) := by
  funext v
  simp only [tw, Multiset.map_map, Function.comp_def]
  congr 1
  funext z
  ring

theorem selfTwist (k : CuspidalityInputs) (d : Pl F → ℂ) {a : Fam F} (ha : SelfTw a) : SelfTw (tw d a) := by
  have l0 := k.l0 F
  obtain ⟨c, hc, hi⟩ := ha
  exact ⟨c, hc, by rw [twComm]; exact l0.twI _ _ _ hi⟩

theorem twist (k : CuspidalityInputs) {A B : Fam F} : SatakeCuspidality.Twist A B ↔ ∃ c, IsUnitaryHeckeCharacter₂ c ∧ Iso B (tw c A) := by
  have l0 := k.l0 F
  constructor
  · rintro ⟨η, h1, h2⟩
    obtain ⟨c, hc, hi⟩ := chrOf k h1
    exact ⟨c, hc, iso_twist_of_iso_tensor k hi ((tens).1 h2)⟩
  · rintro ⟨c, hc, h⟩
    refine ⟨sing c, isCuspidalOfRank_one_sing k hc, (tens).2 ?_⟩
    rw [tensor_sing_eq_twist k]
    exact h

theorem tensCusp (k : CuspidalityInputs) {A B : Fam F} : SatakeCuspidality.TensCusp A B ↔ IsCuspidalFamily (tensorSatake A B) := by
  constructor
  · rintro ⟨C, h, hc⟩
    exact (k.dec F).isoC _ _ ((tens).1 h) hc
  · intro h
    exact ⟨tensorSatake A B, (tens).2 ((k.l0 F).refl _), h⟩

theorem adj (k : CuspidalityInputs) {A D : Fam F} (hA : IsCuspidalFamily A) : SatakeCuspidality.Adj A D ↔ Iso D (ad A) := by
  have e : ∀ v, (A v).bind (fun z => (A v).map (z * ·⁻¹)) = hom A A v := by
    intro v
    simp only [hom, pairs, div_eq_mul_inv]
  constructor
  · intro h
    unfold SatakeCuspidality.Adj at h
    unfold Iso
    filter_upwards [h] with v hv
    rw [e] at hv
    simp only [ad]
    rw [← hv, Multiset.erase_cons_head]
  · intro h
    obtain ⟨n, hn, hr⟩ := (k.dec F).rankC A hA
    have hz : ∀ᶠ v in cofinite, 0 ∉ A v := by
      filter_upwards [(k.dec F).nz A ((k.dec F).ofCusp A hA)] with v hv
      exact hv.1
    have h2 := ((k.l0 F).adE A n hr hn hz).1
    unfold SatakeCuspidality.Adj
    filter_upwards [h, h2] with v h3 h4
    rw [e, h4, h3]
    rfl

theorem members (k : CuspidalityInputs) (S : RealIsobaricSum F) (hU : S.Unitary) {C : Fam F} (h : ∀ᶠ v in cofinite, S.HasIsobaricSatakeParameters v (C v)) :
    ∃ bb : Fin S.r → Fam F, (∀ i, Par (S.f i) (bb i)) ∧ Iso C (∑ i, bb i) := by
  refine ⟨fun i v => if hv : S.HasIsobaricSatakeParameters v (C v) then hv.choose i else 0, fun i => ?_, ?_⟩
  · unfold Par
    filter_upwards [h] with v hv
    simp only [dif_pos hv]
    exact hv.choose_spec.1 i
  · unfold Iso
    filter_upwards [h] with v hv
    rw [Finset.sum_apply]
    simp only [dif_pos hv]
    refine hv.choose_spec.2.trans (Finset.sum_congr rfl fun i _ => ?_)
    simp [hU i]

theorem autSum (k : CuspidalityInputs) {ι : Type} (s : Finset ι) (bb : ι → Fam F) (h : ∀ i, IsCuspidalFamily (bb i)) :
    Aut (∑ i ∈ s, bb i) := by
  induction s using Finset.induction_on with
  | empty => simpa using (k.dec F).zero
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (k.dec F).add _ _ ((k.dec F).ofCusp _ (h a)) ih

theorem exIso (k : CuspidalityInputs) {ι : Type} (s : Finset ι) (bb : ι → Fam F) (h : ∀ i, IsCuspidalFamily (bb i)) {B : Fam F}
    (hB : IsCuspidalFamily B) (hp : 0 < homPoleOrder B (∑ i ∈ s, bb i)) : ∃ i, Iso B (bb i) := by
  have pr := k.pr F
  induction s using Finset.induction_on with
  | empty => simp [pr.zeroR] at hp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, pr.addR _ _ _ ((k.dec F).ofCusp _ hB) ((k.dec F).ofCusp _ (h a)) (autSum k s bb h)] at hp
    by_cases e : Iso B (bb a)
    · exact ⟨a, e⟩
    · rw [pr.cusp _ _ hB (h a), if_neg e, zero_add] at hp
      exact ih hp

theorem occurs_of_iso_of_iso (k : CuspidalityInputs) {d d' b b' : Fam F} (hd : Iso d d') (hb : Iso b b') (h : IsCuspidalConstituent d b) : IsCuspidalConstituent d' b' := by
  have l0 := k.l0 F
  obtain ⟨hc, r, hr, hi⟩ := h
  exact ⟨(k.dec F).isoC _ _ hd hc, r, hr,
    l0.trans _ _ _ (l0.symm _ _ hb) (l0.trans _ _ _ hi (l0.addI _ _ _ _ hd (l0.refl r)))⟩

theorem const (k : CuspidalityInputs) (js : JacquetShalikaClassification) {C B : Fam F} (hC : Aut C) : SatakeCuspidality.Const C B ↔ IsCuspidalConstituent B C := by
  have l0 := k.l0 F
  constructor
  · rintro ⟨S, hS, i, b, hb, hB⟩
    obtain ⟨S', hU', hS'⟩ := hC
    obtain ⟨e, he⟩ := (js F).1 S S' C (hS.and hS')
    have hU : S.Unitary := fun i => (he i).1.trans (hU' _)
    obtain ⟨bb, hp, hI⟩ := members k S hU hS
    have hc : ∀ j, IsCuspidalFamily (bb j) := fun j => ⟨_, hp j⟩
    have hi : Iso (bb i) B := by
      unfold Iso
      filter_upwards [hB, hb, hp i] with v h1 h2 h3
      rw [h1, (k.ops F).2.1 (S.f i) v _ _ h2 h3]
      simp [hU i]
    refine occurs_of_iso_of_iso k hi (l0.symm _ _ hI) ⟨hc i, ∑ j ∈ Finset.univ.erase i, bb j, autSum k _ bb hc, ?_⟩
    rw [Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    exact l0.refl _
  · intro h
    have hp0 := ((k.pr F).occ B C h.1 hC).1 h
    obtain ⟨S', hU', hS'⟩ := hC
    obtain ⟨bb, hp, hI⟩ := members k S' hU' hS'
    have hc : ∀ j, IsCuspidalFamily (bb j) := fun j => ⟨_, hp j⟩
    rw [(k.pr F).iso _ _ _ _ (l0.refl B) hI] at hp0
    obtain ⟨j, hj⟩ := exIso k _ bb hc h.1 hp0
    refine ⟨S', hS', j, bb j, hp j, ?_⟩
    filter_upwards [hj] with v hv
    rw [hv]
    simp [hU' j]

end
end MultisetFamilyDictionary
end TransferCuspidality
end
end
section
open NumberField IsDedekindDomain Filter RamanujanSelberg CyclicBaseChange
open scoped Classical Pointwise
noncomputable section
namespace TransferCuspidality
namespace MultisetFamilySymPowers
open MultisetFamilyDictionary
section
variable {F : Type} [Field F] [NumberField F]

theorem setup (k : CuspidalityInputs) {A : Fam F} (hA : SatakeCuspidality.IsCuspidalOfRank 2 A) :
    ∃ (f : Form F) (α β : Pl F → ℂ), Iso A (two α β) ∧ Par f (two α β) := by
  obtain ⟨⟨f, hf⟩, hr⟩ := (isCuspidalOfRank_iff k).1 hA
  obtain ⟨α, β, h⟩ := (k.l3 F).two A hr
  refine ⟨f, α, β, h, ?_⟩
  unfold Par
  filter_upwards [hf, h] with v h1 h2
  rwa [← h2]

theorem sy (k : CuspidalityInputs) {A C : Fam F} {α β : Pl F → ℂ} (hI : Iso A (two α β)) (j : ℕ) :
    SatakeCuspidality.IsSymmetricPowerFamily₂ j A C ↔ Iso C (sym α β j) := by
  constructor
  · intro h
    unfold Iso
    filter_upwards [hI, h] with v h1 h2
    obtain ⟨x, y, e, e'⟩ := h2
    rw [e']
    exact (k.l3 F).swap x y (α v) (β v) j (e.symm.trans h1)
  · intro h
    unfold SatakeCuspidality.IsSymmetricPowerFamily₂
    filter_upwards [hI, h] with v h1 h2
    exact ⟨α v, β v, h1, h2⟩

theorem dih (k : CuspidalityInputs) {A : Fam F} {α β : Pl F → ℂ} (hI : Iso A (two α β)) : SatakeCuspidality.IsDihedral₃ A ↔ IsDihedral₂ α β :=
  (selfTw k).trans ⟨selfIso k hI, selfIso k ((k.l0 F).symm _ _ hI)⟩

theorem exSelf (k : CuspidalityInputs) {A : Fam F} {α β : Pl F → ℂ} (hI : Iso A (two α β)) (j : ℕ) :
    (∃ C, SatakeCuspidality.IsSymmetricPowerFamily₂ j A C ∧ SatakeCuspidality.SelfTw C) ↔ SelfTw (sym α β j) := by
  constructor
  · rintro ⟨C, h, h'⟩
    exact selfIso k ((sy k hI j).1 h) ((selfTw k).1 h')
  · intro h
    exact ⟨_, (sy k hI j).2 ((k.l0 F).refl _), (selfTw k).2 h⟩

theorem nz (k : CuspidalityInputs) {α β : Pl F → ℂ} (hc : IsCuspidalFamily (two α β)) : ∀ᶠ v in cofinite, 0 ∉ two α β v := by
  filter_upwards [(k.dec F).nz _ ((k.dec F).ofCusp _ hc)] with v hv
  exact hv.1

theorem twInv (k : CuspidalityInputs) {w : Pl F → ℂ} (hw : ∀ᶠ v in cofinite, w v ≠ 0) (X : Fam F) : Iso (tw w (tw w⁻¹ X)) X := by
  unfold Iso
  filter_upwards [hw] with v hv
  simp only [tw, Multiset.map_map, Function.comp_def, Pi.inv_apply]
  have : (fun z => w v * ((w v)⁻¹ * z)) = id := by
    funext z
    field_simp
    rfl
  rw [this, Multiset.map_id]

theorem adSelf (k : CuspidalityInputs) {α β : Pl F → ℂ} (hc : IsCuspidalFamily (two α β)) :
    SelfTw (sym α β 2) ↔ SelfTw (ad (two α β)) := by
  have l0 := k.l0 F
  have H0 := nz k hc
  have ha := ((k.l3 F).adj α β H0).1
  constructor
  · intro h
    exact selfIso k (l0.symm _ _ ha) (selfTwist k _ h)
  · intro h
    have hw : ∀ᶠ v in cofinite, (α * β) v ≠ 0 := by
      filter_upwards [H0] with v hv
      simp only [two, Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton, not_or] at hv
      exact mul_ne_zero (Ne.symm hv.1) (Ne.symm hv.2)
    exact selfIso k (twInv k hw _) (selfTwist k (α * β) (selfIso k ha h))

theorem isTetrahedral_iff_of_iso (k : CuspidalityInputs) {A : Fam F} {α β : Pl F → ℂ} (hI : Iso A (two α β)) (hc : IsCuspidalFamily (two α β)) :
    SatakeCuspidality.Tet A ↔ IsTetrahedral α β := by
  unfold SatakeCuspidality.Tet IsTetrahedral
  rw [dih k hI, exSelf k hI, adSelf k hc]

theorem isOctahedral_iff_of_iso (k : CuspidalityInputs) {A : Fam F} {α β : Pl F → ℂ} (hI : Iso A (two α β)) (hc : IsCuspidalFamily (two α β)) :
    SatakeCuspidality.Oct A ↔ IsOctahedral α β := by
  unfold SatakeCuspidality.Oct IsOctahedral
  rw [dih k hI, isTetrahedral_iff_of_iso k hI hc, exSelf k hI]

theorem icoEx (k : CuspidalityInputs) {A : Fam F} {α β : Pl F → ℂ} (hI : Iso A (two α β)) :
    (∃ A' C D T, SatakeCuspidality.IsCuspidalOfRank 2 A' ∧ SatakeCuspidality.IsSymmetricPowerFamily₂ 5 A C ∧ SatakeCuspidality.Adj A' D ∧ SatakeCuspidality.Tens D A T ∧
      SatakeCuspidality.Tens T (fun v => {(A v).prod ^ 2}) C) ↔
    ∃ b, IsCuspidalFamily b ∧ (∀ v, (b v).card = 2) ∧ Iso (sym α β 5) (tw ((α * β) ^ 2) (tensorSatake (ad b) (two α β))) := by
  have l0 := k.l0 F
  have hE : Iso (fun v => ({(A v).prod ^ 2} : Multiset ℂ)) (sing ((α * β) ^ 2)) := by
    unfold Iso
    filter_upwards [hI] with v hv
    simp [hv, two, sing]
  constructor
  · rintro ⟨A', C, D, T, h1, h2, h3, h4, h5⟩
    obtain ⟨hc, hr⟩ := (isCuspidalOfRank_iff k).1 h1
    have hb : Iso A' fun v => if (A' v).card = 2 then A' v else {1, 1} := by
      unfold Iso
      filter_upwards [hr] with v hv
      rw [if_pos hv]
    refine ⟨_, (k.dec F).isoC _ _ hb hc, fun v => ?_, ?_⟩
    · by_cases h : (A' v).card = 2
      · beta_reduce
        rw [if_pos h]
        exact h
      · simp [if_neg h]
    · have e1 := (sy k hI 5).1 h2
      have e2 := iso_twist_of_iso_tensor k hE ((tens).1 h5)
      have e3 := (adj k hc).1 h3
      have e4 : Iso T (tensorSatake (ad _) (two α β)) :=
        l0.trans _ _ _ ((tens).1 h4) (l0.tensorIso₂ _ _ _ _ (l0.trans _ _ _ e3 (l0.adI _ _ hb)) hI)
      exact l0.trans _ _ _ (l0.symm _ _ e1) (l0.trans _ _ _ e2 (l0.twI _ _ _ e4))
  · rintro ⟨b, hb, hr, h⟩
    refine ⟨b, sym α β 5, ad b, tensorSatake (ad b) A, (isCuspidalOfRank_iff k).2 ⟨hb, Eventually.of_forall hr⟩,
      (sy k hI 5).2 (l0.refl _), (adj k hb).2 (l0.refl _), (tens).2 (l0.refl _), (tens).2 ?_⟩
    have e : tensorSatake (tensorSatake (ad b) A) (sing ((α * β) ^ 2)) = tw ((α * β) ^ 2) (tensorSatake (ad b) A) := tensor_sing_eq_twist k _ _
    refine l0.trans _ _ _ h (l0.trans _ _ _ ?_ (l0.tensorIso₂ _ _ _ _ (l0.refl _) (l0.symm _ _ hE)))
    rw [e]
    exact l0.twI _ _ _ (l0.tensorIso₂ _ _ _ _ (l0.refl _) (l0.symm _ _ hI))

theorem ico (k : CuspidalityInputs) {A : Fam F} {α β : Pl F → ℂ} (hI : Iso A (two α β)) (hc : IsCuspidalFamily (two α β)) :
    SatakeCuspidality.Ico A ↔ IsQuasiIcosahedral α β := by
  unfold SatakeCuspidality.Ico IsQuasiIcosahedral
  rw [dih k hI, isTetrahedral_iff_of_iso k hI hc, isOctahedral_iff_of_iso k hI hc, icoEx k hI]

theorem syCusp (k : CuspidalityInputs) {A : Fam F} {α β : Pl F → ℂ} (hI : Iso A (two α β)) (j : ℕ) :
    SatakeCuspidality.IsSymPowerCuspidal j A ↔ IsCuspidalFamily (sym α β j) := by
  constructor
  · rintro ⟨C, h, hc⟩
    exact (k.dec F).isoC _ _ ((sy k hI j).1 h) hc
  · intro h
    exact ⟨_, (sy k hI j).2 ((k.l0 F).refl _), h⟩

theorem hasChr (k : CuspidalityInputs) (js : JacquetShalikaClassification) (tr : TransfersOverField F) {A : Fam F} {α β : Pl F → ℂ} (hI : Iso A (two α β))
    (hc : IsCuspidalFamily (two α β)) (j : ℕ) :
    (∃ C B, SatakeCuspidality.IsSymmetricPowerFamily₂ j A C ∧ SatakeCuspidality.Const C B ∧ ∀ᶠ v in cofinite, (B v).card = 1) ↔ HasChr α β j := by
  have l0 := k.l0 F
  have hS : Aut (sym α β j) := ((k.tena F tr).2.2.2.2.2 α β j hc).1
  constructor
  · rintro ⟨C, B, h1, h2, h3⟩
    have e := (sy k hI j).1 h1
    have hC : Aut C := (k.dec F).isoA _ _ (l0.symm _ _ e) hS
    have ho := (const k js hC).1 h2
    obtain ⟨c, -, hi⟩ := (k.dec F).rank1 B ((k.dec F).ofCusp _ ho.1) h3
    exact ⟨c, occurs_of_iso_of_iso k hi e ho⟩
  · rintro ⟨c, h⟩
    exact ⟨_, _, (sy k hI j).2 (l0.refl _), (const k js hS).2 h, Eventually.of_forall fun v => by simp⟩

theorem t2 (k : CuspidalityInputs) (js : JacquetShalikaClassification) (tr : TransfersOverField F) (sc : SymCrit) (hF : SolubleTowers.Admissible F) : SatakeCuspidality.T2 F := by
  intro A hA
  obtain ⟨f, α, β, hI, hp⟩ := setup k hA
  have hc : IsCuspidalFamily (two α β) := ⟨f, hp⟩
  obtain ⟨h1, h2, h3, -, -⟩ := sc F hF f α β hp
  have c := fun j => (h1 j).2.1
  simp only [syCusp k hI]
  rw [dih k hI, isTetrahedral_iff_of_iso k hI hc, isOctahedral_iff_of_iso k hI hc, ico k hI hc]
  refine ⟨fun hd j => ?_, fun ht j => ?_, fun ho j => ?_, fun hi j => ?_, fun n1 n2 n3 n4 j => ?_, h2, ?_⟩
  · rw [c j]
    exact ⟨fun h => h.1 hd, fun h => ⟨fun _ => h, fun x => absurd hd x.1, fun x => absurd hd x.1,
      fun x => absurd hd x.1⟩⟩
  · rw [c j]
    exact ⟨fun h => h.2.1 ht, fun h => ⟨fun x => absurd x ht.1, fun _ => h, fun x => absurd ht x.2.1,
      fun x => absurd ht x.2.1⟩⟩
  · rw [c j]
    exact ⟨fun h => h.2.2.1 ho, fun h => ⟨fun x => absurd x ho.1, fun x => absurd x ho.2.1, fun _ => h,
      fun x => absurd ho x.2.2.1⟩⟩
  · rw [c j]
    exact ⟨fun h => h.2.2.2 hi, fun h => ⟨fun x => absurd x hi.1, fun x => absurd x hi.2.1,
      fun x => absurd x hi.2.2.1, fun _ => h⟩⟩
  · rw [c j]
    exact ⟨fun x => absurd x n1, fun x => absurd x n2, fun x => absurd x n3, fun x => absurd x n4⟩
  · rw [← h2, h3]
    constructor
    · rintro h ⟨j, C, B, hj, hj', hs, hcn, hb⟩
      exact h j hj hj' ((hasChr k js tr hI hc j).1 ⟨C, B, hs, hcn, hb⟩)
    · intro h j hj hj' hh
      obtain ⟨C, B, hs, hcn, hb⟩ := (hasChr k js tr hI hc j).2 hh
      exact h ⟨j, C, B, hj, hj', hs, hcn, hb⟩

end
end MultisetFamilySymPowers
end TransferCuspidality
end
end
section
open NumberField IsDedekindDomain Filter RamanujanSelberg CyclicBaseChange
open scoped Classical Pointwise
noncomputable section
namespace TransferCuspidality
namespace MultisetFamilyTransfers
open MultisetFamilyDictionary
section
variable {F : Type} [Field F] [NumberField F]

theorem t3 (k : CuspidalityInputs) (js : JacquetShalikaClassification) (tc : TemperedTensorCuspCriterion) (tn : RamakrishnanWangTensorCuspCriterion) (hF : SolubleTowers.Admissible F)
    (hm : ∀ A A' C : Pl F → Multiset ℂ, SatakeCuspidality.Cusp A → SatakeCuspidality.Cusp A' → SatakeCuspidality.Tens A A' C →
      ∀ᶠ S : Finset (Pl F) in atTop, ∃ σ L, SatakeCuspidality.IsRankinSelbergLFunction σ S C C L ∧
        (SatakeCuspidality.Cusp C ↔ SatakeCuspidality.Pole L 1 ∧ ∀ x : ℝ, 1 < x → 0 ≤ meromorphicOrderAt L x)) : SatakeCuspidality.T3 F := by
  have l0 := k.l0 F
  refine ⟨fun A hA hn => ?_, hm, ?_⟩
  · obtain ⟨f, hfn, hf⟩ := hA
    have cA : IsCuspidalFamily A := ⟨f, hf⟩
    have hn' : ¬ SelfTw A := fun h => hn ((selfTw k).2 h)
    have H := fun (f' : Form F) (a' : Fam F) (hf' : Par f' a') => tn F hF f f' A a' hf hf' hfn hn'
    refine ⟨fun A' hA' => ?_, fun A' hA' => ?_⟩
    · obtain ⟨f', hn2, hf'⟩ := hA'
      rw [tensCusp k, ((H f' A' hf').1 hn2).1, twist k]
    · obtain ⟨f', hn3, hf'⟩ := hA'
      rw [tensCusp k, (H f' A' hf').2 hn3]
      apply not_congr
      constructor
      · rintro ⟨c, hc, h⟩
        exact ⟨ad A, (adj k cA).2 (l0.refl _), (twist k).2 ⟨c, hc, h⟩⟩
      · rintro ⟨D, h1, h2⟩
        obtain ⟨c, hc, h⟩ := (twist k).1 h2
        exact ⟨c, hc, l0.trans _ _ _ h (l0.twI _ _ _ ((adj k cA).1 h1))⟩
  · intro n n' A A' hA hA' h6 h6'
    obtain ⟨f, hfn, hf⟩ := hA
    obtain ⟨f', hfn', hf'⟩ := hA'
    have cA : IsCuspidalFamily A := ⟨f, hf⟩
    have cA' : IsCuspidalFamily A' := ⟨f', hf'⟩
    have H1 := tc F hF f f' A A' hf hf' (Or.inr (hfn' ▸ h6'))
    have H2 := tc F hF f' f A' A hf' hf (Or.inr (hfn ▸ h6))
    have aA : Aut (ad A) := H2.2.2.1
    have aA' : Aut (ad A') := H1.2.2.1
    rw [tensCusp k, H1.2.2.2.2 (Or.inr (hfn ▸ h6))]
    unfold NoCommonConstituent
    apply not_congr
    constructor
    · rintro ⟨d, h1, h2⟩
      exact ⟨ad A, ad A', d, (adj k cA).2 (l0.refl _), (adj k cA').2 (l0.refl _), (const k js aA).2 h1,
        (const k js aA').2 h2⟩
    · rintro ⟨D, D', B, h1, h2, h3, h4⟩
      have e := (adj k cA).1 h1
      have e' := (adj k cA').1 h2
      have hD := (k.dec F).isoA _ _ (l0.symm _ _ e) aA
      have hD' := (k.dec F).isoA _ _ (l0.symm _ _ e') aA'
      exact ⟨B, occurs_of_iso_of_iso k (l0.refl _) e ((const k js hD).1 h3), occurs_of_iso_of_iso k (l0.refl _) e' ((const k js hD').1 h4)⟩

theorem t4c (k : CuspidalityInputs) (si : SelfInd) (hF : SolubleTowers.Admissible F) : SatakeCuspidality.T4c F := by
  rintro A ⟨f, hf⟩
  refine (selfTw k).trans ((si F hF f A hf).trans ?_)
  constructor
  · rintro ⟨E, _, _, _, g, h1, h2, b, hb, hs⟩
    refine ⟨E, _, _, _, h1, h2, b, ⟨g, hb⟩, ?_⟩
    unfold SatakeCuspidality.IsAutomorphicInduction₃
    filter_upwards [hf, hs] with v h3 h4
    exact (k.ops F).2.1 f v _ _ h3 h4
  · rintro ⟨E, _, _, _, h1, h2, B, ⟨g, hg⟩, hi⟩
    refine ⟨E, _, _, _, g, h1, h2, B, hg, ?_⟩
    filter_upwards [hf, hi] with v h3 h4
    rwa [← h4]

end
section
variable {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K]

theorem t4a (k : CuspidalityInputs) (cr : TransferCuspidalityCriteria) (ba : BaseChangeInductionCriteria) (hF : SolubleTowers.Admissible F) (hK : SolubleTowers.Admissible K) :
    SatakeCuspidality.T4a F K := by
  have l0 := k.l0 K
  intro hab A hA
  obtain ⟨f, hf⟩ := hA
  have hB : Aut (bc K A) := ((ba F K ⟨hF, hK⟩).2.1 f A hf).1
  have H := ((cr F K).1 A ⟨f, hf⟩ hB).2 hab
  have e1 : (∃ B : Pl K → Multiset ℂ, SatakeCuspidality.IsBaseChangeFamily₂ A B ∧ SatakeCuspidality.Cusp B) ↔ IsCuspidalFamily (bc K A) :=
    ⟨fun ⟨B, h, hc⟩ => (k.dec K).isoC _ _ h hc, fun h => ⟨bc K A, l0.refl _, h⟩⟩
  rw [e1, H]
  constructor
  · rintro hn χ h1 h2 ⟨ψ, h3, h4⟩ h5
    obtain ⟨c, hc, hi⟩ := chrOf k h1
    refine hn ⟨c, ⟨hc, fun ht => h2 ?_⟩, ?_, (k.l0 F).symm _ _ (iso_twist_of_iso_tensor k hi ((tens).1 h5))⟩
    · filter_upwards [hi, ht] with v h6 h7
      rw [h6]
      simp [sing, h7]
    · exact l0.trans _ _ _ (l0.symm _ _ ((k.l1 F K).bcI _ _ hi)) (l0.trans _ _ _ (l0.symm _ _ h3) h4)
  · rintro h ⟨c, hc, hb, ht⟩
    refine h (sing c) (isCuspidalOfRank_one_sing k hc.1) (fun htr => hc.2 ?_) ⟨bc K (sing c), l0.refl _, hb⟩ ((tens).2 ?_)
    · filter_upwards [htr] with v hv
      simpa [sing] using hv
    · rw [tensor_sing_eq_twist k]
      exact (k.l0 F).symm _ _ ht

theorem smulIff (σ : Gal(K/F)) (w w' : Pl K) :
    (∀ x : 𝓞 K, x ∈ w.asIdeal ↔ σ • x ∈ w'.asIdeal) ↔ w'.asIdeal = σ • w.asIdeal := by
  constructor
  · intro h
    ext y
    rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem, h, smul_inv_smul]
  · intro h x
    rw [h, Ideal.smul_mem_pointwise_smul_iff]

theorem fixed (σ : Gal(K/F)) (B : Fam K) : SatakeCuspidality.Fixed σ B ↔ IsGaloisConjugate σ B B := by
  unfold SatakeCuspidality.Fixed IsGaloisConjugate
  simp only [smulIff]

theorem t4b (k : CuspidalityInputs) (cr : TransferCuspidalityCriteria) (ba : BaseChangeInductionCriteria) (hF : SolubleTowers.Admissible F) (hK : SolubleTowers.Admissible K) :
    SatakeCuspidality.T4b F K := by
  intro hgal B hB
  obtain ⟨g, hg⟩ := hB
  have hA : Aut (automorphicInductionSatake F B) := ((ba F K ⟨hF, hK⟩).2.2 g B hg).1
  have H := ((cr F K).2 B ⟨g, hg⟩ hA).2 hgal
  have e1 : (∃ A : Pl F → Multiset ℂ, SatakeCuspidality.IsAutomorphicInduction₃ B A ∧ SatakeCuspidality.Cusp A) ↔ IsCuspidalFamily (automorphicInductionSatake F B) :=
    ⟨fun ⟨A, h, hc⟩ => (k.dec F).isoC _ _ h hc, fun h => ⟨automorphicInductionSatake F B, (k.l0 F).refl _, h⟩⟩
  rw [e1, H]
  simp only [fixed]

end
end MultisetFamilyTransfers
end TransferCuspidality
end
end
section
open NumberField IsDedekindDomain Filter RamanujanSelberg CyclicBaseChange
open scoped Classical Pointwise
noncomputable section
namespace TransferCuspidality

theorem satakeCuspidality_of_pole_criterion : CuspidalityInputs → AdmissibleTransfers → JacquetShalikaClassification → Main → ((∀ (F : Type) [Field F] [NumberField F], SatakeCuspidality.T1 F) ∧
    ∀ (F : Type) [Field F] [NumberField F], SolubleTowers.Admissible F → ∀ A A' C : RamanujanSelberg.Pl F → Multiset ℂ,
      SatakeCuspidality.Cusp A → SatakeCuspidality.Cusp A' → SatakeCuspidality.Tens A A' C → ∀ᶠ S : Finset (RamanujanSelberg.Pl F) in Filter.atTop, ∃ σ L,
        SatakeCuspidality.IsRankinSelbergLFunction σ S C C L ∧ (SatakeCuspidality.Cusp C ↔ SatakeCuspidality.Pole L 1 ∧ ∀ x : ℝ, 1 < x → 0 ≤ meromorphicOrderAt L x)) →
    SatakeCuspidality.Thm := by
  rintro k tr js ⟨-, -, sc, -, -, -, si, tc, -, tn, cr, ba, -⟩ ⟨h1, h2⟩ F _ _
  refine ⟨h1 F, fun hF => ⟨MultisetFamilySymPowers.t2 k js (tr.1 F hF) sc hF, MultisetFamilyTransfers.t3 k js tc tn hF (h2 F hF),
    MultisetFamilyTransfers.t4c k si hF, fun K _ _ _ hK => ⟨MultisetFamilyTransfers.t4a k cr ba hF hK, MultisetFamilyTransfers.t4b k cr ba hF hK⟩⟩⟩

end TransferCuspidality
end
end
