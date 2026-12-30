import Gln.Functoriality.SmallRank.Statements.CMFields.TensorSymmetricPowers
import Gln.Functoriality.SmallRank.AutomorphicForms.QuadraticInduction.NonunitarySums
import Gln.Functoriality.SmallRank.AutomorphicForms.TensorProducts.ClebschGordanMultisets
import Gln.Functoriality.SmallRank.AutomorphicForms.CyclicBaseChange.UnramifiedSupports
section
open NumberField Filter
open scoped Classical
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace TotallyRealFunctoriality
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
namespace SymmetricPowerRankTwo
theorem hsymm_swap (a b : ℂ) (j : ℕ) : TensorProductLocalParameters.hsym a b j = TensorProductLocalParameters.hsym b a j := by
  induction j with
  | zero => simp [TensorProductLocalParameters.hsym]
  | succ j ih => rw [CMBaseChange.symPowWeights_succ_left, CMBaseChange.symPowWeights_succ_right b a, ih]
theorem hsymm_pow (a b : ℂ) (j f : ℕ) : (TensorProductLocalParameters.hsym a b j).map (· ^ f) = TensorProductLocalParameters.hsym (a ^ f) (b ^ f) j := by
  simp only [TensorProductLocalParameters.hsym, Multiset.map_map, Function.comp_def]
  exact Multiset.map_congr rfl fun i _ => by rw [mul_pow, pow_right_comm, pow_right_comm b]
theorem hsymm_pair {p q p' q' : ℂ} {j : ℕ} (e : ({p', q'} : Multiset ℂ) = {p, q}) : TensorProductLocalParameters.hsym p' q' j = TensorProductLocalParameters.hsym p q j := by
  have m : p' ∈ ({p, q} : Multiset ℂ) := e ▸ by simp
  rcases (by simpa using m : p' = p ∨ p' = q) with rfl | rfl
  · have : q' = q := by simpa [Multiset.insert_eq_cons] using e
    rw [this]
  · rw [Multiset.pair_comm p] at e
    have : q' = p := by simpa [Multiset.insert_eq_cons] using e
    rw [this, hsymm_swap]
section
variable {F K : Fld} [NumberField F] [NumberField K]
theorem ex_sph (I : In) {h : F ≤ K} {A : Isob F} {A' : Isob K} {v : AutomorphicTensorProduct.Pl F} {x : AutomorphicTensorProduct.Pl K} {e}
    (he : IsSplitCompletionIso (incl h) v x e) (hx : IsExactAtSplitPlaces h A A') (uA : AutomorphicTensorProduct.Unit A) (s : SphI A v) :
    SphI A' x ∧ satI A' x = satI A v := by
  obtain ⟨Y, y1, y2⟩ := exists_unramified_exponents_lt_half I.glob I.exp A v uA s
  have e1 : isobaricSupport A' x = Y.map fun z => ch (nu (ptV K x) z) := by
    rw [hx v x e he, y2, Multiset.map_map]
    exact Multiset.map_congr rfl fun z _ => BaseChangeAndInduction.SplitPlaceTransport.pull_nu he z
  obtain ⟨a, b⟩ := BaseChangeAndInduction.TwistActionPoleCount.sph_of I.glob x Y y1 e1
  obtain ⟨-, d⟩ := BaseChangeAndInduction.TwistActionPoleCount.sph_of I.glob v Y y1 y2
  have q : SymplecticTransfer.qv x = SymplecticTransfer.qv v := by rw [qv_eq_qv_placeUnder_pow_residueDegree h x, SupportCharacterSeparation.residueDegree_of_localIso he, pow_one, placeUnder_eq_of_splE he]
  rw [q] at b
  exact ⟨a, b.trans d.symm⟩
theorem exists_c (F : Fld) [NumberField F] (t : IsTotallyRealOrCM₂ F) : ∃ c : AutomorphicTensorProduct.Pl F → AutomorphicTensorProduct.Pl F, Function.Injective c ∧
    ∀ (k : Fld) [NumberField k] [IsCMField k] (h : F ≤ k) (x : AutomorphicTensorProduct.Pl k), und h (cv x) = c (und h x) := by
  rcases t with t | t
  · refine ⟨id, Function.injective_id, fun k _ _ h x => ?_⟩
    refine (BaseChangeAndInduction.below_comp _ _ _).symm.trans (below_ext (RingHom.ext fun y => ?_) x)
    let ψ : k →+* ℂ := Classical.choice inferInstance
    apply ψ.injective
    show ψ (IsCMField.complexConj k (incl h y)) = ψ (incl h y)
    rw [IsCMField.complexEmbedding_complexConj]
    have := IsTotallyReal.complexEmbedding_isReal (ψ.comp (incl h))
    exact congrFun (congrArg DFunLike.coe this) y
  · exact ⟨cv, (Function.Involutive.injective conjPlace_conjPlace₂), fun k _ _ h x => placeBelow_conjPlace h x⟩
end
section
variable {k : Fld} [NumberField k]
theorem rank_cons (a : CF k) (s : Isob k) : rank (a ::ₘ s) = a.rk + rank s := by
  simp only [rank, Multiset.map_cons, Multiset.sum_cons]
theorem rank_zero {A : Isob k} (r : rank A = 0) : A = 0 := by
  obtain rfl | ⟨a, m⟩ := A.empty_or_exists_mem
  · rfl
  obtain ⟨t, rfl⟩ := Multiset.exists_cons_of_mem m
  have ha : 0 < a.rk := a.2
  rw [rank_cons] at r
  omega
theorem rank_two {A : Isob k} (r : rank A = 2) :
    (∃ σ : CF k, A = {σ} ∧ σ.rk = 2) ∨ ∃ χ χ' : CF k, A = {χ, χ'} ∧ χ.rk = 1 ∧ χ'.rk = 1 := by
  obtain rfl | ⟨a, m⟩ := A.empty_or_exists_mem
  · simp [rank] at r
  obtain ⟨s, rfl⟩ := Multiset.exists_cons_of_mem m
  have ha : 0 < a.rk := a.2
  rw [rank_cons] at r
  by_cases h0 : rank s = 0
  · left
    refine ⟨a, by rw [rank_zero h0]; rfl, by omega⟩
  · right
    obtain rfl | ⟨b, m⟩ := s.empty_or_exists_mem
    · simp [rank] at h0
    obtain ⟨t, rfl⟩ := Multiset.exists_cons_of_mem m
    have hb : 0 < b.rk := b.2
    rw [rank_cons] at r h0
    have : rank t = 0 := by omega
    refine ⟨a, b, by rw [rank_zero this]; rfl, by omega, by omega⟩
theorem tw_sat (I : In) {P Q : CF k} (uP : P.f.Unitary) {x : AutomorphicTensorProduct.Pl k} (sP : (P.f.loc x).Sph) (sQ : (Q.f.loc x).Sph) {b : ℂ}
    (hb : sat (Q.f.loc x) = {b}) : ((CMBaseChange.twC (CMBaseChange.om Q) P).f.loc x).Sph ∧
      sat ((CMBaseChange.twC (CMBaseChange.om Q) P).f.loc x) = (sat (P.f.loc x)).map (· * b) := by
  obtain ⟨t, h, e⟩ := CMBaseChange.centralCharacter_spherical I Q sQ
  rw [hb, Multiset.prod_singleton] at e
  have := CMBaseChange.sph_tw I P uP (CMBaseChange.om Q) h sP
  rwa [e] at this
def pw (Q : CF k) (n : ℕ) (P : CF k) : CF k := (CMBaseChange.twC (CMBaseChange.om Q))^[n] P
theorem powerTwist_rank (Q : CF k) (n : ℕ) (P : CF k) : (pw Q n P).rk = P.rk := by
  induction n generalizing P with
  | zero => rfl
  | succ n ih => exact ih (CMBaseChange.twC (CMBaseChange.om Q) P)
theorem powerTwist_unitary {Q : CF k} (uQ : Q.f.Unitary) (n : ℕ) {P : CF k} (u : P.f.Unitary) : (pw Q n P).f.Unitary := by
  induction n generalizing P with
  | zero => exact u
  | succ n ih => exact ih (BaseChangeAndInduction.CuspFormLocalComponents₂.tw_unitary _ _ (CMBaseChange.UH_om_of_unitary uQ) u)
theorem powerTwist_spherical_and_satake (I : In) {Q : CF k} (n : ℕ) {P : CF k} (u : P.f.Unitary) (uQ : Q.f.Unitary) {x : AutomorphicTensorProduct.Pl k} (sP : (P.f.loc x).Sph)
    (sQ : (Q.f.loc x).Sph) {b : ℂ} (hb : sat (Q.f.loc x) = {b}) :
    ((pw Q n P).f.loc x).Sph ∧ sat ((pw Q n P).f.loc x) = (sat (P.f.loc x)).map (· * b ^ n) := by
  induction n generalizing P with
  | zero => exact ⟨sP, by simp [pw]⟩
  | succ n ih =>
    obtain ⟨s1, s2⟩ := tw_sat I u sP sQ hb
    obtain ⟨s3, s4⟩ := ih (P := CMBaseChange.twC (CMBaseChange.om Q) P) (BaseChangeAndInduction.CuspFormLocalComponents₂.tw_unitary _ _ (CMBaseChange.UH_om_of_unitary uQ) u) s1
    refine ⟨s3, s4.trans ?_⟩
    rw [s2, Multiset.map_map]
    exact Multiset.map_congr rfl fun α _ => by simp only [Function.comp]; rw [pow_succ]; ring
def symmPowerOfCharacterSum (I : In) (χ χ' : CF k) (j : ℕ) : Isob k :=
  (Finset.range (j + 1)).val.map fun i => pw χ' i (pw χ (j - i) (CMBaseChange.trivialCharacterMember I).1)
theorem symmPowerOfCharacterSum_spec (I : In) {χ χ' : CF k} (u : χ.f.Unitary) (u' : χ'.f.Unitary) (j : ℕ) :
    AutomorphicTensorProduct.Unit (symmPowerOfCharacterSum I χ χ' j) ∧ rank (symmPowerOfCharacterSum I χ χ' j) = j + 1 ∧ ∀ (x : AutomorphicTensorProduct.Pl k) a b, (χ.f.loc x).Sph → (χ'.f.loc x).Sph →
      sat (χ.f.loc x) = {a} → sat (χ'.f.loc x) = {b} → SphI (symmPowerOfCharacterSum I χ χ' j) x ∧ satI (symmPowerOfCharacterSum I χ χ' j) x = TensorProductLocalParameters.hsym a b j := by
  refine ⟨fun π m => ?_, ?_, fun x a b s s' ha hb => ?_⟩
  · obtain ⟨i, -, rfl⟩ := Multiset.mem_map.1 m
    exact powerTwist_unitary u' _ (powerTwist_unitary u _ (CMBaseChange.trivialCharacterMember I).2.1)
  · have : ∀ i, (pw χ' i (pw χ (j - i) (CMBaseChange.trivialCharacterMember I).1)).rk = 1 := fun i => by
      rw [powerTwist_rank, powerTwist_rank]; rfl
    simp only [rank, symmPowerOfCharacterSum, Multiset.map_map, Function.comp_def, this]
    simp [add_comm]
  · have H : ∀ i, ((pw χ' i (pw χ (j - i) (CMBaseChange.trivialCharacterMember I).1)).f.loc x).Sph ∧
        sat ((pw χ' i (pw χ (j - i) (CMBaseChange.trivialCharacterMember I).1)).f.loc x) = {a ^ (j - i) * b ^ i} := fun i => by
      have o := one_sat I.glob (k := k) x
      have p1 := powerTwist_spherical_and_satake I (j - i) (CMBaseChange.trivialCharacterMember I).2.1 u o.1 s ha
      have p2 := powerTwist_spherical_and_satake I i (powerTwist_unitary u (j - i) (CMBaseChange.trivialCharacterMember I).2.1) u' p1.1 s' hb
      refine ⟨p2.1, p2.2.trans ?_⟩
      rw [p1.2]
      have : sat ((CMBaseChange.trivialCharacterMember I : CMBaseChange.RR k).1.f.loc x) = {1} := o.2
      rw [this]; simp
    refine ⟨fun π m => ?_, ?_⟩
    · obtain ⟨i, -, rfl⟩ := Multiset.mem_map.1 m
      exact (H i).1
    · simp only [satI, symmPowerOfCharacterSum, Multiset.bind_map, TensorProductLocalParameters.hsym]
      rw [show (fun i => sat ((pw χ' i (pw χ (j - i) (CMBaseChange.trivialCharacterMember I).1)).f.loc x)) = fun i => {a ^ (j - i) * b ^ i} from
        funext fun i => (H i).2]
      exact Multiset.bind_singleton _ _
end
theorem sym2 (I : In) (h4 : TensorProductLocalParameters.C4k) {k : Fld} [NumberField k] [IsCMField k] (Bk : Base k) (A : Isob k) (u : AutomorphicTensorProduct.Unit A)
    (r : rank A = 2) (j : ℕ) : ∃ S : Isob k, AutomorphicTensorProduct.Unit S ∧ rank S = j + 1 ∧ ∀ (x : AutomorphicTensorProduct.Pl k) a b, SphI A x → SphI A (cv x) →
      satI A x = {a, b} → SphI S x ∧ satI S x = TensorProductLocalParameters.hsym a b j := by
  rcases rank_two r with ⟨σ, rfl, hσ⟩ | ⟨χ, χ', rfl, h1, h2⟩
  · obtain ⟨⟨n, f⟩, hn⟩ := σ
    obtain rfl : n = 2 := hσ
    obtain ⟨S, us, rs, hS⟩ := h4 k Bk f j (u _ (Multiset.mem_singleton_self _))
    refine ⟨S, us, rs, fun x a b s s' e => hS x a b (s _ (Multiset.mem_singleton_self _))
      (s' _ (Multiset.mem_singleton_self _)) ?_⟩
    rwa [isobaric_satake_singleton] at e
  · have m : χ ∈ ({χ, χ'} : Isob k) := by simp
    have m' : χ' ∈ ({χ, χ'} : Isob k) := by simp
    obtain ⟨a, b, c⟩ := symmPowerOfCharacterSum_spec I (u χ m) (u χ' m') j
    refine ⟨_, a, b, fun x p q s s' e => ?_⟩
    have c1 : (sat (χ.f.loc x)).card = 1 := by
      have := card_isobaricSatake_of_spherical I (A := {χ}) (v := x) (isobaric_spherical_singleton_iff.2 (s χ m))
      rw [isobaric_satake_singleton, CMBaseChange.rank_one] at this; exact this.trans h1
    have c2 : (sat (χ'.f.loc x)).card = 1 := by
      have := card_isobaricSatake_of_spherical I (A := {χ'}) (v := x) (isobaric_spherical_singleton_iff.2 (s χ' m'))
      rw [isobaric_satake_singleton, CMBaseChange.rank_one] at this; exact this.trans h2
    obtain ⟨p', hp⟩ := Multiset.card_eq_one.1 c1
    obtain ⟨q', hq⟩ := Multiset.card_eq_one.1 c2
    have := c x p' q' (s χ m) (s χ' m') hp hq
    refine ⟨this.1, this.2.trans ?_⟩
    have e' : ({p', q'} : Multiset ℂ) = {p, q} := by
      rw [← e]
      simp [satI, hp, hq, Multiset.insert_eq_cons, Multiset.cons_bind]
    exact hsymm_pair e'
end SymmetricPowerRankTwo
end TotallyRealFunctoriality
end
end
section
open NumberField Filter
open scoped Classical
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace TotallyRealFunctoriality
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
open SymmetricPowerRankTwo
theorem c4s (I : In) (hd : Down) (hb : BCN) (h4 : TensorProductLocalParameters.C4k) : C4S := by
  intro F _ π j tr u
  let P : CF F := cf π two_pos
  have uP : AutomorphicTensorProduct.Unit {P} := fun _ m => by rw [Multiset.mem_singleton.1 m]; exact u
  obtain ⟨c, ci, hc⟩ := exists_c F tr
  have fin : {v | ¬ SphI {P} v}.Finite := Filter.eventually_cofinite.1 (sph_ev I {P})
  let bad : Finset (AutomorphicTensorProduct.Pl F) := fin.toFinset
  have nb : ∀ v, v ∉ bad → SphI {P} v := fun v h => by
    by_contra g
    exact h (fin.mem_toFinset.2 g)
  let t : AutomorphicTensorProduct.Pl F → Multiset ℂ := fun v =>
    if h : ∃ a b, sat (π.loc v) = {a, b} then TensorProductLocalParameters.hsym h.choose h.choose_spec.choose j else 0
  have ht : ∀ v a b, sat (π.loc v) = {a, b} → t v = TensorProductLocalParameters.hsym a b j := fun v a b e => by
    have h : ∃ a b, sat (π.loc v) = {a, b} := ⟨a, b, e⟩
    simp only [t, dif_pos h]
    exact hsymm_pair (h.choose_spec.choose_spec.symm.trans e)
  let R : ∀ Q : QuadraticTowerSquare F, Isob Q.k → Prop := fun Q A => AutomorphicTensorProduct.Unit A ∧ rank A = j + 1 ∧
    ∀ x : AutomorphicTensorProduct.Pl Q.k, Q.Spl {und Q.le x, c (und Q.le x)} → und Q.le x ∉ bad → c (und Q.le x) ∉ bad →
      ∀ a b, sat (π.loc (und Q.le x)) = {a, b} → SphI A x ∧ satI A x = TensorProductLocalParameters.hsym a b j
  have rP : rank {P} = 2 := CMBaseChange.rank_one P
  obtain ⟨U, hU⟩ := hd F t R bad tr (fun Q hQ => by
    obtain ⟨A', w, e, ua, ra⟩ := hb F Q bad {P} tr hQ nb
    obtain ⟨S, us, rs, hS⟩ := sym2 I h4 Q.base A' (ua uP) (ra.trans rP) j
    refine ⟨S, ⟨us, rs, fun x sp n1 n2 a b hab => ?_⟩, ?_⟩
    · obtain ⟨e1, h1⟩ := spl_ex Q sp (v := und Q.le x) (by simp) rfl
      obtain ⟨e2, h2⟩ := spl_ex Q sp (v := c (und Q.le x)) (by simp) (hc Q.k Q.le x)
      have p1 := ex_sph I h1 e uP (nb _ n1)
      have p2 := ex_sph I h2 e uP (nb _ n2)
      refine hS x a b p1.1 p2.1 (p1.2.trans ?_)
      rw [isobaric_satake_singleton]; exact hab
    · filter_upwards [w, sph_ev I A', (Function.Involutive.injective conjPlace_conjPlace₂).tendsto_cofinite.eventually (sph_ev I A'),
        BaseChangeAndInduction.eventually_placeUnder (h := Q.le) (sph_ev I {P})] with x e1 s1 s2 s3
      obtain ⟨a, b, hab⟩ := CMBaseChange.sat_pair I (P := P) rfl (isobaric_spherical_singleton_iff.1 s3)
      have hab' : sat (π.loc (und Q.le x)) = {a, b} := hab
      rw [ht _ a b hab', hsymm_pow]
      refine (hS x _ _ s1 s2 ?_).2
      rw [e1, isobaric_satake_singleton, hab]; simp [Multiset.insert_eq_cons])
  refine ⟨U, ?_, ?_, ?_⟩
  · obtain ⟨Q, A, -, r, -, -, -, un, -⟩ := hU ∅
    exact un r.1
  · obtain ⟨Q, A, -, r, rk, -⟩ := hU ∅
    exact rk.trans r.2.1
  · obtain ⟨Q0, A0, -, r0, -, -, -, un0, -⟩ := hU ∅
    have uU := un0 r0.1
    have g1 : ∀ᶠ v in cofinite, v ∉ bad := bad.finite_toSet.compl_mem_cofinite
    filter_upwards [g1, ci.tendsto_cofinite.eventually g1] with v n1 n2 a b hab
    obtain ⟨Q, A, sp, rq, -, -, ex, -, sU⟩ := hU {v, c v}
    have sp' : Q.Spl {v, c v} := fun w m => sp w (Finset.mem_union_right _ m)
    have Sx : ∀ x, und Q.le x = v → SphI A x ∧ satI A x = TensorProductLocalParameters.hsym a b j := fun x e => by
      subst e
      exact rq.2.2 x sp' n1 n2 a b hab
    have su : SphI U v := sU v (by simp) fun x e => (Sx x e).1
    obtain ⟨x, hx⟩ := BaseChangeAndInduction.exists_placeUnder_eq₂ Q.le v
    obtain ⟨e, he⟩ := spl_ex Q sp' (v := v) (by simp) hx
    exact (ex_sph I he ex uU su).2.symm.trans (Sx x hx).2
end TotallyRealFunctoriality
end
end
