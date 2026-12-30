import Gln.Functoriality.Statements.AutomorphicForms.Cuspidality.LocalIdentities
open NumberField IsDedekindDomain Filter RamanujanSelberg CyclicBaseChange
open scoped Classical Pointwise
noncomputable section
namespace TransferCuspidality.IsobaricSumDecomposition
section
variable {F : Type} [Field F] [NumberField F]

def FamilyOperationsOver (F : Type) [Field F] [NumberField F] : Prop :=
  IsUnitaryHeckeCharacter₂ (fun _ : Pl F => 1) ∧ (∀ (f : Form F) v a a', Sat v f.φ a → Sat v f.φ a' → a = a') ∧
  ∀ b : Fam F, IsCuspidalFamily b → IsCuspidalFamily (dual b) ∧ IsUnitaryHeckeCharacter₂ (fun v => (b v).prod) ∧ (∀ c, IsUnitaryHeckeCharacter₂ c → IsCuspidalFamily (tw c b)) ∧
    ∀ᶠ v in cofinite, 0 ∉ b v ∧ (b v).map star = (b v).map (·⁻¹)

theorem isoSymm {a b : Fam F} (h : Iso a b) : Iso b a := by
  filter_upwards [h] with v hv using hv.symm

theorem autZero : Aut (0 : Fam F) := by
  refine ⟨⟨0, Fin.elim0, Fin.elim0⟩, fun i => i.elim0, Eventually.of_forall fun v => ?_⟩
  exact ⟨Fin.elim0, fun i => i.elim0, by simp⟩

theorem autCons {d b : Fam F} (hd : IsCuspidalFamily d) (hb : Aut b) : Aut (d + b) := by
  obtain ⟨f, hf⟩ := hd
  obtain ⟨S, hS, hb⟩ := hb
  refine ⟨⟨S.r + 1, Fin.cons f S.f, fun _ => 0⟩, fun _ => rfl, ?_⟩
  filter_upwards [hf, hb] with v h1 h2
  obtain ⟨c, hc, e⟩ := h2
  refine ⟨Fin.cons (d v) c, ?_, ?_⟩
  · intro i
    induction i using Fin.cases with
    | zero => exact h1
    | succ i => exact hc i
  · have e' : b v = ∑ i, c i := by
      rw [e]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [hS i]
    simp [Fin.sum_univ_succ, e']

theorem autIso {a b : Fam F} (h : Iso a b) (ha : Aut a) : Aut b := by
  obtain ⟨S, hS, hs⟩ := ha
  refine ⟨S, hS, ?_⟩
  filter_upwards [h, hs] with v h1 h2
  rwa [← h1]

theorem autSum (l : List (Fam F)) (h : ∀ d ∈ l, IsCuspidalFamily d) : Aut l.sum := by
  induction l with
  | nil => simpa using autZero
  | cons d l ih =>
    rw [List.sum_cons]
    exact autCons (h d (by simp)) (ih fun x hx => h x (by simp [hx]))

theorem listOf {a : Fam F} (h : Aut a) : ∃ l : List (Fam F), (∀ d ∈ l, IsCuspidalFamily d) ∧ Iso a l.sum := by
  obtain ⟨S, hS, h⟩ := h
  let d : Fin S.r → Fam F := fun i v => if h : S.HasIsobaricSatakeParameters v (a v) then h.choose i else 0
  refine ⟨List.ofFn d, ?_, ?_⟩
  · intro x hx
    obtain ⟨i, rfl⟩ := (List.mem_ofFn' _ _).1 hx
    refine ⟨S.f i, ?_⟩
    filter_upwards [h] with v hv
    simp only [d, dif_pos hv]
    exact hv.choose_spec.1 i
  · filter_upwards [h] with v hv
    rw [List.sum_ofFn, Finset.sum_apply]
    simp only [d, dif_pos hv]
    refine hv.choose_spec.2.trans (Finset.sum_congr rfl fun i _ => ?_)
    simp [hS i]

theorem autAdd {a b : Fam F} (ha : Aut a) (hb : Aut b) : Aut (a + b) := by
  obtain ⟨l, hl, e⟩ := listOf ha
  obtain ⟨m, hm, e'⟩ := listOf hb
  refine autIso ?_ (autSum (l ++ m) ?_)
  · filter_upwards [e, e'] with v h1 h2
    simp [List.sum_append, h1, h2]
  · intro d hd
    rcases List.mem_append.1 hd with h | h
    exacts [hl d h, hm d h]

theorem autInd (P : Fam F → Prop) (h0 : P 0) (hc : ∀ d s, IsCuspidalFamily d → P s → P (d + s))
    (hI : ∀ a b, Iso a b → P a → P b) (a : Fam F) (ha : Aut a) : P a := by
  obtain ⟨l, hl, e⟩ := listOf ha
  refine hI _ _ (isoSymm e) ?_
  clear e
  induction l with
  | nil => simpa using h0
  | cons d l ih =>
    rw [List.sum_cons]
    exact hc _ _ (hl d (by simp)) (ih fun x hx => hl x (by simp [hx]))

theorem rankCusp {a : Fam F} (h : IsCuspidalFamily a) : ∃ n, 0 < n ∧ Rank a n := by
  obtain ⟨f, hf⟩ := h
  refine ⟨f.n, f.pos, ?_⟩
  filter_upwards [hf] with v hv using hv.1

theorem rankPar {f : Form F} {a : Fam F} (h : Par f a) : Rank a f.n := by
  filter_upwards [h] with v hv using hv.1

theorem rankUniq (L : SatakeFamilyIdentities₂ F) {a : Fam F} {n m : ℕ} (h : Rank a n) (h' : Rank a m) : n = m := by
  by_contra hne
  refine L.inf ?_
  filter_upwards [h, h'] with v h1 h2
  exact hne (h1.symm.trans h2)

theorem rankList (L : SatakeFamilyIdentities₂ F) (l : List (Fam F)) (h : ∀ d ∈ l, IsCuspidalFamily d) :
    ∃ n, l.length ≤ n ∧ Rank l.sum n := by
  induction l with
  | nil => exact ⟨0, le_rfl, by simp [Rank]⟩
  | cons d l ih =>
    obtain ⟨n, h1, h2⟩ := ih fun x hx => h x (by simp [hx])
    obtain ⟨m, h3, h4⟩ := rankCusp (h d (by simp))
    refine ⟨m + n, by simp; omega, ?_⟩
    rw [List.sum_cons]
    exact L.rankAdd _ _ _ _ h4 h2

def Good (m : Multiset ℂ) : Prop := 0 ∉ m ∧ m.map star = m.map (·⁻¹)

theorem goodAdd {m n : Multiset ℂ} (h : Good m) (h' : Good n) : Good (m + n) := by
  refine ⟨?_, by rw [Multiset.map_add, Multiset.map_add, h.2, h'.2]⟩
  rw [Multiset.mem_add]
  rintro (x | x)
  exacts [h.1 x, h'.1 x]

theorem goodNorm {m : Multiset ℂ} (h : Good m) : ‖m.prod‖ = 1 := by
  have h0 : m.prod ≠ 0 := Multiset.prod_ne_zero h.1
  have e : star m.prod = m.prod⁻¹ := by
    have e1 := congrArg Multiset.prod h.2
    rw [Multiset.prod_map_inv, Multiset.map_id'] at e1
    rw [← e1]
    exact map_multiset_prod (starRingEnd ℂ) m
  have e2 := congrArg norm e
  rw [norm_star, norm_inv] at e2
  have hp : 0 < ‖m.prod‖ := norm_pos_iff.2 h0
  field_simp at e2
  nlinarith

theorem goodAut (O : FamilyOperationsOver F) (a : Fam F) (ha : Aut a) : ∀ᶠ v in cofinite, Good (a v) := by
  refine autInd (fun a => ∀ᶠ v in cofinite, Good (a v)) ?_ ?_ ?_ a ha
  · exact Eventually.of_forall fun v => ⟨by simp, by simp⟩
  · intro d s hd hs
    have := (O.2.2 d hd).2.2.2
    filter_upwards [this, hs] with v h1 h2 using goodAdd h1 h2
  · intro a b h ha
    filter_upwards [h, ha] with v h1 h2
    rwa [← h1]

theorem chrMul (O : FamilyOperationsOver F) {c c' : Pl F → ℂ} (h : IsUnitaryHeckeCharacter₂ c) (h' : IsUnitaryHeckeCharacter₂ c') : IsUnitaryHeckeCharacter₂ (c * c') := by
  have := (O.2.2 _ h').2.2.1 c h
  have e : tw c (fun v => {c' v}) = fun v => {(c * c') v} := by
    funext v
    simp [tw]
  rwa [e] at this

theorem chrPow (O : FamilyOperationsOver F) {c : Pl F → ℂ} (h : IsUnitaryHeckeCharacter₂ c) (n : ℕ) : IsUnitaryHeckeCharacter₂ (c ^ n) := by
  induction n with
  | zero => rw [pow_zero]; exact O.1
  | succ n ih => rw [pow_succ]; exact chrMul O ih h

theorem chrInv (O : FamilyOperationsOver F) {c : Pl F → ℂ} (h : IsUnitaryHeckeCharacter₂ c) : IsUnitaryHeckeCharacter₂ c⁻¹ := by
  have := (O.2.2 _ h).1
  have e : dual (fun v => {c v}) = fun v : Pl F => {c⁻¹ v} := by
    funext v
    simp [dual]
  rwa [e] at this

theorem tempered_sing_of_character (O : FamilyOperationsOver F) {c : Pl F → ℂ} (h : IsUnitaryHeckeCharacter₂ c) : IsTemperedFamily₂ (sing c) := by
  filter_upwards [(O.2.2 _ h).2.2.2] with v hv z hz
  have hz' : z = c v := by simpa [sing] using hz
  have := goodNorm (m := {c v}) hv
  simpa [hz'] using this

theorem cuspIso {a b : Fam F} (h : Iso a b) (ha : IsCuspidalFamily a) : IsCuspidalFamily b := by
  obtain ⟨f, hf⟩ := ha
  refine ⟨f, ?_⟩
  filter_upwards [h, hf] with v h1 h2
  rwa [← h1]

theorem rankOne (L : SatakeFamilyIdentities₂ F) {a : Fam F} (ha : Aut a) (h1 : Rank a 1) :
    ∃ c, IsUnitaryHeckeCharacter₂ c ∧ Iso a (sing c) := by
  obtain ⟨l, hl, e⟩ := listOf ha
  obtain ⟨n, hn, hr⟩ := rankList L l hl
  have hn1 : 1 = n := rankUniq L (L.rankI _ _ _ e h1) hr
  rcases l with _ | ⟨d, l⟩
  · have h0 : Rank (([] : List (Fam F)).sum) 0 := by simp [Rank]
    have := rankUniq L hr h0
    omega
  · have hl0 : l = [] := by
      have : (d :: l).length ≤ 1 := hn1 ▸ hn
      simp at this
      exact this
    subst hl0
    have ed : Iso a d := by simpa using e
    have rd : Rank d 1 := L.rankI _ _ _ ed h1
    let c : Pl F → ℂ := fun v => if h : ∃ x, d v = {x} then h.choose else 1
    have ec : Iso d (sing c) := by
      filter_upwards [rd] with v hv
      have h : ∃ x, d v = {x} := Multiset.card_eq_one.1 hv
      simp only [sing, c, dif_pos h]
      exact h.choose_spec
    refine ⟨c, cuspIso ec (hl d (by simp)), ?_⟩
    filter_upwards [ed, ec] with v h2 h3 using h2.trans h3

theorem pow_rank_eq_one_of_selfTwist (O : FamilyOperationsOver F) {a : Fam F} {c : Pl F → ℂ} {n : ℕ} (ha : Aut a) (hr : Rank a n)
    (h : Iso (tw c a) a) : ∀ᶠ v in cofinite, c v ^ n = 1 := by
  filter_upwards [goodAut O a ha, hr, h] with v h1 h2 h3
  have e := congrArg Multiset.prod h3
  have h0 : (a v).prod ≠ 0 := Multiset.prod_ne_zero h1.1
  have e2 := Multiset.prod_map_mul (m := a v) (f := fun _ => c v) (g := fun x => x)
  rw [Multiset.map_const', Multiset.prod_replicate, Multiset.map_id', h2] at e2
  have e3 : c v ^ n * (a v).prod = 1 * (a v).prod := by
    rw [← e2, one_mul]
    exact e
  exact mul_right_cancel₀ h0 e3

theorem decompositionFacts_of_familyOperations (L : SatakeFamilyIdentities₂ F) (O : FamilyOperationsOver F) : DecompositionFacts F where
  zero := autZero
  ofCusp a h := by simpa using autCons h autZero
  add a b := autAdd
  isoA a b := autIso
  isoC a b := cuspIso
  list a := listOf
  rankC a := rankCusp
  rankA a h := by
    obtain ⟨l, hl, e⟩ := listOf h
    obtain ⟨n, -, hr⟩ := rankList L l hl
    exact ⟨n, L.rankI _ _ _ (isoSymm e) hr⟩
  rankP f a := rankPar
  rankU a n m := rankUniq L
  dualA a h := by
    refine autInd (fun a => Aut (dual a)) ?_ ?_ ?_ a h
    · rw [L.dual0]; exact autZero
    · intro d s hd hs
      rw [L.dualA]
      exact autCons (O.2.2 d hd).1 hs
    · intro a b e ha
      exact autIso (L.dualI _ _ e) ha
  twA a c hc h := by
    refine autInd (fun a => Aut (tw c a)) ?_ ?_ ?_ a h
    · have : tw c (0 : Fam F) = 0 := by funext v; simp [tw]
      rw [this]; exact autZero
    · intro d s hd hs
      have : tw c (d + s) = tw c d + tw c s := by funext v; simp [tw]
      rw [this]
      exact autCons ((O.2.2 d hd).2.2.1 c hc) hs
    · intro a b e ha
      exact autIso (L.twI _ _ _ e) ha
  nz a h := by
    filter_upwards [goodAut O a h] with v hv using ⟨hv.1, hv.2, goodNorm hv⟩
  chr c h := ⟨tempered_sing_of_character O h, chrInv O h, fun c' h' => chrMul O h h', chrPow O h⟩
  rank1 a := rankOne L
  stw a c n := pow_rank_eq_one_of_selfTwist O
end
end TransferCuspidality.IsobaricSumDecomposition
namespace TransferCuspidality
theorem dec : All SatakeFamilyIdentities₂ → DecompositionOfOperations := fun hL hO F _ _ => IsobaricSumDecomposition.decompositionFacts_of_familyOperations (hL F) (hO F)
end TransferCuspidality
end
