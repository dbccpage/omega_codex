import Gln.ArtinConjecture.GaloisFields.Statements.MeanValueTheory.BasicEstimates
set_option autoImplicit false
open MeasureTheory Complex Filter
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.MatchingCount
open ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AW.TowerWithFamilies ArtinGalois.A6

variable {B : Base}

def lead : Kind B → B.Form
  | .inl π => π
  | .inr (π, _, _) => π
def part : Kind B → B.Form
  | .inl π => π
  | .inr (_, π', _) => π'

variable (W : TowerWithFamilies B) (c : Consts) (i : W.Fam) (M : Set B.Form)

def matchedKind {m : ℕ} (π : Fin m → B.Form) (mt : Fin m → Option (Fin m)) (a : Fin m) : Kind B :=
  if h : ∃ x : Fin m × ℂ, mt x.1 = some a ∧ Couple W c i (π a) (π x.1) x.2 then
    .inr (π a, π h.choose.1, h.choose.2)
  else .inl (π a)

theorem kindOf_eq {m : ℕ} (π : Fin m → B.Form) (mt : Fin m → Option (Fin m))
    (a : {a // mt a = none}) : ArtinGalois.MeanValueIntermediateSteps.kindOf W c i π mt a = matchedKind W c i π mt a.1 := rfl

abbrev KindFamilyIndex {m' : ℕ} (κ : Fin m' → Kind B) : Type := Fin m' ⊕ {a // (κ a).isRight = true}

def mkπ {m m' : ℕ} (κ : Fin m' → Kind B) (σ : KindFamilyIndex κ ≃ Fin m) (b : Fin m) : B.Form :=
  Sum.elim (fun a => lead (κ a)) (fun a => part (κ a.1)) (σ.symm b)
def matchingOfEquiv {m m' : ℕ} (κ : Fin m' → Kind B) (σ : KindFamilyIndex κ ≃ Fin m) (b : Fin m) : Option (Fin m) :=
  Sum.elim (fun _ => none) (fun a => some (σ (Sum.inl a.1))) (σ.symm b)
def leftIndexOfEquiv {m m' : ℕ} (κ : Fin m' → Kind B) (σ : KindFamilyIndex κ ≃ Fin m) (a : Fin m') : Fin m := σ (Sum.inl a)

variable {W c i M}

theorem matchingOfEquiv_eq_some {m m' : ℕ} {κ : Fin m' → Kind B} {σ : KindFamilyIndex κ ≃ Fin m} {b x : Fin m}
    (h : matchingOfEquiv κ σ b = some x) : ∃ a, b = σ (Sum.inr a) ∧ x = σ (Sum.inl a.1) := by
  obtain ⟨y, rfl⟩ := σ.surjective b
  rcases y with a | a
  · simp [matchingOfEquiv] at h
  · simp [matchingOfEquiv] at h
    exact ⟨a, rfl, h.symm⟩

theorem matchingOfEquiv_none {m m' : ℕ} (κ : Fin m' → Kind B) (σ : KindFamilyIndex κ ≃ Fin m) (b : Fin m) :
    matchingOfEquiv κ σ b = none ↔ ∃ a, leftIndexOfEquiv κ σ a = b := by
  obtain ⟨y, rfl⟩ := σ.surjective b
  rcases y with a | a <;> simp [matchingOfEquiv, leftIndexOfEquiv]

theorem couple_of_right {κ : Kind B} (h : IsAdmissibleKind W c i M κ) (hr : κ.isRight = true) :
    part κ ∈ M ∧ ∃ z, Couple W c i (lead κ) (part κ) z := by
  rcases κ with π | ⟨π, π', z⟩
  · simp at hr
  · exact ⟨h.2, z, h.1⟩

theorem pool_lead_part {κ : Kind B} (h : IsAdmissibleKind W c i M κ) :
    W.Pool c i (lead κ) ∧ W.Pool c i (part κ) := by
  rcases κ with π | ⟨π, π', z⟩
  · exact ⟨h, h⟩
  · exact ⟨h.1.2.1, h.1.2.2.1⟩

theorem matching_mk {m m' : ℕ} {κ : Fin m' → Kind B} (hκ : ∀ a, IsAdmissibleKind W c i M (κ a))
    (σ : KindFamilyIndex κ ≃ Fin m) : ArtinGalois.MeanValueIntermediateSteps.Matching W c i M (mkπ κ σ) (matchingOfEquiv κ σ) := by
  constructor
  · intro x b h
    obtain ⟨a, rfl, rfl⟩ := matchingOfEquiv_eq_some h
    simpa [mkπ] using couple_of_right (hκ a.1) a.2
  · intro x b b' h h'
    obtain ⟨a, rfl, rfl⟩ := matchingOfEquiv_eq_some h
    obtain ⟨a', rfl, e⟩ := matchingOfEquiv_eq_some h'
    simp at e
    rw [Subtype.ext e]

theorem pool_mk {m m' : ℕ} {κ : Fin m' → Kind B} (hκ : ∀ a, IsAdmissibleKind W c i M (κ a))
    (σ : KindFamilyIndex κ ≃ Fin m) (b : Fin m) : W.Pool c i (mkπ κ σ b) := by
  obtain ⟨y, rfl⟩ := σ.surjective b
  rcases y with a | a <;> simp [mkπ, pool_lead_part (hκ _)]

theorem rank_mk {m m' : ℕ} (κ : Fin m' → Kind B) (σ : KindFamilyIndex κ ≃ Fin m) :
    ∑ b, B.rank (mkπ κ σ b) = ∑ a, kindRank (κ a) := by
  rw [← Equiv.sum_comp σ, Fintype.sum_sum_type]
  simp only [mkπ, Equiv.symm_apply_apply, Sum.elim_inl, Sum.elim_inr]
  rw [← Finset.sum_subtype (Finset.univ.filter fun a => (κ a).isRight = true) (by simp)
    (fun a => B.rank (part (κ a))), Finset.sum_filter, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rcases κ a with π | ⟨π, π', z⟩ <;> simp [lead, part, kindRank]

theorem kd_matchingOfEquiv (huniq : ∀ π π' z z', Couple W c i π π' z → Couple W c i π π' z' → z = z')
    {m m' : ℕ} {κ : Fin m' → Kind B} (hκ : ∀ a, IsAdmissibleKind W c i M (κ a))
    (σ : KindFamilyIndex κ ≃ Fin m) (a : Fin m') :
    matchedKind W c i (mkπ κ σ) (matchingOfEquiv κ σ) (leftIndexOfEquiv κ σ a) = κ a := by
  have hl : mkπ κ σ (leftIndexOfEquiv κ σ a) = lead (κ a) := by simp [mkπ, leftIndexOfEquiv]
  rcases hk : κ a with π | ⟨π, π', z⟩
  · rw [matchedKind, dif_neg]
    · rw [hl, hk]; rfl
    · rintro ⟨x, hx, -⟩
      obtain ⟨a', -, e⟩ := matchingOfEquiv_eq_some hx
      simp [leftIndexOfEquiv] at e
      have := a'.2
      rw [← e, hk] at this
      simp at this
  · have hr : (κ a).isRight = true := by simp [hk]
    have hc : Couple W c i π π' z := by
      have := hκ a
      rw [hk] at this
      exact this.1
    have hp : mkπ κ σ (σ (Sum.inr ⟨a, hr⟩)) = π' := by simp [mkπ, hk, part]
    have hl' : mkπ κ σ (leftIndexOfEquiv κ σ a) = π := by rw [hl, hk]; rfl
    have hex : ∃ x : Fin m × ℂ, matchingOfEquiv κ σ x.1 = some (leftIndexOfEquiv κ σ a) ∧
        Couple W c i (mkπ κ σ (leftIndexOfEquiv κ σ a)) (mkπ κ σ x.1) x.2 :=
      ⟨(σ (Sum.inr ⟨a, hr⟩), z), by simp [matchingOfEquiv, leftIndexOfEquiv], by rw [hl', hp]; exact hc⟩
    rw [matchedKind, dif_pos hex]
    have key : ∀ x : Fin m × ℂ, (matchingOfEquiv κ σ x.1 = some (leftIndexOfEquiv κ σ a) ∧
        Couple W c i (mkπ κ σ (leftIndexOfEquiv κ σ a)) (mkπ κ σ x.1) x.2) →
        (Sum.inr (mkπ κ σ (leftIndexOfEquiv κ σ a), mkπ κ σ x.1, x.2) : Kind B) = Sum.inr (π, π', z) := by
      rintro ⟨b, w⟩ ⟨h₁, h₂⟩
      obtain ⟨a', e₁, e₂⟩ := matchingOfEquiv_eq_some h₁
      simp [leftIndexOfEquiv] at e₂
      have ha : a' = ⟨a, hr⟩ := Subtype.ext e₂.symm
      subst ha
      simp only at e₁ h₂ ⊢
      subst e₁
      rw [hl', hp] at h₂ ⊢
      rw [huniq _ _ _ _ h₂ hc]
    exact key _ hex.choose_spec

theorem exists_slots {m m' : ℕ} (hM : Choice W c i M) {π : Fin m → B.Form}
    {mt : Fin m → Option (Fin m)} (hmt : ArtinGalois.MeanValueIntermediateSteps.Matching W c i M π mt)
    (hp : ∀ a, W.Pool c i (π a)) {e : Fin m' → Fin m} (he : Function.Injective e)
    (hran : ∀ b, mt b = none ↔ ∃ a, e a = b) :
    (∀ a, IsAdmissibleKind W c i M (matchedKind W c i π mt (e a))) ∧
      ∃ σ : KindFamilyIndex (fun a => matchedKind W c i π mt (e a)) ≃ Fin m,
        mkπ _ σ = π ∧ matchingOfEquiv _ σ = mt ∧ leftIndexOfEquiv _ σ = e := by
  have hnone : ∀ a b, mt b = some a → mt a = none := by
    intro a b h
    obtain ⟨hb, z, hz⟩ := hmt.1 a b h
    by_contra hn
    obtain ⟨x, hx⟩ := Option.ne_none_iff_exists'.1 hn
    exact (hM.1 _ _ z hz).1 (hmt.1 x a hx).1 hb
  have hcase : ∀ a, (matchedKind W c i π mt a = .inl (π a) ∧ ∀ b, mt b ≠ some a) ∨
      ∃ b z, matchedKind W c i π mt a = .inr (π a, π b, z) ∧ mt b = some a ∧ Couple W c i (π a) (π b) z := by
    intro a
    unfold matchedKind
    split
    next h => exact Or.inr ⟨_, _, rfl, h.choose_spec.1, h.choose_spec.2⟩
    next h =>
      refine Or.inl ⟨rfl, fun b hb => h ?_⟩
      obtain ⟨-, z, hz⟩ := hmt.1 a b hb
      exact ⟨(b, z), hb, hz⟩
  refine ⟨fun a => ?_, ?_⟩
  · rcases hcase (e a) with ⟨h, -⟩ | ⟨b, z, h, hb, hz⟩ <;> rw [h]
    · exact hp _
    · exact ⟨hz, (hmt.1 _ _ hb).1⟩
  have hR : ∀ a, (matchedKind W c i π mt (e a)).isRight = true → ∃ b, mt b = some (e a) ∧
      part (matchedKind W c i π mt (e a)) = π b := by
    intro a ha
    rcases hcase (e a) with ⟨h, -⟩ | ⟨b, z, h, hb, -⟩
    · simp [h] at ha
    · exact ⟨b, hb, by rw [h]; rfl⟩
  choose g hg hg' using hR
  let f : KindFamilyIndex (fun a => matchedKind W c i π mt (e a)) → Fin m := Sum.elim e (fun a => g a.1 a.2)
  have hf : Function.Bijective f := by
    constructor
    · rintro (a | a) (a' | a') h <;> simp [f] at h
      · rw [he h]
      · have h1 := (hran (e a)).2 ⟨a, rfl⟩
        rw [h, hg] at h1
        simp at h1
      · have h1 := (hran (e a')).2 ⟨a', rfl⟩
        rw [← h, hg] at h1
        simp at h1
      · have h1 := hg a.1 a.2
        rw [h, hg] at h1
        simp at h1
        rw [Subtype.ext (he h1).symm]
    · intro b
      rcases hb : mt b with _ | x
      · obtain ⟨a, ha⟩ := (hran b).1 hb
        exact ⟨Sum.inl a, ha⟩
      · obtain ⟨a, rfl⟩ := (hran x).1 (hnone x b hb)
        have hr : (matchedKind W c i π mt (e a)).isRight = true := by
          rcases hcase (e a) with ⟨-, h⟩ | ⟨b', z, h, -, -⟩
          · exact absurd hb (h b)
          · simp [h]
        exact ⟨Sum.inr ⟨a, hr⟩, hmt.2 _ _ _ (hg a hr) hb⟩
  refine ⟨Equiv.ofBijective f hf, funext fun b => ?_, funext fun b => ?_, rfl⟩
  · obtain ⟨y, rfl⟩ := (Equiv.ofBijective f hf).surjective b
    rw [mkπ, Equiv.symm_apply_apply]
    rcases y with a | a
    · rcases hcase (e a) with ⟨h, -⟩ | ⟨b', z, h, -, -⟩ <;> simp [f, h, lead]
    · simpa [f] using hg' a.1 a.2
  · obtain ⟨y, rfl⟩ := (Equiv.ofBijective f hf).surjective b
    rw [matchingOfEquiv, Equiv.symm_apply_apply]
    rcases y with a | a
    · simpa [f] using ((hran (e a)).2 ⟨a, rfl⟩).symm
    · simpa [f] using (hg a.1 a.2).symm

theorem sum_triples (hM : Choice W c i M)
    (huniq : ∀ π π' z z', Couple W c i π π' z → Couple W c i π π' z' → z = z')
    {m m' : ℕ} (P : Finset (Fin m → B.Form)) (S : Finset (Fin m' → Kind B))
    (hP : ∀ π, π ∈ P ↔ (∀ a, W.Pool c i (π a)) ∧ ∑ a, B.rank (π a) ≤ c.R)
    (hS : ∀ κ, κ ∈ S ↔ (∀ a, IsAdmissibleKind W c i M (κ a)) ∧ ∑ a, kindRank (κ a) ≤ c.R)
    (g : (Fin m' → Kind B) → ℂ) :
    (∑ π ∈ P, ∑ mt : Fin m → Option (Fin m), if ArtinGalois.MeanValueIntermediateSteps.Matching W c i M π mt then
      ∑ e ∈ Finset.univ.filter (fun e : Fin m' → Fin m =>
        Function.Injective e ∧ ∀ b, mt b = none ↔ ∃ a, e a = b), g (fun a => matchedKind W c i π mt (e a))
      else 0) = (m.factorial : ℂ) * ∑ κ ∈ S.filter (fun κ => Fintype.card (KindFamilyIndex κ) = m), g κ := by
  have h1 : (m.factorial : ℂ) * ∑ κ ∈ S.filter (fun κ => Fintype.card (KindFamilyIndex κ) = m), g κ =
      ∑ p ∈ (S.filter (fun κ => Fintype.card (KindFamilyIndex κ) = m)).sigma
        (fun κ => (Finset.univ : Finset (KindFamilyIndex κ ≃ Fin m))), g p.1 := by
    rw [Finset.sum_sigma, Finset.mul_sum]
    refine Finset.sum_congr rfl fun κ hκ => ?_
    show _ = ∑ _σ : KindFamilyIndex κ ≃ Fin m, g κ
    rw [Finset.sum_const, Finset.card_univ,
      Fintype.card_equiv (Fintype.equivFinOfCardEq (Finset.mem_filter.1 hκ).2),
      (Finset.mem_filter.1 hκ).2, nsmul_eq_mul]
  rw [h1]
  simp only [← Finset.sum_filter, Finset.sum_sigma']
  refine (Finset.sum_bij (fun p _ => ⟨mkπ p.1 p.2, ⟨matchingOfEquiv p.1 p.2, leftIndexOfEquiv p.1 p.2⟩⟩) ?_ ?_ ?_ ?_).symm
  · rintro ⟨κ, σ⟩ h
    simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and, and_true] at h ⊢
    obtain ⟨hk, hr⟩ := (hS κ).1 h.1
    exact ⟨(hP _).2 ⟨pool_mk hk σ, (rank_mk κ σ).trans_le hr⟩, matching_mk hk σ,
      fun a b e => by simpa [leftIndexOfEquiv] using e, matchingOfEquiv_none κ σ⟩
  · rintro ⟨κ, σ⟩ h ⟨κ', σ'⟩ h' e
    simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, and_true] at h h'
    simp only [Sigma.mk.injEq, heq_eq_eq] at e
    obtain ⟨e₁, e₂, e₃⟩ := e
    have hκ : κ = κ' := by
      funext a
      rw [← kd_matchingOfEquiv huniq ((hS κ).1 h.1).1 σ a, ← kd_matchingOfEquiv huniq ((hS κ').1 h'.1).1 σ' a, e₁, e₂, e₃]
    subst hκ
    have hl : ∀ a, σ (Sum.inl a) = σ' (Sum.inl a) := congrFun e₃
    have hσ : σ = σ' := by
      ext y
      congr 1
      rcases y with a | a
      · exact hl a
      · have h2 : matchingOfEquiv κ σ (σ' (Sum.inr a)) = some (σ (Sum.inl a.1)) := by
          rw [congrFun e₂, hl]; simp [matchingOfEquiv]
        obtain ⟨a', ea, eb⟩ := matchingOfEquiv_eq_some h2
        simp at eb
        rw [ea, Subtype.ext eb]
    rw [hσ]
  · rintro ⟨π, mt, e⟩ h
    simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and] at h
    obtain ⟨hπ, hmt, he, hran⟩ := h
    obtain ⟨hp, hr⟩ := (hP π).1 hπ
    obtain ⟨hk, σ, s₁, s₂, s₃⟩ := exists_slots hM hmt hp he hran
    refine ⟨⟨_, σ⟩, ?_, by simp [s₁, s₂, s₃]⟩
    simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, and_true]
    refine ⟨(hS _).2 ⟨hk, ?_⟩, by rw [Fintype.card_congr σ, Fintype.card_fin]⟩
    rw [← rank_mk _ σ, s₁]
    exact hr
  · rintro ⟨κ, σ⟩ h
    simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, and_true] at h
    show g κ = g _
    congr 1
    funext a
    exact (kd_matchingOfEquiv huniq ((hS κ).1 h.1).1 σ a).symm

theorem card_Sl_le (hrk : ∀ π : B.Form, 1 ≤ B.rank π) {m' : ℕ} (κ : Fin m' → Kind B) :
    Fintype.card (KindFamilyIndex κ) ≤ ∑ a, kindRank (κ a) := by
  rw [← rank_mk κ (Fintype.equivFin (KindFamilyIndex κ))]
  refine le_trans (le_of_eq ?_) (Finset.sum_le_sum fun b _ => hrk _)
  simp

end ArtinGaloisProofs.MatchingCount
