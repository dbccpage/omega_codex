import Gln.ArtinConjecture.GaloisFields.LFunctions.WickPairings.Continuity
set_option autoImplicit false
open MeasureTheory Complex Filter
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.A6Legs
open ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AW.TowerWithFamilies ArtinGalois.A6 ArtinGalois.LabelledConfigurationBounds ArtinGaloisProofs.IdlePieceBound

variable {B : Base} {W : TowerWithFamilies B} {c : Consts} {i : W.Fam} {e₂ Kn Kw : ℝ}

def Good (W : TowerWithFamilies B) (c : Consts) (i : W.Fam) (k : ℕ) (G : List (Grp B) → ℂ) : Prop :=
  ∃ b, 0 ≤ b ∧ BoundedOnMainAndAuxiliaryGroups W c i k (fun (_ : Unit) gs => G gs) b

lemma good_zero (hx : Cx W c i e₂ Kn Kw) (k : ℕ) : Good W c i k (fun _ => 0) ∧ tot W c i e₂ k (fun _ => 0) = 0 := by
  have h : BoundedOnMainAndAuxiliaryGroups W c i k (fun (_ : Unit) (_ : List (Grp B)) => (0 : ℂ)) 0 := fun Y _ x _ p₀ ps _ _ _ _ => ⟨continuous_const, fun y => by simp⟩
  exact ⟨⟨0, le_rfl, h⟩, by simpa using (tot_ad hx le_rfl h).2 ()⟩

lemma good_lin (hx : Cx W c i e₂ Kn Kw) {k : ℕ} {G G' : List (Grp B) → ℂ} (h : Good W c i k G) (h' : Good W c i k G') (s : ℂ) :
    Good W c i k (fun gs => s * G gs + G' gs) ∧
      tot W c i e₂ k (fun gs => s * G gs + G' gs) = s * tot W c i e₂ k G + tot W c i e₂ k G' := by
  obtain ⟨b, hb, h⟩ := h
  obtain ⟨b', hb', h'⟩ := h'
  refine ⟨⟨‖s‖ * b + b', by positivity, ?_⟩, tot_lin hx hb hb' h h' s ()⟩
  intro Y _ x hx' p₀ ps hp he hl hps
  obtain ⟨c1, b1⟩ := h Y x hx' p₀ ps hp he hl hps
  obtain ⟨c2, b2⟩ := h' Y x hx' p₀ ps hp he hl hps
  refine ⟨(continuous_const.mul c1).add c2, fun y => (norm_add_le _ _).trans (add_le_add ?_ (b2 y))⟩
  rw [norm_mul]; exact mul_le_mul_of_nonneg_left (b1 y) (norm_nonneg _)

lemma tot_Wk_eq_Wk_tot (hx : Cx W c i e₂ Kn Kw) {k : ℕ} {V : Type} (P : V → V → ℂ) : ∀ (n : ℕ) (l : List V) (G : List V → List (Grp B) → ℂ),
    (∀ r, r ⊆ l → Good W c i k (G r)) → Good W c i k (fun gs => WickPairingSum P n l fun r => G r gs) ∧
      tot W c i e₂ k (fun gs => WickPairingSum P n l fun r => G r gs) = WickPairingSum P n l fun r => tot W c i e₂ k (G r) := by
  intro n
  induction n with
  | zero =>
    intro l G h
    rcases l with _ | ⟨a, l⟩
    · simpa [WickPairingSum] using h [] (by simp)
    · simpa [WickPairingSum] using good_zero hx k
  | succ n ih =>
    intro l G h
    rcases l with _ | ⟨a, l⟩
    · simpa [WickPairingSum] using h [] (by simp)
    have hsum : ∀ L : List (V × List V), (∀ q ∈ L, q.2 ⊆ a :: l) →
        Good W c i k (fun gs => (L.map fun q => P a q.1 * WickPairingSum P n q.2 fun r => G r gs).sum) ∧
        tot W c i e₂ k (fun gs => (L.map fun q => P a q.1 * WickPairingSum P n q.2 fun r => G r gs).sum) =
          (L.map fun q => P a q.1 * WickPairingSum P n q.2 fun r => tot W c i e₂ k (G r)).sum := by
      intro L
      induction L with
      | nil => intro _; simpa using good_zero hx k
      | cons q L ihL =>
        intro hL
        obtain ⟨g1, e1⟩ := ih q.2 G fun r hr => h r (List.Subset.trans hr (hL q (by simp)))
        obtain ⟨g2, e2⟩ := ihL fun q' hq' => hL q' (List.mem_cons_of_mem _ hq')
        obtain ⟨g, e⟩ := good_lin hx g1 g2 (P a q.1)
        simp only [List.map_cons, List.sum_cons]
        exact ⟨g, by rw [e, e1, e2]⟩
    obtain ⟨g1, e1⟩ := ih l (fun r => G (a :: r)) fun r hr => h _ (List.cons_subset_cons _ hr)
    obtain ⟨g2, e2⟩ := hsum (picks l) fun q hq => List.Subset.trans (picks_mem l q hq).2.1 (List.subset_cons_self _ _)
    obtain ⟨g, e⟩ := good_lin hx g1 g2 1
    simp only [one_mul] at g e
    simp only [WickPairingSum]
    exact ⟨g, by rw [e, e1, e2]⟩

lemma BoundedOnMainAndAuxiliaryGroups.ite {X : Type} [TopologicalSpace X] {k : ℕ} {G : X → List (Grp B) → ℂ} {b : ℝ} (hb : 0 ≤ b) (h : BoundedOnMainAndAuxiliaryGroups W c i k G b)
    (Q : ℕ → Prop) : BoundedOnMainAndAuxiliaryGroups W c i k (fun x gs => if Q (rkG gs) then G x gs else 0) b := by
  intro Y _ x hx p₀ ps hp he hl hps
  obtain ⟨h1, h2⟩ := h Y x hx p₀ ps hp he hl hps
  have key : ∀ {re : ℝ} {p : Y → Grp B}, IsContinuousGroupFamily W c i re p → ∀ y y', rkL (p y).2 = rkL (p y').2 := by
    rintro re p ⟨α, m, π, t, -, -, -, -, -, e⟩ y y'
    simp [e, rkL, configOnLine, Function.comp_def]
  have hr : ∀ y y', rkG (p₀ y :: ps.map fun p => p y) = rkG (p₀ y' :: ps.map fun p => p y') := fun y y' => by
    simp only [rkG, List.map_cons, List.sum_cons, List.map_map, Function.comp_def, key hp y y']
    congr 2
    exact List.map_congr_left fun p hp' => key (hps p hp') y y'
  refine ⟨?_, fun y => ?_⟩
  · rcases isEmpty_or_nonempty Y with hY | hY
    · exact continuous_of_discreteTopology
    · obtain ⟨y₀⟩ := hY
      by_cases hQ : Q (rkG (p₀ y₀ :: ps.map fun p => p y₀))
      · refine h1.congr fun y => ?_
        dsimp only
        rw [if_pos (by rw [hr y y₀]; exact hQ)]
      · refine (continuous_const (y := (0 : ℂ))).congr fun y => ?_
        dsimp only
        rw [if_neg (by rw [hr y y₀]; exact hQ)]
  · dsimp only
    split_ifs
    · exact h2 y
    · simpa using hb

lemma Wk_congr_of_length_le {V : Type} (P : V → V → ℂ) : ∀ (n : ℕ) (l : List V) (G G' : List V → ℂ),
    (∀ r, r ⊆ l → r.length ≤ l.length → G r = G' r) → WickPairingSum P n l G = WickPairingSum P n l G' := by
  intro n
  induction n with
  | zero => intro l G G' h; rcases l with _ | ⟨a, l⟩ <;> simp [WickPairingSum, h [] (by simp) (by simp)]
  | succ n ih =>
    intro l G G' h
    rcases l with _ | ⟨a, l⟩
    · simp [WickPairingSum, h [] (by simp) (by simp)]
    · simp only [WickPairingSum]
      rw [ih l _ (fun r => G' (a :: r)) fun r hr hl => h _ (List.cons_subset_cons _ hr) (by simpa using hl)]
      congr 2
      refine List.map_congr_left fun q hq => ?_
      rw [ih q.2 G G' fun r hr hl => h r (List.Subset.trans (List.Subset.trans hr (picks_mem l q hq).2.1) (List.subset_cons_self _ _))
        (by have := (picks_mem l q hq).2.2; simp; omega)]

def MainTermOfRank (W : TowerWithFamilies B) (c : Consts) (i : W.Fam) (e₂ : ℝ) (Q : ℕ → Prop) (a₀ : B.P → ℂ) (la lo : List (B.P → ℂ)) (u : ℂ) : ℂ :=
  tot W c i e₂ la.length fun gs => if Q (rkG gs) then ShiftedIntegrand W i a₀ la lo u gs else 0
def TotalWickPairingRemainder (W : TowerWithFamilies B) (c : Consts) (i : W.Fam) (e₂ : ℝ) (nB : ℕ) (a₀ : B.P → ℂ) (la lo : List (B.P → ℂ)) (u : ℂ) : ℂ :=
  tot W c i e₂ la.length fun gs => WickPairingRemainder W i nB a₀ la lo u gs

variable {M Y K₁ K₂ Kk : ℝ} {nB : ℕ} {a₀ : B.P → ℂ} {U : Set (B.P → ℂ)}

lemma main_eq_signedSplitSum_mainTermOfRank (hP : ArtinGalois.MeanValueSeriesProperties.Point) (h : W.Ax c) (Q : ℕ → Prop) (a₀ : B.P → ℂ) (med : List (B.P → ℂ)) {r : ℕ}
    (lg : Fin r → B.P → ℂ) (u : ℂ) :
    ArtinGalois.LabelledConfigurationBounds.main W c i e₂ Q (sh a₀ u) (med.map (sh · u)) (fun k => sh (lg k) u) =
      SignedSplittingSum (List.ofFn lg) fun la lo => MainTermOfRank W c i e₂ Q a₀ la (med ++ lo) u := by
  rw [ArtinGalois.LabelledConfigurationBounds.main, ← sum_finset_eq_signedSplitSum]
  refine Finset.sum_congr rfl fun s _ => congrArg _ ?_
  simp only [MainTermOfRank, tot, List.length_map, Finset.length_sort]
  congr 1; funext cf; congr 1; funext gs
  rw [← integrand_eq hP h, List.map_append]
  simp only [List.map_map, Function.comp_def]

lemma eq_signedSplitSum_mainTermOfRank_add_error (hx : Cx W c i e₂ Kn Kw) (hv : UnshiftedWickData W c i M Y K₁ K₂ Kk nB a₀ U) {u : ℂ} (hu : u.re = 3 * W.ι i)
    {med : List (B.P → ℂ)} {r : ℕ} {lg : Fin r → B.P → ℂ} (hm : ∀ a ∈ med, a ∈ U) (hl : ∀ k, lg k ∈ U)
    (hr : r ≤ 2 * c.A) (hn : med.length + r ≤ nB) :
    mainPartSum W c i e₂ (sh a₀ u) (med.map (sh · u)) (fun k => sh (lg k) u) =
      SignedSplittingSum (List.ofFn lg) (fun la lo => WickPairingSum (ShiftedPairing₂ u) nB (med ++ lo) fun ρ =>
                          MainTermOfRank W c i e₂ (· ≤ c.R) a₀ la ρ u + MainTermOfRank W c i e₂ (c.R < ·) a₀ la ρ u) +
        SignedSplittingSum (List.ofFn lg) fun la lo => TotalWickPairingRemainder W c i e₂ nB a₀ la (med ++ lo) u := by
  rw [← signedSplittingSum_add, mainPartSum, ← sum_finset_eq_signedSplitSum]
  refine Finset.sum_congr rfl fun s _ => congrArg _ ?_
  have hP := hv.api.2.2.2.2.2.2
  have hla : ∀ a ∈ (s.sort).map lg, a ∈ U := fun a ha => by
    obtain ⟨k, -, rfl⟩ := List.mem_map.1 ha; exact hl k
  have hlo : ∀ a ∈ med ++ (sᶜ.sort).map lg, a ∈ U := fun a ha => by
    rcases List.mem_append.1 ha with ha | ha
    · exact hm a ha
    · obtain ⟨k, -, rfl⟩ := List.mem_map.1 ha; exact hl k
  have hs : s.card ≤ r := by simpa using s.card_le_univ
  have hsc : (sᶜ).card ≤ r := by simpa using (sᶜ).card_le_univ
  have hlen : (med ++ (sᶜ.sort).map lg).length ≤ nB := by simp; omega
  have hk : ((s.sort).map lg).length ≤ 2 * c.A := by simp; omega
  simp only [MainTermOfRank, TotalWickPairingRemainder, List.length_map, Finset.length_sort]
  generalize hA : (s.sort).map lg = la at hla hk ⊢
  generalize hO : med ++ (sᶜ.sort).map lg = lo at hlo hlen ⊢
  have hk' : s.card ≤ 2 * c.A := by omega
  have gQ : ∀ (Q : ℕ → Prop) (ρ : List (B.P → ℂ)), (∀ a ∈ ρ, a ∈ U) → ρ.length ≤ nB →
      Good W c i s.card fun gs => if Q (rkG gs) then ShiftedIntegrand W i a₀ la ρ u gs else 0 := by
    intro Q ρ hρ hρl
    have h := (continuous_bounded_wickPairingRemainder hv (X := Unit) (u := fun _ => u) continuous_const (fun _ => hu) hla hk hρ hρl hk').1
    refine ⟨max 0 (b0 W c i * K₁ * L0 W c i ^ nB), le_max_left _ _, BoundedOnMainAndAuxiliaryGroups.ite (le_max_left _ _) (fun S _ x hx p₀ ps a b d e => ?_) Q⟩
    obtain ⟨h1, h2⟩ := h S x hx p₀ ps a b d e
    exact ⟨h1, fun y => (h2 y).trans (le_max_right _ _)⟩
  have gE : Good W c i s.card fun gs => WickPairingRemainder W i nB a₀ la lo u gs := by
    have h := (continuous_bounded_wickPairingRemainder hv (X := Unit) (u := fun _ => u) continuous_const (fun _ => hu) hla hk hlo hlen hk').2
    refine ⟨max 0 (b0 W c i * (Kk * L0 W c i ^ nB * Y ^ (-c.ϑ / 2))), le_max_left _ _, fun S _ x hx p₀ ps a b d e => ?_⟩
    obtain ⟨h1, h2⟩ := h S x hx p₀ ps a b d e
    exact ⟨h1, fun y => (h2 y).trans (le_max_right _ _)⟩
  let H : (ℕ → Prop) → List (B.P → ℂ) → ℂ := fun Q ρ =>
    tot W c i e₂ s.card fun gs => if Q (rkG gs) then ShiftedIntegrand W i a₀ la ρ u gs else 0
  have gS : ∀ ρ : List (B.P → ℂ), ρ ⊆ lo → ρ.length ≤ nB → Good W c i s.card (fun gs => ShiftedIntegrand W i a₀ la ρ u gs) ∧
      tot W c i e₂ s.card (fun gs => ShiftedIntegrand W i a₀ la ρ u gs) =
        H (· ≤ c.R) ρ + H (c.R < ·) ρ := by
    intro ρ hρ hρl
    obtain ⟨g, e⟩ := good_lin hx (gQ (· ≤ c.R) ρ (fun a ha => hlo a (hρ ha)) hρl)
      (gQ (c.R < ·) ρ (fun a ha => hlo a (hρ ha)) hρl) 1
    simp only [one_mul] at g e
    refine ⟨?_, ?_⟩
    · convert g using 2 with gs
      by_cases h : rkG gs ≤ c.R
      · simp [h, Nat.not_lt.2 h]
      · simp [h, Nat.lt_of_not_le h]
    · refine Eq.trans ?_ e
      congr 1
      funext gs
      by_cases h : rkG gs ≤ c.R
      · simp [h, Nat.not_lt.2 h]
      · simp [h, Nat.lt_of_not_le h]
  let G : List (B.P → ℂ) → List (Grp B) → ℂ := fun ρ gs => if ρ.length ≤ nB then ShiftedIntegrand W i a₀ la ρ u gs else 0
  have hG : ∀ ρ, ρ ⊆ lo → Good W c i s.card (G ρ) := by
    intro ρ hρ
    by_cases h : ρ.length ≤ nB
    · simpa [G, h] using (gS ρ hρ h).1
    · simpa [G, h] using (good_zero hx s.card).1
  obtain ⟨gW, eW⟩ := tot_Wk_eq_Wk_tot hx (ShiftedPairing₂ u) nB lo G hG
  obtain ⟨-, e⟩ := good_lin hx gW gE 1
  simp only [one_mul] at e
  have e1 : ∀ gs, WickPairingSum (ShiftedPairing₂ u) nB lo (fun ρ => G ρ gs) = WickPairingMainPart W i nB a₀ la lo u gs := fun gs =>
    Wk_congr_of_length_le (ShiftedPairing₂ u) nB lo _ _ fun ρ _ hl' => if_pos (hl'.trans hlen)
  have e2 : (fun gs => WickPairingSum (ShiftedPairing₂ u) nB lo (fun ρ => G ρ gs) + WickPairingRemainder W i nB a₀ la lo u gs) =
      fun gs => integrandP W i (sh a₀ u) (la.map (sh · u)) (lo.map (sh · u)) gs := by
    funext gs; rw [e1, integrandP_eq hP hv.ax nB]
  rw [e2, eW] at e
  refine Eq.trans ?_ (e.trans (congrArg (· + _) (Wk_congr_of_length_le (ShiftedPairing₂ u) nB lo _ _ fun ρ hρ hl' => ?_)))
  · simp only [tot]
    congr 1; funext cf; congr 1; funext gs
    subst hA; subst hO
    simp only [List.map_append, List.map_map, Function.comp_def]
  · have h := hl'.trans hlen
    simp only [G, h, if_true]
    exact (gS ρ hρ h).2

end ArtinGaloisProofs.A6Legs
