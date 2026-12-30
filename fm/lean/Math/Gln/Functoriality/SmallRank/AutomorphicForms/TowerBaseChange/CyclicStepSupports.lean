import Gln.Functoriality.SmallRank.AutomorphicForms.TowerBaseChange.SplitPlaceIsometry
import Gln.Functoriality.SmallRank.AutomorphicForms.TensorProduct.LocalFactorsOnClasses
import Gln.Functoriality.SmallRank.ClassFieldTheory.CyclicExtensions.GrunwaldPrimeDegree
import Gln.Functoriality.SmallRank.NumberFields.PlacesInExtensions.Basic
import Gln.Functoriality.SmallRank.NumberFields.PlacesInExtensions.HeckeCharacterComponents
section
open NumberField IsDedekindDomain Filter Matrix
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace AutomorphicTensorProduct
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions BaseChangeAndInduction
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm)
section
variable {x y : Pt}
theorem mu_add₂ (S T : Multiset (Cl x)) : mu (S + T) = mu S + mu T := by simp [mu]
theorem mu_cons (a : Cl x) (T : Multiset (Cl x)) : mu (a ::ₘ T) = dm a ^ 2 + mu T := by simp [mu]
structure PreservesRankAndTwists (B : Cl x → Multiset (Cl y)) : Prop where
  cuspCondition₂ : ∀ a, Cu a → AllCuspidal (B a)
  rk : ∀ a, Cu a → rk (B a) = dm a
  tw : ∀ a z, Cu a → B (tw (nu x z) a) = (B a).map (tw (nu y z))
theorem PreservesRankAndTwists.mu_le {B : Cl x → Multiset (Cl y)} (h : PreservesRankAndTwists B) {a : Cl x} (ha : Cu a) : mu (B a) ≤ dm a ^ 2 := by
  rw [← h.rk a ha]; exact mu_le_rk _
theorem PreservesRankAndTwists.mu_bind_le {B : Cl x → Multiset (Cl y)} (h : PreservesRankAndTwists B) {S : Multiset (Cl x)} (hS : AllCuspidal S) : mu (S.bind B) ≤ mu S := by
  rw [mu_bind, mu]
  exact Multiset.sum_map_le_sum_map _ _ fun a m => h.mu_le (hS a m)
theorem PreservesRankAndTwists.alt {B : Cl x → Multiset (Cl y)} (h : PreservesRankAndTwists B) {S : Multiset (Cl x)} (hS : AllCuspidal S) {a : Cl x} (ha : a ∈ S) :
    mu (S.bind B) < mu S ∨ ∃ b, B a = {b} ∧ dm b = dm a := by
  by_cases hc : 2 ≤ (B a).card
  · left
    have h1 : mu (B a) < dm a ^ 2 := by
      rw [← h.rk a (hS a ha)]; exact mu_lt_rk _ (fun b m => (h.cuspCondition₂ a (hS a ha) b m).pos) hc
    obtain ⟨T, rfl⟩ := Multiset.exists_cons_of_mem ha
    have hT : AllCuspidal T := fun b m => hS b (Multiset.mem_cons_of_mem m)
    have h2 := h.mu_bind_le hT
    rw [Multiset.cons_bind, mu_add₂, mu_cons]
    omega
  · right
    have hp := (hS a ha).pos
    have hr := h.rk a (hS a ha)
    have h1 : (B a).card = 1 := by
      rcases Nat.lt_or_ge (B a).card 1 with h0 | h0
      · have : B a = 0 := Multiset.card_eq_zero.1 (by omega)
        rw [this] at hr; simp at hr; omega
      · omega
    obtain ⟨b, hb⟩ := Multiset.card_eq_one.1 h1
    exact ⟨b, hb, by rw [hb] at hr; simpa using hr⟩
end
section
variable {k k' : Fld} [NumberField k] [NumberField k'] {d : ℕ} {s : G} {σ : k' ≃+* k'} {η : Hecke k}
theorem exists_isobaricSupport_eq_bind (I : In) (F : Fl) [IsCMField k] [IsCMField k'] (C : CycExt k k' d s σ η) (hd : d.Prime) (hk : IsUnramifiedCMField k) (hk' : IsUnramifiedCMField k')
    {v : Pl k} {w : Pl k'} (hw : und C.le w = v) : ∃ B : Cl (ptV k v) → Multiset (Cl (ptV k' w)), PreservesRankAndTwists B ∧
    ∀ (A : Isob k) (A' : Isob k'), Unit A → Unit A' → WBC C.le A A' → isobaricSupport A' w = (isobaricSupport A v).bind B := by
  by_cases hv : SplitIn C.le v
  · obtain ⟨e, he⟩ := exists_isSplitCompletionIso_of_splitIn F.places C hd hw hv
    have tp := TP_of_split_place F.places C hd hw hv he
    refine ⟨fun a => {pull e.symm.toRingHom a}, ⟨fun a ha b m => ?_, fun a ha => ?_, fun a z ha => ?_⟩, fun A A' u u' hb => ?_⟩
    · rw [Multiset.mem_singleton.1 m]; exact cuspidal_pull_class tp.symm ha
    · simpa using rank_pull_class tp.symm a
    · rw [Multiset.map_singleton]; exact congrArg (fun t => ({t} : Multiset _)) (pull_twist_nu tp.symm z a)
    · have := ((I.locS k k' d s σ η C hd hk hk' A A' u u').2 hb).1 v w e he
      rw [this]; simp [Multiset.bind_singleton]
  · obtain ⟨w', hw'⟩ := (not_splitIn_iff_placesOver_eq_singleton F.places C hd v).1 hv
    have hov : ov C.le v = {w} := by
      have : w ∈ ov C.le v := mem_placesOver₅.2 hw
      rw [hw'] at this ⊢; rw [Finset.mem_singleton.1 this]
    obtain ⟨B, b1, b2, -, -, -⟩ := I.locBC2 k k' d s σ η C hd hk hk' v w hov
    refine ⟨B, ⟨fun a ha => (b2 a ha).1, fun a ha => (b2 a ha).2.1, fun a z ha => ?_⟩, b1⟩
    rw [(b2 a ha).2.2 _ (nu_cont z), characterCompNorm_nu hw]
end
end AutomorphicTensorProduct
end
end
section
open NumberField IsDedekindDomain Filter Matrix
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace AutomorphicTensorProduct
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions BaseChangeAndInduction
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm)
variable {Bs : Set (Ideal Zb)}
theorem isUnramifiedCMField_of_tower {k k' : Fld} (t : Tower Bs k k') [NumberField k] [IsCMField k] [NumberField k'] [IsCMField k']
    (hb : IsUnramifiedCMField k) : IsUnramifiedCMField k' := by
  cases t with
  | refl => exact hb
  | @step m _ i1 i2 i3 i4 d s σ η C t hd hu hv => exact hu
theorem isCMField_of_tower {k k' : Fld} (t : Tower Bs k k') [NumberField k] [IsCMField k] : IsCMField k' := by
  cases t with
  | refl => infer_instance
  | @step m _ i1 i2 i3 i4 d s σ η C t hd hu hv => exact i4
theorem inertiaDegree_refl {k : Fld} [NumberField k] (h : k ≤ k) (w : Pl k) : fd h w = 1 := by
  have e := BaseChangeAndInduction.fd_trans h h w
  have u : und h w = w := AutomorphicTensorProduct.placeUnder_refl₃ w
  rw [u] at e
  have p := BaseChangeAndInduction.fd_pos h w
  exact (Nat.eq_of_mul_eq_mul_left p (by simpa using e.symm : fd h w * fd h w = fd h w * 1))
def Fol {k k' : Fld} [NumberField k] [NumberField k'] (v : Pl k) (w : Pl k') (A Q : Isob k) (A' Q' : Isob k') (a : Cl (ptV k v))
    (z : ℂ) (R : Multiset (Cl (ptV k v))) : Prop :=
  mu (isobaricSupport A' w) < mu (isobaricSupport A v) ∨ ∃ a' ∈ isobaricSupport A' w, dm a' = dm a ∧ ∃ R', isobaricSupport Q' w = tw (nu _ z) a' ::ₘ R' ∧ (PS R → PS R')
theorem splitPlace_supportLift (I : In) (F : Fl) (bt : BaseChangeAlongTowers) {k k' : Fld} (t : Tower Bs k k') : ∀ [NumberField k] [IsCMField k] [NumberField k']
    [IsCMField k'] (hk : IsUnramifiedCMField k) (h : k ≤ k') (v : Pl k) (w : Pl k') (_ : und h w = v) (A Q : Isob k) (A' Q' : Isob k')
    (a : Cl (ptV k v)) (z : ℂ) (R : Multiset (Cl (ptV k v))), Unit A → Unit Q → Unit A' → Unit Q' → WBC h A A' → WBC h Q Q' →
    a ∈ isobaricSupport A v → isobaricSupport Q v = tw (nu _ z) a ::ₘ R → Fol v w A Q A' Q' a z R := by
  induction t with
  | refl =>
    intro _ _ _ _ hk h v w hv A Q A' Q' a z R uA uQ uA' uQ' eA eQ ha hQ
    have u : und h w = w := AutomorphicTensorProduct.placeUnder_refl₃ w
    obtain rfl : w = v := u.symm.trans hv
    have key : ∀ {X X' : Isob _}, Unit X → Unit X' → WBC h X X' → X' = X := fun {X X'} a b e => I.smo _ _ _ b a (by
      filter_upwards [e] with w₁ e₁
      rw [e₁, inertiaDegree_refl h w₁, show und h w₁ = w₁ from AutomorphicTensorProduct.placeUnder_refl₃ w₁]; simp)
    obtain rfl := key uA uA' eA
    obtain rfl := key uQ uQ' eQ
    exact Or.inr ⟨a, ha, rfl, R, hQ, id⟩
  | @step k₁ k₂ i1 i2 i3 i4 d s σ η C t hd hu hv ih =>
    intro _ _ _ _ hk h v w hvw A Q A₂ Q₂ a z R uA uQ uA₂ uQ₂ eA eQ ha hQ
    have h₁ : _ ≤ k₁ := tower_le t
    have hk₁ := isUnramifiedCMField_of_tower t hk
    obtain ⟨A₁, uA₁, bA⟩ := bt.1 _ hk Bs k₁ h₁ A t uA
    obtain ⟨Q₁, uQ₁, bQ⟩ := bt.1 _ hk Bs k₁ h₁ Q t uQ
    have lift : ∀ {X : Isob _} {X₁ : Isob k₁} {X₂ : Isob k₂}, Unit X₁ → Unit X₂ → WBC h₁ X X₁ → WBC h X X₂ → WBC C.le X₁ X₂ := by
      intro X X₁ X₂ u₁ u₂ b₁ b₂
      obtain ⟨X₃, u₃, b₃, -⟩ := I.bc k₁ k₂ d s σ η C hd hk₁ hu X₁ u₁
      have := ((I.wops _ k₁ h₁ X X X₁ X₁).2 b₁).2.2.2.2.2 k₂ C.le X₃ b₃
      rw [I.smo k₂ X₂ X₃ u₂ u₃ (by filter_upwards [b₂, this] with w₁ e e'; rw [e, e'])]
      exact b₃
    have lA := lift uA₁ uA₂ bA eA
    have lQ := lift uQ₁ uQ₂ bQ eQ
    set w₁ := und C.le w with hw₁
    have e₁ : und h₁ w₁ = v := (BaseChangeAndInduction.placeUnder_trans₂ h₁ C.le w).symm.trans hvw
    obtain ⟨B, sB, hB⟩ := exists_isobaricSupport_eq_bind I F C hd hk₁ hu (rfl : und C.le w = w₁)
    have cusA₁ := BaseChangeAndInduction.LocalBaseChange₃.allCuspidal_isobaricSupport_of_global I.glob A₁ w₁
    have cusQ₁ := BaseChangeAndInduction.LocalBaseChange₃.allCuspidal_isobaricSupport_of_global I.glob Q₁ w₁
    have hA₂ := hB A₁ A₂ uA₁ uA₂ lA
    have hQ₂ := hB Q₁ Q₂ uQ₁ uQ₂ lQ
    have hle : mu (isobaricSupport A₂ w) ≤ mu (isobaricSupport A₁ w₁) := hA₂ ▸ sB.mu_bind_le cusA₁
    rcases ih hk h₁ v w₁ e₁ A Q A₁ Q₁ a z R uA uQ uA₁ uQ₁ bA bQ ha hQ with lt | ⟨a₁, m₁, d₁, R₁, q₁, p₁⟩
    · exact Or.inl (hle.trans_lt lt)
    rcases sB.alt cusA₁ m₁ with lt | ⟨a₂, b₂, d₂⟩
    · have mono := (bt.2 _ hk Bs k₁ h₁ A A₁ w₁ t uA uA₁ bA).1
      rw [e₁] at mono
      rw [← hA₂] at lt
      exact Or.inl (lt.trans_le mono)
    · have cu₁ := cusA₁ a₁ m₁
      refine Or.inr ⟨a₂, ?_, d₂.trans d₁, R₁.bind B, ?_, fun pR => ?_⟩
      · rw [hA₂]; exact Multiset.mem_bind.2 ⟨a₁, m₁, by rw [b₂]; simp⟩
      · rw [hQ₂, q₁, Multiset.cons_bind, sB.tw a₁ z cu₁, b₂]; simp
      · intro e me
        obtain ⟨r, mr, me'⟩ := Multiset.mem_bind.1 me
        have pr := p₁ pR r mr
        have cr := cuspidal_of_rank_eq_one pr
        have hr := sB.rk r cr
        have le : dm e ≤ BaseChangeAndInduction.rk (B r) := Multiset.le_sum_of_mem (Multiset.mem_map_of_mem _ me')
        have := (sB.cuspCondition₂ r cr e me').pos
        omega
theorem keep (I : In) (F : Fl) (bt : BaseChangeAlongTowers) : Keep := by
  intro k _ _ hk Bs k' _ h A A' w t uA uA' e a ha
  have : IsCMField k' := isCMField_of_tower t
  rcases splitPlace_supportLift I F bt t hk h _ w rfl A A A' A' a 0 ((isobaricSupport A _).erase a) uA uA uA' uA' e e ha
    (by rw [BaseChangeAndInduction.nu_zero, tw_one, Multiset.cons_erase ha]) with lt | ⟨a', m, d, -⟩
  · exact Or.inl lt
  · exact Or.inr ⟨a', m, d⟩
end AutomorphicTensorProduct
end
end
