import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Ladder.FieldTowers.Termination
import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Ladder.ProPGroup
import Gln.ArtinConjecture.AllFields.GaloisPoints.LargeLevels
noncomputable section
namespace ArtinAllFields.EisensteinLadder.FieldTowers₂
open ArtinSoluble Gal
variable {p : ℕ} [hp : Fact p.Prime] {E : ImagQuad p} {F K K' : Fld E} {S B : F.Lev} {N H : Subgroup (𝔾 p)} {V A : Set (Place p)} {k : ℕ}

structure Floor (S B : F.Lev) (N H : Subgroup (𝔾 p)) (V : Set (Place p)) (k : ℕ) (K : Fld E) : Prop where
  layer : Layer S k K
  wit : HasWildWitnesses K N
  onto : ∀ g ∈ H, ∃ g' ∈ K.G, g⁻¹ * g' ∈ pKer S
  split : ∀ v ∈ V, v.Split F.G K.G
  unram : ∀ w ∈ B, w ∉ S → w.Unram F.G K.G

theorem Floor.exists_le_killsLocalCondition (h : Floor S B N H V k K) (hS : S.IsDeep) (hN : IsGalPExt p F.G N) (hB : S ≤ B) (hV : ∀ v ∈ V, v ∈ B ∧ v ∉ A)
    (hA : IsStable K.G A) (sub : ∀ w ∈ A, w ∈ S) : ∃ K' ≤ K, Floor S B N H V k K' ∧ ∀ w ∈ A, EffacesAtPlace F N k K' w := by
  refine advancingStep_induction hN A k (fun L => L ≤ K → Floor S B N H V k L → ∃ K' ≤ K, Floor S B N H V k K' ∧ ∀ w ∈ A, EffacesAtPlace F N k K' w)
    (fun L e le h => ⟨L, le, h, e⟩) (fun L ih le h => ?_) h.layer.le le_rfl h
  have l := h.layer.le
  obtain ⟨u, -, fr, L', ψ, s, -, ram, wit, adv, sp, -⟩ := exists_auxiliary_step_adv hN l h.wit (B.above l) (hA.mono le) (fun w hw => hB (sub w hw))
    (fun w hw => deep_above hS l w (sub w hw)) isFrobeniusDense_univ
  refine ih L' ψ s adv (s.le.trans le) ⟨h.layer.step s fun w hw t un => .inl (sp w (hB hw) fun a => (adv w a).tame t un), wit, fun g hg => ?_,
    fun v hv g hg => sp v (hV v hv).1 (hV v hv).2 ⟨hg.1, h.split v hv hg⟩,
    fun w a b g hg => sp w a (mt (sub w) b) ⟨w.I_le_D hg.1, h.unram w a b hg⟩⟩
  obtain ⟨a, ha, e⟩ := h.onto g hg
  obtain ⟨b, hb, e'⟩ := exists_lift_of_ram (S := B.above l) s (mt (Fld.Lev.mem_primes _).2 fr.notMem) ram ha
  exact ⟨b, hb, Place.Aux.tr e (pKer_anti (S' := B.above l) l hB e')⟩

theorem Floor.exists_le (h : Floor S B N H V k K) (hS : S.IsDeep) {Z} (thin : IsThin S N Z) (h0 : N ≤ H) (hB : S ≤ B) (hV : ∀ v ∈ V, v ∈ B)
    (hVH : ∀ v ∈ V, v.D ⊓ F.G ≤ H) :
    ∃ K', Floor S B N H V k K' ∧ K'.G ≤ H ∧ ∀ w ∈ S, (∃ v ∈ V, ∃ g ∈ H, w = g • v) ∨ EffacesAtPlace F N k K' w := by
  have := finiteIndex thin.galois
  have := Subgroup.finiteIndex_of_le h0
  induction hn : H.relIndex K.G using Nat.strong_induction_on generalizing K with | _ n ih
  subst hn
  have l := h.layer.le
  obtain ⟨L, le, hL, eff⟩ := h.exists_le_killsLocalCondition (A := {w | w ∈ S ∧ ¬ ∃ v ∈ V, ∃ g ∈ K.G, w = g • v}) hS thin.galois hB
    (fun v hv => ⟨hV v hv, fun a => a.2 ⟨v, hv, 1, one_mem _, (one_smul _ _).symm⟩⟩)
    (fun g hg w hw => ⟨(S.smul_mem_iff (l hg)).2 hw.1, fun ⟨v, hv, a, ha, e⟩ =>
      hw.2 ⟨v, hv, g⁻¹ * a, mul_mem (inv_mem hg) ha, by rw [mul_smul, ← e, inv_smul_smul]⟩⟩) fun _ a => a.1
  by_cases c : K.G ≤ H
  · exact ⟨L, hL, fun _ hg => c (le hg), fun w hw => or_iff_not_imp_left.2 fun a => eff w ⟨hw, fun ⟨v, hv, g, hg, e⟩ => a ⟨v, hv, g, c hg, e⟩⟩⟩
  obtain ⟨ψ, f1, f2, f3, f4⟩ := exists_class thin.galois l h0 c
  by_cases z : (fun g => ψ (Fld.res le g)) = 0
  · exact ih _ (f1.relIndex_lt f3 f4 le fun g hg => congrFun z ⟨g, hg⟩) hL rfl
  have van : ∀ w ∈ S, (∀ g : K.G, ↑g ∈ w.D → ψ g = 0) ∨ EffacesAtPlace F N k L w := fun w hw => or_iff_not_imp_left.2 fun m => eff w ⟨hw, by
    rintro ⟨v, hv, a, ha, rfl⟩
    exact m (f1.van_smul (fun x hx => f3 x (hVH v hv ⟨hx, l x.2⟩)) ⟨a, ha⟩)⟩
  obtain ⟨L', s⟩ := mk_step (deep_above (deep_above hS l) le)
    (homs_res ((S.above l).mem_homs_zmod.2 ⟨f1, f2, fun w hw g hg => f3 g (h0 (thin.unram w hw ⟨hg, l g.2⟩))⟩) le) z
    (fun w hw g hg _ => (van w (S.isLevel.pPlaces_subset hw)).elim (· _ hg) fun e => f3 _ (h0 (e.1 hw ⟨hg, g.2⟩)))
    fun w hw => (hL.wit w hw).imp fun g a => ⟨a.1, a.2.1, f3 _ (h0 a.2.2)⟩
  have mem : ∀ g ∈ L.G, g ∈ H → g ∈ L'.G := fun g hg m => (s.ker ⟨g, hg⟩).2 (f3 _ m)
  refine ih _ (f1.relIndex_lt (D' := L'.G) f3 f4 (s.le.trans le) fun g hg => (s.ker ⟨g, s.le hg⟩).1 hg) (K := L')
    ⟨hL.layer.step s fun w hw t _ => (van w hw).imp (fun e g hg => (s.ker ⟨g, hg.2⟩).2 (e _ hg.1)) (·.2 t),
      (wit_iff_of_isStep s).2 fun w hw => (hL.wit w hw).imp fun g a => ⟨a.1, a.2.1, a.2.2, f3 _ (h0 a.2.2)⟩, fun g hg => ?_,
      fun v hv g hg => mem g (hL.split v hv hg) (hVH v hv hg), fun w a b g hg => mem g (hL.unram w a b hg) (h0 (thin.unram w b hg))⟩ rfl
  obtain ⟨a, ha, e⟩ := hL.onto g hg
  exact ⟨a, mem a ha (Place.Aux.mem hg (h0 (Subgroup.mem_sInf.1 e N ⟨thin.galois, thin.unram⟩))), e⟩

theorem exists_layer (hS : S.IsDeep) {Z} (thin : IsThin S N Z) (h0 : N ≤ H) (h1 : H ≤ F.G) (hV : V.Finite) (hVH : ∀ v ∈ V, v.D ⊓ F.G ≤ H)
    (B : F.Lev) (k : ℕ) : ∃ F', Layer S k F' ∧ F'.G ≤ H ∧ (∀ g ∈ H, ∃ g' ∈ F'.G, g⁻¹ * g' ∈ pKer S) ∧ (∀ v ∈ V, v.Split F.G F'.G) ∧
      (∀ w ∈ B, w ∉ S → w.Unram F.G F'.G) ∧ ∀ w ∈ S, (∃ v ∈ V, ∃ g ∈ H, w = g • v) ∨ EffacesAtPlace F N k F' w := by
  have : Floor S ⟨_, (S ⊔ B).isLevel.union (isPrimeSet_primesOf F.G (hV.image _))⟩ N H V k F :=
    ⟨.refl, fun w hw => (thin.witness w hw).imp fun _ a => ⟨a.1, a.2.1, a.2.2.1⟩, fun g hg => ⟨g, h1 hg, by simp⟩, fun _ _ => inf_le_right,
      fun _ _ _ => inf_le_right⟩
  obtain ⟨K, h, le, e⟩ := this.exists_le hS thin h0 (fun _ h => .inl (.inl h)) (fun v hv => .inr ⟨v, hv, 1, one_mem _, one_smul _ _⟩) hVH
  exact ⟨K, h.layer, le, h.onto, h.split, fun w hw => h.unram w (.inl (.inr hw)), e⟩
end ArtinAllFields.EisensteinLadder.FieldTowers₂
