import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.InseparableDescent.KernelSubfieldForm

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties PadicSections.G.DerivationOnSubset

def PBasisWithDerivationKernel : Prop :=
  ∀ (p : ℕ) (k Ω : Type) [Field k] [Field Ω] [Algebra k Ω], p.Prime → IsUniversalDomain p k k Ω →
    ∀ L : Subfield k, SL p L → IsSeparableOverFinitelyGenerated L →
    ∃ (r : ℕ) (x : Fin r → k) (Dd : Fin r → Ω → Ω), (∀ i, x i ∈ L) ∧ (∀ i, DerOn (iO L) (Dd i)) ∧
      (∀ i j, Dd i (algebraMap k Ω (x j)) = if i = j then 1 else 0) ∧
      (∀ i, ∀ c ∈ iO (Lpw p 1 L), Dd i c = 0) ∧
      (∀ E : Ω → Ω, DerOn (iO L) E → (∀ j, E (algebraMap k Ω (x j)) = 0) →
        (∀ c ∈ iO (Lpw p 1 L), E c = 0) → ∀ c ∈ iO L, E c = 0) ∧
      (∀ c ∈ iO L, (∀ i, Dd i c = 0) → c ∈ iO (Lpw p 1 L))

theorem u1_of_parts2 (hP : PBasisWithDerivationKernel) (hL : U1L) (hU : U1U) (hT : DerivationActionAndKernel) (hIt : DerivationPthIterate) : U1 := by
  intro p k Ω _ _ _ hp hUm C hC hg L F₁ hSL hAr hF hks
  obtain ⟨r, x, Dd, hxL, hDd, hDx, hDL', hDker, hkerL⟩ := hP p k Ω hp hUm L hSL hAr
  have hlift : ∀ i, ∃ δ : C.F → C.F, DerOn F₁ δ ∧
      (∀ b ∈ iO L, δ (algebraMap Ω C.F b) = algebraMap Ω C.F (Dd i b)) ∧
      ∀ V : C.CurvePlace₂, ∀ f ∈ F₁, f ∈ V.1 → δ f ∈ V.1 :=
    fun i => hL p k Ω hp hUm C hC hg L F₁ hSL hF (Dd i) (hDd i)
      (fun Δ ks h => hks Δ (Dd i) ks (hDd i) h)
  choose δ hδD hδl hδr using hlift
  have hι : ∀ c : k, algebraMap k C.F c = algebraMap Ω C.F (algebraMap k Ω c) :=
    fun c => IsScalarTower.algebraMap_apply k Ω C.F c
  have hmem : ∀ (M : Subfield k), ∀ c ∈ M, algebraMap k Ω c ∈ iO M :=
    fun M c hc => Subfield.mem_map.2 ⟨c, hc, rfl⟩
  have hLL : Lpw p 1 L ≤ L := by
    unfold Lpw
    rw [Subfield.closure_le]
    rintro y ⟨c, hc, rfl⟩
    exact L.pow_mem hc _
  have hD0 : ∀ i, Dd i 0 = 0 := fun i => derOn_zero (hDd i)
  have hD1 : ∀ i, Dd i 1 = 0 := fun i => derOn_one (hDd i)
  have hDm : ∀ i, ∀ b ∈ iO L, Dd i b ∈ iO L := fun i b hb => (hDd i b hb b hb).1
  have hx : ∀ i j, δ i (algebraMap k C.F (x j)) = if i = j then 1 else 0 := by
    intro i j
    rw [hι, hδl i _ (hmem _ _ (hxL j)), hDx]
    split_ifs <;> simp
  have hL' : ∀ i, ∀ c ∈ Lpw p 1 L, δ i (algebraMap k C.F c) = 0 := by
    intro i c hc
    rw [hι, hδl i _ (hmem _ _ (hLL hc)), hDL' i _ (hmem _ _ hc), map_zero]
  have hDite : ∀ i (j l : Fin r), Dd i (if j = l then (1 : Ω) else 0) = 0 := by
    intro i j l; split_ifs
    · exact hD1 i
    · exact hD0 i
  have hcomm : ∀ i j, ∀ f ∈ F₁, δ i (δ j f) = δ j (δ i f) := by
    intro i j f hf
    refine sub_eq_zero.1 (hU p k Ω hp hUm C hC hg L F₁ hSL hF (fun f => δ i (δ j f) - δ j (δ i f))
      (derOn_comm (hδD i) (hδD j)) ?_ ?_ f hf)
    · intro b hb
      rw [hδl j b hb, hδl i _ (hDm j b hb), hδl i b hb, hδl j _ (hDm i b hb), ← map_sub]
      have : Dd i (Dd j b) - Dd j (Dd i b) = 0 :=
        hDker (fun c => Dd i (Dd j c) - Dd j (Dd i c)) (derOn_comm (hDd i) (hDd j))
          (fun l => by rw [hDx j l, hDx i l, hDite, hDite, sub_zero])
          (fun c hc => by rw [hDL' j c hc, hDL' i c hc, hD0, hD0, sub_zero]) b hb
      rw [this, map_zero]
    · intro V g hg hV
      exact sub_mem (hδr i V _ ((hδD j g hg g hg).1) (hδr j V g hg hV))
        (hδr j V _ ((hδD i g hg g hg).1) (hδr i V g hg hV))
  have hcF : CharP C.F p := by
    have := hUm.1
    exact charP_of_injective_algebraMap (algebraMap k C.F).injective p
  have hcO : CharP Ω p := by
    have := hUm.1
    exact charP_of_injective_algebraMap (algebraMap k Ω).injective p
  have hit : ∀ i (n : ℕ), ∀ b ∈ iO L, (δ i)^[n] (algebraMap Ω C.F b) = algebraMap Ω C.F ((Dd i)^[n] b) ∧
      (Dd i)^[n] b ∈ iO L := by
    intro i n
    induction n with
    | zero => intro b hb; exact ⟨rfl, hb⟩
    | succ n ih =>
      intro b hb
      obtain ⟨h1, h2⟩ := ih b hb
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', h1, hδl i _ h2]
      exact ⟨rfl, hDm i _ h2⟩
  have hit0 : ∀ i (n : ℕ), (Dd i)^[n] 0 = 0 := by
    intro i n
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply', ih, hD0]
  have hitF : ∀ i (n : ℕ), ∀ V : C.CurvePlace₂, ∀ f ∈ F₁, f ∈ V.1 → (δ i)^[n] f ∈ F₁ ∧ (δ i)^[n] f ∈ V.1 := by
    intro i n V
    induction n with
    | zero => intro f hf hV; exact ⟨hf, hV⟩
    | succ n ih =>
      intro f hf hV
      obtain ⟨h1, h2⟩ := ih f hf hV
      rw [Function.iterate_succ_apply']
      exact ⟨(hδD i _ h1 _ h1).1, hδr i V _ h1 h2⟩
  have hp1 : p = (p - 1) + 1 := (Nat.succ_pred_eq_of_pos hp.pos).symm
  have hp2 : p = (p - 2) + 1 + 1 := by have := hp.two_le; omega
  have hnil : ∀ i, ∀ f ∈ F₁, (δ i)^[p] f = 0 := by
    intro i f hf
    refine hU p k Ω hp hUm C hC hg L F₁ hSL hF ((δ i)^[p]) (hIt C.F p hp hcF F₁ (δ i) (hδD i))
      ?_ ?_ f hf
    · intro b hb
      rw [(hit i p b hb).1]
      have : (Dd i)^[p] b = 0 :=
        hDker ((Dd i)^[p]) (hIt Ω p hp hcO (iO L) (Dd i) (hDd i))
          (fun l => by rw [hp2, Function.iterate_succ_apply, Function.iterate_succ_apply, hDx i l, hDite, hit0])
          (fun c hc => by rw [hp1, Function.iterate_succ_apply, hDL' i c hc, hit0]) b hb
      rw [this, map_zero]
    · intro V g hg hV; exact (hitF i p V g hg hV).2
  have hδL : ∀ i, ∀ c ∈ L, ∃ c' ∈ L, δ i (algebraMap k C.F c) = algebraMap k C.F c' := by
    intro i c hc
    obtain ⟨c', hc', he⟩ := Subfield.mem_map.1 (hDm i _ (hmem _ _ hc))
    refine ⟨c', hc', ?_⟩
    rw [hι, hδl i _ (hmem _ _ hc), ← he, hι]
  have hker : ∀ c ∈ L, (∀ i, δ i (algebraMap k C.F c) = 0) → c ∈ Lpw p 1 L := by
    intro c hc h0
    have h1 : ∀ i, Dd i (algebraMap k Ω c) = 0 := by
      intro i
      have := h0 i
      rw [hι, hδl i _ (hmem _ _ hc)] at this
      exact (algebraMap Ω C.F).injective (this.trans (map_zero _).symm)
    obtain ⟨c', hc', he⟩ := Subfield.mem_map.1 (hkerL _ (hmem _ _ hc) h1)
    rwa [← (algebraMap k Ω).injective he]
  exact hT p k Ω hp hUm C hC L F₁ hSL hF r x δ hxL hδD hx hL' hδL hker hcomm hnil hδr

end PadicSections.G.Mv
