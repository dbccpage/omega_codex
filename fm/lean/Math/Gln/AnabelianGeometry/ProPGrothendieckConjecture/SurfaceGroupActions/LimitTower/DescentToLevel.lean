import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.LimitTower.Statement
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.FunctionFieldTowers.LevelDescent
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.FunctionFieldTowers.TowerGaloisTheory
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.FunctionFieldTowers.Main

noncomputable section
namespace ProPGrothendieck.SurfaceActionLimitTower.C
open IntermediateField

private theorem af_mem_fx_of_normal₃ {K Q : Type} [Field K] [CharZero K] [IsAlgClosed K] [Group Q] [TopologicalSpace Q]
    (T : BranchedGaloisCover K Q) (M : Subgroup Q) [M.Normal] (q : Q) (w : T.KK) (hw : w ∈ fx K T.af M) :
    T.af q w ∈ fx K T.af M := by
  rw [tower_mem_fixedField_iff] at hw ⊢
  intro d hd
  have h1 : q⁻¹ * d * q ∈ M := by simpa using (‹M.Normal›.conj_mem d hd q⁻¹)
  have e : d * q = q * (q⁻¹ * d * q) := by group
  calc T.af d (T.af q w) = T.af (d * q) w := by rw [map_mul]; rfl
    _ = T.af (q * (q⁻¹ * d * q)) w := by rw [e]
    _ = T.af q (T.af (q⁻¹ * d * q) w) := by rw [map_mul]; rfl
    _ = T.af q w := by rw [hw _ h1]

private theorem mem_adjoin_fixed_of_mem_fx {K Q : Type} [Field K] [CharZero K] [IsAlgClosed K] [Group Q] [TopologicalSpace Q]
    [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q]
    (T : BranchedGaloisCover K Q) (N : IntermediateField K T.KK) {n : ℕ} (hn : IsFunctionFieldOfGenus K N n) {h : ℕ} (ω : Fin h → T.KK)
    (hrt : rt T ω = N) (Γ : Set (RingAut N))
    (hΓ : ∀ γ ∈ Γ, (∀ i j (w : N), w.1 = ω i / ω j → γ w = w) ∧
      ∀ q (y w : N), w.1 = T.af q y → (γ w).1 = T.af q (γ y))
    (W : Subgroup Q) (z : T.KK) (hzN : z ∈ N) (hzW : z ∈ fx K T.af W) :
    z ∈ adjoin K {u | ∃ w : N, w.1 = u ∧ u ∈ fx K T.af W ∧ ∀ γ ∈ Γ, γ w = w} := by
  classical
  by_cases hb : z ∈ (⊥ : IntermediateField K T.KK)
  · exact (bot_le : ⊥ ≤ adjoin K _) hb
  let y' : N := ⟨z, hzN⟩
  let E : IntermediateField K N := (fx K T.af W).comap N.val
  let L : Subfield N :=
    { carrier := {w | ∀ γ ∈ Γ, γ w = w}
      mul_mem' := fun ha hb γ hγ => by rw [map_mul, ha γ hγ, hb γ hγ]
      one_mem' := fun γ _ => map_one γ
      add_mem' := fun ha hb γ hγ => by rw [map_add, ha γ hγ, hb γ hγ]
      zero_mem' := fun γ _ => map_zero γ
      neg_mem' := fun ha γ hγ => by rw [map_neg, ha γ hγ]
      inv_mem' := fun w ha γ hγ => by rw [map_inv₀, ha γ hγ] }
  let c : Subfield N := (algebraMap K N).fieldRange
  let s : Set N := {w | ∃ i j, w.1 = ω i / ω j}
  have hs : ∀ w ∈ s, w ∈ L := by
    rintro w ⟨i, j, hw⟩ γ hγ
    exact (hΓ γ hγ).1 i j w hw
  have hfin : FiniteDimensional E N := (finiteDimensional_and_genus_of_subfield_ne_bot (M' := E) hn ⟨y', hzW⟩ fun h => hb <| by
    obtain ⟨x, hx⟩ := IntermediateField.mem_bot.1 h
    exact IntermediateField.mem_bot.2 ⟨x, congrArg Subtype.val hx⟩).1
  have : FiniteDimensional E.toSubfield N := hfin
  have ht : c ⊔ Subfield.closure s = ⊤ := by
    rw [eq_top_iff]
    intro w _
    have h1 : w.1 ∈ (rt T ω).toSubfield := by rw [hrt]; exact w.2
    rw [rt, adjoin_toSubfield] at h1
    have h2 : Subfield.closure (Set.range (algebraMap K T.KK) ∪ {z | ∃ i j, z = ω i / ω j}) ≤
        (c ⊔ Subfield.closure s).map N.val.toRingHom := by
      rw [Subfield.closure_le]
      rintro _ (⟨y, rfl⟩ | ⟨i, j, rfl⟩)
      · exact ⟨algebraMap K N y, (le_sup_left : c ≤ _) ⟨y, rfl⟩, rfl⟩
      · have hm : ω i / ω j ∈ N := by rw [← hrt]; exact subset_adjoin _ _ ⟨i, j, rfl⟩
        exact ⟨⟨_, hm⟩, (le_sup_right : Subfield.closure s ≤ _) (Subfield.subset_closure ⟨i, j, rfl⟩), rfl⟩
    obtain ⟨w', hw', e⟩ := h2 h1
    rwa [← (Subtype.ext e : w' = w)]
  have hE : ∀ γ ∈ Γ, ∀ w ∈ E.toSubfield, γ w ∈ E.toSubfield := by
    intro γ hγ w hw
    have hw' : w.1 ∈ fx K T.af W := hw
    show (γ w).1 ∈ fx K T.af W
    rw [tower_mem_fixedField_iff] at hw' ⊢
    intro d hd
    exact ((hΓ γ hγ).2 d w w (hw' d hd).symm).symm
  have key := eq_sup_inf_fixed_of_stable L c E.toSubfield Γ s hs ht (by rintro _ ⟨x, rfl⟩; exact E.algebraMap_mem x)
    (fun _ => Iff.rfl) hE
  have h3 : c ⊔ (E.toSubfield ⊓ L) ≤
      (adjoin K {u | ∃ w : N, w.1 = u ∧ u ∈ fx K T.af W ∧ ∀ γ ∈ Γ, γ w = w}).toSubfield.comap N.val.toRingHom := by
    refine sup_le ?_ ?_
    · rintro _ ⟨x, rfl⟩
      exact (adjoin K _).algebraMap_mem x
    · rintro w ⟨h1, h2⟩
      exact subset_adjoin K _ ⟨w, rfl, h1, h2⟩
  rw [← key] at h3
  exact h3 (show y' ∈ E.toSubfield from hzW)

theorem limitTowerDescentStep_of_isomorphism : allEquivariantEmbeddingUnique → allTowerFirstProperty → limitTowerIsomorphism₂ → limitTowerDescentStep := by
  intro _ hONE hISO p _ k _ _ _ K _ _ _ Q _ _ _ _ _ _ g a b hs hi x T G _ r hT hr h
  have hOv : ∀ σ : K ≃+* K, (∀ c, σ (x c) = x c) → ∃ τ, T.LiesOverWithActionFixing σ τ 1 ∅ := by
    intro σ hσ
    obtain ⟨τ, hτ, -⟩ := hISO p K Q a b hs hi T G r σ 1 hT hr (fun _ _ => Iff.rfl)
      (h.mono fun l hl => by
        obtain ⟨_, _, _, hθ⟩ := hl
        obtain ⟨θ, hθ1, -⟩ := hθ σ hσ
        exact ⟨θ, hθ1⟩)
    exact ⟨τ, hτ⟩
  refine ⟨hOv, ?_⟩
  rw [eq_top_iff]
  intro z _
  let S : Subgroup Q :=
    { carrier := {d | T.af d z = z}
      one_mem' := by
        show T.af 1 z = z
        rw [map_one]; rfl
      mul_mem' := fun {a b} ha hb => by
        have ha' : T.af a z = z := ha
        have hb' : T.af b z = z := hb
        show T.af (a * b) z = z
        rw [map_mul]
        show T.af a (T.af b z) = z
        rw [hb', ha']
      inv_mem' := fun {a} ha => by
        have ha' : T.af a z = z := ha
        show T.af a⁻¹ z = z
        calc T.af a⁻¹ z = T.af a⁻¹ (T.af a z) := by rw [ha']
          _ = T.af (a⁻¹ * a) z := by rw [map_mul]; rfl
          _ = z := by rw [inv_mul_cancel, map_one]; rfl }
  obtain ⟨N', hN'⟩ := hONE p K Q a b hs hi T hT ⟨S, T.lin.2 z⟩
  obtain ⟨l, hl1, hl2, hh, ω, hrt, hθ⟩ := ((hr.2 N').and ((hr.2 ⟨S, T.lin.2 z⟩).and h)).exists
  have hMo : IsOpen ((r l).ker : Set Q) := (hr.1 l).2
  have hyp230 := hN' { toSubgroup := (r l).ker, isOpen' := hMo } hl1
  have hzM : z ∈ fx K T.af (r l).ker := (tower_mem_fixedField_iff T _ z).2 fun d hd => hl2 hd
  have hzS : z ∈ fx K T.af S := (tower_mem_fixedField_iff T _ z).2 fun d hd => hd
  obtain ⟨⟨n, hn⟩, -⟩ := (ga_holds₂ K Q T).2.1 _ hMo
  let Γ : Set (RingAut (fx K T.af (r l).ker)) := {γ | ∃ σ : K ≃+* K, (∀ c, σ (x c) = x c) ∧
    IsSemilinearLevelMap T (r l).ker σ id γ ∧ ∀ i j (w : fx K T.af (r l).ker), w.1 = ω i / ω j → γ w = w}
  have hΓ : ∀ γ ∈ Γ, (∀ i j (w : fx K T.af (r l).ker), w.1 = ω i / ω j → γ w = w) ∧
      ∀ q (y w : fx K T.af (r l).ker), w.1 = T.af q y → (γ w).1 = T.af q (γ y) := by
    rintro γ ⟨_, _, hγ1, hγ2⟩
    exact ⟨hγ2, hγ1.2⟩
  have hz := mem_adjoin_fixed_of_mem_fx T _ hn ω hrt Γ hΓ S z hzM hzS
  have hsub : ∀ u ∈ {u | ∃ w : fx K T.af (r l).ker, w.1 = u ∧ u ∈ fx K T.af S ∧ ∀ γ ∈ Γ, γ w = w},
      u ∈ FixedByLiftedAutomorphisms x T := by
    rintro _ ⟨w, rfl, hwS, hwΓ⟩ σ τ hσ hτ
    obtain ⟨θ, hθ1, hθ2⟩ := hθ σ hσ
    have hk : ∀ y, τ y ∈ fx K T.af (r l).ker ↔ y ∈ fx K T.af (r l).ker := fun y => by
      rw [tower_mem_fixedField_iff, tower_mem_fixedField_iff]
      refine forall₂_congr fun d _ => ?_
      have := hτ.2.1 d y
      rw [MulAut.one_apply] at this
      rw [← this]
      exact τ.injective.eq_iff
    let ρ := dn_res (fx K T.af (r l).ker) τ hk
    have hLv : IsSemilinearLevelMap T (r l).ker id id (ρ.trans θ.symm) := by
      constructor
      · intro c
        have e1 : ρ (algebraMap K _ c) = algebraMap K _ (σ c) := Subtype.ext (hτ.1 c)
        show θ.symm (ρ _) = _
        rw [e1, RingEquiv.symm_apply_eq]
        exact (hθ1.1 c).symm
      · intro q y w hw
        have hm := af_mem_fx_of_normal₃ T (r l).ker q _ (θ.symm (ρ y)).2
        have e : θ ⟨T.af q (θ.symm (ρ y)).1, hm⟩ = ρ w := by
          apply Subtype.ext
          rw [hθ1.2 q (θ.symm (ρ y)) ⟨_, hm⟩ rfl, RingEquiv.apply_symm_apply]
          show T.af q (τ y.1) = τ w.1
          rw [hw, hτ.2.1 q y.1, MulAut.one_apply]
        show (θ.symm (ρ w)).1 = T.af q (θ.symm (ρ y)).1
        rw [← e, RingEquiv.symm_apply_apply]
    have h1 : θ.symm (ρ w) = w := hyp230 (ρ.trans θ.symm) hLv w hwS
    exact congrArg Subtype.val ((θ.symm_apply_eq.1 h1).trans (hwΓ θ ⟨σ, hσ, hθ1, hθ2⟩))
  exact (adjoin_le_iff.2 fun u hu => subset_adjoin K _ (hsub u hu)) hz

end ProPGrothendieck.SurfaceActionLimitTower.C
