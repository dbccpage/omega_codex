import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.VertexKernelTriviality.PrimeOrderCount.Characters

namespace AbsoluteGrothendieck.LeglessGraphSystems.PrimeOrderCount
open AbsoluteGrothendieck.VertexKernelTriviality AbsoluteGrothendieck.ProcyclicUniformWeights
open AbsoluteGrothendieck.LevelTreeComparison (cj Im CentralisesModProPResidual CentraliserModProPResidual₂ HasCharacterRank IsConjugacyRepresentatives)
open AbsoluteGrothendieck.ClosedSurfaceTowers (nil)
noncomputable section
variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]

def invertsDart {M : Subgroup F} (X : LevelGraphWithLegs M 0) (U : Subgroup F) (d : X.Dt) : Prop := ∃ s ∈ U, X.ad s d = X.rev d

theorem conj_representatives_index_inj {S : Set (Subgroup F)} {U : Subgroup F} {a : ℕ} {V : Fin a → Subgroup F} (h : IsConjugacyRepresentatives S U V)
    {i j : Fin a} {s u : F} (hs : s ∈ U) (hu : u ∈ U) (e : cj s (V j) = cj u (V i)) : i = j :=
  (h.2 (V i) (h.1 i)).unique ⟨1, U.one_mem, (cj_one_eq_self _).symm⟩
    ⟨u⁻¹ * s, U.mul_mem (U.inv_mem hu) hs, by rw [cj_mul_eq_cj_cj, e, cj_inv_cj_eq_self]⟩

variable {p : ℕ} [Fact p.Prime] {T : SubgroupTreeData F} {g : ℕ} {M : Subgroup F}

theorem invertsDart_act_iff {X : LevelGraphWithLegs M 0} (ok : X.IsAdmissibleLevelGraph p (nil F) g) {U : Subgroup F} (hU : U ≤ SubgroupNormaliser M) {t : F} (ht : t ∈ U)
    (d : X.Dt) : invertsDart X U (X.ad t d) ↔ invertsDart X U d := by
  have k : ∀ t ∈ U, ∀ d : X.Dt, invertsDart X U d → invertsDart X U (X.ad t d) := fun t ht d ⟨s, hs, e⟩ => by
    have h1 := U.mul_mem (U.mul_mem ht hs) (U.inv_mem ht)
    refine ⟨_, h1, ?_⟩
    rw [← X.ad_mul _ (hU h1) _ (hU ht), inv_mul_cancel_right, X.ad_mul _ (hU ht) _ (hU hs), e,
      (ok.2.1 t (hU ht) d).1]
  refine ⟨fun h => ?_, k t ht d⟩
  have := k _ (U.inv_mem ht) _ h
  rwa [← X.ad_mul _ (hU (U.inv_mem ht)) _ (hU ht), inv_mul_cancel, X.ad_N 1 M.one_mem] at this

theorem level_dart_mk_congr {C U U' C1 U1 U1' : Subgroup F} {h : T.AreEndsOfEdge M C U U'} {h' : T.AreEndsOfEdge M C1 U1 U1'} (e1 : C = C1)
    (e2 : U = U1) (e3 : U' = U1') : T.md M C U U' h = T.md M C1 U1 U1' h' := by subst e1 e2 e3; rfl

theorem dart_rev_ne_self (a : T.Ax1 p (nil F) g M) (d : (levelGraphOf a).Dt) : (levelGraphOf a).rev d ≠ d := by
  obtain ⟨C, W, W', hC, rfl⟩ := exists_eq_md d
  intro e
  obtain ⟨u, hu, e1, e2, -⟩ := md_eq_md_iff.1 ((levelGraphOf_rev_mk a C W W' hC).symm.trans e)
  have h1 : u ∈ C := (a.sub C (Or.inr hC.1)).2.2 ▸ (⟨hu, mem_Nm_iff_cj_eq.2 e1.symm⟩ : u ∈ M ⊓ SubgroupNormaliser C)
  exact hC.2.2.2.1 (e2.trans (mem_Nm_iff_cj_eq.1 (le_normaliser_self W' (hC.2.2.2.2.2 h1))))

theorem dart_mk_eq_or_rev_eq (a : T.Ax1 p (nil F) g M) {C W W' A B : Subgroup F} (h : T.AreEndsOfEdge M C W W') (h' : T.AreEndsOfEdge M C A B) :
    T.md M C W W' h = T.md M C A B h' ∨ (levelGraphOf a).rev (T.md M C W W' h) = T.md M C A B h' := by
  rcases a.two C A B h' W h.2.1 h.2.2.2.2.1 with e | e <;>
    rcases a.two C A B h' W' h.2.2.1 h.2.2.2.2.2 with e' | e'
  · exact absurd (e.trans e'.symm) h.2.2.2.1
  · exact Or.inl (level_dart_mk_congr rfl e e')
  · exact Or.inr ((levelGraphOf_rev_mk a C W W' h).trans (level_dart_mk_congr rfl e' e))
  · exact absurd (e.trans e'.symm) h.2.2.2.1

theorem act_dart_ne_of_invertsDart (a : T.Ax1 p (nil F) g M) {c : F} {l : ℕ} (hc : c ∈ SubgroupNormaliser M) (hl : 0 < l) (h : c ^ l ∈ M)
    {d : (levelGraphOf a).Dt} (hd : invertsDart (levelGraphOf a) (Subgroup.zpowers c ⊔ M) d) : (levelGraphOf a).ad c d ≠ d := by
  obtain ⟨s, hs, e⟩ := hd
  intro e'
  obtain ⟨k, hk⟩ := exists_mul_pow_inv_mem_of_mem_zpowers_sup hc hl h hs
  apply dart_rev_ne_self a d
  rw [← e, ← inv_mul_cancel_right s (c ^ k), (levelGraphOf a).ad_mul _ (le_normaliser_self M hk) _ ((SubgroupNormaliser M).pow_mem hc k),
    dart_fixed_pow _ hc e', (levelGraphOf a).ad_N _ hk]

theorem invertsDart_iff_invertsEdge (a : T.Ax1 p (nil F) g M) (ok : (levelGraphOf a).IsAdmissibleLevelGraph p (nil F) g) {U : Subgroup F} (h1 : M ≤ U)
    (hU : U ≤ SubgroupNormaliser M) {C A B : Subgroup F} (h : T.AreEndsOfEdge M C A B) :
    invertsDart (levelGraphOf a) U (T.md M C A B h) ↔ InvertsEdge T U M C := by
  constructor
  · rintro ⟨s, hs, e⟩
    obtain ⟨u, hu, e1, e2, -⟩ := md_eq_md_iff.1 ((levelGraphOf_dartAction_mk a (hU hs) C A B h).symm.trans (e.trans (levelGraphOf_rev_mk a C A B h)))
    exact ⟨u * s, U.mul_mem (h1 hu) hs, A, B, h, by rw [cj_mul_eq_cj_cj, ← e1], by rw [cj_mul_eq_cj_cj, ← e2]⟩
  · rintro ⟨s, hs, V1, V2, h', e1, e2⟩
    have he := conjSubgroupTriple_mem_Ds a s (hU hs) (C, V1, V2) h'
    have e3 : cj s V2 = V1 := (a.two C V1 V2 h' _ he.2.2.1 (by
      have := cj_le_cj_of_le s h'.2.2.2.2.2
      rwa [e1] at this)).resolve_right fun e => he.2.2.2.1 (e2.trans e.symm)
    have e4 : (levelGraphOf a).ad s (T.md M C V1 V2 h') = (levelGraphOf a).rev (T.md M C V1 V2 h') :=
      (levelGraphOf_dartAction_mk a (hU hs) C V1 V2 h').trans ((level_dart_mk_congr e1 e2 e3).trans (levelGraphOf_rev_mk a C V1 V2 h').symm)
    refine ⟨s, hs, ?_⟩
    rcases dart_mk_eq_or_rev_eq a h' h with e | e
    · rw [← e]; exact e4
    · rw [← e]; exact ((ok.2.1 s (hU hs) _).1).trans (congrArg _ e4)

open Classical in
theorem sum_invertsDart_eq_mul_card_invertsEdge (a : T.Ax1 p (nil F) g M) (ok : (levelGraphOf a).IsAdmissibleLevelGraph p (nil F) g) {c : F} {l : ℕ} (hc : c ∈ SubgroupNormaliser M)
    (hl : l.Prime) (h : c ^ l ∈ M) (ends : ∀ C ∈ T.Ed M, ∃ V1 V2 : Subgroup F, T.AreEndsOfEdge M C V1 V2) {b : ℕ}
    {C : Fin b → Subgroup F} (rp : IsConjugacyRepresentatives (T.Ed M) (Subgroup.zpowers c ⊔ M) C) :
    ∑ d : (levelGraphOf a).Dt, (if invertsDart (levelGraphOf a) (Subgroup.zpowers c ⊔ M) d then (1 : ℤ) else 0) =
      l * ((Finset.univ.filter fun j : Fin b => InvertsEdge T (Subgroup.zpowers c ⊔ M) M (C j)).card : ℤ) := by
  have hU := zpowers_sup_le_normalizer hc
  have cU : c ∈ Subgroup.zpowers c ⊔ M := Subgroup.mem_sup_left (Subgroup.mem_zpowers c)
  choose A B hE using fun j : Fin b => ends (C j) (rp.1 j)
  have := sum_ite_fixed_mul_eq_of_zpowers_sup hc hl h (levelGraphOf a).ad (levelGraphOf a).ad_mul (levelGraphOf a).ad_N (fun j : Fin b => T.md M _ _ _ (hE j))
    (fun d => if invertsDart (levelGraphOf a) (Subgroup.zpowers c ⊔ M) d then (1 : ℤ) else 0)
    (fun d => by simp only [invertsDart_act_iff ok hU cU]) (fun d hd => ?_) fun i j s hs e => ?_
  · rw [Finset.card_filter, Nat.cast_sum]
    refine Eq.trans (Finset.sum_congr rfl fun d _ => ?_) (this.trans (congrArg _ (Finset.sum_congr rfl fun j _ => ?_)))
    · by_cases hd : invertsDart (levelGraphOf a) (Subgroup.zpowers c ⊔ M) d
      · rw [if_neg (act_dart_ne_of_invertsDart a hc hl.pos h hd), one_mul]
      · rw [if_neg hd, mul_zero]
    · simp only [invertsDart_iff_invertsEdge a ok le_sup_right hU (hE j)]
      split_ifs <;> simp
  · obtain ⟨s, hs, e⟩ : invertsDart (levelGraphOf a) (Subgroup.zpowers c ⊔ M) d := by
      by_contra hn
      exact hd (if_neg hn)
    obtain ⟨C', W, W', hC, rfl⟩ := exists_eq_md d
    obtain ⟨j, ⟨u, hu, rfl⟩, -⟩ := rp.2 C' hC.1
    have e1 := levelGraphOf_dartAction_mk a (hU hu) _ _ _ (hE j)
    rcases dart_mk_eq_or_rev_eq a hC (conjSubgroupTriple_mem_Ds a u (hU hu) (C j, A j, B j) (hE j)) with e2 | e2
    · exact ⟨j, u, hu, e2.trans e1.symm⟩
    · refine ⟨j, s⁻¹ * u, Subgroup.mul_mem _ (Subgroup.inv_mem _ hs) hu, ?_⟩
      have e3 := e.trans (e2.trans e1.symm)
      refine (?_ : ∀ x y : (levelGraphOf a).Dt, (levelGraphOf a).ad s x = (levelGraphOf a).ad u y → x = (levelGraphOf a).ad (s⁻¹ * u) y) _ _ e3
      intro x y e3
      rw [(levelGraphOf a).ad_mul _ (hU (Subgroup.inv_mem _ hs)) _ (hU hu), ← e3,
        ← (levelGraphOf a).ad_mul _ (hU (Subgroup.inv_mem _ hs)) _ (hU hs), inv_mul_cancel, (levelGraphOf a).ad_N 1 M.one_mem]
  · obtain ⟨u, hu, e1, -⟩ := md_eq_md_iff.1 (e.trans (levelGraphOf_dartAction_mk a (hU hs) _ _ _ (hE j)))
    exact conj_representatives_index_inj rp hs (Subgroup.mem_sup_right hu) e1

end
end AbsoluteGrothendieck.LeglessGraphSystems.PrimeOrderCount
