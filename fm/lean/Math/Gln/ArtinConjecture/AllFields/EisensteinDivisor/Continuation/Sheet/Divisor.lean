import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Continuation.Sheet.LeadingPart
noncomputable section
namespace ArtinAllFields.EisensteinContinuation₃.Sh
open ArtinSoluble Iwasawa IsLocalRing Fld.Lev
open Sheet hiding IsCoord ev
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {O : Type} [CommRing O] [IsCoef p O] {Th : Theory E O}
  {S : F.Lev} {n k N : ℕ} {j : Fin (n + 1)} {R : Type} [CommRing R] [IsLocalRing R]

theorem isUnit_val {𝔰 : Ideal (S.𝔸 O N)} {θ : S.BoundedMeasures 𝔰} (hθ : Th.IsKatz θ) {y : Pt O (S.Tor (N + 1) × S.LevelClassGroup) R} (h : S.Near y.fst)
    (le : (y.fst.pull (S.trunc N)).centre ≤ 𝔰) (u : ∀ i : Fin N, IsUnit ((y.pull (mulTw le_rfl i.castSucc)).zp S.zeta)) :
    IsUnit (θ.val S (y.pull ((S.trunc N).prodMap (.id _)))) := by
  have a : (y.pull ((S.trunc N).prodMap (.id S.LevelClassGroup))).fst = y.fst.pull (S.trunc N) := by simp only [Pt.pull_pull]; rfl
  have b (i : Fin N) : (y.pull ((S.trunc N).prodMap (.id S.LevelClassGroup))).pull (mulTw le_rfl i) = y.pull (mulTw le_rfl i.castSucc) := by
    rw [Pt.pull_pull]; exact congrArg _ (ContinuousMonoidHom.ext fun c => Prod.ext (trunc_emb i _) rfl)
  obtain ⟨c, hc⟩ := hθ.reduce S (.refl S)
  have e := hc _ (a ▸ h.trunc.over le)
  simp only [a, b, Ideal.map_iSup] at e
  exact not_not.1 fun m => (Submodule.sub_mem_iff_right (maximalIdeal R) m).1 (iSup_le h.trunc.map_globalCharacterIdeal_le_of_near e)
    ((c.isUnit.map _).mul (IsUnit.prod_iff.2 fun i _ => u i))

omit [IsLocalRing R] in
theorem pair_le {a b : R} {K : Ideal R} : Ideal.span {a, b} ≤ K ↔ a ∈ K ∧ b ∈ K := by simp [Ideal.span_le, Set.insert_subset_iff]

variable (P : Th.ComplexesTheorems) (hS : S.Large)
include P hS

theorem sheet_le_last {x : Pt O (S.Tor (n + 2)) R} {𝔰 : Ideal (S.𝔸 O (n + 1))} {θ : S.BoundedMeasures 𝔰} (h : S.Near x) (hθ : Th.IsKatz θ)
    (le : (x.pull (S.trunc _)).centre ≤ 𝔰) {K : Ideal R} (hI : (S.GlobalCharacterIdeal O (Fin.last _)).map x ≤ K) (ht : (tors O _).map x ≤ K) :
    Th.sheet x ≤ K ↔ Th.sheet (x.pull (S.trunc _)) ≤ K ∧ aug R _ (θ.L x) ∈ K ∧ S.int (θ.L x) F.dε ∈ K := by
  simpa only [sup_le_iff, Ideal.map_sup, hI, ht, and_true, pair_le, eq_iff_iff] using congrArg (· ≤ K) (P.sheet_sup_globalCharacterIdeal hS h hθ le)

theorem sheet_head_le {x : Pt O (S.Tor (n + 1)) R} (h : S.Near x) {K : Ideal R} (hK : Th.sheet x ≤ K) (le : k ≤ n)
    (hI : ∀ i : Fin (n + 1), k < i → (S.GlobalCharacterIdeal O i).map x ≤ K) : Th.sheet (x.pull (head S (k + 1) _)) ≤ K := by
  induction le using Nat.decreasingInduction with
  | self => rwa [head_self]
  | of_succ k lt ih =>
    have l : k + 2 ≤ n + 1 := by omega
    obtain ⟨θ, hθ⟩ := (P.atLevel hS k).exists_katz _ (near_head h l).trunc.seed
    rw [← head_trunc]
    exact ((sheet_le_last P hS (near_head h l) hθ le_rfl ((map_IU_pull_eq_castLE x l _).le.trans (hI _ k.lt_succ_self))
      ((tors_head x).trans (le_sup_right.trans ((P.le_sheet hS h).trans hK)))).1 (ih fun i hi => hI i (by omega))).1

theorem sheet_link [IsArtinianRing R] {x : Pt O (S.Tor (n + 3)) R} (h : S.Near x)
    (z : S.zeta ∈ S.ratios x.centre (Fin.last _).castSucc (Fin.last _)) (hI : (S.GlobalCharacterIdeal O (Fin.last _)).map x ≤ ⊥)
    (hI' : (S.GlobalCharacterIdeal O (Fin.last _).castSucc).map x ≤ ⊥) (ht : (tors O _).map x ≤ ⊥) :
    Th.sheet x ≤ ⊥ ↔ Th.sheet (x.pull (S.trunc _)) ≤ ⊥ ∧ (Ideal.span {S.zeta, S.zeta'}).map (rat x (Fin.last _).castSucc (Fin.last _)) ≤ ⊥ := by
  have := h.pComplete
  obtain ⟨k, hk⟩ := (isArtinianRing_iff_isNilpotent_maximalIdeal R).1 ‹_›
  obtain ⟨θ, θ', hθ, hθ', H⟩ := (P.atLevel hS n).katz_eis _ h.trunc.seed k
  rw [sheet_le_last P hS h hθ le_rfl hI ht, Ideal.map_span, Set.image_pair, pair_le]
  refine and_congr_right fun on => ?_
  replace on : Th.IsPointOfSheet ((x.germ S.LevelClassGroup).pull (S.divTw S _)).fst := by
    rw [divTw_fst]; exact P.on_map hS ⟨h.trunc, le_bot_iff.1 on⟩ (h.trunc.iwasawa _)
  have le : ((x.germ S.LevelClassGroup).pull (S.divTw S _)).fst.centre ≤ (x.pull (S.trunc _)).centre := by rw [divTw_fst]; exact Pt.centre_map_le ..
  have A := H _ on le (by
    rw [divTw_fst, ← Ideal.map_eq_bot_iff_le_ker, map_pt, Ideal.map_sup (x.pull _), map_globalCharacterIdeal_trunc, Ideal.map_pow,
      le_bot_iff.1 (sup_le hI' ((Ideal.pow_right_mono (Ideal.map_le_of_le_comap h.trunc.seed.eis_le) k).trans hk.le)), Ideal.map_bot])
  obtain ⟨_, -, -, uq⟩ := h.seed.seed (Fin.last _) (Nat.succ_pos _)
  have u := isUnit_val hθ' on.near (by rw [Pt.centre_pull]; exact Ideal.comap_mono le) fun i => by
    rw [divTw_mulTw, Iwasawa.isUnit_iff, Pt.aug_taylor]
    exact not_not.1 fun m => i.castSucc_ne_last (Fin.castSucc_injective _ ((uq _ (Fin.castSucc_lt_last _) m).trans (uq _ (Fin.castSucc_lt_last _) z).symm))
  rw [associated_isUnit_mul_right_iff u, divTw_mulTw] at A
  obtain ⟨c, hc⟩ := A.symm
  exact pair_mem_iff (c := c) (by rw [mul_comm, hc, BoundedMeasures.L, sub_self]; exact Ideal.zero_mem _)

variable (j) in
def links (x : Pt O (S.Tor (n + 2)) R) : Ideal R := ⨆ i > j, (Ideal.span {S.zeta, S.zeta'}).map (rat x i.castSucc i.succ)

variable {x : Pt O (S.Tor (n + 2)) R} (h : S.Near x) (chain : S.IsChain (S.ratios x.centre))
include h chain

theorem sheet_links [IsArtinianRing R] (hI : ∀ i ≥ j.succ, (S.GlobalCharacterIdeal O i).map x ≤ ⊥) (ht : (tors O _).map x ≤ ⊥) :
    Th.sheet x ≤ ⊥ ↔ Th.sheet (x.pull (head S (j + 2) _)) ⊔ links j x ≤ ⊥ := by
  have key (m : ℕ) (hm : j ≤ m) (le : m + 2 ≤ n + 2) : Th.sheet (x.pull (head S (m + 2) _)) ≤ ⊥ ↔ Th.sheet (x.pull (head S (j + 2) _)) ≤ ⊥ ∧
      ∀ i > j, i ≤ m → (Ideal.span {S.zeta, S.zeta'}).map (rat x i.castSucc i.succ) ≤ ⊥ := by
    induction m, hm using Nat.le_induction with
    | base => exact (and_iff_left fun i a b => by omega).symm
    | succ m hm ih =>
      rw [sheet_link P hS (near_head h le) (by rw [ratios_head x le]; exact chain _ _ rfl)
        ((map_IU_pull_eq_castLE x le _).le.trans (hI _ (show j.1 + 1 ≤ m + 2 by omega))) ((map_IU_pull_eq_castLE x le _).le.trans (hI _ (Nat.succ_le_succ hm)))
        ((tors_head x).trans ht), head_trunc, ih (by omega), and_assoc, rat_head x le]
      refine and_congr_right fun _ => ⟨fun H i a b => ?_, fun H => ⟨fun i a b => H i a (by omega), H ⟨m + 1, by omega⟩ (Nat.lt_succ_of_le hm) le_rfl⟩⟩
      obtain ⟨i, hi⟩ := i
      obtain b | (rfl : i = m + 1) := Nat.le_or_eq_of_le_succ b
      exacts [H.1 _ a b, H.2]
  simpa only [head_self, Fin.is_le, true_imp_iff, links, sup_le_iff, iSup_le_iff] using key n j.is_le le_rfl

theorem sheet_le_iff [IsNoetherianRing R] {𝔰 : Ideal (S.𝔸 O (j + 1))} {θ : S.BoundedMeasures 𝔰} (hθ : Th.IsKatz θ)
    (le : (x.pull (head S (j + 1) _)).centre ≤ 𝔰) {K : Ideal R} (hI : ∀ i ≥ j.succ, (S.GlobalCharacterIdeal O i).map x ≤ K) :
    Th.sheet x ≤ K ↔ lowIdeal Th j x ⊔ links j x ≤ K ∧ aug R _ (θ.L (x.pull (head S (j + 1 + 1) _))) ∈ K ∧
      S.int (θ.L (x.pull (head S (j + 1 + 1) _))) F.dε ∈ K := by
  simp only [lowIdeal, Ideal.map_sup, Ideal.map_iSup, sup_le_iff, iSup_le_iff]
  by_cases ht : (tors O _).map x ≤ K
  swap; · exact iff_of_false (fun k => ht (le_sup_right.trans ((P.le_sheet hS h).trans k))) fun k => ht k.1.1.2.1
  have l : j.1 + 2 ≤ n + 2 := by omega
  have art (C : Type) [CommRing C] [IsLocalRing C] [IsArtinianRing C] (q : R →+* C) [IsLocalHom q] (z : K.map q = ⊥) :
      (Th.sheet x).map q = ⊥ ↔ (Th.sheet (x.pull (head S (j + 2) _)) ⊔ links j x).map q = ⊥ := by
    have h' : S.Near (x.map q) := .of_complete (x.centre_map q ▸ h.seed)
    have b {I : Ideal (S.𝔸 O (n + 2))} (k : I.map x ≤ K) : I.map (x.map q) ≤ ⊥ := by rw [map_pt, ← z]; exact Ideal.map_mono k
    rw [Ideal.map_sup, ← (P.atLevel hS _).sheet_map _ q h h', ← (P.atLevel hS _).sheet_map _ q (near_head h l) (near_head h' l), eq_bot_iff, eq_bot_iff]
    simp only [links, Ideal.map_iSup, Ideal.map_map]
    exact sheet_links P hS h' (by rwa [x.centre_map q]) (fun i hi => b (hI i hi)) (b ht)
  have : Th.sheet x ≤ K ↔ Th.sheet (x.pull (head S (j + 2) _)) ⊔ links j x ≤ K :=
    ⟨fun k => AdicCompletionLimits.ideal_le_of_artinian_localHom fun C _ _ _ q _ z => (art C q z).1 (eq_bot_mono (Ideal.map_mono k) z),
      fun k => AdicCompletionLimits.ideal_le_of_artinian_localHom fun C _ _ _ q _ z => (art C q z).2 (eq_bot_mono (Ideal.map_mono k) z)⟩
  rw [this, sup_le_iff, sheet_le_last P hS (near_head h l) hθ (by rwa [head_trunc]) ((map_IU_pull_eq_castLE x l _).le.trans (hI j.succ le_rfl))
    ((tors_head x).trans ht), head_trunc]
  exact ⟨fun k => ⟨⟨⟨k.1.1, ht, hI⟩, k.2⟩, k.1.2⟩, fun k => ⟨⟨k.1.1.1, k.2⟩, k.1.2⟩⟩

end ArtinAllFields.EisensteinContinuation₃.Sh
