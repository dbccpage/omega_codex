import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Words.PartialSpanTower

noncomputable section

namespace FormsAsCovers.Summit.Far.Words

open FormsAsCovers.Bound.Flat Orders Pair

variable {G Λ A B N : Type} {V : Values} [AddCommGroup N] [Module V.R N] {n m k : ℕ} {η r : ℝ} {c C : NNReal} {L : Layout G A B} {R : Rule A B} {S T O : Set G}

theorem Near.weaken {t t' : System G → ℝ} {δ} (h : Near S η t t') (l : η ≤ δ) : Near S δ t t' := ⟨h.onto.weaken l, by linarith [h.len]⟩

theorem Near.smul {t t' : System G → ℝ} (h : Near S η t t') (p : 0 ≤ r) : Near S (r * η) (r • t) (r • t') :=
  ⟨h.onto.smul p, by simpa [mul_add] using mul_le_mul_of_nonneg_left h.len p⟩

theorem Level.near {X Z X' Z' : Ops G V} {e l l'} (s : Level O X Z e) (t : Level O X' Z' e) (v : L.Valid Z) (w : L.Valid Z') (arr : ∀ l, L.arrows l ⊆ O)
    (tag : ∀ m, L.tag m e = 1) (mem : e ∈ S) (sub : T ⊆ S ∩ O) (p : 0 ≤ r) (z : 0 ≤ η) (h : Near S η (r • R.type L l Z) (R.type L l' Z')) :
    Near T (4 * η) (r • R.type L l X) (R.type L l' X') := by
  have top := abs_le.1 (R.abs_le_of_near v w p h z (mul_mem (of_mem mem) (one_mem _)))
  rw [← s.rank_word R v (arr _) (fun m _ => tag m) (one_mem _), ← t.rank_word R w (arr _) (fun m _ => tag m) (one_mem _)] at top
  refine ⟨fun f => ?_, by simp only [Pi.smul_apply, smul_eq_mul]; linarith [top.1]⟩
  have a := h.onto ((f.subst (keep T)).map (.of e))
  have b := h.len
  simp only [Pi.smul_apply, smul_eq_mul, s.type_word R v (arr _) (fun m _ => tag m) (f.subst _), t.type_word R w (arr _) (fun m _ => tag m) (f.subst _)] at a b ⊢
  simp only [System.subst, System.map, map_mul, keep_eq (of_mem mem), keep_eq (polys_mono (sub.trans Set.inter_subset_left) (keep_mem _)),
    keep_eq (polys_mono (sub.trans Set.inter_subset_right) (keep_mem _))] at a ⊢
  linarith [top.2]

theorem Rule.Hall.len_le {P : Ops Λ V} {X : Ops A V} {j} (h : R.Hall η c P X j) : R.len X ≤ c * P.space.len + η :=
  (R.len_le_of_onto (X := (Ops.Stable.bot (X := X)).quot) (f := Submodule.liftQ ⊥ .id bot_le) (fun _ _ => (Submodule.mkQ_surjective _).forall.2 fun _ => rfl)
    fun x => ⟨Submodule.mkQ _ x, rfl⟩).trans (by simpa using h .bot .bot bot_le)

namespace Cube

variable {X : Cube Λ N V L}

def fresh (X : Cube Λ N V L) (k : ℕ) (S : Set G) : Set Λ := {x | X.Late k x ∧ ∀ g ∈ S, Commute (X.β x) (X.ω g)}

theorem Fits.holds (h : X.Fits (k + n) η c C R) (early : ∀ g ∈ S, ∀ m ≥ k, L.tag m g = 1) (late : T ⊆ L.plain k) (arr : L.arrows (.range' k n) ⊆ T)
    (comm : ∀ g ∈ S, ∀ h ∈ T, Commute (X.ω g) (X.ω h)) {y} (settles : R.SettlesInEveryEmbedding L.levels (.range' k n) y (((k + n : ℕ) + 1) * (1 + C + c) * η) (c ^ n)
      ((X.pair ∅).ops fun x : X.fresh k S => X.β x) ((X.pair (.Ico k (k + n))).ops ((Sym.op '' T).indicator (X.op (.Ico k (k + n))))) (incl (X.pair.mono (Finset.empty_subset _)))) :
    h.tower.Holds c (2 * C) k n (.op '' S) (.op '' T) y := by
  have near := h.near (Finset.empty_subset (.Ico k (k + n))) (by simp +contextual [Finset.subset_iff])
  have le : η ≤ ((k + n : ℕ) + 1) * (1 + C + c) * η := le_mul_of_one_le_left h.nonneg (one_le_mul_of_one_le_of_one_le (by simp; positivity) (by simp [add_assoc]; positivity))
  have here : k = Fin.clamp k (k + n) := by simp
  refine ⟨⟨X.valid_sum, fun _ ⟨m, i, a, e⟩ => ⟨_, arr ⟨m, i, a, rfl⟩, e⟩, Set.forall_mem_image.2 fun g i m l => early g i m (List.mem_range'_1.1 l).1,
    Set.forall_mem_image.2 fun g i => Set.forall_mem_image.2 fun g' j => X.commute_op (comm g i g' j)⟩, by simp, Set.image_subset_iff.2 late,
    ⟨(X.pair ∅).ops fun x : X.fresh k S => X.β x, (X.pair (.Ico k (k + n))).ops ((Sym.op '' T).indicator (X.op (.Ico k (k + n)))), incl (X.pair.mono (Finset.empty_subset _)),
      .low k, .up k, fun x : X.fresh k S => .base k x, ?_, ?_, ?_, X.summand _ here le_rfl (Finset.Ico_self k).symm,
      X.top (k.le_add_right n) rfl (Set.image_subset_range ..) fun _ => rfl, fun x => X.summand_act _ here le_rfl (Finset.Ico_self k).symm (g := .base k x) nofun (ite_eq_left ⟨rfl, x.2.1⟩), fun x => ?_,
      near.1.trans le, near.2.trans le⟩, settles⟩
  · rintro _ (rfl | rfl | ⟨x, rfl⟩) m i
    exacts [rfl, ite_eq_left (List.mem_range.1 i), rfl]
  · rintro _ (rfl | rfl | ⟨x, rfl⟩) _ ⟨g, i, rfl⟩
    exacts [X.commute_low .., X.commute_up (early g i), X.commute_sum nofun fun j => by simp only [value, op]; split_ifs <;> simp [x.2.2 g i]]
  · let s := X.summand _ here k.zero_le rfl
    exact LinearMap.ext fun x => (s.eq _).symm.trans ((congrArg (s.i <| s.p ·) (s.eq x)).symm.trans ((congrArg s.i (s.one _)).trans (s.eq x)))
  · refine congrArg (LinearMap.single V.R (fun i : Fin (k + n + 1) => (X.floor k i).M) (.last _)) ?_
    exact (congrArg (incl (X.level_mono (le_refl k) (Fin.clamp k (k + n)).is_le)) (Pi.single_eq_same (M := fun i : Fin (k + n + 1) => (X.floor k i).M) _ _)).trans ((incl_incl ..).trans (incl_incl ..).symm)

theorem exists_single (pos : 0 < (c : ℝ)) (C : NNReal) (lt : k < n) : ∃ E : ℝ, ∀ ⦃G Λ A B N : Type⦄ ⦃V : Values⦄ [AddCommGroup N] [Module V.R N] ⦃L : Layout G A B⦄ ⦃R η⦄
    ⦃X : Cube Λ N V L⦄, X.Fits n η c C R →
      Near (.op '' {g | L.Within {k} g}) (E * η) ((c : ℝ) ^ k • R.type L.levels [k] (X.word {k})) (R.type L.levels (.range (k + 1)) (X.word (.range n))) := by
  obtain ⟨E, last⟩ := Rule.exists_last pos (2 * C) k
  refine ⟨c ^ k * (2 * C) + 4 * (E * ((n + 1) * (1 + C + c))), fun G Λ A B N V _ _ L R η X h => ?_⟩
  have z := h.nonneg
  have P := h.peels
  have size := (P.onto k lt).corank_le (zero_mem _)
  obtain ⟨_, Z, -, e⟩ := R.exists_word (P.valid k) [k]
  replace last := last (h.bound.trans (by simp [two_mul])) lt P (P.valid k) (P.arrows k lt) le_rfl (Onto.refl.weaken P.nonneg)
    (by simpa [← e, Ops.type_image (y := 0), -Ops.type_one, (X.sum n (k + 1)).type_one, (X.sum n (k + 1)).space.dim_bot] using size)
  replace last := (X.whole lt.le rfl).near (X.whole n.zero_le (Finset.range_eq_Ico n)) (S := L.levels.plain k) (T := .op '' {g | L.Within {k} g}) X.valid_sum X.valid_sum h.tower.arrows (fun _ => rfl)
    (fun _ _ => rfl) (Set.image_subset_iff.2 fun g w => ⟨fun m i => w m (by simpa using (List.mem_range.1 i).ne), g, rfl⟩) (by positivity) (by positivity) last
  have sub : {k} ⊆ Finset.Ico k n := by simpa
  have small := h.near sub (by simp +contextual [Finset.subset_iff])
  have more {g} (w : L.Within {k} g) : L.Within (.Ico k n) g := fun m no => w m (mt (@sub m) no)
  have hom : (X.word {k}).IsHom (X.word (.Ico k n)) (.op '' {g | L.Within {k} g}) (incl (X.pair.mono sub)) := Set.forall_mem_image.2 fun g (w : L.Within _ _) x => by
    simpa [op, w, more w] using incl_act (X.pair.mono sub) (X.mem w) (X.mem (more w)) x
  have first : (X.word {k}).comap (L.levels.arr k) = X.pencil k := congrArg (Ops.mk _) (by simp [op])
  have last' : (X.word (.Ico k n)).comap (L.levels.arr k) = (X.pair (.Ico k n)).ops fun a => X.ω (L.arr k a) := congrArg (Ops.mk _) (by simp [op, lt])
  have steady := (last' ▸ (h.firm (.Ico k n) (by simp +contextual [Finset.subset_iff]) k (by simpa)).1).len_le (first ▸ small.elim (Ops.IsHom.near (X := (X.word {k}).comap (L.levels.arr k)) (Y := (X.word (.Ico k n)).comap (L.levels.arr k))
    fun a _ => hom _ ⟨_, by simp, rfl⟩))
  refine ((Near.smul (η := 2 * C * η) ⟨?_, ?_⟩ (pow_pos pos k).le).trans last).weaken (le_of_eq (by ring))
  · have := R.onto (l := [k]) (X.valid_word _) (X.valid_word _) (by rintro _ ⟨m, i, a, rfl⟩; exact ⟨_, by simpa using i, rfl⟩) one_pos
      ((one_smul ℝ (X.word {k}).type).symm ▸ hom.onto.weaken small.2)
    rw [one_smul] at this
    exact this.weaken (by grw [List.length_singleton, pow_one, h.bound]; linarith [mul_nonneg C.coe_nonneg z])
  · rw [R.type_single, R.type_single, first]; linarith

end Cube

end FormsAsCovers.Summit.Far.Words
