import Gln.ArtinConjecture.AllFields.PatchedComplexes.Points.MovedPointDefs
import Gln.ArtinConjecture.AllFields.PatchedComplexes.Measures.Word
import Gln.ArtinConjecture.AllFields.PatchedComplexes.Words.Riesz
noncomputable section
namespace ArtinAllFields.CyclicPatchedModules.MovedPoints
open CategoryTheory ArtinSoluble ArtinSoluble.CA Iwasawa IsLocalRing Fld.Lev
open scoped PolarWords
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {S : F.Lev} {N n k : ℕ} {O Γ Γ' R R' : Type} [CommRing O] [IsCoef p O]
  [CommGroup Γ] [TopologicalSpace Γ] [IsFiniteZpModule p Γ] [CommGroup Γ'] [TopologicalSpace Γ'] [IsFiniteZpModule p Γ'] [CommRing R] [CommRing R']
  {Pa : Patched E O} {δ δ' : S.Tor N →ₜ* Γ} {𝔟 𝔠 : Ideal (Iwasawa O Γ)} {Z Z' ls : List (S.LevelClassGroup → Iwasawa O Γ)}
  {w w' : ℕ → List (S.LevelClassGroup → Iwasawa O Γ)} {l l' : S.LevelClassGroup → Iwasawa O Γ} {f : F.G → ℤ_[p]}

theorem head_apply (t : S.Tor k) (i : Fin N) : EisensteinContinuation₃.head S k N t i = if h : i.1 < k then t ⟨i, h⟩ else 1 := rfl

theorem head_emb (h : k ≤ N) (a : Fin k) (x) : EisensteinContinuation₃.head S k N (S.emb a x) = S.emb (a.castLE h) x := by
  funext i
  simp only [head_apply, Fld.Lev.Sd.emb_apply, Fin.ext_iff, Fin.val_castLE]
  split_ifs <;> first | rfl | omega

theorem head_glob (h : k ≤ N) (a : Fin k) : (δ.comp (EisensteinContinuation₃.head S k N)).comp (S.glob a) = δ.comp (S.glob (a.castLE h)) :=
  ContinuousMonoidHom.ext fun _ => congrArg δ (head_emb h a _)

theorem head_head (h : k ≤ n) : (δ.comp (EisensteinContinuation₃.head S n N)).comp (EisensteinContinuation₃.head S k n) = δ.comp (EisensteinContinuation₃.head S k N) := by
  refine ContinuousMonoidHom.ext fun t => congrArg δ (?_ : EisensteinContinuation₃.head S n N (EisensteinContinuation₃.head S k n t) = EisensteinContinuation₃.head S k N t)
  funext i
  simp only [head_apply]
  split_ifs <;> first | rfl | omega

theorem head_self : δ.comp (EisensteinContinuation₃.head S N N) = δ := ContinuousMonoidHom.ext fun _ => congrArg δ (funext fun i => dif_pos i.2)

theorem trunc_eq : S.trunc N = EisensteinContinuation₃.head S N (N + 1) := ContinuousMonoidHom.ext fun t => by rw [Fld.Lev.Sd.trunc_apply]; rfl

theorem eisFrom_le {x : Pt O (S.Tor N) R} {I : Ideal R} :
    (eisFrom S N O k).map x ≤ I ↔ (p : R) ∈ I ∧ ∀ i : Fin N, k ≤ i.1 → ∀ a ∈ S.U, (x.chr (S.emb i a) : R) - 1 ∈ I := by
  simp [Ideal.map_le_iff_le_comap, eisFrom, Fld.Lev.GlobalCharacterIdeal, augIdeal, Ideal.span_le, Set.subset_def, Pt.coe_chr]

theorem tail_split (i : Fin N) (h : k ≤ i.1) : Pa.tail δ le_rfl k =
    Pa.tail (δ.comp (EisensteinContinuation₃.head S i N)) le_rfl k * shift (δ.comp (S.glob i)) (Pa.katz S) * Pa.tail δ le_rfl (i + 1) := by
  simp only [Patched.tail, PolarWords.comp_lower, head_glob i.2.le]
  have {M : Type} [CommMonoid M] (g : Fin N → M) :
      ∏ a with k ≤ a.1, g a = (∏ a : Fin i with k ≤ a.1, g (a.castLE i.2.le)) * g i * ∏ a with i.1 + 1 ≤ a.1, g a := by
    have : ∏ a : Fin i with k ≤ a.1, g (a.castLE i.2.le) = ∏ a with k ≤ a.1 ∧ a.1 < i.1, g a :=
      Finset.prod_nbij (Fin.castLE i.2.le) (fun a h => Finset.mem_filter.2 ⟨by simp, by simpa using h, a.2⟩) (Fin.castLE_injective _).injOn
        (fun a h => by simp at h; exact ⟨⟨a, h.2⟩, by simpa using h.1, rfl⟩) (by simp)
    rw [this, ← Finset.prod_singleton g i, ← Finset.prod_union (by simp), ← Finset.prod_union (by simp [Finset.disjoint_left]; omega)]
    congr 1; ext; simp; omega
  exact this fun a => shift (δ.comp (S.glob a)) (Pa.katz S)

abbrev pz (φ : Γ →ₜ* Γ') (Z : List (S.LevelClassGroup → Iwasawa O Γ)) : List (S.LevelClassGroup → Iwasawa O Γ') := Z.map (push O φ ∘ ·)
abbrev AllLetters (Z : List (S.LevelClassGroup → Iwasawa O Γ)) : Prop := ∀ l ∈ Z, IsLetter l
abbrev CongruentMod₂ (𝔟 : Ideal (Iwasawa O Γ)) (l l' : S.LevelClassGroup → Iwasawa O Γ) : Prop := ∀ g, l g - l' g ∈ 𝔟
def rep {α : Type} (Z : List α) (m : ℕ) : List α := (List.replicate m Z).flatten

theorem map_rep {α β : Type} (g : α → β) (Z m) : (rep Z m).map g = rep (Z.map g) m := by simp [rep]
theorem map_sandwich {α β : Type} (g : α → β) (Z l m) : (sandwich Z l m).map g = sandwich (Z.map g) (l.map g) m := by
  simp [sandwich, List.map_flatMap, List.flatMap_map]
theorem allLetters_rep (h : AllLetters Z) (m) : AllLetters (rep Z m) := by
  intro l hl
  obtain ⟨_, a, b⟩ := List.mem_flatten.1 hl
  exact h l (List.eq_of_mem_replicate a ▸ b)
theorem ls_sandwich_of_ls (h : AllLetters Z) (h' : AllLetters ls) (m) : AllLetters (sandwich Z ls m) :=
  List.forall_mem_append.2 ⟨allLetters_rep h _, List.forall_mem_flatMap.2 fun l hl => List.forall_mem_cons.2 ⟨h' l hl, allLetters_rep h _⟩⟩
theorem ls_pz_of_ls (φ : Γ →ₜ* Γ') (h : AllLetters Z) : AllLetters (pz φ Z) := List.forall_mem_map.2 fun l hl => PolarWords.letter_push φ (h l hl)
theorem allLetters_down (h : AllLetters Z) : AllLetters (Pa.down δ k Z) := List.forall_mem_map.2 fun l hl => (h l hl).conv _

theorem push_push' (φ : Γ →ₜ* Γ') {Δ : Type} [CommGroup Δ] [TopologicalSpace Δ] (ψ : Δ →ₜ* Γ) (a) : push O φ (push O ψ a) = push O (φ.comp ψ) a :=
  RingHom.congr_fun ((Pt.univ O Γ').pull_pull φ ψ) a
theorem pz_pz_eq_pz_comp (φ : Γ →ₜ* Γ') (z : List (S.LevelClassGroup → S.𝔸 O N)) : pz φ (pz δ z) = pz (φ.comp δ) z := by
  simp only [pz, List.map_map, Function.comp_def, push_push']

theorem down_comp_pushforward (φ : Γ →ₜ* Γ') (h : AllLetters Z) : Pa.down (φ.comp δ) k (pz φ Z) = pz φ (Pa.down δ k Z) := by
  simp only [Patched.down, pz, List.map_map, ← PolarWords.map_tail]
  exact List.map_congr_left fun l hl => PolarWords.conv_push φ (h l hl) _

theorem down_down {δ : S.Tor (N + 1) →ₜ* Γ} (le : k ≤ N) (h : AllLetters Z) : Pa.down (δ.comp (S.trunc N)) k (Pa.down δ N Z) = Pa.down δ k Z := by
  simp only [Patched.down, List.map_map, PolarWords.tail_trunc Pa δ le_rfl le]
  exact List.map_congr_left fun l hl => ((h l hl).conv_mul _ _).symm

theorem down_top (h : AllLetters Z) : Pa.down δ N Z = Z := by
  rw [Patched.down, PolarWords.tail_top]
  exact (List.map_congr_left fun l hl => (h l hl).conv_one).trans (List.map_id _)

variable (Pa) in
abbrev link (δ : S.Tor N →ₜ* Γ) (k : ℕ) (i : Fin N) (f : F.G → ℤ_[p]) : S.LevelClassGroup → Iwasawa O Γ :=
  conv (Pa.tail (δ.comp (EisensteinContinuation₃.head S i N)) le_rfl k) (divBy O (δ.comp (S.glob i)) f)

theorem isLetter_link {i} (h : S.IsFn f) : IsLetter (link Pa δ k i f) := (isLetter_divBy _ h).conv _

theorem push_link (φ : Γ →ₜ* Γ') {i} (h : S.IsFn f) : push O φ ∘ link Pa δ k i f = link Pa (φ.comp δ) k i f := by
  rw [← PolarWords.conv_push φ (isLetter_divBy _ h), PolarWords.map_tail]
  exact congrArg _ (funext fun g => by simp [divBy])

theorem link_head (h : n ≤ N) (i : Fin n) : link Pa (δ.comp (EisensteinContinuation₃.head S n N)) k i f = link Pa δ k (i.castLE h) f := by
  rw [link, head_glob h, head_head i.2.le]; rfl

def CongruentMeasures (𝔟 : Ideal (Iwasawa O Γ)) (ν ν' : Iwasawa (Iwasawa O Γ) S.LevelClassGroup) : Prop :=
  ∀ l l', IsLetter l → IsLetter l' → CongruentMod₂ 𝔟 l l' → integ ν l - integ ν' l' ∈ 𝔟

theorem CongruentMeasures.refl (ν : Iwasawa (Iwasawa O Γ) S.LevelClassGroup) : CongruentMeasures 𝔟 ν ν := fun _ _ h h' c => PolarWords.integ_sub h h' ν ▸ (PolarWords.letter_sub h h').integ_mem ν c

theorem CongruentMeasures.conv {ν ν'} (c : CongruentMeasures 𝔟 ν ν') (h : IsLetter l) (h' : IsLetter l') (e : CongruentMod₂ 𝔟 l l') : CongruentMod₂ 𝔟 (conv ν l) (conv ν' l') :=
  fun g => c _ _ (by simpa only [mul_comm] using h.translate g) (by simpa only [mul_comm] using h'.translate g) fun _ => e _

theorem congruentMeasures_shift {χ χ' : S.LevelClassGroup →ₜ* Γ} (e : ∀ g, of O (χ g) - of O (χ' g) ∈ 𝔟) (μ) : CongruentMeasures 𝔟 (shift χ μ) (shift χ' μ) := fun l l' h h' c => by
  rw [PolarWords.integ_shift _ _ h, PolarWords.integ_shift _ _ h']
  exact CongruentMeasures.refl _ _ _ (PolarWords.letter_mul _ h) (PolarWords.letter_mul _ h') fun g => Ideal.mul_sub_mul_mem _ (e g) (c g)

def Same (𝔟 : Ideal (Iwasawa O Γ)) (k : ℕ) (δ δ' : S.Tor N →ₜ* Γ) : Prop :=
  ∀ i : Fin N, k ≤ i.1 → ∀ g, of O (δ.comp (S.glob i) g) - of O (δ'.comp (S.glob i) g) ∈ 𝔟

theorem Same.tail (s : Same 𝔟 k δ δ') (le : k ≤ n) : CongruentMeasures 𝔟 (Pa.tail δ le_rfl n) (Pa.tail δ' le_rfl n) := by
  simp only [Patched.tail, PolarWords.comp_lower, Finset.prod_filter]
  refine Finset.prod_hom_rel (CongruentMeasures.refl 1) fun i a b c => ?_
  split_ifs with hi
  · intro l l' h h' e
    rw [← h.integ_conv, ← h'.integ_conv]
    exact c _ _ (h.conv _) (h'.conv _) ((congruentMeasures_shift (s i (le.trans hi)) _).conv h h' e)
  · rwa [one_mul, one_mul]

theorem Same.link (s : Same 𝔟 k δ δ') {i : Fin N} (le : k ≤ i.1) (h : S.IsFn f) : CongruentMod₂ 𝔟 (link Pa δ k i f) (link Pa δ' k i f) := by
  refine (Same.tail (fun a ha => ?_) le_rfl).conv (isLetter_divBy _ h) (isLetter_divBy _ h) fun g => ?_
  · rw [head_glob i.2.le, head_glob i.2.le]; exact s _ ha
  · rw [divBy, divBy, ← smul_sub, ← map_inv, ← map_inv]; exact Submodule.smul_of_tower_mem _ _ (s i le _)

variable (Pa) in
structure IsSandwichWordSequence (𝔟 : Ideal (Iwasawa O Γ)) (δ : S.Tor N →ₜ* Γ) (k : ℕ) (Z ls : List (S.LevelClassGroup → Iwasawa O Γ)) (w : ℕ → List (S.LevelClassGroup → Iwasawa O Γ)) : Prop where
  letter : ∀ m, AllLetters (w m)
  polar : ∀ m (i : Fin N), k ≤ i.1 → ∃ l ∈ Pa.down δ (i + 1) (w m), Kills (Ideal.span {(p : Iwasawa O Γ)} ⊔ 𝔟) (δ.comp (S.glob i)) l
  shape : ∀ m, List.Forall₂ (CongruentMod₂ 𝔟) (Pa.down δ k (w m)) (sandwich Z ls m)

theorem cg_refl (Z : List (S.LevelClassGroup → Iwasawa O Γ)) : List.Forall₂ (CongruentMod₂ 𝔟) Z Z := List.forall₂_same.2 fun _ _ _ => by simp

theorem IsSandwichWordSequence.eq (h : IsSandwichWordSequence Pa ⊥ δ k Z ls w) (m) : Pa.down δ k (w m) = sandwich Z ls m := by
  rw [← List.forall₂_eq_eq_eq]
  exact (h.shape m).imp fun _ _ h => funext fun g => sub_eq_zero.1 (Ideal.mem_bot.1 (h g))

theorem IsSandwichWordSequence.down {δ : S.Tor (N + 1) →ₜ* Γ} (h : IsSandwichWordSequence Pa 𝔟 δ k Z ls w) (le : k ≤ N) : IsSandwichWordSequence Pa 𝔟 (δ.comp (S.trunc N)) k Z ls fun m => Pa.down δ N (w m) := by
  refine ⟨fun m => allLetters_down (h.1 m), fun m i hi => ?_, fun m => by rw [down_down le (h.1 m)]; exact h.3 m⟩
  rw [down_down i.2 (h.1 m), trunc_eq, head_glob N.le_succ]
  exact h.2 m i.castSucc hi

theorem IsSandwichWordSequence.map (h : IsSandwichWordSequence Pa ⊥ δ k Z ls w) (φ : Γ →ₜ* Γ') : IsSandwichWordSequence Pa ⊥ (φ.comp δ) k (pz φ Z) (pz φ ls) fun m => pz φ (w m) := by
  refine ⟨fun m => ls_pz_of_ls φ (h.1 m), fun m i hi => ?_, fun m => by rw [down_comp_pushforward φ (h.1 m), h.eq, pz, map_sandwich]; exact cg_refl _⟩
  obtain ⟨l, a, b, c⟩ := h.2 m i hi
  rw [down_comp_pushforward φ (h.1 m)]
  refine ⟨_, List.mem_map_of_mem a, PolarWords.letter_push φ b, fun j hj => ?_⟩
  change integ (shift (φ.comp (δ.comp _)) j) _ ∈ _
  have := c j hj
  rw [sup_bot_eq, Ideal.mem_span_singleton] at this ⊢
  rw [← PolarWords.map_shift, PolarWords.integ_push φ b, ← map_natCast (push O φ)]
  exact map_dvd _ this

theorem IsSandwichWordSequence.change (h : IsSandwichWordSequence Pa 𝔠 δ k Z ls w) (le : 𝔠 ≤ 𝔟) (s : Same 𝔟 k δ δ') (hl : ∀ m, AllLetters (w' m)) (c : ∀ m, List.Forall₂ (CongruentMod₂ 𝔟) (w m) (w' m)) :
    IsSandwichWordSequence Pa 𝔟 δ' k Z ls w' := by
  simp only [List.forall₂_iff_get, List.get_eq_getElem] at c
  have cv {n} (le : k ≤ n) (m i a b) := (s.tail (Pa := Pa) le).conv (h.1 m _ (List.getElem_mem a)) (hl m _ (List.getElem_mem b)) ((c m).2 i a b)
  refine ⟨hl, fun m i hi => ?_, fun m => ?_⟩
  · obtain ⟨_, a₀, b, d⟩ := h.2 m i hi
    obtain ⟨_, a, rfl⟩ := List.mem_map.1 a₀
    obtain ⟨t, ht, rfl⟩ := List.getElem_of_mem a
    have ht' := ht.trans_eq (c m).1
    have b' := (hl m _ (List.getElem_mem ht')).conv (Pa.tail δ' le_rfl (i + 1))
    exact ⟨_, List.mem_map_of_mem (List.getElem_mem ht'), b', fun j hj => (Submodule.sub_mem_iff_right _ (sup_le_sup_left le _ (d j hj))).1
      (Ideal.mem_sup_right (congruentMeasures_shift (s i hi) j _ _ b b' (cv (by omega) m t ht ht')))⟩
  · have := h.3 m
    simp only [Patched.down, List.forall₂_map_left_iff] at this ⊢
    simp only [List.forall₂_iff_get, List.get_eq_getElem] at this ⊢
    refine ⟨(c m).1.symm.trans this.1, fun i a b g => ?_⟩
    have a' := a.trans_eq (c m).1.symm
    simpa only [sub_sub_sub_cancel_left] using sub_mem (le (this.2 i a' b g)) (cv le_rfl m i a' a g)

theorem IsSandwichWordSequence.mono (h : IsSandwichWordSequence Pa ⊥ δ k Z ls w) : IsSandwichWordSequence Pa 𝔟 δ k Z ls w := h.change bot_le (fun _ _ _ => by simp) h.1 fun _ => cg_refl _

theorem exists_isSandwichWordSequence (H : Pa.Imports) (hS : S.Full) (l2 : S.L2) (δ : S.Tor N →ₜ* Γ) (k : ℕ) (hZ : AllLetters Z) {η : Fin N → F.G → ZMod p}
    (hη : ∀ i, η i ∈ S.homs (ZMod p)) :
    ∃ ls w, IsSandwichWordSequence Pa ⊥ δ k Z ls w ∧ ∀ l ∈ ls, ∃ i : Fin N, k ≤ i.1 ∧ l = link Pa δ k i fun g => (η i g).val := by
  have up (n) : ∀ l : S.LevelClassGroup → Iwasawa O Γ, IsLetter l → ∃ u, IsLetter u ∧ conv (Pa.tail δ le_rfl n) u = l := by
    refine Finset.prod_induction _ (fun ν => ∀ l : S.LevelClassGroup → Iwasawa O Γ, IsLetter l → ∃ u, IsLetter u ∧ conv ν u = l)
      (fun a b ha hb l h => ?_) (fun l h => ⟨l, h, h.conv_one⟩) fun i _ l h => H.exists_up hS.ample l2.hypP _ h
    obtain ⟨l, h₁, rfl⟩ := ha l h
    obtain ⟨l, h₂, rfl⟩ := hb l h₁
    exact ⟨l, h₂, h₂.conv_mul _ _⟩
  choose! up u1 u2 using up
  choose q q1 q2 using fun i => H.exists_polar hS.ample l2.hypP (δ.comp (S.glob i)) 0 (hη i)
  obtain ⟨I, hI⟩ : ∃ I : List (Fin N), ∀ i, i ∈ I ↔ k ≤ i.1 := ⟨(List.finRange N).filter (k ≤ ·.1), by simp⟩
  refine ⟨Pa.down δ k (I.map fun i => up (i.1 + 1) (q i)), sandwich (Z.map (up k)) (I.map fun i => up (i.1 + 1) (q i)),
    ⟨ls_sandwich_of_ls (List.forall_mem_map.2 fun l h => u1 _ _ (hZ l h)) (List.forall_mem_map.2 fun i _ => u1 _ _ (q1 i).1),
      fun m i hi => ⟨q i, List.mem_map.2 ⟨_, ?_, u2 _ _ (q1 i).1⟩, by rw [sup_bot_eq]; exact q1 i⟩, fun m => ?_⟩,
    List.forall_mem_map.2 (List.forall_mem_map.2 fun i hi => ⟨i, (hI i).1 hi, ?_⟩)⟩
  · exact List.mem_append_right _ (List.mem_flatMap.2 ⟨_, List.mem_map_of_mem ((hI i).2 hi), List.mem_cons_self⟩)
  · have : (Z.map (up k)).map (conv (Pa.tail δ le_rfl k)) = Z :=
      List.map_map.trans ((List.map_congr_left fun l h => u2 k l (hZ l h)).trans (List.map_id _))
    rw [Patched.down, map_sandwich, this]; exact cg_refl _
  · rw [tail_split i ((hI i).1 hi), (u1 _ _ (q1 i).1).conv_mul, u2 _ _ (q1 i).1, (q1 i).1.conv_mul, q2]
    simp only [zero_add]

end ArtinAllFields.CyclicPatchedModules.MovedPoints
