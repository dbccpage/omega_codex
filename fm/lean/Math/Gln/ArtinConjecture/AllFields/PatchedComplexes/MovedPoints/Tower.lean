import Gln.ArtinConjecture.AllFields.PatchedComplexes.MovedPoints.GoodPoints
noncomputable section
namespace ArtinAllFields.CyclicPatchedModules.MovedPoints
open CategoryTheory ArtinSoluble ArtinSoluble.CA Iwasawa IsLocalRing Fld.Lev
open scoped PolarWords
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {S : F.Lev} {N n k : ℕ} {O Γ Γ' R R' : Type} [CommRing O] [IsCoef p O]
  [CommGroup Γ] [TopologicalSpace Γ] [IsFiniteZpModule p Γ] [CommGroup Γ'] [TopologicalSpace Γ'] [IsFiniteZpModule p Γ'] [CommRing R] [CommRing R']
  {Pa : Patched E O} {e e' : ℕ → Bool} {z : List (S.LevelClassGroup → S.𝔸 O (k + 1))} {y : (ℕ → Iwasawa O Γ) →+* R}
  {𝔟 : Ideal (Iwasawa O Γ)} {w w' : ℕ → List (S.LevelClassGroup → Iwasawa O Γ)} {val val' : (ℕ → List (S.LevelClassGroup → Iwasawa O Γ)) → R} {𝔞 𝔯 B I J : Ideal R}

theorem onSeq_append (δ : S.Tor N →ₜ* Γ) (a b : ℕ → List (S.LevelClassGroup → Iwasawa O Γ)) : (Pa.onSeq δ e fun m => a m ++ b m) = Pa.onSeq δ e a * Pa.onSeq δ e b := by
  simp only [Patched.onSeq, on_append]; exact map_mul (OperatorCalculus.piEnd _) (fun m => Pa.on δ e (a m)) fun m => Pa.on δ e (b m)

theorem onSeq_sandwich (δ : S.Tor N →ₜ* Γ) (Z ls : List (S.LevelClassGroup → Iwasawa O Γ)) :
    Pa.onSeq δ e (sandwich Z ls) = sandwichProduct (Pa.onSeq δ e (rep Z)) (ls.map fun l => Pa.onSeq δ e fun _ => [l]) := by
  have (m : ℕ) : rep Z m ++ rep Z m = (List.replicate (2 * m) Z).flatten := by rw [two_mul, List.replicate_add, List.flatten_append, rep]
  induction ls with
  | nil => rw [List.map_nil, sandwichProduct, sq, ← onSeq_append]; exact congrArg _ (funext fun m => by simp [this, sandwich])
  | cons l ls ih =>
    rw [List.map_cons, sandwichProduct, ← ih, sq, ← onSeq_append, ← onSeq_append, ← onSeq_append]; exact congrArg _ (funext fun m => by simp [this, sandwich])

section
variable (Pa) (z : List (S.LevelClassGroup → S.𝔸 O (k + 1))) (e : ℕ → Bool) (δ : S.Tor N →ₜ* Γ) (y : (ℕ → Iwasawa O Γ) →+* R)

def Bd (I : Ideal R) (val : (ℕ → List (S.LevelClassGroup → Iwasawa O Γ)) → R) : Prop := ∃ c : Oˣ, ∀ f r, (∀ m, AllLetters (f m)) →
  IsLimitValue Pa z (δ.comp (EisensteinContinuation₃.head S _ N)) e y (fun m => Pa.down δ (k + 1) (f m)) r → val f - y (fun m => algebraMap O _ c ^ (f m).length) * r ∈ I

structure MovedWordValuesOverField (w : ℕ → List (S.LevelClassGroup → Iwasawa O Γ)) : Prop where
  cuts : OperatorCalculus.Cuts y (Pa.onSeq δ e w) (topDeg F N)
  on : OperatorCalculus.ideal y (Pa.onSeq δ e w) (topDeg F N) = ⊥
  val : ∃ c : Oˣ, ∀ (f : ℕ → List _) r, (∀ m, AllLetters (f m)) → IsLimitValue Pa z (δ.comp (EisensteinContinuation₃.head S _ N)) e y (fun m => Pa.down δ (k + 1) (f m)) r →
    OperatorCalculus.Val y (Pa.onSeq δ e w) (topDeg F N) (Pa.onSeq δ e f) (y (fun m => algebraMap O _ c ^ (f m).length) * r)

def WordsDefineIdeal [IsLocalRing R] (w : ℕ → List (S.LevelClassGroup → Iwasawa O Γ)) (𝔞 : Ideal R) : Prop := ∃ v, OperatorCalculus.Defines y (maximalIdeal R) (Pa.onSeq δ e w) (topDeg F N) 𝔞 v

structure Out [IsCNL R] (B : Ideal R) (w : ℕ → List (S.LevelClassGroup → Iwasawa O Γ)) (𝔞 : Ideal R) (val : (ℕ → List (S.LevelClassGroup → Iwasawa O Γ)) → R) : Prop where
  res : Res Pa δ (S.ends e N) y B w 𝔞 val
  cyc : IsCyc S ((base y).pull δ) 𝔞
  bd : Bd Pa z e δ y (𝔞 ⊔ B) val
end

theorem sub_mem_lowestRankIdeal_of_isLimitValue {δ : S.Tor (k + 1) →ₜ* Γ} {r s} (h : IsLimitValue Pa z δ e y w r) (h' : IsLimitValue Pa z δ e y w s) : r - s ∈ lowestRankIdeal Pa z δ e y := by
  rw [IsLimitValue] at h h'; rw [lowestRankIdeal]; exact h.iff.1 h'

theorem IsUltraMove.exists_isLimitValue {δ : S.Tor (k + 1) →ₜ* Γ} (u : IsUltraMove Pa z δ y) (e w) : ∃ r, IsLimitValue Pa z δ e y w r := (u.cuts e).1.exists_val (Pa.onSeq δ e w)

theorem cg_trans {a b c : R} (h : a - b ∈ I) (h' : b - c ∈ I) : a - c ∈ I := by simpa using add_mem h h'

variable [IsCNL R] [IsCNL R']
section
variable {δ : S.Tor (n + 1) →ₜ* Γ}

theorem Res.df (h : Res Pa δ (S.ends e _) y B w 𝔞 val) : WordsDefineIdeal Pa e δ y w 𝔞 := h.imp fun _ h => h.1.2

theorem Out.mono (h : Out Pa z e δ y B w 𝔞 val) (le : B ≤ J) : Out Pa z e δ y J w 𝔞 val :=
  ⟨h.1.imp fun _ h => ⟨⟨h.1.1, h.1.2, h.1.3.map (Ideal.Quotient.factor le)⟩, h.2⟩, h.2, h.3.imp fun _ h f r a b => sup_le_sup_left le _ (h f r a b)⟩

theorem WordsDefineIdeal.map (h : WordsDefineIdeal Pa e δ y w 𝔞) (g : R →+* R') [IsLocalHom g] : WordsDefineIdeal Pa e δ (g.comp y) w (𝔞.map g) :=
  h.elim fun _ h => ⟨_, h.map g ((pow_one _).trans_le (map_maximalIdeal_le g))⟩

theorem WordsDefineIdeal.eq : WordsDefineIdeal Pa e δ y w I → WordsDefineIdeal Pa e δ y w J → I = J := fun ⟨_, a⟩ ⟨_, b⟩ => defines_unique a b

theorem WordsDefineIdeal.push (H : Pa.Imports) (hS : S.Large) {w} (hw : ∀ m, AllLetters (w m)) (h : WordsDefineIdeal Pa e (.id _) (movedPointPullback y δ) w 𝔞) : WordsDefineIdeal Pa e δ y (fun m => pz δ (w m)) 𝔞 := by
  obtain ⟨L, hL⟩ := exists_lift e H hS (.id _) δ (δ' := δ) rfl
  rw [WordsDefineIdeal, ← hL w hw]
  exact h.elim fun _ => defines_lift L

set_option maxHeartbeats 600000 in
theorem Out.field (o : Out Pa z e δ y B w 𝔞 val) (H : Pa.Imports) (h : Pa.IsGoodPt z e δ y) (le : B ≤ maximalIdeal R) {K : Type} [Field K] (g : R →+* K)
    [IsLocalHom g] : MovedWordValuesOverField Pa z e δ (g.comp y) w := by
  obtain ⟨⟨v, c, hv⟩, cyc, bd⟩ := o
  obtain ⟨a, b, d⟩ := defines_ne c.2 g
  refine ⟨a, b.2 cyc.ne, bd.imp fun c hc f r hf hr => ?_⟩
  have u := isUltraMove_of_isGoodPt H h
  obtain ⟨s, hs⟩ := u.exists_isLimitValue e fun m => Pa.down δ (k + 1) (f m)
  have := sub_mem_lowestRankIdeal_of_isLimitValue (u.isLimitValue_map g hs) hr
  rw [show g.comp y = (ResidueField.lift g).comp ((residue R).comp y) from rfl,
    (u.map _).lowestRankIdeal_comp_ringHom, good_on H h, Ideal.map_bot, Ideal.mem_bot, sub_eq_zero] at this
  have k := map_nonunit g _ (sup_le (le_maximalIdeal cyc.ne) le (hc f s hf hs))
  rw [maximalIdeal_eq_bot, Ideal.mem_bot, map_sub, sub_eq_zero, map_mul, this, hv] at k
  rw [RingHom.comp_apply, ← k]
  exact d (Pa.onSeq δ e f)

theorem Word.unit (hw : Word Pa z e δ y 𝔟 w) (H : Pa.Imports) (h : Pa.IsGoodPt z e δ y) (le : 𝔟 ≤ (base y).centre) (t : ℕ) :
    ∃ r, IsUnit r ∧ IsLimitValue Pa z (δ.comp (EisensteinContinuation₃.head S _ _)) e ((residue R).comp y) (fun m => Pa.down δ (k + 1) (rep (w m) t)) r := by
  obtain ⟨ls, a, b⟩ := hw
  have u := (isUltraMove_of_isGoodPt H h).map (residue R)
  obtain ⟨r, un, hr⟩ := operatorCongruence_sandwich_pow (u.cuts e).1 (u.cuts e).2 ((good_on H h).trans_ne bot_ne_top) (l := ls.map fun l => Pa.onSeq _ e fun _ => [l])
    (List.forall_mem_map.2 fun l hl => (u.exists_val e l).imp fun r h => ⟨Ne.isUnit fun k => (b l hl).2 (k ▸ h), lowVal_iff.1 h⟩) t
  rw [← onSeq_sandwich, ← onSeq_pow] at hr
  refine ⟨r, un, u.isLimitValue_congr (𝔟 := 𝔟) (fun x hx => (residue_eq_zero_iff _).2 (le hx)) (fun m => allLetters_rep (ls_sandwich_of_ls (ls_pz_of_ls _ u.ls) (fun l h => (b l h).1) m) t)
    (fun m => allLetters_down (allLetters_rep (a.1 m) t)) (fun m => ?_) hr⟩
  rw [Patched.down, map_rep]
  clear hr
  induction t with
  | zero => exact .nil
  | succ t ih => exact List.rel_append (List.Forall₂.flip ((a.3 m).imp fun _ _ h g => sub_mem_comm_iff.1 (h g))) ih

theorem MovedWordValuesOverField.unique (o : MovedWordValuesOverField Pa z e δ ((residue R).comp y) w) (H : Pa.Imports) (h : Pa.IsGoodPt z e δ y) (hw : Word Pa z e δ y 𝔟 w') (le : 𝔟 ≤ (base y).centre) :
    WordsDefineIdeal Pa e δ y w I → WordsDefineIdeal Pa e δ y w' J → J = I := by
  rintro ⟨v, d⟩ ⟨_, d'⟩
  obtain ⟨-, b, a⟩ := defines_ne d (residue R)
  refine ideal_unique d d' (b.1 o.on) fun t => ?_
  obtain ⟨r, un, hr⟩ := hw.unit H h le t
  obtain ⟨c, hc⟩ := o.val
  have := (a _).iff.1 (hc _ r (fun m => allLetters_rep (hw.ls m) t) hr)
  rw [o.on, Ideal.mem_bot, sub_eq_zero, onSeq_pow] at this
  rw [← isUnit_map_iff (residue R), this]
  exact ((Pi.isUnit_iff.2 fun m => (c.isUnit.map _).pow _).map _).mul un

theorem Out.congr (o : Out Pa z e δ y (𝔟.map (base y)) w 𝔞 val) (H : Pa.Imports) (hS : S.Large) (fr : Free (k + 1) δ y 𝔟) (h : ∀ m, AllLetters (w m)) (h' : ∀ m, AllLetters (w' m))
    (c : ∀ m, List.Forall₂ (CongruentMod₂ 𝔟) (w' m) (w m)) : ∃ val', Out Pa z e δ y (𝔟.map (base y)) w' 𝔞 val' := by
  obtain ⟨⟨v, cut, hv⟩, cyc, bd⟩ := o
  obtain ⟨v', a, b⟩ := cut.congr (ne_top_of_le_ne_top (maximalIdeal.isMaximal R).ne_top fr.map_le)
    (null_of_cg (y := (Ideal.Quotient.mk (𝔟.map (base y))).comp y) (𝔟 := 𝔟) e H hS δ (fun x hx => Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_map_of_mem (base y) hx)) h h'
      fun m => .flip ((c m).imp fun _ _ h g => sub_mem_comm_iff.1 (h g)))
  exact ⟨_, ⟨v', a, fun _ => rfl⟩, cyc, bd.imp fun c hc f r hf hr => cg_trans (b _) (hv f ▸ hc f r hf hr)⟩
end

theorem one_lift {A A' : Type} [CommRing A] [CommRing A'] {φ : (ℕ → A) →+* A'} {Y : Cx A} {Y'} (L : OperatorCalculus.Lift φ (pw Y) Y') {x : A →+* R'} {z : End Y} {j I v}
    (o : OperatorCalculus.OneModule x z j) (d : OperatorCalculus.Defines x (maximalIdeal R') z j I v) {g : _ →+* R} (fl : g.Flat) {y : A' →+* R} (eq : y.comp φ = g.comp (OperatorCalculus.ultra x))
    {z₁ z₂} (h₂ : L.map z₁ = z₂) (h₁ : z₁ = OperatorCalculus.pows z) : OperatorCalculus.OneModule y z₂ j ∧ OperatorCalculus.ideal y z₂ j = I.map (g.comp (algebraMap R' _)) := by
  subst h₁ h₂
  obtain ⟨a, b, -⟩ := d.move
  refine ⟨(o.move fl).baseChange (g := .id R) L eq (.id R) ((a.1.map g).map _), ?_⟩
  rw [OperatorCalculus.Cuts.ideal_lift L (eq ▸ a.map g), eq, a.ideal_map, b, Ideal.map_map]

variable [PerfectField (ResidueField R)] (st : IsStalk p (base y) (residue R))
include st

set_option maxHeartbeats 600000 in
theorem IsUltraMove.one {δ : S.Tor (k + 1) →ₜ* Γ} (u : IsUltraMove Pa z δ y) (par : IsPar δ) (hp : (p : R) ∈ maximalIdeal R) (ne : lowestRankIdeal Pa z δ e y ≠ ⊤) :
    OperatorCalculus.OneModule y (Pa.onSeq δ e (rep (pz δ z))) (topDeg F (k + 1)) ∧ IsCyc S ((base y).pull δ) (lowestRankIdeal Pa z δ e y) := by
  obtain ⟨𝔰, h, ul⟩ := u.3
  obtain ⟨B, _, _, _, x, g, fx, rfl, fg, eq⟩ := stalk_flat hp y par st.etale ul
  have ce : x.centre.comap (Iwasawa.push O (.id _)) = x.centre := show (x.pull (.id _)).centre = _ by rw [Pt.pull_id]
  have ad : Pa.IsAdapted (.id _) x.centre x.centre z :=
    ⟨h.letter, h.unit, fun i => (h.polar i).imp fun l k => ⟨k.1, k.2.1, fun j hj => Ideal.map_le_iff_le_comap.2 h.seed.eis_le (k.2.2 j hj)⟩⟩
  obtain ⟨v, d⟩ := u.1.defines u.2.polar e (x := x) h.par h.seed ad
  obtain ⟨L, hL⟩ := exists_lift e u.1 u.2 (.id _) δ (δ' := δ) rfl
  have := hL _ (allLetters_rep u.ls)
  simp only [pz, map_rep] at this
  rw [Pt.pull_id] at d
  obtain ⟨a, b⟩ := one_lift (y := y) L (u.1.oneModule u.2.polar e (x := x) h.par h.seed ad fx) d fg eq this (onSeq_rep z)
  rw [show lowestRankIdeal Pa z δ e y = _ from b] at ne ⊢
  rw [show (base y).pull δ = x.map (g.comp (algebraMap B _)) from congrArg base eq]
  have := FFinite.of_completeNoetherianLocal p R
  have := st.etale.isCohenMacaulay_of_pEtale_of_mem_jacobson (maximalIdeal_le_jacobson _ hp)
  have : PComplete p B := .of_mem (maximalIdeal B) fun k => hp (map_natCast (g.comp (algebraMap B _)) p ▸ k.map _)
  have : PComplete p R := .of_mem _ hp
  have fl : (algebraMap B (UltraRing B)).Flat := RingHom.flat_algebraMap_iff.2 inferInstance
  exact ⟨a, (u.1.isCyc (x := x) u.2 e (by rw [← ce]; exact h.seed) fx).map (fl.comp fg) ne⟩

theorem out_base {δ : S.Tor (k + 1) →ₜ* Γ} (H : Pa.Imports) (h : Pa.IsGoodPt z e δ y) {ls : List (S.LevelClassGroup → Iwasawa O Γ)}
    (b : ∀ l ∈ ls, ¬ Pa.LowVal z e (δ.comp (EisensteinContinuation₃.head S _ _)) ((residue R).comp y) l 0) (B) :
    ∃ 𝔞 val, Out Pa z e δ y B (sandwich (pz (δ.comp (EisensteinContinuation₃.head S _ _)) z) ls) 𝔞 val ∧
      ∀ l r, Pa.LowVal z e (δ.comp (EisensteinContinuation₃.head S _ _)) y l r → val (fun _ => [l]) - r ∈ 𝔞 := by
  have u := isUltraMove_of_isGoodPt H h
  have on := good_on H h
  rw [head_self] at u on b ⊢
  have ne : lowestRankIdeal Pa z δ e y ≠ ⊤ := fun k => by rw [u.lowestRankIdeal_comp_ringHom, k, Ideal.map_top] at on; exact top_ne_bot on
  obtain ⟨one, cyc⟩ := u.one st h.par (good_p h) ne
  choose v hv using (u.cuts e).1.exists_val
  have := cut_sandwich (B := B) one (u.cuts e).1 (u.cuts e).2 ne (l := ls.map fun l => Pa.onSeq _ e fun _ => [l]) (List.forall_mem_map.2 fun l hl =>
    (u.exists_val e l).imp fun r h => ⟨(residue_ne_zero_iff_isUnit r).1 fun k => b l hl (k ▸ u.val_map _ h), lowVal_iff.1 h⟩) hv
  rw [← onSeq_sandwich] at this
  refine ⟨_, _, ⟨⟨v, this, fun _ => rfl⟩, cyc, 1, fun f r hf hr => Ideal.mem_sup_left ?_⟩, fun l r h => (hv _).iff.1 (lowVal_iff.1 h)⟩
  rw [head_self, funext fun m => down_top (hf m)] at hr
  simp only [Units.val_one, map_one, one_pow, ← Pi.one_def, one_mul]
  exact (hv _).iff.1 hr

variable (Pa z e) in
def Tow (N : ℕ) : Prop := ∀ ⦃Γ R : Type⦄ [CommGroup Γ] [TopologicalSpace Γ] [IsFiniteZpModule p Γ] [CommRing R] [IsCNL R] [PerfectField (ResidueField R)]
  ⦃δ : S.Tor N →ₜ* Γ⦄ ⦃y : _ →+* R⦄ ⦃𝔟 w⦄, Pa.IsGoodPt z e δ y → IsStalk p (base y) (residue R) → Free (k + 1) δ y 𝔟 → Word Pa z e δ y 𝔟 w →
    ∃ 𝔞 val, Out Pa z e δ y (𝔟.map (base y)) w 𝔞 val

omit st [PerfectField (ResidueField R)] in
theorem good_trunc {δ : S.Tor (N + 1) →ₜ* Γ} (h : Pa.IsGoodPt z e δ y) (le : k + 1 ≤ N) : Pa.IsGoodPt z e (δ.comp (S.trunc N)) y :=
  trunc_eq (S := S) ▸ good_head h le N.le_succ

omit st [PerfectField (ResidueField R)] [IsCNL R] in
theorem Bd.measure {δ : S.Tor (N + 1) →ₜ* Γ} (b : Bd Pa z e (δ.comp (S.trunc N)) y (𝔯 ⊔ B) val) (le : k + 1 ≤ N) {μ ν} (hμ : Pa.IsThetaZetaMeasure z e δ y (Fin.last N) μ)
    (hν : ∀ f, S.IsFn f → val (fun _ => [divBy O (δ.comp (S.glob (Fin.last _))) f]) - S.int ν f ∈ 𝔯) :
    ∃ c, IsUnit c ∧ ∀ f, S.IsFn f → S.int ν f - c * S.int μ f ∈ 𝔯 ⊔ B := by
  obtain ⟨c, hc⟩ := b
  refine ⟨base y (algebraMap O _ c ^ 1), ((c.isUnit.map _).pow _).map _, fun f hf => cg_trans (sub_mem_comm_iff.1 (Ideal.mem_sup_left (hν f hf))) ?_⟩
  refine hc (fun _ => [_]) _ (fun _ => List.forall_mem_singleton.2 (isLetter_divBy _ hf)) ?_
  rw [trunc_head le, trunc_eq]
  exact lowVal_iff.1 (hμ f hf)

theorem Tow.next [PComplete p R] (ih : Tow Pa e z (n + 1)) (H : Pa.Imports) (le : k + 1 ≤ n + 1) {δ : S.Tor (n + 2) →ₜ* Γ} (h : Pa.IsGoodPt z e δ y)
    (fr : Free (k + 1) δ y 𝔟) (hw : Word Pa z e δ y 𝔟 w) (po : ∀ m, ∃ l ∈ w m, Kills (Ideal.span {(p : Iwasawa O Γ)}) (δ.comp (S.glob (Fin.last _))) l)
    (o : Out Pa z e (δ.comp (S.trunc _)) y (𝔟.map (base y)) (fun m => Pa.down δ (n + 1) (w m)) 𝔯 val) {ν}
    (hν : ∀ f, S.IsFn f → val (fun _ => [divBy O (δ.comp (S.glob (Fin.last _))) f]) - S.int ν f ∈ 𝔯) (he : S.ends e' (n + 1) = S.ends e _) :
    ∃ 𝔞 val', Res Pa δ (S.ends e' _) y (𝔟.map (base y)) w 𝔞 val' ∧ IsCyc S ((base y).pull δ) 𝔞 ∧ Bd Pa z e δ y (𝔞 ⊔ 𝔟.map (base y)) val' ∧
      IsRankStep S (fun a => ((base y).chr (δ (S.emb (Fin.last _) a)) : R)) (e' (n + 1)) (S.int ν) 𝔯 𝔞 := by
  have h' := good_trunc h le
  have h₁ := good_pull H h'
  obtain ⟨R₀, _, _, _, y₀, ι, st₀, loc, -, eq, ul⟩ := lowStalk (S := S) (good_p h) (movedPointPullback y (δ.comp (S.trunc _)))
  have u₀ : IsUltraMove Pa z ((ContinuousMonoidHom.id _).comp (EisensteinContinuation₃.head S _ _)) y₀ := ⟨H, h.1, h₁.ultra.imp fun _ h => ⟨h.1, ul _ _ _ h.2⟩⟩
  have h₀ := (good_map u₀ ι).1 (eq ▸ h₁)
  obtain ⟨w₀, hw₀⟩ := exists_exact H h₀
  obtain ⟨𝔞₀, _, o₀⟩ := ih h₀ st₀ (good_free h₀) hw₀.mono
  have a := (word_map u₀ ι).2 hw₀
  have b := o₀.1.df.map ι
  rw [eq] at a b
  obtain rfl := (o.field H h' fr.map_le (residue R)).unique H h' (a.push (isUltraMove_of_isGoodPt H h₁)) bot_le o.1.df (b.push H h.1 a.ls)
  have := FFinite.of_completeNoetherianLocal p R
  have := FFinite.of_completeNoetherianLocal p R₀
  have := charP (good_p h)
  have iu : S.GlobalCharacterIdeal O (Fin.last (n + 1)) ≤ eisFrom S _ O (k + 1) := le_sup_of_le_right (le_iSup₂_of_le (Fin.last _) le le_rfl)
  have ov : IsOverStalk δ (base y) (base y₀) ι := ⟨h.1.toFull, h.par, st, st₀, loc, congrArg base eq, iu.trans h.global⟩
  have u := isUltraMove_of_isGoodPt H h
  obtain ⟨μ, hμ⟩ := u.exists_measure_of_isUltraMove e (Fin.last _)
  obtain ⟨c, hc, hcν⟩ := o.3.measure le hμ hν
  obtain ⟨π, π1, π2⟩ := fr.free (Fin.last _)
  obtain ⟨𝔞, val', c₁, r1, r2, r3, r4, r5⟩ := step (e := e') (B := 𝔟.map (base y)) H h.1 ov (Pt.pull_id (base y₀) ▸ o₀.2) hw.ls po
    (map_natCast (base y) p ▸ Ideal.mem_map_of_mem (base y) (eis_le.1 fr.1).1)
    (Ideal.map_le_iff_le_comap.2 fun x hx => Ideal.mem_map_of_mem (base y) (fr.1 (Ideal.mem_map_of_mem _ (iu hx)))) (he ▸ o.1) hν
    (fibre ov u (good_on H h) (by omega) π1 π2 hμ (isFibreTaylorCondition_of_isGoodPt H h le (u.isL_mapCoeff hμ _)) hc
      fun f hf => sup_le_sup_right (Ideal.map_mono (f := ι) (le_maximalIdeal o₀.2.ne)) _ (hcν f hf))
  obtain ⟨c₂, r6⟩ := o.3
  refine ⟨𝔞, val', r1, r2, ⟨c₁ * c₂, fun f r hf hr => cg_trans (r5 f hf) ?_⟩, r3⟩
  have := sup_le r4 le_sup_right (r6 (fun m => Pa.down δ (n + 1) (f m)) r (fun m => allLetters_down (hf m))
    (by rwa [trunc_head le, funext fun m => down_down le (hf m)]))
  rw [show (fun m => algebraMap O (Iwasawa O Γ) ↑(c₁ * c₂) ^ (f m).length) =
    (fun m => algebraMap O _ c₁ ^ (f m).length) * fun m => algebraMap O _ c₂ ^ (Pa.down δ (n + 1) (f m)).length from
      funext fun m => by simp [Patched.down, mul_pow], map_mul, mul_assoc, ← mul_sub]
  exact Ideal.mul_mem_left _ _ this

omit st in
theorem tow (H : Pa.Imports) (le : k ≤ n) : Tow Pa e z (n + 1) := by
  induction n, le using Nat.le_induction with
  | base =>
    intro Γ R _ _ _ _ _ _ δ y 𝔟 w h st fr ⟨ls, a, b⟩
    obtain ⟨𝔞, _, o, -⟩ := out_base st H h (fun l h => (b l h).2) (𝔟.map (base y))
    exact ⟨𝔞, o.congr H h.1 fr (ls_sandwich_of_ls (ls_pz_of_ls _ (isUltraMove_of_isGoodPt H h).ls) fun l h => (b l h).1) a.1 fun m => by simpa only [down_top (a.1 m)] using a.3 m⟩
  | succ n le ih =>
    intro Γ R _ _ _ _ _ _ δ y 𝔟 w h st fr ⟨ls, a, b⟩
    replace le := Nat.add_le_add_right le 1
    have hp := (eis_le.1 fr.1).1
    have (m : ℕ) : ∃ w', AllLetters w' ∧ List.Forall₂ (CongruentMod₂ 𝔟) (w m) w' ∧ ∃ l ∈ w', Kills (Ideal.span {(p : Iwasawa O Γ)}) (δ.comp (S.glob (Fin.last _))) l := by
      obtain ⟨l, hl, c⟩ := a.2 m (Fin.last _) le
      rw [sup_eq_right.2 ((Ideal.span_singleton_le_iff_mem _).2 hp)] at c
      obtain ⟨l', c, d⟩ := c.exists_congr hp
      have := a.1 m
      rw [Fin.val_last, down_top this] at hl
      obtain ⟨s, t, e⟩ := List.append_of_mem hl
      rw [e, AllLetters, List.forall_mem_append, List.forall_mem_cons] at this
      exact ⟨s ++ l' :: t, List.forall_mem_append.2 ⟨this.1, List.forall_mem_cons.2 ⟨c.1, this.2.2⟩⟩,
        e ▸ List.rel_append (cg_refl s) (.cons d (cg_refl t)), l', by simp, c⟩
    choose w' w1 w2 w3 using this
    have hw : Word Pa z e δ y 𝔟 w' := ⟨ls, a.change le_rfl (fun _ _ _ => by simp) w1 w2, b⟩
    have : PComplete p R := .of_mem _ (good_p h)
    obtain ⟨𝔯, val, o⟩ := ih (good_trunc h le) st fr.trunc (hw.down le)
    obtain ⟨ν, hν⟩ := o.1.exists_measure H h.1 (δ.comp (S.glob (Fin.last _)))
    obtain ⟨𝔞, _, r1, r2, r3, -⟩ := ih.next st H le h fr hw w3 o hν rfl
    exact ⟨𝔞, Out.congr ⟨r1, r2, r3⟩ H h.1 fr w1 a.1 w2⟩

end ArtinAllFields.CyclicPatchedModules.MovedPoints
