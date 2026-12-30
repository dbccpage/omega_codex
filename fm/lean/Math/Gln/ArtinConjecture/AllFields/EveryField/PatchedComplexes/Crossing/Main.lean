import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.Crossing.FlatDescent
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.Crossing.ConstantFamilies
import Gln.ArtinConjecture.AllFields.CharacterSpaces.Limit.Stalk
import Gln.ArtinConjecture.AllFields.CharacterSpaces.Basic
import Gln.ArtinConjecture.AllFields.PatchedComplexes.InitialPoints.Main
import Gln.ArtinConjecture.AllFields.PatchedComplexes.Points.SpecialPointDefs
noncomputable section
namespace ArtinAllFields.EF.Sh.PatchedCrossing
open ArtinSoluble Fld.Lev Common IsLocalRing
variable {p N m : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {S : F.Lev} {O A R : Type} [CommRing O] [IsCoef p O] [CommRing A] [CommRing R]
  [IsLocalRing A] [IsLocalRing R] {Pa : CyclicPatchedModules.Patched E O} {Th : Theory E O} (re : CyclicPatchedModules.IsReal Pa Th) (hS : S.Large)
include re hS

theorem hat₀_map [IsNoetherianRing A] [IsNoetherianRing R] {y : Pt O (S.Tor (N + 1)) A} {g : A →+* R} (h : S.Near y) (k : S.Near (y.map g)) (e) :
    Pa.toEnds.hat₀ e (y.map g) = (Pa.toEnds.hat₀ e y).map g := by
  rw [Ends.hat₀, Ends.hat₀, (CyclicPatchedModules.Sd.atLevel re.imports hS N).hat_map e h k, Ideal.map_sup, Sheet.map_pt]

section
variable {x : Pt O (S.Tor (N + 1)) R} (hx : S.IsStalkPt x)
include hx

theorem sh : Common.Sh Pa.toEnds x (Th.sheet x) := by
  have := hx.stalk.cnl
  have A := re.partI.atLevel hS N
  obtain ⟨X, h⟩ := exists_sh (CyclicPatchedModules.Sd.partI re.imports) hS hx
  have e : Pa.toEnds.hat Pa.toEnds.e₀ x = Th.T x := AdicCompletionLimits.ideal_eq_of_artinian_localHom fun C _ _ _ q _ => by
    rw [map_hat_artinian (CyclicPatchedModules.Sd.atLevel re.imports hS N) (near hx), ← re.gives.T_eq hS _ (nil_map (near hx) q), A.T_map _ q (near hx) (near_map (near hx) q)]
  rwa [← h.eq (Y := Th.sheet x) (by rw [Ends.hat₀, e]; exact A.mem_sheet x (near hx) hx.stalk.flat)]

theorem agree_at (P : Ideal R) [h : P.IsPrime] (n : ¬ (S.bdry O _).map x ≤ P) (e e') : LeAt P (Pa.toEnds.hat₀ e x) (Pa.toEnds.hat₀ e' x) :=
  let ⟨b, m, n⟩ := SetLike.not_le_iff_exists.1 n
  let ⟨k, l⟩ := (CyclicPatchedModules.Sd.atLevel re.imports hS N).agree e e' x hx
  .sup_sup ⟨b ^ k, mt (h.mem_of_pow_mem k) n, fun _ a => l (Ideal.mul_mem_mul (Ideal.pow_mem_pow m k) a)⟩ (.of_le le_rfl)

theorem le_sheet (e) : Pa.toEnds.hat₀ e x ≤ Th.sheet x := fun a m =>
  have H := sh re hS hx
  have P := isPrime_of_regular H.regular
  let ⟨_, n, l⟩ := agree_at re hS hx _ H.off e Pa.toEnds.e₀
  (P.mem_or_mem (H.le (l a m))).resolve_left n

theorem inner (P : Ideal R) [h : P.IsPrime] (n : ¬ (S.bdry O _).map x ≤ P) (e) : LeAt P (Th.sheet x) (Pa.toEnds.hat₀ e x) := by
  have := hx.stalk.cnl
  refine .trans (.of_forall fun a k => ?_) (agree_at re hS hx P n Pa.toEnds.e₀ e)
  obtain ⟨b, m, n⟩ := SetLike.not_le_iff_exists.1 n
  obtain ⟨k, l⟩ := (sh re hS hx).mem_iff.1 k
  exact ⟨b ^ k, mt (h.mem_of_pow_mem k) n, l _ (Ideal.pow_mem_pow m k)⟩
end

variable {x : Pt O (S.Tor (N + 2)) R} {y : Pt O (S.Tor (N + 1)) A} {g : A →+* R}

theorem apart (hx : S.IsStalkPt x) (e) : Apart (Pa.toEnds.hat₀ e x) (Th.sheet x) (Th.sheet x) := by
  have := hx.stalk.cnl
  have H := sh re hS hx
  have P := isPrime_of_regular H.regular
  obtain ⟨μ, s⟩ := (CyclicPatchedModules.Sd.atLevel re.imports hS N).step e x hx
  have := (s (e (N + 1))).cm
  rw [Function.update_eq_self] at this
  obtain ⟨s, n, l⟩ := inner re hS hx _ H.off e
  exact .of_minimalPrimes fun Q q le a m => ⟨s, fun k => n (q.2 ⟨P, le_sheet re hS hx e⟩ le k), l a m⟩

open CyclicPatchedModules.Sd in
theorem exists_t (hx : S.IsStalkPt x) (e) : ∃ t ∈ (S.GlobalCharacterIdeal O (Fin.last _)).map x, (S.GlobalCharacterIdeal O (Fin.last _)).map x ≤ Pa.toEnds.hat₀ e x ⊔ .span {t} := by
  have := hx.stalk.cnl
  have := isFFinite_stalk hx
  have H := re.imports
  obtain ⟨z, h, pol, -⟩ := (ad_of_word (seedWord_spec H hS hx.seed)).exists_pol H hS.1
  rw [← Pt.pull_id x]
  generalize ContinuousMonoidHom.id (S.Tor (N + 1 + 1)) = δ at h pol ⊢
  have := (near hx).pComplete
  have := isCohenMacaulay_of_isStalk hx.stalk h.seed
  obtain ⟨v, d⟩ := (inv H hS e N).defines h.down
  have rg := rung H hS h pol hx.stalk.flat d
  have cut := rankStep_sup_span_eq rg
  obtain ⟨σ, -, sp, -, k⟩ := rg
  obtain ⟨a, -, un⟩ := sp.unit
  simp only [point_map_parameterIdeal_eq_span, Pt.chr_pull]
  exact ⟨_, Ideal.subset_span ⟨a, rfl⟩, le_sup_right.trans ((cut.trans (k.quot a un).symm).le.trans (sup_le_sup_right le_sup_left _))⟩

theorem up_of_step (h : Lower x y g) {e μ} (s : Pa.toEnds.Step e x μ) :
    ∃ W J t, Up g (edge x N) (Pa.toEnds.hat₀ e y) (Th.sheet y) (Pa.toEnds.hat₀ e x) (Th.sheet x) (S.int μ F.dε) W J t := by
  have := h.up.stalk.cnl
  have := h.down.stalk.cnl
  have hU := BaseChange₃.hypU_of_full hS.toFull
  have P := CyclicPatchedModules.Sd.atLevel re.imports hS.polar
  have H := sh re hS h.down
  obtain ⟨t₀, t1, t2⟩ := exists_t re hS h.up Pa.toEnds.e₀
  obtain ⟨X, H', n, M, m, M', m', eq⟩ := h.step hU N.succ_pos (P _) (P _) H t1 t2
  obtain rfl : X = Th.sheet x := Ideal.ext fun r => H'.mem_iff.trans (sh re hS h.up).mem_iff.symm
  obtain ⟨t, tm, gen⟩ := exists_t re hS h.up e
  obtain ⟨V, sm, v⟩ := h.smooth hU
  have hV (I : Ideal A) (le : (tors O _).map y ≤ I) : V ⊔ I.map g = (S.GlobalCharacterIdeal O (Fin.last _)).map x ⊔ (tors O _).map x ⊔ I.map g := by
    rw [← v, sup_assoc, sup_of_le_right (Ideal.map_mono (f := g) le)]
  have cut : Pa.toEnds.hat₀ e x ⊔ (S.GlobalCharacterIdeal O (Fin.last _)).map x = V ⊔ Ideal.span {S.endLValue (e (N + 1)) μ} ⊔ (Pa.toEnds.hat₀ e y).map g := by
    rw [Ends.hat₀, sup_right_comm, s.cut, h.eq, (P _).hat_map e (near h.down) (h.eq ▸ (near h.up).trunc), Ends.hat₀, Ideal.map_sup,
      sup_comm _ (((tors O _).map y).map g), sup_sup_sup_comm V, v]
    ac_rfl
  obtain ⟨c, hc⟩ := s.reduce
  have pair : IsPair (V ⊔ (maximalIdeal A).map g) (S.endLValue (e (N + 1)) μ) (S.int μ F.dε) := by
    rw [hV _ (tors_le h.down.seed), endL_eq_aug_add]
    exact (h.isPair hU N.succ_pos c.isUnit (Ideal.map_mono h.eis_le hc)).1.add_mul _
  rw [← hV _ (le_sup_right.trans H.le)] at eq
  obtain ⟨W, J, k⟩ := exists_up sm pair tm gen cut s.ann s.cm (le_sheet re hS h.up e) (isPrime_of_regular H'.regular) (fun l => n (l t1))
    (isPrime_of_regular H.regular).ne_top m m' eq
  exact ⟨W, J, t, edge_last x ▸ k⟩

theorem up (h : Lower x y g) (e) : ∃ L' W J t, Up g (edge x N) (Pa.toEnds.hat₀ e y) (Th.sheet y) (Pa.toEnds.hat₀ e x) (Th.sheet x) L' W J t :=
  let ⟨μ, s⟩ := (CyclicPatchedModules.Sd.atLevel re.imports hS N).step e x h.up
  ⟨_, up_of_step re hS h (μ := μ) (by simpa using s (e (N + 1)))⟩

theorem meet_stalk (hx : S.IsStalkPt x) (e : ℕ → Bool) (le : m ≤ N) {𝔮 : ℕ → Ideal R} (an : Antitone 𝔮) (pr : ∀ k, (𝔮 k).IsPrime) (on : Th.sheet x ≤ 𝔮 (N + 1))
    (fl : Flag x m 𝔮) : Meet (𝔮 (N + 1)) (Th.sheet x) fun b => Pa.toEnds.hat₀ (Function.update e (m + 1) !b) x := by
  induction N, le using Nat.le_induction generalizing R
  all_goals
    obtain ⟨A, _, _, y, g, h⟩ := exists_lower hx
    have := h.up.stalk.cnl
    obtain ⟨p0, cut, only⟩ := fl _ (by omega) le_rfl
  case base =>
    obtain ⟨μ, s⟩ := (CyclicPatchedModules.Sd.atLevel re.imports hS m).step e x hx
    choose W J t U using fun b => up_of_step re hS h (s !b)
    have u := cut m m.lt_succ_self (.inl rfl)
    refine Up.meet_base U u (fun b => inner re hS h.down _ (bdry_iff.2 fun J l i lt => ?_) _) (q := F.q) ?_ ?_
    · rw [← Ideal.map_le_iff_le_comap, ← fam_map, ← h.eq, fam_trunc (edge_last x ▸ u)] at l
      induction i with
      | zero => rfl
      | succ i ih => exact (only J l i (by omega) (by omega)).trans (ih (by omega))
    · obtain ⟨k, -, e⟩ := F.q_spec
      rw [e, Nat.cast_pow]; exact mt ((pr _).mem_of_pow_mem _) p0
    · have := fun b => (s b).cut.ge (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _))
      simp only [Function.update_self] at this
      rw [edge_last, show F.q * S.int μ F.dε = S.endLValue true μ - S.endLValue false μ by simp [endLValue]]
      exact sub_mem (SetLike.le_def.1 (sup_le_sup_right (le_sup_of_le_right le_sup_left) _) (this true))
        (SetLike.le_def.1 (sup_le_sup_right (le_sup_of_le_left le_sup_left) _) (this false))
  case succ N le ih _ _ _ _ =>
    choose L' W J t U using fun b => up re hS h (Function.update e (m + 1) !b)
    have u := (fl (N + 1) (by omega) (by omega)).2.1 (N + 1) (by omega) (.inr le_rfl)
    have l := an (N + 1).le_succ
    refine Up.meet_step U u (ih h.down (𝔮 := fun k => (𝔮 k).comap g) (fun _ _ l => Ideal.comap_mono (an l)) (fun _ => inferInstance)
      (Ideal.le_comap_of_map_le (le_sup_right.trans ((U true).eqX.ge.trans (sup_le (on.trans l) u)))) (flag_map.1 (h.eq ▸ fl.trunc))) l on fun k => ?_
    simpa using only _ k (N + 1) (by omega) (by omega)

omit re hS in
theorem Up.fam_iff {I Y T X L' W J t} (U : Up g (edge x N) I Y T X L' W J t) (h : Lower x y g) {D} (on : Y ≤ D) {J} : fam x J ≤ W ⊔ D.map g ↔ fam y J ≤ D := by
  have := h.isLocalHom
  rw [← fam_trunc (edge_last x ▸ le_sup_right.trans (U.eqX.le.trans (sup_le_sup_left (Ideal.map_mono on) _))), h.eq, fam_map, Ideal.map_le_iff_le_comap,
    (Col.of_smooth U.sm).comap_eq U.ne_top bot_le]

theorem branch_stalk (hx : S.IsStalkPt x) (e : ℕ → Bool) (le : m ≤ N) (jump : m < N → ∀ J, J (m + 1) ≠ J m → edge x m ≤ (Th.sheet x ⊔ fam x J).radical) :
    IsRegularLocalRing (R ⧸ Th.sheet x ⊔ edge x m) ∧ ¬ LeAt (Th.sheet x ⊔ edge x m) (Th.sheet x) (Pa.toEnds.hat₀ e x) ∧
      ∀ J, fam x J ≤ Th.sheet x ⊔ edge x m → J (m + 1) = J m → ∀ i ≤ N + 1, J i = J 0 := by
  induction N, le using Nat.le_induction generalizing R
  all_goals
    obtain ⟨A, _, _, y, g, h⟩ := exists_lower hx
    have i1 := h.up.stalk.cnl
    have i2 := h.down.stalk.cnl
    have i3 := h.isLocalHom
    obtain ⟨L', W, J, t, U⟩ := up re hS h e
  case base =>
    have H := sh re hS h.down
    have := isPrime_of_regular H.regular
    refine ⟨U.eqX ▸ U.sm.regular H.regular, U.not_base, fun J l eq i lt => ?_⟩
    have := bdry_iff.1 H.off J ((U.fam_iff h le_rfl).1 (l.trans U.eqX.le))
    obtain rfl | lt := lt.eq_or_lt
    exacts [eq.trans (this m le_rfl), this i (by omega)]
  case succ N le ih _ _ _ _ =>
    replace jump := jump (by omega)
    obtain ⟨reg, n, only⟩ := ih h.down fun _ J ne => (Col.of_smooth U.sm).radical U.ne_top bot_le <| by
      have l := sup_le_iff.1 (U.eqX.le.trans (sup_le_sup_left (Ideal.map_mono (le_sup_left (b := fam y J))) _))
      rw [edge, ← fam_map, ← h.eq, fam_trunc (edge_last x ▸ l.2.trans Ideal.le_radical)]
      exact (jump J ne).trans (Ideal.radical_mono (sup_le l.1 ((U.fam_iff h le_sup_left).2 le_sup_right)))
    have := isPrime_of_regular reg
    replace reg := U.sm.regular reg
    have := isPrime_of_regular reg
    obtain ⟨P, pr, on, un, off, n⟩ := U.not_step (apart re hS h.down e) le_sup_left n
    replace only (J) (l : fam x J ≤ P) (eq : J (m + 1) = J m) := const_last (fam_le.2 fun a u => (Ideal.Quotient.mk_eq_one_iff_sub_mem _).2
      (on (re.partI.le_sheet hS (near hx) (Ideal.mem_sup_left ((re.partI.atLevel hS _).central x (near hx) a u))))) (fun k => off (k U.t_mem)) l
      (only J ((U.fam_iff h le_sup_left).1 (l.trans un)) eq)
    have l : Th.sheet x ⊔ edge x m ≤ P := sup_le on <| not_not.1 fun k => n <| inner re hS hx P (bdry_iff.2 fun J l =>
      only J l (not_not.1 fun ne => k ((jump J ne).trans (pr.radical_le_iff.2 (sup_le on l))))) e
    have eq : W ⊔ (Th.sheet y ⊔ edge y m).map g = Th.sheet x ⊔ edge x m ⊔ .span {t} := by
      rw [sup_right_comm, ← U.sup_eq U.le_X, Ideal.map_sup, ← sup_assoc, ← U.eqX, ← fam_map, ← h.eq, edge_last]
      exact eq_of_forall_ge_iff fun K => by simp only [sup_le_iff]; exact and_congr_right fun k => fam_trunc k.2
    rw [eq] at un reg
    obtain ⟨s, u, k⟩ := (LeAt.of_le (𝔦 := maximalIdeal R) un).nakayama pr l off (map_globalCharacterIdeal_le_maximalIdeal hx.seed _ ((edge_last x).le U.t_mem))
    obtain rfl := l.antisymm fun a m => (Ideal.unit_mul_mem_iff_mem _ (not_not.1 u)).1 (k a m)
    exact ⟨regular_of_cut reg fun r k => (pr.mem_or_mem k).resolve_left off, n, only⟩

variable [IsNoetherianRing R]

theorem hat₀_le {x : Pt O (S.Tor (N + 1)) R} (hx : S.Near x) (e) : Pa.toEnds.hat₀ e x ≤ Th.sheet x := by
  obtain ⟨A, _, _, _, u, f, _, U, rfl⟩ := AdicCompletionLimits.exists_fac hx
  obtain ⟨C, _, _, _, g, _, -, inj, st⟩ := U.exists_stalk
  have := le_sheet re hS st e
  rw [hat₀_map re hS U.near (near st), (re.partI.atLevel hS _).sheet_map _ _ U.near (near st), ← sup_eq_right, ← Ideal.map_sup] at this
  rw [hat₀_map re hS U.near hx, (re.partI.atLevel hS _).sheet_map _ _ U.near hx]
  exact Ideal.map_mono (sup_eq_right.1 (inj this))

theorem meet (hx : S.Near x) (e : ℕ → Bool) (le : m ≤ N) {𝔮 : ℕ → Ideal R} (an : Antitone 𝔮) (pr : ∀ k, (𝔮 k).IsPrime) (on : Th.sheet x ≤ 𝔮 (N + 1))
    (fl : Flag x m 𝔮) : Meet (𝔮 (N + 1)) (Th.sheet x) fun b => Pa.toEnds.hat₀ (Function.update e (m + 1) !b) x := by
  obtain ⟨A, _, _, _, u, f, _, U, rfl⟩ := AdicCompletionLimits.exists_fac hx
  obtain ⟨C, _, _, _, g, _, flat, -, st⟩ := U.exists_stalk
  obtain ⟨𝔯, an', pr', eq⟩ := exists_chain flat (𝔭 := fun k => (𝔮 k).comap f) (fun _ _ l => Ideal.comap_mono (an l)) fun _ => inferInstance
  have := fun on => meet_stalk re hS st e le an' pr' on (flag_map.2 (eq ▸ flag_map.1 fl))
  simp only [hat₀_map re hS U.near (near st), (re.partI.atLevel hS _).sheet_map _ _ U.near (near st), Ideal.map_le_iff_le_comap] at this
  simp only [hat₀_map re hS U.near hx, (re.partI.atLevel hS _).sheet_map _ _ U.near hx, Ideal.map_le_iff_le_comap] at on ⊢
  apply Meet.map
  rw [show (𝔮 _).comap f = _ from congrFun eq (N + 1)] at on ⊢
  exact (this on).of_map flat

theorem branch (hx : S.Near x) (tf : tors O _ ≤ RingHom.ker x) (fl : (Ideal.Quotient.lift _ x tf).Flat) (e : ℕ → Bool) (le : m ≤ N)
    (jump : m < N → ∀ J, J (m + 1) ≠ J m → edge x m ≤ (Th.sheet x ⊔ fam x J).radical) (𝔦 : Ideal R) [𝔦.IsPrime] (on : Th.sheet x ⊔ edge x m ≤ 𝔦) :
    ¬ LeAt 𝔦 (Th.sheet x) (Pa.toEnds.hat₀ e x) := by
  obtain ⟨A, _, _, _, u, f, _, U, rfl⟩ := AdicCompletionLimits.exists_fac hx
  obtain ⟨C, _, _, _, g, _, flat, -, st⟩ := U.exists_stalk
  have col := Col.of_comp U.isAdicCompletion (f := f) (@IsAdicComplete.le_jacobson_bot _ _ _ hx.complete) (.of_lift tf fl)
  have := fun j => (branch_stalk re hS st e le j).2.1
  simp only [hat₀_map re hS U.near (near st), (re.partI.atLevel hS _).sheet_map _ _ U.near (near st), edge, fam_map, ← Ideal.map_sup] at this
  simp only [hat₀_map re hS U.near hx, (re.partI.atLevel hS _).sheet_map _ _ U.near hx, edge, fam_map, ← Ideal.map_sup] at on jump ⊢
  refine fun k => this (fun l J ne => (Ideal.map_mono ?_).trans (Ideal.map_radical_le _)) (.map ((col.leAt le_sup_right k).anti ?_))
  · exact col.radical bot_ne_top (le_sup_of_le_left (le_sup_right.trans (re.partI.le_sheet hS U.near))) (by rw [bot_sup_eq]; exact jump l J ne)
  · rwa [← bot_sup_eq (Ideal.map g _), (Col.of_flat flat).comap_eq bot_ne_top bot_le, ← Ideal.map_le_iff_le_comap]

end ArtinAllFields.EF.Sh.PatchedCrossing
