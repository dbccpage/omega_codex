import Gln.AbelianVarieties.PadicPeriodBound.GradedLattices.AsymptoticLengthLattices

open Filter Topology Matrix Fintype NumberField
open scoped NNReal Kronecker
noncomputable section
namespace PeriodBoundGradedLattices
open AbcFoundations HCone HeightLimitLattices
universe u v
namespace Pl
open Scale Gr FiniteLengthSystem

structure Fn (s : Scale) where
  m : ℕ → ℕ
  η : ℕ → ℝ
  one : ∀ j, 1 ≤ η j
  key : ∀ N, s.HasNegligibleMargin N → s.NormalizedTendsto (fun j => m j * er (η j) (N j)) 0
variable {s : Scale} (F : Fn s) {k : s.Amb} {A : Arith} {dg : Degree A} {C : ℝ}
def Fn.sm (f : ℕ → ℕ → ℝ) (j : ℕ) : ℝ := (∑ b ∈ Finset.range (F.m j), f j b) / (s.r j * s.w j)
theorem Fn.familySum_add₂ (f g : ℕ → ℕ → ℝ) (j) : F.sm (fun j b => f j b + g j b) j = F.sm f j + F.sm g j := by
  simp only [Fn.sm, Finset.sum_add_distrib, add_div]
theorem Fn.normalizedSum_telescope (f : ℕ → ℕ → ℝ) (j) : F.sm f j - F.sm (fun j b => f j (b + 1)) j =
    f j 0 / (s.r j * s.w j) - f j (F.m j) / (s.r j * s.w j) := by
  simp only [Fn.sm, ← sub_div, ← Finset.sum_sub_distrib, Finset.sum_range_sub']
theorem Fn.familySum_le_of_le_add_errorTerm {f g : ℕ → ℕ → ℝ} {N : ℕ → ℕ} (hN : s.HasNegligibleMargin N) {c K : ℝ} (hc : 0 ≤ c) (hK : 0 ≤ K)
    (h : ∀ᶠ j in (s.U : Filter ℕ), ∀ b, f j b ≤ g j b + K * er (c * F.η j) (N j)) : LeUpToNullSequence s.U (F.sm f) (F.sm g) :=
  (le_of_to ((F.key N hN).mul₀ (K * (c + 1)))).1.ev (h.mono fun j p => by
    rw [Fn.sm, Fn.sm, ← sub_div, sub_zero, ← Finset.sum_sub_distrib]
    refine div_le_div_of_nonneg_right ?_ (s.rw_pos j).le
    have e : er (c * F.η j) (N j) ≤ (c + 1) * er (F.η j) (N j) := by
      have h1 : 0 ≤ F.η j * N j := mul_nonneg (zero_le_one.trans (F.one j)) (Nat.cast_nonneg _)
      have := mul_nonneg hc (mu_nonneg (N j))
      simp only [er]; nlinarith
    refine (Finset.sum_le_card_nsmul _ _ (K * ((c + 1) * er (F.η j) (N j))) fun b _ => ?_).trans (le_of_eq ?_)
    · linarith [p b, mul_le_mul_of_nonneg_left e hK]
    · rw [Finset.card_range, nsmul_eq_mul]; ring)
theorem Fn.familySum_le_of_le_add_mu {f g : ℕ → ℕ → ℝ} {N : ℕ → ℕ} (hN : s.HasNegligibleMargin N) {K : ℝ} (hK : 0 ≤ K)
    (h : ∀ᶠ j in (s.U : Filter ℕ), ∀ b, f j b ≤ g j b + K * mu (N j)) : LeUpToNullSequence s.U (F.sm f) (F.sm g) :=
  F.familySum_le_of_le_add_errorTerm hN le_rfl hK (by simpa only [zero_mul, er, zero_add] using h)

structure Fm (A : Arith) (k : s.Amb) : Type 1 where
  X : ∀ j, ℕ → Obj A (k.k j)
  N : ℕ → ℕ
  sm : s.HasNegligibleMargin N
  ok : ∀ᶠ j in (s.U : Filter ℕ), ∀ b, (X j b).IsAdmissibleObject ∧ (X j b).n ≤ N j
def Fm.R (x y : Fm A k) : Prop :=
  ∃ c : ℝ, 0 ≤ c ∧ ∀ᶠ j in (s.U : Filter ℕ), ∀ b, Obj.Mor (s.r j) (c * F.η j) (x.X j b) (y.X j b)
variable {F} (M : MorLaws A) {x y z : Fm A k}
include M in
theorem Fm.of {c d : ℝ} (hc : 0 ≤ c) (hd : 0 ≤ d) (m : ∀ᶠ j in (s.U : Filter ℕ), ∀ b, (x.X j b).IsAdmissibleObject → (y.X j b).IsAdmissibleObject →
    Obj.Mor (s.r j) (c * F.η j + d) (x.X j b) (y.X j b)) : Fm.R F x y :=
  ⟨c + d, by positivity, by
    filter_upwards [m, x.ok, y.ok] with j p q r b
    exact M.mono (q b).1 (by nlinarith [F.one j]) (p b (q b).1 (r b).1)⟩
include M in
theorem Fm.of₀ {d : ℝ} (hd : 0 ≤ d) (m : ∀ᶠ j in (s.U : Filter ℕ), ∀ b, Obj.Mor (s.r j) d (x.X j b) (y.X j b)) : Fm.R F x y :=
  Fm.of M le_rfl hd (m.mono fun j p b _ _ => by simpa using p b)
def Fm.add (x y : Fm A k) : Fm A k := ⟨fun j b => (x.X j b).add (y.X j b), _, x.sm.add y.sm, by
  filter_upwards [x.ok, y.ok] with j p q b
  exact ⟨M.ok_add (p b).1 (q b).1, card_sum.le.trans (add_le_add (p b).2 (q b).2)⟩⟩
def Fm.meet (x y : Fm A k) : Fm A k := ⟨fun j b => (x.X j b).meet (s.r j) (y.X j b), _, x.sm.add y.sm, by
  filter_upwards [x.ok, y.ok] with j p q b
  exact ⟨M.admissible_meet _ (p b).1 (q b).1, card_sum.le.trans (add_le_add (p b).2 (q b).2)⟩⟩
def Fm.map (t : AmbientOperator k k) (x : Fm A k) : Fm A k := ⟨fun j b => (x.X j b).map (t j), _, x.sm,
  x.ok.mono fun _ p b => ⟨M.ok_map _ (p b).1, (p b).2⟩⟩
def Fm.sh (x : Fm A k) : Fm A k := ⟨fun j b => x.X j (b + 1), _, x.sm, x.ok.mono fun _ p _ => p _⟩
def Fm.cst {X : Seq A k} (h : Adm X) : Fm A k := ⟨fun j _ => X j, _, h.sm, h.ok.mono fun _ p _ => ⟨p, le_rfl⟩⟩
theorem Fm.adm (x : Fm A k) (b : ℕ → ℕ) : Adm (k := k) fun j => x.X j (b j) :=
  ⟨x.ok.mono fun _ p => (p _).1, x.sm.of_le (x.ok.mono fun _ p => (p _).2)⟩
theorem Fm.R.sh : Fm.R F x y → Fm.R F x.sh y.sh
  | ⟨c, hc, m⟩ => ⟨c, hc, m.mono fun _ p _ => p _⟩
theorem Fn.nn (F : Fn s) {c : ℝ} (hc : 0 ≤ c) (j) : 0 ≤ c * F.η j := mul_nonneg hc (zero_le_one.trans (F.one j))

variable (F) (Ln : LenLaws dg C)
def soft : Soft s.U (Fm A k) where
  R := Fm.R F
  add := Fm.add M
  meet := Fm.meet M
  l x := F.sm fun j b => (x.X j b).len dg (s.r j)
  refl x := Fm.of₀ M le_rfl (x.ok.mono fun _ p b => M.refl _ (p b).1)
  trans := fun ⟨c, hc, m⟩ ⟨c', hc', m'⟩ => Fm.of M (add_nonneg hc hc') zero_le_one (by
    filter_upwards [m, m'] with j p q b o _
    rw [add_mul]; exact M.trans o (F.nn hc j) (F.nn hc' j) (p b) (q b))
  inl x _ := Fm.of₀ M zero_le_one (x.ok.mono fun _ p b => M.inl _ (p b).1)
  inr _ y := Fm.of₀ M zero_le_one (y.ok.mono fun _ p b => M.inr _ (p b).1)
  sup := fun {x y _} ⟨c, hc, m⟩ ⟨c', hc', m'⟩ => Fm.of M (add_nonneg hc hc') le_rfl (by
    filter_upwards [m, m', x.ok, y.ok] with j p q u v b _ o
    exact M.sup o (M.mono (u b).1 (by linarith [F.nn hc' j]) (p b)) (M.mono (v b).1 (by linarith [F.nn hc j]) (q b)))
  fst x y := Fm.of₀ M le_rfl ((x.ok.and y.ok).mono fun _ p b => M.fst _ (p.1 b).1 (p.2 b).1)
  snd x y := Fm.of₀ M le_rfl ((x.ok.and y.ok).mono fun _ p b => M.snd _ (p.1 b).1 (p.2 b).1)
  inf := fun ⟨c, hc, m⟩ ⟨c', hc', m'⟩ => Fm.of M (add_nonneg hc hc') zero_le_one (by
    filter_upwards [m, m'] with j p q b o _
    exact M.inf o (M.mono o (by linarith [F.nn hc' j]) (p b)) (M.mono o (by linarith [F.nn hc j]) (q b)))
  mono := fun {x y} ⟨c, hc, m⟩ => F.familySum_le_of_le_add_errorTerm (x.sm.add y.sm) hc (zero_le_one.trans Ln.one_le) (by
    filter_upwards [m, x.ok, y.ok] with j p u v b
    exact (Ln.mono (u b).1 (v b).1 (F.nn hc j) (p b)).trans (add_le_add_right (mul_le_mul_of_nonneg_left
      (errorTerm_mono_right (F.nn hc j) (add_le_add (u b).2 (v b).2)) (zero_le_one.trans Ln.one_le)) _))
  m₁ x y := by
    simp only [← F.familySum_add₂]
    refine F.familySum_le_of_le_add_mu (x.sm.add y.sm) (zero_le_one.trans Ln.one_le) ?_
    filter_upwards [x.ok, y.ok] with j u v b
    have := (abs_le.1 ((Ln.modular (s.r j) (u b).1 (v b).1).trans (mul_le_mul_of_nonneg_left
      (mu_mono (add_le_add (u b).2 (v b).2)) (zero_le_one.trans Ln.one_le)))).2
    dsimp only [Fm.add, Fm.meet]; linarith
  m₂ x y := by
    simp only [← F.familySum_add₂]
    refine F.familySum_le_of_le_add_mu (x.sm.add y.sm) (zero_le_one.trans Ln.one_le) ?_
    filter_upwards [x.ok, y.ok] with j u v b
    have := (abs_le.1 ((Ln.modular (s.r j) (u b).1 (v b).1).trans (mul_le_mul_of_nonneg_left
      (mu_mono (add_le_add (u b).2 (v b).2)) (zero_le_one.trans Ln.one_le)))).1
    dsimp only [Fm.add, Fm.meet]; linarith
  diag a := ⟨fun n j => (∀ b, ((a n).X j b).IsAdmissibleObject ∧ ((a n).X j b).n ≤ (a n).N j) ∧
      er (s.et j) ((a n).N j) / (s.r j * s.w j) ≤ 0 + 1 / ((n : ℝ) + 1),
    fun n => (a n).ok.and ((le_of_to (a n).sm).1 _ (by positivity)), fun m hm q =>
      ⟨⟨fun j => (a (m j)).X j, fun j => (a (m j)).N j, to_of_le (le_of_diag hm (q.mono fun _ p => p.2))
        (.of_ev (.of_forall fun j => div_nonneg (errorTerm_nonneg (s.et_pos j).le _) (s.rw_pos j).le)), q.mono fun _ p => p.1⟩,
        fun _ => ⟨rfl, fun _ => ⟨rfl, rfl⟩⟩⟩⟩

variable (Λ : Lim dg k) (T : Fm A k)
def IsChainTopToBottom : Prop := Fm.R F T.sh T ∧ Λ.cls (fun j => T.X j 0) = ⊤ ∧ Λ.cls (fun j => T.X j (F.m j)) = ⊥
def gr {X : Seq A k} (h : Adm X) : Fm A k := Fm.add M (Fm.meet M (Fm.cst h) T) T.sh
variable {Λ T} {X Y : Seq A k}
open Soft
theorem tel (x : Fm A k) : Tendsto (fun j => (soft F M Ln).l x j - (soft F M Ln).l x.sh j) s.U
    (𝓝 (val (Λ.cls fun j => x.X j 0) - val (Λ.cls fun j => x.X j (F.m j)))) :=
  (Tendsto.sub (Λ.val_cls _ (x.adm fun _ => 0)) (Λ.val_cls _ (x.adm F.m))).congr fun j =>
    (F.normalizedSum_telescope (fun j b => (x.X j b).len dg (s.r j)) j).symm
theorem gr_len (hT : IsChainTopToBottom F Λ T) (h : Adm X) : Tendsto (fun j => (soft F M Ln).l (gr M T h) j - (soft F M Ln).l T.sh j) s.U
    (𝓝 (val (Λ.cls X))) := by
  set P := soft F M Ln (k := k)
  have t := tel F M Ln (Λ := Λ) (P.meet (Fm.cst h) T)
  have e₁ : (Λ.cls fun j => (P.meet (Fm.cst h) T).X j 0) = Λ.cls X :=
    (Λ.cls_meet _ _ h (T.adm fun _ => 0)).trans (by rw [hT.2.1, inf_top_eq])
  have e₂ : (Λ.cls fun j => (P.meet (Fm.cst h) T).X j (F.m j)) = ⊥ :=
    (Λ.cls_meet _ _ h (T.adm F.m)).trans (by rw [hT.2.2, inf_bot_eq])
  rw [e₁, e₂, RkLat.val_bot, sub_zero] at t
  obtain ⟨t₁, t₂⟩ := le_of_to t
  have a : LeUpToNullSequence s.U _ (P.l (P.meet (Fm.cst h) T).sh) := P.mono (P.inf (P.trans (P.fst (P.meet (Fm.cst h) T) T.sh) (P.fst _ _)) (P.snd _ _))
  have b := P.mono (P.inf (P.inf (P.fst (Fm.cst h) T.sh) (P.trans (P.snd _ _) (z := T) hT.1)) (P.snd _ _))
  change LeUpToNullSequence s.U (P.l (P.meet (Fm.cst h) T).sh) _ at b
  change Tendsto (fun j => P.l (P.add (P.meet (Fm.cst h) T) T.sh) j - _) _ _
  exact to_of_le ((t₁.add b).add (P.m₁ (P.meet (Fm.cst h) T) T.sh)).lin ((t₂.add a).add (P.m₂ (P.meet (Fm.cst h) T) T.sh)).lin
include Ln in
theorem gr_mono (h : Adm X) (h' : Adm Y) (m : Fm.R F (Fm.cst h) (Fm.cst h')) : Fm.R F (gr M T h) (gr M T h') :=
  let P := soft F M Ln (k := k)
  P.sup (P.trans (P.inf (P.trans (P.fst _ _) m) (P.snd _ _)) (P.inl _ _)) (P.inr _ _)

theorem gr_le (hT : IsChainTopToBottom F Λ T) (h : Adm X) (h' : Adm Y) (l : Λ.cls X ≤ Λ.cls Y) : (soft F M Ln).le (gr M T h) (gr M T h') := by
  have t := gr_len F M Ln hT (h.add M h')
  rw [Λ.cls_add _ _ h h', sup_eq_right.2 l] at t
  have a := (soft F M Ln).inl (Fm.cst h) (Fm.cst h')
  have b := (soft F M Ln).inr (Fm.cst h) (Fm.cst h')
  exact (of_R (P := soft F M Ln) (gr_mono F M Ln h (h.add M h') a)).trans ((of_R (P := soft F M Ln) (gr_mono F M Ln h' (h.add M h') b)).rev
    ((le_of_to t).1.add (le_of_to (gr_len F M Ln hT h')).2).lin)
theorem exists_g (hT : IsChainTopToBottom F Λ T) : ∃ (G : Type 1) (_ : RkLat G) (g : LengthPreservingMonotoneMap Λ.W G), ∀ {X Y} (h : Adm X) (h' : Adm Y),
    Tendsto (fun j => (soft F M Ln).l (Fm.add M (gr M T h) (gr M T h')) j - (soft F M Ln).l T.sh j) s.U
      (𝓝 (val (g.f (Λ.cls X) ⊔ g.f (Λ.cls Y)))) := by
  obtain ⟨G, _, cls, hv, hl, ha, ht⟩ := (soft F M Ln).exists_int s.le (of_R (P := soft F M Ln) hT.1) (M := _)
    ((le_of_to (tel F M Ln (Λ := Λ) T)).1.lin (g := fun j => (soft F M Ln).l T.sh j + (val (Λ.cls fun j => T.X j 0) -
      val (Λ.cls fun j => T.X j (F.m j)))) )
  have mem : ∀ {X} (h : Adm X), (soft F M Ln).le T.sh (gr M T h) ∧ (soft F M Ln).le (gr M T h) T := fun h =>
    ⟨of_R ((soft F M Ln).inr _ _), of_R ((soft F M Ln).sup ((soft F M Ln).snd _ _) hT.1)⟩
  have mo : ∀ {X Y} (h : Adm X) (h' : Adm Y), Λ.cls X ≤ Λ.cls Y → cls ⟨_, mem h⟩ ≤ cls ⟨_, mem h'⟩ := fun h h' l =>
    hl _ _ (gr_le F M Ln hT h h' l)
  have eq : ∀ {X} (h : Adm X), cls ⟨_, mem (Λ.rep_adm (Λ.cls X))⟩ = cls ⟨_, mem h⟩ := fun h =>
    le_antisymm (mo _ _ (Λ.cls_rep _).le) (mo _ _ (Λ.cls_rep _).ge)
  refine ⟨G, inferInstance, ⟨⟨fun x => cls ⟨_, mem (Λ.rep_adm x)⟩, fun x y l => mo _ _ (by rwa [Λ.cls_rep, Λ.cls_rep])⟩,
    fun x => (tendsto_nhds_unique (hv ⟨_, mem (Λ.rep_adm x)⟩) (gr_len F M Ln hT (Λ.rep_adm x))).trans (by rw [Λ.cls_rep]), ?_⟩, fun h h' => ?_⟩
  · rw [← Λ.cls_top]
    refine (eq (Adm.top M k)).trans (ht _ (of_R ((soft F M Ln).trans ((soft F M Ln).inf ?_ ((soft F M Ln).refl T)) ((soft F M Ln).inl _ _))))
    exact Fm.of₀ M zero_le_one (T.ok.mono fun _ p b => M.top _ (p b).1)
  · change Tendsto _ _ (𝓝 (val (cls _ ⊔ cls _)))
    rw [eq h, eq h', ← ha _ _ ⟨_, (mem h).1.left _, (mem h).2.sup (mem h').2⟩ rfl]
    exact hv ⟨_, (mem h).1.left _, (mem h).2.sup (mem h').2⟩
end Pl

end PeriodBoundGradedLattices
