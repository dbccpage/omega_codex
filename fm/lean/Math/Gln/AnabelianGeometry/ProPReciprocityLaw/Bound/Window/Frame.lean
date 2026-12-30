import Gln.AnabelianGeometry.ProPReciprocityLaw.Bound.Window.Length
import Gln.AnabelianGeometry.ProPReciprocityLaw.Bound.Window.Reduction
import Gln.AnabelianGeometry.ProPReciprocityLaw.Bound.Window.Steps
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Heights.SmallIndexReductions.Main

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Filter Topology Fintype NumberField

noncomputable section

namespace MainClauses.AnabelianReciprocity.ProP.Bound.Window

open AbcFoundations HCone HeightLimitLattices HeightLimitLattices.Gr HeightLimitLattices.WF FiniteLengthSystem PeriodBoundConeSystems JetModuleSystems TranscendenceDegreeOne TranscendenceDegreeOne.E ValLat PP

variable {b : PeriodBoundConeSystems.Base} {A : Arith} {dg : Degree A} {K : Type} [Field K] [NumberField K] {p : ℕ}
  [Fact p.Prime] {W : BoundedHeightWordSystem dg b (cF K)} {io : K →+* ℂ_[p]} {r : ℕ → ℕ} {m : LevelwiseModuleStructure W.L} {o : Pw io r}

structure Frame (w : FixedPlaceWindow m o) where
  laws : W.Laws
  wf : WindowLaws₂ w
  J : ExponentialSizeIndexSets b
  H : ℕ → ℝ
  basis : Bool → ∀ j, J.ι j → o.O j
  bud : PeriodBoundConeSystems.Bud b H
  fine : Fine w.S o.ρ₀ w.D.v H fun j => 2 * H j * card (J.ι j)
  length : ∀ i (κ : ExponentialSizeIndexSets b) D, ∀ ε > 0, ∀ᶠ j in (b.U : Filter ℕ), ∀ x ∈ (W.g H (κ.mul J)).Low D j,
    2 * H j * (val x - val (evalRed w κ (basis i j) x)) ≤ ε

namespace Frame

variable {w : FixedPlaceWindow m o} (F : Frame w) {κ : ExponentialSizeIndexSets b}

theorem one_le (j : ℕ) : 1 ≤ 2 * F.H j := by linarith [one_le_H F.bud j]

theorem rel_evalRed_le {j : ℕ} {e : F.J.ι j → o.O j} {x : W.L.T (κ.mul F.J) j}
    {y : w.S.T (κ.mul F.J) j} {z : w.S.T κ j} {ε : ℝ}
    (h : 2 * F.H j * card (F.J.ι j) * rel ((w.D.v (κ.mul F.J) j).f x) y ≤ ε)
    (hz : evalSub e (w.S.e y) ≤ w.S.e z) : 2 * F.H j * rel (evalRed w κ e x) z ≤ ε := by
  refine le_trans ?_ h
  rw [mul_assoc (2 * F.H j)]
  refine mul_le_mul_of_nonneg_left ?_ (zero_le_one.trans (F.one_le j))
  exact (rel_anti_right _ (w.S.le_of ((w.S.e_mp (ι := κ.mul F.J) _ y).trans_le hz))).trans
    (rel_mp (by rw [card_prod, Nat.cast_mul, mul_comm]) _ _ _)

abbrev evWith (κ : ExponentialSizeIndexSets b) (wt : ℕ → ℝ) (one : ∀ j, 1 ≤ wt j)
    (hwt : ∀ᶠ j in (b.U : Filter ℕ), wt j = 2 * F.H j) : NearJoinPreservingMaps b.U (⊤ : Filter Bool) wt where
  T := W.L.T (κ.mul F.J)
  N := W.L.N (κ.mul F.J)
  U := W.L.U _
  g := W.g F.H _
  T' _ := w.S.T κ
  N' _ := w.S.N κ
  U' _ := w.S.U _
  ev i j := evalRed w κ (F.basis i j)
  one := one
  mass _ := m.ms.mass_N.trans w.S.mass_N.symm
  bot i j := le_bot_iff.1 <| w.S.le_of <| by
    rw [e_evalRed, OrderIso.map_bot, red_bot]
    exact (Sub.map_bot _).trans_le bot_le
  lb C _ _ h := .of_forall fun i ε hε => by
    filter_upwards [h, hwt, F.length i κ C ε hε] with j h hwt k x hx
    exact hwt ▸ k x (h hx)
  sup i C C' ε hε := by
    filter_upwards [hwt, F.fine.sup (κ.mul F.J) C C' ε hε] with j hwt k x hx y hy
    refine hwt ▸ F.rel_evalRed_le (k x hx y hy) ?_
    rw [OrderIso.map_sup, OrderIso.map_sup, e_evalRed, e_evalRed, e_red, e_red]
    exact (Sub.map_sup _ _ _).le

abbrev ev (κ : ExponentialSizeIndexSets b) : NearJoinPreservingMaps b.U (⊤ : Filter Bool) fun j => 2 * F.H j :=
  F.evWith κ _ F.one_le (.of_forall fun _ => rfl)

theorem evalRed_chT {j : ℕ} (e : F.J.ι j → o.O j) (c : ∀ j, ℕ → (m.ms.M j).Sub Unit) (k : ℕ) :
    evalRed w κ e (chT m.ms c (κ.mul F.J) j k) ≤
      chT w.S (fun j k => w.D.r j Unit (c j k)) κ j k := by
  have h : m.e (chT m.ms c (κ.mul F.J) j k) = (c j k).pow _ := e_chT m.ms
  refine w.S.le_of ?_
  rw [e_evalRed, h, e_chT w.S]
  exact (Sub.map_mono (evalMatrix (κ.ι j) e) (red_pow F.wf (c j k))).trans (Sub.map_pow_le _ _)

def graded (κ : ExponentialSizeIndexSets b) {wt : ℕ → ℝ} (one hwt) (ch : Chain) (le : ∀ j, (2 * ch.n j : ℕ) ≤ wt j)
    (g : GrW m.ms (m.chn ch) fun j => 2 * ch.n j) : (F.evWith κ wt one hwt).Gd where
  n j := 2 * ch.n j
  c := chT m.ms (m.chn ch) _
  c' _ := chT w.S (fun j k => w.D.r j Unit (m.chn ch j k)) _
  le := le
  chn j := by
    have h := PeriodBoundGradedLattices.Gd.isChain_filtrationChain (A.F (ch.x j)) _ (ch.pos j)
    have h' : PeriodBoundGradedLattices.Chn (L := (m.ms.M j).Sub Unit) (m.chn ch j) (2 * ch.n j) :=
      ⟨fun _ _ l => OrderHomClass.mono (m.mo j).up (h.1 l),
        (congrArg (m.mo j).up h.2.1).trans (TopHomClass.map_top _),
        (congrArg (m.mo j).up h.2.2).trans (BotHomClass.map_bot _)⟩
    refine ⟨chain_transfer_curve_box m.ms (n := fun j => 2 * ch.n j) h', fun i =>
      ⟨chain_transfer_curve_box _ (n := fun j => 2 * ch.n j) ⟨fun _ _ l => (w.D.r j _).monotone (h'.1 l),
        (congrArg (w.D.r j _) h'.2.1).trans (RkLat.eq_top_of_val
          (show lg ⊤ ≤ lg _ by rw [w.D.preserves_length, length_top_eq, length_top_eq, UltrafilterModuleSystem.mass, UltrafilterModuleSystem.mass])),
        (congrArg (w.D.r j _) h'.2.2).trans red_bot⟩,
      fun k => ⟨?_, ?_⟩⟩⟩
    · exact F.evalRed_chT (F.basis i j) (m.chn ch) k
    · exact (val_chain_eq_length _).trans ((w.D.preserves_length _ _ _).trans (val_chain_eq_length m.ms).symm)
  lo := (F.laws.low_directSum₂ F.H _).imp fun C h => h.mono fun j h k => by
    have e : ∀ U, m.e ((W.L.dsV (κ.mul F.J) j).f fun _ => U) = ((m.mo j).up U).pow _ := fun U =>
      (m.mo j).inj ((m.ε_e _).trans ((W.L.lattice_directSum_eq fun _ => U).trans ((m.mo j).ε_pow _).symm))
    exact Set.mem_of_eq_of_mem (m.e.symm_apply_eq.2 (e _).symm)
      (h (fun _ => PeriodBoundGradedLattices.chn (A.F (ch.x j)) (ch.n j) k) fun _ => Ww.stp ch j k)
  M := g.S'.N _
  M' _ := (w.g ch).S'.N _
  G := um (m.ms.U _) (g.S'.U _) (g.D.v _)
  G' _ := um (w.S.U _) ((w.g ch).S'.U _) ((w.g ch).D.v _)
  jt := tendsto_chain_val_sup m.ms g
  jt' _ := tendsto_chain_val_sup w.S (w.g ch)

theorem rel_gr {x z d} {s : PeriodBoundConeSystems.RenamingFamily κ} (f : Fib d s) (h : (F.ev κ).Rel x z) :
    (F.ev κ).Rel (m.ms.gr (ι := κ.mul F.J) (fun j a => d j a.1) (fun j a => s j a.1) x)
      fun i => w.S.gr d s (z i) := fun c => by
  have f' : Fib (ι := κ.mul F.J) (fun j a => d j a.1) fun j a => s j a.1 := fun j _ _ => f j _ _
  refine (h c).jointLawSecondRelation_pieces (E₂ := F.ev κ) (P := fun _ => Unit)
    (π := fun j _ => (W.L.grV (κ.mul F.J) j (fun a => d j a.1) fun a => s j a.1).f)
    (π' := fun _ j _ => (w.S.grV κ j (d j) (s j)).f)
    (fun _ _ => by rw [Fintype.sum_unique, LengthPreservingMonotoneMap.hv]; simp)
    (fun _ _ _ => by rw [Fintype.sum_unique, LengthPreservingMonotoneMap.hv]; simp) (fun _ => le_rfl) (fun _ => ())
    (by exact F.laws.low_fibre₂ _ _ _ _ f') (fun i C ε hε => ?_)
    (fun _ k => by exact m.ms.gr_step _ _ _ k) fun i _ k => by exact w.S.gr_step _ _ _ k
  filter_upwards [F.fine.gr _ _ _ C f' ε hε] with j k _ x hx
  refine (F.ev κ).wt_le (F.rel_evalRed_le (k x hx) ?_) hε
  rw [w.S.e_gr _ _ _ (f' j), w.S.e_gr _ _ _ (f j), e_evalRed, e_red]
  exact evalSub_grR _ _ (f j) _

def Related (y y' : w.S.X κ) : Prop := ∃ x z, (F.ev κ).Rel x z ∧ z false = y ∧ z true = y'

theorem keepsDistances {H : ℕ → ℝ} (hH : ∀ j, H j ≤ F.H j) :
    KeepsDistances w H (F.Related (κ := κ)) where
  gr := by
    rintro d s _ _ f ⟨x, z, h, rfl, rfl⟩
    exact ⟨_, _, F.rel_gr f h, rfl, rfl⟩
  box := by
    rintro a _ _ _ _ ⟨x, z, h, rfl, rfl⟩ ⟨x', z', h', rfl, rfl⟩
    exact ⟨_, _, (h.box h').smul a, rfl, rfl⟩
  dist_eq := by
    rintro _ _ _ _ ⟨x, z, h, rfl, rfl⟩ ⟨x', z', h', rfl, rfl⟩
    exact (h.dist h' false).trans (h.dist h' true).symm
  dist_red_eq := by
    rintro _ _ _ _ ⟨x, z, h, rfl, rfl⟩ ⟨x', z', h', rfl, rfl⟩ ch short
    obtain ⟨g, -⟩ := (limitLawsStatement_holds m).gr ch
    have hwt : ∀ᶠ j in (b.U : Filter ℕ), max (2 * F.H j) (2 * ch.n j : ℕ) = 2 * F.H j :=
      short.mono fun j short => max_eq_left <| by
        push_cast
        linarith [hH j, le_mul_of_one_le_right (Nat.cast_nonneg (ch.n j)) (b.ge j)]
    have key := NearJoinPreservingMaps.Rel.gd (F.graded κ (fun j => le_max_of_le_left (F.one_le j)) hwt ch
      (fun _ => le_max_right _ _) g) (x := x) (x' := x') (y := z) (y' := z') h h'
    exact (key false).trans (key true).symm

end Frame

end MainClauses.AnabelianReciprocity.ProP.Bound.Window
