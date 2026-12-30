import Gln.GaussianModel.FiniteCovers.Algebraicity.Systems.GenericPointFibres
import Gln.GaussianModel.FiniteCovers.Algebraicity.Systems.Chart
open scoped FiniteCoverTheory.Flags

noncomputable section
namespace FiniteCoverTheory.Systems.Frame
open GaussianFoundations GaussianFoundations.Flag GaussianFoundations.Motives Entropy Function

variable {L K : Lin} [World L] [Sited K] (R : Frame L K) {C : Constants L} {G : Gauss C} {Ω A B : Type}

def IsAt (M : Model G Ω) (X : K.Sub Unit) : Prop := ∀ γ : Gates,
  (∀ δ : Gates, γ • M = δ • M → R.act (G.gate γ) X = R.act (G.gate δ) X) ∧
    ∀ T : Finset Reg, Carries T (γ • M) → On (G.sitesOf T) (R.act (G.gate γ) X)

variable (G Ω) in
theorem closedLat : ClosedLat fun X => ∀ [Finite Ω] [Nonempty Ω] (h : Nonempty (Model G Ω)), R.IsAt h.some X :=
  .all fun _ => .all fun _ => .all fun _ => .all fun _ => .and (.all fun _ => .all fun _ => .eq (R.isEmb _) (R.isEmb _)) <|
    .all fun _ => .all fun _ => .comap (P := fun X => On _ X) ⟨isLat_class _, On.closed _ _⟩ (R.isEmb _)

variable (G Ω) in
def Space : Type := (R.closedLat G Ω).Elem

variable [Complete K]

instance : CompleteLattice (R.Space G Ω) := inferInstanceAs (CompleteLattice (ClosedLat.Elem _))
instance : GaussianFoundations.RankLattice (R.Space G Ω) := inferInstanceAs (GaussianFoundations.RankLattice (ClosedLat.Elem _))
instance : CompleteSpace (R.Space G Ω) := inferInstanceAs (CompleteSpace (ClosedLat.Elem _))

def ev (M : Model G Ω) : Map (R.Space G Ω) (K.Sub Unit) :=
  (R.act (G.gate (Classical.epsilon fun γ => γ • (Nonempty.intro M).some = M))).comp (.ofRk (·.1) (fun _ _ => id) rfl fun _ => rfl)

theorem isEmb_ev (M : Model G Ω) : (R.ev M).IsEmb := ⟨⟨fun X => (R.isEmb _).rk_eq X.1⟩, fun X Y => (R.isEmb _).inf X.1 Y.1⟩

theorem ev_injective (M : Model G Ω) : Injective (R.ev M) := fun X Y e => dist_eq_zero.1 <| by
  simp [dist_eq_rk, ← (R.isEmb_ev M).rk_eq, (R.isEmb_ev M).inf, (R.isEmb_ev M).sup, e]

def glue (f : Model G Ω → K.Sub Unit) : R.Space G Ω := Classical.epsilon fun X => ∀ M, R.ev M X = f M

def glueFlag (f : Model G Ω → K.SubspaceFlag) : GaussianFoundations.Flag (R.Space G Ω) := Classical.epsilon fun y => ∀ M, y.map (R.ev M) = f M

def val : Map (R.Space G Ω) (K.Sub Unit) := .ofRk (·.1) (fun _ _ => id) rfl fun _ => rfl

def into {α : Type*} [Lattice α] [BoundedOrder α] [RankLattice α] (g : Map α (K.Sub Unit))
    (h : ∀ X, Finite Ω → Nonempty Ω → ∀ k : Nonempty (Model G Ω), R.IsAt k.some (g X)) : Map α (R.Space G Ω) :=
  ⟨fun X => ⟨g X, @h X⟩, g.mono', ClosedLat.Elem.ext g.bot, ClosedLat.Elem.ext g.top, g.bound'⟩

theorem into_val {α : Type*} [Lattice α] [BoundedOrder α] [RankLattice α] (g : Map α (K.Sub Unit)) (h X) :
    (R.into (G := G) (Ω := Ω) g h X).1 = g X := rfl

def down : Map ((generic L).Space G Ω) (R.Space G Ω) := R.into (R.red.comp (generic L).val) fun X _ _ h γ =>
  ⟨fun δ e => (R.act_red _ X.1).trans ((congrArg R.red ((X.2 h γ).1 δ e)).trans (R.act_red _ X.1).symm),
    fun T k => (R.act_red (G.gate γ) X.1).symm ▸ R.on_red ((X.2 h γ).2 T k)⟩

variable [Finite Ω] [Nonempty Ω] [Finite A] [Nonempty A] (M : Model G Ω)

theorem ev_eq (γ : Gates) (X : R.Space G Ω) : R.ev (γ • (Nonempty.intro M).some) X = R.act (G.gate γ) X.1 :=
  (X.2 ⟨M⟩ _).1 γ (Classical.epsilon_spec (p := fun δ : Gates => δ • (Nonempty.intro M).some = γ • (Nonempty.intro M).some) ⟨γ, rfl⟩)

theorem ev_smul (γ : Gates) (X : R.Space G Ω) : R.ev (γ • M) X = R.act (G.gate γ) (R.ev M X) := by
  obtain ⟨δ, e⟩ := MulAction.exists_smul_eq Gates (Nonempty.intro M).some M
  rw [← e, ← mul_smul, R.ev_eq M, R.ev_eq M, map_mul, act_mul]

theorem map_ev_smul (γ : Gates) (y : GaussianFoundations.Flag (R.Space G Ω)) : y.map (R.ev (γ • M)) = (y.map (R.ev M)).map (R.act (G.gate γ)) :=
  GaussianFoundations.Flag.ext fun _ => R.ev_smul ..

variable {M} in
theorem on_ev {T : Finset Reg} (h : Carries T M) (X : R.Space G Ω) : On (G.sitesOf T) (R.ev M X) := by
  obtain ⟨δ, e⟩ := MulAction.exists_smul_eq Gates (Nonempty.intro M).some M
  rw [← e, R.ev_eq M]
  exact (X.2 ⟨M⟩ δ).2 T (e.symm ▸ h)

theorem ev_glue {f : Model G Ω → K.Sub Unit} (a : ∀ (γ : Gates) M, f (γ • M) = R.act (G.gate γ) (f M))
    (b : ∀ M (T : Finset Reg), Carries T M → On (G.sitesOf T) (f M)) : R.ev M (R.glue f) = f M := by
  refine Classical.epsilon_spec (p := fun X => ∀ M, R.ev M X = f M) ⟨⟨f (Nonempty.intro M).some,
    fun _ γ => ⟨fun δ e => by rw [← a, ← a, e], fun T h => a γ _ ▸ b _ T h⟩⟩, fun N => ?_⟩ M
  obtain ⟨δ, rfl⟩ := MulAction.exists_smul_eq Gates (Nonempty.intro M).some N
  exact (R.ev_eq M δ _).trans (a ..).symm

theorem ev_glueFlag {f : Model G Ω → K.SubspaceFlag} (a : ∀ (γ : Gates) M, f (γ • M) = (f M).map (R.act (G.gate γ)))
    (b : ∀ M (T : Finset Reg), Carries T M → (f M).In (On (G.sitesOf T) ·)) : (R.glueFlag f).map (R.ev M) = f M := by
  have e (M t) : R.ev M (R.glue (f · t)) = f M t := R.ev_glue M (by simp [a]) fun M T h => b M T h t
  have h := R.isEmb_ev M
  refine Classical.epsilon_spec (p := fun y : GaussianFoundations.Flag _ => ∀ M, y.map (R.ev M) = f M) ⟨⟨fun t => R.glue (f · t),
    fun s t l => inf_eq_left.1 (R.ev_injective M ?_), (f M).law, inferInstance, (f M).law_univ, fun t => ?_, (f M).memLp⟩,
    fun M => GaussianFoundations.Flag.ext (e M)⟩ M
  · rw [h.inf, e, e, inf_eq_left.2 ((f M).antitone l)]
  · rw [← h.rk_eq, e, law_Ici]

theorem finite_of_lens {Ω A : Type} [Finite Ω] [Nonempty Ω] (l : Lens Ω A) : Finite A :=
  .of_surjective l.get fun a => ⟨_, l.3 a (Classical.arbitrary Ω)⟩

open Classical in
def push {Ω A : Type} (l : Lens Ω A) : Map (R.Space G A) (R.Space G Ω) :=
  R.into (if h : Nonempty (Model G Ω) then R.ev (h.some.restrict l) else R.val) fun X _ n h γ => by
    have := finite_of_lens l
    have := n.map l.get
    rw [dite_eq_left h, ← R.ev_smul]
    exact ⟨fun δ e => (congrArg (fun N : Model G Ω => R.ev (N.restrict l) X) e).trans (R.ev_smul (h.some.restrict l) δ X),
      fun T k => R.on_ev (k.restrict l) X⟩

@[simp] theorem ev_push (l : Lens Ω A) (X) : R.ev M (R.push l X) = R.ev (M.restrict l) X := by
  obtain ⟨δ, e⟩ := MulAction.exists_smul_eq Gates (Nonempty.intro M).some M
  have k : (R.push l X).1 = R.ev ((Nonempty.intro M).some.restrict l) X :=
    (R.into_val ..).trans (DFunLike.congr_fun (dite_eq_left (Nonempty.intro M)) X)
  rw [← e, R.ev_eq M, k]
  exact (R.ev_smul _ δ X).symm

@[simp] theorem ev_down (X) : R.ev M (R.down X) = R.red ((generic L).ev M X) := by
  obtain ⟨δ, e⟩ := MulAction.exists_smul_eq Gates (Nonempty.intro M).some M
  rw [← e, R.ev_eq M, (generic L).ev_eq M]
  exact R.act_red _ X.1

variable (G Ω A) in
theorem _root_.FiniteCoverTheory.Systems.exists_apart : ∃ (P : Model G (Ω × A)) (S T : Finset Reg), Carries S (P.restrict .fst) ∧
    Carries T (P.restrict .snd) ∧ Disjoint (G.sitesOf S) (G.sitesOf T) := by
  obtain ⟨j, d⟩ := (eventually_fresh A {reg Ω 0}).exists
  obtain ⟨P, a, b, -⟩ := (carries_fresh G Ω 0).exists_prod (carries_fresh G A j) d
  exact ⟨P, _, _, a ▸ carries_fresh .., b ▸ carries_fresh .., G.disjoint_sitesOf (Finset.disjoint_coe.2 d)⟩

theorem rk_push_inf (X : R.Space G Ω) (Y : R.Space G A) : rk (R.push .fst X ⊓ R.push .snd Y) = rk X * rk Y := by
  obtain ⟨P, S, T, a, b, d⟩ := exists_apart G Ω A
  rw [← (R.isEmb_ev P).rk_eq, (R.isEmb_ev P).inf, ev_push, ev_push, R.rk_inf (R.on_ev a X) (On.compl (R.on_ev b Y) d),
    (R.isEmb_ev _).rk_eq, (R.isEmb_ev _).rk_eq]

variable {ι : Type} {q : ι → Setoid Ω}

variable (G q) in
def chart (c : ι → ℝ) : GaussianFoundations.Flag (R.Space G Ω) := R.glueFlag fun M => (bits M q (√(Real.log 2) • c)).map R.red

theorem ev_chart [Finite ι] (h : Bijective fun x k => Quotient.mk (q k) x) (c) :
    (R.chart G q c).map (R.ev M) = (bits M q (√(Real.log 2) • c)).map R.red :=
  R.ev_glueFlag M (fun γ M => GaussianFoundations.Flag.ext fun t => by simp [bits_smul M h, R.act_red]) fun M _ k t => R.on_red (on_bits M h k _ t)

end FiniteCoverTheory.Systems.Frame
