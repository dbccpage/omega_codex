import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.ResidueDiscCovers.PairingExtension
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.ResidueDiscCovers.PairingLocal
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.Fraction.SimpleZeroParameters
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.TowerCechCohomology.LevelCochains
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.WittRigidity
noncomputable section
open NumberField Filter Topology Set
open scoped Matrix
open ArtinSoluble.C.Rec (Disc)
namespace ArtinSoluble.Z.K.ResidueDiscCover.Pair
variable {k : Type} [Field k] [NumberField k] {p : ℕ} [Fact p.Prime] {X : CMTypeData k p} {n : Type} [Fintype n]
  {Z U : Set (n → Af k)} {hZ : X.IsFin Z} {f : (n → Af k) → ℂ_[p]} {x y : n → Af k} {ε : ℝ} {L : Submodule ℤ (n × X.Φ → ℂ)}

variable (X) in
def et (x : n → Af k) : n → Af k := idem X.connᶜ • x
open Classical in
theorem et_apply (i w) : et X x i w = if w ∈ X.conn then 0 else x i w := by
  have (P : Set (Pl k)) : (idem P • x) i w = (if w ∈ P then 1 else 0) * x i w := rfl
  rw [et, this]; by_cases h : w ∈ X.conn <;> simp [h]
theorem et_mem : et X x ∈ zeroAt X.conn := fun i w h => by rw [et_apply, if_pos h]
theorem et_eq (h : x ∈ zeroAt X.conn) : et X x = x := funext fun i => DFunLike.ext _ _ fun w => by
  classical
  rw [et_apply, ite_eq_right_iff]; exact fun k => (h i w k).symm
theorem sub_conn : x - y ∈ zeroAt X.connᶜ ↔ et X x = et X y := by
  simp only [funext_iff, DFunLike.ext_iff, et_apply]
  refine forall₂_congr fun i w => ?_
  rw [show (x - y) i w = x i w - y i w from rfl, sub_eq_zero]
  by_cases h : w ∈ X.conn <;> simp [h]
theorem et_fin (hZ : X.IsFin Z) : et X x ∈ Z ↔ x ∈ Z := by
  obtain ⟨Z, -, -, rfl⟩ := hZ; simp only [mem_setOf_eq, sub_conn, et_eq et_mem]
theorem et_tube (h : X.IsTube U) (hx : x ∈ U) : et X x ∈ U ∩ zeroAt X.conn :=
  ⟨by simpa using h.add_mem hx (sub_conn.2 (et_eq (et_mem (x := x)))), et_mem⟩
theorem compact_et (hZ : X.IsFin Z) : IsCompact (Z ∩ zeroAt X.conn) := by
  obtain ⟨Z, h, -, rfl⟩ := hZ
  convert h.image (f := et X) (continuous_const_smul _) using 1
  exact Set.ext fun x => ⟨fun ⟨⟨z, hz, e⟩, h⟩ => ⟨z, hz, (sub_conn.1 e).symm.trans (et_eq h)⟩,
    fun ⟨z, hz, e⟩ => e ▸ ⟨⟨z, hz, sub_conn.2 (et_eq et_mem)⟩, et_mem⟩⟩

def nb (hZ : X.IsFin Z) : Filter (n → Af k) where
  sets := {s | X.Near Z (· ∈ s)}
  univ_sets := let ⟨U, h, le, _⟩ := CMTypeData.exists_tube (Z' := ∅) hZ ⟨∅, isCompact_empty, isOpen_empty, by simp⟩ (by simp)
    ⟨U, h, le, fun _ _ => trivial⟩
  sets_of_superset := fun ⟨U, h, le, k⟩ s => ⟨U, h, le, fun x hx => s (k x hx)⟩
  inter_sets := fun ⟨_, h, le, k⟩ ⟨_, h', le', k'⟩ =>
    ⟨_, h.inter h', subset_inter le le', fun x hx => ⟨k x ⟨hx.1.1, hx.2⟩, k' x ⟨hx.1.2, hx.2⟩⟩⟩

theorem pick {P : Set (n → Af k) → Prop} (h : ∀ᶠ V in (nb hZ).smallSets, P V) : ∃ U, X.IsTube U ∧ Z ⊆ U ∧ P (X.core U) :=
  let ⟨_, ⟨U, h, le, s⟩, k⟩ := eventually_smallSets.1 h; ⟨U, h, le, k _ s⟩
theorem stalk_iff (hZ : X.IsFin Z) : f ∈ X.stalk ⊤ Z ↔ ∀ᶠ V in (nb hZ).smallSets, X.IsLimit V f :=
  ⟨fun ⟨U, h, le, k⟩ => eventually_smallSets.2 ⟨X.core U, ⟨U, h, le, fun _ => id⟩, fun _ => TowerCechCohomology.lim_mono k.1⟩,
    fun h => let ⟨U, h, le, k⟩ := pick h; ⟨U, h, le, k, fun _ _ => trivial⟩⟩
theorem const_stalk (hZ : X.IsFin Z) (c : ℂ_[p]) : (fun _ => c) ∈ X.stalk ⊤ Z :=
  let ⟨U, h, le, _⟩ := (nb hZ).univ_sets; ⟨U, h, le, h.const_mem trivial⟩
theorem mul_stalk (hZ : X.IsFin Z) {g} (a : f ∈ X.stalk ⊤ Z) (b : g ∈ X.stalk ⊤ Z) : f * g ∈ X.stalk ⊤ Z := by
  rw [stalk_iff hZ] at *; exact (a.and b).mono fun _ h => h.1.mul h.2

def A (hZ : X.IsFin Z) : Subring ((n → Af k) → ℂ_[p]) where
  carrier := {f | f ∈ X.stalk ⊤ Z ∧ ∀ᶠ x in nb hZ, ‖f x‖ ≤ 1}
  zero_mem' := ⟨const_stalk hZ 0, by simp⟩
  one_mem' := ⟨const_stalk hZ 1, by simp⟩
  add_mem' a b := ⟨(stalk_iff hZ).2 ((((stalk_iff hZ).1 a.1).and ((stalk_iff hZ).1 b.1)).mono fun _ h => h.1.add h.2),
    (a.2.and b.2).mono fun _ h => ultrametric_norm_add_le₈ h.1 h.2⟩
  mul_mem' a b := ⟨mul_stalk hZ a.1 b.1, (a.2.and b.2).mono fun _ h => C.Rec.Symb.mul_le h.1 h.2⟩
  neg_mem' {f} a := ⟨by rw [← neg_one_mul]; exact mul_stalk hZ (const_stalk hZ (-1)) a.1, by simpa using a.2⟩

instance : CommRing (A hZ) := (A hZ).toCommRing

theorem witt_mem (h : f ∈ X.stalk (Witt p) Z) : f ∈ A hZ := let ⟨U, h, le, l, w⟩ := h
  ⟨⟨U, h, le, l, fun _ _ => trivial⟩, U, h, le, fun x hx =>
    h.norm_le ⟨x, hx.1⟩ l TowerCechCohomology.etale_subset (fun y hy => Witt.norm_le ⟨_, w y hy⟩) x hx⟩

theorem ev_lim (F : A hZ) : ∀ᶠ V in (nb hZ).smallSets, X.IsLimit V F.1 ∧ ∀ x ∈ V, ‖F.1 x‖ ≤ 1 :=
  ((stalk_iff hZ).1 F.2.1).and F.2.2.smallSets

def IsEventuallyNormLE (ε : ℝ) (F : A hZ) : Prop := ∀ᶠ x in nb hZ, ‖F.1 x‖ ≤ ε
def Par (a : Fin (dim k n) → A hZ) : Prop := ∀ᶠ x in nb hZ, x ∉ Z → ∃ i, ‖(a i).1 x‖ = 1

variable {F G : A hZ} {a b : Fin (dim k n) → A hZ} {ν : A hZ → (Fin (dim k n) → A hZ) → ℂ_[p]}

theorem IsEventuallyNormLE.mul (h : IsEventuallyNormLE ε F) (G : A hZ) : IsEventuallyNormLE ε (G * F) := (G.2.2.and h).mono fun _ h => C.Rec.Symb.mul_le h.1 h.2
theorem IsEventuallyNormLE.add (h : IsEventuallyNormLE ε F) (k : IsEventuallyNormLE ε G) : IsEventuallyNormLE ε (F + G) := (h.and k).mono fun _ h => ultrametric_norm_add_le₈ h.1 h.2
theorem IsEventuallyNormLE.sub (h : IsEventuallyNormLE ε F) (k : IsEventuallyNormLE ε G) : IsEventuallyNormLE ε (F - G) := (h.and k).mono fun _ h => ultrametric_norm_sub_le₈ h.1 h.2

theorem norm_eq_one_of_norm_sub_lt_one {x y : ℂ_[p]} (h : ‖x - y‖ < 1) : ‖x‖ = 1 ↔ ‖y‖ = 1 := by
  have {x y : ℂ_[p]} (h : ‖x - y‖ < 1) (e : ‖y‖ = 1) : ‖x‖ = 1 := by
    rw [← sub_add_cancel x y, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (h.ne.trans_eq e.symm), e, max_eq_right h.le]
  exact ⟨this (by rwa [norm_sub_rev]), this h⟩

theorem Par.param (h : Par a) : X.IsParam Z fun i => (a i).1 := ⟨fun i => (a i).2.1, (eventually_all.2 fun i => (a i).2.2).and h⟩
theorem Par.pow (h : Par a) (N : ℕ) : Par (a ^ N) := h.mono fun x h hx => (h hx).imp fun i e => by simp [e]
theorem Par.near (h : Par a) (h1 : ε < 1) (e : ∀ i, IsEventuallyNormLE ε (a i - b i)) : Par b ∧ Par (a * b) := by
  refine eventually_and.1 ((h.and (eventually_all.2 e)).mono fun x h => imp_and.1 fun hx => ?_)
  obtain ⟨i, hi⟩ := h.1 hx
  have : ‖(b i).1 x‖ = 1 := (norm_eq_one_of_norm_sub_lt_one ((h.2 i).trans_lt h1)).1 hi
  exact ⟨⟨i, this⟩, i, by simp [hi, this]⟩

structure Res (ν : A hZ → (Fin (dim k n) → A hZ) → ℂ_[p]) : Prop where
  add : ∀ {a}, Par a → ∀ F G, ν (F + G) a = ν F a + ν G a
  smul : ∀ {a}, Par a → ∀ {G : A hZ} {c}, G.1 = (fun _ => c) → ∀ F, ν (G * F) a = c * ν F a
  bound : ∀ {a F ε}, Par a → 0 ≤ ε → IsEventuallyNormLE ε F → ‖ν F a‖ ≤ ε
  ideal : ∀ {a}, Par a → ∀ F i, ν (F * a i) a = 0
  det : ∀ {a b} {C : Matrix _ _ (A hZ)}, Par a → Par b → C *ᵥ a = b → ∀ F, ν (F * C.det) b = ν F a
  witt : ∀ {a F}, Par a → (∀ i, (a i).1 ∈ X.stalk (Witt p) Z) → F.1 ∈ X.stalk (Witt p) Z → ν F a ∈ Witt p

theorem mu_smul (hZ : X.IsFin Z) {μ a} (h : X.IsResidue Z μ) (P : X.IsParam Z a) (hf : f ∈ X.stalk ⊤ Z) (c : ℂ_[p]) :
    μ (c • f) a = c * μ f a := by
  have z : μ 0 a = 0 := by simpa using h.linear a P f hf 0 (const_stalk hZ 0) 1
  simpa [z] using h.linear a P f hf 0 (const_stalk hZ 0) c

theorem res_mu (hZ : X.IsFin Z) {μ} (h : X.IsResidue Z μ) : Res (hZ := hZ) fun F a => μ F.1 fun i => (a i).1 where
  add P F G := by simpa using h.linear _ P.param _ F.2.1 _ G.2.1 1
  smul P G c e F := by rw [← mu_smul hZ h P.param F.2.1, Subring.coe_mul, e]; rfl
  bound {_ F ε} P := h.bound _ P.param _ F.2.1 ε
  ideal P F i := by rw [mul_comm]; exact h.ideal _ P.param _ F.2.1 i
  det {a b C} P Q e F := by
    have := h.transform _ _ P.param Q.param _ F.2.1 ((A hZ).subtype.mapMatrix C) (fun i j => (C i j).2.1)
      (Eventually.of_forall (f := nb hZ) fun x i => by rw [← e]; exact congrFun ((A hZ).subtype.map_mulVec C a i) x)
    rwa [← RingHom.map_det, Subring.subtype_apply, ← Subring.coe_mul] at this
  witt P w := h.witt _ P.param w _

theorem Res.mul (h : Res ν) (P : Par a) (Q : Par (b * a)) (F) : ν (F * ∏ i, b i) (b * a) = ν F a := by
  rw [← Matrix.det_diagonal]; exact h.det P Q (funext (Matrix.mulVec_diagonal b a)) F

theorem Res.close (h : Res ν) (P : Par a) (h0 : 0 ≤ ε) (h1 : ε < 1) (e : ∀ i, IsEventuallyNormLE ε (a i - b i)) (s : IsEventuallyNormLE ε (F - G)) :
    ‖ν F a - ν G b‖ ≤ ε := by
  obtain ⟨Q, R⟩ := P.near h1 e
  rw [← h.mul Q R, ← h.mul (b := b) P (by rwa [mul_comm]), mul_comm b, ← sub_add_cancel (F * _) (G * ∏ i, a i), h.add R,
    add_sub_cancel_right]
  refine h.bound R h0 ?_
  induction (Finset.univ : Finset (Fin (dim k n))) using Finset.cons_induction with
  | empty => simpa
  | cons i t _ ih =>
    refine (congrArg (IsEventuallyNormLE ε) ?_).mp ((ih.mul (b i)).sub ((e i).mul (G * ∏ i ∈ t, a i)))
    rw [Finset.prod_cons, Finset.prod_cons]; ring

def Full (a : Fin (dim k n) → A hZ) : Prop := ∀ i, ∀ y ∈ Z ∩ zeroAt X.conn, ‖(a i).1 y‖ ≠ 1

theorem exists_full (hZ : X.IsFin Z) : ∃ b : Fin (dim k n) → A hZ, Par b ∧ Full b ∧ ∀ i, (b i).1 ∈ X.stalk (Witt p) Z := by
  obtain ⟨L, S, V, t, h, le, -⟩ := FrCM.exists_std hZ (compact_et hZ) inter_subset_left univ_mem
  have P : ∀ᶠ x in nb hZ, _ := h.param.2
  have z i : ∀ y ∈ S, X.padicAvatar₂ (t i) y = 0 := by
    obtain ⟨L', e, c, hc, rfl⟩ := h.nb
    refine TowerCechCohomology.of_rat X (C := {0}) h.isOpen ((CMTypeData.isLimit_tube_avatar e c ((h.reg i).mem_natAlg h.tors)).continuousOn.mono
      (h.subset.trans hc)) isClosed_singleton fun x hx => ?_
    rw [CMTypeData.avatar_co_eq_of_isReg e c h.tors (h.reg i) ((CMTypeData.co_mem_tube e c x).1 (hc (h.subset hx))), (h.zeros.le ⟨x, hx, rfl⟩).2 i]; simp
  have T i : ∃ b ∈ X.stalk (Witt p) Z, ∀ᶠ x in nb hZ, ‖X.padicAvatar₂ (t i) x‖ = 1 ↔ ‖b x‖ = 1 := by
    obtain ⟨U, hU, le, l, b⟩ := pick (ev_lim (hZ := hZ) ⟨_, h.param.1 i, P.mono fun x h => h.1 i⟩)
    obtain ⟨T, hT, ε, h1, e⟩ := hU.exists_teich ⟨l, fun _ _ => trivial⟩ b
    exact ⟨T 0, ⟨U, hU, le, (hT 0).1⟩, U, hU, le, fun x hx => norm_eq_one_of_norm_sub_lt_one ((e x hx).trans_lt h1)⟩
  choose b w e using T
  refine ⟨fun i => ⟨_, witt_mem (w i)⟩, (P.and (eventually_all.2 e)).mono fun x h hx => (h.1.2 hx).imp fun i => (h.2 i).1,
    fun i y hy u => ?_, w⟩
  obtain ⟨U, -, l, e⟩ := e i
  simpa [z i y (le hy)] using (e y (TowerCechCohomology.etale_subset ⟨l hy.1, hy.2⟩)).2 u

structure Ch (c : Chart X.ι L) (av : c.ring →+* A hZ) : Prop where
  tors : tors L = X.M n
  lev : ∃ B, TowerCechCohomology.Lev L B
  le : Z ⊆ X.tube c
  lim : ∀ g, X.IsLimit (X.tube c) (av g).1
  val : ∀ g x (hx : emb X.Φ x ∈ c.tube), (av g).1 (X.co x) = X.ι (g.1 ⟨_, c.tube_subset_gen hx⟩)
  const : ∀ d : complexPadicIntegers X.ι, (av (algebraMap _ _ d)).1 = fun _ => X.ι d

theorem exists_isChartAvatar (hZ : X.IsFin Z) [(nb hZ).NeBot] {B} (l : TowerCechCohomology.Lev L B) (c : Chart X.ι L) (le : Z ⊆ X.tube c) :
    ∃ av : c.ring →+* A hZ, Ch c av ∧ ∀ G (h : c.IsFn G), EqOn (av (Model.elt h)).1 (X.padicAvatar₂ G) (X.tube c) := by
  have C : TowerCechCohomology.IsLevelChart L _ _ _ := ⟨l.level.tors, c, rfl, rfl, rfl⟩
  obtain ⟨x₀, h0⟩ := nonempty_of_mem (f := nb hZ) (s := X.tube c) ⟨_, C.isTube, le, fun _ h => h.1⟩
  have ex x : ∃ y ∈ X.tube c, x ∈ X.tube c → y = x := (em (x ∈ X.tube c)).elim (⟨x, ·, fun _ => rfl⟩) fun h => ⟨x₀, h0, h.elim⟩
  choose r m fix using ex
  choose G hG eG using Model.exists_eq_chartElement (c := c)
  have V g := C.av C.1 (hG g).isReg
  have val g x (hx : emb X.Φ x ∈ c.tube) : X.padicAvatar₂ (G g) (X.co x) = X.ι (g.1 ⟨_, c.tube_subset_gen hx⟩) :=
    ((V g).eq x ((C.mem x).2 hx)).trans (congrArg (fun g : c.ring => X.ι (g.1 ⟨_, c.tube_subset_gen hx⟩)) (eG g)).symm
  have uq g {f} (l : X.IsLimit (X.tube c) f) (e : ∀ x (hx : emb X.Φ x ∈ c.tube), X.ι (g.1 ⟨_, c.tube_subset_gen hx⟩) = f (X.co x)) :
      X.padicAvatar₂ (G g) ∘ r = f ∘ r := funext fun x =>
    TowerCechCohomology.of_rat X C.isTube.isClopen.2 ((V g).lim.continuousOn.prodMk l.continuousOn) isClosed_diagonal
      (fun x hx => (val g x ((C.mem x).1 hx)).trans (e x ((C.mem x).1 hx))) _ (m x)
  have lim g : X.IsLimit (X.tube c) (X.padicAvatar₂ (G g) ∘ r) := fun ε hε => by
    obtain ⟨L', hL', c', G, hG, le, h⟩ := (V g).lim ε hε
    exact ⟨L', hL', c', G, hG, le, fun x hx => by rw [Function.comp, fix x hx]; exact h x hx⟩
  have mem g : X.padicAvatar₂ (G g) ∘ r ∈ A hZ := ⟨⟨_, C.isTube, le, TowerCechCohomology.lim_mono (lim g) inter_subset_left, fun _ _ => trivial⟩,
    .of_forall fun x => TowerCechCohomology.of_rat X C.isTube.isClopen.2 (V g).lim.continuousOn.norm (isClosed_Iic (a := 1))
      (fun x hx => by rw [(V g).eq x hx]; exact (hG g).norm_le ((C.mem x).1 hx)) _ (m x)⟩
  refine ⟨.mk' ⟨⟨fun g => ⟨_, mem g⟩, Subtype.ext ((uq 1 (TowerCechCohomology.lim_const C.isTube 1) fun _ _ => rfl).trans (funext fun _ => X.ι.map_one))⟩,
    fun g h => Subtype.ext (uq (g * h) ((V g).lim.mul (V h).lim) fun x hx => by simp [val _ x hx])⟩
    fun g h => Subtype.ext (uq (g + h) ((V g).lim.add (V h).lim) fun x hx => by simp [val _ x hx]),
    ⟨C.1, ⟨B, l⟩, le, lim, fun g x hx => (congrArg (X.padicAvatar₂ (G g)) (fix _ ((C.mem x).2 hx))).trans (val g x hx),
      fun d => uq (algebraMap _ _ d) (TowerCechCohomology.lim_const C.isTube d) fun _ _ => rfl⟩, fun G h x hx => ?_⟩
  have W := C.av C.1 h.isReg
  exact (congrFun (uq (Model.elt h) W.lim fun x hx => (W.eq x ((C.mem x).2 hx)).symm) x).trans (congrArg (X.padicAvatar₂ G) (fix x hx))

theorem approx [(nb hZ).NeBot] {I : Type} [Finite I] (F : I → A hZ) (h0 : 0 < ε) (h1 : ε < 1) {P : (n → Af k) → Prop}
    (hP : ∀ᶠ x in nb hZ, P x) :
    ∃ (L : Submodule ℤ (n × X.Φ → ℂ)) (c : Chart X.ι L) (av : c.ring →+* A hZ) (g : I → c.ring), Ch c av ∧
      (∀ x ∈ X.core (X.tube c), P x) ∧ ∀ i, ∀ x ∈ X.core (X.tube c), ‖(F i).1 x - (av (g i)).1 x‖ ≤ ε := by
  obtain ⟨_, ⟨L₀, e₀, c₀, rfl⟩, le, hP, hF⟩ := pick (hP.smallSets.and (eventually_all.2 fun i => ev_lim (F i)))
  choose L' e G reg ap using fun i => CMTypeData.exists_approx (R := ⊤) e₀ c₀ ⟨(hF i).1, fun _ _ => trivial⟩ h0
  obtain ⟨L, B, l, -, fine⟩ := TowerCechCohomology.exists_fine univ_mem (fun i : Option I => i.elim L₀ L') (Option.rec e₀ e)
  have C := TowerCechCohomology.IsLevelChart.down ⟨e₀, c₀, rfl, rfl, rfl⟩ l.level (fine none)
  have ⟨_, c, eg, et, eU⟩ := C
  have fn i : c.IsFn (G i) := ((Model.isGood X C.1).isFn_iff c).2 ⟨eg ▸ (reg i).mono l.level.lat (fine (some i)), fun z hz => by
    obtain ⟨x, hx, rfl⟩ := C.rat (et ▸ hz)
    have V := C.av (e i) (reg i)
    rw [← V.eq x hx]
    exact C.isTube.norm_le ⟨_, hx⟩ V.lim inter_subset_left
      (fun y hy => (norm_le_iff_of_norm_sub_le ((ap i y (TowerCechCohomology.etale_subset hy)).trans h1.le)).1 ((hF i).2 y (TowerCechCohomology.etale_subset hy))) _ hx⟩
  rw [← eU] at le hP ap
  obtain ⟨av, h, e⟩ := exists_isChartAvatar hZ l c le
  exact ⟨L, c, av, fun i => Model.elt (fn i), h, hP, fun i x hx => by rw [e _ _ hx.1]; exact ap i x hx⟩

end ArtinSoluble.Z.K.ResidueDiscCover.Pair
