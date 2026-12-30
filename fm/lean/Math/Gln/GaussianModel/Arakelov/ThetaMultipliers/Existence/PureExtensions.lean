import Gln.GaussianModel.Arakelov.ThetaMultipliers.Existence.FreeCover
import Gln.GaussianModel.Arakelov.ThetaMultipliers.Existence.DistantHearts
import Gln.GaussianModel.Arakelov.ThetaMultipliers.Vanishing.ChangeOfRing

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Arakelov.Theta.Exist
open CategoryTheory Limits RamanujanBound RamanujanBound.Axes.Large GaussianCohomology GaussianVarieties GaussianVarieties.Heart GaussianVarieties.Heart.Graded Filter
open GaussianVarieties.Heart.Reg (up hom)
open RamanujanBound.Axes (space cohomologyLength_twist₂)
open GaussianVarieties.Jets (Idx Cx)
open FormsAsCovers.Hall.Angles.Free (cohomologyLength_shift_obj)

variable {R ι κ : Type} [GaussianFoundations.Laurent.OpField R] [Algebra Qbar R] [Fintype ι] [Fintype κ] {r : ℕ} {a b t e : ℤ}

variable (R r b) in
abbrev IdentityRegularModule := Reg r b (.id Qbar R)

variable {L M N : IdentityRegularModule R r b}

abbrev mapRows (f : M ⟶ N) {ι : Type} := (up f).compLeft ι

def der : (M ⟶ N) →+ (M.M.obj ⟶ N.M.obj) := (Reg.derived r b _).mapAddHom

theorem der_comp (f : L ⟶ M) (g : M ⟶ N) : der (f ≫ g) = der f ≫ der g := (Reg.derived r b _).map_comp f g

theorem on_on (f : L ⟶ M) (g : M ⟶ N) (v : ι → _) : mapRows g (mapRows f v) = mapRows (f ≫ g) v := by rw [mapRows, mapRows, mapRows, Reg.up_comp]; rfl

@[simp] theorem on_zero (v : ι → _) : mapRows (0 : M ⟶ N) v = 0 := by rw [mapRows, Reg.up_eq 0 (g := 0) fun _ => (map_zero N.j).symm]; rfl

@[simp] theorem on_id (v : ι → _) : mapRows (𝟙 M) v = v := by rw [mapRows, Reg.up_eq (𝟙 M) (g := .id) fun _ => rfl]; rfl

theorem on_mem (f : M ⟶ N) {v} (h : v ∈ rows ι (M.x.deg a)) : mapRows f v ∈ rows ι (N.x.deg a) := fun i t => Reg.up_mem f (h i t)

instance : HasBinaryBiproducts (IdentityRegularModule R r b) := hasBinaryBiproducts_of_finite_biproducts _

variable (b) in
def Reads (F : FormsAsCovers.Hall.Angles.RankFn ((space r).Mod R)) (d : Matrix ι κ (Toric R r)) (t : ℤ) : Prop :=
  ∀ {M N M' M'' : IdentityRegularModule R r b} (m : M ⟶ N) (f : M ⟶ M') (m' : M'' ⟶ M') {Q} {p : _ ⟶ Q}, F.IsExact (der m') p →
    (∀ {X} (k : X ⟶ _), k ≫ der m = 0 → F.r (k ≫ der f ≫ p) = 0) → ∀ v ∈ M.x.ker d t, mapRows m v = 0 → ∃ w ∈ M''.x.ker d t, mapRows m' w = mapRows f v

theorem reads_of {C : Type*} [Category C] [Preadditive C] [HasFiniteBiproducts C] {P : C ⥤ (space r).Mod R} {y : C ⥤ ModuleCat.{0} R} [P.Additive] [y.Additive] {F}
    (same : SameRanks P y F) (space : ∀ M, Module.Finite R (y.obj M) ∧ Module.Projective R (y.obj M)) {M N M' M'' : C} (m : M ⟶ N) (f : M ⟶ M') (m' : M'' ⟶ M')
    {Q} {p : _ ⟶ Q} (x : F.IsExact (P.map m') p) (h : ∀ {X} (k : X ⟶ _), k ≫ P.map m = 0 → F.r (k ≫ P.map f ≫ p) = 0) :
    (y.map m).hom.ker.map (y.map f).hom ≤ (y.map m').hom.range := by
  have u (M) := (space M).1
  have v (M) := (space M).2
  obtain ⟨X, k, t⟩ := IsTri.cocone (P.map m)
  have := Gives.exc same (e := k ≫ P.map f) (e' := P.map m') (B' := (y.map m').hom.range) ⟨_, _, m, f, X, k, F.isExact t, fun _ _ => rfl, rfl⟩
    ⟨_, M'', 0, m', _, 𝟙 _, ⟨by simp, by simp [F.zero]⟩, by simp [Alike], by simp⟩ x
  rw [Category.assoc, h k t.zero, Marked.exc] at this
  exact inf_eq_left.1 (eq_of_le_of_realDim_le inf_le_left (by linarith))

variable (e) in
abbrev twist {b'} (l : b ≤ b' + e) : IdentityRegularModule R r b ⥤ IdentityRegularModule R r b' where
  obj M := Reg.mk (M := M.M.twist e) (x := ⟨M.x.act, (M.x.deg <| · + e), fun h => M.x.mem (by simpa)⟩)
    ⟨M.lifts.1, fun _ => M.lifts.2 _, M.lifts.3, M.lifts.4⟩ (M.regular.twist e l)
  map f := twistMap (hom f) e

theorem space_value (K : Bundle R r) (h : ∀ p, b < K.tw p) (M : IdentityRegularModule R r b) :
    Module.Finite R ((K.value b _).obj M) ∧ Module.Projective R ((K.value b _).obj M) := by
  have : Module.Finite R (M.x.ker (K.cx.d 0) (K.tw 1)) := by rw [Bundle.ker_eq h M 0]; infer_instance
  have p := M.lifts.projective M.regular (K.tw 1)
  have q : Module.Projective R (rows (K.cx.V 1) (M.x.deg (K.tw 1))) := .of_equiv (Marked.piEquiv _).symm
  exact ⟨this, .of_equiv (LinearEquiv.ofInjective _ (Submodule.inclusion_injective (inf_le_left : M.x.ker (K.cx.d 0) (K.tw 1) ≤ _))).symm⟩

theorem reads_twist {K : Bundle R r} {F b'} (same : SameRanks (Reg.derived r b' (.id Qbar R)) (K.value _ _) F) (h : ∀ p, b' < K.tw p) (l : b ≤ b' + e) :
    Reads b (F.comap (Twist R r e)) (K.cx.d 0) (K.tw 1 + e) := fun m f m' _ _ x k v u z => by
  have : (twist (R := R) (r := r) e l).Additive := ⟨rfl⟩
  obtain ⟨w, o⟩ := reads_of (P := Reg.derived r b _) (y := twist e l ⋙ K.value _ _) ⟨fun _ => same.1 _, fun f => (rank_twist F (hom f)).trans (same.2 ((twist e l).map f))⟩
    (fun _ => space_value K h _) m f m' x k ⟨⟨v, u⟩, Subtype.ext z, rfl⟩
  exact ⟨w.1, w.2, congrArg Subtype.val o⟩

variable (b) in
structure Free where
  n : ℕ
  a : ℤ
  le : 0 ≤ b + a

variable (R r) in
def Free.reg (F : Free b) : IdentityRegularModule R r b := .of (regular_free (ι := Fin F.n) F.le)

theorem exists_free (f : M ⟶ N) (l : a ≤ b) {v} (h : v ∈ rows ι (M.x.deg a)) (z : mapRows f v = 0) :
    ∃ (F : Free b) (m : F.reg R r ⟶ M), m ≫ f = 0 ∧ ∃ y ∈ rows ι ((F.reg R r).x.deg a), mapRows m y = v := by
  have := N.regular.1; have := M.regular.2
  obtain ⟨n, s, e⟩ := Submodule.fg_iff_exists_fin_generating_family.1 (Module.Finite.iff_fg.1 (inferInstance : Module.Finite R ↥(M.M.P.deg a ⊓ (lin (hom f)).ker)))
  have k (i) := e.le (Submodule.subset_span ⟨i, rfl⟩)
  let F : Free b := ⟨n, -a, by omega⟩
  let m : F.reg R r ⟶ M := fromFree s fun i => by simpa [F] using (k i).1
  have : M.x.deg a ⊓ (up f).ker ≤ ((F.reg R r).x.deg a).map (up m) := by
    rw [Reg.ker_up, (F.reg R r).lifts.2, map_rise (Reg.up_apply m)]
    exact Submodule.span_mono (Set.image_mono (e.ge.trans (Submodule.span_le.2 (by rintro _ ⟨i, rfl⟩; exact ⟨_, single_mem i (by simp [F]), fromFree_single ..⟩))))
  choose y p q using fun i => this ⟨h i trivial, congrFun z i⟩
  exact ⟨F, m, free_ext fun i => (congrArg (lin (hom f)) (fromFree_single ..)).trans (k i).2, y, fun i _ => p i, funext q⟩

theorem eventually_exact {U V W : Idx} {f : Matrix U V _} {g : Matrix V W _} {c} (h : (toric R r).Splits c a t e f g) :
    ∀ᶠ β in atBot, ∀ F : Free b, 0 ≤ β + F.a → ∀ v ∈ (F.reg R r).x.ker g t, ∃ y ∈ rows U ((F.reg R r).x.deg a), (F.reg R r).x.mat f y = v := by
  filter_upwards [eventually_lt_atBot t, eventually_lt_atBot (a - Fintype.card (Fin (r + 1)) * c)] with β p q F l v m
  have reg : (F.reg R r).M.Regular β := regular_free l
  generalize F.reg R r = M at v m reg
  let S : Core.Right (toric R r) M.W := ⟨⟨⟨⟨(M.x.act · |>.toAddMonoidHom.toIntLinearMap), by ext; simp⟩, fun _ _ => by ext; simp⟩, by ext; simp, fun _ _ => by ext; simp⟩,
    (M.x.deg · |>.toAddSubgroup.toIntSubmodule), M.x.mem⟩
  have kos (v) : Jets.kos (S.axial.axis · ^ 1) v = Jets.kos (M.x.axial.axis · ^ 1) v := by ext; simp only [Jets.kos_apply, pow_one]; rfl
  have mat {U V : Idx} (f : Matrix U V _) (v) : S.mat f v = M.x.mat f v := by ext; rw [S.mat_apply, M.x.mat_apply]; rfl
  obtain ⟨y, u, w⟩ := Core.Right.exact_splits (S := S) (b := β + 1) h (fun g l z => by
    simp only [kos]; exact Core.reg_of_exact (fun g l => M.lifts.exact (reg.3 g l)) g l z) (by omega) (by omega) v (m.1 · trivial) ((mat ..).trans m.2)
  exact ⟨y, fun i _ => u i, (mat ..).symm.trans w⟩

variable (R r b) in
abbrev Cell := Built fun X : (space r).Mod R => ∃ F : Free b, (F.reg R r).M.obj = X

variable [NeZero r] {s : Scale r} {A E Q : (space r).Mod R}

theorem perp_cell (h : Cell R r b A) : ∀ Y : (space r).Mod R, (∀ a, ∀ j ≤ 0, Y.obj.hl a j = 0) → Perp A Y := by
  induction h with
  | of h => obtain ⟨F, rfl⟩ := h; exact fun Y k => perp_free (k _ 0 le_rfl)
  | zero h => exact fun _ _ => .zero_left h
  | ext t _ _ p q => exact fun Y k => t.perp_left (p Y k) (q Y k)
  | shift _ p => exact fun Y k => (Perp.shift_iff 1).2 (p _ fun a j _ => (cohomologyLength_shift_obj ..).trans (k _ _ (by omega)))
  | retract e _ p => exact fun Y k => (p Y k).retract_left e

theorem conn_cell (h : Cell R r b A) : Conn b A := by
  induction h with
  | of h => obtain ⟨F, rfl⟩ := h; exact fun a _ j l => (F.reg R r).regular.cohomologyLength_eq_zero l (by omega)
  | zero h => exact fun a _ j _ => (congrArg (hrank · a j) (((isFin _).ι.map_isZero h).eq_zero_of_src (𝟙 _))).trans (hrank_zero ..)
  | ext t _ _ p q => exact fun a l j k => nonpos_iff_eq_zero.1 ((cohomologyLength_le_add (t.map (isFin _).ι) a j).trans (add_nonpos (p a l j k).le (q a l j k).le))
  | shift _ p => exact fun a l j _ => (cohomologyLength_shift_obj ..).trans (p a l _ (by omega))
  | retract e _ p =>
    exact fun a l j k => nonpos_iff_eq_zero.1 ((congrArg (hrank ·.hom a j) e.retract).ge.trans ((hrank_comp_le_left ..).trans ((hrank_le_tgt ..).trans (p a l j k).le)))

def Tower {F F' : Free b} (m : F.reg R r ⟶ F'.reg R r) (α : (F.reg R r).M.obj ⟶ E) (β : E ⟶ (F'.reg R r).M.obj) : Prop := α ≫ β = der m ∧ ∃ (A : _) (k : A ⟶ _), IsTri k α ∧ Cell R r b A

theorem Conn.exists_lift (h : Conn (a - r) Q) (F : Free b) (l : a + F.a ≤ 0) (g : (F.reg R r).M.obj ⟶ Q) :
    ∃ (F' : Free b) (f : F.reg R r ⟶ F'.reg R r) (Z : _) (k : Z ⟶ _) (p : _), a + F'.a = 0 ∧ IsTri k p ∧ Conn a Z ∧ der f ≫ p = g := by
  obtain ⟨n, Z, k, p, t, c, lift⟩ := h.exists_cover (a := -a) (by ring)
  obtain ⟨u, e⟩ := lift (ι := Fin F.n) (c := F.a) (by omega) g
  obtain ⟨f, rfl⟩ := full u
  rw [sub_add_cancel] at c
  have o : 0 ≤ b + -a := by have := F.le; omega
  exact ⟨⟨n, -a, o⟩, f, Z, k, p, add_neg_cancel a, t, c, e⟩

variable {tw : ℕ → ℤ} (K : Cx (toric R r) tw)

def Kills (q : ℕ) {F : Free b} (y : K.V (q + 1) → (F.reg R r).W) (g : (F.reg R r).M.obj ⟶ Q) : Prop :=
  ∃ (F' F'' : Free b) (f : F.reg R r ⟶ F'.reg R r) (m : F''.reg R r ⟶ _) (p : _), der m ≫ p = 0 ∧ der f ≫ p = g ∧
    ∃ z ∈ rows _ ((F''.reg R r).x.deg (tw (q + 1))), ∃ z' ∈ rows _ ((F'.reg R r).x.deg (tw (q + 2))), mapRows f y - mapRows m z = (F'.reg R r).x.mat (K.d (q + 1)) z'

variable (b s) in
def Cycles (q : ℕ) : Prop := ∀ (F F' : Free b) (m : F.reg R r ⟶ F'.reg R r), ∀ y ∈ rows _ ((F.reg R r).x.deg (tw (q + 1))), mapRows m ((F.reg R r).x.mat (K.d q) y) = 0 →
  ∃ (E : _) (α : _ ⟶ E) (β : _), Tower m α β ∧ ∀ᶠ a in atBot, ∀ Q (g : E ⟶ Q), Conn a Q →
    (∀ {X} (k : X ⟶ E), k ≫ β = 0 → (ranks R s).r ((k ≫ g)⟦-(q : ℤ)⟧') ≤ 0) → Kills K q y (α ≫ g)

theorem eventually_sub {p : ℤ → Prop} (h : ∀ᶠ a in atBot, p (a - r)) : ∀ᶠ a in atBot, p a :=
  ((tendsto_atBot_add_const_right _ (r : ℤ) tendsto_id).eventually h).mono (by simp)

variable {K} {c : ℕ} (splits : Core.Local c K)
include splits

theorem Cycles.next {q} (h : Cycles b s K q) {F F' : Free b} (m : F.reg R r ⟶ F'.reg R r) {y y'} (p : y ∈ rows _ ((F.reg R r).x.deg (tw (q + 1))))
    (p' : y' ∈ rows _ ((F'.reg R r).x.deg (tw (q + 2)))) (e : mapRows m y = (F'.reg R r).x.mat (K.d (q + 1)) y') :
    ∃ (E C : _) (α : _ ⟶ E) (β : _) (π : _ ⟶ C), Tower m α β ∧ IsTri β π ∧ ∀ᶠ a in atBot, ∀ Q (g : C ⟶ Q), Conn a Q →
      (ranks R s).r (g⟦-1 + -(q : ℤ)⟧') ≤ 0 → Kills K (q + 1) y' (π ≫ g) := by
  obtain ⟨E, α, β, tower, h⟩ := h F F' m y p (by rw [Reg.up_mat, e, ← Probe.mat_mul, K.d_d]; simp)
  obtain ⟨C, π, t⟩ := IsTri.cone β
  refine ⟨E, C, α, β, π, tower, t, eventually_sub (r := r) ?_⟩
  filter_upwards [h, eventually_le_atBot (-F'.a), eventually_exact (b := b) (splits (q + 1))] with a h l exact Q g conn z
  obtain ⟨G, f, Z, k, p, o, t', conn, w⟩ := conn.exists_lift F' (by omega) (π ≫ g)
  obtain ⟨g', comm, le⟩ := exists_ladder (ranks R s) t t' w.symm
  obtain ⟨G', G'', f', m'', p₁, zero, w', u, -, v, mv, eq⟩ := h Z g' conn fun k e => (le _ k e).trans z
  obtain ⟨(m' : G'.reg R r ⟶ G.reg R r), em : der m' = _⟩ := full (p₁ ≫ k)
  have x : f' ≫ m' = m ≫ f := faithful (show der (f' ≫ m') = der (m ≫ f) by simp only [der_comp, em, reassoc_of% w', ← comm, reassoc_of% tower.1])
  have x' : m'' ≫ m' = 0 := faithful (show der (m'' ≫ m') = der 0 by simp only [der_comp, em, reassoc_of% zero, map_zero, zero_comp])
  obtain ⟨v', mv', ev⟩ := exact G o.ge (mapRows f y' - mapRows m' v) ⟨sub_mem (on_mem f p') (on_mem m' mv), (map_sub ..).trans <| by
    rw [← Reg.up_mat, ← Reg.up_mat, ← e, ← eq, map_sub, on_on, on_on, on_on, x, x', on_zero]; simp⟩
  exact ⟨G, G', f, m', p, by rw [em, Category.assoc, t'.zero, comp_zero], w, v, mv, v', mv', ev.symm⟩

variable {W : Idx} {d : Matrix (K.V 0) W (Toric R r)} (first : (toric R r).Splits c (tw 1) (tw 0) t (K.d 0) d) (start : s.b₀ = 0)
  (reads : Reads b (ranks R s) d (tw 0)) (low : ∀ p, tw (p + 1) ≤ b)
include first start reads low

theorem cycles (q) : Cycles b s K q := by
  induction q with
  | zero =>
    intro F F' m y p z
    refine ⟨_, 𝟙 _, der m, ⟨by simp, _, _, .zero_id (isZero_zero _) _, .zero (isZero_zero _)⟩, eventually_sub (r := r) ?_⟩
    filter_upwards [eventually_le_atBot (-F.a - r), eventually_le_atBot (-r : ℤ), eventually_exact (b := b) (splits 0),
      (tendsto_atBot_add_const_right _ (r : ℤ) tendsto_id).eventually (eventually_exact (b := b) first)] with a l l' exact onto Q g conn h
    obtain ⟨G, f, Z, k, π, o, t, conn, w⟩ := conn.exists_lift F (by omega) g
    obtain ⟨G', -, Z', k', π', o', t', conn, -⟩ := Conn.exists_lift (a := a + r) (Q := Z) (by simpa) F (by omega) 0
    obtain ⟨(m' : G'.reg R r ⟶ G.reg R r), em : der m' = _⟩ := full (π' ≫ k)
    obtain ⟨v, mv, ev⟩ := reads m f m' (p := π) ⟨by rw [em, Category.assoc, t.zero, comp_zero], by
      rw [em, (ranks R s).onto_comp ((ranks R s).onto' t' (dim_low start fun n _ j _ => (cohomologyLength_shift_obj ..).trans (conn n (by omega) _ (by omega)))), (ranks R s).exact t]⟩
      (fun k e => le_antisymm (w ▸ (rank_iso _ (shiftFunctorZero _ ℤ) _).ge.trans (h k e)) ((ranks R s).nonneg _)) _
      ⟨Probe.mat_mem _ (K.maps 0) p, (Probe.mat_mul ..).symm.trans (by simp [first.zero])⟩ z
    obtain ⟨u, mu, rfl⟩ := onto G' o'.ge v mv
    obtain ⟨u', mu', eu⟩ := exact G o.ge (mapRows f y - mapRows m' u) ⟨sub_mem (on_mem f p) (on_mem m' mu), (map_sub ..).trans (by rw [← Reg.up_mat, ← Reg.up_mat, ev, sub_self])⟩
    exact ⟨G, G', f, m', π, by rw [em, Category.assoc, t.zero, comp_zero], by rw [w, Category.id_comp], u, mu, u', mu', eu.symm⟩
  | succ q ih =>
    intro F F' m y p z
    obtain ⟨G, m', zero, y', p', e⟩ := exists_free m (low q) (Probe.mat_mem _ (K.maps (q + 1)) p) z
    obtain ⟨E, C, α, β, π, ⟨w, A, k, t', cell⟩, t, h⟩ := ih.next splits m' p' p e
    obtain ⟨β', w'⟩ := t.desc (der m) (t'.cancel_right ((Perp.shift_iff 1).2 (perp_cell cell _ fun a j _ => (cohomologyLength_shift_obj ..).trans (cohomologyLength_of_obj_eq_zero _ _ (.inl (by omega)))))
      (by rw [reassoc_of% w, ← der_comp, zero, map_zero, comp_zero]))
    refine ⟨C, π, β', ⟨w', E, β, t, .ext t'.isExt.rot (.of ⟨G, rfl⟩) cell.shift⟩, h.mono fun a h Q g conn z => h Q g conn ?_⟩
    obtain ⟨X, k, t⟩ := IsTri.cocone β'
    have := s.le; have := Real.pi_gt_three
    have := z k t.zero
    rwa [show -((q + 1 : ℕ) : ℤ) = -1 + -q by omega, Functor.map_comp, (ranks R s).onto_comp ((ranks R s).onto (t.shift _)
      (centred.above (above_of_hl_eq_zero (j := 1) fun n _ i _ => (cohomologyLength_shift_obj ..).trans (cohomologyLength_of_obj_eq_zero _ _ (.inl (by omega))))))] at this

theorem pure {q : ℕ} {t'} {d' : Matrix ι κ (Toric R r)} (reads' : Reads b ((ranks R s).comap (Twist R r e)) d' t') (l : b ≤ e)
    (cut : ∀ a (E : (space r).Mod R), a + r < e → ∃ (Q : _) (g : E ⟶ Q), Conn a Q ∧ (ranks R s).r (g⟦-1 + -(q : ℤ)⟧') = 0 ∧
      ((ranks R s).comap (Twist R r e)).r g = ((ranks R s).comap (Twist R r e)).dim E)
    {u : Matrix (K.V (q + 2)) ι _} (maps : (toric R r).Maps (tw (q + 2)) t' u) (left : K.d (q + 2) * u = 0) (right : u * d' = 0) (m : M ⟶ N) {y y'}
    (p : y ∈ rows _ (M.x.deg (tw (q + 1)))) (p' : y' ∈ rows _ (N.x.deg (tw (q + 2)))) (eq : mapRows m y = N.x.mat (K.d (q + 1)) y') :
    ∃ w ∈ M.x.ker d' t', mapRows m w = N.x.mat u y' := by
  have mem {M : IdentityRegularModule R r b} {y} (p : y ∈ rows _ (M.x.deg (tw (q + 2)))) : M.x.mat u y ∈ M.x.ker d' t' :=
    ⟨Probe.mat_mem _ maps p, (Probe.mat_mul ..).symm.trans (by simp [right])⟩
  obtain ⟨F', i, -, x', px', rfl⟩ := exists_free (0 : N ⟶ N) (low _) p' (on_zero _)
  obtain ⟨F, j, zero, x, px, ex⟩ := exists_free (biprod.desc i m) (low q) (sub_mem (on_mem biprod.inl (Probe.mat_mem _ (K.maps (q + 1)) px')) (on_mem biprod.inr p))
    (by rw [map_sub, on_on, on_on, biprod.inl_desc, biprod.inr_desc, eq, Reg.up_mat, sub_self])
  suffices ∃ w ∈ (F.reg R r).x.ker d' t', mapRows (j ≫ biprod.fst) w = (F'.reg R r).x.mat u x' by
    obtain ⟨w, h, k⟩ := this
    refine ⟨_, Reg.up_ker (-(j ≫ biprod.snd)) _ h, ?_⟩
    rw [← Reg.up_mat, ← k, on_on, on_on]; congr 2
    simpa [neg_eq_iff_add_eq_zero, add_comm, biprod.desc_eq] using zero
  obtain ⟨E, C, α, β, π, ⟨w, A, k, t', cell⟩, t, h⟩ := (cycles splits first start reads low q).next splits (j ≫ biprod.fst) px px'
    (by rw [← on_on, ex, map_sub, on_on, on_on, biprod.inl_fst, biprod.inr_fst, on_id, on_zero, sub_zero])
  obtain ⟨a, h, o⟩ := (h.and (eventually_lt_atBot (e - r))).exists
  obtain ⟨Q, g, conn, z, inj⟩ := cut a C (by omega)
  obtain ⟨G, G', f, m', ρ, z, comm, v, mv, v', -, ev⟩ := h Q g conn z.le
  set T := (ranks R s).comap (Twist R r e)
  have := reads' (biprod.desc f m') biprod.fst (j ≫ biprod.fst) (p := π ≫ g) ⟨by rw [← w, Category.assoc, t.zero_assoc]; simp, by
    rw [T.comp_inj _ inj, ← w, T.onto_comp (T.onto' t' ((FormsAsCovers.Hall.Angles.RankFn.comap_dim ..).trans
      (dim_low start fun n _ j _ => (cohomologyLength_twist₂ ..).trans ((cohomologyLength_shift_obj ..).trans (conn_cell cell _ (by omega) _ (by omega)))))), T.exact t]⟩
    (fun k e => by
      have : der (biprod.desc f m') ≫ ρ = der biprod.fst ≫ π ≫ g := by
        simp only [biprod.desc_eq, map_add, der_comp, Preadditive.add_comp, Category.assoc]
        rw [comm, z, comp_zero, add_zero]
      rw [← this, reassoc_of% e, zero_comp, T.zero])
    _ (sub_mem (Reg.up_ker biprod.inl _ (mem px')) (Reg.up_ker biprod.inr _ (mem mv)))
    (by rw [map_sub, on_on, on_on, biprod.inl_desc, biprod.inr_desc, Reg.up_mat, Reg.up_mat, ← map_sub, ev, ← Probe.mat_mul, left]; simp)
  rwa [map_sub, on_on, on_on, biprod.inl_fst, biprod.inr_fst, on_id, on_zero, sub_zero] at this

end Arakelov.Theta.Exist
