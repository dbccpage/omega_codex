import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Words.Spans

noncomputable section

namespace FormsAsCovers.Summit.Far.Words

open FormsAsCovers.Bound.Flat Function Orders

variable {G Λ A B I : Type} {V V' U : Values} {S T : Set G} {l : List ℕ} {η : ℝ} {L : Layout G A B} {X Z : Ops G V} {y : FreeRing G}

structure Summand (P Q : Mod ℤ V) (e : Module.End V.R Q.M) where
  i : P.M →ₗ[V.R] Q.M
  p : Q.M →ₗ[V.R] P.M
  one (x : P.M) : p (i x) = x
  eq (x : Q.M) : i (p x) = e x

namespace Summand

variable {P Q P' Q' : Mod ℤ V} {e : Module.End V.R Q.M} {e' : Module.End V.R Q'.M}

theorem inj (s : Summand P Q e) : Injective s.i := LeftInverse.injective s.one

theorem exists_map (s : Summand P Q e) (t : Summand P' Q' e') (f : Q.M →ₗ[V.R] Q'.M) (h : ∀ x, f (e x) = e' (f x)) :
    ∃ g : P.M →ₗ[V.R] P'.M, (∀ x, t.i (g x) = f (s.i x)) ∧ P.dim g.ker ≤ Q.dim f.ker ∧ codim g ≤ codim f := by
  have app (x) : t.i ((t.p ∘ₗ f ∘ₗ s.i) x) = f (s.i x) := by simp [t.eq, ← h, ← s.eq, s.one]
  refine ⟨_, app, (le_dim_map s.i _).trans ?_, (codim_comp s.p _).1.trans ?_⟩
  · rw [LinearMap.ker_eq_bot.2 s.inj, Mod.dim_bot, add_zero]
    exact Q.dim_mono (Submodule.map_le_iff_le_comap.2 fun x m => (app x).symm.trans ((congrArg t.i m).trans t.i.map_zero))
  · rw [show (t.p ∘ₗ f ∘ₗ s.i) ∘ₗ s.p = t.p ∘ₗ f from LinearMap.ext fun x => by simp [s.eq, h, ← t.eq, t.one]]
    simpa [codim_onto _ (RightInverse.surjective t.one)] using (codim_comp f t.p).2

def embed {W : I → Mod ℤ V} (F : Embed U W) (a b : I) {e} (s : Summand (W a) (W b) e) : Summand (F.obj a) (F.obj b) (F.map b b e) :=
  ⟨F.map a b s.i, F.map b a s.p, fun x => by rw [← LinearMap.comp_apply, ← F.map_comp, show s.p ∘ₗ s.i = 1 from LinearMap.ext s.one, F.map_id]; rfl,
    fun x => by rw [← LinearMap.comp_apply, ← F.map_comp, show s.i ∘ₗ s.p = e from LinearMap.ext s.eq]⟩

end Summand

variable (S X Z) in
structure Level (e : G) extends Summand X.space Z.space (Z.op e) where
  hom : X.IsHom (Z.mask S) .univ i
  comm : ∀ g ∈ S, Commute (Z.op e) (Z.op g)

theorem exists_level {e} (idem : Z.op e * Z.op e = Z.op e) (comm : ∀ g ∈ S, Commute (Z.op e) (Z.op g)) : ∃ X, Nonempty (Level S X Z e) := by
  have h : (Z.mask S).Stable (Z.op e).range := Submodule.map_top (Z.op e) ▸ (Ops.Stable.top (X := Z.mask S)).map (Ops.isHom_iff.2 fun g _ => by
    by_cases m : g ∈ S <;> simp [m, comm])
  exact ⟨h.sub, ⟨⟨Submodule.subtype _, (Z.op e).rangeRestrict, by rintro ⟨_, x, rfl⟩; exact Subtype.ext congr($idem x), fun _ => rfl⟩, h.subtype, comm⟩⟩

namespace Level

variable {e g h : G} (s : Level S X Z e)
include s

theorem app (m : g ∈ S) (x) : s.i (X.op g x) = Z.op g (s.i x) := by simpa [m] using s.hom g trivial x

theorem proj : (Z.mask S).IsHom X .univ s.p := fun g i x => s.inj <| by
  rw [s.eq, s.hom g i, s.eq]
  by_cases m : g ∈ S
  exacts [by simpa [m] using congr($((s.comm g m).eq) x), by simp [m]]

theorem commute (c : Commute (Z.op g) (Z.op h)) : Commute (X.op g) (X.op h) := LinearMap.ext fun x => s.inj <| by
  simp only [Module.End.mul_apply, s.hom _ trivial]
  by_cases a : g ∈ S <;> by_cases b : h ∈ S <;> simp [a, b]
  exact LinearMap.congr_fun c _

theorem valid (v : L.Valid Z) : L.Valid X := fun m g n a => s.commute (v m g n a)

theorem type (p) : X.type p = Z.type ((p.subst (keep S)).map (.of e)) := by
  have eq : (X.solved p).map s.i = ((Z.mask S).solved p).map (Z.op e) := le_antisymm
    (by rintro _ ⟨x, m, rfl⟩; exact ⟨_, s.hom.solved_le p ⟨x, m, rfl⟩, by rw [← s.eq, s.one]⟩)
    (by rintro _ ⟨x, m, rfl⟩; exact ⟨_, s.proj.solved_le p ⟨x, m, rfl⟩, s.eq x⟩)
  rw [Ops.type, Ops.type, Ops.solved_map, Ops.act_of, show Z.solved (p.subst (keep S)) = (Z.mask S).solved p by simp only [Ops.solved, Ops.row, Z.act_mask], ← eq]
  simp [Mod.dim_map, LinearMap.ker_eq_bot.2 s.inj]

set_option maxHeartbeats 500000 in
theorem type_word (R : Rule A B) (v : L.Valid Z) (sub : L.arrows l ⊆ S) (tag : ∀ m ∈ l, L.tag m e = 1) (p) :
    R.type L l X p = R.type L l Z ((p.subst (keep S)).map (.of e)) := by
  let W (b : Bool) := cond b X (Z.mask S)
  have w : ∀ b, L.Valid (W b) := Bool.forall_bool.2 ⟨v.mask S, s.valid v⟩
  obtain ⟨t, runs⟩ := R.exists_runs l W w
  have same : (L.arrows l).EqOn Z.op (W false).op := fun g m => (Set.indicator_of_mem (sub m) _).symm
  have op (g) : ((t.word false Z.op .of).mask S).op g = (t.word false (W false).op .of).op g := by
    change S.indicator (fun g => t.map false false (Z.op g) * (t.obj false).act (.of g)) g = t.map false false (S.indicator Z.op g) * (t.obj false).act (.of g)
    by_cases m : g ∈ S
    · rw [Set.indicator_of_mem m, Set.indicator_of_mem m]
    · rw [Set.indicator_of_notMem m, Set.indicator_of_notMem m]; exact ((congrArg (· * _) (t.map_zero false false)).trans (zero_mul _)).symm
  have a := runs.isHom (w true) (w false) s.hom
  have b := runs.isHom (w false) (w true) s.proj
  have eq : t.map true false s.i ∘ₗ t.map false true s.p = (t.word false Z.op .of).op e := (t.map_comp (i := false) (j := true) (k := false) s.proj.mono s.hom.mono).symm.trans <|
    (congrArg _ (LinearMap.ext s.eq)).trans (by simp [runs.one false tag])
  rw [show R.type L l X = _ from runs.type_eq (w true), show R.type L l Z = _ from (runs.word false v same).2.symm]
  refine type (S := S) (e := e) (X := t.word true (W true).op .of) (Z := t.word false Z.op .of)
    ⟨⟨t.map true false s.i, t.map false true s.p, fun x => ?_, LinearMap.congr_fun eq⟩, fun g i => by rw [op]; exact a g i, fun g m => ?_⟩ p
  · exact LinearMap.congr_fun (g := 1) ((t.map_comp (i := true) (j := false) (k := true) s.hom.mono s.proj.mono).symm.trans ((congrArg _ (LinearMap.ext s.one)).trans (t.map_id true))) x
  · rw [← eq, ← Set.indicator_of_mem m (t.word false Z.op .of).op]
    exact (congrArg _ (op g)).mpr (Ops.isHom_iff.1 (a.comp b) g trivial)

theorem rank_word (R : Rule A B) (v : L.Valid Z) (sub : L.arrows l ⊆ S) (tag : ∀ m ∈ l, L.tag m e = 1) (m : y ∈ polys S) :
    R.type L l X (.image y) = R.type L l Z (.image (.of e * y)) :=
  (s.type_word R v sub tag _).trans (congrArg _ (congrArg₂ System.mk (funext fun _ => congrArg _ (keep_eq m)) (Subsingleton.elim ..)))

end Level

def Layout.plain (L : Layout G A B) (k : ℕ) : Set G := {g | ∀ m ∈ List.range k, L.tag m g = 1}

theorem Layout.plain_anti : Antitone L.plain := fun _ _ l _ h m i => h m (List.range_subset.2 l i)

variable (L S T η Z) in
structure Base (Y : Ops G V) (top : G) (k : ℕ) : Type 1 where
  {Λ : Type}
  P : Ops Λ V
  X : Ops G V
  ι : P.M →ₗ[V.R] X.M
  (low up : G)
  b : Λ → G
  plain : insert low (insert up (.range b)) ⊆ L.plain k
  comm : ∀ g ∈ insert low (insert up (Set.range b)), ∀ h ∈ S, Commute (Y.op g) (Y.op h)
  idem : Y.op low * Y.op low = Y.op low
  lo : Summand P.space Z.space (Z.op low)
  hi : Level T X Z top
  hom (g x) : lo.i (P.op g x) = Z.op (b g) (lo.i x)
  eq (x) : Z.op up (lo.i x) = hi.i (ι x)
  ker : P.space.dim ι.ker ≤ η
  coker : codim ι ≤ η

def Rule.SettlesInEveryEmbedding (R : Rule A B) (L : Layout G A B) (l : List ℕ) (y : FreeRing G) (η c : ℝ) (P : Ops Λ V) (X : Ops G V) (ι : P.M →ₗ[V.R] X.M) : Prop :=
  ∃ (I : Type) (W : I → Mod ℤ V), ∀ ⦃U⦄ (F : Embed U (Sum.elim (cond · X.space P.space) W)),
    ∀ y' ∈ ({0, y} : Set _), R.SpanSandwich l η L y' c (F.ops (.inl false) P.op) (F.ops (.inl true) X.op) (F.map (.inl false) (.inl true) ι)

namespace Rule

variable {c : NNReal} (pos : 0 < (c : ℝ)) (N : NNReal) (k n : ℕ)

variable (L η c) in
structure Tower (R : Rule A B) (n : ℕ) (O : Set G) (X : Ops G V) : Type 1 where
  Y : ℕ → Ops G V
  top : G
  bound : R.C ≤ N
  peels : R.Peels L c N η n L.plain Y
  level : Level O X (Y 0) top
  arrows (l : List ℕ) : L.arrows l ⊆ O
  tag (m : ℕ) : L.tag m top = 1

include pos

set_option maxHeartbeats 800000 in
theorem exists_settled (s : Finset {U : Formula G // Made S U}) : ∃ E : NNReal, ∀ ⦃V L η O T y⦄ ⦃R : Rule A B⦄ ⦃X : Ops G V⦄ (t : R.Tower η L c N (k + n) O X)
    (b : Base S T η L (t.Y k) (t.Y 0) t.top k), Splits S T (.range' k n) L (t.Y 0) → S ∪ T ⊆ O → T ⊆ L.plain k → R.SettlesInEveryEmbedding L (.range' k n) y η (c ^ n) b.P b.X b.ι →
      ∃ (U : Values) (Y : Ops G U), Splits S T (.range' k n) L Y ∧ R.type L (.range k) X = (c : ℝ) ^ k • Y.type ∧
        ∀ y' ∈ ({0, y} : Set _), Adds (.range' k n) (E * η) R L y' (Y.mask T) (terms Y s) ∧
          ∀ W ∈ terms Y s, ∀ h : (Y.mask T).Stable W, |R.gauge L (.range' k n) 0 h.quot - c ^ n * h.quot.space.len| ≤ E * η := by
  obtain ⟨⟨E₁, first⟩, ⟨E₂, second⟩, E₃, whole⟩ := And.intro (exists_peels pos N k) (And.intro (exists_peels pos N n) (exists_peels pos N (k + n)))
  obtain ⟨E, adds⟩ := exists_adds (A := A) (B := B) (N ^ n) (c ^ n) s
  let r : NNReal := (c ^ k)⁻¹
  let D := 6 * (r * E₁) + 2 * E₂ + 2 * (r * E₃) + 1
  refine ⟨E * D, fun V L η O T y R X t b splits sub plain ⟨I, W, settles⟩ => ?_⟩
  have v := t.peels.valid
  have z := t.peels.nonneg
  have inv : r * (c : ℝ) ^ k = 1 := by simp [r, pos.ne']
  have r0 : 0 < (r : ℝ) := by simpa [r] using pow_pos pos k
  replace first := first 0 t.bound (by omega) t.peels
  replace whole := whole 0 t.bound (by omega) t.peels
  replace second := second k t.bound le_rfl t.peels
  rw [zero_add, ← List.range_eq_range'] at first whole
  obtain ⟨_, Z₀, obeys, e⟩ := R.exists_obeys (v 0) (.range k)
  obtain ⟨_, Z₁, scale⟩ := Z₀.exists_scale r0.le
  have onto : Onto (L.plain k) (r * (E₁ * η)) (t.Y k).type Z₁.type := by simpa only [smul_smul, inv, one_smul, scale.type, e] using first.onto.smul r0.le
  have len : (t.Y k).space.len ≤ Z₁.space.len + r * (E₁ * η) := by
    simpa [← e, scale.len, mul_add, ← mul_assoc (r : ℝ) (_ ^ k), inv] using mul_le_mul_of_nonneg_left first.len r0.le
  let M (i : Option (Bool ⊕ I)) := i.elim (t.Y k).space (Sum.elim (cond · b.X.space b.P.space) W)
  obtain ⟨U, F, F', φ, hom, ker⟩ := exists_embed M (fun _ : Unit => Z₁.space) (i := none) (k := ()) ((t.Y k).mask (L.plain k)).op (Z₁.mask (L.plain k)).op
    (η := (t.Y k).space.len - Z₁.space.len + r * (E₁ * η)) fun p => by
      refine ((t.Y k).type_mask p).trans_le (le_of_le_of_eq ?_ (congrArg (· + _) (Z₁.type_mask p).symm))
      linarith [onto p, Z₁.type_one, (t.Y k).type_one]
  let Z := F'.ops () Z₁.op
  have like : Z.Like r Z₀ := ⟨by rw [(F'.like () Z₁.op).type, one_smul, scale.type], fun y h => (F'.like () Z₁.op).zero y (scale.zero y h)⟩
  have small : (F.obj none).dim φ.ker ≤ 2 * (r * (E₁ * η)) ∧ codim φ ≤ r * (E₁ * η) := by
    have a : (F.obj none).len = 1 * (t.Y k).space.len := (F.like none (t.Y k).op).len
    constructor <;> linarith [codim_eq φ, (F'.like () Z₁.op).len]
  replace hom {g} (m : g ∈ L.plain k) (x) : φ (F.map none none ((t.Y k).op g) x) = Z.op g (φ x) :=
    (congrArg₂ (fun a b => φ (F.map none none a x) = F'.map () () b (φ x)) (Set.indicator_of_mem m (t.Y k).op) (Set.indicator_of_mem m Z₁.op)).mp (hom g trivial x)
  have comm {g h} (m : g ∈ L.plain k) (c : Commute ((t.Y 0).op g) ((t.Y 0).op h)) : Commute (Z.op g) (Z.op h) := sub_eq_zero.1 <| by
    simpa using like.zero (.of g * .of h - .of h * .of g) (by simp [(obeys.comm (fun j i => by simp [m j i]) c).eq])
  have idem {g} (m : g ∈ L.plain k) (c : (t.Y 0).op g * (t.Y 0).op g = (t.Y 0).op g) : Z.op g * Z.op g = Z.op g := sub_eq_zero.1 <| by
    simpa using like.zero (.of g * .of g - .of g) (obeys.zero (sub_mem (mul_mem (of_mem m) (of_mem m)) (of_mem m)) (by simp [c]))
  have top {k} : t.top ∈ L.plain k := fun m _ => t.tag m
  have base {g} (m : g ∈ insert b.low (insert b.up (Set.range b.b))) (h) (i : h ∈ S) := comm (b.plain m) (b.comm g m h i)
  obtain ⟨Y, ⟨hi⟩⟩ := exists_level (Z := Z) (S := O) (idem top (LinearMap.ext fun x => by simp [← t.level.eq, t.level.one])) fun g m => comm top (t.level.comm g m)
  obtain ⟨Q, ⟨lo⟩⟩ := exists_level (idem (b.plain (.inl rfl)) b.idem) (base (.inl rfl))
  have w := hi.valid (obeys.valid.like like)
  have eq : R.type L (.range k) X = (c : ℝ) ^ k • Y.type := funext fun p => by
    simp [t.level.type_word R (v 0) (t.arrows _) top, hi.type, like.type, e, ← mul_assoc, mul_comm _ (r : ℝ), inv]
  let F₀ : Embed U (Sum.elim (cond · b.X.space b.P.space) W) := ⟨(F.obj <| some ·), fun i j => F.map (some i) (some j), (F.map_id <| some ·),
    F.map_comp (i := some _) (j := some _) (k := some _), F.exact (i := some _) (j := some _) (k := some _), F.rank (i := some _) (j := some _), (F.like <| some ·),
    F.onto (i := some _) (j := some _)⟩
  let P := F₀.ops (.inl false) b.P.op
  let X' := F₀.ops (.inl true) b.X.op
  let ι : P.M →ₗ[U.R] X'.M := F₀.map (.inl false) (.inl true) b.ι
  let α : Summand P.space _ _ := b.lo.embed F (some (.inl false)) none
  let β : Summand X'.space _ _ := b.hi.embed F (some (.inl true)) none
  have square {i j j'} {p : (M i).M →ₗ[V.R] (M j).M} {q : (M j).M →ₗ[V.R] (M none).M} {p' : (M i).M →ₗ[V.R] (M j').M} {q' : (M j').M →ₗ[V.R] (M none).M}
      (h : ∀ x, q (p x) = q' (p' x)) (x) : F.map _ _ q (F.map _ _ p x) = F.map _ _ q' (F.map _ _ p' x) :=
    LinearMap.congr_fun ((F.map_comp p q).symm.trans ((congrArg _ (LinearMap.ext h)).trans (F.map_comp p' q'))) x
  obtain ⟨g, ig, -, g'⟩ := α.exists_map lo.toSummand φ (hom (b.plain (.inl rfl)))
  obtain ⟨f, jf, f', f''⟩ := β.exists_map hi.toSummand φ (hom top)
  have pass {W : Ops G U} {O e a} (s : Level O W Z e) (sub : S ⊆ O) (m : a ∈ insert b.low (insert b.up (Set.range b.b))) : Q.IsHom W S (s.p ∘ₗ Z.op a ∘ₗ lo.i) :=
    fun h i x => by simpa [← s.proj h trivial, sub i, lo.app i] using congr(s.p ($((base m h i).eq) (lo.i x)))
  let j := hi.p ∘ₗ Z.op b.up ∘ₗ lo.i
  have jg : j ∘ₗ g = f ∘ₗ ι := LinearMap.ext fun x => .trans (congrArg hi.p <| (congrArg (Z.op b.up) (ig x)).trans <| (hom (b.plain (by simp)) _).symm.trans <|
    (congrArg φ (square (i := some (.inl false)) (j := none) (j' := some (.inl true)) b.eq x)).trans (jf (ι x)).symm) (hi.one _)
  have x : X'.Like 1 b.X := F₀.like (.inl true) b.X.op
  have p : P.Like 1 b.P := F₀.like (.inl false) b.P.op
  have nonneg : 0 ≤ r * (E₁ * η) ∧ 0 ≤ E₂ * η ∧ 0 ≤ r * (E₃ * η) := by refine ⟨?_, ?_, ?_⟩ <;> positivity
  have total : D * η = 6 * (r * (E₁ * η)) + 2 * (E₂ * η) + 2 * (r * (E₃ * η)) + η := by simp only [D]; push_cast; ring
  have tracks : R.Tracks S T (.range' k n) (D * η) L P X' ι Y := by
    refine ⟨Q, g, j, f, jg, fun U m a x i => ?_, pass hi (fun _ m => sub (.inl m)) (by simp), fun a _ x => hi.inj ?_, ?_, ?_⟩
    · refine Set.mem_of_eq_of_mem (s := (U Q.tuple).carrier) ((lo.one _).symm.trans (congrArg lo.p ?_)) ((pass lo le_rfl (a := b.b a) (by simp)).term_le m i)
      exact (ig _).trans ((congrArg φ (square (i := some (.inl false)) (j := some (.inl false)) (j' := none) (b.hom a) x)).trans
        ((hom (b.plain (by simp)) _).trans (congrArg _ (ig x).symm)))
    · refine (jf _).trans ((congrArg φ (square (i := some (.inl true)) (j := some (.inl true)) (j' := none) (b.hi.hom a trivial) x)).trans ?_)
      by_cases m : a ∈ T
      · simp only [Set.indicator_of_mem m, hi.app (sub (.inr m)), jf]; exact hom (plain m) _
      · simp only [Set.indicator_of_notMem m, LinearMap.zero_apply, map_zero]; exact (congrArg φ (LinearMap.congr_fun (F.map none none).map_zero (β.i x))).trans φ.map_zero
    · have rk : X'.space.dim ι.range = b.X.space.dim b.ι.range := F₀.rank (i := .inl false) (j := .inl true) b.ι
      have same : codim ι = codim b.ι := by rw [codim, rk, x.len, one_mul, codim]
      have := (codim_comp g j).1.trans (jg ▸ (codim_comp ι f).2)
      refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith [small.1, small.2, nonneg.1, nonneg.2.1, nonneg.2.2, b.ker, b.coker, codim_eq j, codim_eq g, codim_eq f, codim_eq b.ι, x.len, p.len,
        P.space.dim_nonneg g.ker]
    obtain ⟨_, X₁, v₁, e₁⟩ := R.exists_word (t.level.valid (v 0)) (.range k)
    have sum := congrFun ((R.type_append (t.level.valid (v 0)) v₁ e₁ (.range' k n)).symm.trans (R.type_congr v₁ w (pow_pos pos k) (e₁.trans eq) _)) (.image 1)
    have a := (abs_le.1 (R.abs_le_of_near (k := []) (v _) (v k) (by positivity) second (by positivity) (mul_mem (of_mem top) (one_mem _)))).2
    have d := mul_le_mul_of_nonneg_left (abs_le.1 (R.abs_le_of_near (k := []) (v _) (v 0) (by positivity) whole (by positivity) (mul_mem (of_mem top) (one_mem _)))).1 r0.le
    rw [show List.range k ++ .range' k n = .range (k + n) by simp [List.range_add, List.range'_eq_map_range], t.level.rank_word R (v 0) (t.arrows _) top (one_mem _)] at sum
    rw [sum, Pi.smul_apply, smul_eq_mul, pow_add, mul_assoc (_ ^ k), ← mul_sub, ← mul_assoc _ (_ ^ k), inv] at d
    rw [R.type_congr ((b.hi.valid (v k)).like x) (b.hi.valid (v k)) one_pos x.type, one_smul, b.hi.rank_word R (v k) splits.arrows (fun m _ => t.tag m) (one_mem _),
      R.type_mask w splits.arrows, show (System.image 1).subst (keep T) = .image 1 from congrArg₂ System.mk (funext fun _ => map_one _) (Subsingleton.elim ..)]
    linarith [nonneg.1]
  refine ⟨U, Y, ⟨w, splits.arrows, splits.tag, fun g m h i => hi.commute (comm (plain i) (splits.comm g m h i).symm).symm⟩, eq, fun y m => ?_⟩
  have le : η ≤ D * η := by linarith [nonneg.1, nonneg.2.1, nonneg.2.2]
  have h := settles F₀ y m
  simpa only [NNReal.coe_mul, mul_assoc, NNReal.coe_pow] using adds (y := y) (by simpa using pow_le_pow_left₀ R.C.coe_nonneg (NNReal.coe_mono t.bound) n)
    ((b.hi.valid (v k)).like x) w tracks ⟨fun _ a => (h.near a).trans (add_le_add_right le _), fun _ _ a b l => (h.adds a b l).trans (add_le_add_right le _), fun _ a => (h.len a).trans le⟩

end Rule

end FormsAsCovers.Summit.Far.Words
