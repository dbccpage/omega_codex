import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Wild.JointIndependence.CodimensionBound
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Words.Main

noncomputable section

namespace FormsAsCovers.Summit.Far.Words

open FormsAsCovers.Bound.Flat Orders Filter Topology

variable {G A B α : Type} {V : Values} {L : Layout G A B} {S T : Set G} {l k : List ℕ} {m n : ℕ} {η r : ℝ}

section
variable {t t' : System G → ℝ} {X : Ops G V} (R : Rule A B)

variable (L t) in
def Layout.IsType : Prop := ∃ X : Σ V, Ops G V, L.Valid X.2 ∧ X.2.type = t

open Classical in
variable (L l t) in
def Rule.step : System G → ℝ := if h : L.IsType t then R.type L l h.choose.2 else 0

theorem Layout.Valid.isType (v : L.Valid X) : L.IsType X.type := ⟨⟨_, X⟩, v, rfl⟩

theorem Rule.step_type (v : L.Valid X) : R.step L l X.type = R.type L l X := by
  rw [step, dite_eq_left v.isType, R.type_congr v.isType.choose_spec.1 v one_pos (by rw [v.isType.choose_spec.2, one_smul]), one_smul]

theorem Ops.type_split {X Y Z : Ops G V} {i j p q} (a : X.IsHom Z .univ i) (b : Y.IsHom Z .univ j) (c : Z.IsHom X .univ p) (d : Z.IsHom Y .univ q)
    (x : p ∘ₗ i = 1) (y : q ∘ₗ j = 1) (e : Function.Exact j p) : Z.type = X.type + Y.type := funext fun s => by
  have u := Mod.dim_map p (Z.solved s); have v := Mod.dim_map j (Y.solved s)
  rw [(c.solved_le s).antisymm fun v h => ⟨_, a.solved_le s ⟨v, h, rfl⟩, congr($x v)⟩, e.linearMap_ker_eq, show Z.solved s ⊓ j.range = (Y.solved s).map j from
    le_antisymm (by rintro _ ⟨h, v, rfl⟩; exact ⟨v, d.solved_le s ⟨_, h, congr($y v)⟩, rfl⟩) (le_inf (b.solved_le s) LinearMap.map_le_range)] at u
  rw [LinearMap.ker_eq_bot_of_inverse y, inf_bot_eq, Mod.dim_bot] at v
  simp only [Pi.add_apply, type]; linarith

namespace Layout.IsType
variable (h : L.IsType t)
include h

theorem step (l) : L.IsType (R.step L l t) := let ⟨_, v, e⟩ := h; let ⟨_, _, w, k⟩ := R.exists_word v l; e ▸ R.step_type v ▸ k ▸ w.isType

theorem smul (p : 0 ≤ r) : L.IsType (r • t) := let ⟨X, v, e⟩ := h; let ⟨_, _, k⟩ := X.2.exists_scale p; e ▸ k.type ▸ (v.like k).isType

theorem mask (S) : L.IsType (t <| ·.subst (keep S)) := let ⟨X, v, e⟩ := h; ⟨⟨_, X.2.mask S⟩, v.mask S, e ▸ funext X.2.type_mask⟩

theorem step_nil : R.step L [] t = t := by obtain ⟨_, v, rfl⟩ := h; exact R.step_type v

theorem step_append : R.step L (l ++ k) t = R.step L k (R.step L l t) := by
  obtain ⟨_, v, rfl⟩ := h; obtain ⟨_, _, w, e⟩ := R.exists_word v l
  rw [R.step_type v, R.step_type v, ← e, R.step_type w, R.type_append v w e]

theorem step_smul (p : 0 < r) : R.step L l (r • t) = r • R.step L l t := by
  obtain ⟨X, v, rfl⟩ := h; obtain ⟨_, _, k⟩ := X.2.exists_scale p.le
  rw [← k.type, R.step_type (v.like k), R.step_type v, R.type_congr (v.like k) v p k.type]

theorem step_mask (sub : L.arrows l ⊆ S) (p) : R.step L l (t <| ·.subst (keep S)) p = R.step L l t (p.subst (keep S)) := by
  obtain ⟨X, v, rfl⟩ := h
  rw [← funext X.2.type_mask, R.step_type (v.mask S), R.step_type v, R.type_mask v sub]

theorem onto (k : L.IsType t') (sub : L.arrows l ⊆ S) (o : Onto S η t t') : Onto S (R.C ^ l.length * η) (R.step L l t) (R.step L l t') := by
  obtain ⟨⟨_, v, rfl⟩, _, w, rfl⟩ := And.intro h k
  simpa only [R.step_type v, R.step_type w, one_smul] using R.onto v w sub one_pos (by rwa [one_smul])

theorem step_add (k : L.IsType t') : R.step L l (t + t') = R.step L l t + R.step L l t' := by
  obtain ⟨⟨⟨_, P⟩, v, rfl⟩, ⟨_, Q⟩, w, rfl⟩ := And.intro h k
  obtain ⟨U, X, Y, -, x, y, -⟩ := P.exists_hom Q (η := P.space.len) fun p => le_add_of_nonneg_of_le (Q.space.dim_nonneg _) (P.space.dim_le _)
  replace v := v.like x; replace w := w.like y
  let W (i : Option Bool) := i.elim (X.prod Y) (cond · X Y)
  have u : ∀ i, L.Valid (W i) | none => v.prod w | some true => v | some false => w
  obtain ⟨s, runs⟩ := R.exists_runs l W u
  have a : (W true).IsHom (W none) .univ (.inl U.R X.M Y.M) := fun g _ _ => Prod.ext rfl (Y.op g).map_zero.symm
  have b : (W false).IsHom (W none) .univ (.inr U.R X.M Y.M) := fun g _ _ => Prod.ext (X.op g).map_zero.symm rfl
  have c : (W none).IsHom (W true) .univ (.fst U.R X.M Y.M) := fun _ _ _ => rfl
  have d : (W none).IsHom (W false) .univ (.snd U.R X.M Y.M) := fun _ _ _ => rfl
  have e := Function.Exact.inr_fst (R := U.R) (M := X.M) (N := Y.M)
  dsimp only
  rw [← x.type.trans (one_smul ..), ← y.type.trans (one_smul ..), ← Ops.type_split (X := X) (Y := Y) a b c d rfl rfl e, R.step_type (u _), R.step_type v, R.step_type w]
  exact (runs.type_eq (u _)).trans <| (Ops.type_split (runs.isHom (u _) (u _) a) (runs.isHom (u _) (u _) b) (runs.isHom (u _) (u _) c) (runs.isHom (u _) (u _) d)
    ((s.map_comp a.mono c.mono).symm.trans (s.map_id _)) ((s.map_comp b.mono d.mono).symm.trans (s.map_id _)) (s.exact b.mono c.mono e Prod.fst_surjective)).trans
      (congrArg₂ _ (runs.type_eq (u true)) (runs.type_eq (u false))).symm

end Layout.IsType

variable (L T m) in
def Rule.Agrees (R' : Rule A B) : Prop := ∀ ⦃V⦄ ⦃X : Ops G V⦄, L.Valid X → ∀ p : System G,
  R.type L [m] X (p.subst (keep T)) + R'.type L [m] X (p.subst (keep (T ∩ L.passive m))) = R'.type L [m] X (p.subst (keep T)) + R.type L [m] X (p.subst (keep (T ∩ L.passive m)))

end

variable {𝓕 : Filter α} {t t' t'' : α → System G → ℝ} {R R' : α → Rule A B} {w : Finset ℕ → α → System G → ℝ} {c C : NNReal} {s : Finset ℕ} {f g f' : α → ℝ}

variable (𝓕 f g) in
def Alike : Prop := Tendsto (f - g) 𝓕 (𝓝 0)

theorem Alike.rfl : Alike 𝓕 f f := by rw [Alike, sub_self]; exact tendsto_const_nhds
theorem Alike.symm (a : Alike 𝓕 f g) : Alike 𝓕 g f := by simpa using! a.neg
theorem Alike.trans (a : Alike 𝓕 f g) (b : Alike 𝓕 g f') : Alike 𝓕 f f' := by simpa using! a.add b
theorem Alike.mul (a : Alike 𝓕 f g) (r) : Alike 𝓕 (r * f ·) (r * g ·) := by simpa [mul_sub] using! a.const_mul r

theorem alike_iff : Alike 𝓕 f g ↔ ∀ η > 0, ∀ᶠ i in 𝓕, f i - g i ≤ η ∧ g i - f i ≤ η := by
  simp [Alike, Metric.nhds_basis_closedBall.tendsto_right_iff, abs_sub_le_iff]

variable (𝓕 S t t') in
def Soon : Prop := ∀ η > 0, ∀ᶠ i in 𝓕, Onto S η (t i) (t' i)

theorem Soon.of_mul (r) (h : ∀ η > 0, ∀ᶠ i in 𝓕, Onto S (r * η) (t i) (t' i)) : Soon S 𝓕 t t' := fun _ p =>
  let ⟨η, p, l⟩ := exists_pos_mul_lt p r; (h η p).mono fun _ h => h.weaken l.le

theorem Soon.mono (h : Soon S 𝓕 t t') (l : T ⊆ S) : Soon T 𝓕 t t' := fun η p => (h η p).mono fun _ h => h.mono l

theorem Soon.trans (h : Soon S 𝓕 t t') (k : Soon S 𝓕 t' t'') : Soon S 𝓕 t t'' := .of_mul 2 fun η p => ((h η p).and (k η p)).mono fun _ h => two_mul η ▸ h.1.trans h.2

theorem Soon.smul (h : Soon S 𝓕 t t') (p : 0 ≤ r) : Soon S 𝓕 (r • t ·) (r • t' ·) := .of_mul r fun η q => (h η q).mono fun _ h => h.smul p

theorem Soon.step (h : Soon S 𝓕 t t') (a : ∀ i, L.IsType (t i)) (b : ∀ i, L.IsType (t' i)) (sub : L.arrows l ⊆ S) (le : ∀ᶠ i in 𝓕, (R i).C ≤ C) :
    Soon S 𝓕 (fun i => (R i).step L l (t i)) fun i => (R i).step L l (t' i) := .of_mul (C ^ l.length) fun η p =>
  ((h η p).and le).mono fun i h => ((a i).onto _ (b i) sub h.1).weaken (by grw [h.2])

def System.IsTerm (p : System G) : Prop := ∃ U, Made .univ U ∧ ∀ ⦃V⦄ (X : Ops G V), U X.tuple = X.solved p

theorem Soon.alike (h : Soon S 𝓕 t t') (a : ∀ i, L.IsType (t i)) (b : ∀ i, L.IsType (t' i)) (len : Alike 𝓕 (t · (.image 1)) (t' · (.image 1))) {p : System G}
    (term : p.IsTerm) : Alike 𝓕 (t' · (p.subst (keep S))) (t · (p.subst (keep S))) := alike_iff.2 fun _ pos => by
  obtain ⟨U, m, e⟩ := term
  obtain ⟨C, close⟩ := exists_close m
  obtain ⟨η, pos, lt⟩ := exists_pos_mul_lt pos C
  filter_upwards [h η pos, alike_iff.1 len η pos] with i h len
  obtain ⟨⟨⟨_, X⟩, -, x⟩, ⟨_, Y⟩, -, y⟩ := And.intro (a i) (b i)
  have := close (X := X.mask S) (Y := Y.mask S) (η := η) zero_le_one
  rw [← x, ← y] at h len ⊢
  rw [e, e, one_mul, one_smul] at this
  rw [← abs_sub_le_iff, ← Ops.type_mask, ← Ops.type_mask]
  exact (this ⟨fun p => by simpa only [System.subst_univ, Ops.type_mask, System.image_subst, map_one] using h p, by simpa [add_comm] using len.1⟩).trans lt.le

variable (L 𝓕 R w n c C) in
structure Peeling : Prop where
  pos : 0 < (c : ℝ)
  type (s i) : L.IsType (w s i)
  bound : ∀ᶠ i in 𝓕, (R i).C ≤ C
  len : ∀ s ⊆ Finset.range n, Alike 𝓕 (w s · (.image 1)) (w ∅ · (.image 1))
  onto : ∀ s ⊆ Finset.range n, ∀ m ∈ s, ∀ ⦃R' : α → Rule A B⦄, (∀ᶠ i in 𝓕, (R' i).C ≤ C) → ∀ l, (∀ j ∈ l, j < m) →
    Soon (L.passive m) 𝓕 (fun i => (c : ℝ) • (R' i).step L l (w (s.erase m) i)) fun i => (R i).step L [m] ((R' i).step L l (w s i))
  steady : ∀ u ⊆ Finset.range n, ∀ s ⊆ u, ∀ m ∈ s, ∀ ⦃t : α → _⦄, ∀ N > (0 : ℝ), (∀ᶠ i in 𝓕, Onto (L.arrows [m]) 0 (N • w u i) (t i)) →
    Soon (L.arrows [m]) 𝓕 (w s) t → (∀ i, L.IsType (t i)) → Alike 𝓕 (w s · (.image 1)) (t · (.image 1)) →
    ∀ η > 0, ∀ᶠ i in 𝓕, c * w ∅ i (.image 1) - (R i).step L [m] (t i) (.image 1) ≤ η

variable (L 𝓕 w s r t n) in
structure Peeled : Prop where
  pos : 0 < r
  type (i) : L.IsType (t i)
  onto : Soon (L.arrows s.toList) 𝓕 (r • w s ·) t
  len : Alike 𝓕 (t · (.image 1)) (r * w ∅ · (.image 1))
  cover : ∃ u ⊆ Finset.range n, s ⊆ u ∧ ∃ N > (0 : ℝ), ∀ᶠ i in 𝓕, Onto (L.arrows s.toList) 0 (N • w u i) (t i)

theorem Layout.arrows_mono (h : l ⊆ k) : L.arrows l ⊆ L.arrows k := fun _ => .imp fun _ => .imp_left (h ·)

theorem Layout.arrows_passive (h : m ∉ l) : L.arrows l ⊆ L.passive m := fun _ ⟨_, i, _, e⟩ => e ▸ L.arr_mem_passive_of_ne (ne_of_mem_of_not_mem i h)

theorem Layout.IsType.zero {t} (h : L.IsType t) : t (.image 0) = 0 := let ⟨X, _, e⟩ := h; by simp [← e, X.2.type_image]

namespace Peeling
variable (h : Peeling L n 𝓕 R w c C)
include h

theorem start (sub : s ⊆ .range n) : Peeled L n 1 𝓕 (w s) w s :=
  ⟨one_pos, h.type s, fun _ p => .of_forall fun _ => by simpa using Onto.refl.weaken p.le, by simpa using h.len s sub,
    s, sub, le_rfl, 1, one_pos, .of_forall fun _ => by simpa using Onto.refl⟩

theorem next (k : Peeled L n r 𝓕 t w s) (sub : s ⊆ .range n) (mem : m ∈ s) : Peeled L n (r * c) 𝓕 (fun i => (R i).step L [m] (t i)) w (s.erase m) := by
  have arr : L.arrows [m] ⊆ L.arrows s.toList := L.arrows_mono (by simpa)
  have a := ((h.onto s sub m mem h.bound [] nofun).smul k.pos.le).mono (L.arrows_passive (l := (s.erase m).toList) (by simp))
  have b := (k.onto.step (fun i => (h.type s i).smul k.pos.le) k.type arr h.bound).mono (L.arrows_mono (l := (s.erase m).toList) fun _ => by simp)
  simp only [(h.type _ _).step_nil, (h.type _ _).step_smul _ k.pos, smul_smul] at a b
  have pos := mul_pos k.pos h.pos; have inv := inv_pos.2 k.pos
  obtain ⟨u, top, le, N, N0, cover⟩ := k.cover
  refine ⟨pos, fun i => (k.type i).step .., a.trans b, alike_iff.2 fun η p => ?_, u, top, (s.erase_subset m).trans le, (C + 1) * N, by positivity,
    (cover.and h.bound).mono fun i ⟨o, l⟩ => ?_⟩; swap
  · obtain ⟨_, v, e⟩ := k.type i
    have := (R i).onto_multiple (S := L.arrows (s.erase m).toList) (l := [m]) (r := C + 1) v (fun _ i => List.forall_mem_singleton.2 (L.arrows_passive (by simp) i)) (by grw [l]; simp)
    rw [← Rule.step_type _ v, e] at this
    simpa only [mul_zero, add_zero, smul_smul] using ((o.mono (L.arrows_mono (l := (s.erase m).toList) fun _ => by simp)).smul (r := C + 1) (by positivity)).trans this
  have near := alike_iff.1 ((h.len _ ((s.erase_subset m).trans sub)).mul (r * c)) _ (half_pos p)
  filter_upwards [near, a.trans b _ (half_pos p), h.steady u top s le m mem (t := (r⁻¹ • t ·)) _ (mul_pos inv N0)
    (cover.mono fun _ o => by simpa only [mul_zero, smul_smul] using (o.mono arr).smul inv.le) (by simpa only [inv_smul_smul₀ k.pos.ne'] using (k.onto.mono arr).smul inv.le)
    (fun i => (k.type i).smul inv.le) ((h.len s sub).trans (by simpa [k.pos.ne'] using (k.len.mul r⁻¹).symm)) _ (mul_pos inv p)] with i near up down
  replace up := up.corank_le (zero_mem _)
  rw [((k.type i).step ..).zero, ((h.type _ i).smul pos.le).zero] at up
  rw [(k.type i).step_smul _ inv, le_inv_mul_iff₀ k.pos] at down
  exact ⟨by simp only [Pi.smul_apply, smul_eq_mul] at up; linarith [near.1], by simpa [mul_sub, k.pos.ne', mul_assoc] using down⟩

theorem word (k : Peeled L n r 𝓕 t w s) (sub : s ⊆ .range n) (no : l.Nodup) (mem : ∀ m ∈ l, m ∈ s) :
    Peeled L n (r * c ^ l.length) 𝓕 (fun i => (R i).step L l (t i)) w (s \ l.toFinset) := by
  induction l generalizing r t s with
  | nil => simpa [(k.type _).step_nil]
  | cons m l i =>
    convert i (h.next k sub (mem m (by simp))) ((s.erase_subset m).trans sub) no.of_cons (by grind) using 1
    exacts [by simp; ring, funext fun i => (k.type i).step_append (l := [m]) _, by ext; simp; tauto]

theorem same (h' : Peeling L n 𝓕 R' w c C) (agree : ∀ i m, (R i).Agrees L T m (R' i)) (arr : ∀ l, L.arrows l ⊆ T) {p : System G} (term : p.IsTerm) :
    Alike 𝓕 (fun i => (R i).step L (.range n) (w (.range n) i) (p.subst (keep T))) fun i => (R' i).step L (.range n) (w (.range n) i) (p.subst (keep T)) := by
  have y (s l i) := (h.type s i).step (R i) l
  suffices ∀ m k, m + k = n → Alike 𝓕 (fun i => (R' i).step L (.range' m k) ((R i).step L (.range m) (w (.range n) i)) (p.subst (keep T)))
    fun i => (R' i).step L (.range n) (w (.range n) i) (p.subst (keep T)) by simpa only [List.range'_zero, (y _ _ _).step_nil] using this n 0 rfl
  intro m
  induction m with | zero => rintro k rfl; simpa [(h.type _ _).step_nil, List.range_eq_range'] using Alike.rfl | succ m ih => ?_
  refine fun k e => .trans ?_ (ih (k + 1) (by omega))
  have later : L.arrows (.range' (m + 1) k) ⊆ T ∩ L.passive m := Set.subset_inter (arr _) (L.arrows_passive (by simp))
  have top := h.word (h.start le_rfl) le_rfl (List.nodup_range (n := m)) (by simp; omega)
  have sub := (Finset.range n).erase_subset m
  have low := (h'.word (h.word (h.start sub) sub (List.nodup_range (n := m)) (by simp; omega)) (Finset.sdiff_subset.trans sub) (List.nodup_range' (s := m + 1) (n := k))
    (by simp; omega)).len.mul c
  have key {Q} (q : Peeling L n 𝓕 Q w c C) := (((q.onto _ le_rfl m (by simp; omega) h.bound (.range m) (by simp)).mono Set.inter_subset_right).step
    (fun i => (y ..).smul c.2) (fun i => (y ..).step ..) later h'.bound).alike (fun i => ((y ..).smul c.2).step ..) (fun i => ((y ..).step ..).step ..) (by
      refine .trans ?_ (h'.word (q.next top Finset.sdiff_subset (m := m) (by simp; omega)) ((Finset.erase_subset ..).trans Finset.sdiff_subset)
        (List.nodup_range' (s := m + 1) (n := k)) (by simp; omega)).len.symm
      simp only [(y _ _ _).step_smul _ h.pos]
      exact Tendsto.congr (fun _ => by simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring) low) term
  refine ((key h).trans (key h').symm).congr fun i => ?_
  obtain ⟨⟨_, X⟩, v, x⟩ := y (.range n) (.range m) i
  have z (Q : Rule A B) := v.isType.step Q [m]
  have := congr((R' i).step L (.range' (m + 1) k) $(funext (agree i m v)) p)
  simp only [← Rule.step_type _ v, ← Pi.add_def, ((z _).mask _).step_add _ ((z _).mask _)] at this
  simp only [Pi.add_apply, (z _).step_mask _ (arr _), (z _).step_mask _ later] at this
  dsimp only at x
  simp only [Pi.sub_apply, List.range_succ, (h.type _ _).step_append, ← x]
  rw [show List.range' m (k + 1) = [m] ++ .range' (m + 1) k from rfl, v.isType.step_append]; linarith

end Peeling

variable {Λ : Type} {V : α → Values} {N : α → Type} [∀ i, AddCommGroup (N i)] [∀ i, Module (V i).R (N i)] {X : ∀ i, Cube Λ (N i) (V i) L}

theorem Cube.peeling (pos : 0 < (c : ℝ)) (fits : ∀ η > 0, ∀ᶠ i in 𝓕, (X i).Fits n η c C (R i)) (drops : ∀ η > 0, ∀ᶠ i in 𝓕, (X i).Drops (R i) n η c C) :
    Peeling L.levels n 𝓕 R (fun s i => ((X i).word s).type) c C where
  pos := pos
  type s i := ((X i).valid_word s).isType
  bound := (fits 1 one_pos).mono fun _ => Fits.bound
  len s sub := alike_iff.2 fun η p => (fits η p).mono fun i h => by
    let j := Pair.incl ((X i).pair.mono s.empty_subset)
    simp only [Ops.type_one]
    constructor <;> linarith! [h.near s.empty_subset sub, codim_eq j, Mod.dim_nonneg _ j.ker, show 0 ≤ codim j from sub_nonneg.2 (Mod.dim_le ..)]
  onto s sub m mem R' le l lt := .of_mul ((C + 1) ^ l.length) fun η p => ((drops η p).and le).mono fun i h => by
    obtain ⟨_, W, v, e⟩ := (R' i).exists_word ((X i).valid_word s) l
    simpa only [Rule.step_type _ ((X i).valid_word _), ← e, Rule.step_type _ v] using h.1 s sub m mem h.2 v lt e
  steady u top s sub m mem t N N0 cover o type len _ p := by
    obtain ⟨η, p, lt⟩ := exists_pos_mul_lt p (1 + C * (1 + N))
    filter_upwards [fits η p, o η p, alike_iff.1 len η p, cover] with i h o len cover
    obtain ⟨⟨_, Y⟩, v, e⟩ := type i
    simp only [← e, Rule.step_type _ v, Rule.type_single, Ops.type_one] at o len cover ⊢
    have same {s} (mem : m ∈ s) : ((X i).pair s).ops (fun a => (X i).ω (L.arr m a)) = ((X i).word s).comap (L.levels.arr m) := congrArg (Ops.mk _) (by simp [op, mem])
    have arr (a) : L.levels.arr (G := Sym G Λ) m a ∈ L.levels.arrows [m] := ⟨m, by simp, a, rfl⟩
    have a := (h.firm s (sub.trans top) m mem).2; have b := (h.firm u top m (sub mem)).1
    rw [same mem] at a; rw [same (sub mem)] at b
    linarith [b N0 ((cover.mono (Set.range_subset_iff.2 arr)).smul_comap _) ⟨o.comap _ arr, by simp only [Ops.type_one]; exact sub_le_iff_le_add'.1 len.1⟩]

end FormsAsCovers.Summit.Far.Words
