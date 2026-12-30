import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Wild.JointIndependence.RankCodes

noncomputable section

namespace FormsAsCovers.Summit.Far.Words

open FormsAsCovers.Bound.Flat Orders Filter Topology

variable {G A B α : Type} {L : Layout G A B} {R : α → Rule A B} {𝒰 : Ultrafilter α} {S T : Set G} {m : ℕ} {t t' : α → System G → ℝ} {ℓ ℓ' s : ℝ} {𝒳 : Ultrafilter (Tuple G)}

theorem Layout.IsType.step_nonneg {t l} (h : L.IsType t) (R : Rule A B) (p : 0 ≤ s) : R.step L l (s • t) = s • R.step L l t := by
  simpa [add_smul, (h.smul p).step_add R h] using h.step_smul (l := l) R (r := s + 1) (by positivity)

variable (L 𝒰 m t) in
def Regular (𝓖 : Set (α → System A → ℝ)) : Prop := letI u (i) (p : System A) := t i (p.subst (FreeRing.map (L.arr m)))
  ∃ P ∈ 𝓖, ∃ P' ∈ 𝓖, ∃ r > (0 : ℝ), ∃ N > (0 : ℝ), Soon .univ 𝒰 (r • P ·) u ∧ Alike 𝒰 (t · (.image 1)) (r * P · (.image 1)) ∧ ∀ᶠ i in 𝒰, Onto .univ 0 (N • P' i) (u i)

variable (R 𝒰) in
def Continues (P : Set (α → System A → ℝ)) : Prop := ∀ ⦃G⦄ ⦃L : Layout G A B⦄ ⦃m t t'⦄, (∀ i, L.IsType (t i)) → (∀ i, L.IsType (t' i)) → Regular L 𝒰 m t P → Regular L 𝒰 m t' P →
  (∀ p, Alike 𝒰 (t · p) (t' · p)) → ∀ y, Alike 𝒰 (fun i => (R i).step L [m] (t i) (.image y)) fun i => (R i).step L [m] (t' i) (.image y)

variable (S T 𝒳) in
def Indep : Prop := ∀ x ∈ polys S, ∀ y ∈ polys T, ∀ a b, share 𝒳 ((side ·.X a x) ⊓ (side ·.X b y)) = share 𝒳 (side ·.X a x) * share 𝒳 (side ·.X b y)

theorem Indep.symm (h : Indep S T 𝒳) : Indep T S 𝒳 := fun x p y q a b => by rw [inf_comm, h y q x p, mul_comm]

theorem share_ker (h : share 𝒳 ⊤ = 1) (y) : share 𝒳 (side ·.X false y) = 1 - rank 𝒳 y := by
  have := share_map 𝒳 ⊤ y
  rw [h, top_inf_eq, show Formula.map ⊤ y = (·.X.im y) from funext fun _ => Submodule.map_top _] at this
  unfold rank; linarith

variable {V V' : α → Values} {X : ∀ i, Ops G (V i)} {Z : ∀ i, Ops G (V' i)}

theorem Ops.term_mask {V} (X : Ops G V) {U} (m : Made T U) : @Eq (Submodule V.R X.M) (U (X.mask T).tuple) (U X.tuple) := le_antisymm (α := Submodule V.R X.M)
  (Ops.IsHom.term_le (X := X.mask T) (Y := X) (f := 1) (fun _ m _ => by simp [m]) m) (Ops.IsHom.term_le (X := X) (Y := X.mask T) (f := 1) (fun _ m _ => by simp [m]) m)

local notation "frac" => portion 𝒰 (X := (Ops.space <| X ·))

theorem share_eq_portion (U : Formula G) : share (along 𝒰 X) U = frac fun i => U (X i).tuple :=
  tendsto_nhds_unique ((tendsto_share (along 𝒰 X) U).comp tendsto_map) (tendsto_portion 𝒰 (X := (X · |>.space)) _)

theorem HasUnits.solved {ω : ∀ i, G → Module.End (V i).R (X i).M} (units : HasUnits fun i => ⟨(X i).space, ω i⟩) (len : Tendsto (X · |>.space.len) 𝒰 (𝓝 ℓ)) (pos : 0 < ℓ)
    {W : ∀ i, Submodule (V i).R (X i).M} (h : ∀ i, Ops.Stable ⟨(X i).space, ω i⟩ (W i))
    (free : ∀ y b, letI Z (i) : Submodule (V i).R (X i).M := cond b (FreeRing.lift (ω i) y).range (FreeRing.lift (ω i) y).ker; frac (fun i => W i ⊓ Z i) = frac W * frac Z) (p) :
    frac (fun i => Ops.solved ⟨(X i).space, ω i⟩ p ⊓ W i) = frac W * frac fun i => Ops.solved ⟨(X i).space, ω i⟩ p := (units.pieces (X := fun i => ⟨(X i).space, ω i⟩) len pos h free p).2.2

theorem HasUnits.term (units : HasUnits (X · |>.mask T)) (len : Tendsto (X · |>.space.len) 𝒰 (𝓝 ℓ)) (pos : 0 < ℓ) {W : ∀ i, Submodule (V i).R (X i).M}
    (h : ∀ i, ((X i).mask T).Stable (W i)) (free : ∀ y ∈ polys T, ∀ b, letI Z (i) := cond b ((X i).act y).range ((X i).act y).ker; frac (fun i => W i ⊓ Z i) = frac W * frac Z)
    {U} (m : Made T U) : frac (fun i => @Min.min (Submodule (V i).R (X i).M) _ (U (X i).tuple) (W i)) = frac W * frac fun i => U (X i).tuple := by
  obtain ⟨p, solves⟩ := Ops.exists_system m
  have e (i y) : FreeRing.lift (T.indicator (X i).op) y = (X i).act (keep T y) := (X i).act_mask y
  have same (i) : Ops.solved ⟨(X i).space, T.indicator (X i).op⟩ p = U (X i).tuple := Eq.trans (α := Submodule (V i).R (X i).M) (solves ((X i).mask T)).symm ((X i).term_mask m)
  simpa only [same] using HasUnits.solved (X := X) (ω := (T.indicator <| X · |>.op)) units len pos h (fun y b => by simpa only [e] using free _ (keep_mem y) b) p

theorem Indep.term (h : Indep S T (along 𝒰 X)) (comm : ∀ i, ∀ g ∈ S, ∀ f ∈ T, Commute ((X i).op g) ((X i).op f)) (units : HasUnits (X · |>.mask T))
    (len : Tendsto (X · |>.space.len) 𝒰 (𝓝 ℓ)) (pos : 0 < ℓ) {x U} (mx : x ∈ polys S) (m : Made T U) (a) :
    share (along 𝒰 X) (U ⊓ (side ·.X a x)) = share (along 𝒰 X) (side ·.X a x) * share (along 𝒰 X) U := by
  rw [share_eq_portion, share_eq_portion, share_eq_portion]
  refine units.term len pos (W := fun i => side (X i).tuple.X a x) (fun i g v k => map_side (X := (X i).tuple.X) (commute_polys (X i).act mx fun f s => ?_) a ⟨v, k, rfl⟩) (fun y my b => ?_) m
  · by_cases t : g ∈ T; exacts [by simpa [t] using (comm i f s g t).symm, by simp [t]]
  have := h x mx y my a b
  rwa [share_eq_portion, share_eq_portion, share_eq_portion] at this

theorem rank_triangle {V} {W : Mod ℤ V} {a z e : Module.End V.R W.M} (c : Commute e a) (idem : e * e = e) (left : e * z = 0) (right : z * e = z) :
    W.dim (a + z).range = W.dim (e * a).range + W.dim (((1 - e) * a).range ⊔ (e * a).ker.map z) := by
  have p : e * (a + z) = e * a := by simp [mul_add, left]
  have q (v) (k : v ∈ (e * a).ker) : (a + z) v = ((1 - e) * a) v + z v := by simpa [sub_mul, eq_sub_iff_add_eq] using k
  have low : ((1 - e) * a).range ≤ (e * a).ker.map (a + z) := Set.range_subset_iff.2 fun v =>
    ⟨(1 - e) v, show (e * a * (1 - e)) v = 0 by rw [c.eq, mul_assoc, mul_sub, idem]; simp, show ((a + z) * (1 - e)) v = _ by simp only [mul_sub, add_mul, sub_mul, right, c.eq]; simp⟩
  have : (e * a).ker.map (a + z) = ((1 - e) * a).range ⊔ (e * a).ker.map z := le_antisymm (by rintro _ ⟨v, k, rfl⟩; exact q v k ▸ Submodule.add_mem_sup ⟨v, rfl⟩ ⟨v, k, rfl⟩)
    (sup_le low (by rintro _ ⟨v, k, rfl⟩; exact (add_mem_cancel_left (low ⟨v, rfl⟩)).1 ⟨v, k, q v k⟩))
  rw [← this, ← p, Module.End.mul_eq_comp, LinearMap.range_comp, Mod.dim_map e, LinearMap.ker_comp, Submodule.map_comap_eq, sub_add_cancel]

variable (T) in
def extra (z : FreeRing G) : Sym G Unit → FreeRing G | .op g => keep T (.of g) | .low _ => z | _ => 0

abbrev Ops.subst {V H} (X : Ops G V) (φ : H → FreeRing G) : Ops H V := ⟨X.space, (X.act <| φ ·)⟩

theorem Ops.subst_type {V H} (X : Ops G V) (φ : H → FreeRing G) (p) : (X.subst φ).type p = X.type (p.subst (FreeRing.lift φ)) := X.type_subst φ (fun _ => rfl) p

variable (T X) in
structure Beside (E : Bool → Bool → G) (x : FreeRing G) : Prop where
  units (i) : Hall.IsUnits ((X i).op <| E · ·)
  own (i u v) : Commute ((X i).op (E u v)) ((X i).act x)
  comm (i) : ∀ g ∈ T, Commute ((X i).act x) ((X i).op g) ∧ ∀ u v, Commute ((X i).op (E u v)) ((X i).op g)
  more : HasUnits (X · |>.mask T)

variable {E : Bool → Bool → G} {x : FreeRing G} {u : ℝ}

variable (𝒰 T X E x u) in
def Split (p : System (Sym G Unit)) : Prop := letI t (z i) := ((X i).subst (extra T (z * .of (E true false)))).type p; Alike 𝒰 (t x) fun i => u * t 1 i + (1 - u) * t 0 i

namespace Beside
variable (h : Beside T X E x)
include h

theorem commute (i g) : ∀ z ∈ ({x, 1, 0} : Set _), Commute ((X i).act (keep T (.of g))) ((X i).act (z * .of (E true false))) := by
  by_cases m : g ∈ T <;> simp [keep, m]
  exact ⟨((h.comm i g m).1.mul_left ((h.comm i g m).2 ..)).symm, ((h.comm i g m).2 ..).symm⟩

theorem split (k : ∀ y, Split 𝒰 T X E x u (.image y)) (p) : Split 𝒰 T X E x u p := by
  obtain ⟨a, c, r, -, codes⟩ := HasUnits.codes (X := fun z : ({x, 1, 0} : Set _) × α => (X z.2).subst (extra T (z.1 * .of (E true false)))) (fun μ _ _ _ s => by
    obtain ⟨F, k⟩ := h.more μ (s.preimage .op fun _ _ _ _ => Sym.op.inj)
    have e (i g) : (X i).act (keep T (.of g)) = ((X i).mask T).op g := by rw [← Ops.act_mask, Ops.act_of]
    refine ⟨(.op <| F · ·), fun ⟨z, i⟩ => ⟨by simpa only [extra, e] using (k i).1, ?_⟩⟩
    rintro (g | _ | _ | _) m u v
    exacts [by simpa only [extra, e] using (k i).2 g (Finset.mem_preimage.2 m) u v, by simp [extra], h.commute i _ z z.2, by simp [extra]]) p
  have e (z) (m : z ∈ ({x, 1, 0} : Set _)) (i) := (codes (⟨z, m⟩, i)).type fun _ => id
  have := (Tendsto.sub (k (a + c)) (k c)).const_mul r
  rw [sub_self, mul_zero] at this
  exact this.congr fun i => by dsimp only at e; simp only [Pi.sub_apply, e x (by simp), e 1 (by simp), e 0 (by simp)]; ring

theorem split_image {T'} (sub : T ⊆ T') (mem : ∀ u v, E u v ∈ T') (len : Tendsto (X · |>.space.len) 𝒰 (𝓝 ℓ)) (pos : 0 < ℓ)
    (free : ∀ ⦃U W⦄, Made T' U → Made T' W → share (along 𝒰 X) (U ⊔ W.map x) = u * share (along 𝒰 X) (U ⊔ W) + (1 - u) * share (along 𝒰 X) U) (y) :
    Split 𝒰 T X E x u (.image y) := by
  have cE {a} (m : a ∈ polys T) (i u v) := commute_polys (X i).act (w := (X i).op (E u v)) m fun g m => by simpa using (h.comm i g m).2 u v
  have cz {z} (m : z ∈ ({x, 1, 0} : Set _)) (i) : (∀ u v, Commute ((X i).op (E u v)) ((X i).act z)) ∧ ∀ a ∈ polys T, Commute ((X i).act z) ((X i).act a) := by
    obtain rfl | rfl | rfl := m
    exacts [⟨h.own i, fun a m => commute_polys _ m fun g m => by simpa using (h.comm i g m).1⟩, by simp, by simp]
  obtain ⟨a, ma, b, mb, form⟩ : ∃ a ∈ polys T, ∃ b ∈ polys T, ∀ z ∈ ({x, 1, 0} : Set _), ∀ i,
      (X i).act (FreeRing.lift (extra T (z * .of (E true false))) y) = (X i).act a + (X i).act z * (X i).op (E true false) * (X i).act b := by
    induction y with
    | neg_one => exact ⟨-1, by simp, 0, by simp, by simp⟩
    | of s =>
      obtain g | _ | _ | _ := s
      exacts [⟨_, keep_mem (.of g), 0, by simp [extra]⟩, ⟨0, by simp, 0, by simp [extra]⟩, ⟨0, by simp, 1, by simp [extra]⟩, ⟨0, by simp, 0, by simp [extra]⟩]
    | add _ _ p q =>
      obtain ⟨⟨a, ma, b, mb, p⟩, c, mc, d, md, q⟩ := And.intro p q
      exact ⟨_, add_mem ma mc, _, add_mem mb md, fun z m i => by simp only [map_add, p z m, q z m]; noncomm_ring⟩
    | mul _ _ p q =>
      obtain ⟨⟨a, ma, b, mb, p⟩, c, mc, d, md, q⟩ := And.intro p q
      refine ⟨_, mul_mem ma mc, _, add_mem (mul_mem ma md) (mul_mem mb mc), fun z m i => ?_⟩
      have comm (a k) := (((cz m i).2 a k).mul_left (cE k i true false)).symm
      have nil : (X i).act z * (X i).op (E true false) * ((X i).act z * (X i).op (E true false)) = 0 := by simp [((cz m i).1 _ _).mul_mul_mul_comm, (h.units i).mul]
      simp only [map_add, map_mul, p z m, q z m]
      generalize (X i).act z * (X i).op (E true false) = ξ at *
      simp [mul_add, add_mul, (comm a ma).left_comm, (comm b mb).mul_mul_mul_comm, nil]; noncomm_ring
  let e := FreeRing.of (E false false)
  let U : Formula G := (side ·.X true ((1 - e) * a)); let W : Formula G := .map (side ·.X false (e * a)) (.of (E true false) * b)
  have key (z) (m : z ∈ ({x, 1, 0} : Set _)) (i) : ((X i).subst (extra T (z * .of (E true false)))).type (.image y) =
      (X i).type (.image (e * a)) + (X i).space.dim (U (X i).tuple ⊔ (W (X i).tuple).map ((X i).act z)) := by
    rw [Ops.subst_type, System.image_subst, Ops.type_image, Ops.type_image, form z m, rank_triangle (cE ma i false false) ((h.units i).mul false false false false)]
    · simp only [U, W, e, side, Formula.map, Mod.im, cond, map_mul, map_sub, map_one, Ops.act_of, ← Submodule.map_comp]; rfl
    · rw [← mul_assoc, ((cz m i).1 _ _).left_comm, (h.units i).mul]; simp
    rw [(cE mb i _ _).symm.right_comm, mul_assoc ((X i).act z), (h.units i).mul]; rfl
  have t (U : Formula G) : Tendsto (fun i => (X i).space.dim (U (X i).tuple)) 𝒰 (𝓝 (share (along 𝒰 X) U * ℓ)) := tendsto_dim len pos _
  have := (t (U ⊔ W.map x)).sub (((t (U ⊔ W)).const_mul u).add ((t U).const_mul (1 - u)))
  replace ma := polys_mono sub ma
  rw [free (made_side (mul_mem (sub_mem (one_mem _) (of_mem (mem ..))) ma) true) ((made_side (mul_mem (of_mem (mem ..)) ma) false).map (mul_mem (of_mem (mem ..)) (polys_mono sub mb))),
    add_mul, mul_assoc, mul_assoc, sub_self] at this
  exact this.congr fun i => by
    simp only [Pi.sub_apply, key x (by simp), key 1 (by simp), key 0 (by simp), map_one, map_zero, Module.End.one_eq_id, Submodule.map_id, Submodule.map_zero, sup_bot_eq]; ring!

theorem indep (k : ∀ p, Split 𝒰 T X E x u p) (len : Tendsto (X · |>.space.len) 𝒰 (𝓝 ℓ)) (pos : 0 < ℓ) {y} (my : y ∈ polys T) (b) : letI W : Formula G := (side ·.X b y)
    ∀ a, share (along 𝒰 X) (cond a ((·.X.im x) ⊓ W) (W.map x)) = u * share (along 𝒰 X) W := fun a => by
  let F {H} (x y : FreeRing H) : Formula H := cond a ((·.X.im x) ⊓ (side ·.X b y)) (.map (side ·.X b y) x)
  have made := made_side (mem_polys (FreeRing.map (@Sym.op G Unit) y)) b
  obtain ⟨p, e⟩ := Ops.exists_system (S := .univ) (U := F (.of (.low 0)) (FreeRing.map (@Sym.op G Unit) y)) (by cases a; exacts [made.map (mem_polys _), (made_side (mem_polys _) true).inf made])
  have key (z) (c : ∀ i u v, Commute ((X i).op (E u v)) ((X i).act z)) (i) : ((X i).subst (extra T (z * .of (E true false)))).type p = (X i).space.dim (F z y (X i).tuple) / 2 := by
    have same : ((X i).subst (extra T (z * .of (E true false)))).act (FreeRing.map .op y) = (X i).act y :=
      (RingHom.comp_apply ..).symm.trans (hom_congr my fun _ m => by simp [extra, keep, m])
    have st (u v) {w} (m : w ∈ side (X i).tuple.X b y) := map_side (X := (X i).tuple.X) (commute_polys (X i).act my fun g m => by simpa using (h.comm i g m).2 u v) b ⟨w, m, rfl⟩
    have mul (u v r w) : (X i).op (E u v) ((X i).op (E v r) w) = (X i).op (E u r) w := congr($(((h.units i).mul u v v r).trans (ite_eq_left rfl)) w)
    replace c (u v w) : (X i).op (E u v) ((X i).act z w) = (X i).act z ((X i).op (E u v) w) := congr($((c i u v).eq) w)
    have : ((X i).subst (extra T (z * .of (E true false)))).solved p = letI f := (X i).act z * (X i).op (E true false); letI W := side (X i).tuple.X b y; cond a (f.range ⊓ W) (W.map f) := by
      rw [← e]; cases a <;> cases b <;> simp only [F, cond, side, Formula.map, Mod.im, Pi.inf_apply, same, Ops.act_of, extra, map_mul]
    refine eq_div_of_mul_eq two_ne_zero (.symm ((dim_unit (X := (X i).tuple) (h.units i) ?_ true).trans ((mul_comm ..).trans (congrArg₂ _ (congrArg _ (.trans ?_ this.symm)) (by simp)))))
    · cases a
      · rintro u v _ ⟨_, ⟨w, m, rfl⟩, rfl⟩; exact ⟨_, st u v m, (c ..).symm⟩
      · rintro u v _ ⟨_, ⟨⟨w, rfl⟩, m⟩, rfl⟩; exact ⟨⟨_, (c ..).symm⟩, st u v m⟩
    cases a <;> refine le_antisymm ?_ ?_
    · rintro _ ⟨_, ⟨w, m, rfl⟩, rfl⟩; exact ⟨_, st false true m, by simp [mul, c]⟩
    · rintro _ ⟨w, m, rfl⟩; exact ⟨_, ⟨_, st true false m, rfl⟩, by simp [mul, c]⟩
    · rintro _ ⟨_, ⟨⟨w, rfl⟩, m⟩, rfl⟩; exact ⟨⟨(X i).op (E false true) w, by simp [mul, c]⟩, st _ _ m⟩
    · rintro _ ⟨⟨w, rfl⟩, m⟩; exact ⟨_, ⟨⟨_, rfl⟩, m⟩, by simp [mul, c]⟩
  have t (U : Formula G) : Tendsto (fun i => (X i).space.dim (U (X i).tuple)) 𝒰 (𝓝 (share (along 𝒰 X) U * ℓ)) := tendsto_dim len pos _
  have := tendsto_nhds_unique ((t (F x y)).sub ((t (side ·.X b y)).const_mul u)) <| (Tendsto.const_mul 2 (k p)).congr fun i => by
    simp only [Pi.sub_apply, key x h.own, key 1 (by simp), key 0 (by simp)]
    rw [show F 1 y (X i).tuple = side _ b y by cases a <;> simp [F, Formula.map, Mod.im, Module.End.one_eq_id], show F 0 y (X i).tuple = ⊥ by cases a <;> simp [F, Formula.map, Mod.im]]
    erw [Mod.dim_bot]; ring
  exact mul_right_cancel₀ pos.ne' (by linarith)

end Beside

theorem Indep.step {P} (h : Indep S T (along 𝒰 X)) (splits : ∀ i, Splits S T [m] L (X i)) (units : HasUnits (X · |>.mask T)) (cont : Continues R 𝒰 P)
    (reg : Regular L 𝒰 m (X · |>.type) P) (len : Tendsto (X · |>.space.len) 𝒰 (𝓝 ℓ)) (pos : 0 < ℓ) (len' : Tendsto (Z · |>.space.len) 𝒰 (𝓝 ℓ')) (pos' : 0 < ℓ')
    (eq : ∀ i, (Z i).type = (R i).type L [m] (X i)) (room : ∀ x ∈ polys S, ∀ y ∈ polys T, ∃ T' ⊆ T, y ∈ polys T' ∧ (∀ a, L.arr m a ∈ T') ∧
      ∃ E : _ → _ → G, (∀ u v, E u v ∈ T ∩ L.passive m) ∧ Beside T' X E x ∧ Beside T' Z E x) : Indep S T (along 𝒰 Z) := fun x mx y my => by
  obtain ⟨T', sub, my, arr, E, mem, before, after⟩ := room x mx y my
  have term {U} := h.term (U := U) (splits · |>.comm) units len pos mx
  simp only [Bool.forall_bool, share_ker (share_all (𝒳 := along 𝒰 X) (len.eventually_const_lt pos)), show share _ (side ·.X true x) = rank (along 𝒰 X) x from rfl] at term
  have bounds : rank (along 𝒰 X) x ∈ Set.Icc 0 1 := share_mem ..
  generalize rank (along 𝒰 X) x = u at term bounds
  have start := before.split <| before.split_image (u := u) sub (mem · · |>.1) len pos fun U W p q => by
    have a : share (along 𝒰 X) ((U ⊓ W).map x) ≤ share _ (U ⊓ W.map x) ∧ share (along 𝒰 X) (U ⊓ W.map x) ≤ share (along 𝒰 X) (U ⊓ W ⊓ (side ·.X true x)) :=
      have st {U} (p : Made T U) (i) := p.stable (X := (X i).tuple) fun _ k => commute_polys (X i).act mx fun g s => .symm <|
        commute_polys (X i).act k fun f t => by simpa using (splits i).comm g s f t
      ⟨share_le (univ_mem' (f := 𝒰) fun i => (Submodule.map_inf_le _).trans (inf_le_inf_right _ (st p i))),
        share_le (univ_mem' (f := 𝒰) fun i => le_inf (inf_le_inf_left _ (st q i)) (inf_le_right.trans LinearMap.map_le_range))⟩
    rw [share_map] at a; rw [share_sup, share_sup, share_map]; linarith [term (p.inf q), term q]
  let Y (z i) := (X i).subst (extra T' (z * .of (E true false)))
  have valid (z) (k : z ∈ ({x, 1, 0} : Set _)) (i) : L.stacked.Valid (Y z i) := by
    rintro j (g | _ | _ | _) n a
    exacts [by simpa only [Y, extra, Layout.stacked, ← Ops.act_mask, Ops.act_of] using (splits i).valid.mask T' j g n a, by simp [Y, extra], (before.commute i _ z k).symm, by simp [Y, extra]]
  have word (z k i) : (R i).step L.stacked [m] (Y z i).type = ((Z i).subst (extra T' (z * .of (E true false)))).type := funext fun p => by
    let s := (R i).stage L m (X i)
    rw [Rule.step_type _ (valid z k i), Ops.subst_type, eq, ← (R i).type_cons (s := s) (i := ()) (R i).isLift_stage (valid z k i) (funext fun a => by simp [Y, extra, Layout.stacked, keep, arr])]
    refine Ops.type_subst (s.word () (X i).op (L.tag m)) _ ?_ p
    rintro (g | _ | _ | _)
    on_goal 3 => exact (s.act_eq (i := ()) (ω := (X i).op) (fun g (t : g ∈ L.passive m) => ⟨(splits i).valid.isHom_comap (X := (X i).comap (L.arr m)) rfl (t ▸ one_ne_zero), by simp [show L.tag m g = 1 from t]⟩)
      (mul_mem (by obtain rfl | rfl | rfl := k; exacts [polys_mono (fun g a => (splits i).tag g a m (by simp)) mx, one_mem _, zero_mem _]) (of_mem (mem ..).2))).2.trans (by simp [Layout.stacked, extra])
    · by_cases e : g ∈ T' <;> simp [extra, keep, e, Layout.stacked]
    all_goals simp [extra]
  have one (i) := (valid 1 (by simp) i).isType; have zero (i) := (valid 0 (by simp) i).isType
  have same (z i p) : (Y z i).type (.subst p (FreeRing.map (L.stacked.arr m))) = (X i).type (p.subst (FreeRing.map (L.arr m))) := by
    rw [Ops.subst_type, p.subst_subst (χ := FreeRing.map (L.arr m)) (by simp [Layout.stacked, extra, keep, arr])]
  have rest := sub_nonneg.2 bounds.2
  have key := cont (m := m) (t' := fun i => u • (Y 1 i).type + (1 - u) • (Y 0 i).type) (valid x (by simp) · |>.isType) (fun i => ((one i).smul bounds.1).add ((zero i).smul rest))
    (by simpa only [Regular, same, Ops.type_one] using! reg)
    (by simpa only [Regular, Pi.add_apply, Pi.smul_apply, same, Ops.type_one, Y, ← add_smul, add_sub_cancel, one_smul] using! reg) start
  simp only [((one _).smul bounds.1).step_add _ ((zero _).smul rest), (one _).step_nonneg _ bounds.1, (zero _).step_nonneg _ rest, word x (by simp), word 1 (by simp), word 0 (by simp)] at key
  have free {y} := after.indep (y := y) (after.split key) len' pos'
  have top := share_all (𝒳 := along 𝒰 Z) (len'.eventually_const_lt pos')
  have size : rank (along 𝒰 Z) x = u := by
    have := free (zero_mem _) false true
    rwa [show (side ·.X false 0 : Formula G) = ⊤ from funext fun _ => by simp [side], top, inf_top_eq, mul_one] at this
  rintro (_ | _) b
  · rw [inf_comm, share_ker top, size]; linarith [share_map (along 𝒰 Z) (side ·.X b y) x, show share _ (.map _ x) = _ from free my b false]
  · exact (free my b true).trans (congrArg (· * _) size.symm)

end FormsAsCovers.Summit.Far.Words
