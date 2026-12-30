import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.OrderedWords.Basic

noncomputable section

namespace FormsAsCovers.Summit.Far.Orders

open FormsAsCovers.Bound.Flat GaussianFoundations.Laurent Filter Topology Set
open GaussianFoundations (Site)

section

variable {G : Type} (𝒰 : Ultrafilter (Tuple G)) {S : Set G} {U V : Formula G} {x y : FreeRing G}

theorem dim_div_mem (X : Tuple G) (U) : X.X.dim U / X.X.len ∈ Icc 0 1 := unitInterval.div_mem (X.X.dim_nonneg _) X.X.len_nonneg (X.X.dim_le _)

theorem tendsto_share (V : Formula G) : Tendsto (fun X : Tuple G => X.X.dim (V X) / X.X.len) 𝒰 (𝓝 (share 𝒰 V)) := tendsto_limUnder fun _ => dim_div_mem ..

theorem share_mem (V) : share 𝒰 V ∈ Icc 0 1 := isClosed_Icc.mem_of_tendsto (tendsto_share 𝒰 V) (.of_forall fun _ => dim_div_mem ..)

variable {𝒰} in
theorem share_le (h : ∀ᶠ X in 𝒰, U X ≤ V X) : share 𝒰 U ≤ share 𝒰 V :=
  le_of_tendsto_of_tendsto (tendsto_share 𝒰 U) (tendsto_share 𝒰 V) (h.mono fun X l => div_le_div_of_nonneg_right (X.X.dim_mono l) X.X.len_nonneg)

theorem share_mono : Monotone (share 𝒰) := fun _ _ l => share_le (.of_forall l)

theorem share_sup : IsValuation (share 𝒰) := fun U V =>
  ((((tendsto_share 𝒰 U).add (tendsto_share 𝒰 V)).sub (tendsto_share 𝒰 (U ⊓ V))).congr fun X => by simp [Mod.dim_sup, add_div, sub_div]).limUnder_eq

theorem share_bot : share 𝒰 ⊥ = 0 := Tendsto.limUnder_eq (by simp)

theorem share_map (V : Formula G) (y) : share 𝒰 (V.map y) = share 𝒰 V - share 𝒰 (V ⊓ (side ·.X false y)) :=
  (((tendsto_share 𝒰 V).sub (tendsto_share 𝒰 _)).congr fun X => by simp [Formula.map, Mod.dim_map, side, sub_div]).limUnder_eq

theorem made_side (m : x ∈ polys S) : ∀ b, Made S (side ·.X b x)
  | false => .comap .bot m
  | true => by convert Made.top.map m using 1; exact funext fun _ => (Submodule.map_top _).symm

theorem Made.stable (h : Made S V) {X : Tuple G} {θ : Module.End X.V.R X.X.M} (c : ∀ x ∈ polys S, Commute (X.X.act x) θ) : (V X).map θ ≤ V X := by
  induction h with
  | bot | top => simp
  | sup _ _ p q => exact (Submodule.map_sup ..).trans_le (sup_le_sup p q)
  | inf _ _ p q => exact (Submodule.map_inf_le _).trans (inf_le_inf p q)
  | map _ m p => rintro _ ⟨_, ⟨v, n, rfl⟩, rfl⟩; exact ⟨_, p ⟨v, n, rfl⟩, congr($(c _ m) v)⟩
  | comap _ m p => rintro _ ⟨v, n, rfl⟩; exact p ⟨_, n, congr($(c _ m) v).symm⟩

def gap (b : Bool) (x y : FreeRing G) : ℝ :=
  share 𝒰 ((side ·.X b x) ⊓ (side ·.X true y)) + share 𝒰 ((side ·.X b x) ⊓ (side ·.X false y)) - share 𝒰 (side ·.X b x)

theorem tendsto_gap (b x y) : Tendsto (fun X : Tuple G => defect X.X b x y / X.X.len) 𝒰 (𝓝 (gap 𝒰 b x y)) :=
  (((tendsto_share 𝒰 _).add (tendsto_share 𝒰 _)).sub (tendsto_share 𝒰 _)).congr fun X => by simp [defect, add_div, sub_div]

end

variable {K J L I : Type} [OpField K] {𝒰 : Ultrafilter (Tuple (Gen K J ℕ I))} {S : Set Site} {w w' : Prop}

theorem exists_frames {F F' : Set L} {x y : FreeRing (Gen K J L I)} (p : x ∈ polys (on S w F)) (q : y ∈ polys (on Sᶜ w' F')) :
    ∃ a b : Frame, a ⫫ b ∧ x ∈ polys (on (range a) w F) ∧ y ∈ polys (on (range b) w' F') := by
  obtain ⟨s, i, p⟩ := exists_finset p; obtain ⟨t, j, q⟩ := exists_finset q
  obtain ⟨a, d, o⟩ := Apart.exists_frame (x := fun c : s.toLeft => c.1) (z := fun c : t.toLeft => c.1)
    ⟨S, lies_pi.2 fun c => i (Finset.mem_toLeft.1 c.2), lies_pi.2 fun c => j (Finset.mem_toLeft.1 c.2)⟩
  obtain ⟨b, d, o'⟩ := d.symm.exists_frame
  refine ⟨a, b, d.symm, polys_mono ?_ p, polys_mono ?_ q⟩ <;> rintro (c | z) m
  exacts [o.apply ⟨c, by simpa⟩, i m, o'.apply ⟨c, by simpa⟩, j m]

variable {P : Set I}

theorem IsOrdered.restrict (h : IsOrdered 𝒰) (P) : IsOrderedIn 𝒰 P := ⟨h.word, fun v k _ => h.exact v k⟩

theorem rename_letters {L' : Type} {y : FreeRing (Gen K J L I)} (m : y ∈ polys (letters P)) {g} {p : L → L'} : rename g p y ∈ polys (letters P) :=
  map_mem m (by rintro (c | j | x) m; exacts [trivial, m, m])

theorem IsOrderedIn.share_inf (h : IsOrderedIn 𝒰 P) {m : ℕ} {V y} (v : Made (on S True (Iio m)) V) (k : y ∈ polys (on Sᶜ False (Ici m))) (ty : y ∈ polys (letters P)) :
    share 𝒰 (V ⊓ (side ·.X true y)) = share 𝒰 (V.map y) := (h.exact v k ty).antisymm <| share_le <| h.word.mono fun _ w =>
  le_inf (v.stable fun _ n => w.1.commute n (by rwa [compl_Iio])) LinearMap.map_le_range

theorem IsOrderedIn.gap_rename (h : IsOrderedIn 𝒰 P) (g b x y) : gap 𝒰 b (rename g id x) (rename g id y) = gap 𝒰 b x y :=
  tendsto_nhds_unique_of_eventuallyEq (tendsto_gap 𝒰 _ _ _) (tendsto_gap 𝒰 _ _ _) <| h.word.mono fun _ w =>
    let ⟨_, u, p, q⟩ := w.1.exists_conj g x y; congrArg (· / _) (defect_conj u p q b)

theorem IsOrderedIn.tendsto_zero (h : IsOrderedIn 𝒰 P) {F : Set ℚ} {x y : FreeRing (Gen K J ℚ I)} (mx : x ∈ polys (on S True F)) (my : y ∈ polys (on Sᶜ False Fᶜ))
    (ty : y ∈ polys (letters P)) (β) : Tendsto (fun p => gap 𝒰 β (rename 1 p x) (rename 1 p y)) spread (𝓝 0) := by
  obtain ⟨S₁, s₁, -, F₁, f₁, mx⟩ := exists_small mx
  obtain ⟨S₂, s₂, -, F₂, f₂, my⟩ := exists_small my
  obtain ⟨i, hi⟩ := F₂.exists_notMem
  obtain ⟨j, hj⟩ := (insert i F₁).exists_notMem
  have grow {x : FreeRing (Gen K J ℚ I)} {S T w} {F : Finset ℚ} (i) (l : S ⊆ T) : x ∈ polys (on S w (F : Set ℚ)) → x ∈ polys (on T w (↑(insert i F) : Set ℚ)) :=
    (polys_mono (by rintro (c | j | x) m; exacts [Lies.mono m l, m, Finset.mem_insert_of_mem m]) ·)
  have off : Disjoint (insert j F₂) (insert i F₁) := Finset.disjoint_insert_left.2 ⟨hj, Finset.disjoint_insert_right.2 ⟨hi, Finset.disjoint_left.2 fun _ m n => f₂ m (f₁ n)⟩⟩
  replace mx := grow i s₁ mx; replace my := grow j s₂ my
  replace hi := F₁.mem_insert_self i; replace hj := F₂.mem_insert_self j
  generalize insert i F₁ = F, insert j F₂ = E at *
  obtain ⟨a, b, ab, ox, oy⟩ := exists_frames mx my
  obtain ⟨c, cc, -⟩ := Frame.exists_family ℕ a
  choose γ hγ using fun a n => Frame.exists_smul_eq a (c n)
  let B (m : ℕ) : Set Site := {s | ∃ n < m, s ∈ range (c n)}
  have early {x : FreeRing (Gen K J ℚ I)} {a : Frame} {w} {F : Finset ℚ} {i} (o : x ∈ polys (on (range a) w (F : Set ℚ))) (hi : i ∈ F) {p : ℚ → ℕ} {m}
      (l : ∀ k ∈ F, p k < m) : rename (γ a (p i)) p x ∈ polys (on (B m) True (Iio m)) :=
    polys_mono (by rintro (c | j | x) m; exacts [m, trivial, m]) (rename_mem (T := B m) (F' := Iio m) o (by rintro _ ⟨n, rfl⟩; exact ⟨_, l i hi, n, by rw [← hγ a]; rfl⟩) l)
  have later {p : ℚ → ℕ} {m} (l : ∀ k ∈ E, m ≤ p k) : rename (γ b (p j)) p y ∈ polys (on (B m)ᶜ False (Ici m)) := rename_mem (F' := Ici m) oy
    (by rintro _ ⟨n, rfl⟩ ⟨k, lt, r, e⟩; exact Frame.apart_frame.1 (cc (lt.trans_le (l j hj)).ne) r n (e.trans (by rw [← hγ b]; rfl))) l
  let 𝓛 (m : ℕ) : Sublattice (Formula (Gen K J ℕ I)) := ⟨{V | Made (on (B m) True (Iio m)) V}, fun _ p _ => Made.sup p, fun _ p _ => Made.inf p⟩
  have mem {x : FreeRing (Gen K J ℚ I)} {a : Frame} {w} {F : Finset ℚ} {i} (o : x ∈ polys (on (range a) w (F : Set ℚ))) (hi : i ∈ F) (β) :
      (fun p X => side X.X β (rename (γ a (p i)) p x) : (ℚ → ℕ) → Formula (Gen K J ℕ I)) ∈ uses 𝓛 F :=
    ⟨fun p q e => by simp only [e i hi, rename_congr o (fun _ _ => rfl) e], fun p m l => made_side (early o hi l) β⟩
  obtain ⟨t, l⟩ := (eventually_after E F).exists
  have key (δ) := le_shift (𝓛 := 𝓛) (share_mono 𝒰) (share_sup 𝒰) (share_bot 𝒰) (share_mem ..).2 (fun _ => ⟨.bot, .top⟩) (mem oy hj δ) (fun p m l U u V v => by
    have k := later l
    have ty := rename_letters (g := γ b (p j)) (p := p) ty
    generalize rename _ p y = y at k ty
    have p := share_mono 𝒰 (sup_le (inf_le_inf_right (α := Formula (Gen K J ℕ I)) (side ·.X true y) (le_sup_left (a := U) (b := V))) (inf_le_inf_right _ le_sup_right))
    have q : share 𝒰 ((U ⊓ V).map y) ≤ share 𝒰 (U.map y ⊓ V.map y) := share_mono 𝒰 fun _ => Submodule.map_inf_le _
    have r : share 𝒰 ((U ⊔ V).map y) = share 𝒰 (U.map y ⊔ V.map y) := congrArg _ (funext fun _ => Submodule.map_sup ..)
    rw [share_sup] at p r; rw [← inf_inf_distrib_right] at p
    have e {U} (u : U ∈ 𝓛 m) := And.intro (h.share_inf u k ty) (share_map 𝒰 U y)
    cases δ <;> linarith [e u, e v, e (u.sup v), e (u.inf v), share_sup 𝒰 U V]) (mem ox hi β) off l
  have lim (U) : Tendsto (fun p => share 𝒰 (U p)) spread (𝓝 (spreadDim (share 𝒰) U)) := tendsto_limUnder fun _ => share_mem ..
  have le := (add_le_add (key true) (key false)).trans <| le_of_tendsto_of_tendsto ((lim _).add (lim _)) (lim fun p X => side X.X β (rename (γ a (p i)) p x)) <|
    l.spread.mono fun p ⟨m, lo, up⟩ => le_sub_iff_add_le.1 ((h.share_inf (made_side (early ox hi lo) β) (later (p := p ∘ (· + t)) up) (rename_letters ty)).trans (share_map ..)).le
  have ne : ∀ᶠ p : ℚ → ℕ in spread, ∀ a ∈ E, ∀ b ∈ F, p b ≠ p a := E.eventually_all.2 fun a m => F.eventually_all.2 fun b n =>
    (off.forall_ne_finset m n).lt_or_gt.elim (fun l => (spread_lt l).mono fun _ => ne_of_gt) fun l => (spread_lt l).mono fun _ => ne_of_lt
  obtain ⟨r, le, tends⟩ : ∃ r ≤ 0, Tendsto (fun p => gap 𝒰 β (rename 1 p x) (rename 1 p y)) spread (𝓝 r) := by
    refine ⟨_, sub_nonpos.2 le, (((lim _).add (lim _)).sub (lim _)).congr' (ne.mono fun p ne => ?_)⟩
    obtain ⟨g, ga, gb⟩ := Frame.exists_perm₂ ab (cc (ne j hj i hi))
    refine Eq.trans ?_ (h.gap_rename g ..)
    rw [rename_rename, rename_rename, mul_one, Function.id_comp, rename_congr (g := g) (h := γ a (p i)) (q := p) ox (by rintro _ ⟨n, rfl⟩; exact congrFun (congrArg Frame.toFun (ga.trans (hγ a _).symm)) n) fun _ _ => rfl,
      rename_congr (g := g) (h := γ b (p j)) (q := p) oy (by rintro _ ⟨n, rfl⟩; exact congrFun (congrArg Frame.toFun (gb.trans (hγ b _).symm)) n) fun _ _ => rfl]; rfl
  refine le.antisymm (ge_of_tendsto tends (ne.mono fun p ne => ge_of_tendsto (tendsto_gap 𝒰 _ _ _) (h.word.mono fun X w => div_nonneg (defect_nonneg ?_ β) w.2.le))) ▸ tends
  exact w.1.commute (rename_mem mx (fun _ => id) (mapsTo_image p _)) (rename_mem my (fun _ => id) fun a m ⟨b, n, e⟩ => ne a m b n e)

end FormsAsCovers.Summit.Far.Orders
