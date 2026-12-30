import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Words.SiteIndependence

noncomputable section

namespace FormsAsCovers.Summit.Far.Words

open FormsAsCovers.Bound.Flat GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand.Variety Orders Pair

variable {G A B : Type} {V : Values} {γ η : ℝ} {c C : NNReal} {T T' : Set (FreeRing G)}

structure Ops.IsApproximateGraph (X Y : Ops G V) (T : Set (FreeRing G)) (γ : ℝ) (Γ : Submodule V.R (X.prod Y).M) : Prop where
  ker : (X.prod Y).space.dim (Γ ⊓ (LinearMap.fst ..).ker) ≤ γ ∧ (X.prod Y).space.dim (Γ ⊓ (LinearMap.snd ..).ker) ≤ γ
  coker : X.space.len ≤ X.space.dim (Γ.map (.fst ..)) + γ ∧ Y.space.len ≤ Y.space.dim (Γ.map (.snd ..)) + γ
  leak : ∀ a ∈ T, (X.prod Y).space.dim (Γ.map ((X.prod Y).act a) ⊔ Γ) ≤ (X.prod Y).space.dim Γ + γ

def Layout.Tied (L : Layout G A B) (T : Set (FreeRing G)) (γ : ℝ) (t t' : System G → ℝ) : Prop :=
  ∃ (V : Values) (X Y : Ops G V) (Γ : _), L.Valid X ∧ L.Valid Y ∧ X.type = t ∧ Y.type = t' ∧ X.IsApproximateGraph Y T γ Γ

def Rule.PreserveApproximateGraphs (R R' : Rule A B) (𝓐 : Set (FreeRing A)) (C η a a' : ℝ) (t t' : System A → ℝ) : Prop :=
  ∀ ⦃G V m T⦄ ⦃L : Layout G A B⦄ ⦃X Y : Ops G V⦄ ⦃Γ⦄ ⦃γ r : ℝ⦄, L.Valid X → L.Valid Y → 0 < r → Near .univ γ (r • t) (X.comap (L.arr m)).type →
    Near .univ γ (r • t') (Y.comap (L.arr m)).type → r * a ≤ R.type L [m] X (.image 1) + γ → r * a' ≤ R'.type L [m] Y (.image 1) + γ →
    T ⊆ (polys {g | L.tag m g = 1} : Set (FreeRing G)) ∪ .range .of → X.IsApproximateGraph Y (FreeRing.map (L.arr m) '' 𝓐 ∪ T) γ Γ →
      L.Tied T (C * γ + r * η) (R.type L [m] X) (R'.type L [m] Y)

theorem Ops.IsApproximateGraph.mono {X Y : Ops G V} {Γ} (h : X.IsApproximateGraph Y T γ Γ) (s : T' ⊆ T) (l : γ ≤ η) : X.IsApproximateGraph Y T' η Γ :=
  ⟨h.ker.imp (·.trans l) (·.trans l), h.coker.imp (fun _ => by linarith) fun _ => by linarith, fun a m => by linarith [h.leak a (s m)]⟩

theorem exists_corank {S y} (m : y ∈ polys S) : ∃ C : NNReal, ∀ ⦃V γ⦄ ⦃X Y : Ops G V⦄ ⦃Γ⦄, X.IsApproximateGraph Y (.of '' S) γ Γ →
    |X.type (.image 1) - X.type (.image y) - (Y.type (.image 1) - Y.type (.image y))| ≤ C * γ := by
  obtain ⟨C, leak⟩ : ∃ C : NNReal, ∀ ⦃V⦄ (Z : Ops G V) ⦃Γ γ⦄, (∀ g ∈ S, length V (Submodule.map (Z.op g) Γ) Γ ≤ γ) → length V (Γ.map (Z.act y)) Γ ≤ C * γ := by
    induction m using Subring.closure_induction with
    | mem _ m => obtain ⟨g, m, rfl⟩ := m; exact ⟨1, fun _ _ _ _ h => by simpa using h g m⟩
    | zero => exact ⟨0, by simp⟩
    | one => exact ⟨0, by simp [Module.End.one_eq_id]⟩
    | neg _ _ a => simpa using a
    | add _ _ _ _ a b =>
      refine ⟨a.choose + b.choose, fun _ Z _ _ h => ?_⟩
      grw [map_add, Submodule.map_add_le, Gauge.sup_le_add, a.choose_spec Z h, b.choose_spec Z h, ENNReal.coe_add, add_mul]
    | mul x _ _ _ a b =>
      refine ⟨b.choose + a.choose, fun _ Z Γ _ h => ?_⟩
      grw [map_mul, Module.End.mul_eq_comp, Submodule.map_comp, Gauge.triangle _ _ (Γ.map (Z.act x)), Gauge.map_le, a.choose_spec Z h, b.choose_spec Z h, ENNReal.coe_add, add_mul]
  refine ⟨C + 3, fun V γ X Y Γ h => ?_⟩
  let Z := X.prod Y
  have z := (Z.space.dim_nonneg _).trans h.ker.1
  replace leak := leak Z (Γ := Γ) (γ := .ofReal γ) fun g m => (ENNReal.le_ofReal_iff_toReal_le
    (ne_top_of_le_ne_top ((length_bot _).trans_ne (Z.space.dim_ne _)) (Gauge.anti_right _ bot_le)) z).2 <|
      (real_eq_dim ..).trans_le (sub_le_iff_le_add'.2 (Z.act_of g ▸ h.leak _ ⟨g, m, rfl⟩))
  rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul C.coe_nonneg] at leak
  replace leak := (real_eq_dim ..).symm.trans_le (ENNReal.toReal_le_of_le_ofReal (by positivity) leak)
  have key {X Y : Ops G V} {p q} (a : Z.IsHom X .univ p) (b : Z.IsHom Y .univ q) (k : Z.space.dim (Γ ⊓ p.ker) ≤ γ) (l : Z.space.dim (Γ ⊓ q.ker) ≤ γ)
      (o : X.space.len ≤ X.space.dim (Γ.map p) + γ) : X.space.dim (X.act y).ker - Y.space.dim (Y.act y).ker ≤ (C + 3) * γ := by
    let U := Γ ⊓ (X.act y).ker.comap p
    let W := Γ ⊓ Γ.comap (Z.act y)
    have i := dim_map_le p U
    rw [← Submodule.map_inf_eq_map_inf_comap] at i
    have j : (U ⊓ W).map (Z.act y) ≤ Γ ⊓ p.ker := Submodule.map_le_iff_le_comap.2 fun v m => ⟨m.2.2, (a.act y v).trans m.1.2⟩
    have n : (U ⊓ W ⊓ (Z.act y).ker).map q ≤ (Y.act y).ker := Submodule.map_le_iff_le_comap.2 fun v m => (b.act y v).symm.trans ((congrArg q m.2).trans q.map_zero)
    linarith [X.space.dim_sup (Γ.map p) (X.act y).ker, X.space.dim_le (Γ.map p ⊔ (X.act y).ker), dim_inf_comap Z.space (Z.act y) Γ Γ, Z.space.dim_sup U W,
      Z.space.dim_mono (show U ⊔ W ≤ Γ from sup_le inf_le_left inf_le_left), Mod.dim_map (Z.act y) (U ⊓ W), Z.space.dim_mono j, Y.space.dim_mono n,
      Mod.dim_map q (U ⊓ W ⊓ (Z.act y).ker), Z.space.dim_mono (show U ⊓ W ⊓ (Z.act y).ker ⊓ q.ker ≤ Γ ⊓ q.ker from fun _ m => ⟨m.1.1.1.1, m.2⟩)]
  have eq (X : Ops G V) : X.type (.image 1) - X.type (.image y) = X.space.dim (X.act y).ker := by rw [X.type_one, X.type_image]; exact X.tuple.X.corank_eq_ker y
  rw [eq, eq]
  exact abs_sub_le_iff.2 ⟨key (fun _ _ _ => rfl) (fun _ _ _ => rfl) h.ker.1 h.ker.2 h.coker.1, key (fun _ _ _ => rfl) (fun _ _ _ => rfl) h.ker.2 h.ker.1 h.coker.2⟩

variable (c η) in
def Rule.Repeats (R : Rule A B) (L : Layout G A B) (k n : ℕ) (a : ℝ) (t : System A → ℝ) (X : Ops G V) : Prop :=
  ∀ j < n, c ^ j * a ≤ R.type L (.range' k (j + 1)) X (.image 1) + η ∧
    ∀ ⦃U⦄ ⦃Z : Ops G U⦄, Z.type = R.type L (.range' k j) X → Near .univ η ((c : ℝ) ^ j • t) (Z.comap (L.arr (k + j))).type

theorem exists_tied (pos : 0 < (c : ℝ)) (C : NNReal) (k n : ℕ) {S y} (m : y ∈ polys S) : ∃ E : NNReal, ∀ ⦃V V' 𝓐 t t'⦄ ⦃η r a a' : ℝ⦄ ⦃R R' : Rule A B⦄ ⦃L : Layout G A B⦄ ⦃X : Ops G V⦄
    ⦃Y : Ops G V'⦄, L.Valid X → L.Valid Y → 0 < r → R.Repeats η c L k n a t X → R'.Repeats (η / r) c L k n a' t' Y → R.PreserveApproximateGraphs R' 𝓐 C η a (r * a') t (r • t') →
    L.Tied ((⋃ j ∈ Finset.Ico k (k + n), FreeRing.map (L.arr j) '' 𝓐) ∪ .of '' S) η X.type (r • Y.type) →
      |R.gauge L (.range' k n) y X - r * R'.gauge L (.range' k n) y Y| ≤ E * η := by
  obtain ⟨D, corank⟩ := exists_corank m
  let E : ℕ → NNReal := Nat.rec 1 fun (j : ℕ) (e : NNReal) => C * (e + 1) + c ^ j
  refine ⟨D * E n, fun V V' 𝓐 t t' η r _ _ R R' L X Y v w p a b ties tied => ?_⟩
  have z : 0 ≤ η := let ⟨_, _, _, _, _, _, _, _, h⟩ := tied; (Mod.dim_nonneg ..).trans h.ker.1
  suffices ∀ j : ℕ, j ≤ n → L.Tied ((⋃ i ∈ Finset.Ico (k + j) (k + n), FreeRing.map (L.arr i) '' 𝓐) ∪ .of '' S) (NNReal.toReal (E j) * η) (R.type L (.range' k j) X) (r • R'.type L (.range' k j) Y) by
    obtain ⟨_, X', Y', Γ, -, -, x, y, h⟩ := this n le_rfl
    simpa only [x, y, Rule.gauge, mul_sub, mul_assoc, Pi.smul_apply, smul_eq_mul, NNReal.coe_mul] using corank (h.mono Set.subset_union_right le_rfl)
  intro j le
  induction j with
  | zero => simpa [E, Rule.type] using tied
  | succ j h =>
  obtain ⟨_, X', Y', Γ, v', w', x, y, tie⟩ := h (by omega)
  obtain ⟨_, Z, u, e⟩ := R'.exists_word w (.range' k j)
  have near := ((b j le).2 e).smul p.le
  rw [← e] at y
  rw [← Ops.type_comap_smul y, smul_comm, mul_div_cancel₀ _ p.ne'] at near
  have more : η ≤ (NNReal.toReal (E j) + 1) * η := le_mul_of_one_le_left z (by simp)
  have first : R.type L [k + j] X' = R.type L (.range' k (j + 1)) X := by rw [List.range'_1_concat, R.type_append v v' x]
  have second : R'.type L [k + j] Y' = r • R'.type L (.range' k (j + 1)) Y := by rw [List.range'_1_concat, ← R'.type_append w u e, R'.type_congr w' u p y]
  rw [← first, ← second, show NNReal.toReal (E (j + 1)) * η = C * ((NNReal.toReal (E j) + 1) * η) + c ^ j * η by simp only [E]; push_cast; ring]
  refine ties v' w' (pow_pos pos j) (((a j le).2 x).weaken more) (near.weaken more) (by rw [first]; linarith [(a j le).1]) ?_ ?_ (tie.mono ?_ (by linarith))
  · rw [second, Pi.smul_apply, smul_eq_mul]; linarith [mul_le_mul_of_nonneg_left (b j le).1 p.le, mul_div_cancel₀ η p.ne']
  · refine Set.union_subset_union (Set.iUnion₂_subset fun i m => Set.image_subset_iff.2 fun a _ => map_mem (mem_polys a) fun _ _ => ?_) (Set.image_subset_range ..)
    exact (L.tag_arrow ..).trans (ite_eq_right (by grind))
  · exact Set.union_subset (fun _ m => .inl (Set.mem_iUnion₂.2 ⟨k + j, by grind, m⟩)) (Set.union_subset_union_left _ (Set.iUnion₂_mono' fun i m => ⟨i, by grind, le_rfl⟩))

set_option maxHeartbeats 600000 in
theorem Setup.exists_repeats (pos : 0 < (c : ℝ)) (C : NNReal) (k n : ℕ) : ∃ E : NNReal, ∀ ⦃K Φ : Type⦄ [OpField K] [OpField Φ] [Consts K Φ] [Serves K Φ] ⦃Λ : Degrees K Φ⦄
    ⦃L : Layout G A B⦄ ⦃σ : Setup Λ L⦄ ⦃R : Rule A B⦄ ⦃𝓕 T⦄ ⦃η δ : ℝ⦄, R.Bounded C → Lat.Closed 𝓕 → L.arrows (.range' k n) ⊆ T → E * η ≤ δ →
    (∀ᶠ P in 𝓕, σ.Simple R η c C (k + n) P) → ∀ᶠ P : Lat Λ in 𝓕,
      R.Repeats δ c L.levels k n (R.len (P.ops σ.tame σ.arrow)) (P.ops σ.tame σ.arrow).type (P.ops (σ.rings (.Ico k (k + n))).tame (σ.restrictedSymbolValue (.Ico k (k + n)) T)) := by
  choose E peels using Rule.exists_peels pos (2 * C)
  refine ⟨(Finset.range n).sup fun j => c ^ j * (2 + 2 * c) + 4 * ((E j + E (j + 1)) * (((k + n : ℕ) + 1) * (1 + C + c) * (3 * (1 + C + c)))), fun K Φ _ _ _ _ Λ L σ R 𝓕 T η δ b closed arr le simple => ?_⟩
  filter_upwards [simple, (Set.finite_Iio (k + n)).eventually_all.2 fun m _ => (closed.move (σ.J m)).eventually (closed.quot simple)] with P p q j lt
  have z := p.frame.nonneg
  let s := Finset.Ico k (k + n)
  let X := (σ.wild_zero (P := P)).cube
  have f : X.Fits _ _ c C R := σ.wild_zero.fits b p q
  have here : k + j < k + n := by omega
  have mem : k + j ∈ s := by simpa [s]
  have sub : (L.levels (Λ := Φ)).arrows (.range' k n) ⊆ .op '' T := fun _ ⟨m, i, a, e⟩ => ⟨_, arr ⟨m, i, a, rfl⟩, e⟩
  have near {j} (l : k + j ≤ k + n) {T} (sub) := (X.whole l rfl).near (X.whole (k.le_add_right n) rfl) (S := L.levels.plain (k + j)) (R := R) (l := []) (r := c ^ j) (T := T)
    (η := E j * (((k + n : ℕ) + 1) * (1 + C + c) * (3 * (1 + C + c) * η))) X.valid_sum X.valid_sum f.tower.arrows (fun _ => rfl) (fun _ _ => rfl) sub
    (by positivity) (by positivity) (peels j k f.tower.bound l f.peels)
  grw [← Finset.le_sup (Finset.mem_range.2 lt)] at le
  push_cast at le
  have nonneg (j) : 0 ≤ E j * ((k + n + 1) * (1 + C + c) * (3 * (1 + C + c) * η)) := by positivity
  refine ⟨?_, fun U Z e => ?_⟩
  · have := (near (j := j + 1) here (Set.empty_subset _)).len
    rw [σ.ops_tame_eq, R.type_mask (X.valid_word s) (subset_trans (by rintro _ ⟨m, i, h⟩; exact ⟨m, by grind, h⟩) sub), System.subst_image, map_one]
    rw [Rule.type, Pi.smul_apply, Ops.type_one, smul_eq_mul, pow_succ] at this
    push_cast at this
    change _ * (P.pair (σ.rings _).tame).space.len ≤ _ at this
    linarith [mul_le_mul_of_nonneg_left p.le (pow_pos pos j).le, nonneg j, show 0 ≤ c ^ j * η by positivity, mul_le_mul_of_nonneg_left
      (abs_le.1 ((p.tight (.Ico (k + (j + 1)) (k + n)) (by simp +contextual [Finset.subset_iff])).close (σ.rings _).tame).len).1 (mul_pos (pow_pos pos j) pos).le]
  replace near := near here.le (Set.subset_inter (f.peels.arrows _ here) (f.tower.arrows _))
  obtain ⟨⟨_, W, -, w⟩, _, Y, y⟩ := And.intro (R.exists_word (X.valid_word s) (.range' k j)) ((X.word (.Ico (k + j) (k + n))).exists_scale (pow_pos pos j).le)
  rw [Rule.type, ← y.type, ← w] at near
  replace near : Near .univ _ (Y.comap (L.levels.arr (k + j))).type (W.comap (L.levels.arr (k + j))).type :=
    ⟨near.onto.comap _ fun a => ⟨_, List.mem_singleton_self _, a, rfl⟩, by simpa only [Ops.type_one] using near.len⟩
  have same : Z.type = (1 : ℝ) • (W.mask (.op '' T)).type := funext fun p => by
    rw [one_smul, e, σ.ops_tame_eq, R.type_mask (X.valid_word s) (subset_trans (by rintro _ ⟨m, i, h⟩; exact ⟨m, by grind, h⟩) sub), W.type_mask, w]
  rw [Ops.type_comap_smul same, one_smul, show (W.mask (.op '' T)).comap (L.levels.arr (k + j)) = W.comap (L.levels.arr (k + j)) from
    congrArg (Ops.mk _) (funext fun a => Set.indicator_of_mem (sub ⟨_, by simpa, a, rfl⟩) _)]
  rw [Ops.type_comap_smul y.type] at near
  have i : k + j ∈ Finset.Ico (k + j) (k + n) := by simpa
  obtain ⟨x, x'⟩ := p.near (by simp +contextual [Finset.subset_iff]) i (q _ here (Lat.between_lo _))
  have first := Ops.IsHom.near (X := (P.move (σ.J (k + j))).ops σ.tame σ.arrow) (Y := (X.word (.Ico (k + j) (k + n))).comap (L.levels.arr (k + j))) (S := .univ)
    (fun a t v => (σ.pair_hom i a t v).trans (congrArg ((X.pair (.Ico (k + j) (k + n))).act · _) (by simp [X, Cube.op, lt, Wild.cube, L.not_wild]))) x x'
  have move := P.type_move (J := σ.J (k + j)) (x := σ.arrow) (w := 0) σ.tame Set.countable_empty nofun (by simp) (by simpa using fun a => P.mem_ring σ.tame (σ.acts a))
    (by simpa only [Pi.zero_apply, add_zero] using fun a => (P.move _).mem_ring σ.tame (σ.acts a))
  simp only [Pi.zero_apply, add_zero] at move
  rw [move]
  refine ((first.smul (pow_pos pos j).le).trans near).weaken (le_trans ?_ le)
  push_cast; linarith [nonneg (j + 1), show 0 ≤ c ^ j * c * η by positivity]

end FormsAsCovers.Summit.Far.Words
