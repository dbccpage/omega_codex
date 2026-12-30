import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Wild.DeepFamilies

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

namespace FormsAsCovers.Summit.Far.Wild
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand.Variety Filter Topology Words Words.Lat Orders
open Lift.Worlds (Part Family rule ruleOf projections)
open scoped NNReal

variable {K Φ G Arr B J I E ι β : Type} [OpField K] [OpField Φ] [Consts K Φ] [Serves K Φ] {𝒩 : Set Φ} {c C : ℝ≥0}

variable {Γ Ω S : Type} [AddCommGroup Γ] [DecidableEq Γ] [Module ℝ Γ] [Ring Ω] [SetLike S Ω] [AddSubgroupClass S Ω] {𝒜 : Γ → S} [GradedRing 𝒜] {d : ℕ} [NeZero d]
  {𝔸 : RamanujanBound.Axes 𝒜 d} {A : FormsAsCovers.Language.Rich 𝔸} [Fintype B] [DecidableEq B] {Q : Set Site} {Λ : ι → Degrees K Φ} {r r' : ℝ}
  {𝒰 : Ultrafilter (ι × β)} {F : ∀ i, Letters (Lift.Sym A) I E (Λ i) Q} (count : Q.Countable) {b : Blocks Q} {π : Fin 3 ↪ B} {o : I}
  {X Y : ∀ x : ι × β, Lat (Λ x.1)} {T : ι → Part A} {P N N' : ι → B → Part A} {m n : ℕ}

set_option quotPrecheck false
local notation "𝐋" => (layout (K := K) (Φ := Φ) (Arr := Lift.Sym A) (J := J) (I := I) (E := E) (some ∘ π)).levels (Λ := Φ)
local notation "𝐪" => gaugeOf J F b π N

namespace Setting
variable (h : Setting J 𝒩 c C 𝒰 F b π o T)
include h

theorem isBox {f} (x : AreDeep 𝒩 𝒰 X r) (s : Suit J 𝒩 c C 𝒰 F b π f) : IsBox 𝐋 (fun x : ι × β => rule (f x.1) projections) (.op <| .own ·) o 𝒰 c C (Case.spans count b π (cases J F P X)) :=
  Case.isBox count b π h.pos (h.idem ·.1) ⟨r, x.pos, x.len⟩ fun k η p => (x.drops F _ s.1 h.nil (s.2 k) η p).mono fun _ k => k _

local notation "𝐑" P:max => fun x : ι × β => rule (fun k => (P x.1 k : Part A).family.comap (Function.const ι)) (projections (B := B))
local notation "𝐗" X:max => fun x : ι × β => Case.ofLat J ((F x.1).comap (Function.eval x.1)) (rule (fun _ : B => (T x.1).family.comap (Function.const ι)) projections) (X x)

theorem isBox_arrows {f} (x : AreDeep 𝒩 𝒰 X r) (s : Suit J 𝒩 c C 𝒰 F b π f) :
    IsBox (layout (some ∘ π)).levels (fun x : ι × β => rule (f x.1 · |>.comap (Function.const ι)) projections) (.op <| .own ·) o 𝒰 c C (Case.spans count b π (𝐗 X)) :=
  Case.isBox count b π h.pos (h.idem ·.1) ⟨r, x.pos, x.len⟩ fun k η p => (x.drops (J := J) (b := b) (π := π) (fun i => (F i).comap (Function.eval i)) _
    (fun i => (s.1 i).comap (e := Function.const ι)) h.nil (fun η p a => (s.2 k η p a).mono fun _ s m => (s m).mono fun _ k l => (k l).comap fun _ => rfl) η p).mono fun _ k => k _

theorem tendsto_len (x : AreDeep 𝒩 𝒰 X r) {t} (l : t ⊆ Finset.range n) : Tendsto (Case.spans count b π (𝐗 X) t · |>.space.len) 𝒰 (𝓝 r) :=
  (zero_add r ▸ Tendsto.add (((h.isBox_arrows count x h.suits).peeling n).len t l) x.len).congr fun i =>
    (congrArg₂ (· - · + _) Ops.type_one (Ops.type_one.trans (X i).len_bot)).trans (sub_add_cancel ..)

theorem alike_rank (x : AreDeep 𝒩 𝒰 X r) (y) : Alike 𝒰 (Case.spans count b π (𝐗 X) (.range n) · |>.type (.image y)) fun i => ‖FreeRing.lift (((𝐗 X) i).values b π n) y‖ * r := by
  refine (x.rank count (fun i => (F i).comap (Function.eval i)) (fun i => rule (fun _ : B => (T i).family.comap (Function.const ι)) projections) y).trans
    (squeeze_zero_norm (fun i => ?_) (tendsto_iff_norm_sub_tendsto_zero.1 (h.tendsto_len count (n := n) x le_rfl)))
  rw [Pi.sub_apply, ← mul_sub, norm_mul, norm_norm]
  exact mul_le_of_le_one_left (norm_nonneg _) (by simpa using rank_mul_le_right (FreeRing.lift (((𝐗 X) i).values b π n) y) 1)

theorem nullWords_settled (x : AreDeep 𝒩 𝒰 X r) (s : Suits J 𝒩 c C 𝒰 F b π N) (n) :
    Settled Φ (layout (some ∘ π)).levels (𝐑 N) (𝐑 fun i _ => T i) π (.op <| .own ·) o 𝒰 c C (Case.spans count b π (𝐗 X)) (Case.own b π (𝐗 X)) n
      ((fun t (x : ι × β) => renamed (Function.eval x.1) (t x)) '' Lift.Worlds.goodTypes (fun x : ι × β => (T x.1).D) 𝒰.toFilter) := by
  have first := h.isBox_arrows count x s; have second := h.isBox_arrows count x h.suits
  beta_reduce at first second
  refine ⟨⟨Case.generic count b π (fun _ => rfl) (x.rank count (fun i => (F i).comap (Function.eval i)) fun i => rule (fun _ : B => (T i).family.comap (Function.const ι)) projections)⟩,
    deepLattice_layout π, first, second, (Lift.Worlds.rule_continues (projections (B := B)) (𝒰 := 𝒰) Prod.fst h.zero :), fun t l m i => ?_⟩
  let Z (x : ι × β) := letI σ := (F x.1).setup J b (some ∘ π); (X x).ops (σ.rings t).tame (σ.x <| .arr m ·)
  refine ⟨(Z · |>.type), mem_goodTypes (Z := Z) (fun η p => (x.mostly _ (h.good t m i η p) :)) (h.tendsto_len count x l), funext fun x => ?_⟩
  beta_reduce
  rw [← Ops.comap_type, Case.spans, word_arrows count _ _ _ i]; rfl

omit h in
theorem _root_.FormsAsCovers.Summit.Far.Wild.HasStandardCoranks.latest (k : HasStandardCoranks J 𝒰 F b π N T X m n) :
    Latest (layout (some ∘ π)).levels (𝐑 N) (𝐑 fun i _ => T i) (Case.spans count b π (𝐗 X)) m n 𝒰 := fun y => (sub_self (0 : ℝ) ▸ Tendsto.sub (k 0) (k y)).congr fun x =>
  (sub_sub_sub_comm ..).trans (congrArg₂ (· - ·) (step_eq count (N := N) (P := N) y x.1 _ (X x)) (step_eq count (N := N) (P := fun i _ => T i) y x.1 _ (X x))).symm

include count

theorem same (x : AreDeep 𝒩 𝒰 X r) (y : AreDeep 𝒩 𝒰 Y r') (s : Suits J 𝒩 c C 𝒰 F b π N) (lt : m < n) (p : ∀ k < m, HasStandardCoranks J 𝒰 F b π N T X k n)
    (q : ∀ k < m, HasStandardCoranks J 𝒰 F b π N T Y k n) (z) : Alike 𝒰 (fun x => 𝐪 (fun i _ => T i) m n z x.1 (X x)) fun x => r / r' * 𝐪 (fun i _ => T i) m n z x.1 (Y x) := by
  have u := h.alike_rank count (n := n) x; have v := h.alike_rank count (n := n) y
  obtain ⟨a, a'⟩ := And.intro (h.nullWords_settled count x s n) (h.nullWords_settled count y s n)
  have k := a.same a' (div_pos x.pos y.pos) (fun z => (u z).trans (by
    have := ((v z).mul (r / r')).symm
    simp only [mul_left_comm (r / r') ‖_‖, div_mul_cancel₀ r y.pos.ne'] at this; exact this)) lt
  have sub {f g f' g' : ι × β → ℝ} (a : Alike 𝒰 f g) (b : Alike 𝒰 f' g') : Alike 𝒰 (fun x => f x - f' x) fun x => g x - g' x :=
    (sub_self (0 : ℝ) ▸ Tendsto.sub a b).congr fun _ => sub_sub_sub_comm ..
  have key z : Alike 𝒰 (fun x => 𝐪 (fun i _ => T i) m n 0 x.1 (X x) - 𝐪 (fun i _ => T i) m n z x.1 (X x))
      fun x => r / r' * (𝐪 (fun i _ => T i) m n 0 x.1 (Y x) - 𝐪 (fun i _ => T i) m n z x.1 (Y x)) :=
    (((a.next lt (a.alike lt.le fun k l => (p k l).latest count) z).trans (k _)).trans ((a'.next lt (a'.alike lt.le fun k l => (q k l).latest count) _).mul _).symm).congr
      fun x => congrArg₂ (· - r / r' * ·) (step_eq count (N := N) (P := fun i _ => T i) z x.1 _ (X x)) (step_eq count (N := N) (P := fun i _ => T i) z x.1 _ (Y x))
  have one i W : 𝐪 (fun i _ => T i) m n 1 i W = 0 := by rw [gaugeOf_def, copyCorank_def, map_one, sub_self]
  simpa only [one, ← mul_sub, sub_zero, sub_sub_cancel] using sub (key 1) (key z)

variable {l : ι → Filter β} {W : ∀ i, β → Lat (Λ i)} (late : ∀ ⦃p : ι → β → Prop⦄, (∀ i, ∀ᶠ a in l i, p i a) → ∀ᶠ x : ι × β in 𝒰, p x.1 x.2)
  (deep : ∀ i, ∃ m, Tendsto (W i) (l i) (deepTameLattices 𝒩 (Λ i) m)) (r0 : 0 < r) (len : Tendsto (fun x : ι × β => (W x.1 x.2).base.space.len) 𝒰 (𝓝 r))
  (s : Suits J 𝒩 c C 𝒰 F b π N) (mean : ∀ i k V Z, 2 * (T i).family.c V Z ≤ (N i k).family.c V Z + (N' i k).family.c V Z)
  (faint : ∀ i m k, ∀ P ∈ ({N, N'} : Set _), IsFaint (l i) (W i) ((F i).value (J := J) b <| .arr m ·) (T i).family (P i k).family)
include late deep r0 len s mean faint

theorem latest (lt : m < n) : HasStandardCoranks J 𝒰 F b π N T (fun x => W x.1 x.2) m n := by
  have t i := (((F i).setup J b (some ∘ π)).rings (.range n)).tame
  have valid {i} {W : Lat (Λ i)} (c : W.Cell) := c.valid (L := 𝐋) (t i) (commute_of_tag_ne_zero ((F i).setup J b (some ∘ π)) (.range n))
  have tight i η (p : 0 < η) := (isDeep_deepTameLattices.comp (deep i).choose_spec).tight (t i) p
  have all : AreDeep 𝒩 𝒰 (fun x => W x.1 x.2) r := ⟨fun _ k => late fun i => (deep i).choose_spec.eventually (k i _), r0, len⟩
  have short : ∀ᶠ x : ι × β in 𝒰, (whole (W x.1 x.2)).len ≤ r + 1 := len.eventually_le_const (lt_add_one r)
  let Key m := ∀ y, ∀ ε > 0, ∀ δ : ι → ℝ, (∀ i, 0 < δ i) → ∀ᶠ x : ι × β in 𝒰, ∀ c : (W x.1 x.2).Cell, |𝐪 N m n y x.1 c.lat - 𝐪 (fun i _ => T i) m n y x.1 c.lat| ≤ ε * c.len + δ x.1
  have pass {m} (key : Key m) : HasStandardCoranks J 𝒰 F b π N T (fun x => W x.1 x.2) m n := fun y => by
    simpa only [one_mul, gaugeOf_whole] using alike_of_close (u := fun _ => 1) (D := fun _ => 1) (fun _ => one_pos) (by simp) (short.mono fun _ => (one_mul _).trans_le)
      fun ε p δ q => (key y ε p δ q).mono fun _ h => h (whole _)
  refine pass ?_
  induction m using Nat.strong_induction_on with | _ m ih => ?_
  intro y ε p δ δ0
  have crude (η : ι → ℝ) (p : ∀ i, 0 < η i) : ∀ᶠ x : ι × β in 𝒰, ∀ c : (W x.1 x.2).Cell, 𝐪 (fun i _ => T i) m n y x.1 c.lat ∈ Set.Icc 0 (C * C ^ m * (η x.1 + c.len)) :=
    (late fun i => tight i _ (p i)).mono fun x k c => by
      rw [gaugeOf_cell]
      exact (copyCorank_mem _ (valid c)).imp_right (le_trans · (mul_le_mul (by grw [(s.1 _).le, (h.suits.1 _).le, List.length_range]) (c.len_le _ (η := ⟨_, (p _).le⟩) k)
        ENNReal.toReal_nonneg (by positivity)))
  obtain ⟨ρ, ⟨ρ0, -⟩, (lim : Tendsto ..)⟩ := (isCompact_Icc (a := 0) (b := C * C ^ m * (1 + (r + 1)))).ultrafilter_le_nhds' (𝒰.map fun x : ι × β => 𝐪 (fun i _ => T i) m n y x.1 (W x.1 x.2)) <|
    Ultrafilter.mem_map.2 <| ((crude 1 fun _ => one_pos).and short).mono fun x k => by
      have l := k.1 (whole _)
      rw [gaugeOf_whole] at l
      exact ⟨l.1, l.2.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl k.2) (by positivity))⟩
  have bound P (i : P ∈ ({N, N'} : Set _)) j := Faint.bounds_rule (L := 𝐋) (R := ruleOf (N j) projections) (l := .range m) (m := m) (y := atLevel j y) (W := W j) (t j)
    (acts_sup_ring_univ _ _) (commute_of_tag_ne_zero _ _) (fun η p => tight j η p) (by simp) (fun k => by simpa only [apply_range_arr_of_lt _ lt] using! faint j m k P i) (f₀ := fun _ : B => (T j).family)
    (f := (P j · |>.family)) projections _ (half_pos (δ0 j))
  choose η η0 first second small using fun j => ((bound N (.inl rfl) j).and ((bound N' (.inr rfl) j).and (eventually_le_nhds (half_pos (δ0 j))))).exists_gt
  have (x : ι × β) : Nonempty (W x.1 x.2).Cell := ⟨whole _⟩
  have linear := eventually_linear (len := fun x (c : (W x.1 x.2).Cell) => c.len) (ρ := 1 / r * ρ) (by positivity) (by positivity) (half_pos p) η0 (fun _ _ => ENNReal.toReal_nonneg) crude
    fun η c η0 large => by
      have u (x : ι × β) : (max (η x.1) (c x).len)⁻¹ ∈ Set.Ioc 0 (η x.1)⁻¹ := ⟨inv_pos.2 (lt_max_of_lt_left (η0 _)), inv_anti₀ (η0 _) (le_max_left ..)⟩
      have d : AreDeep 𝒩 𝒰 (fun x => scaledLat (c x).lat (max (η x.1) (c x).len)⁻¹) 1 := ⟨fun _ k =>
        (late fun i => (deep i).choose_spec.eventually (eventually_cell ⟨_, (inv_pos.2 (η0 i)).le⟩ (k i _))).mono fun x k => k _ _ (u x), one_pos,
          tendsto_nhds_of_eventually_eq <| large.mono fun x l => by rw [len_cell _ (u x).1.le, max_eq_right l, inv_mul_cancel₀ ((η0 _).trans_le l).ne']⟩
      have k := h.same count d all s lt (fun k l y => by
        simpa only [gaugeOf_scaled _ _ _ (u _).1] using alike_of_close η0 (Set.Ioc_subset_Icc_self <| u ·)
          (.of_forall fun x => inv_mul_le_one_of_le₀ (le_max_right _ (c x).len) (inv_pos.1 (u x).1).le) fun ε p δ q => (ih k l (l.trans lt) y ε p δ q).mono fun x h => h (c x))
        (fun k l => pass (ih k l (l.trans lt))) y
      simpa only [Pi.sub_apply, sub_add_cancel, zero_add, gaugeOf_scaled _ _ _ (u _).1] using Tendsto.add k (lim.const_mul (1 / r))
  filter_upwards [linear, late first, late second] with x linear first second c
  have le c := (gaugeOf_cell y x.1 c).ge.trans (c := (1 / r * ρ + ε / 2) * c.len + η x.1) ((sub_le_iff_le_add.1 (abs_le.1 (linear c)).2).trans_eq (by ring))
  have a := (gaugeOf_cell y x.1 c).trans_le (first _ (by positivity) le c); have a' := (gaugeOf_cell y x.1 c).trans_le (second _ (by positivity) le c)
  have : 2 * 𝐪 (fun i _ => T i) m n y x.1 c.lat ≤ 𝐪 N m n y x.1 c.lat + 𝐪 N' m n y x.1 c.lat := by
    rw [gaugeOf_cell, gaugeOf_cell, gaugeOf_cell, copyCorank_sum (fun _ : B => (T x.1).family) _ (valid c), copyCorank_sum (N x.1 · |>.family) _ (valid c),
      copyCorank_sum (N' x.1 · |>.family) _ (valid c), Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun k _ => partGauge_mean (mean _ k) (valid c)
  refine abs_le.2 ⟨?_, ?_⟩ <;> linarith only [a, a', this, abs_le.1 (linear c), small x.1]

omit s mean faint in
theorem dominates [RamanujanBound.IsHard (lin K)] (P : ι → RuleTriple A π) (suits : ∀ R ∈ ({(P · |>.far), (P · |>.both), fun i k => ((P i).null k).family} : Set (ι → B → Lengths A)), Suit J 𝒩 c C 𝒰 F b π R)
    (mean : ∀ i k V Z, 2 * (T i).family.c V Z ≤ ((P i).null k).family.c V Z + (N' i k).family.c V Z)
    (faint : ∀ i m k, ∀ R ∈ ({(P · |>.null), N'} : Set _), IsFaint (l i) (W i) ((F i).value (J := J) b <| .arr m ·) (T i).family (R i k).family) {𝒲}
    (limit : ∀ a, ∀ ε > 0, ∀ᶠ n in hyperfilter ℕ, ∀ᶠ x : ι × β in 𝒰, |(rule (P x.1).far projections).type 𝐋 (.range n) (spanned J F b π n x.1 (W x.1 x.2))
      (.image (FreeRing.map (.op <| .own ·) a)) / (c ^ n * (W x.1 x.2).base.space.len) - rank 𝒲 a| ≤ ε) (k : Site) :
    Dominates (meanRank 𝒲) o (gens {a | Lies {k}ᶜ a} False ({k}ᶜ ×ˢ {z | z.1 ∈ ({0, 1} : Set _)})) k (1, ·) (0, ·) := by
  have all : AreDeep 𝒩 𝒰 (fun x => W x.1 x.2) r := ⟨fun _ k => late fun i => (deep i).choose_spec.eventually (k i _), r0, len⟩
  obtain ⟨far, both, null⟩ := And.intro (suits _ (.inl rfl)) (And.intro (suits _ (.inr (.inl rfl))) (suits _ (.inr (.inr rfl))))
  have box := h.isBox count (P := (P · |>.null)) all both
  refine box.dominates box (deepLattice_layout π) (fun i => Lift.Worlds.rule_raises (layout_plain π) (P i.1).far_eq (P i.1).below)
    (h.isBox count all far).peeling (fun n => box.valid (.range n)) (fun n => ⟨.of_forall fun _ => .refl, by simpa using (box.peeling n).len _ le_rfl⟩)
    (fun _ _ => ⟨1, one_pos, fun _ => .of_forall fun _ => by rw [one_smul]; exact Onto.refl.weaken (by positivity)⟩) (fun n _ Y e => ?_)
    (fun a ε p => (limit a ε p).mono fun n h => h.mono fun i h => by rw [spans_eq]; rwa [← Lat.len_bot] at h) k
  exact (h.nullWords_settled count all null n).looksStandard (h.isBox_arrows count all both)
    (fun i _ => Lift.Worlds.rule_main (layout_plain π) fun k n => congrArg (Family.comap _) ((P i.1).null_eq (Equiv.swap 0 2 k) (by revert k; decide)))
    (fun _ _ _ _ v => ⟨_, Lift.Worlds.rule_cuts (layout_plain π) v _, .refl⟩)
    (fun m lt => (h.latest count late deep r0 len null mean faint lt).latest count)
    (fun x => (Y x).comap (Sym.arrows (Function.eval x.1))) fun x => by rw [Ops.comap_type, e]; beta_reduce; rw [spans_eq]; exact (type_arrows ..).symm

end Setting
end FormsAsCovers.Summit.Far.Wild
