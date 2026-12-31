import Mathlib
noncomputable section
open scoped Classical Pointwise
open Topology Filter Function
namespace ArtinAllFields.Cx.Ind
variable {Y Q G R W ι : Type} [CommRing R] [AddCommGroup W] [Module R W]

def comb (e : ι → Y → R) : (ι →₀ W) →ₗ[R] Y → W := Finsupp.lsum R fun k => .pi fun y => e k y • .id

@[simp] theorem comb_single (e : ι → Y → R) (k) (w : W) : comb e (.single k w) = (e k · • w) := Finsupp.lsum_single ..

theorem comb_apply (e : ι → Y → R) (w : ι →₀ W) (y) : comb e w y = ∑ k ∈ w.support, e k y • w k := Finset.sum_apply ..

structure Step (q : Y → Q) (Z₀ : Set Y) (f : Y → W) : Prop where
  const : ∀ x y, q x = q y → f x = f y
  fin : (q '' support f).Finite
  zero : ∀ y ∈ Z₀, f y = 0

theorem tree (q : ℕ → Y → Q) (mono : ∀ m n, m ≤ n → ∀ x y, q n x = q n y → q m x = q m y)
    (fin : ∀ m n T, (q m '' T).Finite → (q n '' T).Finite) (Z₀ Z : Set Y) :
    ∃ (B : Set Y) (l : B → ℕ), (∀ k : B, ∀ y ∈ Z₀, q (l k) y ≠ q (l k) k) ∧ ∀ (W : Type) [AddCommGroup W] [Module R W],
      let e (k : B) (y) : R := if q (l k) y = q (l k) k then 1 else 0
      (∀ w : B →₀ W, (∀ y ∈ Z, comb e w y = 0) → w = 0) ∧ ∀ n (f : Y → W), Step (q n) Z₀ f → ∃ w, ∀ y ∈ Z, comb e w y = f y := by
  obtain ⟨_, _⟩ := exists_wellFoundedLT Y
  let P (n y) := y ∈ Z ∧ ∀ x, q n x = q n y → x ∉ Z₀ ∧ (x ∈ Z → y ≤ x)
  have un {n x y} (a : P n x) (b : P n y) (e : q n x = q n y) : x = y := le_antisymm ((a.2 y e.symm).2 b.1) ((b.2 x e).2 a.1)
  let B := {y | ∃ n, P n y}
  obtain ⟨l, hl⟩ : ∃ l : B → ℕ, ∀ (k : B) n, P n k ↔ l k ≤ n := ⟨fun k => Nat.find k.2, fun k n =>
    ⟨Nat.find_min' k.2, fun h => ⟨(Nat.find_spec k.2).1, fun x e => (Nat.find_spec k.2).2 x (mono _ _ h _ _ e)⟩⟩⟩
  have pl (k) := (hl k _).2 le_rfl
  refine ⟨B, l, fun k y m e => ((pl k).2 y e).1 m, ?_⟩
  intro W _ _ e
  refine ⟨fun w h => Finsupp.ext fun k => ?_, ?_⟩
  · induction k using WellFoundedLT.induction with | _ k ih
    have := h k (pl k).1
    rw [comb_apply, Finset.sum_eq_single k _ (by simp +contextual)] at this
    · simpa [e] using this
    intro j _ ne
    simpa [e] using fun a => ih j (lt_of_le_of_ne (((pl j).2 k a).2 (pl k).1) ne)
  have key (n) (f : Y → W) (s : Step (q n) Z₀ f) (z : ∀ k, l k < n → f k = 0) : ∃ w, ∀ y ∈ Z, comb e w y = f y := by
    have F : {k : B | l k = n ∧ f k ≠ 0}.Finite := .of_injOn (f := fun k : B => q n k) (fun k m => Set.mem_image_of_mem (q n) m.2)
      (fun j a k b e => Subtype.ext (un ((hl _ _).2 a.1.le) ((hl _ _).2 b.1.le) e)) s.fin
    refine ⟨∑ k ∈ F.toFinset, .single k (f k), fun y m => ?_⟩
    rw [map_sum, Finset.sum_apply, Finset.sum_congr rfl (g := fun k : B => if q n y = q n k then f y else 0) fun k m => by
      simp only [comb_single, e, (F.mem_toFinset.1 m).1]
      split_ifs with h
      exacts [by rw [one_smul, s.const _ _ h], zero_smul _ _]]
    by_cases f0 : f y = 0
    · simp [f0]
    obtain ⟨x, ⟨xZ, xy⟩, min⟩ := wellFounded_lt.has_min {x ∈ Z | q n y = q n x} ⟨y, m, rfl⟩
    have px : P n x := ⟨xZ, fun t h => ⟨fun m => f0 ((s.const _ _ (xy.trans h.symm)).trans (s.zero t m)),
      fun m => not_lt.1 (min t ⟨m, xy.trans h.symm⟩)⟩⟩
    rw [s.const _ _ xy] at f0
    let k : B := ⟨x, n, px⟩
    rw [Finset.sum_eq_single_of_mem k (F.mem_toFinset.2 ⟨le_antisymm ((hl k _).1 px) (not_lt.1 (mt (z k) f0)), f0⟩), if_pos xy]
    exact fun j m ne => if_neg fun h => ne (Subtype.ext (un ((hl _ _).2 (F.mem_toFinset.1 m).1.le) px (h.symm.trans xy)))
  intro n
  induction n with
  | zero => exact fun f s => key 0 f s (by simp)
  | succ n ih =>
    intro f s
    obtain ⟨g, g₁, g₂⟩ : ∃ g : Q → W, (∀ y, P n y → g (q n y) = f y) ∧ ∀ c, g c ≠ 0 → ∃ y, P n y ∧ q n y = c := by
      refine ⟨fun c => if h : ∃ y, P n y ∧ q n y = c then f h.choose else 0, fun y h => ?_, fun c h => by_contra fun k => h (dif_neg k)⟩
      have k : ∃ x, P n x ∧ q n x = q n y := ⟨y, h, rfl⟩
      exact (dif_pos k).trans (congrArg f (un k.choose_spec.1 h k.choose_spec.2))
    have t : Step (q n) Z₀ (g ∘ q n) := ⟨fun _ _ => congrArg g, (fin _ n _ s.fin).subset (Set.forall_mem_image.2 fun x h =>
      (g₂ _ h).imp fun y k => ⟨by rwa [mem_support, ← g₁ y k.1, k.2], k.2⟩),
      fun x m => by_contra fun h => (g₂ _ h).elim fun y k => (k.1.2 x k.2.symm).1 m⟩
    obtain ⟨u, hu⟩ := ih _ t
    obtain ⟨w, hw⟩ := key (n + 1) (f - g ∘ q n) ⟨fun x y h => congrArg₂ Sub.sub (s.const x y h) (t.const x y (mono _ _ n.le_succ _ _ h)),
      (s.fin.union (fin _ _ _ t.fin)).subset ((Set.image_mono (support_sub _ _)).trans (Set.image_union ..).le),
      fun y m => sub_eq_zero.2 ((s.zero y m).trans (t.zero y m).symm)⟩ fun k h => sub_eq_zero.2 (g₁ k ((hl _ _).2 (by omega))).symm
    exact ⟨w + u, fun y m => by simp [hu y m, hw y m]⟩

variable [Group G] [TopologicalSpace G] {H : Subgroup G}

structure Tower (U : ℕ → Subgroup G) : Prop where
  anti : Antitone U
  isOpen : ∀ n, IsOpen (U n : Set G)
  isCompact : ∀ n, IsCompact (U n : Set G)
  small : ∀ V ∈ 𝓝 (1 : G), ∃ n, ∀ u ∈ U n, u ∈ V

variable (H) in
structure IsSec (σ : G → G) : Prop where
  cont : Continuous σ
  mem : ∀ a, (σ a)⁻¹ * a ∈ H
  inv : ∀ a, ∀ h ∈ H, σ (a * h) = σ a

structure IsInd (χ : H →* Rˣ) (f : G → W) : Prop where
  eqv : ∀ a (h : H), f (a * h) = χ h • f a
  lc : IsLocallyConstant f
  cpt : ∃ C, IsCompact C ∧ ∀ a, f a ≠ 0 → ∃ h : H, a * h ∈ C

variable [IsTopologicalGroup G] {U : ℕ → Subgroup G} {χ : H →* Rˣ} {f : G → W}

theorem exists_tower [FirstCountableTopology G] [TotallyDisconnectedSpace G] (K : Subgroup G) (o : IsOpen (K : Set G))
    (c : IsCompact (K : Set G)) : ∃ U : ℕ → Subgroup G, Tower U := by
  have : CompactSpace K := isCompact_iff_compactSpace.1 c
  have b : (𝓝 (1 : G)).HasBasis (fun U : Subgroup G => IsOpen (U : Set G) ∧ IsCompact (U : Set G)) (↑) := by
    refine ⟨fun V => ⟨fun h => ?_, fun ⟨U, h, le⟩ => mem_of_superset (h.1.mem_nhds U.one_mem) le⟩⟩
    obtain ⟨V, le, oV, m⟩ := mem_nhds_iff.1 h
    obtain ⟨U, h⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one (G := K) (oV.preimage continuous_subtype_val) m
    exact ⟨U.toSubgroup.map K.subtype, ⟨o.isOpenMap_subtype_val _ U.isOpen, U.isClosed.isCompact.image continuous_subtype_val⟩,
      (Set.image_subset_iff.2 h).trans le⟩
  obtain ⟨U, h, b⟩ := b.exists_antitone_subbasis
  exact ⟨U, fun _ _ l => b.antitone l, fun n => (h n).1, fun n => (h n).2, fun _ => b.mem_iff.1⟩

theorem lc_of_smooth {f : G → Y} (h : ∀ᶠ x in 𝓝 1, ∀ a, f (x * a) = f a) : IsLocallyConstant f :=
  (IsLocallyConstant.iff_eventually_eq f).2 fun a => by rw [← map_mul_right_nhds_one a]; exact h.mono fun _ h => h a

theorem Tower.nhds (t : Tower U) (n : ℕ) : ∀ᶠ x in 𝓝 1, x ∈ U n := (t.isOpen n).mem_nhds (one_mem _)

theorem Tower.balls (t : Tower U) (H : Subgroup G) : ∃ q : ℕ → G → Set G, (∀ n a b, q n a = q n b ↔ ∃ u ∈ U n, ∃ h ∈ H, b = u * a * h) ∧
    (∀ m n, m ≤ n → ∀ x y, q n x = q n y → q m x = q m y) ∧ (∀ n, ∀ u ∈ U n, ∀ a, q n (u * a) = q n a) ∧ ∀ n, ∀ h ∈ H, ∀ a, q n (a * h) = q n a := by
  obtain ⟨q, h⟩ : ∃ q : ℕ → G → Set G, ∀ n a b, q n a = q n b ↔ ∃ u ∈ U n, ∃ h ∈ H, b = u * a * h :=
    ⟨fun n a => DoubleCoset.doubleCoset a (U n) H, fun _ _ _ => DoubleCoset.rel_iff⟩
  exact ⟨q, h, fun m n l x y e => (h ..).2 (((h ..).1 e).imp fun _ k => ⟨t.anti l k.1, k.2⟩),
    fun n u m a => ((h ..).2 ⟨u, m, 1, one_mem _, by simp⟩).symm, fun n u m a => ((h ..).2 ⟨1, one_mem _, u, m, by simp⟩).symm⟩

theorem Tower.exists_sec (t : Tower U) (cl : IsClosed (H : Set G)) : ∃ σ, IsSec H σ := by
  obtain ⟨q, iff, mono, left, right⟩ := t.balls H
  let r (a : G) (n : ℕ) : G := n.rec (Classical.epsilon (q 0 · = q 0 a)) fun n g => Classical.epsilon fun x => q (n + 1) x = q (n + 1) a ∧ x / g ∈ U n
  have ex {n a g} (e : q n g = q n a) : ∃ h ∈ H, a * h / g ∈ U n := by
    obtain ⟨u, m, h, k, rfl⟩ := (iff ..).1 e
    exact ⟨h⁻¹, inv_mem k, by simpa⟩
  have step {n a} (e : q n (r a n) = q n a) : q (n + 1) (r a (n + 1)) = q (n + 1) a ∧ r a (n + 1) / r a n ∈ U n :=
    Classical.epsilon_spec (p := fun x => q (n + 1) x = q (n + 1) a ∧ x / r a n ∈ U n) ((ex e).elim fun h k => ⟨_, right _ h k.1 a, k.2⟩)
  have rq (a) (n : ℕ) : q n (r a n) = q n a := n.rec (Classical.epsilon_spec (p := (q 0 · = q 0 a)) ⟨a, rfl⟩) fun _ e => (step e).1
  have inv {n a b} (e : q n a = q n b) : r a n = r b n := by
    induction n with
    | zero => exact congr(Classical.epsilon (q 0 · = $e))
    | succ n ih => exact congr(Classical.epsilon fun x => q (n + 1) x = $e ∧ x / $(ih (mono _ _ n.le_succ _ _ e)) ∈ U n)
  clear_value r
  let D (a n) := {x | x / r a n ∈ U n ∧ x⁻¹ * a ∈ H}
  have ne (a) : (⋂ n, D a n).Nonempty := by
    have c : IsClosed {x | x⁻¹ * a ∈ H} := cl.preimage (f := (·⁻¹ * a)) (by fun_prop)
    exact IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed _ (fun n x h => ⟨by simpa using mul_mem (t.anti n.le_succ h.1) (step (rq a n)).2, h.2⟩)
      (fun n => (ex (rq a n)).elim fun h k => ⟨_, k.2, by simpa using k.1⟩)
      (((Homeomorph.divRight _).isCompact_preimage.2 (t.isCompact 0)).inter_right c)
      fun n => (((U n).isClosed_of_isOpen (t.isOpen n)).preimage (Homeomorph.divRight _).continuous).inter c
  let σ (a) := Classical.epsilon (· ∈ ⋂ n, D a n)
  have hσ (a) : ∀ n, σ a ∈ D a n := Set.mem_iInter.1 (Classical.epsilon_spec (ne a))
  refine ⟨σ, continuous_iff_continuousAt.2 fun a V m => ?_, fun a => (hσ a 0).2, fun a h m => ?_⟩
  · rw [← map_mul_right_nhds_one] at m ⊢
    obtain ⟨n, h⟩ := t.small _ m
    refine (t.nhds n).mono fun u m => ?_
    have := h _ (div_mem (hσ (u * a) n).1 (hσ a n).1)
    simpa [inv (left n u m a)] using this
  · simp only [σ, D, inv (right _ h m a), ← mul_assoc, mul_mem_cancel_right m]

theorem IsInd.smooth (i : IsInd χ f) : ∀ᶠ x in 𝓝 1, ∀ a, f (x * a) = f a := by
  obtain ⟨C, c, s⟩ := i.cpt
  have : ∀ᶠ x in 𝓝 1, ∀ a ∈ C, f (x * a) - f a = 0 := c.eventually_forall_of_forall_eventually fun a _ => by
    simpa using ((i.lc.comp_continuous continuous_mul).sub (i.lc.comp_continuous continuous_snd)).eventually_eq (1, a)
  replace : ∀ᶠ x in 𝓝 1, ∀ a, f a ≠ 0 → f (x * a) = f a := this.mono fun x e a n => (s a n).elim fun h m => by
    simpa [sub_eq_zero, ← mul_assoc, i.eqv] using e _ m
  filter_upwards [this, (continuous_inv.tendsto' (1 : G) 1 inv_one).eventually this] with x h k a
  have := k (x * a)
  rw [inv_mul_cancel_left] at this
  grind

theorem IsSec.exists_unit {σ} (s : IsSec H σ) (lc : IsLocallyConstant χ) :
    ∃ u : G → Rˣ, IsLocallyConstant u ∧ (∀ a (h : H), u (a * h) = χ h * u a) ∧ ∀ a, σ a = a → u a = 1 := by
  refine ⟨fun a => χ ⟨_, s.mem a⟩, lc.comp_continuous ((s.cont.inv.mul continuous_id).subtype_mk _), fun a h => ?_,
    fun a e => (congrArg χ (by simp [e])).trans χ.map_one⟩
  rw [mul_comm (χ h), ← map_mul]
  exact congrArg χ (Subtype.ext (by simp [s.inv a h h.2, mul_assoc]))

theorem IsInd.split (i : IsInd χ f) (t : Tower U) {Z Z' : Set G} (cl : IsClosed Z) (cl' : IsClosed Z') (st : ∀ a ∈ Z, ∀ h : H, a * h ∈ Z)
    (st' : ∀ a ∈ Z', ∀ h : H, a * h ∈ Z') (z : ∀ a ∈ Z, a ∈ Z' → f a = 0) : ∃ g, IsInd χ g ∧ (∀ a ∈ Z, g a = 0) ∧ ∀ a ∈ Z', g a = f a := by
  obtain ⟨C, c, s⟩ := i.cpt
  obtain ⟨V, m, le⟩ := compact_open_separated_mul_left (c.inter_right (cl.inter (i.lc.isOpen_fiber 0).isClosed_compl)) cl'.isOpen_compl
    fun a h k => h.2.2 (z a h.2.1 k)
  obtain ⟨n, hn⟩ := t.small V m
  obtain ⟨q, iff, -, left, right⟩ := t.balls H
  refine ⟨fun a => if ∃ b ∈ Z', q n a = q n b then f a else 0, ⟨fun a h => by simp [right n h h.2, i.eqv],
    (lc_of_smooth ((t.nhds n).mono (left n))).comp₂ i.lc fun c w => if ∃ b ∈ Z', c = q n b then w else 0,
    C, c, fun a n => s a fun h => n (by simp [h])⟩, fun a m => ite_eq_right_iff.2 ?_, fun a m => if_pos ⟨a, m, rfl⟩⟩
  rintro ⟨b, mb, e⟩
  obtain ⟨u, mu, h, mh, rfl⟩ := (iff ..).1 e
  by_contra n
  obtain ⟨k, mk⟩ := s a n
  exact le (Set.mul_mem_mul (hn u mu) ⟨mk, st a m k, by simpa [i.eqv, smul_eq_zero_iff_eq]⟩) (by simpa [mul_assoc] using st' _ mb (⟨h, mh⟩⁻¹ * k))

theorem Tower.exists_basis (t : Tower U) (cl : IsClosed (H : Set G)) (lc : IsLocallyConstant χ) (Z₀ Z : Set G) :
    ∃ (ι : Type) (e : ι → G → R), (∀ k, IsInd χ (e k)) ∧ (∀ k, ∀ a ∈ Z₀, e k a = 0) ∧ ∀ (W : Type) [AddCommGroup W] [Module R W],
      (∀ w : ι →₀ W, (∀ a ∈ Z, comb e w a = 0) → w = 0) ∧ ∀ f : G → W, IsInd χ f → (∀ a ∈ Z₀, f a = 0) → ∃ w, ∀ a ∈ Z, comb e w a = f a := by
  obtain ⟨u, lu, eu, -⟩ := (t.exists_sec cl).choose_spec.exists_unit lc
  obtain ⟨q, iff, mono, left, right⟩ := t.balls H
  have lq (n) := lc_of_smooth ((t.nhds n).mono (left n))
  have fin (n) {T : Set G} : (∃ C, IsCompact C ∧ ∀ a ∈ T, ∃ h : H, a * h ∈ C) → (q n '' T).Finite := fun ⟨C, c, s⟩ =>
    have := isCompact_iff_compactSpace.1 c
    ((lq n).comp_continuous (continuous_subtype_val (p := (· ∈ C)))).range_finite.subset
      (Set.forall_mem_image.2 fun a m => (s a m).elim fun h k => ⟨⟨_, k⟩, right n h h.2 a⟩)
  have ball (n b) : ∃ C, IsCompact C ∧ ∀ a ∈ {a | q n a = q n b}, ∃ h : H, a * h ∈ C := by
    refine ⟨_, (t.isCompact n).mul (isCompact_singleton (x := b)), fun a e => ?_⟩
    obtain ⟨u, m, h, k, rfl⟩ := (iff ..).1 (Eq.symm e)
    exact ⟨⟨h, k⟩⁻¹, by simpa⟩
  obtain ⟨B, l, z, h⟩ := tree (R := R) q mono (fun m n T F => (F.biUnion (t := fun c => q n '' {a | q m a = c})
    (Set.forall_mem_image.2 fun b _ => fin n (ball m b))).subset (Set.forall_mem_image.2 fun a k =>
      Set.mem_biUnion (Set.mem_image_of_mem _ k) ⟨a, rfl, rfl⟩)) Z₀ Z
  refine ⟨B, fun k a => u a • if q (l k) a = q (l k) k then 1 else 0, fun k => ⟨fun a h => by simp only [eu, right _ h h.2, mul_smul],
    lu.comp₂ (lq (l k)) fun x c => x • if c = q (l k) k then (1 : R) else 0, (ball (l k) k).imp fun C s =>
      ⟨s.1, fun a n => s.2 a (by_contra fun (e : ¬ _ = _) => n (by simp [e]))⟩⟩, fun k a m => by simp [z k a m], fun W _ _ => ?_⟩
  have E (e : B → G → R) (w : B →₀ W) (a) : comb (fun k a => u a • e k a) w a = u a • comb e w a := by
    simp [comb_apply, Finset.smul_sum]
  simp only [E, ← eq_inv_smul_iff, smul_zero]
  refine ⟨(h W).1, fun f i z => ?_⟩
  have j : IsInd (1 : H →* Rˣ) fun a => (u a)⁻¹ • f a := ⟨by simp [eu, i.eqv, mul_smul], lu.comp₂ i.lc (·⁻¹ • ·),
    by simpa only [smul_ne_zero_iff_ne] using i.cpt⟩
  obtain ⟨n, hn⟩ := t.small _ j.smooth
  refine (h W).2 n _ ⟨fun x y e => ?_, fin n j.cpt, fun a m => by simp [z a m]⟩
  obtain ⟨v, m, h, k, rfl⟩ := (iff ..).1 e
  rw [j.eqv _ ⟨h, k⟩, MonoidHom.one_apply, one_smul, hn v m]

end ArtinAllFields.Cx.Ind
