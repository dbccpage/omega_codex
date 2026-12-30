import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Local.Frame.Defs
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Local.Frame.SmallerBase

noncomputable section

namespace FormsAsCovers.Summit.Diagonal.Fibration.Seed

open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Grand.Limit Set Filter Topology Seeds Model Far
open GaussianFoundations.TestsBoundedBy (even odd)
open MulOpposite (op)
open Submodule (span subset_span span_le)
open scoped ENNReal

local notation "I" => ℕ × ℕ × ℕ

variable {P : Type} [Divisors P] {d : ℕ} {X : Model P d} {B : Fibration X} (Z : B.Seed) (S : B.Square) {ε : ℝ}

def products (V : ℕ × ℕ → Set X.F) : AddSubgroup (Z.AmbientModule₂ S) where
  carrier := {ξ | ∃ w : I → X.F, (∀ q, w q ∈ span X.kᵐᵒᵖ (ev '' Z.times V q)) ∧ Z.vec S (S.x <| w ·) = ξ}
  zero_mem' := ⟨0, fun _ => zero_mem _, by simp [← Pi.zero_def]⟩
  add_mem' := fun ⟨z, m, e⟩ ⟨w, k, f⟩ => ⟨z + w, fun q => add_mem (m q) (k q), by rw [← e, ← f, ← map_add]; simp [Pi.add_def]⟩
  neg_mem' := fun ⟨z, m, e⟩ => ⟨-z, fun q => neg_mem (m q), by rw [← e, ← map_neg]; simp [Pi.neg_def]⟩

theorem products_mono {V W : ℕ × ℕ → Set X.F} (h : ∀ᶠ i in iteratedPairUltrafilter, V i ⊆ W i) : Z.products S V ≤ Z.products S W := fun _ ⟨w, m, e⟩ => by
  classical
  refine ⟨fun q => if V (outer q) ⊆ W (outer q) then w q else 0, fun q => ?_, .trans (S.vec_eq (y := 0) (by simp) ?_) e⟩
  · dsimp only
    split_ifs with l
    exacts [Submodule.span_mono (image_mono (tens_mono l le_rfl)) (m q), zero_mem _]
  · exact (tendsto_outer.eventually h).mono fun q l => by simp [l]

variable {P₀ : Type} [Divisors P₀] {d₀ : ℕ} {X₀ : Model P₀ d₀} {B₀ : Fibration X₀} {ℓ : BaseLink B₀ B} {D : P₀ → ℝ}

theorem exists_products (ℓ : Link X₀ X) (c : IsConvex D) {t : Set (Z.AmbientModule₂ S)} (sub : t ⊆ AddSubgroup.closure ((ℓ.under (Z.pairing S)).lat D)) (k : t.Countable) :
    ∃ V, Tendsto V iteratedPairUltrafilter (X₀.systems D) ∧ t ⊆ Z.products S (ℓ.old '' V ·) := by
  have empty : Tendsto (fun _ : ℕ × ℕ => ∅) iteratedPairUltrafilter (X₀.systems D) := by simpa using tendsto_terms (X := X₀) c finite_empty (by simp)
  have one {ξ} (m : ξ ∈ AddSubgroup.closure ((ℓ.under (Z.pairing S)).lat D)) : ∃ V, Tendsto V iteratedPairUltrafilter (X₀.systems D) ∧ ξ ∈ Z.products S (ℓ.old '' V ·) := by
    refine AddSubgroup.closure_induction (forall_mem_image2.2 (mk₂_surjective.forall.2 fun z m ξ k => ⟨_, (mk_mem_secs_iff_tendsto c).1 m, ?_⟩)) ⟨_, empty, zero_mem _⟩
      (fun _ _ _ _ ⟨_, h, i⟩ ⟨_, k, j⟩ => ⟨_, systems_union h k, add_mem (Z.products_mono S (.of_forall fun _ => Set.image_mono subset_union_left) i)
        (Z.products_mono S (.of_forall fun _ => Set.image_mono subset_union_right) j)⟩) (fun _ _ ⟨_, h, i⟩ => ⟨_, h, neg_mem i⟩) m
    exact Z.products_mono S (by simp) (Z.exists_terms S (A := {(ℓ.old <| z ·)}) ⟨_, ⟨_, rfl, (twice_mk ℓ.old z).symm⟩, ξ, k, rfl⟩)
  obtain ⟨ξ, e⟩ := (k.insert 0).exists_eq_range (insert_nonempty ..)
  choose V h m using fun n => one (insert_subset (zero_mem (AddSubgroup.closure _)) sub (e.ge ⟨n, rfl⟩))
  have all (n : ℕ) : Tendsto (fun i => ⋃ j < n, V j i) iteratedPairUltrafilter (X₀.systems D) := by
    induction n with
    | zero => simpa
    | succ n ih => simpa only [biUnion_lt_succ] using systems_union ih (h n)
  obtain ⟨W, basis⟩ := (X₀.systems D).exists_antitone_basis
  obtain ⟨n, top⟩ := @Free.exists_tendsto (ℕ × ℕ) ℕ (fun i => {n : ℕ // 0 < n → (⋃ j < n, V j i) ∈ W n}) (fun _ => ⟨0, by simp⟩) iteratedPairUltrafilter _ atTop _ (fun _ a => a.1)
    fun _ m => let ⟨n, m⟩ := Filter.nonempty_of_mem m; ((all n).eventually_mem (basis.mem n)).mono fun _ h => ⟨⟨n, fun _ => h⟩, m⟩
  refine ⟨fun i => ⋃ j < (n i).1, V j i, basis.1.tendsto_right_iff.2 fun j _ => (top.eventually_gt_atTop j).mono fun i l => basis.2 l.le ((n i).2 l.pos), ?_⟩
  exact (subset_insert ..).trans (e.le.trans (range_subset_iff.2 fun j =>
    Z.products_mono S ((top.eventually_gt_atTop j).mono fun i l => Set.image_mono (subset_iUnion₂ (s := fun j _ => V j i) j l)) (m j)))

theorem exists_bases (h : ℓ.Carries Z) (c : IsConvex D) (p : 0 < ε) : ∃ b, ∀ V, Tendsto V iteratedPairUltrafilter (X₀.systems D) → ∀ t ⊆ (Z.products S (ℓ.old '' V ·) : Set (Z.AmbientModule₂ S)),
    ∃ (n : ℕ) (u : Fin n → Z.AmbientModule₂ S) (e : Fin n → UltraPower X.k tripleUltrafilter), .ofReal (∑ j, ‖e j‖) ≤ Rk (span (UltraPower X.F tripleUltrafilter)ᵐᵒᵖ t) ⊥ + .ofReal ε ∧
      ∀ ξ ∈ t, ∃ x : Fin n → _, (∀ j, x j ∈ (degrees B₀).sec b) ∧ ξ = ∑ j, op (emb _ (UltraPower X.F tripleUltrafilter) (e j) * UltraPower.map tripleUltrafilter ℓ.low (x j)) • u j := by
  obtain ⟨b, s, δ, δ0, h⟩ := h c p
  refine ⟨b, fun V lim t sub => ?_⟩
  have (C : Pads X₀.k B₀.V) (D) : (C.sections D).IsCountablyGenerated := inferInstance
  obtain ⟨W, basis⟩ := @exists_antitone_basis _ _ (this B₀.chart.variety.toPads ((b : ℝ) • B₀.cube))
  obtain ⟨N, k⟩ := exists_diagonal_choice_eventually (p := fun k q (N : Finset X.F) => ℓ.old '' V (outer q) ⊆ N ∧ B.Bounded ((ℓ.base '' ·) '' W k) (1 / (k + 1)) (s * Z.κ q.2.2) (tens N (Z.A q.2.2)) ∧
    ¬HasFewFunctions B.L δ ((s - ε) * Z.κ q.2.2) (tens N (Z.A q.2.2))) fun j =>
    eventually_outer.2 ((lim.eventually (h _ (Nat.one_div_pos_of_nat (n := j)))).mono fun i h => (h _ (basis.mem j)).mono fun m ⟨N, sub, f, b, no⟩ =>
      ⟨f.toFinset, fun k l => by
        rw [f.coe_toFinset]; exact ⟨sub, b.under (.of_subset le_rfl) ((zero_add _).trans_le (Nat.one_div_le_one_div l)) (Set.image_mono (basis.2 l)), no⟩⟩)
  have bound (η : ℝ) (z : η > 0) (U) (m : U ∈ B₀.chart.variety.sections ((b : ℝ) • B₀.cube)) :
      ∀ᶠ q in tripleUltrafilter, B.Bounded ((ℓ.base '' ·) '' U) η (s * Z.κ q.2.2) (tens (N q) (Z.A q.2.2)) :=
    let ⟨j, l, sub⟩ := ((tendsto_one_div_add_atTop_nhds_zero_nat.eventually_le_const z).and (basis.eventually_subset m)).exists
    (k j).mono fun _ h => h.2.1.under (.of_subset le_rfl) ((zero_add _).trans_le l) (Set.image_mono sub)
  obtain ⟨n, u, e, sum, le, coef⟩ := ℓ.exists_free S (Z.pos ·.2.2) bound
  have low := (S.le_Rk (Z.pos ·.2.2) (fun q => finite_tens (N q).finite_toSet (Z.finite _))
    (S.dimLe (Z.pos ·.2.2) fun η z => (bound η z _ univ_mem).mono fun _ => Bounded.hasFewFunctions_of_bounded) δ0 ((k 0).mono fun _ h => h.2.2)).trans (Rk.mono_left le)
  obtain ⟨v, a, sum, same⟩ := exists_sharp (Φ := UltraPower X.F tripleUltrafilter) u e (δ := .ofReal ε) (by grw [sum, ← low, ← ENNReal.ofReal_add_le, sub_add_cancel]) (span _ t)
  refine ⟨n, v, a, sum, fun ξ i => ?_⟩
  obtain ⟨w, m, rfl⟩ := sub i
  obtain ⟨x, wide, eq⟩ := coef w ((k 0).mono fun q h => Submodule.span_mono (Set.image_mono (tens_mono h.1 le_rfl)) (m q))
  exact ⟨_, fun j => ⟨x j, wide j, rfl⟩, by simpa only [UltraPower.map_mk] using eq.trans (same _ (eq ▸ subset_span i))⟩

theorem vec_congr {a b z : I → S.G} (small : Tendsto (fun q => ‖a q - b q‖) tripleUltrafilter (𝓝 0)) (ap : ∀ q, a q - b q ⫫ S.y (cut X.k X.F (Z.κ q.2.2))) :
    (Z.vec S fun q => a q * z q) = Z.vec S fun q => b q * z q := by
  rw [← sub_eq_zero, ← map_sub]
  refine S.vec_eq_zero.2 (squeeze_zero (fun _ => mul_nonneg (Nat.cast_nonneg _) excess_nonneg) (fun q => ?_) small)
  grw [excess_le_norm (y := S.y (cut X.k X.F (Z.κ q.2.2)) * (a q - b q)) (by simp [← sub_mul, ← mul_assoc]), (ap q).symm.rank_mul]
  simp [corner_spec.2, (Z.pos _).ne']

theorem exists_sites (ξ : Z.AmbientModule₂ S) : ∃ (T : Set Site) (z : I → S.G), T.Countable ∧ Z.vec S z = ξ ∧ Lies T z ∧ Lies T fun m => S.y (cut X.k X.F (Z.κ m)) :=
  let ⟨z, e⟩ := S.vec_surjective ξ; let ⟨T, c, l⟩ := exists_lies (z, fun m => S.y (cut X.k X.F (Z.κ m))); ⟨T, z, c, e, lies_prod.1 l⟩

theorem map_const : ∀ a, UltraPower.map tripleUltrafilter ℓ.low (emb (UltraPower X₀.k tripleUltrafilter) _ a) = emb _ _ (UltraPower.map tripleUltrafilter ℓ.j a) :=
  (UltraPower.mk_surjective _).forall.2 fun _ => by simp only [emb_mk, UltraPower.map_mk, ℓ.low_const]

theorem y_smul {J : Site ↪ Site} {ξ : Z.AmbientModule₂ S} (s : X.self.Fn) (h : ∀ t, even (even (J t)) ∉ (Z.exists_sites S ξ).choose) :
    twice S.y (moveHom J s) • ξ = op (ev (ev (moveHom J (raise s)))) • ξ := by
  obtain ⟨s, rfl⟩ := mk₂_surjective s
  obtain ⟨z, -, e, l, -⟩ := (Z.exists_sites S ξ).choose_spec
  have comm (s : S.G) (q) : Commute (ev (ev (move J s))) (z q) :=
    ((lies_move even (lies_move even (lies_move J (Nominal.lies s)))).apart (l.apply q) (disjoint_left.2 (by simpa using h))).commute
  rw [← e]
  simp only [moveHom_apply, move_mk₂, twice_mk, smul_vec, raise_mk, move_mk, ev_mk, S.op_vec, map_ev, map_move J _ (map_smul S.y), (comm _ _).eq]

variable (old : ℓ.Carries Z)

def descent : ℓ.Lowering (Z.pairing S) (degrees B₀) where
  j := UltraPower.map tripleUltrafilter ℓ.low
  saturated := Ambient.saturated_bot
  sites ξ := (Z.exists_sites S ξ).choose
  countable ξ := (Z.exists_sites S ξ).choose_spec.choose_spec.1
  copy {g ξ η f f' φ} a b e h := by
    obtain ⟨z, -, i, l, cut⟩ := (Z.exists_sites S ξ).choose_spec
    obtain ⟨w, -, j, k, -⟩ := (Z.exists_sites S η).choose_spec
    obtain ⟨f, rfl⟩ := mk₂_surjective f
    obtain ⟨f', rfl⟩ := mk₂_surjective f'
    obtain ⟨φ, rfl⟩ := UltraPower.mk_surjective _ φ
    have same : Z.vec S (fun q => g • ev (ev (f (outer q))) * z q) = mk₂ f' • Z.vec S z := by
      have ap (s : S.G) (m) : ev s ⫫ S.y (Variety.cut X.k X.F m) := map_oddEmbedding S.y _ ▸ evenEmbedding_apart_oddEmbedding _ _
      simp only [ev, moveHom_apply, move_mk₂, smul_mk₂, mk₂_eq_iff] at e
      exact (Z.vec_congr S (e.comp tendsto_outer) fun q => .sub ((cut.apply q.2.2).fixed a ▸ (ap _ _).smul g) (ap _ _)).trans (Z.smul_vec S ..).symm
    rw [← i, ← j, smul_vec, S.op_vec, ← sub_eq_zero, ← map_sub] at h
    rw [← i, ← j, ← same, UltraPower.smul_mk, S.op_vec, ← sub_eq_zero, ← map_sub]
    refine S.vec_eq_zero.2 ((S.vec_eq_zero.1 h).congr fun q => ?_)
    rw [← excess_copy g]
    simp only [image_singleton, image_empty, Pi.sub_apply, smul_mul', smul_sub, map_smul, show g • z q = z q from (l.apply q).fixed a,
      show g • w q = w q from (k.apply q).fixed b, (cut.apply _).fixed a]
  y_smul {J ξ} s h := (congrArg (twice S.y · • ξ) (map_move J _ (map_smul ℓ.fn) s)).trans (Z.y_smul S _ h)
  y_all := Z.y_smul S
  const a := by
    rintro _ ⟨_, ⟨c, rfl⟩, ξ, m, rfl⟩
    exact ⟨_, ⟨c * UltraPower.map tripleUltrafilter ℓ.j a, rfl⟩, ξ, m, by simp [mul_smul, map_const]⟩
  consts a := ⟨_, (map_const a).symm⟩
  agree a := by simpa only [← ℓ.fn_emb] using! (Z.isPlain S).agree (twice ℓ.j a)
  finite c := ne_top_of_le_ne_top (Z.finite_gen S (ℓ.convex c)) (Rk.mono_left (ℓ.gen_le ..))
  bases c p := (Z.exists_bases S old c p).imp fun b h t sub k => by
    obtain ⟨V, lim, sub⟩ := Z.exists_products S _ c sub k
    obtain ⟨n, u, e, l, h⟩ := h V lim t sub
    obtain ⟨e, rfl⟩ := Function.Surjective.comp_left (g := UltraPower.map tripleUltrafilter ℓ.j)
      ((UltraPower.mk_surjective _).forall.2 (ℓ.onto.comp_left.forall.2 fun a => ⟨.mk _ a, UltraPower.map_mk ..⟩)) e
    exact ⟨n, u, e, by simpa only [Function.comp, OpHom.rank_map] using l, by simpa only [map_mul (UltraPower.map _ _), map_const] using! h⟩

theorem isTrue {V : Type} [Fintype V] {deg : V → P₀ → ℝ} {c : ∀ v, IsConvex (deg v + D)} (b : ((Z.descent S old).lattices c).Basis) :
    Rows.IsTrue b.frame fun E => Rk.real ((ℓ.under (Z.pairing S)).gen (E + D)) ⊥ := by
  have base (x) := (Z.descent S old).smul_basis b (y := twice (emb B₀.Ω X₀.F) x) (x := raise x)
    (by obtain ⟨x, rfl⟩ := mk₂_surjective x; simp only [OpHom.comp_apply, twice_mk, ← ℓ.emb_base, S.x_base])
    (by obtain ⟨x, rfl⟩ := mk₂_surjective x; simp only [descent, OpHom.comp_apply, twice_mk, raise_mk, UltraPower.map_mk])
  exact ⟨fun _ _ _ x => (b.act_base (base x)).1, fun x => (b.act_base (base x)).2, b.lies, fun v => (b.norm_one v).trans (by simp only [Descent.rank_lattices]), b.le_norm, b.norm_le_of_mem_graph⟩

theorem le_norm_scalars {V : Type} [Fintype V] {deg : V → P₀ → ℝ} {c : ∀ v, IsConvex (deg v + D)} (b : ((Z.descent S old).lattices c).Basis) {v w s}
    (m : s ∈ AddSubmonoid.closure (image2 (fun s x => s * X₀.self.embed (emb B₀.Ω X₀.F x)) (secs X₀ (deg w - deg v)) {x | ∀ γ : 𝔖, γ • x = x})) :
    ‖s‖ * ‖b.frame.act v v 1‖ ≤ ‖b.frame.act v w s‖ := b.le_norm_of fun ξ k => by
  refine AddSubmonoid.closure_induction (forall_mem_image2.2 fun s m x fix => ?_) (by rw [map_zero, zero_smul]; exact zero_mem _) (fun _ _ _ _ a b => by rw [map_add, add_smul]; exact add_mem a b) m
  obtain ⟨a, e⟩ := (Z.descent S old).smul_scalar (y := X₀.self.embed (emb B₀.Ω X₀.F x)) (x := raise (mk₂ fun _ => x)) (fun γ => by rw [← map_smul, ← map_smul, fix])
    (show twice S.x (twice ℓ.old (mk₂ fun _ => emb B₀.Ω X₀.F x)) = twice S.y (twice ℓ.old (mk₂ fun _ => emb B₀.Ω X₀.F x)) by simp only [twice_mk, ← ℓ.emb_base, S.x_base])
    (show raise (twice ℓ.old (mk₂ fun _ => emb B₀.Ω X₀.F x)) = _ by simp only [descent, OpHom.comp_apply, twice_mk, raise_mk, UltraPower.map_mk]) b.J ξ
  rw [map_mul, mul_smul, e]
  exact Lattices.smul_gen _ (((Z.descent S old).lattices c).move_mem b.J m) (Submodule.smul_mem _ _ k)

theorem norm_sub_base {V : Type} [Fintype V] {deg : V → P₀ → ℝ} {c : ∀ v, IsConvex (deg v + D)} (b : ((Z.descent S old).lattices c).Basis) {v w s t}
    (m : s ∈ secs X₀ (deg w - deg v)) (k : t ∈ secs X₀ (deg w - deg v)) (x) :
    ‖b.frame.act v w s - b.frame.act v w t * ev (raise x)‖ ≤ ‖s - t * twice (emb B₀.Ω X₀.F) x‖ * ‖b.frame.act w w 1‖ := by
  rw [← (Z.isTrue S old b).mul_base, ← map_sub]
  exact b.norm_le_base ((Z.descent S old).smul_basis b (y := twice (emb B₀.Ω X₀.F) x) (x := raise x)
    (by obtain ⟨x, rfl⟩ := mk₂_surjective x; simp only [OpHom.comp_apply, twice_mk, ← ℓ.emb_base, S.x_base])
    (by obtain ⟨x, rfl⟩ := mk₂_surjective x; simp only [descent, OpHom.comp_apply, twice_mk, raise_mk, UltraPower.map_mk])) m k

include old in
theorem hasFrames (c : IsConvex D) (pos : Rk ((ℓ.under (Z.pairing S)).gen D) ⊥ ≠ 0) : HasFrames B₀ fun E => Rk.real ((ℓ.under (Z.pairing S)).gen (E + D)) ⊥ := by
  have fin {E} (k : IsConvex E) := (Z.descent S old).finite (Divisors.add_mem k c)
  have mono {E E'} (l : E ≤ E') : Rk ((ℓ.under (Z.pairing S)).gen E) ⊥ ≤ Rk ((ℓ.under (Z.pairing S)).gen E') ⊥ :=
    Rk.mono_left (Rk.closure_mono (Submodule.span_mono (image2_subset_right (sections_mono₂ l))))
  replace pos {E} (k : IsConvex E) (z : 0 ≤ E) := ENNReal.toReal_pos (ne_bot_of_le_ne_bot pos (mono (le_add_of_nonneg_left z))) (fin k)
  refine ⟨fun k l => ENNReal.toReal_mono (fin k) (mono (add_le_add_left l _)), pos, fun {V _ deg} k ⟨v, z⟩ => ?_⟩
  obtain ⟨b⟩ := ((Z.descent S old).lattices (deg := deg) fun v => Divisors.add_mem (k v) c).nonempty_basis
    (Finset.sum_pos' (fun _ _ => ENNReal.toReal_nonneg) ⟨v, Finset.mem_univ v, (pos (k v) z).trans_eq (Descent.rank_lattices ..).symm⟩)
  exact ⟨_, Z.isTrue S old b⟩

variable (B) in
abbrev _root_.FormsAsCovers.Summit.Far.BaseLink.refl : BaseLink B B := ⟨.refl X, .id _, fun _ => rfl⟩

theorem carries : (BaseLink.refl B).Carries Z := fun _ _ c p => by 
  simpa only [show ⇑(OpHom.id X.F) = id from rfl, show ⇑(OpHom.id B.Ω) = id from rfl, image_id, image_id'] using Z.sharp c p

theorem exists_frames (C : (Z.pairing S).Contacts) : ∃ ρ, HasFrames B ρ := by
  have pos {S : Pairing X} (C : S.Contacts) : ∃ D, IsConvex D ∧ Rk (((BaseLink.refl B).under S).gen D) ⊥ ≠ 0 := by
    obtain ⟨_, p, t, h⟩ := C.thick
    have e : ∀ s, (BaseLink.refl B).fn s = s := mk₂_surjective.forall.2 (twice_mk _)
    refine ⟨_, convex_first X (le_max_right t 0), ((ENNReal.ofReal_pos.2 p).trans_le ((h 1 (C.mono p.le le_rfl C.empty)).trans (Rk.mono ?_ bot_le))).ne'⟩
    exact Rk.closure_mono (Submodule.span_mono (image2_subset_iff.2 fun s m ξ k => ⟨s, sections_mono₂ (first_mono X (le_max_left ..)) m, ξ, k, congrArg (S.x · • ξ) (e s)⟩))
  obtain ⟨D, c, h⟩ := pos C
  exact ⟨_, Z.hasFrames S Z.carries c h⟩

end FormsAsCovers.Summit.Diagonal.Fibration.Seed
