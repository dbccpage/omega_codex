import Gln.GaussianModel.FormsAsCovers.MainTheorem.Diagonal.Layers.Congruence
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.Smooth.CoveringDimension

noncomputable section

namespace FormsAsCovers.Summit.Diagonal.Layers

open Grand GaussianFoundations GaussianFoundations.Laurent Filter Topology Set FormsAsCovers.Blur.Diagonal
open QuaternionForms hiding red ulim len
open Grand.Variety (ev od)
open Submodule (subset_span)

variable {L : Lin} [World L] [Arith L] {n : ℕ} [HasField n] [NeZero n] {P : Pair L n} {A A' B B' : Set (Label n)} {θ α β α' β' ε : ℝ}

local notation "𝔽" => Op (Sht (matrices L) n)

variable (P) in
def Splits (θ : ℝ) (A A' : Set (Label n)) (α β : ℝ) : Prop := ∃ e, Low P A θ α {e} ∧ Low P A' θ β {1 - e}

namespace Splits

theorem symm : Splits P θ A A' α β → Splits P θ A' A β α | ⟨e, x, y⟩ => ⟨1 - e, y, by simpa⟩

theorem mono (a : B ⊆ A) (b : B' ⊆ A') (k : α ≤ α') (l : β ≤ β') : Splits P θ A A' α β → Splits P θ B B' α' β'
  | ⟨e, x, y⟩ => ⟨e, (x.subset a).mono le_rfl k le_rfl, (y.subset b).mono le_rfl l le_rfl⟩

theorem union : Splits P θ A A' α β → Splits P θ B B' α β' → Splits P θ (A ∪ B) (A' ∩ B') α (β + β')
  | ⟨e, x, y⟩, ⟨f, x', y'⟩ => ⟨e * f, (x.right (x'.1 rfl)).labels (x'.left (x.1 rfl)),
    by simpa [mul_sub] using (y.subset inter_subset_left).add ((y'.left (x.1 rfl)).subset inter_subset_right)⟩

theorem square : Splits P θ A A' α β → Splits P θ A A' (α * α + 0) (β + β)
  | ⟨e, x, y⟩ => ⟨ev e * od e, (x.tens x ((Low.of_plain x.1).mono (by simp) le_rfl le_rfl)).mono le_rfl le_rfl (singleton_subset_iff.2 (Variety.mul_mem_tens rfl rfl)), by
    have one (J) : Low P A' θ β {moveHom J (1 - e)} := (y.moved J).mono le_rfl le_rfl (singleton_subset_iff.2 ⟨_, rfl, rfl⟩)
    simpa only [map_sub, map_one, mul_sub, mul_one, sub_add_sub_cancel] using (one TestsBoundedBy.even).add (a := ev (1 - e)) ((one TestsBoundedBy.odd).left (a := od (1 - e)) (b := ev e) (copy_plain _ (x.1 rfl)))⟩

theorem tiny (h : Splits P θ A A' (1 / 8) (1 / 8)) (p : 0 < ε) : Splits P θ A A' ε ε := by
  obtain ⟨k, l⟩ := exists_pow_lt_of_lt_one p one_half_lt_one
  refine mono (α := (1 / 2) ^ k / 8) (β := (1 / 2) ^ k / 8) le_rfl le_rfl (by linarith) (by linarith) ?_
  clear l
  induction k with
  | zero => simpa using h
  | succ k ih =>
    have : (1 / 2 : ℝ) ^ k ∈ Icc 0 1 := ⟨by positivity, pow_le_one₀ (by simp) (by norm_num)⟩
    exact ih.square.symm.square.symm.mono le_rfl le_rfl (by rw [pow_succ]; nlinarith [this.1, this.2]) (by rw [pow_succ]; nlinarith [this.1, this.2])

end Splits

variable (P) in
def Separates (A A' : Set (Label n)) : Prop := ∀ᶠ θ in 𝓝[>] 0, ∀ ε > 0, Splits P θ A A' ε ε

namespace Separates

theorem symm (h : Separates P A A') : Separates P A' A := Eventually.mono h fun _ h ε p => (h ε p).symm

theorem mono (a : B ⊆ A) (b : B' ⊆ A') (h : Separates P A A') : Separates P B B' := Eventually.mono h fun _ h ε p => (h ε p).mono a b le_rfl le_rfl

theorem empty : Separates P ∅ A := .of_forall fun _ _ p => ⟨1, ⟨by simp, by simp⟩, .of_norm (by simp) (by simpa using p.le)⟩

theorem union (h : Separates P A A') (k : Separates P B B') : Separates P (A ∪ B) (A' ∩ B') := (Eventually.and h k).mono fun _ h _ p =>
  ((h.1 _ (half_pos p)).union (h.2 _ (half_pos p))).mono le_rfl le_rfl (half_le_self p.le) (by simp)

theorem near {h h' : Label n} (ne : ¬Blur.Contact.Trivial L (h⁻¹ * h').1) : ∃ A ∈ 𝓝 h, ∃ A' ∈ 𝓝 h', Separates P A A' := by
  obtain ⟨a, u⟩ := exists_isUnit_sub ne
  obtain ⟨b, inv⟩ := u.exists_left_inv
  choose A nA x using fun h => Low.congruence (P := P) (ε := 1 / 8) a h (by simp)
  refine ⟨_, nA h, _, nA h', ((x h).and (x h')).mono fun θ k _ => Splits.tiny ⟨_, k.1.left (y_plain b), ?_⟩⟩
  replace inv := congrArg (P.y <| P.fixed ·) inv
  convert k.2.left (y_plain (-b)) using 2
  simp only [map_mul, map_sub, map_one, map_neg] at inv ⊢
  linear_combination (norm := noncomm_ring) -inv

end Separates

variable (P)

theorem exists_separates : ∃ β ∈ 𝓝 (1 : Label n), ∀ A ⊆ β, ∀ A' ⊆ β, IsCompact A → IsCompact A' → Disjoint A A' → Separates P A A' := by
  have : Tendsto (fun p : Label n × Label n => (p.1⁻¹ * p.2).1) (𝓝 1 ×ˢ 𝓝 1) (𝓝 1) := nhds_prod_eq (x := (1 : Label n)) (y := (1 : Label n)) ▸
    (continuous_subtype_val.comp (continuous_fst.inv.mul continuous_snd)).tendsto' _ _ (by simp)
  obtain ⟨β, m, faithful⟩ := eventually_prod_self_iff'.1 (this.eventually (Blur.Contact.eventually_faithful L n))
  refine ⟨β, m, fun A a A' a' c c' d => ?_⟩
  refine c.induction_on (p := (Separates P · A')) .empty (fun _ _ l => .mono l le_rfl) (fun _ _ x y => by simpa using x.union y) fun h m => ?_
  refine c'.induction_on (p := fun B' => ∃ B ∈ 𝓝[A] h, Separates P B B') ⟨_, univ_mem, .symm .empty⟩ (fun _ _ l ⟨B, x, y⟩ => ⟨B, x, y.mono le_rfl l⟩)
    (fun _ _ ⟨_, x, y⟩ ⟨_, x', y'⟩ => ⟨_, inter_mem x x', (y.symm.union y'.symm).symm⟩) fun h' m' => ?_
  obtain ⟨B, x, B', y, s⟩ := Separates.near (P := P) fun t => d.ne_of_mem m m' (inv_mul_eq_one.1 (Subtype.ext (faithful h (a m) h' (a' m') (h⁻¹ * h').2.1 t)))
  exact ⟨B', nhdsWithin_le_nhds y, B, nhdsWithin_le_nhds x, s⟩

variable {P} in
theorem exists_partition {J : Type} {B K : J → Set (Label n)} (h : ∀ j, Splits P θ (B j) (K j) ε ε) (pos : 0 < ε) (s : Finset J) :
    ∃ p : J → P.F, (∀ j, Low P (B j) θ ε {p j}) ∧ Low P (⋃ j ∈ s, K j) θ ε {1 - ∑ j ∈ s, p j} := by
  classical
  induction s using Finset.induction with
  | empty => exact ⟨0, fun _ => .of_norm (by simp) (by simpa using pos.le), by simp, by simp⟩
  | insert i s ne ih =>
    obtain ⟨⟨p, k, rest⟩, e, x, y⟩ := And.intro ih (h i)
    refine ⟨Function.update p i ((1 - ∑ j ∈ s, p j) * e), (Function.forall_update_iff p fun j a => Low P (B j) θ ε {a}).2 ⟨x.left (rest.1 rfl), fun j _ => k j⟩, ?_⟩
    rw [Finset.set_biUnion_insert, Finset.sum_insert ne, Finset.sum_update_of_notMem ne, Function.update_self]
    convert (y.left (rest.1 rfl)).labels (rest.right (y.1 rfl)) using 2; noncomm_ring

def letter (h : Label n) (a : 𝔽) : P.F := P.y (P.fixed a) - P.x (P.fixed (translate h⁻¹ a))

theorem letter_plain (h a) : letter P h a ∈ plain P := sub_mem (y_plain _) (x_plain _)

theorem exists_label {𝔻 : Set (Label n)} {h₀} (m : h₀ ∈ closure 𝔻) (s : Finset 𝔽) (p : 0 < ε) :
    ∃ h ∈ 𝔻, ∃ U ∈ 𝓝 h₀, ∀ᶠ θ in 𝓝[>] 0, ∀ a : s, Low P U θ (ε + ε) {letter P h a} := by
  choose U nU near using fun a : s => Low.congruence (P := P) (translate h₀⁻¹ a) h₀ p
  obtain ⟨h, m, close⟩ := ((mem_closure_iff_frequently.1 m).and_eventually
    (eventually_all.2 fun a : s => (tendsto_inv h₀).eventually (eventually_translate h₀⁻¹ a.1 p))).exists
  refine ⟨h, m, _, iInter_mem.2 nU, eventually_all.2 fun a => (near a).mono fun _ k => ?_⟩
  simpa [translate_mul, letter] using (k.subset (iInter_subset U a)).add (.of_norm (x_plain _) ((norm_ringHom (P.x.toRingHom.comp P.fixed) _).trans_le (close a)))

theorem eventually_partition : ∀ᶠ A in (𝓝 (1 : Label n)).smallSets, IsCompact A → A.Nonempty → ∀ ⦃𝔻⦄, A ⊆ closure 𝔻 → ∀ s : Finset 𝔽, ∀ ε > 0,
    ∃ (J : Type) (_ : Fintype J) (h : Option J → Label n) (p : Option J → P.F), ∃ θ > 0, ∑ j, p j = 1 ∧ (∀ j, h j ∈ 𝔻 ∧ p j ∈ plain P) ∧
      ∀ ⦃φ ξ⦄, P.Lifts φ (Sht.flow _ n ξ) (Sht.flow _ n ξ) → ξ ≤ 0 → Low P A (ξ.exp * θ) ε (⋃ j, Variety.tens (range fun a : s => letter P (h j) a) {φ (p j)}) := by
  classical
  obtain ⟨β, nβ, separates⟩ := exists_separates P
  filter_upwards [eventually_smallSets_subset.2 nβ] with A small compact ne 𝔻 dense s ε pos
  obtain ⟨N, colours⟩ := hasColours compact ne
  obtain ⟨e, pe, le⟩ := exists_pos_mul_lt pos (N * (s.card * 2) + 1)
  choose h mem U nU near using fun x : A => exists_label P (dense x.2) s pe
  obtain ⟨k, V, c, colour, fine⟩ := colours U nU
  choose x fine using fine
  obtain ⟨K, closed, inside, eq⟩ := compact.finite_compact_cover .univ V (fun _ _ => colour.1 _) (by simpa using colour.2)
  obtain ⟨θ, near, sep, pθ⟩ := ((eventually_all.2 (near <| x ·)).and <| (eventually_all.2 fun j => separates (A \ V j) (sdiff_subset.trans small) (K j)
    (fun _ m => small (eq.ge (mem_iUnion₂.2 ⟨j, by simp, m⟩))) (compact.diff (colour.1 j)) (closed j) (disjoint_sdiff_left.mono_right (inside j))).and eventually_mem_nhdsWithin).exists
  have pη : 0 < e / (k + 2) := by positivity
  obtain ⟨p, sep, rest⟩ := exists_partition (sep · _ pη) pη .univ
  rw [← eq] at rest
  have tiny {B θ η q} (h) (l : Low P B θ η {q}) : Low P B θ η (Variety.tens (range fun a : s => letter P h a) {q}) := (l.moved TestsBoundedBy.odd).span <|
    Variety.tens_subset.2 <| forall_mem_range.2 fun a z m => (Variety.commute_evenEmbedding_oddEmbedding (letter P h a) z).eq ▸
      Submodule.smul_mem _ (⟨.op (ev (letter P h a)), copy_plain _ (letter_plain P h a)⟩ : (plain P).op) (subset_span (mem_image_of_mem od m))
  refine ⟨_, inferInstance, fun j => h (x (j.getD 0)), (·.elim (1 - ∑ j, p j) p), θ, pθ, by simp [Fintype.sum_option],
    fun j => ⟨mem _, j.casesOn (rest.1 rfl) fun j => (sep j).1 rfl⟩, fun φ ξ lifts neg => ?_⟩
  refine (fun main : ∀ y ∈ A, Low P {y} _ ε _ => ⟨(main _ ne.some_mem).1, fun q m => (main _ m).2 q rfl⟩) fun y m => ?_
  replace rest := image_singleton ▸ rest.flow lifts
  replace sep j := image_singleton ▸ (sep j).flow lifts
  replace near j a := (near j a).mono (mul_le_of_le_one_left (le_of_lt pθ) (Real.exp_le_one_iff.2 neg)) le_rfl le_rfl
  rw [iUnion_option]
  refine ((tiny _ (rest.subset (singleton_subset_iff.2 m))).union (.iUnion (N := fun j => Variety.tens (range fun a : s => letter P (h (x j)) a) {φ (p j)})
    (ε := fun j => (if y ∈ V j then s.card * (e + e) else 0) + e / (k + 2)) .univ fun j => ?_)).mono le_rfl ?_ (union_subset_union_right _ (by simp))
  · split_ifs with i
    · refine (((Low.iUnion .univ fun a => (near j a).subset (singleton_subset_iff.2 (fine j i))).moved TestsBoundedBy.even).span ?_).mono le_rfl (by simp [mul_add, pη.le]) le_rfl
      refine Variety.tens_subset.2 (forall_mem_range.2 fun a z m => ?_)
      exact Submodule.smul_mem _ (⟨.op (od z), copy_plain _ ((sep j).1 m)⟩ : (plain P).op) (subset_span (mem_image_of_mem ev (mem_iUnion₂.2 ⟨a, by simp, rfl⟩)))
    · simpa using tiny _ ((sep j).subset (singleton_subset_iff.2 ⟨m, i⟩))
  have few := Finset.card_le_card_of_injOn (s := {j | y ∈ V j}) (t := .univ) c (by simp [MapsTo]) fun a x b y e => by_contra fun ne =>
    disjoint_left.1 (colour.3 e ne) (Finset.mem_filter.1 x).2 (Finset.mem_filter.1 y).2
  rw [Finset.sum_add_distrib, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  grw [few, ← le]; simp; exact le_of_eq (by field_simp; ring)

end FormsAsCovers.Summit.Diagonal.Layers
