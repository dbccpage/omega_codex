import Gln.GaussianModel.AllRanks.Variety.Cover.GradedFamilies
import Gln.GaussianModel.AllRanks.Variety.Cover.Sequence

noncomputable section

namespace Grand.Variety

open GaussianFoundations.Laurent QuaternionForms Set Function Filter Topology
open Volume (Counter Monos single)
open Toric (lin)
open scoped Pointwise Volume

variable {K F I E : Type} [OpField K] [OpField F] [Consts K F] [AddCommGroup E] {𝒰 : Ultrafilter I} {𝓒 : Counter K F 𝒰} {𝓜 : Monos E 𝓒} {d r : ℕ}
  {Y : Numbers E d} {H Q : Val E → ℝ}

variable (E r) in
structure Grid where
  group : AddSubgroup E
  finite (D : Val E → ℝ) : {φ ∈ group | ∀ G : Val E, G φ ≤ D G}.Finite
  box : ℕ → Finset E
  card (J) : (box J).card = (2 * J + 1) ^ r
  zero : box 0 = {0}
  mono : Monotone box
  add {a b φ ψ} : φ ∈ box a → ψ ∈ box b → φ + ψ ∈ box (a + b)
  neg {a φ} : φ ∈ box a → -φ ∈ box a
  mem {φ} : φ ∈ group → ∀ᶠ a in atTop, φ ∈ box a

theorem Grid.add_subset (g : Grid E r) (a b) : (g.box a : Set E) + g.box b ⊆ g.box (a + b) := add_subset_iff.2 fun _ i _ j => g.add i j

theorem Grid.exists_box (g : Grid E r) (D : Val E → ℝ) : ∃ a, {φ ∈ g.group | ∀ G : Val E, G φ ≤ D G} ⊆ g.box a :=
  ((g.finite D).eventually_all.2 fun _ m => g.mem m.1).exists

theorem Grid.card_pos (g : Grid E r) (J) : (0 : ℝ) < (g.box J).card := by rw [g.card]; positivity

theorem Grid.tendsto (g : Grid E r) (a b : ℕ) : Tendsto (fun J => ((g.box (a + J)).card / (g.box (b + J)).card : ℝ)) atTop (𝓝 1) := by
  simpa [g.card, div_pow, mul_add, add_right_comm] using (tendsto_add_mul_div_add_mul_atTop_nhds (2 * a + 1 : ℝ) (2 * b + 1) 2 two_ne_zero).pow r

theorem eventually_of_add {p : ℕ → Prop} (a : ℕ) (h : ∀ᶠ J in atTop, p (a + J)) : ∀ᶠ J in atTop, p J := by
  rw [← map_add_atTop_eq_nat a]; simpa only [add_comm a, eventually_map] using h

variable [Module ℚ E]

theorem exists_grid [Module.Finite ℚ E] (s : Finset E) : ∃ g : Grid E (Module.finrank ℚ E), ∀ φ ∈ s, φ ∈ g.group := by
  classical
  let b := (Module.finBasis ℚ E).equivFun
  obtain ⟨⟨N, z⟩, int⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ) fun q : s × _ => b q.1 q.2
  let e := b.trans (.smulOfNeZero ℚ _ N (by simpa using z))
  let f := e.symm.toAddMonoidHom.comp ((Int.castAddHom ℚ).compLeft _)
  have ef v k : e (f v) k = v k := congrFun (e.apply_symm_apply _) k
  have inj : Injective f := e.symm.injective.comp Int.cast_injective.comp_left
  refine ⟨⟨f.range, fun D => ?_, fun J => .image f (.Icc (-J) J), fun J => ?_, by simp, fun _ _ l => Finset.image_subset_image (by gcongr), ?_, ?_, ?_⟩, fun φ m => ?_⟩
  · let G k : Val E := .mk' (fun φ => e φ k) (by simp)
    refine ((finite_Icc (fun k => ⌈-D (-G k)⌉) fun k => ⌊D (G k)⌋).image f).subset ?_
    rintro _ ⟨⟨v, rfl⟩, l⟩
    exact ⟨v, ⟨fun k => Int.ceil_le.2 (neg_le.1 (by simpa [G, ef] using l (-G k))), fun k => by simpa [Int.le_floor, G, ef] using l (G k)⟩, rfl⟩
  · simp [Finset.card_image_of_injective _ inj, Pi.card_Icc]; congr; omega
  · simp only [Finset.mem_image, Finset.mem_Icc]
    rintro a b _ _ ⟨v, i, rfl⟩ ⟨w, j, rfl⟩
    exact ⟨v + w, by push_cast [neg_add]; exact ⟨add_le_add i.1 j.1, add_le_add i.2 j.2⟩, map_add ..⟩
  · simp only [Finset.mem_image, Finset.mem_Icc]
    rintro a _ ⟨v, i, rfl⟩; exact ⟨-v, ⟨neg_le_neg i.2, neg_le.1 i.1⟩, map_neg ..⟩
  · rintro _ ⟨v, rfl⟩
    filter_upwards [eventually_all.2 fun k => eventually_ge_atTop (v k).natAbs] with a l
    exact Finset.mem_image_of_mem f (Finset.mem_Icc.2 (forall_and.1 fun k => by have := l k; simp; omega))
  · choose v k using fun k => int (⟨φ, m⟩, k)
    exact ⟨v, e.injective (funext fun i => (ef ..).trans (by simpa [e] using k i))⟩

theorem tendsto_vol_add (Y : Numbers E d) (q : IsPolytope Q) (h : IsPolytope H) :
    Tendsto (fun n : ℕ => Volume.vol Y (Q + (((n : ℚ) + 1)⁻¹ : ℚ) • H)) atTop (𝓝 (Volume.vol Y Q)) := by
  have c : Continuous fun t : ℝ => Y.num ((.of Q + t • .of H) ^ d) / d.factorial := by
    simp only [add_pow, smul_pow, mul_smul_comm, smul_mul_assoc, map_sum, map_smul]; fun_prop
  refine ((c.tendsto' 0 _ (by simp [Volume.vol])).comp tendsto_one_div_add_atTop_nhds_zero_nat).congr fun n => ?_
  simp [Volume.vol, Chow.of_add q.toric (h.toric.smul _), Chow.of_smul h.toric]

namespace Cover

variable (c : Cover 𝓜 Y)

local notation "ι" => emb F c.G

omit [Module ℚ E] in
theorem exists_ray (g : Grid E r) (J : ℕ) {δ} (p : 0 ≤ δ) : ∃ R : I → Ray F c.G (2 * r) ((J + 1) ^ r) δ, c.Monomial (fun n => (R n).prod) (g.box (2 * J)) := by
  let w (q : ℕ × ℕ) := if q.2 < 2 ^ q.1 then J / 4 ^ q.1 else 0
  let V n (q : ℕ × ℕ) := fresh default (q.1.pair q.2) '' c.quots (g.box (w q)) n
  let L := Finset.range J ×ˢ Finset.range J
  have supp n q (h : V n q ≠ 1) : q ∈ L := by
    have : w q ≠ 0 := fun e => h (by simp [V, e, g.zero, quots, c.u_zero, ← singleton_one])
    have a := q.1.lt_two_pow_self; have b := Nat.pow_le_pow_left (by omega : 2 ≤ 4) q.1
    simp [w, L] at this ⊢; omega
  let R n : Ray F c.G (2 * r) ((J + 1) ^ r) δ := ⟨V n, fun q => ⟨_, ⟨0, g.mono (Nat.zero_le _) (by simp [g.zero]), rfl⟩, by simp [c.u_zero]⟩,
    fun _ => ((Finset.finite_toSet _).image _).image _, L.finite_toSet.subset (supp n),
    fun q q' h => forall_mem_image.2 fun _ _ => forall_mem_image.2 fun _ _ => fresh_apart_fresh _ (by simpa [Prod.ext_iff] using h) .., fun {l k} i => by
      refine (sub_le_self _ (by positivity)).trans ((c.one_le_quots (Λ := (J + 1) ^ r / 2 ^ (2 * r * l)) (s := g.box (w (l, k))) n ?_ (by positivity)).trans
        ((excess_move (copySites default (l.pair k)) ((Finset.finite_toSet _).image _) finite_empty).ge.trans_eq (by rw [image_empty]; rfl)))
      rw [g.card, div_le_iff₀ (by positivity), mul_right_comm 2 r l, pow_mul, pow_mul]; norm_cast
      rw [← mul_pow]; gcongr
      simp only [w, i, ite_true, Nat.reducePow]; nlinarith [Nat.lt_div_mul_add (a := J) (b := 4 ^ l) (by positivity), Nat.zero_le (J / 4 ^ l * 4 ^ l)]⟩
  have mon (M : List (ℕ × ℕ)) : c.Monomial (fun n => (M.map (V n)).prod) (g.box (M.map w).sum) := by
    induction M with
    | nil => exact ⟨{(0, 1)}, by simp [g.zero, 𝓜.one]⟩
    | cons q M i =>
      obtain ⟨s, f, m, l⟩ := i
      refine ⟨image2 (fun k p => (k + p.1, (fun n => fresh default (q.1.pair q.2) (c.u (-k) n)) * p.2)) (g.box (w q)) s, .image2 _ (toFinite _) f,
        forall_mem_image2.2 fun k i p j => ⟨g.add i (m p j).1, neg_add k p.1 ▸ 𝓜.mul (mono_move (c.mono _) _) (m p j).2⟩, ?_⟩
      rintro n _ ⟨_, ⟨_, ⟨k, i, rfl⟩, rfl⟩, z, j, rfl⟩
      obtain ⟨p, u, rfl⟩ := l n j
      obtain ⟨h, e⟩ := exists_fresh_eq default (q.1.pair q.2) (c.x k)
      exact ⟨_, mem_image2_of_mem i u, by simpa [e, c.scalar, AddChar.map_add_eq_mul] using (c.commute_x ..).mul_mul_mul_comm ..⟩
  obtain ⟨s, f, m, l⟩ := mon L.toList
  refine ⟨R, s, f, fun p i => ⟨g.mono ?_ (m p i).1, (m p i).2⟩, fun n => ((R n).prod_subset fun q h => Finset.mem_toList.2 (supp n q h)).trans (l n)⟩
  rw [Finset.sum_map_toList, Finset.sum_product]
  refine (Finset.sum_le_sum fun l _ => ?_).trans ((Nat.geom_sum_le le_rfl J J).trans (by omega))
  simp only [w, ← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
  grw [Finset.card_le_card (t := .range (2 ^ l)) (by simp [Finset.subset_iff]), Finset.card_range, show 4 = 2 * 2 from rfl, mul_pow, ← Nat.div_div_eq_div_mul,
    Nat.mul_div_le]

structure Sizes where
  Tiny : ℝ → Set F → Prop
  finite {δ R} : Tiny δ R → R.Finite
  mono {δ R R'} (g : 𝔖) : Tiny δ R → R' ⊆ (g • ·) '' R → Tiny δ R'
  tens {δ R R'} : Tiny (δ / 3) R → Tiny (δ / 3) R' → Tiny δ (tens R R')
  small (W : I → Finset F) {Λ ε : ℝ} : 0 < Λ → 0 < ε → ∃ δ > 0, ∀ Z : I → Finset F, (∀ᶠ n in 𝒰, Tiny δ (Z n)) → 𝓒.tail (familyProduct 1 W ⊔ familyProduct Z W) Λ ≤ 𝓒.tail W Λ + ε
  cauchy {s : Set (E × (I → F))} {δ : ℝ} : s.Finite → (∀ p ∈ s, 𝓜.Mono (-p.1) p.2) → 0 < δ →
    ∀ᶠ m in 𝒰, ∀ᶠ n in 𝒰, Tiny δ ((fun p => ev (c.u p.1 n) * od (p.2 m)) '' s)
  top : Tendsto Term.κ c.𝔏.toFilter atTop
  base {Φ : I → Finset F → Prop} : (∀ Z : I → Finset F, 𝓜.Below Z 0 → (∀ δ > 0, ∀ᶠ n in 𝒰, Tiny δ (Z n)) → ∀ᶠ n in 𝒰, Φ n (Z n)) → ∀ᶠ j in c.𝔏.toFilter, Φ j.n j.P
  narrow {H : Val E → ℝ} : IsPolytope H → 0 ≤ H → ∃ Z : ℕ → I → Finset F, (∀ m, 𝓜.Fills (Z m) (Toric.points (((m : ℚ) + 1)⁻¹ • H))) ∧
    ∀ δ > 0, ∀ᶠ m in atTop, ∀ᶠ n in 𝒰, Tiny δ (Z m n)
  rays {Q : Val E → ℝ} {δ s : ℝ} : IsPolytope Q → 0 ≤ Q → 0 < δ → 0 < s → ∃ W, 𝓜.Fills W (Toric.points Q) ∧ ∃ e, ∃ C > 0, ∀ᶠ j in c.𝔏.toFilter,
    ∃ μ ≥ 1, ∃ R : Ray K F e μ δ, Tiny s R.prod ∧ excess K (C * μ) (Variety.tens (Variety.tens (W j.n) j.P) R.prod) ∅ ≤ δ

variable {c} (σ : c.Sizes) {Z : I → Finset F}

def Sizes.Narrow (δ : ℝ) (N : Set c.G) : Prop :=
  ∃ (g : 𝔖) (t : Set (E × F)), t.Finite ∧ (g • ·) '' N ⊆ (fun p => c.x p.1 * ι p.2) '' t ∧ ∀ᶠ n in 𝒰, σ.Tiny δ ((fun p => ev (c.u p.1 n) * od p.2) '' t)

omit [Module ℚ E] in
theorem Sizes.eventually_narrow {A S δ} (h : c.Monomial A S) (p : 0 < δ) :
    ∀ᶠ n in 𝒰, ∀ R, σ.Tiny (δ / 3) R → ∀ (g : 𝔖) N, (g • ·) '' N ⊆ Variety.tens (A n) (ι '' R) → σ.Narrow δ N := by
  obtain ⟨s, f, m, l⟩ := h
  obtain ⟨g, e⟩ := exists_assoc
  filter_upwards [σ.cauchy f (fun p i => (m p i).2) (div_pos p three_pos)] with n h R r γ N sub
  refine ⟨γ, image2 (fun p r => (p.1, ev (p.2 n) * od r)) s R, f.image2 _ (σ.finite r), sub.trans (tens_subset.2 ?_), h.mono fun k h => σ.mono g (σ.tens h r) ?_⟩
  · rintro a i _ ⟨r, j, rfl⟩
    obtain ⟨p, u, rfl⟩ := l n i
    exact ⟨_, mem_image2_of_mem u j, by simp [mul_assoc]⟩
  · rintro _ ⟨_, ⟨p, i, r, j, rfl⟩, rfl⟩; exact ⟨_, mul_mem_tens ⟨p, i, rfl⟩ j, by simp [e, mul_assoc]⟩

variable (c) in
def pad (g : Grid E r) (J : ℕ) (Z : I → Finset F) (D : Val E → ℝ) (n : I) : Set c.G := padOf c.x g.group (c.std (g.box J) Z n) D

omit [Module ℚ E] in
theorem padOf_tens (g) (A P : Set c.G) (D) : padOf c.x g (tens A P) D = tens (padOf c.x g A D) P := by simp [padOf, tens, image_mul, image_image, mul_assoc]

theorem graded_pad {g : Grid E r} {a} (h : IsPolytope H) (q : IsPolytope Q) (z : 𝓜.Below Z (Toric.points H))
    (l : {φ ∈ g.group | ∀ G : Val E, G φ ≤ Q G} ⊆ g.box a) (J) : c.Graded (c.pad g J Z Q) (Toric.points (Q + H)) (g.box (a + J)) :=
  ((c.graded_std _ z).x_mul (g.finite Q)).mono le_rfl ((add_subset_add_right fun _ => And.right).trans (Toric.points_add q h).ge)
    ((add_subset_add_right l).trans (g.add_subset ..))

omit [Module ℚ E] in
theorem full_pad {g : Grid E r} {a} (h : IsPolytope H) (q : IsPolytope Q) (z : 𝓜.Fills Z (Toric.points H)) (l : {φ ∈ g.group | ∀ G : Val E, G φ ≤ Q G} ⊆ g.box a)
    (fine : ∀ ψ ∈ Toric.points Q, ∃ φ ∈ Toric.points Q, φ ∈ g.group ∧ ψ - φ ∈ Toric.points H) (J) : c.Full (c.pad g (a + J) Z Q) (Toric.points Q) (g.box J) := fun k i => by
  have := (g.finite Q).fintype
  choose B P p below above sub using fun φ : {φ ∈ g.group | ∀ G : Val E, G φ ≤ Q G} => c.full_std _ h z _ (g.add (g.neg (l φ.2)) i)
  obtain ⟨R, r, le⟩ : ∃ R, IsPolytope R ∧ ∀ φ, P φ ≤ R :=
    ⟨_, .finsetSup' (P := (Option.elim · Q P)) Finset.univ_nonempty (by simpa [Option.forall, q] using p), fun φ => Finset.le_sup' (Option.elim · Q P) (Finset.mem_univ (some φ))⟩
  refine ⟨Finset.univ.sup B, R, r, .finsetSup fun φ _ => (below φ).mono fun _ m G => (m G).trans (le φ G), fun ψ m u mono => ?_, fun n => ?_⟩
  · obtain ⟨φ, i, j, m⟩ := fine _ m
    exact (above ⟨φ, j, i⟩ ψ (by simpa [add_assoc, neg_add_eq_sub, sub_add_eq_add_sub] using m) u mono).trans (.of_le (Finset.le_sup (by simp)))
  rintro _ ⟨_, ⟨b, m, rfl⟩, rfl⟩
  obtain ⟨φ, -, m⟩ := Finset.mem_sup.1 (Finset.sup_apply _ B n ▸ m)
  exact ⟨_, ⟨φ, φ.2, rfl⟩, _, sub φ n ⟨_, ⟨b, m, rfl⟩, rfl⟩, by simp [← mul_assoc, ← AddChar.map_add_eq_mul]⟩

omit [Module ℚ E] in
theorem Sizes.exists_small {W ε} (q : IsPolytope Q) (w : 𝓜.Fills W (Toric.points Q)) (p : 0 < ε) : ∃ δ > 0, ∀ Z : I → Set F, (∀ n, (Z n).Finite) →
    (∀ᶠ n in 𝒰, σ.Tiny δ (Z n)) → ∀ᶠ j in c.𝔏.toFilter, excess K j.κ (Variety.tens (Variety.tens (Z j.n) (W j.n)) j.P) (Variety.tens (Variety.tens 1 (W j.n)) j.P) ≤ ε := by
  obtain ⟨Λ, z, l⟩ := exists_pos_lt_mul (half_pos p) (Volume.vol Y Q)
  refine (σ.small W z (ε := ε / 2 / (Λ + 1)) (by positivity)).imp fun δ h => ⟨h.1, fun Z f t => ?_⟩
  lift Z to I → Finset F using f
  have e : 𝓒.tail (familyProduct 1 W) Λ = 𝓒.tail W Λ := by
    obtain ⟨g, h, -, e⟩ := exists_familyProduct 1 W
    rw [e, show g • (1 : I → Finset F) = 1 from funext fun n => Volume.copy_eq (by simp), one_mul, 𝓒.tail_copy z]
  have v := (c.hasMult q w Λ z).trans_le (min_le_left ..)
  filter_upwards [(((c.reads (familyProduct 1 W ⊔ familyProduct Z W) z).const_mul (Λ + 1)).sub ((c.reads (familyProduct 1 W) z).const_mul Λ)).eventually_le_const (u := ε) (by
    grw [h.2 Z t, e, mul_add, mul_div_cancel₀ _ (by positivity)]; nlinarith)] with j l
  exact (le_sub_iff_add_le.2 (excess_add_le (Nat.cast_pos.2 j.pos) z ..)).trans (by simpa [union_tens] using l)

set_option maxHeartbeats 400000 in
include σ in
theorem Sizes.exists_variety [Module.Finite ℚ E] (poly : IsPolytope H) (absorbs : ∀ φ, ∃ c > 0, ∀ G : Val E, G φ ≤ c * H G) (big : 0 < Volume.vol Y H) :
    ∃ X : Variety K E d, X.numbers = Y := by
  classical
  have pos : 0 ≤ H := fun G => let ⟨_, p, h⟩ := absorbs 0; nonneg_of_mul_nonneg_right (by simpa using h G) p
  obtain ⟨Z, fills, tiny⟩ := σ.narrow poly pos
  choose g mem using exists_grid (E := E)
  have thin (m : ℕ) : IsPolytope (((m : ℚ) + 1)⁻¹ • H) := poly.smul (by positivity)
  replace mem φ : ∀ᶠ s in atTop, φ ∈ (g s).group := (eventually_ge_atTop {φ}).mono fun s l => mem s φ (by simpa using l)
  have fine (m : ℕ) Q : ∀ᶠ s in atTop, ∀ ψ ∈ Toric.points Q, ∃ φ ∈ Toric.points Q, φ ∈ (g s).group ∧ ψ - φ ∈ Toric.points (((m : ℚ) + 1)⁻¹ • H) := by
    obtain ⟨t, sub, h⟩ := exists_cover_of absorbs Q (Nat.one_div_pos_of_nat (n := m))
    filter_upwards [t.eventually_all.2 fun φ _ => mem φ] with s i ψ j
    exact (h ψ j).imp fun φ h => ⟨sub φ h.1, i φ h.1, fun G => by simpa [Rat.smul_def] using h.2 G⟩
  obtain ⟨ℱ, iff⟩ : ∃ ℱ : Filter (ℕ × Finset E × ℕ × Term F I), ∀ p : _ → Prop,
      (∀ᶠ j in ℱ, p j) ↔ ∀ᶠ m in atTop, ∀ᶠ s in atTop, ∀ᶠ J in atTop, ∀ᶠ j in c.𝔏.toFilter, p (m, s, J, j) := ⟨atTop.curry (atTop.curry (atTop.curry c.𝔏)), fun _ => .rfl⟩
  have : ℱ.NeBot := ⟨fun e => by simpa only [eventually_const] using (iff fun _ => False).1 (by simp [e])⟩
  have z s J := (g s).card_pos J
  refine exists_variety_of_filter ℱ Y c.scalar poly absorbs ((div_pos_iff_of_pos_right (by positivity)).1 big) (grid := fun j => (g j.2.1).group)
    (fun φ => by simpa only [iff, eventually_const] using mem φ) (fun _ => Grid.finite _)
    (base := fun j => Variety.tens (c.std ((g j.2.1).box j.2.2.1) (Z j.1) j.2.2.2.n) (ι '' j.2.2.2.P))
    (fun _ => finite_tens ((c.graded_std _ (fills _).1).finite _) (toFinite _)) (κ := fun j => j.2.2.2.κ * ((g j.2.1).box j.2.2.1).card)
    (fun _ => mul_pos (Term.pos _) (mod_cast z ..)) (tendsto_atTop_mono (fun _ => Nat.le_mul_of_pos_right _ (mod_cast z ..))
      (by simpa only [tendsto_atTop, iff, eventually_const] using σ.top)) (fun D p Λ q w l => ?_) (fun D p Λ q l w k => ?_) σ.Narrow
    (fun _ _ ⟨g, _, f, s, _⟩ => ((f.image _).subset s).of_finite_image (MulAction.injective g).injOn) (fun t q ε p => ?_) (fun δ p => ?_) fun s q n δ p => ?_ <;> simp only [iff, padOf_tens, Nat.cast_mul, mul_assoc]
  · filter_upwards [(tendsto_vol_add Y p poly).eventually_lt_const l] with m l
    refine .of_forall fun s => ?_
    obtain ⟨a, sub⟩ := (g s).exists_box D
    obtain ⟨W, f⟩ := c.fill (p.add (thin m))
    filter_upwards [(((g s).tendsto a 0).mul_const _).eventually_lt_const ((one_mul _).trans_lt l)] with J l
    have r := mul_pos (z s J) q
    refine (((c.tendsto_ex (((g s).box J).card * Λ) (c.pad (g s) J (Z m) D) ⊥).const_mul Λ).eventually_le_const (lt_of_le_of_lt ?_ l)).mono (by simp [pad])
    grw [zero_add, div_mul_eq_mul_div, le_div_iff₀' (z ..), ← c.ex_std_le (p.add (thin m)) f _ r, c.ex_triangle _ (c.std ((g s).box (a + J)) W),
      (graded_pad (thin m) p (fills m).1 sub J).ex_le (c.full_std _ (p.add (thin m)) f) r, zero_add, mul_assoc]
  · refine .of_forall fun m => (fine m D).mono fun s fine => ?_
    obtain ⟨a, sub⟩ := (g s).exists_box D
    obtain ⟨W, f⟩ := c.fill p
    refine eventually_of_add a (((((g s).tendsto a 0).mul_const _).eventually_lt_const ((one_mul _).trans_lt l)).mono fun J l => ?_)
    have r := mul_pos (z s (a + J)) q
    rw [zero_add, div_mul_eq_mul_div, div_lt_iff₀' (z ..)] at l
    refine ((c.tendsto_ex (((g s).box (a + J)).card * Λ) (c.pad (g s) (a + J) (Z m) D) ⊥).eventually_const_le (k.trans_le ?_)).mono (by simp [pad])
    grw [c.one_le_ex_std p f r l, c.ex_triangle _ (c.pad (g s) (a + J) (Z m) D), (c.graded_std _ f.1).ex_le (full_pad (thin m) p (fills m) sub fine J) r, zero_add]
  · have one := poly.ratCast_smul q.le
    have two : IsPolytope (0 + (2 * t : ℝ) • H) := by simpa [two_mul, add_smul] using one.add one
    obtain ⟨W, f⟩ := c.fill two
    refine (σ.exists_small two f (half_pos p)).imp fun δ h => ⟨h.1, fun N ⟨γ, T, fin, sub, tiny⟩ => ?_⟩
    replace tiny := h.2 (fun n => (fun p : E × F => ev (c.u p.1 n) * od p.2) '' T) (fun _ => fin.image _) tiny
    filter_upwards [(tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually_le_const (Rat.cast_pos.2 q)] with m le
    filter_upwards [fine m (0 + (2 * t : ℝ) • H), fin.eventually_all.2 fun p _ => mem p.1] with s fine mem
    obtain ⟨a, sa⟩ := (g s).exists_box ((t : ℝ) • H)
    obtain ⟨b, sb⟩ := (g s).exists_box (0 + (2 * t : ℝ) • H)
    obtain ⟨e, se⟩ := (fin.eventually_all.2 fun p i => (g s).mem (mem p i)).exists
    have lim := (g s).tendsto (e + (a + b)) b
    refine eventually_of_add b ((((lim.mul_const (ε / 2)).add ((lim.sub ((g s).tendsto 0 b)).mul_const (Volume.vol Y (0 + (2 * t : ℝ) • H)))).eventually_lt_const
      (u := ε) (by simpa)).mono fun J l => ?_)
    simp only [zero_add J, add_assoc] at l
    have x := c.ex_narrow (s := (g s).box (e + (a + (b + J)))) two f fin ((graded_pad (thin m) one (fills m).1 sa (b + J)).mono le_rfl
      (fun φ i G => (i G).trans (by simp [Rat.smul_def] at le ⊢; nlinarith [show 0 ≤ H G from pos G])) subset_rfl)
      (fun p i => (add_subset_add_right (by simpa using se p i)).trans ((g s).add_subset ..)) (Finset.card_pos.1 (Nat.cast_pos.1 (z s _))) tiny
    have inner : (g s).box J ⊆ (g s).box (e + (a + (b + J))) := (g s).mono (by omega)
    have ratio := (one_le_div (z s (b + J))).2 (Nat.cast_le.2 (Finset.card_le_card ((g s).mono (by omega : b + J ≤ e + (a + (b + J))))))
    generalize (g s).box (e + (a + (b + J))) = S at *
    refine ((c.tendsto_ex ((g s).box (b + J)).card (fun n => Variety.tens (od '' ((fun p => c.x p.1 * ι p.2) '' T)) (c.pad (g s) (b + J) (Z m) ((t : ℝ) • H) n))
      fun n => Variety.tens 1 (c.pad (g s) (b + J) (Z m) (0 + (2 * t : ℝ) • H) n)).eventually_le_const (lt_of_le_of_lt ?_ l)).mono fun j => le_trans ?_
    · refine (c.ex_triangle _ (fun n => Variety.tens 1 (c.std S W n)) _).trans (add_le_add ?_ ?_)
      · grw [c.ex_le_mul ratio, mul_div_cancel₀ _ (z ..).ne', x]
      rw [← sub_div, div_mul_eq_mul_div, le_div_iff₀' (z ..), ← Finset.cast_card_sdiff inner]
      exact c.ex_boundary two f (full_pad (thin m) two (fills m) sb fine J).one_tens (z ..)
    obtain ⟨γ', e⟩ := exists_move_on GaussianFoundations.TestsBoundedBy.odd (fin.image fun p => c.x p.1 * ι p.2).countable
    grw [← excess_tens_copy γ, sub, excess_assoc, one_tens, image_congr (f := od) e, excess_tens_copy]; rfl
  · obtain ⟨γ, e⟩ := exists_assoc
    refine (tiny (δ / 3 / 3) (by positivity)).mono fun m h => .of_forall fun s => .of_forall fun J =>
      σ.base (Φ := fun n P => σ.Narrow δ (Variety.tens (c.std ((g s).box J) (Z m) n) (ι '' P))) fun P _ k => ?_
    filter_upwards [h, k (δ / 3 / 3) (by positivity), σ.eventually_narrow (c.monomial_quots ((g s).box J)) p] with n h k l
    refine l _ (σ.tens h k) γ _ (subset_of_eq ?_)
    rw [image_tens ι]; simp only [std, tens_eq, image_image2]; exact image2_assoc (by simp [e, mul_assoc])
  have wide : IsPolytope ((n : ℝ) • H + H + H) := by fun_prop
  obtain ⟨W, f, e, C, C0, rays⟩ := σ.rays wide (by positivity) (div_pos p three_pos) (div_pos q three_pos)
  obtain ⟨V, v⟩ := c.fill poly
  refine ⟨2 * Module.finrank ℚ E + e, 2 * 8 ^ Module.finrank ℚ E * C, .of_forall fun m => .of_forall fun t => ?_⟩
  obtain ⟨a, sub⟩ := (g t).exists_box ((n : ℝ) • H)
  filter_upwards [eventually_ge_atTop a] with J le
  obtain ⟨R, mon⟩ := c.exists_ray (g t) J (div_pos p three_pos).le
  refine σ.base (Φ := fun i P => ∃ μ ≥ 1, ∃ R : Ray K c.G _ μ δ, σ.Narrow s R.prod ∧
    excess K (_ * μ) (Variety.tens (Variety.tens (c.pad (g t) J (Z m) ((n : ℝ) • H) i) (ι '' P)) R.prod) ∅ ≤ δ) fun P below _ =>
      (c.tendsto.frequently (Eventually.frequently ?_)).eventually
  have gr := (((graded_pad (thin m) (poly.natCast_smul n) (fills m).1 sub J).tens (c.graded_emb below)).tens mon.graded).mono (S' := (g t).box (4 * J)) le_rfl subset_rfl
    (by rw [add_zero]; exact ((g t).add_subset ..).trans ((g t).mono (by omega)))
  filter_upwards [rays, c.tendsto.eventually (σ.eventually_narrow mon q), c.eventually_excess_graded_le_standard wide f poly v big gr (by
    rw [add_zero, add_zero, ← Toric.points_add ((poly.natCast_smul n).add (thin m)) poly]
    exact fun _ i G => (i G).trans (by simpa [Rat.smul_def] using mul_le_of_le_one_left (pos G) (by simp [inv_le_one_iff₀]))) (half_pos p)]
    with j ⟨μ, l, R', tiny, few⟩ narrow le
  have same (A : Set c.G) : OpHom.id c.G '' A = A := image_id A
  obtain ⟨U, sub⟩ := (R j.n).exists_tens (K := K) R' (.id _) ι (by positivity) (by positivity) p fun a b u v i => by
    rw [same]; exact le_excess_tens c.tower a b u v i
  rw [same] at sub
  refine ⟨_, le_max_left .., U, narrow _ tiny 1 _ (by simpa), (excess_mono ?_ (tens_mono subset_rfl sub) subset_rfl).trans <|
    le_trans (by simpa only [empty_tens] using (excess_assoc (K := K) (F := c.G) _ _ _ ∅ ∅ ∅).ge) ((le (C * μ) R'.prod).trans (by linarith))⟩
  grw [← le_max_right, (g t).card, show 2 * (4 * J) + 1 ≤ 8 * (J + 1) by omega]; push_cast [mul_pow]; linarith

end Cover

end Grand.Variety
