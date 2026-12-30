import Gln.GaussianModel.Cohomology.Classes.Sheaf.Regular

noncomputable section
namespace RamanujanBound.Variety.Rep
open CategoryTheory Function GaussianCohomology Finset

variable {k : Type} [Field k] {X : Variety k} {R : Type} [Ring R] [Algebra k R] {E F G : X.Rep R} {g h : X.G} {σ : Type} [Fintype σ] {w : ℕ}

theorem Short.like_left (s : E.Short F G) (n : X.Null G) : E.Like F := by
  obtain ⟨_, _, _, u, v, s, a, b, c⟩ := s
  refine (a.trans (like_of_isoOn u (.mk (.of_injective s.inj) (.of_null (null_quotient.2 fun m a ha => ?_))))).trans b.symm
  exact (c.mod.null n (v m) a ha).imp fun _ e => (s.exact _).1 (by rwa [map_smul])

theorem Short.like_right (s : E.Short F G) (n : X.Null E) : F.Like G := by
  obtain ⟨_, _, _, u, v, s, a, b, c⟩ := s
  refine (b.trans (like_of_isoOn v (.mk (.of_null fun m z => ?_) (.of_surjective s.surj)))).trans c.symm
  obtain ⟨m, rfl⟩ := (s.exact m).1 z
  exact map_mem_torsion _ (a.mod.null n m)

theorem like_pi {ι : Type} [Finite ι] (L : ι → X.Rep R) (i : ι) (h : ∀ j, j = i) : (pi L).Like (L i) :=
  letI : Unique ι := ⟨⟨i⟩, h⟩; like_of_bijective (piProj L i) (Equiv.piUnique fun i => L i).bijective

abbrev koszul (E : X.Rep R) (f : σ → X.Form) (p : ℕ) : X.Rep R := pi fun T : {T : Finset σ // #T = p} => E.twist (∑ i ∈ T.1, (f i).deg)

abbrev koszulD [LinearOrder σ] (E : X.Rep R) (f : σ → X.Form) (p : ℕ) : E.koszul f p ⟶ E.koszul f (p + 1) :=
  ⟨E.toMod.koszulD f p, fun r => Mod.koszulD_koszulMap (E.op r)⟩

theorem short_cycles (u : E ⟶ F) (v : F ⟶ G) (z : ∀ m, v (u m) = 0) (e : X.ExactOn .univ u.mod.hom v.mod.hom) : (ker u).Short E (ker v) :=
  .of_on (fromKer u) (lift u z) (.of_injective Subtype.val_injective)
    (.of_exact fun c => Subtype.ext_iff.trans (LinearMap.exact_subtype_ker_map u.hom c)) ((exactOn_iff_surjOn z).1 e)

theorem exists_cycles (K : ℕ → X.Rep R) (d : ∀ p, K p ⟶ K (p + 1)) (z : ∀ p m, d (p + 1) (d p m) = 0) (i : X.InjOn .univ (d 0).mod.hom)
    (e : ∀ p, X.ExactOn .univ (d p).mod.hom (d (p + 1)).mod.hom) :
    ∃ Z : ℕ → X.Rep R, (∀ p, (Z p).Short (K p) (Z (p + 1))) ∧ X.Null (Z 0) ∧ ∀ p, Subsingleton (K p) → X.Null (Z p) :=
  ⟨fun p => ker (d p), fun p => short_cycles _ _ (z p) (e p), (Mod.injOn_univ (d 0).mod).1 i, fun _ _ => Null.sub .of_subsingleton _⟩

theorem like_koszul (E : X.Rep R) (f : σ → X.Form) {p : ℕ} (T : Finset σ) (h : ∀ U, #U = p ↔ U = T) : (E.koszul f p).Like (E.twist (∑ i ∈ T, (f i).deg)) :=
  like_pi (fun T : {T : Finset σ // #T = p} => E.twist (∑ i ∈ T.1, (f i).deg)) ⟨T, (h T).2 rfl⟩ fun U => Subtype.ext ((h _).1 U.2)

theorem exists_koszul (E : X.Rep R) {f : σ → X.Form} (z : X.NoZero f) : ∃ Z : ℕ → X.Rep R, (∀ p, (Z p).Short (E.koszul f p) (Z (p + 1))) ∧
    X.Null (Z 0) ∧ X.Null (Z (Fintype.card σ + 1)) ∧ (Z 1).Like E ∧ (Z (Fintype.card σ)).Like (E.twist (∑ i, (f i).deg)) := by
  let := LinearOrder.lift' _ (Fintype.equivFin σ).injective
  obtain ⟨Z, s, a, b⟩ := exists_cycles (E.koszul f) (E.koszulD f) (fun p => Mod.koszulD_koszulD (M := E.toMod) (s := f) (p := p))
    ((Mod.injOn_koszulD (M := E.toMod) (s := f)).mono z.subset) fun p => (Mod.exactOn_koszulD (M := E.toMod) (s := f) (p := p)).mono z.subset
  replace b := b (Fintype.card σ + 1) ⟨fun _ _ => funext fun T => absurd (card_le_univ T.1) (by rw [T.2]; omega)⟩
  exact ⟨Z, s, a, b, ((s 0).like_right a).symm.trans ((E.like_koszul f ∅ fun _ => card_eq_zero).trans (E.like_twist_zero sum_empty)),
    ((s _).like_left b).trans (E.like_koszul f univ card_eq_iff_eq_univ)⟩

omit [Fintype σ] in
theorem _root_.RamanujanBound.Variety.System.sum_deg' (S : X.System σ) (T : Finset σ) : ∑ i ∈ T, (S.form i).deg = #T • S.deg := sum_const _

theorem card_subsets (w p : ℕ) : (Fintype.card {T : Finset (Fin w) // #T = p} : ℝ) ≤ 2 ^ w := by
  exact_mod_cast (Fintype.card_subtype_le _).trans (by simp)

theorem exists_short_twist (E : X.Rep R) (hh : X.Generated h) : ∃ (w : ℕ) (Q : X.Rep R), E.Short (pi fun _ : Fin w => E.twist h) Q := by
  obtain ⟨w, S, rfl⟩ := hh.exists_fin
  refine ⟨w, _, short_coker (piLift fun j => E.mul (S.form j)) (.of_null fun m z => mem_torsion_iff_radical.2 ?_)⟩
  exact S.irr_le.trans (Ideal.radical_mono (Ideal.span_le.2 (Set.range_subset_iff.2 fun j => congrFun z j)))

structure Cost (B : X.Rep R → ℝ → Prop) : Prop where
  left {E F G a b c} : Short E F G → B F a → B G b → a + b ≤ c → B E c
  middle {E F G a b c} : Short E F G → B E a → B G b → a + b ≤ c → B F c
  right {E F G a b c} : Short E F G → B E a → B F b → a + b ≤ c → B G c
  null {E : X.Rep R} : X.Null E → B E 0

namespace Cost
variable {B : X.Rep R → ℝ → Prop} (H : Cost B) {a c : ℝ}
include H

theorem like (b : B E a) (e : E.Like F) (l : a ≤ c) : B F c := H.right (e.short E.null_ker_id) (H.null E.null_ker_id) b (by simpa)
theorem mono (b : B E a) (l : a ≤ c) : B E c := H.like b (.refl _) l

theorem pi {ι : Type} [Fintype ι] {L : ι → X.Rep R} (b : ∀ i, B (L i) c) : B (pi L) (Fintype.card ι * c) := by
  classical
  exact pi_induction L (fun s E => B E (#s * c)) (fun _ n => by simpa using H.null n) fun s i n _ _ t a => H.middle t a (b i) (by simp [n, add_mul])

variable (S : X.System (Fin w)) (h0 : 0 ≤ c)
include h0

theorem koszul {p : ℕ} (b : B (E.twist (p • S.deg)) c) : B (E.koszul S.form p) (2 ^ w * c) :=
  H.mono (H.pi (c := c) fun T => by rwa [S.sum_deg', T.2]) (by gcongr; exact card_subsets w p)

theorem up (b : ∀ j < w, B (E.twist (j • S.deg)) c) : B (E.twist (w • S.deg)) (w * (2 ^ w * c)) := by
  obtain ⟨Z, s, a, -, -, e⟩ := E.exists_koszul (f := S.form) S.irr_le
  rw [S.sum_deg', card_univ, Fintype.card_fin] at e
  suffices ∀ p ≤ w, B (Z p) (p * (2 ^ w * c)) from H.like (this w le_rfl) e le_rfl
  intro p l
  induction p with
  | zero => simpa using H.null a
  | succ p ih => exact H.right (s p) (ih (by omega)) (H.koszul S h0 (b p l)) (by push_cast; linarith)

theorem down (b : ∀ j < w, B (E.twist ((j + 1) • S.deg)) c) : B E (w * (2 ^ w * c)) := by
  obtain ⟨Z, s, -, a, e, -⟩ := E.exists_koszul (f := S.form) S.irr_le
  rw [Fintype.card_fin] at a
  suffices ∀ n p, p + n = w → B (Z (p + 1)) (n * (2 ^ w * c)) from H.like (this w 0 (by simp)) e le_rfl
  intro n
  induction n with
  | zero => rintro p rfl; simpa using H.null a
  | succ n ih => exact fun p _ => H.left (s _) (H.koszul S h0 (b p (by omega))) (ih _ (by omega)) (by push_cast; linarith)

theorem window (b : ∀ j < w, B (E.twist (g + j • S.deg)) c) (m : ℤ) : B (E.twist (g + m • S.deg)) ((w * 2 ^ w + 1) ^ (m.natAbs + 1) * c) := by
  suffices ∀ (n : ℕ) (m : ℤ), -n ≤ m → m < w + n → B (E.twist (g + m • S.deg)) ((w * 2 ^ w + 1) ^ n * c) from this _ _ (by omega) (by omega)
  intro n
  induction n with
  | zero => intro m l u; lift m to ℕ using l; simpa using b m (by omega)
  | succ n ih =>
    intro m l u
    have pos : 0 ≤ ((w : ℝ) * 2 ^ w + 1) ^ n * c := by positivity
    have le : w * (2 ^ w * (((w : ℝ) * 2 ^ w + 1) ^ n * c)) ≤ (w * 2 ^ w + 1) ^ (n + 1) * c := by rw [pow_succ]; linarith
    by_cases x : m < -n
    · exact H.mono (H.down S pos fun j _ => H.like (ih (m + j + 1) (by omega) (by omega)) (E.like_twist _ _ _ (by module)).symm le_rfl) le
    by_cases y : m < w + n
    · exact H.mono (ih m (by omega) y) (by gcongr <;> simp)
    exact H.like (H.up (E := E.twist (g + (m - w) • S.deg)) S pos fun j _ =>
      H.like (ih (m - w + j) (by omega) (by omega)) (E.like_twist _ _ _ (by module)).symm le_rfl) (E.like_twist _ _ _ (by module)) le

theorem untwist {n : ℕ} (b : ∀ j < w, B (E.twist ((n + j) • S.deg)) c) : B E ((w * 2 ^ w + 1) ^ (n + 1) * c) :=
  H.like (H.window (E := E) (g := n • S.deg) S h0 (by simpa only [add_smul] using b) (-n)) E.like_twist_zero (by simp)

end Cost

variable [X.Projective] {B : Type*} [AddCommGroup B] {μ : X.Rep R → B}

theorem AdditiveOn.null (a : Additive μ) (n : X.Null E) : μ E = 0 := by
  have s := isSheaf_of_null n
  simpa using a ((Like.refl E).short n) s s s

theorem AdditiveOn.like (a : Additive μ) (e : E.Like F) (s : E.IsSheaf) : μ E = μ F := by
  rw [a (e.short E.null_ker_id) (isSheaf_of_null E.null_ker_id) s (e.isSheaf s), a.null E.null_ker_id, zero_add]

variable [RegularRing R]

theorem AdditiveOn.pi (a : Additive μ) {ι : Type} [Fintype ι] {L : ι → X.Rep R} (s : ∀ i, (L i).IsSheaf) : μ (pi L) = ∑ i, μ (L i) := by
  classical
  refine (pi_induction L (fun s E => E.IsSheaf ∧ μ E = ∑ i ∈ s, μ (L i)) (fun _ n => ⟨isSheaf_of_null n, a.null n⟩) fun _ i n _ _ t h => ?_).2
  have m := t.isSheaf₂ h.1 (s i)
  exact ⟨m, by rw [a t h.1 m (s i), sum_insert n, h.2, add_comm]⟩

theorem isSheaf_cycles (s : E.IsSheaf) {f : σ → X.Form} {Z : ℕ → X.Rep R} (t : ∀ p, (Z p).Short (E.koszul f p) (Z (p + 1))) (n : X.Null (Z 0)) :
    ∀ p, (Z p).IsSheaf
  | 0 => isSheaf_of_null n
  | p + 1 => (t p).isSheaf₃ (isSheaf_cycles s t n p) (.pi fun _ => s.twist _)

theorem AdditiveOn.koszul (a : Additive μ) (s : E.IsSheaf) {σ : Type} [Fintype σ] {f : σ → X.Form} (z : X.NoZero f) :
    ∑ T : Finset σ, (-1 : ℤ) ^ #T • μ (E.twist (∑ i ∈ T, (f i).deg)) = 0 := by
  obtain ⟨Z, t, x, y, -⟩ := E.exists_koszul z
  have c := isSheaf_cycles s t x
  rw [← sum_fiberwise_of_maps_to (g := card) (t := range (Fintype.card σ + 1)) fun T _ => mem_range_succ_iff.2 (card_le_univ T)]
  refine (sum_congr rfl fun p _ => ?_).trans ((sum_range_sub' (fun p => (-1 : ℤ) ^ p • μ (Z p)) _).trans (by simp [a.null x, a.null y]))
  rw [pow_succ, mul_neg_one, neg_smul, sub_neg_eq_add, ← smul_add, ← a (t p) (c _) (.pi fun _ => s.twist _) (c _), a.pi fun _ => s.twist _, smul_sum,
    sum_subtype (p := fun T => #T = p) _ (by simp)]
  exact sum_congr rfl fun T _ => by rw [T.2]

end RamanujanBound.Variety.Rep
