import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Local.Line.Main

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Far.Line
open CategoryTheory Limits RamanujanBound RamanujanBound.Axes Transport Finset
open GenericFibreTheory.Rational (Spaces)
attribute [local instance] Abelian.hasFiniteBiproducts

section
variable {𝒞 : Type*} [Category 𝒞] [Abelian 𝒞] {σ J : Type} [CommMonoid σ] [Fintype J] {M Z : 𝒞} {N : J → 𝒞} (u s : ∀ j, M ⟶ N j) (n : ℕ)

structure IsLadder [DecidableEq J] (f : (J → ℕ) → (Z ⟶ M)) : Prop where
  zero {w j} : n ≤ w j → f w = 0
  step (w j) : f (w + Pi.single j 1) ≫ u j = f w ≫ s j

variable [DecidableEq J]

theorem exists_ladders : ∃ (L : 𝒞) (π : (J → ℕ) → (L ⟶ M)), IsLadder u s n π ∧ Mono (biproduct.lift fun w : J → Fin n => π (w ·)) ∧
    ∀ ⦃Z⦄ ⦃f : _ → (Z ⟶ M)⦄, IsLadder u s n f → ∃ g, ∀ w, g ≫ π w = f w := by
  let p (w : J → ℕ) : ⨁ (fun _ : J → Fin n => M) ⟶ M := if h : ∀ j, w j < n then biproduct.π _ fun j => ⟨_, h j⟩ else 0
  let e := biproduct.lift fun x : (J → Fin n) × J => p ((fun j => (x.1 j).1) + Pi.single x.2 1) ≫ u x.2 - p (x.1 ·) ≫ s x.2
  have zero {w j} (l : n ≤ w j) : p w = 0 := dif_neg fun h => l.not_gt (h j)
  refine ⟨kernel e, (kernel.ι e ≫ p ·), ⟨fun l => by rw [zero l, comp_zero], fun w j => ?_⟩, ?_, fun Z f h => ?_⟩
  · by_cases! h : ∀ j, w j < n
    · simpa [e, sub_eq_zero] using kernel.condition_assoc e (biproduct.π _ (fun j => ⟨_, h j⟩, j))
    obtain ⟨i, l⟩ := h
    simp [zero l, zero (w := w + Pi.single j 1) (j := i) (l.trans le_self_add)]
  · convert (inferInstance : Mono (kernel.ι e)); ext; simp [p]
  have key w : biproduct.lift (fun w : J → Fin n => f (w ·)) ≫ p w = f w := by
    by_cases! l : ∀ j, w j < n
    exacts [by simp [p, l], by rw [zero l.choose_spec, h.zero l.choose_spec, comp_zero]]
  exact ⟨kernel.lift e _ (biproduct.hom_ext _ _ fun _ => by simpa [e, reassoc_of% key, sub_eq_zero] using h.step ..), fun w => (kernel.lift_ι_assoc ..).trans (key w)⟩

end

variable {G B S R σ J : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜] [Ring R] [BigLength R]
  [CommMonoid σ] [Fintype J] [DecidableEq J] {M M' : GrMod 𝒜 (Spaces R)} (e : σ →* End M) (u s : J → Form 𝒜) (a : J → σ) (c : σ) (n : ℕ)

structure Enlarges (e' : σ × Multiplicative (J → ℕ) →* End M') (ι : M ⟶ M') : Prop where
  comm (m) : e m ≫ ι = ι ≫ e' (m, 1)
  zero {m} : e m = 0 → e' (m, 1) = 0
  old {s u m} : IsFraction s u (e m) → IsFraction s u (e' (m, 1))
  new (j) : IsFraction (s j) (u j) (e' (1, .ofAdd (Pi.single j 1)))
  nil (j) : e' ((1, .ofAdd (Pi.single j 1)) ^ n) = 0
  ratio (j) : e (a j) ≫ ι = e c ≫ ι ≫ e' (1, .ofAdd (Pi.single j 1))
  near (x) : isoError (ι.app x) ≤ (n ^ Fintype.card J + 2) * isoError (GrMod.Hom.app (e (c ^ (Fintype.card J * n))) x)

theorem len_le_sum {I : Type} [Fintype I] {K : Spaces R} {V : I → Spaces R} (f : ∀ i, K ⟶ V i) [Mono (biproduct.lift f)] : len K ≤ ∑ i, rank (f i) := by
  rw [← rank_of_mono (biproduct.lift f), show biproduct.lift f = biproduct.lift (fun _ => 𝟙 K) ≫ biproduct.map f by simp]
  exact (rank_comp_le_right ..).trans_eq (rank_biproduct_map f)

set_option maxHeartbeats 800000 in
theorem exists_enlarges (deg : ∀ j, (s j).g = (u j).g) (nil : ∀ j, e (a j ^ n) = 0)
    (ratio : ∀ j x y, GrMod.Hom.app (e (a j)) x ≫ M.act x y (u j).x = GrMod.Hom.app (e c) x ≫ M.act x y (s j).x) :
    ∃ (M' : _) (e' : _ →* End M') (ι : _), Enlarges e u s a c n e' ι := by
  let by' (y : Form 𝒜) (g) : M ⟶ M.twist g := (toTwistF _ _ y.cen g).app M
  obtain ⟨L, π, ladder, mono, lift⟩ := exists_ladders (fun j => biprod.lift (by' (u j) (u j).g) (e c))
    (fun j => biprod.lift (by' (s j) (u j).g) (e (a j))) n
  have ext {Z} {f g : Z ⟶ L} (h : ∀ w, f ≫ π w = g ≫ π w) : f = g := mono.1 _ _ (biproduct.hom_ext _ _ fun _ => by simp [h])
  have inj x : Mono (biproduct.lift fun w : J → Fin n => (π (w ·)).app x) :=
    (biproduct.map_lift_mapBiprod (GrMod.eval _ _ x) _ fun w : J → Fin n => π (w ·)) ▸ mono_comp ..
  have rows {Z x} {f g : Z ⟶ L.obj x} (h : ∀ w, f ≫ (π w).app x = g ≫ (π w).app x) : f = g := (inj x).1 _ _ (biproduct.hom_ext _ _ fun _ => by simp [h])
  have step w j x : (π (w + Pi.single j 1)).app x ≫ M.act x (x + (u j).g) (u j).x = (π w).app x ≫ M.act x _ (s j).x :=
    GrMod.congr_app (show _ ≫ by' (u j) (u j).g = π w ≫ by' (s j) _ by simpa using ladder.step w j =≫ biprod.fst) x
  have other w j : π (w + Pi.single j 1) ≫ e c = π w ≫ e (a j) := by simpa using ladder.step w j =≫ biprod.snd
  have mul m k : e m ≫ e k = e (k * m) := (e.map_mul ..).symm
  choose E eq using fun m : σ × Multiplicative (J → ℕ) => lift (f := fun w => π (w + m.2.toAdd) ≫ e m.1) ⟨fun l => by rw [ladder.zero (l.trans le_self_add), zero_comp],
    fun w j => by
      rw [add_right_comm]; refine biprod.hom_ext _ _ ?_ ?_ <;> simp only [Category.assoc, biprod.lift_fst, biprod.lift_snd]
      · refine GrMod.hom_ext fun x => ?_
        change (π _).app x ≫ GrMod.Hom.app (e m.1) x ≫ M.act x (x + (u j).g) (u j).x = (π _).app x ≫ GrMod.Hom.app (e m.1) x ≫ M.act x _ (s j).x
        rw [← GrMod.Hom.comm (e m.1), ← GrMod.Hom.comm (e m.1), reassoc_of% step]
      rw [mul, mul, mul_comm, mul_comm (a j), ← mul, ← mul, reassoc_of% other]⟩
  let word (w : J → ℕ) := ∏ j, a j ^ w j * c ^ (n - w j)
  have dead {m j} (h : a j ^ n ∣ m) : e m = 0 := by obtain ⟨k, rfl⟩ := h; rw [map_mul, nil, zero_mul]
  have part w j : a j ^ w j ∣ word w := (dvd_mul_right ..).trans (dvd_prod_of_mem (fun j => a j ^ w j * c ^ (n - w j)) (mem_univ j))
  have last {w j} (l : n ≤ w j) : e (word w) = 0 := dead ((pow_dvd_pow _ l).trans (part w j))
  obtain ⟨ι, first⟩ := lift (f := (e <| word ·)) ⟨last, fun w j => by
    obtain l | l := le_or_gt n (w j)
    · simp only [last l, last (w := w + Pi.single j 1) (j := j) (l.trans le_self_add)]; exact zero_comp.trans zero_comp.symm
    obtain ⟨m, x, y⟩ : ∃ m, word (w + Pi.single j 1) = a j * m ∧ word w = c * m := ⟨a j ^ w j * c ^ (n - (w j + 1)) * ∏ i ∈ univ.erase j, a i ^ w i * c ^ (n - w i),
      (mul_prod_erase _ _ (mem_univ j)).symm.trans (by
        rw [← mul_assoc, ← mul_assoc, ← pow_succ']; exact congrArg₂ _ (by simp) (prod_congr rfl fun i m => by simp [ne_of_mem_erase m])),
      (mul_prod_erase _ _ (mem_univ j)).symm.trans (by rw [← mul_assoc, mul_left_comm, ← pow_succ']; congr 3; omega)⟩
    rw [x, y, ← mul, ← mul, Category.assoc, Category.assoc]
    refine _ ≫= biprod.hom_ext _ _ ?_ ?_ <;> simp only [Category.assoc, biprod.lift_fst, biprod.lift_snd]
    exacts [GrMod.hom_ext fun _ => ratio .., by rw [mul, mul, mul_comm]]⟩
  have app m w x : (E m).app x ≫ (π w).app x = (π (w + m.2.toAdd)).app x ≫ GrMod.Hom.app (e m.1) x := GrMod.congr_app (eq m w) x
  refine ⟨L, ⟨⟨E, ext fun _ => by simp [eq]⟩, fun x y => ext fun w => ?_⟩, ι, fun m => ext fun w => by simp [eq, first, reassoc_of% first, mul, mul_comm, -map_mul],
    fun z => ext fun w => (eq ..).trans (by rw [z]; exact comp_zero.trans zero_comp.symm), fun h => ⟨h.1, fun x y => rows fun w => by simp [(π w).comm, reassoc_of% app, h.2]⟩,
    fun j => ⟨deg j, fun x y => ?_⟩, fun j => ext fun w => (eq ..).trans (by rw [ladder.zero (j := j) (by simp)]; exact zero_comp.trans zero_comp.symm),
    fun j => ext fun w => ?_, fun x => ?_⟩
  · simp [eq, reassoc_of% eq, add_assoc]
  · obtain rfl | ne := eq_or_ne (x + (u j).g) y
    · exact rows fun w => by simp [(π w).comm, reassoc_of% app, step]
    rw [add_comm] at ne
    rw [L.act_of_ne (u j).mem ne, L.act_of_ne (s j).mem (deg j ▸ ne), comp_zero]
  · have := ι ≫= other w j
    simp only [reassoc_of% first, mul] at this
    simp only [Category.assoc, MonoidHom.coe_mk, OneHom.coe_mk, eq, first, reassoc_of% first, mul, toAdd_ofAdd, one_mul]
    rw [mul_comm, ← this, mul_comm]
  have kill (t : ℕ) : ∀ w : J → ℕ, ∑ j, w j ≤ t → kernel.ι ((π 0).app x) ≫ (π w ≫ e (c ^ t)).app x = 0 := by
    induction t with
    | zero => intro w l; rw [show w = 0 from funext (by simpa using l)]; exact (kernel.condition_assoc ..).trans zero_comp
    | succ t old =>
      intro w l
      obtain rfl | ⟨j, ne⟩ := (eq_or_ne w 0).imp_right Function.ne_iff.1
      · exact (kernel.condition_assoc ..).trans zero_comp
      obtain ⟨w, rfl⟩ : ∃ v, w = v + Pi.single j 1 := ⟨w - Pi.single j 1, funext fun i => by clear * - ne; by_cases h : i = j <;> simp_all; omega⟩
      rw [pow_succ, ← mul, reassoc_of% other, mul, mul_comm, ← mul, ← Category.assoc, GrMod.comp_app, reassoc_of% old w (by simpa [sum_add_distrib] using l), zero_comp]
  have same : ι.app x ≫ (π 0).app x = GrMod.Hom.app (e (c ^ (Fintype.card J * n))) x := (GrMod.congr_app (first 0) x).trans <| congrArg (fun m => GrMod.Hom.app (e m) x)
    (by simp only [word, Pi.zero_apply, pow_zero, one_mul, Nat.sub_zero, prod_const, card_univ, pow_mul'])
  replace kill (w : J → Fin n) := rank_add_rank_le ((Category.assoc ..).trans (kill (Fintype.card J * n) (w ·) (sum_le_card_nsmul _ _ n fun j _ => (w j).2.le)))
  generalize GrMod.Hom.app (e (c ^ (Fintype.card J * n))) x = γ at same kill
  have : Mono (biproduct.lift fun w : J → Fin n => kernel.ι ((π 0).app x) ≫ (π (w ·)).app x) := by
    convert mono_comp (kernel.ι ((π 0).app x)) (biproduct.lift fun w : J → Fin n => (π (w ·)).app x); exact biproduct.hom_ext _ _ (by simp)
  have small := (len_le_sum fun w : J → Fin n => kernel.ι ((π 0).app x) ≫ (π (w ·)).app x).trans
    (sum_le_card_nsmul _ _ (isoError γ) fun w _ => by linarith only [kill w, isoError_eq γ, rank_le_src γ])
  rw [len_kernel, card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow] at small
  linarith only [small, isoError_nonneg γ, isoError_eq γ, isoError_eq (ι.app x), rank_le_tgt ((π 0).app x), (congrArg rank same).ge.trans (rank_comp_le_left ..)]

end FormsAsCovers.Summit.Far.Line
