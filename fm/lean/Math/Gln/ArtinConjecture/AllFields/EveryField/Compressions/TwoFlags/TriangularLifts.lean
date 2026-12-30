import Gln.ArtinConjecture.AllFields.EveryField.Compressions.TwoFlags.IntegralGerms
import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.Tripod.LocalDataSmoothness
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.TwoFlagLocus.Blocks
noncomputable section
namespace ArtinAllFields.EF.Rat.Two
open ArtinSoluble ArtinSoluble.CA Gal RankInduction₂ LocalAtP Filter IsLocalRing Function
open scoped Classical Matrix
variable {p : ℕ} [Fact p.Prime] {O B B' Λ J : Type} [CommRing O] [IsScal p O] [CommRing B] [Algebra O B] [CommRing B'] [CommRing Λ] [Algebra Λ B]
  {D : Setting p} {n b m : ℕ} {S : D.K.Lev} {v : WildPrime D.K}
open ArtinAllFieldsProofs.SmoothAdjoinEquations (lo hi bl block_mul_eq_add lo_val hi_val lo_or_hi)
open LocalAtP.Lo (At TriangularComponentFamily)

variable (v) in
def corner (y : Mat (n + n + 1) B) : Mat n B := if up v.1 then bl y lo hi else bl y hi lo
theorem corner_apply (y : Mat (n + n + 1) B) (a c) : corner v y a c = if up v.1 then y (lo a) (hi c) else y (hi a) (lo c) := by unfold corner; split <;> rfl
theorem corner_map (f : B → B') (y : Mat (n + n + 1) B) (a c) : corner v (y.map f) a c = f (corner v y a c) := by unfold corner; split <;> rfl

@[mk_iff] structure Tied (s : B) (y : Dec v.1 → Mat (n + n + 1) B) : Prop where
  eq : ∀ g a c, y g (hi a) (hi c) = y g (lo a) (lo c) + s * corner v (y g) a c
  tri : ∀ g a c, Out (up v.1) a c → corner v (y g) a c = 0
  tors : ∀ (g : Dec v.1) a, g.1 ∈ Tors v.1 → corner v (y g) a a = 0

theorem halves {Φ : Fin (n + n + 1 + 1) → Prop} : (∀ i, Φ i) ↔ (∀ a, Φ (lo a)) ∧ ∀ a, Φ (hi a) :=
  ⟨fun h => ⟨fun _ => h _, fun _ => h _⟩, fun h i => by obtain ⟨a, rfl⟩ | ⟨a, rfl⟩ := lo_or_hi i; exacts [h.1 a, h.2 a]⟩
theorem out_halves (u) (a c : Fin (n + 1)) : (Out u (lo a) (lo c) ↔ Out u a c) ∧ (Out u (hi a) (hi c) ↔ Out u a c) ∧ (Out u (hi a) (lo c) ↔ u) ∧ (Out u (lo a) (hi c) ↔ ¬ u) := by
  simp only [Out, Fin.lt_def, lo_val, hi_val]; cases u <;> simp <;> omega
theorem one_halves (a c : Fin (n + 1)) : (1 : Mat _ B) (lo a) (lo c) = (1 : Mat n B) a c ∧ (1 : Mat _ B) (hi a) (hi c) = (1 : Mat n B) a c ∧
    (1 : Mat _ B) (hi a) (lo c) = 0 ∧ (1 : Mat _ B) (lo a) (hi c) = 0 := by
  simp only [Matrix.one_apply, Fin.ext_iff, lo_val, hi_val]
  exact ⟨by simp, by simp, if_neg (by omega), if_neg (by omega)⟩

variable (v) in
structure IsTriangularBlock (s : B) (y : Mat (n + n + 1) B) (V X : Mat n B) : Prop where
  ll : ∀ a c, y (lo a) (lo c) = V a c
  lh : ∀ a c, y (lo a) (hi c) = if up v.1 then X a c else 0
  hl : ∀ a c, y (hi a) (lo c) = if up v.1 then 0 else X a c
  hh : ∀ a c, y (hi a) (hi c) = V a c + s * X a c

section
variable {s : B} {y y' : Mat (n + n + 1) B} {V X V' X' : Mat n B}
variable (v s V X) in
theorem exists_is : ∃ y, IsTriangularBlock v s y V X := by
  obtain ⟨e, h⟩ := Injective.hasLeftInverse (f := Sum.elim (lo (k := n)) hi) (by
    rintro (a | a) (c | c) <;> simp [Fin.ext_iff, lo_val, hi_val] <;> omega)
  have h₁ (a) : e (lo a) = _ := h (.inl a)
  have h₂ (a) : e (hi a) = _ := h (.inr a)
  refine ⟨(Matrix.fromBlocks V (.of fun a c => if up v.1 then X a c else 0) (.of fun a c => if up v.1 then 0 else X a c) (V + s • X)).submatrix e e, ?_⟩
  constructor <;> simp [h₁, h₂]
theorem IsTriangularBlock.unique (h : IsTriangularBlock v s y V X) (k : IsTriangularBlock v s y' V X) : y = y' := by simp [← Matrix.ext_iff, halves (n := n), h.1, h.2, h.3, h.4, k.1, k.2, k.3, k.4]
theorem IsTriangularBlock.corner (h : IsTriangularBlock v s y V X) : corner v y = X := by ext; rw [corner_apply, h.2, h.3]; split_ifs <;> rfl
theorem is_one : IsTriangularBlock v s 1 (1 : Mat n B) 0 := by constructor <;> simp [one_halves]
theorem IsTriangularBlock.map {F : Type} [FunLike F B B'] [RingHomClass F B B'] (h : IsTriangularBlock v s y V X) (f : F) : IsTriangularBlock v (f s) (y.map f) (V.map f) (X.map f) := by
  constructor <;> simp [h.1, h.2, h.3, h.4, apply_ite f]
theorem IsTriangularBlock.mul (h : IsTriangularBlock v s y V X) (k : IsTriangularBlock v s y' V' X') : IsTriangularBlock v s (y * y') (V * V') (.of fun a c => ∑ m, (V a m * X' m c + X a m * V' m c + s * (X a m * X' m c))) := by
  have this (i j) : (y * y') i j = ∑ m, (y i (lo m) * y' (lo m) j + y i (hi m) * y' (hi m) j) :=
    (congrFun₂ (block_mul_eq_add y y' (fun _ => i) fun _ => j) 0 0).trans (by rw [Finset.sum_add_distrib]; rfl)
  constructor <;> intro a c <;> rw [this] <;> simp only [h.1, h.2, h.3, h.4, k.1, k.2, k.3, k.4, Matrix.mul_apply, Matrix.of_apply, Finset.mul_sum, ← Finset.sum_add_distrib] <;>
    split_ifs <;> (first | refine Finset.sum_eq_zero fun _ _ => ?_ | refine Finset.sum_congr rfl fun _ _ => ?_) <;> ring
end

theorem Tied.is {s : B} {y : Dec v.1 → Mat (n + n + 1) B} (h : Tied s y) (g) (t : y g ∈ Gal.tri _ B (up v.1)) : IsTriangularBlock v s (y g) (bl (y g) lo lo) (corner v (y g)) := by
  refine ⟨fun _ _ => rfl, fun a c => ?_, fun a c => ?_, h.eq g⟩ <;> rw [corner_apply] <;> split_ifs with u
  exacts [rfl, t _ _ ((out_halves _ a c).2.2.2.2 u), t _ _ ((out_halves _ a c).2.2.1.2 u), rfl]

theorem at_wt {w} {y : Dec v.1 → Mat n B} (tri : ∀ g i k, Out (up v.1) i k → y g i k = 0) (one : y 1 = 1) (mul : ∀ g h, y (g * h) = y g * y h)
    (cont : ∀ i k, IsCont Λ fun g => y g i k) (tors : ∀ (g : Dec v.1) i, g.1 ∈ Tors v.1 → y g i i = 1)
    (wt : ∀ (g : Dec v.1) (i : Fin (n + 1)) h, Cond.wt { wt := w } v i = some h → g.1.1 ∈ v.1.place.I → y g i i = epow O g.1 h) : At { wt := w } v O Λ y :=
  ⟨tri, one, mul, cont, tors, wt, fun _ _ _ a => a.choose_spec.1.elim, fun _ _ _ => False.elim, fun _ _ _ => False.elim⟩

theorem at_lo {y : Dec v.1 → Mat (n + n + 1) B} (h : At (RankInduction₂.blk D b) v O Λ y) : At (RankInduction₂.blk D b) v O Λ fun g => bl (y g) lo lo := by
  refine at_wt (fun g a c o => h.tri g _ _ ((out_halves _ a c).1.2 o)) (by ext; simp [h.one, one_halves]) (fun g k => ?_) (fun _ _ => h.cont _ _) (fun g _ => h.tors g _)
    fun g i k e => h.wt g (lo i) k (by rwa [lo_val])
  rw [h.mul, block_mul_eq_add, add_eq_left]
  by_cases u : up v.1
  · exact mul_eq_zero_of_right _ (Matrix.ext fun a c => h.tri k _ _ ((out_halves _ a c).2.2.1.2 u))
  · exact mul_eq_zero_of_left (Matrix.ext fun a c => h.tri g _ _ ((out_halves _ a c).2.2.2.2 u)) _

variable {E : LocalAtP.Scal O} {R R' T Q : ArtinLocalAlgebra E.κ} {s : R} {re : T →ₐ[E.κ] R} {im : T →ₗ[E.κ] R} {f : R →ₐ[E.κ] R'}
section
variable (one : im 1 = 0) (mul : ∀ a b, im (a * b) = re a * im b + im a * re b + s * (im a * im b))
include one mul

theorem of_quad (le : b + 2 * D.b ≤ n) {Y : Dec v.1 → Mat n T} (h : At {} v O E.Λ Y) (k : At (RankInduction₂.blk D b) v O E.Λ fun g => (Y g).map re) {y : Dec v.1 → _}
    (e : ∀ g, IsTriangularBlock v s (y g) ((Y g).map re) ((Y g).map im)) : At (RankInduction₂.blk D b) v O E.Λ y ∧ Tied s y := by
  have tri (g a c) : Out (up v.1) a c → Y g a c = 0 := h.tri g a c
  have cX (a c) : IsCont E.Λ fun g => (Y g).map im a c := (h.cont a c).map (im.restrictScalars E.Λ)
  refine ⟨at_wt ?_ ((e 1).unique ?_) (fun a c => (e _).unique ?_) ?_ ?_ (fun g => halves.2 ⟨?_, fun a _ w => ?_⟩), ?_⟩
  · simp +contextual [halves (n := n), out_halves, (e _).1, (e _).2, (e _).3, (e _).4, tri]
  · convert is_one (n := n) (v := v) (s := s) using 1
    exacts [k.one, by ext; simp [h.one, Matrix.one_apply, apply_ite im, one]]
  · convert (e a).mul (e c) using 1
    exacts [k.mul a c, by ext; simp [h.mul, Matrix.mul_apply, mul]]
  · simp only [halves (n := n), (e _).1, (e _).2, (e _).3, (e _).4]
    refine ⟨fun a => ⟨k.cont a, fun c => ?_⟩, fun a => ⟨fun c => ?_, fun c => (k.cont a c).add ((cX a c).map (.mulLeft E.Λ s))⟩⟩ <;> split_ifs
    exacts [cX a c, .const 0, .const 0, cX a c]
  · intro g; simp +contextual [halves (n := n), (e _).1, (e _).4, one, h.tors]
  · simp only [(e _).1, lo_val]; exact k.wt g
  · have := (LocalAtP.Lo.blk_wt.1 w).1.2.2; rw [hi_val] at this; omega
  · constructor <;> intro g <;> simp +contextual [(e _).corner, (e _).1, (e _).4, one, h.tors, tri]

theorem to_quad {π : T →ₐ[E.κ] Q} (ker : ∀ a c, π a = π c ↔ re a = re c ∧ f (im a) = f (im c)) {y : Dec v.1 → Mat (n + n + 1) R'} (h : At (RankInduction₂.blk D b) v O E.Λ y)
    (t : v ∈ DistinguishedWildPrimes D → Tied (f s) y) {V : Dec v.1 → Mat n R} (k : At (RankInduction₂.blk D b) v O E.Λ V) (fV : ∀ g a c, f (V g a c) = y g (lo a) (lo c))
    (σ : R × R' →ₗ[E.κ] T) (hσ : ∀ a, re (σ a) = a.1 ∧ f (im (σ a)) = a.2) :
    At {} v O E.Λ fun g => .of fun a c => π (σ (V g a c, if v ∈ DistinguishedWildPrimes D then corner v (y g) a c else 0)) := by
  have e1 : π (σ (1, 0)) = 1 := by rw [← map_one π, ker]; simp [hσ, one]
  have e0 : π (σ (0, 0)) = 0 := by rw [Prod.mk_zero_zero, map_zero, map_zero]
  refine at_wt (fun g a c o => ?_) (Matrix.ext fun a c => ?_) (fun g g' => Matrix.ext fun a c => ?_) (fun a c => ?_) (fun g a o => ?_) nofun <;>
    simp only [Matrix.mul_apply, Matrix.of_apply]
  · rw [k.tri g a c o, ite_eq_right_iff.2 fun m => (t m).tri g a c o, e0]
  · rw [k.one, h.one, (is_one (s := 0)).corner, Matrix.zero_apply, ite_self]; simp only [Matrix.one_apply]; split <;> assumption
  · simp only [← map_mul π, ← map_sum π, ker]
    simp only [map_sum, map_mul, map_add, mul, hσ, fV, k.mul, Matrix.mul_apply, true_and]
    split_ifs with m
    · rw [h.mul, (((t m).is g (h.tri g)).mul ((t m).is g' (h.tri g'))).corner]; rfl
    · simp
  · have : IsCont E.Λ fun g => if v ∈ DistinguishedWildPrimes D then corner v (y g) a c else 0 := by
      simp only [corner_apply]; split_ifs; exacts [h.cont _ _, h.cont _ _, .const 0]
    have e (a c) : π (σ (a, c)) = π (σ (a, 0)) + π (σ (0, c)) := by simp [← map_add]
    rw [funext fun g => e (V g a c) _]
    exact ((k.cont a c).map ((π.toLinearMap ∘ₗ σ ∘ₗ .inl _ _ _).restrictScalars E.Λ)).add (this.map ((π.toLinearMap ∘ₗ σ ∘ₗ .inr _ _ _).restrictScalars E.Λ))
  · rw [k.tors g a o, ite_eq_right_iff.2 fun m => (t m).tors g a o, e1]
end

theorem lift_tied (le : b + 2 * D.b ≤ n) (onto : Surjective f) (nil : R.r s = 0) {y : TriangularComponentFamily D (n + n + 1) R'} (h : ∀ v, At (RankInduction₂.blk D b) v O E.Λ (y v))
    (t : ∀ v ∈ DistinguishedWildPrimes D, Tied (f s) (y v)) {y₀ : TriangularComponentFamily D _ E.Λ} (r : ∀ v g i k, R'.r (y v g i k) = algebraMap _ _ (y₀ v g i k))
    (m : ∀ v g i k, (y₀ v g - 1) i k ∈ maximalIdeal _) (av : (LocalAtP.Lo.flag 0 y₀).Avoids O 1 ⊥) (v) :
    ∃ Y, At (RankInduction₂.blk D b) v O E.Λ Y ∧ (v ∈ DistinguishedWildPrimes D → Tied s Y) ∧ ∀ g, (Y g).map f = y v g := by
  by_cases hv : v ∈ DistinguishedWildPrimes D; swap
  · obtain ⟨Y, a, e⟩ := LocalAtP.Lo.K.lift LocalAtP.Lo.par_blk.toValid id onto h r m av
    exact ⟨_, a v, (absurd · hv), fun g => Matrix.ext (e v g)⟩
  have m (v g a c) : (bl (y₀ v g) lo lo - 1) a c ∈ maximalIdeal _ := by have := m v g (lo a) (lo c); rwa [Matrix.sub_apply, (one_halves a c).1] at this
  have av : (LocalAtP.Lo.flag 0 fun v g => bl (y₀ v g) lo lo).Avoids O 1 ⊥ := fun v a c ne => av v (i := lo a) (j := lo c) (by simpa only [ne_eq, Fin.ext_iff, lo_val] using ne)
  obtain ⟨V, k, fV⟩ := LocalAtP.Lo.K.lift LocalAtP.Lo.par_blk.toValid id onto (fun v => at_lo (h v)) (y₀ := fun v g => bl (y₀ v g) lo lo) (fun v g _ _ => r v g _ _) m av
  obtain ⟨T, re, im, su, one, mul⟩ := exists_quad nil
  obtain ⟨Q, π, sπ, ker⟩ := Form.exists_quot T ⟨⟨⟨{a | re a = 0 ∧ f (im a) = 0}, by simp +contextual⟩, by simp⟩, by simp +contextual [mul]⟩ (by simp [Ideal.eq_top_iff_one, -Submodule.mk_eq_top])
  have ker (a c) : π a = π c ↔ re a = re c ∧ f (im a) = f (im c) := by simpa [sub_eq_zero] using ker (a - c)
  obtain ⟨σ, hσ⟩ := (re.toLinearMap.prod (f.toLinearMap ∘ₗ im)).exists_rightInverse_of_surjective (LinearMap.range_eq_top.2 fun ⟨a, c⟩ => by
    obtain ⟨c, rfl⟩ := onto c
    obtain ⟨t, rfl, rfl⟩ := su a c
    exact ⟨t, rfl⟩)
  have hσ (a) : re (σ a) = a.1 ∧ f (im (σ a)) = a.2 := Prod.ext_iff.1 (LinearMap.congr_fun hσ a)
  obtain ⟨Y, hY, e⟩ := LocalAtP.Lo.K.lift (𝔠 := {}) ⟨nofun, fun _ => False.elim⟩ id sπ (fun v => to_quad one mul ker (h v) (t v) (k v) (fV v) σ hσ) (y₀ := fun v g => bl (y₀ v g) lo lo)
    (fun v g a c => by rw [Matrix.of_apply, Lat.r_map, ← Lat.r_map re, (hσ _).1, ← Lat.r_map f, fV]; exact r ..) m av
  have e := e v
  simp only [Matrix.of_apply, ker, hσ, if_pos hv] at e
  have eV (g) : (Y v g).map re = V v g := Matrix.ext fun a c => (e g a c).1
  choose Z is using fun g => exists_is v s ((Y v g).map re) ((Y v g).map im)
  obtain ⟨a, ti⟩ := of_quad one mul le (hY v) (by simpa only [eV] using k v) is
  refine ⟨Z, a, fun _ => ti, fun g => ((is g).map f).unique ?_⟩
  convert (t v hv).is g ((h v).tri g) using 1 <;> ext <;> simp only [Matrix.map_apply, e, fV]

end ArtinAllFields.EF.Rat.Two
