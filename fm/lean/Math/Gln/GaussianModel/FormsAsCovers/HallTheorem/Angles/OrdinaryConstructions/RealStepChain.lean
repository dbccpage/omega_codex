import Gln.GaussianModel.FormsAsCovers.HallTheorem.Angles.OrdinaryConstructions.WongGenericMatrix
import Gln.GaussianModel.FormsAsCovers.HallTheorem.Angles.Regular.BoundTransfer

noncomputable section

namespace FormsAsCovers.Hall.Angles.Ordinary

open CategoryTheory Limits Real Set RamanujanBound RamanujanBound.Slicing ZeroObject FormsAsCovers.Hall.Angles.Regular

structure Stock where
  𝒞 : Type 1
  [category : Category.{0} 𝒞]
  [preadditive : Preadditive 𝒞]
  [hasZero : HasZeroObject 𝒞]
  [sums : HasBinaryBiproducts 𝒞]
  O : ℚ → 𝒞
  k : ℚ → ℚ → ℕ
  sec (a δ : ℚ) : Fin (k a δ) → (O 0 ⟶ O a)

attribute [instance] Stock.category Stock.preadditive Stock.hasZero Stock.sums

structure Action {r : ℕ} (𝒮 : Stock) (s : Setting r) where
  Φ : 𝒮.𝒞 ⥤ s.D ⥤ s.D
  [additive : Φ.Additive]
  iso (a : ℚ) : Φ.obj (𝒮.O a) ≅ s.T a
  span : ∀ a > 0, ∀ δ > 0, ∀ ⦃X Q⦄ (q : (s.T a).obj X ⟶ Q), (∀ i, (Φ.map (𝒮.sec a δ i)).app X ≫ (iso a).hom.app X ≫ q = 0) →
    (∀ b ∈ Icc (-δ) a, ∀ j ≥ (1 : ℤ), Perp (((s.T b).obj X)⟦j⟧) Q) → q = 0
  zero (A : 𝒮.𝒞) {X : s.D} : IsZero X → IsZero ((Φ.obj A).obj X)
  nine {A B : 𝒮.𝒞} (x : A ⟶ B) {X Y Z : s.D} : IsExt X Y Z →
    IsExt (IsTri.cone ((Φ.map x).app X)).choose (IsTri.cone ((Φ.map x).app Y)).choose (IsTri.cone ((Φ.map x).app Z)).choose

attribute [instance] Action.additive

variable {r : ℕ} {𝒮 : Stock} {s : Setting r} {σ τ : Stability s.D}

namespace Action

variable (α : Action 𝒮 s)

def on (X : s.D) : 𝒮.𝒞 ⥤ s.D := α.Φ ⋙ (evaluation _ _).obj X

instance (X) : (α.on X).Additive := inferInstanceAs (α.Φ ⋙ (evaluation _ _).obj X).Additive

def cone (X : s.D) (x : Arrow 𝒮.𝒞) : s.D := (IsTri.cone ((α.Φ.map x.hom).app X)).choose

def apply (V : List (Arrow 𝒮.𝒞)) (X : s.D) : s.D := V.foldl α.cone X

theorem isExt (V) {X Y Z} (t : IsExt X Y Z) : IsExt (α.apply V X) (α.apply V Y) (α.apply V Z) := by
  induction V generalizing X Y Z with
  | nil => exact t
  | cons x V ih => exact ih (α.nine x.hom t)

theorem isZero (V) {X} (h : IsZero X) : IsZero (α.apply V X) := by
  induction V generalizing X with
  | nil => exact h
  | cons x V ih => exact ih ((IsTri.cone _).choose_spec.choose_spec.isExt.rot.isZero (α.zero _ h) (Functor.map_isZero _ (α.zero _ h)))

theorem congr (V) {X Y} (e : X ≅ Y) : Nonempty (α.apply V X ≅ α.apply V Y) :=
  (α.isExt V ((IsExt.id_zero X (isZero_zero _)).iso₂ e)).nonempty_iso₁₂ (α.isZero V (isZero_zero _))

theorem shift (V X) (j : ℤ) : Nonempty (α.apply V (X⟦j⟧) ≅ (α.apply V X)⟦j⟧) := by
  have e (j k : ℤ) (h : j + 1 = k) : α.apply V (X⟦k⟧) ≅ (α.apply V (X⟦j⟧))⟦(1 : ℤ)⟧ := (α.congr V ((shiftFunctorAdd' _ j 1 k h).app X)).some ≪≫
    ((α.isExt V (IsExt.id_zero (X⟦j⟧) (isZero_zero _)).rot).rot.nonempty_iso₂₃ (α.isZero V (isZero_zero _))).some
  induction j with
  | zero => exact ⟨(α.congr V (shiftZero ℤ X)).some ≪≫ (shiftZero ℤ _).symm⟩
  | succ j ih => exact ⟨e j _ rfl ≪≫ Functor.mapIso _ ih.some ≪≫ (shiftAdd ..).symm⟩
  | pred j ih => exact ⟨(shiftFunctor _ (1 : ℤ)).preimageIso ((e _ (-j) (by ring)).symm ≪≫ ih.some ≪≫ (shiftFunctorAdd' _ (-j - 1 : ℤ) 1 _ (by ring)).app _)⟩

def unit (X) : (α.on X).obj (𝒮.O 0) ≅ X := (α.iso 0 ≪≫ s.zero).app X

def twist (a X) : (α.on X).obj (𝒮.O a) ≅ (s.T a).obj X := (α.iso a).app X

def times {a} (y : 𝒮.O 0 ⟶ 𝒮.O a) (X) : X ⟶ (s.T a).obj X := (α.unit X).inv ≫ (α.on X).map y ≫ (α.twist a X).hom

@[reassoc] theorem comp_times {a} (y : 𝒮.O 0 ⟶ 𝒮.O a) {X Y} (f : X ⟶ Y) : f ≫ α.times y Y = α.times y X ≫ (s.T a).map f :=
  ((α.iso 0 ≪≫ s.zero).inv ≫ α.Φ.map y ≫ (α.iso a).hom).naturality f

theorem grows {S δ : ℝ} {η d : ℚ} (speed : Speed σ S) (S0 : 0 ≤ S) (η0 : 0 < η) (d0 : 0 < d) (small : S * d ≤ δ) (θ) {N X} (g : N ⟶ X) : ∃ (M : _) (f : M ⟶ X),
    (σ.rankFn θ).r g ≤ (σ.rankFn θ).r f + δ * σ.mass N ∧
      (σ.rankFn θ).r ((s.T η).map f) ≤ (σ.rankFn θ).r (biproduct.desc fun i => g ≫ α.times (𝒮.sec η d i) X) := by
  have pos : 0 ≤ δ := le_trans (by positivity) small
  refine ⟨_, σ.loι (θ + π / 2 - δ) N ≫ g, ?_, ?_⟩
  · have := rk_le_of_above σ (θ := θ) (σ.above_hi (θ + π / 2 - δ) N) pos
    grw [σ.mass_hi_le, ← dim_rankFn] at this
    linarith [(σ.rankFn θ).sylvester (σ.loι (θ + π / 2 - δ) N) g, (σ.rankFn θ).exact (σ.isTri (θ + π / 2 - δ) N), (σ.rankFn θ).le_tgt (σ.hiπ (θ + π / 2 - δ) N)]
  obtain ⟨Q, q, t⟩ := IsTri.cone (biproduct.desc fun i => g ≫ α.times (𝒮.sec η d i) X)
  have z (i) : α.times (𝒮.sec η d i) _ ≫ (s.T η).map (σ.loι (θ + π / 2 - δ) N ≫ g) ≫ q ≫ σ.hiπ (θ - π / 2) Q = 0 := by
    rw [← α.comp_times_assoc]; simpa using σ.loι _ N ≫= biproduct.ι _ i ≫= t.zero =≫ σ.hiπ _ Q
  simp only [times, Category.assoc] at z
  have := (σ.rankFn θ).add_le_dim <| α.span η η0 d d0 ((s.T η).map (σ.loι (θ + π / 2 - δ) N ≫ g) ≫ q ≫ σ.hiπ (θ - π / 2) Q)
    (fun i => zero_of_epi_comp (α.unit _).inv (z i)) fun b m j p =>
      ((speed.below S0 ((speed (-d)).below (σ.below_lo ..)) m.1).shift (θ := θ - π / 2) j (by
        have : (1 : ℝ) ≤ j := mod_cast p
        rw [Rat.cast_neg, abs_neg, abs_of_pos (mod_cast d0)]; grw [small, ← this]; angles)).perp (σ.above_hi ..)
  rw [rank_comp_hi q] at this
  linarith [(σ.rankFn θ).exact t]

end Action

theorem exists_diagonal (r) {k a} (y : Fin k → (𝒮.O 0 ⟶ 𝒮.O a)) : ∀ n, ∃ z : Fin k → (pow (𝒮.O 0) n ⟶ pow (𝒮.O a) n), ∀ (s : Setting r) (α : Action 𝒮 s) X,
    ∃ (e : _ ≅ pow X n) (f : _), ∀ l, (α.on X).map (z l) ≫ f = e.hom ≫ α.times (y l) _
  | 0 => ⟨0, fun _ α X => ⟨(α.on X).mapZeroObject, 0, fun _ => ((α.on X).map_isZero (isZero_zero _)).eq_of_src ..⟩⟩
  | n + 1 => show ∃ z : Fin k → (pow (𝒮.O 0) n ⊞ 𝒮.O 0 ⟶ pow (𝒮.O a) n ⊞ 𝒮.O a), ∀ (s : Setting r) (α : Action 𝒮 s) X,
      ∃ (e : (α.on X).obj (pow (𝒮.O 0) n ⊞ 𝒮.O 0) ≅ pow X n ⊞ X) (f : (α.on X).obj (pow (𝒮.O a) n ⊞ 𝒮.O a) ⟶ (s.T a).obj (pow X n ⊞ X)),
        ∀ l, (α.on X).map (z l) ≫ f = e.hom ≫ α.times (y l) (pow X n ⊞ X) by
    obtain ⟨z, h⟩ := exists_diagonal r y n
    refine ⟨fun l => biprod.map (z l) (y l), fun s α X => ?_⟩
    obtain ⟨e, f, h⟩ := h s α X
    have := preservesBinaryBiproducts_of_preservesBiproducts (α.on X)
    refine ⟨(α.on X).mapBiprod .. ≪≫ biprod.mapIso e (α.unit X), (α.on X).map biprod.fst ≫ f ≫ (s.T a).map biprod.inl +
      (α.on X).map biprod.snd ≫ (α.twist a X).hom ≫ (s.T a).map biprod.inr, fun l => ?_⟩
    simp only [Preadditive.comp_add, ← Functor.map_comp_assoc, biprod.map_fst, biprod.map_snd]
    simp only [Iso.trans_hom, Functor.mapBiprod_hom, biprod.mapIso_hom, biprod.map_eq, Preadditive.comp_add, Preadditive.add_comp, Category.assoc,
      biprod.lift_fst_assoc, biprod.lift_snd_assoc, α.comp_times (y l) biprod.inl, α.comp_times (y l) biprod.inr, Functor.map_comp, reassoc_of% h]
    simp [Action.times]

def powIso {X Y : s.D} (e : X ≅ Y) : ∀ n, pow X n ≅ pow Y n
  | 0 => .refl _
  | n + 1 => biprod.mapIso (powIso e n) e

variable (𝒮) in
def IsBasic (x : Arrow 𝒮.𝒞) : Prop := ∃ η > 0, ∃ n a b, x.left = pow (pow (𝒮.O 0) n) a ∧ x.right = pow (pow (𝒮.O η) n) b

variable (𝒮) in
abbrev Construction := {V : List (Arrow 𝒮.𝒞) // ∀ x ∈ V, IsBasic 𝒮 x}

structure Datum where
  (η q : ℚ)
  (a b : ℕ)
  C : ℝ
  pos : 0 < η ∧ 0 < b ∧ 0 ≤ C
  eq : (a : ℝ) = (1 - η * q) * b

structure Datum.IsDatumFor (d : Datum) (σ τ : Stability s.D) : Prop where
  step : RealStep σ τ d.η d.a d.b
  speed : Speed σ d.C
  le (X : s.D) : σ.mass X ≤ d.C * τ.mass X

theorem Datum.IsDatumFor.comap {d : Datum} (h : d.IsDatumFor σ τ) (c) : d.IsDatumFor (σ.comap (s.T c)) (τ.comap (s.T c)) :=
  have e (d X) : (s.T d).obj ((s.T c).obj X) ≅ (s.T c).obj ((s.T d).obj X) := s.sum (c + d) X ≪≫ (s.sum (c + d) X).symm
  ⟨h.step.comap c, fun a => ⟨fun _ X b => ((h.speed a).below (E := (s.T c).obj X) b).of_iso (e a X),
    fun _ X b => ((h.speed a).above (E := (s.T c).obj X) b).of_iso (e a X)⟩, fun X => by simpa using h.le _⟩

private structure Probe (r : ℕ) (𝒮 : Stock) (d : Datum) where
  s : Setting r
  α : Action 𝒮 s
  (σ τ : Stability s.D)
  is : d.IsDatumFor σ τ
  (θ v : ℝ)
  X : s.D
  hall (n : ℕ) {N : s.D} (g : N ⟶ pow X n) : d.a * (σ.rankFn θ).r g ≤ d.b * (σ.rankFn θ).r ((s.T d.η).map g) + n * v

variable (r 𝒮) in
theorem Datum.exists_matrix (d : Datum) {ε : ℝ} (pos : 0 < ε) : ∃ x, IsBasic 𝒮 x ∧ ∃ n > (0 : ℝ), ∀ (s : Setting r) (α : Action 𝒮 s) X,
    (∀ t, TriAdditive t → t (α.cone X x) = n * (d.b * t ((s.T d.η).obj X) - d.a * t X)) ∧ ∀ σ τ, d.IsDatumFor σ τ →
      σ.mass (α.cone X x) ≤ n * ((d.a + 2 * d.b) * d.C) * τ.mass X ∧ ∀ θ,
        (τ.above θ X → σ.above (θ - π) (α.cone X x)) ∧ (τ.below θ X → σ.below (θ + π) (α.cone X x)) ∧
        σ.rk (θ - π) (α.cone X x) ≤ n * ((d.a + 2 * d.b) * d.C) * (τ.mass (τ.lo (θ - π / 2) X) + ε * τ.mass X) ∧
        σ.rk θ (α.cone X x) ≤ n * ((d.a + 2 * d.b) * d.C) * (τ.mass (τ.hi (θ - π / 2) X) + ε * τ.mass X) := by
  obtain ⟨η0, -, C0⟩ := d.pos
  obtain ⟨n, n0, x, generic⟩ := exists_uniform (ι := Probe r 𝒮 d) (D := (·.s.D)) (Φ := fun i => i.α.on i.X) (F := fun i => i.σ.rankFn i.θ) (X := 𝒮.O 0) (Y := 𝒮.O d.η)
    (·.σ.isNorm) d.a d.b (v := (·.v)) (s := fun i => (d.a + 2 * d.b) * d.C * i.τ.mass i.X) (fun i => by rw [dim_rankFn]; exact i.σ.rk_le_mass ..)
    (fun i => by rw [i.σ.mass_iso (i.α.unit _), i.σ.mass_iso (i.α.twist ..)]; grw [i.is.step.mass, i.is.le]; linarith)
    (fun i => by simpa using i.hall 1 (0 : i.X ⟶ _)) (fun δ' δ0 => by
      obtain ⟨δ, δ1, less⟩ := exists_pos_mul_lt δ0 d.a
      obtain ⟨e, e0, small⟩ := exists_pos_mul_lt δ1 d.C
      obtain ⟨w, w0, w1⟩ := exists_pos_rat_lt e0
      refine ⟨_, fun n => (exists_diagonal r (𝒮.sec d.η w) n).imp fun z h i N g => ?_⟩
      obtain ⟨u, f, h⟩ := h i.s i.α i.X
      obtain ⟨M, g', l, l'⟩ := i.α.grows (δ := δ) i.is.speed C0 η0 w0 (by grw [w1, small]) i.θ (g ≫ u.hom)
      rw [RankFn.comp_iso] at l
      grw [RankFn.le_of_left _ (f := biproduct.desc fun l => g ≫ (i.α.on i.X).map (z l)) (g := biproduct.desc _) f (by ext; simp [h])] at l'
      grw [l, mul_add, i.hall n g', l', ← less.le, mul_assoc]; simp) pos
  refine ⟨.mk x, ⟨_, η0, _, _, _, rfl, rfl⟩, n, mod_cast n0, fun s α X => ?_⟩
  have e₀ : (α.on X).obj (pow (𝒮.O 0) n) ≅ pow X n := powMap .. ≪≫ powIso (α.unit X) n
  have e₁ := powMap (α.on X) _ d.a ≪≫ powIso e₀ d.a
  have e₂ := powMap (α.on X) _ d.b ≪≫ powIso (powMap (α.on X) _ n ≪≫ powIso (α.twist d.η X) n ≪≫ (powMap (s.T d.η) X n).symm) d.b
  obtain ⟨q, T⟩ : ∃ q : _ ⟶ α.cone X (.mk x), IsTri ((α.on X).map x) q := (IsTri.cone _).choose_spec
  replace T : IsTri (e₁.inv ≫ (α.on X).map x ≫ e₂.hom) (e₂.inv ≫ q) := T.of_iso e₁ e₂ (.refl _)
  refine ⟨fun t add => ?_, fun σ τ is => ⟨?_, fun θ => ⟨fun u => ?_, fun l => ?_, ?_, ?_⟩⟩⟩
  · have := add T.isExt
    simp only [additive_pow add, add.iso (powMap (s.T d.η) X n)] at this; linarith
  · grw [σ.isNorm.le₃ T.isExt, norm_pow σ.isNorm _ d.a, norm_pow σ.isNorm _ d.b, is.step.mass, norm_pow σ.isNorm, is.le]; linarith
  · replace u := is.step.above (cuts_pow u.cuts n).2
    exact T.isExt.above₃ (cuts_pow u.cuts d.a).2 ((cuts_pow (is.step.turns.above u).cuts d.b).2.mono (by linarith [two_le_pi]))
  · replace l : σ.below _ (pow X n) := is.step.upper (cuts_pow l.cuts n).1
    exact T.isExt.below₃ (cuts_pow l.cuts d.a).1 (cuts_pow (is.step.up l).cuts d.b).1
  · have k := generic ⟨s, α, σ, τ, is, θ, d.a * (d.C * τ.mass (τ.lo (θ - π / 2) X)), X, fun n _ g => by grw [is.step.low g, is.le, (mass_cut_pow ..).1]; linarith⟩
    simp only [dim_rankFn, σ.rk_iso (α.unit X)] at k
    grw [is.step.rk_low T, RankFn.iso_comp, RankFn.comp_iso, rk_pow, is.le, (mass_cut_pow ..).1]; linarith
  · have e (n) := (σ.rk_iso (θ := θ) (powMap (s.T d.η) X n)).trans (rk_pow ..)
    have k := generic ⟨s, α, σ, τ, is, θ, d.a * σ.rk θ X - d.b * σ.rk θ ((s.T d.η).obj X) + 2 * d.b * (d.C * τ.mass (τ.hi (θ - π / 2) X)), X,
      fun n _ g => by grw [is.step.high g, e, rk_pow, is.le, (mass_cut_pow ..).2]; linarith⟩
    simp only [dim_rankFn, σ.rk_iso (α.unit X)] at k
    grw [is.step.rk_high T, RankFn.iso_comp, RankFn.comp_iso, e, is.le, (mass_cut_pow ..).2]; linarith

def Chain : List Datum → Stability s.D → Stability s.D → Prop
  | [], σ, τ => σ = τ
  | d :: l, σ, τ => ∃ ρ, Chain l σ ρ ∧ d.IsDatumFor ρ τ

theorem Chain.comap {l} (h : Chain l σ τ) (c) : Chain l (σ.comap (s.T c)) (τ.comap (s.T c)) := by
  induction l generalizing τ with
  | nil => cases h; rfl
  | cons d l ih => obtain ⟨_, h, k⟩ := h; exact ⟨_, ih h, k.comap c⟩

def fold (l : List Datum) (z : CentralCharge r) : CentralCharge r := l.foldr (fun d => step d.η (d.q : ℝ)) z

variable (r 𝒮) in
theorem exists_construction (l : List Datum) : ∀ φ ψ R, ψ < φ → ∃ C ≥ 0, ∀ ε > 0, ∃ V : Construction 𝒮, ∃ N > (0 : ℝ), ∀ (s : Setting r) (α : Action 𝒮 s) X,
    (∀ z : CentralCharge r, z (s.χ (α.apply V X)) = N * fold l z (s.χ X)) ∧ ∀ σ τ, Chain l σ τ →
      (τ.above (-R) X → σ.mass (σ.lo (-φ) (α.apply V X)) ≤ N * (C * τ.mass (τ.lo (-ψ) X) + ε * τ.mass X)) ∧
      (τ.below R X → σ.mass (σ.hi φ (α.apply V X)) ≤ N * (C * τ.mass (τ.hi ψ X) + ε * τ.mass X)) := by
  induction l with intro φ ψ R lt
  | nil =>
    refine ⟨1, zero_le_one, fun ε pos => ⟨⟨[], by simp⟩, 1, one_pos, fun s α X => ⟨by simp [Action.apply, fold], ?_⟩⟩⟩
    rintro σ _ ⟨⟩; simp only [one_mul]
    have p := mul_nonneg pos.le (σ.mass_nonneg X)
    exact ⟨fun _ => le_add_of_le_of_nonneg (σ.monotone_mass_lo X (by angles)) p, fun _ => le_add_of_le_of_nonneg (σ.antitone_mass_hi X lt.le) p⟩
  | cons d l ih =>
  have := two_le_pi
  obtain ⟨η0, b0, D0⟩ := d.pos
  obtain ⟨χ, lt, lt'⟩ := exists_between lt
  obtain ⟨C, C0, ih⟩ := ih φ χ (R + π) lt'
  obtain ⟨δ, δ0, _, _⟩ : ∃ δ > 0, δ ≤ χ - ψ ∧ δ ≤ 1 := ⟨_, lt_min (sub_pos.2 lt) one_pos, min_le_left .., min_le_right ..⟩
  obtain ⟨Θ₁, c₁, p₁, k₁⟩ := exists_ranks r (-(R + π)) (-χ) (Iic (-ψ - π / 2)) fun t ⟨_, _⟩ => ⟨t + δ - π / 2, mem_Iic.2 (by angles), abs_lt.2 ⟨by angles, by angles⟩⟩
  obtain ⟨Θ₂, c₂, p₂, k₂⟩ := exists_ranks r χ (R + π) (Ici (ψ + π / 2)) fun t ⟨_, _⟩ => ⟨t - δ + π / 2, mem_Ici.2 (by angles), abs_lt.2 ⟨by angles, by angles⟩⟩
  refine ⟨C * max c₁ c₂ * ((d.a + 2 * d.b) * d.C) / (d.η * d.b), by positivity, fun ε pos => ?_⟩
  obtain ⟨ζ, ζ0, small⟩ := exists_pos_mul_lt pos ((C * max c₁ c₂ + 1) * ((d.a + 2 * d.b) * d.C) / (d.η * d.b))
  obtain ⟨V, N, N0, ih⟩ := ih ζ ζ0
  obtain ⟨x, basic, n, n0, h⟩ := d.exists_matrix r 𝒮 ζ0
  refine ⟨⟨x :: V.1, List.forall_mem_cons.2 ⟨basic, V.2⟩⟩, N * n * (d.η * d.b), by positivity, fun s α X => ?_⟩
  obtain ⟨cl, h⟩ := h s α X
  obtain ⟨cl', ih⟩ := ih s α (α.cone X x)
  refine ⟨fun z => (cl' z).trans ?_, fun σ τ ⟨ρ, chain, is⟩ => ?_⟩
  · rw [show s.χ (α.cone X x) = n • ((d.b : ℝ) • s.χ ((s.T d.η).obj X) - (d.a : ℝ) • s.χ X) from funext fun k => cl (s.χ · k) fun _ _ _ t => congrFun (s.additive t) k,
      s.χ_twist, d.eq]
    simp [fold, step_apply, move]; ring
  obtain ⟨mass, h⟩ := h ρ τ is
  have m0 := τ.mass_nonneg X
  constructor <;> intro b
  · replace b := ((h _).1 b).mono (θ := -(R + π))
    have m := k₁ _ (n * ((d.a + 2 * d.b) * d.C) * (τ.mass (τ.lo (-ψ) X) + ζ * τ.mass X)) (b.between_lo (-χ)) fun θ _ => by
      have := (h (θ + π)).2.2.1; rw [add_sub_cancel_right] at this
      grw [ρ.rk_lo_le, this]; gcongr; exact τ.monotone_mass_lo X (by linarith [mem_Iic.1 θ.2])
    refine ((ih σ ρ chain).1 b).trans ?_
    have := τ.mass_nonneg (τ.lo (-ψ) X)
    grw [le_max_left c₁ c₂] at m; grw [m, mass, ← small.le]; exact le_of_eq (by field_simp; ring)
  · replace b := (h _).2.1 b
    have m := k₂ _ (n * ((d.a + 2 * d.b) * d.C) * (τ.mass (τ.hi ψ X) + ζ * τ.mass X)) (b.between_hi χ) fun θ _ => by
      grw [ρ.rk_hi_le, (h θ).2.2.2]; gcongr; exact τ.antitone_mass_hi X (by linarith [mem_Ici.1 θ.2])
    refine ((ih σ ρ chain).2 b).trans ?_
    have := τ.mass_nonneg (τ.hi ψ X)
    grw [le_max_right c₁ c₂] at m; grw [m, mass, ← small.le]; exact le_of_eq (by field_simp; ring)

end FormsAsCovers.Hall.Angles.Ordinary
