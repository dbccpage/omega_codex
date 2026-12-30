import Gln.GaussianModel.ArthurParameters.AmbientVariety.FormValues.WittFractions
import Gln.GaussianModel.ArthurParameters.AmbientVariety.FormValues.TruncatedWittDigits
import Gln.GaussianModel.ArthurParameters.AmbientVariety.Display.Basic
import Gln.GaussianModel.ArthurParameters.AmbientVariety.Display.CanonicalBundle

noncomputable section

namespace ArthurParameters.Ambient.Setup

open RamanujanBound Legs RamanujanBound.Witt Matrix Filter Gauge
open scoped MatrixGroups

variable {𝔖 : Setup} {R S S' : Type} [CommRing R] [Algebra 𝔖.k R] [Algebra.FiniteType 𝔖.k R] [CommRing S] [Algebra 𝔖.k S] [CommRing S']
  [Algebra 𝔖.k S'] {Γ : Subgroup SL(𝔖.N, 𝔖.F.K)} {e n : ℕ} {z : 𝔖.W₀ S} {w : 𝔖.Window S} {g : 𝔖.Mat (𝔖.Frac S)}

variable (𝔖 S) in
def finite : Subalgebra 𝔖.F.K (𝔖.Frac S) where
  carrier := {z | ∀ᶠ s : Finset S in atTop, z ∈ (Frac.map (𝔖.gen s).val).range}
  add_mem' a b := (a.and b).mono fun _ h => add_mem h.1 h.2
  mul_mem' a b := (a.and b).mono fun _ h => mul_mem h.1 h.2
  algebraMap_mem' c := .of_forall fun _ => algebraMap_mem _ c

theorem map_mem_finite (a : R →ₐ[𝔖.k] S) (z) : Frac.map a z ∈ 𝔖.finite S := (eventually_factor a).mono fun _ ⟨b, e⟩ => ⟨Frac.map b z, by simp [e]⟩

theorem rat_mem_finite (m : z ∈ level _ e) : rat z ∈ 𝔖.finite S := by
  obtain ⟨s, m⟩ := (mem_level.1 (ϖ_mul_mem_level.2 m)).exists
  let y : 𝔖.W₀ (𝔖.gen s) := ⟨fun i => ⟨(ϖ _ ^ e * z).coeff i, by simpa using m i⟩⟩
  have : rat (ϖ _ ^ e * z) ∈ 𝔖.finite S := (congrArg (· ∈ _) (Frac.map_rat _ y)).mp (map_mem_finite (𝔖.gen s).val (rat y))
  simpa [-map_mul, rat_ϖ_mul] using Subalgebra.smul_mem _ this (𝔖.ϖK ^ e)⁻¹

theorem eventually_level (m : rat z ∈ 𝔖.finite S) : ∀ᶠ e in atTop, z ∈ level _ e := by
  obtain ⟨s, y, e : Frac.map _ y = _⟩ := Eventually.exists m
  obtain ⟨n, w, h⟩ := y.eventually_rat.exists
  obtain ⟨l, h⟩ := (rat_eq (z := 𝔖.map₀ (𝔖.gen s).val w) (w := ϖ _ ^ n * z) |>.1 (by rw [← Frac.map_rat, h, _root_.map_smul, e, rat_ϖ_mul])).exists
  refine (eventually_ge_atTop (l + n)).mono fun _ le => level_mono le (ϖ_mul_mem_level.1 ?_)
  rw [pow_add, mul_assoc, ← h]
  exact mul_mem (pow_mem (algebraMap_mem _ 𝔖.F.ϖ) _) (level_of_range (𝔖.gen s).val fun _ => ⟨_, rfl⟩)

variable (𝔖 S) in
abbrev finiteMat : Subalgebra 𝔖.F.K (𝔖.Mat (𝔖.Frac S)) where
  __ := (𝔖.finite S).toSubsemiring.matrix
  algebraMap_mem' c i j := by rw [algebraMap_matrix_apply]; split_ifs; exacts [(𝔖.finite S).algebraMap_mem c, (𝔖.finite S).zero_mem]

theorem rat_mem_finiteMat {A} (m : A ∈ Level (𝔖.ι₀ S) e) : A.1.map rat ∈ 𝔖.finiteMat S := fun i j => rat_mem_finite (mem_Level.1 m i j)

theorem exists_Level {A : GL _ (𝔖.W₀ S)} (m : A.1.map rat ∈ 𝔖.finiteMat S) : ∃ e, A ∈ Level _ e :=
  (eventually_all.2 fun i => eventually_all.2 fun j => eventually_level (m i j)).exists.imp fun _ => mem_Level.2

variable (w g) in
structure IsQuasi : Prop where
  eq : 𝔖.ϖK • g.map Frac.frob = g * (slope w.U.1 w.V.1).map rat
  det : ∃ u : (𝔖.W₀ S)ˣ, g.det = rat u.1
  finite : ∃ A : GL (Fin 𝔖.N) (𝔖.W₀ S), g * A.1.map rat ∈ 𝔖.finiteMat S
  short : 𝔖.Short (w.map (Ideal.Quotient.mkₐ 𝔖.k (nilradical S)))

variable (w g) in
structure Model where
  R : Type
  [ring : CommRing R]
  [algebra : Algebra 𝔖.k R]
  [finiteType : Algebra.FiniteType 𝔖.k R]
  a : R →ₐ[𝔖.k] S
  x : 𝔖.Display R
  h : 𝔖.Gauge S
  q : GL (Fin 𝔖.N) (𝔖.Frac R)
  val (s) : q.1.map (Frac.val s) = x.g s
  window : h • x.window.map a = w
  eq : q.1.map (Frac.map a) = g * (lin₀ h).1.map rat

attribute [instance] Model.ring Model.algebra Model.finiteType

def Model.smul {w' g'} (M : Model w g) (h : 𝔖.Gauge S) (e : h • w = w') (e' : g = g' * (lin₀ h).1.map rat) : Model w' g' where
  __ := M
  h := h * M.h
  window := by rw [mul_smul, M.window, e]
  eq := M.eq.trans (by simp [congr($e' * _), Matrix.map_mul, mul_assoc])

namespace IsQuasi

variable (Q : IsQuasi w g)
include Q

theorem smul (h : 𝔖.Gauge S) : IsQuasi (h • w) (g * (lin₀ h)⁻¹.1.map rat) where
  eq := by
    simp only [Window.smul_U, Window.smul_V, Units.val_mul]
    rw [slope_gauge, Matrix.map_mul, ← smul_mul_assoc, Q.eq, mul_assoc g, mul_assoc g, ← Matrix.map_mul, mul_assoc, Units.inv_mul_cancel_left]
    simp [Matrix.map_mul, Function.comp_def]
  det := let ⟨u, e⟩ := Q.det; ⟨u * (lin₀ h)⁻¹.det, by rw [det_mul, e, Units.val_mul, map_mul]; exact congrArg _ (rat.map_det _).symm⟩
  finite := let ⟨A, m⟩ := Q.finite; ⟨lin₀ h * A, by rwa [mul_assoc, ← Matrix.map_mul, Units.val_mul, Units.inv_mul_cancel_left]⟩
  short := by rw [Window.map_smul]; exact Q.short.smul _

theorem exists_inv (m : g ∈ 𝔖.finiteMat S) : ∃ g' ∈ 𝔖.finiteMat S, g' * g = 1 := by
  let A : 𝔖.Mat (𝔖.finite S) := .of fun i j => ⟨_, m i j⟩
  obtain ⟨u, h⟩ := Q.det
  replace h : A.det.1 = _ := ((𝔖.finite S).val.map_det A).trans h
  obtain ⟨e, l⟩ := (eventually_level (h ▸ A.det.2)).exists
  have : IsUnit A.det := .of_mul_eq_one ⟨_, rat_mem_finite (inv_mem_level l u.mul_inv)⟩ (Subtype.ext (by simp [h, ← map_mul]))
  exact ⟨A⁻¹.map (𝔖.finite S).val, fun i j => (A⁻¹ i j).2, (Matrix.map_mul (M := A)).symm.trans (by simp [this])⟩

theorem model_of_Level (m : g ∈ 𝔖.finiteMat S) (u : w.U ∈ Level _ 0) (v : w.V ∈ Level _ 0) : Nonempty (Model w g) := by
  have key {g} (m : g ∈ 𝔖.finiteMat S) : ∀ᶠ s : Finset S in atTop, ∃ q : 𝔖.Mat _, q.map (Frac.map (𝔖.gen s).val) = g :=
    (eventually_all.2 fun i => eventually_all.2 fun j => m i j).mono fun s h => ⟨_, Matrix.ext fun i j => (h i j).choose_spec⟩
  obtain ⟨g', m', inv⟩ := Q.exists_inv m
  obtain ⟨d, det⟩ := Q.det
  obtain ⟨e, l⟩ := (eventually_level (z := d.1) (let ⟨_, q, e⟩ := (key m).exists
    by rw [← det, ← e, ← AlgHom.mapMatrix_apply, ← AlgHom.map_det]; exact map_mem_finite ..)).exists
  obtain ⟨s, ⟨q, rfl⟩, ⟨q', rfl⟩, ⟨w, rfl⟩, l, r⟩ := ((key m).and <| (key m').and <| (eventually_window u v).and <|
    (mem_level.1 l).and (𝔖.eventually_gen (res d⁻¹.1 ^ 𝔖.F.p ^ e))).exists
  have inj := Frac.map_injective (a := (𝔖.gen s).val) Subtype.val_injective
  have eq : 𝔖.ϖK ^ 1 • q.map Frac.frob = q * (slope w.U.1 w.V.1).map rat := Matrix.map_injective inj <| by
    have := Q.eq
    rw [Window.slope_map] at this
    simpa [Matrix.map_smul, Matrix.map_mul, Function.comp_def, Frac.map_frob] using this
  have val (t) (n : ℕ) (A : 𝔖.Mat (𝔖.Frac (𝔖.gen s))) : (𝔖.ϖK ^ n • A).map (Frac.val t) = 𝔖.ϖL ^ n • A.map (Frac.val t) :=
    Matrix.ext fun _ _ => Frac.val_smul ..
  refine ⟨⟨𝔖.gen s, (𝔖.gen s).val, ⟨w.U, w.V, fun t => q.map (Frac.val t), fun t => ?_, fun t => ?_, ?_, fun t j l => ?_⟩, 1,
    .mkOfMulEqOne q q' (mul_eq_one_comm.1 (Matrix.map_injective inj (by simpa [Matrix.map_mul]))), fun _ => rfl, one_smul .., by simp⟩⟩
  · have := congr(($eq).map (Frac.val t))
    rw [val] at this
    simpa [Matrix.map_mul, Function.comp_def, Frac.val_frob] using this
  · let y : 𝔖.W₀ (𝔖.gen s) := ⟨fun i => if i < e then 0 else ⟨_, l (i - e)⟩⟩
    have : 𝔖.map₀ (𝔖.gen s).val y = ϖ _ ^ e * d.1 := by ext i; simp [y, coeff_ϖ_pow_mul, apply_ite Subtype.val]
    replace : rat y = 𝔖.ϖK ^ e • q.det := inj (by rw [Frac.map_rat, this, rat_ϖ_mul, _root_.map_smul, AlgHom.map_det, ← det]; rfl)
    obtain ⟨c, h⟩ := pow_dvd_iff (n := e) (x := 𝔖.point t y) |>.2 (mem_tail.2 (by simp +contextual [y]))
    refine ⟨c, Witt.isUnit_iff.2 ((isUnit_pow_iff (pow_ne_zero e 𝔖.F.p_ne_zero)).1 ?_), mul_left_cancel₀ (pow_ne_zero e ϖL_ne_zero) ?_⟩
    · have : IsUnit (y.coeff e) := .of_mul_eq_one ⟨_, r⟩ (Subtype.ext (by simp [y, ← res_apply, ← mul_pow, ← map_mul]))
      simpa [← coeff_point, h, coeff_ϖ_pow_mul, res_apply] using this.map t
    · rw [← AlgHom.mapMatrix_apply, ← AlgHom.map_det, ← Frac.val_smul, ← this, Frac.val_rat, val_apply, h, ϖL_eq]; simp
  · obtain ⟨n, G, h⟩ := (Frac.eventually_matrix q).exists
    exact ⟨n, G, by simp [← val, ← h, Function.comp_def]⟩
  · have := Q.short j l
    rw [𝔖.eqn_map, 𝔖.eqn_map] at this
    exact (𝔖.eqn_map t w j).trans (apply_nil t ((IsNilpotent.map_iff (f := (𝔖.gen s).val) Subtype.val_injective).1 (Ideal.Quotient.eq_zero_iff_mem.1 this)))

theorem model : Nonempty (Model w g) := by
  have back {w g} (h : 𝔖.Gauge S) : Nonempty (Model (h • w) (g * (lin₀ h)⁻¹.1.map rat)) → Nonempty (Model w g) :=
    .map fun M => M.smul h⁻¹ (inv_smul_smul ..) (by rw [map_inv])
  wlog m : g ∈ 𝔖.finiteMat S ∧ w.U ∈ Level _ 0 generalizing w g
  · obtain ⟨A, m⟩ := Q.finite
    obtain ⟨P, p, a⟩ := exists_parahoric_mul_mem_level 𝔖.Tᶜ A
    obtain ⟨h, rfl, -⟩ := exists_gauge (B := 1) p (one_mem _)
    obtain ⟨B, p', b⟩ := exists_parahoric_mul_mem_level 𝔖.T (w.U * Φ₀ h⁻¹)
    obtain ⟨l, e, rfl⟩ := exists_gauge p p'
    refine back l (this (Q.smul l) ⟨?_, ?_⟩)
    · simpa [-coe_units_inv, -Matrix.map_mul, mul_assoc, ← Matrix.map_mul, e] using mul_mem m (rat_mem_finiteMat (inv_mem (a 0)))
    · simpa [Window.smul_U, mul_assoc, show Φ₀ l = Φ₀ h from Units.ext (by rw [coe_Φ₀, coe_Φ₀, e])] using b 0
  obtain ⟨g', m', inv⟩ := Q.exists_inv m.1
  obtain ⟨e, v⟩ := exists_Level (A := w.V) <| by
    have a : (slope w.U.1 w.V.1).map rat ∈ 𝔖.finiteMat S := by
      have : g.map Frac.frob ∈ 𝔖.finiteMat S := fun i j => Eventually.mono (m.1 i j) fun s ⟨z, e⟩ => ⟨_, (Frac.map_frob _ z).trans (congrArg _ e)⟩
      simpa only [Q.eq, ← mul_assoc, inv, one_mul] using mul_mem m' (Subalgebra.smul_mem _ this 𝔖.ϖK)
    have b (T) : (wt (𝔖.ι₀ S) T).map rat ∈ 𝔖.finiteMat S := fun i j =>
      rat_mem_finite (e := 0) (map_wt (T := T) (𝔖.map₀ (Algebra.ofId 𝔖.k S)) ▸ level_of_range (Algebra.ofId 𝔖.k S) fun _ => ⟨_, rfl⟩)
    have c : (dualFrobeniusMatrix w.U w.V * w.V.1).map rat ∈ 𝔖.finiteMat S := by
      rw [dualFrobeniusMatrix, Units.inv_mul_cancel_right, Matrix.map_mul, Matrix.map_mul]
      exact mul_mem (mul_mem (b _) fun i j => rat_mem_finite (φ_mem_level (e := 0) (𝔖.step₁ S) (mem_Level.1 (Level_mono (by omega) (inv_mem m.2)) i j))) (b _)
    convert Subalgebra.smul_mem _ (mul_mem a c) (𝔖.ϖK ^ 2)⁻¹ using 1
    rw [← Matrix.map_mul, ← mul_assoc, slope_mul_coslope]; ext1; simp [-map_mul, rat_ϖ_mul]
  obtain ⟨h, a, u, v⟩ := exists_normal (Level_mono e.zero_le m.2) v
  exact back h ((Q.smul h).model_of_Level (mul_mem m.1 (rat_mem_finiteMat (inv_mem a))) u v)

end IsQuasi

variable (Γ n) in
structure Form where
  val {S : Type} [CommRing S] [Algebra 𝔖.k S] [Algebra.FiniteType 𝔖.k S] : 𝔖.Display S → S
  map {S S' : Type} [CommRing S] [Algebra 𝔖.k S] [Algebra.FiniteType 𝔖.k S] [CommRing S'] [Algebra 𝔖.k S'] [Algebra.FiniteType 𝔖.k S']
    (a : S →ₐ[𝔖.k] S') (x : 𝔖.Display S) : val (x.map a) = a (val x)
  smul {S : Type} [CommRing S] [Algebra 𝔖.k S] [Algebra.FiniteType 𝔖.k S] (h : 𝔖.Gauge S) (x : 𝔖.Display S) : val (h • x) = (char h).1 ^ n * val x
  sl {S : Type} [CommRing S] [Algebra 𝔖.k S] [Algebra.FiniteType 𝔖.k S] {x y : 𝔖.Display S} {γ} :
    γ ∈ Γ → y.window = x.window → (∀ s, y.g s = γ.1.map (𝔖.F.ofK 𝔖.k) * x.g s) → val y = val x

namespace Model

variable (M : Model w g) (f : Form Γ n) (b : S →ₐ[𝔖.k] S')

def value : S := (char M.h).1 ^ n * M.a (f.val M.x)

theorem value_smul {w' g'} (h e e') : (M.smul (w' := w') (g' := g') h e e').value f = (char h).1 ^ n * M.value f := by
  simp only [value, smul, map_mul, Units.val_mul, mul_pow, mul_assoc]; rfl

def map : Model (w.map b) (g.map (Frac.map b)) where
  __ := M
  a := b.comp M.a
  h := Gauge.map b M.h
  window := ((M.x.window.map M.a).map_smul b M.h).symm.trans (congrArg _ M.window)
  eq := by simpa [Matrix.map_mul, Function.comp_def, lin₀_map] using congr(($M.eq).map (Frac.map b))

theorem value_map : (M.map b).value f = b (M.value f) := by simp only [value, map, char_map, map_mul, map_pow]; rfl

theorem value_eq {γ g'} (m : γ ∈ Γ) (e : g' = γ.1.map (algebraMap _ _) * g) (M' : Model w g') : M'.value f = M.value f := by
  obtain ⟨h, d⟩ := mul_left_surjective M'.h M.h
  have win : h • M.x.window.map M.a = M'.x.window.map M'.a := smul_left_cancel M'.h (by rw [M'.window, ← mul_smul]; simp only [d, M.window])
  have eq : M'.q.1.map (Frac.map M'.a) * (lin₀ h).1.map rat = γ.1.map (algebraMap _ _) * M.q.1.map (Frac.map M.a) := by
    rw [M.eq, M'.eq, ← d, ← mul_assoc, ← e]; simp [Matrix.map_mul, mul_assoc]
  obtain ⟨l, a⟩ := exists_Level (A := lin₀ h) <| by
    have := congr(M'.q⁻¹.1.map (Frac.map M'.a) * $eq)
    rw [← mul_assoc, ← Matrix.map_mul, M'.q.inv_mul, Matrix.map_one _ (map_zero _) (map_one _), one_mul] at this
    exact this ▸ mul_mem (fun _ _ => map_mem_finite ..) (mul_mem (fun _ _ => (𝔖.finite S).algebraMap_mem _) fun _ _ => map_mem_finite ..)
  have u {g} (M : Model w g) : (M.x.window.map M.a).U ∈ Level _ 0 := mem_Level.2 fun _ _ => level_of_range M.a fun _ => ⟨_, rfl⟩
  have v {g} (M : Model w g) : (M.x.window.map M.a).V ∈ Level _ 0 := mem_Level.2 fun _ _ => level_of_range M.a fun _ => ⟨_, rfl⟩
  obtain ⟨a, b⟩ := gauge_mem_Level (u M) (v M) (win ▸ u M') (win ▸ v M') a
  obtain ⟨s, ⟨h, rfl⟩, ⟨a, p⟩, b, q⟩ := ((eventually_gauge a b).and ((eventually_factor M.a).and (eventually_factor M'.a))).exists
  have := f.sl (x := h • M.x.map a) (y := M'.x.map b) m (by
    have : (h • M.x.window.map a).map (𝔖.gen s).val = (M'.x.window.map b).map (𝔖.gen s).val := by simp only [Window.map_smul, Window.map_map, p, q, win]
    ext i j l
    exacts [congr((($this).U i j).coeff l).symm, congr((($this).V i j).coeff l).symm]) fun t => by
    have : M'.q.1.map (Frac.map b) * (lin₀ h).1.map rat = γ.1.map (algebraMap _ _) * M.q.1.map (Frac.map a) :=
      Matrix.map_injective (Frac.map_injective (a := (𝔖.gen s).val) Subtype.val_injective) <| by
        simpa [Matrix.map_mul, Function.comp_def, lin₀_map, p, q] using eq
    replace := congr(($this * (lin₀ h⁻¹).1.map rat).map (Frac.val t))
    rw [mul_assoc, ← Matrix.map_mul, map_inv, Units.mul_inv] at this
    simpa [Display.smul_g, ← M.val, ← M'.val, Matrix.map_mul, Function.comp_def, mul_assoc] using this
  rw [f.smul, f.map, f.map] at this
  simp [value, ← d, ← p, ← q, this, char_map, mul_pow, mul_assoc]

theorem exists_display [Algebra.FiniteType 𝔖.k S] :
    ∃ x : 𝔖.Display S, x.window = w ∧ (∀ s, x.g s = g.map (Frac.val s)) ∧ ∀ f : Form Γ n, f.val x = M.value f := by
  refine ⟨M.h • M.x.map M.a, M.window, fun s => ?_, fun f => by rw [f.smul, f.map, value]⟩
  have := congr(($M.eq * (lin₀ M.h⁻¹).1.map rat).map (Frac.val s))
  rw [mul_assoc, ← Matrix.map_mul, map_inv, Units.mul_inv] at this
  simpa [Display.smul_g, ← M.val, Matrix.map_mul, Function.comp_def] using this

end Model

end ArthurParameters.Ambient.Setup
