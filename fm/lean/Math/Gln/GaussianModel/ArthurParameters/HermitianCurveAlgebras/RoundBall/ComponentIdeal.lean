import Gln.GaussianModel.ArthurParameters.HermitianCurveAlgebras.RoundBall.QuadraticClass
import Gln.GaussianModel.ArthurParameters.HermitianCurveAlgebras.RoundBall.EulerCharacteristic
import Gln.GaussianModel.ArthurParameters.HermitianCurveAlgebras.RoundBall.HilbertPolynomial
import Gln.GaussianModel.Ramanujan.Variety.Points.Devissage

namespace ArthurParameters.Spectator.Round.Plane

open RamanujanBound Function Module Filter Line
open Variety (Mod)

noncomputable section

variable {k K : Type} [Field k] [CommRing K] [Algebra k K] {c Q : ℕ} {P : Plane k K c} {F : K →+* K} {L : P.Line}

variable (P) in
def coords : Fin (5 + 1) → K := ![1, P.y, P.w, P.w * P.y, 0, 0]

theorem map_unit_zpow {a : ℕ} {u : Kˣ} (h : F u = u ^ a) (n : ℤ) : F (u ^ n).1 = (u ^ (a * n)).1 := by
  rw [zpow_mul, zpow_natCast, ← show Units.map F.toMonoidHom u = u ^ a from Units.ext h, ← map_zpow]; rfl

theorem RaisesCoordinatesToPowers.smul {a b : ℕ} (h : P.RaisesCoordinatesToPowers F a b) (j m : ℤ) (x : K) : F (P.w ^ j • P.y ^ m • x) = P.w ^ (a * j) • P.y ^ (b * m) • F x := by
  simp only [Units.smul_def, smul_eq_mul, map_mul, map_unit_zpow h.w, map_unit_zpow h.y]

variable {ℜ : (base k 5).Alg} (R : Rees ℜ (fun j => P.S j j) P.coords)

include R in
theorem finite_rees : Module.Finite (base k 5).A ℜ.B := by
  refine R.finite (fun _ => P.neg) (fun _ => P.fg ..) ?_
  filter_upwards [P.large_w, eventually_ge_atTop (c : ℤ)] with j h l x m
  obtain ⟨z, a, b⟩ := P.large_y _ j l x m
  obtain ⟨u, a, a'⟩ := h _ _ a
  obtain ⟨v, b, b'⟩ := h _ _ b
  have H (i) {x} (m : x ∈ P.S j j) : P.coords i * x ∈ ⨆ i, (P.S j j).map (.mulLeft k (P.coords i)) := Submodule.mem_iSup_of_mem i ⟨_, m, rfl⟩
  exact Set.mem_of_eq_of_mem (by simp [coords, Units.smul_def]; ring) (add_mem (add_mem (H 0 b') (H 1 a')) (add_mem (H 2 b) (H 3 a)))

theorem saturated (hF : P.RaisesCoordinatesToPowers F 1 Q) {e : ℤ} {n : ℕ} {x} (h : ∀ i, F (P.coords i ^ n) • x ∈ lattice R hF L (e + n)) : x ∈ lattice R hF L e := by
  have H (α β : Side) (i) (eq : P.coords i = P.w ^ α.gen 1 • P.y ^ β.gen 1 • 1) : x ∈ (L + e • P.h₁ + (Q * e) • P.h₂) (α, β) := by
    have o (α : Side) (n : ℤ) : α.Ok (-(n * α.gen 1)) n 0 := by cases α <;> simp
    have m := mem_Γ.1 ((mem_lattice R hF).1 (h i)) (α, β)
    have u := mul_mem (w_on (P := P) (β := β) (o α n)) (y_on (o β (Q * n))) rfl
    refine Set.mem_of_eq_of_mem ?_ (mul_mem u m (N := L + e • P.h₁ + (Q * e) • P.h₂))
    rw [map_pow, eq, hF.smul, map_one, smul_smul, Units.smul_def, smul_eq_mul, smul_eq_mul, mul_one, ← mul_assoc, ← Units.val_pow_eq_pow_val, ← Units.val_mul,
      ← Units.val_mul, mul_pow, mul_mul_mul_comm]
    simp only [← zpow_natCast, ← zpow_mul, ← zpow_add]
    ring_nf
    simp
  exact ⟨⟨H _ _ 0 (by simp [coords]), H _ _ 1 (by simp [coords, Units.smul_def])⟩, H _ _ 2 (by simp [coords, Units.smul_def]), H _ _ 3 (by simp [coords, Units.smul_def])⟩

abbrev twistFrame (n : ℕ) (e : L = (n : ℤ) • P.h₁ + (n : ℤ) • P.h₂ := by lines) : Frame (lattice R .id L) where
  ι := Unit
  twist := n
  c := 0
  l _ := .id K
  l_smul _ _ _ := rfl
  l_mem _ _ _ m := by subst e; exact Γ_le_S m
  x _ _ := 1
  x_mem _ _ := by subst e; exact cast_Γ one_Γ
  sum := by simp

variable [IsMulCommutative ℜ.B]

def Part.IsIdeal (s : P.Part) (g : ℤ) (N : (variety ℜ).Mod) : Prop :=
  ∃ φ : N →ₗ[k] K, (∀ (z : ℜ.B) x, φ (z • x) = R.hom z * φ x) ∧ ∀ j : ℤ, Set.BijOn φ (N.deg j) ↑(P.S (j + g) (j + g) ⊓ part k s.ε)

theorem Part.hom_lift (s : P.Part) : R.hom (R.lift s.pole s.ε) = s.ε := R.hom_lift (P.mono s.mem)

theorem Part.hom_lift' (s : P.Part) {j : ℤ} (l : s.pole ≤ j) : R.hom (R.lift j (1 - s.ε)) = 1 - s.ε := R.hom_lift (sub_mem (P.one (by omega) (by omega)) (P.mono s.mem))

abbrev Part.ideal (s : P.Part) : (variety ℜ).Mod := .ker ((variety ℜ).O.mul ⟨s.pole, _, R.lift_mem _ (1 - s.ε)⟩)

theorem Part.isIdeal (s : P.Part) (g : ℤ) : s.IsIdeal R g ((s.ideal R).twist g) := by
  have H {j : ℤ} {x} (m : x ∈ ℜ.deg j) : R.lift s.pole (1 - s.ε) * x = 0 ↔ R.hom x ∈ part k s.ε := by
    rw [s.mem_part, ← (R.bijOn _).2.1.eq_iff (deg_mul (R.lift_mem ..) m rfl) (zero_mem _), map_mul, s.hom_lift' R le_rfl, map_zero, one_sub_mul, sub_eq_zero, eq_comm]
  refine ⟨⟨⟨fun x => R.hom x.1, fun _ _ => map_add ..⟩, fun _ _ => map_smul ..⟩, fun z x => map_mul R.hom z x.1, fun j =>
    ⟨fun x m => ⟨R.mem m, (H m).1 x.2⟩, fun x a y b e => Subtype.ext (R.eq a b e), fun x m => ?_⟩⟩
  obtain ⟨x, h, rfl⟩ := (R.bijOn _).2.2 m.1
  exact ⟨⟨x, (H h).2 m.2⟩, h, rfl⟩

variable {R} in
theorem Part.IsIdeal.hilb_eq {s : P.Part} {g N} (h : s.IsIdeal R g N) {hF : P.RaisesCoordinatesToPowers F 1 Q} (fix : ∀ j, ∀ x ∈ P.S j 0, F x = x) (U : Frame (lattice R hF L)) :
    hilb (times N U.bundle) = ↑fun j : ℤ => s.h (L + (j + g) • P.h₁ + (Q * (j + g)) • P.h₂) := by
  obtain ⟨φ, smul, bij⟩ := h
  have lin {j z} (m : z ∈ P.S j 0) (a v) : U.l a (z * v) = z * U.l a v := by simpa only [fix j z m, smul_eq_mul] using U.l_smul a z v
  let A : K →ₗ[k] U.ι → K := .pi fun a => ⟨U.l a, fun c v => by simpa using lin (Submodule.smul_mem _ c (P.one le_rfl le_rfl)) a v⟩
  let B : times N U.bundle →ₗ[k] U.ι → K := φ.compLeft _ ∘ₗ (inside N U.bundle).subtype.restrictScalars k
  have sum {e v} (m : v ∈ lattice R hF L e) : ∑ a, F (A v a) • U.x 0 a = v := (U.sum 0 m).trans (by simp [coords])
  have entry (i a b) := U.hom_lift (d := U.c) a (U.x_mem i b)
  refine congrArg _ <| funext fun j => congrArg Nat.cast ?_
  refine .trans (b := finrank k (((L + (j + g) • P.h₁ + (Q * (j + g)) • P.h₂).Γ ⊓ part k s.ε).map A)) ?_
    (finrank_eq_of_bijOn A (Set.InjOn.bijOn_image fun x a y b e => by rw [← sum (e := j + g) a.1, e, sum (e := j + g) b.1])).symm
  refine finrank_eq_of_bijOn B ⟨fun x m => ?_, fun x a y b e => Subtype.ext (funext fun i => (bij _).2.1 (a i trivial) (b i trivial) (congrFun e i)), ?_⟩
  · have mem (a) : B x a ∈ P.S (j + U.twist + g) (j + U.twist + g) ⊓ part k s.ε := (bij _).1 (m a trivial)
    let v := ∑ a, F (B x a) • U.x 0 a
    have e (a) : U.l a v = B x a := by
      obtain ⟨n, e⟩ := loc_eq_zero.1 (mem_inside.1 x.2 0 a)
      simp only [v, map_sum, U.l_smul]
      replace e := congrArg φ e
      simp only [smul, map_sub, map_pow, R.hom_coord, show P.coords 0 = 1 from rfl, one_pow, one_mul, map_zero, sub_eq_zero, column, map_sum] at e
      exact .trans (Finset.sum_congr rfl fun b _ => (mul_comm ..).trans (congrArg (· * _) (entry 0 a b).symm)) e
    have hv : v ∈ lattice R hF L _ := sum_mem fun a _ => (lattice R hF L).smul (mem a).1 (U.x_mem 0 a)
    refine ⟨v, ⟨saturated R hF fun i => U.sum i hv ▸ sum_mem fun a _ => Lattice.cast ((lattice R hF L).smul (Set.mem_of_eq_of_mem (e a) (mem a).1) (U.x_mem i a)),
      sum_mem fun a _ => s.mem_part.2 ?_⟩, funext e⟩
    rw [smul_eq_mul, ← mul_assoc, ← fix _ _ s.mem, ← map_mul]
    exact congrArg (F · * _) (s.mem_part.1 (mem a).2)
  · rintro _ ⟨v, m, rfl⟩
    choose x d e using fun a => (bij (j + U.twist)).2.2 <| show U.l a v ∈ P.S _ _ ⊓ part k s.ε from
      ⟨P.mono (U.l_mem a (e := j + g) m.1), s.mem_part.2 (by rw [← lin s.mem, s.mem_part.1 m.2])⟩
    refine ⟨⟨x, inside_of fun i => funext fun a => (bij _).2.1 (sum_mem fun b _ => N.smul_mem (U.bundle.mem i a b) (d b)) (N.smul_mem (deg_pow i U.c) (d a)) ?_⟩,
      fun a _ => d a, funext e⟩
    simpa [smul, column, entry, e, R.hom_coord] using U.expand U .id i a (e := j + g) m.1

variable [Module.Finite (base k 5).A ℜ.B]

theorem devissage {ι : Type} [Fintype ι] (s : ι → P.Part) (sum : ∑ i, (s i).ε = 1) {C : (variety ℜ).Mod → Prop}
    (torsion : ∀ (N : (variety ℜ).Mod) [Module.Finite ℜ.B N] (d : ℤ), ∀ z ∈ ℜ.deg d, IsUnit (R.hom z) → (∀ x : N, z • x = 0) → C N)
    (ideal : ∀ (N : (variety ℜ).Mod) [Module.Finite ℜ.B N] (i g), (s i).IsIdeal R g N → C N)
    (ext : ∀ (M N T : (variety ℜ).Mod) [Module.Finite ℜ.B M] [Module.Finite ℜ.B N] [Module.Finite ℜ.B T],
      (∀ V, hilb (times N V) = hilb (times M V) + hilb (times T V)) → C T → (C M ↔ C N)) (N : (variety ℜ).Mod) [Module.Finite ℜ.B N] : C N := by
  refine N.devissage_primes (fun N _ => torsion N _ _ (deg_pow 0 0) (by simp) fun _ => Subsingleton.elim ..) (fun p _ prime _ g => ?_)
    fun M N T _ _ _ f g a b c x y => (ext M N T (hilb_times_exact f g a b c) y).1 x
  have homog (X : Variety k) (I) [X.Homog I] : X.O.Homog I := inferInstance
  have := homog (variety ℜ) p
  let M := ((variety ℜ).O.quot p).twist g
  have : Module.Finite ℜ.B M := .quotient ℜ.B p
  by_contra no
  have H {d : ℤ} {z} (h : z ∈ ℜ.deg d) (m : z ∈ p) : ¬IsUnit (R.hom z) := fun u => no <| torsion M d z h u <|
    p.mkQ_surjective.forall.2 fun x => (Submodule.Quotient.mk_eq_zero p).2 (p.mul_mem_right x m)
  obtain ⟨i, out⟩ : ∃ i, R.lift (s i).pole (s i).ε ∉ p := not_forall.1 fun h => let ⟨n, l⟩ := Finite.exists_le fun i => (s i).pole
    H (d := n) (z := ∑ i, coord ℜ 0 ^ (n - (s i).pole) * R.lift (s i).pole (s i).ε) (sum_mem fun i _ => deg_mul (deg_pow ..) (R.lift_mem ..) (by have := l i; omega))
      (sum_mem fun i _ => p.mul_mem_left _ (h i)) 
      (by simp [R.hom_coord, show P.coords 0 = 1 from rfl, Part.hom_lift, sum])
  replace ideal (N _) := @ideal N ‹_› i
  generalize s i = s at out ideal
  let e := R.lift s.pole s.ε
  have zero {j : ℤ} (l : s.pole ≤ j) : R.lift j (1 - s.ε) * e = 0 :=
    R.eq (deg_mul (R.lift_mem ..) (R.lift_mem ..) rfl) (zero_mem _) (by rw [map_mul, s.hom_lift' R l, s.hom_lift, map_zero, s.idem.one_sub_mul_self])
  have le {x} (h : x * e = 0) : x ∈ p := (prime.mem_or_mem_of_mul_eq_zero h).resolve_right out
  have ge : p ≤ (LinearMap.mulRight ℜ.B e).ker := Variety.le_of_forms (X := variety ℜ) fun ⟨(d : ℤ), x, hx⟩ m =>
    R.eq (deg_mul hx (R.lift_mem ..) rfl) (zero_mem _) <| by_contra fun n => by
      change R.hom (x * R.lift s.pole s.ε) ≠ R.hom 0 at n
      rw [map_mul, s.hom_lift, map_zero, mul_comm] at n
      have l : s.pole ≤ s.pole + d := le_add_of_nonneg_right (not_lt.1 fun l => n (mul_eq_zero_of_right _ ((P.neg l).le (R.mem hx))))
      exact H (add_mem (deg_mul (R.lift_mem s.pole s.ε) hx rfl) (R.lift_mem _ _)) (add_mem (p.mul_mem_left _ m) (le (zero l)))
        (by simpa only [map_add, map_mul, s.hom_lift, s.hom_lift' R l] using s.unit n)
  let I := (s.ideal R).twist (g + s.pole)
  have : Module.Finite ℜ.B I := .of_injective (Submodule.subtype (M := ℜ.B) _) Subtype.val_injective
  let u : I := ⟨e, zero le_rfl⟩
  let f : M ⟶ I := ⟨p.liftQ (.toSpanSingleton _ I u) fun x m => Subtype.ext (ge m), by rintro j _ ⟨x, m, rfl⟩; exact deg_mul m (R.lift_mem ..) (add_assoc ..)⟩
  have : Module.Finite ℜ.B (Variety.Mod.coker f) := .quotient ℜ.B f.hom.range
  refine no <| (ext M I _ (hilb_times_exact f (I.toQuot f.hom.range) ((injective_iff_map_eq_zero f.hom).2 (p.mkQ_surjective.forall.2 fun x h =>
    (Submodule.Quotient.mk_eq_zero p).2 (le congr(($h).1)))) (Submodule.mkQ_surjective _) f.hom.exact_map_mkQ_range) ?_).2 (ideal I ‹_› _ (s.isIdeal R _))
  refine torsion _ _ _ (add_mem (R.lift_mem s.pole s.ε) (R.lift_mem _ (1 - s.ε))) (by simp [s.hom_lift, s.hom_lift' R le_rfl]) <|
    (Submodule.mkQ_surjective _).forall.2 fun x => (Submodule.Quotient.mk_eq_zero f.hom.range).2 ⟨p.mkQ x.1, Subtype.ext ?_⟩
  obtain ⟨x : ℜ.B, h : R.lift _ _ * x = 0⟩ := x
  exact show x * e = (e + _) * x by rw [add_mul, h, add_zero, mul_comm]

def twisted (N : (variety ℜ).Mod) (L : P.Line) := (lattice R .id L).cls fun V => hilb (times N V)

variable [Infinite k] {N : (variety ℜ).Mod} [Module.Finite ℜ.B N]

variable (N) in
theorem quadratic_twisted : Quadratic (twisted R N) := quadratic_cls (twistFrame R 0) (additiveOn_hilb N (zero_smul _))

variable {R}

omit [Infinite k] in
variable (N) in
theorem twisted_eq (U : Frame (lattice R .id L)) : twisted R N L = hilb (times N U.bundle) := U.cls_eq (d := 0) (additiveOn_hilb N (zero_smul _)) (zero_mem _)

theorem Part.IsIdeal.twisted_eq {s : P.Part} {g} (h : s.IsIdeal R g N) (L) : twisted R N L = ↑fun j : ℤ => s.h (L + (j + g) • P.h₁ + (j + g) • P.h₂) := by
  obtain ⟨U⟩ := nonempty_frame (twistFrame R 0) L
  simp [Plane.twisted_eq N U, h.hilb_eq (fun _ _ _ => rfl) U]

theorem Part.quadratic (s : P.Part) : Quadratic s.χ := fun X L M => by
  have : SetLike.GradedMonoid fun j => P.S j j := { one_mem := P.one le_rfl le_rfl, mul_mem := fun _ _ _ _ => P.mul }
  obtain ⟨ℜ, ⟨R⟩⟩ := exists_rees (F := fun j => P.S j j) (t := P.coords) fun i => by
    fin_cases i; exacts [P.one zero_le_one zero_le_one, P.mono P.y_mem, P.mono P.w_mem, P.mul' P.w_mem P.y_mem, zero_mem _, zero_mem _]
  have := finite_rees R
  have : IsMulCommutative ℜ.B := ⟨⟨R.comm⟩⟩
  have : Module.Finite ℜ.B ((s.ideal R).twist 0) := .of_injective (Submodule.subtype (M := ℜ.B) _) Subtype.val_injective
  obtain ⟨f, e⟩ : ∃ f : ℤ → P.Line → ℝ, ∀ j L, s.h (L + j • P.h₁ + j • P.h₂) = f j L := ⟨_, fun _ _ => rfl⟩
  have H (X) : ∀ᶠ j in atTop, f j (X + L + M) - f j (X + L) - f j (X + M) + f j X = form (f j) L M := by
    have := quadratic_twisted R ((s.ideal R).twist 0) X L M
    simp only [form, (s.isIdeal R 0).twisted_eq, add_zero, e] at this
    exact Germ.coe_eq.1 this
  have app (n L) : s.approx n L = (n + 1) ^ 2 * f n L + n ^ 2 * f n (P.h₁ + P.h₂ + L) - n * (n + 1) * (f n (P.h₁ + L) + f n (P.h₂ + L)) := by
    simp only [← e, Part.approx, add_smul, one_smul, add_comm, add_left_comm, add_assoc]
  have key (X) : ∀ᶠ j in atTop, s.χ (X + L + M) - s.χ (X + L) - s.χ (X + M) + s.χ X = form (f j) L M := by
    filter_upwards [s.eventually_χ (X + L + M), s.eventually_χ (X + L), s.eventually_χ (X + M), s.eventually_χ X, H X, H (P.h₁ + P.h₂ + X), H (P.h₁ + X), H (P.h₂ + X)]
      with j a b c d h₀ h₁ h₂ h₃
    simp only [a, b, c, d, app, ← add_assoc]
    linear_combination (j + 1) ^ 2 * h₀ + j ^ 2 * h₁ - j * (j + 1) * (h₂ + h₃)
  obtain ⟨j, a, b⟩ := ((key X).and (key 0)).exists
  simpa [form] using a.trans b.symm

end

end ArthurParameters.Spectator.Round.Plane
