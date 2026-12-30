import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.FormalSecant.Tripod
noncomputable section
namespace ArtinAllFields.EF.LocalAtP.TripodSolutions.RealTripod
open Gal Form Function
variable {κ B B' : Type} [Field κ] [CommRing B] [CommRing B'] {R S U : ArtinLocalAlgebra κ}

scoped macro "legs" : tactic => `(tactic|
  (simp only [Form.conj, lowInv, low, Matrix.cons_val, tmul_eq, mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul]
   all_goals simp <;> and_intros <;> ring1))

theorem zero_three : (0 : Mat 2 B) = !![0, 0, 0; 0, 0, 0; 0, 0, 0] := Matrix.eta_fin_three _
theorem upper_iff {m : Mat 2 B} : Upper m ↔ m = !![0, m 0 1, m 0 2; 0, 0, m 1 2; 0, 0, 0] := by
  simp [Upper, ← Matrix.ext_iff, Fin.forall_fin_succ]

section
variable {s : Fin 3 → B} {x y z : Mat 2 B}
@[simp] theorem tmul_zero : tmul s x 0 = 0 := by ext; simp [tmul]
@[simp] theorem zero_tmul : tmul s 0 x = 0 := by ext; simp [tmul]
theorem tmul_add : tmul s x (y + z) = tmul s x y + tmul s x z := by
  ext; simp only [tmul, Matrix.of_apply, Matrix.add_apply, mul_add, Finset.sum_add_distrib]
theorem add_tmul : tmul s (x + y) z = tmul s x z + tmul s y z := by
  ext; simp only [tmul, Matrix.of_apply, Matrix.add_apply, mul_add, add_mul, Finset.sum_add_distrib]
theorem tmul_neg : tmul s x (-y) = -tmul s x y := eq_neg_of_add_eq_zero_left (by simp [← tmul_add])
theorem neg_tmul : tmul s (-x) y = -tmul s x y := eq_neg_of_add_eq_zero_left (by simp [← add_tmul])
theorem mul_lowInv (n) : tmul s (low n) (lowInv s n) = 1 := by rw [Matrix.one_fin_three]; legs
theorem low_zero : low (0 : Fin 3 → B) = 1 := Matrix.one_fin_three.symm
theorem lowInv_zero : lowInv s 0 = 1 := by rw [← mul_lowInv (s := s) 0, low_zero, one_tmul]
theorem lowInv_lowInv {a b c} (h : tmul s (low a) (low b) = low c) : tmul s (lowInv s b) (lowInv s a) = lowInv s c := by
  rw [← tmul_one s (lowInv s a), ← mul_lowInv (s := s) c, ← h, ← tmul_assoc s (lowInv s a), ← tmul_assoc s (lowInv s a), lowInv_mul, one_tmul,
    ← tmul_assoc, lowInv_mul, one_tmul]
variable [Algebra κ B] [Algebra κ B'] (f : B →ₐ[κ] B')
theorem tmul_smul (a : κ) : tmul s x (a • y) = a • tmul s x y := by
  ext; simp only [tmul, Matrix.of_apply, Matrix.smul_apply, mul_smul_comm, Finset.smul_sum]
theorem smul_tmul (a : κ) : tmul s (a • x) y = a • tmul s x y := by
  ext; simp only [tmul, Matrix.of_apply, Matrix.smul_apply, mul_smul_comm, smul_mul_assoc, Finset.smul_sum]
theorem map_tmul : (tmul s x y).map f = tmul (f ∘ s) (x.map f) (y.map f) := by
  ext; simp only [tmul, Matrix.map_apply, Matrix.of_apply, map_sum, map_mul, apply_ite f, map_one, comp_apply]
theorem map_low (n) : (low n).map f = low (f ∘ n) := by rw [Matrix.eta_fin_three (.map _ _)]; simp [low]
theorem map_lowInv (n) : (lowInv s n).map f = lowInv (f ∘ s) (f ∘ n) := by simp [lowInv, map_low, comp_vec, comp_nil]
end

open TrivSqZeroExt in
theorem exists_dual (R : ArtinLocalAlgebra κ) : ∃ (U : ArtinLocalAlgebra κ) (j : R →ₐ[κ] U) (e : U), e ^ 2 = 0 ∧ (∀ x, ∃ a b, j a + e * j b = x) ∧
    (∀ a b, j a + e * j b = 0 → a = 0 ∧ b = 0) ∧ ∀ {S : ArtinLocalAlgebra κ} (f : R →ₐ[κ] S) (y : S), y ^ 2 = 0 → ∃ g : U →ₐ[κ] S, g e = y ∧ ∀ a, g (j a) = f a := by
  have : Module.Finite κ (DualNumber R) := inferInstanceAs (Module.Finite κ (R × R))
  have k (a b : R) (x : DualNumber R) : inl a + DualNumber.eps * inl b = x ↔ a = x.fst ∧ b = x.snd := by simp [TrivSqZeroExt.ext_iff]
  exact ⟨artinianLocalOf (DualNumber R) (R.r.comp (fstHom κ R R)) fun a => isNilpotent_iff_isNilpotent_fst.2 (nil_of_r (by simp [algebraMap_eq_inl'])),
    inlAlgHom κ R R, DualNumber.eps, (sq _).trans DualNumber.eps_mul_eps, fun x => ⟨_, _, (k _ _ x).2 ⟨rfl, rfl⟩⟩, fun a b => (k a b 0).1,
    fun f y h => ⟨DualNumber.lift ⟨(f, y), (sq y).symm.trans h, fun _ => .all _ _⟩, DualNumber.lift_apply_eps _, DualNumber.lift_apply_inl _⟩⟩

theorem exists_split {t : R} (nil : IsNilpotent t) : ∃ (U : ArtinLocalAlgebra κ) (j : R →ₐ[κ] U) (a b : U), a ^ 2 = 0 ∧ b ^ 2 = 0 ∧ j t = a * b ∧
    (t ^ 2 = 0 → Injective j) ∧ (∀ A : Subalgebra κ U, a ∈ A → b ∈ A → ⊤ ≤ A.comap j → A = ⊤) ∧
    ∀ {S : ArtinLocalAlgebra κ} (f : R →ₐ[κ] S) {x y : S}, x ^ 2 = 0 → y ^ 2 = 0 → f t = x * y → ∃ g : U →ₐ[κ] S, g a = x ∧ g b = y ∧ g.comp j = f := by
  obtain ⟨R₁, i, a, ha, sp, ind, lift⟩ := exists_dual R
  obtain ⟨R₂, j, b, hb, sp', ind', lift'⟩ := exists_dual R₁
  obtain ⟨U, π, onto, ker⟩ := exists_quot R₂ (.span {j (i t) - j a * b}) (mt Ideal.span_singleton_eq_top.1
    ((Commute.all _ _).isNilpotent_sub ((nil.map i).map j) ⟨2, by simp [mul_pow, hb]⟩).not_isUnit)
  simp only [Ideal.mem_span_singleton] at ker
  refine ⟨U, π.comp (j.comp i), π (j a), π b, by simp [← map_pow, ha], by simp [← map_pow, hb], by simpa [sub_eq_zero] using (ker _).2 dvd_rfl,
    fun ht => (injective_iff_map_eq_zero _).2 fun r h => ?_, fun A ma mb m => Algebra.eq_top_iff.2 (onto.forall.2 fun x => ?_), fun f x y hx hy e => ?_⟩
  · obtain ⟨q, h⟩ := (ker (j (i r))).1 h
    obtain ⟨u, v, rfl⟩ := sp' q
    obtain ⟨h₁, h₂⟩ := ind' (i r - i t * u) (a * u - i t * v) (by simp only [map_sub, map_mul]; linear_combination h - j a * j v * hb)
    have : i t ^ 2 = 0 := by rw [← map_pow, ht, map_zero]
    exact (ind 0 r (by rw [map_zero]; linear_combination a * h₁ + i t * h₂ + v * this)).2
  · have k (x : R₁) : π (j x) ∈ A := by
      obtain ⟨u, v, rfl⟩ := sp x
      simp only [map_add, map_mul]; exact add_mem (m trivial) (mul_mem ma (m trivial))
    obtain ⟨u, v, rfl⟩ := sp' x
    simp only [map_add, map_mul]; exact add_mem (k _) (mul_mem mb (k _))
  obtain ⟨g, ga, gi⟩ := lift f x hx
  obtain ⟨h, hb, hj⟩ := lift' g y hy
  have l : RingHom.ker π.toRingHom ≤ RingHom.ker h.toRingHom := fun r z => by obtain ⟨q, rfl⟩ := (ker r).1 z; simp [hj, gi, ga, hb, e]
  have k := AlgHom.liftOfSurjective_apply _ onto _ l
  exact ⟨_, (k _).trans ((hj _).trans ga), (k _).trans hb, AlgHom.ext fun r => (k _).trans ((hj _).trans (gi r))⟩

def pad (m : Mat 1 B) : Mat 2 B := !![m 0 0, m 0 1, 0; m 1 0, m 1 1, 0; 0, 0, 0]
theorem map_pad (f : R →ₐ[κ] S) (m) : (pad m).map f = pad (m.map f) := by simp [pad, map_three]
theorem pad_castSucc (m : Mat 1 B) (a b : Fin 2) : pad m a.castSucc b.castSucc = m a b := by fin_cases a <;> fin_cases b <;> rfl

theorem flat_at (Z : Tripod κ) (x : Z.X U) (sm : Small (Z.s x) (Z.m x)) (gen : Gen (pack (Z.s x) (Z.m x))) {f g : U →ₐ[κ] S} {a b ζ y : S}
    (hζ : ζ ^ 2 = 0) (fs : f ∘ Z.s x = ![a, b, 0]) (gs : g ∘ Z.s x = ![a, b, 0]) (fm : (Z.m x).map f = pad !![0, y; 0, 0])
    (gm : (Z.m x).map g = pad (TwoLegCoordinates.turn (a * b) ζ !![0, y; 0, 0])) :
    Upper (Z.m (Z.map f x)) ∧ Upper (Z.m (Z.act ![ζ, 0, 0] (Z.map g x))) ∧ Z.G S (Z.act ![ζ, 0, 0] (Z.map g x)) = Z.G S (Z.map f x) := by
  obtain ⟨W, s, M, sM, Ge, Hom⟩ := exists_small κ (Fin 3) 2
  obtain ⟨π, πs, πm⟩ := Hom sm
  obtain ⟨w, ws, wm, hw⟩ := Z.lift π (Gen.onto (u := pack s M) (by rwa [map_pack, πs, πm])) s M x ⟨2, funext sM.s⟩ (ent_sq.2 sM.m) πs πm
  obtain ⟨τ, hτ⟩ := Ge.sec w
  simp only [map_pack] at hτ
  obtain ⟨τ, hτ⟩ : ∃ τ : TripodSection Z, ∀ f : U →ₐ[κ] S, τ.pt (f ∘ Z.s x) ((Z.m x).map f) = Z.map f x := by
    refine ⟨⟨fun s m => τ _ (pack s m), fun b => ?_, fun b => ?_, fun f _ _ b => ?_⟩, fun f => ?_⟩
    · obtain ⟨φ, rfl, rfl⟩ := Hom b; rw [hτ, Z.s_map, ws]
    · obtain ⟨φ, rfl, rfl⟩ := Hom b; rw [hτ, Z.m_map, wm]
    · obtain ⟨φ, rfl, rfl⟩ := Hom b; rw [hτ, Z.map_map, ← hτ]; rfl
    · rw [← πs, ← πm, ← hw, Z.map_map, ← hτ]; rfl
  have k : Small (f ∘ Z.s x) ((Z.m x).map f) := ⟨fun i => by simpa using congr(f $(sm.s i)), fun i j a b => by simpa using congr(f $(sm.m i j a b))⟩
  rw [fs, fm] at k
  have up {ζ : S} (h : ζ ^ 2 = 0) : Upper (Z.m (τ.fr ![a, b, 0] ![ζ, 0, 0] (pad !![0, y; 0, 0]))) := by
    rw [τ.m_fr k ⟨2, by simp [funext_iff, Fin.forall_fin_succ, h]⟩]; exact TripodSection.up
  have e₁ : Z.map f x = τ.fr ![a, b, 0] ![0, 0, 0] (pad !![0, y; 0, 0]) := by
    rw [← hτ, fs, fm, show ![(0 : S), 0, 0] = 0 by simp, TripodSection.fr, Z.act_zero, Form.conj, low_zero, lowInv_zero, tmul_one, one_tmul]
  have e₂ : pad (TwoLegCoordinates.turn (a * b) ζ !![0, y; 0, 0]) = Form.conj ![a, b, 0] ![ζ, 0, 0] (pad !![0, y; 0, 0]) := by
    rw [turn_eq, pad, pad]; legs
  rw [e₁, ← hτ, gs, gm, e₂]
  exact ⟨up (by simp), up hζ, τ.flat (k.s 0) (k.s 1) hζ ((sq _).trans (k.m 0 1 0 1))⟩

end ArtinAllFields.EF.LocalAtP.TripodSolutions.RealTripod
