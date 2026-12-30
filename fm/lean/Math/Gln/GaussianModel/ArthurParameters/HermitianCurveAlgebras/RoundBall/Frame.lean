import Gln.GaussianModel.ArthurParameters.HermitianCurveAlgebras.Segre.ReesAlgebra

namespace ArthurParameters.Spectator.Round

open RamanujanBound Variety Function Module Filter

noncomputable section

section
variable {B X Y ι κ μ : Type} [Ring B] [AddCommGroup X] [Module B X] [AddCommGroup Y] [Module B Y] [Fintype ι] [Fintype κ]

theorem column_mul (g : Matrix μ κ B) (f : Matrix κ ι B) (x : ι → X) : column (g * f) x = column g (column f x) :=
  funext fun _ => by simpa only [column, Matrix.mul_apply, Finset.sum_smul, Finset.smul_sum, mul_smul] using Finset.sum_comm

theorem column_add (f g : Matrix μ ι B) (x : ι → X) : column (f + g) x = column f x + column g x := funext fun _ => by simp [column, add_smul, Finset.sum_add_distrib]

theorem column_zero (x : ι → X) : column (0 : Matrix μ ι B) x = 0 := funext fun _ => by simp [column]

theorem column_diagonal [DecidableEq ι] (z : B) (x : ι → X) : column (.diagonal fun _ => z) x = z • x := funext fun _ => by simp [column, Matrix.diagonal_apply]

theorem column_comp (f : Matrix μ ι B) (φ : X →ₗ[B] Y) (x : ι → X) : column f (φ ∘ x) = φ ∘ column f x := funext fun _ => by simp [column]

end

variable {k K E E' E'' X : Type} [Field k] {r : ℕ} [CommRing K] [Algebra k K] {S : ℤ → Submodule k K} {t : Fin (r + 1) → K} {ℜ : (base k r).Alg}
  [AddCommGroup E] [Module K E] [AddCommGroup E'] [Module K E'] [AddCommGroup E''] [Module K E''] [AddCommGroup X] [Module ℜ.B X] {d e δ δ' : ℤ}

def IsExtOn (z : ℜ.B) (U V W : Bundle ℜ) : Prop := ∃ (f : Matrix V.ι U.ι ℜ.B) (g : Matrix W.ι V.ι ℜ.B),
  (∀ a b, f a b ∈ ℜ.deg (V.twist - U.twist : ℤ)) ∧ (∀ a b, g a b ∈ ℜ.deg (W.twist - V.twist : ℤ)) ∧
  ∀ (F : Type) [AddCommGroup F] [Module ℜ.B F] (i), Bijective (coord ℜ i • · : F → F) → (∀ x : F, z • x = 0) →
    Set.BijOn (column f) (U.sections F) {x ∈ V.sections F | column g x = 0} ∧ column g '' V.sections F = W.sections F

def AdditiveOn {G : Type} [AddCommGroup G] (z : ℜ.B) (ν : Bundle ℜ → G) : Prop := ∀ U V W, IsExtOn z U V W → ν V = ν U + ν W

theorem additiveOn_zero {ν : Bundle ℜ → ℝ} (h : Bundle.IsAdditive ν) : AdditiveOn 0 ν :=
  fun U V W ⟨f, g, a, b, H⟩ => h U V W ⟨f, g, a, b, fun F _ _ i e => H F i e (zero_smul _)⟩

theorem deg_mul {x y : ℜ.B} (a : x ∈ ℜ.deg d) (b : y ∈ ℜ.deg e) (h : d + e = δ := by omega) : x * y ∈ ℜ.deg δ := h ▸ SetLike.mul_mem_graded (A := ℜ.deg) a b

theorem deg_pow (i) (n : ℕ) : coord ℜ i ^ n ∈ ℜ.deg (n : ℤ) := by
  induction n with
  | zero => exact (pow_zero (coord ℜ i)).symm ▸ SetLike.one_mem_graded ℜ.deg
  | succ n h => exact (pow_succ (coord ℜ i) n).symm ▸ deg_mul h (coord_mem i)

structure Lattice (R : Rees ℜ S t) (F : K →+* K) (E : Type) [AddCommGroup E] [Module K E] where
  val : ℤ → AddSubgroup E
  smul {d e : ℤ} {z v} : z ∈ S d → v ∈ val e → F z • v ∈ val (e + d)

variable {R : Rees ℜ S t} {F : K →+* K}

instance : CoeFun (Lattice R F E) fun _ => ℤ → AddSubgroup E := ⟨Lattice.val⟩

variable {M : Lattice R F E} {M' : Lattice R F E'} {M'' : Lattice R F E''}

theorem Lattice.cast {v} (h : v ∈ M d) (eq : d = e := by omega) : v ∈ M e := eq ▸ h

theorem Lattice.pow {v} (h : v ∈ M d) (i) (n : ℕ) (eq : d + n = e := by omega) : F (t i ^ n) • v ∈ M e :=
  eq ▸ M.smul (by simpa [R.hom_coord] using R.mem (deg_pow i n)) h

structure Frame (M : Lattice R F E) where
  ι : Type
  [fintype : Fintype ι]
  (twist c : ℕ)
  l : ι → E →+ K
  l_smul (a z v) : l a (F z • v) = z * l a v
  l_mem (a) {e : ℤ} {v} : v ∈ M e → l a v ∈ S (e + twist)
  x : Fin (r + 1) → ι → E
  x_mem (i a) : x i a ∈ M (c - twist)
  sum (i) {e : ℤ} {v} : v ∈ M e → ∑ a, F (l a v) • x i a = F (t i ^ c) • v

attribute [instance] Frame.fintype

namespace Frame

variable (U : Frame M) (V : Frame M')

theorem expand (χ : E →ₗ[K] E') (i a) {v} (h : v ∈ M e) : ∑ b, V.l a (χ (U.x i b)) * U.l b v = t i ^ U.c * V.l a (χ v) := by
  rw [← V.l_smul, ← map_smul, ← U.sum i h]
  simp only [map_sum, map_smul, V.l_smul, mul_comm]

theorem hom_lift (a) {v} (h : v ∈ M e) (eq : e + U.twist = d := by omega) : R.hom (R.lift d (U.l a v)) = U.l a v := R.hom_lift (eq ▸ U.l_mem a h)

abbrev bundle : Bundle ℜ where
  ι := U.ι
  twist := U.twist
  c := U.c
  e i := .of fun a b => R.lift U.c (U.l a (U.x i b))
  mem _ _ _ := R.lift_mem ..
  mul i j := Matrix.ext fun a b => R.eq (sum_mem fun _ _ => deg_mul (R.lift_mem ..) (R.lift_mem ..) rfl) (deg_mul (deg_pow ..) (R.lift_mem ..) rfl) <| by
    have H (i a b) := U.hom_lift (d := U.c) a (U.x_mem i b)
    simpa [Matrix.mul_apply, H, R.hom_coord] using U.expand U .id i a (U.x_mem j b)

structure Rep (δ : ℤ) (φ : E → E') (A : Matrix V.ι U.ι ℜ.B) : Prop where
  maps {e : ℤ} {v} : v ∈ M e → φ v ∈ M' (e + δ)
  mem (a b) : A a b ∈ ℜ.deg (δ + V.twist - U.twist : ℤ)
  eq {e : ℤ} {v} : v ∈ M e → ∀ a, ∑ b, R.hom (A a b) * U.l b v = V.l a (φ v)

theorem exists_rep (χ : E →ₗ[K] E') (h : ∀ e, ∀ v ∈ M e, χ v ∈ M' (e + δ)) (i) {n : ℕ} (l : U.c ≤ n) : ∃ A, Rep U V (δ + n) (F (t i ^ n) • χ ·) A := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le l
  refine ⟨fun a b => R.lift _ (V.l a (F (t i ^ n) • χ (U.x i b))), fun m => M'.pow (h _ _ m) .., fun _ _ => R.lift_mem .., fun m a => ?_⟩
  rw [pow_add, map_mul, mul_smul, V.l_smul]
  exact (Finset.sum_congr rfl fun b _ => congrArg (· * _) (V.hom_lift a (M'.pow (h _ _ (U.x_mem i b)) i n rfl))).trans (U.expand V (F (t i ^ n) • χ) i a m)

theorem rep_e (i) : Rep U U U.c (F (t i ^ U.c) • ·) (U.bundle.e i) := ⟨fun m => M.pow m .., fun a b => by simpa using U.bundle.mem i a b, fun m a =>
  (Finset.sum_congr rfl fun b _ => congrArg (· * _) (U.hom_lift a (U.x_mem i b))).trans ((U.expand U .id i a m).trans (U.l_smul ..).symm)⟩

open Classical in
theorem rep_pow (i) (n : ℕ) : Rep U U n (F (t i ^ n) • ·) (.diagonal fun _ => coord ℜ i ^ n) :=
  ⟨fun m => M.pow m .., fun a b => by rw [Matrix.diagonal_apply]; split_ifs; exacts [by simpa using deg_pow i n, zero_mem _],
    fun m a => by rw [U.l_smul]; simp [Matrix.diagonal_apply, apply_ite R.hom, R.hom_coord]⟩

variable {U V} {W : Frame M''} {φ φ' : E → E'} {A A' : Matrix V.ι U.ι ℜ.B}

theorem Rep.comp {ψ B} (g : Rep V W δ' ψ B) (f : Rep U V δ φ A) : Rep U W (δ + δ') (ψ ∘ φ) (B * A) :=
  ⟨fun m => M''.cast (g.maps (f.maps m)), fun _ _ => sum_mem fun _ _ => deg_mul (g.mem ..) (f.mem ..), fun m a => by
    simpa only [comp_apply, ← g.eq (f.maps m), ← f.eq m, Matrix.mul_apply, map_sum, map_mul, Finset.sum_mul, Finset.mul_sum, mul_assoc] using Finset.sum_comm⟩

theorem Rep.add (f : Rep U V δ φ A) (g : Rep U V δ' φ' A') (eq : δ = δ') : Rep U V δ (φ + φ') (A + A') := by
  subst eq
  exact ⟨fun m => add_mem (f.maps m) (g.maps m), fun _ _ => add_mem (f.mem ..) (g.mem ..), fun m a => by simp [add_mul, Finset.sum_add_distrib, f.eq m, g.eq m]⟩

theorem pow_injective {z : ℜ.B} (h : Injective (z • · : X → X)) (n : ℕ) : Injective (z ^ n • · : X → X) := IsSMulRegular.pow n h

theorem Rep.eq_on (f : Rep U V δ φ A) (g : Rep U V δ' φ' A') (eq : δ = δ') {i z} (inj : Injective (coord ℜ i • · : X → X)) (hz : z ∈ ℜ.deg d)
    (kills : ∀ x : X, z • x = 0) (H : ∀ e, ∀ v ∈ M e, ∃ u ∈ M' (e + δ - d), φ v = φ' v + F (R.hom z) • u) {ξ} (h : ξ ∈ U.bundle.sections X) :
    column A ξ = column A' ξ := by
  subst eq
  have key (A : Matrix V.ι U.ι ℜ.B) (a) : coord ℜ i ^ U.c • column A ξ a = column (A * U.bundle.e i) ξ a := by
    rw [column_mul, h i]
    simp only [column, Finset.smul_sum, Pi.smul_apply, smul_smul, R.comm (A _ _)]
  refine funext fun a => pow_injective inj U.c <| (key A a).trans <| .trans (Finset.sum_congr rfl fun b _ => ?_) (key A' a).symm
  obtain ⟨u, m, e⟩ := H _ _ (U.x_mem i b)
  rw [R.eq ((f.comp (U.rep_e i)).mem a b) (add_mem ((g.comp (U.rep_e i)).mem a b) (deg_mul hz (R.lift_mem (U.c - U.twist + δ - d + V.twist) (V.l a u)))),
    add_smul, mul_smul, kills, add_zero]
  have (a : U.ι) := U.hom_lift (d := U.c) a (U.x_mem i b)
  simp [Matrix.mul_apply, this, f.eq (U.x_mem i b), g.eq (U.x_mem i b), V.hom_lift a m rfl, e, V.l_smul]

theorem Rep.eq_on' (f : Rep U V δ φ A) (g : Rep U V δ' φ' A') (eq : δ = δ') {i} (inj : Injective (coord ℜ i • · : X → X))
    (H : ∀ e, ∀ v ∈ M e, φ v = φ' v) {ξ} (h : ξ ∈ U.bundle.sections X) : column A ξ = column A' ξ :=
  f.eq_on (d := 0) g eq inj (zero_mem _) (zero_smul _) (fun e v m => ⟨0, zero_mem _, by simp [H e v m]⟩) h

theorem Rep.mapsTo {φ : E →ₗ[K] E'} (f : Rep U V δ φ A) {i} (inj : Injective (coord ℜ i • · : X → X)) {ξ} (h : ξ ∈ U.bundle.sections X) :
    column A ξ ∈ V.bundle.sections X := fun j => by
  simpa only [column_mul, column_diagonal] using ((V.rep_e j).comp f).eq_on' ((V.rep_pow j V.c).comp f) rfl inj (fun _ _ _ => rfl) h

end Frame

structure Short (z : K) (d : ℤ) (M : Lattice R F E) (M' : Lattice R F E') (M'' : Lattice R F E'') (φ : E →ₗ[K] E') (ψ : E' →ₗ[K] E'') : Prop where
  left (e : ℤ) : ∀ v ∈ M e, φ v ∈ M' e ∧ ψ (φ v) = 0
  right (e : ℤ) : ∀ v ∈ M' e, ψ v ∈ M'' e
  split (i : Fin (r + 1)) : ∃ (n : ℕ) (ρ : E' →ₗ[K] E) (σ : E'' →ₗ[K] E'), (∀ e, ∀ v ∈ M' e, ρ v ∈ M (e + n)) ∧ (∀ e, ∀ v ∈ M'' e, σ v ∈ M' (e + n)) ∧
    (∀ e, ∀ v ∈ M e, ∃ u ∈ M (e + n - d), ρ (φ v) = F (t i ^ n) • v + F z • u) ∧
    (∀ e, ∀ v ∈ M' e, ∃ u ∈ M' (e + n - d), φ (ρ v) + σ (ψ v) = F (t i ^ n) • v + F z • u) ∧
    ∀ e, ∀ v ∈ M'' e, ∃ u ∈ M'' (e + n - d), ψ (σ v) = F (t i ^ n) • v + F z • u

theorem Short.of_zero {φ : E →ₗ[K] E'} {ψ : E' →ₗ[K] E''} {z} (left : ∀ e, ∀ v ∈ M e, φ v ∈ M' e ∧ ψ (φ v) = 0) (right : ∀ e, ∀ v ∈ M' e, ψ v ∈ M'' e)
    (split : ∀ i, ∃ (n : ℕ) (ρ : E' →ₗ[K] E) (σ : E'' →ₗ[K] E'), (∀ e, ∀ v ∈ M e, ρ (φ v) = F (t i ^ n) • v) ∧
      (∀ e, ∀ v ∈ M' e, ρ v ∈ M (e + n) ∧ φ (ρ v) + σ (ψ v) = F (t i ^ n) • v) ∧ ∀ e, ∀ v ∈ M'' e, σ v ∈ M' (e + n) ∧ ψ (σ v) = F (t i ^ n) • v) :
    Short z d M M' M'' φ ψ := ⟨left, right, fun i => let ⟨n, ρ, σ, a, b, c⟩ := split i
  ⟨n, ρ, σ, fun e v m => (b e v m).1, fun e v m => (c e v m).1, fun e v m => ⟨0, zero_mem _, by simp [a e v m]⟩,
    fun e v m => ⟨0, zero_mem _, by simp [b e v m]⟩, fun e v m => ⟨0, zero_mem _, by simp [c e v m]⟩⟩⟩

open ArthurParameters.Spectator.Round.Frame in
theorem Short.isExtOn {z φ ψ} (h : Short (R.hom z) d M M' M'' φ ψ) (hz : z ∈ ℜ.deg d) {U : Frame M} {V : Frame M'} {W : Frame M''} {A B} (f : Rep U V 0 φ A)
    (g : Rep V W 0 ψ B) : IsExtOn z U.bundle V.bundle W.bundle := by
  refine ⟨A, B, by simpa using f.mem, by simpa using g.mem, fun X _ _ i bij kills => ?_⟩
  obtain ⟨n, ρ, σ, hρ, hσ, h₁, h₂, h₃⟩ := h.split i
  let N := V.c + W.c
  obtain ⟨C, c⟩ := exists_rep V U ρ hρ i (n := N) le_self_add
  obtain ⟨D, s⟩ := exists_rep W V σ hσ i (n := N) le_add_self
  have key {E} [AddCommGroup E] [Module K E] {M : Lattice R F E} {U : Frame M} {δ χ A} {χ' : E → E} (f : Rep U U δ χ A) (eq : δ = n + N)
      (H : ∀ e, ∀ v ∈ M e, ∃ u ∈ M (e + n - d), χ' v = F (t i ^ n) • v + F (R.hom z) • u) (e : ∀ v, χ v = F (t i ^ N) • χ' v) {ξ} (m : ξ ∈ U.bundle.sections X) :
      column A ξ = coord ℜ i ^ (N + n) • ξ := by
    classical
    refine (f.eq_on (U.rep_pow i (N + n)) (by omega) bij.1 hz kills (fun j v m => ?_) m).trans (column_diagonal ..)
    obtain ⟨u, m, H⟩ := H j v m
    exact ⟨_, M.pow m i N, by rw [e, H, pow_add _ N n, map_mul]; module⟩
  have e₁ {ξ} := key (c.comp f) (by omega) h₁ (fun _ => rfl) (ξ := ξ)
  have e₂ {ξ} := key ((f.comp c).add (s.comp g) (by omega)) (by omega) h₂ (by simp) (ξ := ξ)
  have e₃ {ξ} := key (g.comp s) (by omega) h₃ (by simp) (ξ := ξ)
  simp only [column_mul, column_add] at e₁ e₂ e₃
  have pow (ι : Type) : Bijective (coord ℜ i ^ (N + n) • · : (ι → X) → _) := smul_iterate (α := ι → X) (coord ℜ i) _ ▸ (bij.comp_left (α := ι)).iterate _
  generalize coord ℜ i ^ (N + n) = T at *
  have lin {ι κ : Type} [Fintype ι] (A : Matrix κ ι ℜ.B) (ξ : ι → X) : column A (T • ξ) = T • column A ξ :=
    funext fun _ => by simp only [column, Finset.smul_sum, Pi.smul_apply, smul_smul, R.comm T]
  have div {U : Bundle ℜ} {ξ} (m : ξ ∈ U.sections X) : ∃ η ∈ U.sections X, T • η = ξ := by
    obtain ⟨η, rfl⟩ := (pow _).2 ξ
    exact ⟨η, fun j => (pow _).1 (by simpa only [lin, smul_smul, R.comm T] using m j), rfl⟩
  refine ⟨⟨fun ξ m => ⟨f.mapsTo bij.1 m, ?_⟩, fun ξ a η b e => (pow _).1 ((e₁ a).symm.trans (e ▸ e₁ b)), fun ξ m => ?_⟩,
    subset_antisymm (Set.image_subset_iff.2 fun _ => g.mapsTo bij.1) fun ξ m => ?_⟩
  · simpa only [column_mul, column_zero] using (g.comp f).eq_on' (φ' := 0) (A' := 0) ⟨fun _ => zero_mem _, fun _ _ => zero_mem _, by simp⟩ rfl bij.1
      (fun e v m => (h.left e v m).2) m
  · obtain ⟨η, a, rfl⟩ := div m.1
    refine ⟨_, Rep.mapsTo (φ := F (t i ^ N) • ρ) c bij.1 a, ?_⟩
    rw [← e₂ a, (pow _).1 ((lin B η).symm.trans (m.2.trans (smul_zero T).symm)), left_eq_add]
    exact funext fun _ => by simp [column]
  · obtain ⟨η, a, rfl⟩ := div m
    exact ⟨_, Rep.mapsTo (φ := F (t i ^ N) • σ) s bij.1 a, e₃ a⟩

end

end ArthurParameters.Spectator.Round
