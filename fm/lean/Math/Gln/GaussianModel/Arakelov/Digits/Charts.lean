import Gln.GaussianModel.Arakelov.Digits.Denominators

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Arakelov.Digit
open Finset Filter RamanujanBound RamanujanBound.Variety
variable {k R I σ G : Type} [CommRing k] [CommRing R] [AddCommGroup G] {X Y : Variety k} {u : I → ℕ}

structure Units (u : I → ℕ) (w : I → R) : Prop where
  digits : Digits u w
  inv : ∃ v, Digits u v ∧ ∀ i, v i * w i = 1

namespace Units
variable {v w : I → R}
theorem one : Units u fun _ => (1 : R) := ⟨.const 1, 1, .const 1, by simp⟩
theorem isUnit (h : Units u w) (i) : IsUnit (w i) := have ⟨_, _, e⟩ := h.2; .of_mul_eq_one_right _ (e i)
theorem comp {J : Type} (h : Units u w) (e : J → I) : Units (u <| e ·) (w <| e ·) := have ⟨_, a, b⟩ := h.2; ⟨h.1.comp e, _, a.comp e, fun _ => b _⟩

theorem mul : Units u v → Units u w → Units u fun i => v i * w i
  | ⟨a, _, b, e⟩, ⟨c, _, d, f⟩ => ⟨a.mul c, _, b.mul d, fun i => by rw [mul_mul_mul_comm, e, f, one_mul]⟩

theorem power {r : R} (h : IsUnit r) {n} (s : Short u n) : Units u fun i => r ^ n i := ⟨.power r s, _, .power h.unit⁻¹.1 s, by simp [← mul_pow]⟩
end Units

variable (X) in
structure Chart (h : X.G) where
  s : X.Form
  R : Type
  [ring : CommRing R]
  [algebra : Algebra k R]
  [finite : Algebra.FiniteType k R]
  π : X.A →ₐ[k] R
  unit : IsUnit (π s.val)
  desc (C : Type) [CommRing C] [Algebra k C] (p : X.A →ₐ[k] C) : IsUnit (p s.val) → ∃ q : R →ₐ[k] C, ∀ g, ∃ w, IsUnit w ∧ ∀ a ∈ X.deg g, p a = w * q (π a)
  frac (r : R) : ∃ g, ∃ a ∈ X.deg g, ∃ b ∈ X.deg g, IsUnit (π b) ∧ π a = π b * r
  pad (g) : ∀ᶠ m : ℕ in atTop, ∃ a ∈ X.deg (g + m • h), IsUnit (π a)

attribute [instance] Chart.ring Chart.algebra Chart.finite

namespace Chart
variable {h : X.G} {h' : Y.G} (χ : Chart X h)

theorem exists_pow [IsNoetherianRing X.A] : ∀ᶠ n : ℕ in atTop, ∀ g, ∀ a ∈ X.deg g, χ.π a = 0 → χ.s.val ^ n * a = 0 := by
  obtain ⟨q, e⟩ := χ.desc χ.s.Away (IsScalarTower.toAlgHom ..) (IsLocalization.Away.algebraMap_isUnit _)
  refine (LinearMap.eventually_iSup_ker_pow_eq (LinearMap.mulLeft X.A χ.s.val)).mono fun n top g a m z => ?_
  obtain ⟨w, -, e⟩ := e g
  obtain ⟨⟨_, j, rfl⟩, p⟩ := (IsLocalization.map_eq_zero_iff (.powers χ.s.val) χ.s.Away a).1 (by simpa [z] using e a m)
  simpa using top.le (Submodule.mem_iSup_of_mem j (b := a) (by simpa using p))

theorem _root_.IsUnit.tensor {A B : Type} [CommRing A] [CommRing B] [Algebra k A] [Algebra k B] {a : A} {b : B} (p : IsUnit a) (q : IsUnit b) : IsUnit (a ⊗ₜ[k] b) := by
  simpa using (p.map (Algebra.TensorProduct.includeLeft (R := k) (S := k))).mul (q.map Algebra.TensorProduct.includeRight)

abbrev prod (χ' : Chart Y h') : Chart (X.prod Y) (h, h') where
  s := ⟨(χ.s.deg, χ'.s.deg), χ.s.val ⊗ₜ χ'.s.val, Submodule.apply_mem_map₂ _ χ.s.mem χ'.s.mem⟩
  R := TensorProduct k χ.R χ'.R
  finite := .trans (S := χ.R) inferInstance inferInstance
  π := Algebra.TensorProduct.map χ.π χ'.π
  unit := χ.unit.tensor χ'.unit
  desc C _ _ p unit := by
    have split (a b) : p (a ⊗ₜ b) = p.comp (X.fst Y).alg a * p.comp (X.snd Y).alg b :=
      .trans (congrArg p (.symm ((Algebra.TensorProduct.tmul_mul_tmul ..).trans (by simp)))) (map_mul ..)
    rw [split, IsUnit.mul_iff] at unit
    obtain ⟨q, e⟩ := χ.desc C _ unit.1; obtain ⟨q', e'⟩ := χ'.desc C _ unit.2
    refine ⟨Algebra.TensorProduct.productMap q q', fun g => ?_⟩
    obtain ⟨w, a, e⟩ := e g.1; obtain ⟨w', b, e'⟩ := e' g.2
    exact ⟨_, a.mul b, fun _ m => prod_induction m (fun a m b n => by rw [split, e a m, e' b n, mul_mul_mul_comm]; rfl) fun _ _ a b => by simp only [map_add, a, b, mul_add]⟩
  frac r := by
    induction r with
    | tmul r r' =>
      obtain ⟨g, a, ha, b, hb, u, e⟩ := χ.frac r; obtain ⟨g', a', ha', b', hb', u', e'⟩ := χ'.frac r'
      exact ⟨(g, g'), a ⊗ₜ a', Submodule.apply_mem_map₂ _ ha ha', b ⊗ₜ b', Submodule.apply_mem_map₂ _ hb hb', u.tensor u', (congrArg₂ (· ⊗ₜ[k] ·) e e').trans (Algebra.TensorProduct.tmul_mul_tmul ..).symm⟩
    | add _ _ p q =>
      obtain ⟨g, a, ha, b, hb, u, e⟩ := p; obtain ⟨g', a', ha', b', hb', u', e'⟩ := q
      exact ⟨g + g', _, add_mem ((X.prod Y).mul_mem ha hb') ((X.prod Y).mul_mem hb ha'), _, (X.prod Y).mul_mem hb hb', by rw [map_mul]; exact u.mul u',
        by simp only [map_add, map_mul, e, e']; ring⟩
  pad g := ((χ.pad g.1).and (χ'.pad g.2)).mono fun _ ⟨⟨a, m, u⟩, b, n, v⟩ => ⟨a ⊗ₜ b, Submodule.apply_mem_map₂ _ m n, u.tensor v⟩

def Lifts (u : I → ℕ) (g : I → X.G) (r : I → χ.R) : Prop := ∃ f, Digits u f ∧ ∀ i, f i ∈ X.deg (g i) ∧ χ.π (f i) = r i

theorem Lifts.mul {χ : Chart X h} {g g' e : I → X.G} {r r'} : χ.Lifts u g r → χ.Lifts u g' r' → (∀ i, g i + g' i = e i) → χ.Lifts u e fun i => r i * r' i
  | ⟨_, a, p⟩, ⟨_, b, q⟩, e => ⟨_, a.mul b, fun i => ⟨X.mul_mem (p i).1 (q i).1 (e i), by simp [p, q]⟩⟩

variable [X.Projective] {n : I → ℕ+}

theorem eventually_pad {g : I → X.G} (s : ShortDeg (n ·) g) : ∀ᶠ c : ℕ in atTop, ∃ w, Units (n ·) w ∧ χ.Lifts (n ·) (fun i => g i + (n i : ℕ) • c • h) w := by
  let P (g : I → X.G) := ∃ (c : ℕ) (w : _), Units (n ·) w ∧ χ.Lifts (n ·) (fun i => g i + (n i : ℕ) • c • h) w
  have pow {g a e} (m : a ∈ X.deg g) (s : Short (n ·) e) : χ.Lifts (n ·) (fun i => e i • g) fun i => χ.π a ^ e i := ⟨_, .power a s, fun _ => ⟨X.pow_mem m _, by simp⟩⟩
  have add (a b) : P a → P b → P (a + b) := fun ⟨c, _, u, p⟩ ⟨d, _, v, q⟩ => ⟨c + d, _, u.mul v, p.mul q fun i => by rw [Pi.add_apply]; module⟩
  have nat (g : X.G) {e} (s : Short (n ·) e) : P fun i => e i • g := by
    obtain ⟨m, a, ha, u⟩ := (χ.pad g).and (χ.pad 0) |>.exists.imp fun _ h => h.1.imp fun _ k => (⟨k, h.2⟩ : _ ∧ _)
    obtain ⟨b, hb, v⟩ := u
    obtain ⟨C, l⟩ := id s
    have t := (Short.times (u := (n ·)) (2 * C)).mono fun i => Nat.sub_le _ (e i)
    refine ⟨2 * C * m, _, (Units.power ha.2 s).mul (.power v t), (pow ha.1 s).mul (pow hb t) fun i => ?_⟩
    rw [← natCast_zsmul _ (_ - _), Nat.cast_sub ((l i).trans (by nlinarith [(n i).pos]))]; push_cast; module
  have := Projective.fg_group (X := X)
  have : Module.Finite ℤ X.G := Module.Finite.iff_addGroup_fg.2 this
  let b := Module.Free.chooseBasis ℤ X.G
  obtain ⟨c, w, u, p⟩ : P g := by
    convert sum_induction (s := univ) (fun j i => b.repr (g i) j • b j) P add (by simpa using! nat 0 .refl) fun j _ => ?_
    · ext; simp
    have s := s (b.coord j).toAddMonoidHom
    convert add _ _ (nat (b j) (e := fun i => (b.repr (g i) j).toNat) (s.mono fun _ => by simp [le_abs_self]))
      (nat (-b j) (e := fun i => (-b.repr (g i) j).toNat) (s.mono fun _ => by simp [neg_le_abs])) using 2
    simp only [Pi.add_apply, ← natCast_zsmul, smul_neg, ← sub_eq_add_neg, ← sub_smul, Int.toNat_sub_toNat_neg]
  rw [← map_add_atTop_eq_nat c]
  exact (χ.pad 0).mono fun m ⟨a, ha, v⟩ => ⟨_, u.mul (.power v .refl), p.mul (pow ha .refl) fun _ => by module⟩

theorem eventually_lift {V : I → Type} {r : (Σ i, V i) → χ.R} (hr : Digits (n ·.1) r) {g : I → X.G} (s : ShortDeg (n ·) g) :
    ∀ᶠ c : ℕ in atTop, ∃ w, Units (n ·) w ∧ χ.Lifts (n ·.1) (fun p => g p.1 + (n p.1 : ℕ) • c • h) fun p => w p.1 * r p := by
  classical
  obtain ⟨S, p⟩ := hr.lift_pow χ.π.toRingHom
  obtain ⟨C, p⟩ := p.exists
  obtain ⟨e, D, m, u, q⟩ : ∃ e, ∃ D ∈ X.deg e, IsUnit (χ.π D) ∧ ∀ s ∈ S, ∃ a ∈ X.deg e, χ.π a = χ.π D * s := by
    clear * -
    induction S using Finset.induction_on with
    | empty => exact ⟨0, 1, X.one_mem, by simp⟩
    | insert r S _ ih =>
      obtain ⟨e, D, m, u, q⟩ := ih; obtain ⟨g, a, ha, b, hb, v, p⟩ := χ.frac r
      exact ⟨e + g, _, X.mul_mem m hb, by simpa using u.mul v, (forall_mem_insert ..).2 ⟨⟨_, X.mul_mem m ha, by simp [p, mul_assoc]⟩,
        fun s z => have ⟨c, hc, q⟩ := q s z; ⟨_, X.mul_mem hc hb, by simp [q, mul_right_comm]⟩⟩⟩
  obtain ⟨f, hf, p⟩ := p ((X.deg e).restrictScalars ℤ) D m q
  have le (j : ℕ) : (X.deg e).restrictScalars ℤ ^ j ≤ (X.deg (j • e)).restrictScalars ℤ := by
    induction j with
    | zero => simpa [Submodule.one_le] using X.one_mem
    | succ j ih => exact Submodule.mul_le.2 fun _ a _ b => X.mul_mem (ih a) b (succ_nsmul ..).symm
  refine (χ.eventually_pad (s.sub (.smul (Short.succ.mul C) e))).mono fun c ⟨w, v, a, ha, q⟩ => ⟨_, v.mul (.power u (Short.succ.mul C)), _, (ha.comp Sigma.fst).mul hf,
    fun i => ⟨X.mul_mem (q _).1 (le _ (p i).1) (by module), ?_⟩⟩
  rw [map_mul, (q _).2]; exact (congrArg _ (p i).2).trans (mul_assoc ..).symm

theorem eventually_matrix {V W : I → Type} {r : ∀ i, Matrix (V i) (W i) χ.R} (hr : Digits₂ (n ·) r) {g : I → X.G} (s : ShortDeg (n ·) g) :
    ∀ᶠ c : ℕ in atTop, ∃ w : I → χ.R, Units (n ·) w ∧ ∃ f : ∀ i, Matrix (V i) (W i) X.A, Digits₂ (n ·) f ∧ (∀ i v w, f i v w ∈ X.deg (g i + (n i : ℕ) • c • h)) ∧
      ∀ i, (f i).map χ.π = w i • r i :=
  (χ.eventually_lift (digits₂_iff.1 hr) s).mono fun _ ⟨w, u, f, h, p⟩ =>
    ⟨w, u, fun i v w => f ⟨i, v, w⟩, digits₂_iff.2 h, fun i v w => (p ⟨i, v, w⟩).1, fun _ => Matrix.ext fun _ _ => (p _).2⟩

theorem exists_vector {V : Type} [Finite V] (r : V → χ.R) : ∃ (w : χ.R) (g : _) (f : V → X.A), IsUnit w ∧ (∀ v, f v ∈ X.deg g) ∧ χ.π ∘ f = w • r :=
  have ⟨c, w, u, f, _, p⟩ := (χ.eventually_lift (n := 1) (.finite r fun p : Σ _ : Unit, V => p.2) (.const 0)).exists
  ⟨w (), 0 + 1 • c • h, fun v => f ⟨(), v⟩, u.isUnit _, fun v => (p ⟨(), v⟩).1, funext fun v => (p ⟨(), v⟩).2⟩

end Chart

variable (X) in
structure Atlas (h : X.G) where
  ι : Type
  [fintype : Fintype ι]
  [order : LinearOrder ι]
  chart : ι → Chart X h
  cover (z : X.Point) : ∃ α, (chart α).s.val ∉ z.ideal

attribute [instance] Atlas.fintype Atlas.order

theorem Atlas.irr_le {h} (𝒜 : Atlas X h) (n : ℕ) : X.irr ≤ (Ideal.span (.range fun α => (𝒜.chart α).s.val ^ n)).radical := by
  rw [Ideal.radical_eq_sInf]
  refine le_sInf fun q ⟨l, prime⟩ => by_contra fun out => ?_
  obtain ⟨α, p⟩ := 𝒜.cover {ideal := X.core q, relevant l := out (l.trans core_le)}
  exact p ((mem_core (𝒜.chart α).s.mem).2 (prime.mem_of_pow_mem n (l (Ideal.subset_span ⟨α, rfl⟩))))

end Arakelov.Digit
