import Gln.GaussianModel.AllRanks.AmbientModel.OrdinaryMatrices
import Mathlib.Algebra.TrivSqZeroExt.Basic

namespace Grand.Mirror
open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms.Planes Filter Matrix Polynomial
open GaussianFoundations.Motives (Qbar)
open scoped Kronecker
noncomputable section
set_option linter.unusedSectionVars false

variable {σ : Scale} {R : (σ → Qbar) → Prop} {k : Lin} [Tensor k] {𝓜 : Ordinary R k} {Q Q' : Width σ} {ι ι' ι'' : σ → Type} {κ κ' κ'' : Type}
  [Fintype κ] [Fintype κ'] [Fintype κ''] [∀ i, Fintype (ι i)] [∀ i, Fintype (ι' i)] [∀ i, Fintype (ι'' i)] {d : σ → ℤ} {ω : σ → ℤ[X]}

variable (R) in
class AllIntegers : Prop extends PolyClosed R where
  int (x : σ → ℤ) : R fun i => x i

theorem entries_int [AllIntegers R] (a : ∀ i, Matrix (ι' i) (ι i) ℤ) : Entries R fun i => (a i).map (↑) :=
  .of_fun (fun _ (n : ℤ) => n) (fun _ _ => True) (.of_forall fun _ _ _ => ⟨_, trivial, rfl⟩) fun _ _ => AllIntegers.int _

variable (𝓜) in
def Killed (d : σ → ℤ) : Prop := ∀ ⦃Q⦄ (F : 𝓜.Frame Q), F.Kills fun i => d i

theorem killed_zero [RingClosed R] : Killed 𝓜 0 := fun _ F => ⟨by simpa using SumClosed.zero, by simp⟩

theorem oper_unit [RingClosed R] (𝒜 : Acts Q R k) (T) : 𝒜.oper Unit Unit T = 𝒜.act (operMatrix Q Q T) := by
  refine Lin.Map.ext fun x => funext fun _ => ?_
  have e i (p : Fin (Q i)) u : ((), p) = (Space.monomials Q Unit).emb i u ↔ u = p.cast (by simp) := by
    have : u.1 < Q i := by simpa using u.2
    simp [Space.monomials, Fin.ext_iff, Nat.mod_eq_of_lt this, eq_comm]
  rw [Acts.oper, Acts.op_apply, Fintype.sum_unique]
  refine congrArg (fun a => 𝒜.act a x ()) ?_
  ext i p q
  simp [Space.part, e, ite_and, operMatrix]

variable (Q') in
def polySpace (A : Space Q ι κ) : Space (Q'.mul Q) (fun i => Fin (Q' i) × ι i) κ :=
  ⟨fun i u => ((A.emb i u.2).1, finProdFinEquiv (u.1, (A.emb i u.2).2)), A.inj.mono fun _ h _ _ e =>
    have := finProdFinEquiv.injective congr($e.2)
    Prod.ext congr($this.1) (h (Prod.ext congr($e.1) congr($this.2)))⟩

open Classical in
theorem part_over (A : Space Q ι κ) (B : Space Q ι' κ') (a : ∀ i, Matrix (Fin (Q' i)) (Fin (Q' i)) Qbar) (b l' l) :
    Space.part (polySpace Q' A) (polySpace Q' B) (fun i => a i ⊗ₖ b i) l' l =
      Space.part (Ordinary.pairs Q' Q) (Ordinary.pairs Q' Q) (fun i => a i ⊗ₖ Space.part A B b l' l i) () () := by
  ext i p q
  let f : Fin (Q' i) × Fin (Q i) ≃ Fin (Q'.mul Q i) := finProdFinEquiv
  obtain ⟨p, rfl⟩ := f.surjective p
  obtain ⟨q, rfl⟩ := f.surjective q
  have e {ι κ} (A : Space Q ι κ) (l p u) : (l, f p) = (polySpace Q' A).emb i u ↔ p.1 = u.1 ∧ (l, p.2) = A.emb i u.2 :=
    Prod.ext_iff.trans ((and_congr_right' f.injective.eq_iff).trans (by simp only [Prod.ext_iff]; exact and_left_comm))
  have e' (p u) : ((), f p) = (Ordinary.pairs Q' Q).emb i u ↔ p = u := Prod.ext_iff.trans ((and_iff_right rfl).trans f.injective.eq_iff)
  simp only [Space.part, of_apply, e, e']
  conv_rhs => simp only [ite_and, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  simp [Fintype.sum_prod_type, ite_and, Finset.mul_sum]

theorem exists_factor {A l m n : Type} [CommRing A] [Fintype m] [Fintype n] {a : Matrix m n A} {b : Matrix l n A}
    (h : ∀ (J : Type) [CommRing J] (φ : A →+* J) f, a.map φ *ᵥ f = 0 → b.map φ *ᵥ f = 0) : ∃ c : Matrix l m A, c * a = b := by
  classical
  let V := Submodule.span A (.range a)
  have r (g : n → A) : ∑ v, TrivSqZeroExt.inl (g v) * TrivSqZeroExt.inr (V.mkQ (Pi.single v 1)) = 0 ↔ g ∈ V := by
    simp only [TrivSqZeroExt.inl_mul_inr, ← V.mkQ.map_smul, ← Pi.single_smul, smul_eq_mul, mul_one]
    rw [← TrivSqZeroExt.inr_sum, ← map_sum, Finset.univ_sum_single, ← Submodule.Quotient.mk_eq_zero]
    exact TrivSqZeroExt.inr_injective.eq_iff
  have q := h _ (TrivSqZeroExt.inlHom A (_ ⧸ V)) _ (funext fun u => (r _).2 (Submodule.subset_span ⟨u, rfl⟩))
  choose c q using fun u => (Submodule.mem_span_range_iff_exists_fun _).1 ((r (b u)).1 congr($q u))
  exact ⟨of c, Matrix.ext fun u v => by simpa [Matrix.mul_apply] using congr($(q u) v)⟩

def remMatrix (n : ℕ) (ω : ℤ[X]) : Matrix (Fin n) (Fin n) ℤ := of fun u v => (X ^ v.1 %ₘ ω).coeff u

theorem rem_eq_act [RingClosed R] (𝒜 : Acts Q R k) (h : ∀ i, (ω i).Monic) :
    𝒜.rem Unit (fun i => (ω i).map (Int.castRingHom _)) = 𝒜.act fun i => (remMatrix (Q i) (ω i)).map (↑) := by
  refine (oper_unit ..).trans (congrArg _ ?_)
  ext i u v
  simpa [operMatrix, remMatrix] using congr(coeff $(map_modByMonic (p := X ^ v.1) (Int.castRingHom Qbar) (h i)) u).symm

theorem sum_coeff_smul {A : Type} [CommRing A] {n : ℕ} {f : A[X]} (h : f.degree < n) : ∑ m : Fin n, f.coeff m • (X ^ m.1 : A[X]) = f := by
  rw [Polynomial.sum_fin (fun m c => c • (X ^ m : A[X])) (by simp) h]; simp [smul_X_eq_monomial]

variable (Q') in
structure Fits (ω : σ → ℤ[X]) : Prop where
  monic (i) : (ω i).Monic
  le : ∀ᶠ i in σ.𝒰, (ω i).natDegree ≤ Q' i

theorem Fits.degree_lt (h : Fits Q' ω) : ∀ᶠ i in σ.𝒰, ∀ f, (f %ₘ ω i).degree < Q' i :=
  h.le.mono fun i l f => (degree_modByMonic_lt f (h.monic i)).trans_le (degree_le_of_natDegree_le l)

structure Product (𝓜 : Ordinary R k) (Q' Q : Width σ) where
  line : 𝓜.Frame Q'
  fibre : 𝓜.Frame Q
  disjoint : Disjoint line.sites fibre.sites

variable (ι) in
structure Sample where
  i : σ
  J : Type
  [ring : CommRing J]
  c : J
  f : ι i → J

attribute [instance] Sample.ring

def Sample.apply (s : Sample ι) (a : ∀ i, Matrix (ι' i) (ι i) ℤ[X]) : ι' s.i → s.J := (a s.i).map (aeval s.c) *ᵥ s.f

namespace Product
variable [AllIntegers R] (P : Product 𝓜 Q' Q) (A : Space Q ι κ) (B : Space Q ι' κ') (E : Space Q ι'' κ'')

def sites : Set Site := P.line.sites ∪ P.fibre.sites

def both : 𝓜.Frame (Q'.mul Q) := (P.line.exists_tens P.fibre P.disjoint).choose

theorem op_kronecker {a b} (h : Entries R a) (h' : Entries R b) (x l) :
    P.both.op (polySpace Q' A) (polySpace Q' B) (fun i => a i ⊗ₖ b i) x l = P.line.act a (fun _ => P.fibre.op A B b x l) () := by
  have e l' := congr($((P.line.exists_tens P.fibre P.disjoint).choose_spec.2 a _ h (h'.part A B l l')) (fun _ => x l') ())
  simp only [Acts.op_apply, Fintype.sum_unique, part_over] at e ⊢
  refine (Finset.sum_congr rfl fun l' _ => e l').trans ?_
  simp only [Lin.Map.mul_apply]
  rw [← Finset.sum_apply, ← map_sum]
  exact congrArg (P.line.act a · ()) (funext fun _ => Finset.sum_apply ..)

def big (T : ∀ i, ι' i → ι i → ℤ[X] →ₗ[ℤ] ℤ[X]) : k.Map κ κ' :=
  P.both.op (polySpace Q' A) (polySpace Q' B) fun i => (of fun u v => (T i u.2 v.2 (X ^ v.1.1)).coeff u.1).map (↑)

theorem on_big (T) : (On P.sites).HasMap (P.big A B T) := P.both.hasMap_op _ _ fun _ _ => by
  rw [sites, ← (P.line.exists_tens P.fibre P.disjoint).choose_spec.1]
  exact P.both.on_act ((entries_int _).part ..)

theorem big_mem (T x) : P.big A B T x ∈ P.fibre.sub B := by
  classical
  have := (P.both.mem_sub _).1 (show P.big A B T x ∈ _ from P.both.op_mem _ _ (entries_int _) x)
  refine (P.fibre.mem_sub B).2 (funext fun l => ?_)
  simpa [this, P.line.act_one] using (P.op_kronecker B B .one .one (P.big A B T x) l).symm

theorem big_congr (z : Killed 𝓜 d) {T T'} (h : ∀ᶠ i in σ.𝒰, ∀ u v, ∀ m < Q' i, C (d i) ∣ (T : ∀ i, ι' i → ι i → ℤ[X] →ₗ[ℤ] ℤ[X]) i u v (X ^ m) -
    (T' : ∀ i, ι' i → ι i → ℤ[X] →ₗ[ℤ] ℤ[X]) i u v (X ^ m)) : P.big A B T = P.big A B T' := by
  let b i : Matrix (Fin (Q' i) × ι' i) (Fin (Q' i) × ι i) ℤ := of fun u v => (T i u.2 v.2 (X ^ v.1.1) - T' i u.2 v.2 (X ^ v.1.1)).coeff u.1 / d i
  rw [← sub_eq_zero, big, big, ← Acts.op_sub _ _ _ (entries_int _) (entries_int _),
    Acts.op_congr _ _ _ ((entries_int _).sub (entries_int _)) (a' := fun i => (d i : Qbar) • (b i).map (↑))]
  · refine Lin.Map.ext fun x => funext fun l => ?_
    rw [Acts.op_smul _ _ _ (z P.both).1 (entries_int _), (z P.both).2]; rfl
  filter_upwards [h] with i h
  ext u v
  have := Int.mul_ediv_cancel' ((C_dvd_iff_dvd_coeff ..).1 (h u.2 v.2 _ v.1.2) u.1)
  simpa [b] using congr(($this.symm : Qbar))

theorem big_ext {T T' : ∀ i, ι' i → ι i → ℤ[X] →ₗ[ℤ] ℤ[X]} (h : ∀ i u v f, T i u v f = T' i u v f) (x) : P.big A B T x = P.big A B T' x := by
  simp only [big, h]

theorem big_add (T T') : P.big A B (fun i u v => T i u v + T' i u v) = P.big A B T + P.big A B T' := by
  rw [big, big, big, ← Acts.op_add _ _ _ (entries_int _) (entries_int _)]
  congr 1; ext; simp

theorem big_big {T' : ∀ i, ι'' i → ι' i → ℤ[X] →ₗ[ℤ] ℤ[X]} {T : ∀ i, ι' i → ι i → ℤ[X] →ₗ[ℤ] ℤ[X]}
    (h : ∀ᶠ i in σ.𝒰, ∀ u v f, (T i u v f).degree < Q' i) (x) :
    P.big B E T' (P.big A B T x) = P.big A E (fun i u w => ∑ v, T' i u v ∘ₗ T i v w) x := by
  rw [big, big, Acts.op_op _ _ _ _ (entries_int _) (entries_int _)]
  refine congr($(P.both.op_congr _ _ (entries_int _) ?_) x).symm
  filter_upwards [h] with i h
  ext u w
  simp only [map_apply, of_apply, LinearMap.sum_apply, finsetSum_coeff, Int.cast_sum, Matrix.mul_apply, Fintype.sum_prod_type_right]
  refine Finset.sum_congr rfl fun v _ => ?_
  conv_lhs => rw [LinearMap.comp_apply, ← sum_coeff_smul (h ..)]
  simp only [map_sum, map_smul, finsetSum_coeff, coeff_smul, Int.cast_sum, smul_eq_mul, Int.cast_mul, mul_comm]

def cell (ω : σ → ℤ[X]) (a : ∀ i, Matrix (ι' i) (ι i) ℤ[X]) : k.Map κ κ' := P.big A B fun i u v => modByMonicHom (ω i) ∘ₗ .mulLeft ℤ (a i u v)

theorem on_cell (ω a) : (On P.sites).HasMap (P.cell A B ω a) := P.on_big ..

theorem cell_add (ω a b) : P.cell A B ω (fun i => a i + b i) = P.cell A B ω a + P.cell A B ω b := by
  rw [cell, cell, cell, ← big_add]
  exact Lin.Map.ext (P.big_ext _ _ (by simp [add_mul, add_modByMonic]))

theorem cell_const (h : ∀ i, (ω i).Monic) (b : ∀ i, Matrix (ι' i) (ι i) ℤ) (x l) : P.cell A B ω (fun i => (b i).map C) x l =
    P.line.rem Unit (fun i => (ω i).map (Int.castRingHom _)) (fun _ => P.fibre.op A B (fun i => (b i).map (↑)) x l) () := by
  rw [rem_eq_act _ h, ← P.op_kronecker _ _ (entries_int _) (entries_int _), cell, big]
  refine congrArg (fun a => P.both.op _ _ a x l) ?_
  ext i u v
  simp only [map_apply, of_apply, LinearMap.comp_apply, LinearMap.mulLeft_apply, ← smul_eq_C_mul, map_smul, coeff_smul]
  simp [mul_comm, remMatrix]

theorem cell_congr (z : Killed 𝓜 d) (m : ∀ i, (ω i).Monic) {a b : ∀ i, Matrix (ι' i) (ι i) ℤ[X]}
    (h : ∀ᶠ i in σ.𝒰, ∀ u v, a i u v - b i u v ∈ Ideal.span {C (d i), ω i}) : P.cell A B ω a = P.cell A B ω b := by
  refine P.big_congr _ _ z (h.mono fun i h u v n _ => ?_)
  obtain ⟨f, g, e⟩ := Ideal.mem_span_pair.1 (h u v)
  use f * X ^ n %ₘ ω i
  rw [← smul_eq_C_mul, ← smul_modByMonic, smul_eq_C_mul]
  exact (sub_modByMonic ..).symm.trans (modByMonic_eq_of_dvd_sub (m i) ⟨g * X ^ n, by dsimp; linear_combination -X ^ n * e⟩)

theorem cell_cell (h : Fits Q' ω) (a b x) : P.cell B E ω b (P.cell A B ω a x) = P.cell A E ω (fun i => b i * a i) x := by
  refine (P.big_big _ _ _ (h.degree_lt.mono fun _ h _ _ _ => h _) x).trans (P.big_ext _ _ (fun i u w f => ?_) x)
  simp only [LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.mulLeft_apply, Matrix.mul_apply, Finset.sum_mul, map_sum]
  exact Finset.sum_congr rfl fun v _ => modByMonic_eq_of_dvd_sub (h.monic i) (by rw [mul_assoc, ← mul_sub]; exact (dvd_modByMonic_sub ..).mul_left _)

theorem cell_one [DecidableEq κ] (h : ∀ i, (ω i).Monic) (x l) :
    P.cell (.whole κ Q) (.whole κ Q) ω (fun _ => 1) x l = P.line.rem Unit (fun i => (ω i).map (Int.castRingHom _)) (fun _ => x l) () := by
  have := (P.fibre.mem_sub (.whole κ Q) (x := x)).1 (by simp)
  simpa [this] using P.cell_const (.whole κ Q) (.whole κ Q) h (fun _ => 1) x l

def samples (h : Fits Q' ω) (d : σ → ℤ) (x : κ → k.M) : Filter (Sample ι) where
  sets := {S | ∃ (ι' : σ → Type) (_ : ∀ i, Fintype (ι' i)) (κ' : Type) (_ : Fintype κ') (B : Space Q ι' κ') (a : _), P.cell A B ω a x = 0 ∧
    ∀ᶠ i in σ.𝒰, ∀ s : Sample ι, s.i = i → (d s.i : s.J) = 0 → aeval s.c (ω s.i) = 0 → s.apply a = 0 → s ∈ S}
  univ_sets := ⟨_, _, _, _, A, fun _ => 0, by simpa using congr($(P.cell_add A A ω (fun _ => 0) fun _ => 0) x), by simp⟩
  sets_of_superset := fun ⟨_, _, _, _, B, a, z, e⟩ l => ⟨_, _, _, _, B, a, z, e.mono fun _ e s a b c d => l (e s a b c d)⟩
  inter_sets := fun ⟨ι', _, _, _, B, a, z, e⟩ ⟨ι'', _, _, _, E, b, z', e'⟩ => ⟨_, inferInstance, _, inferInstance, B.sum E, fun i => fromRows (a i) (b i), by
    classical
    have := congr($(P.cell_add A (B.sum E) ω (fun i => (fromRows 1 0 : Matrix (ι' i ⊕ ι'' i) (ι' i) ℤ[X]) * a i)
      fun i => (fromRows 0 1 : Matrix (ι' i ⊕ ι'' i) (ι'' i) ℤ[X]) * b i) x)
    rw [Lin.Map.add_apply, ← P.cell_cell A B _ h, ← P.cell_cell A E _ h, z, z', map_zero, map_zero, add_zero] at this
    convert this using 3
    ext i (_ | _) v : 3 <;> simp, by
    filter_upwards [e, e'] with i e e' s a b c d
    exact ⟨e s a b c (funext fun u => congr($d (.inl u))), e' s a b c (funext fun u => congr($d (.inr u)))⟩⟩

variable (h : Fits Q' ω) {x : κ → k.M}

theorem eventually_samples {p : σ → Prop} (e : ∀ᶠ i in σ.𝒰, p i) : ∀ᶠ s in P.samples A h d x, p s.i ∧ (d s.i : s.J) = 0 ∧ aeval s.c (ω s.i) = 0 :=
  let ⟨_, _, _, _, B, a, z, _⟩ := (P.samples A h d x).univ_sets
  ⟨_, _, _, _, B, a, z, e.mono fun _ e _ a b c _ => ⟨a ▸ e, b, c⟩⟩

theorem cell_eq_zero_iff (z : Killed 𝓜 d) {b} : P.cell A E ω b x = 0 ↔ ∀ᶠ s in P.samples A h d x, s.apply b = 0 := by
  classical
  refine ⟨fun e => ⟨_, _, _, _, E, b, e, .of_forall fun _ _ _ _ _ => id⟩, fun ⟨ι', _, _, _, B, a, e, l⟩ => ?_⟩
  have : ∀ᶠ i in σ.𝒰, ∃ n : Matrix (ι'' i) (ι' i) ℤ[X], ∀ u v, b i u v - (n * a i) u v ∈ Ideal.span {C (d i), ω i} := by
    filter_upwards [l] with i l
    have m : C (d i) ∈ Ideal.span {C (d i), ω i} ∧ ω i ∈ Ideal.span {C (d i), ω i} := Set.pair_subset_iff.1 Ideal.subset_span
    generalize Ideal.span {C (d i), ω i} = I at m
    simp only [← Ideal.Quotient.eq_zero_iff_mem] at m ⊢
    have o := Ideal.Quotient.mk_surjective (I := I)
    generalize Ideal.Quotient.mk I = π at m o
    obtain ⟨n, q⟩ := exists_factor (a := (a i).map π) (b := (b i).map π) fun J _ φ f => by
      have c : ⇑(aeval (R := ℤ) (φ (π X))) = φ ∘ π :=
        congr(⇑$(show (aeval (R := ℤ) (φ (π X))).toRingHom = φ.comp π from ringHom_ext' (Subsingleton.elim ..) (aeval_X _)))
      have := l ⟨i, J, φ (π X), f⟩ rfl (by simpa using congrArg φ m.1)
      simpa only [Sample.apply, c, Function.comp_apply, m.2, map_zero, forall_const, Matrix.map_map] using this
    choose t o using o
    exact ⟨n.map t, fun u v => by simpa [Matrix.mul_apply, o, sub_eq_zero] using congr($q u v).symm⟩
  obtain ⟨n, c⟩ := Filter.skolem.1 this
  rw [P.cell_congr A E z h.monic c, ← P.cell_cell A B E h, e, map_zero]

theorem exists_lift [Q'.Linear] (z : Killed 𝓜 d) {a : ∀ i, Matrix (ι' i) (κ × Fin (Q i)) ℤ[X]} {n : σ → ℕ} {t : ℝ} (r : Q'.Ratio n t) (l : t < 1)
    (deg : ∀ᶠ i in σ.𝒰, ∀ u v, ∀ m > n i, d i ∣ (a i u v).coeff m) :
    ∃ f : k.Map κ κ', On P.sites f.graph ∧ (∀ x, f x ∈ P.fibre.sub B) ∧ ∀ ω, Fits Q' ω → ∀ x ∈ (P.line.polys Unit (1 - t)).pow κ, ∀ l,
      P.cell (.whole κ Q) B ω a x l = P.line.rem Unit (fun i => (ω i).map (Int.castRingHom _)) (fun _ => f x l) () := by
  classical
  have le : ∀ᶠ i in σ.𝒰, n i ≤ Q' i := by simpa [Width.len] using Q'.le_len r l
  have r' : Q'.Ratio (fun i => Q' i - n i) (1 - t) := (Q'.ratio_self.sub r).congr' (le.mono fun i l => by simp [l, sub_div])
  have o : Fits Q' fun i => X ^ (Q' i - n i) := ⟨fun _ => monic_X_pow _, by simp⟩
  let b i := (a i).map fun f => ∑ m ∈ .range (n i + 1), monomial m (f.coeff m)
  let T i u v : ℤ[X] →ₗ[ℤ] ℤ[X] := .mulLeft ℤ (b i u v) ∘ₗ modByMonicHom (X ^ (Q' i - n i))
  refine ⟨P.big (.whole κ Q) B T, P.on_big .., P.big_mem _ _ _, fun ω h x m l => ?_⟩
  have c : P.cell (.whole κ Q) (.whole κ Q) (fun i => X ^ (Q' i - n i)) (fun _ => 1) x = x := funext fun j => by
    simp only [P.cell_one o.monic, Polynomial.map_pow, map_X]
    rw [P.line.rem_X_pow r', P.line.mem_polys.1 (Lin.Sub.mem_pow.1 m j)]
  have e := P.cell_const B B h.monic (fun _ => 1) (P.big (.whole κ Q) B T x) l
  simp only [map_zero, map_one, Matrix.map_one, Int.cast_zero, Int.cast_one, (P.fibre.mem_sub B).1 (P.big_mem ..)] at e
  refine (congrFun ?_ l).trans e
  rw [P.cell_congr _ _ z h.monic (b := b)]
  · conv_lhs => rw [← c]
    refine (P.big_big _ _ _ (o.degree_lt.mono fun _ h _ _ _ => h _) x).trans ((P.big_ext _ _ (fun i u v f => ?_) x).trans (P.big_big _ _ _ ?_ x).symm)
    · simp only [LinearMap.sum_apply]
      rw [Fintype.sum_eq_single v fun _ n => by simp [n], Fintype.sum_eq_single u fun _ n => by simp [n.symm]]
      simp [T]
    filter_upwards [le] with i le u v f
    have : (b i u v).degree ≤ n i := degree_le_of_natDegree_le (natDegree_sum_le_of_forall_le _ _ fun m h =>
      (natDegree_monomial_le _).trans (Finset.mem_range_succ_iff.1 h))
    refine (degree_mul_le ..).trans_lt ((add_le_add_left this _).trans_lt ?_)
    refine (WithBot.add_lt_add_left (by simp) (degree_modByMonic_lt _ (o.monic i))).trans_le ?_
    rw [degree_X_pow]; norm_cast; omega
  filter_upwards [deg] with i deg u v
  refine Ideal.mem_of_dvd _ ((C_dvd_iff_dvd_coeff (d i) _).2 fun m => ?_) (Ideal.subset_span (.inl rfl))
  obtain h | h := le_or_gt m (n i)
  · simp [b, coeff_monomial, h]
  · simpa [b, coeff_monomial, h.not_ge] using deg u v m h

end Product
end
end Grand.Mirror
