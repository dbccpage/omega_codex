import Gln.GaussianModel.Arakelov.ThetaMultipliers.Vanishing.GradedBimodule

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Arakelov.Theta.Core
open GaussianVarieties GaussianVarieties.Jets Finset Arakelov.Theta.Core.Right Both TensorProduct
open GaussianVarieties.Heart (Toric toric)

variable {G A R : Type} [AddCommGroup G] [Ring A] [Ring R] [Algebra Qbar R] {𝒜 : Graded G A} {r : ℕ} {b g : ℤ} {e : G}

section
variable {U V : Idx} (d : Matrix U V A)

def pairs : Subring (Matrix U U A × Matrix V V A) where
  carrier := {p | p.1 * d = d * p.2}
  zero_mem' := by simp
  one_mem' := by simp
  neg_mem' := by simp
  add_mem' := by simp +contextual [Matrix.add_mul, Matrix.mul_add]
  mul_mem' {a b} (p : _ = _) (q : _ = _) := show a.1 * b.1 * d = d * (a.2 * b.2) by rw [Matrix.mul_assoc, q, ← Matrix.mul_assoc, p, Matrix.mul_assoc]

def con : RingCon (pairs d) where
  __ := Setoid.ker fun p : pairs d => p.1.1 * d
  add' {a b u v} (p : a.1.1 * d = b.1.1 * d) (q : u.1.1 * d = v.1.1 * d) := show (a.1.1 + u.1.1) * d = (b.1.1 + v.1.1) * d by simp [Matrix.add_mul, p, q]
  mul' {a b u v} (p : a.1.1 * d = b.1.1 * d) (q : u.1.1 * d = v.1.1 * d) := show a.1.1 * u.1.1 * d = b.1.1 * v.1.1 * d by
    rw [Matrix.mul_assoc, q, Matrix.mul_assoc, v.2, ← Matrix.mul_assoc, p, Matrix.mul_assoc]

abbrev Endo := (con d).Quotient

namespace Endo

def val : Endo d →+ Matrix U V A := .mk' (Quotient.lift (·.1.1 * d) fun _ _ => id) (by rintro ⟨_⟩ ⟨_⟩; exact Matrix.add_mul ..)

theorem injective : Function.Injective (val d) := by rintro ⟨_⟩ ⟨_⟩ h; exact Quotient.sound h

variable (𝒜) in
def graded : Graded G (Endo d) where
  deg e := AddSubgroup.map (con d).mk'.toAddMonoidHom ⟨⟨⟨{p | Has 𝒜 e p.1.1 ∧ Has 𝒜 e p.1.2}, fun h k => ⟨h.1.add k.1, h.2.add k.2⟩⟩, .zero, .zero⟩, fun h => ⟨h.1.neg, h.2.neg⟩⟩
  one_mem := ⟨1, ⟨.diagonal 𝒜.one_mem, .diagonal 𝒜.one_mem⟩, rfl⟩
  mul_mem' := by rintro _ _ _ _ ⟨p, h, rfl⟩ ⟨q, k, rfl⟩; exact ⟨p * q, ⟨h.1.mul k.1, h.2.mul k.2⟩, rfl⟩

end Endo
end

theorem Right.Fine.exists_high {σ M : Type} [Fintype σ] [LinearOrder σ] [AddCommGroup M] {s : Scale A σ} {S : Right s M} {c m : ℕ} {T : Ray s c}
    (two : S.Fine 1 b T) (one : S.Fine 0 (b + m) T) (pos : 0 < m) {z : Finset σ → _} (p : ∀ U, z U ∈ (S.hom_d T 0).ker.deg (b + #U * m))
    (low : ∀ U, #U < 3 → z U = 0) (e : kos ((S.hom_d T 0).ker.axis · ^ m) z = 0) :
    ∃ y : Finset σ → _, (∀ U, y U ∈ (S.hom_d T 0).ker.deg (b + #U * m)) ∧ y ∅ = 0 ∧ kos ((S.hom_d T 0).ker.axis · ^ m) y = z := by
  have cut {M : Type} [AddCommGroup M] {P : Axial σ ℤ M} (h : Reg P b) (n) {z : Finset σ → M} (p : ∀ U, z U ∈ P.deg (b + #U * m)) (low : ∀ U, #U < n + 1 → z U = 0)
      (e : kos (P.axis · ^ m) z = 0) : ∃ y : Finset σ → M, (∀ U, y U ∈ P.deg (b + #U * m)) ∧ (∀ U, #U < n → y U = 0) ∧ kos (P.axis · ^ m) y = z := by
    obtain ⟨y, u, v⟩ := h.sound pos le_rfl z p e
    exact ⟨fun U => if n < #U + 1 then y U else 0, fun U => ite_mem.2 ⟨fun _ => u U, fun _ => zero_mem _⟩, fun U _ => ite_eq_right (by omega),
      funext fun U => (kos_cut (n < ·) y U).trans (by rw [v]; split_ifs; exacts [rfl, (low U (by omega)).symm])⟩
  have h := S.hom_d T 0
  obtain ⟨y, my, ly, ey⟩ := cut (two.reg.pi (ι := T.V 0) (e := (0 : ℕ) * c) (by simp)) 2 (p · |>.1) low e
  obtain ⟨w, mw, lw, ew⟩ := cut two.cycles 1 (z := (S.mat (T.d 0) <| y ·)) (fun U => ⟨by simpa using h.mem (my U), by simp [Right.mat_mat, (T.splits 0).zero]⟩)
    (fun U l => by simp [ly U l]) (funext fun U => (kos_map h y U).symm.trans (by rw [ey]; exact (p U).2))
  have this (U) : ∃ n ∈ (S.axial.pi (T.V 0) ((0 : ℕ) * c)).deg (b + #U * m), S.mat (T.d 0) n = w U ∧ (U = ∅ → n = 0) := by
    obtain rfl | n := U.eq_empty_or_nonempty
    · exact ⟨0, zero_mem _, by simp [lw]⟩
    obtain ⟨v, a, b⟩ := one.onto le_rfl (by have : (1 : ℤ) ≤ #U := mod_cast n.card_pos; nlinarith) (mw U)
    exact ⟨v, a, b, (absurd · n.ne_empty)⟩
  choose n mn en ln using this
  refine ⟨y - kos ((S.axial.pi (T.V 0) ((0 : ℕ) * c)).axis · ^ m) n, fun U => ⟨sub_mem (my U) (kos_mem mn U), (map_sub ..).trans (sub_eq_zero.2 ?_)⟩,
    by simp [ly, kos_apply], (map_sub ..).trans (sub_eq_self.2 (kos_sq _) |>.trans ey)⟩
  rw [kos_map h, funext en]; exact (congrFun ew U).symm

theorem koszul_zero {Λ : Type} [Ring Λ] {T : 𝒜.Mod Λ} (x : 𝒜.Axes r) (d : Finset (Fin (r + 1)) → G) (k : ∀ U, d U = e) (z) (h : T.koszul (x.form · ^ 0) d z = 0) :
    ∃ y, T.koszul (x.form · ^ 0) d y = z := by
  simp only [pow_zero] at h ⊢
  obtain ⟨y, h⟩ := T.koszul_kills (fun _ => 1) (a := e) (e := 0) (g := 1) (d := d) (d' := d) (by simpa) (by simp) h 0 (by simpa using 𝒜.one_mem)
  exact ⟨y, h.trans (by simp)⟩

theorem koszul_transfer {M : Type} [AddCommGroup M] {P : Axial (Fin (r + 1)) ℤ M} (x : 𝒜.Axes r) (φ : A →+ M) (inj : Function.Injective φ)
    (comm : ∀ f j, φ (f * x.form j) = P.axis j (φ f)) (mem : ∀ (g : ℤ), ∀ f ∈ 𝒜.deg (e + g • x.unit), φ f ∈ P.deg (b + g)) (m : ℕ) (d)
    (h : ∀ U, d U = e + #U • m • x.unit) (z) (o : 𝒜.self.koszul (x.form · ^ m) d z = 0)
    (solve : (∀ U, φ (z U).1 ∈ P.deg (b + #U * m)) → kos (P.axis · ^ m) (fun U => φ (z U).1) = 0 →
      ∃ y : Finset _ → M, (∀ U, ∃ f ∈ 𝒜.deg (e + (#U * m : ℤ) • x.unit), φ f = y U) ∧ kos (P.axis · ^ m) y = fun U => φ (z U).1) :
    ∃ y, 𝒜.self.koszul (x.form · ^ m) d y = z := by
  have pow (n : ℕ) (f j) : φ (f * x.form j ^ n) = (P.axis j ^ n) (φ f) := by
    induction n <;> simp [pow_succ (x.form j), pow_succ' (P.axis j), ← mul_assoc, *]
  have this (z U) : φ (𝒜.self.koszul (x.form · ^ m) d z U).1 = kos (P.axis · ^ m) (fun U => φ (z U).1) U := by
    rw [Graded.Mod.koszul_apply, kos_apply, AddSubgroup.val_finsetSum, map_sum]
    refine sum_congr rfl fun j k => ?_
    rw [AddSubgroup.coe_zsmul, map_zsmul, ← pow]
    simp only [dite_eq_left (x.pow_mem j m (a := d U - d (U.erase j)) (by simp only [h, ← card_erase_add_one k]; module))]; rfl
  obtain ⟨y, p, q⟩ := solve (fun U => mem _ _ (Graded.cast (z U).2 (by rw [h]; module))) (funext fun U => by rw [← this, o]; exact map_zero _)
  choose f u v using p
  exact ⟨fun U => ⟨f U, Graded.cast (u U) (by rw [h]; module)⟩, funext fun U => Subtype.ext (inj ((this ..).trans (by rw [funext v, q])))⟩

namespace Tate
variable (Θ : Tate R r) (x : 𝒜.Axes r)

abbrev mid := Θ.gen.map (eval (x.tensor R) (fresh R 𝒜).ring)

theorem commute_eval (a : A) (f) : Commute (a ⊗ₜ 1) (eval (x.tensor R) (fresh R 𝒜).ring f) := by
  induction f using Heart.toric_induction with
  | const t => rw [eval_const]; exact .tmul (.one_right _) (.one_left _)
  | add _ _ p q => rw [map_add]; exact p.add_right q
  | mul f j p => rw [map_mul, Heart.toric_axis, eval_axis]; exact p.mul_right ((x.tensor R).central j _).symm

def scalar : A →+* pairs (Θ.mid x) := (((Matrix.scalar _).prod (Matrix.scalar _)).comp Algebra.TensorProduct.includeLeftRingHom).codRestrict _ fun a =>
  Matrix.ext fun _ _ => by simpa using (commute_eval x a _).eq

variable {x} (ρ : x.Room R)

def room : A ⊗[ℤ] R →+* A := (Algebra.TensorProduct.lift ρ.copy.toIntAlgHom ρ.const.toIntAlgHom fun _ _ => (ρ.commute ..).symm).toRingHom

@[simp] theorem room_tmul (a t) : room ρ (a ⊗ₜ t) = ρ.copy a * ρ.const t := rfl

theorem room_mem {f} (h : f ∈ (𝒜.tensor R).deg e) : room ρ f ∈ 𝒜.deg e :=
  Graded.tensor_induction (fun _ m t => Graded.mul_mem (ρ.copy_mem m) (ρ.const_mem t)) (fun _ _ _ _ p q => by rw [map_add]; exact add_mem p q) h

theorem diff_eq : diff Θ.bundle ρ 1 = (Θ.mid x).map (room ρ) :=
  congrArg (fun φ : _ →+* A => Θ.gen.map φ) (toric_ext (φ := eval x ρ.const) (ψ := (room ρ).comp (eval (x.tensor R) (fresh R 𝒜).ring)) (by simp) (by simp [ρ.copy_form]))

theorem val_mul_scalar (f : Endo (Θ.mid x)) (a i j) : Endo.val _ (f * (con _).mk' (Θ.scalar x a)) i j = Endo.val _ f i j * a ⊗ₜ 1 := by
  obtain ⟨p⟩ := f
  change (p.1.1 * (Θ.scalar x a).1.1 * Θ.mid x) i j = (p.1.1 * Θ.mid x) i j * _
  rw [Matrix.mul_assoc, (Θ.scalar x a).2, ← Matrix.mul_assoc]; exact Matrix.mul_diagonal ..

abbrev ends : Ends Θ.bundle ρ where
  graded := Endo.graded (𝒜.tensor R) (Θ.mid x)
  incl := (con _).mk'.comp (Θ.scalar x)
  incl_mem h := ⟨_, ⟨.diagonal (Graded.tmul_mem h 1), .diagonal (Graded.tmul_mem h 1)⟩, rfl⟩
  central {f} h := by
    have this (z : A ⊗[ℤ] R) : Commute (f ⊗ₜ 1) z := z.inductionOn (fun _ _ => .tmul (h _) (.one_left _)) fun _ _ => .add_right
    rintro ⟨p⟩
    exact Commute.map (x := Θ.scalar x f) (y := p) (Subtype.ext (Prod.ext (Matrix.scalar_commute _ this _) (Matrix.scalar_commute _ this _))) (con _).mk'
  val := (room ρ).toAddMonoidHom.mapMatrix.comp (Endo.val _)
  val_incl f := by
    rw [diff_eq]
    exact (congrArg (Matrix.map · (room ρ)) (Θ.scalar x f).2).trans (Matrix.map_mul.trans (congrArg _ (by simp [scalar])))
  val_mul := by
    rintro ⟨p⟩ ⟨q⟩ (u : Matrix (Θ.L.V 0) (Θ.L.V 0) A) (h : (p.1.1 * Θ.mid x).map (room ρ) = _)
    change (p.1.1 * q.1.1 * Θ.mid x).map (room ρ) = u * (q.1.1 * Θ.mid x).map (room ρ)
    rw [Matrix.mul_assoc, q.2, ← Matrix.mul_assoc, Matrix.map_mul, h, diff_eq, Matrix.map_mul]; exact Matrix.mul_assoc ..
  left := by rintro _ _ ⟨p, h, rfl⟩; exact ⟨p.1.1.map (room ρ), fun _ _ => room_mem ρ (h.1 ..), by rw [diff_eq]; exact Matrix.map_mul (L := p.1.1) (M := Θ.mid x) (f := room ρ)⟩
  right := by
    rintro _ _ ⟨p, h, rfl⟩
    exact ⟨p.1.2.map (room ρ), fun _ _ => room_mem ρ (h.2 ..), by rw [diff_eq]; exact (congrArg (Matrix.map · (room ρ)) p.2).trans Matrix.map_mul⟩

variable (x e) in
abbrev maps := (((along (x.tensor R) (fresh R 𝒜) e).dual Θ.L 0).hom_d Θ.T 0).ker

variable (x) in
def flip : Endo (Θ.mid x) →+ Θ.T.V 0 → Θ.L.V 0 → A ⊗[ℤ] R := (Matrix.transposeAddEquiv ..).toAddMonoidHom.comp (Endo.val _)

theorem mem_maps {z} : z ∈ (Θ.maps e x).deg (Θ.t + g) ↔ (∀ j i, z j i ∈ (𝒜.tensor R).deg (e + (g + 1 + Θ.t) • x.unit)) ∧
    (Θ.L.d 0).map (eval (x.tensor R) (fresh R 𝒜).ring) * (Matrix.of z).transpose = 0 ∧
      (Matrix.of z).transpose * (Θ.T.d 0).map (eval (x.tensor R) (fresh R 𝒜).ring) = 0 := by
  have this (a : ℤ) (h : a = g + 1 + Θ.t) := congrArg (along (x.tensor R) (fresh R 𝒜) e).deg h
  have p (j i) : ((along (x.tensor R) (fresh R 𝒜) e).dual Θ.L 0).mat (Θ.T.d 0) z j i =
    ((Matrix.of z).transpose * (Θ.T.d 0).map (eval (x.tensor R) (fresh R 𝒜).ring)) i j := by rw [Right.mat_apply, Finset.sum_apply]; rfl
  exact ⟨fun ⟨h, k⟩ => ⟨fun j i => (this _ (by dsimp only; omega)).le ((h j trivial).1 i trivial), Matrix.ext fun i j => (col_apply ..).symm.trans (congrFun (h j trivial).2 i),
    Matrix.ext fun i j => (p j i).symm.trans (congrFun₂ k j i)⟩, fun ⟨h, k, l⟩ => ⟨fun j _ => ⟨fun i _ => (this _ (by dsimp only; omega)).ge (h j i),
      funext fun i => (col_apply ..).trans (congrFun₂ k i j)⟩, funext₂ fun j i => (p j i).trans (congrFun₂ l i j)⟩⟩

theorem flip_mem {f} (h : f ∈ (Endo.graded (𝒜.tensor R) (Θ.mid x)).deg (e + g • x.unit)) : Θ.flip x f ∈ (Θ.maps e x).deg (Θ.t + g) := by
  obtain ⟨p, h, rfl⟩ := h
  refine Θ.mem_maps.2 ⟨fun j i => h.1.mul (fun i j => eval_mem _ (fresh R 𝒜).mem (Θ.first.right i j)) (by module) i j,
    show _ * (p.1.1 * Θ.mid x) = 0 from ?_, show p.1.1 * Θ.mid x * _ = 0 from ?_⟩
  · rw [p.2, ← Matrix.mul_assoc, ← Matrix.map_mul, Θ.first.zero]; simp
  · rw [Matrix.mul_assoc, ← Matrix.map_mul, Θ.second.zero]; simp

variable {Θ}

theorem exists_flip (gen : Θ.Generates) (t : Θ.bound ≤ Θ.t) (reg : x.IsRegular) (l : e + (g - (r + 3)) • x.unit ∈ x.cone) {z}
    (h : z ∈ (Θ.maps e x).deg (Θ.t + g)) : ∃ f ∈ (Endo.graded (𝒜.tensor R) (Θ.mid x)).deg (e + g • x.unit), Θ.flip x f = z := by
  replace reg := reg_along (e := e) (b := g - (r + 2)) (fresh R 𝒜) (isRegular_tensor reg) (Set.mem_of_eq_of_mem (by module) l)
  have k := Θ.mem_maps.1 h
  choose u mu eu using fun i => Θ.exact_rows (g := g) reg (by omega) (by omega) (z · i) (k.1 · i) (funext fun j => (Right.mat_apply ..).trans (congrFun₂ k.2.2 i j))
  choose v mv ev using fun j => gen.columns (g := g) reg (by omega) t (x := z j) ((congrArg (Right.deg _) (by omega)).le (h.1 j trivial))
  have : Matrix.of u * Θ.mid x = (Matrix.of z).transpose := Matrix.ext fun i j => (Right.mat_apply ..).symm.trans (congrFun (eu i) j)
  exact ⟨_, ⟨⟨(.of u, (Matrix.of v).transpose), this.trans (Matrix.ext fun i j => (congrFun (ev j) i).symm.trans (col_apply ..))⟩,
    ⟨mu, fun i j => by simpa using mv j i trivial⟩, rfl⟩, congrArg Matrix.transpose this⟩

theorem flip_mul (f j) : Θ.flip x (f * (Θ.ends ρ).axes.form j) = (Θ.maps e x).axis j (Θ.flip x f) :=
  funext₂ fun l i => (Θ.val_mul_scalar _ _ i l).trans (congrArg _ (eval_axis (x.tensor R) (fresh R 𝒜).ring j).symm)

theorem IsHereditary.ends {k n : ℕ} (h : Θ.IsHereditary k (n + (r + 1) * (r + 1) + 1)) (gen : Θ.Generates) (reg : x.IsRegular) :
    (Θ.ends ρ).IsHereditary (k + (r + 1) * (r + 1) + r + 3) n := by
  have high := h.high
  have : 0 ≤ ((r + 1) * (r + 1) : ℤ) := by positivity
  push_cast at high
  have up {e} {a b : ℤ} (h : e + a • x.unit ∈ x.cone) (l : a ≤ b) : e + b • x.unit ∈ x.cone :=
    Set.mem_of_eq_of_mem (by module) (add_mem h (x.zsmul_mem_cone (sub_nonneg.2 l)))
  suffices ∀ (H : Ends Θ.bundle ρ) (φ : H.B →+ _), Function.Injective φ → (∀ e f j, φ (f * H.axes.form j) = (Θ.maps e x).axis j (φ f)) →
      (∀ e (g : ℤ), ∀ f ∈ H.graded.deg (e + g • x.unit), φ f ∈ (Θ.maps e x).deg (Θ.t + g)) →
      (∀ {e} {g : ℤ} {z}, e + (g - (r + 3)) • x.unit ∈ x.cone → z ∈ (Θ.maps e x).deg (Θ.t + g) → ∃ f ∈ H.graded.deg (e + g • x.unit), φ f = z) → H.IsHereditary _ n from
    this (Θ.ends ρ) (Θ.flip x) (Matrix.transpose_injective.comp (Endo.injective _)) (fun _ => flip_mul ρ) (fun _ _ _ => Θ.flip_mem) fun l => exists_flip gen (by omega) reg l
  intro H φ inj comm mem lift
  have key (e) := koszul_transfer H.axes φ inj (comm e) (mem e)
  refine ⟨fun e l z o => ?_, fun m e l l' z o low => ?_⟩
  · replace l : e + (-(k + (r + 1) * (r + 1) + r + 3) : ℤ) • x.unit ∈ x.cone := Set.mem_of_eq_of_mem (by module) (Set.mem_ofPred.1 l)
    have := key e 1 (H.axes.from e) (by simp) z
    simp only [pow_one (H.axes.form _)] at this
    exact this o fun p q => ((fine_tensor (a' := Θ.t) Θ.1 h.one reg l (by omega)).cycles _ le_rfl _ p q).imp fun _ =>
      .imp_left fun p U => lift (up l (by omega)) (p U)
  obtain rfl | pos := m.eq_zero_or_pos
  · exact koszul_zero (e := e) H.axes _ (by simp) z o
  replace l' : e + (m - (k + (r + 1) * (r + 1) + r + 3) : ℤ) • x.unit ∈ x.cone := Set.mem_of_eq_of_mem (by module) l'
  refine key e m _ (fun _ => rfl) z o fun p q => (Fine.exists_high (fine_tensor (a' := Θ.t) (b := n) Θ.1 h.two reg (by simpa using l) (by push_cast; omega))
    (fine_tensor Θ.1 h.one reg l' (by omega)) pos p (fun U l => by rw [low U l]; exact map_zero _) q).imp fun y ⟨p, w, q⟩ => ⟨fun U => ?_, q⟩
  obtain rfl | n := U.eq_empty_or_nonempty
  · exact ⟨0, zero_mem _, (map_zero _).trans w.symm⟩
  have : (1 : ℤ) ≤ #U := mod_cast n.card_pos
  exact lift (up l' (by nlinarith)) (p U)

end Tate
end Arakelov.Theta.Core
