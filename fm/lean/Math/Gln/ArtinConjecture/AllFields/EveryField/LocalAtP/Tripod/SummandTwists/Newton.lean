import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.ParallelSolutions.JetLifting
import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.ParallelSolutions.Smoothness.SelmerAnnihilator
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Smoothness.Flat
noncomputable section
namespace ArtinAllFields.EF.LocalAtP.TripodSolutions.SummandTwists
open ArtinSoluble ArtinSoluble.CA IsLocalRing Function PowerSeries
variable {O Λ U V B σ ι M : Type} [CommRing O] [CommRing Λ] [CommRing U] [CommRing V] [CommRing B] [Algebra O Λ] [Algebra O U] [Algebra O V]
  [AddCommGroup M] [Module Λ M] {E : Scal O} {R : ArtinLocalAlgebra E.κ} {m : ℕ}

structure IsDer (z : U →ₐ[O] Λ) (d : U → M) : Prop where
  add : ∀ a b, d (a + b) = d a + d b
  const : ∀ c, d (algebraMap O U c) = 0
  mul : ∀ a b, d (a * b) = z a • d b + z b • d a
  fin : ∃ N : Submodule Λ M, N.FG ∧ ∀ a, d a ∈ N

theorem IsDer.zero [IsCNL O] [IsCNL Λ] [Fintype σ] {z : Ser O σ →ₐ[O] Λ} [IsLocalHom z] {d : _ → M} (h : IsDer z d) (x : ∀ i, d (Ser.X O i) = 0) (a) : d a = 0 := by
  obtain ⟨N, fg, m⟩ := h.fin
  refine Submodule.span_eq_bot.1 (Submodule.eq_bot_of_le_smul_of_le_jacobson_bot (maximalIdeal Λ) (.span Λ (.range d))
    (fg.of_le (Submodule.span_le.2 (Set.range_subset_iff.2 m))) (Submodule.span_le.2 (Set.range_subset_iff.2 fun a => ?_)) (maximalIdeal_le_jacobson _)) _ ⟨a, rfl⟩
  obtain ⟨c, e⟩ := Ideal.mem_span_range_iff_exists_fun.1 (Ser.sub_const_mem a)
  rw [← eq_sub_iff_add_eq.1 e, h.add, h.const, add_zero, show d _ = ∑ i, d _ from map_sum (AddMonoidHom.mk' d h.add) (fun i => c i * Ser.X O i) _]
  refine Submodule.sum_mem _ fun i _ => ?_
  rw [h.mul, x, smul_zero, zero_add]
  exact Submodule.smul_mem_smul (fun u => Ser.X_mem i (IsUnit.of_map z _ u)) (Submodule.subset_span ⟨_, rfl⟩)

theorem exists_grad [IsCNL O] [Fintype σ] (z : Ser O σ →ₐ[O] E.Λ) [IsLocalHom z] : ∃ g : Ser O σ → σ → E.Λ,
    ∀ {M : Type} [AddCommGroup M] [Module E.Λ M] (d : _ → M), IsDer z d → ∀ a, d a = ∑ i, g a i • d (Ser.X O i) := by
  classical
  choose D t x using fun i : σ => Ser.exists_tan z fun k => if i = k then 1 else 0
  refine ⟨fun a i => D i a, fun d h a => sub_eq_zero.1 (IsDer.zero (z := z) (d := fun a => d a - ∑ i, D i a • d (Ser.X O i))
    ⟨fun a b => ?_, by simp [h.const, SerAux.tan_const (t _)], fun a b => ?_,
      h.fin.imp fun N k => ⟨k.1, fun a => N.sub_mem (k.2 a) (N.sum_mem fun i _ => N.smul_mem _ (k.2 _))⟩⟩ (by simp [x]) a)⟩
  · simp only [h.add, map_add, add_smul, Finset.sum_add_distrib]; abel
  · simp only [h.mul, (t _).1, add_smul, mul_smul, Finset.sum_add_distrib, smul_sub, Finset.smul_sum]; abel

theorem exists_den [IsDomain Λ] [Fintype σ] (g : ι → σ → Λ) : ∃ a ≠ (0 : Λ), ∀ {M : Type} [AddCommGroup M] [Module Λ M] (ε : M) (u : σ → M) (w : ι → Λ),
    (∀ e, ∑ i, g e i • u i = w e • ε) → ∃ v : σ → Λ, ∀ e, (∑ i, g e i * v i) • ε = (a * w e) • ε := by
  classical
  let W := Submodule.span Λ (.range g)
  obtain ⟨a, ne, τ, _, f, q, h⟩ := Sha.exists_free Λ (_ ⧸ W)
  obtain ⟨q, rfl⟩ := W.mkQ_surjective.comp_left q
  obtain ⟨π, m, k⟩ : ∃ π : Module.End Λ (σ → Λ), (∀ x, π x ∈ W) ∧ ∀ x ∈ W, π x = a • x :=
    ⟨a • .id - ∑ j, (f j ∘ₗ W.mkQ).smulRight (q j), fun x => W.ker_mkQ.le (LinearMap.mem_ker.2 (by simp [-Submodule.mkQ_apply, h])),
      fun x m => by simp [(Submodule.Quotient.mk_eq_zero W).2 m]⟩
  refine ⟨a, ne, fun ε u w s => ?_⟩
  let l := Fintype.linearCombination Λ u
  have le : W ≤ (Λ ∙ ε).comap l := Submodule.span_le.2 (Set.range_subset_iff.2 fun e => Submodule.mem_span_singleton.2 ⟨_, (s e).symm⟩)
  choose v hv using fun x => Submodule.mem_span_singleton.1 (le (m x))
  refine ⟨fun i => v fun j => if i = j then 1 else 0, fun e => ?_⟩
  simp only [Finset.sum_smul, mul_smul, hv, ← s]
  exact ((l ∘ₗ π).pi_apply_eq_sum_univ (g e)).symm.trans ((congrArg l (k _ (Submodule.subset_span ⟨e, rfl⟩))).trans (l.map_smul _ _))

theorem exists_seq {G : ℕ → (ℕ → ι) → Prop} (dep : ∀ m c c', (∀ k < m, c' k = c k) → G m c → G m c') {c} (z : G 0 c)
    (s : ∀ m c, G m c → ∃ v, G (m + 1) (update c m v)) : ∃ c, ∀ m, G m c := by
  have : Nonempty ι := ⟨c 0⟩
  choose! v s using s
  let f (m : ℕ) : ℕ → ι := m.rec c fun m c => update c m (v m c)
  refine ⟨fun k => f (k + 1) k, fun m => dep m (f m) _ (fun k l => ?_) (m.rec z fun m => s m _)⟩
  induction l with
  | refl => rfl
  | step l ih => exact ih.trans (update_of_ne (Nat.ne_of_lt l) _ _).symm

theorem expand [Algebra Λ B] (h : Λ⟦X⟧ →ₐ[Λ] B) (z : h X ^ m = 0) (F) : h F = ∑ i ∈ .range m, coeff i F • h X ^ i := by
  obtain ⟨G, e⟩ : X ^ m ∣ F - ∑ i ∈ .range m, coeff i F • X ^ i := X_pow_dvd_iff.2 fun i l => by simp [coeff_X_pow, l]
  simpa [z, sub_eq_zero] using congrArg h e

theorem hom_C [Algebra Λ B] (h : Λ⟦X⟧ →ₐ[Λ] B) (a) : h (C a) = algebraMap _ _ a := h.commutes a

theorem exists_ev [Algebra Λ B] (I : Ideal B) [IsAdicComplete I B] {t} (m : t ∈ I) : ∃ h : Λ⟦X⟧ →ₐ[Λ] B, h X = t :=
  (CA.exists_eval (R := Λ) I (fun _ : Unit => t) fun _ => m).imp fun _ h => h ()

variable (E m) in
theorem exists_artinLocalAlgebra_truncation : ∃ (R : ArtinLocalAlgebra E.κ) (h : E.Λ⟦X⟧ →ₐ[E.Λ] R), h X ^ (m + 1) = 0 ∧ (∀ c : E.Λ, c • h X ^ m = 0 → c = 0) ∧ Lat.Bdd h constantCoeff := by
  obtain ⟨R, j, y, z, i⟩ := Form.exists_var (Form.base E.κ) m
  have := EF.Smo.complete_of_nil (J := .span {y}) (k := m + 1) (by simp [Ideal.span_singleton_pow, z])
  obtain ⟨h, rfl⟩ := exists_ev (Λ := E.Λ) _ (Ideal.mem_span_singleton_self y)
  refine ⟨R, h, z, fun c e => (FaithfulSMul.algebraMap_eq_zero_iff _ E.κ).1 (i _ ?_), fun F => ?_,
    _, Submodule.fg_span ((Finset.range (m + 1)).finite_toSet.image (h X ^ ·)), fun F => ?_⟩
  · rw [← e, Algebra.smul_def, mul_comm]; exact congrArg (· * _) (j.commutes _)
  · conv_lhs => rw [F.eq_X_mul_shift_add_const]
    simp only [map_add, map_mul, (IsNilpotent.map ⟨_, z⟩ R.r).eq_zero, zero_mul, zero_add, hom_C, Lat.r_const]
  · rw [expand h z F]; exact Submodule.sum_mem _ fun i m => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, m, rfl⟩)

def Sat (Φ : U → V → Prop) (f : U → B) (h : V → B) : Prop := ∀ r F, Φ r F → f r = h F

section
variable (z : U →ₐ[O] E.Λ) (Φ : U → E.Λ⟦X⟧ → Prop)
def Lifts : Prop := ∀ (R R' : ArtinLocalAlgebra E.κ) (f : R →ₐ[E.κ] R') (h : E.Λ⟦X⟧ →ₐ[E.Λ] R), Surjective f → (∀ a b, f a = 0 → f b = 0 → a * b = 0) → IsNilpotent (h X) →
  ∀ x : Tay E U R', x.pt = z → Sat Φ x.f (f ∘ h) → ∃ y : Tay E U R, y.map f = x ∧ Sat Φ y.f h
def HasNewtonSolution : Prop := Sat Φ z constantCoeff → Lifts z Φ → ∃ a ≠ 0, ∃ φ : U →ₐ[O] E.Λ⟦X⟧, (∀ r, constantCoeff (φ r) = z r) ∧ Sat Φ φ (rescale a)

variable {z Φ} in
theorem Lifts.error (l : Lifts z Φ) (φ : U →ₐ[O] E.Λ⟦X⟧) (c : ∀ r, constantCoeff (φ r) = z r) {b} (g : ∀ r F, Φ r F → X ^ (m + 1) ∣ φ r - rescale b F) :
    ∃ (R : ArtinLocalAlgebra E.κ) (ε : R) (d : U → R), (∀ c : E.Λ, c • ε = 0 → c = 0) ∧ IsDer z d ∧ ∀ r F, Φ r F → d r = coeff (m + 1) (φ r - rescale b F) • ε := by
  obtain ⟨R, h, nil, inj, res, N, fg, mem⟩ := exists_artinLocalAlgebra_truncation E (m + 1)
  obtain ⟨R', f, o, ker⟩ := Form.exists_quot R (.span {h X ^ (m + 1)}) (mt Ideal.span_singleton_eq_top.1 (IsNilpotent.pow_succ m ⟨_, nil⟩).not_isUnit)
  simp only [Ideal.mem_span_singleton] at ker
  have soc (F) : h F * h X ^ (m + 1) = algebraMap _ _ (constantCoeff F) * h X ^ (m + 1) := by
    conv_lhs => rw [F.eq_shift_mul_X_add_const, map_add, map_mul, add_mul, mul_assoc, ← pow_succ', nil, mul_zero, zero_add, hom_C]
  obtain ⟨ρ, hρ⟩ : ∃ ρ : E.Λ⟦X⟧ →ₐ[E.Λ] E.Λ⟦X⟧, ∀ F, ρ F = rescale b F := ⟨rescaleAlgHom b, RingHom.congr_fun (coe_rescaleAlgHom b)⟩
  let x : Tay E U R := ⟨(h.restrictScalars O).comp φ, z, fun r => (res _).trans (congrArg _ (c r)), N, fg, fun _ => mem _⟩
  obtain ⟨y, e, s⟩ := l R R' f (h.comp ρ) o (by simp only [ker]; rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩; linear_combination h X ^ m * a * b * nil)
    ⟨m + 1 + 1, by simp [hρ, mul_pow, nil]⟩ (x.map f) rfl fun r F k =>
      show f (h (φ r)) = f (h (ρ F)) by rw [← sub_eq_zero, ← map_sub, ker, ← map_sub, ← map_pow, hρ]; exact map_dvd h (g r F k)
  have dv (r) : h X ^ (m + 1) ∣ h (φ r) - y.f r := by rw [← ker, map_sub, sub_eq_zero]; exact congrArg (·.f r) e.symm
  obtain ⟨N', fg', mem'⟩ := y.fin
  refine ⟨R, _, fun r => h (φ r) - y.f r, inj, ⟨fun _ _ => by simp only [map_add]; ring, fun c => sub_eq_zero.2 ((x.f.commutes c).trans (y.f.commutes c).symm),
    fun r s => ?_, _, fg.sup fg', fun _ => Submodule.sub_mem_sup (mem _) (mem' _)⟩, fun r F k => ?_⟩
  · obtain ⟨u, hu⟩ := dv r
    obtain ⟨v, hv⟩ := dv s
    simp only [map_mul, Algebra.smul_def, ← c]
    rw [← sub_sub_cancel (h (φ r)) (y.f r), ← sub_sub_cancel (h (φ s)) (y.f s), hu, hv]
    linear_combination v * soc (φ r) + u * soc (φ s) - h X ^ m * u * v * nil
  · obtain ⟨G, e⟩ := g r F k
    dsimp only
    rw [s r F k, h.comp_apply, hρ, ← map_sub, e, map_mul, map_pow, mul_comm, soc, Algebra.smul_def]
    simp [coeff_X_pow_mul']
end

theorem newton_powerSeries [IsCNL O] [Fintype σ] (z : Ser O σ →ₐ[O] E.Λ) [IsLocalHom z] (Φ) : HasNewtonSolution z Φ := fun s0 l => by
  have : IsCNL E.Λ⟦X⟧ := { isAdicComplete := isAdicComplete_mvPowerSeries Unit }
  have : IsLocalHom (algebraMap O E.Λ⟦X⟧) := ⟨fun a u => IsUnit.of_map (algebraMap O E.Λ) a (by simpa [PowerSeries.algebraMap_apply] using u.map constantCoeff)⟩
  obtain ⟨g, grad⟩ := exists_grad z
  obtain ⟨a, ne, den⟩ := exists_den fun e : {e : _ × _ // Φ e.1 e.2} => g e.1.1
  have mx (c : ℕ → σ → E.Λ) (i) : C (z (Ser.X O i)) + X * C a * mk (c · i) ∈ maximalIdeal _ := fun u => Ser.X_mem (O := O) i (by simpa using IsUnit.map constantCoeff u)
  choose φ hφ using fun c => AnalyticLocalRing.ex (O := O) _ (mx c)
  have dv (c) (f : Ser O σ →ₐ[O] E.Λ⟦X⟧) {b} : (∀ i, b ∣ φ c (Ser.X O i) - f (Ser.X O i)) → ∀ r, b ∣ φ c r - f r := by
    have := (Ser.isLocalHom_iff (φ c)).2 fun i => hφ c i ▸ mx c i
    simpa only [Ideal.mem_span_singleton] using Ser.sub_mem (φ c) f (I := .span {b})
  have near (c r) : ∃ G, φ c r = X * C a * G + C (z r) :=
    (dv c ((IsScalarTower.toAlgHom O E.Λ _).comp z) (b := X * C a) (fun i => ⟨_, sub_eq_of_eq_add' (hφ c i)⟩) r).imp fun _ => eq_add_of_sub_eq
  choose ψ near using near
  have con (c r) : constantCoeff (φ c r) = z r := by simp [near]
  have cong {m c c'} (h : ∀ k < m, c' k = c k) : ∀ r, X ^ (m + 1) ∣ φ c' r - φ c r := dv _ _ fun i => by
    rw [hφ, hφ, add_sub_add_left_eq_sub, ← mul_sub, pow_succ']
    exact mul_dvd_mul (dvd_mul_right _ _) (X_pow_dvd_iff.2 fun k l => by simp [h k l])
  have top (c m i) : coeff (m + 1) (φ c (Ser.X O i)) = a * c m i := by simp [hφ, mul_assoc]
  let G (m c) := ∀ r F, Φ r F → X ^ (m + 1) ∣ φ c r - rescale (a * a) F
  have dep (m c c') (h : ∀ k < m, c' k = c k) (g : G m c) : G m c' := fun r F k => by simpa using (cong h r).add (g r F k)
  suffices ∀ m c, c m = 0 → G m c → ∃ v, G (m + 1) (update c m v) by
    obtain ⟨c, h⟩ := exists_seq dep (c := 0) (fun r F k => X_pow_dvd_iff.2 fun i l => by
        rw [Nat.lt_one_iff.1 l, map_sub, coeff_rescale]; simp [con, s0 r F k])
      fun m c h => by simpa using this m (update c m 0) (by simp) (dep m c _ (fun k l => update_of_ne l.ne _ _) h)
    exact ⟨_, mul_ne_zero ne ne, φ c, con c, fun r F k => sub_eq_zero.1 (ext fun i => X_pow_dvd_iff.1 (h i r F k) i i.lt_succ_self)⟩
  intro m c c0 h
  have sq (r) : a * a ∣ coeff (m + 1) (φ c r) := by
    rw [← Ideal.Quotient.eq_zero_iff_dvd]
    refine (grad (fun r => Ideal.Quotient.mk (.span {a * a}) (coeff (m + 1) (φ c r))) ⟨by simp, by simp [PowerSeries.algebraMap_apply], fun r s => ?_,
      ⊤, Module.Finite.fg_top, fun _ => trivial⟩ r).trans (by simp [top, c0])
    rw [show φ c (r * s) = C (z r) * φ c s + C (z s) * φ c r - C (z r * z s) + C (a * a) * (X * X * ψ c r * ψ c s) by simp only [map_mul]; rw [near c r, near c s]; ring]
    simp only [map_add, map_sub, coeff_C_mul, coeff_succ_C, sub_zero, map_zero, (Ideal.Quotient.eq_zero_iff_dvd _ _).2 (dvd_mul_right (a * a) _), add_zero]; rfl
  choose w hw using fun r F => show a * a ∣ coeff (m + 1) (φ c r - rescale (a * a) F) by
    rw [map_sub, coeff_rescale]; exact (sq r).sub ((dvd_pow_self _ m.succ_ne_zero).mul_right _)
  obtain ⟨R, ε, d, inj, der, err⟩ := l.error (φ c) (con c) h
  obtain ⟨v, hv⟩ := den ((a * a) • ε) (fun i => d (Ser.X O i)) (fun e => w e.1.1 e.1.2) fun e => by rw [← grad d der, err _ _ e.2, hw, smul_smul, mul_comm]
  have ag (k) (l : k < m) : update c m (-v) k = c k := update_of_ne l.ne _ _
  refine ⟨-v, fun r F k => X_pow_dvd_iff.2 (Nat.forall_lt_succ_right.2 ⟨X_pow_dvd_iff.1 (dep m c _ ag h r F k), ?_⟩)⟩
  have e : ∑ i, g r i * v i = a * w r F := mul_right_cancel₀ (mul_ne_zero ne ne) (sub_eq_zero.1 (inj _ (by
    rw [sub_smul, sub_eq_zero]; simpa only [smul_smul] using hv ⟨(r, F), k⟩)))
  have := grad (fun r => coeff (m + 1) (φ (update c m (-v)) r - φ c r)) ⟨fun _ _ => by simp only [map_add, map_sub]; ring, by simp, fun r s => by
    obtain ⟨x, hx⟩ := cong ag r
    obtain ⟨y, hy⟩ := cong ag s
    rw [hx, hy, show φ (update c m (-v)) (r * s) - φ c (r * s) = X ^ (m + 1) * (φ (update c m (-v)) r * y + φ c s * x) by
      rw [map_mul, map_mul]; linear_combination φ (update c m (-v)) r * hy + φ c s * hx]
    simp [coeff_X_pow_mul', con], ⊤, Module.Finite.fg_top, fun _ => trivial⟩ r
  rw [← sub_add_sub_cancel _ (φ c r), map_add, this, hw, mul_assoc, ← e]
  simp [top, c0, Finset.mul_sum, mul_left_comm]

theorem newton_comp_iff_of_surjective (π : U →ₐ[O] V) (o : Surjective π) {z : V →ₐ[O] E.Λ} {Φ Ψ} (k : ∀ r, π r = 0 → Φ r 0) (e : ∀ q F, Ψ q F ↔ ∃ r, π r = q ∧ Φ r F) :
    HasNewtonSolution (z.comp π) Φ ↔ HasNewtonSolution z Ψ := by
  have s {B : Type} [CommRing B] [Algebra O B] (f : V →ₐ[O] B) {h} : Sat Φ (f.comp π) h ↔ Sat Ψ f h :=
    ⟨fun s q F m => by obtain ⟨r, rfl, m'⟩ := (e q F).1 m; exact s r F m', fun s r F m => s _ F ((e _ F).2 ⟨r, rfl, m⟩)⟩
  have d {B : Type} [CommRing B] [Algebra O B] {f : U →ₐ[O] B} {h} (s : Sat Φ f h) (z : h 0 = 0) : ∃ g : V →ₐ[O] B, g.comp π = f :=
    ⟨_, AlgHom.liftOfSurjective_comp π o f fun r m => (s r 0 (k r m)).trans z⟩
  have j {R} (x : Tay E U R) {h} (s : Sat Φ x.f h) (h0 : h 0 = 0) (pt : x.pt = z.comp π) : ∃ y : Tay E V R, y.pt = z ∧ y.comp π = x := by
    obtain ⟨f, _, res, N, fg, m⟩ := x
    subst pt
    obtain ⟨g, rfl⟩ := d (f := f) s h0
    exact ⟨⟨g, z, o.forall.2 res, N, fg, o.forall.2 m⟩, rfl, rfl⟩
  refine imp_congr (s z) (imp_congr (forall₄_congr fun R R' f h => forall₃_congr fun _ _ _ => ⟨fun l x pt m => ?_, fun l x pt m => ?_⟩)
    (exists_congr fun a => and_congr_right' ⟨fun ⟨φ, c, m⟩ => ?_, fun ⟨φ, c, m⟩ => ⟨φ.comp π, fun _ => c _, (s φ).2 m⟩⟩))
  · subst pt
    obtain ⟨y, e, m⟩ := l (x.comp π) rfl ((s _).2 m)
    obtain ⟨y, pt, rfl⟩ := j y m (map_zero h) (congrArg Tay.pt e)
    exact ⟨y, Tay.ext (AlgHom.ext (o.forall.2 fun r => congrArg (·.f r) e)) pt, (s _).1 m⟩
  · obtain ⟨x, pt', rfl⟩ := j x m (by simp) pt
    obtain ⟨y, rfl, m'⟩ := l x pt' ((s _).1 m)
    exact ⟨y.comp π, rfl, (s _).2 m'⟩
  · obtain ⟨φ, rfl⟩ := d m (map_zero _)
    exact ⟨φ, o.forall.2 c, (s φ).1 m⟩

open Ideal.Quotient in
theorem hasNewtonSolution_of_isCNL [IsCNL O] (I : Ideal (Ser O σ)) (_ : IsCNL (_ ⧸ I)) (z : Ser O σ →ₐ[O] E.Λ) [IsLocalHom z] {Φ} (k : ∀ r ∈ I, Φ r 0) : HasNewtonSolution z Φ := fun s => by
  let y := liftₐ I z fun r m => s r 0 (k r m)
  obtain ⟨n, π, o⟩ : ∃ (n : ℕ) (π : Ser O (Fin n) →ₐ[O] Ser O σ ⧸ I), Surjective π := by
    have := IsLocalHom.of_surjective _ (mk_surjective (I := I))
    obtain ⟨n, π, o, c⟩ := EF.Smo.exists_pres (algebraMap O (_ ⧸ I)) (mk_surjective.forall.2 fun r =>
      ⟨Ser.const O r, map_nonunit (Ideal.Quotient.mk I) _ (Ser.sub_const_mem_max r)⟩)
    obtain ⟨e, -⟩ := Ser.exists_equiv (O := O) (σ := Fin n)
    exact ⟨n, .comp ⟨π, c⟩ e.toAlgHom, o.comp e.surjective⟩
  have : ∀ q, IsUnit (y q) → IsUnit q := mk_surjective.forall.2 fun r u => (IsUnit.of_map z r u).map _
  have : IsLocalHom (y.comp π) := ⟨fun r u => (IsLocalHom.of_surjective π.toRingHom o).1 r (this _ u)⟩
  exact (newton_comp_iff_of_surjective (mkₐ O I) mk_surjective (z := y) (fun r m => k r (eq_zero_iff_mem.1 m)) fun _ _ => .rfl).2
    ((newton_comp_iff_of_surjective π o (Φ := fun q F => ∃ r, mkₐ O I r = π q ∧ Φ r F) (fun q e => ⟨0, e.symm, k 0 I.zero_mem⟩)
      fun q F => ⟨fun h => (o q).imp fun _ e => ⟨e, e ▸ h⟩, fun ⟨_, e, h⟩ => e ▸ h⟩).1 (newton_powerSeries _ _)) s

def IsEquationalCondition (P : ∀ (B : Type) [CommRing B], (U →+* B) → (V →+* B) → Prop) : Prop := ∃ Φ, ∀ (B : Type) [CommRing B] (f h), P B f h ↔ Sat Φ f h

namespace IsEquationalCondition
variable {P Q : ∀ (B : Type) [CommRing B], (U →+* B) → (V →+* B) → Prop}
theorem eq (r : U) (F : V) : IsEquationalCondition fun _ _ f h => f r = h F := ⟨fun a b => a = r ∧ b = F, by simp [Sat]⟩
theorem congr (c : IsEquationalCondition P) (e : ∀ (B : Type) [CommRing B] (f h), Q B f h ↔ P B f h) : IsEquationalCondition Q := c.imp fun _ k B _ f h => (e B f h).trans (k B f h)
theorem all {ι : Sort*} {P : ι → ∀ (B : Type) [CommRing B], (U →+* B) → (V →+* B) → Prop} (c : ∀ i, IsEquationalCondition (P i)) : IsEquationalCondition fun B _ f h => ∀ i, P i B f h := by
  choose Φ e using c
  exact ⟨fun r F => ∃ i, Φ i r F, fun B _ f h => ⟨fun k r F ⟨i, m⟩ => (e i B f h).1 (k i) r F m, fun k i => (e i B f h).2 fun r F m => k r F ⟨i, m⟩⟩⟩
theorem and : IsEquationalCondition P → IsEquationalCondition Q → IsEquationalCondition fun B _ f h => P B f h ∧ Q B f h :=
  fun ⟨Φ, a⟩ ⟨Ψ, b⟩ => ⟨fun r F => Φ r F ∨ Ψ r F, fun B _ f h => by simp only [a, b, Sat, or_imp, forall_and]⟩

theorem newton [IsCNL O] {P} (c : IsEquationalCondition (U := Ser O σ) (V := E.Λ⟦X⟧) P) {I : Ideal (Ser O σ)} (cnl : IsCNL (_ ⧸ I)) (z : Ser O σ →ₐ[O] E.Λ) [IsLocalHom z]
    (le : I ≤ RingHom.ker z) (s : P _ z.toRingHom constantCoeff)
    (l : ∀ (R R' : ArtinLocalAlgebra E.κ) (f : R →ₐ[E.κ] R') (h : E.Λ⟦X⟧ →ₐ[E.Λ] R), Surjective f → (∀ a b, f a = 0 → f b = 0 → a * b = 0) → IsNilpotent (h X) →
      ∀ x : Tay E _ R', x.pt = z → I ≤ x.ker → P _ x.f.toRingHom (f.toRingHom.comp h.toRingHom) → ∃ y : Tay E _ R, y.map f = x ∧ I ≤ y.ker ∧ P _ y.f.toRingHom h.toRingHom) :
    ∃ a ≠ 0, ∀ t ∈ maximalIdeal E.Λ, ∃ (y : Ser O σ →ₐ[O] E.Λ) (h : E.Λ⟦X⟧ →ₐ[E.Λ] E.Λ),
      h X = a * t ∧ (∀ r, t ∣ y r - z r) ∧ I ≤ RingHom.ker y ∧ P _ y.toRingHom h.toRingHom := by
  obtain ⟨Φ, k, e⟩ : ∃ Φ : _ → E.Λ⟦X⟧ → Prop, (∀ r ∈ I, Φ r 0) ∧ ∀ {B : Type} [CommRing B] (f : _ →+* B) (h), (∀ r ∈ I, f r = 0) ∧ P B f h ↔ Sat Φ f h :=
    let ⟨Φ, e⟩ := c; ⟨fun r F => F = 0 ∧ r ∈ I ∨ Φ r F, fun r m => .inl ⟨rfl, m⟩, fun f h => by simp [e, Sat, or_imp, forall_and]⟩
  obtain ⟨a, ne, φ, c, s⟩ := hasNewtonSolution_of_isCNL I cnl z k ((e z.toRingHom _).1 ⟨le, s⟩) fun R R' f h o sq nil x pt m =>
    have m := (e x.f.toRingHom (f.toRingHom.comp h.toRingHom)).2 m
    (l R R' f h o sq nil x pt m.1 m.2).imp fun y => And.imp_right (e y.f.toRingHom h.toRingHom).1
  refine ⟨a, ne, fun t m => ?_⟩
  obtain ⟨h, rfl⟩ := exists_ev (Λ := E.Λ) _ m
  obtain ⟨ρ, hρ⟩ : ∃ ρ : E.Λ⟦X⟧ →ₐ[E.Λ] E.Λ⟦X⟧, ∀ F, ρ F = rescale a F := ⟨rescaleAlgHom a, RingHom.congr_fun (coe_rescaleAlgHom a)⟩
  exact ⟨(h.restrictScalars O).comp φ, h.comp ρ, by simp [hρ, hom_C], fun r => by simpa [hom_C] using map_dvd h (show X ∣ φ r - C (z r) by simp [X_dvd_iff, c]),
    (e _ _).2 fun r F m => congrArg h ((s r F m).trans (hρ F).symm)⟩
end IsEquationalCondition
end ArtinAllFields.EF.LocalAtP.TripodSolutions.SummandTwists
