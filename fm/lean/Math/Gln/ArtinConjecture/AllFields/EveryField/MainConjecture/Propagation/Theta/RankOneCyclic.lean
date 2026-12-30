import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Propagation.KatzZero
noncomputable section
set_option linter.unusedSectionVars false
open scoped Classical
namespace ArtinAllFields.EF.MC.MainConjecturePropagation.ThetaPropagation.RankOneTheta
open CategoryTheory Sh _root_.ArtinAllFields.Cx Ch Function
open KatzOperator (H₀)
variable {p : ℕ} [hp : Fact p.Prime] {R C M V : Type} [CommRing R] [CommRing C] [AddCommGroup M] [Module R M] [DifferentialGrading M] {z : R →+* C}

structure Big (P : Submodule R M) : Prop where
  d : ∀ x, d x ∈ P
  deg : ∀ i ≠ 0, ∀ x ∈ DifferentialGrading.X i, x ∈ P

theorem Big.htpy {N : Type} [AddCommGroup N] [Module C N] {μ : M →ₛₗ[z] N} (b : Big (LinearMap.ker μ)) (h : IsDifferentialGraded R M) {f g : M → M} (t : Ch.Htpy R 0 f g) (x) : μ (f x) = μ (g x) := by
  obtain ⟨k, deg, e⟩ := t
  rw [← sub_eq_zero, ← map_sub, e, map_add, LinearMap.mem_ker.1 (b.d _), zero_add]
  revert x
  refine h.induct (fun i x m => ?_) fun x y a b => by simp [a, b]
  obtain rfl | ne := eq_or_ne i 0
  · simp [AddSubgroup.mem_bot.1 ((h.neg _ (by simp)).le (h.d_mem m))]
  · exact b.deg _ (by omega) _ (deg (h.d_mem m))

def Cyclic (t : V → Module.End R M) (e : M) : Prop := ∀ P : Submodule R M, Big P → e ∈ P → (∀ v, ∀ x ∈ P, t v x ∈ P) → ∀ x, x ∈ P

structure Eigen (t : V → Module.End R M) (e : M) (μ : M →ₛₗ[z] C) : Prop where
  big : Big (LinearMap.ker μ)
  one : μ e = 1
  eig : ∀ v, ∃ w, IsNilpotent (w - 1) ∧ ∀ x, μ (t v x) = -w * μ x

theorem root_unique {n : ℕ} (un : IsUnit (n : C)) {a b : C} (ha : IsNilpotent (a - 1)) (hb : IsNilpotent (b - 1)) (e : a ^ n = b ^ n) : a = b := by
  have : IsNilpotent (∑ i ∈ Finset.range n, a ^ i * b ^ (n - 1 - i) - n) := (Ideal.Quotient.eq (I := nilradical C)).1 <| by
    simp [(Ideal.Quotient.eq (I := nilradical C)).2 ha, (Ideal.Quotient.eq (I := nilradical C)).2 hb]
  rw [← sub_eq_zero, ← (this.isUnit_add_right_of_commute un (.all _ _)).mul_right_eq_zero, sub_add_cancel, geom_sum₂_mul, e, sub_self]

theorem exists_H (h : IsDifferentialGraded R M) : ∃ π : M →ₗ[R] h.cx.homology 0, Surjective π ∧ Big (LinearMap.ker π) ∧ ∀ f : Module.End R M, IsHom 0 f → ∀ x, H₀ (h.toHom h f) (π x) = π (f x) := by
  obtain ⟨π, sj, πd, nat, -⟩ := KatzOperator.exists_top (M := R) h.cx (ModuleCat.hom_ext (LinearMap.ext fun _ => (Pat.RankOne₂.cx_pos h one_pos).elim _ _))
  refine ⟨π ∘ₗ Pat.RankOne₂.pr h 0, sj.comp fun y => ⟨_, Pat.RankOne₂.proj_val_eq_self h y⟩, ⟨fun x => ?_, fun i ne x m => ?_⟩, fun f k x => ?_⟩
  · rw [LinearMap.mem_ker, π.comp_apply, ← Pat.RankOne₂.differential_proj h (j := 0 - 1) (k := 0) rfl x, πd]
  · rw [LinearMap.mem_ker, π.comp_apply, show Pat.RankOne₂.pr h 0 x = 0 from h.val_injective (by rw [Pat.RankOne₂.val_proj_eq_part, h.part_apply _ m, if_neg (by omega), map_zero]), π.map_zero]
  · rw [π.comp_apply, π.comp_apply, nat, KatzOperator.toHom_proj_degree_zero h k]

structure Rigid (t : V → Module.End R M) (e : M) : Prop where
  cyc : Cyclic t e
  hom : ∀ v, IsHom 0 (t v)
  comm : ∀ v w x, t v (t w x) = t w (t v x)
  root : ∀ v, ∃ (n : ℕ) (w : R), IsUnit (n : R) ∧ IsNilpotent (w - 1) ∧ Ch.Htpy R 0 ⇑((-t v) ^ n) (w ^ n • ·)

theorem Rigid.exists_scalar {t : V → Module.End R M} {e} (r : Rigid t e) (h : IsDifferentialGraded R M) {T : Module.End R M} (hT : IsHom 0 T) (cen : ∀ v, Ch.Htpy R 0 ⇑(t v * T) ⇑(T * t v)) :
    ∃ c : R, (T e = 0 → c = 0) ∧ (∀ (C : Type) [CommRing C] (z : R →+* C) (μ : M →ₛₗ[z] C), Eigen t e μ → μ (T e) = z c) ∧
      ∀ y, (∀ v, y ∈ (H₀ (h.toHom h (t v))).maxGenEigenspace (-1)) → H₀ (h.toHom h T) y = c • y := by
  have top := exists_H h
  revert top
  generalize H₀ (Y := h.cx) = H
  generalize h.cx.homology 0 = N at H
  rintro ⟨π, sj, big, nat⟩
  obtain ⟨u, hu⟩ : ∃ u : V → Module.End R N, ∀ v, H (h.toHom h (t v)) = u v := ⟨_, fun _ => rfl⟩
  have nu (v x) : u v (π x) = π (t v x) := hu v ▸ nat _ (r.hom v) x
  simp only [hu]
  let Q (x : M) (b : Module.End R N) (c : R) := b (π e) = π x ∧ (∀ v y, b (u v y) = u v (b y)) ∧ (∀ y, (∀ v, y ∈ (u v).maxGenEigenspace (-1)) → b y = c • y) ∧
    ∀ (C : Type) [CommRing C] (z : R →+* C) (μ : M →ₛₗ[z] C), Eigen t e μ → μ x = z c
  have q₀ : Q 0 0 0 := by simp [Q]
  let P : Submodule R M := {
    carrier := {x | ∃ b c, Q x b c}
    zero_mem' := ⟨_, _, q₀⟩
    add_mem' := fun ⟨b, c, h₁, h₂, h₃, h₄⟩ ⟨b', c', k₁, k₂, k₃, k₄⟩ => ⟨b + b', c + c', by simp [h₁, k₁], by simp [h₂, k₂], fun y m => by simp [h₃ y m, k₃ y m, add_smul],
      fun C _ z μ m => by simp [h₄ C z μ m, k₄ C z μ m]⟩
    smul_mem' := fun a _ ⟨b, c, h₁, h₂, h₃, h₄⟩ => ⟨a • b, a * c, by simp [h₁], by simp [h₂], fun y m => by simp [h₃ y m, mul_smul], fun C _ z μ m => by simp [h₄ C z μ m]⟩ }
  have all : ∀ x, x ∈ P := by
    refine r.cyc P ⟨fun x => ⟨0, 0, (big.d x).symm, q₀.2.1, q₀.2.2.1, fun _ _ z _ m => (m.big.d x).trans z.map_zero.symm⟩,
      fun i n x k => ⟨0, 0, (big.deg i n x k).symm, q₀.2.1, q₀.2.2.1, fun _ _ z _ m => (m.big.deg i n x k).trans z.map_zero.symm⟩⟩
      ⟨1, 1, rfl, fun _ _ => rfl, by simp, fun _ _ z _ m => m.one.trans z.map_one.symm⟩ fun v x ⟨b, c, h₁, h₂, h₃, h₄⟩ => ?_
    obtain ⟨n, w, un, nil, ht⟩ := r.root v
    refine ⟨u v * b, -w * c, by simp [h₁, nu], fun v' y => ?_, fun y m => ?_, fun C _ z μ m => ?_⟩
    · obtain ⟨x, e⟩ := sj (b y); simp only [Module.End.mul_apply, h₂, ← e, nu, r.comm v v']
    · obtain ⟨w, rfl⟩ : IsUnit w := by simpa using nil.isUnit_add_one
      have pw (k : ℕ) (x) : ((-u v) ^ k) (π x) = π (((-t v) ^ k) x) := by
        induction k with
        | zero => rfl
        | succ k ih => simp only [pow_succ', Module.End.mul_apply, ih, LinearMap.neg_apply, nu, map_neg]
      have := KatzOperator.fixed_of_unipotent (t := w⁻¹.val • -u v) un (LinearMap.ext <| sj.forall.2 fun x => by
        rw [smul_pow, LinearMap.smul_apply, pw, big.htpy h ht, π.map_smul, smul_smul, ← mul_pow]; simp) nil (z := y) (by rw [smul_smul, w.mul_inv, one_smul, neg_neg]; exact m v)
      conv_rhs => rw [mul_comm, ← this]
      simp [h₃ y m, smul_smul]
    · obtain ⟨a, na, ha⟩ := m.eig v
      have pw (k : ℕ) : μ (((-t v) ^ k) e) = a ^ k := by
        induction k with
        | zero => simpa using m.one
        | succ k ih => simp [pow_succ', ih, ha]
      rw [ha, h₄ C z μ m, z.map_mul, z.map_neg, root_unique (n := n) (b := z w) (by simpa using un.map z) na (by simpa using nil.map z) (by simp [← pw, m.big.htpy h ht, m.one])]
  obtain ⟨b, c, zero, h₁, h₂, h₃, h₄⟩ : ∃ b c, (T e = 0 → c = 0) ∧ Q (T e) b c := by
    by_cases k : T e = 0; exacts [⟨0, 0, fun _ => rfl, k ▸ q₀⟩, (all (T e)).imp fun _ => .imp fun _ => .intro (absurd · k)]
  refine ⟨c, zero, h₄, sj.forall.2 fun x m => Eq.trans ?_ (h₃ _ m)⟩
  have kr {x} (k : π x = 0) : H (h.toHom h T) (π x) = b (π x) := by simp [k]
  refine r.cyc (.comap π (LinearMap.eqLocus (H (h.toHom h T)) b)) ⟨fun x => kr (big.d x), fun i n x k => kr (big.deg i n x k)⟩ ((nat T hT e).trans h₁.symm)
    (fun v x (k : _ = _) => (?_ : _ = _)) x
  rw [nat T hT, ← nu, h₂, ← k, nat T hT, nu]
  exact (big.htpy h (cen v) x).symm

open ArtinAllFields.Zeta (latOne mass)
open ArtinAllFields.Zeta.RankOneChains
open scoped ArtinAllFields.Zeta.RankOneChains.LatticeCoefficients
variable {K : Type} [Field K] [NumberField K] [Algebra ℤ_[p] R] [Algebra ℤ_[p] C] (X : Side p K) {S : Set (Pl K)} {χ : (Af K)ˣ →* Rˣ} (ok : Ok p S χ)

variable (S) in
abbrev hk (Ψ : OrdinaryCoefficientSystem 1 K R R) (v : {v // v ∉ S}) : Module.End R Ψ.Ch := Cx.hecke v.1 1 Ψ

include ok

theorem hk_eq (v) : hk S (X.one S χ) v = -tr X S χ (KatzOperator.shift v.1) := by rw [hk, hecke_eq X ok v.2, if_neg one_ne_zero, if_pos rfl, KatzOperator.shift]

theorem cyclic : Cyclic (hk S (X.one S χ)) (gen X S χ 1 [default]) := by
  intro P big one st
  have pt (a v) : gen X S χ a [v] ∈ P ↔ gen X S χ a [default] ∈ P := by
    have : gen X S χ a [v] - gen X S χ a [default] ∈ P := by simpa [d_gen X ok, ArtinSoluble.Z.K.cob_cons] using big.d (gen X S χ a [default, v])
    rw [← P.sub_mem_iff_left this, sub_sub_cancel]
  obtain ⟨G, hG⟩ : ∃ G : Pic X S → Prop, ∀ a v, gen X S χ a [v] ∈ P ↔ G a := ⟨fun c => gen X S χ c.out [default] ∈ P, fun a v => by
    obtain ⟨γ, e⟩ := (ArtinAllFields.Zeta.RankOneChains.LatticeCoefficients.pic_eq X).1 (QuotientGroup.out_eq' (a : Pic X S))
    rw [← gen_move X ok (ArtinAllFields.Zeta.RankOneChains.LatticeCoefficients.lt_eq.1 e), P.smul_mem_iff_of_isUnit (Units.isUnit _), List.map_singleton, pt]⟩
  have all : ∀ c c', G c' → G (c⁻¹ * c') := KatzOperator.pic_ind X ok.lev (fun c h => by rwa [inv_one, one_mul]) (fun a b x y c h => by rw [mul_inv_rev, mul_assoc]; exact y _ (x _ h))
    fun v hv => QuotientGroup.forall_mk.2 fun a h => by
      have := st ⟨v, hv⟩ _ ((hG a default).2 h)
      rwa [hk_eq X ok, LinearMap.neg_apply, P.neg_mem_iff, tr_gen X ok, hG] at this
  refine gen_ind X ok (fun a c s => P.smul_mem a ?_) fun _ _ => P.add_mem
  by_cases l : s.length = 1
  · obtain ⟨v, rfl⟩ := List.length_eq_one_iff.1 l
    rw [hG, QuotientGroup.out_eq', ← mul_one c, ← inv_inv c]; exact all _ _ ((hG _ _).1 one)
  · exact big.deg (s.length - 1) (by omega) _ (Sys.of_mem (by omega))

theorem rigid (st : IsSt p R) (full : ∀ x, ∃ y u, IsSUnit S (x / y ^ p / princ u)) (sm : ∀ a, IsNilpotent ((χ a).1 - 1)) : Rigid (hk S (X.one S χ)) (gen X S χ 1 [default]) := by
  refine ⟨cyclic X ok, fun v => ?_, fun v w x => ?_, fun v => ?_⟩ <;> rw [hk_eq X ok]
  · exact (isHom_tr X ok _).neg
  · rw [hk_eq X ok]; simp only [LinearMap.neg_apply, LinearMap.map_neg, ArtinAllFields.Zeta.RankOneChains.LatticeCoefficients.tr_tr X ok, mul_comm (KatzOperator.shift v.1)]
  generalize KatzOperator.shift v.1 = a
  have un := KatzOperator.IsGlob.isUnit X (R := R) (χ := 1) (ψ := 1) ⟨⟨ok.lev, ok.nil, fun _ => .const 1⟩, full, Pat.cls_const 1, by simp, by simp⟩
  obtain ⟨b, lat, _, ⟨γ, rfl⟩, e⟩ := Subgroup.mem_sup.1 ((latOne p S ⊔ X.emb.range).pow_index_mem a)
  rw [Subgroup.index] at e
  generalize Nat.card _ = n at un e
  obtain ⟨k, o⟩ := FixedFieldPlaces.exists_exponent st
  have := st.isLocal
  have cop : n.Coprime p := (hp.1.coprime_iff_not_dvd.2 fun d => ok.nil.not_isUnit (isUnit_of_dvd_unit (Nat.cast_dvd_cast d) un)).symm
  obtain ⟨m, r⟩ := exists_pow_eq_self_of_coprime ((cop.pow_right k).coprime_dvd_right (orderOf_dvd_of_pow_eq_one (o _ (sm (part S (princ γ.det))))))
  refine ⟨n, _, un, sm (part S (princ γ.det) ^ m), ?_⟩
  have pw (k : ℕ) (x) : (tr X S χ a ^ k) x = tr X S χ (a ^ k) x := by
    induction k with
    | zero => rw [pow_zero, pow_zero, ArtinAllFields.Zeta.RankOneChains.LatticeCoefficients.tr_lat X ok (one_mem _), Module.End.one_apply]
    | succ k ih => rw [pow_succ', pow_succ', Module.End.mul_apply, ih, ArtinAllFields.Zeta.RankOneChains.LatticeCoefficients.tr_tr X ok]
  rw [χ.map_pow, Units.val_pow_eq_pow_val, pow_right_comm, r, neg_neg,
    show tr X S χ a ^ n = tr X S χ (X.emb γ) from LinearMap.ext fun x => by rw [pw, ← e, ← ArtinAllFields.Zeta.RankOneChains.LatticeCoefficients.tr_tr X ok, ArtinAllFields.Zeta.RankOneChains.LatticeCoefficients.tr_lat X ok lat]]
  exact tr_emb X ok γ

end ArtinAllFields.EF.MC.MainConjecturePropagation.ThetaPropagation.RankOneTheta
