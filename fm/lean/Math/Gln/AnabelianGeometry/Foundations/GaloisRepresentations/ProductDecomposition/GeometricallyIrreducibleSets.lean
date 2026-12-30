import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.ProductDecomposition.ConstantExtension
noncomputable section
open Classical MvPolynomial TensorProduct Filter
namespace PadicSections.G.FunctionFieldLanglands.LocalSystemEquidistribution.ProductIrreducibleLimit
open HE FrobeniusElementExistence₄ GeometricSubgroupClosure CliffordClosureAutomorphism ProductConstantExtension
variable (k : Type) [Field k] {kb : Type} [Field kb] [Algebra k kb] {σ σ' τ : Type} {l : ℕ}
class Irr (Z : Set (σ → kb)) : Prop where
  ne : Z.Nonempty
  mul : ∀ a b : MvPolynomial σ kb, (∃ y ∈ Z, aeval y a ≠ 0) → (∃ y ∈ Z, aeval y b ≠ 0) → ∃ y ∈ Z, aeval y a ≠ 0 ∧ aeval y b ≠ 0
instance (Z : Set (σ → kb)) [h : Irr Z] : (vanishingIdeal k Z).IsPrime := ⟨fun e => by
  obtain ⟨y, hy⟩ := h.ne
  simpa using ((Ideal.eq_top_iff_one _).1 e) y hy, fun {a b} hab => by
  by_contra hn
  simp only [mem_vanishingIdeal_iff, not_or, not_forall, exists_prop] at hn
  obtain ⟨y, hy, h⟩ := h.mul (map (algebraMap k kb) a) (map (algebraMap k kb) b) (by simpa only [aeval_map_algebraMap] using hn.1)
    (by simpa only [aeval_map_algebraMap] using hn.2)
  simp only [aeval_map_algebraMap] at h
  exact mul_ne_zero h.1 h.2 (by simpa using hab y hy)⟩
def IsZariskiClosedOver (Z : Set (σ → kb)) : Prop := ∀ y, (∀ p ∈ vanishingIdeal k Z, aeval y p = 0) → y ∈ Z
def gen (Z : Set (σ → kb)) [h : Irr Z] : Filter Z where
  sets := {S | ∃ a : MvPolynomial σ kb, (∃ y ∈ Z, aeval y a ≠ 0) ∧ ∀ y : Z, aeval y.1 a ≠ 0 → y ∈ S}
  univ_sets := ⟨1, h.ne.imp fun y hy => ⟨hy, by simp⟩, by simp⟩
  sets_of_superset := fun ⟨a, h1, h2⟩ h => ⟨a, h1, fun y hy => h (h2 y hy)⟩
  inter_sets := fun ⟨a, h1, h2⟩ ⟨b, h3, h4⟩ => ⟨a * b, by simpa only [map_mul, mul_ne_zero_iff] using h.mul a b h1 h3, fun y hy => by
    rw [map_mul, mul_ne_zero_iff] at hy; exact ⟨h2 y hy.1, h4 y hy.2⟩⟩
def IsPolynomialMapOver {Z : Set (σ → kb)} {Z' : Set (σ' → kb)} (f : Z → Z') : Prop := ∃ P : σ' → MvPolynomial σ k, ∀ y u, (f y).1 u = aeval y.1 (P u)
variable {k} {Z : Set (σ → kb)} {Z' : Set (σ' → kb)}
theorem IsZariskiClosedOver.st [Finite k] (h : IsZariskiClosedOver k Z) : IsFrobeniusStableSet k Z := fun y hy => h _ fun p hp => by
  have := ev_pow k 1 y p
  rwa [hp y hy, pow_one, zero_pow Nat.card_pos.ne'] at this
theorem IsZariskiClosedOver.up (h : IsZariskiClosedOver k Z) (k' : Type) [Field k'] [Algebra k k'] [Algebra k' kb] [IsScalarTower k k' kb] : IsZariskiClosedOver k' Z := fun y hy => h _ fun p hp =>
  (aeval_map_algebraMap k' y p).symm.trans (hy _ fun z hz => (aeval_map_algebraMap k' z p).trans (hp z hz))
theorem IsZariskiClosedOver.sur (h : IsZariskiClosedOver k Z) (z : V k Z →ₐ[k] kb) : ∃ y, pt k y = z :=
  ⟨⟨fun u => z (Ideal.Quotient.mk _ (X u)), h _ fun p hp => (RealPushforwardStratum.ev z p).trans (by rw [Ideal.Quotient.eq_zero_iff_mem.2 hp, map_zero])⟩,
    Ideal.Quotient.algHom_ext _ (MvPolynomial.algHom_ext fun u => aeval_X _ u)⟩
theorem rat_pt [Finite k] {y : Z} {n} : Rat n (pt k y) ↔ ∀ u, y.1 u ^ Nat.card k ^ n = y.1 u :=
  ⟨fun h u => by simpa [pt_mk] using h (Ideal.Quotient.mk _ (X u)), fun h => RealPushforwardStratum.rat_of fun u => by simpa [pt_mk] using h u⟩
theorem IsPolynomialMapOver.ev {f : Z → Z'} (h : IsPolynomialMapOver k f) : ∃ φ : MvPolynomial σ' k →ₐ[k] MvPolynomial σ k, ∀ y p, aeval y.1 (φ p) = aeval (f y).1 p := by
  obtain ⟨P, h⟩ := h
  exact ⟨aeval P, fun y p => by rw [comp_aeval_apply, show (f y).1 = _ from funext (h y)]⟩
theorem IsPolynomialMapOver.hom {f : Z → Z'} (h : IsPolynomialMapOver k f) : ∃ φ : V k Z' →ₐ[k] V k Z, ∀ y a, pt k y (φ a) = pt k (f y) a := by
  obtain ⟨φ, h⟩ := h.ev
  refine ⟨Ideal.quotientMapₐ _ φ fun p hp y hy => (h ⟨y, hy⟩ p).trans (hp _ (f _).2), fun y a => ?_⟩
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
  exact h y a
theorem IsPolynomialMapOver.tend [Irr Z] [Irr Z'] {f : Z → Z'} (h : IsPolynomialMapOver kb f) (hf : Function.Surjective f) : Tendsto f (gen Z) (gen Z') := fun S ⟨a, ⟨y, hy, h1⟩, h2⟩ => by
  obtain ⟨φ, h⟩ := h.ev
  obtain ⟨x, hx⟩ := hf ⟨y, hy⟩
  exact ⟨φ a, ⟨x, x.2, by rwa [h, hx]⟩, fun z hz => h2 _ (by rwa [← h])⟩
theorem gen_ne [Irr Z] {a : V k Z} (ha : a ≠ 0) : ∀ᶠ y in gen Z, pt k y a ≠ 0 := by
  obtain ⟨y, hy⟩ := not_forall.1 fun h => ha (sep h)
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
  exact ⟨map (algebraMap k kb) a, ⟨y, y.2, by rwa [aeval_map_algebraMap]⟩, fun z hz => by rwa [aeval_map_algebraMap] at hz⟩
theorem of_gen [Irr Z] (hb : Base k kb l) {p : Z → Prop} (h : ∀ᶠ y in gen Z, p y) : ∃ a : V k Z, a ≠ 0 ∧ ∀ y, pt k y a ≠ 0 → p y := by
  obtain ⟨a, ⟨y, hy, h1⟩, h2⟩ := h
  have := hb.2.1.isAlgebraic
  let := (up k Z kb).toRingHom.toAlgebra
  have : IsScalarTower k (V k Z) (V kb Z) := .of_algebraMap_eq fun x => ((up k Z kb).commutes x).symm
  have hi : ∀ a, IsIntegral (V k Z) (Ideal.Quotient.mk (vanishingIdeal kb Z) a) := fun a => by
    induction a using MvPolynomial.induction_on with
    | C c => exact ((Algebra.IsIntegral.isIntegral (R := k) c).map (IsScalarTower.toAlgHom k kb (V kb Z))).tower_top
    | add p q hp hq => rw [map_add]; exact hp.add hq
    | mul_X p i hp =>
      rw [map_mul, ← map_X (algebraMap k kb)]
      exact hp.mul (isIntegral_algebraMap (x := Ideal.Quotient.mk (vanishingIdeal k Z) (X i)))
  obtain ⟨r, hr, hd⟩ := (hi a).isAlgebraic.exists_nonzero_dvd (mem_nonZeroDivisors_of_ne_zero fun e => h1 (Ideal.Quotient.eq_zero_iff_mem.1 e y hy))
  exact ⟨r, hr, fun z hz => h2 z (RealPushforwardPurity.ne_of hd (z := pt kb z) (by rwa [← pt_up (k' := kb)] at hz))⟩
theorem deg [Finite σ] [Irr Z] (hb : Base k kb l) (h : IsFrobeniusStableSet k Z) : ∃ g : FractionFieldGaloisGroup (V k Z), Deg k g 1 := by
  obtain ⟨e, -⟩ := bc (k' := kb) hb h
  have := ((Algebra.TensorProduct.comm k _ _).toRingEquiv.trans e.toRingEquiv).toMulEquiv.isDomain
  exact deg1 hb
def CartesianPowerSet (Y : Set (τ → kb)) (s : ℕ) : Set (Fin s × τ → kb) := {x | ∀ i, (fun u => x (i, u)) ∈ Y}
variable {Y : Set (τ → kb)} {s : ℕ}
def pr (i : Fin s) (x : CartesianPowerSet Y s) : Y := ⟨_, x.2 i⟩
def tl (x : CartesianPowerSet Y (s + 1)) : CartesianPowerSet Y s := ⟨fun p => x.1 (p.1.succ, p.2), fun i => x.2 i.succ⟩
def cn (y : Y) (x : CartesianPowerSet Y s) : CartesianPowerSet Y (s + 1) := ⟨fun p => Fin.cases (y.1 p.2) (fun i => x.1 (i, p.2)) p.1, Fin.cases y.2 x.2⟩
omit [Field kb] in
theorem cn_pr_zero_tl (x : CartesianPowerSet Y (s + 1)) : cn (pr 0 x) (tl x) = x := Subtype.ext (funext fun ⟨i, u⟩ => by cases i using Fin.cases <;> rfl)
theorem isPolynomialMapOver_proj (i : Fin s) : IsPolynomialMapOver k (pr (Y := Y) i) := ⟨fun u => X (i, u), fun y u => by simp [pr]⟩
theorem pm_tail : IsPolynomialMapOver k (tl (Y := Y) (s := s)) := ⟨fun p => X (p.1.succ, p.2), fun y u => by simp [tl]⟩
theorem pm_cn_left (x : CartesianPowerSet Y s) : IsPolynomialMapOver kb fun y => cn y x := ⟨fun p => Fin.cases (X p.2) (fun i => C (x.1 (i, p.2))) p.1, fun y ⟨i, u⟩ => by
  cases i using Fin.cases <;> simp [cn]⟩
theorem pm_cn_right (y : Y) : IsPolynomialMapOver kb (cn (s := s) y) := ⟨fun p => Fin.cases (C (y.1 p.2)) (fun i => X (i, p.2)) p.1, fun y ⟨i, u⟩ => by
  cases i using Fin.cases <;> simp [cn]⟩
instance [h : Irr Y] (s : ℕ) : Irr (CartesianPowerSet Y s) := by
  induction s with
  | zero => exact ⟨⟨0, fun i => i.elim0⟩, fun a b ⟨x, h, hx⟩ ⟨y, _, hy⟩ => ⟨x, h, hx, by rwa [Subsingleton.elim x y]⟩⟩
  | succ s ih =>
    obtain ⟨y, hy⟩ := h.ne
    refine ⟨⟨fun p => y p.2, fun _ => hy⟩, fun a b ⟨x, hx, ha⟩ ⟨x', hx', hb⟩ => ?_⟩
    obtain ⟨φ, h1⟩ := (pm_cn_left (tl ⟨x, hx⟩)).ev
    obtain ⟨φ', h2⟩ := (pm_cn_left (tl ⟨x', hx'⟩)).ev
    obtain ⟨y, hy, h3, h4⟩ := h.mul (φ a) (φ' b) ⟨_, (pr 0 ⟨x, hx⟩).2, by rwa [h1, cn_pr_zero_tl]⟩ ⟨_, (pr 0 ⟨x', hx'⟩).2, by rwa [h2, cn_pr_zero_tl]⟩
    obtain ⟨ψ, h5⟩ := (pm_cn_right (s := s) ⟨y, hy⟩).ev
    obtain ⟨z, hz, h6⟩ := ih.mul (ψ a) (ψ b) ⟨_, (tl ⟨x, hx⟩).2, by rwa [h5, ← h1]⟩ ⟨_, (tl ⟨x', hx'⟩).2, by rwa [h5, ← h2]⟩
    exact ⟨_, (cn ⟨y, hy⟩ ⟨z, hz⟩).2, by rwa [← h5, ← h5]⟩
theorem IsZariskiClosedOver.pw (h : IsZariskiClosedOver k Y) (s : ℕ) : IsZariskiClosedOver k (CartesianPowerSet Y s) := fun x hx i => h _ fun p hp =>
  (aeval_rename (Prod.mk i) x p).symm.trans (hx _ fun z hz => (aeval_rename (Prod.mk i) z p).trans (hp _ (hz i)))
theorem slice [Irr Y] {p : CartesianPowerSet Y (s + 1) → Prop} (h : ∀ᶠ x in gen _, p x) : ∃ y, ∀ᶠ x in gen _, p (cn y x) := by
  obtain ⟨a, ⟨x, hx, h1⟩, h2⟩ := h
  obtain ⟨ψ, h5⟩ := (pm_cn_right (s := s) (pr 0 ⟨x, hx⟩)).ev
  exact ⟨_, ψ a, ⟨_, (tl ⟨x, hx⟩).2, by rwa [h5, cn_pr_zero_tl]⟩, fun z hz => h2 _ (by rwa [← h5])⟩
theorem tendsto_proj_generic [Irr Y] (i : Fin s) : Tendsto (pr i) (gen (CartesianPowerSet Y s)) (gen Y) := (isPolynomialMapOver_proj i).tend fun y => ⟨⟨fun p => y.1 p.2, fun _ => y.2⟩, rfl⟩
theorem tendsto_tail_generic [h : Irr Y] : Tendsto tl (gen (CartesianPowerSet Y (s + 1))) (gen _) := pm_tail.tend fun x => ⟨cn ⟨_, h.ne.some_mem⟩ x, rfl⟩
theorem prod [Finite τ] (hb : Base k kb l) (h : IsFrobeniusStableSet k (CartesianPowerSet Y s)) : ∃ e : V k Y ⊗[k] V k (CartesianPowerSet Y s) ≃ₐ[k] V k (CartesianPowerSet Y (s + 1)),
    ∀ x u v, pt k x (e (u ⊗ₜ v)) = pt k (pr 0 x) u * pt k (tl x) v := by
  obtain ⟨φ, h1⟩ := (isPolynomialMapOver_proj (k := k) (Y := Y) (0 : Fin (s + 1))).hom
  obtain ⟨ψ, h2⟩ := (pm_tail (k := k) (Y := Y) (s := s)).hom
  let f := Algebra.TensorProduct.productMap φ ψ
  have hf : ∀ x u v, pt k x (f (u ⊗ₜ v)) = pt k (pr 0 x) u * pt k (tl x) v := fun x u v => by simp [f, h1, h2]
  refine ⟨.ofBijective f ⟨(injective_iff_map_eq_zero f).2 fun t ht => tens hb h (Set.range (pt k)) (fun m hm => sep fun y => hm _ ⟨y, rfl⟩) t ?_, fun a => ?_⟩, hf⟩
  · rintro _ ⟨y, rfl⟩ x
    rw [← map_zero (pt k (cn y x)), ← ht]
    clear ht
    induction t with
    | zero => simp
    | add a b ha hb => simp only [map_add, ha, hb]
    | tmul a b => rw [hf]; rfl
  · obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
    let P : Fin (s + 1) × τ → V k Y ⊗[k] V k (CartesianPowerSet Y s) := fun p => Fin.cases (Ideal.Quotient.mk _ (X p.2) ⊗ₜ 1) (fun i => 1 ⊗ₜ Ideal.Quotient.mk _ (X (i, p.2))) p.1
    have : f.comp (aeval P) = Ideal.Quotient.mkₐ k _ := by
      ext ⟨i, u⟩
      refine sub_eq_zero.1 (sep fun x => ?_)
      cases i using Fin.cases <;> simp [P, hf, pt_mk, pr, tl]
    exact ⟨_, DFunLike.congr_fun this a⟩
end PadicSections.G.FunctionFieldLanglands.LocalSystemEquidistribution.ProductIrreducibleLimit
