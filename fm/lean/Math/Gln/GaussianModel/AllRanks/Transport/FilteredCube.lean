import Gln.GaussianModel.AllRanks.Transport.LengthCategory
import Gln.GaussianModel.AllRanks.Transport.CubeFaces
import Gln.GaussianModel.AllRanks.Transport.GenericPoints
import Gln.GaussianModel.AllRanks.Complexes.Main

noncomputable section
namespace Grand.Transport
open GaussianFoundations.Laurent QuaternionForms Function Toric GradedComplexes CategoryTheory
open scoped ENNReal ModuleCat.Algebra

variable {s : ℕ} {R U : Type} [OpField R] [AddCommGroup U]

variable (s) in
def Params : Type := FractionRing (MvPolynomial (Fin s) ℚ)

instance : Field (Params s) := inferInstanceAs (Field (FractionRing _))
instance : Algebra (MvPolynomial (Fin s) ℚ) (Params s) := inferInstanceAs (Algebra _ (FractionRing _))
instance : IsFractionRing (MvPolynomial (Fin s) ℚ) (Params s) := inferInstanceAs (IsFractionRing _ (FractionRing _))
instance : CharZero (Params s) := charZero_of_injective_algebraMap (IsFractionRing.injective (MvPolynomial (Fin s) ℚ) _)

def param (i : Fin s) : Params s := algebraMap (MvPolynomial (Fin s) ℚ) _ (.X i)

theorem exists_params {Z : Type} [CommRing Z] (c : MvPolynomial (Fin s) ℚ →+* Z) (unit : ∀ p ≠ 0, IsUnit (c p)) (Θ : Fin s → Z) {T : Fin s → Finset ℕ}
    (pos : ∀ i, 0 ∉ T i) (root : ∀ i, ∏ t ∈ T i, (Θ i - t) = 0) :
    ∃ k : Params s →+* Z, ∀ i, k (param i) = c (.X i) * Θ i ∧ ∏ t ∈ T i, (c (.X i) - k (param i / t)) = 0 := by
  let φ := MvPolynomial.eval₂Hom (c.comp MvPolynomial.C) fun i => c (.X i) * Θ i
  have (p : nonZeroDivisors (MvPolynomial (Fin s) ℚ)) : IsUnit (φ p) := by
    by_contra no
    obtain ⟨I, max, mem⟩ := exists_max_ideal_of_mem_nonunits no
    choose t m e using fun i => Ideal.IsPrime.prod_mem_iff.1 ((root i).symm ▸ I.zero_mem)
    have ne i : (t i : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (ne_of_mem_of_not_mem (m i) (pos i))
    let σ (a : Fin s → ℚ) := MvPolynomial.eval₂Hom MvPolynomial.C fun i => MvPolynomial.X i * .C (a i)
    have inv : (σ fun i => (t i)⁻¹).comp (σ (t ·)) = .id _ := MvPolynomial.ringHom_ext (by simp [σ]) fun i => by
      simp only [σ, RingHom.comp_apply, MvPolynomial.eval₂Hom_X', map_mul, MvPolynomial.eval₂Hom_C]; simp [mul_assoc, ← map_mul, ne i, -map_natCast]
    have eq : (Ideal.Quotient.mk I).comp (c.comp (σ (t ·))) = (Ideal.Quotient.mk I).comp φ := MvPolynomial.ringHom_ext (by simp [σ, φ]) fun i => by
      simp [σ, φ, Ideal.Quotient.eq.2 (e i)]
    exact I.notMem_of_isUnit (unit (σ (t ·) p) fun z => nonZeroDivisors.coe_ne_zero p (by simpa [z] using congr($inv p).symm))
      (Ideal.Quotient.eq_zero_iff_mem.1 (congr($eq p).trans (Ideal.Quotient.eq_zero_iff_mem.2 mem)))
  have e i : IsLocalization.lift (S := Params s) this (param i) = c (.X i) * Θ i := (IsLocalization.lift_eq ..).trans (MvPolynomial.eval₂Hom_X' ..)
  generalize IsLocalization.lift (S := Params s) this = k at e
  refine ⟨k, fun i => ⟨e i, zero_dvd_iff.1 (root i ▸ Finset.prod_dvd_prod_of_dvd _ _ fun t m => ⟨-(c (.X i) * k (t : Params s)⁻¹), ?_⟩)⟩⟩
  have := congrArg k (mul_inv_cancel₀ (Nat.cast_ne_zero.2 (ne_of_mem_of_not_mem m (pos i))))
  simp only [div_eq_mul_inv, map_mul, map_natCast, map_one, e] at this ⊢
  linear_combination -c (.X i) * this

theorem mem_of_injective {W : Type} [AddCommGroup W] [Module Rᵐᵒᵖ W] {N : Submodule Rᵐᵒᵖ W} (sat : Saturated N) (fin : Rk N ⊥ ≠ ∞) {f : W →ₗ[Rᵐᵒᵖ] W}
    (i : Injective f) (h : N ≤ N.comap f) {w} (m : f w ∈ N) : w ∈ N :=
  (Gauge.Closed.eq_of_le sat h bot_le ((Rk.map_eq i _ ⊥).ge.trans (Rk.mono (Submodule.map_comap_le ..) bot_le)) fin).ge m

structure Faces (𝒜 : ToricAlg U) (τ : Fin s → U) (χ : Chow U →ₗ[ℝ] ℝ) (h : Val U → ℝ) (b : ℕ) (η : ℕ → ℝ) (R : Type) [OpField R] where
  α : 𝒜.A →+* R
  c : MvPolynomial (Fin s) ℚ →+* R
  c_X : ∀ i, c (.X i) = α (𝒜.unit (τ i))
  isUnit_c : ∀ p ≠ 0, IsUnit (c p)
  Λ : Fin s → Bool → R
  comm : ∀ i b j c, Commute (Λ i b) (Λ j c)
  comm_α : ∀ i b a, Commute (Λ i b) (α a)
  T : Fin s → Bool → Finset ℕ
  ρ : ℕ → ℕ
  disjoint : ∀ i, Disjoint (T i true) (T i false)
  subset : ∀ (j : Fin s) (i : ℕ), j < i → ∀ b, T j b ⊆ .Icc 1 (ρ i)
  root : ∀ i b, (∏ t ∈ T i b, (.X - t) : Polynomial ℤ).aeval (Λ i b) = 0
  F : Filt R χ
  N : ∀ v : RamanujanBound.Descent.Cube s, (Val U → ℝ) → Submodule Rᵐᵒᵖ (Face v → ℕ → R)
  le : ∀ v P, N v P ≤ .pi .univ fun _ => F.M P
  corner : ∀ {P}, IsPolytope P → ∀ ξ ∈ F.M P, (fun _ => ξ) ∈ N .corner P
  saturated : ∀ v {P}, IsPolytope P → Saturated (N v P)
  mono : ∀ v {P Q}, IsPolytope P → IsPolytope Q → P ≤ Q → N v P ≤ N v Q
  act : ∀ {v P Q a ξ}, IsPolytope P → IsPolytope Q → a ∈ 𝒜.sec P → ξ ∈ N v Q → α a • ξ ∈ N v (P + Q)
  act_c : ∀ {v P} i, IsPolytope P → ∀ ξ ∈ N v P, (fun κ => (c (.X i) * Λ i (κ.1 i)) • ξ κ) ∈ N v P
  act_Λ : ∀ {v P i b}, v.side i = some b → IsPolytope P → ∀ ξ ∈ N v P, Λ i b • ξ ∈ N v P
  restrict : ∀ {v w P} (l : v ≤ w), ∀ ξ ∈ N v P, ξ ∘ Face.incl l ∈ N w P
  near : ∀ {i v w} (st : RamanujanBound.Descent.Cube.Step i v w), ∀ d ≤ b, Rk (N v (d • h) ⊓ (LinearMap.funLeft Rᵐᵒᵖ _ (Face.incl st.le)).ker) ⊥ +
    Rk (N w (d • h)) ((N v (d • h)).map (.funLeft Rᵐᵒᵖ _ (Face.incl st.le))) ≤ .ofReal (η (ρ i))

instance : Unique (Face (.corner : RamanujanBound.Descent.Cube s)) := ⟨⟨fun _ => true, fun _ _ => Option.some_inj.1⟩, fun κ => Subtype.ext (funext fun i => κ.2 i _ rfl)⟩

namespace Faces
variable {𝒜 : ToricAlg U} {τ : Fin s → U} {χ : Chow U →ₗ[ℝ] ℝ} {h P : Val U → ℝ} {b : ℕ} {η : ℕ → ℝ} (Φ : Faces 𝒜 τ χ h b η R) {v w : RamanujanBound.Descent.Cube s}

theorem exists_hom (κ : Fin s → Bool) : ∃ k : Params s →+* R, (∀ r a, Commute (Φ.α a) (k r)) ∧
    ∀ i, k (param i) = Φ.c (.X i) * Φ.Λ i (κ i) ∧ (∏ t ∈ Φ.T i (κ i), (.X - .C (param i / t)) : Polynomial _).eval₂ k (Φ.c (.X i)) = 0 := by
  let S := Set.range Φ.c ∪ .range fun i => Φ.Λ i (κ i)
  have mem {z} (a : ∀ i, Commute z (Φ.α (𝒜.unit (τ i)))) (b : ∀ i b, Commute (Φ.Λ i b) z) : z ∈ S.centralizer := by
    rintro _ (⟨q, rfl⟩ | ⟨i, rfl⟩)
    exacts [(commute_polynomial Φ.c (fun i => Φ.c_X i ▸ a i) q).symm, b ..]
  have com : S ⊆ S.centralizer := by
    rintro _ (⟨q, rfl⟩ | ⟨i, rfl⟩)
    exacts [mem (fun i => Φ.c_X i ▸ (Commute.all ..).map _) fun i b => commute_polynomial Φ.c (fun j => Φ.c_X j ▸ Φ.comm_α ..) q,
      mem (fun _ => Φ.comm_α ..) fun _ _ => Φ.comm ..]
  let Z := Subring.centralizer S.centralizer
  let _ : CommRing Z := { mul_comm a b := Subtype.ext (Set.centralizer_centralizer_comm_of_comm (fun a m b n _ => com n a m) _ a.2 _ b.2) }
  obtain ⟨k, e⟩ := exists_params (Z := Z) (Φ.c.codRestrict Z fun q => Set.subset_centralizer_centralizer (.inl ⟨q, rfl⟩)) (fun p n => by
      obtain ⟨u, e⟩ := Φ.isUnit_c p n
      exact .of_mul_eq_one ⟨u⁻¹.1, fun x m => Commute.units_inv_right (m _ (.inl ⟨p, e.symm⟩)).symm⟩ (Subtype.ext (u.mul_inv_of_eq e)))
    (fun i => ⟨_, Set.subset_centralizer_centralizer (.inr ⟨i, rfl⟩)⟩) (T := fun i => Φ.T i (κ i)) (fun i m => by simpa using Φ.subset i _ i.2 _ m)
    fun i => Z.subtype_injective <| (congrArg Z.subtype (by simp)).trans ((Polynomial.aeval_algHom_apply Z.subtype.toIntAlgHom
      ⟨_, Set.subset_centralizer_centralizer (.inr ⟨i, rfl⟩)⟩ _).symm.trans (Φ.root i (κ i)))
  refine ⟨Z.subtype.comp k, fun r a => (k r).2 _ (mem (fun i => ((𝒜.central ..).map Φ.α).symm) fun _ _ => Φ.comm_α ..), fun i =>
    ⟨congrArg Z.subtype (e i).1, Eq.trans ?_ (congrArg Z.subtype (e i).2)⟩⟩
  exact (Polynomial.hom_eval₂ _ k Z.subtype ⟨_, Set.subset_centralizer_centralizer (.inl ⟨.X i, rfl⟩)⟩).symm.trans
    (congrArg _ (by simp only [Polynomial.eval₂_finsetProd, Polynomial.eval₂_sub, Polynomial.eval₂_X, Polynomial.eval₂_C]; rfl))

def k (κ : Fin s → Bool) : Params s →+* R := (Φ.exists_hom κ).choose

def W (_ : Faces 𝒜 τ χ h b η R) (v : RamanujanBound.Descent.Cube s) : Type := Face v → ℕ → R

instance : AddCommGroup (Φ.W v) := inferInstanceAs (AddCommGroup (_ → _))
instance : Module Rᵐᵒᵖ (Φ.W v) := inferInstanceAs (Module _ (_ → _))
instance : Module (Params s) (Φ.W v) := .compHom (Face v → ℕ → R) (RingHom.pi fun κ : Face v => Φ.k κ.1)
instance : Module 𝒜.A (Φ.W v) := .compHom (Face v → ℕ → R) Φ.α
instance : SMulCommClass (Params s) Rᵐᵒᵖ (Φ.W v) := ⟨fun _ _ _ => funext₂ fun _ _ => (mul_assoc ..).symm⟩

instance : SMulCommClass 𝒜.A (Both (Params s) Rᵐᵒᵖ) (Φ.W v) := ⟨fun a c ξ => TensorProduct.inductionOn (motive := fun c : Both _ _ => a • c • ξ = c • a • ξ) c
  (fun r x => funext₂ fun κ n => (((Φ.exists_hom κ.1).choose_spec.1 r a).left_comm _).trans (congrArg _ (mul_assoc ..).symm))
  fun (x y : Both _ _) p q => show a • (x + y) • ξ = (x + y) • a • ξ by rw [add_smul, smul_add, p, q, add_smul]⟩

def times (u : Face v → R) : (Face v → ℕ → R) →ₗ[Rᵐᵒᵖ] Face v → ℕ → R := .mulLeft _ fun κ _ => u κ

theorem finite (v) (p : IsPolytope P) : Rk (Φ.N v P) ⊥ ≠ ∞ := ne_top_of_le_ne_top (Rk_ne_top (Submodule.fg_pi fun _ => Φ.F.fg p) _) (Rk.mono_left (Φ.le v P))

theorem mem_of_unit (p : IsPolytope P) (u : Face v → R) (unit : ∀ κ, IsUnit (u κ)) (l : ∀ ξ ∈ Φ.N v P, times u ξ ∈ Φ.N v P) {ξ} : times u ξ ∈ Φ.N v P → ξ ∈ Φ.N v P :=
  mem_of_injective (Φ.saturated v p) (Φ.finite v p) (fun _ _ e => funext₂ fun κ n => (unit κ).mul_left_cancel (congrFun₂ e κ n)) l

theorem smul_mem (p : IsPolytope P) (r : Params s) : ∀ ξ : Φ.W v, ξ ∈ Φ.N v P → r • ξ ∈ Φ.N v P := by
  let N : Submodule Rᵐᵒᵖ (Φ.W v) := Φ.N v P
  let S : Subfield (Params s) := {
    carrier := {r | ∀ ξ ∈ N, r • ξ ∈ N}
    zero_mem' := by simp
    one_mem' := by simp
    neg_mem' := by simp
    add_mem' := by simp +contextual [add_smul, add_mem]
    mul_mem' := by simp +contextual [mul_smul]
    inv_mem' r l ξ m := by
      obtain rfl | ne := eq_or_ne r 0
      · simp
      exact Φ.mem_of_unit p (Φ.k ·.1 r) (fun _ => ne.isUnit.map _) l (show r • r⁻¹ • ξ ∈ N by rwa [smul_inv_smul₀ ne]) }
  have := polynomial_mem (algebraMap _ (Params s)) S.toSubring (fun q => Set.mem_of_eq_of_mem (eq_ratCast (RingHom.comp _ MvPolynomial.C) q) (SubfieldClass.ratCast_mem S q))
    fun i ξ m => Set.mem_of_eq_of_mem (funext fun κ => congrArg (· • ξ κ) ((Φ.exists_hom κ.1).choose_spec.2 i).1) (Φ.act_c i p ξ m)
  obtain ⟨x, y, -, rfl⟩ := IsFractionRing.div_surjective (MvPolynomial (Fin s) ℚ) r
  exact S.div_mem (this x) (this y)

def sec (v) (P : Val U → ℝ) : Submodule (Both (Params s) Rᵐᵒᵖ) (Φ.W v) := Both.core _ (W := Φ.W v) (Φ.N v P)

theorem mem_sec (p : IsPolytope P) (ξ : Φ.W v) : ξ ∈ Φ.sec v P ↔ ξ ∈ Φ.N v P := ⟨fun m => one_smul (Params s) ξ ▸ m 1, fun m r => Φ.smul_mem p r ξ m⟩

theorem act_sec {Q a ξ} (p : IsPolytope P) (q : IsPolytope Q) (k : a ∈ 𝒜.sec P) (m : ξ ∈ Φ.sec v Q) : a • ξ ∈ Φ.sec v (P + Q) :=
  (Φ.mem_sec (p.add q) _).2 (Φ.act p q k ((Φ.mem_sec q _).1 m))

theorem full_sec (p : IsPolytope P) : full (Φ.sec v) P = Φ.sec v P := full_eq p fun _ q l _ m r => Φ.mono v q p l (m r)

theorem mem_full (p : IsPolytope P) (ξ : Φ.W v) : ξ ∈ full (Φ.sec v) P ↔ ξ ∈ Φ.N v P := by rw [Φ.full_sec p, Φ.mem_sec p]

theorem map_full (f : Φ.W v →ₗ[Both (Params s) Rᵐᵒᵖ] Φ.W w) (l : ∀ {P}, IsPolytope P → ∀ ξ ∈ Φ.N v P, f ξ ∈ Φ.N w P) (D) : full (Φ.sec v) D ≤ (full (Φ.sec w) D).comap f :=
  iSup_le fun P ξ m => le_full (N := Φ.sec w) P.2.1 P.2.2 ((Φ.mem_sec P.2.1 _).2 (l P.2.1 ξ ((Φ.mem_sec P.2.1 ξ).1 m)))

def res (l : v ≤ w) : Φ.W v →ₗ[Both (Params s) Rᵐᵒᵖ] Φ.W w :=
  let f : Φ.W v →+ Φ.W w := .mk' (· ∘ Face.incl l) fun _ _ => rfl
  ⟨f, fun c ξ => TensorProduct.inductionOn (motive := fun c : Both _ _ => f (c • ξ) = c • f ξ) c (fun _ _ => rfl)
    fun (x y : Both _ _) p q => show f ((x + y) • ξ) = (x + y) • f ξ by rw [add_smul, map_add, p, q, add_smul]⟩

variable (X : Fan U)

abbrev cube : RamanujanBound.Descent.Cube s ⥤ RamanujanBound.GrMod (graded 𝒜 X.G) (ModuleCat.{0} (Both (Params s) Rᵐᵒᵖ)) where
  obj v := toricMod 𝒜 (Φ.sec v) X.G Φ.act_sec
  map f := filtMap (Φ.res f.le) (fun _ _ => rfl) fun _ => Φ.map_full _ (fun _ => Φ.restrict f.le) _

def val (v) (a : X.G) : ((Φ.cube X).obj v).obj a →+ Φ.W v := (full (Φ.sec v) a.1).subtype.toAddMonoidHom

theorem val_injective (v a) : Injective (Φ.val X v a) := Subtype.val_injective

theorem val_act {a b : X.G} {x} (m : x ∈ graded 𝒜 X.G (b - a)) (ξ) : Φ.val X v b (((Φ.cube X).obj v).act a b x ξ) = Rees.val _ x • Φ.val X v a ξ :=
  filtMod_act (M := Φ.W v) (φ := Rees.val _) (N := fun D : X.G => full (Φ.sec v) D.1)
    (h := fun a b _ h _ m => sub_add_cancel b.1 a ▸ 𝒜.smul_mem_full Φ.act_sec (Rees.val_mem h) m) m ξ

theorem val_form {a D : X.G} {x m} (ξ) : Φ.val X v _ (((Φ.cube X).obj v).act a (a + D) (.of _ D x m) ξ) = x • Φ.val X v a ξ := by
  rw [Φ.val_act X (by rw [add_sub_cancel_left]; exact Rees.of_mem ..), Rees.val_of]

theorem good (g : X.G) (p : IsPolytope g.1) (d : ℕ) : (axes 𝒜 X).Good ((Φ.cube X).obj .corner) (g + d • X.h) := by
  let _ : Module 𝒜.A (ℕ → R) := .compHom _ Φ.α
  refine good_of_exact Φ.F.exact p (fun φ P p ξ m => add_comm (lin φ) P ▸ Φ.le _ _ (Φ.act (isPolytope_lin φ) p (𝒜.unit_mem φ) (Φ.corner p ξ m)) default trivial)
    (fun a => (Pi.evalAddMonoidHom (fun _ : Face .corner => ℕ → R) default).comp (Φ.val X .corner a)) (fun a _ _ e => Φ.val_injective X _ a (funext (Unique.forall_iff.2 e)))
    (fun _ _ _ m ξ => congrArg (fun ξ : Φ.W .corner => ξ default) (Φ.val_act X m ξ)) (fun n ξ => ?_) d
  have q := p.add (X.polytope.nsmul n)
  rw [zero_add]
  exact ⟨fun m => ⟨⟨_, (Φ.mem_full q _).2 (Φ.corner q ξ m)⟩, rfl⟩, fun ⟨ζ, e⟩ => e ▸ Φ.le _ _ ((Φ.mem_full q _).1 ζ.2) default trivial⟩

theorem size_eq (v) (p : IsPolytope P) : size (Rk.comap (Both.right (Params s) Rᵐᵒᵖ)) (.of _ (full (Φ.sec v) P : Submodule _ _)) = Rk (Φ.N v P) ⊥ :=
  (Gauge.top_bot_subtype ..).trans (Both.gauge_eq (W := Φ.W v) _ (Φ.mem_full p) fun _ => .rfl)

def roots (i : Fin s) (b : Bool) : Finset (Params s) := (Φ.T i b).map ⟨fun t : ℕ => param i / t, fun _ _ => by simp [div_eq_mul_inv, param, MvPolynomial.X_ne_zero]⟩

theorem exists_ratio {i b} (e : v.side i = some b) (mem : seg (τ i) ∈ X.G) : ∃ t : End ((Φ.cube X).obj v),
    (∀ a, Polynomial.aeval (A := End _) (t.app a) (∏ t ∈ Φ.roots i b, (.X - .C t) : Polynomial (Params s)) = 0) ∧
      ∀ a, t.app a ≫ ((Φ.cube X).obj v).act a (a + (unitLine 𝒜 X _ mem).deg) (unitLine 𝒜 X _ mem).x = ((Φ.cube X).obj v).act a _ (unitLine 𝒜 X _ mem).y := by
  have spec (κ : Face v) := κ.2 i b e ▸ (Φ.exists_hom κ.1).choose_spec.2 i
  obtain ⟨t, val⟩ : ∃ t : End ((Φ.cube X).obj v), ∀ a ξ, Φ.val X v a (t.app a ξ) = 𝒜.unit (τ i) • Φ.val X v a ξ := by
    refine ⟨filtMap (DistribSMul.toLinearMap _ _ (𝒜.unit (τ i))) (fun a ξ => by simp [smul_smul, (𝒜.central ..).eq]) fun _ => Φ.map_full _ (fun p ξ m => ?_) _, fun _ _ => rfl⟩
    have com := Φ.c_X i ▸ Φ.comm_α i b (𝒜.unit (τ i))
    refine Φ.mem_of_unit p (fun _ => Φ.Λ i b) (fun κ => (com.symm.isUnit_mul_iff.1 ((spec κ).1 ▸ (Ne.isUnit (by simp [param, MvPolynomial.X_ne_zero])).map _)).2) (Φ.act_Λ e p)
      (Set.mem_of_eq_of_mem (funext₂ fun κ n => (mul_assoc ..).symm.trans (congrArg (· * ξ κ n) ?_)) (Φ.act_c i p ξ m))
    rw [κ.2 i b e, ← com.eq, Φ.c_X]; rfl
  refine ⟨t, fun a => ?_, fun a => ?_⟩
  · have (p : Polynomial (Params s)) (ξ κ n) : Φ.val X v a ((p.aeval (A := End _) (t.app a)).hom ξ) κ n = p.eval₂ (Φ.k κ.1) (Φ.c (.X i)) * Φ.val X v a ξ κ n := by
      induction p using Polynomial.induction_on generalizing ξ with
      | C r => rw [Polynomial.aeval_C, Polynomial.eval₂_C]; exact congrFun₂ (Both.left_smul (B := Rᵐᵒᵖ) r (Φ.val X v a ξ)) κ n
      | add p q a b => rw [map_add, Polynomial.eval₂_add, add_mul, ← a, ← b]; rfl
      | monomial m r ih =>
        rw [pow_succ, ← mul_assoc, map_mul, Polynomial.aeval_X, Polynomial.eval₂_mul_X, mul_assoc]
        exact (ih (t.app a ξ)).trans (by rw [val, Φ.c_X]; rfl)
    refine ModuleCat.hom_ext (LinearMap.ext fun ξ => Φ.val_injective X v a (funext₂ fun κ n => (this ..).trans (mul_eq_zero_of_left ?_ _)))
    rw [roots, Finset.prod_map]; exact (spec κ).2
  · exact ModuleCat.hom_ext (LinearMap.ext fun ξ => Φ.val_injective X v _
      ((Φ.val_form X (t.app a ξ)).trans (((one_smul ..).trans (val a ξ)).trans (Φ.val_form X ξ).symm)))

theorem gauge_ker (l : v ≤ w) (p : IsPolytope P) (into : ∀ ξ ∈ full (Φ.sec v) P, Φ.res l ξ ∈ full (Φ.sec w) P) :
    Rk.comap (Both.right (Params s) Rᵐᵒᵖ) ((Φ.res l).restrict into).ker ⊥ = Rk (Φ.N v P ⊓ (LinearMap.funLeft Rᵐᵒᵖ _ (Face.incl l)).ker) ⊥ := by
  rw [← Gauge.map_eq _ (Submodule.injective_subtype _), LinearMap.ker_restrict, Submodule.map_comap_subtype, Submodule.map_bot]
  exact Both.gauge_eq (W := Φ.W v) _ (fun ξ => and_congr_left' (Φ.mem_full p ξ)) fun _ => .rfl

theorem gauge_range (l : v ≤ w) (p : IsPolytope P) (into : ∀ ξ ∈ full (Φ.sec v) P, Φ.res l ξ ∈ full (Φ.sec w) P) :
    Rk.comap (Both.right (Params s) Rᵐᵒᵖ) ⊤ ((Φ.res l).restrict into).range = Rk (Φ.N w P) ((Φ.N v P).map (.funLeft Rᵐᵒᵖ _ (Face.incl l))) := by
  rw [LinearMap.range_restrict, Gauge.top_comap_subtype]
  exact Both.gauge_eq (W := Φ.W w) _ (Φ.mem_full p) fun _ => exists_congr fun ξ => and_congr_left' (Φ.mem_full p ξ)

theorem exists_roofs (Φ : Faces 𝒜 τ χ X.h b η R) (pos : 0 ≤ X.h.1) (hη : ∀ l, 0 ≤ η l) (mem : ∀ i, seg (τ i) ∈ X.G) :
    ∃ (C : RamanujanBound.LenCat (Params s)) (N : _ ⥤ RamanujanBound.GrMod _ C), Roofs (fun i => unitLine 𝒜 X _ (mem i)) (fun D => χ (Chow.ch D.1)) 0 b η Φ.ρ Φ.roots N := by
  have poly (a : X.G) : ∀ᶠ d : ℕ in .atTop, IsPolytope (a + d • X.h).1 := by
    obtain ⟨n, p, -⟩ := X.mem_iff.1 a.2
    refine Filter.eventually_atTop.2 ⟨n, fun d l => ?_⟩
    obtain ⟨d, rfl⟩ := exists_add_of_le l
    rw [add_smul, ← add_assoc, add_comm a]; exact p.add (X.polytope.nsmul d)
  refine Transport.exists_roofs (Rk.comap (Both.right _ _)) (Φ.cube X) hη (fun v a => ?_) (Φ.good X 0 .zero) (fun a => (poly a).mono fun d p => ⟨?_, ?_⟩)
    (fun v a ξ ζ e => ?_) (fun i => Finset.disjoint_map _ |>.2 (Φ.disjoint i)) (fun j i l => ?_) (fun v i b e => Φ.exists_ratio X e _) fun i v w f st d l => ?_
  · obtain ⟨d, p⟩ := (poly a).exists
    refine ne_top_of_le_ne_top (Φ.size_eq v p ▸ Φ.finite v p) ?_
    exact (Gauge.top_bot_subtype ..).trans_le ((Gauge.mono_left _ (full_mono (le_add_of_nonneg_right (nsmul_nonneg pos d)))).trans (Gauge.top_bot_subtype ..).ge)
  · simpa only [zero_smul, add_zero] using Φ.good X _ p 0
  · refine Eq.trans (congrArg _ ((Φ.size_eq _ p).trans ?_)) (Φ.F.rank p)
    rw [← Rk.map_eq (LinearEquiv.funUnique _ Rᵐᵒᵖ (ℕ → R)).injective, Submodule.map_bot]
    exact congrArg (Rk · ⊥) (le_antisymm (Submodule.map_le_iff_le_comap.2 fun ξ m => Φ.le _ _ m default trivial) fun ξ m => ⟨_, Φ.corner p ξ m, rfl⟩)
  · exact Φ.val_injective X v a ((𝒜.unit.val_isUnit (X.x 0)).smul_left_cancel.1 ((Φ.val_form X ξ).symm.trans ((congrArg (Φ.val X v _) e).trans (Φ.val_form X ζ))))
  · simpa [roots, Φ.disjoint j] using Finset.card_le_card (Finset.union_subset (Φ.subset j i l true) (Φ.subset j i l false))
  rw [zero_add]
  have into := Φ.map_full (Φ.res st.le) (fun _ => Φ.restrict st.le) (d • X.h.1)
  exact (congrArg₂ (· + ·) (Φ.gauge_ker st.le (X.polytope.nsmul d) into) (Φ.gauge_range st.le (X.polytope.nsmul d) into)).trans_le (Φ.near st d l)

end Faces
end Grand.Transport
