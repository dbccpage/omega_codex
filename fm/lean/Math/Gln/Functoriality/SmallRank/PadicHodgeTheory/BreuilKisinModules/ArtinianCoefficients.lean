import Mathlib
import Gln.Functoriality.SmallRank.PadicHodgeTheory.PotentialDiagonalisability.Statements
section

open scoped Matrix

namespace BreuilKisin.ART
noncomputable section

theorem ex_avg {G : Type} [Group G] {H N : Subgroup G} [Finite (H ⧸ N.subgroupOf H)] :
    ∃ (m : ℕ) (τ : Fin m → G), m ≠ 0 ∧ (∀ i, τ i ∈ H) ∧ ∀ h ∈ H, ∃ e : Fin m ≃ Fin m, ∀ i,
      ∃ u ∈ H, u ∈ N ∧ h * τ i = τ (e i) * u := by
  obtain ⟨m, ⟨b⟩⟩ := Finite.exists_equiv_fin (H ⧸ N.subgroupOf H)
  refine ⟨m, fun i => ((b.symm i).out : H), (Fin.pos (b (1 : H))).ne', fun i => (b.symm i).out.2,
    fun h hh => ⟨(b.symm.trans (MulAction.toPerm (⟨h, hh⟩ : H))).trans b, fun i => ?_⟩⟩
  have : (((⟨h, hh⟩ : H) • b.symm i).out)⁻¹ * (⟨h, hh⟩ * (b.symm i).out) ∈ N.subgroupOf H := by
    refine QuotientGroup.eq.1 ?_
    rw [QuotientGroup.out_eq', ← smul_eq_mul, MulAction.Quotient.mk_smul_out]
  refine ⟨_, Subtype.coe_prop _, Subgroup.mem_subgroupOf.1 this, ?_⟩
  simp

section
variable {G T : Type} [Group G] [CommRing T] {H N : Subgroup G} {n m : ℕ} {τ : Fin m → G}
abbrev tw (σ : G → T →+* T) (a b : G → Matrix (Fin n) (Fin n) T) (g : G)
    (X : Matrix (Fin n) (Fin n) T) : Matrix (Fin n) (Fin n) T := a g * X.map (σ g) * b g
theorem tw_smul_sum_tw_eq (hτ : ∀ i, τ i ∈ H) (he : ∀ h ∈ H, ∃ e : Fin m ≃ Fin m, ∀ i,
      ∃ u ∈ H, u ∈ N ∧ h * τ i = τ (e i) * u) (σ : G → T →+* T)
    (hσ : ∀ g h x, σ (g * h) x = σ g (σ h x)) (a b : G → Matrix (Fin n) (Fin n) T)
    (ha : ∀ g ∈ H, ∀ h ∈ H, a (g * h) = a g * (a h).map (σ g))
    (hb : ∀ g ∈ H, ∀ h ∈ H, b (g * h) = (b h).map (σ g) * b g) (X : Matrix (Fin n) (Fin n) T)
    (hN : ∀ g ∈ H, g ∈ N → tw σ a b g X = X) (κ : T) (hκ : ∀ g, σ g κ = κ) (h : G) (hh : h ∈ H) :
    tw σ a b h (κ • ∑ i, tw σ a b (τ i) X) = κ • ∑ i, tw σ a b (τ i) X := by
  have k : ∀ g ∈ H, ∀ h ∈ H, ∀ Y, tw σ a b (g * h) Y = tw σ a b g (tw σ a b h Y) := fun g hg h hh Y => by
    have : Y.map (σ (g * h)) = (Y.map (σ h)).map (σ g) := Matrix.ext fun i j => hσ _ _ _
    simp only [tw, ha g hg h hh, hb g hg h hh, this, Matrix.map_mul, Matrix.mul_assoc]
  obtain ⟨e, he⟩ := he h hh
  have k2 : ∀ f : Fin m → Matrix (Fin n) (Fin n) T, (κ • ∑ i, f i).map (σ h) = κ • ∑ i, (f i).map (σ h) :=
    fun f => Matrix.ext fun i j => by simp [Matrix.sum_apply, hκ]
  rw [tw, k2, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sum, Matrix.sum_mul,
    ← e.sum_comp fun i => tw σ a b (τ i) X]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  obtain ⟨u, h1, h2, e⟩ := he i
  have := k h hh _ (hτ i) X
  rw [e, k _ (hτ _) _ h1, hN u h1 h2] at this
  exact this.symm
end

theorem ex_fun {F T : Type} [Field F] [CommRing T] (ι : F →+* T) (I : Ideal T) {x : T} (hx : x ∉ I) :
    ∃ l : T →+ T, (∀ k b, l (ι k * b) = ι k * l b) ∧ (∀ b, ∃ k, l b = ι k) ∧ l x = 1 ∧
      ∀ b ∈ I, l b = 0 := by
  let := ι.toAlgebra
  obtain ⟨g, h1, h2⟩ := LinearMap.exists_extend_of_notMem (0 : I.restrictScalars F →ₗ[F] F) hx 1
  refine ⟨ι.toAddMonoidHom.comp g.toAddMonoidHom, fun k b => ?_, fun b => ⟨_, rfl⟩, by simp [h2],
    fun b hb => ?_⟩
  · have := g.map_smul k b
    exact (congrArg ι this).trans (map_mul _ _ _)
  · have := LinearMap.congr_fun h1 ⟨b, hb⟩
    exact (congrArg ι this).trans (map_zero _)

variable {G R A A' T₀ T T' : Type} [Group G] [CommRing R] [CommRing A] [Algebra R A] [CommRing T₀]
  [CommRing A'] [Algebra R A'] [CommRing T] [CommRing T'] {d d' : ℕ}
structure TensorByCoordinates (e : Module.Basis (Fin d) R A) (z : R →+* T₀) (σ₀ : G → T₀ →+* T₀) (T : Type)
    [CommRing T] where
  a : A →+* T
  j : T₀ →+* T
  σ : G → T →+* T
  alg : ∀ s, a (algebraMap _ _ s) = j (z s)
  bij : Function.Bijective fun b : Fin d → T₀ => ∑ i, a (e i) * j (b i)
  σa : ∀ g x, σ g (a x) = a x
  σj : ∀ g b, σ g (j b) = j (σ₀ g b)
  mul : ∀ g h x, σ (g * h) x = σ g (σ h x)
variable {e : Module.Basis (Fin d) R A} {e' : Module.Basis (Fin d') R A'} {z : R →+* T₀}
  {σ₀ : G → T₀ →+* T₀}
namespace TensorByCoordinates
variable (X : TensorByCoordinates e z σ₀ T) (X' : TensorByCoordinates e' z σ₀ T')
def co : (Fin d → T₀) ≃+ T := AddEquiv.ofBijective
  (AddMonoidHom.mk' (fun b : Fin d → T₀ => ∑ i, X.a (e i) * X.j (b i)) fun b b' => by
    simp [mul_add, Finset.sum_add_distrib]) X.bij
theorem co_eq (b) : X.co b = ∑ i, X.a (e i) * X.j (b i) := rfl
theorem co_pure (x b) : X.a x * X.j b = X.co fun i => z (e.repr x i) * b := by
  conv_lhs => rw [← e.sum_repr x]
  simp only [co_eq, map_sum, Finset.sum_mul, Algebra.smul_def, map_mul, X.alg]
  exact Finset.sum_congr rfl fun i _ => by ring
theorem co_smul (s b) : X.co (s • b) = X.j s * X.co b := by
  simp only [co_eq, Finset.mul_sum, Pi.smul_apply, smul_eq_mul, map_mul]
  exact Finset.sum_congr rfl fun i _ => by ring
theorem co_σ (g b) : X.σ g (X.co b) = X.co (σ₀ g ∘ b) := by
  simp [co_eq, X.σa, X.σj]
theorem ext {V : Type} [AddCommGroup V] {f g : T →+ V} (h : ∀ x b, f (X.a x * X.j b) = g (X.a x * X.j b))
    (t : T) : f t = g t := by
  obtain ⟨b, rfl⟩ := X.co.surjective t
  simp [co_eq, h]
def ex (l : T₀ →+ T₀) : T →+ T :=
  X.co.toAddMonoidHom.comp ((l.compLeft _).comp X.co.symm.toAddMonoidHom)
theorem ex_co (l : T₀ →+ T₀) (b) : X.ex l (X.co b) = X.co (l ∘ b) := by
  simp [ex]; rfl
variable {l : T₀ →+ T₀} (hl : ∀ s b, l (z s * b) = z s * l b)
include hl
theorem ex_pure (x b) : X.ex l (X.a x * X.j b) = X.a x * X.j (l b) := by
  rw [co_pure, ex_co, co_pure]; congr 1; funext i; exact hl _ _
theorem ex_lin {S : Set T} (hS : ∀ s ∈ S, ∃ x k, s = X.a x * X.j k ∧ ∀ b, l (k * b) = k * l b) {s}
    (hs : s ∈ AddSubgroup.closure S) (t) : X.ex l (s * t) = s * X.ex l t := by
  induction hs using AddSubgroup.closure_induction with
  | mem s hs =>
    obtain ⟨x, k, rfl, h⟩ := hS s hs
    refine X.ext (f := (X.ex l).comp (AddMonoidHom.mulLeft _)) (g := (AddMonoidHom.mulLeft _).comp (X.ex l))
      (fun x' b => ?_) t
    simp only [AddMonoidHom.comp_apply, AddMonoidHom.coe_mulLeft]
    rw [mul_mul_mul_comm, ← map_mul, ← map_mul, ex_pure X hl, ex_pure X hl, h, map_mul, map_mul]
    ring
  | zero => simp
  | add a b _ _ h h' => simp [add_mul, h, h']
  | neg a _ h => simp [h]
omit hl in
theorem ex_fix {g : G} (h : ∀ b, σ₀ g (l b) = l b) (t) : X.σ g (X.ex l t) = X.ex l t := by
  obtain ⟨b, rfl⟩ := X.co.surjective t
  rw [ex_co, co_σ]; congr 1; funext i; exact h _
omit hl in
def IsTensorOneMorphism (x : A →+* A') (f : T →+* T') : Prop := (∀ a, f (X.a a) = X'.a (x a)) ∧ ∀ b, f (X.j b) = X'.j b
variable {X X'} {x : A →+* A'} {f : T →+* T'}
theorem IsTensorOneMorphism.ex (h : IsTensorOneMorphism X X' x f) (t) : f (X.ex l t) = X'.ex l (f t) :=
  X.ext (f := f.toAddMonoidHom.comp (X.ex l)) (g := (X'.ex l).comp f.toAddMonoidHom)
    (fun x' b => by simp [ex_pure _ hl, h.1, h.2]) t
omit hl
theorem IsTensorOneMorphism.σ (h : IsTensorOneMorphism X X' x f) (g t) : f (X.σ g t) = X'.σ g (f t) :=
  X.ext (f := (f.comp (X.σ g)).toAddMonoidHom) (g := ((X'.σ g).comp f).toAddMonoidHom)
    (fun x' b => by simp [h.1, h.2, σa, σj]) t
variable {o : A' →+* A} {s : T' →+* T}
theorem IsTensorOneMorphism.sec (h : IsTensorOneMorphism X X' x f) (h' : IsTensorOneMorphism X' X o s) (e : ∀ a, x (o a) = a) (t) : f (s t) = t :=
  X'.ext (f := (f.comp s).toAddMonoidHom) (g := .id _)
    (fun x' b => by simp [h.1, h.2, h'.1, h'.2, e]) t
theorem IsTensorOneMorphism.ker (h : IsTensorOneMorphism X X' x f) (h' : IsTensorOneMorphism X' X o s) {t} (h0 : f t = 0) :
    t = ∑ i, X.a (e i - o (x (e i))) * X.j (X.co.symm t i) := by
  obtain ⟨b, rfl⟩ := X.co.surjective t
  have := congrArg s h0
  simp only [co_eq, map_sum, map_mul, h.1, h.2, h'.1, h'.2, map_zero] at this
  simp only [AddEquiv.symm_apply_apply, map_sub, sub_mul, Finset.sum_sub_distrib, this, sub_zero]
  rfl
theorem IsTensorOneMorphism.nil (h : IsTensorOneMorphism X X' x f) (h' : IsTensorOneMorphism X' X o s) (e : ∀ a, x (o a) = a)
    (hn : ∀ a, x a = 0 → IsNilpotent a) {t} (h0 : f t = 0) : IsNilpotent t := by
  rw [h.ker h' h0]
  exact isNilpotent_sum fun i _ => (Commute.all _ _).isNilpotent_mul_right
    ((hn _ (by simp [e])).map _)
theorem fix {g : G} {t} (h : X.σ g t = t) (i) : σ₀ g (X.co.symm t i) = X.co.symm t i := by
  obtain ⟨b, rfl⟩ := X.co.surjective t
  rw [co_σ] at h
  rw [AddEquiv.symm_apply_apply]
  exact congrFun (X.co.injective h) i
end TensorByCoordinates

theorem lift_inv {n : ℕ} {f : T →+* T'} {s : T' →+* T} (e : ∀ t, f (s t) = t)
    (hn : ∀ t, f t = 0 → IsNilpotent t) (P : Matrix (Fin n) (Fin n) T) (Q : Matrix (Fin n) (Fin n) T')
    (t : T') (h : P.map f * Q = t • (1 : Matrix (Fin n) (Fin n) T')) :
    ∃ (k : ℕ) (Q' : Matrix (Fin n) (Fin n) T), P * Q' = s t ^ k • (1 : Matrix (Fin n) (Fin n) T) := by
  obtain ⟨k, hk⟩ := hn (s t ^ n - (P * Q.map s).det) (by
    have : (Q.map s).map f = Q := Matrix.ext fun i j => e _
    rw [map_sub, RingHom.map_det, RingHom.mapMatrix_apply, Matrix.map_mul, this, h]
    simp [e])
  obtain ⟨v, hv⟩ := sub_dvd_pow_sub_pow (s t ^ n) (s t ^ n - (P * Q.map s).det) k
  refine ⟨n * k, v • (Q.map s * (P * Q.map s).adjugate), ?_⟩
  rw [hk, sub_zero, sub_sub_cancel] at hv
  rw [Matrix.mul_smul, ← Matrix.mul_assoc, Matrix.mul_adjugate, smul_smul, pow_mul, hv, mul_comm]
theorem lift_gl {n : ℕ} {f : T →+* T'} {s : T' →+* T} (e : ∀ t, f (s t) = t)
    (hn : ∀ t, f t = 0 → IsNilpotent t) (P : Matrix (Fin n) (Fin n) T) (Q : GL (Fin n) T')
    (h : P.map f = Q.val) : ∃ u : GL (Fin n) T, u.val = P := by
  obtain ⟨k, Q', h⟩ := lift_inv e hn P Q⁻¹.val 1 (by simp [h])
  rw [map_one, one_pow, one_smul] at h
  exact ⟨⟨P, Q', h, mul_eq_one_comm.1 h⟩, rfl⟩
end
end BreuilKisin.ART
end
section

open scoped Matrix
open Matrix.GeneralLinearGroup

namespace BreuilKisin.ART
noncomputable section
variable {G R A A' T₀ T T' : Type} [Group G] [CommRing R] [CommRing A] [Algebra R A] [CommRing T₀]
  [CommRing A'] [Algebra R A'] [CommRing T] [CommRing T'] {d d' n : ℕ}
  {e : Module.Basis (Fin d) R A} {e' : Module.Basis (Fin d') R A'} {z : R →+* T₀}
  {σ₀ : G → T₀ →+* T₀} {X : TensorByCoordinates e z σ₀ T} {X' : TensorByCoordinates e' z σ₀ T'} {x : A →+* A'} {f : T →+* T'}
  {o : A' →+* A} {s : T' →+* T} {H N : Subgroup G}

theorem ringHom_fixes_inv_natCast {m : ℕ} {κ : T} (h : κ * m = 1) (σ : T →+* T) : σ κ = κ := by
  have := congrArg σ h
  rw [map_mul, map_natCast, map_one] at this
  linear_combination κ * this - σ κ * h
theorem ksum {m : ℕ} {κ : T} (h : κ * m = 1) (Y : Matrix (Fin n) (Fin n) T) : κ • ∑ _i : Fin m, Y = Y := by
  rw [Finset.sum_const, Finset.card_fin, ← Nat.cast_smul_eq_nsmul T, smul_smul, h, one_smul]
theorem matrix_map_smul_sum {m : ℕ} (f : T →+* T') (κ : T) (Y : Fin m → Matrix (Fin n) (Fin n) T) :
    (κ • ∑ i, Y i).map f = f κ • ∑ i, (Y i).map f := Matrix.ext fun i j => by simp [Matrix.sum_apply]
def Coc (H : Subgroup G) (σ : G → T →+* T) (r : G → GL (Fin n) T) : Prop :=
  ∀ g ∈ H, ∀ h ∈ H, r (g * h) = r g * map (σ g) (r h)
theorem Coc.inv {σ : G → T →+* T} {r : G → GL (Fin n) T} (h : Coc H σ r) : ∀ g ∈ H, ∀ k ∈ H,
    (r (g * k))⁻¹.val = (r k)⁻¹.val.map (σ g) * (r g)⁻¹.val := fun g hg k hk => by
  rw [h g hg k hk, mul_inv_rev, ← map_inv]; rfl
theorem Coc.map {r : G → GL (Fin n) T'} (h : Coc H X'.σ r) (hs : TensorByCoordinates.IsTensorOneMorphism X' X o s) :
    Coc H X.σ fun g => map s (r g) := fun g hg k hk => by
  simp only [h g hg k hk, map_mul]
  congr 1; ext i j; exact hs.σ _ _

theorem exists_average_map_eq_mem_submodule [Finite (H ⧸ N.subgroupOf H)] (hu : ∀ m : ℕ, m ≠ 0 → IsUnit (m : T'))
    (hf : TensorByCoordinates.IsTensorOneMorphism X X' x f) (hs : TensorByCoordinates.IsTensorOneMorphism X' X o s) (xo : ∀ a, x (o a) = a)
    {a : G → GL (Fin n) T} (ha : Coc H X.σ a) {r : G → GL (Fin n) T'} (hr : Coc H X'.σ r)
    (P : Matrix (Fin n) (Fin n) T) (hN : ∀ g ∈ H, g ∈ N → (a g).val * P.map (X.σ g) = P ∧ r g = 1)
    (h0 : ∀ g ∈ H, (a g).val.map f * (P.map f).map (X'.σ g) = P.map f * (r g).val) :
    ∃ Y : Matrix (Fin n) (Fin n) T, (∀ g ∈ H, (a g).val * Y.map (X.σ g) = Y * (r g).val.map s) ∧
      Y.map f = P.map f ∧ ∀ S : Submodule T (Matrix (Fin n) (Fin n) T),
        (∀ g ∈ H, (a g).val * P.map (X.σ g) * (map s (r g))⁻¹.val ∈ S) → Y ∈ S := by
  obtain ⟨m, τ, h1, h2, h3⟩ := ex_avg (H := H) (N := N)
  obtain ⟨κ, hκ⟩ := (hu m h1).exists_left_inv
  have hκ' : s κ * m = 1 := by simpa using congrArg s hκ
  refine ⟨s κ • ∑ i, tw X.σ (fun g => (a g).val) (fun g => (map s (r g))⁻¹.val) (τ i) P,
    fun g hg => ?_, ?_, fun S hS => S.smul_mem _ (S.sum_mem fun i _ => hS _ (h2 i))⟩
  · exact (Units.mul_inv_eq_iff_eq_mul (map s (r g))).1 (tw_smul_sum_tw_eq h2 h3 X.σ X.mul (fun g => (a g).val)
      (fun g => (map s (r g))⁻¹.val)
      (fun g hg k hk => congrArg Units.val (ha g hg k hk)) (hr.map hs).inv P
      (fun g hg hn => by simp [tw, hN g hg hn]) _ (fun g => ringHom_fixes_inv_natCast hκ' _) g hg)
  · rw [matrix_map_smul_sum, hf.sec hs xo, ← ksum hκ (P.map f)]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    have e1 : (map s (r (τ i)))⁻¹.val.map f = (r (τ i))⁻¹.val := by
      rw [← map_inv]; exact Matrix.ext fun i j => hf.sec hs xo _
    have e2 : (P.map (X.σ (τ i))).map f = (P.map f).map (X'.σ (τ i)) := Matrix.ext fun i j => hf.σ _ _
    simp only [tw, Matrix.map_mul]
    rw [e1, e2, h0 _ (h2 i), Units.mul_inv_cancel_right]

theorem dec [Finite (H ⧸ N.subgroupOf H)] (hu : ∀ m : ℕ, m ≠ 0 → IsUnit (m : T'))
    (hf : TensorByCoordinates.IsTensorOneMorphism X X' x f) (hs : TensorByCoordinates.IsTensorOneMorphism X' X o s) {r : G → GL (Fin n) T'} (hr : Coc H X'.σ r)
    (hN : ∀ g ∈ H, g ∈ N → r g = 1) (η : Matrix (Fin n) (Fin n) T) (h0 : η.map f = 0)
    (h1 : ∀ g ∈ H, (r g).val.map s * η.map (X.σ g) = η * (r g).val.map s) :
    ∃ w : Fin d → Matrix (Fin n) (Fin n) T',
      (∀ i, ∀ g ∈ H, (r g).val * (w i).map (X'.σ g) = w i * (r g).val) ∧
      η = ∑ i, X.a (e i - o (x (e i))) • (w i).map s := by
  obtain ⟨m, τ, m0, h2, h3⟩ := ex_avg (H := H) (N := N)
  obtain ⟨κ, hκ⟩ := (hu m m0).exists_left_inv
  have hκ' : s κ * m = 1 := by simpa using congrArg s hκ
  let w : Fin d → Matrix (Fin n) (Fin n) T' := fun i => .of fun k l => X'.j (X.co.symm (η k l) i)
  have e1 : η = ∑ i, X.a (e i - o (x (e i))) • (w i).map s := Matrix.ext fun k l => by
    rw [hf.ker hs (congrFun (congrFun h0 k) l)]
    simp [Matrix.sum_apply, w, hs.2]
  refine ⟨fun i => κ • ∑ k, tw X'.σ (fun g => (r g).val) (fun g => (r g)⁻¹.val) (τ k) (w i),
    fun i g hg => ?_, ?_⟩
  · refine (Units.mul_inv_eq_iff_eq_mul (r g)).1 (tw_smul_sum_tw_eq h2 h3 X'.σ X'.mul (fun g => (r g).val)
      (fun g => (r g)⁻¹.val)
      (fun g hg k hk => congrArg Units.val (hr g hg k hk)) hr.inv (w i)
      (fun g hg hn => ?_) _ (fun g => ringHom_fixes_inv_natCast hκ _) g hg)
    have := h1 g hg
    simp only [hN g hg hn, Units.val_one, Matrix.map_one _ (map_zero _) (map_one _), one_mul, mul_one] at this
    simp only [tw, hN g hg hn, inv_one, Units.val_one, one_mul, mul_one]
    ext k l
    simp only [w, Matrix.map_apply, Matrix.of_apply, X'.σj]
    rw [X.fix (congrFun (congrFun this k) l)]
  · simp only [matrix_map_smul_sum, smul_comm _ (s κ), ← Finset.smul_sum]
    simp only [Finset.smul_sum]
    rw [Finset.sum_comm]
    simp only [← Finset.smul_sum (r := s κ)]
    rw [← ksum hκ' η]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    have e2 : η.map (X.σ (τ k)) = ∑ i, X.a (e i - o (x (e i))) • ((w i).map (X'.σ (τ k))).map s := by
      conv_lhs => rw [e1]
      ext a b
      simp only [Matrix.map_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, map_sum, map_mul,
        X.σa, hs.σ]
    have e3 := (Units.mul_inv_eq_iff_eq_mul (map s (r (τ k)))).2 (h1 _ (h2 k))
    rw [← e3, e2, Matrix.mul_sum, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← map_inv]
    simp only [tw, Matrix.map_mul, Matrix.mul_smul, Matrix.smul_mul]
    rfl

theorem exists_mulVec_comp_eq_pow_smul {m c i : ℕ} {ξ : T₀} (hξ : ξ ∈ nonZeroDivisors T₀) (l : T₀ →+ T₀)
    (l0 : ∀ b, l (ξ ^ (c + 1) * b) = 0) (P : Matrix (Fin m) (Fin m) T₀) (γ M : GL (Fin m) T₀)
    (lam : Fin m → ℕ) (hγ : ∀ i j b, l (γ.val i j * b) = γ.val i j * l b)
    (h : P * γ.val = M.val * Matrix.diagonal fun k => ξ ^ lam k) (v w : Fin m → T₀)
    (hv : P *ᵥ v = ξ ^ (c + i) • w) : ∃ w', P *ᵥ (l ∘ v) = ξ ^ i • w' := by
  obtain ⟨u, rfl⟩ : ∃ u, v = γ.val *ᵥ u := ⟨γ⁻¹.val *ᵥ v, by simp⟩
  have e1 : l ∘ (γ.val *ᵥ u) = γ.val *ᵥ (l ∘ u) := funext fun k => by
    simp [Matrix.mulVec, dotProduct, hγ]
  have e2 := congrArg (M⁻¹.val *ᵥ ·) hv
  simp only [Matrix.mulVec_mulVec, h, Units.inv_mul_cancel_left, Matrix.mulVec_smul] at e2
  have : ∀ k, ξ ^ i ∣ ξ ^ lam k * l (u k) := fun k => by
    by_cases hk : i ≤ lam k
    · exact (pow_dvd_pow _ hk).mul_right _
    · obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_lt (not_le.1 hk)
      have := congrFun e2 k
      rw [Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul] at this
      have : u k = ξ ^ (c + 1) * (ξ ^ q * (M⁻¹.val *ᵥ w) k) :=
        (mul_cancel_left_mem_nonZeroDivisors (pow_mem hξ (lam k))).1 (by rw [this]; ring)
      rw [this, l0, mul_zero]; exact dvd_zero _
  choose w' hw using this
  refine ⟨M.val *ᵥ w', ?_⟩
  rw [e1, Matrix.mulVec_mulVec, h, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_smul]
  congr 1; funext k
  rw [Matrix.mulVec_diagonal]; exact hw k

variable (X) in
theorem ex_res (n : ℕ) : ∃ (c : (Fin n → T) ≃+ (Fin (n * d) → T₀))
    (ρ : Matrix (Fin n) (Fin n) T →+* Matrix (Fin (n * d)) (Fin (n * d)) T₀),
    (∀ P v, ρ P *ᵥ c v = c (P *ᵥ v)) ∧ (∀ b v, c (X.j b • v) = b • c v) ∧
    (∀ l v, c (X.ex l ∘ v) = l ∘ c v) ∧ ∀ P g, ρ (P.map (X.σ g)) = (ρ P).map (σ₀ g) := by
  let := X.j.toAlgebra
  let c₀ : T ≃ₗ[T₀] (Fin d → T₀) := (AddEquiv.toLinearEquiv X.co X.co_smul).symm
  let c : (Fin n → T) ≃ₗ[T₀] (Fin (n * d) → T₀) := ((LinearEquiv.piCongrRight fun _ => c₀).trans
    (LinearEquiv.curry T₀ T₀ _ _).symm).trans (LinearEquiv.funCongrLeft T₀ T₀ finProdFinEquiv.symm)
  have hc : ∀ v a, c v a = X.co.symm (v (finProdFinEquiv.symm a).1) (finProdFinEquiv.symm a).2 :=
    fun _ _ => rfl
  let ρ (P : Matrix (Fin n) (Fin n) T) := LinearMap.toMatrix'
    (c.toLinearMap ∘ₗ (P.mulVecLin.restrictScalars T₀) ∘ₗ c.symm.toLinearMap)
  have h1 : ∀ P v, ρ P *ᵥ c v = c (P *ᵥ v) := fun P v => by simp [ρ]
  have ext : ∀ P Q : Matrix (Fin (n * d)) (Fin (n * d)) T₀, (∀ v, P *ᵥ c v = Q *ᵥ c v) → P = Q :=
    fun P Q h => Matrix.ext_of_mulVec_single fun i => by simpa using h (c.symm (Pi.single i 1))
  have cσ : ∀ g v, c (X.σ g ∘ v) = σ₀ g ∘ c v := fun g v => funext fun a => by
    simp only [hc, Function.comp_apply]
    obtain ⟨b, hb⟩ := X.co.surjective (v (finProdFinEquiv.symm a).1)
    rw [← hb, X.co_σ]; simp
  refine ⟨c.toAddEquiv, ⟨⟨⟨ρ, ext _ _ fun v => by simp [h1]⟩, fun P Q => ext _ _ fun v => by
    simp [h1, ← Matrix.mulVec_mulVec]⟩, ext _ _ fun v => by simp [h1], fun P Q => ext _ _ fun v => by
    simp [h1, Matrix.add_mulVec]⟩, h1, fun b v => c.map_smul b v, fun l v => funext fun a => ?_,
    fun P g => Matrix.ext_of_mulVec_single fun i => ?_⟩
  · change c _ a = l (c _ a)
    simp only [hc, Function.comp_apply]
    obtain ⟨b, hb⟩ := X.co.surjective (v (finProdFinEquiv.symm a).1)
    rw [← hb, X.ex_co]; simp
  · obtain ⟨v, hv⟩ := c.surjective (Pi.single i 1)
    have e1 : σ₀ g ∘ Pi.single i (1 : T₀) = Pi.single i 1 := funext fun k => by
      by_cases h : k = i <;> simp [h]
    change ρ _ *ᵥ _ = (ρ P).map _ *ᵥ _
    have e2 : ∀ {k : ℕ} {S : Type} [CommRing S] (f : S →+* S) (P : Matrix (Fin k) (Fin k) S) v,
        P.map f *ᵥ (f ∘ v) = f ∘ (P *ᵥ v) := fun f P v => funext fun k => (f.map_mulVec P v k).symm
    rw [← e1, e2, ← hv, h1, ← cσ, h1, ← cσ, e2]

theorem fil {c c' : ℕ} {ξ : T₀} (hξ : ξ ∈ nonZeroDivisors T₀) (l : T₀ →+ T₀)
    (l0 : ∀ b, l (ξ ^ (c + 1) * b) = 0)
    (core : ∀ (m : ℕ) (P Q : Matrix (Fin m) (Fin m) T₀), P * Q = ξ ^ c' • (1 : Matrix _ _ _) →
      (∀ g ∈ N, ∃ r : GL (Fin m) T₀, r.val * P.map (σ₀ g) = P) → ∃ (γ M : GL (Fin m) T₀)
        (lam : Fin m → ℕ), (∀ i j b, l (γ.val i j * b) = γ.val i j * l b) ∧
        P * γ.val = M.val * Matrix.diagonal fun k => ξ ^ lam k)
    (P Q : Matrix (Fin n) (Fin n) T) (h : P * Q = X.j ξ ^ c' • (1 : Matrix _ _ _))
    (hr : ∀ g ∈ N, ∃ r : GL (Fin n) T, r.val * P.map (X.σ g) = P) (i : ℕ) (v w : Fin n → T)
    (hv : P *ᵥ v = X.j ξ ^ (c + i) • w) : ∃ w', P *ᵥ (X.ex l ∘ v) = X.j ξ ^ i • w' := by
  obtain ⟨k, ρ, h1, h2, h3, h4⟩ := ex_res X n
  obtain ⟨γ, M, lam, g1, g2⟩ := core _ (ρ P) (ρ Q) (Matrix.ext_of_mulVec_single fun i => by
      obtain ⟨v, hv⟩ := k.surjective (Pi.single i 1)
      rw [← hv, ← map_mul, h1, h, Matrix.smul_mulVec, Matrix.smul_mulVec, ← map_pow, h2]; simp)
    fun g hg => by
      obtain ⟨r, hr⟩ := hr g hg
      exact ⟨Units.map ρ.toMonoidHom r, by rw [← h4]; exact (map_mul ρ _ _).symm.trans (congrArg ρ hr)⟩
  obtain ⟨w', hw⟩ := exists_mulVec_comp_eq_pow_smul (i := i) hξ l l0 _ γ M lam g1 g2 (k v) (k w) (by rw [h1, hv, ← map_pow, h2])
  obtain ⟨w', rfl⟩ := k.surjective w'
  exact ⟨w', k.injective (by rw [← h1, h3, hw, ← map_pow, h2])⟩

theorem liftγ {J : Type} [Fintype J] {c : ℕ} {ξ t : T} {t' : T'} (ht : ξ ∣ t) (ft : f t = t')
    (ht' : t' ∈ nonZeroDivisors T') (Λ : T →+ T) (Λ' : T' →+ T') (hΛ : ∀ y, f (Λ y) = Λ' (f y))
    (Λ1 : Λ' (t' ^ c) = 1) (fs : ∀ y, f (s y) = y) (P Q : Matrix (Fin n) (Fin n) T)
    (h : P * Q = t ^ c • (1 : Matrix _ _ _)) (γ M : GL (Fin n) T') (ε : J → T)
    (hε : CompleteOrthogonalIdempotents ε) (lam : J → Fin n → ℕ)
    (lat : (P.map f * γ.val).map s = M.val.map s * Matrix.diagonal fun l => ∑ σ, ε σ * ξ ^ lam σ l)
    (l1 : ∀ σ y, Λ (ε σ * y) = ε σ * Λ y) (l2 : ∀ i j y, Λ (s (γ.val i j) * y) = s (γ.val i j) * Λ y)
    (hF : ∀ i v w, P *ᵥ v = ξ ^ (c + i) • w → ∃ w', P *ᵥ (Λ ∘ v) = ξ ^ i • w') :
    ((Q * (P.map f).map s).map Λ).map f = 1 ∧
      ∃ Y, P * (Q * (P.map f).map s).map Λ = Y * (P.map f).map s := by
  have hf : P.map f * Q.map f = t' ^ c • (1 : Matrix _ _ _) := by
    rw [← Matrix.map_mul, h, PadicHodge.map_smul_one, map_pow, ft, Matrix.map_one _ (map_zero _) (map_one _)]
  constructor
  · have : (Q * (P.map f).map s).map f = t' ^ c • (1 : Matrix _ _ _) := by
      rw [Matrix.map_mul, ← PadicHodge.mul_comm_of_smul (pow_mem ht' c) hf]
      congr 1; ext i j; exact fs _
    ext i j
    have := congrFun (congrFun this i) j
    rw [Matrix.map_apply] at this
    rw [Matrix.map_apply, Matrix.map_apply, hΛ, this]
    by_cases e : i = j <;> simp [e, Λ1, Matrix.one_apply]
  set Z := Q * (P.map f).map s
  have e1 : Z.map Λ * γ.val.map s = (Z * γ.val.map s).map Λ := Matrix.ext fun i j => by
    simp [Matrix.mul_apply, mul_comm, l2]
  have e2 : P * (Z * γ.val.map s) =
      t ^ c • (M.val.map s * Matrix.diagonal fun l => ∑ σ, ε σ * ξ ^ lam σ l) := by
    rw [← lat, Matrix.map_mul, ← Matrix.mul_assoc, ← Matrix.mul_assoc, h]; simp
  obtain ⟨u, rfl⟩ := ht
  have : ∀ σ l, ∃ w' : Fin n → T, ∀ k, ε σ * (P * (Z * γ.val.map s).map Λ) k l = ξ ^ lam σ l * w' k :=
    fun σ l => by
    obtain ⟨w', hw⟩ := hF (lam σ l) (fun k => ε σ * (Z * γ.val.map s) k l)
      (fun k => u ^ c * ε σ * s (M.val k l)) (funext fun k => by
        have a1 := congrFun (congrFun e2 k) l
        have a2 : ε σ * ∑ σ, ε σ * ξ ^ lam σ l = ε σ * ξ ^ lam σ l := by
          classical
          rw [Finset.mul_sum, Finset.sum_eq_single σ (fun b _ hb => by
            rw [← mul_assoc, hε.ortho hb.symm, zero_mul]) (by simp), ← mul_assoc, (hε.idem σ).eq]
        rw [Matrix.smul_apply, Matrix.mul_diagonal, Matrix.mul_apply] at a1
        simp only [Matrix.mulVec, dotProduct, mul_left_comm _ (ε σ), ← Finset.mul_sum, a1,
          Pi.smul_apply, smul_eq_mul, Matrix.map_apply]
        linear_combination (ξ * u) ^ c * s (M.val k l) * a2)
    refine ⟨w', fun k => Eq.trans ?_ (congrFun hw k)⟩
    simp only [Matrix.mulVec, dotProduct, Function.comp_apply, l1, Matrix.mul_apply (M := P),
      Finset.mul_sum, Matrix.map_apply, mul_left_comm]
  choose w hw using this
  have e3 : P * (Z * γ.val.map s).map Λ = (Matrix.of fun k l => ∑ σ, ε σ * w σ l k) *
      Matrix.diagonal fun l => ∑ σ, ε σ * ξ ^ lam σ l := Matrix.ext fun k l => by
    rw [Matrix.mul_diagonal, Matrix.of_apply, PadicHodge.idem_mul hε,
      ← one_mul ((P * (Z * γ.val.map s).map Λ) k l), ← hε.complete, Finset.sum_mul]
    refine Finset.sum_congr rfl fun σ _ => ?_
    linear_combination ε σ * hw σ l k - (P * (Z * γ.val.map s).map Λ) k l * (hε.idem σ).eq
  refine ⟨(Matrix.of fun k l => ∑ σ, ε σ * w σ l k) * (map s M)⁻¹.val, (map s γ).mul_left_inj.1 ?_⟩
  change _ * γ.val.map s = _ * γ.val.map s
  rw [Matrix.mul_assoc, e1, e3, Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.map_mul, lat]
  exact congrArg _ ((map s M).inv_mul_cancel_left _).symm
end
end BreuilKisin.ART
end
section

open scoped Matrix
open PadicHodge PadicHodge.Ab

namespace BreuilKisin.DeformedFamilies
structure FilteredPeriodPair (B D : Type) [CommRing B] [CommRing D] extends Ab B D where
  t : B
  FMulMem : ∀ {a b x y}, x ∈ F a → y ∈ F b → x * y ∈ F (a + b)
  Fil_exhaustive : ∀ x, ∃ a, x ∈ F a
  t_nzd : t ∈ nonZeroDivisors B
  pi_mem_nonZeroDivisors : π ∈ nonZeroDivisors B
  φt : φ t = π * t
  ιt : ξ ∣ ι t
  surj : ∀ h, ∃ c : ℕ, ∀ a, ∀ b ∈ F a, ∃ w ∈ F (a - c), ξ ^ h ∣ ι w ∧ φ w - π ^ h * w = b
  tdiv : ∀ h, ∃ c : ℕ, ∀ a y, t ^ h * y ∈ F a → y ∈ F (a - c)
  tcrit : ∀ h b, (∀ m, ξ ^ h ∣ ι (φ^[m] b)) → t ^ h ∣ b

namespace FilteredPeriodPair
variable {B D : Type} [CommRing B] [CommRing D] (S : FilteredPeriodPair B D) {n : ℕ}
theorem mul {a b} {X Y : Matrix (Fin n) (Fin n) B} (hX : S.HasEntriesInFiltration a X) (hY : S.HasEntriesInFiltration b Y) :
    S.HasEntriesInFiltration (a + b) (X * Y) := fun i j => by
  rw [Matrix.mul_apply]; exact sum_mem fun k _ => S.FMulMem (hX i k) (hY k j)
theorem mono {a b} {X : Matrix (Fin n) (Fin n) B} (hX : S.HasEntriesInFiltration b X) (h' : a ≤ b) :
    S.HasEntriesInFiltration a X := fun i j => S.Fmono h' (hX i j)
theorem add {a} {X Y : Matrix (Fin n) (Fin n) B} (hX : S.HasEntriesInFiltration a X) (hY : S.HasEntriesInFiltration a Y) :
    S.HasEntriesInFiltration a (X + Y) := fun i j => add_mem (hX i j) (hY i j)
theorem sub {a} {X Y : Matrix (Fin n) (Fin n) B} (hX : S.HasEntriesInFiltration a X) (hY : S.HasEntriesInFiltration a Y) :
    S.HasEntriesInFiltration a (X - Y) := fun i j => sub_mem (hX i j) (hY i j)
theorem phi {a} {X : Matrix (Fin n) (Fin n) B} (hX : S.HasEntriesInFiltration a X) :
    S.HasEntriesInFiltration a (X.map S.φ) := fun i j => S.φF (hX i j)
theorem pi {a} {X : Matrix (Fin n) (Fin n) B} (hX : S.HasEntriesInFiltration a X) (c : ℕ) :
    S.HasEntriesInFiltration a (S.π ^ c • X) := by
  induction c with
  | zero => simpa using hX
  | succ c ih => intro i j; rw [pow_succ', ← smul_smul]; exact S.πF (ih i j)
theorem exists_matrix_filtration_level (X : Matrix (Fin n) (Fin n) B) : ∃ a, S.HasEntriesInFiltration a X := by
  choose a ha using fun i j => S.Fil_exhaustive (X i j)
  obtain ⟨b, hb⟩ := (Set.finite_range fun x : Fin n × Fin n => a x.1 x.2).bddBelow
  exact ⟨b, fun i j => S.Fmono (hb ⟨(i, j), rfl⟩) (ha i j)⟩
theorem t_iter (m : ℕ) : S.t ∣ S.φ^[m] S.t := by
  induction m with
  | zero => rfl
  | succ m ih =>
    obtain ⟨s, hs⟩ := ih
    rw [Function.iterate_succ_apply', hs, map_mul, S.φt]
    exact ⟨S.π * S.φ s, by ring⟩

theorem step (c : ℕ) (P Q : Matrix (Fin n) (Fin n) B) (A : GL (Fin n) B) (hPQ : P * Q = S.t ^ c • 1)
    (hA : A.val * Q.map S.φ = S.π ^ c • Q) : ∃ C : ℤ, ∀ a b y, S.HasEntriesInFiltration a b → S.HasEntriesInLattice c a y →
      ∃ z v, S.HasEntriesInFiltration (a - C) z ∧ A.val * z.map S.φ = S.π ^ c • z + b ∧
        P.map S.ι * (z.map S.ι + y) = S.ξ ^ c • v := by
  obtain ⟨c1, h1⟩ := S.surj c
  obtain ⟨c2, h2⟩ := S.fs1 c
  obtain ⟨c3, h3⟩ := S.tdiv c
  obtain ⟨bP, hP⟩ := S.exists_matrix_filtration_level P
  obtain ⟨bQ, hQ⟩ := S.exists_matrix_filtration_level Q
  obtain ⟨gP, gP'⟩ := exists_hasEntriesInLattice (S := S.toAb) c (P.map S.ι)
  have hQP := mul_comm_of_smul (pow_mem S.t_nzd c) hPQ
  refine ⟨c3 - bQ - min (bP - c1) (gP - c2), fun a b y hb hy => ?_⟩
  choose w w1 w2 w3 using fun i j => h1 _ _ (S.mul hP hb i j)
  choose N n1 n2 n3 using fun i j => h2 _ _ (neg_mem (gP'.mul hy i j))
  choose v hv using fun i j => dvd_add (w2 i j) (n3 i j)
  let W : Matrix (Fin n) (Fin n) B := Matrix.of w + Matrix.of N
  have hW : S.HasEntriesInFiltration (a + min (bP - c1) (gP - c2)) W := fun i j =>
    add_mem (S.Fmono (by omega) (w1 i j)) (S.Fmono (by omega) (n1 i j))
  have φW : W.map S.φ = S.π ^ c • W + P * b := Matrix.ext fun i j => by
    simp only [W, Matrix.map_apply, Matrix.add_apply, Matrix.of_apply, map_add, Matrix.smul_apply,
      smul_eq_mul, n2]
    linear_combination w3 i j
  have ιW : W.map S.ι + P.map S.ι * y = S.ξ ^ c • Matrix.of v := Matrix.ext fun i j => by
    simp only [W, Matrix.map_apply, Matrix.add_apply, Matrix.of_apply, map_add, Matrix.smul_apply,
      smul_eq_mul]
    linear_combination hv i j
  have φX : A.val * (Q * W).map S.φ = S.π ^ c • (S.π ^ c • (Q * W) + S.t ^ c • b) := by
    rw [Matrix.map_mul, ← Matrix.mul_assoc, hA, φW, Matrix.smul_mul, Matrix.mul_add, ← Matrix.mul_assoc,
      hQP, Matrix.mul_smul, Matrix.smul_mul, Matrix.one_mul]
  have dv : ∀ m i j, S.ξ ^ c ∣ S.ι (S.φ^[m] ((Q * W) i j)) := fun m => by
    induction m with
    | zero =>
      intro i j
      obtain ⟨u, hu⟩ := S.ιt
      have : (Q * W).map S.ι = S.ξ ^ c • (Q.map S.ι * Matrix.of v - u ^ c • y) := by
        rw [smul_sub, ← Matrix.mul_smul, ← ιW, Matrix.mul_add (Q.map _), ← Matrix.mul_assoc, ← Matrix.map_mul,
          ← Matrix.map_mul, hQP, map_smul_one, Matrix.map_one _ (map_zero _) (map_one _), map_pow, hu,
          smul_smul, mul_pow]
        simp
      exact ⟨_, congrFun (congrFun this i) j⟩
    | succ m ih =>
      intro i j
      have e : (Q * W).map S.φ = A⁻¹.val * (S.π ^ c • (S.π ^ c • (Q * W) + S.t ^ c • b)) := by
        rw [← φX, Units.inv_mul_cancel_left]
      have e' := congrFun (congrFun e i) j
      rw [Matrix.map_apply] at e'
      rw [Function.iterate_succ_apply, e', Matrix.mul_apply, ← RingHom.coe_pow, map_sum, map_sum]
      refine Finset.dvd_sum fun k _ => ?_
      simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul, map_mul, map_add, map_pow S.ι,
        map_pow (S.φ ^ m)]
      refine ((dvd_add ((ih k j).mul_left _) ?_).mul_left _).mul_left _
      exact (pow_dvd_pow_of_dvd (S.ιt.trans (map_dvd S.ι (S.t_iter m))) c).mul_right _
  choose z hz using fun i j => S.tcrit c _ fun m => dv m i j
  have hz' : Q * W = S.t ^ c • Matrix.of z := Matrix.ext hz
  have hPz : P * Matrix.of z = W := smul_cancel (pow_mem S.t_nzd c) (by
    rw [← Matrix.mul_smul, ← hz', ← Matrix.mul_assoc, hPQ, Matrix.smul_mul, Matrix.one_mul])
  refine ⟨Matrix.of z, Matrix.of v, fun i j => S.Fmono (by omega) (h3 _ (z i j)
    (hz i j ▸ S.mul hQ hW i j)), ?_, by rw [Matrix.mul_add, ← Matrix.map_mul, hPz, ιW]⟩
  apply smul_cancel (mul_mem (pow_mem S.pi_mem_nonZeroDivisors c) (pow_mem S.t_nzd c))
  rw [hz', map_smul_one, map_pow, S.φt, mul_pow, Matrix.mul_smul, smul_comm (S.π ^ c) (S.t ^ c),
    ← smul_add, smul_smul] at φX
  exact φX

theorem solve (c : ℕ) (P Q : Matrix (Fin n) (Fin n) B) (A : GL (Fin n) B) (hPQ : P * Q = S.t ^ c • 1)
    (hA : A.val * Q.map S.φ = S.π ^ c • Q) (s : ℤ) : ∃ m : ℤ, ∀ α β, S.HasEntriesInFiltration m α → S.HasEntriesInLattice c m β →
      ∃ z v, S.HasEntriesInFiltration s z ∧ A.val * (Q + z).map S.φ = S.π ^ c • ((1 + α) * (Q + z)) ∧
        P.map S.ι * (1 + β) * (Q + z).map S.ι = S.ξ ^ c • v := by
  obtain ⟨C, hC⟩ := S.step c P Q A hPQ hA
  obtain ⟨bQ, hQ⟩ := S.exists_matrix_filtration_level Q
  refine ⟨max (C + c + 1) (s + C + c - bQ), fun α β hα hβ => ?_⟩
  let b : Matrix (Fin n) (Fin n) B → Matrix (Fin n) (Fin n) B := fun z =>
    S.π ^ c • ((1 + α) * (Q + z)) - A.val * (Q + z).map S.φ
  have hb : ∀ z z', b (z + z') = b z + (S.π ^ c • ((1 + α) * z') - A.val * z'.map S.φ) := fun z z' => by
    simp only [b, ← add_assoc, Matrix.map_add _ (map_add _), Matrix.mul_add, smul_add]; abel
  let d : Matrix (Fin n) (Fin n) B → Matrix (Fin n) (Fin n) D := fun z =>
    P.map S.ι * (1 + β) * (Q + z).map S.ι
  have hd : ∀ z z', d (z + z') = d z + P.map S.ι * (1 + β) * z'.map S.ι := fun z z' => by
    simp only [d, ← add_assoc, Matrix.map_add _ (map_add _), Matrix.mul_add]
  let St : ℕ → Matrix (Fin n) (Fin n) B → Prop := fun k z => S.HasEntriesInFiltration (s + C + k) (b z) ∧
    ∃ y v, S.HasEntriesInLattice c (s + C + k) y ∧ d z = P.map S.ι * y + S.ξ ^ c • v
  have st0 : St 0 0 := by
    obtain ⟨u, hu⟩ := S.ιt
    refine ⟨?_, β * Q.map S.ι, u ^ c • 1, (hβ.mul (hQ.iota c)).mono le_rfl (by omega), ?_⟩
    · have : b 0 = S.π ^ c • (α * Q) := by
        simp only [b]; simp only [add_zero, hA, Matrix.add_mul, Matrix.one_mul, smul_add]; abel
      rw [this]
      exact S.pi (S.mono (S.mul hα hQ) (by omega)) c
    · simp only [d]; rw [add_zero]
      simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, ← Matrix.map_mul, hPQ,
        map_smul_one, Matrix.map_one _ (map_zero _) (map_one _), map_pow, hu, smul_smul, mul_pow,
        Matrix.mul_assoc]
      abel
  have nxt : ∀ k z, St k z → ∃ z', St (k + 1) z' ∧ S.HasEntriesInFiltration (s + k) (z' - z) := by
    rintro k z ⟨a1, y, v, a2, a3⟩
    obtain ⟨z', v', b1, b2, b3⟩ := hC _ _ _ a1 a2
    refine ⟨z + z', ⟨?_, β * z'.map S.ι, v + v', (hβ.mul (b1.iota c)).mono le_rfl
      (by push_cast; omega), ?_⟩, by simpa using S.mono b1 (by omega)⟩
    · have : b (z + z') = S.π ^ c • (α * z') := by
        rw [hb, b2, Matrix.add_mul, Matrix.one_mul, smul_add]; abel
      rw [this]
      exact S.pi (S.mono (S.mul hα b1) (by push_cast; omega)) c
    · rw [hd, a3, smul_add, ← b3]
      simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, Matrix.mul_assoc]; abel
  choose! f hf1 hf2 using nxt
  let x : ℕ → Matrix (Fin n) (Fin n) B := fun k => Nat.rec (motive := fun _ => _) 0 (fun k y => f k y) k
  have hx : ∀ k, St k (x k) := fun k => Nat.rec st0 (fun k ih => hf1 k _ ih) k
  choose L hL using fun i j => S.complete s (fun k => x k i j) fun k => hf2 k _ (hx k) i j
  have hL' : ∀ k : ℕ, S.HasEntriesInFiltration (s + k) (Matrix.of L - x k) := fun k i j => hL i j k
  have eL : ∀ k, Matrix.of L = x k + (Matrix.of L - x k) := fun k => by abel
  obtain ⟨a1, h1⟩ := S.exists_matrix_filtration_level (1 + α)
  obtain ⟨a2, h2⟩ := S.exists_matrix_filtration_level A.val
  obtain ⟨a3, h3⟩ := exists_hasEntriesInLattice (S := S.toAb) c (P.map S.ι)
  obtain ⟨a4, h4⟩ := exists_hasEntriesInLattice (S := S.toAb) c (P.map S.ι * (1 + β))
  obtain ⟨v, hv⟩ := eq_xi_pow_smul_of_hasEntriesInLattice (S := S.toAb) c (min (a3 + (s + C)) (a4 + s - c)) (d (Matrix.of L)) fun k => by
    obtain ⟨y, v, e1, e2⟩ := (hx k).2
    rw [eL k, hd, e2]
    exact (((h3.mul e1).mono le_rfl (by omega)).add (HasEntriesInLattice.xi _ _ _)).add
      ((h4.mul ((hL' k).iota c)).mono le_rfl (by omega))
  refine ⟨Matrix.of L, v, by simpa [x] using hL' 0, (sub_eq_zero.1 ?_).symm, hv⟩
  change b _ = 0
  ext i j
  refine S.sepB (min (s + C) (min (a1 + s) (a2 + s))) _ fun k => ?_
  rw [eL k, hb]
  exact S.add (S.mono (hx k).1 (by omega)) (S.sub (S.pi (S.mono (S.mul h1 (hL' k)) (by omega)) c)
    (S.mono (S.mul h2 (S.phi (hL' k))) (by omega))) i j
end FilteredPeriodPair
end BreuilKisin.DeformedFamilies
end
