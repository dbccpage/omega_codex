import Gln.GaussianModel.ArthurParameters.AmbientVariety.Zip.ShortZips
import Gln.GaussianModel.ArthurParameters.AmbientVariety.Zip.Descent

noncomputable section

namespace ArthurParameters.Ambient.Zip.Shape

open Matrix Finset

variable (𝔗 : Shape) (k : Type) [Field k] {S S' K : Type} [CommRing S] [Algebra k S] [CommRing S'] [Algebra k S'] [Field K]

def generic (l b : Bool) : Matrix (Fin 𝔗.N) (Fin 𝔗.N) (MvPolynomial (Bool × Bool × Fin 𝔗.N × Fin 𝔗.N) k) := .of fun i j => .X (l, b, i, j)

def relations : Ideal (MvPolynomial (Bool × Bool × Fin 𝔗.N × Fin 𝔗.N) k) :=
  .span {f | ∃ l i j, (𝔗.generic k l true * 𝔗.generic k l false) i j - (if i = j then 1 else 0) = f}

def ZipFunctionRing : Type := _ ⧸ 𝔗.relations k deriving CommRing, Algebra k, IsNoetherianRing

def universal : 𝔗.Point (𝔗.ZipFunctionRing k) := fun l =>
  .mkOfMulEqOne ((𝔗.generic k l true).map (Ideal.Quotient.mk (𝔗.relations k))) ((𝔗.generic k l false).map (Ideal.Quotient.mk (𝔗.relations k))) <|
    (Matrix.map_mul (f := Ideal.Quotient.mk (𝔗.relations k))).symm.trans <| Matrix.ext fun i j =>
      ((Ideal.Quotient.eq (I := 𝔗.relations k) (y := if i = j then 1 else 0)).2 (Ideal.subset_span ⟨l, i, j, rfl⟩)).trans (apply_ite ..)

variable {𝔗}

def Point.eval (x : 𝔗.Point S) : 𝔗.ZipFunctionRing k →ₐ[k] S :=
  let f := MvPolynomial.aeval (R := k) fun a : Bool × Bool × Fin 𝔗.N × Fin 𝔗.N => (bif a.2.1 then x a.1 else (x a.1)⁻¹) a.2.2.1 a.2.2.2
  Ideal.Quotient.liftₐ (𝔗.relations k) f <| (Ideal.span_le (I := RingHom.ker f)).2 <| by
    rintro _ ⟨l, i, j, rfl⟩
    simpa [f, generic, mul_apply, one_apply, sub_eq_zero, -Units.mul_inv] using congr($((x l).mul_inv) i j)

theorem Point.map_eval (x : 𝔗.Point S) : (𝔗.universal k).map (x.eval k).toRingHom = x :=
  funext fun _ => Units.ext (Matrix.ext fun _ _ => MvPolynomial.aeval_X ..)

theorem Point.eval_map (a : S →ₐ[k] S') (x : 𝔗.Point S) : (x.map a.toRingHom).eval k = a.comp (x.eval k) :=
  Ideal.Quotient.algHom_ext _ <| MvPolynomial.algHom_ext fun ⟨l, b, i, j⟩ =>
    (MvPolynomial.aeval_X ..).trans (.trans (by cases b <;> rfl) (congrArg a (MvPolynomial.aeval_X ..)).symm)

variable (𝔗) [CharP k 𝔗.p]

instance : CharP (𝔗.ZipFunctionRing k) 𝔗.p :=
  have := (Point.eval (𝔗 := 𝔗) (S := k) k 1).toRingHom.domain_nontrivial; charP_of_injective_algebraMap' k _

def IsHasse (j : ℕ) (r : 𝔗.ZipFunctionRing k) (e : ℕ) : Prop := ∀ (K : Type) [Field K] (f : 𝔗.ZipFunctionRing k →+* K),
  Below (𝔗.dim + 1 - j) ((𝔗.universal k).map f) → ∃ c, Value (𝔗.dim - j) ((𝔗.universal k).map f) c ∧ c ^ 𝔗.p ^ e = f r

variable {𝔗 k}

theorem Below.mono {x : 𝔗.Point K} {m n : ℕ} (l : m ≤ n) : Below m x → Below n x := fun ⟨y, γ, τ, s, h⟩ => ⟨y, γ, τ, s, h.trans_le l⟩

theorem IsHasse.below {j r e} (h : 𝔗.IsHasse k j r e) (f : 𝔗.ZipFunctionRing k →+* K) :
    Below (𝔗.dim + 1 - (j + 1)) ((𝔗.universal k).map f) ↔ Below (𝔗.dim + 1 - j) ((𝔗.universal k).map f) ∧ f r = 0 := by
  have := Rule.charP 𝔗.p f
  refine (and_iff_right_of_imp (Below.mono (by omega))).symm.trans (and_congr_right fun b => ?_)
  obtain ⟨c, v, e⟩ := h K f b
  simp [← e, ← v.eq_zero, 𝔗.prime.out.ne_zero]

variable (𝔗 k)

theorem exists_isHasse (j : ℕ) : ∃ r e, 𝔗.IsHasse k j r e := by
  let Closed (j : ℕ) := ∃ I, ∀ (K : Type) [Field K] (f : 𝔗.ZipFunctionRing k →+* K), I ≤ RingHom.ker f ↔ Below (𝔗.dim + 1 - j) ((𝔗.universal k).map f)
  have key {j} : Closed j → ∃ r e, 𝔗.IsHasse k j r e := fun ⟨I, h⟩ => by
    let V : Rule I :=
      { Val f c := Value (𝔗.dim - j) ((𝔗.universal k).map f) c
        unique {_ _ f _ _} _ := have := Rule.charP 𝔗.p f; Value.unique
        exists_val {O} _ _ _ f l := by
          have := Rule.charP 𝔗.p ((algebraMap O (FractionRing O)).comp f)
          obtain ⟨c, v⟩ := exists_value (n := 𝔗.dim - j) (x := (𝔗.universal k).map f) (IsFractionRing.injective O (FractionRing O))
            (((h _ ((algebraMap O _).comp f)).1 fun a m => by simp [show f a = 0 from l m]).mono (by omega))
          exact ⟨c, fun _ _ g => v.map g⟩ }
    obtain ⟨e, r, is⟩ := V.exists_is 𝔗.p
    refine ⟨r, e, fun K _ f b => ?_⟩
    obtain ⟨c, v⟩ := V.exists_val f ((h K f).2 b)
    exact ⟨c, v K (.id _), is K f c ((h K f).2 b) (v K (.id _))⟩
  apply key
  induction j with
  | zero => exact ⟨⊥, fun K _ f => have := Rule.charP 𝔗.p f; iff_of_true bot_le (below_dim _)⟩
  | succ j ih =>
    obtain ⟨r, e, h⟩ := key ih
    obtain ⟨I, ih⟩ := ih
    exact ⟨I ⊔ .span {r}, fun K _ f => by rw [h.below, sup_le_iff, ih, Ideal.span_singleton_le_iff_mem]; rfl⟩

def weight (j : ℕ) : ℕ := 𝔗.M.W * 𝔗.p ^ (𝔗.exists_isHasse k j).choose_spec.choose

theorem weight_pos (j : ℕ) : 0 < 𝔗.weight k j := by
  have := 𝔗.prime.out.pos
  have := sum_pos (fun s _ => 𝔗.M.w_pos true s) ⟨_, mem_univ 𝔗.M.start⟩
  rw [weight, ← 𝔗.M.W_eq true]; positivity

variable {𝔗}

def Point.hasse (x : 𝔗.Point S) (j : ℕ) : S := x.eval k (𝔗.exists_isHasse k j).choose

theorem Point.hasse_map (a : S →ₐ[k] S') (x : 𝔗.Point S) (j) : (x.map a.toRingHom).hasse k j = a (x.hasse k j) := by rw [hasse, eval_map]; rfl

theorem below_iff [Algebra k K] {x : 𝔗.Point K} {j : ℕ} : Below (𝔗.dim + 1 - j) x ↔ ∀ i < j, x.hasse k i = 0 := by
  induction j with
  | zero => have := charP_of_injective_algebraMap' k (A := K) 𝔗.p; simpa using below_dim x
  | succ j ih =>
    have := (𝔗.exists_isHasse k j).choose_spec.choose_spec.below (x.eval k).toRingHom
    rw [x.map_eval k, ih] at this; exact this.trans (Nat.forall_lt_succ_right (p := fun i => x.hasse k i = 0)).symm

theorem Iso.hasse_eq [Algebra k K] {x y : 𝔗.Point K} {j : ℕ} (γ : 𝔗.Iso x y) (h : Below (𝔗.dim + 1 - j) x) :
    x.hasse k j = γ.char ^ 𝔗.weight k j * y.hasse k j := by
  have := charP_of_injective_algebraMap' k (A := K) 𝔗.p
  have key (x : 𝔗.Point K) := (𝔗.exists_isHasse k j).choose_spec.choose_spec K (x.eval k).toRingHom
  simp only [Point.map_eval] at key
  obtain ⟨c, v, e⟩ := key x h
  obtain ⟨c', v', e'⟩ := key y (h.imp fun _ => .imp_left (.map (·.trans γ)))
  rw [v.unique (v'.iso γ), mul_pow, ← pow_mul, e'] at e; exact e.symm

theorem isNilpotent_of_fields {a : S} (h : ∀ (K : Type) [Field K] [Algebra k K] (f : S →ₐ[k] K), f a = 0) : IsNilpotent a :=
  nilpotent_iff_mem_prime.2 fun P _ => Ideal.algebraMap_residueField_eq_zero.1 (h _ (IsScalarTower.toAlgHom k S P.ResidueField))

def pi {S : ℕ → Type} [∀ n, CommRing (S n)] (x : ∀ n, 𝔗.Point (S n)) : 𝔗.Point (∀ n, S n) := fun l =>
  Units.map piRingEquiv.symm.toMonoidHom (MulEquiv.piUnits.symm (x · l))

variable (𝔗)

theorem exists_pow_iso (j Q : ℕ) : ∃ n : ℕ, ∀ (S : Type) [CommRing S] [Algebra k S] (x y : 𝔗.Point S) (γ : 𝔗.Iso x y),
    (∀ i < j, x.hasse k i ^ Q = 0) → (x.hasse k j - γ.char ^ 𝔗.weight k j * y.hasse k j) ^ n = 0 := by
  by_contra! h
  choose S _ _ x y γ z ne using h
  let δ : 𝔗.Iso (pi x) (pi y) := ⟨pi fun n => (γ n).h, pi fun n => (γ n).Φ, fun l => ⟨fun i a j b => funext fun n => ((γ n).link l).1 i a j b,
    fun i a j b => funext fun n => ((γ n).link l).2 i a j b, fun i j a => funext fun n => ((γ n).link l).3 i j a⟩,
    fun l => by simp only [pi, ← map_mul]; congr 2; exact funext fun n => (γ n).eq l⟩
  have ev (x : ∀ n, 𝔗.Point (S n)) (j n) : (pi x).hasse k j n = (x n).hasse k j := ((pi x).hasse_map k (Pi.evalAlgHom k S n) j).symm
  obtain ⟨n, e⟩ := isNilpotent_of_fields k (a := (pi x).hasse k j - δ.char ^ 𝔗.weight k j * (pi y).hasse k j) fun K _ _ f => by
    have := (δ.map f.toRingHom).hasse_eq k (j := j) ((below_iff k).2 fun i l => by
      rw [Point.hasse_map]; exact (IsNilpotent.map ⟨Q, funext fun n => by simpa [ev] using z n i l⟩ f).eq_zero)
    simp only [Point.hasse_map, δ.char_map] at this; simp [this]
  exact ne n (by simpa [ev, show δ.char n = (γ n).char from (δ.char_map (Pi.evalRingHom S n)).symm] using congr($e n))

theorem exists_pow_turn (dual : 𝔗.C true = (𝔗.C false)ᶜ) {c : ℕ} (le : 𝔗.dim + 1 - c + #(𝔗.C false) ≤ 𝔗.N) (Q : ℕ) :
    ∃ n : ℕ, ∀ (S : Type) [CommRing S] [Algebra k S] (x : 𝔗.Point S), (∀ i < c, x.hasse k i ^ Q = 0) →
      ∀ b, ∀ i ∈ 𝔗.C false, ∀ j ∈ 𝔗.C false, x.turn b i j ^ n = 0 := by
  let I := Ideal.span (((𝔗.universal k).hasse k · ^ Q) '' Set.Iio c)
  obtain ⟨n, l⟩ := I.exists_radical_pow_le_of_fg (IsNoetherian.noetherian _)
  refine ⟨n, fun S _ _ x z b i m j m' => ?_⟩
  have rad : (𝔗.universal k).turn b i j ∈ I.radical := by
    rw [Ideal.radical_eq_sInf, Ideal.mem_sInf]
    rintro P ⟨l, _⟩
    let f := IsScalarTower.toAlgHom k (𝔗.ZipFunctionRing k) P.ResidueField
    have := Rule.charP 𝔗.p f.toRingHom
    have := Below.turn dual ((below_iff k (x := (𝔗.universal k).map f.toRingHom)).2 fun i h => (Point.hasse_map ..).trans
      (Ideal.algebraMap_residueField_eq_zero.2 (Ideal.IsPrime.mem_of_pow_mem ‹_› Q (l (Ideal.subset_span ⟨i, h, rfl⟩))))) le b i (by simpa) j m'
    rw [Point.turn_map] at this; exact Ideal.algebraMap_residueField_eq_zero.1 this
  rw [← x.map_eval k] at z ⊢
  rw [Point.turn_map, Matrix.map_apply, ← map_pow]
  refine (Ideal.span_le (I := RingHom.ker (x.eval k))).2 ?_ (l (Ideal.pow_mem_pow rad n))
  rintro _ ⟨i, h, rfl⟩
  simpa only [Point.hasse_map, ← map_pow] using! z i h

end ArthurParameters.Ambient.Zip.Shape
