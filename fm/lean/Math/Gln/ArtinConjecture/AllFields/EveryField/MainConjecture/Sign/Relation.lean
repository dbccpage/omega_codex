import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Sign.Logarithm
import Gln.ForMathlib.Compatibility.MemLp
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.TowerDefs
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Sign.Characters
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Sign.Split
noncomputable section
namespace ArtinAllFields.EF.MC.CharacterRelations
open ArtinSoluble Iwasawa TensorProduct Finset
open MonoidAlgebra (single mapRingHom)
variable {I C C' A G : Type} [Fintype I] (Δ : I → Type) [∀ i, CommGroup (Δ i)] [∀ i, Fintype (Δ i)] [CommRing C] [CommRing C'] [CommRing A]
  [CommGroup G] [TopologicalSpace G] {p : ℕ} [Fact p.Prime]

abbrev CharacterIndex : Type := Σ i, Δ i →* ℂˣ

structure Cyc where
  Z : Type
  [ring : CommRing Z]
  d : ℕ
  b : Module.Basis (Fin d) ℤ Z
  ι : Z →+* ℂ
  inj : Function.Injective ι
  ch : ∀ w : CharacterIndex Δ, Δ w.1 →* Z
  eq : ∀ w δ, ι (ch w δ) = w.2 δ
attribute [instance] Cyc.ring

theorem nonempty_cyc : Nonempty (Cyc Δ) := by
  let Z := Algebra.adjoin ℤ (.range fun x : Σ w : CharacterIndex Δ, Δ w.1 => (x.1.2 x.2).1)
  have : Module.Finite ℤ Z := Algebra.finite_adjoin_of_finite_of_isIntegral (Set.finite_range _) (Set.forall_mem_range.2 fun x =>
    .of_pow (Fintype.card_pos (α := Δ x.1.1)) (by rw [← Units.val_pow_eq_pow_val, ← map_pow, pow_card_eq_one, map_one]; exact isIntegral_one))
  exact ⟨Z, _, Module.finBasis ℤ Z, Z.val.toRingHom, Subtype.val_injective,
    fun w => ((Units.coeHom ℂ).comp w.2).codRestrict Z fun δ => Algebra.subset_adjoin ⟨⟨w, δ⟩, rfl⟩, fun _ _ => rfl⟩

variable {Δ}
namespace Cyc
variable (c : Cyc Δ)

def ev (w : CharacterIndex Δ) : MonoidAlgebra C (Δ w.1) →+* c.Z ⊗[ℤ] C := MonoidAlgebra.liftNCRingHom Algebra.TensorProduct.includeRight.toRingHom
  (Algebra.TensorProduct.includeLeftRingHom.toMonoidHom.comp (c.ch w)) fun _ _ => .all _ _
@[simp] theorem ev_single (w δ) (x : C) : c.ev w (single δ x) = c.ch w δ ⊗ₜ x := by simp [ev]

def tm (f : C →+* C') : c.Z ⊗[ℤ] C →+* c.Z ⊗[ℤ] C' := (Algebra.TensorProduct.map (.id ℤ c.Z) f.toIntAlgHom).toRingHom
@[simp] theorem tensorMap_tmul₂ (f : C →+* C') (z x) : c.tm f (z ⊗ₜ x) = z ⊗ₜ f x := rfl

def coord (k : Fin c.d) : c.Z ⊗[ℤ] C →+ C := .mk' (fun x => equivFinsuppOfBasisLeft c.b x k) (by simp)
@[simp] theorem coord_tmul (k z) (x : C) : c.coord k (z ⊗ₜ x) = c.b.repr z k • x := by simp [coord]
theorem ext_coord {x y : c.Z ⊗[ℤ] C} (h : ∀ k, c.coord k x = c.coord k y) : x = y := (equivFinsuppOfBasisLeft c.b).injective (Finsupp.ext h)

def side (n : CharacterIndex Δ → ℤ) (a b : ∀ i, MonoidAlgebra C (Δ i)) : c.Z ⊗[ℤ] C := ∏ w, c.ev w (a w.1) ^ (n w).toNat * c.ev w (b w.1) ^ (-n w).toNat

def Mult (n : CharacterIndex Δ → ℤ) (a b : ∀ i, MonoidAlgebra C (Δ i)) : Prop := c.side n a b = c.side n b a

variable {c} {n : CharacterIndex Δ → ℤ} {a b : ∀ i, MonoidAlgebra C (Δ i)}

theorem side_map (f : C →+* C') : c.side n (fun i => mapRingHom _ f (a i)) (fun i => mapRingHom _ f (b i)) = c.tm f (c.side n a b) := by
  have (w : CharacterIndex Δ) (x : MonoidAlgebra C (Δ w.1)) : c.tm f (c.ev w x) = c.ev w (mapRingHom _ f x) := by
    refine MonoidAlgebra.induction_linear x ?_ ?_ ?_ <;> simp +contextual
  simp only [side, map_prod, map_mul, map_pow, this]

theorem Mult.map (h : c.Mult n a b) (f : C →+* C') : c.Mult n (fun i => mapRingHom _ f (a i)) fun i => mapRingHom _ f (b i) := by
  rw [Mult, side_map, side_map, h]

theorem mult_of_sep {M : Type} {D : M → Type} [∀ m, CommRing (D m)] {l : Filter M} (f : ∀ m, C →+* D m) (g : C →+* C')
    (sep : ∀ x y, (∀ᶠ m in l, f m x = f m y) → g x = g y) (h : ∀ᶠ m in l, c.Mult n (fun i => mapRingHom _ (f m) (a i)) fun i => mapRingHom _ (f m) (b i)) :
    c.Mult n (fun i => mapRingHom _ g (a i)) fun i => mapRingHom _ g (b i) := by
  have e {D : Type} [CommRing D] (f : C →+* D) {k x} : c.coord k (c.tm f x) = f (c.coord k x) := by refine CompatibilityTheory.TensorProduct.induction_on x ?_ ?_ ?_ <;> simp +contextual
  simp only [Mult, side_map] at h ⊢
  refine c.ext_coord fun k => ?_
  rw [e, e]
  exact sep _ _ (h.mono fun m h => by rw [← e, h, e])

variable (c) in
def val (e : C →+* ℂ ⊗[ℤ] A) : c.Z ⊗[ℤ] C →+* ℂ ⊗[ℤ] A := (Algebra.TensorProduct.productMap
  (⟨Algebra.TensorProduct.includeLeftRingHom.comp c.ι, fun n => RingHom.congr_fun (RingHom.ext_int (((Algebra.TensorProduct.includeLeftRingHom (R := ℤ) (B := A)).comp c.ι).comp (algebraMap ℤ c.Z)) (algebraMap ℤ _)) n⟩ : c.Z →ₐ[ℤ] ℂ ⊗[ℤ] A)
  ⟨e, RingHom.congr_fun (RingHom.ext_int (e.comp _) _)⟩).toRingHom
@[simp] theorem val_tmul (e : C →+* ℂ ⊗[ℤ] A) (z x) : c.val e (z ⊗ₜ x) = c.ι z ⊗ₜ 1 * e x := rfl

theorem coord_eq [Module.Flat ℤ A] {W : Type} [Fintype W] (e : W → C →+* ℂ ⊗[ℤ] A) (r : W → ℂ) (f : C →+ A) (hf : ∀ x, ∑ w, r w • e w x = 1 ⊗ₜ f x)
    {x y} (h : ∀ w, c.val (e w) x = c.val (e w) y) (k) : f (c.coord k x) = f (c.coord k y) := by
  have e₁ {x} : f (c.coord k x) = c.coord k (f.toIntLinearMap.lTensor c.Z x) := by refine CompatibilityTheory.TensorProduct.induction_on x ?_ ?_ ?_ <;> simp +contextual [-zsmul_eq_mul]
  have e₂ {x} : c.ι.toAddMonoidHom.toIntLinearMap.rTensor A (f.toIntLinearMap.lTensor c.Z x) = ∑ w, r w • c.val (e w) x := by
    refine CompatibilityTheory.TensorProduct.induction_on x (by simp) (fun z x => ?_) (by simp +contextual [sum_add_distrib])
    simp only [val_tmul, ← mul_smul_comm, ← mul_sum, hf]; simp
  rw [e₁, e₁]
  exact congrArg _ (Module.Flat.rTensor_preserves_injective_linearMap (M := A) c.ι.toAddMonoidHom.toIntLinearMap c.inj (by simp only [e₂, h]))

theorem mult_of_values [Module.Flat ℤ A] [IsFiniteZpModule p G] {H : I → Type} [∀ i, CommGroup (H i)] [∀ i, TopologicalSpace (H i)] [∀ i, IsFiniteZpModule p (H i)]
    [∀ i, TopologicalSpace (Δ i)] [∀ i, DiscreteTopology (Δ i)] (ν : ∀ i, H i →ₜ* G) (π : ∀ i, H i →ₜ* Δ i) {a b : ∀ i, Iwasawa A (H i)}
    (h : ∀ (ψ : G →* ℂˣ) (χ : ∀ w : CharacterIndex Δ, H w.1 →* ℂˣ), (∀ w, IsOpen ((χ w).ker : Set (H w.1))) → (∀ w g, χ w g = ψ (ν _ g) * w.2 (π _ g)) →
      ∏ w, evFin (χ w) (a _) ^ (n w).toNat * evFin (χ w) (b _) ^ (-n w).toNat = ∏ w, evFin (χ w) (b _) ^ (n w).toNat * evFin (χ w) (a _) ^ (-n w).toNat) :
    c.Mult n (fun i => sp (ν i) (π i) (a i)) fun i => sp (ν i) (π i) (b i) := by
  classical
  refine c.ext_coord fun k => Iwasawa.ext fun V => ?_
  ext q
  have ex (ψ : G ⧸ V.toSubgroup →* ℂˣ) : ∃ e : Level A V →+* ℂ ⊗[ℤ] A, ∀ g x, e (single g x) = (ψ g).1 ⊗ₜ x :=
    ⟨MonoidAlgebra.liftNCRingHom Algebra.TensorProduct.includeRight.toRingHom
      (Algebra.TensorProduct.includeLeftRingHom.toMonoidHom.comp ((Units.coeHom ℂ).comp ψ)) fun _ _ => .all _ _, by simp⟩
  choose e he using ex
  obtain ⟨r, hr⟩ := exists_fourier fun g => if g = q then 1 else 0
  refine coord_eq (fun ψ => (e ψ).comp (proj V).toRingHom) r (.mk' (fun x => (proj V x).coeff q) (by simp)) (fun x => ?_) (fun ψ => ?_) k
  · change ∑ ψ, r ψ • e ψ (proj V x) = 1 ⊗ₜ (proj V x).coeff q
    refine MonoidAlgebra.induction_linear (proj V x) (by simp) (by simp +contextual [sum_add_distrib, tmul_add]) fun g x => ?_
    simp only [he, smul_tmul', smul_eq_mul, ← sum_tmul, ← hr]
    split_ifs with h <;> simp [h]
  obtain ⟨χ, op, hχ⟩ : ∃ χ : ∀ w : CharacterIndex Δ, H w.1 →* ℂˣ, (∀ w, IsOpen ((χ w).ker : Set (H w.1))) ∧ ∀ w g, χ w g = ψ (ν _ g) * w.2 (π _ g) :=
    ⟨fun w => (ψ.comp (QuotientGroup.mk' _)).comp (ν _).toMonoidHom * w.2.comp (π _).toMonoidHom, fun w => open_mul
      (((isOpen_discrete {x | ψ x = 1}).preimage QuotientGroup.continuous_mk).preimage (ν _).continuous)
      ((isOpen_discrete {x | w.2 x = 1}).preimage (π _).continuous), fun _ _ => rfl⟩
  have (w : CharacterIndex Δ) (x : Iwasawa A (H w.1)) : c.val ((e ψ).comp (proj V).toRingHom) (c.ev w (sp (ν _) (π _) x)) = evFin (χ w) x := by
    obtain ⟨e', ev, ea, eg, eq⟩ := exists_evFin A (op w)
    rw [eq]
    exact (IsEv.sp (ν _) (π _) (e := (e ψ).comp (proj V).toRingHom) (isEv _) ((c.val ((e ψ).comp (proj V).toRingHom)).comp (c.ev w))
      (by simp [← Algebra.TensorProduct.one_def])).ext ev (by simp [ea, he]) (by simp [eg, he, hχ, c.eq, mul_comm]) x
  simpa only [side, map_prod, map_mul, map_pow, this] using h (ψ.comp (QuotientGroup.mk' _)) χ op hχ

end Cyc

def pair {Δ R : Type} [Fintype Δ] [CommRing R] (ℓ : C →+ R) (φ : Δ → ℤ) : MonoidAlgebra C Δ →+ R :=
  .mk' (fun y => ∑ δ, φ δ • ℓ (y.coeff δ)) (by simp [mul_add, sum_add_distrib])

theorem pair_apply {Δ R : Type} [Fintype Δ] [CommRing R] (ℓ : C →+ R) (φ : Δ → ℤ) (y) : pair ℓ φ y = ∑ δ, φ δ • ℓ (y.coeff δ) := rfl

@[simp] theorem pair_single {Δ R : Type} [Fintype Δ] [CommRing R] (ℓ : C →+ R) (φ : Δ → ℤ) (δ x) : pair ℓ φ (single δ x) = φ δ • ℓ x := by
  classical
  simp [pair_apply, Finsupp.single_apply, apply_ite ℓ]

def InSpan (N : Set (CharacterIndex Δ → ℤ)) (φ : ∀ i, Δ i → ℤ) : Prop :=
  ∀ l : ∀ i, Δ i → ℂ, (∀ n ∈ N, ∑ w, n w * ∑ δ, (w.2 δ).1 * l _ δ = 0) → ∑ i, ∑ δ, φ i δ * l i δ = 0

theorem InSpan.lg_eq_zero_of_inSpan [Fact (p ≠ 2)] {O : Type} [CommRing O] [CA.IsCNL O] [IsDomain O] [CharZero O] [PComplete p O] {N φ} (s : InSpan (Δ := Δ) N φ)
    {c : Cyc Δ} {y b : ∀ i, MonoidAlgebra C (Δ i)} (u : ∀ i, IsUnit (b i)) (one : ∀ i, (p : MonoidAlgebra C (Δ i)) ∣ y i - 1)
    (h : ∀ n ∈ N, c.Mult n (fun i => y i * b i) b) (ℓ : C →+ O) : ∑ i, lg p (pair ℓ (φ i)) (y i) = 0 := by
  obtain ⟨l, hl⟩ : ∃ l : ∀ i, Δ i → O, ∀ i f, lg p (pair ℓ f) (y i) = ∑ δ, f δ • l i δ :=
    ⟨_, fun i f => formLog_eq_sum_smul _ univ f (fun δ => .mk' (fun y : MonoidAlgebra C (Δ i) => ℓ (y.coeff δ)) fun _ _ => ℓ.map_add _ _) (fun _ => rfl) (one i)⟩
  suffices ∀ σ : O →+ ℚ, σ (∑ i, lg p (pair ℓ (φ i)) (y i)) = 0 from (IsFractionRing.to_map_eq_zero_iff (K := FractionRing O)).1
    ((Module.forall_dual_apply_eq_zero_iff ℚ _).1 fun σ => this (σ.toAddMonoidHom.comp (algebraMap O _).toAddMonoidHom))
  intro σ
  simp only [hl, map_sum, map_zsmul]
  refine Rat.cast_injective (α := ℂ) ?_
  simp only [zsmul_eq_mul, Rat.cast_sum, Rat.cast_mul, Rat.cast_intCast, Rat.cast_zero]
  refine s _ fun n hn => ?_
  have one' (w : CharacterIndex Δ) : (p : c.Z ⊗[ℤ] C) ∣ c.ev w (y _) - 1 := by simpa using map_dvd (c.ev w) (one w.1)
  have e : ∏ w, c.ev w (y _) ^ (n w).toNat = ∏ w, c.ev w (y _) ^ (-n w).toNat := by
    have : IsUnit (c.side n b b) := IsUnit.prod_univ_iff.2 fun w => (((u _).map _).pow _).mul (((u _).map _).pow _)
    refine this.mul_right_cancel (Eq.trans ?_ (Eq.trans (h n hn) ?_)) <;> simp only [Cyc.side, map_mul, mul_pow, prod_mul_distrib] <;> ring
  have key (k : Fin c.d) : ∑ w, n w • ∑ δ, c.b.repr (c.ch w δ) k • l _ δ = 0 := by
    have v (w : CharacterIndex Δ) : lg p (ℓ.comp (c.coord k)) (c.ev w (y _)) = ∑ δ, c.b.repr (c.ch w δ) k • l _ δ := by
      rw [← hl]
      refine formLog_map _ (c.ev w) (.id O) (fun x => MonoidAlgebra.induction_linear x ?_ ?_ ?_) (one _) <;> simp +contextual [-zsmul_eq_mul]
    have pw (w : CharacterIndex Δ) := formLog_pow (ℓ.comp (c.coord k)) (one' w)
    have := congrArg (lg p (ℓ.comp (c.coord k))) e
    rw [(formLog_prod _ _ fun w => (pw w _).1).2, (formLog_prod _ _ fun w => (pw w _).1).2, ← sub_eq_zero, ← sum_sub_distrib] at this
    simpa only [fun w m => (pw w m).2, v, ← natCast_zsmul, ← sub_smul, Int.toNat_sub_toNat_neg] using this
  have ex (w : CharacterIndex Δ) (δ : Δ w.1) : (w.2 δ).1 = ∑ k, c.b.repr (c.ch w δ) k • c.ι (c.b k) := by simp only [← map_zsmul, ← map_sum, c.b.sum_repr, c.eq]
  trans ∑ k, c.ι (c.b k) * σ (∑ w, n w • ∑ δ, c.b.repr (c.ch w δ) k • l _ δ)
  · simp only [ex, map_sum, map_zsmul, smul_sum, Rat.cast_sum, mul_sum, sum_mul]
    rw [sum_comm (s := (univ : Finset (Fin c.d)))]
    refine sum_congr rfl fun w _ => sum_comm.trans (sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => ?_)
    simp only [zsmul_eq_mul, Rat.cast_mul, Rat.cast_intCast]; ring
  · simp only [key]; simp

variable {E : ImagQuad p} {K : Fld E}

theorem exists_dual [Fact (p ≠ 2)] {F : Fld E} {S : F.Lev} (U : OpenSubgroup S.LevelClassGroup) : ∃ (D : Type) (_ : Fintype D) (ξ : D → S.LevelClassGroup →* ℂˣ), Function.Injective ξ ∧
    (∀ d, ∀ g ∈ U, ξ d g = 1) ∧ Fintype.card D = U.index ∧ ∏ d, ξ d = 1 ∧ ∀ g, virtualCharacter U g = ∑ d, ((ξ d (S.toCl g)).1 - 1) := by
  obtain ⟨e, he⟩ := IsPGroup.exists_card_eq (p := p) (G := S.LevelClassGroup ⧸ U.toSubgroup)
    (QuotientGroup.mk_surjective.forall.2 fun g => (IsFiniteZpModule.pow_mem U g).imp fun _ => (QuotientGroup.eq_one_iff (N := U.toSubgroup) _).2)
  refine ⟨S.LevelClassGroup ⧸ U.toSubgroup →* ℂˣ, inferInstance, (·.comp (QuotientGroup.mk' U.toSubgroup)), fun _ _ e => QuotientGroup.monoidHom_ext _ e,
    fun d g h => (congrArg d ((QuotientGroup.eq_one_iff g).2 h)).trans d.map_one, card_chars, MonoidHom.ext fun g => ?_, fun g => ?_⟩
  · simpa using DFunLike.congr_fun (prod_chars (he ▸ ((Fact.out : p.Prime).odd_of_ne_two Fact.out).pow)) (QuotientGroup.mk' U.toSubgroup g)
  · simp only [MonoidHom.comp_apply, sum_sub_distrib, sum_chars]
    by_cases h : S.toCl g ∈ U <;> simp [virtualCharacter, h, card_chars, Subgroup.index]

variable {F : I → Fld E}

variable (K) in
def rels (ρ : ∀ i, (F i).G →* Δ i) (v : ∀ i, (F i).G → ℤ) : Set (CharacterIndex Δ → ℤ) := {n | ∀ g, ∑ w, n w * ind K (fun x => (w.2 (ρ _ x)).1 * v w.1 x) g = 0}

variable [Fact (p ≠ 2)] (ex : ∀ i, IsInGaloisPExtension K (F i)) {S : ∀ i, (F i).Lev} (U : ∀ i, OpenSubgroup (S i).LevelClassGroup) {ρ : ∀ i, (F i).G →* Δ i}
include ex

theorem inSpan {φ : ∀ i, Δ i → ℤ} (h : ∑ i, ind K (fun x => φ i (ρ i x) * virtualCharacter (U i) x) = 0) : InSpan (rels K ρ fun i => virtualCharacter (U i)) φ := fun l H => by
  choose c hc using fun i => exists_fourier fun δ => φ i δ
  refine Eq.trans ?_ (rel_of_int (c := fun w : CharacterIndex Δ => c w.1 w.2) (fun w g => ?_) (fun g => ?_) H)
  · simp only [hc, Fintype.sum_sigma, sum_mul, mul_sum, mul_assoc]
    exact sum_congr rfl fun _ _ => sum_comm
  · obtain ⟨D, _, ξ, -, -, -, -, e⟩ := exists_dual (U w.1)
    obtain ⟨r, χ, e⟩ : ∃ (r : D ⊕ D → ℤ) (χ : D ⊕ D → (F w.1).G →* ℂˣ), ∀ x, (w.2 (ρ _ x)).1 * virtualCharacter (U w.1) x = ∑ d, r d * (χ d x).1 :=
      ⟨Sum.elim 1 (-1), Sum.elim (fun d => w.2.comp (ρ _) * (ξ d).comp (S _).toCl.toMonoidHom) fun _ => w.2.comp (ρ _), fun x => by
        rw [e, Fintype.sum_sum_type, ← sum_add_distrib, mul_sum]; exact sum_congr rfl fun _ _ => by simp [mul_add, sub_eq_add_neg]⟩
    simp only [e, ind_sum (ex _)]
    convert geom.sum_mem (t := univ) fun d _ => zsmul_mem (geom_ind (ex _) (χ d) g) (r d) using 1
    ext; simp
  · have := congr(Int.castAddHom ℂ ($h g))
    simp only [Finset.sum_apply, map_sum, ← ind_map (ex _)] at this
    simpa only [Int.coe_castAddHom, Int.cast_mul, hc, sum_mul, mul_assoc, ind_sum (ex _), Fintype.sum_sigma, Pi.zero_apply, Int.cast_zero] using this

variable {X : Set (Place p)} {θ : ∀ i, Iwasawa A (S i).LevelClassGroup} (h : Inductive K X S θ)
include h

theorem inductive_fintype {W : I → Type} [∀ i, Fintype (W i)] (χ η : ∀ i, W i → (S i).LevelClassGroup →* ℂˣ)
    (fin : ∀ i a, IsOfFinOrder (χ i a) ∧ IsOfFinOrder (η i a) ∧ Tame X ∅ (η i a)) (one : ∀ i, ∏ a, η i a = 1)
    (rel : ∀ g, ∑ i, ind K (fun g => ∑ a, (χ i a ((S i).toCl g)).1 * ((η i a ((S i).toCl g)).1 - 1)) g = 0) :
    ∏ i, ∏ a, evFin (χ i a * η i a) (θ i) = ∏ i, ∏ a, evFin (χ i a) (θ i) := by
  have e (i : I) := (Fintype.equivFin (W i)).symm
  have s := fun i => ind_sum (W := W i) (ex i) 1
  simp only [Pi.one_apply, one_mul] at s
  simp only [s] at rel
  simp only [← fun i => (e i).prod_comp (M := ℂ ⊗[ℤ] A)]
  simp only [← fun i => (e i).sum_comp (M := ℂ)] at rel
  exact h _ (fun i a => χ i (e i a)) (fun i a => η i (e i a)) (fun _ _ => fin _ _) (fun i => ((e i).prod_comp _).trans (one i))
    (funext fun g => by simp only [Finset.sum_apply]; exact rel g)

theorem mult_of_inductive [Module.Flat ℤ A] [IsFiniteZpModule p G] [∀ i, TopologicalSpace (Δ i)] [∀ i, DiscreteTopology (Δ i)] (c : Cyc Δ)
    (tame : ∀ i, ∀ w ∈ X, ∀ g : (F i).G, ↑g ∈ w.D → (S i).toCl g ∈ U i) {ν : ∀ i, (S i).LevelClassGroup →ₜ* G} {π : ∀ i, (S i).LevelClassGroup →ₜ* Δ i} (κ : K.G →* G)
    (hν : ∀ i g, ν i ((S i).toCl g) = κ (Fld.res (ex i).le g)) (hπ : ∀ i g, π i ((S i).toCl g) = ρ i g) {n} (hn : n ∈ rels K ρ fun i => virtualCharacter (U i)) :
    c.Mult n (fun i => sp (ν i) (π i) (nm (U i) (θ i))) fun i => sp (ν i) (π i) (θ i ^ (U i).index) := by
  refine Cyc.mult_of_values ν π fun ψ χ op hχ => ?_
  choose D _ ξ inj ker card one vt using fun i => exists_dual (U i)
  have pw (w : CharacterIndex Δ) : evFin (χ w) (θ _ ^ (U w.1).index) = evFin (χ w) (θ _) ^ (U w.1).index := by
    obtain ⟨e, -, -, -, eq⟩ := exists_evFin A (op w)
    rw [eq, map_pow]
  have tm {i} {η : (S i).LevelClassGroup →* ℂˣ} (k : ∀ g ∈ U i, η g = 1) : IsOfFinOrder η ∧ Tame X ∅ η :=
    ⟨fin_of_open (Subgroup.isOpen_mono (H₁ := U i) k (U i).isOpen), fun w hw g hg => k _ (tame i w hw g hg), nofun⟩
  have cn {i} (a b : (S i).LevelClassGroup →* ℂˣ) : a * b * b⁻¹ = a := mul_inv_cancel_right a b
  have := inductive_fintype ex h (W := fun i => Σ x : Δ i →* ℂˣ, (Fin (n ⟨i, x⟩).toNat × D i) ⊕ (Fin (-n ⟨i, x⟩).toNat × D i))
    (fun i a => a.2.elim (fun _ => χ ⟨i, a.1⟩) fun d => χ ⟨i, a.1⟩ * ξ i d.2) (fun i a => a.2.elim (ξ i ·.2) fun d => (ξ i d.2)⁻¹) ?_ (fun i => ?_) fun g => ?_
  · simp only [pw, fun w => evFin_measureNorm_eq_prod (op w) (inj _) (ker _) (card _) (θ _)]
    simp only [Fintype.prod_sigma, Fintype.prod_sum_type, Fintype.prod_prod_type, Sum.elim_inl, Sum.elim_inr, cn] at this ⊢
    simp only [prod_const, card_univ, Fintype.card_fin, card] at this
    exact this.trans (prod_congr rfl fun i _ => prod_congr rfl fun x _ => congrArg (_ * ·) (Fin.prod_const _ (∏ d, evFin (χ ⟨i, x⟩ * ξ i d) (θ i))))
  · rintro i ⟨x, d | d⟩
    exacts [⟨fin_of_open (op ⟨i, x⟩), tm (ker _ _)⟩, ⟨(fin_of_open (op ⟨i, x⟩)).mul (tm (ker _ _)).1, tm fun g m => inv_eq_one.2 (ker i d.2 g m)⟩]
  · have : ∏ d, (ξ i d)⁻¹ = 1 := MonoidHom.ext fun g => by simpa using congr($(one i) g)
    simp only [Fintype.prod_sigma, Fintype.prod_sum_type, Fintype.prod_prod_type, Sum.elim_inl, Sum.elim_inr, this, one, prod_const_one, mul_one]
  · refine Eq.trans ?_ (mul_eq_zero_of_right (ψ.comp κ g).1 (hn g))
    rw [Fintype.sum_sigma, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    dsimp only
    rw [← ind_sum (ex i), ← ind_twist (ex i)]
    congr 1; ext y
    rw [Fintype.sum_sigma, mul_sum]
    refine sum_congr rfl fun x _ => ?_
    conv_rhs => rw [← Int.toNat_sub_toNat_neg (n _), vt, Int.cast_sub, Int.cast_natCast, Int.cast_natCast]
    simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, Sum.elim_inl, Sum.elim_inr, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_sum, ← sum_add_distrib,
      MonoidHom.mul_apply, MonoidHom.inv_apply, MonoidHom.comp_apply, hχ ⟨i, x⟩, hν, hπ, Units.val_mul, Units.val_inv_eq_inv_val]
    refine sum_congr rfl fun d _ => ?_
    have := (ξ i d ((S i).toCl y)).ne_zero
    field_simp; ring

end ArtinAllFields.EF.MC.CharacterRelations
