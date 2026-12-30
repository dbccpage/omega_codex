import Gln.ArtinConjecture.GaloisFields.Statements.CochainOperators.WeylModuleLattices
import Gln.ArtinConjecture.GaloisFields.Statements.AutomorphicForms.Defs
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.Satake.InverseParameter
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Filter
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.IntegralityThetaTwist
open ArtinGalois.Fam (inverseTransposeHom₄)
section alg
variable {n : ℕ} {R S : Type} [CommRing R] [CommRing S]

theorem th_val (g : GL (Fin n) R) : (inverseTransposeHom₄ g).val = (g⁻¹.val)ᵀ := rfl

theorem th_th (g : GL (Fin n) R) : inverseTransposeHom₄ (inverseTransposeHom₄ g) = g :=
  Units.ext (Matrix.transpose_transpose _)

theorem th_map (f : R →+* S) (g : GL (Fin n) R) :
    GeneralLinearGroup.map f (inverseTransposeHom₄ g) = inverseTransposeHom₄ (GeneralLinearGroup.map f g) := by
  apply Units.ext
  rw [th_val, ← map_inv]
  rfl

theorem th_emb (ι : R →ₙ+* S) (g : GL (Fin n) R) : inverseTransposeHom₄ (RamanujanSelberg.emb ι g) = RamanujanSelberg.emb ι (inverseTransposeHom₄ g) := by
  apply Units.ext
  rw [th_val, ← map_inv]
  ext a b
  simp [RamanujanSelberg.emb, th_val, Matrix.one_apply, eq_comm]

def w0 (n : ℕ) (R : Type) [CommRing R] : GL (Fin n) R :=
  ⟨Matrix.of fun a b => if Fin.rev a = b then 1 else 0, Matrix.of fun a b => if Fin.rev a = b then 1 else 0,
    by ext a b; rw [Matrix.mul_apply, Finset.sum_eq_single a.rev] <;> simp +contextual [Matrix.one_apply, eq_comm],
    by ext a b; rw [Matrix.mul_apply, Finset.sum_eq_single a.rev] <;> simp +contextual [Matrix.one_apply, eq_comm]⟩

theorem w0_mul (M : Matrix (Fin n) (Fin n) R) (a b : Fin n) : ((w0 n R).val * M) a b = M a.rev b := by
  simp [w0, Matrix.mul_apply]

theorem mul_w0 (M : Matrix (Fin n) (Fin n) R) (a b : Fin n) : (M * (w0 n R).val) a b = M a b.rev := by
  have : ∀ x : Fin n, (x.rev = b) = (x = b.rev) := fun x =>
    propext ⟨fun h => by rw [← h, Fin.rev_rev], fun h => by rw [h, Fin.rev_rev]⟩
  simp [w0, Matrix.mul_apply, this]

theorem w0_sq : w0 n R * w0 n R = 1 := (w0 n R).inv_mul |> fun h => Units.ext h

theorem th_w0 : inverseTransposeHom₄ (w0 n R) = w0 n R := by
  apply Units.ext
  ext a b
  show (if Fin.rev b = a then (1 : R) else 0) = if Fin.rev a = b then 1 else 0
  congr 1
  exact propext ⟨fun h => by rw [← h, Fin.rev_rev], fun h => by rw [← h, Fin.rev_rev]⟩

theorem map_w0 (f : R →+* S) : GeneralLinearGroup.map f (w0 n R) = w0 n S := by
  apply Units.ext
  ext a b
  show f (if Fin.rev a = b then (1 : R) else 0) = _
  rw [apply_ite f, map_one, map_zero]
  rfl

theorem thGL_dia_top_eq_dia_inv (z : Rˣ) : inverseTransposeHom₄ (RamanujanSelberg.blockScalarDiagonal n z : GL (Fin n) R) = RamanujanSelberg.blockScalarDiagonal n z⁻¹ := by
  apply Units.ext
  show (Matrix.diagonal _)ᵀ = _
  rw [Matrix.diagonal_transpose]
  rfl

theorem transposeInverse_diagonal (i : ℕ) (hi : i ≤ n) (t : Rˣ) :
    inverseTransposeHom₄ (RamanujanSelberg.blockScalarDiagonal i t : GL (Fin n) R) = w0 n R * (RamanujanSelberg.blockScalarDiagonal n t⁻¹ * RamanujanSelberg.blockScalarDiagonal (n - i) t) * w0 n R := by
  apply Units.ext
  ext a b
  rw [Units.val_mul, Units.val_mul, mul_w0, w0_mul, Units.val_mul]
  simp only [th_val, RamanujanSelberg.blockScalarDiagonal, Units.inv_mk, Matrix.diagonal_mul_diagonal, Matrix.transpose_apply, Matrix.diagonal_apply]
  by_cases h : a = b
  · subst h
    rw [if_pos rfl, if_pos rfl]
    have h1 : a.rev.val < n := a.rev.isLt
    by_cases h2 : a.val < i
    · rw [if_pos h2, if_pos h1, if_neg (by rw [Fin.val_rev]; omega), mul_one]
    · rw [if_neg h2, if_pos h1, if_pos (by rw [Fin.val_rev]; omega), Units.inv_mul]
  · rw [if_neg (Ne.symm h), if_neg (fun e => h (Fin.rev_injective e))]

theorem dia_top_mul_comm (z : Rˣ) (g : GL (Fin n) R) : RamanujanSelberg.blockScalarDiagonal n z * g = g * RamanujanSelberg.blockScalarDiagonal n z := by
  apply Units.ext
  ext a b
  simp [RamanujanSelberg.blockScalarDiagonal, Matrix.diagonal_mul, Matrix.mul_diagonal, mul_comm]

def bl {i : ℕ} (hi : i ≤ n) : RamanujanSelberg.Blk n (n - i) ≃ RamanujanSelberg.Blk n i where
  toFun p := ⟨(p.1.2.rev, p.1.1.rev), by
    have := p.2; have := p.1.1.isLt; have := p.1.2.isLt
    simp only [Fin.val_rev]; omega⟩
  invFun p := ⟨(p.1.2.rev, p.1.1.rev), by
    have := p.2; have := p.1.1.isLt; have := p.1.2.isLt
    simp only [Fin.val_rev]; omega⟩
  left_inv p := by ext <;> simp
  right_inv p := by ext <;> simp

def blE {i : ℕ} (hi : i ≤ n) : (RamanujanSelberg.Blk n i → R) ≃+ (RamanujanSelberg.Blk n (n - i) → R) where
  toFun x p := -x (bl hi p)
  invFun y q := -y ((bl hi).symm q)
  left_inv x := by funext q; simp
  right_inv y := by funext p; simp
  map_add' x y := by funext p; simp [add_comm]

theorem th_uni {i : ℕ} (hi : i ≤ n) (x : RamanujanSelberg.Blk n i → R) :
    inverseTransposeHom₄ (RamanujanSelberg.uni x) = w0 n R * RamanujanSelberg.uni (blE hi x) * w0 n R := by
  apply Units.ext
  ext a b
  rw [Units.val_mul, Units.val_mul, mul_w0, w0_mul]
  simp only [th_val, RamanujanSelberg.uni, Units.inv_mk, Matrix.transpose_apply, Matrix.sub_apply, Matrix.add_apply]
  have h1 : (1 : Matrix (Fin n) (Fin n) R) b a = (1 : Matrix (Fin n) (Fin n) R) a.rev b.rev := by
    simp [Matrix.one_apply, eq_comm]
  rw [h1, sub_eq_add_neg]
  congr 1
  simp only [RamanujanSelberg.blk, Matrix.of_apply]
  by_cases h : b.val < i ∧ i ≤ a.val
  · have h' : a.rev.val < n - i ∧ n - i ≤ b.rev.val := by
      have := a.isLt; have := b.isLt; simp only [Fin.val_rev]; omega
    rw [dif_pos h, dif_pos h']
    show -x ⟨(b, a), h⟩ = -x (bl hi ⟨(a.rev, b.rev), h'⟩)
    congr 2
    ext <;> simp [bl]
  · have h' : ¬(a.rev.val < n - i ∧ n - i ≤ b.rev.val) := by
      have := a.isLt; have := b.isLt; simp only [Fin.val_rev]; omega
    rw [dif_neg h, dif_neg h', neg_zero]

theorem cont_th [TopologicalSpace R] : Continuous (fun g : GL (Fin n) R => inverseTransposeHom₄ g) :=
  Units.continuous_iff.2 ⟨Units.continuous_coe_inv.matrix_transpose, Units.continuous_val.matrix_transpose⟩

end alg

section forms
variable {F : Type} [Field F] [NumberField F] {n : ℕ}

def ft (φ : RamanujanSelberg.G F n → ℂ) : RamanujanSelberg.G F n → ℂ := fun g => φ (inverseTransposeHom₄ g)

theorem transposeInverseForm_involutive (φ : RamanujanSelberg.G F n → ℂ) : ft (ft φ) = φ := funext fun g => congrArg φ (th_th g)

local instance instBorelSpaceForallBlkAd_artinConjecture (n i : ℕ) : BorelSpace (RamanujanSelberg.Blk n i → RamanujanSelberg.Ad F) := ⟨rfl⟩

theorem isCuspForm_transposeInverse {φ : RamanujanSelberg.G F n → ℂ} (h : RamanujanSelberg.IsCuspForm φ) : RamanujanSelberg.IsCuspForm (ft φ) where
  cont := h.cont.comp cont_th
  inv γ g := by
    show φ (inverseTransposeHom₄ (_ * g)) = φ (inverseTransposeHom₄ g)
    rw [map_mul, ← th_map, h.inv]
  cen z := by
    obtain ⟨c, hc⟩ := h.cen z⁻¹
    refine ⟨c, fun g => ?_⟩
    show φ (inverseTransposeHom₄ (_ * g)) = c * φ (inverseTransposeHom₄ g)
    rw [map_mul, thGL_dia_top_eq_dia_inv, hc]
  bdd := h.bdd.imp fun C hC g => hC _
  ne h0 := h.ne (by rw [← transposeInverseForm_involutive φ, h0]; rfl)
  cusp i h0 hn μ _ D hD g := by
    let E : (RamanujanSelberg.Blk n i → RamanujanSelberg.Ad F) ≃+ (RamanujanSelberg.Blk n (n - i) → RamanujanSelberg.Ad F) := blE hn.le
    have cE : Continuous E := continuous_pi fun p => (continuous_apply (bl hn.le p)).neg
    have cS : Continuous E.symm := continuous_pi fun q => (continuous_apply ((bl hn.le).symm q)).neg
    let H : (RamanujanSelberg.Blk n i → RamanujanSelberg.Ad F) ≃ₜ (RamanujanSelberg.Blk n (n - i) → RamanujanSelberg.Ad F) :=
      { E.toEquiv with continuous_toFun := cE, continuous_invFun := cS }
    let M := H.toMeasurableEquiv
    have : (Measure.map E μ).IsAddHaarMeasure := E.isAddHaarMeasure_map μ cE cS
    let P := fun k : ℕ => AddSubgroup.pi Set.univ fun _ : RamanujanSelberg.Blk n k => AdeleRing.principalSubgroup (𝓞 F) F
    have hP : ∀ y, y ∈ P (n - i) → E.symm y ∈ P i := fun y hy q _ =>
      (AdeleRing.principalSubgroup (𝓞 F) F).neg_mem (hy ((bl hn.le).symm q) trivial)
    have hP' : ∀ x, x ∈ P i → E x ∈ P (n - i) := fun x hx p _ =>
      (AdeleRing.principalSubgroup (𝓞 F) F).neg_mem (hx (bl hn.le p) trivial)
    let e : P (n - i) ≃ P i :=
      { toFun := fun y => ⟨E.symm y.1, hP _ y.2⟩, invFun := fun x => ⟨E x.1, hP' _ x.2⟩,
        left_inv := fun y => Subtype.ext (E.apply_symm_apply _),
        right_inv := fun x => Subtype.ext (E.symm_apply_apply _) }
    have hq : Measure.QuasiMeasurePreserving E.toEquiv.symm (Measure.map E μ) μ :=
      ⟨cS.measurable, by
        have : Measure.map M.symm (Measure.map M μ) = μ := M.map_symm_map
        exact le_of_eq this |>.absolutelyContinuous⟩
    have hD' : IsAddFundamentalDomain (P (n - i)) (E.toEquiv '' D) (Measure.map E μ) :=
      hD.image_of_equiv E.toEquiv hq e fun y x => by
        show E ((e y : RamanujanSelberg.Blk n i → RamanujanSelberg.Ad F) + x) = (y : RamanujanSelberg.Blk n (n - i) → RamanujanSelberg.Ad F) + E x
        rw [map_add]
        exact congrArg (· + E x) (E.apply_symm_apply _)
    have key := h.cusp (n - i) (by omega) (by omega) (Measure.map E μ) _ hD' (w0 n (RamanujanSelberg.Ad F) * inverseTransposeHom₄ g)
    have hM : Measure.map E μ = Measure.map M μ := rfl
    rw [hM, setIntegral_map_equiv M] at key
    have hpre : M ⁻¹' (E.toEquiv '' D) = D := Set.preimage_image_eq _ E.injective
    rw [hpre] at key
    refine Eq.trans (integral_congr_ae (Eventually.of_forall fun x => ?_)) key
    show φ (inverseTransposeHom₄ (RamanujanSelberg.uni x * g)) = φ (RamanujanSelberg.uni (E x) * (w0 n (RamanujanSelberg.Ad F) * inverseTransposeHom₄ g))
    rw [map_mul, th_uni hn.le, mul_assoc, mul_assoc, ← map_w0 (algebraMap F (RamanujanSelberg.Ad F)), h.inv]

variable {v : RamanujanSelberg.Pl F}

theorem transposeInverse_mem_integralGL {k : GL (Fin n) (v.adicCompletion F)} (hk : k ∈ RamanujanSelberg.KO v n) : inverseTransposeHom₄ k ∈ RamanujanSelberg.KO v n := by
  obtain ⟨k', rfl⟩ := hk
  exact ⟨inverseTransposeHom₄ k', th_map _ _⟩

theorem th_jFin (k : GL (Fin n) (v.adicCompletion F)) : inverseTransposeHom₄ (RamanujanSelberg.finitePlaceEmbedding v k) = RamanujanSelberg.finitePlaceEmbedding v (inverseTransposeHom₄ k) :=
  th_emb _ _

theorem out_eq {φ : RamanujanSelberg.G F n → ℂ} (hk : ∀ k ∈ RamanujanSelberg.KO v n, ∀ g, φ (g * RamanujanSelberg.finitePlaceEmbedding v k) = φ g)
    (x : RamanujanSelberg.G F n) (a : GL (Fin n) (v.adicCompletion F)) :
    φ (x * RamanujanSelberg.finitePlaceEmbedding v (Quotient.out (a : GL (Fin n) (v.adicCompletion F) ⧸ RamanujanSelberg.KO v n))) =
      φ (x * RamanujanSelberg.finitePlaceEmbedding v a) := by
  obtain ⟨k, hk'⟩ := QuotientGroup.mk_out_eq_mul (RamanujanSelberg.KO v n) a
  rw [hk', map_mul, ← mul_assoc, hk k.1 k.2]

theorem satake_transposeInverse {φ : RamanujanSelberg.G F n → ℂ} (hne : φ ≠ 0) {a : Multiset ℂ} (h : RamanujanSelberg.Sat v φ a) :
    RamanujanSelberg.Sat v (ft φ) (a.map (·⁻¹)) := by
  obtain ⟨hc, hk, hT⟩ := h
  refine ⟨by rw [Multiset.card_map, hc], fun k hk' g => ?_, fun ϖ hϖ i hi g => ?_⟩
  · show φ (inverseTransposeHom₄ (g * RamanujanSelberg.finitePlaceEmbedding v k)) = φ (inverseTransposeHom₄ g)
    rw [map_mul, th_jFin, hk _ (transposeInverse_mem_integralGL hk')]
  let G := GL (Fin n) (v.adicCompletion F)
  let Q := G ⧸ RamanujanSelberg.KO v n
  have ob : ∀ (c : G) (d : G), (∀ k : G, c * k = k * c) →
      MulAction.orbit (RamanujanSelberg.KO v n) ((c * d : G) : Q) = (fun h : Q => c • h) '' MulAction.orbit (RamanujanSelberg.KO v n) (d : Q) := by
    intro c d hc'
    have hh : ∀ k : RamanujanSelberg.KO v n, k • ((c * d : G) : Q) = c • (k • (d : Q)) := fun k => by
      show (((k : G) * (c * d) : G) : Q) = ((c * ((k : G) * d) : G) : Q)
      rw [← mul_assoc, ← hc', mul_assoc]
    ext h
    constructor
    · rintro ⟨k, rfl⟩
      exact ⟨k • (d : Q), ⟨k, rfl⟩, (hh k).symm⟩
    · rintro ⟨_, ⟨k, rfl⟩, rfl⟩
      exact ⟨k, hh k⟩
  have top : ∀ x, φ (x * RamanujanSelberg.finitePlaceEmbedding v (RamanujanSelberg.blockScalarDiagonal n ϖ)) = a.esymm n * φ x := fun x => by
    have e := hT ϖ hϖ n le_rfl x
    have o : MulAction.orbit (RamanujanSelberg.KO v n) ((RamanujanSelberg.blockScalarDiagonal n ϖ : G) : Q) = {((RamanujanSelberg.blockScalarDiagonal n ϖ : G) : Q)} := by
      ext h
      constructor
      · rintro ⟨k, rfl⟩
        show (((k : G) * RamanujanSelberg.blockScalarDiagonal n ϖ : G) : Q) = _
        rw [← dia_top_mul_comm]
        exact QuotientGroup.mk_mul_of_mem _ k.2
      · rintro rfl
        exact MulAction.mem_orbit_self _
    rw [RamanujanSelberg.hecke, o, finsum_mem_singleton, out_eq hk, Nat.sub_self, Nat.mul_zero, pow_zero] at e
    simpa using e
  have en : a.esymm n ≠ 0 := fun e0 => hne (funext fun x => by
    have := top (x * RamanujanSelberg.finitePlaceEmbedding v (RamanujanSelberg.blockScalarDiagonal n ϖ⁻¹))
    rw [mul_assoc, ← map_mul, e0, zero_mul] at this
    have hd : (RamanujanSelberg.blockScalarDiagonal n ϖ⁻¹ * RamanujanSelberg.blockScalarDiagonal n ϖ : G) = 1 := by
      rw [show (RamanujanSelberg.blockScalarDiagonal n ϖ⁻¹ : G) = (RamanujanSelberg.blockScalarDiagonal n ϖ)⁻¹ from Units.ext rfl, inv_mul_cancel]
    rw [hd, map_one, mul_one] at this
    exact this)
  have inv : ∀ x, φ (x * RamanujanSelberg.finitePlaceEmbedding v (RamanujanSelberg.blockScalarDiagonal n ϖ⁻¹)) = (a.esymm n)⁻¹ * φ x := fun x => by
    have := top (x * RamanujanSelberg.finitePlaceEmbedding v (RamanujanSelberg.blockScalarDiagonal n ϖ⁻¹))
    have hd : (RamanujanSelberg.blockScalarDiagonal n ϖ⁻¹ * RamanujanSelberg.blockScalarDiagonal n ϖ : G) = 1 := by
      rw [show (RamanujanSelberg.blockScalarDiagonal n ϖ⁻¹ : G) = (RamanujanSelberg.blockScalarDiagonal n ϖ)⁻¹ from Units.ext rfl, inv_mul_cancel]
    rw [mul_assoc, ← map_mul, hd, map_one, mul_one] at this
    rw [this, inv_mul_cancel_left₀ en]
  let Θ : Q → Q := fun h => ((inverseTransposeHom₄ h.out : G) : Q)
  have hΘ : ∀ b : G, Θ (b : Q) = ((inverseTransposeHom₄ b : G) : Q) := fun b => by
    obtain ⟨k, hk'⟩ := QuotientGroup.mk_out_eq_mul (RamanujanSelberg.KO v n) b
    show ((inverseTransposeHom₄ (b : Q).out : G) : Q) = _
    rw [hk', map_mul]
    exact QuotientGroup.mk_mul_of_mem _ (transposeInverse_mem_integralGL k.2)
  have hΘ2 : Function.Involutive Θ := fun h => by
    induction h using QuotientGroup.induction_on with
    | _ b => exact (congrArg Θ (hΘ b)).trans ((hΘ _).trans (congrArg (fun z : G => (z : Q)) (th_th b)))
  have oΘ : ∀ t : G, Θ '' MulAction.orbit (RamanujanSelberg.KO v n) (t : Q) = MulAction.orbit (RamanujanSelberg.KO v n) ((inverseTransposeHom₄ t : G) : Q) := by
    intro t
    ext h
    constructor
    · rintro ⟨_, ⟨k, rfl⟩, rfl⟩
      refine ⟨⟨inverseTransposeHom₄ k.1, transposeInverse_mem_integralGL k.2⟩, ?_⟩
      show _ = Θ (((k : G) * t : G) : Q)
      rw [hΘ, map_mul]
      rfl
    · rintro ⟨k, rfl⟩
      refine ⟨(⟨inverseTransposeHom₄ k.1, transposeInverse_mem_integralGL k.2⟩ : RamanujanSelberg.KO v n) • (t : Q), ⟨_, rfl⟩, ?_⟩
      show Θ ((inverseTransposeHom₄ (k : G) * t : G) : Q) = _
      rw [hΘ, map_mul, th_th]
      rfl
  have hw : (w0 n (v.adicCompletion F)) ∈ RamanujanSelberg.KO v n := ⟨w0 n _, map_w0 _⟩
  set d : G := RamanujanSelberg.blockScalarDiagonal (n - i) ϖ with hd'
  set c : G := RamanujanSelberg.blockScalarDiagonal n ϖ⁻¹ with hc'
  have o1 : MulAction.orbit (RamanujanSelberg.KO v n) ((inverseTransposeHom₄ (RamanujanSelberg.blockScalarDiagonal i ϖ) : G) : Q) = MulAction.orbit (RamanujanSelberg.KO v n) ((c * d : G) : Q) := by
    rw [transposeInverse_diagonal i hi, QuotientGroup.mk_mul_of_mem _ hw]
    exact MulAction.orbit_smul (⟨_, hw⟩ : RamanujanSelberg.KO v n) ((c * d : G) : Q)
  have e1 : RamanujanSelberg.hecke v (RamanujanSelberg.blockScalarDiagonal i ϖ) (ft φ) g = RamanujanSelberg.hecke v d φ (inverseTransposeHom₄ g * RamanujanSelberg.finitePlaceEmbedding v c) := by
    unfold RamanujanSelberg.hecke
    calc _ = ∑ᶠ h ∈ MulAction.orbit (RamanujanSelberg.KO v n) ((RamanujanSelberg.blockScalarDiagonal i ϖ : G) : Q), φ (inverseTransposeHom₄ g * RamanujanSelberg.finitePlaceEmbedding v (Θ h).out) :=
          finsum_mem_congr rfl fun h _ => by
            show φ (inverseTransposeHom₄ (g * RamanujanSelberg.finitePlaceEmbedding v h.out)) = φ (inverseTransposeHom₄ g * RamanujanSelberg.finitePlaceEmbedding v (Quotient.out ((inverseTransposeHom₄ h.out : G) : Q)))
            rw [out_eq hk, map_mul, th_jFin]
      _ = ∑ᶠ h ∈ MulAction.orbit (RamanujanSelberg.KO v n) ((c * d : G) : Q), φ (inverseTransposeHom₄ g * RamanujanSelberg.finitePlaceEmbedding v h.out) := by
          rw [← o1, ← oΘ]
          exact (finsum_mem_image hΘ2.injective.injOn (f := fun h : Q => φ (inverseTransposeHom₄ g * RamanujanSelberg.finitePlaceEmbedding v h.out))).symm
      _ = ∑ᶠ h ∈ MulAction.orbit (RamanujanSelberg.KO v n) (d : Q), φ (inverseTransposeHom₄ g * RamanujanSelberg.finitePlaceEmbedding v (c • h).out) := by
          rw [ob c d (fun k => dia_top_mul_comm _ k)]
          exact finsum_mem_image (MulAction.injective c).injOn
      _ = _ := finsum_mem_congr rfl fun h _ => by
          conv_lhs => rw [← QuotientGroup.out_eq' h]
          rw [MulAction.Quotient.smul_mk, out_eq hk, smul_eq_mul, map_mul, mul_assoc]
  rw [e1, hT ϖ hϖ (n - i) (Nat.sub_le n i), inv]
  have h0 : (0 : ℂ) ∉ a := fun h0 => en (by rw [← hc, NormFunctor.EsymmOfInverses.esymm_card, Multiset.prod_eq_zero h0])
  have es := NormFunctor.EsymmOfInverses.esymm_inv a h0 i (by omega)
  rw [hc] at es
  have ep : a.prod = a.esymm n := by rw [← hc, NormFunctor.EsymmOfInverses.esymm_card]
  rw [Nat.sub_sub_self hi, mul_comm (n - i) i, ← es, ep]
  show _ = _ * φ (inverseTransposeHom₄ g)
  field_simp

theorem sat_ft' {φ ψ : RamanujanSelberg.G F n → ℂ} (hφ : φ ≠ 0) (hψ : ψ ≠ 0) {u : RamanujanSelberg.Pl F}
    (h : ∀ a, RamanujanSelberg.Sat u φ a → RamanujanSelberg.Sat u ψ a) (a : Multiset ℂ) (ha : RamanujanSelberg.Sat u (ft φ) a) : RamanujanSelberg.Sat u (ft ψ) a := by
  have hne : ft φ ≠ 0 := fun h0 => hφ (by rw [← transposeInverseForm_involutive φ, h0]; rfl)
  have h1 := satake_transposeInverse hne ha
  rw [transposeInverseForm_involutive] at h1
  have h2 := satake_transposeInverse hψ (h _ h1)
  simpa using h2

theorem spherical_transposeInverse {φ : RamanujanSelberg.G F n → ℂ} (h : RamanujanSelberg.IsCuspForm φ) (hs : ArtinGalois.Aut.Sph φ) : ArtinGalois.Aut.Sph (ft φ) :=
  Eventually.mono hs fun _ ⟨_, ha⟩ => ⟨_, satake_transposeInverse h.ne ha⟩

theorem transposeInverse_mem_Sp {φ : RamanujanSelberg.G F n → ℂ} (h : RamanujanSelberg.IsCuspForm φ) {ψ : RamanujanSelberg.G F n → ℂ} (hψ : ψ ∈ ArtinGalois.Aut.SatakeSpan φ) :
    ft ψ ∈ ArtinGalois.Aut.SatakeSpan (ft φ) := by
  suffices ArtinGalois.Aut.SatakeSpan φ ≤ (ArtinGalois.Aut.SatakeSpan (ft φ)).comap (LinearMap.funLeft ℂ ℂ (fun g : RamanujanSelberg.G F n => inverseTransposeHom₄ g)) from this hψ
  refine Submodule.span_le.2 fun f ⟨hs, hf, he⟩ => Submodule.subset_span ⟨spherical_transposeInverse h hs, isCuspForm_transposeInverse hf, ?_⟩
  exact he.mono fun u hu => sat_ft' h.ne hf.ne hu

theorem localComponent_transposeInverse {φ : RamanujanSelberg.G F n → ℂ} (h : RamanujanSelberg.IsCuspForm φ) {σ σ' : LocalCorrespondence.Irr (LocalCorrespondence.lf v) n} (e : σ'.V ≃ₗ[ℂ] σ.V)
    (he : ∀ g y, e (σ'.π g y) = σ.π (inverseTransposeHom₄ g) (e y)) (hl : ArtinGalois.Aut.Loc v φ σ) : ArtinGalois.Aut.Loc v (ft φ) σ' := by
  obtain ⟨hs, T, hT, heq, hcu⟩ := hl
  refine ⟨spherical_transposeInverse h hs, (LinearMap.funLeft ℂ ℂ (fun g : RamanujanSelberg.G F n => inverseTransposeHom₄ g)).comp (T.comp e.toLinearMap), ?_, ?_, ?_⟩
  · intro h0
    apply hT
    ext y x
    have := congrFun (LinearMap.congr_fun h0 (e.symm y)) (inverseTransposeHom₄ x)
    simpa [LinearMap.funLeft, th_th] using this
  · intro g y x
    show T (e (σ'.π g y)) (inverseTransposeHom₄ x) = T (e y) (inverseTransposeHom₄ (x * RamanujanSelberg.finitePlaceEmbedding v g))
    rw [he, heq, map_mul]
    exact congrArg (fun z => T (e y) (inverseTransposeHom₄ x * z)) (th_jFin g).symm
  · intro y hy
    have hy' : T (e y) ≠ 0 := fun h0 => hy (funext fun x => congrFun h0 _)
    obtain ⟨hc, ha⟩ := hcu _ hy'
    exact ⟨isCuspForm_transposeInverse hc, ha.mono fun u hu => sat_ft' h.ne hc.ne hu⟩

end forms
end ArtinGaloisProofs.IntegralityThetaTwist
