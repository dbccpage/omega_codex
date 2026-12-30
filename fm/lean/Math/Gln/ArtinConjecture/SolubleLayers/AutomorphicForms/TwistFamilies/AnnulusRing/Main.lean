import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.TwistFamilies.AnnulusRing.FunctionsOnAnnulus
import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.TwistFamilies.AnnulusRing.RegularSequence
import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.TwistFamilies.AnnulusCohomology.Classes
import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.TwistFamilies.AnnulusCohomology.TeichmullerIdempotents
import Gln.ArtinConjecture.SolubleLayers.PadicPeriods.PeriodRings.Idempotent
import Gln.ArtinConjecture.SolubleLayers.PadicPeriods.Embeddings
import Gln.ArtinConjecture.SolubleLayers.BoundaryPoints.BoundaryRing.GaussNorms
import Gln.ArtinConjecture.SolubleLayers.Algebra.CompleteLocalRings.Completeness
noncomputable section
namespace ArtinSoluble.X.CohomologyInFamilies.AnnulusRing
open PadicHodge ArtinSoluble.P
open ArtinSoluble.P.DeRhamPeriods₂ (spn ga)
open ArtinGalois.AinfAnnulus (AnnulusBaseChange AnnulusTensor PolynomialVariableImage ιQ annulusBaseChangeAction IsLayer ρU cyclotomicTwistAtLevel)
open scoped TensorProduct Polynomial
variable {p : ℕ} [hp : Fact p.Prime] {O : Type} [CommRing O] [Algebra ℤ_[p][X] O] {ι : O →+* Qp p} {f n d : ℕ} {z : Roots p} {H : Subgroup (Γ p)}

variable (p O n) in
def sN : Ainf p →+* AnnulusBaseChange p O := (AnnulusCohomology.sH p O).comp (φA ^ n).toRingHom

theorem indexedMap_apply (a) : sN p O n a = AnnulusCohomology.sH p O (φA^[n] a) := by simp [sN]

def co : BdRScalarExtension p ⊗[Qp p] (Fin d → Qp p) ≃ₗ[BdRScalarExtension p] Fin d → BdRScalarExtension p := TensorProduct.piScalarRight _ _ _ _

theorem co_tmul (x : BdRScalarExtension p) (v : Fin d → Qp p) (i) : co (x ⊗ₜ v) i = v i • x := by simp [co]

theorem coord_deRham_action (M : Γ p → Matrix (Fin d) (Fin d) (Qp p)) (g x i) : co (deRhamTensorRep (fun g => (M g).toLin') g x) i = ∑ j, M g i j • ga g (co x j) := by
  induction x with
  | zero => simp
  | tmul x v => simp [P.deRhamTensorRep, co_tmul, Matrix.mulVec, dotProduct, Finset.sum_smul, mul_smul, ga]
  | add x y a b => simp only [map_add, Pi.add_apply, a, b, smul_add, Finset.sum_add_distrib]

theorem mem_per {S : Set (BdR p)} {x} : x ∈ per (Fin d → Qp p) S ↔ ∀ i, co x i ∈ spn S := by
  refine ⟨fun m i => (Submodule.span_le (p := (spn S).comap (.proj i ∘ₗ co.toLinearMap.restrictScalars (Qp p)))).2 ?_ m, fun m => ?_⟩
  · rintro _ ⟨b, m, u, rfl⟩
    change co (((1 : Qp p) ⊗ₜ[ℤ_[p]] b) ⊗ₜ[Qp p] u) i ∈ spn S
    rw [co_tmul]; exact Submodule.smul_mem _ _ (DeRhamPeriods₂.tmul_mem 1 m)
  rw [show x = ∑ i, co x i ⊗ₜ Pi.single i 1 from co.injective (funext fun i => by simp [co_tmul, Pi.single_apply])]
  exact sum_mem fun i _ => (Submodule.span_le (p := (per (Fin d → Qp p) S).comap ((TensorProduct.mk (Qp p) (BdRScalarExtension p) _).flip (Pi.single i 1)))).2
    (Set.image_subset_iff.2 fun b m => Submodule.subset_span ⟨b, m, _, rfl⟩) (m i)

theorem clear {T : Type} [CommRing T] {s : Ainf p →+* T} (h : IsAnn s) (h7 : 7 ≤ p) (inj : Function.Injective ι) (k : O →+* T)
    (u : ∀ a ≠ 0, ∃ m : ℕ, a ∣ (p : O) ^ m) (zp : ∀ a : ℤ_[p], ∃ o, algebraMap _ _ a = ι o ∧ s (algebraMap _ _ a) = k o) (γ : Γ p → T →+* T)
    (γs : ∀ g a, γ g (s a) = s (σA g a)) (γk : ∀ g o, γ g (k o) = k o) {J : Type} (S : Finset J) (o : J → O) (a : J → Ainf p)
    (x : Fin d → BdRScalarExtension p) (m1 : ∀ i, x i ∈ spn (frobeniusBmax p)) (m2 : ∀ i, x i ∈ spn (Bplus p)) : ∃ (m : ℕ) (w : Fin d → T), ∀ g i c (M : Fin d → O),
      ι c • ∑ l ∈ S, ι (o l) • (1 ⊗ₜ DeRhamPeriods₂.ai (a l) : BdRScalarExtension p) = ∑ j, ι (M j) • ga g (x j) - x i →
        p ^ m * ((∑ l ∈ S, k (o l) * s (a l)) * k c) = ∑ j, k (M j) * γ g (w j) - w i := by
  obtain ⟨U, _, _, _⟩ : ∃ (U : Type) (_ : CommRing U) (_ : Algebra T U), IsLocalization.Away (p : T) U := ⟨Localization.Away (p : T), inferInstance, inferInstance, inferInstance⟩
  have up := IsLocalization.Away.algebraMap_isUnit (S := U) (p : T)
  obtain ⟨L, Li, Lo, Lg⟩ := h.exists_map h7 (algebraMap T U) ι inj k
    (fun a n => (u a n).elim fun m d => isUnit_of_dvd_unit (map_dvd _ (map_dvd k d)) (by simpa only [map_pow, map_natCast] using up.pow m)) zp
  obtain ⟨⟨_, m, rfl⟩, int⟩ := IsLocalization.exist_integer_multiples_of_finite (.powers (p : T)) fun i => L (x i)
  choose w hw using int
  have ij := IsLocalization.injective (M := .powers (p : T)) U (Submonoid.powers_le.2 (mem_nonZeroDivisors_iff_left.2 h.reg))
  use m, w
  intro g i c M e
  apply ij
  obtain ⟨δ, hδ⟩ : ∃ δ : U →+* U, ∀ a, δ (algebraMap T _ a) = algebraMap T _ (γ g a) :=
    ⟨_, IsLocalization.Away.lift_eq (p : T) (g := (algebraMap T _).comp (γ g)) (by simpa only [map_natCast] using up)⟩
  replace e := congrArg L e
  rw [L.map_sub] at e
  simp only [map_sum L, Lo, Li, fun j => Lg g (γ g) δ (γs g) hδ (γk g) (x j) (m1 j) (m2 j)] at e
  rw [mul_comm _ (k c)]
  simp only [map_mul, map_sub, map_sum, e, ← hδ, hw, Algebra.smul_def, map_pow, map_natCast]
  simp only [mul_sub, Finset.mul_sum, mul_left_comm]

variable (L : IsLayer p O f n z ι)
include L

theorem proj_eq (f0 : 0 < f) (τ : ZMod f) : ∃ (S : Finset (O × Fl p)) (o : _ → O) (a : _ → Ainf p) (q : Qp p), q ≠ 0 ∧
    AnnulusCohomology.proj p O f n ι τ = ∑ l ∈ S, ιQ p O (o l) * sN p O n (a l) ∧ ∑ l ∈ S, ι (o l) • (1 ⊗ₜ DeRhamPeriods₂.ai (a l) : BdRScalarExtension p) = q • idem p f τ := by
  have q1 := Nat.one_lt_pow f0.ne' hp.1.one_lt
  have q0 : (p : Qp p) ^ f - 1 ≠ 0 := sub_ne_zero.2 (mod_cast q1.ne')
  have root {x : Qp p} {y : Fl p} (h : y ^ (p ^ f - 1) = 1 ∧ (y.untilt : ℂ_[p]) = x) : x ^ (p ^ f - 1) = 1 := toPadicComplex₂.injective (by
    rw [map_pow, ← show _ = toPadicComplex₂ x from h.2]; simpa using congrArg (fun y : Fl p => (y.untilt : ℂ_[p])) h.1)
  have fin : {z : O × Fl p | z.2 ^ (p ^ f - 1) = 1 ∧ ((z.2.untilt : PadicComplexIntegers₃ p) : ℂ_[p]) = ((ι z.1 : Qp p) : ℂ_[p])}.Finite :=
    .of_injOn (f := Prod.snd) (fun z m => (Polynomial.mem_nthRootsFinset (Nat.sub_pos_of_lt q1) 1).2 m.1)
      (fun a m b n e => Prod.ext (L.inj (coe_inj (by rw [← m.2, e, n.2]))) e) (Finset.finite_toSet _)
  refine ⟨fin.toFinset, fun z => (z.1 ^ (p ^ f - 2)) ^ p ^ τ.val, fun z => tm z.2, _, q0, ?_, ?_⟩ <;> rw [← finsum_mem_eq_finite_toFinset_sum]
  · simp only [indexedMap_apply, AnnulusCohomology.sH_apply, AnnulusCohomology.proj]
  rw [P.idem, smul_inv_smul₀ q0]
  refine finsum_mem_eq_of_bijOn (Prod.map ι id) ⟨fun _ m => m, (L.inj.prodMap Function.injective_id).injOn, fun ⟨x, y⟩ m => ?_⟩ fun z m => ?_
  · obtain ⟨o, rfl⟩ := L.roots x (root m); exact ⟨(o, y), m, rfl⟩
  rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one, map_pow, map_pow, ← inv_pow, eq_inv_of_mul_eq_one_left ((pow_sub_one_mul (Nat.sub_ne_zero_of_lt q1) _).trans (root m) : ι z.1 ^ (p ^ f - 2) * _ = _) (a := ι z.1 ^ (p ^ f - 2))]; rfl

theorem expStar (f0 : 0 < f) (ex : ∃ j : AnnulusBaseChange p O →+* BdRScalarExtension p, (∀ a, j (ArtinGalois.AinfAnnulus.sA p O (φA^[n] a)) = 1 ⊗ₜ ArtinGalois.AinfAnnulus.ainfToBdR p a) ∧ (∀ o, j (ιQ p O o) = ι o ⊗ₜ 1) ∧
    (∀ y, j y ∈ ArtinGalois.AinfAnnulus.TensorBdRPlus p) ∧ ∀ g y, j (annulusBaseChangeAction p O g y) = algClosureTensorMap (σD g) (j y)) {ρ τ} {c : Γ p → Fin d → O} (h : AnnulusCohomology.Null p O f n ι H ρ τ c) :
    KerExpStar H (ρU p O n ι ρ) (idem p f τ) fun g => ι ∘ c g := by
  obtain ⟨j, js, jo, jm, jg : ∀ g y, _ = ga g (j y)⟩ := ex
  replace js (a) : j (sN p O n a) = 1 ⊗ₜ DeRhamPeriods₂.ai a := by rw [indexedMap_apply]; exact js a
  replace jo (o y) : j (ιQ p O o * y) = ι o • j y := by rw [j.map_mul, jo, Algebra.smul_def]; rfl
  obtain ⟨S, o, a, q, q0, e1, e2⟩ := proj_eq L f0 τ
  obtain ⟨m, w, h⟩ := h
  refine ⟨co.symm fun i => (p ^ m * q)⁻¹ • j (w i), mem_per.2 fun i => ?_, fun g hg => co.injective (funext fun i => ?_)⟩
  · rw [co.apply_symm_apply]
    exact Submodule.smul_mem _ _ (Submodule.span_le.2 (by rintro _ ⟨e, b, rfl⟩; exact DeRhamPeriods₂.tmul_mem e ⟨b, rfl⟩) (jm _))
  replace h : p ^ m * (AnnulusCohomology.proj p O f n ι τ * ιQ p O (c g i)) = ιQ p O (cyclotomicTwistAtLevel p O n g) * ∑ k, ιQ p O (ρ g i k) * annulusBaseChangeAction p O g (w k) - w i := congrFun (h g hg) i
  rw [mul_comm _ (ιQ p O (c g i)), ← map_natCast (ιQ p O) p, ← RingHom.map_pow, e1] at h
  replace h := congr((p ^ m * q)⁻¹ • j $h)
  simp only [j.map_sub, jo, map_sum j, js, e2, jg, ι.map_pow, map_natCast ι] at h
  unfold ρU
  rw [map_sub, Pi.sub_apply, coord_deRham_action, co_tmul, co.apply_symm_apply]
  simp only [smul_sub, Finset.smul_sum, map_smul, smul_smul] at h ⊢
  have : (p : Qp p) ≠ 0 := NeZero.ne _
  exact .trans (congrArg (· • _) (by dsimp only [Function.comp]; field_simp)) (h.trans (by simp only [Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, mul_comm (_⁻¹ : Qp p)]))

variable (I : AnnulusCohomology.IsRingOfIntegers ι)
include I

theorem dvd_of_le {a b : O} (n0 : ι a ≠ 0) (h : ‖ι b‖ ≤ ‖ι a‖) : a ∣ b := by
  obtain ⟨E, -, m⟩ := I
  obtain ⟨c, e⟩ := (m (ι b / ι a)).2 ⟨div_mem ((m _).1 ⟨b, rfl⟩).1 ((m _).1 ⟨a, rfl⟩).1, by rw [norm_div]; exact div_le_one_of_le₀ h (norm_nonneg _)⟩
  exact ⟨c, L.inj (by rw [map_mul, e, mul_div_cancel₀ _ n0])⟩

omit L I in
theorem isAnn_of {T : Type} [CommRing T] {s : Ainf p →+* T} {x u : T} {e k : ℕ} (c : IsAdicComplete (Ideal.span {x}) T) (reg : ∀ y, x * y = 0 → y = 0)
    (a : Associated (x ^ e) p) (lt : e < k) (le : k ≤ e * 2) (hs : s (tm (pb p)) = u ^ k) (h1 : u ∣ x) (h2 : x ∣ u ^ p) : IsAnn s := by
  refine ⟨CA.isAdicComplete_of_le (Ideal.span_singleton_le_span_singleton.2 ((dvd_pow_self x (by omega)).trans a.dvd)) (Submodule.fg_span_singleton _),
    fun y z => mem_nonZeroDivisors_iff_left.1 (pow_mem (mem_nonZeroDivisors_iff_left.2 reg) e) y (zero_dvd_iff.1 (z ▸ mul_dvd_mul_right a.dvd' y)),
    hs ▸ (pow_dvd_pow_of_dvd_of_le h1 le).trans (pow_mul x e 2 ▸ a.pow_pow.dvd), ?_⟩
  obtain ⟨w, k⟩ := (mul_dvd_mul_right a.dvd' x).trans (pow_succ x e ▸ pow_dvd_pow_of_dvd_of_le h2 lt)
  rw [hs, pow_right_comm, k, show p - p * x * w = p * (x * -w + 1) by ring]
  exact associated_mul_unit_right _ _ (Ideal.mem_jacobson_bot.1 (IsAdicComplete.le_jacobson_bot _ (Ideal.mem_span_singleton_self x)) _)

omit L I in
theorem complete_self {A : Type} [CommRing A] (a : A) : IsAdicComplete (Ideal.span {algebraMap A (AdicCompletion (.span {a}) A) a}) (AdicCompletion (.span {a}) A) := by
  rw [← Set.image_singleton, ← Ideal.map_span, IsAdicComplete.map_algebraMap_iff]
  exact AdicCompletion.isAdicComplete (Submodule.fg_span_singleton a)

theorem isAnn (n0 : 0 < n) : IsAnn (sN p O n) := by
  have := L.inj.isDomain ι
  obtain ⟨e, lt, le, a⟩ : ∃ e < p ^ n, p ^ n ≤ e * 2 ∧ Associated (PolynomialVariableImage p O ^ e) p := by
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_one.2 n0
    have e : ‖ι (PolynomialVariableImage p O ^ (p ^ n * (p - 1)))‖ = ‖ι p‖ := by rw [map_pow, norm_pow, L.X_eq, D.BoundaryPointRing.norm_ζ_pow, map_natCast, ← map_natCast (algebraMap ℚ_[p] (Qp p)), norm_algebraMap', Padic.norm_p]
    have p0 : ι p ≠ 0 := by simp [hp.out.ne_zero]
    have := hp.out.two_le
    exact ⟨p ^ n * (p - 1), Nat.mul_lt_mul_of_pos_left (show p - 1 < p by omega) (NeZero.pos (p ^ n)), by rw [mul_assoc]; exact Nat.mul_le_mul_left _ (by omega),
      associated_of_dvd_dvd (dvd_of_le L I (by rwa [← norm_ne_zero_iff, e, norm_ne_zero_iff]) e.ge) (dvd_of_le L I p0 e.le)⟩
  obtain ⟨q, q1, q2⟩ : ∃ q : ArtinGalois.AinfAnnulus.Q p →+* AnnulusBaseChange p O, (∀ a, AnnulusCohomology.sH p O a = q (algebraMap _ _ a)) ∧ ιQ p O (PolynomialVariableImage p O) = q (ArtinGalois.AinfAnnulus.X p) :=
    ⟨(algebraMap (AnnulusTensor p O) _).comp Algebra.TensorProduct.includeRight.toRingHom, fun _ => rfl, by
      rw [AnnulusCohomology.ιQ_eq, ArtinGalois.AinfAnnulus.baseChangeInclusion_apply_eq_tmul_one, PolynomialVariableImage, Algebra.TensorProduct.tmul_one_eq_one_tmul, ArtinGalois.AinfAnnulus.algebraMap_annulus_X]; rfl⟩
  refine isAnn_of (x := ιQ p O (PolynomialVariableImage p O)) (u := AnnulusCohomology.sH p O (ArtinGalois.AinfAnnulus.u p)) ?_ ?_ (by rw [← RingHom.map_pow, ← map_natCast (ιQ p O) p]; exact a.map _) lt le ?_ ?_ ?_
  · rw [AnnulusCohomology.ιQ_eq]; exact complete_self (ArtinGalois.AinfAnnulus.AnnulusTensorVariable p O)
  · rw [AnnulusCohomology.ιQ_eq]
    exact reg_complete (a := ArtinGalois.AinfAnnulus.AnnulusTensorVariable p O) (reg_tensor (p := p) (A := O) (B := ArtinGalois.AinfAnnulus.Q p)
      (fun a b e => Subtype.ext ((algebraMap ℚ_[p] (Qp p)).injective ((L.zp a).symm.trans ((congrArg ι e).trans (L.zp b)))))
      ((dvd_pow_self _ (by omega)).trans a.dvd) (by rw [ArtinGalois.AinfAnnulus.algebraMap_annulus_X]; exact seq_Q))
  · rw [indexedMap_apply, ← RingHom.map_pow, ArtinGalois.AinfAnnulus.u]
    exact congrArg _ (Nat.rec (by simp) (fun n ih => by rw [Function.iterate_succ_apply', ih, map_pow, frobenius_teichmuller₄, ← pow_mul, pow_succ']) n)
  · rw [q1, q2]; exact map_dvd q (dvd_mul_right _ _)
  · rw [q1, q2, ← q.map_pow]
    exact map_dvd q ⟨ArtinGalois.AinfAnnulus.Z p, by rw [ArtinGalois.AinfAnnulus.X, mul_assoc, ArtinGalois.AinfAnnulus.Y_mul_Z, map_pow, mul_pow_sub_one hp.out.ne_zero]⟩

theorem exp (h7 : 7 ≤ p) (f0 : 0 < f) (n0 : 0 < n) (hH : IsExt f H) {ρ τ} {c : Γ p → Fin d → O} (σ) (ne : σ ≠ τ)
    (h : ImExp H (ρU p O n ι ρ) (idem p f σ) fun g => ι ∘ c g) : AnnulusCohomology.Null p O f n ι H ρ τ c := by
  have := NeZero.of_pos f0
  obtain ⟨S, o, a, q, -, e1, e2⟩ := proj_eq L f0 τ
  obtain ⟨v, b, be, pl, h⟩ := h
  rw [mem_per] at be pl
  obtain ⟨m, w, k⟩ := clear (isAnn L I n0) h7 L.inj (ιQ p O)
    (fun a n => have n := (map_ne_zero_iff ι L.inj).2 n
      (exists_pow_lt_of_lt_one (norm_pos_iff.2 n) (Log.norm_p_lt (p := p))).imp fun m l => dvd_of_le L I n (by simpa using l.le))
    (fun a => ⟨_, (L.zp a).symm, (congrArg (AnnulusCohomology.sH p O) ((φA ^ n).commutes a)).trans (AnnulusCohomology.sH_algebraMap_padicInt a)⟩) (annulusBaseChangeAction p O)
    (fun g a => by rw [indexedMap_apply, indexedMap_apply, AnnulusCohomology.act_sH, Function.Commute.iterate_right (σA_φA g) n a]) AnnulusCohomology.act_ιQ S o a (fun i => q • idem p f τ * co b i)
    (fun i => by
      obtain ⟨n, x, y, m, e⟩ := DeRhamPeriods₂.mem_spn_iff_exists_sum_tmul.1 (be i)
      rw [← e2, e, Finset.sum_mul_sum]
      exact sum_mem fun l _ => sum_mem fun j _ => by
        rw [TensorProduct.smul_tmul', Algebra.TensorProduct.tmul_mul_tmul]; exact DeRhamPeriods₂.tmul_mem _ ((frobeniusBmax p).mul_mem (ai_mem _) (be_subset_frobeniusBmax (m j))))
    fun i => by
      rw [smul_mul_assoc]
      refine Submodule.smul_mem _ _ (DeRhamPeriods₂.mem_plus.2 fun s => ?_)
      obtain ⟨e, -, ov⟩ := exists_overHom p f
      by_cases t : e s = .ofAdd τ
      · simpa [DeRhamPeriods₂.component_idempotent f0, ov, t, ne.symm] using DeRhamPeriods₂.mem_plus.1 (pl i) s
      · simp [DeRhamPeriods₂.component_idempotent f0, ov, t]
  refine ⟨m, w, fun g hg => funext fun i => ?_⟩
  change p ^ m * (AnnulusCohomology.proj p O f n ι τ * ιQ p O (c g i)) = ιQ p O (cyclotomicTwistAtLevel p O n g) * ∑ k, ιQ p O (ρ g i k) * annulusBaseChangeAction p O g (w k) - w i
  rw [e1, k g i (c g i) fun j => cyclotomicTwistAtLevel p O n g * ρ g i j]
  · simp only [RingHom.map_mul, Finset.mul_sum, mul_assoc]
  have fix : ga g (q • idem p f τ) = q • idem p f τ := DeRhamPeriods₂.component_ext fun s => by by_cases t : P.Over f s τ <;> simp [t, DeRhamPeriods₂.component_idempotent f0, DeRhamPeriods₂.over_mul (hH.2 g hg)]
  rw [e2]; generalize q • idem p f τ = e at fix ⊢
  replace h := congr(e * co $(h g hg) i)
  unfold ρU at h
  rw [map_sub, Pi.sub_apply, coord_deRham_action, co_tmul] at h
  simpa [fix, mul_sub, Finset.mul_sum] using h

end ArtinSoluble.X.CohomologyInFamilies.AnnulusRing
