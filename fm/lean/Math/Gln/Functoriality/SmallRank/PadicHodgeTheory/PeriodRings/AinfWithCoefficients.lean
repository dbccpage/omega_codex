import Gln.Functoriality.SmallRank.PadicHodgeTheory.PeriodRings.AinfCompleteness
import Gln.Functoriality.SmallRank.PadicHodgeTheory.PotentialDiagonalisability.Statements
section

open scoped TensorProduct Matrix Classical
open Ideal

namespace PadicHodge.O
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem exists_open_subgroup_fix_of_smooth {T T' : Type} {σ : Γ p → T → T} {σ' : Γ p → T' → T'} {x y} (a : Smooth σ x)
    (b : Smooth σ' y) : ∃ H : Subgroup (Γ p), IsOpen (H : Set (Γ p)) ∧ ∀ g ∈ H, σ g x = x ∧ σ' g y = y := by
  obtain ⟨H, h1, h2⟩ := a
  obtain ⟨K, k1, k2⟩ := b
  exact ⟨H ⊓ K, h1.inter k1, fun g hg => ⟨h2 g hg.1, k2 g hg.2⟩⟩
theorem smooth_of_forall_fixed {T : Type} {σ : Γ p → T → T} {x} (h : ∀ g, σ g x = x) : Smooth σ x :=
  ⟨⊤, isOpen_univ, fun g _ => h g⟩
theorem two_x {x y : Fl p} (a : nF x < 1) (b : nF y < 1) : ∃ z, nF z < 1 ∧ z ∣ x ∧ z ∣ y := by
  rcases le_total (nF x) (nF y) with h | h
  · exact ⟨y, b, (tilt_dvd_iff_nF_le _ _).2 h, dvd_rfl⟩
  · exact ⟨x, a, dvd_rfl, (tilt_dvd_iff_nF_le _ _).2 h⟩
theorem tiltNorm_zero_lt_one : nF (0 : Fl p) < 1 := by rw [tiltNorm_zero]; exact one_pos

section abs
variable {T : Type} [CommRing T] (t : Ainf p →+* T) (π : T →+* T) (σ : Γ p → T →+* T)
def NiceSubring : Subring T where
  carrier := {r | (∃ x, nF x < 1 ∧ t (tm x) ∣ r - π r) ∧ Smooth (fun g => σ g) (π r)}
  mul_mem' := by
    rintro r s ⟨⟨x, x1, x2⟩, r2⟩ ⟨⟨y, y1, y2⟩, s2⟩
    obtain ⟨z, z1, z2, z3⟩ := two_x x1 y1
    obtain ⟨H, h1, h2⟩ := exists_open_subgroup_fix_of_smooth r2 s2
    refine ⟨⟨z, z1, ?_⟩, H, h1, fun g hg => ?_⟩
    · have : r * s - π (r * s) = r * (s - π s) + (r - π r) * π s := by rw [map_mul]; ring
      rw [this]
      exact dvd_add (((map_dvd t (map_dvd _ z3)).trans y2).mul_left _)
        (((map_dvd t (map_dvd _ z2)).trans x2).mul_right _)
    · simp only [map_mul, (h2 g hg).1, (h2 g hg).2]
  add_mem' := by
    rintro r s ⟨⟨x, x1, x2⟩, r2⟩ ⟨⟨y, y1, y2⟩, s2⟩
    obtain ⟨z, z1, z2, z3⟩ := two_x x1 y1
    obtain ⟨H, h1, h2⟩ := exists_open_subgroup_fix_of_smooth r2 s2
    refine ⟨⟨z, z1, ?_⟩, H, h1, fun g hg => ?_⟩
    · have : r + s - π (r + s) = (s - π s) + (r - π r) := by rw [map_add]; ring
      rw [this]
      exact dvd_add ((map_dvd t (map_dvd _ z3)).trans y2) ((map_dvd t (map_dvd _ z2)).trans x2)
    · simp only [map_add, (h2 g hg).1, (h2 g hg).2]
  one_mem' := ⟨⟨0, tiltNorm_zero_lt_one, by simp⟩, smooth_of_forall_fixed (by simp)⟩
  zero_mem' := ⟨⟨0, tiltNorm_zero_lt_one, by simp⟩, smooth_of_forall_fixed (by simp)⟩
  neg_mem' := by
    rintro r ⟨⟨x, x1, x2⟩, H, h1, h2⟩
    refine ⟨⟨x, x1, ?_⟩, H, h1, fun g hg => by simp only [map_neg, h2 g hg]⟩
    rw [map_neg, ← neg_sub', dvd_neg]; exact x2
variable {t π σ}
theorem mem_niceSubring_of_proj_eq {r : T} (h : π r = r) (h' : Smooth (fun g => σ g) r) : r ∈ NiceSubring t π σ :=
  ⟨⟨0, tiltNorm_zero_lt_one, by simp [h]⟩, by rwa [h]⟩
theorem inv_mem_niceSubring {u : Tˣ} (h : u.val ∈ NiceSubring t π σ) : u⁻¹.val ∈ NiceSubring t π σ := by
  obtain ⟨⟨x, x1, x2⟩, H, h1, h2⟩ := h
  have e : π u * π u⁻¹.val = 1 := by rw [← map_mul]; simp
  refine ⟨⟨x, x1, ?_⟩, H, h1, fun g hg => ?_⟩
  · have : u⁻¹.val - π u⁻¹.val = -(u⁻¹.val * π u⁻¹.val) * (u - π u) := by
      linear_combination (-u⁻¹.val) * e + π u⁻¹.val * u.inv_mul
    rw [this]; exact x2.mul_left _
  · have e' := congrArg (σ g) e
    have := h2 g hg
    simp only [map_mul, map_one] at e' this ⊢
    rw [this] at e'
    linear_combination π u⁻¹.val * e' - σ g (π u⁻¹.val) * e
theorem map_mem_niceSubring {T' : Type} [CommRing T'] {t' : Ainf p →+* T'} {π' : T' →+* T'} {σ' : Γ p → T' →+* T'}
    (f : T →+* T') (h1 : ∀ x, nF x < 1 → ∃ y, nF y < 1 ∧ f (t (tm x)) = t' (tm y))
    (h2 : ∀ r, π' (f r) = f (π r)) (h3 : ∀ g r, σ' g (f r) = f (σ g r)) {r} (h : r ∈ NiceSubring t π σ) :
    f r ∈ NiceSubring t' π' σ' := by
  obtain ⟨⟨x, x1, x2⟩, H, k1, k2⟩ := h
  obtain ⟨y, y1, y2⟩ := h1 x x1
  refine ⟨⟨y, y1, ?_⟩, H, k1, fun g hg => ?_⟩
  · rw [h2, ← map_sub, ← y2]; exact map_dvd f x2
  · have := k2 g hg
    simp only [h2, h3] at this ⊢
    rw [this]
end abs

theorem coeffTensorMap_tmul {A : Type} [CommRing A] [Algebra ℤ_[p] A] {B B' : Type} [CommRing B] [Algebra ℤ_[p] B]
    [CommRing B'] [Algebra ℤ_[p] B'] (f : B →ₐ[ℤ_[p]] B') (a : A) (b : B) :
    coeffTensorMap A f (a ⊗ₜ b) = a ⊗ₜ f b := rfl
theorem ainfProj_teichmuller (x : Fl p) : piA p (tm x) = tm (pi0 p x) := WittVector.map_teichmuller _ _ _
theorem ainfProj_galois (g : Γ p) (a) : piA p (σA g a) = σA g (piA p a) := WittVector.ext fun _ => fl1.pi0_σ g _
theorem ainfProj_frobenius (a) : piA p (φA a) = φA (piA p a) := WittVector.ext fun _ => map_pow (pi0 p) _ _
theorem residueProj_eq_self {x : Fl p} (h : IsFrobeniusPeriodic x) : pi0 p x = x := pi0_eq h (by rw [sub_self]; exact tiltNorm_zero_lt_one)
theorem Fb_pi0_apply (x : Fl p) : IsFrobeniusPeriodic (pi0 p x) := (pi0_spec x).2
theorem pi0_small {x : Fl p} : pi0 p x = 0 ↔ nF x < 1 :=
  ⟨fun h => by simpa [h] using (pi0_spec x).1,
    fun h => pi0_eq ⟨1, one_pos, by simp [(Fact.out : p.Prime).ne_zero]⟩ (by rwa [sub_zero])⟩
theorem _root_.PadicHodge.IsFrobeniusPeriodic.sm {x : Fl p} (h : IsFrobeniusPeriodic x) : Smooth (fun g => σF g) x :=
  let ⟨n, a, b⟩ := h; (fl1.pi0_fix x n a b).2
theorem mπ_eq (A : Type) [CommRing A] [Algebra ℤ_[p] A] : mπ p A = ⟨AlgHom.id _ _, piA p, pi_J⟩ :=
  dif_pos pi_J

variable {E : PadicCoeffField p}
variable (E) in
def iT : Ainf p →+* IntegersTensorAinf E := (Algebra.TensorProduct.includeRight (R := ℤ_[p]) (A := OE E)).toRingHom
theorem ainfInclusion_eq_one_tmul (b) : iT E b = 1 ⊗ₜ b := rfl
theorem aT_eq (a : OE E) : algebraMap _ (IntegersTensorAinf E) a = a ⊗ₜ 1 := rfl
theorem tmul_eq (a : OE E) (b) : a ⊗ₜ b = algebraMap _ (IntegersTensorAinf E) a * iT E b := by simp [ainfInclusion_eq_one_tmul]
theorem T_ext {S : Type} [CommRing S] {f g : IntegersTensorAinf E →+* S}
    (h1 : ∀ a, f (algebraMap (OE E) _ a) = g (algebraMap _ _ a)) (h2 : ∀ b, f (iT E b) = g (iT E b)) :
    f = g := by
  refine RingHom.ext fun r => ?_
  induction r using TensorProduct.induction_on with
  | zero => simp
  | add x y a b => rw [map_add, map_add, a, b]
  | tmul a b => rw [tmul_eq, map_mul, map_mul, h1, h2]
theorem cmap_iT_eq_iT_map (f : Ainf p →ₐ[ℤ_[p]] Ainf p) (b) : coeffTensorMap (OE E) f (iT E b) = iT E (f b) := rfl
theorem coeffTensorMap_comm {f g f' g' : Ainf p →ₐ[ℤ_[p]] Ainf p} (h : ∀ a, f (g a) = f' (g' a)) (r : IntegersTensorAinf E) :
    coeffTensorMap _ f (coeffTensorMap _ g r) = coeffTensorMap _ f' (coeffTensorMap _ g' r) := by
  induction r using TensorProduct.induction_on with
  | zero => simp
  | add x y a b => simp only [map_add, a, b]
  | tmul a b => simp only [coeffTensorMap_tmul, h]
variable (E) in
def NiceElementSubalgebra : Subalgebra (OE E) (IntegersTensorAinf E) where
  toSubsemiring := (NiceSubring (iT E) (coeffTensorMap _ (piA p)).toRingHom
    fun g => (coeffTensorMap _ (σA g)).toRingHom).toSubsemiring
  algebraMap_mem' a := mem_niceSubring_of_proj_eq ((coeffTensorMap _ (piA p)).commutes a) (smooth_of_forall_fixed fun g => (coeffTensorMap _ (σA g)).commutes a)
theorem mem_niceTensor_iff_nice {r : IntegersTensorAinf E} : r ∈ NiceElementSubalgebra E ↔ Nice r := Iff.rfl
theorem cmap_frobenius_mem_NT {r : IntegersTensorAinf E} (h : r ∈ NiceElementSubalgebra E) : coeffTensorMap _ φA r ∈ NiceElementSubalgebra E :=
  map_mem_niceSubring (coeffTensorMap _ φA).toRingHom (fun x hx => ⟨x ^ p, by
    rw [tiltNorm_pow₃]; exact pow_lt_one₀ (tiltNorm_nonneg₄ _) hx (Fact.out : p.Prime).ne_zero,
    congrArg (iT E) (frobenius_teichmuller_ainf₂ x)⟩) (coeffTensorMap_comm ainfProj_frobenius) (fun g => coeffTensorMap_comm (σA_φA g)) h
theorem units_inv_mem_NT {u : (IntegersTensorAinf E)ˣ} (h : u.val ∈ NiceElementSubalgebra E) : u⁻¹.val ∈ NiceElementSubalgebra E := inv_mem_niceSubring h
theorem iT_tm_mem_NT_of_Fb {x : Fl p} (h : IsFrobeniusPeriodic x) : iT E (tm x) ∈ NiceElementSubalgebra E :=
  mem_niceSubring_of_proj_eq (congrArg (iT E) ((ainfProj_teichmuller x).trans (congrArg tm (residueProj_eq_self h)))) (let ⟨H, a, b⟩ := h.sm
    ⟨H, a, fun g hg => congrArg (iT E) ((galois_teichmuller_ainf g x).trans (congrArg tm (b g hg)))⟩)
theorem π_small {x : Fl p} (h : nF x < 1) : coeffTensorMap _ (piA p) (iT E (tm x)) = 0 := by
  rw [cmap_iT_eq_iT_map, ainfProj_teichmuller, pi0_small.2 h, tm, WittVector.teichmuller_zero, map_zero]
theorem iT_tm_mem_NT_of_nF_lt_one {x : Fl p} (h : nF x < 1) : iT E (tm x) ∈ NiceElementSubalgebra E :=
  ⟨⟨x, h, by erw [π_small h, sub_zero]⟩, by erw [π_small h]; exact smooth_of_forall_fixed fun g => map_zero _⟩
section
variable {A : Type} [CommRing A] [Algebra ℤ_[p] A]
theorem tensorAinfMap_tmul (o : OE E →ₐ[ℤ_[p]] A) (a b) : toR o (a ⊗ₜ b) = algebraMap _ _ (o a ⊗ₜ[ℤ_[p]] b) :=
  (mx o).R_tmul a b
theorem morphism_tensorAinfMap (o : OE E →ₐ[ℤ_[p]] A) (m : Mor p A A) (h : ∀ a, m.x a = a) (r) :
    m.R (toR o r) = toR o (coeffTensorMap _ m.f r) := by
  induction r using TensorProduct.induction_on with
  | zero => simp
  | add x y a b => simp only [map_add, a, b]
  | tmul a b => rw [coeffTensorMap_tmul, tensorAinfMap_tmul, tensorAinfMap_tmul, m.R_tmul, h]
theorem niceR_toR_of_mem_NT (o : OE E →ₐ[ℤ_[p]] A) {r : IntegersTensorAinf E} (h : r ∈ NiceElementSubalgebra E) : IsNiceWithCoefficients (toR o r) :=
  map_mem_niceSubring (t' := iR p A) (π' := (mπ p A).R) (σ' := fun g => (mσ A g).R) (toR o)
    (fun x hx => ⟨x, hx, (mx o).morphism_map_ainf _⟩)
    (fun r => by rw [mπ_eq]; exact morphism_tensorAinfMap o _ (fun _ => rfl) r)
    (fun g r => morphism_tensorAinfMap o _ (fun _ => rfl) r) h
theorem exists_subring_isNiceWithCoefficients : ∃ S : Subring (AinfWithCoefficients p A), (∀ r, r ∈ S ↔ IsNiceWithCoefficients r) ∧ ∀ a, aR p A a ∈ S :=
  ⟨NiceSubring (iR p A) (mπ p A).R fun g => (mσ A g).R, fun _ => Iff.rfl, fun a =>
    mem_niceSubring_of_proj_eq (by rw [mπ_eq, Mor.morphism_map_coeff]; rfl) (smooth_of_forall_fixed fun g => (mσ A g).morphism_map_coeff a)⟩
end

theorem red_tmul (ψ : SpecialFibreComponents E) (a b) : red ψ (a ⊗ₜ b) = ψ a * c0 b := rfl
theorem reduction_ainfInclusion (ψ : SpecialFibreComponents E) (b) : red ψ (iT E b) = c0 b := by rw [ainfInclusion_eq_one_tmul, red_tmul, map_one, one_mul]
theorem red_aT (ψ : SpecialFibreComponents E) (a) : red ψ (algebraMap _ _ a) = ψ a := by
  rw [aT_eq, red_tmul, map_one, mul_one]
theorem red_φ (ψ : SpecialFibreComponents E) (r) : red ψ (coeffTensorMap _ φA r) = red (frobeniusInvComponent ψ) r ^ p := by
  induction r using TensorProduct.induction_on with
  | zero => simp [(Fact.out : p.Prime).ne_zero]
  | add x y a b => simp only [map_add, a, b, add_pow_char]
  | tmul a b =>
    rw [coeffTensorMap_tmul, red_tmul, red_tmul, mul_pow]
    congr 1
    exact ((frobeniusEquiv (Fl p) p).apply_symm_apply (ψ a)).symm
def sO (σ : Sg E) : OE E →ₐ[ℤ_[p]] ℂ_[p] where
  toFun a := ((σ ⟨a, a.2.1⟩ : Qp p) : ℂ_[p])
  map_one' := by rw [show (⟨((1 : OE E) : Qp p), _⟩ : E) = 1 from rfl, map_one]; rfl
  map_zero' := by rw [show (⟨((0 : OE E) : Qp p), _⟩ : E) = 0 from rfl, map_zero]; rfl
  map_mul' a b := by
    rw [show (⟨((a * b : OE E) : Qp p), _⟩ : E) = ⟨a, a.2.1⟩ * ⟨b, b.2.1⟩ from rfl, map_mul]
    exact map_mul (algebraMap (Qp p) ℂ_[p]) _ _
  map_add' a b := by
    rw [show (⟨((a + b : OE E) : Qp p), _⟩ : E) = ⟨a, a.2.1⟩ + ⟨b, b.2.1⟩ from rfl, map_add]
    exact map_add (algebraMap (Qp p) ℂ_[p]) _ _
  commutes' z := by
    rw [show (⟨((algebraMap ℤ_[p] (OE E) z : OE E) : Qp p), _⟩ : E) = algebraMap ℚ_[p] E z from rfl,
      AlgHom.commutes]
    rfl
def thS (σ : Sg E) : IntegersTensorAinf E →+* ℂ_[p] := (Algebra.TensorProduct.productMap (sO σ)
  ⟨(𝓞_ℂ_[p]).subtype.comp (θ p), θ_alg⟩).toRingHom
theorem isTheta_thetaEmbedding (σ : Sg E) : IsTh σ (thS σ) := fun _ _ => rfl
theorem _root_.PadicHodge.IsTh.eq {σ : Sg E} {f} (h : IsTh σ f) : f = thS σ :=
  T_ext (fun a => (h a 1).trans (isTheta_thetaEmbedding σ a 1).symm) fun b => (h 1 b).trans (isTheta_thetaEmbedding σ 1 b).symm
theorem thetaEmbedding_ainfInclusion (σ : Sg E) (b) : thS σ (iT E b) = θ p b := by
  rw [ainfInclusion_eq_one_tmul, isTheta_thetaEmbedding]; exact (congrArg (· * _) (map_one (sO σ))).trans (one_mul _)
theorem thetaEmbedding_algebraMap (σ : Sg E) (a) : thS σ (algebraMap _ _ a) = sO σ a := by
  rw [aT_eq, isTheta_thetaEmbedding, map_one]; exact mul_one _
theorem norm_embedding_eq₂ (σ : Sg E) (a : E) : ‖σ a‖ = ‖(a : Qp p)‖ := by
  let γ : Γ p := AlgEquiv.ofBijective (σ.liftNormal (Qp p)) (AlgHom.normal_bijective _ _ _ _)
  rw [← norm_gal γ (a : Qp p)]
  exact congrArg norm (σ.liftNormal_commutes (Qp p) a).symm
theorem norm_embedding_integer (σ : Sg E) (a : OE E) : ‖sO σ a‖ = ‖(a : Qp p)‖ :=
  (PadicComplex.norm_extends p _).trans (norm_embedding_eq₂ σ _)
theorem norm_thetaEmbedding_le_one (σ : Sg E) (r) : ‖thS σ r‖ ≤ 1 := by
  induction r using TensorProduct.induction_on with
  | zero => simp
  | add x y a b => rw [map_add]; exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le a b)
  | tmul a b =>
    rw [tmul_eq, map_mul, thetaEmbedding_algebraMap, thetaEmbedding_ainfInclusion, norm_mul, norm_embedding_integer]
    exact mul_le_one₀ a.2.2 (norm_nonneg _) (nOC _)

end
end PadicHodge.O
end
section

open scoped TensorProduct Matrix Classical
open Ideal Polynomial

namespace PadicHodge.O
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem split_abs {k F S : Type} [Field k] [Finite k] [CharP k p] [CommRing F] [CommRing S]
    (i : k →+* S) (j : F →+* S) (ψ0 : k →+* F) (α : k) (r : S)
    (h : ∀ ψ : k →+* F, i α - j (ψ α) ∣ r) : r = 0 := by
  let _ : Algebra (ZMod p) k := ZMod.algebra k p
  have := Fintype.ofFinite k
  obtain ⟨n, -, hn⟩ := FiniteField.card k p
  rcases subsingleton_or_nontrivial S with hS | hS
  · exact Subsingleton.elim _ _
  have : CharP S p := (i.charP_iff_charP p).1 inferInstance
  have hα : IsIntegral (ZMod p) α := .of_finite _ _
  have hs := (Normal.splits (inferInstance : Normal (ZMod p) k) α).eq_prod_roots_of_monic
    ((minpoly.monic hα).map _)
  have h0 : (((minpoly (ZMod p) α).map (algebraMap _ k)).roots.map fun β => i α - j (ψ0 β)).prod = 0 := by
    have e1 := congrArg (fun q : k[X] => (q.map (j.comp ψ0)).eval (i α)) hs
    simp only [Polynomial.map_multiset_prod, eval_multiset_prod, Multiset.map_map, Function.comp_def,
      Polynomial.map_sub, map_X, map_C, eval_sub, eval_X, eval_C, RingHom.comp_apply] at e1
    rw [← e1, Polynomial.map_map, RingHom.ext_zmod ((j.comp ψ0).comp _) (i.comp (algebraMap _ k)),
      ← Polynomial.map_map, eval_map, eval₂_hom, eval_map_algebraMap, minpoly.aeval, map_zero]
  have key : ∀ s : Multiset k, (∀ β ∈ s, aeval β (minpoly (ZMod p) α) = 0) →
      (s.map fun β => i α - j (ψ0 β)).prod ^ (Fintype.card k - 1) * r = r := fun s => by
    induction s using Multiset.induction_on with
    | empty => simp
    | cons β s ih =>
      intro hs
      rw [Multiset.map_cons, Multiset.prod_cons, mul_pow, mul_assoc,
        ih fun b hb => hs b (Multiset.mem_cons_of_mem hb)]
      obtain ⟨g, hg⟩ := minpoly.exists_algEquiv_of_root' hα.isAlgebraic (hs β (Multiset.mem_cons_self _ _))
      obtain ⟨c, hc⟩ := h (ψ0.comp g.toRingEquiv.toRingHom)
      have e : (ψ0.comp g.toRingEquiv.toRingHom) α = ψ0 β := congrArg ψ0 hg
      rw [e] at hc
      rw [hc, ← mul_assoc, ← pow_succ, Nat.sub_add_cancel Fintype.card_pos, hn, sub_pow_char_pow,
        ← map_pow, ← map_pow, ← map_pow, ← hn, FiniteField.pow_card, FiniteField.pow_card]
  have := key ((minpoly (ZMod p) α).map (algebraMap _ k)).roots fun β hβ => by
    simpa using (mem_roots'.1 hβ).2
  rw [h0, zero_pow (by have := Fintype.one_lt_card (α := k); omega), zero_mul] at this
  exact this.symm

theorem fin_fix {R : Type} [CommRing R] [IsDomain R] {q : ℕ} (hq : 1 < q) : {x : R | x ^ q = x}.Finite := by
  have hne : (X ^ q - X : R[X]) ≠ 0 := fun h => by
    have := congrArg (coeff · q) h
    simp [coeff_X, hq.ne] at this
  exact (X ^ q - X : R[X]).roots.toFinset.finite_toSet.subset fun x hx => by
    simp [hne, sub_eq_zero]; exact hx
theorem teichmuller_ainf_zero : tm (0 : Fl p) = 0 := WittVector.teichmuller_zero p
variable {E : PadicCoeffField p}
theorem O_dvd {a : OE E} (ha : a ≠ 0) (b : OE E) : a ∣ b ↔ ‖(b : Qp p)‖ ≤ ‖(a : Qp p)‖ := by
  have h0 : (a : Qp p) ≠ 0 := fun h => ha (Subtype.ext h)
  constructor
  · rintro ⟨c, rfl⟩
    rw [MulMemClass.coe_mul, norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) c.2.2
  · intro h
    refine ⟨⟨b / a, div_mem b.2.1 a.2.1, ?_⟩, Subtype.ext ?_⟩
    · rwa [norm_div, div_le_one (norm_pos_iff.2 h0)]
    · exact (mul_div_cancel₀ _ h0).symm
theorem O_unit {a : OE E} (h : ¬ ‖(a : Qp p)‖ < 1) : IsUnit a := by
  have h0 : a ≠ 0 := fun e => h (by simp [e])
  exact isUnit_of_dvd_one ((O_dvd h0 1).2 (by simpa using h))
theorem p_dvd_pow {a : OE E} (h : ‖(a : Qp p)‖ < 1) : ∃ e, (p : OE E) ∣ a ^ e := by
  obtain ⟨e, he⟩ := exists_pow_lt_of_lt_one (norm_p_padicComplex_pos (p := p)) h
  exact ⟨e, by simpa using (p_pow_dvd_integers_iff_norm_le E 1 (a ^ e)).2 (by simpa using he.le)⟩
theorem J_small (ψ : SpecialFibreComponents E) {a : OE E} (h : ‖(a : Qp p)‖ < 1) : ψ a = 0 := by
  obtain ⟨e, c, hc⟩ := p_dvd_pow h
  have := congrArg ψ hc
  rw [map_pow, map_mul, map_natCast, CharP.cast_eq_zero, zero_mul] at this
  exact pow_eq_zero_iff'.1 this |>.1
section
variable {ϖ : OE E} (hϖ : IsUnif E ϖ)
include hϖ
theorem u_ne : ϖ ≠ 0 := fun h => hϖ.2.1 (congrArg Subtype.val h)
theorem u_dvd (a : OE E) : ϖ ∣ a ↔ ‖(a : Qp p)‖ < 1 := by
  rw [O_dvd (u_ne hϖ)]
  exact ⟨fun h => h.trans_lt hϖ.2.2.1, hϖ.2.2.2 _ a.2.1⟩
theorem u_dvd_p : ϖ ∣ (p : OE E) := (u_dvd hϖ _).2 (by simpa [npQ] using norm_p_lt (p := p))
theorem u_max : (span {ϖ}).IsMaximal := by
  refine isMaximal_iff.2 ⟨fun h => ?_, fun J x hJ hx hx' => ?_⟩
  · simpa using (u_dvd hϖ _).1 (mem_span_singleton.1 h)
  · rw [mem_span_singleton, u_dvd hϖ] at hx
    exact (eq_top_iff_one _).1 (eq_top_of_isUnit_mem _ hx' (O_unit hx))
theorem uniformizer_dvd_p_tensor : algebraMap _ (IntegersTensorAinf E) ϖ ∣ p := by simpa using map_dvd (algebraMap _ (IntegersTensorAinf E)) (u_dvd_p hϖ)
theorem lift_mod (ψ : SpecialFibreComponents E) (α : OE E) (hα : ∀ a : OE E, ϖ ∣ a ∨ ∃ n, ϖ ∣ a - α ^ n) (r : IntegersTensorAinf E) :
    r - iT E (tm (red ψ r)) ∈ span {algebraMap _ (IntegersTensorAinf E) ϖ, algebraMap _ _ α - iT E (tm (ψ α))} := by
  set I : Ideal (IntegersTensorAinf E) := span {algebraMap _ (IntegersTensorAinf E) ϖ, algebraMap _ _ α - iT E (tm (ψ α))}
  have h1 : ∀ x, algebraMap _ (IntegersTensorAinf E) ϖ ∣ x → x ∈ I := fun x ⟨c, hc⟩ =>
    hc ▸ mul_mem_right _ _ (subset_span (by simp))
  have h2 : ∀ b, c0 b = 0 → iT E b ∈ I := fun b hb => h1 _ ((uniformizer_dvd_p_tensor hϖ).trans (by
    simpa using map_dvd (iT E) ((p_dvd_iff b).2 hb)))
  have h3 : ∀ a : OE E, algebraMap _ _ a - iT E (tm (ψ a)) ∈ I := fun a => by
    rcases hα a with h | ⟨n, h⟩
    · rw [J_small ψ ((u_dvd hϖ a).1 h), tm, WittVector.teichmuller_zero, map_zero, sub_zero]
      exact h1 _ (map_dvd _ h)
    · have e : ψ a = ψ α ^ n := by rw [← map_pow, ← sub_eq_zero, ← map_sub, J_small ψ ((u_dvd hϖ _).1 h)]
      have := add_mem (h1 _ (map_dvd _ h)) (mem_of_dvd I (sub_dvd_pow_sub_pow _ _ n)
        (subset_span (by simp) : algebraMap _ _ α - iT E (tm (ψ α)) ∈ I))
      rw [e, tiltTeichmuller_pow, map_pow]
      rwa [map_sub, map_pow, sub_add_sub_cancel] at this
  induction r using TensorProduct.induction_on with
  | zero => simp [tm]
  | add x y a b =>
    have := sub_mem (add_mem a b) (h2 (tm (red ψ x + red ψ y) - tm (red ψ x) - tm (red ψ y))
      (by simp only [map_sub, coeffZero_teichmuller]; ring))
    rw [map_add]
    convert this using 1
    simp only [map_sub]; ring
  | tmul a b =>
    have := add_mem (mul_mem_right (iT E b) _ (h3 a)) (mul_mem_left _ (iT E (tm (ψ a)))
      (h2 (b - tm (c0 b)) (by simp only [map_sub, coeffZero_teichmuller, sub_self])))
    rw [red_tmul, tmul_eq, tiltTeichmuller_mul]
    convert this using 1
    simp only [map_sub, map_mul]; ring

variable [FiniteDimensional ℚ_[p] E]
theorem k_fin : Finite (OE E ⧸ span {ϖ}) := by
  by_contra hI
  rw [not_finite_iff_infinite] at hI
  let u := Infinite.natEmbedding (OE E ⧸ span {ϖ})
  choose v hv using fun n => Ideal.Quotient.mk_surjective (u n)
  obtain ⟨m, n, hmn, h1⟩ := pigeonE E v one_pos
  refine hmn.ne (u.injective ?_)
  rw [← hv, ← hv, Ideal.Quotient.eq, mem_span_singleton, u_dvd hϖ]
  exact h1
theorem ex_gen : ∃ (α : OE E) (f : ℕ), 0 < f ∧ (∀ a : OE E, ϖ ∣ a ^ p ^ f - a) ∧
    ∀ a : OE E, ϖ ∣ a ∨ ∃ n, ϖ ∣ a - α ^ n := by
  have := u_max hϖ
  have := k_fin hϖ
  let _ := Ideal.Quotient.field (span {ϖ})
  have := Fintype.ofFinite (OE E ⧸ span {ϖ})
  have : CharP (OE E ⧸ span {ϖ}) p := (CharP.charP_iff_prime_eq_zero Fact.out).2 (by
    rw [← map_natCast (Ideal.Quotient.mk _), Ideal.Quotient.eq_zero_iff_mem, mem_span_singleton]
    exact u_dvd_p hϖ)
  obtain ⟨n, -, hn⟩ := FiniteField.card (OE E ⧸ span {ϖ}) p
  obtain ⟨g, hg⟩ := IsCyclic.exists_monoid_generator (α := (OE E ⧸ span {ϖ})ˣ)
  obtain ⟨α, hα⟩ := Ideal.Quotient.mk_surjective g.val
  refine ⟨α, n, n.pos, fun a => ?_, fun a => ?_⟩
  · rw [← mem_span_singleton, ← Ideal.Quotient.eq, map_pow, ← hn, FiniteField.pow_card]
  · by_cases h : Ideal.Quotient.mk (span {ϖ}) a = 0
    · exact .inl (mem_span_singleton.1 (Ideal.Quotient.eq_zero_iff_mem.1 h))
    · obtain ⟨m, hm⟩ := hg (Units.mk0 _ h)
      refine .inr ⟨m, ?_⟩
      rw [← mem_span_singleton, ← Ideal.Quotient.eq, map_pow, hα]
      exact (congrArg Units.val hm).symm
theorem map_eq_zero_of_reduction_eq_zero (ψ0 : SpecialFibreComponents E) (r : IntegersTensorAinf E) (h : ∀ ψ, red ψ r = 0) {S : Type} [CommRing S] (π : IntegersTensorAinf E →+* S)
    (hπ : π (algebraMap _ _ ϖ) = 0) : π r = 0 := by
  have := u_max hϖ
  have := k_fin hϖ
  let _ := Ideal.Quotient.field (span {ϖ})
  have : CharP (OE E ⧸ span {ϖ}) p := (CharP.charP_iff_prime_eq_zero Fact.out).2 (by
    rw [← map_natCast (Ideal.Quotient.mk _), Ideal.Quotient.eq_zero_iff_mem, mem_span_singleton]
    exact u_dvd_p hϖ)
  obtain ⟨α, f, -, -, hα⟩ := ex_gen hϖ
  have hp : ∀ x, algebraMap _ (IntegersTensorAinf E) ϖ ∣ x → π x = 0 := fun x ⟨c, hc⟩ => by
    rw [hc, map_mul, hπ, zero_mul]
  have h2 : ∀ b, c0 b = 0 → π (iT E b) = 0 := fun b hb => hp _ ((uniformizer_dvd_p_tensor hϖ).trans (by
    simpa using map_dvd (iT E) ((p_dvd_iff b).2 hb)))
  have hs : Function.Surjective (c0 (p := p)) := fun x => ⟨tm x, coeffZero_teichmuller x⟩
  let j : Fl p →+* _ := c0.liftOfSurjective hs ⟨π.comp (iT E), fun b hb => h2 b hb⟩
  have hj : ∀ x, j x = π (iT E (tm x)) := fun x => by
    conv_lhs => rw [← coeffZero_teichmuller x]
    exact c0.liftOfSurjective_comp_apply hs _ _
  refine split_abs (p := p) (Ideal.Quotient.lift (span {ϖ}) (π.comp (algebraMap _ _)) fun a ha =>
    hp _ (map_dvd _ (mem_span_singleton.1 ha))) j (Ideal.Quotient.lift (span {ϖ}) ψ0.toRingHom
      fun a ha => J_small ψ0 ((u_dvd hϖ a).1 (mem_span_singleton.1 ha))) (Ideal.Quotient.mk _ α) _
    fun ψ => ?_
  let ψ' : SpecialFibreComponents E := ⟨ψ.comp (Ideal.Quotient.mk _), fun z => RingHom.congr_fun
    (padicInt_ringHom_ext_of_separated (fun x h => by simpa using h 1) ((ψ.comp (Ideal.Quotient.mk _)).comp (algebraMap _ _)) _) z⟩
  have := lift_mod hϖ ψ' α hα r
  rw [h ψ', teichmuller_ainf_zero, map_zero, sub_zero, mem_span_pair] at this
  obtain ⟨a, b, e⟩ := this
  refine Dvd.intro_left (π b) ?_
  rw [← e, map_add, hp _ (dvd_mul_left _ _), zero_add, map_mul, map_sub, hj]
  rfl
theorem red_ker (ψ0 : SpecialFibreComponents E) (r : IntegersTensorAinf E) : (∀ ψ, red ψ r = 0) ↔ algebraMap _ _ ϖ ∣ r :=
  ⟨fun h => mem_span_singleton.1 (Ideal.Quotient.eq_zero_iff_mem.1 (map_eq_zero_of_reduction_eq_zero hϖ ψ0 r h
    (S := IntegersTensorAinf E ⧸ span {algebraMap _ (IntegersTensorAinf E) ϖ}) (Ideal.Quotient.mk _)
    (Ideal.Quotient.eq_zero_iff_mem.2 (mem_span_singleton_self _)))),
    fun ⟨c, hc⟩ ψ => by rw [hc, map_mul, red_aT, J_small ψ hϖ.2.2.1, zero_mul]⟩
end

variable [FiniteDimensional ℚ_[p] E]
theorem ex_u : ∃ ϖ : OE E, IsUnif E ϖ := let ⟨ϖ, h⟩ := ex_unif E; ⟨⟨ϖ, h.1, h.2.2.1.le⟩, h⟩
theorem component_mem_residueField (ψ : SpecialFibreComponents E) (a : OE E) : IsFrobeniusPeriodic (ψ a) := by
  obtain ⟨ϖ, hϖ⟩ := ex_u (E := E)
  obtain ⟨α, f, h1, h2, -⟩ := ex_gen hϖ
  exact ⟨f, h1, by rw [← map_pow, ← sub_eq_zero, ← map_sub, J_small ψ ((u_dvd hϖ _).1 (h2 a))]⟩
theorem ex_sep : ∃ (α : OE E) (f : ℕ), 0 < f ∧ (∀ ψ : SpecialFibreComponents E, ψ α ^ p ^ f = ψ α) ∧
    Function.Injective fun ψ : SpecialFibreComponents E => ψ α := by
  obtain ⟨ϖ, hϖ⟩ := ex_u (E := E)
  obtain ⟨α, f, h1, h2, h3⟩ := ex_gen hϖ
  refine ⟨α, f, h1, fun ψ => ?_, fun ψ ψ' h => AlgHom.ext fun a => ?_⟩
  · rw [← map_pow, ← sub_eq_zero, ← map_sub, J_small ψ ((u_dvd hϖ _).1 (h2 α))]
  · rcases h3 a with e | ⟨n, e⟩
    · rw [J_small ψ ((u_dvd hϖ a).1 e), J_small ψ' ((u_dvd hϖ a).1 e)]
    · have a1 := J_small ψ ((u_dvd hϖ _).1 e)
      have a2 := J_small ψ' ((u_dvd hϖ _).1 e)
      rw [map_sub, sub_eq_zero, map_pow] at a1 a2
      rw [a1, a2]; exact congrArg (· ^ n) h
instance J_fin : Finite (SpecialFibreComponents E) := by
  obtain ⟨α, f, h1, h2, h3⟩ := ex_sep (E := E)
  have hq : 1 < p ^ f := Nat.one_lt_pow h1.ne' (Fact.out : p.Prime).one_lt
  exact Set.finite_univ_iff.1 (((fin_fix hq).preimage h3.injOn).subset fun ψ _ => h2 ψ)
theorem ex_eta (ψ : SpecialFibreComponents E) : ∃ η : IntegersTensorAinf E, ∀ ψ', red ψ' η = if ψ' = ψ then 1 else 0 := by
  obtain ⟨α, f, h1, h2, h3⟩ := ex_sep (E := E)
  have hq : 1 < p ^ f := Nat.one_lt_pow h1.ne' (Fact.out : p.Prime).one_lt
  refine ⟨1 - (algebraMap _ _ α - iT E (tm (ψ α))) ^ (p ^ f - 1), fun ψ' => ?_⟩
  rw [map_sub, map_pow, map_sub, red_aT, reduction_ainfInclusion, coeffZero_teichmuller, map_one]
  split_ifs with h
  · rw [h, sub_self, zero_pow (by omega), sub_zero]
  · refine mul_left_cancel₀ (sub_ne_zero.2 fun e => h (h3 e)) ?_
    rw [mul_sub, ← pow_succ', Nat.sub_add_cancel hq.le, sub_pow_char_pow, h2, h2]
    simp

end
end PadicHodge.O
end
section

open scoped TensorProduct Matrix Classical
open Ideal

namespace PadicHodge.O
noncomputable section
variable {p : ℕ} [Fact p.Prime]

def flt (a : PadicComplexIntegers₃ p) : Fl p := (untilt_surj a).choose
theorem flt_spec (a : PadicComplexIntegers₃ p) : (flt a).untilt = a := (untilt_surj a).choose_spec
theorem pi0_congr {x y : Fl p} (h : nF (x - y) < 1) : pi0 p x = pi0 p y := by
  rw [← sub_eq_zero, ← map_sub, pi0_small]; exact h
theorem flt_near {a : PadicComplexIntegers₃ p} {x : Fl p} (h : ‖(a : ℂ_[p]) - x.untilt‖ < 1) : pi0 p (flt a) = pi0 p x :=
  pi0_congr ((tiltNorm_sub_lt_one_iff_untilt _ _).2 (by rwa [flt_spec]))
def residueDatum : PadicComplexIntegers₃ p →+* Fl p where
  toFun a := pi0 p (flt a)
  map_one' := (flt_near (x := 1) (by simp)).trans (map_one _)
  map_zero' := (flt_near (x := 0) (by simp [untilt_zero])).trans (map_zero _)
  map_mul' a b := (flt_near (x := flt a * flt b) (by simp [flt_spec])).trans (map_mul _ _ _)
  map_add' a b := (flt_near (x := flt a + flt b) (by
    have := untilt_add (flt a) (flt b)
    rw [flt_spec, flt_spec, norm_sub_rev] at this
    exact this.trans_lt norm_p_lt)).trans (map_add _ _ _)
theorem residue_eq_of_norm_sub_untilt_lt_one {a : PadicComplexIntegers₃ p} {x : Fl p} (h : ‖(a : ℂ_[p]) - x.untilt‖ < 1) : residueDatum a = pi0 p x := flt_near h
theorem residue_untilt (x : Fl p) : residueDatum x.untilt = pi0 p x := residue_eq_of_norm_sub_untilt_lt_one (by simp)
theorem residue_eq_zero_iff_norm_lt_one₂ {a : PadicComplexIntegers₃ p} : residueDatum a = 0 ↔ ‖(a : ℂ_[p])‖ < 1 := by
  rw [← flt_spec a, residue_untilt, pi0_small]; rfl
theorem residue_fontaineTheta (b : Ainf p) : residueDatum (θ p b) = pi0 p (c0 b) := by
  obtain ⟨c, hc⟩ := split_p b
  conv_lhs => rw [hc]
  simp [theta_teichmuller_eq_untilt₂, residue_untilt]

variable {E : PadicCoeffField p}
def thO (σ : Sg E) : IntegersTensorAinf E →+* PadicComplexIntegers₃ p := (thS σ).codRestrict _ fun r => (mem_padicComplexInt_iff_norm_le_one₃ _).2 (norm_thetaEmbedding_le_one σ r)
theorem integralTheta_ainfInclusion (σ : Sg E) (b) : thO σ (iT E b) = θ p b := Subtype.ext (thetaEmbedding_ainfInclusion σ b)
def jS (σ : Sg E) : SpecialFibreComponents E := ⟨residueDatum.comp ((thO σ).comp (algebraMap _ _)), fun z => RingHom.congr_fun
  (padicInt_ringHom_ext_of_separated (fun x h => by simpa using h 1) ((residueDatum.comp ((thO σ).comp (algebraMap (OE E) _))).comp
    (algebraMap _ _)) _) z⟩
theorem jS_eq_pi0_of_norm_sub_untilt_lt_one (σ : Sg E) (a : OE E) (x : Fl p) (h : ‖sO σ a - x.untilt‖ < 1) : jS σ a = pi0 p x :=
  residue_eq_of_norm_sub_untilt_lt_one (by rwa [← thetaEmbedding_algebraMap] at h)
theorem nF_jS_sub_lt_one_of_norm_sub_untilt_lt_one (σ : Sg E) (a : OE E) (x : Fl p) (h : ‖sO σ a - x.untilt‖ < 1) : nF (jS σ a - x) < 1 := by
  rw [jS_eq_pi0_of_norm_sub_untilt_lt_one σ a x h, tiltNorm_sub_comm]; exact (pi0_spec x).1
theorem cmap_algebraMap_TO (f : Ainf p →ₐ[ℤ_[p]] Ainf p) (a : OE E) :
    coeffTensorMap _ f (algebraMap _ (IntegersTensorAinf E) a) = algebraMap _ _ a := AlgHom.commutes _ a

variable [FiniteDimensional ℚ_[p] E]
theorem red_π (ψ : SpecialFibreComponents E) (r) : red ψ (coeffTensorMap _ (piA p) r) = pi0 p (red ψ r) :=
  RingHom.congr_fun (T_ext (f := (red ψ).toRingHom.comp (coeffTensorMap _ (piA p)).toRingHom)
    (g := (pi0 p).comp (red ψ).toRingHom)
    (fun a => by simp [coeffTensorMap_tmul, red_tmul, residueProj_eq_self (component_mem_residueField ψ a)]) fun b => by simp [cmap_iT_eq_iT_map, reduction_ainfInclusion]; rfl) r
theorem residue_integralTheta (σ : Sg E) (r) : residueDatum (thO σ r) = pi0 p (red (jS σ) r) :=
  RingHom.congr_fun (T_ext (f := residueDatum.comp (thO σ)) (g := (pi0 p).comp (red (jS σ)).toRingHom)
    (fun a => by simp [red_tmul, residueProj_eq_self (component_mem_residueField _ a)]; rfl) fun b => by simp [integralTheta_ainfInclusion, reduction_ainfInclusion, residue_fontaineTheta]) r
theorem j_eq (X : XiGeneratorFamily E) (σ : Sg E) : X.j σ = jS σ := AlgHom.ext fun a => by
  obtain ⟨x, hx⟩ := untilt_surj (thO σ (algebraMap _ _ a))
  have h : ‖sO σ a - x.untilt‖ < 1 := by rw [hx, ← thetaEmbedding_algebraMap]; erw [sub_self]; simp
  rw [jS_eq_pi0_of_norm_sub_untilt_lt_one σ a x h, ← residueProj_eq_self (component_mem_residueField (X.j σ) a)]
  exact pi0_congr (X.j_spec σ a x h)
theorem th_unit (σ : Sg E) (r) (h : ‖thS σ r‖ = 1) : IsUnit (red (jS σ) r) := by
  rw [integerTilt_isUnit_iff_tiltNorm_eq_one]
  refine (tiltNorm_le_one₃ _).antisymm (not_lt.1 fun e => ?_)
  rw [← pi0_small, ← residue_integralTheta, residue_eq_zero_iff_norm_lt_one₂] at e
  exact e.ne h
variable (E) in
def eT : IntegersTensorAinf E ≃+* AinfWithCoefficients p (OE E) := RingEquiv.ofBijective _ (integersTensorAinf_to_completedAinf_bijective E)
theorem tensorEquiv_ainfInclusion (b) : eT E (iT E b) = iR p _ b := rfl
theorem T_Reg {β : Ainf p} (h : c0 β ≠ 0) : Reg (p : IntegersTensorAinf E) (iT E β) := by
  have := R_Reg (integers_isCoefficientRing E) h
  refine ⟨fun x e => (eT E).map_eq_zero_iff.1 (this.nzd _ (by simpa using congrArg (eT E) e)),
    fun x e => ?_⟩
  rw [← map_dvd_iff (eT E)] at e ⊢
  rw [map_mul, map_natCast] at e
  rw [map_natCast]; exact this.reg _ e
theorem isAdicComplete_of_ringEquiv_of_dvd {R S : Type} [CommRing R] [CommRing S] (e : R ≃+* S) (a : R) (b : S)
    [IsAdicComplete (span {b}) S] (h1 : e a ∣ b) (m : ℕ) (h2 : b ∣ e a ^ m) : IsAdicComplete (span {a}) R := by
  have h3 : ∀ n x, a ^ (m * n) ∣ x → b ^ n ∣ e x := fun n x h =>
    (pow_dvd_pow_of_dvd h2 n).trans (by rw [← pow_mul, ← map_pow]; exact map_dvd e h)
  refine complete_of _ (fun x hx => e.map_eq_zero_iff.1 (haus_dvd b fun n => h3 n x (mem_span_singleton_pow_iff_pow_dvd.1 (hx _))))
    fun x hx => ?_
  simp only [mem_span_singleton_pow_iff_pow_dvd] at hx ⊢
  obtain ⟨L, hL⟩ := prec_dvd b (fun n => e (x ((m + 1) * n))) fun n => by
    rw [← map_sub, ← dvd_neg, ← map_neg, neg_sub]
    exact h3 _ _ ((pow_dvd_pow a (by nlinarith)).trans (hx _ _ (by nlinarith)))
  refine ⟨e.symm L, fun n => ?_⟩
  have : a ^ n ∣ e.symm L - x ((m + 1) * n) := by
    rw [← map_dvd_iff e, map_sub, e.apply_symm_apply, map_pow]
    exact (pow_dvd_pow_of_dvd h1 n).trans (hL n)
  simpa using (hx n ((m + 1) * n) (by nlinarith)).sub this
theorem isAdicComplete_TO_span_of_dvd_p {a : OE E} (h : a ∣ p) (h' : ‖(a : Qp p)‖ < 1) :
    IsAdicComplete (span {algebraMap _ (IntegersTensorAinf E) a}) (IntegersTensorAinf E) := by
  have := (isCpl_algebraMap_JA_JR (p := p) (A := OE E)).complete
  have := complete_span _ (p_mem_completedAinfIdeal (p := p) (A := OE E))
  obtain ⟨m, hm⟩ := p_dvd_pow h'
  refine isAdicComplete_of_ringEquiv_of_dvd (eT E) _ (p : AinfWithCoefficients p (OE E)) ?_ m ?_
  · simpa using map_dvd ((eT E).toRingHom.comp (algebraMap _ _)) h
  · have := map_dvd ((eT E).toRingHom.comp (algebraMap _ _)) hm
    rwa [map_natCast, map_pow] at this
theorem coeffAinf_eq_zero_of_p_mul_eq_zero (x : IntegersTensorAinf E) (h : p * x = 0) : x = 0 := (T_Reg (E := E) c0_xi_ne).nzd x h
theorem coeffAinf_eq_zero_of_mul_eq_zero {β : Ainf p} (h : c0 β ≠ 0) (x : IntegersTensorAinf E) (e : iT E β * x = 0) : x = 0 := by
  have := isAdicComplete_TO_span_of_dvd_p (E := E) (a := p) dvd_rfl (by simpa [npQ] using norm_p_lt (p := p))
  exact (T_Reg h).eq_zero_of_mul_eq_zero_of_separated (fun x hx => haus_dvd (algebraMap (OE E) (IntegersTensorAinf E) p) (by simpa using hx)) x e
theorem red_ker' {ϖ : OE E} (hϖ : IsUnif E ϖ) (r : IntegersTensorAinf E) :
    (∀ ψ, red ψ r = 0) ↔ algebraMap _ _ ϖ ∣ r := red_ker hϖ (jS E.val) r
theorem red_surj (b : SpecialFibreComponents E → Fl p) : ∃ r, ∀ ψ, red ψ r = b ψ := by
  have := Fintype.ofFinite (SpecialFibreComponents E)
  choose η hη using ex_eta (E := E)
  exact ⟨∑ ψ, η ψ * iT E (tm (b ψ)), fun ψ => by simp [hη, reduction_ainfInclusion, coeffZero_teichmuller]⟩
theorem unit_of_red (r : IntegersTensorAinf E) (h : ∀ ψ, IsUnit (red ψ r)) : IsUnit r := by
  obtain ⟨ϖ, hϖ⟩ := ex_u (E := E)
  have := isAdicComplete_TO_span_of_dvd_p (u_dvd_p hϖ) hϖ.2.2.1
  obtain ⟨s, hs⟩ := red_surj fun ψ => ((h ψ).unit⁻¹ : (Fl p)ˣ)
  have := unit_one_add _ (mem_span_singleton.2 ((red_ker' hϖ (r * s - 1)).1 fun ψ => by simp [hs]))
  exact isUnit_of_mul_isUnit_left (by simpa using this)
theorem idem_eq {e e' : IntegersTensorAinf E} (a : IsIdempotentElem e) (b : IsIdempotentElem e')
    (h : ∀ ψ, red ψ e = red ψ e') : e = e' := by
  have u : IsUnit (1 - (e - e') ^ 2) := unit_of_red _ fun ψ => by simp [h]
  have : (1 - (e - e') ^ 2) * (e - e') = 0 := by
    linear_combination (-e - 1 + 3 * e') * a.eq + (e' + 1 - 3 * e) * b.eq
  exact sub_eq_zero.1 (u.mul_right_eq_zero.1 this)
theorem ex_idem (ψ : SpecialFibreComponents E) : ∃ e : IntegersTensorAinf E, IsIdempotentElem e ∧ ∀ ψ', red ψ' e = if ψ' = ψ then 1 else 0 := by
  obtain ⟨ϖ, hϖ⟩ := ex_u (E := E)
  have := isAdicComplete_TO_span_of_dvd_p (u_dvd_p hϖ) hϖ.2.2.1
  obtain ⟨η, hη⟩ := ex_eta ψ
  obtain ⟨a, h1, h2⟩ := HenselianRing.is_henselian (I := span {algebraMap _ (IntegersTensorAinf E) ϖ})
    (Polynomial.X ^ 2 - Polynomial.X) (by monicity!) η
    (mem_span_singleton.2 ((red_ker' hϖ _).1 fun ψ' => by simp [hη]))
    (IsUnit.map _ (unit_of_red _ fun ψ' => by
      simp only [Polynomial.derivative_sub, Polynomial.derivative_X_pow, Polynomial.derivative_X,
        Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
        Polynomial.eval_X, Polynomial.eval_one, map_sub, map_mul, map_natCast, map_pow, hη, map_one]
      split_ifs <;> norm_num [map_ofNat]))
  refine ⟨a, by
    rwa [Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, sq,
      sub_eq_zero] at h1, fun ψ' => ?_⟩
  rw [← hη, ← sub_eq_zero, ← map_sub]
  exact (red_ker' hϖ _).2 (mem_span_singleton.1 h2) ψ'
def eps (ψ : SpecialFibreComponents E) : IntegersTensorAinf E := (ex_idem ψ).choose
theorem eps_idem (ψ : SpecialFibreComponents E) : IsIdempotentElem (eps ψ) := (ex_idem ψ).choose_spec.1
theorem red_eps (ψ ψ' : SpecialFibreComponents E) : red ψ' (eps ψ) = if ψ' = ψ then 1 else 0 := (ex_idem ψ).choose_spec.2 ψ'
theorem π_eps (ψ : SpecialFibreComponents E) : coeffTensorMap _ (piA p) (eps ψ) = eps ψ :=
  idem_eq ((eps_idem ψ).map _) (eps_idem ψ) fun ψ' => by rw [red_π, red_eps]; split_ifs <;> simp
theorem eps_mem_NT (ψ : SpecialFibreComponents E) : eps ψ ∈ NiceElementSubalgebra E := by
  obtain ⟨ϖ, hϖ⟩ := ex_u (E := E)
  obtain ⟨α, f, -, -, hα⟩ := ex_gen hϖ
  obtain ⟨U, h1, h2⟩ := open_fin fun ψ' : SpecialFibreComponents E => (component_mem_residueField ψ' α).sm
  refine mem_niceSubring_of_proj_eq (π_eps ψ) ⟨U, h1, fun g hg => idem_eq ((eps_idem ψ).map _) (eps_idem ψ) fun ψ' => ?_⟩
  have : ∀ a, σF g (ψ' a) = ψ' a := fun a => by
    rcases hα a with e | ⟨n, e⟩
    · rw [J_small ψ' ((u_dvd hϖ a).1 e), map_zero]
    · have a1 := J_small ψ' ((u_dvd hϖ _).1 e)
      rw [map_sub, sub_eq_zero, map_pow] at a1
      rw [a1, map_pow, show σF g (ψ' α) = _ from h2 g hg ψ']
  have e := RingHom.congr_fun (T_ext (f := (red ψ').toRingHom.comp (coeffTensorMap _ (σA g)).toRingHom)
    (g := (σF g).comp (red ψ').toRingHom)
    (fun a => by simp [coeffTensorMap_tmul, red_tmul, this]) fun b => by simp [cmap_iT_eq_iT_map, reduction_ainfInclusion]; rfl) (eps ψ)
  refine e.trans ?_
  change σF g (red ψ' _) = _
  rw [red_eps]; split_ifs <;> simp
theorem thetaEmbedding_idempotent (σ : Sg E) (ψ : SpecialFibreComponents E) : thS σ (eps ψ) = if jS σ = ψ then 1 else 0 := by
  have := residue_integralTheta σ (eps ψ)
  rw [red_eps] at this
  change (thO σ (eps ψ) : ℂ_[p]) = _
  rcases IsIdempotentElem.iff_eq_zero_or_one.1 ((eps_idem ψ).map (thO σ)) with h | h <;>
    rw [h] at this ⊢ <;> split_ifs at this ⊢ <;> simp_all
theorem nice_lift (x : Fl p) : ∃ y, iT E y ∈ NiceElementSubalgebra E ∧ c0 y = x :=
  ⟨tm (pi0 p x) + tm (x - pi0 p x), by
    rw [map_add]; exact add_mem (iT_tm_mem_NT_of_Fb (Fb_pi0_apply x)) (iT_tm_mem_NT_of_nF_lt_one (pi0_spec x).1), by
    rw [map_add, coeffZero_teichmuller, coeffZero_teichmuller, add_sub_cancel]⟩
theorem nice_θ (a : PadicComplexIntegers₃ p) : ∃ y, iT E y ∈ NiceElementSubalgebra E ∧ θ p y = a := by
  obtain ⟨w, hw⟩ := untilt_surj (a - (residueDatum a).untilt)
  refine ⟨tm (residueDatum a) + tm w, ?_, by rw [map_add, theta_teichmuller_eq_untilt₂, theta_teichmuller_eq_untilt₂, hw]; ring⟩
  rw [map_add]
  refine add_mem (iT_tm_mem_NT_of_Fb (Fb_pi0_apply _)) (iT_tm_mem_NT_of_nF_lt_one ?_)
  rw [nF, hw, ← residue_eq_zero_iff_norm_lt_one₂, map_sub, residue_untilt, sub_eq_zero]
  exact (residueProj_eq_self (Fb_pi0_apply _)).symm
theorem nice_surj (b : SpecialFibreComponents E → Fl p) : ∃ r ∈ NiceElementSubalgebra E, ∀ ψ, red ψ r = b ψ := by
  have := Fintype.ofFinite (SpecialFibreComponents E)
  choose y h1 h2 using nice_lift (E := E)
  exact ⟨∑ ψ, eps ψ * iT E (y (b ψ)), sum_mem fun ψ _ => mul_mem (eps_mem_NT ψ) (h1 _),
    fun ψ => by simp [red_eps, reduction_ainfInclusion, h2]⟩
theorem th_surj (σ : Sg E) (a : PadicComplexIntegers₃ p) (b : SpecialFibreComponents E → Fl p) :
    ∃ r, Nice r ∧ thS σ r = a ∧ ∀ ψ, ψ ≠ jS σ → red ψ r = b ψ := by
  obtain ⟨r, h1, h2⟩ := nice_surj b
  obtain ⟨y, h3, h4⟩ := nice_θ (E := E) a
  exact ⟨eps (jS σ) * iT E y + (1 - eps (jS σ)) * r, add_mem (mul_mem (eps_mem_NT _) h3)
    (mul_mem (sub_mem (one_mem _) (eps_mem_NT _)) h1), by simp [thetaEmbedding_idempotent, thetaEmbedding_ainfInclusion, h4],
    fun ψ h => by simp [red_eps, h, h2]⟩
theorem th_lift {ϖ : OE E} (hϖ : IsUnif E ϖ) (σ : Sg E) (r : IntegersTensorAinf E) :
    ∃ c, thS σ r = (red (jS σ) r).untilt + sO σ ϖ * thS σ c := by
  have := Fintype.ofFinite (SpecialFibreComponents E)
  obtain ⟨c, hc⟩ := (red_ker' hϖ (r - ∑ ψ, eps ψ * iT E (tm (red ψ r)))).1
    fun ψ => by simp [red_eps, reduction_ainfInclusion, coeffZero_teichmuller]
  have := congrArg (thS σ) hc
  simp only [map_sub, map_sum, map_mul, thetaEmbedding_idempotent, thetaEmbedding_ainfInclusion, thetaEmbedding_algebraMap, theta_teichmuller_eq_untilt₂, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, if_true] at this
  exact ⟨c, by rw [← this]; ring⟩

end
end PadicHodge.O
end
section

open scoped TensorProduct Matrix Classical
open Ideal

namespace PadicHodge.O
noncomputable section
variable {p : ℕ} [Fact p.Prime] {E : PadicCoeffField p} [FiniteDimensional ℚ_[p] E]

theorem prod_dvd {ι T C : Type} [CommRing T] [CommRing C] [IsDomain C] (ξ : ι → T) (f : ι → T →+* C)
    (h1 : ∀ i r, f i r = 0 ↔ ξ i ∣ r) (h2 : ∀ i j, f i (ξ j) = 0 → i = j) (s : Finset ι) (r : T)
    (h : ∀ i ∈ s, ξ i ∣ r) : ∏ i ∈ s, ξ i ∣ r := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    obtain ⟨c, rfl⟩ := ih fun j hj => h j (Finset.mem_insert_of_mem hj)
    have := (h1 _ _).2 (h i (Finset.mem_insert_self _ _))
    rw [map_mul, map_prod, mul_eq_zero, Finset.prod_eq_zero_iff] at this
    rcases this with ⟨j, hj, e⟩ | e
    · exact absurd (h2 _ _ e ▸ hj) hi
    · rw [Finset.prod_insert hi, mul_comm (ξ i)]
      exact mul_dvd_mul_left _ ((h1 _ _).1 e)
theorem associated_of_dvd_dvd_of_mul_eq_zero_imp {T : Type} [CommRing T] {a b : T} (h1 : a ∣ b) (h2 : b ∣ a)
    (h : ∀ x, a * x = 0 → x = 0) : Associated a b := by
  obtain ⟨c, rfl⟩ := h1
  obtain ⟨d, hd⟩ := h2
  have : c * d = 1 := (sub_eq_zero.1 (h (c * d - 1) (by linear_combination -hd)))
  exact associated_mul_unit_right _ _ (IsUnit.of_mul_eq_one _ this)
theorem eq_zero_of_dvd_nonZeroDivisor_of_mul_eq_zero {T : Type} [CommRing T] {a b : T} (h1 : a ∣ b) (h : ∀ x, b * x = 0 → x = 0) (x : T)
    (e : a * x = 0) : x = 0 := by
  obtain ⟨c, rfl⟩ := h1
  exact h x (by linear_combination c * e)
omit [FiniteDimensional ℚ_[p] E] in
theorem th_sep {σ τ : Sg E} (h : ∀ r, thS τ r = 0 → thS σ r = 0) : σ = τ := by
  have h1 : ∀ a : OE E, sO σ a = sO τ a := fun a => by
    obtain ⟨y, hy⟩ := θ_surj (thO τ (algebraMap _ _ a))
    have e : (θ p y : ℂ_[p]) = sO τ a := by rw [hy, ← thetaEmbedding_algebraMap]; rfl
    have := h (algebraMap _ _ a - iT E y) (by rw [map_sub, thetaEmbedding_algebraMap, thetaEmbedding_ainfInclusion, e, sub_self])
    rwa [map_sub, thetaEmbedding_algebraMap, thetaEmbedding_ainfInclusion, e, sub_eq_zero] at this
  refine AlgHom.ext fun a => ?_
  by_cases ha : ‖(a : Qp p)‖ ≤ 1
  · exact coe_inj (h1 ⟨a, a.2, ha⟩)
  · have := coe_inj (h1 ⟨(a⁻¹ : E), a⁻¹.2, by
      rw [IntermediateField.coe_inv, norm_inv]; exact inv_le_one_of_one_le₀ (not_le.1 ha).le⟩)
    change σ a⁻¹ = τ a⁻¹ at this
    rwa [map_inv₀, map_inv₀, inv_inj] at this
theorem ker_sep {ξ : Sg E → IntegersTensorAinf E} (h : ∀ σ r, thS σ r = 0 ↔ ξ σ ∣ r) (σ τ : Sg E)
    (e : thS σ (ξ τ) = 0) : σ = τ :=
  th_sep fun r hr => by obtain ⟨c, rfl⟩ := (h τ r).1 hr; rw [map_mul, e, zero_mul]
theorem X_ker (X : XiGeneratorFamily E) (σ r) : thS σ r = 0 ↔ X.ξ σ ∣ r := by
  rw [← RingHom.mem_ker, X.ker σ _ (isTheta_thetaEmbedding σ), mem_span_singleton]
theorem X_dvd (X : XiGeneratorFamily E) (σ) : X.ξ σ ∣ iT E (xi p) :=
  (Finset.dvd_prod_of_mem _ (Finset.mem_univ σ)).trans X.prod.dvd
theorem eq_zero_of_xi_mul_eq_zero (X : XiGeneratorFamily E) (σ) : ∀ x, X.ξ σ * x = 0 → x = 0 := eq_zero_of_dvd_nonZeroDivisor_of_mul_eq_zero (X_dvd X σ) (coeffAinf_eq_zero_of_mul_eq_zero c0_xi_ne)
omit [FiniteDimensional ℚ_[p] E] in
theorem π_xi : coeffTensorMap _ (piA p) (iT E (xi p)) = p := by
  rw [xi, map_sub, map_sub, π_small (by rw [tiltNorm_pFlat₄]; exact norm_p_lt)]; simp
theorem nice_div (X : XiGeneratorFamily E) (σ r) (h : Nice (X.ξ σ * r)) : Nice r := by
  obtain ⟨⟨x, x1, x2⟩, r2⟩ := h
  obtain ⟨⟨y, y1, y2⟩, s2⟩ := X.nice σ
  obtain ⟨z, z1, z2, z3⟩ := two_x x1 y1
  obtain ⟨w, w1, w2, w3⟩ := two_x z1 (show nF (pb p) < 1 by rw [tiltNorm_pFlat₄]; exact norm_p_lt)
  obtain ⟨H, h1, h2⟩ := exists_open_subgroup_fix_of_smooth r2 s2
  have w0 : w ≠ 0 := by rintro rfl; exact pFlat_ne_zero₇ (zero_dvd_iff.1 w3)
  refine ⟨⟨w, w1, ?_⟩, H, h1, fun g hg => ?_⟩
  · have a1 : iT E (tm w) ∣ _ := (map_dvd (iT E) (map_dvd _ (w2.trans z2))).trans x2
    have a2 : iT E (tm w) ∣ _ := (map_dvd (iT E) (map_dvd _ (w2.trans z3))).trans y2
    obtain ⟨t, ht⟩ := a1.sub (a2.mul_right (coeffTensorMap _ (piA p) r))
    have e : X.ξ σ * (r - coeffTensorMap _ (piA p) r) = iT E (tm w) * t := by rw [← ht, map_mul]; ring
    have e2 := congrArg (thS σ) e
    rw [map_mul, (X_ker X σ _).2 dvd_rfl, zero_mul, map_mul, thetaEmbedding_ainfInclusion, theta_teichmuller_eq_untilt₂, eq_comm, mul_eq_zero] at e2
    obtain ⟨c, rfl⟩ := (X_ker X σ _).1 (e2.resolve_left fun h => (tiltNorm_pos w0).ne' (by rw [nF, h, norm_zero]))
    rw [← ainfInclusion_eq_one_tmul]
    exact ⟨c, sub_eq_zero.1 (eq_zero_of_xi_mul_eq_zero X σ _ (by linear_combination e))⟩
  · obtain ⟨a, b⟩ := h2 g hg
    simp only [map_mul] at a b ⊢
    rw [b] at a
    have k := map_dvd (coeffTensorMap _ (piA p)) (X_dvd X σ)
    rw [π_xi] at k
    exact sub_eq_zero.1 (eq_zero_of_dvd_nonZeroDivisor_of_mul_eq_zero k coeffAinf_eq_zero_of_p_mul_eq_zero _ (by rw [mul_sub, a, sub_self]))

variable (E) in
def cmp (hC : T.Cmp p) : (Sg E → BdRPlus p) ≃+* BdRPlusWithCoefficients p (OE E) :=
  RingEquiv.ofBijective
    ({ toFun := fun b => ∑ σ, eS E σ * jD p _ (b σ)
       map_one' := by simpa using (hC.idem E).1.complete
       map_mul' := fun a b => by simpa using (idem_mul (hC.idem E).1 _ _).symm
       map_zero' := by simp
       map_add' := fun a b => by simp [mul_add, Finset.sum_add_distrib] } : (Sg E → BdRPlus p) →+* _)
    (hC.bij E)
theorem cmp_apply (hC : T.Cmp p) (b : Sg E → BdRPlus p) : cmp E hC b = ∑ σ, eS E σ * jD p _ (b σ) := rfl
theorem cmp_const (hC : T.Cmp p) (b : BdRPlus p) : cmp E hC (fun _ => b) = jD p _ b := by
  rw [cmp_apply, ← Finset.sum_mul, (hC.idem E).1.complete, one_mul]
theorem cmp_coef (hC : T.Cmp p) (a : OE E) :
    cmp E hC (fun σ => algClosureToBdRPlus p (σ ⟨a, a.2.1⟩)) = coeffAinfToBdRPlus p _ (aR p _ a) := by
  rw [cmp_apply, ← one_mul (coeffAinfToBdRPlus p _ _), ← (hC.idem E).1.complete, Finset.sum_mul]
  exact Finset.sum_congr rfl fun σ _ => by rw [mul_comm, ← (hC.idem E).2, mul_comm]
theorem cmp_single (hC : T.Cmp p) (σ : Sg E) : cmp E hC (Pi.single σ 1) = eS E σ := by
  rw [cmp_apply, Finset.sum_eq_single σ (fun τ _ h => by simp [h]) (by simp)]; simp

section
variable (hC : T.Cmp p)
def prS (σ : Sg E) : IntegersTensorAinf E →+* BdRPlus p := (Pi.evalRingHom _ σ).comp ((cmp E hC).symm.toRingHom.comp
  ((coeffAinfToBdRPlus p _).comp (algebraMap _ _)))
theorem glue_componentProj (r : IntegersTensorAinf E) : cmp E hC (fun σ => prS hC σ r) = coeffAinfToBdRPlus p _ (algebraMap _ _ r) :=
  (cmp E hC).apply_symm_apply _
theorem componentProj_ainfInclusion (σ : Sg E) (b) : prS hC σ (iT E b) = aD p b :=
  congrFun ((cmp E hC).symm_apply_eq.2 (by rw [cmp_const, jD_aD_eq_rD_iR]; rfl) : _ = fun _ => aD p b) σ
theorem componentProj_algebraMap (σ : Sg E) (a : OE E) : prS hC σ (algebraMap _ _ a) = algClosureToBdRPlus p (σ ⟨a, a.2.1⟩) :=
  congrFun ((cmp E hC).symm_apply_eq.2 (cmp_coef hC a).symm) σ
variable (hB : T.BdRPlusProperties p)
include hB
theorem theta_componentProj (σ : Sg E) (r) : thD p (prS hC σ r) = thS σ r := by
  obtain ⟨f, h1, h2⟩ := hB.alg
  exact RingHom.congr_fun (T_ext (f := (thD p).comp (prS hC σ)) (g := thS σ)
    (fun a => by rw [RingHom.comp_apply, componentProj_algebraMap, ← h2, h1.1, thetaEmbedding_algebraMap]; rfl)
    fun b => by rw [RingHom.comp_apply, componentProj_ainfInclusion, hB.th_a, thetaEmbedding_ainfInclusion]) r
theorem xi_dvd_D (b) : aD p (xi p) ∣ b ↔ thD p b = 0 := by
  rw [← RingHom.mem_ker, hB.ker, mem_span_singleton]
theorem unit_D {b} (h : thD p b ≠ 0) : IsUnit b := by
  obtain ⟨_, _, h2⟩ := hB.dom
  by_contra e
  exact h ((xi_dvd_D hB b).1 (mem_span_singleton.1 (h2.maximalIdeal_eq ▸ e)))
include hC in
theorem xi_dvd_T (hD : T.DRs p) (r : IntegersTensorAinf E) (h : ∀ σ, thS σ r = 0) : iT E (xi p) ∣ r := by
  choose c hc using fun σ => (xi_dvd_D hB (prS hC σ r)).2 (by rw [theta_componentProj hC hB, h])
  rw [← map_dvd_iff (eT E)]
  refine (hD _ (integers_isCoefficientRing E)).int _ ⟨cmp E hC c, ?_⟩
  rw [xiD, ← jD_aD_eq_rD_iR, ← cmp_const hC, ← map_mul]
  exact (glue_componentProj hC r).symm.trans (congrArg _ (funext hc))
include hC in
theorem associated_deRham_of_theta_ker {ξ : Sg E → IntegersTensorAinf E} (h : ∀ σ r, thS σ r = 0 ↔ ξ σ ∣ r) (σ : Sg E) :
    Associated (coeffAinfToBdRPlus p _ (algebraMap _ _ (ξ σ))) (1 - eS E σ + eS E σ * xiD p _) := by
  obtain ⟨_, _, h2⟩ := hB.dom
  have e : 1 - eS E σ + eS E σ * xiD p _ = cmp E hC fun τ => if τ = σ then aD p (xi p) else 1 := by
    rw [xiD, ← jD_aD_eq_rD_iR, ← cmp_const hC, ← cmp_single hC, ← map_one (cmp E hC), ← map_mul, ← map_sub, ← map_add]
    congr 1; funext τ
    by_cases k : τ = σ <;> simp [k]
  rw [e, ← glue_componentProj hC]
  have : ∀ τ, Associated (prS hC τ (ξ σ)) (if τ = σ then aD p (xi p) else 1) := fun τ => by
    split_ifs with k
    · subst k
      refine associated_of_dvd_dvd ?_ ((xi_dvd_D hB _).2 (by rw [theta_componentProj hC hB, h]))
      rw [← componentProj_ainfInclusion hC τ]
      exact map_dvd _ ((h _ _).1 (by rw [thetaEmbedding_ainfInclusion, θ_xi]; rfl))
    · exact associated_one_iff_isUnit.2 (unit_D hB (by rw [theta_componentProj hC hB]; exact fun e => k (ker_sep h _ _ e)))
  choose u hu using this
  exact Associated.map (cmp E hC) ⟨MulEquiv.piUnits.symm u, funext hu⟩
end

section
variable {ϖ : OE E} (hϖ : IsUnif E ϖ)
variable (ϖ) in
def xS (σ : Sg E) : Fl p := flt (thO σ (algebraMap _ _ ϖ))
omit [FiniteDimensional ℚ_[p] E] in
theorem untilt_xS_eq_sO (σ : Sg E) : ((xS ϖ σ).untilt : ℂ_[p]) = sO σ ϖ := by rw [xS, flt_spec, ← thetaEmbedding_algebraMap]; rfl
omit [FiniteDimensional ℚ_[p] E] in
theorem tiltNorm_uniformizerFlat (σ : Sg E) : nF (xS ϖ σ) = ‖(ϖ : Qp p)‖ := by rw [nF, untilt_xS_eq_sO, norm_embedding_integer]
variable (ϖ) in
def xiEmbedding (σ : Sg E) : IntegersTensorAinf E := 1 - eps (jS σ) + eps (jS σ) * (algebraMap _ _ ϖ - iT E (tm (xS ϖ σ)))
theorem thetaEmbedding_xiEmbedding (σ : Sg E) : thS σ (xiEmbedding ϖ σ) = 0 := by
  rw [xiEmbedding, map_add, map_mul, map_sub, map_sub, thetaEmbedding_idempotent, thetaEmbedding_ainfInclusion, thetaEmbedding_algebraMap, theta_teichmuller_eq_untilt₂, untilt_xS_eq_sO, if_pos rfl, map_one]
  simp
include hϖ
theorem reduction_xiEmbedding (σ : Sg E) (ψ) : red ψ (xiEmbedding ϖ σ) = if ψ = jS σ then - xS ϖ σ else 1 := by
  simp only [xiEmbedding, map_add, map_sub, map_mul, red_eps, red_aT, reduction_ainfInclusion, coeffZero_teichmuller, J_small ψ hϖ.2.2.1, map_one]
  split_ifs <;> simp
theorem thetaEmbedding_eq_zero_iff_dvd (σ : Sg E) (r) : thS σ r = 0 ↔ xiEmbedding ϖ σ ∣ r := by
  have := isAdicComplete_TO_span_of_dvd_p (u_dvd_p hϖ) hϖ.2.2.1
  refine ⟨dvd_of_iter (algebraMap _ (IntegersTensorAinf E) ϖ) _ (fun r => thS σ r = 0) (fun a ha => ?_) r,
    fun ⟨c, hc⟩ => by rw [hc, map_mul, thetaEmbedding_xiEmbedding, zero_mul]⟩
  obtain ⟨c, hc⟩ := th_lift hϖ σ a
  obtain ⟨d, hd⟩ : xS ϖ σ ∣ red (jS σ) a := by
    rw [tilt_dvd_iff_nF_le, tiltNorm_uniformizerFlat, nF, eq_neg_of_add_eq_zero_left (hc.symm.trans ha), norm_neg, norm_mul, norm_embedding_integer]
    exact mul_le_of_le_one_right (norm_nonneg _) (norm_thetaEmbedding_le_one _ _)
  obtain ⟨b, hb⟩ := red_surj fun ψ => if ψ = jS σ then -d else red ψ a
  obtain ⟨a', ha'⟩ := (red_ker' hϖ (a - xiEmbedding ϖ σ * b)).1 fun ψ => by
    rw [map_sub, map_mul, hb, reduction_xiEmbedding hϖ]
    split_ifs with h
    · rw [h, hd]; ring
    · ring
  refine ⟨b, a', ?_, by rw [← ha']; ring⟩
  have e := congrArg (thS σ) ha'
  rw [map_sub, ha, map_mul, thetaEmbedding_xiEmbedding, zero_mul, sub_zero, map_mul, thetaEmbedding_algebraMap, eq_comm, mul_eq_zero] at e
  exact e.resolve_left fun h => hϖ.2.1 (by rw [← norm_eq_zero, ← norm_embedding_integer σ, h, norm_zero])
def xiGeneratorFamily₂ (hC : T.Cmp p) (hB : T.BdRPlusProperties p) (hD : T.DRs p) : XiGeneratorFamily E where
  ξ := xiEmbedding ϖ
  j := jS
  u := xS ϖ E.val
  nice σ := mem_niceTensor_iff_nice.1 (add_mem (sub_mem (one_mem _) (eps_mem_NT _)) (mul_mem (eps_mem_NT _) (sub_mem
    (Subalgebra.algebraMap_mem _ _) (iT_tm_mem_NT_of_nF_lt_one (by rw [tiltNorm_uniformizerFlat]; exact hϖ.2.2.1)))))
  ker σ f hf := by rw [hf.eq]; ext r; rw [RingHom.mem_ker, mem_span_singleton, thetaEmbedding_eq_zero_iff_dvd hϖ]
  prod := (associated_of_dvd_dvd_of_mul_eq_zero_imp (xi_dvd_T hC hB hD _ fun σ => (thetaEmbedding_eq_zero_iff_dvd hϖ σ _).2
    (Finset.dvd_prod_of_mem _ (Finset.mem_univ σ))) (prod_dvd (C := ℂ_[p]) (xiEmbedding ϖ) (fun σ => thS σ)
      (fun σ r => thetaEmbedding_eq_zero_iff_dvd hϖ σ r) (fun σ τ => ker_sep (thetaEmbedding_eq_zero_iff_dvd hϖ) σ τ) Finset.univ (iT E (xi p))
      fun σ _ => (thetaEmbedding_eq_zero_iff_dvd hϖ σ _).1 (by rw [thetaEmbedding_ainfInclusion, θ_xi]; rfl)) (coeffAinf_eq_zero_of_mul_eq_zero c0_xi_ne)).symm
  u0 h := hϖ.2.1 (norm_eq_zero.1 ((tiltNorm_uniformizerFlat E.val).symm.trans ((tiltNorm_eq_zero_iff _).2 h)))
  u1 := by rw [tiltNorm_uniformizerFlat]; exact hϖ.2.2.1
  act σ := by
    rw [reduction_xiEmbedding hϖ, if_pos rfl, tilt_associated_iff_nF_eq, tiltNorm_neg]
    exact (tiltNorm_uniformizerFlat σ).trans (tiltNorm_uniformizerFlat E.val).symm
  inact σ ψ h := by rw [reduction_xiEmbedding hϖ, if_neg h]; exact isUnit_one
  j_spec := nF_jS_sub_lt_one_of_norm_sub_untilt_lt_one
  dR := associated_deRham_of_theta_ker hC hB (thetaEmbedding_eq_zero_iff_dvd hϖ)
end

end
end PadicHodge.O
end
section

open scoped TensorProduct Matrix Classical IntermediateField
open Ideal Polynomial

namespace PadicHodge.O
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem fib_card {F B C K : Type} [Field F] [Field B] [Field C] [Field K] [Algebra F B] [Algebra F C]
    [Algebra B C] [IsScalarTower F B C] [Algebra F K] [IsAlgClosed K] [FiniteDimensional B C]
    [CharZero B] (σ : B →ₐ[F] K) :
    Nat.card {τ : C →ₐ[F] K // ∀ b, τ (algebraMap B C b) = σ b} = Module.finrank B C := by
  let _ := σ.toRingHom.toAlgebra
  rw [← AlgHom.natCard_of_splits B C K fun _ => IsAlgClosed.splits _]
  exact Nat.card_congr
    { toFun := fun τ => ⟨τ.1.toRingHom, τ.2⟩
      invFun := fun τ => ⟨⟨τ.toRingHom, fun a => by
        rw [IsScalarTower.algebraMap_apply F B C]
        exact (τ.commutes _).trans (σ.commutes a)⟩, τ.commutes⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

theorem assoc_parts {T ι : Type} [CommRing T] [Fintype ι] (a b : ι → T) (h : ∀ i, b i ∣ a i) {x : T}
    (ha : Associated (∏ i, a i) x) (hb : Associated (∏ i, b i) x) (hx : ∀ y, x * y = 0 → y = 0) (i) :
    Associated (a i) (b i) := by
  choose c hc using h
  obtain ⟨u, hu⟩ := ha.symm
  obtain ⟨v, hv⟩ := hb
  rw [Finset.prod_congr rfl fun σ _ => hc σ, Finset.prod_mul_distrib] at hu
  have := hx (u * v - ∏ σ, c σ) (by linear_combination v.val * hu + (∏ σ, c σ) * hv)
  have h2 : IsUnit (c i) := isUnit_of_dvd_unit (Finset.dvd_prod_of_mem _ (Finset.mem_univ i))
    (sub_eq_zero.1 this ▸ (u * v).isUnit)
  rw [hc]
  exact associated_mul_unit_left _ _ h2
variable {E : PadicCoeffField p}
section
variable {ϖ β : Qp p} {m : ℕ} (hϖ : IsUnif E ϖ) (hβ : β ^ m = ϖ)
include hϖ hβ
theorem β_lt : 0 < ‖β‖ ∧ ‖β‖ < 1 := by
  have h := congrArg norm hβ
  rw [norm_pow] at h
  refine ⟨norm_pos_iff.2 ?_, not_le.1 fun e => ?_⟩
  · rintro rfl
    rcases m with _ | m
    · exact hϖ.2.2.1.ne (by simpa using h.symm)
    · exact hϖ.2.1 (by simpa using hβ.symm)
  · exact hϖ.2.2.1.not_ge (h ▸ one_le_pow₀ e)
theorem term_ne {a b : E} (ha : a ≠ 0) {i j : ℕ} (h : i < j) (hj : j < m) :
    ‖(a : Qp p) * β ^ i‖ ≠ ‖(b : Qp p) * β ^ j‖ := fun e => by
  obtain ⟨h0, h1⟩ := β_lt hϖ hβ
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt h
  have ha' : 0 < ‖(a : Qp p)‖ := norm_pos_iff.2 (by simpa using ha)
  rw [norm_mul, norm_mul, norm_pow, norm_pow, add_assoc, pow_add, mul_left_comm, mul_comm,
    mul_right_inj' (pow_pos h0 _).ne'] at e
  have hb : 0 < ‖(b : Qp p)‖ := (norm_nonneg _).lt_of_ne fun k => by rw [← k, zero_mul] at e; exact ha'.ne' e
  have e2 : ‖((a / b : E) : Qp p)‖ = ‖β‖ ^ (d + 1) := by
    rw [IntermediateField.coe_div, norm_div, e, mul_div_cancel_left₀ _ hb.ne']
  have := hϖ.2.2.2 _ (a / b).2 (by rw [e2]; exact pow_lt_one₀ h0.le h1 (by omega))
  rw [e2, ← hβ, norm_pow] at this
  exact this.not_gt (pow_lt_pow_right_of_lt_one₀ h0 h1 (by omega))
theorem term_le (q : E[X]) (hq : q.natDegree < m) (i : ℕ) :
    ‖(q.coeff i : Qp p) * β ^ i‖ ≤ ‖aeval β q‖ := by
  by_cases hi : i ∈ q.support
  swap
  · simp [notMem_support_iff.1 hi]
  have e : aeval β q = ∑ i ∈ q.support, (q.coeff i : Qp p) * β ^ i := by
    rw [aeval_def, eval₂_eq_sum, Polynomial.sum_def]; rfl
  rw [e, IsUltrametricDist.norm_sum_eq_sup'_of_pairwise_ne ⟨i, hi⟩]
  · exact Finset.le_sup' (fun i => ‖(q.coeff i : Qp p) * β ^ i‖) hi
  · intro a ha b hb hab
    rcases lt_or_gt_of_ne hab with h | h
    · exact term_ne hϖ hβ (mem_support_iff.1 ha) h ((le_natDegree_of_mem_supp _ hb).trans_lt hq)
    · exact (term_ne hϖ hβ (mem_support_iff.1 hb) h ((le_natDegree_of_mem_supp _ ha).trans_lt hq)).symm
theorem β_int (hm : 0 < m) : IsIntegral E β :=
  ⟨X ^ m - C ⟨ϖ, hϖ.1⟩, monic_X_pow_sub_C _ hm.ne', by simp [hβ]⟩
theorem β_deg (hm : 0 < m) : (minpoly E β).natDegree = m := by
  refine le_antisymm ?_ (not_lt.1 fun h => ?_)
  · have := natDegree_le_natDegree (minpoly.min E β (monic_X_pow_sub_C (⟨ϖ, hϖ.1⟩ : E) hm.ne')
      (by simp [hβ]))
    rwa [natDegree_X_pow_sub_C] at this
  · have := term_le hϖ hβ _ h (minpoly E β).natDegree
    rw [minpoly.aeval, (minpoly.monic (β_int hϖ hβ hm)).coeff_natDegree, norm_zero] at this
    simp at this
    exact this.not_gt (pow_pos (β_lt hϖ hβ).1 _)
theorem β_res (hm : 0 < m) (y : E⟮β⟯) (hy : ‖(y : Qp p)‖ ≤ 1) : ∃ a : OE E, ‖(y : Qp p) - a‖ < 1 := by
  obtain ⟨q, h1, h2⟩ := (IntermediateField.adjoin.powerBasis (β_int hϖ hβ hm)).exists_eq_aeval y
  have h3 : q.natDegree < m := β_deg hϖ hβ hm ▸ h1
  have h4 : (y : Qp p) = aeval β q := by
    rw [h2]; exact (aeval_algHom_apply E⟮β⟯.val _ q).symm
  have h5 := fun i => (term_le hϖ hβ q h3 i).trans (h4 ▸ hy)
  refine ⟨⟨q.coeff 0, (q.coeff 0).2, by simpa using h5 0⟩, ?_⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  change ‖(y : Qp p) - (q.coeff 0 : E)‖ < 1
  rw [h4, aeval_eq_sum_range' h3, Finset.sum_range_succ', pow_zero, IntermediateField.smul_def,
    smul_eq_mul, mul_one, add_sub_cancel_right]
  refine Finset.sum_induction _ (fun x : Qp p => ‖x‖ < 1)
    (fun a b c d => (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt c d)) (by simp) fun i hi => ?_
  refine (h5 _).lt_of_ne ?_
  simpa using (term_ne hϖ hβ (a := 1) (b := q.coeff (i + 1)) one_ne_zero (Nat.succ_pos i)
    (Nat.succ_lt_succ (Finset.mem_range.1 hi))).symm
end

theorem thetaEmbedding_tensorAinfInclusion {E' : PadicCoeffField p} (h : E ≤ E') (σ : Sg E') (r) :
    thS σ (tensorAinfInclusion h r) = thS (σ.comp (IntermediateField.inclusion h)) r := by
  induction r using TensorProduct.induction_on with
  | zero => simp
  | add x y a b => simp only [map_add, a, b]
  | tmul a b => rfl
theorem jS_comp_inc {E' : PadicCoeffField p} (h : E ≤ E') (σ : Sg E') :
    (jS σ).comp (inc h) = jS (σ.comp (IntermediateField.inclusion h)) :=
  AlgHom.ext fun a => congrArg residueDatum (Subtype.ext (thetaEmbedding_tensorAinfInclusion h σ (algebraMap _ _ a)))
variable [FiniteDimensional ℚ_[p] E]
theorem j_surj (X : XiGeneratorFamily E) (ψ : SpecialFibreComponents E) : ∃ σ, ψ = X.j σ := by
  by_contra h
  push Not at h
  have := (X.prod.map (red ψ)).isUnit (by
    rw [map_prod]; exact IsUnit.prod_iff.2 fun σ _ => X.inact σ ψ (h σ))
  rw [← ainfInclusion_eq_one_tmul, reduction_ainfInclusion, c0_xi, integerTilt_isUnit_iff_tiltNorm_eq_one, tiltNorm_neg, tiltNorm_pFlat₄] at this
  exact norm_p_lt.ne this
theorem inc_assoc {E' : PadicCoeffField p} [FiniteDimensional ℚ_[p] E'] (h : E ≤ E') (X : XiGeneratorFamily E) (X' : XiGeneratorFamily E')
    {ι : Type} [Fintype ι] (b : Sg E × ι ≃ Sg E')
    (hb : ∀ σ i, (b (σ, i)).comp (IntermediateField.inclusion h) = σ) (σ) :
    Associated (tensorAinfInclusion h (X.ξ σ)) (∏ i, X'.ξ (b (σ, i))) := by
  have h1 : ∀ σ, ∏ i, X'.ξ (b (σ, i)) ∣ tensorAinfInclusion h (X.ξ σ) := fun σ =>
    prod_dvd _ (fun i => thS (b (σ, i))) (fun _ => X_ker X' _)
      (fun i j e => (Prod.ext_iff.1 (b.injective (ker_sep (X_ker X') _ _ e))).2) _ _
      fun i _ => (X_ker X' _ _).1 (by rw [thetaEmbedding_tensorAinfInclusion, hb, X_ker])
  have e : tensorAinfInclusion h ((1 : OE E) ⊗ₜ xi p) = iT E' (xi p) := by simp [tensorAinfInclusion, ainfInclusion_eq_one_tmul]
  have hu := X.prod.map (tensorAinfInclusion h)
  rw [e, map_prod] at hu
  refine assoc_parts (fun σ => tensorAinfInclusion h (X.ξ σ)) (fun σ => ∏ i, X'.ξ (b (σ, i))) h1 hu ?_ (coeffAinf_eq_zero_of_mul_eq_zero c0_xi_ne) σ
  rw [← Fintype.prod_prod_type (f := fun x => X'.ξ (b x)), b.prod_comp X'.ξ]
  exact X'.prod
theorem ram (hS : ∀ (E : PadicCoeffField p) [FiniteDimensional ℚ_[p] E], Nonempty (XiGeneratorFamily E)) (X : XiGeneratorFamily E) (m : ℕ)
    (hm : 0 < m) : ∃ (E' : PadicCoeffField p) (_ : FiniteDimensional ℚ_[p] E') (h : E ≤ E') (X' : XiGeneratorFamily E')
      (b : Sg E × Fin m ≃ Sg E'),
      (∀ σ i, (b (σ, i)).comp (IntermediateField.inclusion h) = σ ∧
        (X'.j (b (σ, i))).comp (inc h) = X.j σ) ∧
      (Function.Bijective fun ψ : SpecialFibreComponents E' => ψ.comp (inc h)) ∧
      ∀ σ, Associated (tensorAinfInclusion h (X.ξ σ)) (∏ i, X'.ξ (b (σ, i))) := by
  obtain ⟨ϖ, hϖ⟩ := ex_unif E
  obtain ⟨β, hβ⟩ := IsAlgClosed.exists_pow_nat_eq ϖ hm
  have := IntermediateField.adjoin.finiteDimensional (β_int hϖ hβ hm)
  let E' : PadicCoeffField p := E⟮β⟯.restrictScalars ℚ_[p]
  have h : E ≤ E' := fun x hx => E⟮β⟯.algebraMap_mem ⟨x, hx⟩
  have : FiniteDimensional ℚ_[p] E' := Module.Finite.trans (R := ℚ_[p]) E E⟮β⟯
  obtain ⟨X'⟩ := hS E'
  have hc : ∀ σ : Sg E, Nonempty ({τ : Sg E' // τ.comp (IntermediateField.inclusion h) = σ} ≃ Fin m) :=
    fun σ => by
      refine ⟨Finite.equivFinOfCardEq ?_⟩
      rw [← β_deg hϖ hβ hm, ← IntermediateField.adjoin.finrank (β_int hϖ hβ hm), ← fib_card σ]
      exact Nat.card_congr (Equiv.subtypeEquivRight fun τ => AlgHom.ext_iff)
  let b : Sg E × Fin m ≃ Sg E' := (Equiv.sigmaEquivProdOfEquiv fun σ => (hc σ).some).symm.trans
    (Equiv.sigmaFiberEquiv _)
  have hb : ∀ σ i, (b (σ, i)).comp (IntermediateField.inclusion h) = σ :=
    fun σ i => ((hc σ).some.symm i).2
  have hj : ∀ σ i, (X'.j (b (σ, i))).comp (inc h) = X.j σ := fun σ i => by
    rw [j_eq, j_eq, jS_comp_inc, hb]
  refine ⟨E', this, h, X', b, fun σ i => ⟨hb σ i, hj σ i⟩, ⟨fun ψ ψ' e => AlgHom.ext fun y => ?_,
    fun ψ => ?_⟩, inc_assoc h X X' b hb⟩
  · obtain ⟨a, ha⟩ := β_res hϖ hβ hm ⟨y, y.2.1⟩ y.2.2
    have a1 := J_small ψ (a := y - inc h a) ha
    have a2 := J_small ψ' (a := y - inc h a) ha
    rw [map_sub, sub_eq_zero] at a1 a2
    rw [a1, a2]
    exact AlgHom.congr_fun e a
  · obtain ⟨σ, rfl⟩ := j_surj X ψ
    exact ⟨_, hj σ ⟨0, hm⟩⟩
end
end PadicHodge.O

namespace PadicHodge
open O
theorem tof {p : ℕ} [Fact p.Prime] (hC : T.Cmp p) (hB : T.BdRPlusProperties p) (hD : T.DRs p) : T.CoeffAinfFacts p :=
  have hS : ∀ (E : PadicCoeffField p) [FiniteDimensional ℚ_[p] E], Nonempty (XiGeneratorFamily E) := fun E _ =>
    let ⟨_, h⟩ := ex_u (E := E); ⟨xiGeneratorFamily₂ h hC hB hD⟩
  { fin := fun _ _ => J_fin
    th := fun _ σ => ⟨_, isTheta_thetaEmbedding σ⟩
    red_φ := fun _ => O.red_φ
    surj := fun _ _ => nice_surj
    ker := fun _ _ _ r h => red_ker' h r
    unit := fun _ _ => unit_of_red
    nice := fun E _ => ⟨NiceElementSubalgebra E, fun _ => mem_niceTensor_iff_nice, fun _ => cmap_frobenius_mem_NT, fun _ => units_inv_mem_NT,
      fun _ h _ _ _ o => niceR_toR_of_mem_NT o h⟩
    niceR := fun _ _ _ => exists_subring_isNiceWithCoefficients
    step := hS
    div := fun _ _ => nice_div
    th_surj := fun _ _ X σ f hf a b => by rw [hf.eq, j_eq]; exact O.th_surj σ a b
    th_unit := fun _ _ X σ f r hf h => by rw [hf.eq] at h; rw [j_eq]; exact O.th_unit σ r h
    ram := fun _ _ => O.ram hS }
end PadicHodge
end
