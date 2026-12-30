import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.HeckeFamily.Basic
import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.HeckeFamily.Hypotheses
import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.HeckeFamily.Statement
import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.Slice.Main

noncomputable section

namespace ArtinSoluble.R

open Polynomial IsLocalRing

variable {p : ℕ} [Fact p.Prime] {D : Setting p} {Y : Family D} {ρ ρ' : Det D.GK (ZMod p) Y.𝕋}

namespace HeckeFamilyGluing

variable (Y) in
structure SliceWithRep extends SliceOf Y where
  M : MainRep X

def SliceWithRep.fW (s : SliceWithRep Y) : Y.𝕋W →+* s.M.A := (algebraMap s.X.Λ s.M.A).comp s.f

def SliceWithRep.φ (s : SliceWithRep Y) : Y.𝕋 →+* s.M.A := s.fW.comp (algebraMap _ _)

instance (s : SliceWithRep Y) : IsLocalHom s.fW := RingHom.isLocalHom_comp _ _
instance (s : SliceWithRep Y) : IsLocalHom s.φ := RingHom.isLocalHom_comp _ _

variable (Y) in
structure Slices where
  I : Type
  s : I → SliceWithRep Y
  injW : ∀ a, (∀ i, (s i).fW a = 0) → a = 0

theorem Slices.inj (Z : Slices Y) (a) (h : ∀ i, (Z.s i).φ a = 0) : a = 0 :=
  (FaithfulSMul.algebraMap_eq_zero_iff Y.𝕋 Y.𝕋W).1 (Z.injW _ h)

theorem Slices.eq (Z : Slices Y) {a b} (h : ∀ s : SliceWithRep Y, s.φ a = s.φ b) : a = b :=
  sub_eq_zero.1 (Z.inj _ fun i => by rw [map_sub, h, sub_self])

theorem Slices.poly_eq (Z : Slices Y) {a b : Y.𝕋[X]} (h : ∀ i, a.map (Z.s i).φ = b.map (Z.s i).φ) : a = b :=
  Polynomial.ext fun k => sub_eq_zero.1 (Z.inj _ fun i => by rw [map_sub, ← coeff_map, h, coeff_map, sub_self])

theorem Slices.nonempty (Z : Slices Y) : Nonempty (SliceWithRep Y) :=
  by_contra fun h => one_ne_zero (Z.inj 1 fun i => (h ⟨Z.s i⟩).elim)

theorem slices (h : Imports Y) (hM : ∀ X : Slice D, X.Imports → Nonempty (MainRep X)) : Nonempty (Slices Y) := by
  choose s hs using fun a : {a : Y.𝕋W // a ≠ 0} => h.slices a a.2
  exact ⟨_, fun a => ⟨s a, (hM _ (s a).imports).some⟩, fun a h => by_contra fun ha =>
    hs ⟨a, ha⟩ ((map_eq_zero_iff _ (MainRep.injective _)).1 (h ⟨a, ha⟩))⟩

theorem SliceWithRep.frob (s : SliceWithRep Y) {w : Place p} (hw : w ∉ D.R) (hg : D.Good w) (hd : w.IsDeep D.K) {φ : D.GK}
    (hφ : w.IsFrob D.K φ) : (s.M.ρ φ).charpolyRev = (Y.H w).map s.φ := by
  rw [s.M.charpolyRev_frob s.imports.laws hw hg hd hφ, s.H w (not_or.2 ⟨hg.1, hw⟩), Polynomial.map_map]
  rfl

variable (Y) in
theorem exists_gram : ∃ e : ZMod p × ZMod p → D.GK, (∀ k, D.cyclotomicCharacterK (e k) = 1) ∧ ∀ s : SliceWithRep Y, ((Det.of s.M.ρ).gram e).det ≠ 0 := by
  obtain ⟨e, he, h⟩ := irreducibleAt_V D
  refine ⟨e, he, fun s => ?_⟩
  simp only [Det.gram, Det.trace_of] at h ⊢
  exact s.M.gram_ne_zero s.imports.laws he h

theorem Slices.exists_isRho (Z : Slices Y) : ∃ ρ, IsRho Y ρ := by
  obtain ⟨e, he, hΔ⟩ := exists_gram Y
  obtain ⟨ρ, -, h⟩ := Rigid.glue (fun i => (Z.s i).φ) Z.inj (cyc D) (fun i => (Z.s i).M.ρ) (fun i => (Z.s i).M.isRep.cont)
    (fun i => (Z.s i).M.trace_conjugate_eq_trace_inv (Z.s i).imports.laws) (fun g => mem_closure D (C := {g | ∃ a, ∀ i, ((Z.s i).M.ρ g).trace = (Z.s i).φ a})
    fun w φ h => ⟨-(Y.H w).coeff 1, fun i => by
      rw [map_neg, ← coeff_map, ← (Z.s i).frob (h.notMem ∘ .inr) h.good h.deep h.frob]; simp⟩) e he fun i => hΔ _
  have hP (i g) : (ρ.poly g).map (Z.s i).φ = ((Z.s i).M.ρ g).charpolyRev := congrArg (·.poly g) (h i)
  refine ⟨ρ, fun k => Rigid.isCont_of_forall (fun i => (Z.s i).φ) Z.inj fun i => ?_, fun g x hx => Z.poly_eq fun i => ?_,
    fun g => Z.poly_eq fun i => ?_, fun w hw hg hd φ hφ => Z.poly_eq fun i => (hP i φ).trans ((Z.s i).frob hw hg hd hφ)⟩
  · simp only [← coeff_map, hP]
    exact .charpolyRev_coeff (Z.s i).M.isRep.cont k
  · rw [hP, hP, map_mul, eq_one_of_levelKer D (Z.s i).M.isRep D.isGoodModulus_basePlaces.stable (Z.s i).M.ρ_N x hx, mul_one]
  · rw [hP, hP]
    exact Newton.charpolyRev_eq fun k => by simp only [← map_pow, inv_pow, (Z.s i).M.trace_conjugate_eq_trace_inv (Z.s i).imports.laws]

variable (Y) in
theorem isUnit_two : IsUnit (2 : Y.𝕋) := .of_map (residue _) _ (by
  rw [map_ofNat]
  exact (Ring.two_ne_zero (by rw [ringChar.eq (ResidueField Y.𝕋) p]; exact D.p_ne_two)).isUnit)

theorem SliceWithRep.trace_σ (s : SliceWithRep Y) : (s.M.ρ D.σK).trace = 1 := by
  have h1 : s.M.ρ D.σK * s.M.ρ D.σK = 1 := by rw [← map_mul]; exact s.M.ρ_N _ D.σ_sq
  have h2 (A : Type) [CommRing A] : D.PermutationModuleBar A D.σK * D.PermutationModuleBar A D.σK = 1 := by rw [← map_mul]; exact D.V_N _ D.σ_sq
  obtain ⟨u, hu⟩ : IsUnit (1 + s.M.ρ D.σK * D.PermutationModuleBar s.M.A D.σK) := by
    refine (Matrix.isUnit_iff_isUnit_det _).2 (.of_map (residue _) _ ?_)
    have e1 : (residue s.M.A).mapMatrix (s.M.ρ D.σK) = D.PermutationModuleBar _ D.σK := DFunLike.congr_fun s.M.residual _
    have e2 : (residue s.M.A).mapMatrix (D.PermutationModuleBar _ D.σK) = D.PermutationModuleBar _ D.σK := by ext; simp [Setting.PermutationModuleBar, D.V_apply]
    rw [RingHom.map_det, map_add, map_one, map_mul, e1, e2, h2, ← Matrix.isUnit_iff_isUnit_det, one_add_one_eq_two]
    simpa only [map_ofNat] using (((isUnit_two Y).map s.φ).map (residue _)).map (Matrix.scalar (ZMod p))
  have h3 : s.M.ρ D.σK * u.1 = u.1 * D.PermutationModuleBar s.M.A D.σK := by
    rw [hu, mul_add, ← mul_assoc, h1, add_mul, mul_assoc, h2]; simp [add_comm]
  have h4 (j : ZMod p) : j = -j ↔ j = 0 :=
    eq_comm.trans (Ring.eq_self_iff_eq_zero_of_char_ne_two (by rw [ZMod.ringChar_zmod_n]; exact D.p_ne_two))
  rw [(Units.eq_mul_inv_iff_mul_eq _).2 h3, Matrix.trace_units_conj]
  simp [Matrix.trace, Setting.PermutationModuleBar, D.V_apply, h4]

end HeckeFamilyGluing

open HeckeFamilyGluing

namespace IsRho

variable (h : IsRho Y ρ)
include h

theorem cont_trace : IsCont Y.𝕋 ρ.trace := (h.cont 1).neg

theorem trace_conjugate_eq_trace_inv (g) : ρ.trace (D.cK g) = ρ.trace g⁻¹ := by rw [Det.trace, h.polarised, Det.trace]

theorem goodFrob {w φ} (k : GoodFrob D w φ) : ρ.poly φ = Y.H w := h.frob w (k.notMem ∘ .inr) k.good k.deep φ k.frob

theorem map_eq {B : Type} [CommRing B] [IsDomain B] [CharZero B] [IsNoetherianRing B] [IsLocalRing B] (f : Y.𝕋 →+* B)
    [IsLocalHom f] {σ : Det D.GK (ZMod p) B} (hc : IsCont B fun g => σ.trace g) (hp : ∀ g, σ.trace (D.cK g) = σ.trace g⁻¹)
    {𝔭} (hi : σ.IrreducibleAt D.cyclotomicCharacterK.ker 𝔭) (hf : ∀ w φ, GoodFrob D w φ → σ.poly φ = (Y.H w).map f) : ρ.map f = σ :=
  Rigid.unique (cyc D) hp (by simp [h.trace_conjugate_eq_trace_inv]) hi (eq_of_frob D ((h.cont_trace.localHom f).congr (by simp)) hc
    fun w φ k => by simp [Det.trace, hf w φ k, h.goodFrob k])

theorem map_slice (s : SliceWithRep Y) : ρ.map s.φ = .of s.M.ρ := by
  obtain ⟨e, he, hΔ⟩ := exists_gram Y
  refine h.map_eq s.φ ?_ (by simpa using s.M.trace_conjugate_eq_trace_inv s.imports.laws) (𝔭 := ⊥) ⟨e, he, hΔ s⟩
    fun w φ k => s.frob (k.notMem ∘ .inr) k.good k.deep k.frob
  simp only [Det.trace_of]
  exact .sum _ fun k _ => s.M.isRep.cont k k

variable (Z : Slices Y)
include Z

theorem unique (h' : IsRho Y ρ') : ρ' = ρ := by
  obtain ⟨e, he, hΔ⟩ := exists_gram Y
  obtain ⟨s⟩ := Z.nonempty
  refine Rigid.unique (cyc D) h.trace_conjugate_eq_trace_inv h'.trace_conjugate_eq_trace_inv
    (Det.irreducibleAt_map.1 (show (ρ.map s.φ).IrreducibleAt _ ⊥ from h.map_slice s ▸ ⟨e, he, hΔ s⟩))
    (eq_of_frob D h'.cont_trace h.cont_trace fun w φ k => by simp [Det.trace, h.goodFrob k, h'.goodFrob k])

theorem trace_σ : ρ.trace D.σK = 1 := Z.eq fun s => by rw [← Det.trace_map, h.map_slice, Det.trace_of, s.trace_σ, map_one]

theorem polynomialAtMarkedPlaces_holds : PolynomialAtMarkedPlaces Y ρ := by
  intro w hw τ φ hq
  refine ⟨Z.poly_eq fun i => ?_, fun e e1 e2 => ?_⟩
  · generalize Z.s i = s
    rw [← Det.map_poly, h.map_slice, Det.of_poly, (s.M.patching s.imports.laws hw hq).1, s.Hplus _ hw hq, s.Hminus _ hw hq,
      ← Polynomial.map_mul, Polynomial.map_map]
    rfl
  have key {R : Type} [CommRing R] {f : Y.𝕋 →+* R} {r : MatRep D.GK (ZMod p) R} (hr : ρ.map f = .of r) (g δ) :
      f (ρ.trace g + (δ - 1) * e.sum fun k a => a * ρ.trace (g * φ ^ k)) =
        (r g * (1 + (f δ - 1) • aeval (r φ) (e.map f))).trace := by
    rw [aeval_def, eval₂_map, eval₂_eq_sum]
    simp only [RingHom.comp_apply, ← Algebra.smul_def]
    simp [Polynomial.sum, ← Det.trace_map, hr, mul_add, Finset.mul_sum]
  have rev {R : Type} [CommRing R] (f : Y.𝕋 →+* R) {a b : Y.𝕋[X]} (h : a.reverse ∣ b) : (a.map f).reverse ∣ b.map f := by
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (natDegree_map_le (f := f) (p := a))
    refine dvd_trans ⟨reflect k 1, ?_⟩ (Polynomial.map_dvd f h)
    rw [reverse, reverse, ← reflect_mul _ _ le_rfl (by simp), mul_one, ← hk, reflect_map]
  have H (g) : ρ.trace (g * τ) = ρ.trace g + (Y.δ ⟨w, τ, φ⟩ - 1) * e.sum fun k a => a * ρ.trace (g * φ ^ k) := by
    refine Z.eq fun s => ?_
    rw [key (h.map_slice s), ← Det.trace_map, h.map_slice, Det.trace_of, map_mul,
      (s.M.patching s.imports.laws hw hq).2 (e.map (s.f.comp (algebraMap Y.𝕋 _))) (by rw [s.Hplus _ hw hq]; exact rev _ e1)
        (by rw [s.Hminus _ hw hq]; simpa using rev (s.f.comp (algebraMap Y.𝕋 _)) e2), s.δ _ hw hq, Polynomial.map_map]
    rfl
  refine ⟨H, fun R _ f r hr hi => Det.Irreducible.ext (hr ▸ hi) fun g => ?_⟩
  rw [← key hr, ← H, ← Det.trace_map, hr, Det.trace_of, map_mul]

end IsRho

end ArtinSoluble.R
