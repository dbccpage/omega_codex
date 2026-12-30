import Gln.AutomorphicForms.GeneralLinear.NumberFields.GaloisRepresentations.LanglandsGroupLocalParameters.RealPlaceDatum
import Gln.AutomorphicForms.GeneralLinear.NumberFields.GaloisRepresentations.LanglandsGroupLocalParameters.ComplexEmbeddings
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.LocalParameters.LabelledFrobenius

open NumberField Filter Complex RamanujanSelberg Matrix Topology
open QuaternionForms (WeilGroup)
open QuaternionForms.Weil.Numbers (place res mem_place res_apply)
open GaussianFoundations.Lie (S3)
open GaussianFoundations.Motives (Qbar GalQ)
open Automorphic (IsChar)
open Automorphic.Curve (extend)
open scoped Classical ComplexConjugate

noncomputable section
namespace GeneralLinearForms.Langlands
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Local GeneralLinearForms.Twisted
open LocalLanglandsTheory (Mat)

variable {M : Model} {dg : St_deg} {P : RealPlace M} {e : Qbar →+* ℂ} {he : ∀ w a, e (M.gal (P.ι w) a) = ac w (e a)}
  {K : Type} [Field K] [NumberField K] {ε : K →+* Qbar} {p : Nat.Primes} {y : M.Z} {n : ℕ} {ρ : M.Z → Mat n} {φ : C(M.H K, ℂ)} {γ : Sys K}

def IsConjugateDualCharacter (y : M.Z) (ρ : M.Z → Mat n) (φ : C(M.H K, ℂ)) : Prop := IsChar n φ ∧ ∀ u : M.H K, φ u = conj (ρ (y * u * y⁻¹)).trace
abbrev tt (ε : K →+* Qbar) (p : Nat.Primes) (x : M.Z) : K →+* PadicAlgCl p := (io M p x).toRingHom.comp ε

theorem exists_y (M : Model) (ε : K →+* Qbar) : ∃ y, ∀ a, M.gal y (M.ε K a) = ε a := by
  obtain ⟨s, h⟩ := exists_conj (M.ε K) ε
  obtain ⟨y, rfl⟩ := M.onto s
  exact ⟨y, h⟩

theorem deg_inv (g : LG p) : WeilGroup.deg g⁻¹.1 = -WeilGroup.deg g.1 := rfl
theorem deg_pow (g : LG p) (j : ℕ) : WeilGroup.deg (g ^ j).1 = WeilGroup.deg g.1 * j := by
  change Multiplicative.toAdd (g.1.1.2 ^ j) = _
  rw [toAdd_pow, nsmul_eq_mul, mul_comm]; rfl

theorem good (f : AsaiModelHypotheses M) {Y} (h : M.Tr φ γ) (hY : Has Y γ) {t : K →+* PadicAlgCl p} {v a} (o : PlaceOf t v) (s : Y.HasIsobaricSatakeParameters v a) : Unr t v (M.loc t φ) a :=
  f.well K φ γ h p t ▸ f.good K Y γ hY p t v a o s

theorem pin (f : AsaiModelHypotheses M) (h : M.Tr φ γ) : ∀ᶠ v in cofinite, ∀ a, (∀ (p : Nat.Primes) (t : K →+* PadicAlgCl p), PlaceOf t v → Unr t v (M.loc t φ) a) → γ v = a := by
  obtain ⟨Y, hY, -⟩ := (f.rules K).1.full γ ((M.aut K γ).2 ⟨φ, h⟩)
  filter_upwards [hY.2] with v s a u
  obtain ⟨p, t, o⟩ := (f.named K).1 v
  obtain ⟨g, m, d⟩ := (((f.named K).2 p t).2 v o).1.2
  have k (j : ℕ) : WeilGroup.deg (g ^ j).1 = primeDegreeK v * j := by rw [deg_pow, d]
  exact Mod.ps_inj fun j => (good f h hY o s _ (pow_mem m j) j (k j)).symm.trans (u p t o _ (pow_mem m j) j (k j))

variable (hy : ∀ a, M.gal y (M.ε K a) = ε a)
include hy

theorem H_iff (z : M.Z) : (datum dg P e he).H ε z ↔ y⁻¹ * z * y ∈ M.H K := by
  rw [M.mem]
  refine forall_congr' fun a => ?_
  change M.gal z (ε a) = ε a ↔ _
  rw [map_mul, map_mul, map_inv, AlgEquiv.mul_apply, AlgEquiv.mul_apply, hy, AlgEquiv.aut_inv, AlgEquiv.symm_apply_eq, hy]

theorem H_conj (u : M.H K) : (datum dg P e he).H ε (y * u * y⁻¹ : M.Z) := (H_iff hy _).2 (by simp [mul_assoc])

theorem exists_isConjugateDualCharacter (h : (datum dg P e he).IsRep ε ρ) : ∃ φ : C(M.H K, ℂ), IsConjugateDualCharacter y ρ φ := by
  let π : M.H K →* Mat n := ⟨⟨fun u => ρ (y * u * y⁻¹), by simpa using h.one⟩, fun a b =>
    (congrArg ρ (by simp [mul_assoc])).trans (h.mul (y * a * y⁻¹ : M.Z) (y * b * y⁻¹ : M.Z) (H_conj hy a) (H_conj hy b))⟩
  have c : Continuous π := h.cont.comp_continuous (f := fun u : M.H K => (y * u * y⁻¹ : M.Z)) (by fun_prop) (H_conj hy)
  have i : IsChar n fun u => (π u).trace := ⟨π, c, fun u => mem_unitaryGroup_iff'.2 (h.unitary _ (H_conj hy u)), fun _ => rfl⟩
  exact ⟨⟨_, i.star.continuous⟩, i.star, fun _ => rfl⟩

theorem exists_rep (h : IsChar n φ) : ∃ ρ : M.Z → Mat n, (datum dg P e he).IsRep ε ρ ∧ IsConjugateDualCharacter y ρ φ := by
  obtain ⟨π, c, u, t⟩ := h.star
  let ρ : M.Z → Mat n := fun z => if k : y⁻¹ * z * y ∈ M.H K then π ⟨_, k⟩ else 0
  have v (z) (k : y⁻¹ * z * y ∈ M.H K) : ρ z = π ⟨_, k⟩ := dite_eq_left k
  refine ⟨ρ, ⟨(v 1 (by simp)).trans ((congrArg π (Subtype.ext (by simp))).trans π.map_one), fun (a b : M.Z) ha hb => ?_, fun a ha => ?_, ?_⟩, h, fun a => ?_⟩
  · rw [H_iff hy] at ha hb
    have : y⁻¹ * (a * b) * y = y⁻¹ * a * y * (y⁻¹ * b * y) := by group
    change ρ (a * b) = ρ a * ρ b
    rw [v a ha, v b hb, v _ (this ▸ mul_mem ha hb), ← map_mul]
    exact congrArg π (Subtype.ext this)
  · rw [v a ((H_iff hy a).1 ha)]
    exact mem_unitaryGroup_iff'.1 (u _)
  · rw [continuousOn_iff_continuous_domRestrict]
    have : Continuous fun z : {z : M.Z | (datum dg P e he).H ε z} => π ⟨y⁻¹ * z * y, (H_iff hy _).1 z.2⟩ := c.comp (Continuous.subtype_mk (by fun_prop) _)
    exact this.congr fun z => (v _ _).symm
  · rw [v _ (by simp [mul_assoc]), t]
    simp [mul_assoc]

theorem IsConjugateDualCharacter.ext (h : IsConjugateDualCharacter y ρ φ) (x g : M.Z) (k : (datum dg P e he).H ε (x⁻¹ * g * x : M.Z)) : extend φ ((x * y)⁻¹ * g * (x * y)) = conj (ρ (x⁻¹ * g * x)).trace := by
  have : (x * y)⁻¹ * g * (x * y) = y⁻¹ * (x⁻¹ * g * x) * y := by group
  rw [this, extend, dite_eq_left ((H_iff hy _).1 k), h.2]
  simp [mul_assoc]

theorem at_tt (x : M.Z) : M.DefinesPadicEmbedding (x * y) (tt ε p x) := fun a => by
  rw [map_mul, AlgEquiv.mul_apply, hy]; rfl

theorem tt_onto (f : AsaiModelHypotheses M) (t : K →+* PadicAlgCl p) : ∃ x : M.Z, tt ε p x = t := by
  obtain ⟨x, h⟩ := ((f.rules K).2.2.2 p).1.ex t
  refine ⟨x * y⁻¹, RingHom.ext fun a => (at_tt hy _ a).symm.trans ?_⟩
  rw [inv_mul_cancel_right, h]

theorem H_loc (f : AsaiModelHypotheses M) (x : M.Z) {g : LG p} (m : g ∈ CompletionLanglandsSubgroup (tt ε p x)) : (datum dg P e he).H ε (x⁻¹ * M.j p g * x : M.Z) :=
  (H_iff hy _).2 (by simpa [mul_assoc] using (((f.rules K).2.2.2 p).1.mem _ _ g (at_tt hy x)).2 m)

variable (dg P he) in
include dg he in
theorem IsConjugateDualCharacter.loc (f : AsaiModelHypotheses M) (h : IsConjugateDualCharacter y ρ φ) (x : M.Z) {g : LG p} (m : g ∈ CompletionLanglandsSubgroup (tt ε p x)) : M.loc (tt ε p x) φ g = conj (ρ (x⁻¹ * M.j p g * x)).trace :=
  (((f.rules K).2.2.2 p).1.eq _ _ φ g (at_tt hy x) h.1.map_conj).trans (h.ext hy x _ (H_loc (dg := dg) (he := he) hy f x m))

variable (dg P he) in
include dg he in
theorem IsConjugateDualCharacter.loc_inv (f : AsaiModelHypotheses M) (h : IsConjugateDualCharacter y ρ φ) (x : M.Z) {g : LG p} (m : g ∈ CompletionLanglandsSubgroup (tt ε p x)) : M.loc (tt ε p x) φ g⁻¹ = (ρ (x⁻¹ * M.j p g * x)).trace := by
  obtain ⟨J, hJ⟩ := ((f.rules K).2.2.2 p).1.hom (tt ε p x)
  have := hJ φ (⟨g, m⟩⁻¹)
  rw [map_inv, h.1.map_inv, ← hJ φ ⟨g, m⟩, h.loc dg P he hy f x m, conj_conj] at this
  exact this

theorem unr_iff (f : AsaiModelHypotheses M) (h : IsConjugateDualCharacter y ρ φ) (v a) : (datum dg P e he).Unr ε ρ v a ↔ ∀ (p : Nat.Primes) (t : K →+* PadicAlgCl p), PlaceOf t v → Unr t v (M.loc t φ) a := by
  constructor
  · intro u p t o g m j d
    obtain ⟨x, rfl⟩ := tt_onto hy f t
    have := u p x _ j (S3.equivSU2 g⁻¹.2) ((weil_iff v x _ _).2 ⟨o, g⁻¹.1, inv_mem m, by rw [deg_inv, d]; ring, rfl⟩)
    rw [loc_eq, ← h.loc_inv dg P he hy f x (inv_mem m), inv_inv] at this
    exact this
  · intro u p x σ j c k
    obtain ⟨o, w, m, d, rfl⟩ := (weil_iff v x _ _).1 k
    obtain ⟨c, rfl⟩ := S3.equivSU2.surjective c
    have m' : (w, c) ∈ CompletionLanglandsSubgroup (tt ε p x) := m
    exact (congrArg (fun z => (ρ z).trace) (loc_eq x (w, c))).trans ((h.loc_inv dg P he hy f x m').symm.trans (u p _ o _ (inv_mem m') j (by rw [deg_inv, d]; ring)))

theorem attached_of (f : AsaiModelHypotheses M) (h : IsConjugateDualCharacter y ρ φ) (r : (datum dg P e he).IsRep ε ρ) {Y} (t : M.Tr φ γ) (hY : Has Y γ) : (datum dg P e he).Attached ε ρ Y :=
  ⟨hY.1, r, hY.2.mono fun v s => ⟨_, s, (unr_iff hy f h v _).2 fun _ _ o => good f t hY o s⟩⟩

theorem of_attached (f : AsaiModelHypotheses M) {Y} (a : (datum dg P e he).Attached ε ρ Y) : ∃ (φ : C(M.H K, ℂ)) (γ : Sys K), IsConjugateDualCharacter y ρ φ ∧ M.Tr φ γ ∧ Has Y γ := by
  obtain ⟨φ, h⟩ := exists_isConjugateDualCharacter hy a.2.1
  obtain ⟨γ, t⟩ := M.sys K φ n h.1
  exact ⟨φ, γ, h, t, a.1, (a.2.2.and (pin f t)).mono fun v ⟨⟨b, s, u⟩, k⟩ => k b ((unr_iff hy f h v b).1 u) ▸ s⟩

end GeneralLinearForms.Langlands
