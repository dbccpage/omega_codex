import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.RankinSelberg.LocalIntegrals.Defs
import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.RankinSelberg.Periods.Places
open NumberField MeasureTheory
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinSoluble.X.A12.Loc
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.BaseChangeLemmaOfInputs ArtinGalois.AutomorphicHeckeAnalysis.MassIdentityPieces ArtinGalois.AutomorphicHeckeAnalysis.SpectralProjectionPieces
  ArtinGalois.AutomorphicHeckeAnalysis.MassGlobalUnfolding ArtinGalois.AutomorphicHeckeAnalysis.Mt ArtinGalois.AutomorphicHeckeAnalysis.Mz ArtinGalois.AutomorphicHeckeAnalysis.PeriodInvarianceFactorisation ArtinGalois.AutomorphicHeckeAnalysis.ProductMeasureFubini
attribute [local instance] ArtinGalois.AutomorphicHeckeAnalysis.PeriodInvarianceFactorisation.inst_measurableSpace_gl_adicCompletion ArtinGalois.AutomorphicHeckeAnalysis.PeriodInvarianceFactorisation.inst_borelSpace_gl_adicCompletion
variable {k : Fld} [NumberField k] [IsCMField k] (g : GlobalChoices k) {m : ℕ}

namespace IntegralHilbert90
open ArtinSoluble.X.A12.Norm (conjOf_conjOf)

def ew (w : RamanujanSelberg.Pl k) : RamanujanSelberg.Ad k →+* w.adicCompletion k :=
  { toFun := fun a => a.2 w, map_one' := rfl, map_mul' := fun _ _ => rfl, map_zero' := rfl, map_add' := fun _ _ => rfl }

def IntegralAdelesAt (w : RamanujanSelberg.Pl k) : Subring (RamanujanSelberg.Ad k) := (w.adicCompletionIntegers k).toSubring.comap (ew w)

variable {w : RamanujanSelberg.Pl k} {a : RamanujanSelberg.Ad k}

theorem mem_int {x : w.adicCompletion k} : x ∈ w.adicCompletionIntegers k ↔ ‖x‖ ≤ 1 := (Valued.toNormedField.norm_le_one_iff (x := x)).symm
theorem mem_integralAdelesAt_iff : a ∈ IntegralAdelesAt w ↔ ‖ew w a‖ ≤ 1 := mem_int
theorem norm_c (hc : ConjStd) (w a) : ‖ew w (g.c a)‖ = ‖ew (conjOf w) a‖ := (hc k g.c g.hc).2 a w
theorem cpt_val (y : RamanujanSelberg.G k m) : (cpt w y).val = (ew w).mapMatrix y.val := rfl

theorem isUnit_int {x : w.adicCompletionIntegers k} : IsUnit x ↔ ‖x.1‖ = 1 := by
  refine ⟨fun h => ?_, fun h => .of_mul_eq_one ⟨x.1⁻¹, mem_int.2 (by simp [h])⟩
    (Subtype.ext (mul_inv_cancel₀ (norm_ne_zero_iff.1 (h ▸ one_ne_zero))))⟩
  obtain ⟨y, e⟩ := h.exists_right_inv
  have : ‖x.1‖ * ‖y.1‖ = 1 := by rw [← norm_mul, show x.1 * y.1 = 1 from congrArg Subtype.val e, norm_one]
  nlinarith [mem_int.1 x.2, mem_int.1 y.2, norm_nonneg x.1]

theorem mem_integralPoints_iff_entries_det {y : GL (Fin m) (w.adicCompletion k)} {u : Matrix (Fin m) (Fin m) (RamanujanSelberg.Ad k)} (e : y.val = (ew w).mapMatrix u) :
    y ∈ RamanujanSelberg.KO w m ↔ (∀ i j, u i j ∈ IntegralAdelesAt w) ∧ ‖ew w u.det‖ = 1 := by
  change _ ↔ (∀ i j, (ew w).mapMatrix u i j ∈ w.adicCompletionIntegers k) ∧ _
  rw [RingHom.map_det, ← e]
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨fun i j => (x.val i j).2, (congrArg norm ((w.adicCompletionIntegers k).subtype.map_det x.val)).symm.trans
      (isUnit_int.1 (Matrix.isUnits_det_units x))⟩
  · rintro ⟨a, b⟩
    let x : Matrix (Fin m) (Fin m) (w.adicCompletionIntegers k) := .of fun i j => ⟨_, a i j⟩
    exact ⟨(x.isUnit_iff_isUnit_det.2 (isUnit_int.2
      ((congrArg norm ((w.adicCompletionIntegers k).subtype.map_det x)).trans b))).unit, Units.ext rfl⟩

theorem eventually_component_mem_integralPoints (y : RamanujanSelberg.G k m) : ∀ᶠ w in Filter.cofinite, cpt w y ∈ RamanujanSelberg.KO w m := by
  have h (a : RamanujanSelberg.Ad k) : ∀ᶠ w in Filter.cofinite, a ∈ IntegralAdelesAt w := a.2.2
  obtain ⟨d, e⟩ := (Matrix.isUnits_det_units y).exists_right_inv
  filter_upwards [Filter.eventually_all.2 fun i => Filter.eventually_all.2 fun j => h (y.val i j), h y.val.det, h d] with w a b c
  exact (mem_integralPoints_iff_entries_det (cpt_val y)).2 ⟨a, (isUnit_int (x := ⟨_, b⟩)).1 (.of_mul_eq_one ⟨_, c⟩ (Subtype.ext (congrArg (ew w) e)))⟩

theorem exists_int {k : Type} [Field k] [NumberField k] [IsCMField k]
    (un : ∀ v : RamanujanSelberg.Pl (maximalRealSubfield k), _root_.CMBaseChange.Spl k v ∨ _root_.CMBaseChange.Ine k v) (w : RamanujanSelberg.Pl k) :
    ∃ θ : k, (∀ w, ‖(algebraMap k (RamanujanSelberg.Ad k) θ).2 w‖ ≤ 1) ∧ ‖(algebraMap k (RamanujanSelberg.Ad k) (IsCMField.complexConj k θ - θ)).2 w‖ = 1 := by
  let F := maximalRealSubfield k
  let v : RamanujanSelberg.Pl F := ⟨w.asIdeal.under (𝓞 F), inferInstance, Ideal.under_ne_bot _ w.ne_bot⟩
  have hw : w ∈ AutomorphicRepresentationsGL.placesOver₃ k v := AutomorphicRepresentationsGL.mem_placesOver_iff₃.2 rfl
  have : w.asIdeal.LiesOver v.asIdeal := ⟨rfl⟩
  have H := Ideal.ncard_primesOver_mul_card_inertia_mul_finrank (G := k ≃ₐ[F] k) v.asIdeal w.asIdeal
  rw [IsGalois.card_aut_eq_finrank, Algebra.IsQuadraticExtension.finrank_eq_two] at H
  have bot : w.asIdeal.inertia (k ≃ₐ[F] k) = ⊥ := by
    refine Subgroup.eq_bot_of_card_le _ ?_
    rcases un v with h | h
    · have le := Set.ncard_le_ncard_of_injOn (s := (AutomorphicRepresentationsGL.placesOver₃ k v : Set (RamanujanSelberg.Pl k))) (t := v.asIdeal.primesOver (𝓞 k)) (·.asIdeal)
        (fun x hx => ⟨x.isPrime, ⟨(AutomorphicRepresentationsGL.mem_placesOver_iff₃.1 hx).symm⟩⟩) (fun _ _ _ _ e => IsDedekindDomain.HeightOneSpectrum.ext e)
        (IsDedekindDomain.primesOver_finite _ _)
      rw [Set.ncard_coe_finset, h.1] at le
      have := (Nat.mul_le_mul_right _ le).trans (Nat.le_of_dvd two_pos (Dvd.intro _ H))
      omega
    · have q : SymplecticTransfer.qv v ^ w.asIdeal.inertiaDeg (𝓞 F) = SymplecticTransfer.qv w := by
        unfold SymplecticTransfer.qv; exact_mod_cast Ideal.absNorm_pow_inertiaDeg v.asIdeal w.asIdeal
      rw [(pow_right_strictMono₀ (SymplecticTransfer.one_lt_residueCard₇ v)).injective (q.trans (h.2 ⟨w, hw⟩).1)] at H
      exact (mul_eq_one.1 ((mul_eq_right₀ two_ne_zero).1 H)).2.le
  obtain ⟨θ, hθ⟩ : ∃ θ : 𝓞 k, IsCMField.complexConj k • θ - θ ∉ w.asIdeal :=
    not_forall.1 fun h => IsCMField.complexConj_ne_one k (bot.le h)
  have e (w : RamanujanSelberg.Pl k) (x : k) : (algebraMap k (RamanujanSelberg.Ad k) x).2 w = FinitePlace.embedding w x := rfl
  have n := (FinitePlace.norm_eq_one_iff_notMem k w _).2 hθ
  simp only [e]
  exact ⟨θ, fun w => FinitePlace.norm_le_one k w θ, n⟩

theorem exists_theta (w : RamanujanSelberg.Pl k) : ∃ θ, (∀ w, θ ∈ IntegralAdelesAt w) ∧ ‖ew w (θ - g.c θ)‖ = 1 := by
  obtain ⟨θ, a, b⟩ := exists_int (Per.split_or_inert₂ g) w
  refine ⟨algebraMap k _ θ, fun w => mem_integralAdelesAt_iff.2 (a w), ?_⟩
  rw [g.hc.2, RingHom.map_sub, norm_sub_rev, ← RingHom.map_sub, ← RingHom.map_sub]
  exact b

theorem exists_rows {K : Type} [NormedField K] [IsUltrametricDist K] (A B : Fin m → Fin m → K) {t : K} (ht : ‖t‖ ≤ 1) :
    ∃ s : Finset (Fin m), ‖(Matrix.of (t • A + B)).det‖ ≤ ‖(Matrix.of (s.piecewise A B)).det‖ := by
  have : (Matrix.of (t • A + B)).det = ∑ s : Finset (Fin m), (Matrix.of (s.piecewise (t • A) B)).det :=
    Matrix.detRowAlternating.toMultilinearMap.map_add_univ (t • A) B
  obtain ⟨s, -, h⟩ := IsUltrametricDist.exists_norm_finsetSum_le_of_nonempty Finset.univ_nonempty
    fun s : Finset (Fin m) => (Matrix.of (s.piecewise (t • A) B)).det
  refine ⟨s, this ▸ h.trans ?_⟩
  have : Matrix.of (s.piecewise (t • A) B) = Matrix.diagonal (fun i => if i ∈ s then t else 1) * Matrix.of (s.piecewise A B) := by
    ext i j; by_cases h : i ∈ s <;> simp [h]
  rw [this, Matrix.det_mul, norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (by simpa using pow_le_one₀ (norm_nonneg _) ht)

theorem mapMatrix_smul₂ {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) (a : A) (x : Matrix (Fin m) (Fin m) A) :
    f.mapMatrix (a • x) = f a • f.mapMatrix x := Matrix.ext fun _ _ => f.map_mul _ _

theorem h90 {A K : Type} [CommRing A] [NormedField K] [IsUltrametricDist K] (f : A →+* K) (c : A →+* A) (cc : ∀ a, c (c a) = a)
    {θ : A} (h1 : ‖f (c θ)‖ ≤ 1) (h2 : ‖f (θ - c θ)‖ = 1) {s : Matrix (Fin m) (Fin m) A} (hs : c.mapMatrix s * s = 1) :
    ∃ u, c.mapMatrix u * s = u ∧ 1 ≤ ‖f u.det‖ ∧ ∀ O : Subring A, θ ∈ O → c θ ∈ O → (∀ i j, s i j ∈ O) → ∀ i j, u i j ∈ O := by
  let U (x : Fin m → A) := Matrix.diagonal x + Matrix.diagonal (fun i => c (x i)) * s
  have hU (x i j) : U x i j = (if i = j then x i else 0) + c (x i) * s i j := by simp [U, Matrix.diagonal_apply]
  obtain ⟨J, h⟩ := exists_rows (fun i j => f (U 1 i j)) (fun i j => f (U (fun _ => θ) i j)) (t := -f (c θ)) (by simpa using h1)
  refine ⟨U fun i => if i ∈ J then 1 else θ, ?_, ?_, fun O a b d i j => ?_⟩
  · generalize (fun i => if i ∈ J then 1 else θ) = x
    simp only [U, map_add, map_mul, add_mul, mul_assoc, hs]
    simp [cc, add_comm]
  · have : 1 = ‖(Matrix.diagonal fun _ : Fin m => f (θ - c θ)).det‖ := by rw [Matrix.det_diagonal, norm_prod, h2, Finset.prod_const_one]
    rw [this, f.map_det]
    convert h using 3 <;> ext i j
    · by_cases e : i = j <;> simp [hU, e]; ring
    · by_cases e : i ∈ J <;> simp [hU, e]
  · rw [hU]
    refine add_mem ?_ (mul_mem ?_ (d i j)) <;> split_ifs <;> simp [a, b]

theorem hilbert90_rank_one {A K : Type} [CommRing A] [Field K] (f : A →+* K) (c : A →+* A) (cc : ∀ a, c (c a) = a)
    {θ z : A} (h : f (θ - c θ) ≠ 0) (hz : z * c z = 1) : ∃ t, c t * z = t ∧ f t ≠ 0 := by
  by_contra! H
  have e (x) := H (x + z * c x) (by simp only [map_add, map_mul, cc]; linear_combination x * hz)
  refine h ?_
  rw [show θ - c θ = θ + z * c θ - c θ * (1 + z * c 1) by rw [map_one]; ring, map_sub, map_mul, e, e, mul_zero, sub_zero]

theorem isUnit_cut {A : Type} [CommRing A] {e d : A} {x : Matrix (Fin m) (Fin m) A} (he : e * e = e) (h : e * (d * x.det) = e) :
    IsUnit (e • x + (1 - e) • 1) := .of_mul_eq_one ((e * d) • x.adjugate + (1 - e) • 1) <| by
  simp only [add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_adjugate, mul_one, one_mul]
  match_scalars <;> grind

theorem exists_adele (S : Finset (RamanujanSelberg.Pl k)) (f : ∀ w : RamanujanSelberg.Pl k, w.adicCompletion k) :
    ∃ a : RamanujanSelberg.Ad k, a.1 = 0 ∧ ∀ w, ew w a = if w ∈ S then f w else 0 :=
  ⟨(0, ⟨fun w => if w ∈ S then f w else 0, S.eventually_cofinite_notMem.mono fun w h => by simp [h]⟩), rfl, fun _ => rfl⟩

theorem exists_cut (hc : ConjStd) {S : Finset (RamanujanSelberg.Pl k)} (hS : ∀ w ∈ S, conjOf w ∈ S) {x : Matrix (Fin m) (Fin m) (RamanujanSelberg.Ad k)}
    (hx : ∀ w ∈ S, ew w x.det ≠ 0) (fx : g.c.toRingHom.mapMatrix x = x ∨ ∀ y, Commute y x) :
    ∃ h ∈ FixedTimesCentreSubgroup g m, (∀ w ∉ S, cpt w h = 1) ∧ ∀ w ∈ S, (cpt w h).val = (ew w).mapMatrix x := by
  obtain ⟨e, ce, e0, he⟩ : ∃ e : RamanujanSelberg.Ad k, g.c.toRingHom e = e ∧ e.1 = 0 ∧ ∀ w, ew w e = if w ∈ S then 1 else 0 := by
    obtain ⟨e, e0, he⟩ := exists_adele S fun _ => 1
    refine ⟨e * g.c e, by simp [(hc k g.c g.hc).1, mul_comm], mul_eq_zero_of_left e0 _, fun w => ?_⟩
    by_cases h : w ∈ S
    · simpa [he, h, hS w h, sub_eq_zero] using norm_c g hc w (e - 1)
    · simp [he, h]
  have one (a) (h : ∀ w ∈ S, ew w a = 1) : e * a = e := Prod.ext ((mul_eq_zero_of_left e0 _).trans e0.symm) <|
    Subtype.ext <| funext fun w => show ew w (e * a) = ew w e by by_cases i : w ∈ S <;> simp [he, i, h w]
  obtain ⟨d, -, hd⟩ := exists_adele S fun w => (ew w x.det)⁻¹
  obtain ⟨h, hh⟩ := isUnit_cut (one e fun w i => by simp [he, i]) (one (d * x.det) fun w i => by simp [hd, i, hx w i])
  have val {B : Type} [CommRing B] (f : RamanujanSelberg.Ad k →+* B) : f.mapMatrix h.val = f e • f.mapMatrix x + (1 - f e) • 1 := by
    rw [hh, RingHom.map_add, mapMatrix_smul₂, mapMatrix_smul₂, f.map_sub, f.map_one, RingHom.map_one]
  refine ⟨h, ?_, fun w i => Units.ext ?_, fun w i => ?_⟩
  · rcases fx with fx | fx
    · exact Subgroup.mem_sup_left (Units.ext ((val g.c.toRingHom).trans (by rw [ce, fx]; exact hh.symm)))
    · refine Subgroup.mem_sup_right (Subgroup.mem_center_iff.2 fun y => Units.ext ?_)
      rw [Units.val_mul, Units.val_mul, hh]
      exact ((fx _).smul_right e).add_right ((Commute.one_right _).smul_right _)
  all_goals rw [cpt_val, val, he]; simp [i]

theorem scalar_val_eq_smul_one₂ {A : Type} [CommRing A] (z : Aˣ) : (RamanujanSelberg.blockScalarDiagonal m z : GL (Fin m) A).val = z.val • 1 := by
  simp [RamanujanSelberg.blockScalarDiagonal, Matrix.smul_one_eq_diagonal]

theorem cocycle {A : Type} [CommRing A] (c : A →+* A) (cc : ∀ a, c (c a) = a) {z : Aˣ} (hz : z * c z = 1) (y s : GL (Fin m) A)
    (e : RamanujanSelberg.blockScalarDiagonal m z * (y⁻¹ * 1 * Matrix.GeneralLinearGroup.map c y) = s) : c.mapMatrix s.val * s.val = 1 ∧
    ∀ u t, c.mapMatrix u * s.val = u → c t * z = t → c.mapMatrix (t • (c.mapMatrix u * y⁻¹.val)) = t • (c.mapMatrix u * y⁻¹.val) := by
  have hs : s.val = z.val • (y⁻¹.val * c.mapMatrix y.val) := by rw [← e, mul_one, Units.val_mul, scalar_val_eq_smul_one₂, smul_one_mul]; rfl
  have CC (x : Matrix (Fin m) (Fin m) A) : c.mapMatrix (c.mapMatrix x) = x := Matrix.ext fun _ _ => cc _
  refine ⟨?_, fun u t hu ht => ?_⟩
  · rw [hs, mapMatrix_smul₂, map_mul, CC, smul_mul_smul, mul_comm (c z), hz, one_smul, mul_assoc, Units.mul_inv_cancel_left, ← map_mul,
      Units.inv_mul, map_one]
  · rw [mapMatrix_smul₂, map_mul, CC]
    nth_rw 1 [← hu]
    rw [hs, Matrix.mul_smul, Matrix.smul_mul, smul_smul, ht, mul_assoc, mul_assoc, ← map_mul, Units.mul_inv, map_one, mul_one]

theorem step (hc : ConjStd) (w : RamanujanSelberg.Pl k) (y : RamanujanSelberg.G k m) {z : (RamanujanSelberg.Ad k)ˣ} (hz : z.val * g.c z.val = 1)
    (ko : ∀ x ∈ ({w, conjOf w} : Finset _), cpt x (RamanujanSelberg.blockScalarDiagonal m z * g.act 1 y) ∈ RamanujanSelberg.KO x m) :
    ∃ h ∈ FixedTimesCentreSubgroup g m, (∀ x ∉ ({w, conjOf w} : Finset _), cpt x h = 1) ∧ ∀ x ∈ ({w, conjOf w} : Finset _), cpt x (h * y) ∈ RamanujanSelberg.KO x m := by
  have all {P : RamanujanSelberg.Pl k → Prop} (a : P w) (b : P (conjOf w)) : ∀ x ∈ ({w, conjOf w} : Finset _), P x := by simp [a, b]
  have hS : ∀ x ∈ ({w, conjOf w} : Finset _), conjOf x ∈ ({w, conjOf w} : Finset _) := by simp [conjOf_conjOf]
  have hw := Finset.mem_insert_self w {conjOf w}
  generalize ({w, conjOf w} : Finset _) = S at *
  generalize e : RamanujanSelberg.blockScalarDiagonal m z * g.act 1 y = s at ko
  let c := g.c.toRingHom
  have cc : ∀ a, c (c a) = a := (hc k g.c g.hc).1
  have nc : ∀ w a, ‖ew w (c a)‖ = ‖ew (conjOf w) a‖ := norm_c g hc
  have oc {x a} (h : a ∈ IntegralAdelesAt (conjOf x)) : c a ∈ IntegralAdelesAt x := by rwa [mem_integralAdelesAt_iff, nc, ← mem_integralAdelesAt_iff]
  replace ko := fun x i => (mem_integralPoints_iff_entries_det (cpt_val s)).1 (ko x i)
  obtain ⟨θ, θ1, θ2⟩ := exists_theta g w
  obtain ⟨s1, s2⟩ := cocycle c cc hz y s e
  obtain ⟨u, u1, u2, u3⟩ := h90 (ew w) c cc (mem_integralAdelesAt_iff.1 (oc (θ1 _))) θ2 s1
  obtain ⟨t, t1, t2⟩ := hilbert90_rank_one (ew w) c cc (θ := θ) (norm_ne_zero_iff.1 (θ2.trans_ne one_ne_zero)) hz
  have ui (x i) := u3 (IntegralAdelesAt x) (θ1 x) (oc (θ1 _)) (ko x i).1
  have d1 : ‖ew w u.det‖ = 1 := u2.antisymm' <| mem_integralAdelesAt_iff.1 <| by
    rw [Matrix.det_apply']
    exact Subring.sum_mem _ fun _ _ => Subring.mul_mem _ (intCast_mem _ _) (Subring.prod_mem _ fun _ _ => ui w hw _ _)
  have ud : ∀ x ∈ S, ‖ew x (c.mapMatrix u).det‖ = 1 := all
    (by rwa [← u1, Matrix.det_mul, RingHom.map_mul, norm_mul, (ko w hw).2, mul_one] at d1) (by rwa [← c.map_det, ← nc, cc])
  have t0 : ∀ x ∈ S, ew x t ≠ 0 := all t2 <| by
    rw [← t1, RingHom.map_mul] at t2
    rw [← norm_ne_zero_iff, ← nc, norm_ne_zero_iff]
    exact left_ne_zero_of_mul t2
  obtain ⟨r, -, hr⟩ := exists_adele S fun w => (ew w t)⁻¹
  obtain ⟨a, a1, a2, a3⟩ := exists_cut g (m := m) hc hS (x := r • 1) (fun x i => by simp [hr, i, t0 x i])
    (.inr fun _ => (Commute.one_right _).smul_right _)
  obtain ⟨b, b1, b2, b3⟩ := exists_cut g hc hS (fun x i => by
    rw [Matrix.det_smul, Matrix.det_mul, RingHom.map_mul, RingHom.map_mul, RingHom.map_pow]
    exact mul_ne_zero (pow_ne_zero _ (t0 x i)) (mul_ne_zero (norm_ne_zero_iff.1 ((ud x i).trans_ne one_ne_zero))
      ((Matrix.isUnits_det_units y⁻¹).map _).ne_zero)) (.inl (s2 u t u1 t1))
  refine ⟨a * b, Subgroup.mul_mem _ a1 b1, fun x i => by rw [MonoidHom.map_mul, a2 x i, b2 x i, mul_one],
    fun x i => (mem_integralPoints_iff_entries_det (u := c.mapMatrix u) ?_).2 ⟨fun _ _ => oc (ui _ (hS x i) _ _), ud x i⟩⟩
  rw [MonoidHom.map_mul, MonoidHom.map_mul, Units.val_mul, Units.val_mul, a3 x i, b3 x i, cpt_val, ← RingHom.map_mul, ← RingHom.map_mul,
    smul_one_mul, smul_smul, Matrix.smul_mul, Units.inv_mul_cancel_right, mapMatrix_smul₂, RingHom.map_mul, hr, if_pos i,
    inv_mul_cancel₀ (t0 x i), one_smul]

theorem disjoint {v v' : (places k).V} (h : w ∈ ({v.1, conjOf v.1} : Finset _)) (h' : w ∈ ({v'.1, conjOf v'.1} : Finset _)) : v = v' := by
  have f (v : (places k).V) (h : w ∈ ({v.1, conjOf v.1} : Finset _)) := AutomorphicRepresentationsGL.mem_placesOver_iff₃.1 ((ArtinGaloisProofs.a12_as.mem_placesOver_ch_iff v w).2 (by simpa using h))
  exact ArtinGaloisProofs.a12_as.ch_injective₃ (IsDedekindDomain.HeightOneSpectrum.ext ((f v h).symm.trans (f v' h')))

theorem cover (w : RamanujanSelberg.Pl k) : ∃ v : (places k).V, w ∈ ({v.1, conjOf v.1} : Finset _) := by
  by_cases h : WellOrderingRel (conjOf w) w
  · exact ⟨⟨conjOf w, by rw [Chosen, conjOf_conjOf]; exact asymm h⟩, by simp [conjOf_conjOf]⟩
  · exact ⟨⟨w, h⟩, by simp⟩

end IntegralHilbert90

theorem integral_hilbert90 (hc : ConjStd) (E : Finset (places k).V) (y : RamanujanSelberg.G k (m + 1))
    (hy : ∀ v : (places k).V, v ∉ E → ∃ z : (RamanujanSelberg.Ad k)ˣ, z.val * g.c z.val = 1 ∧
      cpt v.1 (RamanujanSelberg.blockScalarDiagonal (m + 1) z * g.act 1 y) ∈ RamanujanSelberg.KO v.1 _ ∧
      cpt (conjOf v.1) (RamanujanSelberg.blockScalarDiagonal (m + 1) z * g.act 1 y) ∈ RamanujanSelberg.KO (conjOf v.1) _) :
    ∃ h ∈ FixedTimesCentreSubgroup g (m + 1), IntegralOffPlacesIndicator E (h * y) = 1 := by
  choose V hV using IntegralHilbert90.cover (k := k)
  have key (T : Finset (places k).V) (hT : ∀ v ∈ T, v ∉ E) :
      ∃ h ∈ FixedTimesCentreSubgroup g (m + 1), ∀ w, (V w ∉ T → cpt w h = 1) ∧ (V w ∈ T → cpt w (h * y) ∈ RamanujanSelberg.KO w _) := by
    induction T using Finset.induction with
    | empty => exact ⟨1, Subgroup.one_mem _, by simp⟩
    | insert v T hv ih =>
      rw [Finset.forall_mem_insert] at hT
      obtain ⟨a, a1, a2⟩ := ih hT.2
      obtain ⟨z, hz, ko⟩ := hy v hT.1
      obtain ⟨b, b1, b2, b3⟩ := IntegralHilbert90.step g hc v.1 y hz (by simpa only [Finset.forall_mem_insert, Finset.mem_singleton, forall_eq] using ko)
      refine ⟨a * b, Subgroup.mul_mem _ a1 b1, fun w => ?_⟩
      by_cases e : V w = v
      · subst e
        simpa [(a2 w).1 hv] using b3 w (hV w)
      · simpa [e, b2 w (mt (IntegralHilbert90.disjoint (hV w)) e)] using a2 w
  have f := Filter.eventually_cofinite.1 (IntegralHilbert90.eventually_component_mem_integralPoints y)
  obtain ⟨h, h1, h2⟩ := key (f.toFinset.image V \ E) fun _ i => (Finset.mem_sdiff.1 i).2
  refine ⟨h, h1, if_pos fun w hw => by_contra fun n => ?_⟩
  have o := mt (h2 w).2 n
  rw [MonoidHom.map_mul, (h2 w).1 o, one_mul] at n
  exact o (Finset.mem_sdiff.2 ⟨Finset.mem_image_of_mem _ (f.mem_toFinset.2 n), fun i => by simpa [hw _ i] using hV w⟩)

end ArtinSoluble.X.A12.Loc
