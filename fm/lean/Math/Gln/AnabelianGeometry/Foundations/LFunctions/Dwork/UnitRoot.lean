import Gln.AnabelianGeometry.Foundations.LFunctions.Dwork.FiniteExtension
import Gln.AnabelianGeometry.Foundations.LFunctions.Dwork.Approximation
import Gln.AnabelianGeometry.Foundations.LFunctions.Dwork.LangTheorem
noncomputable section
open Classical Polynomial Matrix
namespace PadicSections.G.FunctionFieldLanglands.DworkTheory
open DworkRamifiedWittVectors DworkFiniteExtension HE HR DegreeCharacterDensity
section
variable {p : ℕ} [hp : Fact p.Prime] {E : ℤ[X]} {Q R Ω : Type} [CommRing Q] [CommRing R] [CommRing Ω] {d : ℕ}
private abbrev mm (E : ℤ[X]) (f : Q →+* R) : Matrix (Fin d) (Fin d) (RamifiedWittVector₂ p E Q) →+* Matrix (Fin d) (Fin d) (RamifiedWittVector₂ p E R) := (mp E f).mapMatrix
private theorem mm_comp₂ (f : Q →+* R) (g : R →+* Ω) (X : Matrix (Fin d) (Fin d) (RamifiedWittVector₂ p E Q)) : mm E g (mm E f X) = mm E (g.comp f) X :=
  Matrix.ext fun _ _ => mp_mp ..
private theorem rep (g : Dg p E Q) (g' : Dg p E R) {I : Q →+* R} (hI : Function.Injective I) (σ : R →+* R) (hσ : ∀ a, σ a = a → ∃ b, I b = a)
    {G : Type} [Group G] (a : G →* (R →+* R)) (h1 : ∀ x, (a x).comp σ = σ.comp (a x)) (h2 : ∀ x, (a x).comp I = I)
    (U X : Matrix (Fin d) (Fin d) (RamifiedWittVector₂ p E R)) (hX : IsUnit X) (h3 : ∀ x, mm E (a x) U = U) (h : X = U * mm E σ X) :
    ∃ ρ : G →* Matrix (Fin d) (Fin d) (RamifiedWittVector₂ p E Q), ∀ x, X * mm E I (ρ x) = mm E (a x) X := by
  have : ∀ x, ∃ Y, X * mm E I Y = mm E (a x) X := fun x => by
    obtain ⟨Z, hZ⟩ := hX.dvd (a := mm E (a x) X)
    have e : mm E σ Z = Z := hX.mul_left_cancel (by
      have := congrArg (mm E (a x)) h
      rw [map_mul, h3, mm_comp₂, h1, ← mm_comp₂, hZ, map_mul, ← mul_assoc, ← h] at this
      exact this.symm)
    choose Y hY using fun i j => exists_preimage_of_fixed_ramifiedWitt g g' hI σ hσ (Z i j) (congrFun (congrFun e i) j)
    exact ⟨Matrix.of Y, by rw [hZ]; congr 1; exact Matrix.ext hY⟩
  choose ρ hρ using this
  have i : Function.Injective (mm (p := p) (d := d) E I) := Matrix.map_injective (inj g g' hI)
  refine ⟨⟨⟨ρ, i (hX.mul_left_cancel ?_)⟩, fun x y => i (hX.mul_left_cancel ?_)⟩, hρ⟩
  · rw [hρ, map_one, map_one, mul_one]; exact Matrix.ext fun _ _ => mp_id ..
  · dsimp only
    rw [hρ, map_mul, map_mul, ← mul_assoc, hρ, RingHom.mul_def, ← mm_comp₂, ← hρ y, map_mul, mm_comp₂, h2]
private theorem nrmN (σ : R →+* R) (U X Y : Matrix (Fin d) (Fin d) (RamifiedWittVector₂ p E R)) (hX : IsUnit X) (h : X = U * mm E σ X) (f : ℕ → R →+* Ω) (hf : ∀ i, (f i).comp σ = f (i + 1))
    (n : ℕ) (hY : mm E (f n) X * mm E (f 0) Y = mm E (f 0) X) : ((List.range n).map fun i => mm E (f i) U).prod.trace = (mm E (f 0) Y).trace := by
  have := prod_range_mul_telescope (fun i => mm E (f i) U) (fun _ => 1) (fun i => mm E (f i) X) (fun i => by rw [← hf, ← mm_comp₂, ← map_mul, ← h, mul_one]) n
  simp only [List.map_const', List.prod_replicate, one_pow, mul_one] at this
  exact trace_eq_of_mul_eq_mul_of_isLeftRegular_det _ _ _ (by convert this.trans hY.symm) (IsUnit.isRegular (by convert (isUnit_iff_isUnit_det _).1 (hX.map (mm E (f n))))).left
end
variable {ka K : Type} [Field ka] [Field K] [Algebra ka K] {C : CoordinateChart K} [hp : Fact C.p.Prime]
theorem mem_Fq_iff_fx [CharP (Cl K) C.p] {e : ℕ} {x : Cl K} : x ∈ FrobeniusFixedConstants₂ C e ↔ Fx C e x :=
  ⟨fun h => (Subring.closure_le (t := (iterateFrobenius (Cl K) C.p (C.f * e)).eqLocus (RingHom.id _))).2 (fun _ hz => hz) h, fun h => Subring.subset_closure h⟩
theorem finite_setOf_frobeniusFixed {e : ℕ} (h : 1 ≤ C.f * e) : {x | Fx C e x}.Finite := by
  simpa [Fx, sub_eq_zero] using Polynomial.finite_setOfPred_isRoot (FiniteField.X_pow_card_pow_sub_X_ne_zero (Cl K) (n := C.f * e) (by omega) hp.out.one_lt)
theorem finite_frobeniusFixedConstants [CharP (Cl K) C.p] {e : ℕ} (h : 1 ≤ C.f * e) : Finite (FrobeniusFixedConstants₂ C e) := ((finite_setOf_frobeniusFixed h).subset fun _ => mem_Fq_iff_fx.1).to_subtype
private def Rb (S : ValuationSubringSet K) : Subring (Cl K) := ⨅ s ∈ {s : ValuationSubring (Cl K) | below s ∉ S}, s.toSubring
private theorem mem_regularFunctions_iff_forall_valuationSubring {S : ValuationSubringSet K} {x : Cl K} : x ∈ Rb S ↔ ∀ s : ValuationSubring (Cl K), below s ∉ S → x ∈ s := by
  simp only [Rb, Subring.mem_iInf]; rfl
private def ac (S : ValuationSubringSet K) : GK K →* (Rb S →+* Rb S) where
  toFun g := (g : Cl K →+* Cl K).restrict _ _ fun x hx => mem_regularFunctions_iff_forall_valuationSubring.2 fun s hs => mem_regularFunctions_iff_forall_valuationSubring.1 hx (act g⁻¹ s) (by rwa [FrobeniusConjugation₂.below_act])
  map_one' := rfl
  map_mul' _ _ := rfl
private theorem spl (S : ValuationSubringSet K) (P : (Rb S)[X]) (h : P.Monic) : P.Splits :=
  Splits.of_splits_map_of_injective (Rb S).subtype_injective (IsAlgClosed.splits _) fun a ha => ⟨⟨a, mem_regularFunctions_iff_forall_valuationSubring.2 fun s hs =>
    mem_valuationSubring_of_monic_root₅ s _ (h.map (Rb S).subtype) (fun i => by rw [coeff_map]; exact mem_regularFunctions_iff_forall_valuationSubring.1 (P.coeff i).2 s hs) (isRoot_of_mem_roots ha)⟩, rfl⟩
theorem d4_holds : D4 := by
  intro ka K _ _ _ C hp S e h he E em d U ⟨hE, hem⟩
  have := charP_cl_of_ok h
  have hr := Nat.mul_pos (chr h).2.2 he
  have := finite_frobeniusFixedConstants hr
  have hi := PerfectRing.bijective_frobenius (R := Cl K) (p := C.p)
  have : PerfectRing (Rb S) C.p := PerfectRing.ofSurjective _ _ fun x => by
    obtain ⟨y, hy⟩ := hi.2 x
    exact ⟨⟨y, mem_regularFunctions_iff_forall_valuationSubring.2 fun s hs => mem_valuationSubring_of_pow_mem₃ hp.out.ne_zero ((show y ^ C.p = x from hy) ▸ mem_regularFunctions_iff_forall_valuationSubring.1 x.2 s hs)⟩, Subtype.ext hy⟩
  have gQ := dg _ d1_holds hE (FrobeniusFixedConstants₂ C e) PerfectRing.bijective_frobenius
  have gR := dg _ d1_holds hE (Rb S) PerfectRing.bijective_frobenius
  have gC := dg _ d1_holds hE (Cl K) hi
  have kq : ∀ x : FrobeniusFixedConstants₂ C e, x.1 ∈ kSet (K := K) C.p := fun x => ⟨_, hr, mem_Fq_iff_fx.1 x.2⟩
  let I : FrobeniusFixedConstants₂ C e →+* Rb S := Subring.inclusion fun x hx => mem_regularFunctions_iff_forall_valuationSubring.2 fun s _ => (s.valuation_le_one_iff _).1 (TestFunctionExceptionalSet.k_le s (kq ⟨x, hx⟩))
  let J : RegularFixedFunctions C S e →+* Rb S := Subring.inclusion inf_le_left
  have hI : Function.Injective I := Subring.inclusion_injective _
  have hU := U.isUnit.map (mm E J)
  obtain ⟨X, hX, eX⟩ := lang lang_holds hE (spl S) hr _ hU
  obtain ⟨ρ, hρ⟩ := rep gQ gR hI (iterateFrobenius _ C.p (C.f * e)) (fun a ha => ⟨⟨a, mem_Fq_iff_fx.2 (congrArg Subtype.val ha)⟩, rfl⟩) ((ac S).comp (ConstantExtensionFixingSubgroup C e).subtype)
    (fun x => RingHom.ext fun y => map_pow (ac S x.1) y _) (fun x => RingHom.ext fun y => Subtype.ext (mem_gc.1 x.2 _ (mem_Fq_iff_fx.1 y.2))) _ X hX
    (fun x => by rw [mm_comp₂]; congr 2; exact RingHom.ext fun y => Subtype.ext ((mem_regularFixedFunctions_iff.1 y.2).2 _ x.2)) eX
  have rs : ∀ s, s ≠ ⊤ → below s ∉ S → ∃ f : Rb S →+* Cl K, f.comp I = (FrobeniusFixedConstants₂ C e).subtype ∧ (∀ x y : Rb S, s.valuation (x - y : Cl K) < 1 → f x = f y) ∧
      ∀ z, ValuationLiesOverPoint C s z → ∀ b f', Val C S e z b f' → f' = ((iterateFrobenius _ C.p (C.f * b)).comp f).comp J := fun s h1 h2 => by
    obtain ⟨r, r1, r2⟩ := exists_residue_ringHom_mem_constants h s h1
    exact ⟨r.comp ((Rb S).subtype.codRestrict s fun x => mem_regularFunctions_iff_forall_valuationSubring.1 x.2 s h2), RingHom.ext fun x => r2 _ _ (kq x) (by show s.valuation (x.1 - x.1) < 1; simp),
      fun x y hxy => dworkApproximation_fr r1 r2 _ _ hxy, fun z hz b f' hf => RingHom.ext fun x => dworkApproximation_val h he hz h2 r2 hf x⟩
  let R : Sys C C.p S := ⟨e, d, he, (em.mapMatrix.toMonoidHom.comp ρ).toHomUnits, fun i j => ?_, (fld gQ em hem).imp fun L a => ⟨a.1, fun _ _ _ => a.2 _⟩, fun s h1 h2 g hg => ?_⟩
  · refine ⟨R, rfl, fun n hn hen z hz => ?_⟩
    obtain ⟨s, g, hs, hg⟩ := ex_fr h hn hz
    let g' : ConstantExtensionFixingSubgroup C e := ⟨g, (fr_mem h he hg).2 (mul_dvd_mul_left _ hen)⟩
    have hS := off h hz hs
    obtain ⟨f, f1, f2, f3⟩ := rs s hs.1 hS
    refine ⟨(ρ g'⁻¹).trace, fun c F I' hF hI' => ?_, ?_⟩
    · have a : ∀ i, U.val.map (F i) = mm E ((iterateFrobenius _ C.p (C.f * (e * i))).comp f) (mm E J U.val) := fun i => by
        obtain ⟨f', b1, b2⟩ := hF i
        rw [mm_comp₂, ← f3 z hs _ _ b1, ext' E (b2.1.trans (ramifiedWittMap_root E f').symm) fun w => (b2.2 w).trans (mp_of ..).symm]; rfl
      have f0 : (iterateFrobenius _ C.p (C.f * (e * 0))).comp f = f := by ext; simp
      have := nrmN _ _ X (mm E I (ρ g'⁻¹)) hX eX (fun i => (iterateFrobenius _ C.p (C.f * (e * i))).comp f) (fun i => RingHom.ext fun x => by
        simp only [RingHom.comp_apply, iterateFrobenius_def, map_pow, ← pow_mul, ← pow_add]; congr 2; ring) (n / e) (by
        have : (iterateFrobenius _ C.p (C.f * n)).comp f = f.comp (ac S g) := RingHom.ext fun x =>
          ((f2 _ (x ^ C.p ^ (C.f * n)) (hg.2.2 x (mem_regularFunctions_iff_forall_valuationSubring.1 x.2 s hS))).trans (map_pow ..)).symm
        rw [f0, Nat.mul_div_cancel' hen, this, ← mm_comp₂, ← map_mul, ← show _ = mm E (ac S g) X from hρ g', mul_assoc, ← map_mul, ← map_mul, mul_inv_cancel, map_one, map_one, mul_one])
      rw [f0, mm_comp₂, f1] at this
      simp only [a]
      rw [ext' E (hI'.1.trans (ramifiedWittMap_root E _).symm) fun w => (hI'.2 w).trans (mp_of ..).symm, AddMonoidHom.map_trace]
      refine ⟨0, by rw [mul_zero, sub_eq_zero]; convert this; rfl⟩
    · rw [Sys.tr, ev_eq h R hz hs g' hg, ← Matrix.trace_eq_sum_roots_charpoly, AddMonoidHom.map_trace]; rfl
  · refine continuous_iff_continuousAt.2 fun g => Metric.tendsto_nhds.2 fun ε hε => ?_
    obtain ⟨N, hN⟩ := small gQ em hem hε
    choose T hT using fun k => agree (R := Rb S) gR N (X k j)
    have : ∀ᶠ x : ConstantExtensionFixingSubgroup C e in nhds g, ∀ k, ∀ a ∈ T k, x.1 a = g.1 a := by
      refine Filter.eventually_all.2 fun k => (Filter.eventually_all_finset _).2 fun a _ => ?_
      have := ((stabilizer_isOpen_of_isIntegral (K := K) a.1).preimage (f := fun x : ConstantExtensionFixingSubgroup C e => g.1⁻¹ * x.1) (by fun_prop)).mem_nhds (x := g) (by simp)
      exact Filter.mem_of_superset this fun x hx => (AlgEquiv.symm_apply_eq _).1 hx
    refine this.mono fun x hx => ?_
    rw [dist_eq_norm]
    refine (congrArg norm (map_sub em (ρ x i j) (ρ g i j))).symm.trans_lt (hN _ (desc gQ gR hI _ _ ?_))
    obtain ⟨Y, hY⟩ := hX.exists_left_inv
    have : mm E I (ρ x - ρ g) = Y * (mm E (ac S x) X - mm E (ac S g) X) := by
      rw [← show _ = mm E (ac S x) X from hρ x, ← show _ = mm E (ac S g) X from hρ g, ← mul_sub, ← mul_assoc, hY, one_mul, map_sub]
    rw [show mp E I (ρ x i j - ρ g i j) = _ from congrFun (congrFun this i) j, Matrix.mul_apply]
    exact Finset.dvd_sum fun k _ => (hT k _ _ fun a ha => Subtype.ext (hx k a ha)).mul_left _
  · obtain ⟨f, f1, f2, -⟩ := rs s h1 h2
    have := congrArg (mm E f) (hρ g)
    rw [map_mul, mm_comp₂, mm_comp₂, f1, show f.comp _ = f from RingHom.ext fun x => f2 _ x (hg.2 x (mem_regularFunctions_iff_forall_valuationSubring.1 x.2 s h2)), (hX.map _).mul_eq_left] at this
    have : ρ g = 1 := Matrix.map_injective (inj gQ gC (FrobeniusFixedConstants₂ C e).subtype_injective) (this.trans (map_one (mm E _)).symm)
    exact Units.ext ((congrArg em.mapMatrix this).trans (map_one _))
end PadicSections.G.FunctionFieldLanglands.DworkTheory
