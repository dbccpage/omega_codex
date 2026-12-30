import Gln.Functoriality.SmallRank.PadicHodgeTheory.PerfectRings.Stalks
import Gln.Functoriality.SmallRank.HomologicalAlgebra.FunctorCohomology.SemisimplicialFunctors
section

open Ideal Polynomial PadicHodge CategoryTheory AlgebraicGeometry Limits

namespace PerfectRingCohomology.U
noncomputable section
variable {R : Type} [CommRing R]
theorem et_loc (a : IsAbsolutelyIntegrallyClosed₂ R) (u : IdempotentUltrafilter R) (S : Type) [CommRing S] [Algebra R S]
    [Algebra.Etale R S] (Q : Ideal S) [Q.IsPrime]
    (hQ : ∀ x, algebraMap R S x ∉ Q → IsUnit (u.π x)) :
    ∃ e ∈ u.U, ∀ (B : Type) [CommRing B] (g : R →+* B), IsUnit (g e) →
      ∃ φ : S →+* B, φ.comp (algebraMap R S) = g := by
  obtain ⟨f, hf, ⟨⟨P⟩⟩⟩ := Algebra.IsEtaleAt.exists_isStandardEtale (R := R) Q
  let ψ : Localization.Away f →ₐ[R] Q.ResidueField := IsLocalization.Away.liftAlgHom (R := S)
    (f := IsScalarTower.toAlgHom R S Q.ResidueField) f
    (IsUnit.mk0 _ (mt Ideal.algebraMap_residueField_eq_zero.1 hf))
  obtain ⟨h1, h2⟩ := P.hasMap.map ψ
  obtain ⟨z, hz⟩ := AbsolutelyIntegrallyClosed.splits a _ P.f P.monic_f rfl
  rw [hz] at h1
  simp only [map_prod, map_sub, aeval_X, aeval_C, Finset.prod_eq_zero_iff] at h1
  obtain ⟨i, -, hi⟩ := h1
  rw [sub_eq_zero.1 hi, aeval_algebraMap_apply, IsScalarTower.algebraMap_apply R S] at h2
  have h3 := hQ _ (mt Ideal.algebraMap_residueField_eq_zero.2 h2.ne_zero)
  obtain ⟨e, he, b⟩ := u.dvd (y := 1) h3.dvd
  refine ⟨e, he, fun B _ g hg => ?_⟩
  let := g.toAlgebra
  have m : P.HasMap (algebraMap R B (z i)) := by
    constructor
    · rw [aeval_algebraMap_apply, hz, map_prod, Finset.prod_eq_zero (Finset.mem_univ i) (by simp),
        map_zero]
    · rw [aeval_algebraMap_apply]
      exact isUnit_of_dvd_unit (map_dvd g (mul_one e ▸ b)) hg
  exact ⟨(((P.lift _ m).comp P.equivRing.toAlgHom).comp
    (IsScalarTower.toAlgHom R S _)).toRingHom, AlgHom.comp_algebraMap _⟩
def IdempotentUltrafilter.pt (u : IdempotentUltrafilter R) (h : IsExchangeRing R) : PrimeSpectrum R :=
  have := u.loc h
  PrimeSpectrum.comap u.π (IsLocalRing.closedPoint _)
theorem IdempotentUltrafilter.pt_unit (u : IdempotentUltrafilter R) (h : IsExchangeRing R) {x : R} (hx : x ∉ (u.pt h).asIdeal) :
    IsUnit (u.π x) := not_not.1 hx
theorem glue_spec {ι : Type} [Fintype ι] {e : ι → R} (o : CompleteOrthogonalIdempotents e)
    {U : Scheme.{0}} (y : ∀ j, Spec (.of (Localization.Away (e j))) ⟶ U) :
    ∃ Y : Spec (.of R) ⟶ U, (∀ j, Spec.map (CommRingCat.ofHom (algebraMap R _)) ≫ Y = y j) ∧
      ∀ (V : Scheme.{0}) (a b : Spec (.of R) ⟶ V), (∀ j, Spec.map (CommRingCat.ofHom
        (algebraMap R (Localization.Away (e j)))) ≫ a = Spec.map (CommRingCat.ofHom
        (algebraMap R (Localization.Away (e j)))) ≫ b) → a = b := by
  let 𝒰 := (Scheme.affineOpenCoverOfSpanRangeEqTop (R := .of R) e (by
    rw [eq_top_iff_one, ← o.complete]
    exact Ideal.sum_mem _ fun i _ => subset_span ⟨i, rfl⟩)).openCover
  refine ⟨𝒰.glueMorphisms y fun i j => ?_, fun j => 𝒰.ι_glueMorphisms _ _ j,
    fun V a b h => 𝒰.hom_ext _ _ h⟩
  by_cases ne : i = j
  · subst ne
    rw [fst_eq_snd_of_mono_eq]
  · have : IsEmpty ↑(pullback (𝒰.f i) (𝒰.f j)) := by
      refine Scheme.isEmpty_pullback _ _ (Set.disjoint_left.2 ?_)
      rintro _ ⟨q, rfl⟩ ⟨q', hq⟩
      have k : ∀ k (q : PrimeSpectrum (Localization.Away (e k))),
          e k ∉ (PrimeSpectrum.comap (algebraMap R _) q).asIdeal := fun k q hq =>
        q.2.ne_top (eq_top_of_isUnit_mem _ hq (IsLocalization.Away.algebraMap_isUnit _))
      have e' : PrimeSpectrum.comap (algebraMap R (Localization.Away (e j))) q' =
        PrimeSpectrum.comap (algebraMap R (Localization.Away (e i))) q := hq
      exact ((PrimeSpectrum.comap (algebraMap R (Localization.Away (e i))) q).2.mem_or_mem_of_mul_eq_zero (o.ortho ne)).elim
        (k i q) (e' ▸ k j q')
    exact isInitialOfIsEmpty.hom_ext _ _
theorem fam (h : IsExchangeRing R) (a : IsAbsolutelyIntegrallyClosed₂ R) (ι : Type) (U : ι → Scheme.{0})
    (u : ∀ i, U i ⟶ Spec (.of R)) (hu : ∀ i, Etale (u i)) (s : ∀ q, ∃ i y, u i y = q) :
    ∃ (n : ℕ) (e : Fin n → R) (k : Fin n → ι), CompleteOrthogonalIdempotents e ∧
      ∀ j (S : CommRingCat.{0}) (g : .of R ⟶ S), IsUnit (g (e j)) →
        ∃ y : Spec S ⟶ U (k j), y ≫ u (k j) = Spec.map g := by
  refine orth (fun i e => ∀ (S : CommRingCat.{0}) (g : .of R ⟶ S), IsUnit (g e) →
    ∃ y : Spec S ⟶ U i, y ≫ u i = Spec.map g) (fun i e e' _ b S g hg => b S g
      (isUnit_of_mul_isUnit_right (map_mul g.hom e' e ▸ hg))) fun q => ?_
  obtain ⟨i, y, hy⟩ := s ((IdempotentUltrafilter.pr q).pt h)
  obtain ⟨S, f, _, Q, rfl⟩ := (U i).exists_Spec_apply_eq y
  obtain ⟨φ, hφ⟩ := Spec.map_surjective (f ≫ u i)
  have et : φ.hom.Etale := (HasRingHomProperty.Spec_iff (P := @Etale)).1 (hφ ▸ inferInstance)
  let : Algebra R S := φ.hom.toAlgebra
  have : Algebra.Etale R S := et.toAlgebra
  have hq : PrimeSpectrum.comap φ.hom Q = (IdempotentUltrafilter.pr q).pt h := by
    rw [← hy, ← Scheme.Hom.comp_apply, ← hφ]; rfl
  have := Q.2
  obtain ⟨e, he, b⟩ := et_loc a (.pr q) S Q.asIdeal fun x hx => (IdempotentUltrafilter.pr q).pt_unit h (hq ▸ hx)
  refine ⟨e, he, i, fun B g hg => ?_⟩
  obtain ⟨ψ, hψ⟩ := b B g.hom hg
  refine ⟨Spec.map (CommRingCat.ofHom ψ) ≫ f, ?_⟩
  rw [Category.assoc, ← hφ, ← Spec.map_comp]
  exact congrArg Spec.map (CommRingCat.hom_ext hψ)
end
end PerfectRingCohomology.U
namespace PerfectRingCohomology
open U
theorem split {R : Type} [CommRing R] (h : IsExchangeRing R) (a : IsAbsolutelyIntegrallyClosed₂ R) : T.Split R where
  unit ι _ f hf := by
    obtain ⟨e, o, b⟩ := orth' (fun i => span {f i}) fun q => by
      obtain ⟨i, hi⟩ : ∃ i, f i ∉ ((IdempotentUltrafilter.pr q).pt h).asIdeal := by
        by_contra! c
        exact ((IdempotentUltrafilter.pr q).pt h).2.ne_top (top_le_iff.1 (hf ▸ span_le.2 (Set.range_subset_iff.2 c)))
      obtain ⟨e, he, b⟩ := (IdempotentUltrafilter.pr q).dvd (y := 1) ((IdempotentUltrafilter.pr q).pt_unit h hi).dvd
      exact ⟨e, he, i, mem_span_singleton.2 (mul_one e ▸ b)⟩
    exact ⟨e, o, fun i => mem_span_singleton.1 (b i)⟩
  sec S _ _ _ s := by
    obtain ⟨n, e, -, o, b⟩ := orth (fun (_ : Unit) e => ∀ (B : Type) [CommRing B] (g : R →+* B),
      IsUnit (g e) → ∃ φ : S →+* B, φ.comp (algebraMap R S) = g) (fun i e e' _ b S _ g hg => b S g
      (isUnit_of_mul_isUnit_right (map_mul g e' e ▸ hg))) fun q => by
        obtain ⟨Q, hq⟩ := s ((IdempotentUltrafilter.pr q).pt h)
        obtain ⟨e, he, b⟩ := et_loc a (.pr q) S Q.asIdeal fun x hx =>
          (IdempotentUltrafilter.pr q).pt_unit h (hq ▸ hx)
        exact ⟨e, he, (), b⟩
    choose φ hφ using fun j => b j _ (Ideal.Quotient.mk (span {1 - e j})) (by
      rw [show Ideal.Quotient.mk (span {1 - e j}) (e j) = 1 from
        (Ideal.Quotient.eq.2 (mem_span_singleton_self _)).symm]; exact isUnit_one)
    let E := RingEquiv.ofBijective _ o.bijective_pi
    exact ⟨⟨E.symm.toRingHom.comp (RingHom.pi φ), fun x => E.symm_apply_eq.2
      (funext fun j => RingHom.congr_fun (hφ j) x)⟩⟩
  fam := fam h a
  sec' U u _ s := by
    obtain ⟨n, e, -, o, b⟩ := fam h a Unit (fun _ => U) (fun _ => u) (fun _ => ‹_›)
      fun q => ⟨(), s q⟩
    choose y hy using fun j => b j (.of (Localization.Away (e j)))
      (CommRingCat.ofHom (algebraMap R _)) (IsLocalization.Away.algebraMap_isUnit (e j))
    obtain ⟨Y, h1, h2⟩ := glue_spec o y
    exact ⟨Y, h2 _ _ _ fun j => by rw [← Category.assoc, h1, hy, Category.comp_id]⟩
theorem genAll : T.GenAll := fun _ _ _ => gen
theorem splitAll : T.SplitAll := fun _ _ => split
end PerfectRingCohomology
end
section

namespace PerfectRingCohomology
variable {p : ℕ} [Fact p.Prime] (c : PerfectTestObject p)
theorem PerfectTestObject.genA : T.Gen (p : c.A) := gen c.tz
theorem PerfectTestObject.genT : T.Gen c.t := gen c.tp.tz
theorem PerfectTestObject.splitA : T.Split c.A := PerfectRingCohomology.split c.genA.exch c.tz.aic
theorem PerfectTestObject.splitT : T.Split c.T := PerfectRingCohomology.split c.genT.exch c.tp.aic
theorem PerfectTestObject.splitP (S : Type) [CommRing S] [Algebra c.A S] [IsLocalization.Away (p : c.A) S] :
    T.Split S := PerfectRingCohomology.split (c.genA.loc S).1 (c.genA.loc S).2.1
theorem PerfectTestObject.existsUnique_idempotent_of_localizationAway (S : Type) [CommRing S] [Algebra c.A S] [IsLocalization.Away (p : c.A) S]
    (e : S) (he : IsIdempotentElem e) :
    ∃! ε : c.T, IsIdempotentElem ε ∧ algebraMap c.A S (c.sh ε) = e := by
  obtain ⟨a, ⟨h1, rfl⟩, -⟩ := (c.genA.loc S).2.2.2 e he
  obtain ⟨ε, ⟨h2, rfl⟩, -⟩ := c.idem a h1
  exact ⟨ε, ⟨h2, rfl⟩, fun y hy => c.sh_idem_inj hy.1 h2 (U.inj_loc S c.tz.td hy.2)⟩
theorem PerfectTestObject.ex_unit (u : c.Aˣ) : ∃ τ : c.Tˣ, c.sh τ = u := by
  obtain ⟨τ, h⟩ := (basic c).sh_surj u
  obtain ⟨τ, rfl⟩ := ((basic c).sh_unit τ).1 (h ▸ u.isUnit)
  exact ⟨τ, h⟩
end PerfectRingCohomology
end
section

open CategoryTheory Function Matrix PadicHodge
namespace PerfectRingCohomology.K
noncomputable section
section
variable {A : Type} [CommRing A] {d : ℕ}
def vol (a : Fin (d + 1) → Fin d → A) : A := det (of fun j i : Fin d => a j.succ i - a 0 i)
theorem vol_eq (a : Fin (d + 1) → Fin d → A) :
    vol a = det (of fun j => (Fin.cons 1 (a j) : Fin (d + 1) → A)) := by
  have := det_eq_of_forall_row_eq_smul_add_const (A := of fun j => (Fin.cons 1 (a j) : Fin (d + 1) → A))
    (B := of fun j => (Fin.cons (Fin.cons 1 (a 0))
      (fun j => Fin.cons 0 (a j.succ - a 0)) : Fin (d + 1) → Fin (d + 1) → A) j)
    (Fin.cons 0 fun _ => 1) 0 rfl (fun j i => by
      refine Fin.cases ?_ (fun j => ?_) j <;> refine Fin.cases ?_ (fun i => ?_) i <;> simp)
  rw [this, det_succ_column_zero, Fin.sum_univ_succ]
  simp only [of_apply, Fin.cons_zero, Fin.cons_succ, mul_zero, zero_mul, Finset.sum_const_zero,
    add_zero, Fin.val_zero, pow_zero, one_mul, Fin.succAbove_zero]
  rfl
theorem vol_col (a : Fin (d + 2) → Fin (d + 1) → A) (i : Fin (d + 1)) : vol a =
    ∑ k : Fin (d + 2), (-1) ^ ((k : ℕ) + i + 1) * a k i * vol fun j m => a (k.succAbove j) (i.succAbove m) := by
  rw [vol_eq, det_succ_column _ i.succ]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [vol_eq]
  congr 2
  ext j m
  refine Fin.cases ?_ (fun m => ?_) m <;> simp
theorem vol_cyc (a : Fin (d + 2) → Fin d → A) :
    ∑ k : Fin (d + 2), (-1 : ℤ) ^ (k : ℕ) • vol (fun j => a (k.succAbove j)) = 0 := by
  have h := vol_col (fun j => (Fin.cons 1 (a j) : Fin (d + 1) → A)) 0
  have h0 : vol (fun j => (Fin.cons 1 (a j) : Fin (d + 1) → A)) = 0 :=
    det_eq_zero_of_column_eq_zero 0 fun j => by simp
  rw [← neg_eq_zero, ← h0, h, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp [pow_succ]
theorem vol_cob (a : Fin (d + 2) → Fin (d + 1) → A) (i : Fin (d + 1)) : vol a =
    ∑ k : Fin (d + 2), (-1 : ℤ) ^ (k : ℕ) • ((-1) ^ (i : ℕ) * (∑ j, a (k.succAbove j) i) *
      vol fun j m => a (k.succAbove j) (i.succAbove m)) := by
  have h := vol_cyc fun j m => a j (i.succAbove m)
  have e (k : Fin (d + 2)) : ∑ j, a (k.succAbove j) i = ∑ j, a j i - a k i := by
    rw [Fin.sum_univ_succAbove (fun j => a j i) k]; ring
  rw [vol_col a i, ← add_zero (∑ _, _), ← mul_zero ((-1) ^ (i : ℕ) * ∑ j, a j i), ← h,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [e, zsmul_eq_mul]; push_cast; ring
theorem vol_eq_add_vol_update (a b : Fin (d + 1) → Fin d → A) (i : Fin d) (h : ∀ j m, m ≠ i → a j m = b j m) :
    vol a = vol b + vol fun j => update (b j) i (a j i - b j i) := by
  have := det_updateCol_add (of fun j m : Fin d => b j.succ m - b 0 m) i (fun j => b j.succ i - b 0 i)
    fun j => a j.succ i - b j.succ i - (a 0 i - b 0 i)
  unfold vol
  convert this using 3
  · ext j m
    by_cases e : m = i
    · subst e; simp; ring
    · simp [e, h _ _ e]
  · ext j m
    by_cases e : m = i
    · subst e; simp
    · simp [e]
  · ext j m
    by_cases e : m = i
    · subst e; simp
    · simp [e]
theorem vol_map {B : Type} [CommRing B] (g : A →+* B) (a : Fin (d + 1) → Fin d → A) :
    g (vol a) = vol fun j i => g (a j i) := by
  unfold vol
  rw [RingHom.map_det]; congr 1; ext; simp
end
variable {p : ℕ} [Fact p.Prime] (c : PerfectTestObject p)
abbrev xc : WittVector p c.T := p - c.tm c.t
theorem theta_eq_zero_of_xc_mul_eq_zero {x : WittVector p c.T} (h : xc c * x = 0) : c.θ x = 0 := by
  refine c.haus _ fun n => ?_
  have : (p : WittVector p c.T) ^ n ∣ x := by
    induction n generalizing x with
    | zero => simp
    | succ n ih =>
      have h0 := congrArg c.c0 h
      rw [map_mul, map_sub, map_natCast, c.p_zero, c.constantCoeff_teichmuller₃, map_zero, zero_sub, neg_mul,
        neg_eq_zero] at h0
      obtain ⟨y, rfl⟩ := (c.W_dvd x).2 (c.tp.td.1 _ h0)
      rw [pow_succ']
      exact mul_dvd_mul_left _ (ih (c.wittVector_eq_zero_of_p_mul_eq_zero₂ _ (by rw [← h]; ring)))
  simpa using map_dvd c.θ this
open Classical in
def dv (x : WittVector p c.T) : c.A := if h : xc c ∣ x then c.θ h.choose else 0
theorem divKernelGenerator_generator_mul (y : WittVector p c.T) : dv c (xc c * y) = c.θ y := by
  have h : xc c ∣ xc c * y := dvd_mul_right _ _
  rw [dv, dif_pos h, ← sub_eq_zero, ← map_sub]
  exact theta_eq_zero_of_xc_mul_eq_zero c (by rw [mul_sub, ← h.choose_spec, sub_self])
variable {c}
theorem divKernelGenerator_linearCombination {x y : WittVector p c.T} (hx : c.θ x = 0) (hy : c.θ y = 0) (a b : WittVector p c.T) :
    dv c (a * x + b * y) = c.θ a * dv c x + c.θ b * dv c y := by
  obtain ⟨x, rfl⟩ := c.θ_zero.1 hx
  obtain ⟨y, rfl⟩ := c.θ_zero.1 hy
  rw [mul_left_comm a, mul_left_comm b, ← mul_add, divKernelGenerator_generator_mul, divKernelGenerator_generator_mul, divKernelGenerator_generator_mul, map_add, map_mul, map_mul]
theorem divKernelGenerator_add {x y : WittVector p c.T} (hx : c.θ x = 0) (hy : c.θ y = 0) :
    dv c (x + y) = dv c x + dv c y := by simpa using divKernelGenerator_linearCombination hx hy 1 1
theorem divKernelGenerator_sub {x y : WittVector p c.T} (hx : c.θ x = 0) (hy : c.θ y = 0) :
    dv c (x - y) = dv c x - dv c y := by simpa [sub_eq_add_neg] using divKernelGenerator_linearCombination hx hy 1 (-1)
theorem divKernelGenerator_mul {x : WittVector p c.T} (hx : c.θ x = 0) (a : WittVector p c.T) :
    dv c (a * x) = c.θ a * dv c x := by simpa using divKernelGenerator_linearCombination hx hx a 0
theorem divKernelGenerator_zero : dv c 0 = 0 := by simpa using divKernelGenerator_generator_mul c 0
theorem dv_sub_eq_dv_sub_sub_dv_sub {x y z : WittVector p c.T} (hx : c.θ x = c.θ z) (hy : c.θ y = c.θ z) :
    dv c (x - y) = dv c (x - z) - dv c (y - z) := by
  rw [← divKernelGenerator_sub (by rw [map_sub, hx, sub_self]) (by rw [map_sub, hy, sub_self])]; congr 1; ring
abbrev WittVectorRingHom {c' : PerfectTestObject p} (a : c ⟶ c') : WittVector p c.T →+* WittVector p c'.T := WittVector.map a.f.f
theorem theta_wittVectorMap {c' : PerfectTestObject p} (a : c ⟶ c') (x) : c'.θ (WittVectorRingHom a x) = a.g (c.θ x) :=
  (RingHom.congr_fun a.hθ x).symm
theorem divKernelGenerator_wittVectorMap {c' : PerfectTestObject p} (a : c ⟶ c') {x : WittVector p c.T} (hx : c.θ x = 0) :
    dv c' (WittVectorRingHom a x) = a.g (dv c x) := by
  obtain ⟨x, rfl⟩ := c.θ_zero.1 hx
  rw [divKernelGenerator_generator_mul, ← theta_wittVectorMap, ← divKernelGenerator_generator_mul, map_mul, map_sub, map_natCast, WittVector.map_teichmuller,
    Pf.Hom.map_t]
theorem divKernelGenerator_pow_sub_one {x : WittVector p c.T} (hx : c.θ x = 1) (m : ℕ) :
    dv c (x ^ m - 1) = m * dv c (x - 1) := by
  induction m with
  | zero => simp [divKernelGenerator_zero]
  | succ m ih =>
    have := divKernelGenerator_linearCombination (x := x ^ m - 1) (y := x - 1) (by simp [hx]) (by simp [hx]) x 1
    rw [show x ^ (m + 1) - 1 = x * (x ^ m - 1) + 1 * (x - 1) by ring, this, ih, hx, map_one]
    push_cast; ring
end
end PerfectRingCohomology.K
end
section

open CategoryTheory Function PadicHodge
namespace PerfectRingCohomology.K
noncomputable section
variable {p : ℕ} [Fact p.Prime] {d : ℕ}
def dividedDeterminant (c : PerfectTestObject p) (l : Fin (d + 1) → Fin d → WittVector p c.T) : c.A :=
  vol fun j i => dv c (l j i - l 0 i)
theorem vol_shift {A : Type} [CommRing A] (a : Fin (d + 1) → Fin d → A) (b : Fin d → A) :
    vol (fun j i => a j i - b i) = vol a := by
  unfold vol; congr 1; ext; simp
theorem dividedDeterminant_eq {c : PerfectTestObject p} (l : Fin (d + 1) → Fin d → WittVector p c.T) (b : Fin d → WittVector p c.T)
    (h : ∀ j i, c.θ (l j i) = c.θ (b i)) : dividedDeterminant c l = vol fun j i => dv c (l j i - b i) := by
  rw [← vol_shift _ fun i => dv c (l 0 i - b i), dividedDeterminant]
  congr 1; ext j i; exact dv_sub_eq_dv_sub_sub_dv_sub (h _ _) (h _ _)
theorem dividedDeterminant_map {c c' : PerfectTestObject p} (a : c ⟶ c') (l : Fin (d + 1) → Fin d → WittVector p c.T)
    (h : ∀ j i, c.θ (l j i) = c.θ (l 0 i)) : dividedDeterminant c' (fun j i => WittVectorRingHom a (l j i)) = a.g (dividedDeterminant c l) := by
  rw [dividedDeterminant, dividedDeterminant, vol_map]
  congr 1; ext j i
  rw [← map_sub, divKernelGenerator_wittVectorMap _ (by rw [map_sub, h, sub_self])]
variable {C : Type 1} [Category.{0} C] {C' : Type 1} [Category.{0} C']
variable {S : Type} [CommRing S] {S' : Type} [CommRing S']
variable (p C S) in
structure CoefficientsReceivingRing where
  π : C ⥤ PerfectTestObject p
  F : C ⥤ ModuleCat.{0} S
  q : ∀ c, (π.obj c).A →+ F.obj c
  nat : ∀ ⦃c c'⦄ (g : c ⟶ c') a, q c' ((π.map g).g a) = F.map g (q c a)
variable (π : C ⥤ PerfectTestObject p)
def IsNaturalFunction {k : C ⥤ Type} (w : ∀ c, k.obj c → (π.obj c).A) : Prop :=
  ∀ ⦃c c'⦄ (g : c ⟶ c') z, w c' (k.map g z) = (π.map g).g (w c z)
structure IsNaturalLift {h₀ h : C ⥤ Type} (u : h₀ ⟶ h) (Y : ∀ c, h.obj c → Fin d → (π.obj c).A)
    (l : ∀ c, h₀.obj c → Fin d → WittVector p (π.obj c).T) : Prop where
  nat : ∀ ⦃c c'⦄ (g : c ⟶ c') z i, l c' (h₀.map g z) i = WittVectorRingHom (π.map g) (l c z i)
  θ : ∀ c z i, (π.obj c).θ (l c z i) = Y c (u.app c z) i
variable {π} (K : CoefficientsReceivingRing p C S) {h₀ h : C ⥤ Type} (u : h₀ ⟶ h)
def dividedDeterminantCocycle (w : ∀ c, h.obj c → (K.π.obj c).A) (l : ∀ c, h₀.obj c → Fin d → WittVector p (K.π.obj c).T)
    (c : C) (z : (cechNerveTuples u d).obj c) : K.F.obj c :=
  K.q c (w c (u.app c (z.1 0)) * dividedDeterminant _ fun j => l c (z.1 j))
def IsBoundaryWedgeClass (w : ∀ c, h.obj c → (K.π.obj c).A) (Y : ∀ c, h.obj c → Fin d → (K.π.obj c).A)
    (x : FunctorExtGroup (FreeAbelianFunctor.obj h) K.F d) : Prop :=
  ∃ (h₀ : C ⥤ Type) (u : h₀ ⟶ h) (hu : ∀ c, Surjective (u.app c)) (l : _),
    IsNaturalLift K.π u Y l ∧ Cl u hu K.F d (dividedDeterminantCocycle K u w l) x
variable {K u} {hu : ∀ c, Surjective (u.app c)} {w w' : ∀ c, h.obj c → (K.π.obj c).A}
  {Y : ∀ c, h.obj c → Fin d → (K.π.obj c).A} {l l' : ∀ c, h₀.obj c → Fin d → WittVector p (K.π.obj c).T}
  {x x' : FunctorExtGroup (FreeAbelianFunctor.obj h) K.F d}
theorem IsNaturalLift.eq (L : IsNaturalLift K.π u Y l) (L' : IsNaturalLift K.π u Y l') {a c} (z : (cechNerveTuples u a).obj c) (j k i) :
    (K.π.obj c).θ (l c (z.1 j) i) = (K.π.obj c).θ (l' c (z.1 k) i) := by
  rw [L.θ, L'.θ, z.2 j k]
theorem IsNaturalFunction.nu (n : IsNaturalFunction K.π w) {a c c'} (g : c ⟶ c') (z : (cechNerveTuples u a).obj c) :
    w c' (u.app c' (((cechNerveTuples u a).map g z).1 0)) = (K.π.map g).g (w c (u.app c (z.1 0))) :=
  (congrArg _ (NatTrans.naturality_apply u g _)).trans (n g _)
theorem IsNaturalLift.dividedDeterminant_naturality (L : IsNaturalLift K.π u Y l) {c c'} (g : c ⟶ c') (z : (cechNerveTuples u d).obj c) :
    dividedDeterminant _ (fun j => l c' (((cechNerveTuples u d).map g z).1 j)) = (K.π.map g).g (dividedDeterminant _ fun j => l c (z.1 j)) := by
  rw [← dividedDeterminant_map _ (fun j => l c (z.1 j)) fun j i => L.eq L z _ _ _]
  congr 1; ext j i : 2; exact L.nat g _ _
variable (hu) in
theorem IsNaturalLift.ex (L : IsNaturalLift K.π u Y l) (n : IsNaturalFunction K.π w) : ∃ x, Cl u hu K.F d (dividedDeterminantCocycle K u w l) x := by
  refine Cl.ex hu (fun c c' g z => ?_) fun c z => ?_
  · rw [dividedDeterminantCocycle, dividedDeterminantCocycle, ← K.nat, n.nu, L.dividedDeterminant_naturality, ← map_mul]
  · have := congrArg (fun t => K.q c (w c (u.app c (z.1 0)) * t))
      (vol_cyc fun j i => dv _ (l c (z.1 j) i - l c (z.1 0) i))
    simp only [Finset.mul_sum, map_sum, mul_smul_comm, map_zsmul, mul_zero, map_zero] at this
    refine (Finset.sum_congr rfl fun k _ => ?_).trans this
    rw [dividedDeterminantCocycle, dividedDeterminant_eq (fun j => l c ((fc u z k).1 j)) (l c (z.1 0)) fun j i => L.eq L z _ _ _]
    exact congrArg (fun t => _ • K.q c (w c t * _)) (z.2 _ _)
theorem IsNaturalLift.one (L : IsNaturalLift K.π u Y l) (L' : IsNaturalLift K.π u Y l') (n : IsNaturalFunction K.π w) (i : Fin d)
    (e : ∀ c z m, m ≠ i → l c z m = l' c z m) (a : Cl u hu K.F d (dividedDeterminantCocycle K u w l) x)
    (a' : Cl u hu K.F d (dividedDeterminantCocycle K u w l') x') : x = x' := by
  obtain _ | d := d
  · exact i.elim0
  have M : IsNaturalLift K.π u (fun c z m => Y c z (i.succAbove m)) fun c z m => l' c z (i.succAbove m) :=
    ⟨fun _ _ g z _ => L'.nat g z _, fun _ _ _ => L'.θ _ _ _⟩
  have h0 (c z) : (K.π.obj c).θ (l c z i - l' c z i) = 0 := by rw [map_sub, L.θ, L'.θ, sub_self]
  have b := a.add (a'.smul (-1))
  rw [neg_one_smul, ← sub_eq_add_neg] at b
  refine sub_eq_zero.1 (b.cob (ψ := fun c z => K.q c (w c (u.app c (z.1 0)) * ((-1) ^ (i : ℕ) *
    (∑ j, dv _ (l c (z.1 j) i - l' c (z.1 j) i)) * dividedDeterminant _ fun j m => l' c (z.1 j) (i.succAbove m))))
    (fun c c' g z => ?_) fun c z => ?_)
  · beta_reduce
    rw [← K.nat, n.nu, M.dividedDeterminant_naturality]
    simp only [map_mul, map_pow, map_neg, map_one, map_sum, ← divKernelGenerator_wittVectorMap _ (h0 _ _), map_sub, ← L.nat,
      ← L'.nat]
    rfl
  · rw [dividedDeterminantCocycle, dividedDeterminantCocycle, dividedDeterminant_eq (fun j => l c (z.1 j)) (l' c (z.1 0)) fun j i => L.eq L' z _ _ _, dividedDeterminant,
      vol_eq_add_vol_update _ (fun j m => dv _ (l' c (z.1 j) m - l' c (z.1 0) m)) i (fun j m h => by rw [e _ _ _ h]),
      mul_add, map_add, neg_one_smul, add_neg_cancel_comm, vol_cob _ i]
    simp only [Finset.mul_sum, map_sum, mul_smul_comm, map_zsmul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [dividedDeterminant_eq (fun j m => l' c ((fc u z k).1 j) (i.succAbove m)) (fun m => l' c (z.1 0) (i.succAbove m)) fun j m => L'.eq L' z _ _ _]
    simp only [update_self, update_of_ne (Fin.succAbove_ne i _),
      ← dv_sub_eq_dv_sub_sub_dv_sub (L.eq L' z _ 0 i) (L'.eq L' z _ 0 i)]
    rw [z.2 0 (k.succAbove 0)]; rfl
theorem IsNaturalLift.same (L : IsNaturalLift K.π u Y l) (L' : IsNaturalLift K.π u Y l') (n : IsNaturalFunction K.π w)
    (a : Cl u hu K.F d (dividedDeterminantCocycle K u w l) x) (a' : Cl u hu K.F d (dividedDeterminantCocycle K u w l') x') : x = x' := by
  let m (s : Finset (Fin d)) (c z) := s.piecewise (l' c z) (l c z)
  have M (s) : IsNaturalLift K.π u Y (m s) := ⟨fun _ _ g z i => by
    by_cases h : i ∈ s <;> simp [m, h, L.nat, L'.nat], fun _ _ i => by
    by_cases h : i ∈ s <;> simp [m, h, L.θ, L'.θ]⟩
  have : ∀ s, Cl u hu K.F d (dividedDeterminantCocycle K u w (m s)) x := fun s => by
    induction s using Finset.induction_on with
    | empty => exact a
    | insert i s hi ih =>
      obtain ⟨y, hy⟩ := (M (insert i s)).ex hu n
      rwa [(M s).one (M _) n i (fun c z j h => (Finset.piecewise_insert_of_ne _ _ _ h).symm) ih hy]
  have b := this Finset.univ
  simp only [m, Finset.piecewise_univ] at b
  exact b.uniq a'
def fp {k₀ : C ⥤ Type} (u : h₀ ⟶ h) (v : k₀ ⟶ h) : C ⥤ Type where
  obj c := {z : h₀.obj c × k₀.obj c // u.app c z.1 = v.app c z.2}
  map g := TypeCat.ofHom fun z => ⟨(h₀.map g z.1.1, k₀.map g z.1.2), by
    rw [NatTrans.naturality_apply, NatTrans.naturality_apply, z.2]⟩
  map_id c := by ext z <;> simp
  map_comp _ _ := by ext z <;> simp
def fp1 {k₀ : C ⥤ Type} (u : h₀ ⟶ h) (v : k₀ ⟶ h) : fp u v ⟶ h₀ :=
  ⟨fun _ => TypeCat.ofHom fun z => z.1.1, fun _ _ _ => rfl⟩
def fp2 {k₀ : C ⥤ Type} (u : h₀ ⟶ h) (v : k₀ ⟶ h) : fp u v ⟶ k₀ :=
  ⟨fun _ => TypeCat.ofHom fun z => z.1.2, fun _ _ _ => rfl⟩
theorem fp_w {k₀ : C ⥤ Type} (u : h₀ ⟶ h) (v : k₀ ⟶ h) : fp1 u v ≫ u = fp2 u v ≫ v := by
  ext c z; exact z.2
theorem fp_surj {k₀ : C ⥤ Type} (v : k₀ ⟶ h) (hu : ∀ c, Surjective (u.app c))
    (hv : ∀ c, Surjective (v.app c)) (c) : Surjective ((fp1 u v ≫ u).app c) := fun y => by
  obtain ⟨a, ha⟩ := hu c y
  obtain ⟨b, hb⟩ := hv c y
  exact ⟨⟨(a, b), ha.trans hb.symm⟩, ha⟩
theorem IsNaturalLift.ref (L : IsNaturalLift K.π u Y l) {k₀ : C ⥤ Type} {v : k₀ ⟶ h} (s : k₀ ⟶ h₀) (e : v = s ≫ u) :
    IsNaturalLift K.π v Y fun c z => l c (s.app c z) :=
  ⟨fun _ _ g z i => by rw [NatTrans.naturality_apply, L.nat], fun c z i => by rw [L.θ, e]; rfl⟩
theorem Cl_coc_of_eq_comp (a : Cl u hu K.F d (dividedDeterminantCocycle K u w l) x) {k₀ : C ⥤ Type} {v : k₀ ⟶ h} (hv) (s : k₀ ⟶ h₀)
    (e : v = s ≫ u) : Cl v hv K.F d (dividedDeterminantCocycle K v w fun c z => l c (s.app c z)) x := by
  subst e; exact a.ref _ hv s rfl
theorem IsBoundaryWedgeClass.uniq (n : IsNaturalFunction K.π w) (a : IsBoundaryWedgeClass K w Y x) (a' : IsBoundaryWedgeClass K w Y x') : x = x' := by
  obtain ⟨h₀, u, hu, l, L, a⟩ := a
  obtain ⟨k₀, v, hv, l', L', a'⟩ := a'
  exact (L.ref _ rfl).same (L'.ref _ (fp_w u v)) n (Cl_coc_of_eq_comp a (fp_surj v hu hv) _ rfl)
    (Cl_coc_of_eq_comp a' _ _ (fp_w u v))
theorem IsBoundaryWedgeClass.cl (n : IsNaturalFunction K.π w) (a : IsBoundaryWedgeClass K w Y x) (hu) (L : IsNaturalLift K.π u Y l) :
    Cl u hu K.F d (dividedDeterminantCocycle K u w l) x := by
  obtain ⟨y, hy⟩ := L.ex hu n
  rwa [a.uniq n ⟨_, u, hu, l, L, hy⟩]
def lf {I : Type} (Y : ∀ c, h.obj c → I → (π.obj c).A) (n : ∀ i, IsNaturalFunction π fun c z => Y c z i) : C ⥤ Type where
  obj c := {z : h.obj c × (I → WittVector p (π.obj c).T) // ∀ i, (π.obj c).θ (z.2 i) = Y c z.1 i}
  map g := TypeCat.ofHom fun z => ⟨(h.map g z.1.1, fun i => WittVectorRingHom (π.map g) (z.1.2 i)), fun i => by
    rw [theta_wittVectorMap, z.2]; exact (n i g _).symm⟩
  map_id c := by
    ext z : 3
    exact Subtype.ext (Prod.ext (h.map_id_apply _ _) (funext fun i =>
      (congrArg (WittVectorRingHom · _) (π.map_id c)).trans (WittVector.ext fun _ => rfl)))
  map_comp a b := by
    ext z : 3
    exact Subtype.ext (Prod.ext (h.map_comp_apply _ _ _) (funext fun i =>
      (congrArg (WittVectorRingHom · _) (π.map_comp a b)).trans (WittVector.ext fun _ => rfl)))
def liftForget {I : Type} (Y : ∀ c, h.obj c → I → (π.obj c).A) (n) : lf Y n ⟶ h :=
  ⟨fun _ => TypeCat.ofHom fun z => z.1.1, fun _ _ _ => rfl⟩
theorem liftForget_app_surjective {I : Type} (Y : ∀ c, h.obj c → I → (π.obj c).A) (n c) :
    Surjective ((liftForget Y n).app c) := fun y => by
  choose s hs using fun i => (π.obj c).surj (Y c y i)
  exact ⟨⟨(y, s), hs⟩, rfl⟩
theorem IsBoundaryWedgeClass.ex (n : IsNaturalFunction K.π w) (m : ∀ i, IsNaturalFunction K.π fun c z => Y c z i) : ∃ x, IsBoundaryWedgeClass K w Y x := by
  have L : IsNaturalLift K.π (liftForget Y m) Y fun c z => z.1.2 := ⟨fun _ _ _ _ _ => rfl, fun _ z => z.2⟩
  obtain ⟨x, hx⟩ := L.ex (liftForget_app_surjective Y m) n
  exact ⟨x, _, _, _, _, L, hx⟩
theorem IsBoundaryWedgeClass.add (n' : IsNaturalFunction K.π w') (a : IsBoundaryWedgeClass K w Y x) (a' : IsBoundaryWedgeClass K w' Y x') :
    IsBoundaryWedgeClass K (fun c z => w c z + w' c z) Y (x + x') := by
  obtain ⟨h₀, u, hu, l, L, a⟩ := a
  exact ⟨_, u, hu, l, L, (a.add (a'.cl n' hu L)).congr fun c z => by simp [dividedDeterminantCocycle, add_mul]⟩
theorem IsBoundaryWedgeClass.smul (a : IsBoundaryWedgeClass K w Y x) (s : S) (e : ∀ c z t, K.q c (w' c z * t) = s • K.q c (w c z * t)) :
    IsBoundaryWedgeClass K w' Y (s • x) := by
  obtain ⟨h₀, u, hu, l, L, a⟩ := a
  exact ⟨_, u, hu, l, L, (a.smul s).congr fun c z => (e _ _ _).symm⟩
theorem IsBoundaryWedgeClass.congr (a : IsBoundaryWedgeClass K w Y x) (e : ∀ c z t, K.q c (w' c z * t) = K.q c (w c z * t)) :
    IsBoundaryWedgeClass K w' Y x := by
  simpa using a.smul 1 (w' := w') (by simpa using e)
theorem IsBoundaryWedgeClass.pb (a : IsBoundaryWedgeClass K w Y x) {k : C ⥤ Type} (t : k ⟶ h) :
    IsBoundaryWedgeClass K (fun c z => w c (t.app c z)) (fun c z => Y c (t.app c z)) (FunctorExtGroup.pb (FreeAbelianFunctor.map t) x) := by
  obtain ⟨h₀, u, hu, l, L, a⟩ := a
  have hv (c) : Surjective ((fp1 t u).app c) := fun y => (hu c (t.app c y)).elim fun b hb =>
    ⟨⟨(y, b), hb.symm⟩, rfl⟩
  refine ⟨_, fp1 t u, hv, fun c z => l c z.1.2, ⟨fun _ _ g z i => L.nat g _ i, fun c z i =>
    (L.θ _ _ _).trans (congrArg (Y c · i) z.2.symm)⟩,
    (a.pb _ hv (fp2 t u) t (fp_w t u)).congr fun c z => ?_⟩
  exact congrArg (fun y => K.q c (w c y * _)) (z.1 0).2.symm
@[reducible] def CoefficientsReceivingRing.wh (K : CoefficientsReceivingRing p C S) (G : C' ⥤ C) : CoefficientsReceivingRing p C' S :=
  ⟨G ⋙ K.π, G ⋙ K.F, fun _ => K.q _, fun _ _ _ => K.nat _⟩
theorem IsBoundaryWedgeClass.res (a : IsBoundaryWedgeClass K w Y x) (G : C' ⥤ C) :
    IsBoundaryWedgeClass (K.wh G) (h := G ⋙ h) (fun c => w (G.obj c)) (fun c => Y (G.obj c)) (FunctorExtGroup.res G x) := by
  obtain ⟨h₀, u, hu, l, L, a⟩ := a
  have := a.res (G.whiskerLeft u) (fun c => hu _) G (𝟙 _) (𝟙 _) rfl
  rw [FreeAbelianFunctor.map_id] at this
  exact ⟨_, G.whiskerLeft u, fun c => hu _, fun c => l _, ⟨fun _ _ g => L.nat _, fun c => L.θ _⟩,
    (FunctorExtGroup.pullback_id₂ (FunctorExtGroup.res G x)) ▸ this⟩
theorem IsBoundaryWedgeClass.isBoundaryWedgeClass_semilinearMap (a : IsBoundaryWedgeClass K w Y x) {G : C ⥤ ModuleCat.{0} S'} {q nat} {σ : S →+* S'}
    (m : (ab S).obj K.F ⟶ (ab S').obj G) (hm : Semi σ m)
    (e : ∀ c t, (m.app c ⟨K.q c t⟩).down = q c t) :
    IsBoundaryWedgeClass (⟨K.π, G, q, nat⟩ : CoefficientsReceivingRing p C S') w Y (FunctorExtGroup.semilinearMap₂ m hm x) := by
  obtain ⟨h₀, u, hu, l, L, a⟩ := a
  exact ⟨_, u, hu, l, L, (a.isEdgeClass_mapSemilinear m hm).congr fun c z => e _ _⟩
end
end PerfectRingCohomology.K
end
