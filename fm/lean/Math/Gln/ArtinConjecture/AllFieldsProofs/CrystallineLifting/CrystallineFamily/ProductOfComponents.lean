import Gln.ArtinConjecture.AllFieldsProofs.CrystallineLifting.CrystallineFamily.NoetherNormalisation
import Gln.ArtinConjecture.AllFieldsProofs.DeformationComponents.Components.ProductFamily
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.FiniteAlgebraDilation
open IsLocalRing MvPowerSeries ArtinAllFields.EF.EveryFieldAutomorphy ArtinSoluble ArtinSoluble.L
set_option linter.unusedSectionVars false
set_option synthInstance.maxHeartbeats 200000
variable {p : ℕ} [Fact p.Prime]

theorem pt_lt {E : PField p} {B : Dom E} (b : B.Pt) {a : B} (h : ¬ IsUnit a) : ‖b.f a‖ < 1 :=
  B.norm_lt ⟨b.f, b.lin⟩ h

theorem pt_unit {E : PField p} {B : Dom E} (b : B.Pt) {a : B} (h : ‖b.f a‖ < 1) : ¬ IsUnit a := fun ⟨u, hu⟩ => by
  have e : b.f a * b.f (↑u⁻¹ : B) = 1 := by rw [← map_mul, ← hu, Units.mul_inv, map_one]
  have := congrArg norm e
  rw [norm_mul, norm_one] at this
  nlinarith [b.le (↑u⁻¹ : B), norm_nonneg (b.f a)]

theorem pt_unique {E : PField p} {σ : Type} [Finite σ] {Q : Dom E} (q : MvPowerSeries σ (IntegerSubring₂ E) →+* Q)
    (hq : ∀ o, q (C o) = algebraMap _ Q o) (hm : ∀ i, ¬ IsUnit (q (X i))) (b b' : Q.Pt)
    (h : ∀ i, b.f (q (X i)) = b'.f (q (X i))) : b.f.comp q = b'.f.comp q := by
  obtain ⟨E₁, -, _, m₁⟩ := b.finite
  obtain ⟨E₂, -, _, m₂⟩ := b'.finite
  let F := E₁ ⊔ E₂
  let g : MvPowerSeries σ (IntegerSubring₂ E) →+* IntegerSubring₂ F := (b.f.comp q).codRestrict _ fun a => ⟨(le_sup_left : E₁ ≤ F) (m₁ _), b.le _⟩
  let g' : MvPowerSeries σ (IntegerSubring₂ E) →+* IntegerSubring₂ F := (b'.f.comp q).codRestrict _ fun a => ⟨(le_sup_right : E₂ ≤ F) (m₂ _), b'.le _⟩
  have e : g = g' := ps_unique (maximalIdeal (IntegerSubring₂ F)) expands_zero g g'
    (fun o => Subtype.ext (show b.f (q (C o)) = b'.f (q (C o)) by rw [hq, b.lin, b'.lin])) (fun i => Subtype.ext (h i))
    fun i => IntegerSubring₂.not_isUnit.2 (by
      rw [map_zero, sub_zero]
      show ‖b.f (q (MvPowerSeries.X i))‖ < 1
      exact pt_lt b (hm i))
  exact RingHom.ext fun a => congrArg Subtype.val (RingHom.congr_fun e a)

theorem mem_of_gen {E F : PField p} [FiniteDimensional ℚ_[p] F] {X' : Dom E} (x : X'.Pt) {G : Set X'}
    (hG : ∀ c ∈ G, x.f c ∈ F) (hE : E ≤ F)
    (gen : ∀ (a : X') (k : ℕ), ∃ q ∈ Algebra.adjoin (IntegerSubring₂ E) G, a - q ∈ maximalIdeal X' ^ k) (a : X') : x.f a ∈ F := by
  classical
  obtain ⟨S, hS⟩ := IsNoetherian.noetherian (maximalIdeal X')
  let c : NNReal := S.sup fun s => ‖x.f s‖₊
  have hc : c < 1 := Finset.sup_lt_iff (by simp) |>.2 fun s hs =>
    pt_lt x ((hS ▸ Ideal.subset_span hs : s ∈ maximalIdeal X'))
  have bd : ∀ k, ∀ y ∈ maximalIdeal X' ^ k, ‖x.f y‖ ≤ (c : ℝ) ^ k := fun k => by
    induction k with
    | zero => exact fun y _ => by simpa using x.le y
    | succ k ih =>
      intro y hy
      rw [pow_succ] at hy
      refine Submodule.mul_induction_on hy (fun y hy m hm => ?_) fun y z hy hz => ?_
      · rw [map_mul, norm_mul, pow_succ]
        refine mul_le_mul (ih y hy) ?_ (norm_nonneg _) (by positivity)
        rw [← hS] at hm
        induction hm using Submodule.span_induction with
        | mem s hs => exact Finset.le_sup (f := fun s => ‖x.f s‖₊) hs
        | zero => simp
        | add y z _ _ hy hz => rw [map_add]; exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hy hz)
        | smul r y _ hy => rw [smul_eq_mul, map_mul, norm_mul]; exact (mul_le_of_le_one_left (norm_nonneg _) (x.le r)).trans hy
      · rw [map_add]; exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hy hz)
  choose q hq hqa using gen a
  have mem : ∀ k, x.f (q k) ∈ F := fun k => by
    have h := hq k
    generalize q k = z at h
    induction h using Algebra.adjoin_induction with
    | mem y hy => exact hG y hy
    | algebraMap o => rw [x.lin]; exact hE o.2.1
    | add y z _ _ hy hz => rw [map_add]; exact add_mem hy hz
    | mul y z _ _ hy hz => rw [map_mul]; exact mul_mem hy hz
  have cl : IsClosed (F : Set (PadicAlgCl p)) :=
    have : FiniteDimensional ℚ_[p] F.toSubalgebra.toSubmodule := ‹FiniteDimensional ℚ_[p] F›
    F.toSubalgebra.toSubmodule.closed_of_finiteDimensional
  refine cl.mem_of_tendsto (f := fun k => x.f (q k)) (b := Filter.atTop) ?_ (Filter.Eventually.of_forall mem)
  refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun k => norm_nonneg _) (fun k => ?_)
    (tendsto_pow_atTop_nhds_zero_of_lt_one c.2 (by exact_mod_cast hc)))
  rw [norm_sub_rev, ← map_sub]
  exact bd k _ (hqa k)

set_option maxHeartbeats 800000 in
theorem product {E : PField p} (X' : Dom E) (hgeo : ArtinAllFieldsProofs.CrystallinePath.GeomIrr X') {n : ℕ}
    (φ : MvPowerSeries (Fin n) (IntegerSubring₂ E) →ₐ[IntegerSubring₂ E] X') (φi : Function.Injective φ) (φf : φ.toRingHom.Finite)
    (φm : ∀ i, φ (X i) ∈ maximalIdeal X') (x : X'.Pt) (I : Type) [Finite I] (S : Finset X')
    (span : ∀ (G : Set X'), (∀ c, ∀ s ∈ S, φ c * s ∈ G) → (0 : X') ∈ G → (∀ a ∈ G, ∀ b ∈ G, a + b ∈ G) → ∀ a, a ∈ G)
    {d : ℕ} (P : Polynomial X') (hP : P.Monic) (α : Fin d → PadicAlgCl p)
    (hα : P.map x.f = ∏ i, (Polynomial.X - Polynomial.C (α i))) :
    ∃ (N : Type) (_ : CommRing N) (_ : IsDomain N) (_ : Algebra (MvPowerSeries (I × Fin n) (IntegerSubring₂ E)) N)
      (_ : Module.Finite (MvPowerSeries (I × Fin n) (IntegerSubring₂ E)) N) (j : I → X' →+* N) (n₀ : N →+* PadicAlgCl p)
      (β : I → Fin d → N), Function.Injective (algebraMap (MvPowerSeries (I × Fin n) (IntegerSubring₂ E)) N) ∧
      (∀ u o, j u (algebraMap _ X' o) = algebraMap (MvPowerSeries (I × Fin n) (IntegerSubring₂ E)) N (C o)) ∧
      (∀ u i, j u (φ (X i)) = algebraMap (MvPowerSeries (I × Fin n) (IntegerSubring₂ E)) N (X (u, i))) ∧
      (∀ u a, n₀ (j u a) = x.f a) ∧ (∀ u i, n₀ (β u i) = α i) ∧
      (∀ o, n₀ (algebraMap (MvPowerSeries (I × Fin n) (IntegerSubring₂ E)) N (C o)) = o.1) ∧
      (∀ q, n₀ (algebraMap (MvPowerSeries (I × Fin n) (IntegerSubring₂ E)) N (X q)) = x.f (φ (X q.2))) ∧
      (∀ u, P.map (j u) = ∏ i, (Polynomial.X - Polynomial.C (β u i))) ∧
      Algebra.adjoin (MvPowerSeries (I × Fin n) (IntegerSubring₂ E))
        (Set.range fun q : (I × S) ⊕ (I × Fin d) => Sum.elim (fun q => j q.1 q.2.1) (fun q => β q.1 q.2) q) = ⊤ := by
  classical
  have := X'.fd
  obtain ⟨Y, f, hf, htup, -, -⟩ := ArtinAllFieldsProofs.CrystallinePath.prodFam X' hgeo I
  have hcnl : CA.IsCNL (MvPowerSeries (I × Fin n) (IntegerSubring₂ E)) := { isAdicComplete := CA.isAdicComplete_mvPowerSeries _ }
  have hl : IsLocalHom (algebraMap (IntegerSubring₂ E) (MvPowerSeries (I × Fin n) (IntegerSubring₂ E))) := ⟨fun a h => by simpa [MvPowerSeries.algebraMap_apply] using h.map (constantCoeff (σ := I × Fin n))⟩
  have hl' : IsLocalHom (constantCoeff (σ := I × Fin n) (R := IntegerSubring₂ E)) := ⟨fun _ => MvPowerSeries.isUnit_iff_constantCoeff.2⟩
  have hfin := Finite.of_injective _ (ResidueField.map (constantCoeff (σ := I × Fin n) (R := IntegerSubring₂ E))).injective
  have hd : IsDomain (MvPowerSeries (I × Fin n) (IntegerSubring₂ E)) := NoZeroDivisors.to_isDomain _
  have hc := (constantCoeff (σ := I × Fin n) (R := IntegerSubring₂ E)).charZero
  let Q : Dom E := ⟨(MvPowerSeries (I × Fin n) (IntegerSubring₂ E))⟩
  have cm (u : I) {a : X'} (ha : a ∈ maximalIdeal X') : f u a ∈ maximalIdeal Y := fun h =>
    ha ((hf u).loc.map_nonunit _ h)
  obtain ⟨Φ, hΦ⟩ := CA.exists_eval (R := IntegerSubring₂ E) (maximalIdeal Y) (fun q : I × Fin n => f q.1 (φ (X q.2))) fun q => cm q.1 (φm q.2)
  choose η hη using fun u : I => CA.exists_eval (R := IntegerSubring₂ E) (maximalIdeal (MvPowerSeries (I × Fin n) (IntegerSubring₂ E))) (fun i : Fin n => (X (u, i) : (MvPowerSeries (I × Fin n) (IntegerSubring₂ E)))) fun i => X_mem_max _
  have hC {τ : Type} {B : Type} [CommRing B] [Algebra (IntegerSubring₂ E) B] (g : MvPowerSeries τ (IntegerSubring₂ E) →ₐ[IntegerSubring₂ E] B) (o) :
      g (C o) = algebraMap _ B o := g.commutes o
  have hcomp (u) : Φ.toRingHom.comp (η u).toRingHom = (f u).comp φ.toRingHom :=
    ps_unique (maximalIdeal Y) expands_zero _ _ (fun o => by simp [hC, (hf u).lin, Φ.commutes])
      (fun i => by simp [hη, hΦ]) fun i => by simpa [hη, hΦ] using cm u (φm i)
  let _ : Algebra (MvPowerSeries (Fin n) (IntegerSubring₂ E)) X' := φ.toRingHom.toAlgebra
  have : Module.Finite (MvPowerSeries (Fin n) (IntegerSubring₂ E)) X' := φf
  have hinj : Function.Injective Φ := (injective_iff_map_eq_zero _).2 fun h h0 => by
    refine Q.dense h fun b _ => ?_
    choose g hg using fun u => DomainFamilyAlgebra.exists_extend (O := MvPowerSeries (Fin n) (IntegerSubring₂ E)) (A := X') φi (b.f.comp (η u).toRingHom)
    choose xs hxs using fun u => X'.exists_pt (g u) fun o => by
      rw [← φ.commutes o]
      exact (hg u _).trans (by simpa [(η u).commutes] using b.lin o)
    obtain ⟨y, hy⟩ := htup xs
    obtain ⟨b', hb'⟩ := Q.exists_pt (y.f.comp Φ.toRingHom) fun o =>
      (congrArg y.f (Φ.commutes o)).trans (y.lin o)
    have := pt_unique (Q := Q) (RingHom.id (MvPowerSeries (I × Fin n) (IntegerSubring₂ E))) (fun o => rfl) (fun q => X_mem_max (R := IntegerSubring₂ E) q) b b' fun q => by
      obtain ⟨u, i⟩ := q
      rw [hb']
      show b.f (X (u, i)) = y.f (Φ (X (u, i)))
      rw [hΦ, ← RingHom.comp_apply, hy, hxs, show φ (X i) = algebraMap (MvPowerSeries (Fin n) (IntegerSubring₂ E)) X' (X i) from rfl, hg]
      simp [hη]
    refine (RingHom.congr_fun this h).trans ?_
    show b'.f h = 0
    rw [hb']
    exact (congrArg y.f h0).trans (map_zero _)
  let _ : Algebra (MvPowerSeries (I × Fin n) (IntegerSubring₂ E)) Y := Φ.toRingHom.toAlgebra
  let T : Set Y := ⋃ u, f u '' S
  have hT : T.Finite := Set.finite_iUnion fun u => S.finite_toSet.image _
  have hint : ∀ t ∈ T, IsIntegral (MvPowerSeries (I × Fin n) (IntegerSubring₂ E)) t := fun t ht => by
    obtain ⟨u, s, -, rfl⟩ := Set.mem_iUnion.1 ht
    obtain ⟨q, qm, qe⟩ := Algebra.IsIntegral.isIntegral (R := MvPowerSeries (Fin n) (IntegerSubring₂ E)) s
    refine ⟨q.map (η u).toRingHom, qm.map _, ?_⟩
    rw [Polynomial.eval₂_map, show (algebraMap (MvPowerSeries (I × Fin n) (IntegerSubring₂ E)) Y).comp (η u).toRingHom = (f u).comp φ.toRingHom from hcomp u,
      ← Polynomial.hom_eval₂]
    exact (congrArg (f u) qe).trans (map_zero _)
  let A := Algebra.adjoin (MvPowerSeries (I × Fin n) (IntegerSubring₂ E)) T
  have : Module.Finite (MvPowerSeries (I × Fin n) (IntegerSubring₂ E)) A := Module.Finite.iff_fg.2 (fg_adjoin_of_finite hT hint)
  have mem (u) (a : X') : f u a ∈ A := span {a | f u a ∈ A}
    (fun c s hs => by
      show f u (φ c * s) ∈ A
      rw [map_mul, show f u (φ c) = algebraMap (MvPowerSeries (I × Fin n) (IntegerSubring₂ E)) Y (η u c) from (RingHom.congr_fun (hcomp u) c).symm]
      exact mul_mem (A.algebraMap_mem _) (Algebra.subset_adjoin (Set.mem_iUnion.2 ⟨u, s, hs, rfl⟩)))
    (by simp) (fun a ha b hb => by simpa using add_mem (ha : f u a ∈ A) hb) a
  let fA (u) : X' →+* A := (f u).codRestrict A.toSubring (mem u)
  obtain ⟨y, hy⟩ := htup fun _ => x
  have hyA (u a) : y.f (fA u a).1 = x.f a := RingHom.congr_fun (hy u) a
  obtain ⟨N, _, _, _, _, jA, n₀, β, inj, hn, hβ, hsplit, htop⟩ := split (R := (MvPowerSeries (I × Fin n) (IntegerSubring₂ E))) (A := A)
    (fun a b h => hinj (congrArg Subtype.val h)) (y.f.comp A.val.toRingHom) (fun u => P.map (fA u)) (fun u => hP.map _)
    (fun _ => α) fun u => by
      rw [Polynomial.map_map, show (y.f.comp A.val.toRingHom).comp (fA u) = x.f from RingHom.ext (hyA u), hα]
  have hjR (h : (MvPowerSeries (I × Fin n) (IntegerSubring₂ E))) : jA (algebraMap (MvPowerSeries (I × Fin n) (IntegerSubring₂ E)) A h) = algebraMap (MvPowerSeries (I × Fin n) (IntegerSubring₂ E)) N h := jA.commutes h
  refine ⟨N, inferInstance, inferInstance, inferInstance, inferInstance, fun u => jA.toRingHom.comp (fA u), n₀, β, inj,
    fun u o => ?_, fun u i => ?_, fun u a => (hn _).trans (hyA u a), hβ, fun o => ?_, fun q => ?_,
    fun u => (Polynomial.map_map _ _ P).symm.trans (hsplit u), eq_top_iff.2 (htop.ge.trans (Algebra.adjoin_le ?_))⟩
  · show jA (fA u _) = _
    rw [← hjR]
    exact congrArg jA (Subtype.ext (((hf u).lin o).trans (Φ.commutes o).symm))
  · show jA (fA u _) = _
    rw [← hjR]
    exact congrArg jA (Subtype.ext (hΦ (u, i)).symm)
  · rw [← hjR, hn]
    exact (congrArg y.f (Φ.commutes o)).trans (y.lin o)
  · rw [← hjR, hn]
    exact (congrArg y.f (hΦ q)).trans (RingHom.congr_fun (hy q.1) _)
  · rintro _ (⟨a, rfl⟩ | ⟨q, rfl⟩)
    · obtain ⟨a, ha⟩ := a
      induction ha using Algebra.adjoin_induction with
      | mem t ht =>
        obtain ⟨u, s, hs, rfl⟩ := Set.mem_iUnion.1 ht
        exact Algebra.subset_adjoin ⟨Sum.inl (u, ⟨s, hs⟩), rfl⟩
      | algebraMap h => exact (hjR h).symm ▸ Subalgebra.algebraMap_mem _ h
      | add a b ha' hb' ha hb =>
        rw [show (⟨a + b, _⟩ : A) = ⟨a, ha'⟩ + ⟨b, hb'⟩ from rfl, map_add]; exact add_mem ha hb
      | mul a b ha' hb' ha hb =>
        rw [show (⟨a * b, _⟩ : A) = ⟨a, ha'⟩ * ⟨b, hb'⟩ from rfl, map_mul]; exact mul_mem ha hb
    · exact Algebra.subset_adjoin ⟨Sum.inr q, rfl⟩
end ArtinAllFieldsProofs.FiniteAlgebraDilation
