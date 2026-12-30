import Gln.AutomorphicForms.GeneralLinear.NumberFields.TraceFormula.TwistedNorms.HilbertNinetySemilocal
import Gln.AutomorphicForms.GeneralLinear.NumberFields.TraceFormula.TwistedNorms.CompanionMatrices

open Matrix Polynomial Topology
open scoped Classical

noncomputable section
namespace GeneralLinearForms.TwistedTrace.TwistedTraceAlgebra
open GeneralLinearForms.NoTransfers
variable {m r : ℕ}

theorem rng_iff {A B : Type} [CommRing A] [CommRing B] {f : A →+* B} (hf : Function.Injective f) (z : GL (Fin m) B) :
    z ∈ (mp f).range ↔ ∀ a b, z.val a b ∈ f.range ∧ (z⁻¹).val a b ∈ f.range := by
  refine ⟨?_, fun h => ?_⟩
  · rintro ⟨x, rfl⟩ a b
    rw [← map_inv]; exact ⟨⟨_, rfl⟩, _, rfl⟩
  choose x hx using fun a b => (h a b).1
  choose y hy using fun a b => (h a b).2
  have ex : f.mapMatrix (.of x) = z.val := by ext; simp [hx]
  have ey : f.mapMatrix (.of y) = (z⁻¹).val := by ext; simp only [RingHom.mapMatrix_apply, map_apply, of_apply, hy]
  have i : Function.Injective (f.mapMatrix (m := Fin m)) := map_injective hf
  exact ⟨⟨.of x, .of y, i (by rw [map_mul, ex, ey, map_one, z.mul_inv]), i (by rw [map_mul, ex, ey, map_one, z.inv_mul])⟩, Units.ext ex⟩

theorem rng_det {A B : Type} [CommRing A] [CommRing B] {f : A →+* B} (hf : Function.Injective f) {z w : GL (Fin m) B}
    (hz : z.val ∈ f.mapMatrix.range) (hw : w ∈ (mp f).range) (h : z.val.det = w.val.det) : z ∈ (mp f).range := by
  obtain ⟨x, hx⟩ := hz
  obtain ⟨y, rfl⟩ := hw
  have : x.det = y.val.det := hf (by rw [f.map_det, f.map_det, hx, h]; rfl)
  exact ⟨((isUnit_iff_isUnit_det x).2 (this ▸ (isUnit_iff_isUnit_det _).1 y.isUnit)).unit, Units.ext hx⟩

theorem iter_mp {R : Type} [CommRing R] {σ : R →+* R} (h : σ ^ r = 1) (g : GL (Fin m) R) : (mp σ)^[r] g = g := by
  have : ∀ i, ((mp σ)^[i] g).val = σ.mapMatrix^[i] g.val := fun i => by
    induction i with
    | zero => rfl
    | succ i ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih]; rfl
  ext a b; rw [this, iter_mapMatrix, h]; rfl

theorem nrm_val {R : Type} [CommRing R] (σ : R →+* R) (g : GL (Fin m) R) : (nrm (mp σ) g r).val = nrm σ.mapMatrix g.val r :=
  nrm_map (Units.coeHom (Matrix (Fin m) (Fin m) R)) (mp σ) σ.mapMatrix (fun _ => rfl) g r

theorem Comp.map {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) {γ : Matrix (Fin m) (Fin m) A} (h : Comp γ) : Comp (f.mapMatrix γ) :=
  fun a b hb => by simp [h a b hb, apply_ite f]

theorem good_abs {R O S : Type} [CommRing R] [CommRing O] [CommRing S] (ι : R →+* S) (j : O →+* S) (s : S →+* S) (σ : O →+* O)
    (hι : Function.Injective ι) (hj : Function.Injective j) (hs : s ^ r = 1) (hσ : Cyc σ m r) (hc : ∀ x, j (σ x) = s (j x)) (fix : ∀ x, s x = x ↔ x ∈ ι.range)
    (L : ∀ γ : Matrix (Fin m) (Fin m) O, IsUnit γ → σ.mapMatrix γ = γ → ∃ p, Commute p γ ∧ nrm σ.mapMatrix p r = γ)
    (U : Subgroup (GL (Fin m) R)) (C : Subgroup (GL (Fin m) S)) (hC : C = (mp j).range) (hU : ∀ x, x ∈ U ↔ mp ι x ∈ C) (γ : GL (Fin m) R) (hγ : Comp γ.val) :
    TestFunctionsMatchAt (mp ι) (mp s) r (· ∈ (C : Set _)) C 1 (ind ↑U) (ind ↑C) γ := by
  subst hC
  have i : Function.Injective (j.mapMatrix (m := Fin m)) := map_injective hj
  have i' : Function.Injective (mp (m := m) j) := fun a b h => Units.ext (i (congrArg Units.val h))
  have hc' : ∀ x : GL (Fin m) O, mp j (mp σ x) = mp s (mp j x) := fun x => by ext a b; exact hc _
  have sC : ∀ x ∈ (mp (m := m) j).range, mp s x ∈ (mp (m := m) j).range := by rintro _ ⟨x, rfl⟩; exact ⟨_, hc' x⟩
  have se : ∀ x : GL (Fin m) R, mp s (mp ι x) = mp ι x := fun x => by ext a b; exact (fix _).2 ⟨_, rfl⟩
  have cγ : Comp (mp ι γ).val := Comp.map ι hγ
  have nc : ∀ g y : GL (Fin m) S, nrm (mp s) (g⁻¹ * y * mp s g) r = g⁻¹ * nrm (mp s) y r * g := fun g y => by
    rw [nrm_conj _ g _ y (by simp) (by simp), iter_mp hs]
  by_cases h : mp ι γ ∈ (mp j).range
  swap
  · have A : ∀ z ∈ (mp j).range, ¬ IsConj (mp ι γ) z := by
      rintro _ ⟨z, rfl⟩ hz
      obtain ⟨c, hc⟩ := isConj_iff.1 hz
      have e : (mp ι γ).val.charpoly = z.val.charpoly.map j := by
        rw [← charpoly_map, show z.val.map j = (mp j z).val from rfl, ← hc, Units.val_mul, Units.val_mul, coe_units_inv, charpoly_units_conj]
      refine h (rng_det hj ?_ ⟨z, rfl⟩ (by rw [← hc, Units.val_mul, Units.val_mul, det_units_conj]))
      refine ⟨.of fun a b => if b.val + 1 < m then (if a.val = b.val + 1 then 1 else 0) else -z.val.charpoly.coeff a, ?_⟩
      ext a b
      by_cases hb : b.val + 1 < m
      · rw [cγ a b hb]; simp [hb, apply_ite j]
      · rw [s_comp.last _ _ _ cγ a b (by omega), e]; simp [hb]
    refine Or.inl ⟨fun x => Set.indicator_of_notMem (fun hx => A _ ((hU _).1 hx) (isConj_iff.2 ⟨(mp ι x)⁻¹, by simp⟩)) _,
      fun y hy => Set.indicator_of_notMem (fun hx => A _ (nrm_mem _ _ sC hx r) hy) _⟩
  obtain ⟨γ₀, e⟩ := h
  obtain ⟨p, pc, pn⟩ := L γ₀.val γ₀.isUnit (congrArg Units.val (i' (a₁ := mp σ γ₀) (by rw [hc', e, se])))
  have pa := s_comp.memAdjoinOfCommute _ _ _ _ (fun a b hb => hj (by rw [← e] at cγ; exact (cγ a b hb).trans (by simp [apply_ite j]))) pc
  obtain ⟨p, rfl⟩ : IsUnit p := by
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hσ.1.ne'
    have := (isUnit_iff_isUnit_det _).1 γ₀.isUnit
    rw [← pn, nrm, det_mul] at this
    exact (isUnit_iff_isUnit_det _).2 (isUnit_of_mul_isUnit_left this)
  have pn' : nrm (mp s) (mp j p) r = mp ι γ := by
    rw [← nrm_map _ _ _ hc', ← e]; congr 1; exact Units.ext ((nrm_val σ p).trans pn)
  have A : ∀ g, g⁻¹ * mp ι γ * g ∈ (mp j).range → g⁻¹ * mp j p * g ∈ (mp j).range := fun g ⟨z, hz⟩ => by
    refine rng_det hj ?_ ⟨p, rfl⟩ (by rw [Units.val_mul, Units.val_mul, det_units_conj'])
    change (g⁻¹).val * j.mapMatrix p.val * g.val ∈ _
    generalize p.val = y at pa
    induction pa using Algebra.adjoin_induction with
    | mem x hx => obtain rfl := hx; rw [← e] at hz; exact ⟨z.val, congrArg Units.val hz⟩
    | algebraMap c =>
      refine ⟨algebraMap O _ c, ?_⟩
      have : j.mapMatrix (algebraMap O (Matrix (Fin m) (Fin m) O) c) = algebraMap S _ (j c) := by
        ext a b; simp [algebraMap_matrix_apply, apply_ite j]
      rw [this, mul_assoc, Algebra.commutes, ← mul_assoc, g.inv_mul, one_mul]
    | add x y _ _ a b => rw [map_add, mul_add, add_mul]; exact add_mem a b
    | mul x y _ _ a b => convert mul_mem a b using 1; simp only [map_mul, mul_assoc, Units.mul_inv_cancel_left]
  have B : ∀ g, g⁻¹ * mp j p * mp s g ∈ (mp j).range → g⁻¹ * mp ι γ * g ∈ (mp j).range := fun g hg => by
    rw [← pn', ← nc]; exact nrm_mem _ _ sC hg r
  refine Or.inr ⟨mp j p, ⟨p, rfl⟩, e ▸ (Commute.units_of_val pc).map _, pn', fun x c hc => ?_, fun g hg => ?_⟩
  · have : (mp ι x * c)⁻¹ * mp j p * mp s (mp ι x * c) ∈ (mp j).range ↔ x⁻¹ * γ * x ∈ U := by
      rw [hU, map_mul, _root_.mul_inv_rev, ← mul_assoc, Subgroup.mul_mem_cancel_right _ (sC c hc), mul_assoc c⁻¹, mul_assoc c⁻¹,
        Subgroup.mul_mem_cancel_left _ (inv_mem hc), map_mul, map_mul, map_inv]
      exact ⟨B _, fun h => by rw [se]; exact A _ h⟩
    simp only [ind, Set.indicator, SetLike.mem_coe, this, Pi.one_apply, one_smul]
  · have hg : g⁻¹ * mp j p * mp s g ∈ (mp j).range := Set.mem_of_indicator_ne_zero hg
    obtain ⟨t, ht⟩ := mul_mem (inv_mem (A g (B g hg))) hg
    have ht : mp j t = g⁻¹ * 1 * mp s g := by rw [ht]; group
    obtain ⟨_, -, ⟨y, rfl⟩, hy⟩ := matrix_hilbert_ninety O σ m r t.val hσ (by
      rw [← nrm_val, i' (a₁ := nrm (mp σ) t r) (a₂ := 1) (by rw [nrm_map _ _ _ hc', ht, nc, nrm_one]; simp)]; rfl)
    have hy : mp j (t * mp σ y) = mp j y := congrArg _ (Units.ext hy)
    have f : mp s (g * mp j y) = g * mp j y := by nth_rw 2 [← hy]; rw [map_mul, map_mul, ht, hc']; group
    obtain ⟨x, hx⟩ := (rng_iff hι (g * mp j y)).2 fun a b => ⟨(fix _).1 (congrArg (·.val a b) f), (fix _).1 (congrArg (·⁻¹.val a b) f)⟩
    exact ⟨x, _, ⟨y⁻¹, rfl⟩, by rw [hx]; simp⟩

theorem cyc_map {O S : Type} [CommRing O] [CommRing S] {σ : O →+* O} {s : S →+* S} (f : O →+* S) (hf : Function.Surjective f) (hc : ∀ x, f (σ x) = s (f x))
    (h : Cyc σ m r) : Cyc s m r := by
  obtain ⟨hr, h1, J, θ, hJ, hu, hθ⟩ := h
  have p : ∀ i x, f ((σ ^ i) x) = (s ^ i) (f x) := fun i x => by
    induction i with
    | zero => rfl
    | succ i ih => rw [pow_succ', pow_succ']; exact (hc _).trans (congrArg s ih)
  refine ⟨hr, RingHom.ext fun x => ?_, J, f θ, le_trans ?_ hJ, by simpa using hu.map f, fun i a b => ?_⟩
  · obtain ⟨x, rfl⟩ := hf x; rw [← p, h1]; rfl
  · exact Set.encard_le_encard_of_injOn (f := Ideal.comap f) (fun I hI => Ideal.comap_isMaximal_of_surjective f hf (H := hI))
      (Ideal.comap_injective_of_surjective f hf).injOn
  · rw [← p, ← map_sub]; exact (hθ i a b).map f

theorem norm_unit {O : Type} [CommRing O] [TopologicalSpace O] [IsTopologicalRing O] [CompactSpace O] [T2Space O] {σ : O →+* O} (hσ : Cyc σ m r) (cσ : Continuous σ)
    (I : ℕ → Ideal O) (an : ∀ n, I (n + 1) ≤ I n) (op : ∀ n, IsOpen (I n : Set O)) (st : ∀ n, I n ≤ (I n).comap σ) (sep : ∀ x, (∀ n, x ∈ I n) → x = 0)
    (γ : Matrix (Fin m) (Fin m) O) (hγ : IsUnit γ) (hs : σ.mapMatrix γ = γ) : ∃ p, Commute p γ ∧ nrm σ.mapMatrix p r = γ := by
  have cn : ∀ r, Continuous fun p : Matrix (Fin m) (Fin m) O => nrm σ.mapMatrix p r := fun r => by
    induction r with
    | zero => exact continuous_const
    | succ r ih => exact continuous_id.mul (ih.matrix_map cσ)
  have : CompactSpace (Matrix (Fin m) (Fin m) O) := inferInstanceAs (CompactSpace (Fin m → Fin m → O))
  have cl : ∀ n, IsClosed {p | p * γ = γ * p ∧ ∀ a b, (nrm σ.mapMatrix p r - γ) a b ∈ I n} := fun n => by
    refine IsClosed.and (isClosed_eq (by fun_prop) (by fun_prop)) ?_
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun a => isClosed_iInter fun b =>
      ((I n).toAddSubgroup.isClosed_of_isOpen (op n)).preimage (((cn r).sub continuous_const).matrix_elem a b)
  refine (IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed _ (fun n => ?_) (fun n => ?_) (cl 0).isCompact cl).elim fun p hp => ?_
  rotate_right
  · rw [Set.mem_iInter] at hp
    exact ⟨p, (hp 0).1, sub_eq_zero.1 (Matrix.ext fun a b => sep _ fun n => (hp n).2 a b)⟩
  · exact fun p h => ⟨h.1, fun a b => an n (h.2 a b)⟩
  have : Finite (O ⧸ I n) := (I n).toAddSubgroup.quotient_finite_of_isOpen (op n)
  let f := Ideal.Quotient.mk (I n)
  have hc : ∀ x : Matrix (Fin m) (Fin m) O, f.mapMatrix (σ.mapMatrix x) = (Ideal.quotientMap _ σ (st n)).mapMatrix (f.mapMatrix x) := fun x => rfl
  obtain ⟨q, qa, qn⟩ := s_units _ (Ideal.quotientMap _ σ (st n)) m r (f.mapMatrix γ) (cyc_map f Ideal.Quotient.mk_surjective (fun _ => rfl) hσ)
    (hγ.map _) (by rw [← hc, hs])
  obtain ⟨p, pc, rfl⟩ : ∃ p, Commute p γ ∧ f.mapMatrix p = q := by
    clear qn
    induction qa using Algebra.adjoin_induction with
    | mem x hx => exact ⟨γ, rfl, hx.symm⟩
    | algebraMap c =>
      obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective c
      exact ⟨algebraMap O _ c, Algebra.commutes _ _, by ext a b; simp [algebraMap_matrix_apply, apply_ite f, f]⟩
    | add x y _ _ a b => obtain ⟨x, a, rfl⟩ := a; obtain ⟨y, b, rfl⟩ := b; exact ⟨x + y, a.add_left b, map_add ..⟩
    | mul x y _ _ a b => obtain ⟨x, a, rfl⟩ := a; obtain ⟨y, b, rfl⟩ := b; exact ⟨x * y, a.mul_left b, map_mul ..⟩
  rw [← nrm_map _ _ _ hc] at qn
  exact ⟨p, pc, fun a b => Ideal.Quotient.eq.1 (congrFun₂ qn a b)⟩

end GeneralLinearForms.TwistedTrace.TwistedTraceAlgebra
