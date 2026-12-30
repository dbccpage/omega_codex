import Gln.ArtinConjecture.AllFieldsProofs.CrystallineLifting.AdjoiningFrobeniusRoot.ScalarExtension
set_option autoImplicit false
noncomputable section
namespace ArtinAllFieldsProofs.IrreducibleScalarExtension
open ArtinAllFields.EF ArtinAllFields.EF.EveryFieldAutomorphy ArtinSoluble ArtinSoluble.L ArtinAllFields.Gal ArtinAllFieldsProofs.CrystallinePath IsLocalRing Polynomial
open scoped TensorProduct
variable {p : ℕ} [Fact p.Prime]

structure IsQuot {E : PField p} (X Z : Dom E) (ι : X →+* Z) (θ : Z) (P : Polynomial X) : Prop where
  map : IsMap ι
  root : P.eval₂ ι θ = 0
  gen : ∀ t : Z, ∃ g : Polynomial X, g.eval₂ ι θ = t
  pts : ∀ (x : X.Pt) (r : PadicAlgCl p), P.eval₂ x.f r = 0 → ∃ z : Z.Pt, z.f.comp ι = x.f ∧ z.f θ = r

theorem exists_quot {E : PField p} (X : Dom E) (P : Polynomial X) (hm : P.Monic) (hd : 0 < P.natDegree)
    (dom : IsDomain (Polynomial X ⧸ Ideal.span {P})) :
    ∃ (Z : Dom E) (ι : X →+* Z) (θ : Z), IsQuot X Z ι θ P ∧ Function.Injective ι ∧ ι.Finite := by
  have : IsDomain (AdjoinRoot P) := dom
  have inj : Function.Injective (AdjoinRoot.of P) :=
    AdjoinRoot.of.injective_of_degree_ne_zero (fun h => hd.ne' (natDegree_eq_of_degree_eq_some h))
  have fin : (AdjoinRoot.of P).Finite := RingHom.finite_algebraMap.2 (Monic.finite_adjoinRoot hm)
  have cnl := CA.isCNL_of_finite_of_isDomain _ fin
  have loc : IsLocalHom (AdjoinRoot.of P) := fin.to_isIntegral.isLocalHom inj
  let _ : Algebra (IntegerSubring₂ E) (AdjoinRoot P) := ((AdjoinRoot.of P).comp (algebraMap (IntegerSubring₂ E) X)).toAlgebra
  have locA : IsLocalHom (algebraMap (IntegerSubring₂ E) (AdjoinRoot P)) := RingHom.isLocalHom_comp _ _
  let Z : Dom E :=
    { R := AdjoinRoot P, dom := this, char := charZero_of_injective_ringHom inj, cnl := cnl, loc := locA,
      fin := DomainFamilyAlgebra.finite_res _ fin, fd := X.fd }
  refine ⟨Z, AdjoinRoot.of P, AdjoinRoot.root P, ⟨⟨fun a => rfl, loc⟩, AdjoinRoot.eval₂_root P, fun t => ?_, fun x r e => ?_⟩, inj, fin⟩
  · obtain ⟨g, hg⟩ := AdjoinRoot.mk_surjective t
    exact ⟨g, ((AdjoinRoot.aeval_eq g).trans hg)⟩
  · obtain ⟨z, hz⟩ := Dom.exists_pt Z (AdjoinRoot.lift x.f r e) fun a => by
      exact (AdjoinRoot.lift_of e).trans (x.lin a)
    exact ⟨z, RingHom.ext fun a => by rw [hz]; exact AdjoinRoot.lift_of e, by rw [hz]; exact AdjoinRoot.lift_root e⟩

variable {E : PField p} {X Z : Dom E} {ι : X →+* Z} {θ : Z} {P : Polynomial X}

theorem IsQuot.down (q : IsQuot X Z ι θ P) (z : Z.Pt) : ∃ x : X.Pt, z.f.comp ι = x.f :=
  (Dom.exists_pt X (z.f.comp ι) fun a => by rw [RingHom.comp_apply, q.map.lin, z.lin]).imp fun _ e => e.symm

theorem exists_supp {B : Type} [CommRing B] [Algebra (IntegerSubring₂ E) B] [FiniteDimensional ℚ_[p] E]
    (c : PadicAlgCl p ⊗[IntegerSubring₂ E] B) : ∃ K ≥ E, FiniteDimensional ℚ_[p] K ∧ ∀ K' ≥ K,
      c ∈ AddSubmonoid.closure {d : PadicAlgCl p ⊗[IntegerSubring₂ E] B | ∃ q ∈ K', ∃ t : B, d = q ⊗ₜ t} := by
  induction c using TensorProduct.induction_on with
  | zero => exact ⟨E, le_rfl, inferInstance, fun _ _ => zero_mem _⟩
  | tmul q t =>
    have : FiniteDimensional ℚ_[p] (IntermediateField.adjoin ℚ_[p] ({q} : Set (PadicAlgCl p))) :=
      IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral q)
    exact ⟨E ⊔ IntermediateField.adjoin ℚ_[p] {q}, le_sup_left, IntermediateField.finiteDimensional_sup _ _,
      fun K' h => AddSubmonoid.subset_closure ⟨q, h (le_sup_right (a := E) (IntermediateField.mem_adjoin_simple_self _ q)), t, rfl⟩⟩
  | add x y hx hy =>
    obtain ⟨K, le, fK, hK⟩ := hx
    obtain ⟨L, le', fL, hL⟩ := hy
    exact ⟨K ⊔ L, le.trans le_sup_left, IntermediateField.finiteDimensional_sup _ _,
      fun K' h => add_mem (hK K' (le_sup_left.trans h)) (hL K' (le_sup_right.trans h))⟩

theorem IsQuot.clear (q : IsQuot X Z ι θ P) {E' : PField p} {X' : Dom E'} {j : X →+* X'}
    {c : PadicAlgCl p ⊗[IntegerSubring₂ E] Z} (hc : c ∈ AddSubmonoid.closure {d | ∃ a ∈ E', ∃ t : Z, d = a ⊗ₜ t}) :
    ∃ (n : ℕ) (F : Polynomial X'), ∀ (z : Z.Pt) (x' : X'.Pt), x'.f.comp j = z.f.comp ι →
      F.eval₂ x'.f (z.f θ) = (p : PadicAlgCl p) ^ n * bar z c := by
  induction hc using AddSubmonoid.closure_induction with
  | mem d hd =>
    obtain ⟨a, ha, t, rfl⟩ := hd
    obtain ⟨g, rfl⟩ := q.gen t
    obtain ⟨n, hn⟩ : ∃ n : ℕ, ‖(p : PadicAlgCl p) ^ n * a‖ ≤ 1 := by
      obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (show (0 : ℝ) < (‖a‖ + 1)⁻¹ by positivity) (DomainFamilyAlgebra.norm_p (p := p))
      refine ⟨n, ?_⟩
      rw [norm_mul, norm_pow]
      have h1 : 0 < ‖a‖ + 1 := by positivity
      have h2 := mul_le_mul hn.le (le_add_of_nonneg_right zero_le_one) (norm_nonneg a) (inv_nonneg.2 h1.le)
      rwa [inv_mul_cancel₀ h1.ne'] at h2
    let a' : IntegerSubring₂ E' := ⟨(p : PadicAlgCl p) ^ n * a, mul_mem (pow_mem (natCast_mem E' p) n) ha, hn⟩
    refine ⟨n, Polynomial.C (algebraMap _ X' a') * g.map j, fun z x' e => ?_⟩
    rw [eval₂_mul, eval₂_C, x'.lin, eval₂_map, e, ← hom_eval₂]
    simp [bar, ptAlg, a', mul_assoc]
    exact Or.inl (Or.inl rfl)
  | zero => exact ⟨0, 0, fun z x' _ => by simp⟩
  | add c d _ _ hc hd =>
    obtain ⟨n, F, hF⟩ := hc
    obtain ⟨m, G, hG⟩ := hd
    refine ⟨n + m, (p : Polynomial X') ^ m * F + (p : Polynomial X') ^ n * G, fun z x' e => ?_⟩
    simp only [eval₂_add, eval₂_mul, eval₂_pow, eval₂_natCast, hF z x' e, hG z x' e, map_add]
    ring

theorem dvd_pow_of_roots {E' : PField p} (X' : Dom E') (P' H : Polynomial X') (hm : P'.Monic)
    (h : ∀ (x : X'.Pt) (r : PadicAlgCl p), P'.eval₂ x.f r = 0 → H.eval₂ x.f r = 0) : P' ∣ H ^ P'.natDegree := by
  refine (modByMonic_eq_zero_iff_dvd hm).1 (Polynomial.ext fun i => ?_)
  rw [coeff_zero]
  refine Dom.dense X' _ fun x _ => ?_
  rw [← coeff_map, map_modByMonic _ hm, (modByMonic_eq_zero_iff_dvd (hm.map _)).2 ?_, coeff_zero]
  have s := IsAlgClosed.splits (P'.map x.f)
  have card : (P'.map x.f).roots.card = P'.natDegree := by
    rw [← hm.natDegree_map x.f]; exact (splits_iff_card_roots.1 s)
  rw [← prod_multiset_X_sub_C_of_monic_of_roots_card_eq (hm.map x.f) (card.trans (hm.natDegree_map x.f).symm),
    Polynomial.map_pow, ← card, ← Multiset.prod_replicate, ← Multiset.map_const']
  refine Multiset.prod_dvd_prod_of_dvd _ _ fun r hr => ?_
  rw [dvd_iff_isRoot, IsRoot, eval_map]
  exact h x r ((eval_map _ _).symm.trans (Polynomial.isRoot_of_mem_roots hr))

theorem IsQuot.geo (q : IsQuot X Z ι θ P) (hm : P.Monic) (geo : GeomIrr X)
    (dom : ∀ (E' : PField p) (X' : Dom E') (j : X →+* X'), IsExt X X' j →
      (∃ N : PField p, FiniteDimensional ℚ_[p] N ∧ Normal ℚ_[p] N ∧ E' = N ⊔ E) → IsDomain (Polynomial X' ⧸ Ideal.span {P.map j})) :
    GeomIrr Z := by
  intro c d hcd
  have := X.fd
  obtain ⟨K, leK, fK, hK⟩ := exists_supp c
  obtain ⟨L, leL, fL, hL⟩ := exists_supp d
  let N : PField p := IntermediateField.normalClosure ℚ_[p] (↥(K ⊔ L)) (PadicAlgCl p)
  let E' : PField p := N ⊔ E
  have hKL : K ⊔ L ≤ E' := (IntermediateField.le_normalClosure _).trans le_sup_left
  obtain ⟨X', j, hj⟩ := exists_ext (E' := E') le_sup_right (IntermediateField.finiteDimensional_sup _ _) X geo
  obtain ⟨n, F, hF⟩ := q.clear (X' := X') (j := j) (hK E' (le_sup_left.trans hKL))
  obtain ⟨m, G, hG⟩ := q.clear (X' := X') (j := j) (hL E' (le_sup_right.trans hKL))
  have := dom E' X' j hj ⟨N, inferInstance, inferInstance, rfl⟩
  have dv := dvd_pow_of_roots X' (P.map j) (F * G) (hm.map j) fun x' r hr => by
    obtain ⟨x, e⟩ := hj.down x'
    rw [eval₂_map, e] at hr
    obtain ⟨z, ez, rfl⟩ := q.pts x r hr
    rw [eval₂_mul, hF z x' (e.trans ez.symm), hG z x' (e.trans ez.symm), mul_mul_mul_comm, hcd, mul_zero]
  have h0 : Ideal.Quotient.mk (Ideal.span {P.map j}) F * Ideal.Quotient.mk _ G = 0 := by
    rw [← map_mul]
    refine eq_zero_of_pow_eq_zero (n := (P.map j).natDegree) ?_
    rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
    exact dv
  have fin {n : ℕ} {F : Polynomial X'} {c : PadicAlgCl p ⊗[IntegerSubring₂ E] Z}
      (hF : ∀ (z : Z.Pt) (x' : X'.Pt), x'.f.comp j = z.f.comp ι → F.eval₂ x'.f (z.f θ) = (p : PadicAlgCl p) ^ n * bar z c)
      (h : Ideal.Quotient.mk (Ideal.span {P.map j}) F = 0) (z : Z.Pt) : bar z c = 0 := by
    obtain ⟨g, rfl⟩ := Ideal.mem_span_singleton.1 (Ideal.Quotient.eq_zero_iff_mem.1 h)
    obtain ⟨x, ex⟩ := q.down z
    obtain ⟨x', e⟩ := hj.up x
    have := hF z x' (e.trans ex.symm)
    rw [eval₂_mul, eval₂_map, e, ← ex, ← hom_eval₂, q.root, map_zero, zero_mul, eq_comm, mul_eq_zero] at this
    exact this.resolve_left (pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out (p := p.Prime)).ne_zero))
  exact (mul_eq_zero.1 h0).imp (fin hF) (fin hG)

end ArtinAllFieldsProofs.IrreducibleScalarExtension
