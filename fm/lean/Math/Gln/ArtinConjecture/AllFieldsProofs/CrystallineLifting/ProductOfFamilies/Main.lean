import Gln.ArtinConjecture.AllFieldsProofs.DeformationComponents.Statements.Component
import Gln.ArtinConjecture.AllFields.EveryField.Automorphy.DomainFamilies
import Gln.Functoriality.SmallRank.Algebra.PatchingAlgebra.IrreducibleProducts
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.ProductOfFamilies
open ArtinAllFields.EF ArtinAllFields.EF.EveryFieldAutomorphy ArtinSoluble ArtinSoluble.L CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing LocalLiftingRing.A
open scoped TensorProduct
open IsLocalRing (maximalIdeal)
variable {p : ℕ} [Fact p.Prime] {E : PField p}

def toI (E : PField p) : OE E →+* IntegerSubring₂ E where
  toFun o := ⟨o.1, mem_coefficientRing_iff.1 o.2⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

def ofI (E : PField p) : IntegerSubring₂ E →+* OE E where
  toFun a := ⟨a.1, mem_coefficientRing_iff.2 a.2⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

theorem nonempty_pt (X : Dom E) : Nonempty X.Pt := by
  by_contra h
  exact one_ne_zero (X.dense 1 fun b _ => absurd ⟨b⟩ h)

section res
open Polynomial
theorem residue_eq (X : Dom E) (hX : ArtinAllFieldsProofs.CrystallinePath.GeomIrr X) (a : X) :
    ∃ o : IntegerSubring₂ E, a - algebraMap _ X o ∈ maximalIdeal X := by
  classical
  obtain ⟨b⟩ := nonempty_pt X
  let k := IsLocalRing.ResidueField X
  let _ := Fintype.ofFinite k
  set Q := Fintype.card k
  have hQ : 1 < Q := Fintype.one_lt_card
  have hQm : (Q : X) ∈ maximalIdeal X := by
    rw [← IsLocalRing.residue_eq_zero_iff, map_natCast]
    exact Nat.cast_card_eq_zero k
  have mon : (Polynomial.X ^ Q - Polynomial.X : X.R[X]).Monic := monic_X_pow_sub (by simpa using hQ)
  obtain ⟨t, ht, hta⟩ := HenselianRing.is_henselian (I := maximalIdeal X) _ mon a
    (by
      rw [← IsLocalRing.residue_eq_zero_iff]
      simp [FiniteField.pow_card, Q, k])
    (IsUnit.map _ (by
      by_contra h
      have h1 := (IsLocalRing.mem_maximalIdeal _).2 h
      simp [derivative_X_pow, derivative_sub] at h1
      exact (IsLocalRing.maximalIdeal.isMaximal X.R).ne_top ((Ideal.eq_top_iff_one _).2
        (by simpa using sub_mem (Ideal.mul_mem_right (a ^ (Q - 1)) _ hQm) h1))))
  set S := (Polynomial.X ^ Q - Polynomial.X : (PadicAlgCl p)[X]).roots.toFinset with hS
  have root : ∀ b' : X.Pt, b'.f t ∈ S := fun b' => by
    have h0 : t ^ Q - t = 0 := by simpa [Polynomial.IsRoot.def] using ht
    have h1 := congrArg b'.f h0
    rw [map_sub, map_pow, map_zero] at h1
    rw [hS, Multiset.mem_toFinset, mem_roots (FiniteField.X_pow_card_sub_X_ne_zero _ hQ)]
    simpa [Polynomial.IsRoot.def] using h1
  let c : PadicAlgCl p ⊗[IntegerSubring₂ E] X := 1 ⊗ₜ t - b.f t ⊗ₜ 1
  let d : PadicAlgCl p ⊗[IntegerSubring₂ E] X := ∏ s ∈ S.erase (b.f t), (1 ⊗ₜ t - s ⊗ₜ 1)
  have bc : ∀ (b' : X.Pt) (s : PadicAlgCl p), ArtinAllFieldsProofs.CrystallinePath.bar b' (1 ⊗ₜ t - s ⊗ₜ 1) = b'.f t - s :=
    fun b' s => by simp [ArtinAllFieldsProofs.CrystallinePath.bar, ArtinAllFieldsProofs.CrystallinePath.ptAlg]; rfl
  have all : ∀ b' : X.Pt, b'.f t = b.f t := by
    refine fun b' => sub_eq_zero.1 ((bc b' _).symm.trans ((hX c d fun b'' => ?_).resolve_right (fun h => ?_) b'))
    · by_cases e : b''.f t = b.f t
      · simp [c, bc, e]
      · refine mul_eq_zero_of_right _ ?_
        simp only [d, map_prod, bc]
        exact Finset.prod_eq_zero (Finset.mem_erase.2 ⟨e, root b''⟩) (sub_self _)
    · have h' := h b
      simp only [d, map_prod, bc, Finset.prod_eq_zero_iff] at h'
      obtain ⟨s, hs, e⟩ := h'
      exact (Finset.mem_erase.1 hs).1 (sub_eq_zero.1 e).symm
  have mem : b.f t ∈ E := by
    refine (InfiniteGalois.fixedField_fixingSubgroup E).le ?_
    rintro ⟨σ, hσ⟩
    obtain ⟨b', e⟩ := X.exists_pt (σ.toAlgHom.toRingHom.comp b.f) fun o => by
      show σ (b.f (algebraMap _ X.R o)) = o
      rw [b.lin]
      exact (IntermediateField.mem_fixingSubgroup_iff E σ).1 hσ _ o.2.1
    have := all b'
    rw [e] at this
    exact this
  refine ⟨⟨b.f t, mem, b.le t⟩, ?_⟩
  have h1 : t - algebraMap _ X.R (⟨b.f t, mem, b.le t⟩ : IntegerSubring₂ E) ∈ maximalIdeal X :=
    (IsLocalRing.mem_maximalIdeal _).2 fun hu => (hu.map b.f).ne_zero (by rw [map_sub, b.lin, sub_self])
  convert sub_mem h1 hta using 1
  ring
end res

def cn (X : Dom E) (hX : ArtinAllFieldsProofs.CrystallinePath.GeomIrr X) : CompleteNoetherianLocalAlgebra E :=
  { R := X.R
    alg := ((algebraMap (IntegerSubring₂ E) X).comp (toI E)).toAlgebra
    complete := inferInstance
    lam := fun o ho => (IsLocalRing.mem_maximalIdeal _).2
      ((map_mem_nonunits_iff (algebraMap (IntegerSubring₂ E) X) _).2 (IntegerSubring₂.not_isUnit.2 (show ‖(toI E o).1‖ < 1 from ho)))
    res := fun r => by
      obtain ⟨o, ho⟩ := residue_eq X hX r
      exact ⟨ofI E o, ho⟩ }

section pts
variable {X : Dom E} (hX : ArtinAllFieldsProofs.CrystallinePath.GeomIrr X)

def toP (b : X.Pt) : PolarisedDeformation.Pt (cn X hX) := ⟨b.f, fun o => b.lin (toI E o)⟩

theorem toPoint_surjective (x : PolarisedDeformation.Pt (cn X hX)) : ∃ b : X.Pt, toP hX b = x := by
  obtain ⟨b, e⟩ := X.exists_pt (x : (cn X hX).R →+* Ql p) fun a => x.commutes (ofI E a)
  exact ⟨b, AlgHom.coe_ringHom_injective e⟩

theorem bar_conv (c : Ql p ⊗[OE E] (cn X hX).R) : ∃ c' : PadicAlgCl p ⊗[IntegerSubring₂ E] X.R,
    ∀ b : X.Pt, ArtinAllFieldsProofs.CrystallinePath.bar b c' = LocalLiftingRing.bar (toP hX b) c := by
  induction c with
  | zero => exact ⟨0, fun b => by simp⟩
  | tmul a r => exact ⟨a ⊗ₜ[IntegerSubring₂ E] (show X.R from r), fun b => by rw [PolarisedDeformation.ca2.bar_tmul]; simp [ArtinAllFieldsProofs.CrystallinePath.bar, toP]; rfl⟩
  | add c d hc hd =>
    obtain ⟨c', hc⟩ := hc
    obtain ⟨d', hd⟩ := hd
    exact ⟨c' + d', fun b => by simp [hc, hd]⟩

theorem geometricallyIrreducible_univ : PolarisedDeformation.IsGeometricallyIrreducibleSet (cn X hX) Set.univ := by
  refine ⟨(nonempty_pt X).elim fun b => ⟨toP hX b, trivial⟩, fun c d h => ?_⟩
  obtain ⟨c', hc⟩ := bar_conv hX c
  obtain ⟨d', hd⟩ := bar_conv hX d
  refine (hX c' d' fun b => by rw [hc, hd]; exact h _ trivial).imp (fun e x _ => ?_) (fun e x _ => ?_) <;>
    obtain ⟨b, rfl⟩ := toPoint_surjective hX x
  · rw [← hc]; exact e b
  · rw [← hd]; exact e b
end pts

section dense
attribute [local instance] Algebra.TensorProduct.rightAlgebra
open Polynomial
theorem dense_bar {A : CompleteNoetherianLocalAlgebra E} (hA : PolarisedDeformation.IsGeometricallyIrreducibleSet A Set.univ) (W : Set (PolarisedDeformation.Pt A))
    (hW : ∀ r : A.R, (∀ x ∈ W, x r = 0) → r = 0)
    (c : Ql p ⊗[OE E] A.R) (y : PolarisedDeformation.Pt A) (hy : LocalLiftingRing.bar y c ≠ 0) : ∃ y' ∈ W, LocalLiftingRing.bar y' c ≠ 0 := by
  by_contra! H
  obtain ⟨k, q, hq, h0⟩ := exists_isIntegral_prime_pow_mul A c
  set e := (p : Ql p ⊗[OE E] A.R) ^ k * c with he
  have hW' : ∀ x ∈ W, LocalLiftingRing.bar x e = 0 := fun x hx => by rw [he, map_mul, H x hx, mul_zero]
  have hy' : LocalLiftingRing.bar y e ≠ 0 := by
    rw [he, map_mul, map_pow, map_natCast]
    exact mul_ne_zero (pow_ne_zero _ (l_ne (l := p))) hy
  have ev : ∀ (x : PolarisedDeformation.Pt A) (r : A.R), LocalLiftingRing.bar x (algebraMap A.R _ r) = x r := fun x r => by
    show LocalLiftingRing.bar x ((1 : Ql p) ⊗ₜ r) = _
    rw [PolarisedDeformation.ca2.bar_tmul, one_mul]
  suffices ∀ (n : ℕ) (q : A.R[X]), q.Monic → q.natDegree = n →
      (∀ x : PolarisedDeformation.Pt A, LocalLiftingRing.bar x (q.eval₂ (algebraMap A.R _) e) = 0) → False from
    this _ q hq rfl fun x => by rw [h0, map_zero]
  intro n
  induction n with
  | zero =>
    intro q hq hn h
    have := h y
    rw [hq.natDegree_eq_zero.1 hn, eval₂_one, map_one] at this
    exact one_ne_zero this
  | succ n ih =>
    intro q hq hn h
    have h' : ∀ x : PolarisedDeformation.Pt A,
        LocalLiftingRing.bar x e * LocalLiftingRing.bar x (q.divX.eval₂ (algebraMap A.R _) e) + x (q.coeff 0) = 0 := fun x => by
      have := h x
      rw [← X_mul_divX_add q, eval₂_add, eval₂_mul, eval₂_X, eval₂_C, map_add, map_mul, ev] at this
      exact this
    have h00 : q.coeff 0 = 0 := hW _ fun x hx => by simpa [hW' x hx] using h' x
    obtain h1 | h1 := hA.2 e (q.divX.eval₂ (algebraMap A.R _) e) fun x _ => by simpa [h00] using h' x
    · exact hy' (h1 y trivial)
    · refine ih q.divX ?_ (by rw [natDegree_divX_eq_natDegree_tsub_one, hn]; simp) fun x => h1 x trivial
      rw [Monic, leadingCoeff, natDegree_divX_eq_natDegree_tsub_one, coeff_divX, hn]
      simpa [hn] using hq.coeff_natDegree
end dense

theorem main {E : PField p} (X : Dom E) (hX : ArtinAllFieldsProofs.CrystallinePath.GeomIrr X) (I : Type) [Finite I] :
    ∃ (Y : Dom E) (f : I → X →+* Y), (∀ u, ArtinAllFieldsProofs.CrystallinePath.IsMap (f u)) ∧
      (∀ x : I → X.Pt, ∃ y : Y.Pt, ∀ u, y.f.comp (f u) = (x u).f) ∧
      (∀ y y' : Y.Pt, (∀ u, y.f.comp (f u) = y'.f.comp (f u)) → y = y') ∧
      ∀ Z : X.Pt → Prop, X.Dense Z → Y.Dense fun y => ∀ u, ∃ x : X.Pt, x.f = y.f.comp (f u) ∧ Z x := by
  have fd := X.fd
  let _ := Fintype.ofFinite I
  obtain ⟨R, f, x, h⟩ := (PolarisedDeformation.C.cop p E I (fun _ => cn X hX) 0 fd).1
  have pts := (PolarisedDeformation.ca2.maximalIdeal_le_and_existsUnique_point fd h).2
  have hR : PolarisedDeformation.IsGeometricallyIrreducibleSet R Set.univ := by
    simpa using PolarisedDeformation.ca2.prod_irr fd h (Z := fun _ => Set.univ) fun _ => geometricallyIrreducible_univ hX
  let P := PolarisedDeformation.van R Set.univ
  obtain ⟨hP, -⟩ : P.IsPrime ∧ (p : R.R) ∉ P := PolarisedDeformation.ca2.van_prime hR
  let π : R.R →+* R.R ⧸ P := Ideal.Quotient.mk P
  have hπ : Function.Surjective π := Ideal.Quotient.mk_surjective
  let desc : PolarisedDeformation.Pt R → (R.R ⧸ P →+* Ql p) := fun z =>
    Ideal.Quotient.lift P (z : R.R →+* Ql p) fun r hr => PolarisedDeformation.ca2.mem_van.1 hr z trivial
  have : Nontrivial (R.R ⧸ P) := Ideal.Quotient.nontrivial_iff.2 hP.ne_top
  have : IsAdicComplete (maximalIdeal R.R) R.R := R.complete
  have : CA.IsCNL R.R := {}
  have : CA.IsCNL (R.R ⧸ P) := CA.isCNL_of_surjective_of_nontrivial π hπ
  have : IsLocalHom π := IsLocalHom.of_surjective π hπ
  have : IsDomain (R.R ⧸ P) := Ideal.Quotient.isDomain P
  obtain ⟨z₀, -⟩ := hR.1
  have : CharZero (R.R ⧸ P) := (desc z₀).charZero
  let j : IntegerSubring₂ E →+* R.R ⧸ P := π.comp ((algebraMap (OE E) R.R).comp (ofI E))
  have hj : IsLocalHom j := ⟨fun a ha => by_contra fun hu =>
    (IsLocalRing.mem_maximalIdeal _).1 (R.lam (ofI E a) (IntegerSubring₂.not_isUnit.1 hu)) (IsUnit.of_map π _ ha)⟩
  have : Finite (IsLocalRing.ResidueField (R.R ⧸ P)) := by
    refine .of_surjective (IsLocalRing.ResidueField.map j) fun r => ?_
    obtain ⟨r, rfl⟩ := IsLocalRing.residue_surjective r
    obtain ⟨r, rfl⟩ := hπ r
    obtain ⟨o, ho⟩ := R.res r
    refine ⟨IsLocalRing.residue _ (toI E o), ?_⟩
    rw [IsLocalRing.ResidueField.map_residue, ← sub_eq_zero, ← map_sub, IsLocalRing.residue_eq_zero_iff]
    show π (algebraMap (OE E) R.R o) - π r ∈ _
    rw [← neg_sub, neg_mem_iff, ← map_sub]
    exact map_nonunit π _ ho
  let Y : Dom E := { R := R.R ⧸ P, alg := j.toAlgebra, loc := hj, fd := fd }
  let g : I → X.R →+* Y.R := fun u => π.comp (f u : (cn X hX).R →+* R.R)
  let back : Y.Pt → PolarisedDeformation.Pt R := fun y => ⟨y.f.comp π, fun o => y.lin (toI E o)⟩
  have fwd : ∀ z : PolarisedDeformation.Pt R, ∃ y : Y.Pt, back y = z := fun z => by
    obtain ⟨y, hy⟩ := Y.exists_pt (desc z) fun a => z.commutes (ofI E a)
    exact ⟨y, AlgHom.ext fun r => RingHom.congr_fun hy (π r)⟩
  have eval : ∀ (y : Y.Pt) u (a : X.R), y.f (g u a) = (back y).comp (f u) a := fun _ _ _ => rfl
  refine ⟨Y, g, fun u => ⟨fun a => congrArg π ((f u).commutes (ofI E a)), ⟨fun a ha => ?_⟩⟩, fun x => ?_,
    fun y y' e => ?_, fun Z hZ a ha => ?_⟩
  · by_contra hu
    exact (IsLocalRing.mem_maximalIdeal _).1
      (map_max (R := cn X hX) (f u) ((IsLocalRing.mem_maximalIdeal _).2 hu)) (IsUnit.of_map π _ ha)
  · obtain ⟨z, hz, -⟩ := pts fun u => toP hX (x u)
    obtain ⟨y, rfl⟩ := fwd z
    exact ⟨y, fun u => RingHom.ext fun a => AlgHom.congr_fun (hz u) a⟩
  · have h1 : back y = back y' :=
      (pts fun u => (back y').comp (f u)).unique (fun u => AlgHom.ext fun a => RingHom.congr_fun (e u) a) fun u => rfl
    exact Dom.Pt.ext (RingHom.cancel_right hπ |>.1 (congrArg AlgHom.toRingHom h1))
  · obtain ⟨r, rfl⟩ := hπ a
    refine Ideal.Quotient.eq_zero_iff_mem.2 (PolarisedDeformation.ca2.mem_van.2 fun z _ => by_contra fun hz => ?_)
    obtain ⟨z', h1, h2⟩ := PolarisedDeformation.ca2.prod_dense fd h (fun _ => toP hX '' {b | Z b})
      (fun _ c y hy => dense_bar (geometricallyIrreducible_univ hX) (toP hX '' {b | Z b})
        (fun (r : X.R) hr => hZ r fun b hb => hr _ ⟨b, hb, rfl⟩) c y hy)
      (1 ⊗ₜ r) z (by rwa [PolarisedDeformation.ca2.bar_tmul, one_mul])
    obtain ⟨y, rfl⟩ := fwd z'
    refine h2 ?_
    rw [PolarisedDeformation.ca2.bar_tmul, one_mul]
    exact ha y fun u => by
      obtain ⟨b, hb, e⟩ := h1 u
      exact ⟨b, RingHom.ext fun a => AlgHom.congr_fun e a, hb⟩

end ArtinAllFieldsProofs.ProductOfFamilies
