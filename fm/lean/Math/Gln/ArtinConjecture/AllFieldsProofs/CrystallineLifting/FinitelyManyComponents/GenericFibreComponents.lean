import Gln.ArtinConjecture.AllFields.EveryField.Automorphy.DomainFamilies
import Gln.ArtinConjecture.AllFields.PadicFamilies.GenericFibre.Noetherian

set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 2000000
noncomputable section
namespace ArtinAllFieldsProofs.GenericFibreComponents
open IsLocalRing ArtinAllFields ArtinAllFields.EF.EveryFieldAutomorphy ArtinSoluble ArtinSoluble.L ArtinAllFields.SL

variable {p : ℕ} [Fact p.Prime]

theorem exists_components {E₁ : LocalLiftingRing.Cf p} (fd : FiniteDimensional ℚ_[p] E₁) (R : LocalLiftingRing.CompleteNoetherianLocalAlgebra E₁) (I : Ideal R.R) {ι : Type}
    (x : ι → (R.R →ₐ[LocalLiftingRing.OE E₁] AutomorphyLiftingStatement.Ql p)) (hI : ∀ i, I ≤ RingHom.ker (x i))
    (hle : ∀ i r, ‖x i r‖ ≤ 1) (hlt : ∀ i, ∀ r ∈ maximalIdeal R.R, ‖x i r‖ < 1) :
    ∃ (k : ℕ) (j : Fin k → ι), ∀ i, ∃ l, ∀ E₀ : PField p, FiniteDimensional ℚ_[p] E₀ →
      ∃ E ≥ E₀, ∃ (B : Dom E) (φ : R.R →+* B), IsLocalHom φ ∧ (∀ r ∈ I, φ r = 0) ∧
        (∀ (b : B.Pt) (o : LocalLiftingRing.OE E₁), b.f (φ (algebraMap _ R.R o)) = (o : AutomorphyLiftingStatement.Ql p)) ∧
        ∀ i' ∈ ({i, j l} : Set ι), ∃ b : B.Pt, ∀ r, b.f (φ r) = x i' r := by
  classical
  have := fd
  let alg' : Algebra (PadicHodge.OE E₁) R.R := ((algebraMap (LocalLiftingRing.OE E₁) R.R).comp (RigidGenericFibre.integerRingCopyEquiv E₁).symm.toRingHom).toAlgebra
  have amap : ∀ o : LocalLiftingRing.OE E₁, algebraMap (PadicHodge.OE E₁) R.R (RigidGenericFibre.integerRingCopyEquiv E₁ o) = algebraMap _ R.R o := fun o => rfl
  have := R.complete
  have : CA.IsCNL R.R := {}
  have : Finite (PadicHodge.OE E₁ ⧸ maximalIdeal (PadicHodge.OE E₁)) := inferInstanceAs (Finite (ResidueField (PadicHodge.OE E₁)))
  have : Finite (ResidueField R.R) := by
    refine .of_surjective (Ideal.Quotient.lift (maximalIdeal (PadicHodge.OE E₁)) ((residue R.R).comp (algebraMap (PadicHodge.OE E₁) R.R))
      fun o ho => (residue_eq_zero_iff _).2 (R.lam _ ((RigidGenericFibre.mem_maximalIdeal_integers_iff_norm_lt_one).1 ho))) fun c => ?_
    obtain ⟨r, rfl⟩ := residue_surjective c
    obtain ⟨o, ho⟩ := R.res r
    exact ⟨residue _ (RigidGenericFibre.integerRingCopyEquiv E₁ o), (Ideal.Quotient.eq.2 ho).symm⟩
  let x' : ι → RigidGenericFibre.Pts E₁ R.R := fun i => ⟨(x i).toRingHom, fun o => (x i).commutes ((RigidGenericFibre.integerRingCopyEquiv E₁).symm o)⟩
  let T := RigidGenericFibre.Fn E₁ R.R
  have noeth : IsNoetherianRing T := RigidGenericFibre.isNoetherianRing_fn
  let tf : R.R →+* T := RigidGenericFibre.Aux.toFn E₁ R.R
  have evtf : ∀ i r, RigidGenericFibre.ev (x' i) (tf r) = x i r := fun i r => RigidGenericFibre.Aux.ev_toFn (x' i) r
  let J : Ideal T := I.map tf
  have kerJ : ∀ i, J ≤ RingHom.ker (RigidGenericFibre.ev (x' i)).toRingHom := fun i =>
    Ideal.map_le_iff_le_comap.2 fun r hr => (evtf i r).trans (hI i hr)
  have fin := Ideal.finite_minimalPrimes_of_isNoetherianRing T J
  have kp : ∀ i, (RingHom.ker (RigidGenericFibre.ev (x' i)).toRingHom).IsPrime := fun i => RingHom.ker_isPrime _
  choose P hP hPle using fun i => (Ideal.exists_minimalPrimes_le (kerJ i) : ∃ P ∈ J.minimalPrimes, P ≤ RingHom.ker (RigidGenericFibre.ev (x' i)).toRingHom)
  have : Finite (Set.range P) := (fin.subset (Set.range_subset_iff.2 hP)).to_subtype
  obtain ⟨k, ⟨e⟩⟩ := Finite.exists_equiv_fin (Set.range P)
  choose j hj using fun l => (e.symm l).2
  refine ⟨k, j, fun i => ⟨e ⟨P i, i, rfl⟩, fun E₀ hE₀ => ?_⟩⟩
  have ej : P (j (e ⟨P i, i, rfl⟩)) = P i := by rw [hj, Equiv.symm_apply_apply]
  have := hE₀
  let E : PField p := E₀ ⊔ E₁
  have : FiniteDimensional ℚ_[p] E := IntermediateField.finiteDimensional_sup E₀ E₁
  let Q := T ⧸ P i
  have hPi : (P i).IsPrime := (hP i).1.1
  let q : T →+* Q := Ideal.Quotient.mk (P i)
  let toQ' : R.R →+* Q := q.comp tf
  let : Algebra R.R Q := toQ'.toAlgebra
  let c : IntegerSubring₂ E →+* Q := (q.comp (algebraMap (PadicHodge.Qp p) T)).comp (IntegerSubring₂ E).subtype
  have cR : ∀ a : ℤ_[p], c (DomainFamilyAlgebra.zp E a) = toQ' (algebraMap _ R.R (⟨algebraMap ℤ_[p] (AutomorphyLiftingStatement.Ql p) a,
      LocalLiftingRing.mem_coefficientRing_iff.2 ⟨E₁.algebraMap_mem a, (DomainFamilyAlgebra.norm_algebraMap_padicInt₈ a).trans_le a.2⟩⟩ : LocalLiftingRing.OE E₁)) := fun a =>
    congrArg q (RigidGenericFibre.Aux.toFn_algebraMap (E := E₁) (A := R.R) (RigidGenericFibre.integerRingCopyEquiv E₁ ⟨algebraMap ℤ_[p] (AutomorphyLiftingStatement.Ql p) a, LocalLiftingRing.mem_coefficientRing_iff.2 ⟨E₁.algebraMap_mem a, (DomainFamilyAlgebra.norm_algebraMap_padicInt₈ a).trans_le a.2⟩⟩)).symm
  let algZ : Algebra ℤ_[p] (IntegerSubring₂ E) := (DomainFamilyAlgebra.zp E).toAlgebra
  have : Module.Finite ℤ_[p] (IntegerSubring₂ E) := DomainFamilyAlgebra.finite_padicInt_integers E
  obtain ⟨G, hG⟩ := Module.Finite.fg_top (R := ℤ_[p]) (M := IntegerSubring₂ E)
  let S : Subalgebra R.R Q := Algebra.adjoin R.R (c '' (G : Set (IntegerSubring₂ E)))
  have cmem : ∀ o, c o ∈ S := fun o => by
    refine Submodule.span_induction (p := fun o _ => c o ∈ S) (fun g hg => Algebra.subset_adjoin ⟨g, hg, rfl⟩) ?_ ?_ ?_ (hG.ge (Submodule.mem_top (x := o)))
    · rw [map_zero]; exact S.zero_mem
    · exact fun a b _ _ ha hb => by rw [map_add]; exact S.add_mem ha hb
    · intro a b _ hb
      rw [Algebra.smul_def, map_mul]
      exact S.mul_mem (by rw [show algebraMap ℤ_[p] (IntegerSubring₂ E) a = DomainFamilyAlgebra.zp E a from rfl, cR]; exact S.algebraMap_mem _) hb
  have intG : ∀ g ∈ c '' (G : Set (IntegerSubring₂ E)), IsIntegral R.R g := by
    rintro _ ⟨g, -, rfl⟩
    let u : ℤ_[p] →+* R.R := (algebraMap (LocalLiftingRing.OE E₁) R.R).comp ((algebraMap ℤ_[p] (AutomorphyLiftingStatement.Ql p)).codRestrict (LocalLiftingRing.OE E₁)
      fun a => LocalLiftingRing.mem_coefficientRing_iff.2 ⟨E₁.algebraMap_mem a, (DomainFamilyAlgebra.norm_algebraMap_padicInt₈ a).trans_le a.2⟩)
    exact (Algebra.IsIntegral.isIntegral (R := ℤ_[p]) g).map_of_comp_eq u c (RingHom.ext fun a => (cR a).symm)
  have fS : Module.Finite R.R S := Module.Finite.iff_fg.2 (fg_adjoin_of_finite (G.finite_toSet.image c) intG)
  have := CA.isCNL_of_finite_of_isDomain (algebraMap R.R S) (RingHom.finite_algebraMap.2 fS)
  have : CharZero Q := charZero_of_injective_algebraMap (algebraMap (PadicHodge.Qp p) Q).injective
  have : CharZero S := ⟨fun a b h => Nat.cast_injective (R := Q) (by simpa using congrArg S.val h)⟩
  let algS : Algebra (IntegerSubring₂ E) S := (c.codRestrict S.toSubring cmem).toAlgebra
  have ker : ∀ i', P i' = P i → ∀ t ∈ P i, RigidGenericFibre.ev (x' i') t = 0 := fun i' h t ht => hPle i' (h.symm ▸ ht)
  have hψ : ∀ i', P i' = P i → ∃ ψ : Q →+* AutomorphyLiftingStatement.Ql p, (∀ r, ψ (toQ' r) = x i' r) ∧ ∀ o, ψ (c o) = o.1 := fun i' h =>
    ⟨Ideal.Quotient.lift (P i) (RigidGenericFibre.ev (x' i')).toRingHom (ker i' h),
      fun r => evtf i' r, fun o => (RigidGenericFibre.ev (x' i')).commutes _⟩
  choose ψ ψR ψc using hψ
  have eR : ∀ r, (algebraMap R.R S r : Q) = toQ' r := fun r => rfl
  have ec : ∀ o, (algebraMap (IntegerSubring₂ E) S o : Q) = c o := fun o => rfl
  have ψle : ∀ (i') (h : P i' = P i) (s : S), ‖ψ i' h s.1‖ ≤ 1 := fun i' h s => by
    refine Algebra.adjoin_induction (p := fun a _ => ‖ψ i' h a‖ ≤ 1) ?_ ?_ ?_ ?_ s.2
    · rintro _ ⟨g, -, rfl⟩; rw [ψc i' h]; exact g.2.2
    · intro r; exact (ψR i' h r).symm ▸ hle i' r
    · intro a b _ _ ha hb; rw [map_add]; exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ha hb)
    · intro a b _ _ ha hb; rw [map_mul, norm_mul]; exact mul_le_one₀ ha (norm_nonneg _) hb
  have small : ∀ (i') (h : P i' = P i) (s : S), IsUnit s → ‖ψ i' h s.1‖ = 1 := fun i' h s hs => by
    obtain ⟨t, ht⟩ := hs.exists_right_inv
    refine (ψle i' h s).antisymm ?_
    have := congrArg (fun z : S => ‖ψ i' h z.1‖) ht
    simp only [MulMemClass.coe_mul, OneMemClass.coe_one, map_mul, map_one, norm_mul, norm_one] at this
    exact this.ge.trans (mul_le_of_le_one_right (norm_nonneg _) (ψle i' h t))
  have locS : IsLocalHom (algebraMap R.R S) := ⟨fun r hr => by_contra fun hn =>
    (hlt i r hn).ne (by have h1 := small i rfl (algebraMap R.R S r) hr; rw [eR, ψR] at h1; exact h1)⟩
  have : Finite (ResidueField S) := DomainFamilyAlgebra.finite_res (algebraMap R.R S) (RingHom.finite_algebraMap.2 fS)
  have : IsLocalHom (algebraMap (IntegerSubring₂ E) S) := ⟨fun o ho => by_contra fun hn =>
    (IntegerSubring₂.not_isUnit.1 hn).ne (by have h1 := small i rfl (algebraMap (IntegerSubring₂ E) S o) ho; rw [ec, ψc] at h1; exact h1)⟩
  let B : Dom E := { R := S, fd := inferInstance }
  refine ⟨E, le_sup_left, B, algebraMap R.R S, locS, fun r hr => Subtype.ext ?_, fun b o => ?_, fun i' hi' => ?_⟩
  · exact Ideal.Quotient.eq_zero_iff_mem.2 ((hP i).1.2 (Ideal.mem_map_of_mem tf hr))
  · have h : (algebraMap R.R S (algebraMap _ R.R o)) = algebraMap (IntegerSubring₂ E) S ⟨o.val, le_sup_right (b := E₁) (LocalLiftingRing.mem_coefficientRing_iff.1 o.2).1, (LocalLiftingRing.mem_coefficientRing_iff.1 o.2).2⟩ :=
      Subtype.ext (congrArg q ((congrArg tf (amap o).symm).trans (RigidGenericFibre.Aux.toFn_algebraMap (E := E₁) (A := R.R) _)))
    rw [h]; exact b.lin _
  · have h : P i' = P i := by
      rcases hi' with rfl | rfl
      · rfl
      · exact ej
    let g : S →ₐ[IntegerSubring₂ E] AutomorphyLiftingStatement.Ql p := ⟨(ψ i' h).comp S.val.toRingHom, fun o => (congrArg (ψ i' h) (ec o)).trans (ψc i' h o)⟩
    exact ⟨B.ptOf g, fun r => (congrArg (ψ i' h) (eR r)).trans (ψR i' h r)⟩

end ArtinAllFieldsProofs.GenericFibreComponents
