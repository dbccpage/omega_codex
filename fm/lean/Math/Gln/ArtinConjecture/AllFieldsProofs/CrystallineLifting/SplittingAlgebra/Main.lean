import Gln.ArtinConjecture.AllFieldsProofs.DeformationComponents.Statements.Families
import Gln.ArtinConjecture.AllFields.EveryField.Automorphy.DomainFamilies
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.CrystallinePath.L7Split
open ArtinAllFields.EF ArtinAllFields.EF.EveryFieldAutomorphy ArtinSoluble ArtinSoluble.L
variable {p : ℕ} [Fact p.Prime]

theorem roots_prod_fin {K : Type} [CommRing K] [IsDomain K] {ι : Type} [Fintype ι] (α : ι → K) :
    (∏ i, (Polynomial.X - Polynomial.C (α i))).roots = Finset.univ.val.map α := by
  rw [Finset.prod_eq_multiset_prod, ← Polynomial.roots_multiset_prod_X_sub_C (Finset.univ.val.map α), Multiset.map_map]
  rfl

theorem exists_list {K : Type} {m : ℕ} [NeZero m] (s : Multiset K) (hs : s.card = m) (a : K) (ha : a ∈ s) :
    ∃ β : Fin m → K, Finset.univ.val.map β = s ∧ β 0 = a := by
  classical
  obtain ⟨l, hl⟩ : ∃ l : List K, (l : Multiset K) = s.erase a := ⟨_, Multiset.coe_toList _⟩
  have hs' : ((a :: l : List K) : Multiset K) = s := by rw [← Multiset.cons_coe, hl, Multiset.cons_erase ha]
  have hlen : (a :: l).length = m := by rw [← hs, ← hs']; rfl
  subst hlen
  exact ⟨(a :: l).get, by rw [Fin.univ_val_map, List.ofFn_get, hs'], rfl⟩

theorem exists_perm {K ι : Type} [Fintype ι] (a b : ι → K) (h : Finset.univ.val.map a = Finset.univ.val.map b)
    (i₀ : ι) (h₀ : a i₀ = b i₀) : ∃ σ : Equiv.Perm ι, σ i₀ = i₀ ∧ ∀ i, a (σ i) = b i := by
  classical
  have hc (c : K) : Fintype.card {i // b i = c} = Fintype.card {i // a i = c} := by
    have hh := congrArg (Multiset.count c) h
    simp only [Multiset.count_map] at hh
    simp only [Fintype.card_subtype, Finset.card_def, Finset.filter_val]
    simpa [eq_comm] using hh.symm
  let e : ι ≃ ι := Equiv.ofFiberEquiv fun c => Fintype.equivOfCardEq (hc c)
  have he (i : ι) : a (e i) = b i := Equiv.ofFiberEquiv_map _ i
  refine ⟨e.trans (Equiv.swap (e i₀) i₀), by simp, fun i => ?_⟩
  rw [← he i, Equiv.trans_apply]
  rcases eq_or_ne (e i) (e i₀) with hi | hi
  · rw [hi, Equiv.swap_apply_left, he, h₀]
  · rcases eq_or_ne (e i) i₀ with hj | hj
    · rw [hj, Equiv.swap_apply_right, he, h₀]
    · rw [Equiv.swap_apply_of_ne_of_ne hi hj]

section fin
variable {E : PField p} (Y : Dom E) {L : Type} [CommRing L] [IsDomain L] [Algebra Y L] (A : Subalgebra Y L)

omit [IsDomain L] in
theorem alg_injective (hL : Function.Injective (algebraMap Y L)) : Function.Injective (algebraMap Y A) :=
  fun _ _ h => hL (congrArg Subtype.val h)

theorem exists_dom (hL : Function.Injective (algebraMap Y L)) (hf : Module.Finite Y A) :
    ∃ (N : Dom E) (e : A ≃+* N), IsMap (e.toRingHom.comp (algebraMap Y A)) ∧
      ∀ y : Y.Pt, ∃ n : N.Pt, n.f.comp (e.toRingHom.comp (algebraMap Y A)) = y.f := by
  have inj := alg_injective Y A hL
  have hfin : (algebraMap Y A).Finite := RingHom.finite_algebraMap.2 hf
  have hc : CA.IsCNL A := CA.isCNL_of_finite_of_isDomain _ hfin
  have hch : CharZero A := charZero_of_injective_ringHom (f := algebraMap Y A) inj
  have hint : Algebra.IsIntegral Y A := Algebra.IsIntegral.of_finite _ _
  have hloc : IsLocalHom (algebraMap Y A) :=
    RingHom.IsIntegral.isLocalHom (Algebra.IsIntegral.isIntegral) inj
  have hres : Finite (IsLocalRing.ResidueField A) := DomainFamilyAlgebra.finite_res _ hfin
  let algA : Algebra (IntegerSubring₂ E) A := ((algebraMap Y A).comp (algebraMap (IntegerSubring₂ E) Y)).toAlgebra
  have hl : IsLocalHom (algebraMap (IntegerSubring₂ E) A) := RingHom.isLocalHom_comp (algebraMap Y A) (algebraMap (IntegerSubring₂ E) Y)
  let N : Dom E := { R := A, fd := Y.fd }
  refine ⟨N, RingEquiv.refl _, ⟨fun a => rfl, hloc⟩, fun y => ?_⟩
  obtain ⟨g, hg⟩ := DomainFamilyAlgebra.exists_extend inj y.f
  obtain ⟨n, hn⟩ := N.exists_pt g fun a => (hg _).trans (y.lin a)
  exact ⟨n, RingHom.ext fun a => by rw [hn]; exact hg a⟩

end fin

theorem main {E E₀ : PField p} (X : Dom E₀) (Y : Dom E) {I : Type} [Finite I] {m : ℕ} [NeZero m]
    (P : Polynomial X) (g : I → X →+* Y) (θ : I → Y) (hP : P.Monic) (hθ : ∀ u, P.eval₂ (g u) (θ u) = 0)
    (y' : Y.Pt) (r : I → Fin m → PadicAlgCl p)
    (hr : ∀ u, P.map (y'.f.comp (g u)) = ∏ i, (Polynomial.X - Polynomial.C (r u i))) (hr0 : ∀ u, y'.f (θ u) = r u 0) :
    ∃ (N : Dom E) (h₀ : Y →+* N) (γ : I → Fin m → N) (n' : N.Pt),
      IsMap h₀ ∧ Function.Injective h₀ ∧ h₀.Finite ∧
      (∀ u, P.map (h₀.comp (g u)) = ∏ i, (Polynomial.X - Polynomial.C (γ u i))) ∧ (∀ u, γ u 0 = h₀ (θ u)) ∧
      n'.f.comp h₀ = y'.f ∧ (∀ u i, n'.f (γ u i) = r u i) ∧ ∀ y : Y.Pt, ∃ n : N.Pt, n.f.comp h₀ = y.f := by
  classical
  let L := AlgebraicClosure (FractionRing Y)
  let j : Y →+* L := algebraMap Y L
  have hj : Function.Injective j := by
    rw [show j = (algebraMap (FractionRing Y) L).comp (algebraMap Y (FractionRing Y)) from IsScalarTower.algebraMap_eq _ _ _]
    exact (algebraMap (FractionRing Y) L).injective.comp (IsFractionRing.injective Y (FractionRing Y))
  have hdeg (u : I) : P.natDegree = m := by
    rw [← hP.natDegree_map (y'.f.comp (g u)), hr u, Polynomial.natDegree_finsetProd_X_sub_C_eq_card, Finset.card_univ,
      Fintype.card_fin]
  have hsp (u : I) : (P.map (j.comp (g u))).roots.card = m := by
    rw [IsAlgClosed.card_roots_eq_natDegree, hP.natDegree_map, hdeg u]
  have hθm (u : I) : j (θ u) ∈ (P.map (j.comp (g u))).roots := by
    rw [Polynomial.mem_roots (hP.map _).ne_zero, Polynomial.IsRoot, Polynomial.eval_map, ← Polynomial.hom_eval₂, hθ u, map_zero]
  choose β hβ hβ0 using fun u => exists_list _ (hsp u) _ (hθm u)
  have hfac (u : I) : P.map (j.comp (g u)) = ∏ i, (Polynomial.X - Polynomial.C (β u i)) := by
    rw [(IsAlgClosed.splits (P.map (j.comp (g u)))).eq_prod_roots_of_monic (hP.map _), ← hβ u, Multiset.map_map,
      Finset.prod_eq_multiset_prod]
    rfl
  let S : Set L := Set.range fun x : I × Fin m => β x.1 x.2
  let A : Subalgebra Y L := Algebra.adjoin Y S
  have hS : ∀ x ∈ S, IsIntegral Y x := by
    rintro _ ⟨⟨u, i⟩, rfl⟩
    refine ⟨P.map (g u), hP.map _, ?_⟩
    show Polynomial.eval₂ j (β u i) (P.map (g u)) = 0
    rw [Polynomial.eval₂_map, ← Polynomial.eval_map, hfac u, Polynomial.eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
  have hA : Module.Finite Y A :=
    Module.Finite.iff_fg.2 (fg_adjoin_of_finite (Set.finite_range _) hS)
  let γ' : I → Fin m → A := fun u i => ⟨β u i, Algebra.subset_adjoin ⟨(u, i), rfl⟩⟩
  have hγ (u : I) : P.map ((algebraMap Y A).comp (g u)) = ∏ i, (Polynomial.X - Polynomial.C (γ' u i)) := by
    refine Polynomial.map_injective A.val.toRingHom Subtype.val_injective ?_
    rw [Polynomial.map_map, Polynomial.map_prod]
    simp only [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
    exact hfac u
  obtain ⟨N, e, hm, hpts⟩ := exists_dom Y A hj hA
  obtain ⟨n', hn'⟩ := hpts y'
  have hN (u : I) : P.map ((e.toRingHom.comp (algebraMap Y A)).comp (g u)) =
      ∏ i, (Polynomial.X - Polynomial.C (e (γ' u i))) := by
    rw [RingHom.comp_assoc, ← Polynomial.map_map, hγ u, Polynomial.map_prod]
    simp
  have hmult (u : I) : Finset.univ.val.map (fun i => n'.f (e (γ' u i))) = Finset.univ.val.map (r u) := by
    rw [← roots_prod_fin, ← roots_prod_fin, ← hr u, ← hn', RingHom.comp_assoc, ← Polynomial.map_map, hN u,
      Polynomial.map_prod]
    simp
  have hθN (u : I) : e (γ' u 0) = e.toRingHom.comp (algebraMap Y A) (θ u) :=
    congrArg e (Subtype.ext (hβ0 u))
  choose σ hσ0 hσ using fun u => exists_perm _ _ (hmult u) 0 (by rw [hθN u, ← hr0 u, ← hn']; rfl)
  refine ⟨N, e.toRingHom.comp (algebraMap Y A), fun u i => e (γ' u (σ u i)), n', hm,
    e.injective.comp (alg_injective Y A hj),
    (RingHom.Finite.of_surjective e.toRingHom e.surjective).comp (RingHom.finite_algebraMap.2 hA),
    fun u => ?_, fun u => by show e (γ' u (σ u 0)) = _; rw [hσ0 u]; exact hθN u, hn', hσ, hpts⟩
  rw [hN u]
  exact (Equiv.prod_comp (σ u) fun i => Polynomial.X - Polynomial.C (e (γ' u i))).symm

end ArtinAllFieldsProofs.CrystallinePath.L7Split
