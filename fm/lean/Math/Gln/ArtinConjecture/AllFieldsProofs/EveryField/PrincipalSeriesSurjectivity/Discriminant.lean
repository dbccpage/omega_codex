import Gln.ArtinConjecture.AllFieldsProofs.EveryField.PrincipalSeriesSurjectivity.Torus
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
noncomputable section
open scoped Classical
namespace ArtinAllFieldsProofs.PrincipalSeriesSurjectivity
open CategoryTheory _root_.ArtinAllFields.EF.Sh _root_.ArtinAllFields.Cx _root_.ArtinAllFields.Cx.Lc _root_.ArtinAllFieldsProofs.ChartPrincipalSeriesMap Topology

variable {p N : ℕ} [Fact p.Prime] {K R ι : Type} [Fintype ι] [Field K] [NumberField K] [CommRing R] [Algebra ℤ_[p] R]
  {g : ι → Gen K} {η : ι → Polynomial R} {I : Ideal R} (X : Side p K) {δ : Fin N → (Af K)ˣ →* Rˣ}

theorem localMatrix_diag_eq_localDiag (v : Pl K) (t : Fin N → (Af K)ˣ) : evG v (ArtinAllFields.Cx.diag t) = ArtinAllFields.Loc.diag fun i => evU v (t i) :=
  ArtinAllFields.Top.PrincipalSeries₂.cmp_diag t

theorem supp_part (T' : Set (Pl K)) (x : GA K N) : SuppIn T' (part T' x) := fun v hv => by rw [evalGL_part, if_neg hv]

def PermutationAtPrime (g : ι → Gen K) (j : ι) (σ : Equiv.Perm (Fin N)) : GA K N := part {(g j).w} (adelicPermMatrix N σ)

def UniformiserMonomialAtPrime (g : ι → Gen K) (j : ι) (m : Fin N → ℕ) : GA K N := loc g j (ArtinAllFields.Loc.diag fun i => evU (g j).w (g j).ϖ ^ m i)

theorem suppIn_singleton_Pw (j : ι) (σ : Equiv.Perm (Fin N)) : SuppIn {(g j).w} (PermutationAtPrime g j σ) := supp_part _ _

theorem suppIn_singleton_Dm (j : ι) (m : Fin N → ℕ) : SuppIn {(g j).w} (UniformiserMonomialAtPrime g j m) := loc_supp j _

theorem localMatrix_adelicPermMatrix_eq_perm_inv (v : Pl K) (σ : Equiv.Perm (Fin N)) : evG v (adelicPermMatrix N σ) = ArtinAllFields.Loc.perm σ⁻¹ := by
  refine Units.ext (Matrix.ext fun a b => ?_)
  rw [ArtinAllFields.Loc.IwahoriSchwartzHecke.perm_val]
  change ev v (Equiv.Perm.permMatrix (Af K) σ a b) = _
  simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.eq_symm_apply, apply_ite (ev v), eq_comm]

theorem weylAtPrime_eq_loc_perm_inv (j : ι) (σ : Equiv.Perm (Fin N)) : PermutationAtPrime g j σ = loc g j (ArtinAllFields.Loc.perm σ⁻¹) := by
  rw [eq_loc (suppIn_singleton_Pw (g := g) j σ), PermutationAtPrime, evalGL_part, if_pos (Set.mem_singleton _), localMatrix_adelicPermMatrix_eq_perm_inv]

variable (hc : IsChart p g η I) (hd : ∀ i a, (δ i a : R) - 1 ∈ I) (j : ι)
include hc

theorem mono_perm (σ : Equiv.Perm (Fin N)) : atPlace₂ (g j).w (PermutationAtPrime g j σ) ∈ ArtinAllFields.Loc.monomials (Fin N) ((g j).w.adicCompletion K) :=
  ⟨1, σ⁻¹, by rw [map_one, one_mul]; show evG (g j).w (PermutationAtPrime g j σ) = _; rw [weylAtPrime_eq_loc_perm_inv, localMatrix_locGL_self]⟩

theorem atPlace_diagPower_mem_monomials (m : Fin N → ℕ) : atPlace₂ (g j).w (UniformiserMonomialAtPrime g j m) ∈ ArtinAllFields.Loc.monomials (Fin N) ((g j).w.adicCompletion K) :=
  ⟨fun i => evU (g j).w (g j).ϖ ^ m i, 1, by rw [map_one, mul_one]; show evG (g j).w (UniformiserMonomialAtPrime g j m) = _; rw [UniformiserMonomialAtPrime, localMatrix_locGL_self]⟩

theorem T_mul_at {x y : GA K N} (hx : SuppIn {(g j).w} x) (hy : SuppIn {(g j).w} y)
    (mx : atPlace₂ (g j).w x ∈ ArtinAllFields.Loc.monomials (Fin N) ((g j).w.adicCompletion K))
    (my : atPlace₂ (g j).w y ∈ ArtinAllFields.Loc.monomials (Fin N) ((g j).w.adicCompletion K)) :
    T (p := p) R g (x * y) = T R g y * T R g x :=
  LinearMap.ext fun c => by
    rw [← hecke_iwahoriLevel_hom_eq_operator, ArtinAllFieldsProofs.ChartLocalHeckeOperators.hecke_mul_of_monomial_at_prime hc j hx.part_eq hy.part_eq mx my]
    change (hk N R (iwQ p N g) y).hom ((hk N R (iwQ p N g) x).hom c) = _
    rw [hecke_iwahoriLevel_hom_eq_operator, hecke_iwahoriLevel_hom_eq_operator]; rfl

theorem swap (σ : Equiv.Perm (Fin N)) (m : Fin N → ℕ) :
    T (p := p) R g (PermutationAtPrime g j σ) * T R g (UniformiserMonomialAtPrime g j m) = T R g (UniformiserMonomialAtPrime g j fun i => m (σ.symm i)) * T R g (PermutationAtPrime g j σ) := by
  rw [← T_mul_at hc j (suppIn_singleton_Dm j m) (suppIn_singleton_Pw j σ) (atPlace_diagPower_mem_monomials hc j m) (mono_perm hc j σ),
    ← T_mul_at hc j (suppIn_singleton_Pw j σ) (suppIn_singleton_Dm j _) (mono_perm hc j σ) (atPlace_diagPower_mem_monomials hc j _)]
  refine congrArg (T R g) ?_
  rw [weylAtPrime_eq_loc_perm_inv, UniformiserMonomialAtPrime, UniformiserMonomialAtPrime, ← map_mul, ← map_mul, ArtinAllFields.Loc.IwahoriSchwartzHecke.diag_mul_perm]
  congr 3

include hd

theorem eps_varpi : eps p X.Pᶜ R (g j).ϖ = 1 := by
  have v := hc.valid j
  set w := (g j).w
  have hu : part {w} (unif w) = unif w := by rw [unif, part_part, Set.inter_self]
  have h1 : part (wild p K)ᶜ ((g j).ϖ / unif w) = (g j).ϖ / unif w := by
    conv_lhs => rw [← v.ϖ_at, show unif w = part {w} (unif w) from hu.symm, ← map_div, part_part,
      Set.inter_eq_right.2 (Set.singleton_subset_iff.2 (show w ∈ (wild p K)ᶜ from v.tame))]
    rw [map_div, v.ϖ_at, hu]
  have e1 := eps_unit (R := R) X.Pᶜ (wild p K) (le_refl (wild p K)) (x := (g j).ϖ / unif w) (fun u _ => v.ϖ_unif u (Set.notMem_empty u)) X.totallyComplex
  rw [h1] at e1
  have e2 : (eps p X.Pᶜ R (unif w) : R) * Ideal.absNorm w.asIdeal = 1 :=
    eps_unif (T := X.Pᶜ) (R := R) v.tame (notP X hc j) X.totallyComplex
  rw [absNorm_one hc j, mul_one, Units.val_eq_one] at e2
  calc eps p X.Pᶜ R (g j).ϖ = eps p X.Pᶜ R ((g j).ϖ / unif w * unif w) := by rw [div_mul_cancel]
    _ = 1 := by rw [map_mul, e1, e2, one_mul]

theorem chi_uniformizer_pow_eq_prod (m : Fin N → ℕ) :
    chi X g δ j (fun i => evU (g j).w (g j).ϖ ^ m i) = ∏ i, (δ i (g j).ϖ : R) ^ m i := by
  set u : Fin N → (Af K)ˣ := fun i => ((g j).ϖ ^ m i)⁻¹
  have pu : ∀ i, part {(g j).w} (u i) = u i := fun i => by simp only [u, map_inv, map_pow, (hc.valid j).ϖ_at]
  have pQu : ∀ i, part (pQ g) (u i) = u i := fun i => by
    conv_lhs => rw [← pu i, part_part, Set.inter_eq_right.2 (Set.singleton_subset_iff.2 (show (g j).w ∈ pQ g from ⟨j, rfl⟩))]
    rw [pu]
  have h0 : ∀ v, v ≠ (g j).w → ∀ i, evU v (u i) = 1 := fun v hv i => by rw [← pu i, evalUnits_part, if_neg (by simpa using hv)]
  have e : loc g j (ArtinAllFields.Loc.diag (fun i => evU (g j).w (g j).ϖ ^ m i)⁻¹) = ArtinAllFields.Cx.diag u := ga_ext fun v => by
    rw [localMatrix_diag_eq_localDiag]
    by_cases hv : v = (g j).w
    · subst hv; rw [localMatrix_locGL_self]; congr 1
    · rw [localMatrix_locGL_of_ne _ _ _ hv, show (fun i => evU v (u i)) = 1 from funext fun i => h0 v hv i, map_one]
  have tri : X.IsTri (ArtinAllFields.Cx.diag u) u := fun a b _ => ArtinSoluble.Z.K.Ad.ev_ext fun v => by
    refine Eq.trans ?_ (Par.ev_nat (X := X) (t := u) a b).symm
    change (evG v (ArtinAllFields.Cx.diag u)).val a b = _
    rw [localMatrix_diag_eq_localDiag, ArtinAllFields.Loc.IwahoriSchwartzHecke.diag_val, Matrix.diagonal_apply]
    refine if_congr Iff.rfl ?_ rfl
    by_cases hv : v = (g j).w
    · subst hv
      exact ((congrArg Units.val (Lc.evalUnits_mix X.P (g j).w ((u a)⁻¹, u a))).trans (by rw [if_neg (notP X hc j)])).symm
    · refine (congrArg Units.val ((Lc.evalUnits_mix X.P v ((u a)⁻¹, u a)).trans ?_)).symm
      simp [h0 v hv a]
  have trQ : X.IsTri (part (pQ g) (ArtinAllFields.Cx.diag u)) u := by
    have := Par.noBlk_tri.1 (by simpa using Par.tri_part (Par.noBlk_tri (g := (1 : GA K 0)).2 tri) (pQ g))
    simpa only [pQu] using this
  rw [chi, e, borelWeight_eq_of_isTriangular X trQ, Side.wt, MonoidHom.finsetProd_apply, Units.coe_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  simp only [MonoidHom.comp_apply, Pi.evalMonoidHom_apply, MonoidHom.inv_apply, MonoidHom.mul_apply, MonoidHom.pow_apply, pQu]
  rw [show eps p X.P R (u i) = 1 by rw [← pQu i]; exact eps_Q X hc, one_pow, mul_one, map_inv, map_inv, map_pow, map_pow, eps_varpi X hc hd j]
  simp

omit hd in
def Aop (R : Type) [CommRing R] (g : ι → Gen K) (j : ι) : Module.End R (GA K N ⧸ iwQ p N g →₀ R) :=
  ∑ σ : Equiv.Perm (Fin N), T R g (PermutationAtPrime g j σ)

theorem exists_disc_one :
    ∃ (n : ℕ) (c : Fin n → R) (m : Fin n → Fin N → ℕ), ∀ v,
      Phi X g δ ((Aop (p := p) (N := N) R g j * ∑ k, c k • T (p := p) R g (UniformiserMonomialAtPrime g j (m k))) v) =
        (∏ i ∈ (Finset.univ : Finset (Fin N)).offDiag, ((δ i.1 (g j).ϖ : R) - δ i.2 (g j).ϖ)) • Phi X g δ v := by
  obtain ⟨n, a, b, hab⟩ := ArtinAllFields.Loc.exists_disc_expansion (Fin N)
  set x : Fin N → R := fun i => (δ i (g j).ϖ : R)
  let S := Σ k : Fin n, (b k).support
  obtain ⟨l, ⟨en⟩⟩ : ∃ l, Nonempty (Fin l ≃ S) := ⟨_, ⟨(Fintype.equivFin S).symm⟩⟩
  refine ⟨l, fun i => MvPolynomial.aeval x (a (en i).1) * algebraMap _ R (MvPolynomial.coeff (en i).2.1 (b (en i).1)), fun i => ⇑(en i).2.1, fun v => ?_⟩
  have step (σ : Equiv.Perm (Fin N)) (m : Fin N → ℕ) :
      Phi X g δ ((T (p := p) R g (PermutationAtPrime g j σ) * T (p := p) R g (UniformiserMonomialAtPrime g j m)) v) = (∏ i, x (σ i) ^ m i) • Phi X g δ (T (p := p) R g (PermutationAtPrime g j σ) v) := by
    rw [swap hc j, Module.End.mul_apply, UniformiserMonomialAtPrime, torus X hc hd j, chi_uniformizer_pow_eq_prod X hc hd j]
    congr 1
    exact (Fintype.prod_equiv σ _ _ fun i => by simp [x]).symm
  rw [Equiv.sum_comp en (fun s : S => (MvPolynomial.aeval x (a s.1) * algebraMap _ R (MvPolynomial.coeff s.2.1 (b s.1))) • T R g (UniformiserMonomialAtPrime g j ⇑s.2.1)),
    Aop, Finset.sum_mul]
  simp only [Finset.mul_sum, mul_smul_comm, LinearMap.coe_sum, Finset.sum_apply, LinearMap.smul_apply, map_sum, map_smul, step, smul_smul, ← Finset.sum_smul]
  have key (σ : Equiv.Perm (Fin N)) : ∑ s : S, MvPolynomial.aeval x (a s.1) * algebraMap _ R (MvPolynomial.coeff s.2.1 (b s.1)) * ∏ i, x (σ i) ^ s.2.1 i =
      if σ = 1 then ∏ i ∈ (Finset.univ : Finset (Fin N)).offDiag, (x i.1 - x i.2) else 0 := by
    have e := congrArg (MvPolynomial.aeval x) (hab σ)
    simp only [map_sum, map_mul, MvPolynomial.aeval_rename, apply_ite (MvPolynomial.aeval x), map_prod, map_sub, MvPolynomial.aeval_X, map_zero] at e
    rw [← e, Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [show MvPolynomial.aeval (x ∘ σ) (b k) = ∑ d ∈ (b k).support, algebraMap _ R (MvPolynomial.coeff d (b k)) * ∏ i, x (σ i) ^ d i from MvPolynomial.eval₂_eq' _ _ _,
      Finset.mul_sum, ← Finset.sum_coe_sort (b k).support]
    exact Finset.sum_congr rfl fun d _ => mul_assoc _ _ _
  simp only [key, ite_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rw [show PermutationAtPrime g j (1 : Equiv.Perm (Fin N)) = 1 by rw [weylAtPrime_eq_loc_perm_inv, inv_one, map_one, map_one], T_one hc]
  rfl

omit hd in
theorem comm_ops {a b : ι} (ne : a ≠ b) {x y : GA K N} (hx : SuppIn {(g a).w} x) (hy : SuppIn {(g b).w} y) :
    Commute (T (p := p) R g x) (T R g y) :=
  T_comm hc (Set.singleton_subset_iff.2 ⟨a, rfl⟩) (Set.singleton_subset_iff.2 ⟨b, rfl⟩)
    (Set.disjoint_singleton.2 fun e => ne (hc.inj e)) hx hy

omit hd in
theorem localMatrix_weylElementAtPrimes_eq_prod (σ : ι → Equiv.Perm (Fin N)) (v : Pl K) :
    evG v (weylElementAtPrimes N g σ) = ((Finset.univ : Finset ι).toList.map fun j => evG v (PermutationAtPrime g j (σ j))).prod := by
  rw [weylElementAtPrimes, map_list_prod, List.map_map]; rfl

omit hd in
theorem T_list (σ : ι → Equiv.Perm (Fin N)) : ∀ l : List ι, l.Nodup →
    SuppIn {v | ∃ i ∈ l, (g i).w = v} (l.map fun i => PermutationAtPrime g i (σ i)).prod ∧
      T (p := p) R g (l.map fun i => PermutationAtPrime g i (σ i)).prod = (l.reverse.map fun i => T (p := p) (N := N) R g (PermutationAtPrime g i (σ i))).prod
  | [], _ => ⟨suppIn_one, by simp [T_one hc]⟩
  | i :: l, h => by
    obtain ⟨hi, hl⟩ := List.nodup_cons.1 h
    obtain ⟨s, e⟩ := T_list σ l hl
    refine ⟨?_, ?_⟩
    · rw [List.map_cons, List.prod_cons]
      exact ((suppIn_singleton_Pw i _).mono (by simp)).mul (s.mono fun v ⟨k, hk, ek⟩ => ⟨k, List.mem_cons_of_mem _ hk, ek⟩)
    · rw [List.map_cons, List.prod_cons, T_mul hc (Set.singleton_subset_iff.2 ⟨i, rfl⟩)
        (S' := {v | ∃ i' ∈ l, (g i').w = v}) (fun v hv => by obtain ⟨k, _, ek⟩ := hv; exact ⟨k, ek⟩)
        (Set.disjoint_singleton_left.2 fun hv => by obtain ⟨k, hk, ek⟩ := hv; exact hi (hc.inj ek ▸ hk)) (suppIn_singleton_Pw i _) s, e]
      simp

omit hd in
theorem comm_Aop {a b : ι} (ne : a ≠ b) : Commute (Aop (p := p) (N := N) R g a) (Aop R g b) :=
  Commute.sum_left _ _ _ fun _ _ => Commute.sum_right _ _ _ fun _ _ => comm_ops hc ne (suppIn_singleton_Pw a _) (suppIn_singleton_Pw b _)

omit hd in
theorem sum_list (F : ι → Equiv.Perm (Fin N) → Module.End R (GA K N ⧸ iwQ p N g →₀ R)) :
    ∀ l : List ι, l.Nodup →
      ∑ σ ∈ Fintype.piFinset (fun i => if i ∈ l then (Finset.univ : Finset (Equiv.Perm (Fin N))) else {1}), (l.map fun i => F i (σ i)).prod =
        (l.map fun i => ∑ σ, F i σ).prod
  | [], _ => by simp [Fintype.piFinset_singleton]
  | i :: l, h => by
    obtain ⟨hi, hl⟩ := List.nodup_cons.1 h
    rw [List.map_cons, List.prod_cons, ← sum_list F l hl, Finset.sum_mul_sum, ← Finset.sum_product']
    refine Finset.sum_bij' (fun σ _ => (σ i, Function.update σ i 1)) (fun z _ => Function.update z.2 i z.1) ?_ ?_ ?_ ?_ ?_
    · intro σ hσ
      simp only [Finset.mem_product, Finset.mem_univ, true_and, Fintype.mem_piFinset] at hσ ⊢
      intro k
      by_cases e : k = i
      · subst e; simp [hi]
      · simpa [Function.update_of_ne e, e] using hσ k
    · intro z hz
      simp only [Finset.mem_product, Finset.mem_univ, true_and, Fintype.mem_piFinset] at hz ⊢
      intro k
      by_cases e : k = i
      · subst e; simp
      · simpa [Function.update_of_ne e, e] using hz k
    · intro σ _; simp
    · intro z hz
      simp only [Finset.mem_product, Finset.mem_univ, true_and, Fintype.mem_piFinset] at hz
      have := hz i
      rw [if_neg hi, Finset.mem_singleton] at this
      refine Prod.ext (by simp) ?_
      funext k
      by_cases e : k = i
      · subst e; simp [this]
      · simp [Function.update_of_ne e]
    · intro σ _
      rw [List.map_cons, List.prod_cons]
      refine congrArg (F i (σ i) * ·) (congrArg List.prod (List.map_congr_left fun k hk => ?_))
      exact congrArg (F k) (Function.update_of_ne (show k ≠ i from fun e => hi (e ▸ hk)) 1 σ).symm

theorem disc_list (hj : ∀ i : ι, ∃ E : Module.End R (GA K N ⧸ iwQ p N g →₀ R),
      (∀ k, k ≠ i → Commute E (Aop R g k)) ∧ ∀ v, Phi X g δ ((Aop (p := p) (N := N) R g i * E) v) =
        (∏ z ∈ (Finset.univ : Finset (Fin N)).offDiag, ((δ z.1 (g i).ϖ : R) - δ z.2 (g i).ϖ)) • Phi X g δ v) :
    ∀ l : List ι, l.Nodup → ∃ E : Module.End R (GA K N ⧸ iwQ p N g →₀ R), ∀ v, Phi X g δ (((l.map (Aop (p := p) (N := N) R g)).prod * E) v) =
      (l.map fun i => ∏ z ∈ (Finset.univ : Finset (Fin N)).offDiag, ((δ z.1 (g i).ϖ : R) - δ z.2 (g i).ϖ)).prod • Phi X g δ v
  | [], _ => ⟨1, fun v => by simp⟩
  | i :: l, h => by
    obtain ⟨hi, hl⟩ := List.nodup_cons.1 h
    obtain ⟨E, hE⟩ := disc_list hj l hl
    obtain ⟨F, cF, hF⟩ := hj i
    refine ⟨F * E, fun v => ?_⟩
    have c : Commute F (l.map (Aop (p := p) R g)).prod := Commute.list_prod_right _ _ fun A hA => by
      obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hA
      exact cF k fun e => hi (e ▸ hk)
    rw [List.map_cons, List.prod_cons, show Aop (p := p) R g i * (l.map (Aop R g)).prod * (F * E) = Aop R g i * F * ((l.map (Aop R g)).prod * E) by
      rw [mul_assoc, ← mul_assoc _ F E, ← c.eq]; simp only [mul_assoc], Module.End.mul_apply, hF, hE, smul_smul, List.map_cons, List.prod_cons]

theorem norm_disc : ∃ E : Module.End R (GA K N ⧸ iwQ p N g →₀ R), ∀ v,
    Phi X g δ ((norm p N R g).hom (E v)) = disc (fun j i => (δ i (g j).ϖ : R)) • Phi X g δ v := by
  set l : List ι := (Finset.univ : Finset ι).toList
  have nd : l.Nodup := Finset.nodup_toList _
  have hj (i : ι) : ∃ E : Module.End R (GA K N ⧸ iwQ p N g →₀ R),
      (∀ k, k ≠ i → Commute E (Aop R g k)) ∧ ∀ v, Phi X g δ ((Aop (p := p) (N := N) R g i * E) v) =
        (∏ z ∈ (Finset.univ : Finset (Fin N)).offDiag, ((δ z.1 (g i).ϖ : R) - δ z.2 (g i).ϖ)) • Phi X g δ v := by
    obtain ⟨n, c, m, h⟩ := exists_disc_one X hc hd i
    exact ⟨_, fun k hk => Commute.sum_left _ _ _ fun _ _ => (Commute.sum_right _ _ _ fun _ _ =>
      comm_ops hc hk.symm (suppIn_singleton_Dm i _) (suppIn_singleton_Pw k _)).smul_left _, h⟩
  obtain ⟨E, hE⟩ := disc_list X hc hd hj l.reverse (List.nodup_reverse.2 nd)
  have nr : ∀ c, (norm p N R g).hom c = (l.reverse.map (Aop (p := p) R g)).prod c := fun c => by
    have e : (∑ σ : ι → Equiv.Perm (Fin N), T (p := p) R g (weylElementAtPrimes N g σ)) = (l.reverse.map (Aop (p := p) R g)).prod := by
      have h := sum_list hc (fun i (s : Equiv.Perm (Fin N)) => T (p := p) (N := N) R g (PermutationAtPrime g i s)) l.reverse (List.nodup_reverse.2 nd)
      simp only [List.mem_reverse, l, Finset.mem_toList, Finset.mem_univ, if_true, Fintype.piFinset_univ] at h
      refine Eq.trans (Finset.sum_congr rfl fun σ _ => ?_) h
      exact (T_list hc σ l nd).2
    rw [← e, LinearMap.sum_apply, ArtinAllFieldsProofs.ChartPrincipalSeriesMap.norm]
    simp only [Rep.sum_hom, Representation.IntertwiningMap.sum_apply]
    exact Finset.sum_congr rfl fun σ _ => hecke_iwahoriLevel_hom_eq_operator _ _
  exact ⟨E, fun v => by rw [nr]; refine (hE v).trans (congrArg (· • Phi X g δ v) ?_); rw [List.map_reverse, List.prod_reverse, Finset.prod_map_toList]; rfl⟩

end ArtinAllFieldsProofs.PrincipalSeriesSurjectivity
