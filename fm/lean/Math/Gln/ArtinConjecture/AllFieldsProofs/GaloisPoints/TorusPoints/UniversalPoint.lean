import Gln.ArtinConjecture.AllFieldsProofs.GaloisPoints.TorusPoints.DeepCharacters
import Gln.ForMathlib.Compatibility.MemLp
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.YTorus1
open ArtinSoluble ArtinSoluble.CA IsLocalRing ArtinAllFields ArtinAllFields.Gal Polynomial

theorem isLocalHom_of_integral {A B : Type} [CommRing A] [IsLocalRing A] [CommRing B] [IsLocalRing B] {j : A →+* B}
    (hj : j.IsIntegral) : IsLocalHom j := by
  refine ⟨fun a ha => not_not.1 fun h => ?_⟩
  let := j.toAlgebra
  have : Algebra.IsIntegral A B := ⟨hj⟩
  have h1 : ((maximalIdeal B).comap (algebraMap A B)).IsMaximal := CompatibilityTheory.Ideal.isMaximal_comap_of_isIntegral_of_isMaximal (R := A) _
  have h2 := IsLocalRing.eq_maximalIdeal h1
  exact (show j a ∈ maximalIdeal B from Ideal.mem_comap.1 (h2.symm ▸ (mem_maximalIdeal a).2 h)) ha

theorem isLocalHom_right {A B C : Type} [CommRing A] [IsLocalRing A] [CommRing B] [IsLocalRing B] [CommRing C] [IsLocalRing C]
    (j : A →+* B) (g : B →+* C) (hj : j.IsIntegral) (hl : IsLocalHom (g.comp j)) : IsLocalHom g := by
  let := j.toAlgebra
  have : Algebra.IsIntegral A B := ⟨hj⟩
  have hP : ((maximalIdeal C).comap g).IsPrime := Ideal.IsPrime.comap g
  have e : ((maximalIdeal C).comap g).comap (algebraMap A B) = maximalIdeal A := by
    ext a
    show g (j a) ∈ maximalIdeal C ↔ _
    rw [mem_maximalIdeal, mem_maximalIdeal, mem_nonunits_iff, mem_nonunits_iff, not_iff_not]
    exact ⟨hl.map_nonunit a, fun h => h.map (g.comp j)⟩
  have := IsLocalRing.eq_maximalIdeal
    (CompatibilityTheory.Ideal.isMaximal_of_isIntegral_of_isMaximal_comap (R := A) _ (e ▸ maximalIdeal.isMaximal A))
  refine ⟨fun b hb => not_not.1 fun h => ?_⟩
  have hb' : b ∈ (maximalIdeal C).comap g := by rw [this]; exact (mem_maximalIdeal b).2 h
  exact hb' hb

theorem root_sub_one_mem {B : Type} [CommRing B] [IsLocalRing B] {n : ℕ} {c : B[X]} {s : Fin (n + 1) → B}
    (h : c = ∏ i, (X - C (s i))) (hres : c.map (residue B) = (X - 1) ^ (n + 1)) (i : Fin (n + 1)) : s i - 1 ∈ maximalIdeal B := by
  have e := congrArg (Polynomial.eval (residue B (s i))) hres
  rw [h, Polynomial.map_prod, Polynomial.eval_prod, Finset.prod_eq_zero (Finset.mem_univ i) (by simp)] at e
  simp only [eval_pow, eval_sub, eval_X, eval_one] at e
  rw [← residue_eq_zero_iff, map_sub, map_one]
  exact eq_zero_of_pow_eq_zero e.symm

theorem exists_split {A : Type} [CommRing A] [IsCNL A] {ι : Type} [Finite ι] (n : ℕ) (c : ι → A[X])
    (hc : ∀ i, (c i).Monic) (hres : ∀ i, (c i).map (residue A) = (X - 1) ^ (n + 1)) :
    ∃ (B : Type) (_ : CommRing B) (_ : IsCNL B) (j : A →+* B) (r : ι → Fin (n + 1) → B),
      j.Finite ∧ IsLocalHom j ∧ (∀ i, (c i).map j = ∏ l, (X - C (r i l))) ∧
      (∀ (R : Type) [CommRing R] (f : A →+* R) (s : ι → Fin (n + 1) → R), (∀ i, (c i).map f = ∏ l, (X - C (s i l))) →
        ∃ g : B →+* R, g.comp j = f ∧ ∀ i l, g (r i l) = s i l) ∧
      ∀ (R : Type) [CommRing R] (g g' : B →+* R), g.comp j = g'.comp j → (∀ i l, g (r i l) = g' (r i l)) → g = g' := by
  classical
  have := Fintype.ofFinite ι
  let M := MvPolynomial (ι × Fin (n + 1)) A
  let d : ι → M[X] := fun i => (c i).map MvPolynomial.C - ∏ l, (X - C (MvPolynomial.X (i, l)))
  let I : Ideal M := Ideal.span {a | ∃ i k, (d i).coeff k = a}
  let q : M →+* M ⧸ I := Ideal.Quotient.mk I
  let j : A →+* M ⧸ I := q.comp MvPolynomial.C
  let r : ι → Fin (n + 1) → M ⧸ I := fun i l => q (MvPolynomial.X (i, l))
  have roots : ∀ i, (c i).map j = ∏ l, (X - C (r i l)) := fun i => by
    have : (d i).map q = 0 := by
      ext k
      simp [q, Ideal.Quotient.eq_zero_iff_mem, I]
      exact Ideal.subset_span ⟨i, k, rfl⟩
    simpa [d, Polynomial.map_sub, Polynomial.map_prod, Polynomial.map_map, sub_eq_zero, j, r] using this
  have up : ∀ (R : Type) [CommRing R] (f : A →+* R) (s : ι → Fin (n + 1) → R), (∀ i, (c i).map f = ∏ l, (X - C (s i l))) →
      ∃ g : M ⧸ I →+* R, g.comp j = f ∧ ∀ i l, g (r i l) = s i l := by
    intro R _ f s hs
    let e : M →+* R := MvPolynomial.eval₂Hom f fun x => s x.1 x.2
    have he : e.comp MvPolynomial.C = f := RingHom.ext fun a => MvPolynomial.eval₂Hom_C f (fun x : ι × Fin (n + 1) => s x.1 x.2) a
    have : I ≤ RingHom.ker e := by
      refine Ideal.span_le.2 ?_
      rintro _ ⟨i, k, rfl⟩
      have : (d i).map e = 0 := by
        have hX : ∀ x, e (MvPolynomial.X x) = s x.1 x.2 := fun x => MvPolynomial.eval₂Hom_X' f _ x
        simp [d, Polynomial.map_sub, Polynomial.map_prod, Polynomial.map_map, he, hs, hX]
      simpa using congrArg (CompatibilityTheory.Polynomial.coeff · k) this
    exact ⟨Ideal.Quotient.lift I e this, RingHom.ext fun a => MvPolynomial.eval₂Hom_C f (fun x : ι × Fin (n + 1) => s x.1 x.2) a,
      fun i l => MvPolynomial.eval₂Hom_X' f (fun x : ι × Fin (n + 1) => s x.1 x.2) (i, l)⟩
  have ext' : ∀ (R : Type) [CommRing R] (g g' : M ⧸ I →+* R), g.comp j = g'.comp j → (∀ i l, g (r i l) = g' (r i l)) → g = g' := by
    intro R _ g g' h1 h2
    refine Ideal.Quotient.ringHom_ext (MvPolynomial.ringHom_ext (fun a => ?_) fun x => h2 x.1 x.2)
    exact RingHom.congr_fun h1 a
  have ja : algebraMap A (M ⧸ I) = j := rfl
  have hint : Algebra.IsIntegral A (M ⧸ I) := by
    refine ⟨fun b => ?_⟩
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective b
    induction b using MvPolynomial.induction_on with
    | C a => exact isIntegral_algebraMap (R := A) (A := M ⧸ I) (x := a)
    | add x y hx hy => rw [map_add]; exact hx.add hy
    | mul_X x v hx =>
      rw [map_mul]
      refine hx.mul ⟨c v.1, hc _, ?_⟩
      rw [← Polynomial.eval_map, ja, roots, Polynomial.eval_prod, Finset.prod_eq_zero (Finset.mem_univ v.2)]
      simp [r, q]
  have hfin : Module.Finite A (M ⧸ I) := Algebra.IsIntegral.finite
  have jfin : j.Finite := by rw [← ja]; exact RingHom.finite_algebraMap.2 hfin
  obtain ⟨g0, hg0, hr0⟩ := up (ResidueField A) (residue A) (fun _ _ => 1) fun i => by simp [hres]
  have hmax : (RingHom.ker g0).IsMaximal := RingHom.ker_isMaximal_of_surjective _ fun a => by
    obtain ⟨a, rfl⟩ := residue_surjective a
    exact ⟨j a, RingHom.congr_fun hg0 a⟩
  have hloc : IsLocalRing (M ⧸ I) := IsLocalRing.of_unique_max_ideal ⟨_, hmax, fun N hN => by
    refine (hmax.eq_of_le hN.ne_top ?_).symm
    have hA : N.comap j = maximalIdeal A :=
      IsLocalRing.eq_maximalIdeal (CompatibilityTheory.Ideal.isMaximal_comap_of_isIntegral_of_isMaximal (R := A) N)
    let := Ideal.Quotient.field N
    let ψ : ResidueField A →+* (M ⧸ I) ⧸ N := Ideal.Quotient.lift _ ((Ideal.Quotient.mk N).comp j) fun a ha =>
      Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_comap.1 (hA.symm ▸ ha))
    have e : ψ.comp g0 = Ideal.Quotient.mk N := ext' _ _ _ (RingHom.ext fun a => by
        show ψ (g0 (j a)) = _
        rw [show g0 (j a) = residue A a from RingHom.congr_fun hg0 a]; rfl) fun i l => by
      show ψ (g0 (r i l)) = _
      rw [hr0, map_one]
      have t := congrArg (Polynomial.map ψ) (hres i)
      rw [Polynomial.map_map, show ψ.comp (residue A) = (Ideal.Quotient.mk N).comp j from RingHom.ext fun a => rfl,
        ← Polynomial.map_map, roots] at t
      have := congrArg (Polynomial.eval (Ideal.Quotient.mk N (r i l))) t
      rw [Polynomial.map_prod, Polynomial.eval_prod, Finset.prod_eq_zero (Finset.mem_univ l) (by simp)] at this
      simp only [Polynomial.map_pow, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_one, eval_pow, eval_sub, eval_X,
        eval_one] at this
      exact (sub_eq_zero.1 (eq_zero_of_pow_eq_zero this.symm)).symm
    intro b hb
    rw [← Ideal.Quotient.eq_zero_iff_mem, ← e]
    simp [RingHom.mem_ker.1 hb]⟩
  have hnoe : IsNoetherianRing (M ⧸ I) := Algebra.FiniteType.isNoetherianRing A _
  have hj : IsLocalHom j := isLocalHom_of_integral jfin.to_isIntegral
  have hcnl : IsCNL (M ⧸ I) := by
    have h1 := complete_of_finite (inferInstance : IsAdicComplete (maximalIdeal A) A) jfin
    exact { isAdicComplete := complete_of_le h1 ((maximalIdeal (M ⧸ I)).fg_of_isNoetherianRing)
              (CA.radical_map_maximalIdeal jfin.to_isIntegral).ge }
  exact ⟨M ⧸ I, inferInstance, hcnl, j, r, jfin, hj, roots, up, ext'⟩

variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {n : ℕ} {b : Frame F} {S : F.Lev}
  {A B : Type} [CommRing A] [CommRing B]

theorem wt_zero {i k : Fin (n + 1)} (h : k < i) : wt (0 : Fin n → A) i k = 0 :=
  Finset.prod_eq_zero (Finset.mem_univ ⟨k.1, by omega⟩) (if_pos ⟨le_rfl, h⟩)

theorem charpoly_zero {P : GPt F n A} (h0 : P.t = 0) (g : F.G) : (P.mat g).charpoly = ∏ i, (X - C (P.χ i g)) := by
  rw [Matrix.charpoly_of_isUpperTriangular]
  · simp [GPt.mat, GPt.χ, toMat_apply]
  · intro i k (hik : k < i)
    simp [GPt.mat, h0, toMat_apply, wt_zero hik]

theorem isUni_map {up : Bool} {y : Mat n A} (h : IsUni up y) (f : A →+* B) : IsUni up (y.map f) :=
  ⟨fun i k hik => by simp [h.1 i k hik], fun i => by simp [h.2 i]⟩

theorem t_mem [IsCNL A] {P : GPt F n A} (h : IsLocPt b S P) (j : Fin n) : P.t j ∈ maximalIdeal A := by
  simpa [Frame.o, GPt.coord] using h.mem (.t j)

theorem η_mem [IsCNL A] {P : GPt F n A} (h : IsLocPt b S P) (v : F.Prime) (i) : P.η v i ∈ maximalIdeal A := by
  simpa [Frame.o, GPt.coord] using h.mem (.η v i)

theorem residue_x [IsCNL A] {P : GPt F n A} (h : IsLocPt b S P) (g : F.G) : ((P.map (residue A)).x g).y = 1 := by
  ext i k
  have e := (residue_eq_zero_iff _).2 (h.mem (.y g i k))
  simp [Frame.o, GPt.coord, sub_eq_zero] at e
  simpa [Matrix.one_apply, apply_ite (residue A)] using e

theorem charpoly_residue [IsCNL A] {P : GPt F n A} (h : IsLocPt b S P) (g : F.G) :
    (P.mat g).charpoly.map (residue A) = (X - 1) ^ (n + 1) := by
  rw [← Matrix.charpoly_map, ← GPt.mat_map, GPt.mat, residue_x h, toMat_one, Matrix.charpoly_one]
  simp

theorem δ_mul [IsCNL A] {P : GPt F n A} (h : IsLocPt b S P) {v : F.Prime} (hv : Wild v) {g g' : F.G} (hg : g ∈ Dec v)
    (hg' : g' ∈ Dec v) (i) : P.δ v i (g * g') = P.δ v i g * P.δ v i g' := by
  have := (triangularAlgebraMul_mem_triangular P.t (h.tri v hv g hg) (h.tri v hv g' hg')).2 i
  rw [GPt.δ, GPt.loc, h.mul, (h.uni v).uconj_gmul_distrib, groupMul_y_eq_algebraMul]
  exact this

theorem δ_one [IsCNL A] {P : GPt F n A} (h : IsLocPt b S P) (v : F.Prime) (i) : P.δ v i 1 = 1 := by
  simp [GPt.δ, GPt.loc, h.one, (h.uni v).uconj_one]

theorem δ_eq_one {P : GPt F n B} {v : F.Prime} (hu : IsUni (!up v) (P.k v)) {g : F.G} (hg : (P.x g).y = 1) (i) :
    P.δ v i g = 1 := by
  have := congrArg (fun e : El n B => e.y i i) (hu.uconj_one P.t)
  simpa [GPt.δ, GPt.loc, unipotentConj, hg] using this

theorem exists_wild [IsCNL A] {P : GPt F n A} (h : IsLocPt b S P) {v : F.Prime} (hv : Wild v) (i : Fin (n + 1)) :
    ∃ η : v.H →* Aˣ, (∀ x, (η x : A) - 1 ∈ maximalIdeal A) ∧ ∀ g ∈ Dec v, (η (cl v.D Set.univ g) : A) = P.δ v i g := by
  have mem : ∀ g, P.δ v i g - 1 ∈ maximalIdeal A := fun g => by
    rw [← residue_eq_zero_iff, map_sub, map_one, sub_eq_zero, ← GPt.δ_map]
    exact δ_eq_one (isUni_map (h.uni v) _) (residue_x h g) i
  have unit : ∀ g, IsUnit (P.δ v i g) := fun g => not_not.1 fun hn => by
    have := sub_mem ((mem_maximalIdeal _).2 hn) (mem g)
    rw [sub_sub_cancel] at this
    exact (maximalIdeal.isMaximal A).ne_top ((Ideal.eq_top_iff_one _).2 this)
  let e : v.D → F.G := fun x => ⟨(x : 𝔾 p), x.2.2⟩
  have he : ∀ x, e x ∈ Dec v := fun x => Subgroup.mem_subgroupOf.2 x.2.1
  let χ : v.D →* Aˣ := .mk' (fun x => (unit (e x)).unit) fun x y => Units.ext (δ_mul h hv (he x) (he y) i)
  have hopen : ∀ k, IsOpen (modKer χ (maximalIdeal A ^ k) : Set v.D) := fun k => by
    refine Subgroup.isOpen_of_mem_nhds _ (g := 1) ?_
    have hc : Continuous e := (continuous_subtype_val : Continuous fun x : v.D => (x : 𝔾 p)).subtype_mk _
    have h1 : e 1 = 1 := rfl
    have ev : ∀ᶠ g in nhds (1 : F.G), ∀ a c, (P.x g).y a c - (P.x 1).y a c ∈ maximalIdeal A ^ k := by
      simp only [Filter.eventually_all]
      intro a c
      obtain ⟨N, -, -, H⟩ := h.cont_y a c
      filter_upwards [H k 1] with g hg
      rw [IsLocalRing.ringJacobson_eq_maximalIdeal] at hg
      exact (Submodule.smul_le.2 fun u hu w _ => Ideal.mul_mem_right w _ hu) hg
    filter_upwards [(hc.tendsto' 1 1 h1).eventually ev] with x hx
    rw [SetLike.mem_coe, mem_modKer]
    show P.δ v i (e x) - 1 ∈ _
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_one, sub_eq_zero, ← GPt.δ_map]
    refine δ_eq_one (isUni_map (h.uni v) _) (Matrix.ext fun a c => ?_) i
    have := Ideal.Quotient.eq.2 (hx a c)
    rw [h.one, El.one_y] at this
    simpa [Matrix.one_apply, apply_ite (Ideal.Quotient.mk (maximalIdeal A ^ k))] using this
  have hk : clKer v.D Set.univ ≤ χ.ker := fun x hx =>
    kills_clKer (maximalIdeal A) ((mem_maximalIdeal _).2 h.p_mem) χ (fun x => mem (e x)) hopen (fun w hw => absurd trivial hw) hx
  refine ⟨QuotientGroup.lift _ χ hk, fun x => ?_, fun g hg => ?_⟩
  · obtain ⟨y, rfl⟩ := toCl_surjective _ _ x
    exact mem _
  · have : (g : 𝔾 p) ∈ v.D := ⟨Subgroup.mem_subgroupOf.1 hg, g.2⟩
    rw [cl, dif_pos this]
    rfl

theorem wild_or_deep (hS : S.IsDeep) {v : F.Prime} (hv : v ∈ S.primes) : Wild v ∨ Deep v :=
  hS _ (S.mem_primes.1 hv)

theorem small [IsCNL B] {G : Type} [CommGroup G] (hp : (p : B) ∈ maximalIdeal B) (δ : G →* Bˣ)
    (h : ∀ a, (δ a : B) - 1 ∈ maximalIdeal B) : Pt.Small p δ := ⟨maximalIdeal B, inferInstance, hp, h⟩

theorem loc_dec (S : F.Lev) (v : F.Prime) {g : F.G} (hg : g ∈ Dec v) :
    S.loc v.place g = S.incl v (cl v.D Set.univ (g : 𝔾 p)) := loc_place S v ⟨Subgroup.mem_subgroupOf.1 hg, g.2⟩

theorem frob_dec {v : F.Prime} : frob v ∈ Dec v := frob_mem v

theorem galoisPoint_map_map {R R' : Type} [CommRing R] [CommRing R'] (P : GPt F n A) (f : A →+* R) (g : R →+* R') :
    (P.map f).map g = P.map (g.comp f) := rfl

theorem exists_delta [IsCNL A] {P : GPt F n A} (h : IsLocPt b S P) (hS : S.IsDeep) (r : F.Prime → Fin (n + 1) → A)
    (hr : ∀ w ∈ S.primes, Deep w → (P.mat (frob w)).charpoly = ∏ i, (X - C (r w i))) :
    ∃ δ : S.Tor (n + 1) →* Aˣ, P.HasChars b S δ ∧ (∀ a, (δ a : A) - 1 ∈ maximalIdeal A) ∧
      ∀ w ∈ S.primes, Deep w → ∀ i, (δ (S.emb i (S.loc w.place (frob w))) : A) = r w i := by
  classical
  have hp := (mem_maximalIdeal _).2 h.p_mem
  have r1 : ∀ w ∈ S.primes, Deep w → ∀ i, r w i - 1 ∈ maximalIdeal A := fun w hw hd =>
    root_sub_one_mem (hr w hw hd) (charpoly_residue h _)
  have ex : ∀ (v : S.primes) (i : Fin (n + 1)), ∃ η : v.1.H →* Aˣ, (∀ x, (η x : A) - 1 ∈ maximalIdeal A) ∧
      (Wild v.1 → ∀ g ∈ Dec v.1, (η (cl _ _ (g : 𝔾 p)) : A) = P.δ v.1 i g) ∧
      (Deep v.1 → (η (cl _ _ (tau v.1 : 𝔾 p)) : A) = 1 + ∑ a, P.η v.1 a * (r v.1 i ^ b.deg v.1 - 1) ^ a.1 ∧
        (η (cl _ _ (frob v.1 : 𝔾 p)) : A) = r v.1 i) := by
    intro v i
    rcases wild_or_deep hS v.2 with hw | hd
    · obtain ⟨η, h1, h2⟩ := exists_wild h hw i
      exact ⟨η, h1, fun _ => h2, fun hd => absurd hw hd.not_wild⟩
    · obtain ⟨η, h1, ht, hf⟩ := exists_deep_char hd (maximalIdeal A) hp (1 + ∑ a, P.η v.1 a * (r v.1 i ^ b.deg v.1 - 1) ^ a.1)
        (r v.1 i) (by rw [add_sub_cancel_left]; exact sum_mem fun a _ => Ideal.mul_mem_right _ _ (η_mem h _ _)) (r1 _ v.2 hd i)
      exact ⟨η, h1, fun hw => absurd hw hd.not_wild, fun _ => ⟨ht, hf⟩⟩
  choose η h1 hwild hdeep using ex
  let δ : S.Tor (n + 1) →* Aˣ :=
    ∏ i, (∏ v : S.primes, (η v i).comp (S.proj v).toMonoidHom).comp (Pi.evalMonoidHom (fun _ : Fin (n + 1) => S.H) i)
  have val : ∀ (v : S.primes) (i) (a : v.1.H), δ (S.emb i (S.incl v.1 a)) = η v i a := by
    intro v i a
    show (∏ l, _ : S.Tor (n + 1) →* Aˣ) _ = _
    rw [MonoidHom.finsetProd_apply, Finset.prod_eq_single i]
    · show (∏ u : S.primes, _ : S.H →* Aˣ) ((Pi.mulSingle i (S.incl v.1 a) : Fin (n + 1) → S.H) i) = _
      rw [Pi.mulSingle_eq_same, MonoidHom.finsetProd_apply, Finset.prod_eq_single v]
      · show η v i (S.proj v (S.incl v.1 a)) = _
        rw [proj_incl, Pi.mulSingle_eq_same]
      · intro u _ hu
        show η u i (S.proj u (S.incl v.1 a)) = _
        rw [proj_incl, Pi.mulSingle_eq_of_ne hu, map_one]
      · simp
    · intro l _ hl
      show (∏ u : S.primes, _ : S.H →* Aˣ) ((Pi.mulSingle i (S.incl v.1 a) : Fin (n + 1) → S.H) l) = _
      rw [Pi.mulSingle_eq_of_ne hl, map_one]
    · simp
  have m1 : ∀ a, (δ a : A) - 1 ∈ maximalIdeal A := fun a => by
    rw [← residue_eq_zero_iff, map_sub, map_one, sub_eq_zero]
    show ((Units.map (residue A).toMonoidHom).comp δ a : ResidueField A) = 1
    suffices (Units.map (residue A).toMonoidHom).comp δ = 1 by rw [this]; rfl
    refine tor_ext S _ _ fun v hv g hg i => Units.ext ?_
    show residue A (δ (S.emb i (S.loc v.place g)) : A) = 1
    rw [loc_dec S v hg, val ⟨v, hv⟩, ← sub_eq_zero, ← map_one (residue A), ← map_sub, residue_eq_zero_iff]
    exact h1 _ _ _
  have hroot : ∀ w ∈ S.primes, Deep w → ∀ i, (δ (S.emb i (S.loc w.place (frob w))) : A) = r w i := fun w hw hd i => by
    rw [loc_dec S w frob_dec, val ⟨w, hw⟩]; exact (hdeep ⟨w, hw⟩ i hd).2
  refine ⟨δ, ⟨?_, fun w hw hd => ?_, fun w hw hd i => ?_⟩, m1, hroot⟩
  · intro v hv g hg i
    rw [loc_dec S v hg, val ⟨v, hv.mem S⟩]
    exact hwild ⟨v, hv.mem S⟩ i hv g hg
  · simp only [hroot w hw hd]
    exact hr w hw hd
  · rw [hroot w hw hd, loc_dec S w (tau_mem hd.not_wild), val ⟨w, hw⟩]
    exact (hdeep ⟨w, hw⟩ i hd).1

theorem hasChars_map {R : Type} [CommRing R] {P : GPt F n B} {δ : S.Tor (n + 1) →* Bˣ} (h : P.HasChars b S δ) (g : B →+* R) :
    (P.map g).HasChars b S ((Units.map g.toMonoidHom).comp δ) := by
  refine ⟨fun v hv a ha i => ?_, fun w hw hd => ?_, fun w hw hd i => ?_⟩
  · simp [h.wild v hv a ha i]
  · simp [Matrix.charpoly_map, h.roots w hw hd, Polynomial.map_prod]
  · simp [h.chart w hw hd i]

theorem delta_unique [IsCNL B] (hp : (p : B) ∈ maximalIdeal B) (hS : S.IsDeep) {P : GPt F n B}
    {δ δ' : S.Tor (n + 1) →* Bˣ} (h : P.HasChars b S δ) (h' : P.HasChars b S δ')
    (m : ∀ a, (δ a : B) - 1 ∈ maximalIdeal B) (m' : ∀ a, (δ' a : B) - 1 ∈ maximalIdeal B)
    (e : ∀ w ∈ S.primes, Deep w → ∀ i, δ (S.emb i (S.loc w.place (frob w))) = δ' (S.emb i (S.loc w.place (frob w)))) :
    δ = δ' := by
  refine tor_ext S _ _ fun v hv g hg i => ?_
  rcases wild_or_deep hS hv with hw | hd
  · exact Units.ext ((h.wild v hw g hg i).trans (h'.wild v hw g hg i).symm)
  · let ι : v.H →* S.Tor (n + 1) := (S.emb i).toMonoidHom.comp (S.incl v).toMonoidHom
    have et : δ (S.emb i (S.loc v.place (tau v))) = δ' (S.emb i (S.loc v.place (tau v))) := Units.ext (by
      rw [h.chart v hv hd i, h'.chart v hv hd i, e v hv hd i])
    have ef := e v hv hd i
    rw [loc_dec S v (tau_mem hd.not_wild)] at et
    rw [loc_dec S v frob_dec] at ef
    rw [loc_dec S v hg]
    exact DFunLike.congr_fun (hom_ext_deep hd (maximalIdeal B) hp (δ.comp ι) (δ'.comp ι) (fun _ => m _) (fun _ => m' _) et ef) _

theorem exists_univ [IsCNL A] {P : GPt F n A} (h : IsLocPt b S P) (hS : S.IsDeep) :
    ∃ (B : Type) (_ : CommRing B) (_ : IsCNL B) (j : A →+* B) (δ : S.Tor (n + 1) →* Bˣ),
      j.Finite ∧ IsLocalHom j ∧ (P.map j).HasChars b S δ ∧ (∀ a, (δ a : B) - 1 ∈ maximalIdeal B) ∧ (p : B) ∈ maximalIdeal B ∧
      (∀ (R : Type) [CommRing R] (f : A →+* R) (r : F.Prime → Fin (n + 1) → R),
        (∀ w ∈ S.primes, Deep w → ((P.map f).mat (frob w)).charpoly = ∏ i, (X - C (r w i))) →
        ∃ g : B →+* R, g.comp j = f ∧ ∀ w ∈ S.primes, Deep w → ∀ i, g (δ (S.emb i (S.loc w.place (frob w)))) = r w i) ∧
      (∀ (R : Type) [CommRing R] (g g' : B →+* R), g.comp j = g'.comp j →
        (∀ w ∈ S.primes, Deep w → ∀ i, g (δ (S.emb i (S.loc w.place (frob w)))) = g' (δ (S.emb i (S.loc w.place (frob w))))) → g = g') ∧
      ∀ (C' : Type) [CommRing C'] [IsCNL C'] (φ : A →+* C') (g : B →+* C') (δ' : S.Tor (n + 1) →* C'ˣ), IsLocalHom φ →
        g.comp j = φ → (P.map φ).HasChars b S δ' → (∀ a, (δ' a : C') - 1 ∈ maximalIdeal C') →
        (∀ w ∈ S.primes, Deep w → ∀ i, g (δ (S.emb i (S.loc w.place (frob w)))) = δ' (S.emb i (S.loc w.place (frob w)))) →
        (Units.map g.toMonoidHom).comp δ = δ' := by
  classical
  obtain ⟨B, _, _, j, r₀, jfin, jloc, hr₀, up, ext'⟩ := exists_split n
    (fun w : {w : S.primes // Deep w.1} => (P.mat (frob w.1.1)).charpoly) (fun w => Matrix.charpoly_monic _)
    fun w => charpoly_residue h _
  let r : F.Prime → Fin (n + 1) → B := fun w => if hw : w ∈ S.primes ∧ Deep w then r₀ ⟨⟨w, hw.1⟩, hw.2⟩ else fun _ => 1
  obtain ⟨δ, hδ, m, hf⟩ := exists_delta (h.map j) hS r fun w hw hd => by
    simp only [GPt.mat_map, Matrix.charpoly_map, r, dif_pos (And.intro hw hd)]
    exact hr₀ ⟨⟨w, hw⟩, hd⟩
  have hf' : ∀ (w : {w : S.primes // Deep w.1}) i, (δ (S.emb i (S.loc w.1.1.place (frob w.1.1))) : B) = r₀ w i := fun w i => by
    rw [hf _ w.1.2 w.2]; simp [r, w.2, w.1.2]
  have hp : (p : B) ∈ maximalIdeal B := (mem_maximalIdeal _).2 (h.map j).p_mem
  refine ⟨B, _, inferInstance, j, δ, jfin, jloc, hδ, m, hp, ?_, ?_, ?_⟩
  · intro R _ f s hs
    obtain ⟨g, hg, hgr⟩ := up R f (fun w => s w.1.1) fun w => by
      rw [← Matrix.charpoly_map, ← GPt.mat_map]; exact hs _ w.1.2 w.2
    exact ⟨g, hg, fun w hw hd i => by rw [hf' ⟨⟨w, hw⟩, hd⟩, hgr]⟩
  · intro R _ g g' e1 e2
    exact ext' R g g' e1 fun w i => by rw [← hf']; exact e2 _ w.1.2 w.2 i
  · intro C' _ _ φ g δ' hφ hg h' m' e
    have hgl : IsLocalHom g := isLocalHom_right j g jfin.to_isIntegral (hg ▸ hφ)
    have e' : (P.map j).map g = P.map φ := by rw [galoisPoint_map_map, hg]
    refine delta_unique ((mem_maximalIdeal _).2 (h.map φ).p_mem) hS (e' ▸ hasChars_map hδ g) h' (fun a => ?_) m'
      fun w hw hd i => Units.ext (e w hw hd i)
    have := map_nonunit g ((δ a : B) - 1) (m a)
    rw [map_sub, map_one] at this
    exact this

end ArtinAllFieldsProofs.YTorus1
