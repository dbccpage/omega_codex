import Gln.ArtinConjecture.AllFieldsProofs.HomologicalAlgebra.CharacteristicZeroChains.Statement
set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
open scoped Classical

namespace ThetaMeasures.EfAuto.CharacteristicZeroChains.KillAux

theorem free_of_le_free {R F : Type*} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]
    [AddCommGroup F] [Module R F] [Module.Free R F] (N : Submodule R F) : Module.Free R N := by
  classical
  let ι := Module.Free.ChooseBasisIndex R F
  let b : Module.Basis ι R F := Module.Free.chooseBasis R F
  obtain ⟨lo, hwf⟩ := exists_wellFoundedLT ι
  let c : ι → (N →ₗ[R] R) := fun α => (b.coord α).comp N.subtype
  have hc : ∀ α (x : N), c α x = b.repr (x : F) α := fun _ _ => rfl
  let S : ι → Submodule R N := fun α => ⨅ (β : ι) (_ : α < β), LinearMap.ker (c β)
  have memS : ∀ α (x : N), x ∈ S α ↔ ∀ β, α < β → c β x = 0 := by
    intro α x; simp only [S, Submodule.mem_iInf, LinearMap.mem_ker]
  let Iα : ι → Ideal R := fun α => (S α).map (c α)
  let g : ι → R := fun α => Submodule.IsPrincipal.generator (Iα α)
  have hg : ∀ α, ∃ y ∈ S α, c α y = g α := fun α =>
    Submodule.mem_map.mp (Submodule.IsPrincipal.generator_mem (Iα α))
  choose n hnS hnc using hg
  let J := {α : ι // g α ≠ 0}
  let v : J → N := fun j => n j.1
  have hli : LinearIndependent R v := by
    rw [linearIndependent_iff']
    intro s l hs j hj
    by_contra hne
    let t := (s.filter (fun j => l j ≠ 0)).image Subtype.val
    have htne : t.Nonempty := ⟨j.1, Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨hj, hne⟩, rfl⟩⟩
    obtain ⟨j0, hj0, hj0α⟩ := Finset.mem_image.mp (t.max'_mem htne)
    rw [Finset.mem_filter] at hj0
    have key := congrArg (c (t.max' htne)) hs
    rw [map_sum, map_zero, Finset.sum_eq_single j0] at key
    · rw [map_smul, smul_eq_mul] at key
      have h1 : c (t.max' htne) (v j0) = g (t.max' htne) := by rw [← hj0α]; exact hnc _
      rw [h1] at key
      rcases mul_eq_zero.mp key with h | h
      · exact hj0.2 h
      · exact (by rw [← hj0α]; exact j0.2 : g (t.max' htne) ≠ 0) h
    · intro j' hj' hne'
      rw [map_smul, smul_eq_mul]
      by_cases hl : l j' = 0
      · rw [hl, zero_mul]
      · have hle : j'.1 ≤ t.max' htne :=
          t.le_max' _ (Finset.mem_image.mpr ⟨j', Finset.mem_filter.mpr ⟨hj', hl⟩, rfl⟩)
        have hne'' : j'.1 ≠ t.max' htne := by
          intro h; apply hne'; apply Subtype.ext; rw [h, hj0α]
        rw [(memS _ _).mp (hnS j'.1) _ (lt_of_le_of_ne hle hne''), mul_zero]
    · intro h; exact absurd hj0.1 h
  have hsupp : ∀ x : N, x ≠ 0 → (b.repr (x : F)).support.Nonempty := by
    intro x hx
    rw [Finsupp.support_nonempty_iff]; intro h
    apply hx; apply Subtype.ext
    simpa using h
  have hsp : ∀ α, ∀ x ∈ S α, x ∈ Submodule.span R (Set.range v) := by
    intro α
    induction α using WellFoundedLT.induction with
    | _ α ih =>
      intro x hx
      obtain ⟨r, hr⟩ : ∃ r, c α x = r • g α :=
        (Submodule.IsPrincipal.mem_iff_eq_smul_generator (Iα α)).mp (Submodule.mem_map_of_mem hx)
      obtain ⟨x', hx'S, hx'c, hx'sp⟩ : ∃ x' ∈ S α, c α x' = 0 ∧
          (x' ∈ Submodule.span R (Set.range v) → x ∈ Submodule.span R (Set.range v)) := by
        by_cases h0 : g α = 0
        · exact ⟨x, hx, by rw [hr, h0, smul_zero], id⟩
        · refine ⟨x - r • n α, Submodule.sub_mem _ hx (Submodule.smul_mem _ _ (hnS α)), ?_, ?_⟩
          · rw [map_sub, map_smul, hnc, hr, sub_self]
          · intro h
            have h2 : x = (x - r • n α) + r • v ⟨α, h0⟩ := by simp [v]
            rw [h2]
            exact Submodule.add_mem _ h (Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩))
      apply hx'sp
      by_cases hz : x' = 0
      · rw [hz]; exact Submodule.zero_mem _
      · have hne := hsupp x' hz
        have hβmem := (b.repr (x' : F)).support.max'_mem hne
        have hβle : (b.repr (x' : F)).support.max' hne ≤ α := by
          refine le_of_not_gt (fun hlt => ?_)
          exact (Finsupp.mem_support_iff.mp hβmem) (by rw [← hc]; exact (memS _ _).mp hx'S _ hlt)
        have hβne : (b.repr (x' : F)).support.max' hne ≠ α := by
          intro h; apply Finsupp.mem_support_iff.mp hβmem; rw [h, ← hc]; exact hx'c
        apply ih _ (lt_of_le_of_ne hβle hβne)
        rw [memS]; intro γ hγ
        by_contra hne2
        rw [hc] at hne2
        exact absurd hγ (not_lt.mpr ((b.repr (x' : F)).support.le_max' γ (Finsupp.mem_support_iff.mpr hne2)))
  have hall : ∀ x : N, x ∈ Submodule.span R (Set.range v) := by
    intro x
    by_cases hz : x = 0
    · rw [hz]; exact Submodule.zero_mem _
    · have hne := hsupp x hz
      apply hsp ((b.repr (x : F)).support.max' hne)
      rw [memS]; intro γ hγ; by_contra hne2
      rw [hc] at hne2
      exact absurd hγ (not_lt.mpr ((b.repr (x : F)).support.le_max' γ (Finsupp.mem_support_iff.mpr hne2)))
  exact Module.Free.of_basis (Module.Basis.mk hli (fun x _ => hall x))

theorem exists_dvd_pow_of_mem_maximalIdeal₂ {B : Type*} [CommRing B] [IsDomain B] [IsDiscreteValuationRing B] {t q : B}
    (ht : t ≠ 0) (hq : q ≠ 0) (hqm : q ∈ IsLocalRing.maximalIdeal B) : ∃ e : ℕ, t ∣ q ^ e := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible B
  obtain ⟨a, u, rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible ht hϖ
  obtain ⟨c, w, rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hq hϖ
  have hc : c ≠ 0 := by
    rintro rfl
    apply (IsLocalRing.mem_maximalIdeal _).mp hqm
    simp
  refine ⟨a, ?_⟩
  rw [mul_pow, ← pow_mul, Units.mul_left_dvd]
  apply dvd_mul_of_dvd_right
  exact pow_dvd_pow _ (by nlinarith [Nat.pos_of_ne_zero hc])



section DG
variable {B M : Type} [CommRing B] [AddCommGroup M] [Module B M] [ArtinAllFields.Ch.DifferentialGrading M] (hM : ArtinAllFields.Ch.IsDifferentialGraded B M)

def ChainsOfDegree (n : ℤ) : Submodule B M where
  carrier := ArtinAllFields.Ch.DifferentialGrading.X (M := M) n
  add_mem' := fun ha hb => (ArtinAllFields.Ch.DifferentialGrading.X (M := M) n).add_mem ha hb
  zero_mem' := (ArtinAllFields.Ch.DifferentialGrading.X (M := M) n).zero_mem
  smul_mem' := fun r _ hx => hM.smul_mem r hx

def dL : M →ₗ[B] M where
  toFun := ArtinAllFields.Ch.d
  map_add' := map_add _
  map_smul' := hM.d_smul

theorem linearDifferential_apply (x : M) : dL hM x = ArtinAllFields.Ch.d x := rfl

theorem differential_mem_chainsOfDegree {n : ℤ} {x : M} (hx : x ∈ ChainsOfDegree hM n) : dL hM x ∈ ChainsOfDegree hM (n - 1) := hM.d_mem hx

theorem internal : DirectSum.IsInternal (fun n => ChainsOfDegree hM n) := hM.internal

def eqv : (DirectSum ℤ fun n => ChainsOfDegree hM n) ≃ₗ[B] M :=
  LinearEquiv.ofBijective (DirectSum.coeLinearMap fun n => ChainsOfDegree hM n) (internal hM)

def pr (n : ℤ) : M →ₗ[B] M :=
  (ChainsOfDegree hM n).subtype ∘ₗ DirectSum.component B ℤ (fun n => ChainsOfDegree hM n) n ∘ₗ (eqv hM).symm.toLinearMap

theorem proj_mem₂ (n : ℤ) (x : M) : pr hM n x ∈ ChainsOfDegree hM n := Subtype.prop _

theorem eqv_symm_of {n : ℤ} {x : M} (hx : x ∈ ChainsOfDegree hM n) :
    (eqv hM).symm x = DirectSum.lof B ℤ (fun n => ChainsOfDegree hM n) n ⟨x, hx⟩ := by
  apply (eqv hM).injective
  rw [LinearEquiv.apply_symm_apply]
  show x = DirectSum.coeLinearMap (fun n => ChainsOfDegree hM n) (DirectSum.lof B ℤ (fun n => ChainsOfDegree hM n) n ⟨x, hx⟩)
  erw [DirectSum.coeLinearMap_of]

theorem pr_self_of_mem_chainsOfDegree {n : ℤ} {x : M} (hx : x ∈ ChainsOfDegree hM n) : pr hM n x = x := by
  simp [pr, eqv_symm_of hM hx]

theorem pr_eq_zero_of_ne_degree {n m : ℤ} {x : M} (hx : x ∈ ChainsOfDegree hM n) (h : m ≠ n) : pr hM m x = 0 := by
  simp only [pr, LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_coe, eqv_symm_of hM hx]
  rw [DirectSum.component.of, dif_neg (Ne.symm h)]
  rfl

theorem differential_pr_succ (n : ℤ) (y : M) : dL hM (pr hM (n + 1) y) = pr hM n (dL hM y) := by
  have hy : y ∈ ⨆ m, ChainsOfDegree hM m := by rw [(internal hM).submodule_iSup_eq_top]; trivial
  refine Submodule.iSup_induction (fun m => ChainsOfDegree hM m)
    (motive := fun y => dL hM (pr hM (n + 1) y) = pr hM n (dL hM y)) hy ?_ ?_ ?_
  · intro m x hx
    by_cases h : m = n + 1
    · subst h
      have hd := differential_mem_chainsOfDegree hM hx
      rw [add_sub_cancel_right] at hd
      rw [pr_self_of_mem_chainsOfDegree hM hx, pr_self_of_mem_chainsOfDegree hM hd]
    · have hd := differential_mem_chainsOfDegree hM hx
      rw [pr_eq_zero_of_ne_degree hM hx (Ne.symm h), map_zero, pr_eq_zero_of_ne_degree hM hd (by omega)]
  · simp
  · intro x y hx hy
    simp only [map_add, hx, hy]

theorem proj_X [Module.Free B M] (n : ℤ) : Module.Projective B (ChainsOfDegree hM n) :=
  Module.Projective.of_split (ChainsOfDegree hM n).subtype ((pr hM n).codRestrict (ChainsOfDegree hM n) (proj_mem₂ hM n))
    (LinearMap.ext fun x => Subtype.ext (pr_self_of_mem_chainsOfDegree hM x.2))

theorem lift_deg (P Q : Submodule B M) [Module.Projective B P] (g : M →ₗ[B] M)
    (hg : ∀ x ∈ P, ∃ y ∈ Q, g x = dL hM y) :
    ∃ σ : P →ₗ[B] M, ∀ x, σ x ∈ Q ∧ dL hM (σ x) = g x := by
  let N := Q.map (dL hM)
  let f : Q →ₗ[B] N := ((dL hM).comp Q.subtype).codRestrict N (fun y => Submodule.mem_map_of_mem y.2)
  have hf : Function.Surjective f := by
    rintro ⟨z, hz⟩
    obtain ⟨y, hy, rfl⟩ := Submodule.mem_map.mp hz
    exact ⟨⟨y, hy⟩, rfl⟩
  let g' : P →ₗ[B] N := (g.comp P.subtype).codRestrict N (fun x => by
      obtain ⟨y, hy, h⟩ := hg x x.2
      exact Submodule.mem_map.mpr ⟨y, hy, h.symm⟩)
  obtain ⟨h, hh⟩ := Module.projective_lifting_property f g' hf
  refine ⟨Q.subtype.comp h, fun x => ⟨(h x).2, ?_⟩⟩
  have := congrArg (fun φ => (φ x : M)) hh
  simpa [f, g'] using this

end DG

section Split
variable {B M : Type} [CommRing B] [IsDomain B] [IsDiscreteValuationRing B] [AddCommGroup M] [Module B M]
  [ArtinAllFields.Ch.DifferentialGrading M] (hM : ArtinAllFields.Ch.IsDifferentialGraded B M)

theorem qsplit [Module.Free B M] (n : ℤ) (q : B) (hq : q ≠ 0) (hqm : q ∈ IsLocalRing.maximalIdeal B)
    (s : Finset M) (hs : ∀ z ∈ s, z ∈ ArtinAllFields.Ch.DifferentialGrading.X (M := M) n ∧ ArtinAllFields.Ch.d z = 0)
    (hspan : ∀ z ∈ ArtinAllFields.Ch.DifferentialGrading.X (M := M) n, ArtinAllFields.Ch.d z = 0 →
      ∃ (c : M → B) (y : M), z = ∑ x ∈ s, c x • x + ArtinAllFields.Ch.d y) :
    ∃ (e : ℕ) (ψ : M →ₗ[B] M), (∀ x ∈ ChainsOfDegree hM n, ∃ y ∈ ChainsOfDegree hM (n + 1), ψ x = dL hM y) ∧
      ∀ y ∈ ChainsOfDegree hM (n + 1), ψ (dL hM y) = q ^ e • dL hM y := by
  classical
  let X := ChainsOfDegree hM n
  let Zs : Submodule B M := X ⊓ LinearMap.ker (dL hM)
  let Bs : Submodule B M := (ChainsOfDegree hM (n + 1)).map (dL hM)
  have hBZ : Bs ≤ Zs := by
    rintro _ ⟨y, hy, rfl⟩
    refine ⟨?_, ?_⟩
    · have := differential_mem_chainsOfDegree hM hy; rwa [add_sub_cancel_right] at this
    · show dL hM (dL hM y) = 0
      exact hM.dd y
  have hbd : ∀ y : M, dL hM y ∈ X → dL hM y ∈ Bs := by
    intro y hy
    rw [← pr_self_of_mem_chainsOfDegree hM hy, ← differential_pr_succ]
    exact Submodule.mem_map_of_mem (proj_mem₂ hM _ _)
  let C : Submodule B M := X.map (dL hM)
  have : Module.Free B C := free_of_le_free C
  let fC : X →ₗ[B] C := ((dL hM).comp X.subtype).codRestrict C (fun y => Submodule.mem_map_of_mem y.2)
  have hfC : Function.Surjective fC := by
    rintro ⟨z, hz⟩
    obtain ⟨y, hy, rfl⟩ := Submodule.mem_map.mp hz
    exact ⟨⟨y, hy⟩, rfl⟩
  obtain ⟨τ, hτ⟩ := Module.projective_lifting_property fC LinearMap.id hfC
  have hτ' : ∀ c : C, dL hM (τ c : M) = c := fun c => congrArg Subtype.val (LinearMap.congr_fun hτ c)
  let r1 : X →ₗ[B] Zs := (X.subtype - X.subtype ∘ₗ τ ∘ₗ fC).codRestrict Zs (fun x => by
      refine ⟨?_, ?_⟩
      · exact X.sub_mem x.2 (τ (fC x)).2
      · show dL hM ((x : M) - (τ (fC x) : M)) = 0
        rw [map_sub, hτ']
        exact sub_self _)
  have hr1 : ∀ (x : X), dL hM x = 0 → (r1 x : M) = x := by
    intro x hx
    have h0 : fC x = 0 := Subtype.ext hx
    show (x : M) - (τ (fC x) : M) = x
    rw [h0, map_zero]
    simp
  let B' : Submodule B Zs := Bs.comap Zs.subtype
  have hsZ : ∀ z ∈ s, z ∈ Zs := fun z hz => ⟨(hs z hz).1, (hs z hz).2⟩
  let gen : s → Zs ⧸ B' := fun z => B'.mkQ ⟨z.1, hsZ z.1 z.2⟩
  have : Module.Finite B (Zs ⧸ B') := by
    refine ⟨⟨Finset.univ.image gen, ?_⟩⟩
    rw [eq_top_iff]
    rintro h -
    obtain ⟨⟨z, hz⟩, rfl⟩ := B'.mkQ_surjective h
    obtain ⟨c, y, hzy⟩ := hspan z hz.1 hz.2
    have hmem : B'.mkQ ⟨z, hz⟩ = ∑ x : s, c x • gen x := by
      have h1 : ∑ x : s, c x • gen x = B'.mkQ (∑ x : s, c x • (⟨x.1, hsZ x.1 x.2⟩ : Zs)) := by
        rw [map_sum]
        simp only [map_smul]
        rfl
      rw [h1, Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq]
      show ((⟨z, hz⟩ - ∑ x : s, c x • (⟨x.1, hsZ x.1 x.2⟩ : Zs) : Zs) : M) ∈ Bs
      simp only [Submodule.coe_sub, Submodule.coe_sum, Submodule.coe_smul]
      rw [Finset.sum_coe_sort s (fun x => c x • x)]
      have hdy : ArtinAllFields.Ch.d y = z - ∑ x ∈ s, c x • x := by rw [hzy]; abel
      rw [← hdy]
      apply hbd y
      rw [linearDifferential_apply, hdy]
      exact X.sub_mem hz.1 (X.sum_mem (fun x hx => X.smul_mem _ (hs x hx).1))
    rw [hmem]
    exact Submodule.sum_mem _ (fun x _ => Submodule.smul_mem _ _
      (Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_univ _)))))
  let tors := Submodule.torsion B (Zs ⧸ B')
  have : IsNoetherian B (Zs ⧸ B') := isNoetherian_of_isNoetherianRing_of_finite B _
  obtain ⟨t, ht⟩ := Submodule.annihilator_top_inter_nonZeroDivisors (R := B) (M := tors)
    Submodule.torsion_isTorsion
  have ht0 : t ≠ 0 := nonZeroDivisors.ne_zero ht.2
  obtain ⟨e, u, hu⟩ := exists_dvd_pow_of_mem_maximalIdeal₂ ht0 hq hqm
  have hkillT : ∀ x ∈ tors, q ^ e • x = 0 := by
    intro x hx
    have h1 := (Submodule.mem_annihilator.mp ht.1) ⟨x, hx⟩ Submodule.mem_top
    have h2 : t • x = 0 := congrArg Subtype.val h1
    rw [hu, mul_comm, mul_smul, h2, smul_zero]
  let prj : Zs →ₗ[B] (Zs ⧸ B') ⧸ tors := tors.mkQ ∘ₗ B'.mkQ
  have hprj : Function.Surjective prj := tors.mkQ_surjective.comp B'.mkQ_surjective
  have : Module.Free B ((Zs ⧸ B') ⧸ tors) := Module.free_of_finite_type_torsion_free'
  obtain ⟨ρ, hρ⟩ := Module.projective_lifting_property prj LinearMap.id hprj
  let π2 : Zs →ₗ[B] Zs := LinearMap.id - ρ ∘ₗ prj
  have hπ2a : ∀ z : Zs, q ^ e • (π2 z : M) ∈ Bs := by
    intro z
    have h1 : prj (π2 z) = 0 := by
      simp only [π2, LinearMap.sub_apply, LinearMap.id_apply, LinearMap.comp_apply, map_sub]
      have h := LinearMap.congr_fun hρ (prj z)
      simp only [LinearMap.comp_apply, LinearMap.id_apply] at h
      rw [h, sub_self]
    have h2 : B'.mkQ (π2 z) ∈ tors := (Submodule.Quotient.mk_eq_zero tors).mp h1
    have h3 : B'.mkQ (q ^ e • π2 z) = 0 := by rw [map_smul]; exact hkillT _ h2
    have h4 : q ^ e • π2 z ∈ B' := (Submodule.Quotient.mk_eq_zero B').mp h3
    exact h4
  have hπ2b : ∀ z : Zs, (z : M) ∈ Bs → π2 z = z := by
    intro z hz
    have h1 : prj z = 0 := by
      have h0 : B'.mkQ z = 0 := (Submodule.Quotient.mk_eq_zero B').mpr hz
      simp only [prj, LinearMap.comp_apply, h0, map_zero]
    simp [π2, h1]
  let prX : M →ₗ[B] X := (pr hM n).codRestrict X (proj_mem₂ hM n)
  let ψ : M →ₗ[B] M := q ^ e • (Zs.subtype ∘ₗ π2 ∘ₗ r1 ∘ₗ prX)
  refine ⟨e, ψ, ?_, ?_⟩
  · intro x _
    obtain ⟨y, hy, hyeq⟩ := Submodule.mem_map.mp (hπ2a (r1 (prX x)))
    refine ⟨y, hy, ?_⟩
    rw [hyeq]
    rfl
  · intro y hy
    have hdyB : dL hM y ∈ Bs := Submodule.mem_map_of_mem hy
    have hdyX : dL hM y ∈ X := (hBZ hdyB).1
    have h1 : prX (dL hM y) = ⟨dL hM y, hdyX⟩ := Subtype.ext (pr_self_of_mem_chainsOfDegree hM hdyX)
    have h2 : r1 ⟨dL hM y, hdyX⟩ = ⟨dL hM y, hBZ hdyB⟩ := Subtype.ext (hr1 _ (hM.dd y))
    have h3 : π2 ⟨dL hM y, hBZ hdyB⟩ = ⟨dL hM y, hBZ hdyB⟩ := hπ2b _ hdyB
    simp only [ψ, LinearMap.smul_apply, LinearMap.comp_apply, h1, h2, h3, Submodule.subtype_apply]

end Split

section NullB
variable {B M : Type} [CommRing B] [IsDomain B] [IsDiscreteValuationRing B] [AddCommGroup M] [Module B M]
  [ArtinAllFields.Ch.DifferentialGrading M] (hM : ArtinAllFields.Ch.IsDifferentialGraded B M)
include hM

theorem annihilation_of_cycles_to_boundaries [Module.Free B M] (k : ℤ) (q : B) (hq : q ≠ 0) (hqm : q ∈ IsLocalRing.maximalIdeal B)
    (s : Finset M) (hs : ∀ z ∈ s, z ∈ ArtinAllFields.Ch.DifferentialGrading.X (M := M) (k - 1) ∧ ArtinAllFields.Ch.d z = 0)
    (hspan : ∀ z ∈ ArtinAllFields.Ch.DifferentialGrading.X (M := M) (k - 1), ArtinAllFields.Ch.d z = 0 →
      ∃ (c : M → B) (y : M), z = ∑ x ∈ s, c x • x + ArtinAllFields.Ch.d y)
    (U : M →ₗ[B] M) (hUdeg : ∀ (n : ℤ), ∀ z ∈ ArtinAllFields.Ch.DifferentialGrading.X (M := M) n, U z ∈ ArtinAllFields.Ch.DifferentialGrading.X (M := M) n)
    (hUk : ∀ z ∈ ArtinAllFields.Ch.DifferentialGrading.X (M := M) k, ArtinAllFields.Ch.d z = 0 → ∃ y, U z = ArtinAllFields.Ch.d y) :
    ∃ e : ℕ, IsNullHomotopicAt (q ^ e • U) k := by
  obtain ⟨e, ψ, hψ1, hψ2⟩ := qsplit hM (k - 1) q hq hqm s hs hspan
  rw [sub_add_cancel] at hψ1 hψ2
  have := proj_X hM (k - 1)
  obtain ⟨σ, hσ⟩ := lift_deg hM (ChainsOfDegree hM (k - 1)) (ChainsOfDegree hM k) ψ hψ1
  let σM : M →ₗ[B] M := σ ∘ₗ (pr hM (k - 1)).codRestrict _ (proj_mem₂ hM (k - 1))
  have hσM : ∀ z, σM z ∈ ChainsOfDegree hM k := fun z => (hσ _).1
  have hσM0 : ∀ z, pr hM (k - 1) z = 0 → σM z = 0 := by
    intro z hz
    have h0 : (pr hM (k - 1)).codRestrict (ChainsOfDegree hM (k - 1)) (proj_mem₂ hM (k - 1)) z = 0 := Subtype.ext hz
    simp only [σM, LinearMap.comp_apply, h0, map_zero]
  have hσMd : ∀ z ∈ ChainsOfDegree hM (k - 1), dL hM (σM z) = ψ z := by
    intro z hz
    have h0 : (pr hM (k - 1)).codRestrict (ChainsOfDegree hM (k - 1)) (proj_mem₂ hM (k - 1)) z = ⟨z, hz⟩ :=
      Subtype.ext (pr_self_of_mem_chainsOfDegree hM hz)
    simp only [σM, LinearMap.comp_apply, h0]
    exact (hσ _).2
  let w : M →ₗ[B] M := q ^ e • LinearMap.id - σM ∘ₗ dL hM
  have hwX : ∀ z ∈ ChainsOfDegree hM k, w z ∈ ChainsOfDegree hM k := fun z hz =>
    (ChainsOfDegree hM k).sub_mem ((ChainsOfDegree hM k).smul_mem _ hz) (hσM _)
  have hwd : ∀ z ∈ ChainsOfDegree hM k, dL hM (w z) = 0 := by
    intro z hz
    simp only [w, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, LinearMap.comp_apply,
      map_sub, map_smul]
    rw [hσMd _ (differential_mem_chainsOfDegree hM hz), hψ2 z hz, sub_self]
  have := proj_X hM k
  have hfg : ∀ x ∈ ChainsOfDegree hM k, ∃ y ∈ ChainsOfDegree hM (k + 1), (U ∘ₗ w) x = dL hM y := by
    intro x hx
    obtain ⟨y, hy⟩ := hUk (w x) (hwX x hx) (hwd x hx)
    have hUw : U (w x) ∈ ChainsOfDegree hM k := hUdeg k _ (hwX x hx)
    refine ⟨pr hM (k + 1) y, proj_mem₂ hM _ _, ?_⟩
    show U (w x) = dL hM (pr hM (k + 1) y)
    rw [differential_pr_succ, linearDifferential_apply, ← hy, pr_self_of_mem_chainsOfDegree hM hUw]
  obtain ⟨f, hf⟩ := lift_deg hM (ChainsOfDegree hM k) (ChainsOfDegree hM (k + 1)) (U ∘ₗ w) hfg
  let fM : M →ₗ[B] M := f ∘ₗ (pr hM k).codRestrict _ (proj_mem₂ hM k)
  have hfM0 : ∀ z, pr hM k z = 0 → fM z = 0 := by
    intro z hz
    have h0 : (pr hM k).codRestrict (ChainsOfDegree hM k) (proj_mem₂ hM k) z = 0 := Subtype.ext hz
    simp only [fM, LinearMap.comp_apply, h0, map_zero]
  have hfMk : ∀ z (hz : z ∈ ChainsOfDegree hM k), fM z = f ⟨z, hz⟩ := by
    intro z hz
    have h0 : (pr hM k).codRestrict (ChainsOfDegree hM k) (proj_mem₂ hM k) z = ⟨z, hz⟩ := Subtype.ext (pr_self_of_mem_chainsOfDegree hM hz)
    simp only [fM, LinearMap.comp_apply, h0]
  refine ⟨e, fM + U ∘ₗ σM, ?_, ?_⟩
  · intro n z hz
    have hz' : z ∈ ChainsOfDegree hM n := hz
    by_cases h1 : n = k
    · subst h1
      have h4 : σM z = 0 := hσM0 z (pr_eq_zero_of_ne_degree hM hz' (by omega))
      simp only [LinearMap.add_apply, LinearMap.comp_apply, h4, map_zero, add_zero, hfMk z hz']
      exact (hf _).1
    · by_cases h2 : n = k - 1
      · subst h2
        have h3 : fM z = 0 := hfM0 z (pr_eq_zero_of_ne_degree hM hz' (by omega))
        simp only [LinearMap.add_apply, LinearMap.comp_apply, h3, zero_add]
        rw [sub_add_cancel]
        exact hUdeg k _ (hσM z)
      · have h3 : fM z = 0 := hfM0 z (pr_eq_zero_of_ne_degree hM hz' (Ne.symm h1))
        have h4 : σM z = 0 := hσM0 z (pr_eq_zero_of_ne_degree hM hz' (by omega))
        simp only [LinearMap.add_apply, LinearMap.comp_apply, h3, h4, map_zero, add_zero]
        exact (ArtinAllFields.Ch.DifferentialGrading.X (M := M) (n + 1)).zero_mem
  · intro z hz
    have hz' : z ∈ ChainsOfDegree hM k := hz
    have hdz : dL hM z ∈ ChainsOfDegree hM (k - 1) := differential_mem_chainsOfDegree hM hz'
    have h1 : σM z = 0 := hσM0 z (pr_eq_zero_of_ne_degree hM hz' (by omega))
    have h2 : fM (dL hM z) = 0 := hfM0 _ (pr_eq_zero_of_ne_degree hM hdz (by omega))
    have e1 : (fM + U ∘ₗ σM) z = f ⟨z, hz'⟩ := by
      simp only [LinearMap.add_apply, LinearMap.comp_apply, h1, map_zero, add_zero, hfMk z hz']
    have e2 : (fM + U ∘ₗ σM) (ArtinAllFields.Ch.d z) = U (σM (dL hM z)) := by
      simp only [LinearMap.add_apply, LinearMap.comp_apply]
      rw [show ArtinAllFields.Ch.d z = dL hM z from rfl, h2, zero_add]
    rw [e1, e2, ← linearDifferential_apply hM, (hf _).2]
    simp only [w, LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
      map_sub, map_smul]
    abel

end NullB

section LiftD
variable {B M : Type} [CommRing B] [AddCommGroup M] [Module B M] [ArtinAllFields.Ch.DifferentialGrading M] {I : Type}

theorem lift_d (hM : ArtinAllFields.Ch.IsDifferentialGraded B M) (a : I → Module.End B M)
    (had : ∀ i z, a i (ArtinAllFields.Ch.d z) = ArtinAllFields.Ch.d (a i z))
    (hadeg : ∀ i (n : ℤ), ∀ z ∈ ArtinAllFields.Ch.DifferentialGrading.X (M := M) n, a i z ∈ ArtinAllFields.Ch.DifferentialGrading.X (M := M) n) (t : FreeAlgebra B I) :
    (∀ z, FreeAlgebra.lift B a t (ArtinAllFields.Ch.d z) = ArtinAllFields.Ch.d (FreeAlgebra.lift B a t z)) ∧
      (∀ (n : ℤ), ∀ z ∈ ArtinAllFields.Ch.DifferentialGrading.X (M := M) n, FreeAlgebra.lift B a t z ∈ ArtinAllFields.Ch.DifferentialGrading.X (M := M) n) := by
  refine FreeAlgebra.induction B I ?_ ?_ ?_ ?_ t
  · intro r
    refine ⟨fun z => ?_, fun n z hz => ?_⟩
    · simp only [AlgHom.commutes, Module.algebraMap_end_apply]
      exact (hM.d_smul r z).symm
    · simp only [AlgHom.commutes, Module.algebraMap_end_apply]
      exact hM.smul_mem r hz
  · intro i
    simp only [FreeAlgebra.lift_ι_apply]
    exact ⟨had i, hadeg i⟩
  · intro x y hx hy
    refine ⟨fun z => ?_, fun n z hz => ?_⟩
    · simp only [map_mul, Module.End.mul_apply, hy.1, hx.1]
    · simp only [map_mul, Module.End.mul_apply]
      exact hx.2 n _ (hy.2 n z hz)
  · intro x y hx hy
    refine ⟨fun z => ?_, fun n z hz => ?_⟩
    · simp only [map_add, LinearMap.add_apply, hx.1, hy.1]
    · simp only [map_add, LinearMap.add_apply]
      exact (ArtinAllFields.Ch.DifferentialGrading.X (M := M) n).add_mem (hx.2 n z hz) (hy.2 n z hz)

end LiftD

section PartA
variable {B Ω : Type} [CommRing B] [Field Ω] [Algebra B Ω] {I : Type}

theorem toAlg_rep (Tc : FreeAlgebra Ω I) : ∃ (J : Type) (_ : Fintype J) (c : J → Ω) (t : J → FreeAlgebra B I),
    Tc = ∑ j, c j • toAlg B Ω I (t j) := by
  refine FreeAlgebra.induction Ω I ?_ ?_ ?_ ?_ Tc
  · intro r
    exact ⟨Unit, inferInstance, fun _ => r, fun _ => 1, by simp [Algebra.algebraMap_eq_smul_one]⟩
  · intro x
    exact ⟨Unit, inferInstance, fun _ => 1, fun _ => FreeAlgebra.ι B x, by simp [toAlg]⟩
  · intro x y hx hy
    obtain ⟨J, _, c, t, rfl⟩ := hx
    obtain ⟨J', _, c', t', rfl⟩ := hy
    refine ⟨J × J', inferInstance, fun p => c p.1 * c' p.2, fun p => t p.1 * t' p.2, ?_⟩
    rw [Finset.sum_mul_sum, ← Finset.univ_product_univ, Finset.sum_product]
    refine Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun j' _ => ?_))
    rw [map_mul, smul_mul_smul_comm]
  · intro x y hx hy
    obtain ⟨J, _, c, t, rfl⟩ := hx
    obtain ⟨J', _, c', t', rfl⟩ := hy
    refine ⟨J ⊕ J', inferInstance, Sum.elim c c', Sum.elim t t', ?_⟩
    rw [Fintype.sum_sum_type]
    simp

theorem lift_toAlg_θ (θ : I → Ω) (t : FreeAlgebra B I) :
    FreeAlgebra.lift Ω θ (toAlg B Ω I t) = FreeAlgebra.lift B θ t := by
  refine FreeAlgebra.induction B I ?_ ?_ ?_ ?_ t
  · intro r
    simp [toAlg, AlgHom.commutes, IsScalarTower.algebraMap_apply B Ω (FreeAlgebra Ω I)]
  · intro i
    simp [toAlg]
  · intro x y hx hy
    simp only [map_mul, hx, hy]
  · intro x y hx hy
    simp only [map_add, hx, hy]

variable {M Mc : Type} [AddCommGroup M] [Module B M] [AddCommGroup Mc] [Module Ω Mc]

theorem lift_toAlg_apply (η : M →ₛₗ[algebraMap B Ω] Mc) (a : I → Module.End B M) (ac : I → Module.End Ω Mc)
    (hea : ∀ i z, η (a i z) = ac i (η z)) (t : FreeAlgebra B I) (z : M) :
    FreeAlgebra.lift Ω ac (toAlg B Ω I t) (η z) = η (FreeAlgebra.lift B a t z) := by
  revert z
  refine FreeAlgebra.induction B I ?_ ?_ ?_ ?_ t
  · intro r z
    simp [toAlg, AlgHom.commutes, IsScalarTower.algebraMap_apply B Ω (FreeAlgebra Ω I),
      Module.algebraMap_end_apply, map_smulₛₗ]
  · intro i z
    simp [toAlg, hea]
  · intro x y hx hy z
    simp only [map_mul, Module.End.mul_apply, hy, hx]
  · intro x y hx hy z
    simp only [map_add, LinearMap.add_apply, hx, hy]

theorem repr_eta {ι : Type} (η : M →ₛₗ[algebraMap B Ω] Mc) (b : Module.Basis ι B M) (b' : Module.Basis ι Ω Mc)
    (hb : ∀ k, η (b k) = b' k) (u : M) (β : ι) : b'.repr (η u) β = algebraMap B Ω (b.repr u β) := by
  let g : B →ₛₗ[algebraMap B Ω] Ω :=
    { toFun := algebraMap B Ω, map_add' := map_add _, map_smul' := fun r x => by simp [smul_eq_mul] }
  have h := b.ext (f₁ := (b'.coord β).comp η) (f₂ := g.comp (b.coord β)) (fun k => by
    simp only [LinearMap.comp_apply, hb, Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply]
    split_ifs <;> simp [g])
  exact LinearMap.congr_fun h u

theorem indep_zero {ι κ : Type} [Fintype κ] (η : M →ₛₗ[algebraMap B Ω] Mc) (b : Module.Basis ι B M)
    (b' : Module.Basis ι Ω Mc) (hb : ∀ k, η (b k) = b' k) (ω : κ → Ω) (hω : LinearIndependent B ω)
    (u : κ → M) (h : ∑ j, ω j • η (u j) = 0) (j : κ) : u j = 0 := by
  apply b.repr.injective
  ext β
  have h1 := congrArg (fun m => b'.repr m β) h
  simp only [map_sum, map_smul, Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.smul_apply, smul_eq_mul,
    repr_eta η b b' hb, map_zero, Finsupp.coe_zero, Pi.zero_apply] at h1
  have h2 : ∑ j, (b.repr (u j) β) • ω j = 0 := by
    rw [← h1]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [Algebra.smul_def, mul_comm]
  have h3 := Fintype.linearIndependent_iff.mp hω (fun j => b.repr (u j) β) h2 j
  simp [h3]

theorem expand [IsDomain B] [IsPrincipalIdealRing B] (hinj : Function.Injective (algebraMap B Ω))
    (S : Finset Ω) : ∃ (κ : Type) (_ : Fintype κ) (ω : κ → Ω) (co : Ω → κ → B), LinearIndependent B ω ∧
      ∀ x ∈ S, x = ∑ j, algebraMap B Ω (co x j) * ω j := by
  have : Module.IsTorsionFree B Ω := ⟨fun r hr x y hxy => by
      have h0 : algebraMap B Ω r ≠ 0 := fun h => hr.ne_zero (hinj (h.trans (map_zero _).symm))
      simp only [Algebra.smul_def] at hxy
      exact mul_left_cancel₀ h0 hxy⟩
  let L := Submodule.span B (S : Set Ω)
  have : Module.Finite B L := Module.Finite.iff_fg.mpr (Submodule.fg_span S.finite_toSet)
  have : Module.Free B L := Module.free_of_finite_type_torsion_free'
  let b := Module.Free.chooseBasis B L
  refine ⟨Module.Free.ChooseBasisIndex B L, inferInstance, fun j => (b j : Ω),
    fun x j => if h : x ∈ L then b.repr ⟨x, h⟩ j else 0, ?_, ?_⟩
  · exact b.linearIndependent.map' L.subtype (Submodule.ker_subtype L)
  · intro x hx
    have hxL : x ∈ L := Submodule.subset_span hx
    simp only [dif_pos hxL]
    have h := congrArg Subtype.val (b.sum_repr ⟨x, hxL⟩)
    simp only [Submodule.coe_sum, Submodule.coe_smul, Algebra.smul_def] at h
    exact h.symm

end PartA

section PartA2
variable {B Ω : Type} [CommRing B] [Field Ω] [Algebra B Ω] {I : Type}

theorem annihilation_descends_from_base_change [IsDomain B] [IsPrincipalIdealRing B] (hinj : Function.Injective (algebraMap B Ω)) (θ : I → Ω)
    {M Mc : Type} [AddCommGroup M] [Module B M] [ArtinAllFields.Ch.DifferentialGrading M] [AddCommGroup Mc] [Module Ω Mc] [ArtinAllFields.Ch.DifferentialGrading Mc]
    (hMc : ArtinAllFields.Ch.IsDifferentialGraded Ω Mc) (e : DGBaseChange (algebraMap B Ω) M Mc)
    (a : I → Module.End B M) (ac : I → Module.End Ω Mc) (hea : ∀ i z, e.η (a i z) = ac i (e.η z))
    (k : ℤ) (s : Finset M) (hs : ∀ z ∈ s, z ∈ ArtinAllFields.Ch.DifferentialGrading.X (M := M) k ∧ ArtinAllFields.Ch.d z = 0)
    (Tc : FreeAlgebra Ω I) (hθ : FreeAlgebra.lift Ω θ Tc ≠ 0)
    (hkill : ∀ z ∈ ArtinAllFields.Ch.DifferentialGrading.X (M := Mc) k, ArtinAllFields.Ch.d z = 0 → ∃ y, FreeAlgebra.lift Ω ac Tc z = ArtinAllFields.Ch.d y) :
    ∃ T : FreeAlgebra B I, FreeAlgebra.lift B θ T ≠ 0 ∧ ∀ z ∈ s, ∃ y, FreeAlgebra.lift B a T z = ArtinAllFields.Ch.d y := by
  classical
  obtain ⟨ι, b, b', hbb'⟩ := e.bc
  have hY : ∀ z ∈ s, ∃ y, FreeAlgebra.lift Ω ac Tc (e.η z) = ArtinAllFields.Ch.d y := fun z hz =>
    hkill _ (e.deg k z (hs z hz).1) (by rw [← e.d, (hs z hz).2, map_zero])
  choose! Y hY using hY
  obtain ⟨J, _, c, t, hTc⟩ := toAlg_rep (B := B) Tc
  let S : Finset Ω := Finset.univ.image c ∪
    s.biUnion (fun z => (b'.repr (Y z)).support.image (b'.repr (Y z)))
  obtain ⟨κ, _, ω, co, hω, hco⟩ := expand hinj S
  have hcS : ∀ i, c i ∈ S := fun i => Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))
  have hyS : ∀ z ∈ s, ∀ β ∈ (b'.repr (Y z)).support, b'.repr (Y z) β ∈ S := fun z hz β hβ =>
    Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨z, hz, Finset.mem_image_of_mem _ hβ⟩)
  let T : κ → FreeAlgebra B I := fun j => ∑ i, co (c i) j • t i
  have hθsum : FreeAlgebra.lift Ω θ Tc = ∑ j, ω j * FreeAlgebra.lift B θ (T j) := by
    rw [hTc]
    simp only [T, map_sum, map_smul, lift_toAlg_θ]
    simp only [smul_eq_mul, Algebra.smul_def, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    conv_lhs => rw [hco (c i) (hcS i)]
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl (fun j _ => by ring)
  obtain ⟨j0, hj0⟩ : ∃ j, FreeAlgebra.lift B θ (T j) ≠ 0 := by
    by_contra hcon
    simp only [not_exists, not_not] at hcon
    apply hθ
    rw [hθsum]
    simp [hcon]
  refine ⟨T j0, hj0, fun z hz => ?_⟩
  let Y' : κ → M := fun j => ∑ β ∈ (b'.repr (Y z)).support, co (b'.repr (Y z) β) j • b β
  refine ⟨Y' j0, ?_⟩
  have hYz : Y z = ∑ β ∈ (b'.repr (Y z)).support, b'.repr (Y z) β • b' β := by
    conv_lhs => rw [← b'.linearCombination_repr (Y z)]
    rfl
  have h1 : ∑ j, ω j • e.η (FreeAlgebra.lift B a (T j) z) = FreeAlgebra.lift Ω ac Tc (e.η z) := by
    rw [hTc]
    simp only [T, map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply,
      lift_toAlg_apply e.η a ac hea, map_smulₛₗ, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [← Finset.sum_smul]
    congr 1
    conv_rhs => rw [hco (c i) (hcS i)]
    exact Finset.sum_congr rfl (fun j _ => by ring)
  have h3 : ∑ j, ω j • e.η (Y' j) = Y z := by
    rw [hYz]
    simp only [Y', map_sum, map_smulₛₗ, hbb', Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun β hβ => ?_)
    rw [← Finset.sum_smul]
    congr 1
    conv_rhs => rw [hco _ (hyS z hz β hβ)]
    exact Finset.sum_congr rfl (fun j _ => by ring)
  have h2 : ∑ j, ω j • e.η (ArtinAllFields.Ch.d (Y' j)) = ArtinAllFields.Ch.d (Y z) := by
    rw [← h3, map_sum]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [e.d, hMc.d_smul]
  have key : ∑ j, ω j • e.η (FreeAlgebra.lift B a (T j) z - ArtinAllFields.Ch.d (Y' j)) = 0 := by
    simp only [map_sub, smul_sub, Finset.sum_sub_distrib, h1, h2, hY z hz, sub_self]
  exact sub_eq_zero.mp (indep_zero e.η b b' hbb' ω hω _ key j0)

end PartA2

end ThetaMeasures.EfAuto.CharacteristicZeroChains.KillAux

namespace ThetaMeasures.EfAuto.CharacteristicZeroChains
open KillAux

theorem s2Kill_holds : S2Kill := by
  intro B Ω _ _ _ _ φ hφ q hq hqm I θ M Mc _ _ _ _ _ _ hM hMc hfree e a ac hea had hadeg k hfg hTc
  letI := φ.toAlgebra
  obtain ⟨sk, hsk, hspank⟩ := hfg k (Set.mem_insert k _)
  obtain ⟨s1, hs1, hspan1⟩ := hfg (k - 1) (Set.mem_insert_of_mem _ rfl)
  obtain ⟨Tc, hθc, hkill⟩ := hTc
  obtain ⟨T, hθT, hTs⟩ := annihilation_descends_from_base_change (B := B) (Ω := Ω) hφ θ hMc e a ac hea k sk hsk Tc hθc hkill
  obtain ⟨hUd, hUdeg⟩ := lift_d hM a had hadeg T
  have hUk : ∀ z ∈ ArtinAllFields.Ch.DifferentialGrading.X (M := M) k, ArtinAllFields.Ch.d z = 0 →
      ∃ y, FreeAlgebra.lift B a T z = ArtinAllFields.Ch.d y := by
    intro z hz hdz
    obtain ⟨c, y, rfl⟩ := hspank z hz hdz
    choose! Y hY using hTs
    refine ⟨∑ x ∈ sk, c x • Y x + FreeAlgebra.lift B a T y, ?_⟩
    rw [map_add, map_sum, map_add, map_sum, hUd]
    congr 1
    refine Finset.sum_congr rfl (fun x hx => ?_)
    rw [map_smul, hY x hx, hM.d_smul]
  obtain ⟨m, hm⟩ := annihilation_of_cycles_to_boundaries hM k q hq hqm s1 hs1 hspan1 (FreeAlgebra.lift B a T) hUdeg hUk
  exact ⟨T, m, hθT, by rw [map_smul]; exact hm⟩

end ThetaMeasures.EfAuto.CharacteristicZeroChains
