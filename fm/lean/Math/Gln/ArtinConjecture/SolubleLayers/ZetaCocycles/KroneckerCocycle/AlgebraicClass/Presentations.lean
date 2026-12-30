import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.AlgebraicClass.LeadingCoefficients
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.GeneralisedFraction
noncomputable section
open Matrix Filter Topology Set
open scoped Real ComplexOrder
namespace ArtinSoluble.Z.K.AlgClass
variable {J : Type} [Fintype J] {L L' : Submodule ℤ (J → ℂ)} {H H' : Matrix J J ℂ} {θ θ' F F' G : (J → ℂ) → ℂ} {X X' : Set (J → ℂ)}
variable [DecidableEq J] {d : ℕ} {o : Fin d ≃ J} {M Z Z' : Set (J → ℂ)} {α α' : Frac J} {a a' : Fin d → (J → ℂ) → ℂ}

theorem pres_lev (hL : IsLat L) (h : IsPres o (tors L) Z α X F a) : ∀ᶠ B : Lev L in atBot, IsAff B.1 X ∧ ∀ i, IsReg B.1 X (a i) := by
  obtain ⟨L', e, h1, h2⟩ := h.reg
  exact (Lev.eventually_le e).mono fun B le => ⟨h1.mono (B.lat hL) le, fun i => (h2 i).mono (B.lat hL) le⟩

theorem pres_inter (hL : IsLat L) (h : IsPres o (tors L) Z α X F a) (h' : IsPres o (tors L) Z α' X' F' a') :
    IsPres o (tors L) Z α (X ∩ X') F a := by
  obtain ⟨B, x, y⟩ := ((pres_lev hL h).and (pres_lev hL h')).exists
  exact ⟨⟨B, B.2.2, x.1.inter y.1, fun i => (x.2 i).subset inter_subset_left⟩, natAlg_anti inter_subset_left h.mem,
    subset_inter h.subset h'.subset, fun z hz => h.zeros z hz.1, h.polar, h.support⟩

theorem pres_enlarge (h : IsPres o M Z α X F a) (h1 : Z ⊆ Z') (h2 : Z' ⊆ X) : IsPres o M Z' α X F a := by
  refine ⟨h.reg, h.mem, h2, fun z x y => h1 (h.zeros z x y), fun x hx => ?_, fun x hx => h.support x (mt (@h1 x) hx)⟩
  by_cases hZ : x ∈ Z; · exact h.polar x hZ
  obtain ⟨k, hk⟩ := not_forall.1 (mt (h.zeros x (h2 hx)) hZ)
  obtain ⟨L, -, aff, reg⟩ := h.reg
  have nh := aff.isOpen.mem_nhds (h2 hx)
  have an := (reg k).analyticAt nh
  let w (i) (z : J → ℂ) := (z - x) (o i) / a k z
  have hw : ∀ i, AnalyticAt ℂ (w i) x := fun i =>
    (((ContinuousLinearMap.proj (o i) : (J → ℂ) →L[ℂ] ℂ).analyticAt x).sub analyticAt_const).div an hk
  let D : Matrix (Fin d) (Fin d) ℂ := .of fun _ j => if j = k then 1 else 0
  refine ⟨0, 0, fun i j z => w i z * D i j, fun j z => (if j = o k then D.det else 0) * (F z / a k z * ∏ i ∈ .erase .univ k, w i z),
    fun i j => (hw i).mul analyticAt_const, fun j => analyticAt_const.mul (((Fr.analyticAt_of_mem_natAlg nh h.mem).div an hk).mul
      (Finset.analyticAt_fun_prod _ fun i _ => hw i)), by simp [h.support x hZ], ?_⟩
  filter_upwards [an.continuousAt.eventually_ne hk] with z hz
  refine ⟨fun i => by simp [D, w, hz], ?_⟩
  rw [det_mul_column (w · z) D, ← Finset.mul_prod_erase _ _ (Finset.mem_univ k)]
  generalize ∏ i ∈ Finset.univ.erase k, w i z = u
  simp [w]; ring

theorem pres_smul (h : IsPres o M Z α X F a) (c : ℂ) : IsPres o M Z (c • α) X (c • F) a := by
  simpa [sub_smul] using h.add h (c - 1)

theorem pres_act [Nonempty J] (hZ : Stable L Z) (hX : IsAff L X) (ha : ∀ i, IsReg L X (a i)) (h : IsPres o (tors L) Z α X F a)
    (μ : GA L) : IsPres o (tors L) Z (act _ μ α) X (act ℂ μ F) a := by
  induction μ using GA.ind with
  | add a b x y => simpa using x.add y 1
  | smul c a x => simpa using pres_smul x c
  | tr b =>
    rw [act_tr, act_tr]
    refine ⟨h.reg, nat_translate (.inr hX) h.mem b.2, h.subset, h.zeros, fun x hx => Fr.translate (h.polar _ (hZ x hx b b.2)) ?_,
      fun x hx => h.support _ fun m => hx (by simpa using hZ _ m _ (neg_mem b.2))⟩
    filter_upwards [hX.isOpen.mem_nhds (h.subset hx)] with z hz
    exact ⟨rfl, fun i => (ha i).periodic b.2 hz ((hX.add_mem_iff b.2).2 hz)⟩

theorem inv_mulVec (g : GL J ℂ) (z : J → ℂ) : g⁻¹.val *ᵥ g.val *ᵥ z = z := by rw [mulVec_mulVec, g.inv_mul, one_mulVec]

theorem exists_pull (g : GL J ℂ) (L : Submodule ℤ (J → ℂ)) : ∃ L' : Submodule ℤ (J → ℂ), tors L' = (g.val *ᵥ ·) ⁻¹' tors L ∧
    ∀ {H}, (IsPol L H → IsPol L' (pullbackHermitianForm g.val H)) ∧ ∀ {θ}, θ ∈ theta L H → (fun z => θ (g.val *ᵥ z)) ∈ theta L' (pullbackHermitianForm g.val H) := by
  let e : (J → ℂ) ≃L[ℝ] (J → ℂ) := ((GeneralLinearGroup.toLin g).toLinearEquiv.restrictScalars ℝ).toContinuousLinearEquiv
  refine ⟨ZLattice.comap ℝ L e.toLinearMap, Set.ext fun z => exists_congr fun m => and_congr_right' ?_, fun {H} =>
    ⟨fun h => ⟨?_, posDef_pullbackHermitianForm e.injective h.pos, fun a ha b hb => ?_⟩, fun h => comp_mem_theta h _ fun _ h => h⟩⟩
  · rw [← mulVec_smul]; rfl
  · have := h.lat.discrete
    have : IsZLattice ℝ L := ⟨h.lat.span⟩
    exact ⟨inferInstance, IsZLattice.span_top⟩
  · rw [herm_pullbackHermitianForm]; exact h.even _ ha _ hb

theorem nat_pull (g : GL J ℂ) (h : F ∈ natAlg M X) :
    (fun z => F (g.val *ᵥ z)) ∈ natAlg ((g.val *ᵥ ·) ⁻¹' M) ((g.val *ᵥ ·) ⁻¹' X) := by
  induction h using Algebra.adjoin_induction with
  | algebraMap c => exact Subalgebra.algebraMap_mem _ c
  | add _ _ _ _ a b => exact add_mem a b
  | mul _ _ _ _ a b => exact mul_mem a b
  | mem G h =>
    obtain ⟨L, rfl, h⟩ := h
    obtain ⟨L', e, k⟩ := exists_pull g L
    refine Algebra.subset_adjoin ⟨L', e, h.imp (fun ⟨H, h, _, a, _, b, e⟩ => ⟨_, k.1 h, _, k.2 a, _, k.2 b, fun z hz => e _ hz⟩)
      fun ⟨H, h, θ, a, v, e⟩ => ⟨_, k.1 h, _, k.2 a, g⁻¹.val *ᵥ v, fun z hz => ⟨(e _ hz).1, (e _ hz).2.trans ?_⟩⟩⟩
    have : HasFDerivAt (fun z => θ (g.val *ᵥ z)) _ z :=
      (a.1 (g.val *ᵥ z)).differentiableAt.hasFDerivAt.comp z g.val.mulVecLin.toContinuousLinearMap.hasFDerivAt
    rw [this.fderiv]; simp

theorem pres_push (g : GL J ℂ) (h : IsPres o M Z α X F a) : IsPres o ((g⁻¹.val *ᵥ ·) ⁻¹' M) ((g⁻¹.val *ᵥ ·) ⁻¹' Z) (push g α)
    ((g⁻¹.val *ᵥ ·) ⁻¹' X) (fun z => F (g⁻¹.val *ᵥ z)) fun i z => a i (g⁻¹.val *ᵥ z) := by
  obtain ⟨L, rfl, aff, reg⟩ := h.reg
  obtain ⟨L', e, k⟩ := exists_pull g⁻¹ L
  refine ⟨⟨L', e, ?_, fun i => ?_⟩, nat_pull _ h.mem, fun _ m => h.subset m, fun _ => h.zeros _, fun x hx => ?_, fun x hx => ?_⟩
  · obtain ⟨H, pol, _, a, rfl⟩ := aff; exact ⟨_, k.1 pol, _, k.2 a, rfl⟩
  · obtain ⟨H, h, _, a, _, b, e⟩ := reg i; exact ⟨_, k.1 h, _, k.2 a, _, k.2 b, fun z hz => e _ hz⟩
  · have nh := aff.isOpen.mem_nhds (h.subset hx)
    have := Polar.push (α := α) (h.polar _ hx) (Fr.analyticAt_of_mem_natAlg nh h.mem) (fun i => (reg i).analyticAt nh) g
    rwa [show g.val *ᵥ g⁻¹.val *ᵥ x = x from inv_mulVec g⁻¹ x] at this
  · ext u; exact mul_eq_zero_of_right _ (congrFun (h.support _ hx) _)

theorem conv_pull {B : Type} [AddCommGroup B] [Module ℂ B] (g : GL J ℂ) (D : B →ₗ[ℂ] B) (ν : (J → ℂ) →₀ ℂ) (f : (J → ℂ) → B) (r : ℕ) :
    (conv (A := B) ν ^ r) (fun z => D (f (g.val *ᵥ z))) = fun z => D ((conv (A := B) (ν.mapDomain (g.val *ᵥ ·)) ^ r) f (g.val *ᵥ z)) := by
  induction r with
  | zero => rfl
  | succ r ih =>
    simp only [pow_succ', Module.End.mul_apply, ih]
    generalize (conv (A := B) (ν.mapDomain (g.val *ᵥ ·)) ^ r) f = f
    ext z
    rw [conv, conv, Finsupp.sum_mapDomain_index_inj (Function.LeftInverse.injective (inv_mulVec g))]
    simp [Finsupp.sum, mulVec_sub]

variable {Γ : Type} [Group Γ] {ρ : Γ →* GL J ℂ} {I : Type} [MulAction Γ I] (A : Atlas ρ I)

theorem mem_cover {z} : (∃ i, z ∈ A.U i) ↔ z ∉ A.Z := by rw [← mem_iUnion, A.cover]; rfl

theorem exists_pol : ∃ H, IsPol A.L H := (A.aff ((mem_cover A).2 A.Z_zero).choose).imp fun _ h => h.1

theorem lat : IsLat A.L := (exists_pol A).choose_spec.lat

theorem stable_Z : Stable A.L A.Z := by
  obtain ⟨s, -, e⟩ := A.Z_eq
  rw [e]; exact fun z ⟨x, hx, h⟩ a ha => ⟨x, hx, by rw [add_sub_right_comm]; exact add_mem h ha⟩

theorem preimage_eq (h : ∀ γ, ∀ z ∈ X, (ρ γ).val *ᵥ z ∈ X) (γ) : ((ρ γ).val *ᵥ ·) ⁻¹' X = X :=
  Set.ext fun z => ⟨fun m => by simpa only [map_inv, inv_mulVec] using h γ⁻¹ _ m, h γ z⟩

theorem preimage_tors (γ) : ((ρ γ).val *ᵥ ·) ⁻¹' tors A.L = tors A.L :=
  preimage_eq (X := tors A.L) (fun γ z ⟨m, hm, e⟩ => ⟨m, hm, by rw [← mulVec_smul]; exact A.L_smul γ _ e⟩) γ

theorem preimage_Z (γ) : ((ρ γ).val *ᵥ ·) ⁻¹' A.Z = A.Z :=
  compl_injective (preimage_eq (X := A.Zᶜ) (fun γ z h =>
    let ⟨i, hi⟩ := (mem_cover A).2 h; (mem_cover A).1 ⟨_, A.U_smul γ i z hi⟩) γ)

theorem fracs_kill (h : α ∈ A.fracs) : ∀ ν ∈ A.kill, ∃ r : ℕ, (conv (A := (J → ℂ) → ℂ) ν ^ r) α = 0 := by
  simpa using h.2

theorem fracs_push (γ : Γ) (h : α ∈ A.fracs) : push (ρ γ) α ∈ A.fracs := by
  constructor
  · have h := h.1
    rw [SetLike.mem_coe] at h ⊢
    generalize hS : Submodule.span ℂ (M := Frac J) _ = S at h ⊢
    let R : Subalgebra ℂ (Frac J) :=
      { carrier := {f | S ≤ S.comap (.mulLeft ℂ f)}
        mul_mem' := fun a b x hx => by simpa [mul_assoc] using a (b hx)
        add_mem' := fun a b x hx => by simpa [add_mul] using S.add_mem (a hx) (b hx)
        algebraMap_mem' := fun c x hx => S.smul_mem c hx }
    have hR : ∀ e e' : J → ℕ, (fun l u => ∏ j, u j ^ e j * star (l j) ^ e' j : Frac J) ∈ R := fun k k' =>
      hS.ge.trans <| Submodule.span_le.2 fun _ ⟨φ, m, e, e', h1, h2, h3, eq⟩ => hS.le <|
        Submodule.subset_span ⟨φ, m, k + e, k' + e', h1, h2, h3, by
          rw [eq]; ext l u; simp [pow_add, Finset.prod_mul_distrib]; ring⟩
    have r1 : ∀ j, (fun _ u => u j : Frac J) ∈ R := fun j => by simpa [Pi.single_apply] using hR (Pi.single j 1) 0
    have r2 : ∀ j, (fun l _ => star (l j) : Frac J) ∈ R := fun j => by simpa [Pi.single_apply] using hR 0 (Pi.single j 1)
    refine (hS.ge.trans (Submodule.span_le.2 ?_) : S ≤ S.comap (push (ρ γ))) h
    rintro _ ⟨φ, m, e, e', h1, h2, h3, rfl⟩
    have s0 : (fun l _ => φ ((ρ γ⁻¹).val *ᵥ l) : Frac J) ∈ S := hS.le <| Submodule.subset_span
      ⟨fun l => φ ((ρ γ⁻¹).val *ᵥ l), m, 0, 0, h1, fun l a ha => by
        simp only [mulVec_add, mulVec_smul]; exact h2 _ _ (A.L_smul _ a ha),
        fun l hl => h3 _ fun m => hl ((preimage_Z A γ⁻¹).le m), by simp⟩
    have r : (ρ γ).val.det • ∏ j, (∑ i, (ρ γ).val i j • (fun _ u => u i : Frac J)) ^ e j *
        (∑ i, star ((ρ γ⁻¹).val j i) • (fun l _ => star (l i) : Frac J)) ^ e' j ∈ R :=
      R.smul_mem (prod_mem fun j _ => mul_mem (pow_mem (sum_mem fun i _ => R.smul_mem (r1 i) _) _)
        (pow_mem (sum_mem fun i _ => R.smul_mem (r2 i) _) _)) _
    refine Set.mem_of_eq_of_mem (s := (S : Set (Frac J))) ?_ (r s0)
    ext l u
    simp [push, vecMul, mulVec, dotProduct, mul_comm (u _)]; ring
  · suffices ∀ ν ∈ A.kill, ∃ r : ℕ, (conv (A := (J → ℂ) → ℂ) ν ^ r) (push (ρ γ) α) = 0 by simpa using this
    intro ν hν
    obtain ⟨r, hr⟩ := fracs_kill A h _ (A.kill_smul γ⁻¹ ν hν)
    refine ⟨r, (conv_pull (ρ γ)⁻¹ ((ρ γ).val.det • LinearMap.funLeft ℂ ℂ (· ᵥ* (ρ γ).val)) ν α r).trans ?_⟩
    rw [← map_inv, hr]; exact funext fun _ => map_zero _

variable (o) in
theorem exists_pres : ∃ (X : _) (a : Fin d → _), IsAff A.L X ∧ A.Z ⊆ X ∧ (∀ i, IsReg A.L X (a i)) ∧ (∀ z ∈ A.Z, ∀ i, a i z = 0) ∧
    ∀ α ∈ A.fracs, ∀ᶠ n : ℕ in atTop, ∃ F, IsPres o (tors A.L) A.Z α X F fun i => a i ^ n.factorial := by
  obtain ⟨H, pol⟩ := exists_pol A
  obtain ⟨s, -, eZ⟩ := A.Z_eq
  obtain ⟨X, t, aff, reg, hz, hd⟩ := Variety.exists_cut pol s
  refine ⟨X, t ∘ o, aff, fun z h => ((hz z).1 (eZ.le h)).1, fun _ => reg _, fun z h _ => ((hz z).1 (eZ.le h)).2 _, fun α h => ?_⟩
  replace h := h.1
  rw [SetLike.mem_coe] at h
  generalize hS : Set.ofPred (α := Frac J) _ = S at h
  have gen : ∀ α ∈ S, ∀ᶠ n : ℕ in atTop, ∃ F, IsPres o (tors A.L) A.Z α X F fun i => t (o i) ^ n.factorial := by
    rw [← hS]
    rintro _ ⟨φ, m, e, e', h1, h2, h3, rfl⟩
    obtain ⟨B, hB⟩ : ∃ B : Lev A.L, ∀ b ∈ B.1, ∃ a ∈ A.L, m • a = b := by
      have le : A.L.map (m • .id) ≤ A.L := by rintro _ ⟨a, ha, rfl⟩; exact nsmul_mem ha m
      exact ⟨⟨_, le, (tors_mono le).antisymm fun x ⟨k, hk, e⟩ => ⟨m * k, by positivity, _, e, (mul_smul m k x).symm⟩⟩, fun _ h => h⟩
    obtain ⟨s', -, hs'⟩ := B.exists_finset pol.lat s
    obtain ⟨F, hF⟩ := exists_isPres (o := o) (Z := A.Z) (B.aff aff) (fun i => (reg (o i)).mono (B.lat pol.lat) B.2.1) s'
      (by simpa only [hs'] using eZ) (by simp only [eZ, hz, o.surjective.forall]) (fun x hx => by
        simp only [(hd x ((hs' x).1 ⟨x, hx, by simp⟩) _).fderiv]
        refine Fintype.linearIndependent_iff.2 fun c hc i => ?_
        simpa [Pi.single_apply] using DFunLike.congr_fun hc (Pi.single (o i) 1))
      (fun l b hb => by obtain ⟨a, ha, rfl⟩ := hB b hb; exact h2 l a ha) h3 e e'
    rw [B.2.2] at hF
    filter_upwards [eventually_ge_atTop (∑ j, e j + 1)] with n hn
    obtain ⟨_ | k, hk⟩ := Nat.dvd_factorial (Nat.succ_pos _) hn
    · exact (n.factorial_ne_zero hk).elim
    · simp only [hk, pow_mul]; exact ⟨_, hF.pow k⟩
  induction h using Submodule.span_induction with
  | mem α h => exact gen α h
  | zero => exact gen 0 (hS.le ⟨0, 1, 0, 0, by simp, by simp, by simp, by ext; simp⟩)
  | add _ _ _ _ a b => filter_upwards [a, b] with n ⟨F, a⟩ ⟨F', b⟩; exact ⟨F + F', by simpa using a.add b 1⟩
  | smul c _ _ a => filter_upwards [a] with n ⟨F, a⟩; exact ⟨_, pres_smul a c⟩

end ArtinSoluble.Z.K.AlgClass
