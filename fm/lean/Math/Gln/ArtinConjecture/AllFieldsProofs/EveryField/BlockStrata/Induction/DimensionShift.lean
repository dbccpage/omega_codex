import Gln.ArtinConjecture.AllFieldsProofs.EveryField.BlockStrata.Induction.ExactChains
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.BlockStrata.Induction.Defs
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.BlockStrata.Induction.Exactness
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.BlockStrata.Unipotent.RestrictedSystems
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.BlockStrata.Unipotent.ParabolicLinearAlgebra
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Classical
namespace ArtinAllFieldsProofs.StrataBlockAnnihilation.FiniteLevelNormalSubgroup
open CategoryTheory ArtinAllFields.Ch ArtinAllFields.Cx ArtinAllFields.EF.Sh Function Topology

section generic
variable {R : Type} [CommRing R] {M₁ M₀ M₂ : Type} [AddCommGroup M₁] [Module R M₁] [AddCommGroup M₀] [Module R M₀]
  [AddCommGroup M₂] [Module R M₂] [DifferentialGrading M₁] [DifferentialGrading M₀] [DifferentialGrading M₂]

omit [DifferentialGrading M₁] [DifferentialGrading M₀] in
theorem pow_comm' {f : M₁ →ₗ[R] M₀} {T₁ : Module.End R M₁} {T₀ : Module.End R M₀} (h : ∀ x, T₀ (f x) = f (T₁ x)) (e : ℕ) :
    ∀ x, (T₀ ^ e) (f x) = f ((T₁ ^ e) x) := by
  induction e with
  | zero => simp
  | succ e ih =>
    intro x
    simp only [pow_succ, Module.End.mul_apply]
    rw [h, ih]

omit [Module R M₀] in
theorem hom_add_zero {n : ℤ} {x : M₀} (h : x ∈ DifferentialGrading.X (n + 0)) : x ∈ DifferentialGrading.X n := by rwa [add_zero] at h

def Below (T : Module.End R M₀) (a : ℕ) (n : ℤ) : Prop :=
  ∀ j < n, ∀ x ∈ DifferentialGrading.X (M := M₀) j, DifferentialGrading.d x = 0 → ∃ y, DifferentialGrading.d y = (T ^ a) x

theorem step {i : M₁ →ₗ[R] M₀} {q : M₀ →ₗ[R] M₂} (s : IsSES i q) (g₁ : IsDifferentialGraded R M₁) (g₀ : IsDifferentialGraded R M₀) (g₂ : IsDifferentialGraded R M₂)
    (di : Deg 0 i) (dq : Deg 0 q) {T₁ : Module.End R M₁} {T₀ : Module.End R M₀} {T₂ : Module.End R M₂} (hT : IsHom 0 T₀)
    (ci : ∀ x, T₀ (i x) = i (T₁ x)) (cq : ∀ x, T₂ (q x) = q (T₀ x)) {a e : ℕ} {n : ℤ} (h₁ : Below T₁ a n)
    (h₀ : ∀ x, DifferentialGrading.d x = 0 → ∃ y, DifferentialGrading.d y = (T₀ ^ e) x) : Below T₂ (e + a) (n + 1) := by
  intro j lt w hw dw
  obtain ⟨x₀, hx₀⟩ := s.surj w
  set x := g₀.part j x₀ with hx
  have qx : q x = w := by
    have k := dq.map_part g₀ g₂ j x₀
    rw [hx₀, add_zero, g₂.part_self hw] at k
    exact k
  obtain ⟨u₀, hu₀⟩ := (s.exact (DifferentialGrading.d x)).1 (by rw [← s.right, qx, dw])
  set u := g₁.part (j - 1) u₀ with hu
  have iu : i u = DifferentialGrading.d x := by
    have k := di.map_part g₁ g₀ (j - 1) u₀
    rw [hu₀, add_zero, g₀.part_self (g₀.d_mem (g₀.part_mem j x₀))] at k
    exact k
  have du : DifferentialGrading.d u = 0 := s.inj (by rw [← s.left, iu, s.dd, map_zero])
  obtain ⟨y₁, hy₁⟩ := h₁ (j - 1) (by omega) u (g₁.part_mem _ _) du
  have cd : ∀ k z, DifferentialGrading.d ((T₀ ^ k) z) = (T₀ ^ k) (DifferentialGrading.d z) := fun k z => by
    induction k generalizing z with
    | zero => simp
    | succ k ih => rw [pow_succ, Module.End.mul_apply, Module.End.mul_apply, ih, hT.comm]
  have dz : DifferentialGrading.d ((T₀ ^ a) x - i y₁) = 0 := by
    rw [map_sub, cd, s.left, hy₁, ← iu, pow_comm' ci, sub_self]
  obtain ⟨y, hy⟩ := h₀ _ dz
  refine ⟨q y, ?_⟩
  rw [s.right, hy, ← pow_comm' cq, map_sub, (s.exact (i y₁)).2 ⟨y₁, rfl⟩, sub_zero, ← pow_comm' cq, qx, pow_add,
    Module.End.mul_apply]

theorem Below.top {T : Module.End R M₀} {a L : ℕ} (hg : IsDifferentialGraded R M₀) (hT : IsHom 0 T) (h : Below T a (L + 1))
    (hL : ∀ n : ℤ, (L : ℤ) < n → ∀ x ∈ DifferentialGrading.X (M := M₀) n, DifferentialGrading.d x = 0 → ∃ y, DifferentialGrading.d y = x) :
    ∀ x, DifferentialGrading.d x = 0 → ∃ y, DifferentialGrading.d y = (T ^ a) x := by
  suffices k : ∀ x, ∀ x', x' = x → (∀ j, DifferentialGrading.d (hg.part j x') = 0) → ∃ y, DifferentialGrading.d y = (T ^ a) x by
    exact fun x dx => k x x rfl fun j => by rw [hg.d_part, dx, map_zero]
  have cd : ∀ k z, DifferentialGrading.d ((T ^ k) z) = (T ^ k) (DifferentialGrading.d z) := fun k z => by
    induction k generalizing z with
    | zero => simp
    | succ k ih => rw [pow_succ, Module.End.mul_apply, Module.End.mul_apply, ih, hT.comm]
  have key : ∀ j, ∀ x ∈ DifferentialGrading.X (M := M₀) j, DifferentialGrading.d x = 0 → ∃ y, DifferentialGrading.d y = (T ^ a) x := fun j x m dx => by
    by_cases l : j < (L : ℤ) + 1
    · exact h j l x m dx
    · obtain ⟨y, rfl⟩ := hL j (by omega) x m dx
      exact ⟨(T ^ a) y, cd a y⟩
  intro x x' e hc
  subst e
  have sum : ∀ x : M₀, ∃ s : Finset ℤ, ∀ t, s ⊆ t → ∑ j ∈ t, hg.part j x = x := hg.induct
    (fun i x m => ⟨{i}, fun t st => by simp [hg.part_apply _ m, Finset.singleton_subset_iff.1 st]⟩)
    fun x y ⟨s, a⟩ ⟨s', b⟩ => ⟨s ∪ s', fun t st => by
      simp [Finset.sum_add_distrib, a t (Finset.union_subset_left st), b t (Finset.union_subset_right st)]⟩
  obtain ⟨s, hs⟩ := sum x'
  rw [← hs s subset_rfl, map_sum]
  choose y hy using fun j => key j (hg.part j x') (hg.part_mem j x') (hc j)
  exact ⟨∑ j ∈ s, y j, by rw [map_sum]; exact Finset.sum_congr rfl fun j _ => hy j⟩

end generic

variable {p N M : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K] {R : Type} [CommRing R] [Algebra ℤ_[p] R]
  {X : Side p K} {S : Set (Pl K)} {δ : Fin N → (Af K)ˣ →* Rˣ} {B : Blk N M K} {A₁ A : Set (Pos K)} {k : ℕ}

variable (X S δ B A₁ A k) in
abbrev opT (z : ArtinAllFields.Ch.par (EndAndLeviPositions.stp N K k)) (c : R) (V : Rep.{0} R (GA K M)) :
    Module.End R (Psi X (blockCoefficients X S δ B V) A₁ A k).Ch :=
  conjMap (flatB X (blockCoefficients X S δ B V) A₁ A k) (rad (EndAndLeviPositions.stp N K k)) z - c • LinearMap.id

variable (X S δ B A₁ A k) in
theorem isMap_conj (z : ArtinAllFields.Ch.par (EndAndLeviPositions.stp N K k)) (V : Rep.{0} R (GA K M)) : ∃ f, (Psi X (blockCoefficients X S δ B V) A₁ A k).IsMap
    (Psi X (blockCoefficients X S δ B V) A₁ A k) f ((flatB X (blockCoefficients X S δ B V) A₁ A k).act z) ((flatB X (blockCoefficients X S δ B V) A₁ A k).ρ z) :=
  ⟨_, conj_isMap StratumShapiroLemma.valid_flat (rad (EndAndLeviPositions.stp N K k)) (rad_normal _) z⟩

theorem isHom_opT (z : ArtinAllFields.Ch.par (EndAndLeviPositions.stp N K k)) (c : R) (V : Rep.{0} R (GA K M)) : IsHom 0 (opT X S δ B A₁ A k z c V) := by
  obtain ⟨f, hf⟩ := isMap_conj X S δ B A₁ A k z V
  have h := hf.isHom (valid_psi V) (valid_psi V)
  exact ⟨fun n x m => by
      rw [add_zero]
      exact sub_mem (hom_add_zero (h.deg m)) ((valid_psi V).isDifferentialGraded₂.smul_mem c m),
    fun x => by simp [LinearMap.sub_apply, h.comm, Sys.d_smul]⟩

theorem opT_comm_psiMap (z : ArtinAllFields.Ch.par (EndAndLeviPositions.stp N K k)) (c : R) {V V' : Rep.{0} R (GA K M)} (f : V ⟶ V') (x) :
    opT X S δ B A₁ A k z c V' (psiMap X S δ B A₁ A k f x) = psiMap X S δ B A₁ A k f (opT X S δ B A₁ A k z c V x) := by
  obtain ⟨g, hg⟩ := isMap_conj X S δ B A₁ A k z V
  obtain ⟨g', hg'⟩ := isMap_conj X S δ B A₁ A k z V'
  have : (conjMap (flatB X (blockCoefficients X S δ B V') A₁ A k) (rad (EndAndLeviPositions.stp N K k)) z) ∘ₗ psiMap X S δ B A₁ A k f =
      psiMap X S δ B A₁ A k f ∘ₗ conjMap (flatB X (blockCoefficients X S δ B V) A₁ A k) (rad (EndAndLeviPositions.stp N K k)) z := Sys.hom_ext fun s ne a m => by
    simp only [LinearMap.comp_apply]
    rw [(isMap_psi f).map_of m]
    refine (hg'.map_of ((isMap_psi f).sub s ne a m)).trans ?_
    refine Eq.symm ?_
    refine (congrArg _ (hg.map_of m)).trans ?_
    rw [(isMap_psi f).map_of (hg.sub s ne a m), List.map_id, List.map_id]
    rfl
  have e := LinearMap.congr_fun this x
  simp only [LinearMap.comp_apply] at e
  simp only [opT, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, map_sub, map_smul, e]

theorem unipotentOnCycles_congr_iso {I₀ : Pos K} {u : Kˣ} {n e : ℕ} {z : ArtinAllFields.Ch.par (EndAndLeviPositions.stp N K k)} {V V' : Rep.{0} R (GA K M)} (f : V ≅ V')
    (h : UnipotentOnCycles X B S δ A₁ A I₀ k u n e z V) : UnipotentOnCycles X B S δ A₁ A I₀ k u n e z V' := fun x dx => by
  have id' (w) : psiMap X S δ B A₁ A k f.hom (psiMap X S δ B A₁ A k f.inv w) = w := by
    have : psiMap X S δ B A₁ A k f.hom ∘ₗ psiMap X S δ B A₁ A k f.inv = LinearMap.id := Sys.hom_ext fun s ne a m => by
      simp only [LinearMap.comp_apply, LinearMap.id_apply]
      rw [(isMap_psi f.inv).map_of m, (isMap_psi f.hom).map_of ((isMap_psi f.inv).sub s ne a m), List.map_id, List.map_id]
      refine congrArg _ (funext fun b => ?_)
      show (f.inv ≫ f.hom).hom (a b) = a b
      simp
    exact LinearMap.congr_fun this w
  obtain ⟨y, hy⟩ := h (psiMap X S δ B A₁ A k f.inv x) (by rw [(isHom_psi f.inv).comm, dx, map_zero])
  refine ⟨psiMap X S δ B A₁ A k f.hom y, ?_⟩
  rw [(isHom_psi f.hom).comm, hy, ← pow_comm' (opT_comm_psiMap z (chi S δ B I₀ u ^ n) f.hom), id']

section sm
variable {J J' : Subgroup (GA K M)} {T : Set (Pl K)}

omit [Fact p.Prime] [Algebra ℤ_[p] R] in
theorem isSmooth_of_trivial_on_subgroup (hJ' : IsCompactOpenSubgroupAt T J') (hJ : IsCompactOpenSubgroupAt T J) (W : Rep.{0} R J) (h : ∀ g : J, g.1 ∈ J' → W.ρ g = 1) : IsSmoothRep W := fun w => by
  have : {g : J | g.1 ∈ J'} ∈ 𝓝 (1 : J) := by
    refine Filter.mem_of_superset ((hJ'.isOpen.preimage continuous_subtype_val).mem_nhds ?_) fun g m => ?_
    · show part T ((1 : J) : GA K M) ∈ J'
      simp
    · show g.1 ∈ J'
      rw [← hJ.at_ g.1 g.2]; exact m
  filter_upwards [this] with g m
  simp [h g m]

omit [Fact p.Prime] [Algebra ℤ_[p] R] in
theorem finite_quot (hJ : IsCompactOpenSubgroupAt T J) (hJ' : IsCompactOpenSubgroupAt T J') : Finite (J ⧸ J'.subgroupOf J) := by
  have : CompactSpace J := isCompact_iff_compactSpace.1 hJ.compact
  refine Subgroup.quotient_finite_of_isOpen _ ?_
  have e : (J'.subgroupOf J : Set J) = Subtype.val ⁻¹' (part T ⁻¹' (J' : Set (GA K M))) := Set.ext fun g => by
    simp [Subgroup.mem_subgroupOf, hJ.at_ g.1 g.2]
  rw [e]
  exact hJ'.isOpen.preimage continuous_subtype_val

omit [Fact p.Prime] [Algebra ℤ_[p] R] in
theorem perm_triv (nm : (J'.subgroupOf J).Normal) (W₀ : Type) [AddCommGroup W₀] [Module R W₀] (g : J) (h : g.1 ∈ J') :
    (perm (R := R) J J' W₀).ρ g = 1 := by
  refine LinearMap.ext fun φ => funext fun x => congrArg φ ?_
  induction x using QuotientGroup.induction_on with
  | H y =>
    refine QuotientGroup.eq.2 ?_
    have := nm.conj_mem _ (show g ∈ J'.subgroupOf J from h) y⁻¹
    simpa [mul_assoc] using this

theorem exists_pres (le : J' ≤ J) (hJ : IsCompactOpenSubgroupAt T J) (hJ' : IsCompactOpenSubgroupAt T J') (nm : (J'.subgroupOf J).Normal) (W : Rep.{0} R J)
    (hp : ∀ w : W, p • w = 0) (h : ∀ g : J, g.1 ∈ J' → W.ρ g = 1) :
    ∃ (U : Rep.{0} R J) (i : U ⟶ perm J J' W) (q : perm J J' W ⟶ W), (∀ w : U, p • w = 0) ∧
      (∀ g : J, g.1 ∈ J' → U.ρ g = 1) ∧ Injective i.hom ∧ Surjective q.hom ∧ Exact i.hom q.hom := by
  have := finite_quot hJ hJ'
  letI := Fintype.ofFinite (J ⧸ J'.subgroupOf J)
  have wd (a b : J) (e : (a : J ⧸ J'.subgroupOf J) = b) : W.ρ a = W.ρ b := by
    have k : a⁻¹ * b ∈ J'.subgroupOf J := QuotientGroup.eq.1 e
    rw [show b = a * (a⁻¹ * b) by group, map_mul, h _ (Subgroup.mem_subgroupOf.1 k), mul_one]
  let ε : ((J ⧸ J'.subgroupOf J) → W) →ₗ[R] W := ∑ x, (W.ρ x.out) ∘ₗ LinearMap.proj x
  have eqv (g : J) (φ : (J ⧸ J'.subgroupOf J) → W) : ε (permRep (R := R) J J' W g φ) = W.ρ g (ε φ) := by
    simp only [ε, LinearMap.coe_sum, Finset.sum_apply, LinearMap.comp_apply, LinearMap.proj_apply, map_sum]
    refine (Equiv.sum_comp (MulAction.toPerm g) _).symm.trans (Finset.sum_congr rfl fun y _ => ?_)
    rw [← Module.End.mul_apply, ← map_mul, wd (g * y.out) (g • y).out (by simp [← smul_eq_mul])]
    simp [permRep, LinearMap.funLeft]
  let q : perm J J' W ⟶ W := Rep.ofHom ⟨ε, fun g => LinearMap.ext fun φ => eqv g φ⟩
  let σ : Representation R J (LinearMap.ker ε) :=
    { toFun := fun g => (permRep (R := R) J J' W g).restrict fun φ m => by
        rw [LinearMap.mem_ker] at m ⊢
        rw [eqv, m, map_zero]
      map_one' := LinearMap.ext fun φ => Subtype.ext (by simp [LinearMap.restrict_apply])
      map_mul' := fun a b => LinearMap.ext fun φ => Subtype.ext (by simp [LinearMap.restrict_apply]) }
  refine ⟨Rep.of σ, Rep.ofHom ⟨(LinearMap.ker ε).subtype, fun g => rfl⟩, q, fun w => Subtype.ext (funext fun x => hp _),
    fun g m => LinearMap.ext fun φ => Subtype.ext (LinearMap.congr_fun (perm_triv (R := R) nm W g m) φ.1), Subtype.val_injective, fun w => ?_, fun φ => ?_⟩
  · refine ⟨Pi.single ((1 : J) : J ⧸ J'.subgroupOf J) w, ?_⟩
    show ε _ = w
    simp only [ε, LinearMap.coe_sum, Finset.sum_apply, LinearMap.comp_apply, LinearMap.proj_apply]
    rw [Finset.sum_eq_single ((1 : J) : J ⧸ J'.subgroupOf J) (fun x _ n => by rw [Pi.single_eq_of_ne n, map_zero]) (by simp), Pi.single_eq_same,
      wd _ 1 (QuotientGroup.out_eq' _)]
    simp
  · exact ⟨fun z => ⟨⟨φ, z⟩, rfl⟩, fun ⟨x, e⟩ => e ▸ x.2⟩

end sm

theorem shift {u : Kˣ} {I₀ : Pos K} (hS : IsChar p S δ) {J J' : Subgroup (GA K M)} (le : J' ≤ J) (hJ : IsCompactOpenSubgroupAt B.V J)
    (hJ' : IsCompactOpenSubgroupAt B.V J') (nm : (J'.subgroupOf J).Normal) {L n e : ℕ} {z : ArtinAllFields.Ch.par (EndAndLeviPositions.stp N K k)}
    (hL : ∀ W : Rep.{0} R J, (∀ w : W, p • w = 0) → (∀ g : J, g.1 ∈ J' → W.ρ g = 1) →
      HBound (Psi X (blockCoefficients X S δ B ((compactInductionFunctor R B.V J).obj W)) A₁ A k) L)
    (h₀ : ∀ (W₀ : Type) [AddCommGroup W₀] [Module R W₀], (∀ w : W₀, p • w = 0) →
      UnipotentOnCycles X B S δ A₁ A I₀ k u n e z ((compactInductionFunctor R B.V J').obj (Rep.trivial R J' W₀)))
    (W : Rep.{0} R J) (hp : ∀ w : W, p • w = 0) (ht : ∀ g : J, g.1 ∈ J' → W.ρ g = 1) :
    UnipotentOnCycles X B S δ A₁ A I₀ k u n (e * (L + 2)) z ((compactInductionFunctor R B.V J).obj W) := by
  have below : ∀ (m : ℕ) (W : Rep.{0} R J), (∀ w : W, p • w = 0) → (∀ g : J, g.1 ∈ J' → W.ρ g = 1) →
      Below (opT X S δ B A₁ A k z (chi S δ B I₀ u ^ n) ((compactInductionFunctor R B.V J).obj W)) (e * m) m := by
    intro m
    induction m with
    | zero =>
      intro W _ _ j l x hx _
      rw [(valid_psi (X := X) (S := S) (δ := δ) (B := B) (A₁ := A₁) (A := A) (k := k) ((compactInductionFunctor R B.V J).obj W)).isDifferentialGraded₂.neg j l] at hx
      rw [AddSubgroup.mem_bot] at hx
      exact ⟨0, by simp [hx]⟩
    | succ m ih =>
      intro W hp ht
      obtain ⟨U, i, q, hU, tU, inj, su, ex⟩ := exists_pres le hJ hJ' nm W hp ht
      have sP : IsSmoothRep (perm (R := R) J J' W) := isSmooth_of_trivial_on_subgroup hJ' hJ _ (perm_triv (R := R) nm W)
      obtain ⟨ci, cq, cex⟩ := cind_exact_of_smooth hJ i q (isSmooth_of_trivial_on_subgroup hJ' hJ U tU) sP (isSmooth_of_trivial_on_subgroup hJ' hJ W ht) inj su ex
      obtain ⟨E⟩ := compactInd_in_stages (R := R) le hJ hJ' W
      have hP := unipotentOnCycles_congr_iso E.symm (h₀ W hp)
      have := step (isSES_psiMap (X := X) (S := S) (δ := δ) (B := B) (A₁ := A₁) (A := A) (k := k) hS ((compactInductionFunctor R B.V J).map i)
          ((compactInductionFunctor R B.V J).map q) Par.isSmoothRep_ind_obj Par.isSmoothRep_ind_obj Par.isSmoothRep_ind_obj ci cq cex)
        (valid_psi _).isDifferentialGraded₂ (valid_psi _).isDifferentialGraded₂ (valid_psi _).isDifferentialGraded₂ (isHom_psi _).deg (isHom_psi _).deg
        (isHom_opT z (chi S δ B I₀ u ^ n) _) (opT_comm_psiMap z _ _) (opT_comm_psiMap z _ _) (ih U hU tU) hP
      rw [Nat.mul_succ, add_comm, Nat.cast_succ]
      exact this
  intro x dx
  obtain ⟨y, hy⟩ := Below.top (valid_psi _).isDifferentialGraded₂ (isHom_opT z (chi S δ B I₀ u ^ n) _)
    (by simpa using below (L + 1) W hp ht) (hL W hp ht) x dx
  refine ⟨((opT X S δ B A₁ A k z (chi S δ B I₀ u ^ n) ((compactInductionFunctor R B.V J).obj W)) ^ e) y, ?_⟩
  have cd : ∀ k' v, DifferentialGrading.d (((opT X S δ B A₁ A k z (chi S δ B I₀ u ^ n) ((compactInductionFunctor R B.V J).obj W)) ^ k') v) =
      ((opT X S δ B A₁ A k z (chi S δ B I₀ u ^ n) ((compactInductionFunctor R B.V J).obj W)) ^ k') (DifferentialGrading.d v) := fun k' v => by
    induction k' generalizing v with
    | zero => simp
    | succ k' ih => rw [pow_succ, Module.End.mul_apply, Module.End.mul_apply, ih, (isHom_opT z _ _).comm]
  rw [cd, hy, ← Module.End.mul_apply, ← pow_add, show e + e * (L + 1) = e * (L + 2) by ring]

end ArtinAllFieldsProofs.StrataBlockAnnihilation.FiniteLevelNormalSubgroup
