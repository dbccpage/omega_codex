import Gln.Functoriality.SmallRank.HarmonicAnalysis.UnitaryRepresentations.SchurOrthogonality
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import Gln.Functoriality.SmallRank.HarmonicAnalysis.UnitaryRepresentations.PeterWeyl
import Gln.Functoriality.SmallRank.AutomorphicForms.PoincareSeries.RealIwasawa
import Gln.Functoriality.SmallRank.Adeles.AdelicGroups.StrongApproximation
section
open Set Filter Topology Function
set_option linter.unusedSectionVars false
noncomputable section
namespace LocalHarmonicAnalysis.HarishChandraAdmissibility
open SymplecticTransfer
def StandardPolynomial {A : Type*} [Ring A] {N : ℕ} (a : Fin N → A) : A :=
  ∑ s : Equiv.Perm (Fin N), Equiv.Perm.sign s • (List.ofFn fun i => a (s i)).prod
theorem standardPolynomial_eq_zero_of_finrank_lt {A : Type*} [Ring A] [Algebra ℂ A] [FiniteDimensional ℂ A] {N : ℕ} (h : Module.finrank ℂ A < N)
    (a : Fin N → A) : StandardPolynomial a = 0 := by
  have := (MultilinearMap.alternatization (MultilinearMap.mkPiAlgebraFin ℂ N A)).map_linearDependent a
    fun hl => by have := hl.fintype_card_le_finrank; simp at this; omega
  rw [MultilinearMap.alternatization_apply] at this
  exact this
theorem map_standardPolynomial {A B : Type*} [Ring A] [Ring B] (f : A →+* B) {N : ℕ} (a : Fin N → A) :
    f (StandardPolynomial a) = StandardPolynomial fun i => f (a i) := by
  simp only [StandardPolynomial, map_sum, Units.smul_def, map_zsmul, map_list_prod, List.map_ofFn]; rfl
theorem standardPolynomial_mem_subring {A : Type*} [Ring A] (S : Subring A) {N : ℕ} {a : Fin N → A} (h : ∀ i, a i ∈ S) : StandardPolynomial a ∈ S :=
  S.sum_mem fun s _ => S.zsmul_mem (S.list_prod_mem fun x hx => by
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hx; exact h _) _
theorem standardPolynomial_intertwine {X Y : Type*} [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y] (φ : X →ₗ[ℂ] Y)
    {N : ℕ} {a : Fin N → Module.End ℂ X} {b : Fin N → Module.End ℂ Y} (h : ∀ i x, φ (a i x) = b i (φ x)) (x : X) :
    φ (StandardPolynomial a x) = StandardPolynomial b (φ x) := by
  let S : Subring (Module.End ℂ X × Module.End ℂ Y) :=
    { carrier := {p | ∀ x, φ (p.1 x) = p.2 (φ x)}
      mul_mem' := fun {p q} hp hq x => (hp (q.1 x)).trans (congrArg p.2 (hq x))
      one_mem' := fun x => rfl
      add_mem' := fun {p q} hp hq x => by simp [hp x, hq x]
      zero_mem' := fun x => by simp
      neg_mem' := fun {p} hp x => by simp [hp x] }
  have := standardPolynomial_mem_subring S (a := fun i => (a i, b i)) h x
  rwa [show (StandardPolynomial fun i => (a i, b i)).1 = StandardPolynomial a from map_standardPolynomial (RingHom.fst _ _) fun i => (a i, b i),
    show (StandardPolynomial fun i => (a i, b i)).2 = StandardPolynomial b from map_standardPolynomial (RingHom.snd _ _) fun i => (a i, b i)] at this
theorem exists_word_update_factorization {A : Type*} [Monoid A] : ∀ {N : ℕ} (a : Fin N → A) (j : Fin N),
    ∃ L R : A, ∀ x, (List.ofFn (update a j x)).prod = L * x * R
  | N + 1, a, j => by
    induction j using Fin.cases with
    | zero => exact ⟨1, (List.ofFn fun i => a i.succ).prod, fun x => by
        simp [List.ofFn_succ]⟩
    | succ j =>
      obtain ⟨L, R, h⟩ := exists_word_update_factorization (fun i => a i.succ) j
      refine ⟨a 0 * L, R, fun x => ?_⟩
      rw [List.ofFn_succ, List.prod_cons, update_of_ne (Fin.succ_ne_zero _).symm, mul_assoc, mul_assoc, ← mul_assoc L, ← h]
      congr 3; funext i
      simp [update_apply]
variable {H : Type} [Group H] [TopologicalSpace H] (σ : URep H)
open WhittakerFunctionals
theorem density {J : Type} [Fintype J] (L R : J → σ.E →L[ℂ] σ.E) (h : ∀ g, ∑ j, L j * rL σ g * R j = 0)
    (a : σ.E →L[ℂ] σ.E) : ∑ j, L j * a * R j = 0 := by
  classical
  ext v
  let D : (σ.E →L[ℂ] σ.E) → (PiLp 2 fun _ : J => σ.E) → PiLp 2 fun _ : J => σ.E :=
    fun b η => WithLp.toLp 2 fun j => b (η j)
  let ξ : PiLp 2 fun _ : J => σ.E := WithLp.toLp 2 fun j => R j v
  let T : (PiLp 2 fun _ : J => σ.E) →L[ℂ] σ.E := ∑ j, (L j).comp (PiLp.proj 2 _ j)
  have hT : ∀ η, T η = ∑ j, L j (η j) := fun η => by simp [T]
  let M : Submodule ℂ (PiLp 2 fun _ : J => σ.E) :=
    { carrier := {η | ∀ g, T (D (rL σ g) η) = 0}
      add_mem' := fun {x y} hx hy g => by
        have := congrArg₂ (· + ·) (hx g) (hy g); simpa [hT, D, Finset.sum_add_distrib] using this
      zero_mem' := fun g => by simp [hT, D]
      smul_mem' := fun c x hx g => by
        have := congrArg (c • ·) (hx g); simpa [hT, D, Finset.smul_sum] using this }
  have cl : IsClosed (M : Set (PiLp 2 fun _ : J => σ.E)) := by
    have : (M : Set (PiLp 2 fun _ : J => σ.E)) = ⋂ g, {η | ∑ j, L j (rL σ g (η j)) = 0} := by
      ext η; simp [M, hT, D]
    rw [this]
    exact isClosed_iInter fun g => isClosed_eq (by fun_prop) continuous_const
  have := cl.completeSpace_coe
  have inv : ∀ g, ∀ η ∈ M, D (rL σ g) η ∈ M := fun g η hη g' => by
    have := hη (g' * g); simpa [hT, D, rL] using this
  have inv' : ∀ g, ∀ η ∈ Mᗮ, D (rL σ g) η ∈ Mᗮ := fun g η hη ζ hζ => by
    have := hη _ (inv g⁻¹ ζ hζ)
    simp only [PiLp.inner_apply, D] at this ⊢
    refine Eq.trans (Finset.sum_congr rfl fun j _ => ?_) this
    have := (rho_adj σ g⁻¹ (ζ j) (η j)).symm
    rwa [inv_inv] at this
  let Q := M.starProjection
  have hQ : ∀ g η, Q (D (rL σ g) η) = D (rL σ g) (Q η) := fun g η => by
    refine Submodule.eq_starProjection_of_mem_orthogonal (inv g _ (M.starProjection_apply_mem η)) ?_
    convert inv' g _ (M.sub_starProjection_mem_orthogonal η) using 1
    ext j; simp [D, Q]
  let sg : J → σ.E →L[ℂ] PiLp 2 fun _ : J => σ.E := fun j =>
    (PiLp.continuousLinearEquiv 2 ℂ _).symm.toContinuousLinearMap.comp (ContinuousLinearMap.single ℂ (fun _ : J => σ.E) j)
  have hc : ∀ i j, ∃ c : ℂ, ∀ x, (Q (sg j x)) i = c • x := fun i j =>
    schur_op σ ((PiLp.proj 2 _ i).comp (Q.comp (sg j))) fun g x => by
      have e : sg j (σ.ρ g x) = D (rL σ g) (sg j x) := by
        ext k; by_cases hk : k = j
        · subst hk; simp [sg, D, rL]
        · simp [sg, D, rL, hk]
      change (Q (sg j (σ.ρ g x))) i = _
      rw [e, hQ]; rfl
  choose c hc using hc
  have hQ2 : ∀ η i, Q η i = ∑ j, c i j • η j := fun η i => by
    have : η = ∑ j, sg j (η j) := by ext k; simp [sg, Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [this]
    simp [hc]
  have m1 : ξ ∈ M := fun g => by
    have := congrArg (fun T => T v) (h g); simpa [hT, D, ξ] using this
  have m2 : D a ξ ∈ M := by
    have e := Submodule.starProjection_eq_self_iff.2 m1
    refine Submodule.starProjection_eq_self_iff.1 ?_
    ext i
    change Q _ i = a (ξ i)
    rw [hQ2, ← congrArg (fun η => η i) e]
    change _ = a (Q ξ i)
    simp [hQ2, D]
  have := m2 1
  simpa [hT, D, ξ, rL] using this
theorem standardPolynomial_compress_eq_zero_of_group (p : σ.E →L[ℂ] σ.E) {N : ℕ} (h : ∀ g : Fin N → H, StandardPolynomial (fun i => p * rL σ (g i)) * p = 0)
    (a : Fin N → σ.E →L[ℂ] σ.E) : StandardPolynomial (fun i => p * a i) * p = 0 := by
  classical
  have key : ∀ S : Finset (Fin N), ∀ a : Fin N → σ.E →L[ℂ] σ.E, (∀ i ∉ S, ∃ g, a i = rL σ g) →
      StandardPolynomial (fun i => p * a i) * p = 0 := by
    intro S
    induction S using Finset.induction_on with
    | empty => intro a ha; choose g hg using fun i => ha i (by simp); simpa [hg] using h g
    | insert j S hj ih =>
      intro a ha
      choose L R hLR using fun s : Equiv.Perm (Fin N) => exists_word_update_factorization (fun i => p * a (s i)) (s.symm j)
      have e : ∀ x, StandardPolynomial (fun i => p * update a j x i) * p =
          ∑ s, (Equiv.Perm.sign s • (L s * p)) * x * (R s * p) := fun x => by
        rw [StandardPolynomial, Finset.sum_mul]
        refine Finset.sum_congr rfl fun s _ => ?_
        have : (fun i => p * update a j x (s i)) = update (fun i => p * a (s i)) (s.symm j) (p * x) := by
          funext i; simp only [update_apply, Equiv.eq_symm_apply]; split_ifs <;> rfl
        rw [this, hLR]; simp only [Units.smul_def, smul_mul_assoc, mul_assoc]
      have := density σ _ _ (fun g => (e (rL σ g)).symm.trans (ih _ fun i hi => by
        by_cases hij : i = j
        · exact ⟨g, by simp [hij]⟩
        · rw [update_of_ne hij]; exact ha i (by simp [hij, hi]))) (a j)
      rw [← e, update_eq_self] at this
      exact this
  exact key Finset.univ a (by simp)
theorem stair {V : Type*} [AddCommGroup V] [Module ℂ V] (z : ℕ → V) (M : ℕ) (T : ℕ → Module.End ℂ V)
    (hT : ∀ j m, m ≤ M → T j (z m) = if m = j + 1 then z j else 0) : ∀ {N : ℕ} (f : Fin N → ℕ) (m : ℕ), m ≤ M →
    (List.ofFn fun i => T (f i)).prod (z m) = if N ≤ m ∧ ∀ i, f i + N = m + i then z (m - N) else 0
  | 0, f, m, _ => by simp
  | N + 1, f, m, hm => by
    rw [List.ofFn_succ, List.prod_cons, Module.End.mul_apply, stair z M T hT (fun i => f i.succ) m hm]
    simp only [Fin.forall_fin_succ, Fin.val_succ, Fin.val_zero]
    split_ifs with h1 h2 h2
    · rw [hT _ _ (by omega), if_pos (by omega)]; congr 1; omega
    · rw [hT _ _ (by omega), if_neg fun h => h2 ⟨by omega, by omega, fun i => by have := h1.2 i; omega⟩]
    · exact absurd ⟨by omega, fun i => by have := h2.2.2 i; omega⟩ h1
    · simp
theorem finiteDimensional_range_of_standardPolynomial (p : σ.E →L[ℂ] σ.E) {N : ℕ} (h : ∀ g : Fin N → H, StandardPolynomial (fun i => p * rL σ (g i)) * p = 0) :
    FiniteDimensional ℂ (LinearMap.range p.toLinearMap) := by
  by_contra hf
  obtain ⟨v, hv⟩ := exists_linearIndependent_of_le_rank (R := ℂ) (M := LinearMap.range p.toLinearMap) (n := N + 1)
    ((Cardinal.natCast_le_aleph0).trans (not_lt.1 fun h => hf (Module.rank_lt_aleph0_iff.1 h)))
  have hv' := hv.map' _ (Submodule.ker_subtype _)
  let W := Submodule.span ℂ (range ((LinearMap.range p.toLinearMap).subtype ∘ v))
  have : FiniteDimensional ℂ W := FiniteDimensional.span_of_finite ℂ (finite_range _)
  have hW : Module.finrank ℂ W = N + 1 := by rw [finrank_span_eq_card hv']; simp
  have hle : W ≤ LinearMap.range p.toLinearMap := Submodule.span_le.2 (by rintro _ ⟨i, rfl⟩; exact (v i).2)
  let b := (stdOrthonormalBasis ℂ W).reindex (finCongr hW)
  let z : ℕ → σ.E := fun m => if hm : m < N + 1 then b ⟨m, hm⟩ else 0
  have hz : ∀ m, ∃ x, p x = z m := fun m => by
    simp only [z]; split_ifs
    · exact hle (b _).2
    · exact ⟨0, map_zero _⟩
  choose x hx using hz
  have onn : ∀ j m, m ≤ N → inner ℂ (z j) (z m) = if m = j then 1 else 0 := fun j m hm => by
    simp only [z, dif_pos (Nat.lt_succ_of_le hm)]
    split_ifs with h1 h2 h2
    · subst h2; rw [← Submodule.coe_inner]; simp
    · rw [← Submodule.coe_inner]; exact b.orthonormal.2 (fun h => h2 (by simpa using (Fin.ext_iff.1 h).symm))
    · omega
    · simp
  let a : ℕ → σ.E →L[ℂ] σ.E := fun j => (innerSL ℂ (z (j + 1))).smulRight (x j)
  have hT : ∀ j m, m ≤ N → ContinuousLinearMap.toLinearMapRingHom (p * a j) (z m) = if m = j + 1 then z j else 0 :=
    fun j m hm => by simp [a, onn _ _ hm, apply_ite p, hx]
  have e := congrArg (fun T : σ.E →L[ℂ] σ.E => T (x N)) (standardPolynomial_compress_eq_zero_of_group σ p h fun i => a i)
  have e2 := congrArg (fun T : Module.End ℂ σ.E => T (z N))
    (map_standardPolynomial ContinuousLinearMap.toLinearMapRingHom fun i : Fin N => p * a i)
  simp only [mul_apply_eq_comp, hx, zero_apply] at e
  replace e2 := e.symm.trans e2
  simp only [StandardPolynomial, LinearMap.sum_apply, LinearMap.smul_apply] at e2
  rw [Finset.sum_eq_single 1] at e2
  · rw [stair z N (fun j => ContinuousLinearMap.toLinearMapRingHom (p * a j)) hT (fun i => (1 : Equiv.Perm (Fin N)) i) N le_rfl,
      if_pos ⟨le_rfl, fun i => by simp [add_comm]⟩] at e2
    have := onn 0 0 (Nat.zero_le _)
    simp at e2
    simp [← e2] at this
  · intro s _ hs
    rw [stair z N (fun j => ContinuousLinearMap.toLinearMapRingHom (p * a j)) hT (fun i => s i) N le_rfl,
      if_neg fun h => hs (Equiv.ext fun i => Fin.ext (by have := h.2 i; simp; omega)), smul_zero]
  · simp
end LocalHarmonicAnalysis.HarishChandraAdmissibility
end
end
section
open Set Filter Topology Function MeasureTheory
set_option linter.unusedSectionVars false
noncomputable section
namespace LocalHarmonicAnalysis.HarishChandraAdmissibility
open SymplecticTransfer
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {K : Subgroup G} [CompactSpace K]
  [MeasurableSpace K] [BorelSpace K] (κ : Measure K) [IsFiniteMeasure κ]
section op
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V] (π : G →* (V →L[ℂ] V))
  (hπ : ∀ v, Continuous fun g => π g v)
theorem integrable_of_continuous_compact₂ {X : Type} [NormedAddCommGroup X] {f : K → X} (hf : Continuous f) : Integrable f κ :=
  hf.integrable_of_hasCompactSupport (.of_compactSpace _)
include hπ
theorem integrable_smul_action_compact (e : C(K, ℂ)) (v : V) : Integrable (fun k : K => e k • π k v) κ :=
  integrable_of_continuous_compact₂ κ (e.continuous.smul ((hπ v).comp continuous_subtype_val))
def pOp (e : C(K, ℂ)) : V →L[ℂ] V := LinearMap.mkContinuousOfExistsBound
  { toFun := fun v => ∫ k : K, e k • π k v ∂κ
    map_add' := fun a b => by rw [← integral_add (integrable_smul_action_compact κ π hπ e a) (integrable_smul_action_compact κ π hπ e b)]; simp
    map_smul' := fun c a => by simp [← integral_smul, smul_comm c] } (by
  obtain ⟨C, hC⟩ := banach_steinhaus (g := fun k : K => π k) fun v =>
    let ⟨C, h⟩ := isCompact_univ.exists_bound_of_continuousOn ((hπ v).comp continuous_subtype_val).continuousOn
    ⟨C, fun k => h k trivial⟩
  refine ⟨‖e‖ * C * κ.real univ, fun v => ?_⟩
  refine (norm_integral_le_of_norm_le_const (C := ‖e‖ * (C * ‖v‖)) (ae_of_all _ fun k => ?_)).trans (by ring_nf; rfl)
  rw [norm_smul]
  exact mul_le_mul (e.norm_coe_le_norm k) ((π k).le_of_opNorm_le (hC k) v) (norm_nonneg _) (norm_nonneg _))
theorem pOp_apply (e : C(K, ℂ)) (v : V) : pOp κ π hπ e v = ∫ k : K, e k • π k v ∂κ := rfl
def pL (v : V) : C(K, ℂ) →ₗ[ℂ] V where
  toFun e := pOp κ π hπ e v
  map_add' a b := by simp only [pOp_apply]; rw [← integral_add (integrable_smul_action_compact κ π hπ a v) (integrable_smul_action_compact κ π hπ b v)]; simp [add_smul]
  map_smul' c a := by simp [pOp_apply, ← integral_smul, mul_smul]
end op
def trS (e : C(K, ℂ)) : Submodule ℂ C(K, ℂ) :=
  Submodule.span ℂ (range fun k : K => e.comp ⟨(· * k), by fun_prop⟩)
theorem fin_id [κ.IsMulRightInvariant] {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
    (π : G →* (V →L[ℂ] V)) (hπ : ∀ v, Continuous fun g => π g v)
    (adj : ∀ g, ∃ g', ∀ x y, inner ℂ (π g x) y = inner ℂ x (π g' y))
    (adj' : ∀ g', ∃ g, ∀ x y, inner ℂ (π g x) y = inner ℂ x (π g' y))
    (eig : ∀ W : Submodule ℂ V, (∀ g, ∀ x ∈ W, π g x ∈ W) → W ≠ ⊥ →
      ∃ v ∈ W, v ≠ 0 ∧ ∀ g, ∃ (c : ℂ) (k : K), π g v = c • π k v)
    (e : C(K, ℂ)) [FiniteDimensional ℂ (trS e)] {N : ℕ} (hN : Module.finrank ℂ (trS e) ^ 2 < N) (g : Fin N → G) :
    StandardPolynomial (fun i => pOp κ π hπ e * π (g i)) * pOp κ π hπ e = 0 := by
  set p := pOp κ π hπ e
  let Z : Submodule ℂ V := ⨅ h, ((StandardPolynomial (fun i => p * π (g i)) * p * π h).toLinearMap).ker
  have mZ : ∀ v, v ∈ Z ↔ ∀ h, StandardPolynomial (fun i => p * π (g i)) (p (π h v)) = 0 := fun v => by simp [Z, Submodule.mem_iInf]
  have cl : IsClosed (Z : Set V) := by
    simp only [Z, Submodule.coe_iInf]; exact isClosed_iInter fun h => ContinuousLinearMap.isClosed_ker _
  have := cl.completeSpace_coe
  have iZ : ∀ h, ∀ v ∈ Z, π h v ∈ Z := fun h v hv => (mZ _).2 fun h' => by simpa using (mZ _).1 hv (h' * h)
  have h0 : Zᗮ = ⊥ := by
    by_contra h0
    obtain ⟨v, v1, v2, v3⟩ := eig Zᗮ (fun h x hx y hy => by
      obtain ⟨h', e⟩ := adj' h
      rw [← e]; exact hx _ (iZ _ _ hy)) h0
    let U := (trS e).map (pL κ π hπ v)
    have hU : ∀ h, p (π h v) ∈ U := fun h => by
      obtain ⟨c, k, e1⟩ := v3 h
      rw [e1, map_smul]
      refine U.smul_mem _ ⟨_, Submodule.subset_span ⟨k⁻¹, rfl⟩, ?_⟩
      change ∫ _, _ ∂κ = ∫ _, _ ∂κ
      rw [← integral_mul_right_eq_self _ k]; simp
    have hU2 : ∀ h, ∀ x ∈ U, (p * π h).toLinearMap x ∈ U := by
      rintro h _ ⟨w, -, rfl⟩
      have := U.closed_of_finiteDimensional.completeSpace_coe
      rw [← U.orthogonal_orthogonal]
      intro y hy
      change inner ℂ y ((p * π h) (∫ _, _ ∂κ)) = 0
      rw [← (p * π h).integral_comp_comm (integrable_smul_action_compact κ π hπ w v), ← integral_inner ((p * π h).integrable_comp (integrable_smul_action_compact κ π hπ w v))]
      refine integral_eq_zero_of_ae (ae_of_all _ fun k => ?_)
      have := (Submodule.mem_orthogonal' _ _).1 hy _ (hU (h * k))
      simp only [map_mul, mul_apply_eq_comp] at this
      simp [inner_smul_right, this]
    have hv : v ∈ Z := (mZ v).2 fun h => by
      have e1 := standardPolynomial_intertwine U.subtype (a := fun i => (p * π (g i)).toLinearMap.restrict (hU2 (g i)))
        (b := fun i => ContinuousLinearMap.toLinearMapRingHom (p * π (g i))) (fun i x => rfl) ⟨_, hU h⟩
      rw [standardPolynomial_eq_zero_of_finrank_lt, ← map_standardPolynomial] at e1
      · exact e1.symm
      · have := Submodule.finrank_map_le (pL κ π hπ v) (trS e)
        rw [Module.finrank_linearMap, ← sq]
        exact lt_of_le_of_lt (Nat.pow_le_pow_left this 2) hN
    exact v2 (inner_self_eq_zero.1 (v1 v hv))
  ext v
  have : v ∈ Z := by rw [Submodule.orthogonal_eq_bot_iff.1 h0]; trivial
  simpa using (mZ v).1 this 1
def Tri {J : Type} (wt : J → ℤ) (M : Matrix J J ℝ) : Prop := ∀ i j, M i j ≠ 0 → i = j ∨ wt i < wt j
theorem tri_eig {J : Type} [Fintype J] (wt : J → ℤ) (W : Submodule ℂ (EuclideanSpace ℂ J)) (h0 : W ≠ ⊥) :
    ∃ v ∈ W, v ≠ 0 ∧ ∀ M : Matrix J J ℝ, Tri wt M → ∀ w ∈ W, (∀ i, w i = ∑ j, (M i j : ℂ) * v j) →
      ∃ c : ℂ, w = c • v := by
  classical
  let f : J → ℤ ×ₗ Fin (Fintype.card J) := fun i => toLex (wt i, Fintype.equivFin J i)
  have fi : Injective f := fun a b h => (Fintype.equivFin J).injective (congrArg (fun x => (ofLex x).2) h)
  let S := Finset.univ.filter fun j => ∃ v ∈ W, v j ≠ 0 ∧ ∀ i, v i ≠ 0 → f i ≤ f j
  have hS : ∀ v ∈ W, v ≠ 0 → ∃ j ∈ S, v j ≠ 0 := fun v hv v0 => by
    obtain ⟨j, j1, j2⟩ := (Finset.univ.filter fun i => v i ≠ 0).exists_max_image f (by
      by_contra h; exact v0 (by ext i; simpa using not_exists.1 h i))
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at j1 j2
    exact ⟨j, by simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨v, hv, j1, j2⟩, j1⟩
  obtain ⟨u, u1, u2⟩ := (Submodule.ne_bot_iff W).1 h0
  obtain ⟨j, j1, j2⟩ := S.exists_min_image f (let ⟨j, h, _⟩ := hS u u1 u2; ⟨j, h⟩)
  obtain ⟨v, v1, v2, v3⟩ := (Finset.mem_filter.1 j1).2
  refine ⟨v, v1, fun h => v2 (by simp [h]), fun M hM w hw e => ⟨w j / v j, ?_⟩⟩
  by_contra hne
  obtain ⟨i, i1, i2⟩ := hS _ (W.sub_mem hw (W.smul_mem (w j / v j) v1)) (sub_ne_zero.2 hne)
  have hi : f i ≤ f j := by
    by_contra hi
    have a : v i = 0 := by by_contra h; exact hi (v3 i h)
    have b : w i = 0 := by
      rw [e]
      refine Finset.sum_eq_zero fun l _ => ?_
      by_contra h
      obtain ⟨h1, h2⟩ := mul_ne_zero_iff.1 h
      refine hi (le_trans ?_ (v3 l h2))
      rcases hM i l (by simpa using h1) with rfl | h3
      · rfl
      · exact (Prod.Lex.toLex_lt_toLex.2 (Or.inl h3)).le
    exact i2 (by simp [a, b])
  obtain rfl := fi (le_antisymm hi (j2 i i1))
  exact i2 (by simp [v2])
end LocalHarmonicAnalysis.HarishChandraAdmissibility
end
end
section
open Set Filter Topology Function MeasureTheory Matrix
open scoped Kronecker
set_option linter.unusedSectionVars false
noncomputable section
namespace LocalHarmonicAnalysis.HarishChandraAdmissibility
open SymplecticTransfer WhittakerFunctionals
structure IwasawaMatrixGroup (G : Type) [Group G] [TopologicalSpace G] (K : Subgroup G) where
  ι : Type
  [fin : Fintype ι]
  [dec : DecidableEq ι]
  r : G →* Matrix ι ι ℝ
  emb : IsEmbedding r
  wt : ι → ℤ
  tr : ∀ g, ∃ g', r g' = (r g)ᵀ
  cpt : IsCompact (K : Set G)
  orth : ∀ k ∈ K, r k * (r k)ᵀ = 1
  iwa : ∀ g, ∃ k ∈ K, ∃ b, g = k * b ∧ Tri wt (r b)
attribute [instance] IwasawaMatrixGroup.fin IwasawaMatrixGroup.dec
variable {G : Type} [Group G] [TopologicalSpace G]
structure GRep (θ : G → G) (B : Set G) where
  J : Type
  [fin : Fintype J]
  [dec : DecidableEq J]
  π : G →* Matrix J J ℝ
  cont : Continuous π
  wt : J → ℤ
  tr : ∀ g, π (θ g) = (π g)ᵀ
  tri : ∀ b ∈ B, Tri wt (π b)
attribute [instance] GRep.fin GRep.dec
section
variable {θ : G → G} {B : Set G}
def GRep.one : GRep θ B where
  J := Unit
  π := 1
  cont := continuous_const
  wt := 0
  tr := fun g => by simp
  tri := fun _ _ _ _ _ => Or.inl rfl
def GRep.mul (a b : GRep θ B) : GRep θ B where
  J := a.J × b.J
  π := { toFun := fun g => a.π g ⊗ₖ b.π g
         map_one' := by simp
         map_mul' := fun g h => by simp [mul_kronecker_mul] }
  cont := continuous_matrix fun i j => (a.cont.matrix_elem i.1 j.1).mul (b.cont.matrix_elem i.2 j.2)
  wt := fun i => a.wt i.1 + b.wt i.2
  tr := fun g => by ext i j; simp [a.tr, b.tr]
  tri := fun x hx i j h => by
    obtain ⟨h1, h2⟩ := mul_ne_zero_iff.1 h
    rcases a.tri x hx _ _ h1 with e | e <;> rcases b.tri x hx _ _ h2 with e' | e'
    · exact Or.inl (Prod.ext e e')
    · right; simp only [e]; omega
    · right; simp only [e']; omega
    · right; simp only []; omega
def GRep.op (a : GRep θ B) : G →* (EuclideanSpace ℂ a.J →L[ℂ] EuclideanSpace ℂ a.J) where
  toFun g := toEuclideanCLM (𝕜 := ℂ) (n := a.J) ((a.π g).map Complex.ofRealHom)
  map_one' := by simp
  map_mul' g h := by rw [map_mul, Matrix.map_mul, map_mul]
theorem GRep.op_apply (a : GRep θ B) (g v i) : a.op g v i = ∑ j, (a.π g i j : ℂ) * v j := rfl
theorem GRep.op_cont (a : GRep θ B) (v) : Continuous fun g => a.op g v :=
  (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => continuous_finsetSum _ fun j _ =>
    (Complex.continuous_ofReal.comp (a.cont.matrix_elem i j)).mul continuous_const)
theorem GRep.op_adj (a : GRep θ B) (g x y) : inner ℂ (a.op g x) y = inner ℂ x (a.op (θ g) y) := by
  simp only [PiLp.inner_apply, op_apply, a.tr, RCLike.inner_apply, map_sum, map_mul, Complex.conj_ofReal,
    Finset.mul_sum, Finset.sum_mul, transpose_apply]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
def GRep.ent (a : GRep θ B) (i j : a.J) : C(G, ℝ) := ⟨fun g => a.π g i j, a.cont.matrix_elem i j⟩
end
variable [IsTopologicalGroup G] [LocallyCompactSpace G] {K : Subgroup G} [CompactSpace K]
  [MeasurableSpace K] [BorelSpace K] (κ : Measure K) [IsFiniteMeasure κ]
def RightTranslationOperator (g : G) : C(G, ℂ) →L[ℂ] C(G, ℂ) where
  toFun f := f.comp ⟨(· * g), by fun_prop⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := ContinuousMap.continuous_precomp _
theorem Re_cont (e : C(K, ℂ)) : Continuous fun p : C(G, ℂ) × G => ∫ k : K, e k * p.1 (p.2 * k) ∂κ :=
  continuousOn_univ.1 (continuousOn_integral_of_compact_support (k := univ) isCompact_univ
    (Continuous.continuousOn (by unfold uncurry; fun_prop)) (by simp))
def RightConvolutionOperator (e : C(K, ℂ)) : C(G, ℂ) →L[ℂ] C(G, ℂ) where
  toFun f := ⟨fun x => ∫ k : K, e k * f (x * k) ∂κ, (Re_cont κ e).comp (.prodMk_right f)⟩
  map_add' a b := by
    ext x
    simp only [ContinuousMap.coe_mk, ContinuousMap.add_apply, mul_add]
    exact integral_add (integrable_of_continuous_compact₂ κ (by fun_prop)) (integrable_of_continuous_compact₂ κ (by fun_prop))
  map_smul' c a := by ext x; simp [← integral_const_mul, mul_left_comm]
  cont := ContinuousMap.continuous_of_continuous_uncurry _ (Re_cont κ e)
theorem coefficient_standardPolynomial_intertwine {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V] (π : G →* (V →L[ℂ] V))
    (hπ : ∀ v, Continuous fun g => π g v) (l : V →L[ℂ] ℂ) (e : C(K, ℂ)) {N : ℕ} (g : Fin N → G) (v : V) (x : G) :
    (StandardPolynomial (fun i => RightConvolutionOperator κ e * RightTranslationOperator (g i)) * RightConvolutionOperator κ e) ⟨fun x => l (π x v), l.continuous.comp (hπ v)⟩ x =
      l (π x ((StandardPolynomial (fun i => pOp κ π hπ e * π (g i)) * pOp κ π hπ e) v)) := by
  let φ : V →ₗ[ℂ] C(G, ℂ) :=
    { toFun := fun v => ⟨fun x => l (π x v), l.continuous.comp (hπ v)⟩
      map_add' := fun _ _ => by ext; simp
      map_smul' := fun _ _ => by ext; simp }
  have h1 : ∀ v, φ (pOp κ π hπ e v) = RightConvolutionOperator κ e (φ v) := fun v => by
    ext x
    change (l.comp (π x)) (∫ _, _ ∂κ) = ∫ _, _ ∂κ
    rw [← (l.comp (π x)).integral_comp_comm (integrable_smul_action_compact κ π hπ e v)]
    simp [φ]
  have h2 := standardPolynomial_intertwine φ (a := fun i => ContinuousLinearMap.toLinearMapRingHom (pOp κ π hπ e * π (g i)))
    (b := fun i => ContinuousLinearMap.toLinearMapRingHom (RightConvolutionOperator κ e * RightTranslationOperator (g i))) (fun i v => by
      change φ (pOp κ π hπ e (π (g i) v)) = RightConvolutionOperator κ e (RightTranslationOperator (g i) (φ v))
      rw [h1]; congr 1; ext x; simp [φ, RightTranslationOperator]) (pOp κ π hπ e v)
  have h3 := congrArg (fun T : Module.End ℂ C(G, ℂ) => T (RightConvolutionOperator κ e (φ v)))
    (map_standardPolynomial ContinuousLinearMap.toLinearMapRingHom fun i => RightConvolutionOperator κ e * RightTranslationOperator (g i))
  rw [← map_standardPolynomial, h1] at h2
  exact congrArg (fun f : C(G, ℂ) => f x) (h3.trans h2.symm)
theorem kill_all (T : C(G, ℂ) →L[ℂ] C(G, ℂ)) (s : Set C(G, ℝ)) (sep : ∀ x y, x ≠ y → ∃ f ∈ s, f x ≠ f y)
    (h : ∀ f ∈ Submonoid.closure s, T ⟨fun x => f x, by fun_prop⟩ = 0) : T = 0 := by
  let I : C(G, ℝ) →L[ℝ] C(G, ℂ) := Complex.ofRealCLM.compLeftContinuous ℝ G
  have hA : (Algebra.adjoin ℝ s).SeparatesPoints := fun x y hxy =>
    let ⟨f, a, b⟩ := sep x y hxy
    ⟨f, ⟨f, Algebra.subset_adjoin a, rfl⟩, b⟩
  have h1 : ∀ f ∈ Algebra.adjoin ℝ s, T (I f) = 0 := fun f hf => by
    have : f ∈ Submodule.span ℝ (Submonoid.closure s : Set C(G, ℝ)) := by rw [← Algebra.adjoin_eq_span]; exact hf
    refine Submodule.span_induction (p := fun f _ => T (I f) = 0) h (by simp) (fun a b _ _ ha hb => by simp [ha, hb])
      (fun c a _ ha => by rw [map_smul, T.map_smul_of_tower, ha]; ext; simp) this
  have h2 : ∀ f, T (I f) = 0 := fun f => by
    refine (isClosed_eq (T.continuous.comp I.continuous) continuous_const).closure_subset_iff.2 h1 ?_
    rw [mem_closure_iff_nhds_basis (nhds_basis_uniformity' Metric.uniformity_basis_dist.compactConvergenceUniformity)]
    rintro ⟨Ω, ε⟩ ⟨hΩ, hε⟩
    obtain ⟨g, a, b⟩ := ContinuousMap.exists_mem_subalgebra_near_continuous_of_isCompact_of_separatesPoints hA f hΩ hε
    exact ⟨g, a, fun x hx => by simpa [dist_eq_norm, abs_sub_comm] using b x hx⟩
  refine ContinuousLinearMap.ext fun f => ?_
  have : f = I ⟨fun x => (f x).re, by fun_prop⟩ + Complex.I • I ⟨fun x => (f x).im, by fun_prop⟩ := by
    ext x; simp [I, mul_comm Complex.I]
  rw [this, map_add, map_smul, h2, h2]; ext; simp
def boundedOperatorHom (σ : URep G) : G →* (σ.E →L[ℂ] σ.E) where
  toFun := rL σ
  map_one' := by ext; simp [rL]
  map_mul' _ _ := by ext; simp [rL]
def eOp (σ : URep G) (e : C(K, ℂ)) : σ.E →L[ℂ] σ.E := pOp κ (boundedOperatorHom σ) σ.cont e
theorem eOp_apply (σ : URep G) (e : C(K, ℂ)) (v) : eOp κ σ e v = ∫ k : K, e k • σ.ρ k v ∂κ := rfl
theorem finiteDimensional_range_compactOperator [κ.IsMulRightInvariant] (M : IwasawaMatrixGroup G K) (σ : URep G) (e : C(K, ℂ)) [FiniteDimensional ℂ (trS e)] :
    FiniteDimensional ℂ (LinearMap.range (eOp κ σ e).toLinearMap) := by
  choose θ hθ using M.tr
  let B := {b | Tri M.wt (M.r b)}
  let a0 : GRep θ B := ⟨M.ι, M.r, M.emb.continuous, M.wt, hθ, fun _ h => h⟩
  refine finiteDimensional_range_of_standardPolynomial σ _ (N := Module.finrank ℂ (trS e) ^ 2 + 1) fun g => ?_
  have hT : StandardPolynomial (fun i => RightConvolutionOperator κ e * RightTranslationOperator (g i)) * RightConvolutionOperator κ e = 0 := by
    refine kill_all _ (range fun p : M.ι × M.ι => a0.ent p.1 p.2) (fun x y hxy => ?_) fun f hf => ?_
    · by_contra h
      exact hxy (M.emb.injective (Matrix.ext fun i j => by_contra fun h' => h ⟨_, ⟨(i, j), rfl⟩, h'⟩))
    obtain ⟨a, i, j, rfl⟩ : ∃ (a : GRep θ B) (i j : a.J), f = a.ent i j := by
      refine Submonoid.closure_induction (motive := fun f _ => ∃ (a : GRep θ B) (i j : a.J), f = a.ent i j) ?_
        ⟨.one, (), (), by ext; rfl⟩ ?_ hf
      · rintro _ ⟨p, rfl⟩; exact ⟨a0, _, _, rfl⟩
      · rintro _ _ _ _ ⟨a, i, j, rfl⟩ ⟨b, k, l, rfl⟩; exact ⟨a.mul b, (i, k), (j, l), rfl⟩
    ext x
    have := coefficient_standardPolynomial_intertwine κ a.op a.op_cont (EuclideanSpace.proj i) e g (EuclideanSpace.single j 1) x
    rw [fin_id κ a.op a.op_cont (fun g => ⟨θ g, a.op_adj g⟩) (fun g => ⟨θ g, fun x y => by
      rw [← inner_conj_symm, ← a.op_adj, inner_conj_symm]⟩) ?_ e (Nat.lt_succ_self _)] at this
    · refine Eq.trans ?_ (this.trans (by simp))
      congr 2; ext x; simp [a.op_apply, GRep.ent, Pi.single_apply]
    · intro W hW h0
      obtain ⟨v, v1, v2, v3⟩ := tri_eig a.wt W h0
      refine ⟨v, v1, v2, fun g => ?_⟩
      obtain ⟨k, hk, b, rfl, hb⟩ := M.iwa g
      obtain ⟨c, hc⟩ := v3 _ (a.tri b hb) _ (hW b v v1) (a.op_apply b v)
      exact ⟨c, ⟨k, hk⟩, by simp [hc]⟩
  ext v
  have := coefficient_standardPolynomial_intertwine κ (boundedOperatorHom σ) σ.cont (innerSL ℂ ((StandardPolynomial (fun i => eOp κ σ e * rL σ (g i)) * eOp κ σ e) v)) e g v 1
  rw [hT, (boundedOperatorHom σ).map_one] at this
  exact (inner_self_eq_zero (𝕜 := ℂ)).1 this.symm
end LocalHarmonicAnalysis.HarishChandraAdmissibility
end
end
section
open Set Filter Topology Function MeasureTheory
set_option linter.unusedSectionVars false
noncomputable section
namespace LocalHarmonicAnalysis.HarishChandraAdmissibility
open SymplecticTransfer WhittakerFunctionals
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G] {K : Subgroup G}
theorem finiteDimensional_translateSpan {K : Subgroup G} (e : C(K, ℂ))
    (h : FiniteDimensional ℂ (Submodule.span ℂ (range fun p : K × K => fun k => e (p.1 * k * p.2)))) :
    FiniteDimensional ℂ (trS e) := by
  let c : C(K, ℂ) →ₗ[ℂ] (K → ℂ) := ⟨⟨DFunLike.coe, fun _ _ => rfl⟩, fun _ _ => rfl⟩
  have : FiniteDimensional ℂ ((trS e).map c) := Submodule.finiteDimensional_of_le (S₂ := Submodule.span ℂ
      (range fun p : K × K => fun k => e (p.1 * k * p.2))) (by
    rw [trS, Submodule.map_span_le]
    rintro _ ⟨k, rfl⟩
    exact Submodule.subset_span ⟨(1, k), by funext x; simp [c]⟩)
  exact (Submodule.equivMapOfInjective c DFunLike.coe_injective _).symm.finiteDimensional
theorem exists_finiteDimensional_of_inner_mem (M : IwasawaMatrixGroup G K) (σ : URep G) (T : Submodule ℂ (K → ℂ)) [FiniteDimensional ℂ T] :
    ∃ W : Submodule ℂ σ.E, FiniteDimensional ℂ W ∧
      ∀ v, (∀ y, (fun k : K => inner ℂ (σ.ρ k v) y) ∈ T) → v ∈ W := by
  have : CompactSpace K := isCompact_iff_compactSpace.1 M.cpt
  have := M.emb.secondCountableTopology
  let : MeasurableSpace K := borel K
  have : BorelSpace K := ⟨rfl⟩
  let κ := normalizedHaar K univ
  let c : C(K, ℂ) →ₗ[ℂ] (K → ℂ) := ⟨⟨DFunLike.coe, fun _ _ => rfl⟩, fun _ _ => rfl⟩
  let s : Set C(K, ℂ) := {e | ⇑e ∈ T ∧ FiniteDimensional ℂ (trS e)}
  have f1 : FiniteDimensional ℂ ((Submodule.span ℂ s).map c) := Submodule.finiteDimensional_of_le (S₂ := T) (by
    rw [Submodule.map_span_le]; exact fun e he => he.1)
  have f2 := (Submodule.equivMapOfInjective c DFunLike.coe_injective (Submodule.span ℂ s)).symm.finiteDimensional
  obtain ⟨t, t1, t2⟩ := (Submodule.fg_span_iff_fg_span_finset_subset s).1 (Module.Finite.iff_fg.1 f2)
  have f3 : ∀ e : t, FiniteDimensional ℂ (LinearMap.range (eOp κ σ e.1).toLinearMap) := fun e =>
    have := (t1 e.2).2; finiteDimensional_range_compactOperator κ M σ e.1
  let W := ⨆ e : t, LinearMap.range (eOp κ σ e.1).toLinearMap
  refine ⟨W, inferInstance, fun v hv => ?_⟩
  let y := v - W.starProjection v
  have cv : Continuous fun k : K => σ.ρ k v := (σ.cont v).comp continuous_subtype_val
  let e : C(K, ℂ) := ⟨fun k => inner ℂ (σ.ρ k v) y, cv.inner continuous_const⟩
  let S := Submodule.span ℂ (range fun y => fun k : K => inner ℂ (σ.ρ k v) y)
  have f4 : FiniteDimensional ℂ S := Submodule.finiteDimensional_of_le (S₂ := T)
    (Submodule.span_le.2 (by rintro _ ⟨y, rfl⟩; exact hv y))
  have es : e ∈ s := ⟨hv y, finiteDimensional_translateSpan e (finiteDimensional_span_biTranslates S (fun a f hf => Submodule.span_induction
    (p := fun f _ => (fun x => f (a * x)) ∈ S) (by
      rintro _ ⟨y, rfl⟩
      exact Submodule.subset_span ⟨σ.ρ (a : G)⁻¹ y, by funext k; simp only []; rw [← rho_adj]; simp⟩) S.zero_mem
      (fun _ _ _ _ => S.add_mem) (fun c _ _ => S.smul_mem c) hf) (Submodule.subset_span ⟨y, rfl⟩))⟩
  have m : eOp κ σ e v ∈ W := by
    have : Submodule.span ℂ (t : Set C(K, ℂ)) ≤ W.comap (pL κ (boundedOperatorHom σ) σ.cont v) :=
      Submodule.span_le.2 fun e he => Submodule.mem_iSup_of_mem ⟨e, he⟩ ⟨v, rfl⟩
    exact this (t2 ▸ Submodule.subset_span es)
  have z := (Submodule.mem_orthogonal' _ _).1 (W.sub_starProjection_mem_orthogonal v) _ m
  rw [eOp_apply, ← integral_inner (f := fun k : K => e k • σ.ρ k v) (integrable_smul_action_compact κ (boundedOperatorHom σ) σ.cont e v)] at z
  have z2 : ∫ k, ‖e k‖ ^ 2 ∂κ = 0 := by
    refine Complex.ofReal_injective (Eq.trans ?_ z)
    rw [← integral_complex_ofReal]
    refine integral_congr_ae (ae_of_all _ fun k => ?_)
    simp only [inner_smul_right]
    rw [← inner_conj_symm]
    exact ((Complex.mul_conj' (e k)).trans (by simp)).symm
  have z3 : e 1 = 0 := by
    by_contra h
    exact ((e.continuous.norm.pow 2).integral_pos_of_hasCompactSupport_nonneg_nonzero
      (.of_compactSpace _) (fun _ => sq_nonneg _) (x := 1) (by simpa using h)).ne' z2
  have z4 : y = 0 := by
    have a : inner ℂ v y = 0 := by simpa [e] using z3
    have b : inner ℂ (W.starProjection v) y = 0 :=
      W.sub_starProjection_mem_orthogonal v _ (W.starProjection_apply_mem v)
    exact (inner_self_eq_zero (𝕜 := ℂ)).1 (by rw [inner_sub_left, a, b, sub_zero])
  rw [sub_eq_zero.1 z4]; exact W.starProjection_apply_mem v
theorem exists_finiteDimensional_of_coefficient_mem (M : IwasawaMatrixGroup G K) (σ : URep G) (T : Submodule ℂ (K → ℂ)) [FiniteDimensional ℂ T] :
    ∃ W : Submodule ℂ σ.E, FiniteDimensional ℂ W ∧ ∀ v, (∀ y, (fun k : K => σ.co v y k) ∈ T) → v ∈ W := by
  obtain ⟨t, ht⟩ := Module.Finite.iff_fg.1 ‹FiniteDimensional ℂ T›
  let T' := Submodule.span ℂ (star '' (t : Set (K → ℂ)))
  have := FiniteDimensional.span_of_finite ℂ (t.finite_toSet.image star)
  obtain ⟨W, a, b⟩ := exists_finiteDimensional_of_inner_mem M σ T'
  refine ⟨W, a, fun v hv => b v fun y => ?_⟩
  have : star (fun k : K => σ.co v y k) ∈ T' := Submodule.span_induction (p := fun f _ => star f ∈ T')
    (fun f hf => Submodule.subset_span ⟨f, hf, rfl⟩) (by simp) (fun _ _ _ _ a b => by simpa using T'.add_mem a b)
    (fun c _ _ a => by simpa using T'.smul_mem (star c) a) (ht ▸ hv y)
  convert this using 1; funext k; simp [URep.co]
theorem exists_finiteDimensional_commutant_orbit (M : IwasawaMatrixGroup G K) (σ : URep G) {u : σ.E} (hu : σ.IsKFiniteVector K u) : ∃ W : Submodule ℂ σ.E, FiniteDimensional ℂ W ∧
    ∀ c : σ.E →L[ℂ] σ.E, (∀ k ∈ K, ∀ x, c (σ.ρ k x) = σ.ρ k (c x)) → c u ∈ W := by
  let S := Submodule.span ℂ ((fun k => σ.ρ k u) '' K)
  have : FiniteDimensional ℂ S := hu
  let Φ : (S →ₗ[ℂ] ℂ) →ₗ[ℂ] (K → ℂ) :=
    { toFun := fun l k => l ⟨σ.ρ k u, Submodule.subset_span ⟨k, k.2, rfl⟩⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  obtain ⟨W, a, b⟩ := exists_finiteDimensional_of_coefficient_mem M σ (LinearMap.range Φ)
  refine ⟨W, a, fun c hc => b _ fun y => ⟨((innerSL ℂ y).comp c).toLinearMap.comp S.subtype, ?_⟩⟩
  funext k; simp [Φ, URep.co, hc]
variable [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G] [T2Space G] (μ : Measure G) [μ.IsHaarMeasure]
theorem right_K (hK : IsCompact (K : Set G)) {k} (hk : k ∈ K) : μ.map (· * k) = μ := by
  obtain ⟨N, n1, n2⟩ := exists_compact_mem_nhds (1 : G)
  have c := n1.mul hK
  refine haar_right_of_set μ c.measurableSet (fun h => ?_) c.measure_lt_top.ne ?_
  · exact (Measure.measure_pos_of_mem_nhds μ n2).ne' (measure_mono_null (fun x hx => mem_mul.2 ⟨x, hx, 1, K.one_mem, mul_one x⟩) h)
  congr 1; ext x
  exact ⟨fun ⟨a, ha, b, hb, e⟩ => ⟨a, ha, b * k⁻¹, K.mul_mem hb (K.inv_mem hk), by simp only [] at e ⊢; rw [← mul_assoc, e]; simp⟩,
    fun ⟨a, ha, b, hb, e⟩ => ⟨a, ha, b * k, K.mul_mem hb hk, by simp only [] at e ⊢; rw [← mul_assoc, e]⟩⟩
theorem integrable_compactSupport_smul_action (σ : URep G) {α : G → ℂ} (h1 : Continuous α) (h2 : HasCompactSupport α) (x : σ.E) :
    Integrable (fun g => α g • σ.ρ g x) μ := (h1.smul (σ.cont x)).integrable_of_hasCompactSupport h2.smul_right
def integratedOperator (σ : URep G) {α : G → ℂ} (h1 : Continuous α) (h2 : HasCompactSupport α) : σ.E →L[ℂ] σ.E :=
  LinearMap.mkContinuous
    { toFun := fun x => ∫ g, α g • σ.ρ g x ∂μ
      map_add' := fun a b => by rw [← integral_add (integrable_compactSupport_smul_action μ σ h1 h2 a) (integrable_compactSupport_smul_action μ σ h1 h2 b)]; simp
      map_smul' := fun c a => by simp [← integral_smul, smul_comm c] } (∫ g, ‖α g‖ ∂μ) fun x =>
    (norm_integral_le_integral_norm _).trans (by simp [norm_smul, integral_mul_const])
theorem exists_mem_integral_fixing_kFinite (M : IwasawaMatrixGroup G K) (σ : URep G) (𝒮 : Submodule ℂ (G → ℂ))
    (hc : ∀ α ∈ 𝒮, Continuous α ∧ HasCompactSupport α ∧ ∀ k ∈ K, ∀ g, α (k * g * k⁻¹) = α g)
    (hap : ∀ U ∈ 𝓝 (1 : G), ∃ β : G → ℝ, (fun g => (β g : ℂ)) ∈ 𝒮 ∧ (∀ g, 0 ≤ β g) ∧ support β ⊆ U ∧ β 1 ≠ 0)
    {I : Type} [Fintype I] (u : I → σ.E) (hu : ∀ i, σ.IsKFiniteVector K (u i)) :
    ∃ α ∈ 𝒮, ∀ i, ∫ g, α g • σ.ρ g (u i) ∂μ = u i := by
  choose W w1 w2 using fun i => exists_finiteDimensional_commutant_orbit M σ (hu i)
  have it : ∀ (α : 𝒮) x, Integrable (fun g => α.1 g • σ.ρ g x) μ := fun α => integrable_compactSupport_smul_action μ σ (hc _ α.2).1 (hc _ α.2).2.1
  let L : 𝒮 →ₗ[ℂ] (I → σ.E) :=
    { toFun := fun α i => ∫ g, α.1 g • σ.ρ g (u i) ∂μ
      map_add' := fun a b => by funext i; rw [Pi.add_apply, ← integral_add (it a _) (it b _)]; simp [add_smul]
      map_smul' := fun c a => by funext i; simp [← integral_smul, mul_smul] }
  have f0 : FiniteDimensional ℂ (Submodule.pi univ W) := Module.Finite.iff_fg.2
    (Submodule.fg_pi fun i => Module.Finite.iff_fg.1 (w1 i))
  have f1 : FiniteDimensional ℂ (LinearMap.range L) := Submodule.finiteDimensional_of_le (S₂ := Submodule.pi univ W) (by
    rintro _ ⟨α, rfl⟩ i -
    refine w2 i (integratedOperator μ σ (hc _ α.2).1 (hc _ α.2).2.1) fun k hk x => ?_
    change ∫ _, _ ∂μ = rL σ k (∫ _, _ ∂μ)
    rw [← (rL σ k).integral_comp_comm (it α x), ← integral_mul_left_eq_self _ k]
    conv_lhs => rw [← right_K μ M.cpt (K.inv_mem hk), (measurableEmbedding_mulRight k⁻¹).integral_map]
    simp [← mul_assoc, (hc _ α.2).2.2 k hk, rL])
  have : u ∈ closure (LinearMap.range L : Set (I → σ.E)) := by
    rw [Metric.mem_closure_iff]
    intro ε hε
    have hU : ∀ᶠ g in 𝓝 (1 : G), ∀ i, ‖σ.ρ g (u i) - u i‖ < ε / 2 := eventually_all.2 fun i =>
      (Continuous.tendsto' ((σ.cont (u i)).sub continuous_const).norm 1 0 (by simp)).eventually (gt_mem_nhds (half_pos hε))
    obtain ⟨β, b1, b2, b3, b4⟩ := hap _ hU
    have c1 : Continuous β := by simpa [Function.comp_def] using Complex.continuous_re.comp (hc _ b1).1
    have c2 : HasCompactSupport β := by simpa [Function.comp_def] using (hc _ b1).2.1.comp_left (g := Complex.re) rfl
    have p : 0 < ∫ g, β g ∂μ := c1.integral_pos_of_hasCompactSupport_nonneg_nonzero c2 b2 b4
    refine ⟨_, ⟨((∫ g, β g ∂μ : ℝ) : ℂ)⁻¹ • ⟨_, b1⟩, rfl⟩, ?_⟩
    rw [map_smul, dist_comm, dist_eq_norm]
    refine ((pi_norm_le_iff_of_nonneg (half_pos hε).le).2 fun i => ?_).trans_lt (half_lt_self hε)
    have ib := c1.integrable_of_hasCompactSupport (μ := μ) c2
    have e : (((∫ g, β g ∂μ : ℝ) : ℂ)⁻¹ • L ⟨_, b1⟩ - u) i =
        ((∫ g, β g ∂μ : ℝ) : ℂ)⁻¹ • ∫ g, (β g : ℂ) • (σ.ρ g (u i) - u i) ∂μ := by
      simp only [smul_sub]
      rw [integral_sub (f := fun g => (β g : ℂ) • σ.ρ g (u i)) (g := fun g => (β g : ℂ) • u i) (it ⟨_, b1⟩ _) (ib.ofReal.smul_const _), integral_smul_const, integral_complex_ofReal, smul_sub,
        inv_smul_smul₀ (by exact_mod_cast p.ne')]
      rfl
    rw [e, norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg p.le, inv_mul_le_iff₀ p, ← integral_mul_const]
    refine norm_integral_le_of_norm_le (ib.mul_const _) (ae_of_all _ fun g => ?_)
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (b2 g)]
    by_cases h : β g = 0
    · simp [h]
    · exact mul_le_mul_of_nonneg_left (b3 h i).le (b2 g)
  rw [(LinearMap.range L).closed_of_finiteDimensional.closure_eq] at this
  obtain ⟨α, h⟩ := this
  exact ⟨α, α.2, congrFun h⟩
end LocalHarmonicAnalysis.HarishChandraAdmissibility
end
end
section
open Set Filter Topology Function MeasureTheory Matrix
open scoped Pointwise
set_option linter.unusedSectionVars false
noncomputable section
namespace LocalHarmonicAnalysis.HarishChandraAdmissibility
open SymplecticTransfer WhittakerFunctionals
def qF {ι : Type} [Fintype ι] [DecidableEq ι] (X : ι → ι → ℝ) : ℝ := ∑ i, ∑ j, (X i j - (1 : Matrix ι ι ℝ) i j) ^ 2
theorem quadraticDistance_eq_trace {ι : Type} [Fintype ι] [DecidableEq ι] (X : Matrix ι ι ℝ) : qF X = trace ((X - 1) * (X - 1)ᵀ) := by
  simp only [qF, trace, Matrix.diag_apply, Matrix.mul_apply, sq, transpose_apply, Matrix.sub_apply]
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G] {K : Subgroup G}
theorem IwasawaMatrixGroup.inv (M : IwasawaMatrixGroup G K) {k} (hk : k ∈ K) : M.r k⁻¹ = (M.r k)ᵀ := by
  rw [← Matrix.mul_one (M.r k⁻¹), ← M.orth k hk, ← Matrix.mul_assoc, ← map_mul]; simp
theorem IwasawaMatrixGroup.quadratic_conj_of_mem_compact (M : IwasawaMatrixGroup G K) {k} (hk : k ∈ K) (g) : qF (M.r (k * g * k⁻¹)) = qF (M.r g) := by
  have e : M.r (k * g * k⁻¹) - 1 = M.r k * (M.r g - 1) * (M.r k)ᵀ := by
    rw [map_mul, map_mul, M.inv hk, mul_sub, sub_mul, mul_one, M.orth k hk]
  have e2 : (M.r k)ᵀ * M.r k = 1 := by rw [← M.inv hk, ← map_mul]; simp
  rw [quadraticDistance_eq_trace, quadraticDistance_eq_trace, e, transpose_mul, transpose_mul, transpose_transpose, ← mul_assoc, ← mul_assoc, trace_mul_cycle,
    mul_assoc _ _ (M.r k), e2, mul_one, ← mul_assoc, e2, one_mul]
theorem IwasawaMatrixGroup.exists_pos_sublevel_subset_of_mem_nhds (M : IwasawaMatrixGroup G K) {U} (hU : U ∈ 𝓝 (1 : G)) : ∃ δ > 0, ∀ g, qF (M.r g) < δ → g ∈ U := by
  rw [M.emb.isInducing.nhds_eq_comap, mem_comap] at hU
  obtain ⟨V, v1, v2⟩ := hU
  obtain ⟨ε, e1, e2⟩ := (Metric.mem_nhds_iff (α := M.ι → M.ι → ℝ)).1 v1
  refine ⟨ε ^ 2, by positivity, fun g hg => v2 (e2 ?_)⟩
  refine Metric.mem_ball.2 ((dist_pi_lt_iff e1).2 fun i => (dist_pi_lt_iff e1).2 fun j => ?_)
  rw [map_one, Real.dist_eq]
  refine abs_lt_of_sq_lt_sq (lt_of_le_of_lt ?_ hg) e1.le
  exact (Finset.single_le_sum (f := fun j => (M.r g i j - (1 : Matrix M.ι M.ι ℝ) i j) ^ 2) (fun _ _ => sq_nonneg _)
    (Finset.mem_univ j)).trans (Finset.single_le_sum (f := fun i => ∑ j, (M.r g i j - (1 : Matrix M.ι M.ι ℝ) i j) ^ 2)
    (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ i))
section
variable [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure]
theorem exists_smooth_conjInvariant_fixing_kFinite (M : IwasawaMatrixGroup G K) (σ : URep G) {I : Type} [Fintype I] (u : I → σ.E) (hu : ∀ i, σ.IsKFiniteVector K (u i))
    {U} (hU : U ∈ 𝓝 (1 : G)) : ∃ (α : G → ℂ) (a : (M.ι → M.ι → ℝ) → ℂ), ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) a ∧
      (∀ g, α g = a fun i j => M.r g i j) ∧ HasCompactSupport α ∧ support α ⊆ U ∧
      (∀ k ∈ K, ∀ g, α (k * g * k⁻¹) = α g) ∧ ∀ i, ∫ g, α g • σ.ρ g (u i) ∂μ = u i := by
  have := M.emb.secondCountableTopology
  have := M.emb.t2Space
  let 𝒮 : Submodule ℂ (G → ℂ) :=
    { carrier := {α | (∃ a : (M.ι → M.ι → ℝ) → ℂ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) a ∧
        ∀ g, α g = a fun i j => M.r g i j) ∧ HasCompactSupport α ∧ support α ⊆ U ∧
        ∀ k ∈ K, ∀ g, α (k * g * k⁻¹) = α g}
      zero_mem' := ⟨⟨0, contDiff_const, fun _ => rfl⟩, HasCompactSupport.zero, by simp, fun _ _ _ => rfl⟩
      add_mem' := fun ⟨⟨a, a1, a2⟩, a3, a4, a5⟩ ⟨⟨b, b1, b2⟩, b3, b4, b5⟩ =>
        ⟨⟨a + b, a1.add b1, fun g => by simp [a2, b2]⟩, a3.add b3, (support_add _ _).trans (union_subset a4 b4),
          fun k hk g => by simp [a5 k hk, b5 k hk]⟩
      smul_mem' := fun c _ ⟨⟨a, a1, a2⟩, a3, a4, a5⟩ =>
        ⟨⟨c • a, a1.const_smul c, fun g => by simp [a2]⟩, a3.smul_left, (support_const_smul_subset _ _).trans a4,
          fun k hk g => by simp [a5 k hk]⟩ }
  obtain ⟨α, ⟨⟨a, a1, a2⟩, a3⟩, h⟩ := exists_mem_integral_fixing_kFinite μ M σ 𝒮 (fun α ⟨⟨a, a1, a2⟩, a3, _, a5⟩ =>
    ⟨by rw [funext a2]; exact a1.continuous.comp M.emb.continuous, a3, a5⟩) (fun V hV => by
      obtain ⟨N, n1, n2⟩ := exists_compact_mem_nhds (1 : G)
      obtain ⟨δ, d1, d2⟩ := M.exists_pos_sublevel_subset_of_mem_nhds (inter_mem hV (inter_mem hU n2))
      have hs : ∀ g, expNegInvGlue (δ - qF (M.r g)) ≠ 0 → g ∈ V ∩ (U ∩ N) := fun g hg => d2 g (by
        by_contra h; exact hg (expNegInvGlue.zero_of_nonpos (by linarith)))
      refine ⟨fun g => expNegInvGlue (δ - qF (M.r g)), ⟨⟨fun X => expNegInvGlue (δ - qF X), ?_, fun _ => rfl⟩,
        .of_support_subset_isCompact n1 fun g hg => (hs g (by simpa using hg)).2.2,
        fun g hg => (hs g (by simpa using hg)).2.1, fun k hk g => by simp only [M.quadratic_conj_of_mem_compact hk]⟩,
        fun g => expNegInvGlue.nonneg _, fun g hg => (hs g hg).1,
        (expNegInvGlue.pos_of_pos (by simpa [qF] using d1)).ne'⟩
      refine Complex.ofRealCLM.contDiff.comp (expNegInvGlue.contDiff.comp (contDiff_const.sub ?_))
      unfold qF; fun_prop) u hu
  exact ⟨α, a, a1, a2, a3.1, a3.2.1, a3.2.2, h⟩
end
theorem IwasawaMatrixGroup.inv_deriv (M : IwasawaMatrixGroup G K) {γ : ℝ → G} {X : M.ι → M.ι → ℝ} (h0 : γ 0 = 1)
    (h : HasDerivAt (fun t i j => M.r (γ t) i j) X 0) :
    ContinuousAt γ 0 ∧ HasDerivAt (fun t i j => M.r (γ t)⁻¹ i j) (-X) 0 := by
  have c : ContinuousAt γ 0 := M.emb.isInducing.continuousAt_iff.2 h.continuousAt
  refine ⟨c, ?_⟩
  rw [hasDerivAt_iff_tendsto_slope_zero] at h ⊢
  have c2 : Tendsto (fun t => M.r (γ t)⁻¹) (𝓝[≠] 0) (𝓝 1) := by
    have := (M.emb.continuous.continuousAt.comp c.inv).tendsto.mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
    simpa [h0, Function.comp_def] using this
  have h' : Tendsto (fun t : ℝ => t⁻¹ • (M.r (γ t) - 1)) (𝓝[≠] 0) (𝓝 (Matrix.of X)) := by
    simp only [zero_add, h0, map_one] at h; exact h
  have := (c2.mul h').neg
  simp only [zero_add, h0, inv_one, map_one, one_mul] at this ⊢
  refine Tendsto.congr (fun t => ?_) this
  change _ = t⁻¹ • (M.r (γ t)⁻¹ - 1)
  rw [mul_smul_comm, mul_sub, ← map_mul]; simp [smul_sub]
theorem deriv0 (M : IwasawaMatrixGroup G K) (σ : URep G) {u : σ.E} (hu : σ.IsKFiniteVector K u) : ∃ D : (M.ι → M.ι → ℝ) →L[ℝ] σ.E,
    ∀ (γ : ℝ → G) X, γ 0 = 1 → HasDerivAt (fun t i j => M.r (γ t) i j) X 0 →
      HasDerivAt (fun t => σ.ρ (γ t) u) (D X) 0 := by
  have := M.emb.secondCountableTopology
  have := M.emb.t2Space
  borelize G
  let μ : Measure G := Measure.haar
  obtain ⟨α, a, a1, a2, a3, -, -, a4⟩ := exists_smooth_conjInvariant_fixing_kFinite μ M σ (fun _ : Unit => u) (fun _ => hu) univ_mem
  obtain ⟨N, n1, n2⟩ := exists_compact_mem_nhds (1 : G)
  let Ω := N * tsupport α
  have cΩ : IsCompact Ω := n1.mul a3.isCompact
  let Lg : G → (M.ι → M.ι → ℝ) →L[ℝ] (M.ι → M.ι → ℝ) := fun g => LinearMap.toContinuousLinearMap
    { toFun := fun Y i j => (Matrix.of Y * M.r g) i j
      map_add' := fun _ _ => Matrix.add_mul _ _ _
      map_smul' := fun c x => Matrix.smul_mul c (Matrix.of x) (M.r g) }
  have cL : Continuous fun p : (M.ι → M.ι → ℝ) × G => Lg p.2 p.1 :=
    Continuous.matrix_mul (A := fun p : (M.ι → M.ι → ℝ) × G => Matrix.of p.1) continuous_fst
      (M.emb.continuous.comp continuous_snd)
  let F' : (M.ι → M.ι → ℝ) → G → (M.ι → M.ι → ℝ) →L[ℝ] σ.E := fun Y g =>
    ((fderiv ℝ a (Lg g Y)).comp (Lg g)).smulRight (σ.ρ g u)
  have cF : Continuous fun p : (M.ι → M.ι → ℝ) × G => F' p.1 p.2 := continuous_clm_apply.2 fun Z =>
    (((a1.continuous_fderiv (by simp)).comp cL).clm_apply (cL.comp (continuous_const.prodMk continuous_snd))).smul
      ((σ.cont u).comp continuous_snd)
  have cG : ∀ Y, Continuous fun g => a (Lg g Y) • σ.ρ g u := fun Y =>
    (a1.continuous.comp (cL.comp (.prodMk_right Y))).smul (σ.cont u)
  let o : M.ι → M.ι → ℝ := fun i j => (1 : Matrix M.ι M.ι ℝ) i j
  obtain ⟨C, hC⟩ := ((isCompact_closedBall o 1).prod cΩ).exists_bound_of_continuousOn cF.continuousOn
  have hΦ := hasFDerivAt_integral_of_dominated_of_fderiv_le (μ := μ.restrict Ω) (F := fun Y g => a (Lg g Y) • σ.ρ g u)
    (F' := F') (x₀ := o) (bound := fun _ => C) (Metric.closedBall_mem_nhds o one_pos)
    (.of_forall fun Y => (cG Y).aestronglyMeasurable) ((cG o).continuousOn.integrableOn_compact cΩ)
    (cF.comp (.prodMk_right o)).aestronglyMeasurable
    ((ae_restrict_mem cΩ.measurableSet).mono fun g hg Y hY => hC (Y, g) ⟨hY, hg⟩)
    (continuous_const.continuousOn.integrableOn_compact cΩ)
    (.of_forall fun g Y _ => ((a1.differentiable (by simp) _).hasFDerivAt.comp Y (Lg g).hasFDerivAt).smul_const _)
  refine ⟨-∫ g in Ω, F' o g ∂μ, fun γ X h0 h => ?_⟩
  obtain ⟨c, d⟩ := M.inv_deriv h0 h
  have := HasFDerivAt.comp_hasDerivAt_of_eq 0 hΦ d (by simp [o, h0])
  rw [map_neg] at this
  refine this.congr_of_eventuallyEq ?_
  filter_upwards [c.preimage_mem_nhds (h0 ▸ n2)] with t ht
  have ca : Continuous α := by rw [funext a2]; exact a1.continuous.comp M.emb.continuous
  have e : ∀ g, a (Lg g fun i j => M.r (γ t)⁻¹ i j) = α ((γ t)⁻¹ * g) := fun g => by rw [a2, map_mul]; rfl
  change _ = ∫ g in Ω, a (Lg g fun i j => M.r (γ t)⁻¹ i j) • σ.ρ g u ∂μ
  simp_rw [e]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun g hg => ?_, ← integral_mul_left_eq_self _ (γ t)]
  · conv_lhs => rw [← a4 ()]
    change rL σ _ _ = _
    rw [← (rL σ (γ t)).integral_comp_comm (integrable_compactSupport_smul_action μ σ ca a3 u)]
    simp [rL]
  · rw [image_eq_zero_of_notMem_tsupport fun h => hg (mem_mul.2 ⟨_, ht, _, h, by simp⟩), zero_smul]
theorem derivK (M : IwasawaMatrixGroup G K) (σ : URep G) {u : σ.E} (hu : σ.IsKFiniteVector K u) : ∃ D : (M.ι → M.ι → ℝ) →ₗ[ℝ] σ.E,
    (∀ X, σ.IsKFiniteVector K (D X)) ∧ ∀ (γ : ℝ → G) X, γ 0 = 1 → HasDerivAt (fun t i j => M.r (γ t) i j) X 0 →
      HasDerivAt (fun t => σ.ρ (γ t) u) (D X) 0 := by
  obtain ⟨D, hD⟩ := deriv0 M σ hu
  let 𝔤 := Submodule.span ℝ {X | ∃ γ : ℝ → G, γ 0 = 1 ∧ HasDerivAt (fun t i j => M.r (γ t) i j) X 0}
  obtain ⟨P, hP⟩ := LinearMap.exists_extend (LinearMap.id : 𝔤 →ₗ[ℝ] 𝔤)
  obtain ⟨s, s1, s2⟩ := (Submodule.fg_span_iff_fg_span_finset_subset _).1 (Module.Finite.iff_fg.1 hu)
  have hk : ∀ w : s, σ.IsKFiniteVector K w.1 := fun w => by
    obtain ⟨k, hk, e⟩ := s1 w.2
    refine @Submodule.finiteDimensional_of_le _ _ _ _ _ _ _ hu (Submodule.span_mono ?_)
    rintro _ ⟨j, hj, rfl⟩
    exact ⟨j * k, K.mul_mem hj hk, by simp [← e]⟩
  choose E hE using fun w => deriv0 M σ (hk w)
  let b := Module.finBasis ℝ (M.ι → M.ι → ℝ)
  let T := Submodule.span ℂ (range fun p : s × Fin _ => E p.1 (b p.2))
  have fT : FiniteDimensional ℂ T := FiniteDimensional.span_of_finite ℂ (finite_range _)
  have key : ∀ (γ : ℝ → G) X, γ 0 = 1 → HasDerivAt (fun t i j => M.r (γ t) i j) X 0 → ∀ w ∈ Submodule.span ℂ (s : Set σ.E),
      ∃ y ∈ T, HasDerivAt (fun t => σ.ρ (γ t) w) y 0 := fun γ X h0 h w hw => by
    refine Submodule.span_induction (p := fun w _ => ∃ y ∈ T, HasDerivAt (fun t => σ.ρ (γ t) w) y 0)
      (fun w hw => ⟨_, ?_, hE ⟨w, hw⟩ γ X h0 h⟩) ⟨0, T.zero_mem, by simpa using hasDerivAt_const _ _⟩ ?_ ?_ hw
    · rw [← b.sum_repr X, map_sum]
      exact T.sum_mem fun i _ => by rw [map_smul]; exact T.smul_of_tower_mem _ (Submodule.subset_span ⟨(_, i), rfl⟩)
    · rintro _ _ _ _ ⟨y, y1, y2⟩ ⟨z, z1, z2⟩; exact ⟨y + z, T.add_mem y1 z1, by simpa using y2.fun_add z2⟩
    · rintro c _ _ ⟨y, y1, y2⟩; exact ⟨c • y, T.smul_mem c y1, by simpa using y2.fun_const_smul c⟩
  have k2 : ∀ X ∈ 𝔤, ∀ k ∈ K, σ.ρ k (D X) ∈ T := fun X hX k hk => by
    refine Submodule.span_induction (p := fun X _ => σ.ρ k (D X) ∈ T) ?_ (by simp)
      (fun _ _ _ _ a b => by simpa using T.add_mem a b)
      (fun c x _ a => by rw [map_smul, ← Complex.coe_smul, map_smul]; exact T.smul_mem _ a) hX
    rintro X ⟨γ, h0, h⟩
    let Lk : (M.ι → M.ι → ℝ) →L[ℝ] (M.ι → M.ι → ℝ) := LinearMap.toContinuousLinearMap
      { toFun := fun Y i j => (M.r k * Matrix.of Y * M.r k⁻¹) i j
        map_add' := fun x y => by change M.r k * (Matrix.of x + Matrix.of y) * _ = _; rw [mul_add, add_mul]; rfl
        map_smul' := fun c y => by change M.r k * (c • Matrix.of y) * _ = _; rw [mul_smul_comm, smul_mul_assoc]; rfl }
    obtain ⟨y, y1, y2⟩ := key (fun t => k * γ t * k⁻¹) (Lk X) (by simp [h0])
      (by simp only [map_mul]; exact Lk.hasFDerivAt.comp_hasDerivAt 0 h) (σ.ρ k u)
      (s2 ▸ Submodule.subset_span ⟨k, hk, rfl⟩)
    have y3 := ((rL σ k).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0 (hD γ X h0 h)
    have : σ.ρ k (D X) = y := y3.unique (by simpa [Function.comp_def, rL] using y2)
    rwa [this]
  refine ⟨D.toLinearMap.comp (𝔤.subtype.comp P), fun X => ?_, fun γ X h0 h => ?_⟩
  · refine Submodule.finiteDimensional_of_le (S₂ := T) (Submodule.span_le.2 ?_)
    rintro _ ⟨k, hk, rfl⟩; exact k2 _ (P X).2 k hk
  · have : P X = ⟨X, Submodule.subset_span ⟨γ, h0, h⟩⟩ :=
      congrArg (fun f : 𝔤 →ₗ[ℝ] 𝔤 => f ⟨X, Submodule.subset_span ⟨γ, h0, h⟩⟩) hP
    simpa [this] using hD γ X h0 h
end LocalHarmonicAnalysis.HarishChandraAdmissibility
end
end
section
open Set Filter Topology Function MeasureTheory Matrix
set_option linter.unusedSectionVars false
noncomputable section
namespace LocalHarmonicAnalysis.HarishChandraAdmissibility
open SymplecticTransfer WhittakerFunctionals AdelicSymplecticBasics
def IwasawaMatrixGroup.pi {W : Type} [Fintype W] [DecidableEq W] {G : W → Type} [∀ w, Group (G w)] [∀ w, TopologicalSpace (G w)]
    {K : ∀ w, Subgroup (G w)} (M : ∀ w, IwasawaMatrixGroup (G w) (K w)) : IwasawaMatrixGroup (∀ w, G w) (Subgroup.pi univ K) where
  ι := Σ w, (M w).ι
  r := { toFun := fun g => blockDiagonal' fun w => (M w).r (g w)
         map_one' := by simp only [Pi.one_apply, map_one]; exact blockDiagonal'_one
         map_mul' := fun g h => by simp only [Pi.mul_apply, map_mul]; exact blockDiagonal'_mul _ _ }
  emb := (LeftInverse.isEmbedding (f := blockDiag') (g := blockDiagonal') blockDiag'_blockDiagonal'
    continuous_id.matrix_blockDiag' continuous_id.matrix_blockDiagonal').comp (IsEmbedding.piMap fun w => (M w).emb)
  wt := fun p => (M p.1).wt p.2
  tr := fun g => by
    choose g' h using fun w => (M w).tr (g w)
    exact ⟨g', by simp [h, blockDiagonal'_transpose]⟩
  cpt := by rw [Subgroup.coe_pi]; exact isCompact_univ_pi fun w => (M w).cpt
  orth := fun k hk => by
    simp only [MonoidHom.coe_mk, OneHom.coe_mk, blockDiagonal'_transpose, ← blockDiagonal'_mul,
      fun w => (M w).orth _ (hk w trivial)]
    exact blockDiagonal'_one
  iwa := fun g => by
    choose k hk b h1 h2 using fun w => (M w).iwa (g w)
    refine ⟨k, fun w _ => hk w, b, funext h1, ?_⟩
    rintro ⟨v, i⟩ ⟨w, j⟩ h
    obtain rfl : v = w := by_contra fun e => h (blockDiagonal'_apply_ne (fun w => (M w).r (b w)) i j e)
    exact (h2 v i j (by simpa using h)).imp (fun e => by rw [e]) id
theorem IwasawaMatrixGroup.pi_r {W : Type} [Fintype W] [DecidableEq W] {G : W → Type} [∀ w, Group (G w)] [∀ w, TopologicalSpace (G w)]
    {K : ∀ w, Subgroup (G w)} (M : ∀ w, IwasawaMatrixGroup (G w) (K w)) (g) :
    (IwasawaMatrixGroup.pi M).r g = blockDiagonal' fun w => (M w).r (g w) := rfl
def IwasawaMatrixGroup.comap {G G' : Type} [Group G] [TopologicalSpace G] [Group G'] [TopologicalSpace G'] {K : Subgroup G}
    (M : IwasawaMatrixGroup G K) (φ : G' →* G) (he : IsEmbedding φ) (hK : K ≤ φ.range)
    (ht : ∀ g, ∃ g', M.r (φ g') = (M.r (φ g))ᵀ) : IwasawaMatrixGroup G' (K.comap φ) where
  ι := M.ι
  r := M.r.comp φ
  emb := M.emb.comp he
  wt := M.wt
  tr := ht
  cpt := he.isInducing.isCompact_preimage' M.cpt hK
  orth := fun k hk => M.orth _ hk
  iwa := fun g => by
    obtain ⟨k, hk, b, e, hb⟩ := M.iwa (φ g)
    obtain ⟨k', rfl⟩ := hK hk
    refine ⟨k', hk, k'⁻¹ * g, by simp, ?_⟩
    rwa [MonoidHom.comp_apply, map_mul, map_inv, e, inv_mul_cancel_left]
theorem inv_upper {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hd : A.det ≠ 0) (h : ∀ i j, j < i → A i j = 0) :
    ∀ i j, j < i → A⁻¹ i j = 0 := by
  let := invertibleOfIsUnitDet A (Ne.isUnit hd)
  exact fun i j hij => blockTriangular_inv_of_blockTriangular (b := id) (fun i j hij => h i j hij) hij
def spT {n : ℕ} (g : Sp n ℝ) : Sp n ℝ := ⟨g.valᵀ, SymplecticGroup.transpose_mem g.2⟩
def symplecticMatrixGroup (n : ℕ) : IwasawaMatrixGroup (Sp n ℝ) (Kre n) where
  ι := Fin n ⊕ Fin n
  r := (Sp n ℝ).subtype
  emb := IsEmbedding.subtypeVal
  wt := wtB n
  tr := fun g => ⟨spT g, rfl⟩
  cpt := Kre_compact
  orth := fun _ hk => mem_Kre.1 hk
  iwa := fun g => by
    obtain ⟨ν, t, k, h1, h2, h3, h4⟩ := iwasawa_real (spT g).2
    let k' : Sp n ℝ := ⟨k, h3.1⟩
    have kk : k' ∈ Kre n := mem_Kre.2 h3.2
    have ki : (k'⁻¹).val = kᵀ := by
      rw [← Matrix.mul_one (k'⁻¹).val, ← h3.2, ← Matrix.mul_assoc]
      change (k'⁻¹ * k').val * _ = _; simp
    have r2 : (spT g * k'⁻¹).val.toRows₂ = fromCols 0 ((ν * t)⁻¹).valᵀ := by
      have : (k * kᵀ).toRows₂ = fromCols 0 1 := by
        rw [h3.2]; ext i (j | j) <;> simp [toRows₂, one_apply]
      change (spT g).val.toRows₂ * (k'⁻¹).val = _
      rw [h4, ki, Matrix.mul_assoc, show k.toRows₂ * kᵀ = (k * kᵀ).toRows₂ from rfl, this, mul_fromCols]; simp
    obtain ⟨a, b, e⟩ := exists_eq_siegelLevi_mul_siegelUnipotent (g := spT g * k'⁻¹) (by ext i j; exact congrFun (congrFun r2 i) (.inl j))
    have ea : a = ν * t := by
      have : (a⁻¹).valᵀ = ((ν * t)⁻¹).valᵀ := by
        ext i j
        have := congrFun (congrFun r2 i) (.inr j)
        rw [e] at this
        simpa [mS, nS, toRows₂, fromBlocks_multiply, ← transpose_mul] using this
      exact inv_injective (Units.ext (transpose_injective this))
    have u1 : ∀ i j, j < i → a.val i j = 0 := fun i j hij => by
      rw [ea, Units.val_mul, Matrix.mul_apply]
      refine Finset.sum_eq_zero fun l _ => ?_
      by_cases hl : l = j
      · rw [hl, h1.2 i j hij, zero_mul]
      · rw [h2 l j hl, mul_zero]
    have u2 := inv_upper (GeneralLinearGroup.det_ne_zero a) u1
    refine ⟨k'⁻¹, inv_mem kk, k' * g, by simp, ?_⟩
    have e2 : (k' * g).val = (mS a * nS b).valᵀ := by
      rw [← e, Submonoid.coe_mul, Submonoid.coe_mul, ki, transpose_mul]; rfl
    change Tri _ (k' * g).val
    rw [e2]
    rintro (i | i) (j | j) h <;> simp [mS, nS, fromBlocks_multiply, wtB] at h ⊢
    · rcases lt_trichotomy i j with x | x | x
      · exact absurd (u1 j i x) h
      · exact Or.inl x
      · exact Or.inr x
    · omega
    · rcases lt_trichotomy i j with x | x | x
      · exact Or.inr x
      · exact Or.inl x
      · exact absurd (u2 i j x) h
variable (ι : Type) [Fintype ι] [DecidableEq ι]
def RealOrthogonalSubgroup : Subgroup (GL ι ℝ) where
  carrier := {g | g.val * g.valᵀ = 1}
  one_mem' := by simp
  mul_mem' := fun {a b} ha hb => by
    simp only [mem_setOf_eq, Units.val_mul, transpose_mul] at *
    rw [mul_assoc, ← mul_assoc b.val, hb, one_mul, ha]
  inv_mem' := fun {a} ha => by
    simp only [mem_setOf_eq] at *
    have : (a⁻¹).val = a.valᵀ := by rw [← Matrix.mul_one (a⁻¹).val, ← ha, ← mul_assoc]; simp
    rw [this, transpose_transpose]; exact mul_eq_one_comm.1 ha
theorem gl_emb : IsEmbedding (Units.val : GL ι ℝ → Matrix ι ι ℝ) :=
  Units.isEmbedding_val_mk' (f := Inv.inv) (fun A hA => (continuousAt_matrix_inv A (by
    rw [Ring.inverse_eq_inv']
    exact continuousAt_inv₀ ((isUnit_iff_isUnit_det A).1 hA).ne_zero)).continuousWithinAt) fun u => by simp
def glT (g : GL ι ℝ) : GL ι ℝ := ⟨g.valᵀ, (g⁻¹).valᵀ, by rw [← transpose_mul]; simp, by rw [← transpose_mul]; simp⟩
def generalLinearMatrixGroup : IwasawaMatrixGroup (GL ι ℝ) (RealOrthogonalSubgroup ι) where
  ι := ι
  r := Units.coeHom _
  emb := gl_emb ι
  wt := fun i => (Fintype.equivFin ι i : ℕ)
  tr := fun g => ⟨glT ι g, rfl⟩
  cpt := by
    refine (gl_emb ι).isCompact_iff.2 ((isCompact_univ_pi fun _ => isCompact_univ_pi fun _ =>
      isCompact_Icc (a := (-1 : ℝ)) (b := 1)).of_isClosed_subset ?_ ?_)
    · have : Units.val '' (RealOrthogonalSubgroup ι : Set (GL ι ℝ)) = {A : Matrix ι ι ℝ | A * Aᵀ = 1} := Set.ext fun A =>
        ⟨fun ⟨g, a, b⟩ => b ▸ a, fun h => ⟨⟨A, Aᵀ, h, mul_eq_one_comm.1 h⟩, h, rfl⟩⟩
      rw [this]
      exact isClosed_eq (continuous_id.matrix_mul continuous_id.matrix_transpose) continuous_const
    · rintro _ ⟨g, hg, rfl⟩ i - j -
      have h1 : ∑ l, g.val i l * g.val i l = 1 := by simpa [Matrix.mul_apply] using congrFun (congrFun hg i) i
      have := Finset.single_le_sum (f := fun l => g.val i l * g.val i l) (fun _ _ => mul_self_nonneg _) (Finset.mem_univ j)
      exact abs_le.1 (abs_le_one_iff_mul_self_le_one.2 (this.trans h1.le))
  orth := fun _ h => h
  iwa := fun g => by
    let e := Fintype.equivFin ι
    let h := g.val.submatrix e.symm e.symm
    have hd : h.det ≠ 0 := by rw [det_submatrix_equiv_self]; exact GeneralLinearGroup.det_ne_zero g
    have hG : (hᵀ * hᵀᵀ).PosDef := CellEstimates.posDef_of_minor (B := hᵀ⁻¹) (by
      rw [mul_nonsing_inv _ (by simpa using hd)]; simp)
    obtain ⟨A, a1, a2⟩ := exists_upperTriangular_cholesky_of_posDef hG
    have hA : A.det ≠ 0 := fun h0 => by
      have := congrArg det a2
      rw [det_mul, h0] at this; simp at this
    let a : GL ι ℝ := GeneralLinearGroup.mkOfDetNeZero (A.submatrix e e) (by rwa [det_submatrix_equiv_self])
    refine ⟨g * a, ?_, a⁻¹, by simp, fun i j hij => ?_⟩
    · refine mul_eq_one_comm.1 ?_
      have : (g * a).val = (h * A).submatrix e e := by rw [← submatrix_mul_equiv _ _ _ e]; simp [h, a]
      rw [this, transpose_submatrix, submatrix_mul_equiv, transpose_mul, ← submatrix_one_equiv e, ← a2]
      simp [Matrix.mul_assoc]
    · have : A⁻¹ (e i) (e j) ≠ 0 := by simpa [a, inv_submatrix_equiv] using hij
      rcases lt_trichotomy (e i) (e j) with x | x | x
      · exact Or.inr (Int.ofNat_lt.2 x)
      · exact Or.inl (e.injective x)
      · exact absurd (inv_upper hA a1 _ _ x) this
variable (W : Type) [Fintype W] [DecidableEq W]
def glPi : GL ι (W → ℝ) →* (W → GL ι ℝ) := MonoidHom.pi fun w => GeneralLinearGroup.map (Pi.evalRingHom _ w)
def glPi' (h : W → GL ι ℝ) : GL ι (W → ℝ) := ⟨of fun i j w => (h w).val i j, of fun i j w => (h w)⁻¹.val i j,
  by ext i j w; simpa [Matrix.mul_apply, one_apply, apply_ite (fun f : W → ℝ => f w)] using congrFun (congrFun (h w).mul_inv i) j,
  by ext i j w; simpa [Matrix.mul_apply, one_apply, apply_ite (fun f : W → ℝ => f w)] using congrFun (congrFun (h w).inv_mul i) j⟩
theorem glPi_r (h) : glPi ι W (glPi' ι W h) = h := by ext; rfl
theorem glPi_emb : IsEmbedding (glPi ι W) :=
  LeftInverse.isEmbedding (f := glPi' ι W) (fun g => by ext; rfl)
    (cont_gl (fun i j => continuous_pi fun w => (gl_entry_cont i j).comp (continuous_apply w))
      fun i j => continuous_pi fun w => (gl_inv_entry_cont i j).comp (continuous_apply w))
    (continuous_pi fun w => cont_gl (fun i j => (continuous_apply w).comp (gl_entry_cont i j))
      fun i j => (continuous_apply w).comp (gl_inv_entry_cont i j))
def piGeneralLinearMatrixGroup : IwasawaMatrixGroup (GL ι (W → ℝ)) ((Subgroup.pi univ fun _ => RealOrthogonalSubgroup ι).comap (glPi ι W)) :=
  (IwasawaMatrixGroup.pi fun _ : W => generalLinearMatrixGroup ι).comap (glPi ι W) (glPi_emb ι W) (fun k _ => ⟨_, glPi_r ι W k⟩) fun g =>
    let ⟨g', h⟩ := (IwasawaMatrixGroup.pi fun _ : W => generalLinearMatrixGroup ι).tr (glPi ι W g)
    ⟨glPi' ι W g', by rw [glPi_r, h]⟩
end LocalHarmonicAnalysis.HarishChandraAdmissibility
end
end
