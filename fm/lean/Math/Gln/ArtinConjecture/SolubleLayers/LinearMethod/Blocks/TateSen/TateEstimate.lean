import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Blocks.TateSen.OpenSubgroup
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Blocks.TateSen.TwistedAction
open PadicHodge Filter Topology
noncomputable section
namespace ArtinSoluble.L.Blk.Tate
open Tilt Ann
variable {p : ℕ} [hp : Fact p.Prime] {K : PField p} {I J J' : Ivl} {R n : Type} [NormedCommRing R] [Algebra (Unr p) R] [hR : Coef p R]
  [Fintype n] [DecidableEq n] (ρ : ContinuousWeilRep K R n) {η : ℝ} {U : Subgroup (Weil p)} {z : P.Roots p} {ϑ : R} {γ : inertia K}

theorem piMap_cpt [IsTate R] {V W : Type} [NormedAddCommGroup V] [Module R V] [IsBoundedSMul R V] [NormedAddCommGroup W] [Module R W]
    [IsBoundedSMul R W] {f : V →L[R] W} (h : f ∈ cpt R V W) : ContinuousLinearMap.piMap (fun _ : n => f) ∈ cpt R (n → V) (n → W) :=
  cpt_congr (sum_mem (t := .univ) fun (i : n) _ => comp_cpt (ContinuousLinearMap.single R (fun _ : n => W) i)
    (cpt_comp h (ContinuousLinearMap.proj (φ := fun _ : n => V) i))) fun x => by ext; simp

variable (R) in
theorem exists_comb {B : Type} [NormedCommRing B] [Algebra R B] [IsBoundedSMul R B] (e : n → n → B) :
    ∃ E : (n → B) →L[R] n → B, ∀ x, E x = ∑ j, x j • e j :=
  ⟨⟨(Fintype.linearCombination B e).restrictScalars R, show Continuous fun x : n → B => ∑ j, x j • e j by fun_prop⟩, fun _ => rfl⟩

variable (cl : IsClosed (U : Set (Weil p))) (sub : U ≤ inertia K) (e0 : 0 < η)
  (ker : ∀ g : inertia K, g.1 ∈ cycKer p ⊓ U → ∀ i j, ‖(ρ (ofI g) - (1 : R) • 1 : Matrix n n R) i j‖ ≤ η)
include cl sub e0 ker

variable (J) in
theorem exists_frame : ∃ E : (n → Ann p R J) →L[R] n → Ann p R J, (∀ x, ‖E x - x‖ ≤ cst p J * η * ‖x‖) ∧
    (∀ x : n → Ann p R J, (∀ i, ∀ g ∈ cycKer p ⊓ U, ia g (x i) = x i) → E x ∈ CyclotomicKernelInvariants J ρ U) ∧
    ∀ I (le : I ≤ J), ∃ F : (n → Ann p R I) →L[R] n → Ann p R I, ∀ x, F (vectorRestrictCLM p R n le x) = vectorRestrictCLM p R n le (E x) := by
  have c1 := one_lt_cst p J
  obtain ⟨P, -, hP⟩ := exists_proj_cyclotomicKernelInvariants J ρ cl sub c1
  have ex (j : n) : ∃ e ∈ CyclotomicKernelInvariants J ρ U, ‖e - Pi.single j 1‖ ≤ cst p J * η := ⟨_, (P (Pi.single j 1)).2, hP _ _ _ fun g hg =>
    (pi_norm_le_iff_of_nonneg e0.le).2 fun i => ueq ((norm_inertiaTwist_sub_smul_le ρ (ker g hg) (Pi.single j 1) i).trans
      (mul_le_of_le_one_right e0.le (by rw [Pi.norm_single]; exact norm_one_le))) (by simp [Pi.single_apply])⟩
  choose e e1 e2 using ex
  obtain ⟨E, hE⟩ := exists_comb R e
  refine ⟨E, fun x => ?_, fun x h g hg => ?_, fun I le => (exists_comb R fun j => vectorRestrictCLM p R n le (e j)).imp fun F h x => ?_⟩
  · refine ueq (x := ∑ j, x j • (e j - Pi.single j 1)) (norm_sum_le_of_forall_le₄ fun j => ?_) (by ext; simp [hE, mul_sub, Pi.single_apply])
    grw [norm_smul_le, e2, norm_le_pi_norm x, mul_comm]
  · simp only [hE, map_sum, inertiaTwist_smul, h _ _ hg, e1 _ g hg]
  · ext; simp [h, hE, vectorRestrictCLM_apply]

variable (gen : ∀ i j, ‖(ρ (ofI γ) - ϑ • 1 : Matrix n n R) i j‖ ≤ η) (t1 : ‖ϑ‖ ≤ 1) (sm : cst p J ^ 7 * η < 1) {le : J ≤ J'}
  {h k : Ann p R J →L[R] Ann p R J} (P : IsSubgroupParametrix z η U γ.1 ϑ le h k)
include gen t1 sm P

omit cl in
theorem IsSubgroupParametrix.approx {E : (n → Ann p R J) → n → Ann p R J} (hE : ∀ x, ‖E x - x‖ ≤ cst p J * η * ‖x‖) {x} (hx : x ∈ CyclotomicKernelInvariants J ρ U) :
    ‖twI J ρ γ (E (h ∘ x)) - E (h ∘ x) + E (k ∘ x) - x‖ ≤ cst p J ^ 7 * η * ‖x‖ ∧
    ‖E (h ∘ (twI J ρ γ x - x)) + E (k ∘ x) - x‖ ≤ cst p J ^ 7 * η * ‖x‖ := by
  have c1 := (one_lt_cst p J).le
  have t1 := (norm_algebraMap_le (p := p) (J := J) ϑ).trans t1
  have tw := norm_inertiaTwist_sub_smul_le (J := J) ρ gen
  choose a b using fun i => P.inv (x i) ‖x‖ (norm_le_pi_norm x i) fun g hg => by
    simpa only [hx ⟨g, sub hg.2⟩ hg, one_smul, norm_sub_rev (x i)] using norm_inertiaTwist_sub_smul_le ρ (ker ⟨g, sub hg.2⟩ hg) x i
  simp only [Algebra.smul_def] at a tw
  have u1 : ‖x‖ ≤ cst p J ^ 5 * ‖x‖ := le_mul_of_one_le_left (norm_nonneg _) (one_le_pow₀ c1)
  have u0 : cst p J ^ 7 * η * ‖x‖ ≤ ‖x‖ := mul_le_of_le_one_left (norm_nonneg _) sm.le
  have up (m : ℕ) (l : m ≤ 7) : cst p J ^ m * η * ‖x‖ ≤ cst p J ^ 7 * η * ‖x‖ := by gcongr
  have hb {y : n → Ann p R J} (l : ∀ i, ‖y i‖ ≤ ‖x‖) (i) : ‖(h ∘ y) i‖ ≤ cst p J ^ 5 * ‖x‖ := (P.h_le _).trans (by grw [l])
  have near {y : n → Ann p R J} (l : ∀ i, ‖y i‖ ≤ cst p J ^ 5 * ‖x‖) (i) : ‖E y i - y i‖ ≤ cst p J ^ 7 * η * ‖x‖ :=
    (norm_le_pi_norm (E y - y) i).trans (by grw [hE, (pi_norm_le_iff_of_nonneg (by positivity)).2 l, ← up 6 (by decide)]; apply le_of_eq; ring)
  have h1 := hb (norm_le_pi_norm x)
  have n1 := near h1
  have n2 := near (y := k ∘ x) fun i => ueq (norm_add_le_of_le_of_le₃ (norm_add_le_of_le_of_le₃ (usub ((a i).trans (u0.trans u1)) (umul t1 ((norm_annulusAction_le γ.1 _).trans (h1 i)))) (h1 i))
    ((norm_le_pi_norm x i).trans u1)) (by simp only [Function.comp]; ring)
  constructor <;> refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
  · have y : ‖E (h ∘ x)‖ ≤ cst p J ^ 5 * ‖x‖ := (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i =>
      ueq (norm_add_le_of_le_of_le₃ ((n1 i).trans (u0.trans u1)) (h1 i)) (sub_add_cancel ..)
    refine ueq (norm_add_le_of_le_of_le₃ (norm_add_le_of_le_of_le₃ (usub (norm_add_le_of_le_of_le₃ (a i) (n2 i)) (n1 i)) (umul t1 ((norm_annulusAction_le γ.1 _).trans (n1 i)))) ((tw (E (h ∘ x)) i).trans ?_))
      (by simp only [Pi.sub_apply, Pi.add_apply, Function.comp_apply, map_sub]; ring)
    grw [y, ← up 5 (by decide)]; apply le_of_eq; ring
  · have n3 := near (hb (y := twI J ρ γ x - x) fun i => ueq (usub (norm_add_le_of_le_of_le₃ ((tw x i).trans (by simpa using (up 0 (by decide)).trans u0))
      (umul t1 ((norm_annulusAction_le γ.1 _).trans (norm_le_pi_norm x i)))) (norm_le_pi_norm x i)) (by rw [sub_add_cancel, Pi.sub_apply])) i
    refine ueq (norm_add_le_of_le_of_le₃ (y := h (twI J ρ γ x i - ϑ • ia γ.1 (x i))) (norm_add_le_of_le_of_le₃ (norm_add_le_of_le_of_le₃ (norm_add_le_of_le_of_le₃ (a i) (n2 i)) n3) (umul t1 (b i))) ?_) ?_
    · grw [P.h_le, Algebra.smul_def, tw, ← up 5 (by decide)]; apply le_of_eq; ring
    · simp only [Pi.sub_apply, Pi.add_apply, Function.comp_apply, map_sub, map_smul]
      rw [Algebra.smul_def]; ring

omit cl sub e0 ker gen t1 sm P in
theorem exact_of_approx {M : Type} [NormedAddCommGroup M] [Module R M] [IsBoundedSMul R M] {D : Submodule R M} [CompleteSpace D] (T : M →L[R] M)
    (m : ∀ x ∈ D, T x ∈ D) (H C : M →L[R] D) {θ : ℝ} (t : θ < 1)
    (b : ∀ x ∈ D, ‖T (H x) - H x + C x - x‖ ≤ θ * ‖x‖ ∧ ‖(H (T x - x)).1 + C x - x‖ ≤ θ * ‖x‖) :
    ∃ F G : D →L[R] D, (∀ x, T (H (F x)) - H (F x) + C (F x) = x) ∧ ∀ x : D, G (H (T x - x) + C x) = x := by
  obtain ⟨F, f, -⟩ := neumann (((T.restrict m ∘L H - H + C) ∘L D.subtypeL)) t fun x => (b _ x.2).1
  obtain ⟨G, -, g⟩ := neumann ((H ∘L (T - ContinuousLinearMap.id R M) + C) ∘L D.subtypeL) t fun x => (b _ x.2).2
  exact ⟨F, G, fun x => congrArg Subtype.val (f x), g⟩

theorem IsSubgroupParametrix.exact (mem : γ.1 ∈ U) : ∃ H C : (n → Ann p R J) →L[R] CyclotomicKernelInvariants J ρ U,
    (∃ F G : CyclotomicKernelInvariants J ρ U →L[R] CyclotomicKernelInvariants J ρ U, (∀ x, twI J ρ γ (H (F x)) - H (F x) + C (F x) = x) ∧ ∀ x : CyclotomicKernelInvariants J ρ U, G (H (twI J ρ γ x - x) + C x) = x) ∧
    (Low J z ϑ → ∀ x, C x = 0) ∧ (∀ I (i : Inner I J), vectorRestrictCLM p R n i.le ∘L (CyclotomicKernelInvariants J ρ U).subtypeL ∘L C ∈ cpt R _ _) ∧
    (Inner J J' → C ∘L vectorRestrictCLM p R n le ∈ cpt R _ _) := by
  have := isTate p R
  obtain ⟨E, e1, e2, e3⟩ := exists_frame J ρ cl sub e0 ker
  obtain ⟨H, eH⟩ : ∃ H : (n → Ann p R J) →L[R] CyclotomicKernelInvariants J ρ U, ∀ x, (H x).1 = E (h ∘ x) :=
    ⟨(E ∘L .piMap fun _ => h).codRestrict _ fun x => e2 _ fun i => P.h_fix (x i), fun _ => rfl⟩
  obtain ⟨C, eC⟩ : ∃ H : (n → Ann p R J) →L[R] CyclotomicKernelInvariants J ρ U, ∀ x, (H x).1 = E (k ∘ x) :=
    ⟨(E ∘L .piMap fun _ => k).codRestrict _ fun x => e2 _ fun i => P.k_fix (x i), fun _ => rfl⟩
  refine ⟨H, C, exact_of_approx _ (fun _ => inertiaTwist_mem_cyclotomicKernelInvariants ρ mem) H C sm fun x hx => ?_, fun l x => Subtype.ext ?_, fun I i => ?_, fun i => ?_⟩
  · simp only [eH, eC]; exact P.approx ρ sub e0 ker gen t1 sm e1 hx
  · rw [eC, P.zero l]; exact E.map_zero
  · obtain ⟨F, hF⟩ := e3 I i.le
    exact cpt_congr (comp_cpt F (piMap_cpt (P.left I i))) fun x => (hF (k ∘ x)).trans (congrArg _ (eC x).symm)
  · obtain ⟨Q, hQ, -⟩ := exists_proj_cyclotomicKernelInvariants J ρ cl sub one_lt_two
    exact cpt_congr (comp_cpt (Q ∘L E) (piMap_cpt (P.right i))) fun x =>
      Subtype.ext ((hQ _ (e2 (k ∘ vectorRestrictCLM p R n le x) fun i => P.k_fix _)).trans (eC _).symm)

end ArtinSoluble.L.Blk.Tate
