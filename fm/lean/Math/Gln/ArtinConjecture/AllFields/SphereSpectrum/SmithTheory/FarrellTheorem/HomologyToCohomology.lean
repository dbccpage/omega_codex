import Gln.ArtinConjecture.AllFields.Chains.BarComparison
import Gln.ArtinConjecture.AllFields.Chains.HomologicalDimension
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.Equivariant
noncomputable section
open scoped Classical
open CategoryTheory Limits Filter
namespace ArtinAllFields.SphereSpectrum.SmithTheory.Far
open ArtinSoluble.Z.K Ch.Bar Top.HomotopyCayleyHamilton
variable {R Γ Z V : Type} [CommRing R] [Group Γ] [AddCommGroup Z] [AddCommGroup V] {n : ℕ}

section
variable [Module R Z] [Module R V] (ρ : Representation R Γ Z)

theorem isZero_iff : IsZero (groupHomology (.of ρ) (n + 1)) ↔ ∀ x, dd ρ (n + 1) n x = 0 → ∃ y, dd ρ (n + 1 + 1) (n + 1) y = x :=
  (HomologicalComplex.exactAt_iff_isZero_homology _ _).symm.trans <|
    (HomologicalComplex.exactAt_iff' _ (n + 1 + 1) (n + 1) n (by simp) (by simp)).trans (ShortComplex.moduleCat_exact_iff _)

theorem isZero_of_higman [Fintype Γ] (φ : Z →ₗ[R] Z) (h : ∀ x, ∑ g, ρ g (φ (ρ g⁻¹ x)) = x) : IsZero (groupHomology (.of ρ) (n + 1)) := by
  have (n : ℕ) : ∃ H : ((Fin n → Γ) →₀ Z) →ₗ[R] (Fin (n + 1) → Γ) →₀ Z, ∀ x a, H (cls ρ x a) = ∑ γ, cls ρ (Matrix.vecCons γ x) (ρ γ (φ (ρ γ⁻¹ a))) := by
    refine ⟨Finsupp.lsum R fun g => ∑ γ, cls ρ (Matrix.vecCons γ (Fin.partialProd g)) ∘ₗ ρ γ ∘ₗ φ ∘ₗ ρ γ⁻¹, fun x a => ?_⟩
    obtain ⟨δ, g, rfl⟩ : ∃ γ g, (fun i => γ * Fin.partialProd g i) = x := ⟨_, _, Fin.partialProd_left_inv x⟩
    obtain ⟨a, rfl⟩ : ∃ b, ρ δ b = a := ⟨ρ δ⁻¹ a, by simp⟩
    rw [cls_mul, cls_partialProd, Finsupp.lsum_single, LinearMap.sum_apply]
    refine Fintype.sum_equiv (Equiv.mulLeft δ) _ _ fun γ => (cls_mul δ _ _).symm.trans (congrArg₂ (cls ρ · ·) ?_ (by simp))
    ext i; cases i using Fin.cases <;> simp
  choose H hH using this
  have key (z) : dd ρ (n + 1 + 1) (n + 1) (H _ z) + H _ (dd ρ (n + 1) n z) = z := by
    induction z using Finsupp.induction_linear with
    | zero => simp
    | add a b ha hb => simp only [map_add]; rw [add_add_add_comm, ha, hb]
    | single g a =>
      rw [← cls_partialProd (ρ := ρ)]; generalize Fin.partialProd g = x
      have e (γ) (j : Fin (n + 2)) : (fun i => Matrix.vecCons γ x (j.succ.succAbove i)) = Matrix.vecCons γ fun i => x (j.succAbove i) := by
        ext i; cases i using Fin.cases <;> simp
      simp only [hH, map_sum, dd_cls_eq_alternating_sum, map_zsmul]
      rw [Finset.sum_comm, Fin.sum_univ_succ]
      simp only [e, Fin.val_zero, pow_zero, one_smul, Fin.zero_succAbove, Matrix.cons_val_succ, ← map_sum, h, Fin.val_succ, pow_succ, mul_neg_one,
        neg_smul, Finset.sum_neg_distrib, Finset.smul_sum, neg_add_cancel_right]
  exact (isZero_iff ρ).2 fun x hx => ⟨H _ x, by simpa [hx] using key x⟩

variable (R V n) in
def pair (c : List Γ → Z) : ((Fin n → Γ) →₀ Z →ₗ[R] V) →ₗ[R] V := Finsupp.lsum R fun g => LinearMap.applyₗ (c (.ofFn (Fin.partialProd g)))

variable {ρ} {c : List Γ → Z}

theorem pair_apply (z) : pair R V n c z = ∑ g ∈ z.support, z g (c (.ofFn (Fin.partialProd g))) := rfl

theorem pair_cls (h : Equivariant ρ c) (x a) : pair R V n c (cls (ρ.linHom 1) x a) = a (c (.ofFn x)) := by
  rw [cls_apply, pair, Finsupp.lsum_single]
  show a (ρ (x 0)⁻¹⁻¹ (c _)) = _
  rw [inv_inv, ← h, List.map_ofFn]
  exact congrArg (fun x => a (c (.ofFn x))) (Fin.partialProd_left_inv x)

theorem pair_boundary_eq_pair_coboundary (h : Equivariant ρ c) (z) : pair R V n c (dd (ρ.linHom 1) (n + 1) n z) = pair R V _ (cob c) z := by
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | single g a =>
    rw [← cls_partialProd (ρ := ρ.linHom 1), pair_cls h.cob, dd_cls_eq_alternating_sum, cob_ofFn]
    simp only [map_sum, map_zsmul, pair_cls h]

theorem eq_zero_of_pair {z} (h : ∀ c : List Γ → Z, Equivariant ρ c → pair R V n c z = 0) : z = 0 := by
  ext g a
  obtain ⟨c, c1, c2⟩ : ∃ c, Equivariant ρ c ∧ ∀ g' : Fin n → Γ, c (.ofFn (Fin.partialProd g')) =
      (Pi.single (.ofFn (Fin.partialProd g)) a : List Γ → Z) (.ofFn (Fin.partialProd g')) := by
    generalize (Pi.single (.ofFn (Fin.partialProd g)) a : List Γ → Z) = y
    refine ⟨fun s => s.casesOn 0 fun g t => ρ g (y ((g :: t).map (g⁻¹ • ·))), ?_, by simp [Function.comp_def]⟩
    rintro γ (_ | ⟨g, t⟩) <;> simp [Function.comp_def, mul_assoc]
  have := h c c1
  rwa [pair_apply, Finset.sum_eq_single g _ (by simp +contextual), c2, Pi.single_eq_same] at this
  intro g' _ ne
  rw [c2, Pi.single_eq_of_ne, map_zero]
  exact fun e => ne (funext fun i => by rw [← Fin.partialProd_right_inv g', List.ofFn_injective e, Fin.partialProd_right_inv])

variable (ρ) in
def ProZero (r : ℕ) : Prop := ∀ T : Finset (Fin r → Γ), ∃ U : Finset (Fin (r + 1) → Γ), ∀ c : List Γ → Z, Equivariant ρ c →
  (∀ x ∈ U, cob c (.ofFn x) = 0) → ∃ e, Equivariant ρ e ∧ ∀ x ∈ T, cob e (.ofFn x) = c (.ofFn x)

theorem proZero (h : ∀ (V : Type) [AddCommGroup V] [Module R V], IsZero (groupHomology (.of (ρ.linHom (1 : Representation R Γ V))) (n + 1))) :
    ProZero ρ (n + 2) := by
  intro T
  let W : Submodule R (T → Z) :=
    { carrier := {f | ∃ e, Equivariant ρ e ∧ ∀ x : T, cob e (.ofFn x.1) = f x}
      zero_mem' := ⟨fun _ => 0, fun _ _ => by simp, fun _ => cob_zero⟩
      add_mem' := fun ⟨a, a1, a2⟩ ⟨b, b1, b2⟩ => ⟨fun s => a s + b s, fun γ s => by simp only [a1 γ, b1 γ, map_add], fun x => by rw [cob_add, a2, b2]; rfl⟩
      smul_mem' := fun r _ ⟨a, a1, a2⟩ => ⟨fun s => r • a s, fun γ s => by simp only [a1 γ, _root_.map_smul], fun x => by rw [cob_smul, a2]; rfl⟩ }
  obtain ⟨V, _, _, π, hπ⟩ : ∃ (V : Type) (_ : AddCommGroup V) (_ : Module R V) (π : (T → Z) →ₗ[R] V), ∀ f, π f = 0 ↔ f ∈ W :=
    ⟨_ ⧸ W, inferInstance, inferInstance, W.mkQ, fun _ => Submodule.Quotient.mk_eq_zero W⟩
  obtain ⟨z, hz⟩ : ∃ z, ∀ c, Equivariant ρ c → pair R V (n + 1) c z = π fun x => c (.ofFn x.1) :=
    ⟨∑ x : T, cls (ρ.linHom 1) x.1 (π ∘ₗ LinearMap.single R (fun _ => Z) x), fun c hc => by
      simp only [map_sum, pair_cls hc, LinearMap.comp_apply]
      rw [← map_sum]; exact congrArg π (Finset.univ_sum_single _)⟩
  obtain ⟨y, rfl⟩ := (isZero_iff _).1 (h V) z (eq_zero_of_pair (ρ := ρ) fun c hc => by rw [pair_boundary_eq_pair_coboundary hc, hz _ hc.cob, hπ]; exact ⟨c, hc, fun _ => rfl⟩)
  refine ⟨y.support.image Fin.partialProd, fun c hc k => ?_⟩
  obtain ⟨e, e1, e2⟩ := (hπ fun x => c (.ofFn x.1)).1 (by
    rw [← hz c hc, pair_boundary_eq_pair_coboundary hc, pair_apply]
    exact Finset.sum_eq_zero fun g hg => by rw [k _ (Finset.mem_image_of_mem _ hg), map_zero])
  exact ⟨e, e1, fun x hx => e2 ⟨x, hx⟩⟩

theorem ProZero.exact [Countable Γ] (h : ProZero ρ n) (h' : ProZero ρ (n + 1)) (hc : Equivariant ρ c) (cl : ∀ s, s.length = n + 2 → cob c s = 0) :
    ∃ w, Equivariant ρ w ∧ ∀ s, s.length = n + 1 → cob w s = c s := by
  choose T _ hT using fun r => exists_seq_monotone_tendsto_atTop_atTop (Finset (Fin r → Γ))
  have ev {r} (x : Fin r → Γ) : ∀ᶠ j in atTop, x ∈ T r j := by simpa using (hT r).eventually_ge_atTop {x}
  choose U hU using h
  let X (j : ℕ) := {e : List Γ → Z // Equivariant ρ e ∧ ∀ x ∈ U (T _ j) ∪ T _ j, cob e (.ofFn x) = c (.ofFn x)}
  have x0 (j) : X j := Classical.indefiniteDescription _ ((h' _).choose_spec c hc fun x _ => cl _ List.length_ofFn)
  have step (j) (e : X j) : ∃ e' : X (j + 1), ∀ x ∈ T n j, e'.1 (.ofFn x) = e.1 (.ofFn x) := by
    obtain ⟨f, f1, f2⟩ := (h' (U (T _ j) ∪ (U (T _ (j + 1)) ∪ T _ (j + 1)))).choose_spec c hc fun x _ => cl _ List.length_ofFn
    obtain ⟨g, g1, g2⟩ := hU (T _ j) (fun s => e.1 s - f s) (fun γ s => by simp only [e.2.1 γ, f1 γ, map_sub]) fun x hx => by
      rw [cob_sub, e.2.2 x (Finset.mem_union_left _ hx), f2 x (Finset.mem_union_left _ hx), sub_self]
    exact ⟨⟨fun s => f s + cob g s, fun γ s => by simp only [g1.cob γ, f1 γ, map_add], fun x hx => by
      rw [cob_add, cob_cob, add_zero, f2 x (Finset.mem_union_right _ hx)]⟩, fun x hx => by simp [g2 x hx]⟩
  choose nx hnx using step
  let e (j) : X j := Nat.rec (x0 0) nx j
  have lim (s : List Γ) : ∃ a, ∀ᶠ j in atTop, (if s.length = n then (e j).1 s else 0) = a := by
    by_cases l : s.length = n
    · simp only [if_pos l]
      obtain ⟨x, rfl⟩ := exists_ofFn l
      obtain ⟨k, hk⟩ := eventually_atTop.1 (ev x)
      exact ⟨(e k).1 (.ofFn x), eventually_atTop.2 ⟨k, Nat.le_induction rfl fun j hj ih => (hnx j _ x (hk j hj)).trans ih⟩⟩
    · exact ⟨0, by simp [l]⟩
  choose w hw using lim
  refine ⟨w, fun γ s => ?_, fun s l => ?_⟩
  · obtain ⟨j, a, b⟩ := ((hw s).and (hw (s.map (γ • ·)))).exists
    rw [← a, ← b, (e j).2.1, List.length_map]; split_ifs <;> simp
  · obtain ⟨x, rfl⟩ := exists_ofFn l
    obtain ⟨j, a, b⟩ := ((ev x).and (eventually_all.2 fun i : Fin (n + 1) => hw (.ofFn fun k => x (i.succAbove k)))).exists
    rw [← (e j).2.2 x (Finset.mem_union_right _ a), cob_ofFn, cob_ofFn]
    simp [← b]

end

theorem exact_of_hDim [Countable Γ] {b} (dim : Ch.HasHomologicalDimensionLE Γ b) {ρ : Representation ℤ Γ Z}
    (h : ∀ (F : Subgroup Γ) [Fintype F], ∃ φ : Z →+ Z, ∀ x, ∑ g : F, ρ g (φ (ρ g.1⁻¹ x)) = x) (le : b ≤ n) {c : List Γ → Z}
    (hc : Equivariant ρ c) (cl : ∀ s, s.length = n + 4 → cob c s = 0) : ∃ w, Equivariant ρ w ∧ ∀ s, s.length = n + 3 → cob w s = c s := by
  suffices k : ∀ n ≥ b, ProZero ρ (n + 2) from ProZero.exact (n := n + 2) (k n le) (k (n + 1) (by omega)) hc cl
  refine fun n le => proZero fun V _ j => ?_
  obtain rfl : j = AddCommGroup.toIntModule V := Subsingleton.elim _ _
  have key (A : Type) [AddCommGroup A] [i : Module ℤ A] (τ : Representation ℤ Γ A)
      (h : ∀ (F : Subgroup Γ) [Fintype F], ∃ φ : A →+ A, ∀ x, ∑ g : F, τ g (φ (τ g.1⁻¹ x)) = x) : IsZero (groupHomology (.of τ) (n + 1)) := by
    obtain rfl : i = AddCommGroup.toIntModule A := Subsingleton.elim _ _
    refine dim A τ (fun F _ i hi => ?_) _ (by omega)
    have := Fintype.ofFinite F
    obtain ⟨i, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hi.ne'
    obtain ⟨φ, hφ⟩ := h F
    exact isZero_of_higman (n := i) (τ.comp F.subtype) φ.toIntLinearMap hφ
  refine key (Z →ₗ[ℤ] V) (ρ.linHom 1) fun F _ => ?_
  obtain ⟨φ, hφ⟩ := h F
  exact ⟨.mk' (· ∘ₗ φ.toIntLinearMap) fun _ _ => rfl, fun f => LinearMap.ext fun x => by simpa using congrArg f (hφ x)⟩

end ArtinAllFields.SphereSpectrum.SmithTheory.Far
