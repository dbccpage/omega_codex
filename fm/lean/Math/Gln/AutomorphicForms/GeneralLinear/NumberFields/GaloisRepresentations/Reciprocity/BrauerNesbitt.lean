import Gln.AutomorphicForms.GeneralLinear.NumberFields.GaloisRepresentations.Reciprocity.Defs

open Matrix Module
noncomputable section
namespace GeneralLinearForms.Reciprocity
namespace BrauerNesbitt₃

section
variable (k : Type) {A : Type} [Field k] [Ring A] [Algebra k A]
def tr (M : Type) [AddCommGroup M] [Module k M] [Module A M] [IsScalarTower k A M] (a : A) : k :=
  LinearMap.trace k M (Algebra.lsmul k k M a)
variable {k} {M N : Type} [AddCommGroup M] [Module k M] [Module A M] [IsScalarTower k A M]
  [AddCommGroup N] [Module k N] [Module A N] [IsScalarTower k A N] [FiniteDimensional k M] [FiniteDimensional k N]

theorem tr_equiv (e : M ≃ₗ[A] N) (a : A) : tr k M a = tr k N a := by
  rw [tr, ← LinearMap.trace_conj' _ (e.restrictScalars k), tr]
  congr 1; ext x; simp [LinearEquiv.conj_apply]
theorem tr_prod (a : A) : tr k (M × N) a = tr k M a + tr k N a := by
  rw [tr, tr, tr, ← LinearMap.trace_prodMap']; rfl
theorem tr_one : tr k M (1 : A) = finrank k M := by rw [tr, map_one, LinearMap.trace_one]
variable (k) in
theorem fin (V : Submodule A M) : FiniteDimensional k V := .of_injective (V.subtype.restrictScalars k) Subtype.val_injective

theorem dense [IsSemisimpleModule A M] (f : M →ₗ[k] M) (h : ∀ (g : M →ₗ[A] M) x, f (g x) = g (f x)) : ∃ a : A, ∀ x, f x = a • x := by
  obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := k) (M := M)
  obtain ⟨a, ha⟩ := jacobson_density (R := A) (M := M) ⟨⟨f, f.map_add⟩, h⟩ s
  exact ⟨a, fun x => LinearMap.congr_fun (LinearMap.ext_on hs (f := f) (g := Algebra.lsmul k k M a) ha) x⟩

theorem prod [IsSemisimpleModule A M] [IsSemisimpleModule A N] : IsSemisimpleModule A (M × N) :=
  have : IsSemisimpleModule A (⊤ : Submodule A (M × N)) := LinearMap.sup_range_inl_inr (R := A) (M := M) (M₂ := N) ▸ IsSemisimpleModule.sup (.range (.inl A M N)) (.range (.inr A M N))
  .congr Submodule.topEquiv.symm

theorem hom [CharZero k] [IsSemisimpleModule A M] [IsSemisimpleModule A N] (h : ∀ a : A, tr k M a = tr k N a)
    (h1 : ∀ f : M →ₗ[A] N, f = 0) (h2 : ∀ f : N →ₗ[A] M, f = 0) : finrank k M = 0 := by
  have := prod (A := A) (M := M) (N := N)
  obtain ⟨a, ha⟩ := dense (A := A) (LinearMap.inl k M N ∘ₗ LinearMap.fst k M N) fun g ⟨x, y⟩ => by
    have e1 := LinearMap.congr_fun (h1 (LinearMap.snd A M N ∘ₗ g ∘ₗ LinearMap.inl A M N)) x
    have e2 := LinearMap.congr_fun (h2 (LinearMap.fst A M N ∘ₗ g ∘ₗ LinearMap.inr A M N)) y
    have e3 : g (x, y) = g (x, 0) + g (0, y) := by simp [← map_add]
    simp at e1 e2
    ext <;> simp [e3, e1, e2]
  have e1 : Algebra.lsmul k k M a = 1 := LinearMap.ext fun x => by simpa using congrArg Prod.fst (ha (x, 0)).symm
  have e2 : Algebra.lsmul k k N a = 0 := LinearMap.ext fun y => by simpa using congrArg Prod.snd (ha (0, y)).symm
  simpa [tr, e1, e2] using h a
end

theorem modules {k A : Type} [Field k] [CharZero k] [Ring A] [Algebra k A] (n : ℕ) : ∀ (M N : Type) [AddCommGroup M] [Module k M] [Module A M] [IsScalarTower k A M]
    [AddCommGroup N] [Module k N] [Module A N] [IsScalarTower k A N] [FiniteDimensional k M] [FiniteDimensional k N] [IsSemisimpleModule A M] [IsSemisimpleModule A N],
    finrank k M = n → (∀ a : A, tr k M a = tr k N a) → Nonempty (M ≃ₗ[A] N) := by
  induction n using Nat.strong_induction_on with | _ n ih => ?_
  have step : ∀ (M N : Type) [AddCommGroup M] [Module k M] [Module A M] [IsScalarTower k A M]
      [AddCommGroup N] [Module k N] [Module A N] [IsScalarTower k A N] [FiniteDimensional k M] [FiniteDimensional k N] [IsSemisimpleModule A M] [IsSemisimpleModule A N],
      finrank k M = n → (∀ a : A, tr k M a = tr k N a) → ∀ f : M →ₗ[A] N, f ≠ 0 → Nonempty (M ≃ₗ[A] N) := by
    intro M N _ _ _ _ _ _ _ _ _ _ _ _ hn h f hf
    obtain ⟨C, hC⟩ := exists_isCompl (LinearMap.ker f)
    obtain ⟨D, hD⟩ := exists_isCompl (LinearMap.range f)
    have := fin k C; have := fin k D; have := fin k (LinearMap.ker f); have := fin k (LinearMap.range f)
    have e1 := Submodule.prodEquivOfIsCompl _ _ hC
    have e2 := Submodule.prodEquivOfIsCompl _ _ hD.symm
    have e3 : C ≃ₗ[A] LinearMap.range f := (Submodule.quotientEquivOfIsCompl _ _ hC).symm.trans f.quotKerEquivRange
    have lt : finrank k (LinearMap.ker f) < n := hn ▸ Submodule.finrank_lt (s := (LinearMap.ker f).restrictScalars k) (by simpa using hf)
    obtain ⟨e4⟩ := ih _ lt (LinearMap.ker f) D rfl fun a => by
      have := h a
      rwa [← tr_equiv e1, ← tr_equiv e2, tr_prod, tr_prod, tr_equiv e3, add_left_inj] at this
    exact ⟨e1.symm.trans ((e4.prodCongr e3).trans e2)⟩
  intro M N _ _ _ _ _ _ _ _ _ _ _ _ hn h
  have hd : finrank k M = finrank k N := by simpa [tr_one] using h 1
  by_cases h1 : ∀ f : M →ₗ[A] N, f = 0
  · by_cases h2 : ∀ f : N →ₗ[A] M, f = 0
    · have h0 := hom h h1 h2
      have : Subsingleton M := finrank_zero_iff.1 h0
      have : Subsingleton N := finrank_zero_iff.1 (hd ▸ h0)
      exact ⟨.ofSubsingleton _ _⟩
    · obtain ⟨f, hf⟩ := not_forall.1 h2
      exact (step N M (hd ▸ hn) (fun a => (h a).symm) f hf).map .symm
  · obtain ⟨f, hf⟩ := not_forall.1 h1
    exact step M N hn h f hf

variable {G k : Type} [Group G] [Field k] {d : ℕ} (r : G →* GL (Fin d) k)
def alg : MonoidAlgebra k G →ₐ[k] Matrix (Fin d) (Fin d) k := MonoidAlgebra.lift k _ G ((Units.coeHom _).comp r)
@[simp] theorem alg_single (g : G) (c : k) : alg r (.single g c) = c • (r g).val := by simp [alg]
def Mod (_ : G →* GL (Fin d) k) : Type := Fin d → k
instance : AddCommGroup (Mod r) := inferInstanceAs (AddCommGroup (Fin d → k))
instance : Module k (Mod r) := inferInstanceAs (Module k (Fin d → k))
instance : FiniteDimensional k (Mod r) := inferInstanceAs (FiniteDimensional k (Fin d → k))
instance : Module (MonoidAlgebra k G) (Mod r) := Module.compHom (Fin d → k) (Matrix.toLinAlgEquiv'.toAlgHom.comp (alg r)).toRingHom
theorem smul_def (a : MonoidAlgebra k G) (x : Mod r) : a • x = alg r a *ᵥ x := rfl
instance : IsScalarTower k (MonoidAlgebra k G) (Mod r) := ⟨fun c a x => by rw [smul_def, smul_def, map_smul]; exact smul_mulVec _ _ _⟩
theorem act (g : G) (x : Mod r) : MonoidAlgebra.single g (1 : k) • x = (r g).val *ᵥ x := by rw [smul_def, alg_single, one_smul]
theorem tr_mod (a : MonoidAlgebra k G) : tr k (Mod r) a = (alg r a).trace := trace_toLin'_eq _

theorem stable_alg {V} (h : Stable r V) (a : MonoidAlgebra k G) (x) (hx : x ∈ V) : alg r a *ᵥ x ∈ V := by
  induction a using MonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb => rw [map_add, add_mulVec]; exact V.add_mem ha hb
  | single g c => rw [alg_single, smul_mulVec]; exact V.smul_mem _ (h g x hx)
def sub {V} (h : Stable r V) : Submodule (MonoidAlgebra k G) (Mod r) :=
  { V.toAddSubmonoid with smul_mem' := fun a x hx => stable_alg r h a x hx }
theorem stable (W : Submodule (MonoidAlgebra k G) (Mod r)) : Stable r (W.restrictScalars k) := fun g x hx => by
  have := W.smul_mem (.single g 1) hx
  exact act r g x ▸ this
theorem semisimple_iff : Semisimple r ↔ IsSemisimpleModule (MonoidAlgebra k G) (Mod r) := by
  refine ⟨fun h => (isSemisimpleModule_iff _ _).2 ⟨fun W => ?_⟩, fun h V hV => ?_⟩
  · obtain ⟨V, hV, hc⟩ := h _ (stable r W)
    exact ⟨sub r hV, (Submodule.isCompl_restrictScalars_iff k).1 hc⟩
  · obtain ⟨W, hW⟩ := exists_isCompl (sub r hV)
    have := (Submodule.isCompl_restrictScalars_iff k).2 hW
    exact ⟨_, stable r W, this⟩

theorem surj [IsAlgClosed k] (h : Irreducible r) : Function.Surjective (alg r) := by
  have : Nonempty (Fin d) := ⟨⟨0, h.1⟩⟩
  have : Nontrivial (Mod r) := inferInstanceAs (Nontrivial (Fin d → k))
  have : IsSimpleModule (MonoidAlgebra k G) (Mod r) := (isSimpleModule_iff _ _).2 ⟨fun W =>
    (h.2 _ (stable r W)).imp (Submodule.restrictScalars_eq_bot_iff k _ _).1 (Submodule.restrictScalars_eq_top_iff k _ _).1⟩
  intro B
  obtain ⟨a, ha⟩ := dense (A := MonoidAlgebra k G) (show Mod r →ₗ[k] Mod r from toLin' B) fun g x => by
    obtain ⟨c, rfl⟩ := (IsSimpleModule.algebraMap_end_bijective_of_isAlgClosed k).2 g
    exact (toLin' B).map_smul c x
  exact ⟨a, toLin'.injective (LinearMap.ext fun x => (ha x).symm)⟩

theorem alg_trace {s : ℕ} {n : Fin s → ℕ} (u : ∀ i, G →* GL (Fin (n i)) k) (h : ∀ g, (r g).val.trace = ∑ i, (u i g).val.trace) (a : MonoidAlgebra k G) :
    (alg r a).trace = ∑ i, (alg (u i) a).trace := by
  induction a using MonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb => simp [ha, hb, Finset.sum_add_distrib]
  | single g c => simp [h, Finset.mul_sum]

theorem inj [IsAlgClosed k] (hr : Irreducible r) {s : ℕ} {n : Fin s → ℕ} (u : ∀ i, G →* GL (Fin (n i)) k) (h : ∀ g, (r g).val.trace = ∑ i, (u i g).val.trace) :
    ∃ t : Matrix (Fin d) (Fin d) k →ₗ[k] MonoidAlgebra k G, ∀ B, (∀ i, alg (u i) (t B) = 0) → B = 0 := by
  obtain ⟨t, ht⟩ := (alg r).toLinearMap.exists_rightInverse_of_surjective (LinearMap.range_eq_top.2 (surj r hr))
  refine ⟨t, fun B hB => Matrix.ext_iff_trace_mul_left.2 fun Y => ?_⟩
  obtain ⟨y, rfl⟩ := surj r hr Y
  have e : alg r (t B) = B := LinearMap.congr_fun ht B
  rw [← e, ← map_mul, alg_trace r u h]
  simp [hB]
end BrauerNesbitt₃
open BrauerNesbitt₃

theorem brauer_nesbitt₂ : BrauerNesbittTheorem₃ := by
  intro G k _ _ _ _ d r
  refine ⟨fun r' h h' ht => ?_, fun d' r' h ht => ?_, fun s n u h hn ht => ?_⟩
  · rw [semisimple_iff] at h h'
    obtain ⟨e⟩ := modules (k := k) (A := MonoidAlgebra k G) _ (Mod r) (Mod r') rfl fun a => by
      simpa [tr_mod] using alg_trace r (s := 1) (fun _ => r') (by simpa using ht) a
    let f : (Fin d → k) ≃ₗ[k] (Fin d → k) := e.restrictScalars k
    refine ⟨⟨LinearMap.toMatrix' f.toLinearMap, LinearMap.toMatrix' f.symm.toLinearMap, by simp [← LinearMap.toMatrix'_comp], by simp [← LinearMap.toMatrix'_comp]⟩, fun g => ?_⟩
    rw [eq_mul_inv_iff_mul_eq]
    refine Units.ext (toLin'.injective (LinearMap.ext fun x => ?_))
    have := e.map_smul (.single g 1) x
    rw [act, act r g x] at this
    simp only [Units.val_mul, toLin'_apply, ← mulVec_mulVec, LinearMap.toMatrix'_mulVec]
    exact this.symm
  · obtain rfl : d = d' := by simpa using ht 1
    obtain ⟨t, h0⟩ := inj r h (s := 1) (fun _ => r') (by simpa using ht)
    have hs := LinearMap.injective_iff_surjective.1 ((injective_iff_map_eq_zero ((alg r').toLinearMap ∘ₗ t)).2 fun B hB => h0 B fun _ => hB)
    refine ⟨h.1, fun V hV => or_iff_not_imp_left.2 fun hb => eq_top_iff.2 fun y _ => ?_⟩
    obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hb
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hx0
    obtain ⟨B, hB⟩ := hs (vecMulVec y (Pi.single i (x i)⁻¹))
    have := stable_alg r' hV (t B) x hx
    rw [show alg r' (t B) = _ from hB, vecMulVec_mulVec] at this
    simpa [inv_mul_cancel₀ hi] using this
  · have hd : d = ∑ i, n i := by have := ht 1; simp at this; exact_mod_cast this
    obtain ⟨t, h0⟩ := inj r h u ht
    have le := LinearMap.finrank_le_finrank_of_injective ((injective_iff_map_eq_zero (LinearMap.pi fun i => (alg (u i)).toLinearMap ∘ₗ t)).2
      fun B hB => h0 B fun i => congrFun hB i)
    simp only [finrank_pi_fintype, finrank_matrix, Fintype.card_fin, finrank_self, mul_one] at le
    have hp := h.1
    by_contra h1
    have h2 : Nontrivial (Fin s) := Fin.nontrivial_iff_two_le.2 (by
      rcases s with _ | s
      · simp at hd; omega
      · omega)
    refine le.not_gt ?_
    nth_rw 1 [hd]
    rw [Finset.sum_mul]
    refine Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ => mul_lt_mul_of_pos_left ?_ (hn i)
    obtain ⟨j, hj⟩ := exists_ne i
    exact hd ▸ Finset.single_lt_sum hj (Finset.mem_univ i) (Finset.mem_univ j) (hn j) fun _ _ _ => Nat.zero_le _

end GeneralLinearForms.Reciprocity
