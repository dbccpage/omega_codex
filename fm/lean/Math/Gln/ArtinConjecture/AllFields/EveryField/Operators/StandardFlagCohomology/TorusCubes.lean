import Gln.ArtinConjecture.AllFields.EveryField.Operators.StandardFlagCohomology.ClosedSupportChains
import Gln.ArtinConjecture.AllFields.EveryField.Operators.CubeLemmas
import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.Tori.Periods
import Gln.ArtinConjecture.AllFields.Complexes.KroneckerClass.Euler.KuhnTriangulation
noncomputable section
open scoped Classical
open Set
namespace ArtinAllFields.EF.Op.StandardFlagCohomology
open Kron (kuhn)
open ArtinSoluble.Z.K (cob prism)
variable {D D' L V V' M G A R : Type} [Fintype D] [Fintype D'] [Fintype L] [AddCommGroup M] [Group G] [MulAction G V] [AddCommGroup A] [CommRing R] {n m : ℕ}

theorem cube_zero (e : D ≃ Fin n) {c : List V → M} {v : Set D → V} : cube c v = 0 ↔ (kuhn c fun T => v {d | e d ∈ T}) = 0 := by
  obtain ⟨u, h⟩ := Tm.cube_fin e
  rw [h, smul_eq_zero_iff_eq]

theorem cube_step (x : D) (i : D' → D) (inj : Function.Injective i) (ra : ∀ d, (∃ d', i d' = d) ↔ d ≠ x) {c : List V → M} {v : Set D → V} (f g : V' → V)
    (w : Set D' → V') (h : ∀ T, v T = (if x ∈ T then g else f) (w (i ⁻¹' T))) : cube c v = 0 ↔ cube (prism f g c) w = 0 := by
  obtain ⟨e, a, b⟩ : ∃ e : D ≃ Option D', e x = none ∧ ∀ d, e (i d) = some d :=
    ⟨(Equiv.ofBijective (Option.elim · x i) ⟨Option.injective_iff.2 ⟨inj, fun h => (ra x).1 h rfl⟩, fun d =>
      (eq_or_ne d x).elim (⟨none, ·.symm⟩) fun h => ((ra d).2 h).elim fun d h => ⟨some d, h⟩⟩).symm,
      (Equiv.symm_apply_eq _).2 rfl, fun _ => (Equiv.symm_apply_eq _).2 rfl⟩
  rw [cube_zero (e.trans ((Fintype.equivFin D').optionCongr.trans (finSuccEquiv _).symm))]
  refine Eq.congr_left (Kron.kuhn_succ c f g _ (fun T => ?_) fun T => ?_) <;> simp [h, a, b]

theorem torus_zero (u : AddChar A G) (t : D → A) {l : List D} (nd : l.Nodup) (all : ∀ d, d ∈ l) (o : L ≃ Fin m) (z : Set L → V) {c : List V → M}
    (h : (cube c fun T : Set (D ⊕ L) => u (∑ d with .inl d ∈ T, t d) • z (Sum.inr ⁻¹' T)) = 0) :
    torus (fun T => z {d | o d ∈ T}) (l.map fun d => u (t d)) c = 0 := by
  have key {r} (t : Fin r → A) (c : List V → M) (h : (cube c fun T : Set (Fin r ⊕ L) => u (∑ d, if .inl d ∈ T then t d else 0) • z (Sum.inr ⁻¹' T)) = 0) :
      torus (fun T => z {d | o d ∈ T}) (.ofFn fun d => u (t d)) c = 0 := by
    induction r generalizing c with
    | zero => simpa [torus] using (cube_zero ((Equiv.emptySum _ _).trans o)).1 h
    | succ r ih =>
      rw [List.ofFn_succ]
      refine ih _ _ ((cube_step (.inl 0) (Sum.map Fin.succ id) ((Fin.succ_injective _).sumMap fun _ _ => id) (by simp) _ _ _ fun T => ?_).1 h)
      by_cases k : .inl 0 ∈ T <;> simp [Fin.sum_univ_succ, k, u.map_add_eq_mul, mul_smul, preimage_preimage]
  obtain ⟨_, k⟩ := Tm.cube_equiv ((nd.getEquivOfForallMemList l all).symm.sumCongr (.refl L))
  rw [k, smul_eq_zero_iff_eq] at h
  convert key (fun i => t (nd.getEquivOfForallMemList l all i)) c ?_
  · conv_lhs => rw [← l.ofFn_get, List.map_ofFn]
    rfl
  generalize nd.getEquivOfForallMemList l all = e at h
  simpa [Finset.sum_filter, ← e.sum_comp, preimage_preimage] using h

theorem cube_scale (t : D → A) (un : IsUnit (n : R)) (c : List (A × Set L) → R) (cl : ∀ s, cob c s = 0)
    (inv : ∀ a s, c (List.map (fun v => (a + v.1, v.2)) s) = c s) (rel : ∀ i P s, (∀ v ∈ s, i ∈ v.2 ↔ P) → c s = 0)
    (h : (cube c fun T : Set (D ⊕ L) => (∑ d with .inl d ∈ T, n • t d, Sum.inr ⁻¹' T)) = 0) :
    (cube c fun T : Set (D ⊕ L) => (∑ d with .inl d ∈ T, t d, Sum.inr ⁻¹' T)) = 0 := by
  induction hm : Fintype.card L generalizing L with
  | zero =>
    have := Fintype.card_eq_zero_iff.1 hm
    have e := Fintype.equivFin D
    obtain ⟨F, hF⟩ := Cx.Tori.exists_alt (0 : A) (L := (⊤ : AddSubgroup A)) (c := fun s => c (s.map (·, ∅)))
      ⟨funext fun s => (ArtinSoluble.Z.K.cob_map _ _ _).symm.trans (cl _), fun a _ => funext fun s => by
        rw [← inv a (s.map _), Kron.EulerLocalisation.T_apply, List.map_map, List.map_map]; rfl⟩ (Fintype.card D)
    have k (t : D → A) : (cube c fun T : Set (D ⊕ L) => (∑ d with .inl d ∈ T, t d, Sum.inr ⁻¹' T)) = 0 ↔ F (fun i => ⟨t (e.symm i), trivial⟩) = 0 := by
      rw [cube_zero ((Equiv.sumEmpty _ _).trans e), hF, ← Kron.EulerLocalisation.kuhn_eq, Kron.kuhn_map]
      exact Eq.congr_left (congrArg _ (funext fun T => Prod.ext (by dsimp only; rw [vadd_eq_add, add_zero]; exact Finset.sum_equiv e (fun _ => by simp only [Finset.mem_filter]; simp) (by simp)) (Subsingleton.elim _ _)))
    rw [k] at h ⊢
    replace h : F (fun i => n • ⟨t (e.symm i), trivial⟩) = 0 := h
    simpa [h, (un.pow _).mul_right_eq_zero] using (F.map_smul_univ (fun _ => (n : ℤ)) fun i => ⟨t (e.symm i), trivial⟩).symm
  | succ m ih =>
    obtain ⟨x⟩ : Nonempty L := Fintype.card_pos_iff.1 (by omega)
    let f (P : Prop) (v : A × Set {i // i ≠ x}) : A × Set L := (v.1, {i | if h : i = x then P else ⟨i, h⟩ ∈ v.2})
    have k (t : D → A) : (cube c fun T : Set (D ⊕ L) => (∑ d with .inl d ∈ T, t d, Sum.inr ⁻¹' T)) = 0 ↔
        (cube (prism (f False) (f True) c) fun T : Set (D ⊕ _) => (∑ d with .inl d ∈ T, t d, Sum.inr ⁻¹' T)) = 0 := by
      refine cube_step (.inr x) (Sum.map id Subtype.val) (Function.injective_id.sumMap Subtype.val_injective) (by simp) _ _ _ fun T => ?_
      split_ifs with k <;> refine Prod.ext rfl (Set.ext fun i => ?_) <;> by_cases e : i = x <;> simp [f, e, k]
    rw [k] at h ⊢
    have z (P s) : c (List.map (f P) s) = 0 := rel x P _ (List.forall_mem_map.2 (by simp [f]))
    refine ih _ (fun s => ?_) (fun a s => ?_) (fun i P s k => ArtinSoluble.Z.K.prism_mem (S := (⊥ : AddSubgroup R)) fun r m _ => rel i P r fun v h => ?_) h (by simp [hm])
    · rw [ArtinSoluble.Z.K.cob_prism, z, z, sub_self, zero_sub, neg_eq_zero]; exact ArtinSoluble.Z.K.prism_mem (S := (⊥ : AddSubgroup R)) fun r _ _ => cl r
    · rw [Kron.EulerLocalisation.prism_map c (e := f False) (e' := f True) (g := fun v => (a + v.1, v.2)) (fun _ => by rfl) fun _ => by rfl]; simp only [inv]
    · obtain ⟨w, m, rfl | rfl⟩ := m v h <;> simpa [f, i.2] using k w m

end ArtinAllFields.EF.Op.StandardFlagCohomology
