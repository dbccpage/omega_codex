import Gln.ArtinConjecture.AllFields.SphereSpectrum.EisensteinKronecker.JoinDefs
import Gln.ArtinConjecture.AllFields.SphereSpectrum.PerfectRings.AbsoluteClass
import Gln.ArtinConjecture.AllFields.SphereSpectrum.PerfectRings.Lemmas
noncomputable section
namespace ArtinAllFields.SphereSpectrum.EisensteinKronecker₂
open PerfectRings
open ArtinSoluble.Z.K (Af Pl cob prism)
variable {p g : ℕ} [Fact p.Prime] {E k J : Type} [Field E] [NumberField E] [Field k] [CharP k p] [TopologicalSpace k] [DiscreteTopology k]
  [Fintype J] [DecidableEq J] [Nonempty J] {P : Set (Pl E)} {χ : Eˣ →* k} {D : Kernel p E (half P) (half Pᶜ) k} {o : Fin g ≃ J} {κ : Kron p 1 P χ}

namespace JoinClass
open Ch Ch.Shuffle
open ArtinSoluble.Z.K (cob_cons cob_map)

theorem eilenbergZilber_cons_singleton {I V M : Type} [AddCommGroup M] (c : List (I × V) → M) (x r y) : ez c (x :: r) [y] = c ((x :: r).map (·, y)) := by
  induction r generalizing c x <;> rw [Shuffle.eilenbergZilber_cons_cons₂] <;> simp [*]

theorem eilenbergZilber_swap_edge_eq_prism {I V M : Type} [AddCommGroup M] (c : List (V × I) → M) (a b s) : ez (fun q => c (q.map Prod.swap)) [a, b] s = prism (·, a) (·, b) c s := by
  induction s generalizing c with
  | nil => simp [prism]
  | cons y s ih => rw [Shuffle.eilenbergZilber_cons_cons₂, prism, ← ih, ez_eq_neg_one_pow_smul_swap _ [b], eilenbergZilber_cons_singleton]; simp [Function.comp_def, sub_eq_add_neg]

open Classical in
def lb (v : J → E) : JoinLabel E J := some (if h : v = 0 then none else some ⟨v, h⟩)

omit [Fintype J] [DecidableEq J] [Nonempty J] [NumberField E] in
theorem vecs_eq {G : Type} (q : List (JoinLabel E J × G)) : vecs (q.map Prod.swap) = Subtype.val '' {v | some (some v) ∈ q.map Prod.fst} := by simp [vecs]

theorem lb_eq {v : J → E} {w : Vec E J} : lb v = some (some w) ↔ v = w.1 := by
  by_cases z : v = 0 <;> simp [lb, z, w.2.symm, Subtype.ext_iff]

theorem isTop {ω Z} (h : IsJoin D ω o Z) : PerfectRings.IsTop D (Z (topList o none)) := by
  have mono {S T : Set (J → E)} (l : S ⊆ T) : (D.arr J).R S ≤ (D.arr J).R T := biSup_mono l
  obtain ⟨ρ, r, e⟩ := h.res
  refine ⟨h.add _, fun φ s => mono ?_ (h.memR _ φ s (by simp [topList])), ⟨ρ, r,
    (e 0 .zero 0).symm.trans (h.loc _ _ .zero (by simp [topList]) _ fun _ => rfl), fun φ s => ?_⟩, fun η c φ s m => (h.twist η c φ s m).symm⟩
  · rintro _ ⟨v, ⟨x, m, e⟩, rfl⟩
    obtain rfl | ⟨i, rfl⟩ := (List.mem_cons.1 m).imp_right List.mem_ofFn.1 <;> cases e; exact ⟨_, rfl⟩
  have c := sub_eq_zero.1 (h.closed ((1, none) :: topList o (some none)) φ s)
  rw [← funext (e φ s), show Z (topList o (some none)) φ = _ from c, topList, topList, cob_cons, sub_sub_cancel]
  rcases g with _ | g; exact zero_mem _
  rw [ArtinSoluble.Z.K.cob_ofFn]
  refine sum_mem fun i _ => zsmul_mem (Submodule.mem_iSup_of_mem (o i) (sup_le_sup_left (mono ?_) (D.arr J).O (h.mem _ φ s))) _
  rintro _ ⟨v, ⟨x, m, e⟩, rfl⟩
  simp only [List.mem_cons, List.mem_ofFn] at m
  obtain rfl | rfl | ⟨j, rfl⟩ := m <;> cases e; exact ⟨_, by simp, rfl⟩

theorem isPrim {Z} (h : IsJoin D (χ.comp Matrix.GeneralLinearGroup.det⁻¹) o Z) :
    IsPrim χ D o fun t s φ => ez (fun q => Z (q.map Prod.swap) φ 0) (some none :: none :: t.map lb) s := by
  have key {φ} (c : IsSch φ) (z : ∀ l, φ (0, l) = 0) (t s) : cob₂ (fun t s => ez (fun q => Z (q.map Prod.swap) φ 0) (some none :: none :: t.map lb) s) t s =
      -ez (fun q => Z (q.map Prod.swap) φ 0) (none :: t.map lb) s := by
    have a := ez_cob_eq_cob_sub_sign_smul_cob (fun q => Z (q.map Prod.swap) φ 0) (some none :: none :: t.map lb) s
    have b (q) : cob (fun q => Z (q.map Prod.swap) φ 0) q = 0 := by simpa only [ArtinSoluble.Z.K.cob_apply, cob_map, Pi.zero_apply] using congrFun (h.closed (q.map Prod.swap) φ c) 0
    have d : ez (fun q => Z (q.map Prod.swap) φ 0) (some none :: t.map lb) s = 0 := (Shuffle.eilenbergZilber_congr₂ fun q _ _ m _ => h.loc _ φ c
      (List.forall_mem_map.2 fun x k e => by simpa [lb] using (m none).1 (List.mem_map.2 ⟨x, k, e⟩)) 0 z).trans Shuffle.eilenbergZilber_zero
    simp only [b, cob_cons, d, Shuffle.eilenbergZilber_zero, e1_cons, e0_cons, zero_smul, cob_map, List.length_cons, List.length_map] at a
    rw [cob₂]; linear_combination (norm := module) -a
  refine ⟨fun _ _ _ => eilenbergZilber_nil_right₃, fun t s φ ψ a b => by simp only [h.add _ φ ψ a b, Pi.add_apply, Shuffle.eilenbergZilber_add₂],
    fun t s φ c => Shuffle.ez_mem_of_forall_mem fun q _ _ m _ => lam_mono ?_ (D.apply_mem_Lam_of_mem_Oh (h.mem _ φ c) 0), fun γ t s φ c => ?_, fun t s φ c z n _ _ mi => ?_,
    _, -1, isTop h, by simp, fun φ c z => ?_⟩
  · simp only [vecs_eq, m]; simp [lb_eq]
  · have e := (h.eqv γ · φ c)
    generalize hf : (Option.map (Option.map _) : JoinLabel E J → JoinLabel E J) = f at e
    have l (v) : lb (γ.val.mulVec v) = f (lb v) := by
      have := (Matrix.mulVec_injective_of_isUnit γ.isUnit).eq_iff' (a := v) (Matrix.mulVec_zero _)
      by_cases z : v = 0 <;> simp [← hf, lb, z, this]
    rw [show some none :: none :: (t.map γ.val.mulVec).map lb = (some none :: none :: t.map lb).map f by simp [l, ← hf], ez_list_map_map, Shuffle.map_eilenbergZilber₂, ← Shuffle.ez_fun_smul]
    refine Shuffle.eilenbergZilber_congr₂ fun q _ _ _ _ => ?_
    rw [List.map_map, ← Prod.map_comp_swap, ← List.map_map, e, Pi.smul_apply, smul_smul]
    simp [glAmbientAction, -map_inv, ← map_mul]
  · rw [key c z, neg_eq_zero]
    refine (Shuffle.eilenbergZilber_congr₂ fun q _ _ m _ => congrFun (h.supp _ φ c (List.forall_mem_map.2 fun x k e => ?_) fun y n => ?_) 0).trans Shuffle.eilenbergZilber_zero
    · simpa [lb, n] using (m (some none)).1 (List.mem_map.2 ⟨x, k, e⟩)
    have le : vecs (q.map Prod.swap) ⊆ {v | v ∈ t} := by simp only [vecs_eq, m]; simp [lb_eq]
    exact (mi y n).imp fun η a => ⟨a.1, fun v m => a.2.1 v (le m), a.2.2⟩
  · rw [key c z, eilenbergZilber_cons_singleton]; simp [topList, Function.comp_def, lb]

end JoinClass

theorem IsJoin.eq_abs {Z μ c} (h : IsJoin D (χ.comp Matrix.GeneralLinearGroup.det⁻¹) o Z) (hD : D.IsOf κ)
    (one : Kron.HasSymbol P μ fun s => κ.c Unit (s.map (·, 0))) (hc : (Kron.lin J P χ).IsCocycle g c) (sy : Kron.HasSymbol P μ c)
    (M : PseudoMeasure (J → half Pᶜ) k →ₗ[k] k) (hM : ∀ m, M (ps m) = Meas.mass m) : ∃ (u : k) (b : _), u ≠ 0 ∧ (absSite J P χ).IsCochain b ∧
      ∀ (s : List (GL J E)) U, s.length = g → Kron.IsTest (absSite J P χ).dom U →
        prism (·, some none) (·, none) (fun t => M (Z t (ind U) 0)) s = u * prism (·, ⊥) (·, ⊤) (c · U) s + cob (b · U) s := by
  obtain ⟨u, b, n, x, -, e⟩ := (JoinClass.isPrim h).eq_abs hD one hc sy
  refine ⟨u, b, n, x, fun s U l t => ?_⟩
  have m := (JoinClass.isPrim h).mem [] s (ind U) (PerfectRings.PerfectRingPrimitives.isSchwartz_ind_of_isTest ((t.mono PerfectRings.PerfectRingPrimitives.dom_subset_generalPositionLocus).mono PerfectRings.PerfectRingPrimitives.Om_subset_punct))
  rw [show {v : J → E | v ∈ []} = ∅ by simp, lam_empty, mem_reg] at m
  obtain ⟨m, a⟩ := m
  rw [← e s U l t m a, ← hM, a, ← JoinClass.eilenbergZilber_swap_edge_eq_prism, Ch.Shuffle.map_eilenbergZilber₂]; rfl

end ArtinAllFields.SphereSpectrum.EisensteinKronecker₂
