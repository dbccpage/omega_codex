import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Value.Rigid
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Complexes.EigenvectorBaseChange
noncomputable section
namespace ArtinAllFields.EF.MC.GeneralisedEigenspace₂
open CategoryTheory Polynomial Sh
variable {K ι : Type} [Field K] {Y : ArtinAllFields.OperatorCalculus.Cx K} {j : ℤ}

theorem pseudo_inv {U V : Type} [AddCommGroup U] [AddCommGroup V] [Module K U] [Module K V] (d : U →ₗ[K] V) : ∃ s : V →ₗ[K] U, ∀ x, d (s (d x)) = d x := by
  obtain ⟨r, h⟩ := d.rangeRestrict.exists_rightInverse_of_surjective d.range_rangeRestrict
  obtain ⟨s, rfl⟩ := r.exists_extend
  exact ⟨s, fun x => congr($h (d.rangeRestrict x) |>.1)⟩

theorem val_sub {A B : Type} [Ring A] [Ring B] [Algebra K A] [Algebra K B] (f : A →ₐ[K] B) (C : Subalgebra K A) (x : A) (t : K) (m) :
    (f.comp C.val).toRingHom ⟨x - t • 1, m⟩ = f x - t • 1 := by simp

theorem null_of (f : Y.X j ⟶ Y.X j) (h : ∀ z, (Y.d j (j + 1)).hom z = 0 → ∃ y, (Y.d (j - 1) j).hom y = f.hom z) :
    ∃ a b, f = a ≫ Y.d (j - 1) j + Y.d j (j + 1) ≫ b := by
  obtain ⟨s, hs⟩ := pseudo_inv (Y.d j (j + 1)).hom
  obtain ⟨r, hr⟩ := pseudo_inv (Y.d (j - 1) j).hom
  refine ⟨ModuleCat.ofHom (r ∘ₗ f.hom ∘ₗ (1 - s ∘ₗ (Y.d j (j + 1)).hom)), ModuleCat.ofHom (f.hom ∘ₗ s), ModuleCat.hom_ext (LinearMap.ext fun x => ?_)⟩
  obtain ⟨y, e⟩ := h (x - s ((Y.d j (j + 1)).hom x)) (by rw [map_sub, hs, sub_self])
  have := hr y
  rw [e] at this
  exact eq_add_of_sub_eq (this.trans (map_sub _ _ _)).symm

theorem of_vec (c : RankInduction₂.Vec Y j) : ∃ (v : Y.homology j) (l : Y.homology j →ₗ[K] K), l v = 1 ∧ ∀ T, c.val T = l (hm j T v) := by
  obtain ⟨i, π, s, -, k⟩ := exists_class Y j
  have (z) (h : (Y.d j (j + 1)).hom z = 0) : c.ℓ (i (π z)) = c.ℓ z := by
    obtain ⟨y, e⟩ := (k (i (π z) - z) (by simp [s, h])).1 (by simp [s])
    rw [← sub_eq_zero, ← map_sub, ← e]; exact congr($(c.cocyc) y)
  exact ⟨π c.v, c.ℓ ∘ₗ i, (this _ c.cyc).trans c.one, fun T => by rw [← (k _ c.cyc).2]; exact (this _ (RankInduction₂.InductionComplexes.cyc c T)).symm⟩

theorem to_vec {v} {l : Y.homology j →ₗ[K] K} (one : l v = 1) {e : Y ⟶ Y} (he : ∀ x, hm j e x = l x • v) (up : ∀ i > j, ∀ x, hm i e x = 0) :
    ∃ c : RankInduction₂.Vec Y j, c.IsProj e ∧ ∀ T, c.val T = l (hm j T v) := by
  have cy {j z} (h : (Y.d j (j + 1)).hom z = 0) : (Y.d j (j + 1)).hom ((e.f j).hom z) = 0 := by
    rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp, e.comm, ModuleCat.hom_comp, LinearMap.comp_apply, h, map_zero]
  obtain ⟨i, π, s, b, k⟩ := exists_class Y j
  refine ⟨⟨i v, l ∘ₗ π, (s v).1, by ext; simp [b], by simpa [s]⟩, ⟨fun n l => ?_, ?_⟩, fun T => congrArg l (by rw [(k _ (s v).1).2, (s v).2])⟩
  · obtain ⟨-, π, -, -, k⟩ := exists_class Y n
    obtain ⟨a, b, h⟩ := null_of (e.f n) fun z h => (k _ (cy h)).1 (by rw [(k _ h).2, up n l])
    exact ⟨1, isUnit_one, a, b, 0, 0, by simp [h]⟩
  · obtain ⟨a, b, h⟩ := null_of (e.f j - ModuleCat.ofHom ((l ∘ₗ π).smulRight (i v))) fun z h => (k _ (by simp [cy h, s])).1 (by simp [(k _ h).2, he, s])
    exact ⟨a, b, by rw [add_assoc, ← h]; exact (add_sub_cancel _ _).symm⟩

set_option maxHeartbeats 600000 in
theorem exists_proj [∀ j, FiniteDimensional K (Y.homology j)] (bd : ∃ b, ∀ i > b, Subsingleton (Y.X i)) {T : ι → End Y} (c : ∀ a b, Commute (T a) (T b)) (t) (j) :
    ∃ e ∈ Algebra.adjoin K (Set.range T), (∀ h ∈ genEig Y T t j, hm j e h = h) ∧ ∀ i ≥ j, ∀ h, hm i e h ∈ genEig Y T t i := by
  suffices ∀ s : Finset ℤ, ∃ e ∈ Algebra.adjoin K (Set.range T), (∀ h ∈ genEig Y T t j, hm j e h = h) ∧ ∀ i ∈ s, ∀ h, hm i e h ∈ genEig Y T t i by
    obtain ⟨b, bd⟩ := bd
    refine (this (.Icc j b)).imp fun e k => ⟨k.1, k.2.1, fun i l h => (le_or_gt i b).elim (fun m => k.2.2 i (by simp [l, m]) h) fun m => ?_⟩
    obtain ⟨r, π, s, -⟩ := exists_class Y i
    rw [← (s h).2, (bd i m).elim (r h) 0]; simp
  intro s
  induction s using Finset.cons_induction with
  | empty => exact ⟨1, one_mem _, fun _ _ => by rw [map_one]; rfl, by simp⟩
  | cons i s _ ih =>
    obtain ⟨e, m, a, b⟩ := ih
    let C := Algebra.adjoin K (Set.range T)
    let n (a) : C := ⟨T a - t a • 1, sub_mem (Algebra.subset_adjoin ⟨a, rfl⟩) (C.smul_mem C.one_mem _)⟩
    have hn (i : ℤ) (a : ι) : ((hm i).comp C.val).toRingHom (n a) = hm i (T a) - t a • 1 := val_sub (hm i) C (T a) (t a) _
    obtain ⟨w, k, l⟩ := HomotopyMultiplicities.exists_ker_le _ (hn i) (fun a b => (c a b).map _) (Module.finrank K (Y.homology j))
    have k := HomotopyMultiplicities.eig_le_ker _ (hn j) le_rfl k
    have l := gen_le (w := hm i w.1) (fun a => (Algebra.commute_of_mem_adjoin_of_forall_mem_commute w.2 (Set.forall_mem_range.2 (c a))).map _) l
    refine ⟨e * ((cof (hm i w.1)).eval 0)⁻¹ • aeval w.1 (cof (hm i w.1)), mul_mem m (C.smul_mem (Algebra.adjoin_singleton_le w.2 (aeval_mem_adjoin_singleton K _)) _), ?_⟩
    simp only [map_mul, map_smul (hm _), ← aeval_algHom_apply, Module.End.mul_apply, LinearMap.smul_apply, Finset.forall_mem_cons]
    refine ⟨fun h m => by rw [aeval_ker (w := hm j w.1) (k m), inv_smul_smul₀ (cof_ne _), a h m], fun h => ?_, fun i m _ => b i m _⟩
    exact HomotopyMultiplicities.map_mem (hm i e) (fun a => LinearMap.congr_fun
      ((Algebra.commute_of_mem_adjoin_of_forall_mem_commute m (Set.forall_mem_range.2 (c a))).map (hm i)).symm.eq) _ (Submodule.smul_mem _ _ (l (cof_mem h)))

theorem val_eq [∀ j, FiniteDimensional K (Y.homology j)] (bd : ∃ b, ∀ i > b, Subsingleton (Y.X i)) {M : Type*} [Ring M] (ρ : M →+* End Y) {T : ι → M}
    (cm : ∀ a b, Commute (T a) (T b)) {t : ι → K} (ne : genEig Y (fun a => ρ (T a)) t j ≠ ⊥) (c : RankInduction₂.Vec Y j) (h : ∀ a x, c.val (ρ (x * T a)) = t a * c.val (ρ x))
    {x θ} (s : ActsBy (genEig Y (fun a => ρ (T a)) t j) (ρ x) θ) (sc : ∀ a, ActsBy (genEig Y (fun a => ρ (T a)) t j) (ρ (T a)) (t a)) : c.val (ρ x) = θ := by
  obtain ⟨v, l, one, val⟩ := of_vec c
  obtain ⟨e, m, fix, im⟩ := exists_proj bd (fun a b => (cm a b).map ρ) t j
  obtain ⟨u, mu, ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot ne
  have val (x) := val (ρ x)
  simp only [val] at h ⊢
  have key (x) : l (hm j (ρ x) (hm j e v)) • u = l (hm j (ρ x) v) • hm j e u := by
    rw [← Subalgebra.mem_toSubmodule, Algebra.adjoin_eq_span, Set.range_comp' ρ, ← MonoidHom.map_mclosure] at m
    clear fix im
    induction m using Submodule.span_induction with
    | mem _ m =>
      obtain ⟨w, m, rfl⟩ := m
      induction m using Submonoid.closure_induction_right with
      | one => simp only [map_one, Module.End.one_apply]
      | mul_right w _ _ m ih =>
        obtain ⟨a, rfl⟩ := m
        have := h a (x * w)
        simp only [map_mul, Module.End.mul_apply] at this ⊢
        rw [this, mul_smul, ih, show hm j (ρ (T a)) u = _ from sc a u mu, map_smul, smul_comm]
    | zero => simp
    | add _ _ _ _ a b => simp [add_smul, a, b]
    | smul r _ _ a => simp [mul_smul, a, smul_comm r]
  simp only [fix u mu, (smul_left_injective K ne).eq_iff] at key
  have := key 1
  simp only [map_one, Module.End.one_apply, one] at this
  rw [← key, show hm j (ρ x) _ = _ from s _ (im j le_rfl v), map_smul, this]; exact mul_one θ

theorem actsBy_line [FiniteDimensional K (Y.homology j)] {T : ι → End Y} (c : ∀ a b, Commute (T a) (T b)) {t} (h : Module.finrank K (genEig Y T t j) = 1) (a) :
    ActsBy (genEig Y T t j) (T a) (t a) := fun v m => by
  obtain rfl | ne := eq_or_ne v 0; · simp
  obtain ⟨s, e⟩ := (finrank_eq_one_iff_of_nonzero' (⟨v, m⟩ : genEig Y T t j) (by simpa)).1 h
    ⟨_, HomotopyMultiplicities.map_mem (hm j (T a)) (fun b => LinearMap.congr_fun ((c a b).map (hm j)).eq) v m⟩
  have e : hm j (T a) v = s • v := (congrArg Subtype.val e).symm
  obtain rfl : s = t a := by_contra fun k => ne (((hm j (T a)).disjoint_genEigenspace k 1 ⊤).le_bot ⟨Module.End.mem_eigenspace_iff.2 e, (Submodule.mem_iInf _).1 m a⟩)
  exact e

section
variable {U R A : Type} [CommRing U] [CommRing R] [IsDomain R] [CommRing A] (g : U →+* K) (s : U →+* R)

def graph : Subring (K × R) where
  carrier := {x | ∃ a c, s c ≠ 0 ∧ g c * x.1 = g a ∧ s c * x.2 = s a}
  zero_mem' := ⟨0, 1, by simp⟩
  one_mem' := ⟨1, 1, by simp⟩
  neg_mem' := fun ⟨a, c, h⟩ => ⟨-a, c, by simpa using h⟩
  add_mem' := fun ⟨a, c, h, i, j⟩ ⟨b, d, k, l, m⟩ => ⟨a * d + b * c, c * d, by simp [h, k], by simp [← i, ← l]; ring, by simp [← j, ← m]; ring⟩
  mul_mem' := fun ⟨a, c, h, i, j⟩ ⟨b, d, k, l, m⟩ => ⟨a * b, c * d, by simp [h, k], by simp [← i, ← l]; ring, by simp [← j, ← m]; ring⟩

theorem mem_graph (a) : (g a, s a) ∈ graph g s := ⟨a, 1, by simp⟩

variable {g s} (le : RingHom.ker g ≤ RingHom.ker s)
include le

theorem graph_eq {x y} (h : x ∈ graph g s) (k : y ∈ graph g s) (e : x.1 = y.1) : x.2 = y.2 := by
  obtain ⟨a, c, ne, i, j⟩ := sub_mem h k
  exact sub_eq_zero.1 ((mul_eq_zero.1 (j.trans (le (by simp [← i, e])))).resolve_left ne)

theorem graph_fg [IsNoetherianRing A] [Algebra A K] [Algebra A R] (al : ∀ a, algebraMap A _ a ∈ graph g s) {N : Submodule A K} (fg : N.FG) (I : Ideal A) :
    ∃ (M : Submodule A R) (l : ℕ), M.FG ∧ ∀ x ∈ graph g s, x.1 ∈ N → x.2 ∈ M ∧ ∀ e, x.1 ∈ I ^ (e + l) • N → x.2 ∈ I ^ e • M := by
  let G : Submodule A (K × R) := Subalgebra.toSubmodule ⟨(graph g s).toSubsemiring, al⟩ ⊓ N.comap (.fst A K R)
  have sub : G.map (.fst A K R) ≤ N := Submodule.map_le_iff_le_comap.2 inf_le_right
  have := Module.Finite.iff_fg.2 fg
  obtain ⟨l, h⟩ := I.exists_pow_inf_eq_pow_smul ((G.map (.fst A K R)).comap N.subtype)
  refine ⟨G.map (.snd A K R), l, .map _ (Module.Finite.iff_fg.1 (.of_injective ((LinearMap.fst A K R).restrict (p := G) (q := N) fun _ m => m.2) fun x y e =>
    Subtype.ext (Prod.ext (congrArg Subtype.val e) (graph_eq le x.2.1 y.2.1 (congrArg Subtype.val e))))), fun x m n => ⟨⟨x, ⟨m, n⟩, rfl⟩, fun e k => ?_⟩⟩
  have := (h (e + l) (by omega)).le (show (⟨_, n⟩ : N) ∈ _ from ⟨(Submodule.mem_smul_top_iff ..).2 k, x, ⟨m, n⟩, rfl⟩)
  have := Submodule.smul_comap_le_comap_smul _ _ _ (Submodule.smul_mono le_rfl inf_le_right this)
  rw [Nat.add_sub_cancel, ← Submodule.map_smul''] at this
  obtain ⟨y, k, e⟩ := this
  rw [← Submodule.map_smul'']
  exact ⟨y, k, graph_eq le (Submodule.smul_le_right k).1 m e⟩
end

end ArtinAllFields.EF.MC.GeneralisedEigenspace₂
