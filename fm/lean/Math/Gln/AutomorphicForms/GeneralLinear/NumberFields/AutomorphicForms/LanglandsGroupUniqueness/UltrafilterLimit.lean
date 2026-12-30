import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.LanglandsGroupUniqueness.Lemmas

open Filter Topology Matrix Function
open GaussianFoundations.Lie (IsLie)
open ModelCorollaries.Statement (Rep)

namespace GeneralLinearForms.Unique
namespace LimitP
variable {G G' Γ : Cpt} {γ : G →ₜ* Γ} {γ' : G' →ₜ* Γ} {S : G → G' → Prop}

theorem equiv {A B : Type} [Group A] [TopologicalSpace A] [CompactSpace A] [Group B] [TopologicalSpace B] [T2Space B] (f : A →* B) (c : Continuous f) (b : Bijective f) :
    ∃ e : A ≃ₜ* B, ∀ x, e x = f x :=
  ⟨⟨MulEquiv.ofBijective f b, c, (Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f b) c).continuous_symm⟩, fun _ => rfl⟩

theorem graph (Φ : Subgroup (G × G')) (k : IsClosed (Φ : Set (G × G'))) (K : Subgroup G) (K' : Subgroup G') (l : Φ ≤ K.prod K') (s : ∀ x ∈ K, ∃ y, (x, y) ∈ Φ)
    (s' : ∀ y ∈ K', ∃ x, (x, y) ∈ Φ) (i : ∀ p ∈ Φ, p.1 = 1 ↔ p.2 = 1) : ∃ φ : K ≃ₜ* K', ∀ p, p ∈ Φ ↔ ∃ x : K, p = (x.1, (φ x).1) := by
  have : CompactSpace Φ := isCompact_iff_compactSpace.1 k.isCompact
  obtain ⟨a, ha⟩ := equiv (((MonoidHom.fst G G').comp Φ.subtype).codRestrict K fun p => (l p.2).1) ((continuous_fst.comp continuous_subtype_val).subtype_mk _)
    ⟨(injective_iff_map_eq_one _).2 fun p e => Subtype.ext (Prod.ext (congrArg Subtype.val e) ((i p p.2).1 (congrArg Subtype.val e))), fun x => (s x x.2).elim fun y m => ⟨⟨_, m⟩, rfl⟩⟩
  obtain ⟨b, hb⟩ := equiv (((MonoidHom.snd G G').comp Φ.subtype).codRestrict K' fun p => (l p.2).2) ((continuous_snd.comp continuous_subtype_val).subtype_mk _)
    ⟨(injective_iff_map_eq_one _).2 fun p e => Subtype.ext (Prod.ext ((i p p.2).2 (congrArg Subtype.val e)) (congrArg Subtype.val e)), fun x => (s' x x.2).elim fun y m => ⟨⟨_, m⟩, rfl⟩⟩
  have e (p : Φ) : ((a p).1, ((a.symm.trans b) (a p)).1) = p.1 := by
    rw [ContinuousMulEquiv.trans_apply, a.symm_apply_apply, ha, hb]; rfl
  refine ⟨a.symm.trans b, fun p => ⟨fun m => ⟨a ⟨p, m⟩, (e ⟨p, m⟩).symm⟩, ?_⟩⟩
  rintro ⟨x, rfl⟩
  obtain ⟨y, rfl⟩ := a.surjective x
  exact e y ▸ y.2

def lim (C : ℕ → Subgroup (G × G')) : Subgroup (G × G') where
  carrier := {p | ∃ c : ℕ → G × G', (∀ n, c n ∈ C n) ∧ Tendsto c (hyperfilter ℕ) (𝓝 p)}
  one_mem' := ⟨fun _ => 1, fun n => (C n).one_mem, tendsto_const_nhds⟩
  mul_mem' := fun ⟨_, a, s⟩ ⟨_, b, t⟩ => ⟨_, fun n => (C n).mul_mem (a n) (b n), s.mul t⟩
  inv_mem' := fun ⟨_, a, s⟩ => ⟨_, fun n => (C n).inv_mem (a n), s.inv⟩

theorem conv (c : ℕ → G) : ∃ x, Tendsto c (hyperfilter ℕ) (𝓝 x) :=
  (isCompact_univ.ultrafilter_le_nhds ((hyperfilter ℕ).map c) (by simp)).imp fun _ h => h.2

theorem fst {C : ℕ → Subgroup (G × G')} {x} (h : ∀ n, ∃ y, (x, y) ∈ C n) : ∃ y, (x, y) ∈ (lim C).topologicalClosure := by
  choose c h using h
  exact (conv c).imp fun y t => subset_closure ⟨_, h, tendsto_const_nhds.prodMk_nhds t⟩
theorem snd {C : ℕ → Subgroup (G × G')} {y} (h : ∀ n, ∃ x, (x, y) ∈ C n) : ∃ x, (x, y) ∈ (lim C).topologicalClosure := by
  choose c h using h
  exact (conv c).imp fun y t => subset_closure ⟨_, h, t.prodMk_nhds tendsto_const_nhds⟩

theorem stage (h36 : St_lie) (h37 : St_quot) [TotallyDisconnectedSpace Γ] (h : Strong γ γ' S) (O) (o : O ∈ 𝓝 (1 : G × G')) : ∃ Φ : Subgroup (G × G'), Φ ≤ (componentMapKernel γ).prod (componentMapKernel γ') ∧
    (∀ x ∈ componentMapKernel γ, ∃ y, (x, y) ∈ Φ) ∧ (∀ y ∈ componentMapKernel γ', ∃ x, (x, y) ∈ Φ) ∧ ∀ g, ∃ C, Φ ≤ C ∧ (∀ p ∈ C, ∃ s : G × G', S s.1 s.2 ∧ s⁻¹ * p ∈ O) ∧ ∃ g', (g, g') ∈ C := by
  obtain ⟨H, H', Δ, q, q', δ, δ', a, a', f, s, s', l, k, k', t⟩ := h37 G G' Γ γ γ' S h O o
  obtain ⟨Φ, ⟨-, φ, hφ⟩, al⟩ := h36 H H' Δ δ δ' _ t a a' f
  refine ⟨Φ.comap (q.toMonoidHom.prodMap q'.toMonoidHom) ⊓ (componentMapKernel γ).prod (componentMapKernel γ'), inf_le_right, fun x m => ?_, fun y m => ?_, fun g => ?_⟩
  · have : q x ∈ componentMapKernel δ := k.subset ⟨x, m, rfl⟩
    obtain ⟨y, n, e⟩ := k'.superset (φ ⟨_, this⟩).2
    exact ⟨y, (hφ _).2 ⟨⟨_, this⟩, Prod.ext rfl e⟩, m, n⟩
  · have : q' y ∈ componentMapKernel δ' := k'.subset ⟨y, m, rfl⟩
    obtain ⟨x, n, e⟩ := k.superset (φ.symm ⟨_, this⟩).2
    exact ⟨x, (hφ _).2 ⟨φ.symm ⟨_, this⟩, Prod.ext e (by rw [φ.apply_symm_apply]; rfl)⟩, n, m⟩
  · obtain ⟨C, c, i, y, m⟩ := al (q g)
    obtain ⟨y, rfl⟩ := s' y
    refine ⟨C.comap (q.toMonoidHom.prodMap q'.toMonoidHom), inf_le_left.trans (Subgroup.comap_mono c), fun p n => ?_, y, m⟩
    obtain ⟨u, u', r, e, e'⟩ := i _ n
    refine ⟨(u, u'), r, l ⟨show q (u⁻¹ * p.1) = 1 from ?_, show q' (u'⁻¹ * p.2) = 1 from ?_⟩⟩
    · rw [map_mul, map_inv, e]; exact inv_mul_cancel _
    · rw [map_mul, map_inv, e']; exact inv_mul_cancel _
end LimitP

theorem s_limit (h33 : St_full) (h36 : St_lie) (h37 : St_quot) : St_limit := fun G G' Γ _ γ γ' S h => by
  obtain ⟨O, o⟩ := (𝓝 (1 : G × G')).exists_antitone_basis
  choose Φ l s s' C c i t using fun n => LimitP.stage h36 h37 h (O n) (o.mem n)
  have ins (g) : Inside (LimitP.lim fun n => C n g).topologicalClosure S := closure_minimal (t := {p : G × G' | S p.1 p.2}) (by
    rintro p ⟨x, m, u⟩
    choose y r n using fun n => i n g _ (m n)
    have := u.mul ((o.tendsto n).mono_left (Nat.hyperfilter_le_atTop)).inv
    exact h.2.2.1.closed.mem_of_tendsto (by simpa using this) (.of_forall r)) h.2.2.1.closed
  have le (g) : (LimitP.lim Φ).topologicalClosure ≤ (LimitP.lim fun n => C n g).topologicalClosure :=
    closure_mono fun p ⟨x, m, u⟩ => ⟨x, fun n => c n g (m n), u⟩
  have i1 : Inside (LimitP.lim Φ).topologicalClosure S := fun p m => ins 1 p (le 1 m)
  have k : IsClosed ((componentMapKernel γ).prod (componentMapKernel γ') : Set (G × G')) := (isClosed_continuousHomKer γ).prod (isClosed_continuousHomKer γ')
  exact ⟨_, ⟨i1, LimitP.graph _ (Subgroup.isClosed_topologicalClosure _) _ _
    (closure_minimal (fun p ⟨x, m, u⟩ => k.mem_of_tendsto u (.of_forall fun n => l n (m n))) k) (fun x m => LimitP.fst fun n => s n x m)
    (fun x m => LimitP.snd fun n => s' n x m) fun p m => (h33 G G' Γ γ γ' S h).1 _ _ (i1 p m)⟩, fun g => ⟨_, le g, ins g, LimitP.fst fun n => t n g⟩⟩

end GeneralLinearForms.Unique
