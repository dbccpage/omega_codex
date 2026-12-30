import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.LanglandsGroupUniqueness.ExtensionByZero

open Filter Topology Function
open GaussianFoundations.Lie (IsLie)
open ModelCorollaries.Statement (Rep)

noncomputable section
namespace GeneralLinearForms.Unique
open FullP
namespace CosetP
section
variable {G G' Γ : Type} [Group G] [TopologicalSpace G] [Group G'] [TopologicalSpace G'] [Group Γ] [TopologicalSpace Γ]
variable {γ : G →ₜ* Γ} {γ' : G' →ₜ* Γ} {S : G → G' → Prop} {Φ : Subgroup (G × G')} (h : Graph γ γ' S Φ) {p w : G × G'}
include h
theorem mem1 (m : p ∈ Φ) : p.1 ∈ componentMapKernel γ := by obtain ⟨-, φ, e⟩ := h; obtain ⟨x, rfl⟩ := (e p).1 m; exact x.2
theorem mem2 (m : p ∈ Φ) : p.2 ∈ componentMapKernel γ' := by obtain ⟨-, φ, e⟩ := h; obtain ⟨x, rfl⟩ := (e p).1 m; exact (φ x).2
theorem ex1 {x} (m : x ∈ componentMapKernel γ) : ∃ x', (x, x') ∈ Φ := by obtain ⟨-, φ, e⟩ := h; exact ⟨_, (e _).2 ⟨⟨x, m⟩, rfl⟩⟩
theorem ex2 {x'} (m : x' ∈ componentMapKernel γ') : ∃ x, (x, x') ∈ Φ := by
  obtain ⟨-, φ, e⟩ := h; exact ⟨φ.symm ⟨x', m⟩, (e _).2 ⟨φ.symm ⟨x', m⟩, by simp⟩⟩
theorem right_unique_of_mem_graph {x a b} (m : (x, a) ∈ Φ) (n : (x, b) ∈ Φ) : a = b := by
  obtain ⟨-, φ, e⟩ := h
  obtain ⟨y, hy⟩ := (e _).1 m
  obtain ⟨z, hz⟩ := (e _).1 n
  obtain ⟨r1, rfl⟩ := Prod.ext_iff.1 hy
  obtain ⟨r2, rfl⟩ := Prod.ext_iff.1 hz
  rw [show y = z from Subtype.ext (r1.symm.trans r2)]
theorem left_unique_of_mem_graph {x a b} (m : (a, x) ∈ Φ) (n : (b, x) ∈ Φ) : a = b := by
  obtain ⟨-, φ, e⟩ := h
  obtain ⟨y, hy⟩ := (e _).1 m
  obtain ⟨z, hz⟩ := (e _).1 n
  obtain ⟨rfl, r1⟩ := Prod.ext_iff.1 hy
  obtain ⟨rfl, r2⟩ := Prod.ext_iff.1 hz
  rw [show y = z from φ.injective (Subtype.ext (r1.symm.trans r2))]
theorem norm_of (c : ∀ p ∈ Φ, w * p * w⁻¹ ∈ Φ) : w ∈ Subgroup.normalizer (Φ : Set (G × G')) := by
  refine Subgroup.mem_normalizer_iff.2 fun p => ⟨c p, fun m => ?_⟩
  have m1 : p.1 ∈ componentMapKernel γ := by simpa [mul_assoc] using (inferInstance : (componentMapKernel γ).Normal).conj_mem _ (mem1 h m) w.1⁻¹
  obtain ⟨x', hx⟩ := ex1 h m1
  have : w.2 * x' * w.2⁻¹ = w.2 * p.2 * w.2⁻¹ := right_unique_of_mem_graph h (c _ hx) m
  simp only [mul_left_inj, mul_right_inj] at this
  subst this; exact hx
omit h [TopologicalSpace G] in
theorem norm_iff {w : G} {Φ : Subgroup G} : Normalises w Φ ↔ w ∈ Subgroup.normalizer (Φ : Set G) := forall_congr' fun _ => Iff.comm
omit h in
theorem closed_norm [IsTopologicalGroup G] {Φ : Subgroup G} (c : IsClosed (Φ : Set G)) : IsClosed (Subgroup.normalizer (Φ : Set G) : Set G) := by
  have : (Subgroup.normalizer (Φ : Set G) : Set G) = ⋂ p ∈ Φ, (fun w => w * p * w⁻¹) ⁻¹' Φ ∩ (fun w => w⁻¹ * p * w) ⁻¹' Φ := by
    ext w
    simp only [Set.mem_iInter]
    exact ⟨fun m p hp => ⟨(Subgroup.mem_normalizer_iff.1 m p).1 hp, (Subgroup.mem_normalizer_iff''.1 m p).1 hp⟩,
      fun m p => ⟨fun hp => (m p hp).1, fun hp => by simpa [mul_assoc] using (m _ hp).2⟩⟩
  rw [this]
  exact isClosed_biInter fun p _ => (c.preimage (by fun_prop)).inter (c.preimage (by fun_prop))
end

variable {G G' Γ : Cpt} {γ : G →ₜ* Γ} {γ' : G' →ₜ* Γ} {S : G → G' → Prop} {Φ : Subgroup (G × G')}
theorem closed_graph (h : Graph γ γ' S Φ) : IsClosed (Φ : Set (G × G')) := by
  obtain ⟨-, φ, e⟩ := h
  have : CompactSpace (componentMapKernel γ) := isCompact_iff_compactSpace.1 (isClosed_continuousHomKer γ).isCompact
  have : (Φ : Set (G × G')) = Set.range fun x : componentMapKernel γ => (x.1, (φ x).1) := Set.ext fun p => (e p).trans (exists_congr fun _ => eq_comm)
  rw [this]
  exact (isCompact_range (by fun_prop)).isClosed

theorem scalar (h29 : St_cliff) (h : Graph γ γ' S Φ) {H : Subgroup G} {H' : Subgroup G'} (c : IsClosed (H : Set G)) (c' : IsClosed (H' : Set G'))
    (l : componentMapKernel γ ≤ H) (l' : componentMapKernel γ' ≤ H') {d} (ρ : Rep H d) (i : IrrOn ((componentMapKernel γ).subgroupOf H : Set H) ρ) {f' : G' → ℂ} (cf : IsCharacterOn₂ H' f')
    (t : ∀ p ∈ Φ, extendByZero₈ (tr ρ) p.1 = f' p.2) {w : G × G'} (n : w ∈ Subgroup.normalizer (Φ : Set (G × G'))) (m : w.1 ∈ H) (m' : w.2 ∈ H') :
    ∃ s : ℂ, s ≠ 0 ∧ ∀ p ∈ Φ, f' (w * p).2 = s * extendByZero₈ (tr ρ) (w * p).1 := by
  let D : Subgroup (G.prod G') := H.prod H' ⊓ Subgroup.normalizer (Φ : Set (G × G'))
  have cD : IsClosed (D : Set (G.prod G')) := (c.prod c').inter (closed_norm (closed_graph h))
  have lD : Φ ≤ D := fun p hp => ⟨⟨l (mem1 h hp), l' (mem2 h hp)⟩, Subgroup.le_normalizer hp⟩
  have : (Φ.subgroupOf D).Normal := Subgroup.normal_subgroupOf_of_le_normalizer inf_le_right
  let a : D →ₜ* H := ⟨⟨⟨fun x => ⟨x.1.1, x.2.1.1⟩, rfl⟩, fun _ _ => rfl⟩, by fun_prop⟩
  let a' : D →ₜ* H' := ⟨⟨⟨fun x => ⟨x.1.2, x.2.1.2⟩, rfl⟩, fun _ _ => rfl⟩, by fun_prop⟩
  obtain ⟨s, k, e⟩ := (h29 ((G.prod G').sub D cD) (Φ.subgroupOf D) d (ρ.comp a)).2 ((closed_graph h).preimage continuous_subtype_val)
    ⟨i.1, fun M hM => i.2 M fun g hg => by
      obtain ⟨x', hx⟩ := ex1 h hg
      exact hM ⟨_, lD hx⟩ hx⟩ _ (IsUnitaryRepCharacter.comp cf a') fun x hx => (t _ hx).symm.trans (extendByZero_of_mem₆ _ x.2.1.1)
  have wD : w ∈ D := ⟨⟨m, m'⟩, n⟩
  refine ⟨s ⟨w, wD⟩, Circle.coe_ne_zero _, fun p hp => ?_⟩
  have := e (⟨w, wD⟩ * ⟨p, lD hp⟩)
  rw [map_mul, mem_continuousHomKer_iff.1 (k (show ⟨p, lD hp⟩ ∈ Φ.subgroupOf D from hp)), mul_one] at this
  rw [extendByZero_of_mem₆ _ (mul_mem wD (lD hp)).1.1]
  exact this

theorem sup_top {G Γ : Type} [Group G] [Group Γ] (γ : G →* Γ) {g : G} (h : ∀ x, γ x ∈ Subgroup.zpowers (γ g)) : Subgroup.zpowers g ⊔ γ.ker = ⊤ := by
  refine eq_top_iff.2 fun x _ => ?_
  obtain ⟨k, e⟩ := h x
  rw [← mul_inv_cancel_left (g ^ k) x]
  exact Subgroup.mul_mem_sup ⟨k, rfl⟩ (by simp [← e])
end CosetP
open CosetP

theorem s_coset (h1 : St_char) (h29 : St_cliff) (h33 : St_full) : St_coset := by
  intro G G' Γ _ γ γ' S hS fin Φ w t t' h n ht sh cm hs p hp
  obtain ⟨_, _, a, b⟩ := id hS
  have e0 : γ w.1 = γ' w.2 := by simpa using a.same _ _ (hs 0)
  have e1 : γ (w * p).1 = γ w.1 := by rw [Prod.fst_mul, map_mul, mem_continuousHomKer_iff.1 (mem1 h hp), mul_one]
  have e2 : γ' (w * p).2 = γ w.1 := by rw [Prod.snd_mul, map_mul, mem_continuousHomKer_iff.1 (mem2 h hp), mul_one, e0]
  refine (h33 G G' Γ γ γ' S hS).2.2 _ _ (e1.trans e2.symm) fun U f f' o m c c' tw => ?_
  obtain ⟨x, sx⟩ := b.total (w * p).2
  have ex : γ x = γ w.1 := (a.same _ _ sx).trans e2
  rw [← tw _ _ sx (by rw [ex, ← e1]; exact m)]
  let V := Subgroup.zpowers (γ w.1)
  have oV : IsOpen (V : Set Γ) := isOpen_discrete _
  have mV : ∀ {y}, γ y = γ w.1 → y ∈ pre γ V := fun e => by rw [mem_pre, e]; exact Subgroup.mem_zpowers _
  have l : componentMapKernel γ ≤ pre γ V := fun y hy => by rw [mem_pre, mem_continuousHomKer_iff.1 hy]; exact one_mem _
  have l' : componentMapKernel γ' ≤ pre γ' V := fun y hy => by rw [mem_pre, mem_continuousHomKer_iff.1 hy]; exact one_mem _
  let H := G.sub _ (closed_pre γ oV)
  suffices ∀ f : H → ℂ, IsUnitaryRepCharacter f → f ⟨_, mV e1⟩ = f ⟨_, mV ex⟩ from
    this _ (c.mono (Subgroup.comap_mono (Subgroup.zpowers_le.2 (e1 ▸ m))))
  intro f cf
  induction (h1 H).1 f |>.1 cf using AddSubmonoid.closure_induction with
  | zero => rfl
  | add u v hu hv iu iv => simp only [Pi.add_apply, iu ((h1 H).1 u |>.2 hu), iv ((h1 H).1 v |>.2 hv)]
  | mem u hu =>
  obtain ⟨d, ρ, i, rfl⟩ := hu
  by_cases i' : IrrOn ((componentMapKernel γ).subgroupOf (pre γ V) : Set H) ρ
  swap
  · have : ∀ y (e : γ y = γ w.1), tr ρ ⟨y, mV e⟩ = 0 := fun y e => by
      by_contra ne
      exact i' ((h29 H (componentMapKernel (γ.comp (incl _))) d ρ).1 _ inferInstance (sup_top _ fun z => by
        have : γ z.1 ∈ Subgroup.zpowers (γ y) := e ▸ z.2
        exact this) i ne)
    rw [this _ e1, this _ ex]
  obtain ⟨f', c', tw⟩ := a.twin V oV _ (chOn_ext0_of_isCh (isCh_tr_rep ρ))
  obtain ⟨s, -, hs'⟩ := scalar h29 h (closed_pre γ oV) (closed_pre γ' oV) l l' ρ i' c' (fun q hq => tw _ _ (h.1 q hq) (l (mem1 h hq)))
    (norm_iff.1 n) (mV rfl) (by rw [mem_pre, ← e0]; exact Subgroup.mem_zpowers _)
  let ι : componentMapKernel γ →ₜ* H := ⟨Subgroup.inclusion l, continuous_inclusion l⟩
  obtain ⟨k, hk⟩ := sh d (ρ.comp ι) (ρ ⟨w.1, mV rfl⟩) ⟨i'.1, fun M hM => i'.2 M fun g hg => hM ⟨g.1, hg⟩ trivial⟩
    (Commute.map (show Commute (⟨w.1, mV rfl⟩ : H) (ι t) from Subtype.ext cm) ρ)
  have mk : w.1 * t.1 ^ k ∈ pre γ V := mul_mem (mV rfl) (pow_mem (l t.2) k)
  have hk' : extendByZero₈ (tr ρ) (w.1 * t.1 ^ k) ≠ 0 := by
    rw [extendByZero_of_mem₆ _ mk]
    have : (⟨_, mk⟩ : H) = ⟨w.1, mV rfl⟩ * ι t ^ k := rfl
    rw [this, tr, map_mul, map_pow]; exact hk
  have s1 : s = 1 := mul_right_cancel₀ hk' (by rw [one_mul]; exact (hs' _ (pow_mem ht k)).symm.trans (tw _ _ (hs k) mk).symm)
  rw [← extendByZero_of_mem₆ (tr ρ) (mV e1), ← extendByZero_of_mem₆ (tr ρ) (mV ex), tw _ _ sx (mV ex), hs' p hp, s1, one_mul]

end GeneralLinearForms.Unique
