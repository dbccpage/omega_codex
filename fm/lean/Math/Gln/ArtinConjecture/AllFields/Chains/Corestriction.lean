import Gln.ArtinConjecture.AllFields.Chains.Index
import Gln.ArtinConjecture.AllFields.Chains.Shapiro
noncomputable section
open scoped Classical
open Function
namespace ArtinAllFields.Ch.Corestriction₄
open Sys
open ArtinSoluble.Z.K hiding ExactAt cob
attribute [-simp] Subgroup.coe_subtype
variable {R Γ Γ' I J A B M T : Type} [CommRing R] [Group Γ] [Group Γ'] [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
  [AddCommGroup M] [Module R M] {Φ : Sys R Γ I A}

theorem map_injective {Ψ : Sys R Γ' J B} {q π f} (h : Φ.IsMap Ψ q π f) (v : Φ.Valid) (w : Ψ.Valid)
    (orb : ∀ s t γ, Φ.sub s ≠ ⊥ → Φ.sub t ≠ ⊥ → (s.map π).map (Ψ.act γ) = t.map π → ∃ δ, s.map (Φ.act δ) = t)
    (null : ∀ s, ∀ a ∈ Φ.sub s, f a ∈ Ψ.null (s.map π) → a ∈ Φ.null s) : Injective (Φ.map Ψ π f) := by
  refine (injective_iff_map_eq_zero _).2 fun x e => ?_
  obtain ⟨T, ne, k⟩ := v.exists_reps
  obtain ⟨E, u⟩ := v.exists_equiv T ne k
  obtain ⟨z, rfl⟩ := E.surjective x
  choose a ha using fun s => Submodule.Quotient.mk_surjective _ (z s)
  have x : E z = ∑ s ∈ z.support, Φ.of s (a s) := by simp only [← u, ha, ← map_sum, DirectSum.sum_support_of]
  have nz (s) (m : s ∈ z.support) : Φ.sub s ≠ ⊥ := fun e => DFinsupp.mem_support_iff.1 m <| by
    rw [← ha, show a s = 0 from Subtype.ext (e.le (a s).2)]; rfl
  simp only [x, map_sum, fun s => h.map_of (a s).2] at e ⊢
  refine Finset.sum_eq_zero fun s m => of_null (null _ _ (a s).2 ?_)
  have n (s : T) := ne_of_mem_of_not_mem s.2 ne
  refine w.null_of_sum e m (by simpa using n s) (h.sub _ (n s) _ (a s).2) fun t m' γ e => ?_
  obtain ⟨δ, e⟩ := orb _ _ γ (nz _ m') (nz _ m) e
  obtain rfl : δ = 1 := (k t (n t)).unique (e ▸ s.2) (by rw [v.list_one]; exact t.2)
  exact Subtype.ext (by rwa [v.list_one] at e)

theorem linOn_id {S : Submodule R A} : LinOn S id := ⟨fun _ _ _ _ => rfl, fun _ _ _ => rfl⟩

variable (Φ) in
theorem isMap_cor (H : Subgroup Γ) : (Φ.res H.subtype).IsMap Φ H.subtype id id :=
  ⟨fun _ _ => rfl, fun _ _ => linOn_id, fun _ _ _ _ _ => rfl, by simp, by simp⟩

variable (Φ) in
def cor (H : Subgroup Γ) : (Φ.res H.subtype).Ch →ₗ[R] Φ.Ch := Sys.map _ _ id id

theorem cor_of (H : Subgroup Γ) (s a) : cor Φ H (Sys.of _ s a) = Φ.of s a := by
  by_cases m : a ∈ Φ.sub s
  · rw [cor, (isMap_cor Φ H).map_of m, List.map_id]; rfl
  · rw [of_eq_zero (.inr (.inl m)), of_eq_zero (Φ := Φ.res H.subtype) (.inr (.inl m)), map_zero]

theorem isHom_cor (v : Φ.Valid) (H : Subgroup Γ) : IsHom 0 (cor Φ H) := (isMap_cor Φ H).isHom (v.res _ Subtype.val_injective) v

theorem of_stalks {Ψ : Sys R Γ I B} {f} {H : Subgroup Γ} (h : Φ.IsMap Ψ id id f) (v : Φ.Valid) (w : Ψ.Valid)
    (inj : ∀ s, ∀ a ∈ Φ.sub s, f a ∈ Ψ.null s → a ∈ Φ.null s) (su : ∀ s, ∀ b ∈ Ψ.sub s, ∃ a ∈ Φ.sub s, f a = b) (k : IsQuasiIsomorphism (cor Ψ H)) : IsQuasiIsomorphism (cor Φ H) := by
  have key {Γ : Type} [Group Γ] {Φ : Sys R Γ I A} {Ψ : Sys R Γ I B} (h : Φ.IsMap Ψ id id f) (v : Φ.Valid) (w : Ψ.Valid)
      (inj : ∀ s, ∀ a ∈ Φ.sub s, f a ∈ Ψ.null s → a ∈ Φ.null s) (su : ∀ s, ∀ b ∈ Ψ.sub s, ∃ a ∈ Φ.sub s, f a = b) : IsQuasiIsomorphism (Φ.map Ψ id f) := by
    have i := map_injective h v w (fun s t γ _ _ e => ⟨γ, by rw [show Φ.act = Ψ.act from funext₂ h.act]; simpa using e⟩) (by simpa using inj)
    have s : ∀ y, y ∈ LinearMap.range (Φ.map Ψ id f) := fun y => Ch.ind (fun s b m => by
      obtain ⟨a, n, rfl⟩ := su s b m; exact ⟨Φ.of s a, by rw [h.map_of n, List.map_id]⟩) (fun _ _ => add_mem) y
    have c := (h.isHom v w).comm
    refine ⟨fun x y _ e => ?_, fun y e => ?_⟩ <;> obtain ⟨y, rfl⟩ := s y <;> rw [c] at e
    exacts [⟨y, i e⟩, ⟨y, 0, i (by simpa), by simp⟩]
  have h' : (Φ.res H.subtype).IsMap (Ψ.res H.subtype) id id f := ⟨fun _ => h.act _, h.lin, fun _ => h.eqv _, h.sub, h.null⟩
  have v' := v.res H.subtype Subtype.val_injective
  have w' := w.res H.subtype Subtype.val_injective
  have e : Φ.map Ψ id f ∘ₗ cor Φ H = cor Ψ H ∘ₗ Sys.map _ _ id f := hom_ext fun s _ a m => by
    simp only [LinearMap.comp_apply, h'.map_of m, cor_of]; exact h.map_of m
  exact .of_comp_left (e ▸ k.comp (key h' v' w' inj su) (isHom_cor w H) (h'.isHom v' w')) (key h v w inj su) (h.isHom v w) (isHom_cor v H)

theorem eq_zero (h : ∀ s, Φ.sub s ≤ Φ.null s) (x : Φ.Ch) : x = 0 := by
  induction x using Ch.ind with
  | of s a m => exact of_null (h s m)
  | add x y a b => simp [a, b]

theorem isQuasiIsomorphism_of_le {H : Subgroup Γ} (h : ∀ s, Φ.sub s ≤ Φ.null s) : IsQuasiIsomorphism (cor Φ H) :=
  ⟨fun x _ _ _ => ⟨0, by rw [map_zero, eq_zero (Φ := Φ.res H.subtype) h x]⟩, fun y _ => ⟨0, 0, by simp [eq_zero h y]⟩⟩

variable (Φ) in
def Fac (N : Subgroup Γ) : Prop := ∀ s t, t ≠ [] → (∀ i ∈ t, ∃ γ ∈ N, Φ.act γ i ∈ s) → Φ.sub s ≤ Φ.sub t ∧ Φ.null s ≤ Φ.null t

variable (Φ) in
def fibre (ι : Γ' →* Γ) (s : List I) : Sys R Γ' I A := (Φ.res ι).const (Φ.sub s) (Φ.null s)

theorem Fac.valid {N} (h : Fac Φ N) (v : Φ.Valid) {s} (ne : s ≠ []) : (fibre Φ N.subtype s).Valid :=
  have w := v.res N.subtype Subtype.val_injective
  have k (γ : N) := h (s.map (Φ.act γ)) s ne fun _ m => ⟨γ, γ.2, List.mem_map_of_mem m⟩
  ⟨w.act_one, w.act_mul, w.free, w.lin, w.ρ_one, w.ρ_mul, fun _ _ _ _ => le_rfl, fun _ _ _ _ => le_rfl,
    fun γ _ a m => (k γ).1 (v.sub_act _ s a m), fun γ _ a m => (k γ).2 (v.null_act _ s a m)⟩

theorem acyclic (v : Φ.Valid) {N : Subgroup Γ} (n : N.Normal) (fac : Fac Φ N)
    (h : ∀ s, s ≠ [] → ∀ x : (fibre Φ N.subtype s).Ch, d x = 0 → ∃ y, d y = x) (x : Φ.Ch) (c : d x = 0) : ∃ y, d y = x := by
  obtain ⟨L, _, q, sq, rfl⟩ : ∃ (L : Type) (_ : Group L) (q : Γ →* L), Surjective q ∧ q.ker = N := ⟨_, _, _, QuotientGroup.mk'_surjective N, by simp⟩
  obtain ⟨fr, hfr⟩ := v.exists_coord
  let π (i : I) : L × {i // fr i = 1} := (q (fr i), ⟨Φ.act (fr i)⁻¹ i, by simp [hfr]⟩)
  let Ψ : Sys R L (L × {i // fr i = 1}) R := ⟨fun γ j => (γ * j.1, j.2), fun _ => LinearMap.id (R := R), ⊥, ⊥⟩
  have w : Ψ.Valid := by refine ⟨?_, ?_, ?_, fun _ => LinearMap.isLinear _, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [Ψ, mul_assoc]
  have co : Φ.IsCocycle Ψ q π 0 fun _ _ => 0 := by
    refine ⟨⟨?_, fun _ _ => ⟨?_, ?_⟩, ?_, ?_, ?_⟩, ?_⟩ <;> simp [Ψ, π, hfr, ← v.act_mul]
  have le (s t : List I) (e : s.map π = t.map π) : Φ.sub s ≤ Φ.sub t ∧ Φ.null s ≤ Φ.null t := by
    by_cases ne : t = []
    · subst ne; simp [List.map_eq_nil_iff.1 e]
    refine fac s t ne fun i m => ?_
    obtain ⟨j, m, e⟩ := List.mem_map.1 (e ▸ List.mem_map_of_mem m : π i ∈ s.map π)
    simp only [π, Prod.mk.injEq, Subtype.mk.injEq] at e
    exact ⟨fr j * (fr i)⁻¹, by simp [e.1], by rwa [v.act_mul, ← e.2, ← v.act_mul, mul_inv_cancel, v.act_one]⟩
  refine (co.qis v w sq ?_ (fun s t e => ⟨(le s t e).1.antisymm (le t s e.symm).1, (le s t e).2.antisymm (le t s e.symm).2⟩) fun s ne => ?_).inj x 0 c
    ((map_zero _).trans (eq_zero (fun _ => le_rfl) _).symm)
  · rintro ⟨γ, i, e⟩
    obtain ⟨γ, rfl⟩ := sq γ
    exact ⟨Φ.act γ i, by simp [π, hfr, e, ← v.act_mul, v.act_one]⟩
  · simp only [map_zero, ite_self]
    refine ⟨.zero, fun _ _ _ _ => rfl, fun _ _ _ => zero_mem _, fun _ _ _ => cob_zero, fun x c _ => h s ne x c, ?_⟩
    rintro _ ⟨m, rfl : m = 0, rfl⟩
    exact ⟨0, map_zero _, map_zero _⟩

def dif (t u : T) (a : A) : T → A := Pi.single t a - Pi.single u a

variable [MulAction Γ T] (Φ T) in
def aug : Sys R Γ I (T → A) :=
  ⟨Φ.act, fun γ f t => Φ.ρ γ (f (γ⁻¹ • t)), fun s => .span R {f | ∃ t u, ∃ a ∈ Φ.sub s, dif t u a = f}, fun s => .pi .univ fun _ => Φ.null s⟩

theorem dif_val {S : Submodule R A} {a} (m : a ∈ S) (t u w : T) : dif t u a w ∈ S := by
  simp only [dif, Pi.sub_apply, Pi.single_apply]; split_ifs <;> simp [m]

variable [MulAction Γ T]

theorem dif_mem {s a} (m : a ∈ Φ.sub s) (t u : T) : dif t u a ∈ (aug T Φ).sub s := Submodule.subset_span ⟨t, u, a, m, rfl⟩

theorem ρ_dif (v : Φ.Valid) (γ) (t u : T) (a) : (aug T Φ).ρ γ (dif t u a) = dif (γ • t) (γ • u) (Φ.ρ γ a) := by
  ext w; simp [aug, dif, Pi.single_apply, (v.lin γ).map_sub, apply_ite (Φ.ρ γ), (v.lin γ).map_zero, inv_smul_eq_iff]

theorem valid_aug (v : Φ.Valid) : (aug T Φ).Valid := by
  have l (γ) : IsLinearMap R ((aug T Φ).ρ γ) := ⟨fun _ _ => funext fun _ => (v.lin γ).1 _ _, fun _ _ => funext fun _ => (v.lin γ).2 _ _⟩
  refine ⟨v.act_one, v.act_mul, v.free, l, by simp [aug, v.ρ_one], by simp [aug, v.ρ_mul, mul_smul],
    fun _ _ n h => Submodule.span_mono fun _ ⟨t, u, a, m, e⟩ => ⟨t, u, a, v.sub_anti n h m, e⟩, fun _ _ n h _ m t _ => v.null_anti n h (m t trivial),
    fun γ s _ n => (Submodule.span_le (p := .comap ((l γ).mk' _) ((aug T Φ).sub (s.map (Φ.act γ))))).2 ?_ n, fun γ s _ m t _ => v.null_act γ s _ (m _ trivial)⟩
  rintro _ ⟨t, u, a, m, rfl⟩
  simpa [ρ_dif v] using dif_mem (v.sub_act γ s a m) (γ • t) (γ • u)

theorem exists_kernel (v : Φ.Valid) (o : T) (tr : ∀ t : T, ∃ γ : Γ, γ • t = o) {H : Subgroup Γ} (st : ∀ γ, γ ∈ H ↔ γ • o = o) :
    ∃ α : (aug T Φ).Ch →ₗ[R] (Φ.res H.subtype).Ch, (∀ x, d (α x) = α (d x)) ∧ Injective α ∧ ∀ y, cor Φ H y = 0 ↔ ∃ x, α x = y := by
  have w := v.res H.subtype Subtype.val_injective
  have va := valid_aug (T := T) v
  choose g hg using tr
  obtain ⟨θ, hθ⟩ : ∃ θ : T → List I → A → (Φ.res H.subtype).Ch, ∀ {γ : Γ} {t}, γ • t = o → ∀ s a, θ t s a = Sys.of _ (s.map (Φ.act γ)) (Φ.ρ γ a) := by
    refine ⟨fun t s a => Sys.of _ (s.map (Φ.act (g t))) (Φ.ρ (g t) a), fun {γ t} e s a => ?_⟩
    refine (Shapiro.of_act w ⟨γ * (g t)⁻¹, by rw [st, mul_smul, inv_smul_eq_iff.2 (hg t).symm, e]⟩ _ _).symm.trans (congrArg₂ _ ?_ ?_)
    exacts [(v.list_mul (γ * (g t)⁻¹) _ _).trans (by simp), (v.ρ_mul (γ * (g t)⁻¹) _ _).symm.trans (by simp)]
  have θe (t) := hθ (hg t)
  have θ0 (t s) : θ t s 0 = 0 := by rw [θe, (v.lin _).map_zero, of_zero]
  have sub {s f} (m : f ∈ (aug T Φ).sub s) : (support f).Finite ∧ ∀ t, f t ∈ Φ.sub s := by
    induction m using Submodule.span_induction with
    | mem f h =>
      obtain ⟨t, u, a, m, rfl⟩ := h
      exact ⟨(Set.toFinite {t, u}).subset (support_subset_iff'.2 (by simp +contextual [dif])), dif_val m t u⟩
    | zero => simp
    | add f g _ _ a b => exact ⟨(a.1.union b.1).subset (support_add _ _), fun t => add_mem (a.2 t) (b.2 t)⟩
    | smul r f _ a => exact ⟨a.1.subset (support_const_smul_subset _ _), fun t => Submodule.smul_mem _ r (a.2 t)⟩
  have fin {s f} (m : f ∈ (aug T Φ).sub s) : (support fun t => θ t s (f t)).Finite := (sub m).1.subset (support_subset_iff'.2 (by simp +contextual [θ0]))
  have co : (aug T Φ).IsCo fun s f => ∑ᶠ t, θ t s (f t) := by
    refine ⟨by simp [θe], fun s => ⟨fun a m b n => ?_, fun r a m => ?_⟩, fun s a _ n => finsum_eq_zero_of_forall_eq_zero fun t => ?_, fun γ s a _ _ => ?_⟩
    · refine (finsum_congr fun t => ?_).trans (finsum_add_distrib (fin m) (fin n))
      simp only [θe, Pi.add_apply, (v.lin _).1]
      exact ((isCo_of (Φ.res H.subtype)).lin _).add _ (v.sub_act _ _ _ ((sub m).2 t)) _ (v.sub_act _ _ _ ((sub n).2 t))
    · refine (finsum_congr fun t => ?_).trans (smul_finsum' r (fin m)).symm
      simp only [θe, Pi.smul_apply, (v.lin _).2]
      exact ((isCo_of (Φ.res _)).lin _).smul _ _ (v.sub_act _ _ _ ((sub m).2 t))
    · rw [θe]; exact of_null (v.null_act _ _ _ (n t trivial))
    · refine (finsum_eq_of_bijective (γ • ·) (MulAction.bijective γ) fun t => ?_).symm
      rw [θe (γ • t), hθ ((mul_smul _ _ _).trans (hg (γ • t))), v.ρ_mul]; simp only [aug, v.list_mul, inv_smul_smul]
  obtain ⟨α, hα⟩ : ∃ α : (aug T Φ).Ch →ₗ[R] _, ∀ {s a}, a ∈ Φ.sub s → ∀ t u, α (Sys.of _ s (dif t u a)) = θ t s a - θ u s a := by
    refine ⟨_, fun {s a} m t u => (co.desc_of (dif_mem m t u)).trans ?_⟩
    by_cases e : t = u
    · simp [dif, e, θ0]
    have : θ u s (-a) = -θ u s a := by
      simp only [θe, (v.lin _).map_neg]; exact ((isCo_of (Φ.res H.subtype)).lin _).lm.map_neg ⟨_, v.sub_act (g u) _ _ m⟩
    rw [finsum_eq_sum_of_support_subset (s := {t, u}) _ (support_subset_iff'.2 (by simp +contextual [dif, θ0]))]
    simp [dif, e, Ne.symm e, this, sub_eq_add_neg]
  have ext {M : Type} [AddCommGroup M] [Module R M] (f g : (aug T Φ).Ch →ₗ[R] M)
      (h : ∀ s, s ≠ [] → ∀ t u, ∀ a ∈ Φ.sub s, f (Sys.of _ s (dif t u a)) = g (Sys.of _ s (dif t u a))) : ∀ x, f x = g x := by
    refine LinearMap.congr_fun (hom_ext fun s ne a m => ?_)
    induction m using Submodule.span_induction with
    | mem f k => obtain ⟨t, u, a, m, rfl⟩ := k; exact h s ne t u a m
    | zero => simp
    | add x y m n a b => simp only [((isCo_of (aug T Φ)).lin s).add x m y n, map_add, a, b]
    | smul r x m a => simp only [((isCo_of (aug T Φ)).lin s).smul r x m, map_smul, a]
  obtain ⟨pos, hp⟩ : ∃ pos : List I → T, ∀ γ s, s ≠ [] → pos (s.map (Φ.act γ)) = γ • pos s :=
    v.exists_frame.elim fun fr h => ⟨fun s => (fr s)⁻¹ • o, fun γ s ne => by simp [h γ s ne, mul_smul]⟩
  have mv (γ s t a) : (aug T Φ).of (s.map (Φ.act γ)) (dif (γ • t) (pos (List.map (Φ.act γ) s)) (Φ.ρ γ a)) = (aug T Φ).of s (dif t (pos s) a) := by
    by_cases ne : s = []
    · simp [ne]
    · rw [hp γ s ne, ← ρ_dif v]; exact Shapiro.of_act va _ _ _
  have co' : (Φ.res H.subtype).IsCo fun s a => (aug T Φ).of s (dif o (pos s) a) := by
    refine ⟨by simp, fun s => ⟨fun a m b n => ?_, fun r a m => ?_⟩, fun s a _ n => of_null fun t _ => dif_val n _ _ t, fun γ s a _ _ => ?_⟩
    · rw [← ((isCo_of (aug T Φ)).lin s).add _ (dif_mem (Φ := Φ) m _ _) _ (dif_mem (Φ := Φ) n _ _)]; simp only [dif, Pi.single_add, add_sub_add_comm]
    · rw [← ((isCo_of (aug T Φ)).lin s).smul _ _ (dif_mem (Φ := Φ) m _ _)]; simp only [dif, Pi.single_smul, smul_sub]
    · rw [← mv γ s, (st γ).1 γ.2]; rfl
  obtain ⟨β, hβ⟩ : ∃ β : _ →ₗ[R] (aug T Φ).Ch, ∀ {s a}, a ∈ Φ.sub s → ∀ t, β (θ t s a) = Sys.of _ s (dif t (pos s) a) :=
    ⟨Sys.desc _ fun s a => (aug T Φ).of s (dif o (pos s) a), fun {s a} m t => by rw [θe, co'.desc_of (v.sub_act _ _ _ m), ← mv (g t) s, hg]⟩
  refine ⟨α, ext (Sys.D _ ∘ₗ α) (α ∘ₗ Sys.D _) fun s _ t u a m => ?_, LeftInverse.injective (g := β) (ext (β ∘ₗ α) .id fun s _ t u a m => ?_),
    fun y => ⟨fun e => ?_, ?_⟩⟩
  · simp only [LinearMap.comp_apply, D_apply, hα m, va.d_of (dif_mem m t u), map_cob, map_sub, θe, fun γ => w.d_of (v.sub_act γ _ _ m), cob_map, ← cob_sub]
    refine cob_congr fun r l _ => ?_
    by_cases ne : r = []
    · simp [ne]
    · simp only [hα (v.sub_anti ne l m), θe]
  · simp only [LinearMap.comp_apply, hα m, map_sub, hβ m, LinearMap.id_apply]
    rw [sub_eq_iff_eq_add, ← ((isCo_of (aug T Φ)).lin s).add _ (dif_mem m _ _) _ (dif_mem m _ _)]; simp [dif]
  · have c := (isCo_of _).post (LinearMap.range α).mkQ
    have c : Φ.IsCo fun s a => (LinearMap.range α).mkQ (Sys.of _ s a) := ⟨c.nil, c.lin, c.null, fun γ s a m _ => (Submodule.Quotient.eq _).2
      ⟨_, (hα m (γ⁻¹ • o) o).trans (by rw [hθ (smul_inv_smul γ o), hθ (one_smul _ o), v.list_one, v.ρ_one])⟩⟩
    have k : (LinearMap.range α).mkQ = (Φ.desc fun s a => (LinearMap.range α).mkQ (Sys.of _ s a)) ∘ₗ cor Φ H :=
      hom_ext fun s _ a m => by rw [LinearMap.comp_apply, cor_of, c.desc_of m]
    simpa [e] using LinearMap.congr_fun k y
  · rintro ⟨x, rfl⟩
    exact ext (cor Φ H ∘ₗ α) 0 (fun s _ t u a m => by simp [hα m, θe, cor_of, Shapiro.of_act v]) x

theorem isQuasiIsomorphism_iff_acyclic (v : Φ.Valid) (o : T) (tr : ∀ t : T, ∃ γ : Γ, γ • t = o) {H : Subgroup Γ} (st : ∀ γ, γ ∈ H ↔ γ • o = o) :
    IsQuasiIsomorphism (cor Φ H) ↔ ∀ x : (aug T Φ).Ch, d x = 0 → ∃ y, d y = x := by
  obtain ⟨α, dα, inj, ex⟩ := exists_kernel v o tr st
  have su (y) : y ∈ LinearMap.range (cor Φ H) := Ch.ind (fun s a _ => ⟨_, cor_of H s a⟩) (fun _ _ => add_mem) y
  have c := (isHom_cor v H).comm
  have dd := (v.res H.subtype Subtype.val_injective).isDifferentialGraded₂.dd
  have z (x) := (ex _).2 ⟨x, rfl⟩
  refine ⟨fun h x e => ?_, fun h => ?_⟩
  · obtain ⟨y, hy⟩ := h.inj (α x) 0 (by simp [dα, e]) (by simp [z])
    obtain ⟨u, w, u1, u2⟩ := h.surj (cor Φ H y) (by rw [c, hy, z])
    obtain ⟨w, rfl⟩ := su w
    obtain ⟨t, ht⟩ := (ex (y + d w - u)).1 (by simp [u2, c])
    exact ⟨t, inj (by simp [← dα, ht, dd, u1, hy])⟩
  have k (x) (a : d x = 0) (b : cor Φ H x = 0) : ∃ y, d (α y) = x := by
    obtain ⟨x, rfl⟩ := (ex x).1 b
    exact (h x (inj (by simpa [dα] using a))).imp fun y e => by rw [dα, e]
  refine ⟨fun x y a b => ?_, fun y a => ?_⟩ <;> obtain ⟨y, rfl⟩ := su y
  · obtain ⟨t, ht⟩ := k (x - d y) (by simp [a, dd]) (by simp [← c, b])
    exact ⟨α t + y, by simp [ht]⟩
  · obtain ⟨t, ht⟩ := k (d y) (dd _) (by rwa [← c])
    exact ⟨y - α t, 0, by simp [ht, z]⟩

theorem isQuasiIsomorphism_corestriction_of_fibres (v : Φ.Valid) {N H : Subgroup Γ} (n : N.Normal) (fac : Fac Φ N) (gen : ∀ γ, ∃ ν ∈ N, ν * γ ∈ H)
    (h : ∀ s, s ≠ [] → IsQuasiIsomorphism (cor (fibre Φ N.subtype s) (H.comap N.subtype))) : IsQuasiIsomorphism (cor Φ H) := by
  obtain ⟨T, _, o, st, tr⟩ : ∃ (T : Type) (_ : MulAction Γ T) (o : T), (∀ γ, γ ∈ H ↔ γ • o = o) ∧ ∀ t : T, ∃ γ : Γ, γ • o = t :=
    ⟨Γ ⧸ H, inferInstance, _, SetLike.ext_iff.1 (MulAction.stabilizer_quotient H).symm, MulAction.exists_smul_eq Γ _⟩
  replace tr (t : T) : ∃ ν : N, ν • t = o := by
    obtain ⟨γ, rfl⟩ := tr t
    obtain ⟨ν, a, b⟩ := gen γ
    exact ⟨⟨ν, a⟩, (mul_smul ν γ o).symm.trans ((st _).1 b)⟩
  refine (isQuasiIsomorphism_iff_acyclic v o (fun t => (tr t).elim fun ν e => ⟨ν, e⟩) st).2 (acyclic (valid_aug v) n (fun s t ne k => ?_)
    fun s ne => (isQuasiIsomorphism_iff_acyclic (fac.valid v ne) o tr (H := H.comap N.subtype) fun ν => st ν).1 (h s ne))
  have := fac s t ne k
  exact ⟨Submodule.span_mono fun _ ⟨t, u, a, m, e⟩ => ⟨t, u, a, this.1 m, e⟩, fun _ m t _ => this.2 (m t trivial)⟩

end ArtinAllFields.Ch.Corestriction₄
