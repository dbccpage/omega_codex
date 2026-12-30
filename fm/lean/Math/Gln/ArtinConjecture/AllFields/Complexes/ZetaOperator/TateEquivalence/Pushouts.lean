import Gln.ArtinConjecture.AllFields.Complexes.ZetaOperator.TateEquivalence.TateComplex
import Gln.ArtinConjecture.AllFields.Chains.CapProduct
noncomputable section
open scoped Classical
open Function Filter
namespace ArtinAllFields.Zeta.Tate
open Ch Sys
variable {R Γ Γ' Δ Δ' Z I I' J A B M N : Type} [CommRing R] [Group Γ] [Group Γ'] [Group Δ] [Group Δ'] [Group Z] [AddCommGroup A] [Module R A]
  [AddCommGroup B] [Module R B] [AddCommGroup M] [AddCommGroup N] {Φ : Sys R Γ I A} {Ψ : Sys R Γ' J B} {f : Γ → Γ'} {π : I → J} {g : ℕ} {c : List I → A → B}

theorem pull [Module R M] {Θ : Sys R Δ I' M} {j σ e} (m : Θ.IsMap Φ j σ e) (h : Φ.IsCocycle Ψ f π g c) (u : Θ.Valid) (v : Φ.Valid) (w : Ψ.Valid) :
    Θ.IsCocycle Ψ (f ∘ j) (π ∘ σ) g (fun s a => c (s.map σ) (e a)) ∧ Φ.cap Ψ π g c ∘ₗ Θ.map Φ σ e = Θ.cap Ψ (π ∘ σ) g fun s a => c (s.map σ) (e a) := by
  have := h.comp m.isCocycle u v w
  rwa [cap_eq_map, show cup 0 (fun s => c (s.map σ)) (fun _ => e) = fun s a => c (s.map σ) (e a) by ext; simp [cup]] at this

structure IsSubsystem₃ (Θ Φ : Sys R Γ I A) : Prop where
  left : Θ.Valid
  right : Φ.Valid
  act : Θ.act = Φ.act
  ρ : Θ.ρ = Φ.ρ
  le : ∀ s ≠ [], ∀ a ∈ Θ.sub s, a ∈ Φ.sub s ∧ (a ∈ Θ.null s → a ∈ Φ.null s)

variable {Θ Θ₁ Φ₁ : Sys R Γ I A} {E E' : List I → Prop}

theorem IsSubsystem₃.isMap (l : IsSubsystem₃ Θ Φ) : Θ.IsMap Φ id id id :=
  ⟨by simp [l.act], fun _ _ => ⟨by simp, by simp⟩, by simp [l.ρ], fun s n a m => by simpa using (l.le s n a m).1, fun s n a m => by simpa using (l.le s n a m).2⟩

theorem IsSubsystem₃.of (l : IsSubsystem₃ Θ Φ) {s a} (m : a ∈ Θ.sub s) : Θ.map Φ id id (of _ s a) = of _ s a := (l.isMap.map_of m).trans (by simp)

theorem IsSubsystem₃.hom (l : IsSubsystem₃ Θ Φ) : IsHom 0 (Θ.map Φ id id) := l.isMap.isHom l.left l.right

theorem IsSubsystem₃.trans (k : IsSubsystem₃ Θ₁ Θ) (l : IsSubsystem₃ Θ Φ) : IsSubsystem₃ Θ₁ Φ := ⟨k.left, l.right, k.act.trans l.act, k.ρ.trans l.ρ,
  fun s n a m => (l.le s n a (k.le s n a m).1).imp_right (· ∘ (k.le s n a m).2)⟩

theorem IsSubsystem₃.comp (k : IsSubsystem₃ Θ₁ Θ) (l : IsSubsystem₃ Θ Φ) : ∀ x, Θ.map Φ id id (Θ₁.map Θ id id x) = Θ₁.map Φ id id x :=
  Ch.ind' (by simp) (fun s n a m => by rw [k.of m, (k.trans l).of m, l.of (k.le s n a m).1]) (by simp +contextual)

theorem IsSubsystem₃.pull (l : IsSubsystem₃ Θ Φ) (h : Φ.IsCocycle Ψ f π g c) (w : Ψ.Valid) : Θ.IsCocycle Ψ f π g c ∧ Φ.cap Ψ π g c ∘ₗ Θ.map Φ id id = Θ.cap Ψ π g c := by
  simpa using Tate.pull l.isMap h l.left l.right w

structure IsSub (act : Γ → I → I) (E : List I → Prop) : Prop where
  anti : ∀ ⦃t s⦄, t ⊆ s → E s → E t
  act : ∀ γ s, E s → E (s.map (act γ))

theorem IsSub.or {act : Γ → I → I} (a : IsSub act E) (b : IsSub act E') : IsSub act fun s => E s ∨ E' s :=
  ⟨fun _ _ l => .imp (a.anti l) (b.anti l), fun γ s => .imp (a.act γ s) (b.act γ s)⟩

variable (Φ E E') in
@[simps sub null] def cut : Sys R Γ I A := ⟨Φ.act, Φ.ρ, fun s => if E s then Φ.sub s else ⊥, fun s => if E' s then Φ.null s else ⊥⟩

theorem cut_le (v : Φ.Valid) (a : IsSub Φ.act E) (b : IsSub Φ.act E') : IsSubsystem₃ (cut Φ E E') Φ := by
  have k {P Q : Prop} {S T : Submodule R A} {f : A → A} (z : f 0 = 0) (i : P → Q) (h : ∀ a ∈ S, f a ∈ T) :
      ∀ a ∈ if P then S else ⊥, f a ∈ if Q then T else ⊥ := by by_cases P <;> simp_all
  refine ⟨{ v with
    sub_anti := fun _ _ n l => k (f := id) rfl (a.anti l) (v.sub_anti n l)
    null_anti := fun _ _ n l => k (f := id) rfl (b.anti l) (v.null_anti n l)
    sub_act := fun γ s => k (v.lin γ).map_zero (a.act γ s) (v.sub_act γ s)
    null_act := fun γ s => k (v.lin γ).map_zero (b.act γ s) (v.null_act γ s) }, v, rfl, rfl, fun s _ => ?_⟩
  dsimp only [cut]
  split_ifs <;> simp +contextual

structure IsOn (Θ Φ : Sys R Γ I A) (E : List I → Prop) : Prop where
  valid : Θ.Valid
  act : Θ.act = Φ.act
  ρ : Θ.ρ = Φ.ρ
  eq : ∀ s ≠ [], E s → Θ.sub s = Φ.sub s ∧ Θ.null s = Φ.null s
  off : ∀ s, ¬ E s → Θ.sub s = ⊥

theorem IsOn.le (o : IsOn Θ Φ E) (v : Φ.Valid) : IsSubsystem₃ Θ Φ := ⟨o.valid, v, o.act, o.ρ, fun s n => by by_cases h : E s <;> simp [o.eq s n, o.off s, h]⟩

theorem IsOn.isSES_of_isOn (o : IsOn Θ₁ Θ E) (l : IsSubsystem₃ Θ Φ) (top : ∀ s, E s → Φ.null s = ⊤) (eq : ∀ s, ¬ E s → Θ.sub s = Φ.sub s ∧ Θ.null s = Φ.null s) :
    IsSES (Θ₁.map Θ id id) (Θ.map Φ id id) := by
  have k := o.le l.left
  have z {s a} (h : E s) : Φ.of s a = 0 := of_null ((top s h).ge trivial)
  refine ⟨k.hom.comm, l.hom.comm, ?_, Ch.ind (P := (· ∈ LinearMap.range (Θ.map Φ id id))) (fun s a m => ?_) fun _ _ => add_mem,
    LinearMap.exact_of_comp_eq_zero_of_ker_le_range (hom_ext fun s n a m => ?_) ?_, l.left.isDifferentialGraded₂.dd⟩
  · rw [← LinearMap.ker_eq_bot, k.isMap.ker k.left k.right, Submodule.span_eq_bot]
    rintro _ ⟨s, a, m, z, rfl⟩
    by_cases h : E s
    · exact of_eq_zero (or_iff_not_imp_left.2 fun n => .inr ((o.eq s n h).2.ge z))
    · rw [show a = 0 from (o.off s h).le m, of_zero]
  · by_cases h : E s
    exacts [⟨0, by rw [z h, map_zero]⟩, ⟨_, l.of ((eq s h).1.ge m)⟩]
  · by_cases h : E s
    · exact (k.comp l _).trans (((k.trans l).of m).trans (z h))
    · simp [show a = 0 from (o.off s h).le m]
  · rw [l.isMap.ker l.left l.right, Submodule.span_le]
    rintro _ ⟨s, a, m, z, rfl⟩
    rcases eq_or_ne s [] with rfl | n
    · exact ⟨0, by simp⟩
    by_cases h : E s
    exacts [⟨_, k.of ((o.eq s n h).1.ge m)⟩, ⟨0, (map_zero _).trans (of_null ((eq s h).2.ge z)).symm⟩]

theorem glue (P : Per R) (h : Φ.IsCocycle Ψ f π g c) (w : Ψ.Valid) (u : Θ.Valid) (v : Φ.Valid) (sub : IsSub Φ.act E) (k : IsSubsystem₃ Θ₁ Φ₁) (a : IsOn Θ₁ Θ E)
    (b : IsOn Φ₁ Φ E) (eq : ∀ s, ¬ E s → Θ.sub s = Φ.sub s ∧ Θ.null s = Φ.null s) (q₁ : IsQuasiIsomorphism (P.map (Θ₁.cap Ψ π g c)))
    (q₂ : IsQuasiIsomorphism (P.map (Φ₁.cap Ψ π g c))) (q₃ : IsQuasiIsomorphism (P.map (Θ.cap Ψ π g c))) : IsQuasiIsomorphism (P.map (Φ.cap Ψ π g c)) := by
  have l : IsSubsystem₃ Θ Φ := ⟨u, v, by rw [← a.act, k.act, b.act], by rw [← a.ρ, k.ρ, b.ρ], fun s n => by
    by_cases h : E s
    · simpa only [a.eq s n h, b.eq s n h] using k.le s n
    · simp [eq s h]⟩
  have t {P Q : Prop} {S T : Submodule R A} {f : A → A} (i : P → Q) (h : ∀ a ∈ S, f a ∈ T) : ∀ a ∈ if P then ⊤ else S, f a ∈ if Q then ⊤ else T := by
    by_cases q : Q
    · simp [q]
    · simpa [q, mt i q]
  have r : IsSubsystem₃ Φ { Φ with null := fun s => if E s then ⊤ else Φ.null s } := ⟨v, { v with
    null_anti := fun _ _ n l => t (f := id) (sub.anti l) (v.null_anti n l)
    null_act := fun γ s => t (sub.act γ s) (v.null_act γ s) }, rfl, rfl, fun s _ => by by_cases h : E s <;> simp [h]⟩
  have h₁ := ((b.le v).pull h w).1
  rw [← (k.pull h₁ w).2] at q₁
  rw [← (l.pull h w).2] at q₃
  refine .of_comp_right (f := P.map (Θ.map Φ id id)) q₃ ?_ (P.hom (h.isHom v w).comm) (P.hom l.hom.comm)
  exact ((P.isSES_map (a.isSES_of_isOn (l.trans r) (fun _ h => if_pos h) fun s h => by simpa [h] using eq s h) u.isDifferentialGraded₂).five
    (P.isSES_map (b.isSES_of_isOn r (fun _ h => if_pos h) fun s h => by simp [h]) v.isDifferentialGraded₂) (k := .id) (P.hom k.hom.comm) (P.hom l.hom.comm) .id
    (fun x => by ext; exact ((a.le u).comp l _).trans (k.comp (b.le v) _).symm) fun x => by ext; exact (l.comp r _).symm).2.1
    (.of_comp_left (f := P.map (Θ₁.map Φ₁ id id)) (g := P.map (Φ₁.cap Ψ π g c)) q₁ q₂ (P.hom (h₁.isHom b.valid w).comm) (P.hom k.hom.comm))
    (IsEquiv.qis (f := .id) IsEquiv.id)

theorem exists_add (v : Φ.Valid) (η : List I → A → M) (nil : ∀ a, η [] a = 0) (add : ∀ s, ∀ a ∈ Φ.sub s, ∀ b ∈ Φ.sub s, η s (a + b) = η s a + η s b)
    (null : ∀ s, ∀ a ∈ Φ.null s, η s a = 0) (inv : ∀ γ s, ∀ a ∈ Φ.sub s, η (s.map (Φ.act γ)) (Φ.ρ γ a) = η s a) :
    ∃ F : Φ.Ch →+ M, ∀ s, ∀ a ∈ Φ.sub s, F (Φ.of s a) = η s a := by
  let _ : SMul R (R →+ M) := ⟨fun r f => f.comp (.mulRight r)⟩
  have sm (r x : R) (f : R →+ M) : (r • f) x = f (x * r) := rfl
  let _ : Module R (R →+ M) := by refine .ofMinimalAxioms ?_ ?_ ?_ ?_ <;> intros <;> ext <;> simp [sm, mul_add, mul_assoc]
  have ex (s a) (m : a ∈ Φ.sub s) : ∃ f : R →+ M, ∀ r, f r = η s (r • a) :=
    ⟨.mk' (fun r => η s (r • a)) fun x y => by rw [add_smul, add s _ (Submodule.smul_mem _ x m) _ (Submodule.smul_mem _ y m)], fun _ => rfl⟩
  choose! θ e using ex
  have co : Φ.IsCo fun s a => if s = [] then 0 else θ s a := .of_comb v (by simp) fun s n γ r a b x k => by
    ext t
    simp only [List.map_eq_nil_iff, if_neg n, AddMonoidHom.add_apply, sm, e _ _ (k.mem v), e _ _ k.left, e _ _ k.right]
    obtain ⟨ma, mb, z, mz, nz, rfl⟩ := k
    rw [← (v.lin γ).map_smul, inv, smul_add, smul_add, add, add, null s _ (Submodule.smul_mem _ t nz), add_zero, mul_smul] <;>
      apply_rules [Submodule.add_mem, Submodule.smul_mem]
  exact ⟨(AddMonoidHom.eval 1).comp (Φ.desc fun s a => if s = [] then 0 else θ s a).toAddMonoidHom, fun s a m => by
    by_cases n : s = [] <;> simp [co.desc_of m, n, nil, e s a m]⟩

open ArtinSoluble.Z.K hiding cob ExactAt in
theorem contract [Fintype Γ] (v : Φ.Valid) {S} (sub : ∀ s, Φ.sub s = S) (null : ∀ s, Φ.null s = ⊥) (x : I) (φ : A →+ A) (hφ : ∀ a ∈ S, φ a ∈ S) :
    ∃ h : Φ.Ch →+ Φ.Ch, (∀ r : R, (∀ a, φ (r • a) = r • φ a) → ∀ y, h (r • y) = r • h y) ∧ ∀ s, ∀ a ∈ S,
      Φ.of s (∑ γ, Φ.ρ γ (φ (Φ.ρ γ⁻¹ a))) - (d (h (Φ.of s a)) + h (d (Φ.of s a))) = if s.length = 1 then Φ.of [x] (∑ γ, φ (Φ.ρ γ⁻¹ a)) else 0 := by
  have st (γ) : ∀ a ∈ S, Φ.ρ γ a ∈ S := by simpa only [sub] using v.sub_act γ []
  have m₁ {s a} (m : a ∈ Φ.sub s) (γ t) : φ (Φ.ρ γ⁻¹ a) ∈ Φ.sub t := (sub t).ge (hφ _ (st _ _ ((sub s).le m)))
  have m₂ {s a} (m : a ∈ Φ.sub s) (γ t) : Φ.ρ γ (φ (Φ.ρ γ⁻¹ a)) ∈ Φ.sub t := (sub t).ge (st _ _ ((sub s).le (m₁ m γ s)))
  have sum {s} {a : Γ → A} (m : ∀ γ, a γ ∈ Φ.sub s) : Φ.of s (∑ γ, a γ) = ∑ γ, Φ.of s (a γ) := by
    simpa [LinOn.lm, -map_sum] using map_sum (Φ.isCo_of.lin s).lm (fun γ => ⟨_, m γ⟩) .univ
  let H (s a) := ∑ γ, Φ.of (Φ.act γ x :: s) (Φ.ρ γ (φ (Φ.ρ γ⁻¹ a)))
  obtain ⟨h, e⟩ := exists_add v (fun s a => if s = [] then 0 else H s a) (by simp)
    (fun s a ma b mb => by
      split_ifs <;> simp [H, (v.lin _).map_add, fun γ t => (Φ.isCo_of.lin t).add _ (m₂ ma γ t) _ (m₂ mb γ t), Finset.sum_add_distrib])
    (by simp [null, H, (v.lin _).map_zero]) fun γ s a m => if_congr (by simp) rfl (Fintype.sum_equiv (.mulLeft γ) _ _ fun δ => by
      rw [← v.of_act γ (m₂ m δ _)]
      simp [← v.ρ_mul, v.act_mul]).symm
  refine ⟨h, fun r k => Ch.ind (fun s a m => ?_) (by simp +contextual), fun s a mS => ?_⟩
  swap
  · rw [← (Φ.isCo_of.lin s).smul r a m, e _ _ m, e _ _ (Submodule.smul_mem _ r m)]
    simp [H, (v.lin _).map_smul, k, fun γ t => (Φ.isCo_of.lin t).smul r _ (m₂ m γ t), Finset.smul_sum]
  rcases eq_or_ne s [] with rfl | n
  · simp
  have m := (sub s).ge mS
  have dH : d (H s a) = Φ.of s (∑ γ, Φ.ρ γ (φ (Φ.ρ γ⁻¹ a))) - cob (H · a) s := by
    simp only [H, map_sum, v.d_of (m₂ m _ _), cob_cons, sum (m₂ m · s), Finset.sum_sub_distrib, cob_sum]
  simp only [v.d_of m, map_cob, fun t => e t a ((sub t).ge mS), if_neg n, dH]
  by_cases l : s.length = 1
  · obtain ⟨y, rfl⟩ := List.length_eq_one_iff.1 l
    have : H [] a = ∑ γ, Φ.of [x] (φ (Φ.ρ γ⁻¹ a)) := Finset.sum_congr rfl fun γ _ => v.of_act γ (m₁ m γ [x])
    simp [cob_cons, sum (m₁ m · [x]), this]
  · rw [if_neg l, cob_congr (c := fun t => if t = [] then 0 else H t a) (c' := (H · a)) fun t _ k => if_neg (by rintro rfl; exact l k.symm)]
    abel

end ArtinAllFields.Zeta.Tate
