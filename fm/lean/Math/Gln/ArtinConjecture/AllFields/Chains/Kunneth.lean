import Gln.ArtinConjecture.AllFields.Chains.KunnethModels
import Gln.ArtinConjecture.AllFields.Chains.TensorProduct
noncomputable section
open scoped Classical TensorProduct
namespace ArtinAllFields.Ch
open ArtinSoluble.Z.K Shuffle Models
variable {R Γ Γ' I J A B C M : Type} [CommRing R] [Group Γ] [Group Γ'] [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
  [AddCommGroup C] [Module R C] [AddCommGroup M] [Module R M] {Φ : Sys R Γ I A} {Ψ : Sys R Γ' J B}

namespace KunnethModels

theorem exists_desc (Φ : Sys R Γ I A) (η : NonemptySimplex I → A → M) (lin : ∀ x : NonemptySimplex I, LinOn (Φ.sub x.l) (η x))
    (null : ∀ x : NonemptySimplex I, ∀ a ∈ Φ.sub x.l, a ∈ Φ.null x.l → η x a = 0) (inv : ∀ γ (x : NonemptySimplex I), ∀ a ∈ Φ.sub x.l, η (x.map (Φ.act γ)) (Φ.ρ γ a) = η x a) :
    ∃ f : Φ.Ch →ₗ[R] M, ∀ x : NonemptySimplex I, ∀ a ∈ Φ.sub x.l, f (Φ.of x.l a) = η x a := by
  have h : Φ.IsCo fun s => match s with | [] => 0 | x :: s => η ⟨x, s⟩ := by
    refine ⟨fun _ => rfl, fun s => ?_, fun s => ?_, fun γ s a ha _ => ?_⟩ <;> cases s
    exacts [⟨by simp, by simp⟩, lin ⟨_, _⟩, by simp, null ⟨_, _⟩, rfl, inv γ ⟨_, _⟩ a ha]
  exact ⟨_, fun x a ha => h.desc_of ha⟩

theorem univ_pair (v : Φ.Valid) (w : Ψ.Valid) : Univ Φ Ψ (pair I J) fun x a b => Φ.of x.1.l a ⊗ₜ[R] Ψ.of x.2.l b where
  bi := by
    refine ⟨fun x b hb => ⟨fun a ha c hc => ?_, fun r a ha => ?_⟩, fun x a ha => ⟨fun b hb c hc => ?_, fun r b hb => ?_⟩,
      fun x a ha b hb n => ?_, fun γ γ' x a ha b hb => ?_⟩
    · rw [(Φ.isCo_of.lin x.1.l).add a ha c hc, TensorProduct.add_tmul]
    · rw [(Φ.isCo_of.lin x.1.l).smul r a ha, TensorProduct.smul_tmul']
    · rw [(Ψ.isCo_of.lin x.2.l).add b hb c hc, TensorProduct.tmul_add]
    · rw [(Ψ.isCo_of.lin x.2.l).smul r b hb, TensorProduct.tmul_smul]
    · simp only [pair_p, pair_q] at n
      rcases n with n | n <;> simp [Sys.of_null n]
    · exact congrArg₂ _ (Φ.isCo_of.inv γ _ a ha (v.sub_act _ _ _ ha)) (Ψ.isCo_of.inv γ' _ b hb (w.sub_act _ _ _ hb))
  isDG := v.isDifferentialGraded₂.tensor w.isDifferentialGraded₂
  ex N _ _ β h := by
    choose! f hf using fun (x : NonemptySimplex I) a (ha : a ∈ Φ.sub x.l) => exists_desc Ψ (fun y => β (x, y) a) (fun y => h.right (x, y) a ha)
      (fun y b hb n => h.null (x, y) a ha b hb (.inr n)) fun γ y b hb => by
        simpa [v.ρ_one, show Φ.act 1 = id from funext v.act_one, NonemptySimplex.map] using h.inv 1 γ (x, y) a ha b hb
    have ext {f g : Ψ.Ch →ₗ[R] N} (h : ∀ y : NonemptySimplex J, ∀ b ∈ Ψ.sub y.l, f (Ψ.of y.l b) = g (Ψ.of y.l b)) : f = g :=
      Sys.hom_ext fun s e => by cases s; exacts [(e rfl).elim, h ⟨_, _⟩]
    obtain ⟨F, hF⟩ : ∃ F : Φ.Ch →ₗ[R] Ψ.Ch →ₗ[R] N, ∀ x : NonemptySimplex I, ∀ a ∈ Φ.sub x.l, F (Φ.of x.l a) = f x a := by
      refine exists_desc Φ f (fun x => ⟨fun a ha c hc => ?_, fun r a ha => ?_⟩) (fun x a ha n => ?_) (fun γ x a ha => ?_) <;>
        refine ext fun y b hb => ?_
      · simpa [hf, ha, hb, hc, add_mem ha hc] using (h.left (x, y) b hb).add a ha c hc
      · simpa [hf, ha, hb, Submodule.smul_mem _ r ha] using (h.left (x, y) b hb).smul r a ha
      · exact (hf x a ha y b hb).trans (h.null (x, y) a ha b hb (.inl n))
      · rw [hf x a ha y b hb, hf (x.map _) _ (v.sub_act γ _ _ ha) y b hb]
        simpa [w.ρ_one, show Ψ.act 1 = id from funext w.act_one, NonemptySimplex.map] using h.inv γ 1 (x, y) a ha b hb
    exact ⟨TensorProduct.lift F, fun x a ha b hb => by rw [TensorProduct.lift.tmul, hF x.1 a ha, hf x.1 a ha x.2 b hb]⟩
  mem x a b := tmul_mem (i := x.1.tl.length) (j := x.2.tl.length) (Sys.of_mem rfl) (Sys.of_mem rfl) rfl
  le n P h := X_le v.isDifferentialGraded₂ w.isDifferentialGraded₂ P fun i j e x hx y hy => by
    refine Sys.mem_of_deg ((TensorProduct.mk R Φ.Ch Ψ.Ch).flip y) (fun s a ha l => ?_) hx
    refine Sys.mem_of_deg (TensorProduct.mk R Φ.Ch Ψ.Ch (Φ.of s a)) (fun t b hb k => ?_) hy
    rcases s with _ | ⟨x, s⟩
    · simp
    rcases t with _ | ⟨y, t⟩
    · simp
    exact h (⟨x, s⟩, ⟨y, t⟩) (by simp [square] at l k ⊢; omega) a ha b hb
  d_gen x a ha b hb := by
    rw [d_tmul v.isDifferentialGraded₂ w.isDifferentialGraded₂ (n := x.1.tl.length) (Sys.of_mem rfl), v.d_of (s := x.1.l) ha, w.d_of (s := x.2.l) hb]
    simp only [pair_toModel, square, map_cob₂, ev_b₂ (fun s t => Φ.of s a ⊗ₜ[R] Ψ.of t b) (by simp) (by simp)]
    rw [cob₂, NonemptySimplex.len, pow_succ, mul_neg_one, neg_smul, sub_neg_eq_add]
    exact congrArg₂ _ (map_cob ((TensorProduct.mk R Φ.Ch Ψ.Ch).flip _) _ _) (congrArg _ (map_cob (TensorProduct.mk R Φ.Ch Ψ.Ch _) _ _))

theorem univ_diag {Θ : Sys R (Γ × Γ') (I × J) C} (v : Φ.Valid) (w : Ψ.Valid) (u : Θ.Valid) (μ : A →ₗ[R] B →ₗ[R] C)
    (act : ∀ γ, Θ.act γ = Prod.map (Φ.act γ.1) (Ψ.act γ.2)) (eqv : ∀ γ a b, Θ.ρ γ (μ a b) = μ (Φ.ρ γ.1 a) (Ψ.ρ γ.2 b))
    (h : ∀ r, r ≠ [] → ∃ E : Φ.Stalk (r.map Prod.fst) ⊗[R] Ψ.Stalk (r.map Prod.snd) ≃ₗ[R] Θ.Stalk r,
      ∀ (a : Φ.sub (r.map Prod.fst)) (b : Ψ.sub (r.map Prod.snd)), ∃ m : μ a b ∈ Θ.sub r,
        E (Submodule.Quotient.mk a ⊗ₜ Submodule.Quotient.mk b) = Submodule.Quotient.mk ⟨_, m⟩) :
    Univ Φ Ψ (diag I J) fun x a b => Θ.of x.l (μ a b) := by
  choose E sub hE using fun x : NonemptySimplex (I × J) => h x.l x.ne
  have m {x : NonemptySimplex (I × J)} {a b} (ha : a ∈ Φ.sub ((diag I J).p x)) (hb : b ∈ Ψ.sub ((diag I J).q x)) : μ a b ∈ Θ.sub x.l := sub x ⟨a, ha⟩ ⟨b, hb⟩
  have ind (x : NonemptySimplex (I × J)) {P : C → Prop} (null : ∀ c ∈ Θ.sub x.l, c ∈ Θ.null x.l → P c)
      (gen : ∀ a ∈ Φ.sub ((diag I J).p x), ∀ b ∈ Ψ.sub ((diag I J).q x), P (μ a b))
      (add : ∀ c ∈ Θ.sub x.l, ∀ c' ∈ Θ.sub x.l, P c → P c' → P (c + c')) : ∀ c ∈ Θ.sub x.l, P c := fun c hc => by
    have k (z) : ∃ c : Θ.sub x.l, E x z = Submodule.Quotient.mk c ∧ P c := by
      induction z with
      | zero => exact ⟨0, map_zero _, null 0 (zero_mem _) (zero_mem _)⟩
      | tmul a b => obtain ⟨a⟩ := a; obtain ⟨b⟩ := b; exact ⟨_, hE x a b, gen a a.2 b b.2⟩
      | add y z a b =>
        obtain ⟨a, e, p⟩ := a; obtain ⟨b, e', q⟩ := b
        exact ⟨a + b, by rw [map_add, e, e']; rfl, add a a.2 b b.2 p q⟩
    obtain ⟨c', e, p⟩ := k ((E x).symm (Submodule.Quotient.mk ⟨c, hc⟩))
    rw [LinearEquiv.apply_symm_apply, Submodule.Quotient.eq] at e
    simpa using add _ (sub_mem hc c'.2) _ c'.2 (null _ (sub_mem hc c'.2) e) p
  have co := Θ.isCo_of
  refine ⟨⟨fun x b hb => ⟨fun a ha c hc => ?_, fun r a ha => ?_⟩, fun x a ha => ⟨fun b hb c hc => ?_, fun r b hb => ?_⟩,
    fun x a ha b hb n => ?_, fun γ γ' x a ha b hb => ?_⟩, u.isDifferentialGraded₂, fun N _ _ β k => ?_, fun _ _ _ => Sys.of_mem rfl, fun n P k z hz => ?_,
    fun x a ha b hb => ?_⟩
  · simpa using (co.lin _).add _ (m ha hb) _ (m hc hb)
  · simpa using (co.lin _).smul r _ (m ha hb)
  · simpa using (co.lin _).add _ (m ha hb) _ (m ha hc)
  · simpa using (co.lin _).smul r _ (m ha hb)
  · have : (Submodule.Quotient.mk ⟨a, ha⟩ : Φ.Stalk (x.l.map Prod.fst)) = 0 ∨ (Submodule.Quotient.mk ⟨b, hb⟩ : Ψ.Stalk (x.l.map Prod.snd)) = 0 :=
      n.imp (fun n => (Submodule.Quotient.mk_eq_zero _).2 n) fun n => (Submodule.Quotient.mk_eq_zero _).2 n
    have := (Submodule.Quotient.mk_eq_zero _).1 ((hE x ⟨a, ha⟩ ⟨b, hb⟩).symm.trans (by rcases this with n | n <;> rw [n] <;> simp))
    exact Sys.of_null this
  · simpa [act, eqv] using co.inv (γ, γ') _ _ (m ha hb) (u.sub_act _ _ _ (m ha hb))
  · have ex (x : NonemptySimplex (I × J)) : ∃ η : C → N, LinOn (Θ.sub x.l) η ∧ (∀ c ∈ Θ.sub x.l, c ∈ Θ.null x.l → η c = 0) ∧
        ∀ a ∈ Φ.sub ((diag I J).p x), ∀ b ∈ Ψ.sub ((diag I J).q x), η (μ a b) = β x a b := by
      let f : Φ.sub (x.l.map Prod.fst) →ₗ[R] Ψ.sub (x.l.map Prod.snd) →ₗ[R] N := .mk₂ R (fun a b => β x a b)
        (fun a c b => (k.left x b b.2).add a a.2 c c.2) (fun r a b => (k.left x b b.2).smul r a a.2)
        (fun a b c => (k.right x a a.2).add b b.2 c c.2) (fun r a b => (k.right x a a.2).smul r b b.2)
      let L : Θ.Stalk x.l →ₗ[R] N := TensorProduct.lift (f.liftQ₂ ((Φ.null (x.l.map Prod.fst)).comap (Φ.sub (x.l.map Prod.fst)).subtype)
        ((Ψ.null (x.l.map Prod.snd)).comap (Ψ.sub (x.l.map Prod.snd)).subtype) (fun a n => LinearMap.ext fun b => k.null x a a.2 b b.2 (.inl n))
        fun b n => LinearMap.ext fun a => k.null x a a.2 b b.2 (.inr n)) ∘ₗ (E x).symm.toLinearMap
      refine ⟨fun c => if h : c ∈ Θ.sub x.l then L (Submodule.Quotient.mk ⟨c, h⟩) else 0, ⟨fun a ha b hb => ?_, fun r a ha => ?_⟩,
        fun c hc n => ?_, fun a ha b hb => ?_⟩ <;> beta_reduce
      · rw [dif_pos ha, dif_pos hb, dif_pos (add_mem ha hb), ← map_add]; rfl
      · rw [dif_pos ha, dif_pos (Submodule.smul_mem _ r ha), ← map_smul]; rfl
      · rw [dif_pos hc, ← L.map_zero]; exact congrArg L ((Submodule.Quotient.mk_eq_zero _).2 n)
      · rw [dif_pos (m ha hb), ← hE x ⟨a, ha⟩ ⟨b, hb⟩]
        simp only [L, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
        rfl
    choose η lin null gen using ex
    refine (exists_desc Θ η lin null fun γ x => ind x (fun c hc n => ?_) (fun a ha b hb => ?_) fun a ha b hb p q => ?_).imp
      fun f hf x a ha b hb => (hf x _ (m ha hb)).trans (gen x a ha b hb)
    · exact (null (x.map _) _ (u.sub_act γ _ _ hc) (u.null_act γ _ _ n)).trans (null x c hc n).symm
    · rw [gen x a ha b hb, eqv, act, gen _ _ (by simpa [Function.comp_def] using v.sub_act γ.1 _ _ ha) _
        (by simpa [Function.comp_def] using w.sub_act γ.2 _ _ hb)]
      exact k.inv γ.1 γ.2 x a ha b hb
    · rw [(u.lin γ).map_add, (lin x).add a ha b hb, (lin (x.map _)).add _ (u.sub_act γ _ _ ha) _ (u.sub_act γ _ _ hb), p, q]
  · refine Sys.mem_of_deg (AddMonoidHom.id Θ.Ch) (fun s c hc l => ?_) hz
    rcases s with _ | ⟨x, s⟩
    · simp
    refine ind ⟨x, s⟩ (P := fun c => Θ.of (NonemptySimplex.l ⟨x, s⟩) c ∈ P) (fun c _ n => by simp [Sys.of_null n]) (k _ (by simpa [simplex] using l))
      (fun a ha b hb => ?_) c hc
    rw [(co.lin _).add a ha b hb]
    exact add_mem
  · simp [u.d_of (m ha hb), simplex, map_cob, ev_b₁ (Θ.of · (μ a b))]

end KunnethModels

theorem Sys.kunneth {Θ : Sys R (Γ × Γ') (I × J) C} (v : Φ.Valid) (w : Ψ.Valid) (u : Θ.Valid) (μ : A →ₗ[R] B →ₗ[R] C)
    (act : ∀ γ, Θ.act γ = Prod.map (Φ.act γ.1) (Ψ.act γ.2)) (eqv : ∀ γ a b, Θ.ρ γ (μ a b) = μ (Φ.ρ γ.1 a) (Ψ.ρ γ.2 b))
    (h : ∀ r, r ≠ [] → ∃ E : Φ.Stalk (r.map Prod.fst) ⊗[R] Ψ.Stalk (r.map Prod.snd) ≃ₗ[R] Θ.Stalk r,
      ∀ (a : Φ.sub (r.map Prod.fst)) (b : Ψ.sub (r.map Prod.snd)), ∃ m : μ a b ∈ Θ.sub r,
        E (Submodule.Quotient.mk a ⊗ₜ Submodule.Quotient.mk b) = Submodule.Quotient.mk ⟨_, m⟩) :
    ∃ F : Φ.Ch ⊗[R] Ψ.Ch →ₗ[R] Θ.Ch, IsEquiv R 0 F ∧
      ∀ s t, ∀ a ∈ Φ.sub s, ∀ b ∈ Ψ.sub t, F (Φ.of s a ⊗ₜ Ψ.of t b) = ez (Θ.of · (μ a b)) s t := by
  obtain ⟨F, e, hF⟩ := (KunnethModels.chain_eilenbergZilber I J).isEquiv v w (KunnethModels.chain_alexanderWhitney I J) (KunnethModels.univ_pair v w) (KunnethModels.univ_diag v w u μ act eqv h)
  refine ⟨F, e, fun s t a ha b hb => ?_⟩
  rcases s with _ | ⟨x, s⟩
  · simp
  rcases t with _ | ⟨y, t⟩
  · simp
  refine (hF (⟨x, s⟩, ⟨y, t⟩) a ha b hb).trans ?_
  simp only [map_eilenbergZilber₂, ev_b₁ (Θ.of · (μ a b)), Sys.of_nil, smul_zero, sub_zero]
  rfl

end ArtinAllFields.Ch
