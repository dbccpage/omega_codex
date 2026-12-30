import Gln.ArtinConjecture.AllFields.Complexes.ZetaOperator.TateEquivalence.TateComplex
import Gln.ArtinConjecture.AllFields.Chains.CapProduct
noncomputable section
open scoped Classical
open Function Filter
namespace ArtinAllFields.Zeta.Tate
open Ch Sys
variable {R Γ Γ' Δ Δ' Z I I' J A B M N : Type} [CommRing R] [Group Γ] [Group Γ'] [Group Δ] [Group Δ'] [Group Z] [AddCommGroup A] [Module R A]
  [AddCommGroup B] [Module R B] [AddCommGroup M] [AddCommGroup N] {Φ : Sys R Γ I A} {Ψ : Sys R Γ' J B} {f : Γ → Γ'} {π : I → J} {g : ℕ} {c : List I → A → B}

structure Ext (ι : Δ →* Γ) (q : Γ →* Z) : Prop where
  inj : Injective ι
  exact : ι.range = q.ker
  surj : Surjective q

variable {ι : Δ →* Γ} {q : Γ →* Z} {ι' : Δ' →* Γ'} {q' : Γ' →* Z}

variable (Φ ι) in
def pr : (Φ.res ι).Ch →ₗ[R] Φ.Ch := Sys.map _ _ id id

theorem isMap_res₂ : (Φ.res ι).IsMap Φ ι id id := ⟨fun _ _ => rfl, fun _ _ => ⟨by simp, by simp⟩, fun _ _ _ _ _ => rfl, by simp, by simp⟩

theorem descent_projection_of (s a) : pr Φ ι (of _ s a) = of _ s a := by
  by_cases m : a ∈ Φ.sub s
  · exact (isMap_res₂.map_of (Φ := Φ.res ι) m).trans (by simp)
  · rw [of_eq_zero (.inr (.inl m)), of_eq_zero (Φ := Φ.res ι) (.inr (.inl m)), map_zero]

theorem pr_surjective₃ : Surjective (pr Φ ι) := fun y => Ch.ind (P := (· ∈ LinearMap.range (pr Φ ι))) (fun s a _ => ⟨_, descent_projection_of s a⟩) (fun _ _ => add_mem) y

theorem Ext.cover (E : Ext ι q) (v : Φ.Valid) {t : Z} (gen : ∀ z, z ∈ Subgroup.zpowers t) : ∃ τ : Representation R Z (Φ.res ι).Ch,
    (∀ γ s a, τ (q γ) (of _ s a) = of _ (s.map (Φ.act γ)) (Φ.ρ γ a)) ∧ (∀ z, IsHom 0 (τ z)) ∧ (∀ y, pr Φ ι y = 0 ↔ ∃ x, τ t x - x = y) ∧
    (Infinite Z → ∀ x, τ t x = x → x = 0) ∧ ∀ [Fintype Z] x, (τ t x = x ↔ ∃ y, ∑ z, τ z y = x) ∧ (∑ z, τ z x = 0 ↔ pr Φ ι x = 0) := by
  obtain ⟨τ, h⟩ := v.exists_deck ι q E.inj E.exact E.surj
  obtain ⟨fr, hfr⟩ := v.exists_frame
  have τo (γ) := (h γ).2.2
  have mul (y z x) : τ y (τ z x) = τ (y * z) x := by simp
  have pτ (z x) : pr Φ ι (τ z x) = pr Φ ι x := by
    obtain ⟨γ, rfl⟩ := E.surj z
    exact Ch.ind (fun s a m => by rw [τo, descent_projection_of, descent_projection_of, v.of_act γ m]) (by simp +contextual) x
  have fix {x} (e : τ t x = x) (z) : τ z x = x := (τ.mem_invariants_iff_of_forall_mem_zpowers t gen x).2 e z
  have ker (y) : pr Φ ι y = 0 ↔ ∃ x, τ t x - x = y := by
    refine ⟨fun z => ?_, fun ⟨x, e⟩ => by simp [← e, pτ]⟩
    let K := LinearMap.range (τ t - 1)
    have inv (z x) : K.mkQ (τ z x) = K.mkQ x := by
      obtain ⟨j, rfl⟩ := gen z
      have p : Periodic (fun j : ℤ => K.mkQ (τ (t ^ j) x)) 1 := fun j => (Submodule.Quotient.eq K).2 ⟨τ (t ^ j) x, by rw [add_comm, zpow_one_add, ← mul]; rfl⟩
      simpa using p.int_mul_eq j
    have k := (Φ.res ι).isCo_of.post K.mkQ
    have co : Φ.IsCo fun s a => K.mkQ (of _ s a) := ⟨k.nil, k.lin, k.null, fun γ s a _ _ => by rw [← τo, inv]⟩
    have : Φ.desc _ ∘ₗ pr Φ ι = K.mkQ := hom_ext fun s _ a m => (congrArg _ (descent_projection_of s a)).trans (co.desc_of m)
    exact K.ker_mkQ.le (by rw [← this]; simp [z])
  have ex (D : Finset Z) : ∃ e : Module.End R (Φ.res ι).Ch, ∀ s, ∀ a ∈ Φ.sub s, e (of _ s a) = if q (fr s) ∈ D then of _ s a else 0 := by
    have w := v.res ι E.inj
    refine ⟨_, fun s a => IsCo.desc_of (η := fun s a => if q (fr s) ∈ D then (Φ.res ι).of s a else 0) (.of_comb w (by simp) fun s n γ r a b x k => ?_)⟩
    rw [(isCo_of _).comb w k (.refl _), show (Φ.res ι).act γ = Φ.act (ι γ) from rfl, hfr _ _ n, map_mul, map_inv, E.exact.le ⟨γ, rfl⟩, inv_one, mul_one]
    split_ifs <;> simp
  choose e eo using ex
  have eτ (D z) {s a} (n : s ≠ []) (m : a ∈ Φ.sub s) : e D (τ z (of _ s a)) = if q (fr s) / z ∈ D then τ z (of _ s a) else 0 := by
    obtain ⟨γ, rfl⟩ := E.surj z
    rw [τo, eo _ _ _ (v.sub_act γ s a m), hfr _ _ n, map_mul, map_inv, div_eq_mul_inv]
  refine ⟨τ, τo, E.surj.forall.2 fun γ => (h γ).2.1, ker, fun _ x => ?_, fun x => ?_⟩
  · have : ∀ᶠ D in atTop, e D x = x ∧ ∀ᶠ z in cofinite, e D (τ z x) = 0 := by
      induction x using Ch.ind' with
      | zero => simp
      | add _ _ a b => exact (a.and b).mono fun D ⟨a, b⟩ => ⟨by simp [a.1, b.1], (a.2.and b.2).mono (by simp +contextual)⟩
      | of s n a m =>
        exact (eventually_ge_atTop {q (fr s)}).mono fun D l => ⟨by rw [eo _ _ _ m, if_pos (Finset.singleton_subset_iff.1 l)],
          ((div_right_injective (b := q (fr s))).tendsto_cofinite.eventually D.eventually_cofinite_notMem).mono fun z k => by rw [eτ _ _ n m, if_neg k]⟩
    obtain ⟨D, a, b⟩ := this.exists
    exact fun k => b.exists.elim fun z h => by rwa [fix k, a] at h
  have one : ∑ z, τ z⁻¹ (e {1} (τ z x)) = x := by
    induction x using Ch.ind' with
    | zero => simp
    | add _ _ a b => simp only [map_add, Finset.sum_add_distrib, a, b]
    | of s n a m => simp [eτ _ _ n m, div_eq_one, apply_ite (τ _)]
  refine ⟨⟨fun k => ⟨e {1} x, ?_⟩, ?_⟩, fun k => ?_, fun k => ?_⟩
  · rw [← Equiv.sum_comp (Equiv.inv Z)]
    simpa [fix k] using one
  · rintro ⟨y, rfl⟩
    simp only [map_sum, mul]
    exact Equiv.sum_comp (Equiv.mulLeft t) (τ · y)
  · rw [← one, map_sum]
    simp only [pτ, ← map_sum, k, map_zero]
  · obtain ⟨y, rfl⟩ := (ker x).1 k
    simp only [map_sub, mul, Finset.sum_sub_distrib, sub_eq_zero]
    exact Equiv.sum_comp (Equiv.mulRight t) (τ · y)

theorem cocycle_res (h : Φ.IsCocycle Ψ f π g c) {ι : Δ → Γ} {ι' : Δ' → Γ'} (e : ∀ γ, ∃ γ', ι' γ' = f (ι γ)) :
    ∃ f₀, (∀ γ, ι' (f₀ γ) = f (ι γ)) ∧ (Φ.res ι).IsCocycle (Ψ.res ι') f₀ π g c := by
  choose f₀ e using e
  exact ⟨f₀, e, { h with act := fun γ => by simpa [res, e] using h.act (ι γ), eqv := fun γ => by simpa [res, e] using h.eqv (ι γ) }⟩

theorem coinv_exact (δ : M →+ M) (p : ℤ → M →+ M) (ex : ∀ x, δ x = 0 ↔ ∃ y, δ y = x) (δp : ∀ n x, δ (p n x) = p (n - 1) (δ x)) (lo : ∀ n < -1, ∀ x, p n x = 0)
    (S : Bool → M →+ M) (h : ∀ b x, δ (S b x) = S b (δ x) ∧ ∀ n, p n (S b x) = S b (p n x)) (fr : ∀ b x, S b x = 0 ↔ ∃ y, S (!b) y = x) (n : ℤ) :
    ∀ b x y, S b y = δ x → p n x ∈ (δ.coprod (S b)).range := by
  induction n using Int.strongRec (m := -1) with
  | lt n l => exact fun b x _ _ => lo n l x ▸ zero_mem _
  | ge n _ ih =>
    intro b x y e
    obtain ⟨z, k⟩ := (fr b (δ y)).1 (by rw [← (h b y).1, e]; exact (ex _).2 ⟨x, rfl⟩)
    obtain ⟨u, k⟩ := ih (n - 1) (by omega) _ y z k
    obtain ⟨w, k⟩ := (ex (p n x - S b u.1)).1 (by simp [δp, ← e, h, ← k, (fr b _).2 ⟨u.2, rfl⟩])
    exact ⟨(w, u.1), by simp [k]⟩

variable (h : Φ.IsCocycle Ψ f π g c) (v : Φ.Valid) (w : Ψ.Valid) (E : Ext ι q) (E' : Ext ι' q') (hq : ∀ γ, q' (f γ) = q γ)
include h v w E E' hq

theorem cap_res : let F := (Φ.res ι).cap (Ψ.res ι') π g c
    IsHom (-g) F ∧ (∀ x, Φ.cap Ψ π g c (pr Φ ι x) = pr Ψ ι' (F x)) ∧ ∀ (τ : Representation R Z (Φ.res ι).Ch) (τ' : Representation R Z (Ψ.res ι').Ch),
      (∀ γ s a, τ (q γ) (of _ s a) = of _ (s.map (Φ.act γ)) (Φ.ρ γ a)) → (∀ γ s a, τ' (q' γ) (of _ s a) = of _ (s.map (Ψ.act γ)) (Ψ.ρ γ a)) →
      ∀ z x, F (τ z x) = τ' z (F x) := by
  obtain ⟨_, -, k⟩ := cocycle_res h (ι := ι) (ι' := ι') fun γ => E'.exact.ge ((hq _).trans (E.exact.le ⟨γ, rfl⟩))
  have v' := v.res ι E.inj
  have w' := w.res ι' E'.inj
  refine ⟨k.isHom v' w', Ch.ind (fun s a m => by rw [k.cap_of v' w' m, descent_projection_of, descent_projection_of, h.cap_of v w m]) (by simp +contextual),
    fun τ τ' e e' => E.surj.forall.2 fun γ => Ch.ind (fun s a m => ?_) (by simp +contextual)⟩
  rw [e, k.cap_of v' w' m, k.cap_of v' w' (v.sub_act γ s a m), ← hq, e', List.length_map, ← List.map_take, ← List.map_drop, h.list_act]
  rcases CapAux.faces g s with z | ⟨-, l⟩
  · rw [z]; simp
  · rw [h.eqv γ _ l a (v.sub_anti (List.ne_nil_of_length_eq_add_one l) (List.drop_subset ..) m)]

variable [IsCyclic Z]

theorem of_infinite [Infinite Z] (P : Per R) (Q : IsQuasiIsomorphism (P.map ((Φ.res ι).cap (Ψ.res ι') π g c))) : IsQuasiIsomorphism (P.map (Φ.cap Ψ π g c)) := by
  obtain ⟨t, gen⟩ := IsCyclic.exists_generator (α := Z)
  obtain ⟨τ, o, hom, ker, inj, -⟩ := E.cover v gen
  obtain ⟨τ', o', hom', ker', inj', -⟩ := E'.cover w gen
  obtain ⟨hF, sq, eqv⟩ := cap_res h v w E E' hq
  have v' := v.res ι E.inj
  have w' := w.res ι' E'.inj
  have s : IsSES (τ t - 1) (pr Φ ι) := ⟨((hom t).sub .id).comm, (isMap_res₂.isHom v' v).comm,
    (injective_iff_map_eq_zero _).2 fun x z => inj ‹_› x (sub_eq_zero.1 z), pr_surjective₃, ker, v'.isDifferentialGraded₂.dd⟩
  have s' : IsSES (τ' t - 1) (pr Ψ ι') := ⟨((hom' t).sub .id).comm, (isMap_res₂.isHom w' w).comm,
    (injective_iff_map_eq_zero _).2 fun x z => inj' ‹_› x (sub_eq_zero.1 z), pr_surjective₃, ker', w'.isDifferentialGraded₂.dd⟩
  exact ((P.isSES_map s v'.isDifferentialGraded₂).five (P.isSES_map s' w'.isDifferentialGraded₂) (P.hom hF.comm) (P.hom hF.comm) (P.hom (h.isHom v w).comm)
    (fun x => by ext; simp [eqv τ τ' o o']) fun x => by ext; exact sq _).2.2 Q Q

theorem of_finite [Fintype Z] (Q : IsQuasiIsomorphism ((Φ.res ι).cap (Ψ.res ι') π g c)) : IsQuasiIsomorphism (Φ.cap Ψ π g c) := by
  obtain ⟨t, gen⟩ := IsCyclic.exists_generator (α := Z)
  obtain ⟨τ, o, hom, ker, -, fr⟩ := E.cover v gen
  obtain ⟨τ', o', hom', ker', -, fr'⟩ := E'.cover w gen
  obtain ⟨hF, sq, eqv⟩ := cap_res h v w E E' hq
  generalize (Φ.res ι).cap (Ψ.res ι') π g c = F at Q hF sq eqv
  have a := (v.res ι E.inj).isDifferentialGraded₂
  have b := (w.res ι' E'.inj).isDifferentialGraded₂
  have pa : IsHom 0 (pr Φ ι) := isMap_res₂.isHom (v.res ι E.inj) v
  have pb : IsHom 0 (pr Ψ ι') := isMap_res₂.isHom (w.res ι' E'.inj) w
  have co (x) : IsQuasiIsomorphism.cone (Φ.cap Ψ π g c) (Prod.map (pr Φ ι) (pr Ψ ι') x) = Prod.map (pr Φ ι) (pr Ψ ι') (IsQuasiIsomorphism.cone F x) := by simp [IsQuasiIsomorphism.cone, pa.comm, pb.comm, sq]
  refine (IsQuasiIsomorphism.iff_cone (h.isHom v w)).2 (((pr_surjective₃ (ι := ι)).prodMap (pr_surjective₃ (ι := ι'))).forall.2 fun x z => ?_)
  rw [co] at z
  obtain ⟨y, hy⟩ := (ker _).1 congr($(z).1)
  obtain ⟨y', hy'⟩ := (ker' _).1 congr($(z).2)
  have key (n) := coinv_exact (IsQuasiIsomorphism.cone F) (fun n => ((a.part n).prodMap (b.part (n - (g - 1)))).toAddMonoidHom)
    (fun x => ⟨(IsQuasiIsomorphism.iff_cone hF).1 Q x, fun ⟨y, e⟩ => by simp [← e, IsQuasiIsomorphism.cone, a.dd, b.dd, hF.comm]⟩)
    (fun n x => by simp [IsQuasiIsomorphism.cone, a.d_part, b.d_part, hF.deg.map_part a b, sub_sub, ← sub_eq_add_neg])
    (fun n l x => Prod.ext ((a.neg n (by omega)).le (a.part_mem _ _)) ((b.neg (n - (g - 1)) (by omega)).le (b.part_mem _ _)))
    (fun k => (if k then (τ t - 1).prodMap (τ' t - 1) else (∑ z, τ z).prodMap (∑ z, τ' z)).toAddMonoidHom)
    (fun k x => by cases k <;> simp [IsQuasiIsomorphism.cone, (hom _).comm, (hom' _).comm, eqv τ τ' o o', (hom _).deg.map_part a a, (hom' _).deg.map_part b b]; abel)
    (fun k x => by cases k <;> simp [Prod.ext_iff, sub_eq_zero, fr, fr', ker, ker']) n true x (y, y') (by simp [IsQuasiIsomorphism.cone, hy, hy'])
  have dec {M : Type} [AddCommGroup M] [Module R M] [DifferentialGrading M] (a : IsDifferentialGraded R M) (j : ℤ) : ∀ x, ∀ᶠ D in atTop, ∑ n ∈ D, a.part (n - j) x = x :=
    a.induct (fun n x m => (eventually_ge_atTop {n + j}).mono fun D l => by simp [a.part_apply _ m, eq_sub_iff_add_eq, Finset.singleton_subset_iff.1 l])
      fun _ _ a b => (a.and b).mono (by simp +contextual [Finset.sum_add_distrib])
  obtain ⟨D, d₁, d₂⟩ := ((dec a 0 x.1).and (dec b (g - 1) x.2)).exists
  obtain ⟨u, e⟩ := sum_mem (t := D) fun n _ => key n
  replace e : _ = x := e.trans (Prod.ext (by simpa [Prod.fst_sum] using d₁) (by simpa [Prod.snd_sum] using d₂))
  refine ⟨_, (co u.1).trans ?_⟩
  rw [← e]
  exact Prod.ext ((map_add ..).trans (add_eq_left.2 ((ker _).2 ⟨u.2.1, rfl⟩))).symm ((map_add ..).trans (add_eq_left.2 ((ker' _).2 ⟨u.2.2, rfl⟩))).symm

end ArtinAllFields.Zeta.Tate
