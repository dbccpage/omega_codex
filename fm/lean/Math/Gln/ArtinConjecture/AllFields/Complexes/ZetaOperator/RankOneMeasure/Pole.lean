import Gln.ArtinConjecture.AllFields.Complexes.ZetaOperator.RankOneMeasure.TopClass
import Gln.ArtinConjecture.AllFields.Complexes.ZetaOperator.RankOneMeasure.Sinnott
noncomputable section
open scoped Classical
open Function
namespace ArtinAllFields.Zeta.RankOneMeasure
open Ch Ch.Cut
variable {Γ J : Type} [Group Γ] {𝔉 : Fib Γ J}

section
variable {Λ M N U : Type} [CommRing Λ] [AddCommGroup M] [Module Λ M] [AddCommGroup N] [Module Λ N] (χ : Γ →* Λ)

variable (M) in
def mulRep : Representation ℤ Γ M := (DistribMulAction.toModuleEnd ℤ M).comp χ

theorem eqv_mulRep (ψ : M →ₗ[Λ] N) : Eqv (mulRep M χ) (mulRep N χ) id ψ.toAddMonoidHom := fun γ a => ψ.map_smul (χ γ) a

def cm (ψ : M →ₗ[Λ] N) : C 𝔉 (mulRep M χ) →+ C 𝔉 (mulRep N χ) := mp _ _ _ _ id ψ.toAddMonoidHom

@[simp] theorem cm_gen (ψ : M →ₗ[Λ] N) (s a) : cm χ ψ (gen 𝔉 _ s a) = gen 𝔉 _ s (ψ a) := (eqv_mulRep χ ψ).gen

theorem d_cm (v : 𝔉.Valid) (ψ : M →ₗ[Λ] N) (x : C 𝔉 _) : d (cm χ ψ x) = cm χ ψ (d x) := (Mor.refl 𝔉).comm (eqv_mulRep χ ψ) v v x

instance : SMul Λ (C 𝔉 (mulRep M χ)) := ⟨fun r => cm χ (LinearMap.lsmul Λ M r)⟩

theorem smul_eq_cm (r : Λ) (x : C 𝔉 (mulRep M χ)) : r • x = cm χ (LinearMap.lsmul Λ M r) x := rfl

instance : Module Λ (C 𝔉 (mulRep M χ)) := .ofMinimalAxioms (fun _ => map_add (cm χ _))
  (fun r s x => by simp only [smul_eq_cm]; induction x using C.ind <;> simp_all; abel)
  (fun r s x => by simp only [smul_eq_cm]; induction x using C.ind <;> simp_all [smul_smul, mul_comm])
  fun x => by simp only [smul_eq_cm]; induction x using C.ind <;> simp_all

@[simp] theorem smul_gen (r : Λ) (s a) : r • gen 𝔉 (mulRep M χ) s a = gen 𝔉 _ s (r • a) := cm_gen ..

variable (𝔉) in
structure IsUniv (D : ℕ) (c : List J → M) : Prop where
  nil : c [] = 0
  bd : ∀ s, 𝔉.bd s → c s = 0
  inv : ∀ γ s, χ γ • c (List.map (𝔉.act γ) s) = c s
  closed : ∀ s, cob c s = 0
  lift : ∀ (W : Type) [AddCommGroup W] (η : List J → Λ → W), IsInvariantCochain₄ 𝔉 (mulRep Λ χ) η → (∀ s a, cob (η · a) s = 0) →
    ∃ j : M →+ W, ∀ s a, j (a • c s) = if s.length = D + 1 then η s a else 0
  ind : ∀ P : M → Prop, (∀ s (a : Λ), P (a • c s)) → (∀ x y, P x → P y → P (x + y)) → ∀ x, P x
  flat : ∀ (U : Type) [Fintype U] (r : U → Λ), ExactAt (C 𝔉 (mulRep (_ ⧸ LinearMap.range (.toSpanSingleton Λ _ r)) χ)) (D + 1) →
    ∀ 𝔠 : Ideal Λ, (∀ a, (∀ u, r u * a = 0) → a ∈ 𝔠) → ∀ x : M, (∀ u, r u • x = 0) → x ∈ (𝔠 • ⊤ : Submodule Λ M)

theorem exists_univ (v : 𝔉.Valid) (ok : ∀ s, 𝔉.ok s) (D : ℕ) :
    ∃ (X : Type) (_ : AddCommGroup X) (_ : Module Λ X) (c : List J → X), IsUniv 𝔉 χ D c := by
  have ps (r : Λ) (x : C 𝔉 (mulRep Λ χ)) : pr D (r • x) = r • pr D x := (Mor.refl 𝔉).pr (eqv_mulRep χ _) x
  obtain ⟨X, _, _, q, sur, ker⟩ : ∃ (X : Type) (_ : AddCommGroup X) (_ : Module Λ X) (q : C 𝔉 (mulRep Λ χ) →ₗ[Λ] X), Surjective q ∧
      ∀ x, q x = 0 ↔ ∃ y, d y = pr D x :=
    let B : Submodule Λ (C 𝔉 (mulRep Λ χ)) := ⟨(d.range.comap (pr D)).toAddSubmonoid, fun r x ⟨y, e⟩ =>
      ⟨r • y, by rw [ps, ← e]; exact d_cm χ v _ _⟩⟩
    ⟨_, _, _, B.mkQ, B.mkQ_surjective, fun _ => Submodule.Quotient.mk_eq_zero B⟩
  have qd (y) : q (d y) = 0 := (ker _).2 ⟨_, (proj_d v y).symm⟩
  have qg (s) (a : Λ) : a • q (gen 𝔉 _ s 1) = q (gen 𝔉 _ s a) := by rw [← q.map_smul, smul_gen, smul_eq_mul, mul_one]
  refine ⟨X, _, ‹_›, fun s => q (gen 𝔉 _ s 1), by simp, fun s h => by simp [gen_bd h], fun γ s => ?_, fun s => ?_, ?_, ?_, ?_⟩
  · rw [← q.map_smul, smul_gen]; exact congrArg q (gen_act v γ s 1)
  · rw [← ArtinSoluble.Z.K.map_cob, ← d_gen v (ok s), qd]
  · intro W _ η co cl
    obtain ⟨j, e⟩ := co.exists
    have jd (y) : j (d y) = 0 := by
      induction y using C.ind with
      | zero => simp
      | add x y a b => simp [a, b]
      | gen s a => simp only [d_gen v (ok s), ArtinSoluble.Z.K.map_cob, e _ (ok _), cl]
    refine ⟨q.toAddMonoidHom.liftOfSurjective sur ⟨j.comp (pr D), fun x h => ?_⟩, fun s a => ?_⟩
    · obtain ⟨y, e⟩ := (ker x).1 h; simp [← e, jd]
    · rw [qg]
      refine (q.toAddMonoidHom.liftOfRightInverse_comp_apply _ _ _ _).trans ?_
      simp only [AddMonoidHom.comp_apply, pr_gen_eq_ite, apply_ite j, e _ (ok _), map_zero]
      exact if_congr (by omega) rfl rfl
  · refine fun P h add => sur.forall.2 fun x => ?_
    induction x using C.ind with
    | zero => simpa using h [] 0
    | add x y a b => rw [map_add]; exact add _ _ a b
    | gen s a => rw [← qg]; exact h s a
  refine fun U _ r ex 𝔠 h𝔠 => sur.forall.2 fun x h => ?_
  let ψ := LinearMap.toSpanSingleton Λ _ r
  let π := (LinearMap.range ψ).mkQ
  choose y hy using fun u => (ker (r u • x)).1 (by rw [q.map_smul, h])
  have e1 (x : C 𝔉 (mulRep Λ χ)) : cm χ ψ x = ∑ u, cm χ (LinearMap.single Λ (fun _ => Λ) u) (r u • x) := by
    induction x using C.ind with
    | zero => simp
    | add x y a b => simp [a, b, Finset.sum_add_distrib]
    | gen s a => simp only [smul_gen, cm_gen, ← map_sum]; congr 1; ext u; simp [ψ, mul_comm]
  have e2 (x : C 𝔉 (mulRep Λ χ)) : cm χ π (cm χ ψ x) = 0 := by
    induction x using C.ind with
    | zero => simp
    | add x y a b => simp [a, b]
    | gen s a => rw [cm_gen, cm_gen, show π (ψ a) = 0 from (Submodule.Quotient.mk_eq_zero _).2 ⟨a, rfl⟩, map_zero]
  have e3 (x) : x ∈ (cm (𝔉 := 𝔉) χ π).range := by
    induction x using C.ind with
    | zero => exact zero_mem _
    | add x y a b => exact add_mem a b
    | gen s a => obtain ⟨a, rfl⟩ := Submodule.mkQ_surjective _ a; exact ⟨_, cm_gen χ π s a⟩
  have e4 : d (∑ u, cm χ (LinearMap.single Λ (fun _ => Λ) u) (y u)) = cm χ ψ (pr D x) := by simp only [map_sum, d_cm χ v, hy, ps, e1]
  obtain ⟨w, deg, hw⟩ := exists_deg v (e4.symm ▸ (Mor.refl 𝔉).mem (eqv_mulRep χ ψ) (proj_mem₂ x) :
    d (∑ u, cm χ (LinearMap.single Λ (fun _ => Λ) u) (y u)) ∈ DifferentialGrading.X D)
  rw [e4] at hw
  obtain ⟨w', e⟩ := ex (cm χ π w) ((Mor.refl 𝔉).mem (eqv_mulRep χ π) deg) (by rw [d_cm χ v, hw, e2])
  obtain ⟨w', rfl⟩ := e3 w'
  obtain ⟨b, hb⟩ : w - d w' ∈ (cm χ ψ).range := (Mor.refl 𝔉).ker (eqv_mulRep χ π) v v _ (fun s a _ h => by rw [gen_bd h]; exact zero_mem _)
    (fun s a h => by obtain ⟨a, rfl⟩ := (Submodule.Quotient.mk_eq_zero _).1 h; exact ⟨_, cm_gen χ ψ s a⟩)
    (show cm χ π _ = 0 by rw [map_sub, ← d_cm χ v, e, sub_self])
  have : q (pr D x - d b) ∈ (𝔠 • ⊤ : Submodule Λ X) := (Mor.refl 𝔉).ker (eqv_mulRep χ ψ) v v (Submodule.comap q (𝔠 • ⊤)).toAddSubgroup
    (fun s a _ h => by rw [gen_bd h]; exact zero_mem _)
    (fun s a h => show q _ ∈ (𝔠 • ⊤ : Submodule Λ X) by
      rw [← qg]; exact Submodule.smul_mem_smul (h𝔠 a fun u => (mul_comm _ _).trans (congrFun h u)) trivial)
    (show cm χ ψ _ = 0 by rw [map_sub, ← d_cm χ v, hb, map_sub, dd v, hw]; simp)
  have e5 := (ker (pr D x - x)).2 ⟨0, by simp [proj_eq_self_of_mem_grading (proj_mem₂ x)]⟩
  rw [map_sub, sub_eq_zero] at e5
  rwa [map_sub, qd, sub_zero, e5] at this
end

open MonoidAlgebra
variable {R G V 𝒜 : Type} [CommRing R] [CommGroup G] [Fintype V] {D : ℕ} {α : Γ →* Equiv.Perm 𝒜} {good : Set 𝒜} {f : List 𝒜 → List J → ℤ}
  {ι : Γ →* G} {ℓ : G → 𝒜} (hf : 𝔉.IsFund D α good f) (h : IsCocompactLabelling α good (translationAction₂ ι) ℓ)
include hf h

theorem exactAt_coker (r : V → MonoidAlgebra R G) (c : ∀ u a, r u ∈ cutCommutant R {g | ℓ g = a}) :
    ExactAt (C 𝔉 (mulRep (_ ⧸ LinearMap.range (.toSpanSingleton (MonoidAlgebra R G) _ r)) ((of R G).comp ι))) (D + 1) := by
  let N := LinearMap.range (.toSpanSingleton (MonoidAlgebra R G) _ r)
  obtain ⟨cut, e⟩ : ∃ cut : 𝒜 → _ ⧸ N →+ _ ⧸ N, ∀ a w, cut a (N.mkQ w) = N.mkQ fun u => cutTo R {g | ℓ g = a} (w u) := by
    refine ⟨fun a => QuotientAddGroup.map N.toAddSubgroup N.toAddSubgroup ((cutTo R {g | ℓ g = a}).compLeft V) ?_, fun _ _ => rfl⟩
    rintro _ ⟨x, rfl⟩
    exact ⟨cutTo R {g | ℓ g = a} x, funext fun u => by simpa [mul_comm] using (c u a x).symm⟩
  refine exactAt_graded hf _ cut (fun γ a => N.mkQ_surjective.forall.2 fun w => ?_) (N.mkQ_surjective.forall.2 fun w => ?_) (by omega)
  · rw [e]
    refine (e _ (of R G (ι γ) • w)).trans (congrArg N.mkQ (funext fun u => cutTo_mul (fun x => ?_) (w u)))
    rw [Set.mem_setOf, ← translationAction_apply, h.eqv]; simp
  have L := fs_lin good fun _ => AddMonoidHom.id (_ ⧸ N)
  let A : AddSubmonoid (V → MonoidAlgebra R G) :=
    { carrier := {w | (cut · (N.mkQ w)) ∈ fs _ good ∧ ∑ᶠ a, cut a (N.mkQ w) = N.mkQ w}
      zero_mem' := by simp only [Set.mem_setOf, map_zero, finsum_zero, and_true]; exact zero_mem _
      add_mem' a b := by
        simp only [Set.mem_setOf, map_add]
        exact ⟨add_mem a.1 b.1, (L.add _ a.1 _ b.1).trans (congrArg₂ _ a.2 b.2)⟩ }
  change w ∈ A
  rw [← Finset.univ_sum_single w]
  refine sum_mem fun u _ => ?_
  induction w u using MonoidAlgebra.induction_linear with
  | zero => rw [Pi.single_zero]; exact zero_mem _
  | add x y a b => rw [Pi.single_add]; exact add_mem a b
  | single g b =>
    have z (a) (n : a ≠ ℓ g) : cut a (N.mkQ (Pi.single u (single g b))) = 0 := by
      rw [e, ← N.mkQ.map_zero]; exact congrArg _ (funext fun i => by by_cases e : i = u <;> simp [e, n.symm])
    have s : support (cut · (N.mkQ (Pi.single u (single g b)))) ⊆ {ℓ g} := support_subset_iff'.2 z
    refine ⟨⟨(Set.finite_singleton _).subset s, s.trans (by simp [h.mem])⟩, ?_⟩
    rw [finsum_eq_single _ _ z, e]
    exact congrArg _ (funext fun i => by by_cases e : i = u <;> simp [e])

theorem pole (ok : ∀ s, 𝔉.ok s) (I : V → Subgroup G) [∀ v, Fintype (I v)] (ϖ : V → G)
    (ind : ∀ v, ∃ q : G →* G, ∀ w, ∀ u ∈ I w, q u = if w = v then u else 1) (lat : ∀ v, ∀ u ∈ I v, ∀ g, ℓ (u * g) = ℓ g)
    (η : Finset V → G → List J → R) (co : ∀ T, IsCoc 𝔉 (translationAction₂ ι) (η T)) (h1 : ∀ T, ∀ v ∈ T, ∀ u ∈ I v, ∀ g t, η T (u * g) t = η T g t)
    (h2 : ∀ T, ∀ v ∉ T, ∀ g t, ∑ u : I v, η T (u.1 * g) t = η (insert v T) g t - η (insert v T) (ϖ v * g) t)
    (la : G → R) (inv : ∀ γ g, la (ι γ * g) = la g)
    (kill : ∀ k : V → G, (∀ v, k v ∈ I v ∨ k v = ϖ v) → ∀ g, ∑ T : Finset V, (-1 : ℤ) ^ T.card • la (g / ∏ v ∈ T, k v) = 0) :
    (top 𝔉 f ℓ fun g t => la g * η ∅ g t) = 0 := by
  have F := hf.toIsFam
  obtain ⟨X, _, _, c, u⟩ := exists_univ ((of R G).comp ι) hf.valid ok D
  choose j hj using fun T => u.lift R (fun s => linearExtension₂ R (η T · s))
    ⟨fun a => by simp [(co T).nil, linearExtension₂, Finsupp.linearCombination_apply],
      fun _ _ => map_add _, fun s _ b a => by simp [(co T).bd _ s b, linearExtension₂, Finsupp.linearCombination_apply],
      fun s _ γ a => by
        change linearExtension₂ R _ (single (ι γ) 1 * a) = _
        induction a using MonoidAlgebra.induction_linear with
        | zero => simp
        | add x y a b => simp only [mul_add, map_add, a, b]
        | single g r => simp [← (co T).inv γ g s]⟩
    fun s a => by simp [linearExtension₂, Finsupp.linearCombination_apply, Finsupp.sum, ArtinSoluble.Z.K.cob_sum, ArtinSoluble.Z.K.cob_mul, (co T).closed]
  have mv (k : G) : single k (1 : R) • (top 𝔉 f ℓ fun g t => single g (la g) • c t) = top 𝔉 f ℓ fun g t => single g (la (g / k)) • c t := by
    refine (h.map_top F (DistribSMul.toAddMonoidHom X (single k (1 : R))) _).trans (Eq.trans ?_ (h.top_mul F ?_ k))
    · simp [smul_smul, mul_comm]
    · refine ⟨by simp [u.nil], by simp +contextual [u.bd], fun γ g t => ?_, by simp [ArtinSoluble.Z.K.cob_smul, u.closed]⟩
      rw [← u.inv γ t, translationAction_apply, mul_div_assoc, inv, smul_smul]; simp [mul_comm]
  have := sinnott_vanishing (fun v (u : I v) => 1 - single u.1 (1 : R)) (fun v => nrm R (I v)) (fun v => 1 - single (ϖ v) 1) (fun v => mul_nrm R _)
    (fun T => ?flat) j (fun T v m i => ?j1) (fun T v m => ?j2) (x := top 𝔉 f ℓ fun g t => single g (la g) • c t) fun T i => ?kill
  · rw [← this, h.map_top F]
    exact h.top_congr F fun g t l => by simp [hj, l]
  case flat =>
    refine u.flat _ _ (exactAt_coker hf h _ fun i a => prod_mem fun v _ => ?_) _ (mem_annIdeal R I ind T)
    have c (u : I v) : single u.1 1 ∈ cutCommutant R {g | ℓ g = a} := cutTo_mul (by simp [lat v u u.2])
    split_ifs
    exacts [sum_mem fun u _ => c u, sub_mem (one_mem _) (c _)]
  case j1 =>
    refine u.ind _ (fun s a => ?_) (by simp +contextual)
    rw [smul_smul, hj, ite_eq_right_iff]
    intro _
    induction a using MonoidAlgebra.induction_linear with
    | zero => simp
    | add x y a b => simp only [mul_add, map_add, a, b, add_zero]
    | single g r => simp [sub_mul, h1 T v m i i.2]
  case j2 =>
    refine u.ind _ (fun s a => ?_) (by simp +contextual)
    rw [smul_smul, smul_smul, hj, hj]
    refine if_congr .rfl ?_ rfl
    induction a using MonoidAlgebra.induction_linear with
    | zero => simp
    | add x y a b => simp only [mul_add, map_add, a, b]
    | single g r => simp [sub_mul, nrm, Finset.sum_mul, ← Finset.mul_sum, h2 T v m, mul_sub]
  case kill =>
    let k (v) : G := if v ∈ T then ϖ v else i v
    have : (∏ v, if v ∈ T then 1 - single (ϖ v) (1 : R) else 1 - single (i v).1 1) =
        ∑ A : Finset V, (-1 : ℤ) ^ A.card • of R G (∏ v ∈ A, k v) := by
      rw [Finset.prod_congr rfl (g := fun v => 1 + -of R G (k v)) fun v _ => by by_cases m : v ∈ T <;> simp [k, m, sub_eq_add_neg],
        Finset.prod_one_add, Finset.powerset_univ]
      simp only [Finset.prod_neg, map_prod, zsmul_eq_mul, Int.cast_pow, Int.cast_neg, Int.cast_one]
    have z (g) := congrArg (singleAddHom g) (kill k (fun v => by by_cases m : v ∈ T <;> simp [k, m]) g)
    simp only [map_sum, map_zsmul, map_zero] at z
    simp only [singleAddHom_apply] at z
    have sm (n : ℤ) (η : G → List J → X) : n • top 𝔉 f ℓ η = top 𝔉 f ℓ fun g t => n • η g t := h.map_top F (zsmulAddGroupHom n) _
    simp only [this, Finset.sum_smul, smul_assoc, of_apply, mv, sm, ← h.top_sum F]
    simp only [← smul_assoc, ← Finset.sum_smul, z, zero_smul, top_zero]

end ArtinAllFields.Zeta.RankOneMeasure
