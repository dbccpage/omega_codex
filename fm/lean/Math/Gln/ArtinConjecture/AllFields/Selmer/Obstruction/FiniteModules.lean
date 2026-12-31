import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Duality.LimitFields

namespace ArtinAllFields.AppS.SelmerObstruction
open ArtinSoluble DiscreteCohomology Dual Function
variable {p n : ℕ} [Fact p.Prime] {K : LimitField p} {S : Set (Place p)} {R M I X : Type} [Ring R] [AddCommGroup M] [Module R M]
  [AddCommGroup I] [AddCommGroup X] {ρ : Representation R K.toSubgroup M} {ξ : Representation ℤ K.toSubgroup I}

variable (n S ρ) in
structure Good : Prop where
  finite : Finite M
  smooth : Smooth ρ
  tors : ∀ m : M, p ^ n • m = 0
  unram : ∀ w ∉ S, TrivialOn ρ w.I

omit [Fact p.Prime] in
theorem Good.isFin (h : Good n S ρ) : IsFin p ρ := ⟨h.finite, h.smooth, n, h.tors⟩

omit [Fact p.Prime] in
theorem Good.prod (a : Good n S ρ) (b : Good n S ξ) :
    ∃ τ : Representation ℤ K.toSubgroup (M × I), Good n S τ ∧ ∀ g x, τ g x = (ρ g x.1, ξ g x.2) := by
  have := a.finite; have := b.finite
  refine ⟨{ toFun g := ((ρ g).toAddMonoidHom.prodMap (ξ g).toAddMonoidHom).toIntLinearMap
            map_one' := LinearMap.ext fun x => by simp [Prod.map]
            map_mul' _ _ := LinearMap.ext fun x => by simp [Prod.map] },
    ⟨inferInstance, fun x => ?_, fun x => Prod.ext (a.tors _) (b.tors _), fun w hw g hg x => Prod.ext (a.unram w hw g hg _) (b.unram w hw g hg _)⟩, fun _ _ => rfl⟩
  obtain ⟨U, hU⟩ := a.smooth x.1
  obtain ⟨V, hV⟩ := b.smooth x.2
  exact ⟨U ⊓ V, fun g h => Prod.ext (hU g h.1) (hV g h.2)⟩

omit [Fact p.Prime] in
theorem Good.coker (a : Good n S ξ) (f : M →+ I) (e : ∀ g m, f (ρ g m) = ξ g (f m)) :
    ∃ (Q : Type) (_ : AddCommGroup Q) (κ : Representation ℤ K.toSubgroup Q) (π : I →+ Q),
      Good n S κ ∧ (∀ g m, π (ξ g m) = κ g (π m)) ∧ Exact f π ∧ Surjective π := by
  have := a.finite
  let N := LinearMap.range f.toIntLinearMap
  have s := N.mkQ_surjective
  exact ⟨I ⧸ N, inferInstance, ξ.quotient N (by rintro g _ ⟨m, rfl⟩; exact ⟨_, e g m⟩), N.mkQ.toAddMonoidHom,
    ⟨.of_surjective _ s, s.forall.2 fun x => (a.smooth x).imp fun U h g hg => congrArg N.mkQ (h g hg),
      s.forall.2 fun x => congrArg N.mkQ (a.tors x), fun w hw g hg => s.forall.2 fun x => congrArg N.mkQ (a.unram w hw g hg x)⟩,
    fun _ _ => rfl, fun _ => Submodule.Quotient.mk_eq_zero N, s⟩

theorem Good.efface (h : Good n S ρ) (hS : IsLevel K S) {c} (hc : c ∈ Z2 ρ ⊤) (hl : ∀ w ∉ S, Unram2 ⊤ w c) :
    ∃ (I : Type) (_ : AddCommGroup I) (ξ : Representation ℤ K.toSubgroup I) (j : M →+ I) (r : I →+ M) (u : K.toSubgroup → I),
      Good n S ξ ∧ (∀ g m, j (ρ g m) = ξ g (j m)) ∧ (∀ m, r (j m) = m) ∧ SmoothOn ⊤ u ∧
      (∀ w ∉ S, ∀ a g : K.toSubgroup, (g : 𝔾 p) ∈ w.I → u (a * g) = u a) ∧ ∀ a b, j (c a b) = ξ a (u b) - u (a * b) + u a := by
  have := h.finite
  let F (a : K.toSubgroup) := (ρ a, c a, (c · a))
  let N : Subgroup K.toSubgroup :=
    { carrier := {g | ∀ a, F (a * g) = F a}
      one_mem' a := by rw [mul_one]
      mul_mem' x y a := by rw [← mul_assoc, y, x]
      inv_mem' {g} x a := by rw [← x, inv_mul_cancel_right] }
  have mem {g} (x : ∀ m, ρ g m = m) (y : ∀ a b, c (a * g) b = c a b ∧ c a (b * g) = c a b) : g ∈ N := fun a =>
    Prod.ext (LinearMap.ext fun m => by simp [F, x]) (Prod.ext (funext fun b => (y a b).1) (funext fun b => (y b a).2))
  obtain ⟨U, hU⟩ : ∃ U : OpenNormalSubgroup (𝔾 p), ∀ g : K.toSubgroup, ↑g ∈ U → g ∈ N := by
    obtain ⟨U, hU⟩ := h.smooth.trivialOn
    obtain ⟨V, hV⟩ := hc.1
    exact ⟨U ⊓ V, fun g hg => mem (hU g hg.1) fun a b => ⟨by simpa using hV a b g 1 trivial trivial trivial trivial hg.2 V.one_mem,
      by simpa using hV a b 1 g trivial trivial trivial trivial V.one_mem hg.2⟩⟩
  obtain ⟨Δ, _, _, φ, s, φs, sφ, φU, φI⟩ : ∃ (Δ : Type) (_ : Group Δ) (_ : Finite Δ) (φ : K.toSubgroup →* Δ) (s : Δ → K.toSubgroup), Surjective φ ∧
      (∀ a, F (s (φ a)) = F a) ∧ (∀ g : K.toSubgroup, ↑g ∈ U → φ g = 1) ∧ ∀ w ∉ S, ∀ g : K.toSubgroup, ↑g ∈ w.I → φ g = 1 := by
    have le : U.toSubgroup.subgroupOf K.toSubgroup ≤ N.normalCore := Subgroup.normal_le_normalCore.2 hU
    have : U.toSubgroup.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
    have := Subgroup.finiteIndex_of_le le
    refine ⟨_ ⧸ N.normalCore, inferInstance, inferInstance, QuotientGroup.mk' _, Quotient.out, QuotientGroup.mk_surjective, fun a => ?_,
      fun g hg => (QuotientGroup.eq_one_iff _).2 (le hg), fun w hw g hg => (QuotientGroup.eq_one_iff _).2 fun b => ?_⟩
    · obtain ⟨g, e⟩ := QuotientGroup.mk_out_eq_mul N.normalCore a
      exact (congrArg F e).trans (N.normalCore_le g.2 a)
    have o : (b : 𝔾 p) • w ∉ S := fun o => hw (by simpa using hS.stable _ (inv_mem b.2) _ o)
    have i : ((b * g * b⁻¹ : K.toSubgroup) : 𝔾 p) ∈ ((b : 𝔾 p) • w).I := Place.conj_mem_I_smul.2 hg
    exact mem (h.unram _ o _ i) fun x y => hl _ o x y _ trivial trivial i
  have e₁ (a) : ρ (s (φ a)) = ρ a := congr($(sφ a).1)
  have e₂ (a) : c (s (φ a)) = c a := congr($(sφ a).2.1)
  have e₃ {g} (e : φ g = 1) (a x) : c x (a * g) = c x a := by
    have := sφ (a * g)
    rw [map_mul, e, mul_one, sφ] at this
    exact congr($(this.symm).2.2 x)
  refine ⟨Δ → M, inferInstance, ⟨⟨fun g => LinearMap.funLeft ℤ M (· * φ g), by ext; simp⟩, fun _ _ => by ext; simp [mul_assoc]⟩,
    .mk' (fun m x => ρ (s x) m) fun _ _ => by ext; simp, Pi.evalAddMonoidHom _ (φ 1), fun a x => c (s x) a,
    ⟨inferInstance, fun _ => ⟨U, fun g hg => by ext; simp [φU g hg]⟩, fun _ => funext fun _ => h.tors _, fun w hw g hg _ => by ext; simp [φI w hw g hg]⟩,
    fun g m => funext (φs.forall.2 fun x => ?_), fun m => ?_, ⟨U, fun a g _ _ hg => funext fun _ => e₃ (φU g hg) _ _⟩,
    fun w hw a g hg => funext fun _ => e₃ (φI w hw g hg) _ _, fun a b => funext (φs.forall.2 fun x => ?_)⟩
  · change ρ (s (φ x)) (ρ g m) = ρ (s (φ x * φ g)) m
    rw [← map_mul φ, e₁, e₁, map_mul]; rfl
  · change ρ (s (φ 1)) m = m
    rw [e₁, map_one]; rfl
  change ρ (s (φ x)) (c a b) = c (s (φ x * φ a)) b - c (s (φ x)) (a * b) + c (s (φ x)) a
  rw [← map_mul φ, e₁, e₂, e₂]
  linear_combination (norm := abel) -hc.2 x a b trivial trivial trivial

end ArtinAllFields.AppS.SelmerObstruction
