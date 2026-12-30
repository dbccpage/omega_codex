import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Representations.OperatorNets
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Cochains.Continuity

open Function

namespace ArtinSoluble

open Net

variable {A G I X Y : Type} [CommRing A] [AddCommGroup X] [Module A X] [AddCommGroup Y] [Module A Y]

theorem Model.map_eqn {a : G → X → X} {a' : G → Y → Y} (f : X →ₗ[A] Y) (hf : ∀ g x, f (a g x) = a' g (f x)) (b : I → X)
    (l : List (ℤ × G × I)) :
    f (l.map fun q => q.1 • a q.2.1 (b q.2.2)).sum = (l.map fun q => q.1 • a' q.2.1 (f (b q.2.2))).sum := by
  induction l <;> simp_all

variable [TopologicalSpace G] {e : Eqns G I}

theorem Net.Eqns.Sol.map {a : G → X → X} {a' : G → Y → Y} {b : I → X} (h : e.Sol A a b) (f : X →ₗ[A] Y)
    (hf : ∀ g x, f (a g x) = a' g (f x)) : e.Sol A a' fun t => f (b t) :=
  ⟨fun l hl => by rw [← Model.map_eqn f hf, h.1 l hl, map_zero], fun γ hγ => (h.2 γ hγ).map f⟩

theorem Net.Eqns.Sol.comap [IsNoetherianRing A] {a : G → X → X} {a' : G → Y → Y} {b : I → X} (f : X →ₗ[A] Y)
    (hi : Injective f) (h : e.Sol A a' fun t => f (b t)) (hf : ∀ g x, f (a g x) = a' g (f x)) : e.Sol A a b :=
  ⟨fun l hl => hi (by rw [Model.map_eqn f hf, h.1 l hl, map_zero]), fun γ hγ => (h.2 γ hγ).of_injective f hi⟩

variable [Group G] {p : ℕ} {H : Subgroup G}

theorem Net.Stage.Mod.mono {s t : Stage H} {π : Representation ℤ G X} (h : s.Mod p π) (hst : s ≤ t) : t.Mod p π :=
  ⟨h.finite, fun x => by obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le hst.1; rw [hj, pow_add, mul_smul, h.torsion],
    fun g hg => h.trivial g (hst.2 g hg)⟩

theorem Net.Stage.eventually_ge (s : Stage H) : ∀ᶠ t in stages H, s ≤ t := Ultrafilter.of_le _ (Filter.eventually_ge_atTop s)

namespace Model

variable [Fact p.Prime]

theorem exists_form [Nontrivial X] {k : ℕ} (hX : ∀ x : X, p ^ k • x = 0) : ∃ φ : X →+ ZMod p, φ ≠ 0 := by
  by_contra! h
  have : Surjective fun x : X => p • x := fun x => by
    have : ModN.mkQ p x = 0 := (Module.forall_dual_apply_eq_zero_iff (ZMod p) _).1 fun φ =>
      DFunLike.congr_fun (h (φ.toAddMonoidHom.comp (ModN.mkQ p))) x
    simpa using (Submodule.Quotient.mk_eq_zero _).1 this
  obtain ⟨x, hx⟩ := exists_ne (0 : X)
  obtain ⟨y, rfl⟩ := this.iterate k x
  exact hx (by rw [smul_iterate]; exact hX y)

theorem exists_invariant_form [Nontrivial X] {s : Stage H} {π : Representation ℤ G X} (h : s.Mod p π) (N : Subgroup G)
    (hN : ∀ g ∈ N, ∃ k : ℕ, g ^ p ^ k ∈ s.U) : ∃ φ : X →+ ZMod p, φ ≠ 0 ∧ ∀ g ∈ N, ∀ x, φ (π g x) = φ x := by
  have := h.finite
  have : Finite (X →+ ZMod p) := DFunLike.finite _
  obtain ⟨σ, hσ⟩ : ∃ σ : G →* Equiv.Perm (X →+ ZMod p), ∀ g φ x, σ g φ x = φ (π g⁻¹ x) :=
    ⟨MonoidHom.mk' (fun g => ⟨fun φ => φ.comp (π g⁻¹).toAddMonoidHom, fun φ => φ.comp (π g).toAddMonoidHom,
      fun φ => by ext; simp, fun φ => by ext; simp⟩) fun a b => by ext; simp, fun _ _ _ => rfl⟩
  have hP : IsPGroup p (N.map σ) := by
    rintro ⟨_, g, hg, rfl⟩
    obtain ⟨k, hk⟩ := hN g hg
    exact ⟨k, by ext φ x; simp [← map_pow, hσ, h.trivial _ (inv_mem hk)]⟩
  obtain ⟨ψ, hψ⟩ := exists_form h.torsion
  have hd : p ∣ Nat.card (X →+ ZMod p) :=
    (addOrderOf_eq_prime (p := p) (by ext; simp) hψ).symm.dvd.trans (addOrderOf_dvd_natCard ψ)
  obtain ⟨φ, h1, h2⟩ := hP.exists_fixed_point_of_prime_dvd_card_of_fixed_point _ hd (a := 0) (by
    rintro ⟨_, g, hg, rfl⟩
    ext x; exact hσ g 0 x)
  refine ⟨φ, h2.symm, fun g hg x => ?_⟩
  have : σ g⁻¹ φ = φ := h1 ⟨_, g⁻¹, N.inv_mem hg, rfl⟩
  simpa only [hσ, inv_inv] using DFunLike.congr_fun this x

theorem exists_determining [IsTopologicalGroup G] [CompactSpace G] (e : Eqns G I) (hH : QuotientIsVirtuallyProP p H)
    (hf : ∀ (s : Stage H) (X : Type) [AddCommGroup X] (π : Representation ℤ G X), s.Mod p π →
      {b | e.Sol ℤ (fun g => π g) b}.Finite) :
    ∃ T : Finset I, ∀ (s : Stage H) (X : Type) [AddCommGroup X] (π : Representation ℤ G X), s.Mod p π →
      ∀ b, e.Sol ℤ (fun g => π g) b → (∀ t ∈ T, b t = 0) → b = 0 := by
  obtain ⟨N, hHN, hN⟩ := hH
  obtain ⟨τ, hτ⟩ : ∃ τ : Representation ℤ G (G ⧸ N.toSubgroup → ZMod p), ∀ g f y, τ g f y = f (y * g) :=
    ⟨⟨⟨fun g => LinearMap.funLeft ℤ _ (· * (g : G ⧸ N.toSubgroup)), LinearMap.ext fun f => by ext; simp⟩,
      fun a b => LinearMap.ext fun f => by ext; simp [mul_assoc]⟩, fun _ _ _ => rfl⟩
  have fin := hf ⟨1, N, hHN⟩ _ τ ⟨inferInstance, fun f => by ext; simp, fun g hg f => by
    ext; rw [hτ, (QuotientGroup.eq_one_iff g).2 hg, mul_one]⟩
  obtain ⟨T, hT⟩ := ((Filter.eventually_all_finite (l := Filter.atTop) fin
      (p := fun b (T : Finset I) => (∀ t ∈ T, b t = 0) → b = 0)).2 fun b _ => by
    by_cases h : b = 0
    · exact .of_forall fun _ _ => h
    · obtain ⟨t, ht⟩ := Function.ne_iff.1 h
      exact (Filter.eventually_ge_atTop {t}).mono fun T a c => (ht (c t (a (by simp)))).elim).exists
  refine ⟨T, fun s X => ?_⟩
  induction hc : Nat.card X using Nat.strong_induction_on generalizing X with | _ c ih
  intro _ π h b hb h0
  have := h.finite
  obtain _ | _ := subsingleton_or_nontrivial X
  · exact Subsingleton.elim _ _
  obtain ⟨φ, h1, h2⟩ := exists_invariant_form h N.toSubgroup (hN _ s.le)
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : X →ₗ[ℤ] G ⧸ N.toSubgroup → ZMod p, ∀ x (g : G), Φ x g = φ (π g x) := by
    refine ⟨LinearMap.pi fun y => φ.toIntLinearMap ∘ₗ π y.out, fun x g => ?_⟩
    simpa [div_eq_mul_inv] using h2 _ (QuotientGroup.eq_iff_div_mem.1 (QuotientGroup.out_eq' (g : G ⧸ N.toSubgroup))) (π g x)
  have eq : ∀ g x, Φ (π g x) = τ g (Φ x) := fun g x => funext <| QuotientGroup.forall_mk.2 fun y => by
    rw [hτ, ← QuotientGroup.mk_mul, hΦ, hΦ, map_mul]; rfl
  have z := hT (fun t => Φ (b t)) (hb.map Φ eq) fun t ht => by simp [h0 t ht]
  obtain ⟨x, hx⟩ := DFunLike.ne_iff.1 h1
  have lt : Nat.card (LinearMap.ker Φ) < c := hc ▸ Finite.card_subtype_lt (x := x) fun (a : Φ x = 0) =>
    hx (by simpa [a] using (hΦ x 1).symm)
  have := ih _ lt (LinearMap.ker Φ) rfl (π.subrepresentation _ fun g x (a : Φ x = 0) => by simp [eq, a])
    ⟨inferInstance, fun x => Subtype.ext (h.torsion x), fun g hg x => Subtype.ext (h.trivial g hg x)⟩
    (fun t => ⟨b t, congrFun z t⟩) (.comap (LinearMap.ker Φ).subtype Subtype.val_injective hb fun _ _ => rfl)
    fun t ht => Subtype.ext (h0 t ht)
  exact funext fun t => congrArg Subtype.val (congrFun this t)

end Model

end ArtinSoluble
