import Gln.ArtinConjecture.AllFields.EveryField.Operators.BlockPoles.Defs
noncomputable section
open scoped Classical
namespace ArtinAllFields.EF.Op.Th
open CategoryTheory _root_.ArtinAllFields.Cx Sh BlockPoles Function
variable {R A V W : Type} [CommRing R] [AddCommGroup A] [Module R A] [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]

def IsTelescope₂ (U : Module.End R A) (Φ : A →ₗ[R] V) : Prop :=
  ∃ (r : A →ₗ[R] A) (s : V →ₗ[R] A), (∀ a, r (a - U a) = a) ∧ (∀ v, Φ (s v) = v) ∧ ∀ a, r a - U (r a) + s (Φ a) = a

variable {U : Module.End R A} {Φ : A →ₗ[R] V}

theorem IsTelescope₂.of (inj : ∀ a, U a = a → a = 0) (inv : ∀ a, Φ (U a) = Φ a) (s : V →ₗ[R] A) (sec : ∀ v, Φ (s v) = v)
    (ex : ∀ a, a - s (Φ a) ∈ LinearMap.range (1 - U)) : IsTelescope₂ U Φ := by
  have i : Injective ⇑(1 - U) := (injective_iff_map_eq_zero _).2 fun a z => inj a (sub_eq_zero.1 z).symm
  choose r e using fun a => LinearMap.mem_range.1 (ex a)
  refine ⟨⟨⟨r, fun a b => i ?_⟩, fun c a => i ?_⟩, s, fun a => i ((e _).trans (by simp [inv])), sec, fun a => eq_sub_iff_add_eq.1 (e a)⟩
  · simp only [map_add, e]; abel
  · simp only [map_smul, e, smul_sub, RingHom.id_apply]

theorem IsTelescope₂.sub (h : IsTelescope₂ U Φ) {M : Submodule R A} (st : ∀ a ∈ M, U a ∈ M) (π : A →ₗ[R] M) (ret : ∀ m : M, π m = m)
    (big : ∀ a, ∃ n, (U ^ n) a ∈ M) : IsTelescope₂ (U.restrict st) (Φ ∘ₗ M.subtype) := by
  obtain ⟨r, s, e₁, e₂, e₃⟩ := h
  have inv (a) : Φ (U a) = Φ a := by
    have := e₃ (a - U a)
    rw [e₁, add_eq_left] at this
    exact (sub_eq_zero.1 (by simpa [e₂] using congrArg Φ this)).symm
  let D (n : ℕ) : A →ₗ[R] M := π ∘ₗ U ^ (n + 1) - U.restrict st ∘ₗ π ∘ₗ U ^ n
  have su {a n} (m : (U ^ n) a ∈ M) : support (D · a) ⊆ Finset.range n := support_subset_iff'.2 fun k l => by
    have m : (U ^ k) a ∈ M := Nat.le_induction m (fun k _ m => by rw [pow_succ']; exact st _ m) k (by simpa using l)
    ext; simp [D, pow_succ', ret ⟨_, m⟩, ret ⟨_, st _ m⟩]
  have fin (a) : (support (D · a)).Finite := (Finset.finite_toSet _).subset (su (big a).choose_spec)
  obtain ⟨t, ht⟩ : ∃ t : A →ₗ[R] M, ∀ a, Φ (t a) = Φ a := by
    refine ⟨π + ⟨⟨fun a => ∑ᶠ n, D n a, fun a b => by simp only [map_add, finsum_add_distrib (fin a) (fin b)]⟩,
      fun c a => by simp only [map_smul, smul_finsum' _ (fin a), RingHom.id_apply]⟩, fun a => ?_⟩
    obtain ⟨n, m⟩ := big a
    have this (k) : Φ (D k a) = Φ (π ((U ^ (k + 1)) a)) - Φ (π ((U ^ k) a)) := by simp [D, inv]
    change Φ ((π a).1 + (∑ᶠ n, D n a).1) = _
    simp only [finsum_eq_sum_of_support_subset _ (su m), Submodule.coe_sum, map_add, map_sum, this]
    rw [Finset.sum_range_sub fun k => Φ (π ((U ^ k) a)), ret ⟨_, m⟩]
    have this (n) : Φ ((U ^ n) a) = Φ a := by induction n with | zero => rfl | succ n ih => rw [pow_succ']; exact (inv _).trans ih
    simp [this]
  refine .of (fun a e => Subtype.ext ?_) (fun a => inv a) (t ∘ₗ s) (fun v => (ht _).trans (e₂ v)) fun a => ?_
  · have e : U a = a := congrArg Subtype.val e
    rw [← e₁ a, e]; simp
  suffices ∀ m : M, Φ m = 0 → m ∈ LinearMap.range (1 - U.restrict st) from this _ (by simp [ht, e₂])
  intro m z
  have e : r m - U (r m) = m := by simpa [z] using e₃ m
  have this (n) : r m - (U ^ n) (r m) ∈ M := by
    induction n with
    | zero => simp
    | succ n ih => simpa [pow_succ'] using add_mem (show r m - U (r m) ∈ M by rw [e]; exact m.2) (st _ ih)
  obtain ⟨n, k⟩ := big (r m)
  exact ⟨⟨r m, by simpa using add_mem (this n) k⟩, Subtype.ext e⟩

theorem isTelescope_forest {X Y : Type} (φ : X → X) (π : X → Y) (su : Surjective π) (inv : ∀ x, π (φ x) = π x)
    (conn : ∀ x y, π x = π y → ∃ a b, φ^[a] x = φ^[b] y) (ht : X → ℤ) (lt : ∀ x, ht x < ht (φ x)) :
    IsTelescope₂ (Finsupp.lmapDomain W R φ) (Finsupp.lmapDomain W R π) := by
  obtain ⟨s, hs⟩ := su.hasRightInverse
  refine .of (fun a (e : a.mapDomain φ = a) => by_contra fun n => ?_) (fun a => ?_) (Finsupp.lmapDomain W R s) (fun v => ?_) fun a => ?_
  · obtain ⟨x, m, mn⟩ := a.support.exists_min_image ht (Finsupp.support_nonempty_iff.2 n)
    rw [← e] at m
    obtain ⟨y, k, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support m)
    exact (mn y k).not_gt (lt y)
  · simp [← Finsupp.mapDomain_fun_comp, inv]
  · simp [← Finsupp.mapDomain_fun_comp, show ∀ y, π (s y) = y from hs]
  induction a using Finsupp.induction_linear with
  | zero => simp
  | add x y a b => simpa only [map_add, add_sub_add_comm] using add_mem a b
  | single x w =>
    have this (n x) : Finsupp.single x w - .single (φ^[n] x) w ∈ LinearMap.range (1 - Finsupp.lmapDomain W R φ) := by
      induction n generalizing x with
      | zero => simp
      | succ n ih => simpa using add_mem (LinearMap.mem_range_self _ (.single x w)) (ih (φ x))
    obtain ⟨a, b, e⟩ := conn x (s (π x)) (hs _).symm
    simpa [e] using sub_mem (this a x) (this b (s (π x)))

variable {p N : ℕ} {K : Type} [Field K] [NumberField K]

theorem at_of_surj {T} {V V' : Rep.{0} R (GA K N)} (g : V ⟶ V') (su : Surjective g.hom) (h : IsAt T V) : IsAt T V' :=
  ⟨su.forall.2 fun v => (h.1 v).mono fun x e => by rw [← Rep.hom_comm_apply, e],
    fun x => LinearMap.ext (su.forall.2 fun v => by rw [← Rep.hom_comm_apply, ← Rep.hom_comm_apply, h.2])⟩

theorem at_of_thick {V : Rep.{0} R (GA K N)} (h : Thick p V) : IsAt (wild p K) V := by
  induction h with
  | ind i => exact i.at_
  | ext f g S => exact S.mid
  | coker f g S => exact S.right
  | retract f g e _ ih => exact at_of_surj g (fun u => ⟨f.hom u, congr($(e).hom u)⟩) ih

variable {ρ : Representation R (GA K N) A} {ρ' : Representation R (GA K N) V}

theorem IsTelescope₂.thick (h : IsTelescope₂ U Φ) (hU : ∀ g a, U (ρ g a) = ρ g (U a)) (hΦ : ∀ g a, Φ (ρ g a) = ρ' g (Φ a)) (T : Thick p (.of ρ)) : Thick p (.of ρ') :=
  let g : Rep.of ρ ⟶ .of ρ' := Rep.ofHom ⟨Φ, fun g => LinearMap.ext (hΦ g)⟩
  .coker (Rep.ofHom ⟨1 - U, fun g => by ext; simp [hU]⟩) g
    ⟨at_of_thick T, at_of_thick T, at_of_surj g (let ⟨_, _, _, e, _⟩ := h; fun v => ⟨_, e v⟩) (at_of_thick T), h⟩ T T

theorem thick_congr (Φ : A →ₗ[R] V) (bij : Bijective Φ) (hΦ : ∀ g a, Φ (ρ g a) = ρ' g (Φ a)) : Thick p (.of ρ) ↔ Thick p (.of ρ') :=
  let e : Rep.of ρ ≅ .of ρ' := Rep.mkIso (.mk (.ofBijective Φ bij) fun g => LinearMap.ext (hΦ g))
  ⟨.retract _ _ e.inv_hom_id, .retract _ _ e.hom_inv_id⟩

end ArtinAllFields.EF.Op.Th
