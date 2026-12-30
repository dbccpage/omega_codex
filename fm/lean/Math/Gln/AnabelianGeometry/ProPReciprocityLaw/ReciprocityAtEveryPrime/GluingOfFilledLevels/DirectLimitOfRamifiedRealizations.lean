import Gln.AnabelianGeometry.ProPReciprocityLaw.ReciprocityAtEveryPrime.GluingOfFilledLevels.RamifiedCovers

set_option autoImplicit false

noncomputable section

namespace MainClauses.AnabelianReciprocity.ProP.Dyadic.Gluing

open Filter Topology MulAction Forms.Rigidity Descent

open AnabelianReciprocityLaw (Extension)

variable {p : ℕ} {K Γ : Type} [Field K] [Group Γ] {X : Extension K}

theorem exists_action {E : Type} [Field E] (f : Γ → E →+* E) (one : ∀ y, f 1 y = y)
    (mul : ∀ a b y, f (a * b) y = f a (f b y)) : ∃ ρ : Γ →* E ≃+* E, ∀ e y, ρ e y = f e y :=
  ⟨.mk' (fun e => { f e with
      invFun := f e⁻¹
      left_inv := fun y => (mul ..).symm.trans (by simp [one])
      right_inv := fun y => (mul ..).symm.trans (by simp [one]) }) fun a b => RingEquiv.ext (mul a b), fun _ _ => rfl⟩

theorem exists_union (E : ℕ → Type) [∀ i, Field (E i)] (ρ : ∀ i, Γ →* E i ≃+* E i) (φ : ∀ i, E i →+* E (i + 1))
    (hφ : ∀ i e y, φ i (ρ i e y) = ρ (i + 1) e (φ i y)) :
    ∃ (Ω : Type) (_ : Field Ω) (act : Γ →* Ω ≃+* Ω) (ψ : ∀ i, E i →+* Ω), (∀ i y, ψ (i + 1) (φ i y) = ψ i y) ∧
      (∀ y, ∀ᶠ i in atTop, ∃ z, ψ i z = y) ∧ ∀ i e y, act e (ψ i y) = ψ i (ρ i e y) := by
  obtain ⟨f, self, succ⟩ : ∃ f : ∀ i j, i ≤ j → E i →+* E j, (∀ i, f i i le_rfl = .id _) ∧
      ∀ i j (h : i ≤ j), f i (j + 1) (h.trans j.le_succ) = (φ j).comp (f i j h) :=
    ⟨fun i _ h => Nat.leRecOn (C := fun j => E i →+* E j) h (φ _).comp (.id _), fun _ => Nat.leRecOn_self _,
      fun _ _ h => Nat.leRecOn_succ h _⟩
  have : DirectedSystem E (f · · ·) := ⟨fun i y => by simp [self], fun l j i h h' y => by
    induction l, h' using Nat.le_induction with
    | base => simp [self]
    | succ l h' ih => simp [succ _ _ h', succ _ _ (h.trans h'), ih]⟩
  have equivariant (i j) (h : i ≤ j) (e y) : ρ j e (f i j h y) = f i j h (ρ i e y) := by
    induction j, h using Nat.le_induction with
    | base => simp [self]
    | succ j h ih => simp [succ _ _ h, ← hφ, ih]
  let ψ := Ring.DirectLimit.of E (f · · ·)
  have step (i j h y) : ψ j (f i j h y) = ψ i y := Ring.DirectLimit.of_f (f := (f · · ·)) h y
  have onto (y) : ∃ i z, ψ i z = y := Ring.DirectLimit.exists_of y
  have lift (e) : ∃ g : _ →+* _, ∀ i y, g (ψ i y) = ψ i (ρ i e y) :=
    ⟨Ring.DirectLimit.lift _ _ _ (fun i => (ψ i).comp (ρ i e).toRingHom) fun i j h y => by simp [equivariant, step],
      fun _ _ => Ring.DirectLimit.lift_of ..⟩
  choose g hg using lift
  have one (y) : g 1 y = y := by
    obtain ⟨i, z, rfl⟩ := onto y
    simp [hg]
  have mul (a b y) : g (a * b) y = g a (g b y) := by
    obtain ⟨i, z, rfl⟩ := onto y
    simp [hg]
  have next (i y) : ψ (i + 1) (φ i y) = ψ i y := by simpa [succ i i le_rfl, self] using step i (i + 1) i.le_succ y
  let field := Field.DirectLimit.field E f
  obtain ⟨act, h⟩ := exists_action g one mul
  refine ⟨_, field, act, ψ, next, fun y => ?_, fun i e y => (h ..).trans (hg ..)⟩
  obtain ⟨i, z, rfl⟩ := onto y
  exact eventually_atTop.2 ⟨i, fun j h => ⟨_, step i j h z⟩⟩

section

variable {k G Ω : Type} [Field k] [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [Field Ω] [Algebra k Ω]
  [MulSemiringAction G Ω] {Z : ℕ → RamifiedCover p k G} {ψ : ∀ i, (Z i).E →ₐ[k] Ω}
  (union : ∀ y, ∀ᶠ i in atTop, ∃ z, ψ i z = y)

include union

theorem isLevel_union {H : ℕ → Subgroup G} (antitone : Antitone H) {φ : ∀ i, (Z i).E →ₐ[k] (Z (i + 1)).E}
    (level : ∀ i, IsLevel (H i) (φ i)) (next : ∀ i y, ψ (i + 1) (φ i y) = ψ i y)
    (deck : ∀ i (γ : G) z, ψ i (γ • z) = γ • ψ i z) (i : ℕ) : IsLevel (H i) (ψ i) := by
  refine ⟨fun y => ?_, deck i, fun y => ⟨?_, fun hy => ?_⟩⟩
  · obtain ⟨i, z, rfl⟩ := (union y).exists
    exact Subgroup.isOpen_mono (fun γ hγ => (deck i γ z).symm.trans (congrArg _ hγ)) ((Z i).isOpen z)
  · rintro ⟨z, rfl⟩ γ hγ
    rw [← deck, (level i).smul_eq hγ]
  obtain ⟨j, le, mem⟩ := ((eventually_ge_atTop i).and (union y)).exists
  induction j, le using Nat.le_induction with
  | base => exact mem
  | succ j le ih =>
    obtain ⟨z, rfl⟩ := mem
    obtain ⟨x, rfl⟩ := ((level j).mem_range z).2 fun γ hγ => (ψ _).injective ((deck ..).trans (hy γ (antitone le hγ)))
    exact ih ⟨x, (next j x).symm⟩

omit [IsTopologicalGroup G] in
theorem smulCommClass_union (deck : ∀ i (γ : G) z, ψ i (γ • z) = γ • ψ i z) : SMulCommClass G k Ω := ⟨fun γ c y => by
  obtain ⟨i, z, rfl⟩ := (union y).exists
  rw [← map_smul, ← deck, smul_comm, map_smul, deck]⟩

omit [IsTopologicalGroup G] [MulSemiringAction G Ω] in
theorem exists_root_union [NeZero p] (f : Ω) (hf : ∀ w : Place k Ω, ∃ u, w.ring.valuation f = w.ring.valuation u ^ p) :
    ∃ u, f = u ^ p := by
  obtain ⟨i, ⟨z, rfl⟩, hz⟩ := ((union f).and (eventually_valuation_eq_pow (S := fun i => .range (ψ i)) union hf)).exists
  obtain ⟨u, rfl⟩ := (Z i).exists_root z fun v => by
    obtain ⟨w, hw⟩ := Place.exists_over (ψ i) v
    obtain ⟨_, ⟨u, rfl⟩, hu⟩ := hz w
    exact ⟨u, (valuation_eq_pow_iff hw z u).2 hu⟩
  exact ⟨ψ i u, map_pow (ψ i) u p⟩

end

namespace RamifiedRealization

def IsLevelOf (R R' : RamifiedRealization p X) (H : Subgroup X.Δ) : Prop :=
  ∃ φ : R.E →ₐ[AlgebraicClosure K] R'.E, IsLevel H φ ∧ ∀ e y, φ (R.act e y) = R'.act e (φ y)

theorem exists_isLevelOf (R : RamifiedRealization p X) {H : Subgroup X.E} (normal : H.Normal)
    {Z : RamifiedCover p (AlgebraicClosure K) X.Δ} {φ : Z.E →ₐ[AlgebraicClosure K] R.E} (h : IsLevel (H.subgroupOf X.Δ) φ) :
    ∃ R' : RamifiedRealization p X, R'.toRamifiedCover = Z ∧ R'.IsLevelOf R (H.subgroupOf X.Δ) := by
  have inj : Function.Injective φ := φ.injective
  have restrict (e) : ∃ f : Z.E →+* Z.E, ∀ z, φ (f z) = R.act e (φ z) :=
    let _ := φ.toRingHom.toAlgebra
    Models.exists_comp_eq ((R.act e).toRingHom.comp φ.toRingHom) fun z => (h.mem_range _).2 fun γ hγ => by
      simpa [← R.act_coe] using congrArg (R.act e)
        ((h.mem_range _).1 ⟨z, rfl⟩ (MulAut.conjNormal e⁻¹ γ) (normal.conj_mem _ hγ e⁻¹))
  choose f hf using restrict
  obtain ⟨ρ, hρ⟩ := exists_action f (fun z => inj (by simp [hf])) fun a b z => inj (by simp [hf])
  replace hρ (e z) : φ (ρ e z) = R.act e (φ z) := by rw [hρ, hf]
  exact ⟨⟨Z, ρ, fun δ z => inj (by rw [hρ, R.act_coe, h.map_smul]), fun e c => inj (by simp [hρ, R.act_algebraMap]),
    fun z => (R.eventually_act_eq (φ z)).mono fun e he => inj ((hρ e z).trans he)⟩, rfl, φ, h, hρ⟩

theorem IsLevelOf.congr {R R' S : RamifiedRealization p X} {H : Subgroup X.Δ} (h : R'.IsLevelOf S H)
    (ε : R.E ≃ₐ[AlgebraicClosure K] R'.E) (hε : ∀ e y, ε (R.act e y) = R'.act e (ε y)) : R.IsLevelOf S H := by
  obtain ⟨φ, h, hφ⟩ := h
  have act (e y) : φ (ε (R.act e y)) = S.act e (φ (ε y)) := by rw [hε, hφ]
  exact ⟨φ.comp ε.toAlgHom, ⟨h.isOpen, fun γ y => by simpa [act_coe] using act γ y,
    fun y => (ε.surjective.exists (p := fun z => φ z = y)).symm.trans (h.mem_range y)⟩, act⟩

theorem exists_limit [NeZero p] {R : ℕ → RamifiedRealization p X} {H : ℕ → Subgroup X.Δ} (antitone : Antitone H)
    (small : ∀ U : OpenSubgroup X.Δ, ∃ i, H i ≤ U) (h : ∀ i, (R i).IsLevelOf (R (i + 1)) (H i)) :
    ∃ S : RamifiedRealization p X, ∀ i, (R i).IsLevelOf S (H i) := by
  choose φ level hφ using h
  obtain ⟨Ω, _, _, act, ψ, next, union, hψ⟩ : ∃ (Ω : Type) (_ : Field Ω) (_ : Algebra (AlgebraicClosure K) Ω)
      (act : X.E →* Ω ≃+* Ω) (ψ : ∀ i, (R i).E →ₐ[AlgebraicClosure K] Ω), (∀ i y, ψ (i + 1) (φ i y) = ψ i y) ∧
      (∀ y, ∀ᶠ i in atTop, ∃ z, ψ i z = y) ∧ ∀ i e y, act e (ψ i y) = ψ i ((R i).act e y) := by
    obtain ⟨Ω, _, act, ψ, h⟩ := exists_union (fun i => (R i).E) (fun i => (R i).act) (fun i => (φ i).toRingHom) hφ
    let algebra := ((ψ 0).comp (algebraMap (AlgebraicClosure K) _)).toAlgebra
    refine ⟨Ω, _, algebra, act, fun i => ⟨ψ i, fun c => ?_⟩, h⟩
    induction i with
    | zero => rfl
    | succ i ih => exact (congrArg (ψ (i + 1)) ((φ i).commutes c).symm).trans ((h.1 i _).trans ih)
  let _ : MulSemiringAction X.Δ Ω := .compHom Ω (act.comp X.Δ.subtype)
  have deck (i) (γ : X.Δ) (z) : ψ i (γ • z) = γ • ψ i z := (congrArg _ ((R i).act_coe γ z).symm).trans (hψ ..).symm
  have := smulCommClass_union (Z := fun i => (R i).toRamifiedCover) union deck
  have levels := isLevel_union (Z := fun i => (R i).toRamifiedCover) union antitone level next deck
  have const (e c) : act e (algebraMap _ Ω c) = algebraMap _ Ω (X.proj e c) := by
    rw [← (ψ 0).commutes, hψ, (R 0).act_algebraMap, (ψ 0).commutes]
  have near (y : Ω) : ∀ᶠ e in 𝓝 1, act e y = y := by
    obtain ⟨i, z, rfl⟩ := (union y).exists
    exact ((R i).eventually_act_eq z).mono fun e he => by rw [hψ, he]
  exact ⟨⟨⟨Ω, (levels 0).isOpen, (levels 0).trdeg_eq.symm.trans (R 0).trdeg,
    fun U => (small U).elim fun i le => ((levels i).fg_iff (left_eq_sup.2 le)).1 ((R i).fg U),
    exists_root_union (Z := fun i => (R i).toRamifiedCover) union⟩, act, fun _ _ => rfl, const, near⟩,
    fun i => ⟨ψ i, levels i, fun e y => (hψ i e y).symm⟩⟩

end RamifiedRealization

end MainClauses.AnabelianReciprocity.ProP.Dyadic.Gluing
