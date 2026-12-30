import Gln.ArtinConjecture.AllFieldsProofs.EveryField.BlockStrata.Fibres.Main
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.BlockStrata.Fibres.SemilinearPower
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Classical
set_option linter.unusedSectionVars false
namespace ArtinAllFieldsProofs.StrataBlockAnnihilation
namespace UnipotentRadicalQuotient
open Function Set ArtinAllFields.Ch ArtinAllFields.Cx ArtinAllFields.Cx.FlagStrata ArtinAllFields.Cx.Ind ArtinAllFields.Ch.Sys ArtinAllFields.Ch.DifferentialGrading

section sys
variable {R Γ I A : Type} [CommRing R] [AddCommGroup A] [Module R A] {Φ : Sys R Γ I A}

theorem pow_of {q : Γ → Γ} {π : I → I} {f : A → A} (m : Φ.IsMap Φ q π f) (n : ℕ) {s : List I} (ne : s ≠ []) {a : A}
    (ha : a ∈ Φ.sub s) : f^[n] a ∈ Φ.sub (s.map π^[n]) ∧
      ((Φ.map Φ π f : Module.End R Φ.Ch) ^ n) (Φ.of s a) = Φ.of (s.map π^[n]) (f^[n] a) := by
  induction n with
  | zero => simpa using ha
  | succ n ih =>
    rw [pow_succ', Module.End.mul_apply, ih.2, m.map_of ih.1, iterate_succ_apply', iterate_succ', ← List.map_map]
    exact ⟨m.sub _ (by simpa using ne) _ ih.1, rfl⟩

theorem map_pow_eq {q q' : Γ → Γ} {π π' : I → I} {f f' : A → A} (m : Φ.IsMap Φ q π f) (m' : Φ.IsMap Φ q' π' f') (n : ℕ)
    (hπ : π' = π^[n]) (hf : f' = f^[n]) : Φ.map Φ π' f' = (Φ.map Φ π f : Module.End R Φ.Ch) ^ n :=
  hom_ext fun s ne a ha => by rw [m'.map_of ha, (pow_of m n ne ha).2, hπ, hf]

theorem smul_congr {p : ℕ} (hp : ∀ a : A, p • a = 0) {r r' t : R} (h : r = r' + p * t) (x : Φ.Ch) : r • x = r' • x := by
  have z : (p : R) • x = 0 := by
    induction x using Sys.Ch.ind with
    | of s a ha =>
      rw [← ((isCo_of Φ).lin s).smul _ _ ha, Nat.cast_smul_eq_nsmul, hp, of_zero]
    | add x y a b => rw [smul_add, a, b, add_zero]
  rw [h, add_smul, mul_comm, mul_smul, z, smul_zero, add_zero]

end sys

section fib
variable {R Q Δ I W : Type} [CommRing R] [AddCommGroup Q] [TopologicalSpace Q] [IsTopologicalAddGroup Q] [Group Δ] [MulAction Δ I]
  [AddCommGroup W] [Module R W] {Λ : AddSubgroup Q} {τ : Δ → Q}

theorem fibSub_comp (h : Q ≃ₜ Q) (hl : ∀ l ∈ Λ, ∀ x, ∃ l' ∈ Λ, h (x + l) = h x + l') {φ : Q → W} (m : φ ∈ fibSub R Λ W) :
    (fun x => φ (h x)) ∈ fibSub R Λ W := by
  obtain ⟨⟨a, b, -⟩, c⟩ := m
  refine ⟨⟨a.comp_continuous h.continuous, b.comp_homeomorph h, subset_univ _⟩, fun l m x => ?_⟩
  obtain ⟨l', m', e⟩ := hl l m x
  show φ (h (x + l)) = φ (h x)
  rw [e, c l' m']

theorem valid_fib (free : ∀ (γ : Δ) (i : I), γ • i = i → γ = 1) (mul : ∀ γ γ' : Δ, τ (γ * γ') = τ γ + τ γ') :
    (fib R I Λ τ W).Valid := by
  have one : τ 1 = 0 := by simpa using mul 1 1
  refine ⟨one_smul _, mul_smul, free, fun _ => ⟨fun _ _ => rfl, fun _ _ => rfl⟩, by simp [fib, one],
    fun γ γ' a => funext fun x => by simp [fib, mul, sub_sub], fun _ _ _ _ => le_rfl,
    fun _ _ _ _ => le_rfl, fun γ s a m => ?_, fun _ _ f (m : f = 0) => m ▸ rfl⟩
  exact fibSub_comp (Homeomorph.subRight (τ γ)) (fun l m x => ⟨l, m, by simp; abel⟩) m

theorem isMap_fib (D : Q ≃ₜ+ Q) (hΛ : Λ.map (D : Q →+ Q) = Λ) (b : Q) {π : I → I} {q : Δ → Δ}
    (hπ : ∀ (γ : Δ) (i : I), π (γ • i) = q γ • π i) (hq : ∀ γ, τ (q γ) = D (τ γ)) :
    (fib R I Λ τ W).IsMap (fib R I Λ τ W) q π fun φ x => φ (D.symm (x - b)) := by
  refine ⟨hπ, fun _ _ => ⟨fun _ _ _ _ => rfl, fun _ _ _ => rfl⟩, fun γ _ _ φ _ => funext fun x => ?_, fun s _ φ m => ?_,
    fun _ _ f _ (m : f = 0) => m ▸ rfl⟩
  · show φ (D.symm (x - b) - τ γ) = φ (D.symm (x - τ (q γ) - b))
    rw [hq, sub_right_comm, map_sub D.symm (x - b), D.symm_apply_apply]
  · refine fibSub_comp ((Homeomorph.subRight b).trans D.symm.toHomeomorph) (fun l m x => ?_) m
    rw [← hΛ] at m
    obtain ⟨l', m', rfl⟩ := m
    refine ⟨l', m', ?_⟩
    show D.symm (x + D l' - b) = D.symm (x - b) + l'
    rw [add_sub_right_comm, map_add, D.symm_apply_apply]

end fib

section frame
variable {R G Γ I W : Type} [CommRing R] [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {H : Subgroup G}
  [AddCommGroup W] [Module R W] {χ : H →* Rˣ} {U : ℕ → Subgroup G} {Z₀ Z : Set (G ⧸ H)} {𝒮 : Submodule R (G → W)}

def IsLeftStableCosetSet (Z : Set (G ⧸ H)) (g : G) : Prop := ∀ a : G, (↑(g⁻¹ * a) : G ⧸ H) ∈ Z ↔ (↑a : G ⧸ H) ∈ Z

theorem vanishingSection_equivariant (F : FrameW χ U Z₀ Z 𝒮) {f : G → W} (m : f ∈ vanishingSectionsValued R Z₀ Z 𝒮) (a : G) (h : H) : f (a * h) = χ h • f a := by
  obtain ⟨g, m, rfl⟩ := m
  simp [((F.mem g).1 m.1).eqv]

theorem mem_tr (F : FrameW χ U Z₀ Z 𝒮) {g : G} (s₀ : IsLeftStableCosetSet Z₀ g) (s : IsLeftStableCosetSet Z g) {f : G → W} (m : f ∈ vanishingSectionsValued R Z₀ Z 𝒮) :
    (fun a => f (g⁻¹ * a)) ∈ vanishingSectionsValued R Z₀ Z 𝒮 := by
  obtain ⟨f, m, rfl⟩ := m
  obtain ⟨e, lc, C, c, h⟩ := (F.mem f).1 m.1
  exact ⟨fun a => f (g⁻¹ * a), ⟨(F.mem _).2 ⟨by simp only [← mul_assoc, e, implies_true], lc.comp_continuous (continuous_const_mul _), _,
    c.image (continuous_const_mul g), fun a n => (h _ n).imp fun _ m => ⟨_, m, by simp [mul_assoc]⟩⟩, fun a k => m.2 _ ((s₀ a).2 k)⟩,
    funext fun a => by simp only [cosetTruncation_apply, s a]⟩

variable [Group Γ] [MulAction Γ I] {ι : Γ →* G}

theorem validW (F : FrameW χ U Z₀ Z 𝒮) (free : ∀ (γ : Γ) (i : I), γ • i = i → γ = 1) (s₀ : Stable Z₀ ι) (s : Stable Z ι) :
    (csW I (vanishingSectionsValued R Z₀ Z 𝒮) ι).Valid :=
  ⟨one_smul _, mul_smul, free, fun _ => ⟨fun _ _ => rfl, fun _ _ => rfl⟩, by simp [csW], by simp [csW, mul_assoc],
    fun _ _ _ _ => le_rfl, fun _ _ _ _ => le_rfl, fun γ _ _ m => mem_tr F (s₀ γ) (s γ) m, fun _ _ f (m : f = 0) => m ▸ rfl⟩

theorem isMap_tr (F : FrameW χ U Z₀ Z 𝒮) {g : G} (s₀ : IsLeftStableCosetSet Z₀ g) (s : IsLeftStableCosetSet Z g) {π : I → I} {q : Γ → Γ}
    (hπ : ∀ (γ : Γ) (i : I), π (γ • i) = q γ • π i) (hq : ∀ γ, ι (q γ) = g * ι γ * g⁻¹) :
    (csW I (vanishingSectionsValued R Z₀ Z 𝒮) ι).IsMap (csW I (vanishingSectionsValued R Z₀ Z 𝒮) ι) q π fun f b => f (g⁻¹ * b) :=
  ⟨hπ, fun _ _ => ⟨fun _ _ _ _ => rfl, fun _ _ _ => rfl⟩, fun γ _ _ φ _ => funext fun x => by simp [csW, hq, mul_assoc],
    fun _ _ _ m => mem_tr F s₀ s m, fun _ _ f _ (m : f = 0) => m ▸ rfl⟩

theorem frame_piece (F : FrameW χ U Z₀ Z 𝒮) {O : Set (G ⧸ H)} (op : ∃ V, IsOpen V ∧ O = V ∩ (Z \ Z₀)) :
    FrameW χ U (Z₀ ∪ (Z \ O)) Z 𝒮 := by
  obtain ⟨V, o, rfl⟩ := op
  refine ⟨F.tower, F.lc, F.mem, ?_, F.cl⟩
  have : Z₀ ∪ (Z \ (V ∩ (Z \ Z₀))) = Z₀ ∪ (Z ∩ Vᶜ) := by ext; simp; tauto
  rw [this]
  exact F.cl₀.union (F.cl.inter o.isClosed_compl)

theorem stab_piece {O : Set (G ⧸ H)} {g : G} (s₀ : IsLeftStableCosetSet Z₀ g) (s : IsLeftStableCosetSet Z g) (o : IsLeftStableCosetSet O g) : IsLeftStableCosetSet (Z₀ ∪ (Z \ O)) g :=
  fun a => (s₀ a).or ((s a).and (o a).not)

theorem isMap_incl (O : Set (G ⧸ H)) :
    (csW I (vanishingSectionsValued R (Z₀ ∪ (Z \ O)) Z 𝒮) ι).IsMap (csW I (vanishingSectionsValued R Z₀ Z 𝒮) ι) id id id :=
  ⟨fun _ _ => rfl, fun _ _ => ⟨fun _ _ _ _ => rfl, fun _ _ _ => rfl⟩, fun _ _ _ _ _ => rfl,
    by rintro _ _ _ ⟨f, m, rfl⟩; exact ⟨f, ⟨m.1, fun a k => m.2 a (Or.inl k)⟩, rfl⟩, fun _ _ _ _ m => m⟩

theorem kills_cut [LocallyCompactSpace G] [IsClosed (H : Set G)] (F : FrameW χ U Z₀ Z 𝒮)
    (free : ∀ (γ : Γ) (i : I), γ • i = i → γ = 1)
    (s₀ : Stable Z₀ ι) (s : Stable Z ι) {α : Type} {A : Set α} (O : α → Set (G ⧸ H)) (cov : Z \ Z₀ ⊆ ⋃ a ∈ A, O a)
    (op : ∀ a ∈ A, ∃ V, IsOpen V ∧ O a = V ∩ (Z \ Z₀)) (so : ∀ a ∈ A, Stable (O a) ι)
    (disj : ∀ a ∈ A, ∀ a' ∈ A, O a = O a' ∨ Disjoint (O a) (O a'))
    {g : G} (t₀ : IsLeftStableCosetSet Z₀ g) (t : IsLeftStableCosetSet Z g) (tO : ∀ a ∈ A, IsLeftStableCosetSet (O a) g) {π : I → I} {q : Γ → Γ}
    (hπ : ∀ (γ : Γ) (i : I), π (γ • i) = q γ • π i) (hq : ∀ γ, ι (q γ) = g * ι γ * g⁻¹) (c : R)
    (h : ∀ a ∈ A, ∀ x : (csW I (vanishingSectionsValued R (Z₀ ∪ (Z \ O a)) Z 𝒮) ι).Ch, d x = 0 → ∃ y, d y =
      (csW I (vanishingSectionsValued R (Z₀ ∪ (Z \ O a)) Z 𝒮) ι).map (csW I (vanishingSectionsValued R (Z₀ ∪ (Z \ O a)) Z 𝒮) ι) π (fun f b => f (g⁻¹ * b)) x - c • x)
    (x : (csW I (vanishingSectionsValued R Z₀ Z 𝒮) ι).Ch) (hx : d x = 0) :
    ∃ y, d y = (csW I (vanishingSectionsValued R Z₀ Z 𝒮) ι).map (csW I (vanishingSectionsValued R Z₀ Z 𝒮) ι) π (fun f b => f (g⁻¹ * b)) x - c • x := by
  obtain ⟨T, hT, -, w, hw, rfl⟩ := cut_orbit F free s₀ s O cov op so disj x hx
  have v := validW F free s₀ s
  have key : ∀ a ∈ T, ∃ y, d y = (csW I (vanishingSectionsValued R Z₀ Z 𝒮) ι).map (csW I (vanishingSectionsValued R Z₀ Z 𝒮) ι) π (fun f b => f (g⁻¹ * b))
      ((csW I (vanishingSectionsValued R (Z₀ ∪ (Z \ O a)) Z 𝒮) ι).map (csW I (vanishingSectionsValued R Z₀ Z 𝒮) ι) id id (w a)) -
      c • (csW I (vanishingSectionsValued R (Z₀ ∪ (Z \ O a)) Z 𝒮) ι).map (csW I (vanishingSectionsValued R Z₀ Z 𝒮) ι) id id (w a) := fun a ha => by
    have F' := frame_piece F (op a (hT ha))
    have v' := validW F' free (fun γ => stab_piece (s₀ γ) (s γ) (so a (hT ha) γ)) s
    have m := isMap_incl (I := I) (ι := ι) (R := R) (Z₀ := Z₀) (Z := Z) (𝒮 := 𝒮) (O a)
    have m₁ := isMap_tr (ι := ι) F t₀ t hπ hq
    have m₂ := isMap_tr (ι := ι) F' (stab_piece t₀ t (tO a (hT ha))) t hπ hq
    obtain ⟨y, e⟩ := h a (hT ha) (w a) (hw a ha)
    refine ⟨(csW I (vanishingSectionsValued R (Z₀ ∪ (Z \ O a)) Z 𝒮) ι).map (csW I (vanishingSectionsValued R Z₀ Z 𝒮) ι) id id y, ?_⟩
    rw [(m.isHom v' v).comm, e, map_sub, map_smul]
    congr 1
    refine LinearMap.congr_fun (f := _ ∘ₗ _) (g := _ ∘ₗ _) (hom_ext fun s ne f mf => ?_) (w a)
    rw [LinearMap.comp_apply, LinearMap.comp_apply, m₂.map_of mf, m.map_of mf, m.map_of (m₂.sub s ne f mf),
      m₁.map_of (m.sub s ne f mf), List.map_id, List.map_id]
    rfl
  choose! y hy using key
  refine ⟨∑ a ∈ T, y a, ?_⟩
  rw [map_sum, map_sum, Finset.smul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl hy

end frame

section cell
variable {p g₀ : ℕ} [Fact p.Prime] {R G P Q Γ I W : Type} [CommRing R] [Algebra ℤ_[p] R] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [LocallyCompactSpace G] [Group P] [TopologicalSpace P] [IsTopologicalGroup P] [SigmaCompactSpace P]
  {H : Subgroup G} [IsClosed (H : Set G)] [AddCommGroup Q] [TopologicalSpace Q] [NonarchimedeanAddGroup Q] [T2Space Q]
  [LocallyCompactSpace Q] [SecondCountableTopology Q] [AddCommGroup W] [Module R W]
  [CommGroup Γ] [MulAction Γ I] {ι : Γ →* G} {U : ℕ → Subgroup G} {Z₀ Z : Set (G ⧸ H)} {𝒮 : Submodule R (G → W)}
  {χ : H →* Rˣ} {ν : P →* G} {lev : P →* P} {n : AddChar Q P} {pr : P → Q} {Λ : AddSubgroup Q} {a : G} {κ : Γ →* P}

theorem kills_cell (B : IsPar χ ν lev n pr Λ) (F : FrameW χ U Z₀ Z 𝒮)
    (free : ∀ (γ : Γ) (i : I), γ • i = i → γ = 1) (tf : ∀ γ : Γ, IsOfFinOrder γ → γ = 1)
    (rk : ∀ s : Finset Γ, ∃ e : Fin g₀ → Γ, Subgroup.closure (s : Set Γ) = Subgroup.closure (Set.range e))
    (s₀ : Stable Z₀ ι) (s : Stable Z ι)
    (conj : ∀ γ, ι γ = a * ν (κ γ) * a⁻¹) (l : IsLocallyClosed (Set.range fun x => (↑(a * ν x) : G ⧸ H)))
    (le : Z \ Z₀ ⊆ Set.range fun x => (↑(a * ν x) : G ⧸ H)) (dense : ∀ x, x ∈ closure (Set.range κ) ↔ lev x = 1)
    (hp : ∀ w : W, p • w = 0) {g : G} {k ζ : P} (hg : g = a * ν k * a⁻¹) (hz : lev k = ζ)
    (cen : ∀ x, ζ * lev x = lev x * ζ) (D : Q ≃ₜ+ Q) (hΛ : Λ.map (D : Q →+ Q) = Λ)
    (ht : ∀ x, lev x = 1 → pr (ζ * x * ζ⁻¹) = D (pr x)) (mζ : ν ζ ∈ H) (π : I ≃ I) (q : Γ ≃* Γ)
    (hπ : ∀ (γ : Γ) (i : I), π (γ • i) = q γ • π i) (hq : ∀ γ, κ (q γ) = k * κ γ * k⁻¹)
    (t₀ : IsLeftStableCosetSet Z₀ g) (t : IsLeftStableCosetSet Z g) (c : (csW I (vanishingSectionsValued R Z₀ Z 𝒮) ι).Ch) (cy : d c = 0) :
    ∃ y, d y = (((csW I (vanishingSectionsValued R Z₀ Z 𝒮) ι).map (csW I (vanishingSectionsValued R Z₀ Z 𝒮) ι) π (fun f b => f (g⁻¹ * b)) :
      Module.End R (csW I (vanishingSectionsValued R Z₀ Z 𝒮) ι).Ch) ^ (p ^ nodupWordCount g₀).factorial) c -
      (((χ ⟨_, mζ⟩)⁻¹ ^ (p ^ nodupWordCount g₀).factorial : Rˣ) : R) • c := by
  have one (γ : Γ) : lev (κ γ) = 1 := (dense _).1 (subset_closure ⟨γ, rfl⟩)
  have v := validW F free s₀ s
  obtain ⟨m, bd⟩ := IsPar.fibres' (I := I) B F free s₀ s conj l le dense
  choose de mul m using m
  have mE := isMap_tr (ι := ι) F t₀ t hπ (fun γ => by simp [conj, hq, hg, mul_assoc])
  refine bd _ fun x => ?_
  have hom := (m x).isHom v (valid_fib free (mul x))
  have lζ : lev ζ = ζ := hz ▸ B.lev_lev _
  obtain ⟨y, ly, hy⟩ : ∃ y, lev y = 1 ∧ k = x * y * ζ * x⁻¹ := ⟨x⁻¹ * (k * x) * ζ⁻¹, by simp [hz, cen, lζ], by group⟩
  have hq' (γ : Γ) : pr (x⁻¹ * κ (q γ) * x) = D (pr (x⁻¹ * κ γ * x)) := by
    have o : lev (x⁻¹ * κ γ * x) = 1 := by simp [one]
    trans pr (y * (ζ * (x⁻¹ * κ γ * x) * ζ⁻¹) * y⁻¹)
    · simp [hq, hy, mul_assoc]
    · rw [B.projMul _ _ (by simp [one, ly]) (by simpa), B.projMul _ _ ly (by simp [one]), B.pr_inv ly, ht _ o]; simp
  have mA := isMap_fib (R := R) (W := W) (τ := fun γ => pr (x⁻¹ * κ γ * x)) D hΛ (pr y) hπ hq'
  have sc := fib_pow (R := R) free tf rk (mul x) (de x) B.compact hp D hΛ (pr y) π q hπ hq'
  have hA := fun s f => mA.map_of (s := s) (a := f)
  have hE := fun s f => mE.map_of (s := s) (a := f)
  have hJ := fun s f => (m x).map_of (s := s) (a := f)
  have h := hom.comm c
  unfold KillsBy at sc
  generalize Sys.map (fib R I Λ (fun γ => pr (x⁻¹ * κ γ * x)) W) (fib R I Λ (fun γ => pr (x⁻¹ * κ γ * x)) W) _ _ = A at hA sc
  generalize Sys.map (csW I (vanishingSectionsValued R Z₀ Z 𝒮) ι) (fib R I Λ (fun γ => pr (x⁻¹ * κ γ * x)) W) _ _ = J at hJ h ⊢
  generalize Sys.map (csW I (vanishingSectionsValued R Z₀ Z 𝒮) ι) (csW I (vanishingSectionsValued R Z₀ Z 𝒮) ι) _ _ = E at hE ⊢
  have sq : A ∘ₗ J = (χ ⟨_, mζ⟩).1 • J ∘ₗ E := hom_ext fun s ne f mf => by
    have mz : (fun b => f (g⁻¹ * b)) ∈ vanishingSectionsValued R Z₀ Z 𝒮 := mem_tr F t₀ t mf
    rw [LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.comp_apply, hE _ _ mf, hJ _ _ mf, hJ _ _ mz,
      hA _ _ ((m x).sub s ne f mf),
      ← ((isCo_of _).lin _).smul _ _ (by exact (m x).sub s ne _ mz), List.map_id, List.map_id]
    refine congrArg _ (funext fun z => ?_)
    have o : lev (ζ⁻¹ * (y⁻¹ * n z) * ζ) = 1 := by simp [ly, B.lev_n]
    obtain ⟨k', tk, r⟩ := B.red o (a * ν x)
    apply_fun f at r
    rw [vanishingSection_equivariant F mf, tk, one_smul, show pr _ = D.symm (z - pr y) from (D.eq_symm_apply).2 ((ht _ o).symm.trans (by
      simp only [mul_assoc, mul_inv_cancel_left, mul_inv_cancel, mul_one]
      rw [B.projMul _ _ (by simpa) (B.lev_n _), B.pr_inv ly, B.proj_section_eq, neg_add_eq_sub]))] at r
    exact r.symm.trans (.trans (by simp [hg, hy, mul_assoc]) (vanishingSection_equivariant F mf (g⁻¹ * (a * ν x * ν (n z))) ⟨_, mζ⟩))
  have sqn (j : ℕ) (c) : ((A : Module.End R _) ^ j) (J c) = ((χ ⟨_, mζ⟩ ^ j : Rˣ) : R) • J (((E : Module.End R _) ^ j) c) := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ', Module.End.mul_apply, ih, map_smul, show A (J _) = (χ ⟨_, mζ⟩).1 • J (E _) from congr($sq _),
        pow_succ' E, Module.End.mul_apply, smul_smul, pow_succ, Units.val_mul]
  obtain ⟨b, e⟩ := sc (J c) (by rw [h, cy, map_zero])
  refine ⟨(((χ ⟨_, mζ⟩)⁻¹ ^ (p ^ nodupWordCount g₀).factorial : Rˣ) : R) • b, ?_⟩
  rw [d_smul, e, pow_one, LinearMap.sub_apply, sqn, map_sub, map_smul, smul_sub, smul_smul, ← Units.val_mul, ← mul_pow,
    inv_mul_cancel, one_pow]
  simp

end cell
end UnipotentRadicalQuotient
end ArtinAllFieldsProofs.StrataBlockAnnihilation
