import Mathlib
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
noncomputable section
namespace ArtinAllFieldsProofs.LefschetzTraceCongruence
open CategoryTheory

variable {W : Type} [CommRing W]

abbrev ModuleComplexCategory (W : Type) [CommRing W] := ChainComplex (ModuleCat.{0} W) ℕ

variable {C P : ModuleComplexCategory W}

def cm (c : W) (M : Type) [AddCommGroup M] [Module W M] : Submodule W M :=
  LinearMap.range (c • (LinearMap.id : M →ₗ[W] M))

theorem mem_cm {c : W} {M : Type} [AddCommGroup M] [Module W M] {x : M} : x ∈ cm c M ↔ ∃ y, c • y = x := Iff.rfl

def CyclesModulo (C : ModuleComplexCategory W) (c : W) (i : ℕ) : Submodule W (C.X i) := (cm c (C.X (i - 1))).comap (C.d i (i - 1)).hom

def BoundariesModulo (C : ModuleComplexCategory W) (c : W) (i : ℕ) : Submodule W (C.X i) :=
  LinearMap.range (C.d (i + 1) i).hom ⊔ cm c (C.X i)

theorem mem_cyclesModulo {c : W} {i : ℕ} {x : C.X i} : x ∈ CyclesModulo C c i ↔ ∃ y, (C.d i (i - 1)).hom x = c • y :=
  mem_cm.trans ⟨fun ⟨y, h⟩ => ⟨y, h.symm⟩, fun ⟨y, h⟩ => ⟨y, h.symm⟩⟩

theorem mem_cyclesModulo_succ {c : W} {i : ℕ} {x : C.X (i + 1)} :
    x ∈ CyclesModulo C c (i + 1) ↔ ∃ y, (C.d (i + 1) i).hom x = c • y := mem_cyclesModulo

theorem d_zero (x : C.X 0) : (C.d 0 0).hom x = 0 := by
  rw [C.shape 0 0 (by simp)]; rfl

theorem mem_cyclesModulo_zero {c : W} (x : C.X 0) : x ∈ CyclesModulo C c 0 := mem_cyclesModulo.2 ⟨0, by rw [smul_zero]; exact d_zero x⟩

theorem mem_boundariesModulo {c : W} {i : ℕ} {x : C.X i} :
    x ∈ BoundariesModulo C c i ↔ ∃ z w, x = (C.d (i + 1) i).hom z + c • w := by
  rw [BoundariesModulo, Submodule.mem_sup]
  constructor
  · rintro ⟨_, ⟨z, rfl⟩, _, ⟨w, rfl⟩, rfl⟩; exact ⟨z, w, rfl⟩
  · rintro ⟨z, w, rfl⟩; exact ⟨_, ⟨z, rfl⟩, _, ⟨w, rfl⟩, rfl⟩

theorem dd (C : ModuleComplexCategory W) (a b c : ℕ) (x : C.X a) : (C.d b c).hom ((C.d a b).hom x) = 0 :=
  ((ModuleCat.comp_apply _ _ _).symm.trans (by rw [C.d_comp_d]; rfl))

theorem comm_apply (u : C ⟶ P) (a b : ℕ) (x : C.X a) :
    (P.d a b).hom ((u.f a).hom x) = (u.f b).hom ((C.d a b).hom x) :=
  (ModuleCat.comp_apply _ _ _).symm.trans ((congrArg (fun f => f.hom x) (u.comm a b)).trans (ModuleCat.comp_apply _ _ _))

theorem map_mem_cyclesModulo (u : C ⟶ P) {c : W} {i : ℕ} {x : C.X i} (h : x ∈ CyclesModulo C c i) : (u.f i).hom x ∈ CyclesModulo P c i := by
  obtain ⟨y, hy⟩ := mem_cyclesModulo.1 h
  exact mem_cyclesModulo.2 ⟨(u.f _).hom y, by rw [comm_apply, hy, map_smul]⟩

theorem map_mem_boundariesModulo (u : C ⟶ P) {c : W} {i : ℕ} {x : C.X i} (h : x ∈ BoundariesModulo C c i) : (u.f i).hom x ∈ BoundariesModulo P c i := by
  obtain ⟨z, w, rfl⟩ := mem_boundariesModulo.1 h
  exact mem_boundariesModulo.2 ⟨(u.f _).hom z, (u.f _).hom w, by rw [map_add, map_smul, comm_apply]⟩

theorem Bc_pow_antitone (π : W) {a b : ℕ} (hab : a ≤ b) (i : ℕ) : BoundariesModulo C (π ^ b) i ≤ BoundariesModulo C (π ^ a) i := by
  intro x hx
  obtain ⟨z, w, rfl⟩ := mem_boundariesModulo.1 hx
  exact mem_boundariesModulo.2 ⟨z, π ^ (b - a) • w, by rw [smul_smul, ← pow_add, Nat.add_sub_cancel' hab]⟩

def HomologyModSurjective (u : C ⟶ P) (c : W) : Prop := ∀ i, ∀ p ∈ CyclesModulo P c i, ∃ x ∈ CyclesModulo C c i, (u.f i).hom x - p ∈ BoundariesModulo P c i

def HomologyModInjective (u : C ⟶ P) (c : W) : Prop := ∀ i, ∀ x ∈ CyclesModulo C c i, (u.f i).hom x ∈ BoundariesModulo P c i → x ∈ BoundariesModulo C c i

def HomologyModFinite (C : ModuleComplexCategory W) (c : W) (i : ℕ) : Prop := ∃ S : Submodule W (C.X i), S.FG ∧ CyclesModulo C c i ≤ S ⊔ BoundariesModulo C c i

theorem homotopy_sub_mem {f g : C ⟶ P} (H : Homotopy f g) {c : W} {i : ℕ} {x : C.X i} (hx : x ∈ CyclesModulo C c i) :
    (f.f i).hom x - (g.f i).hom x ∈ BoundariesModulo P c i := by
  rcases i with _ | i
  · have e := congrArg (fun F => F.hom x) (H.comm 0)
    rw [Homotopy.dNext_zero_chainComplex, Homotopy.prevD_chainComplex] at e
    refine mem_boundariesModulo.2 ⟨(H.hom 0 1).hom x, 0, ?_⟩
    simp only [ModuleCat.hom_add, LinearMap.add_apply, ModuleCat.hom_zero, LinearMap.zero_apply,
      ModuleCat.comp_apply, zero_add] at e
    rw [e, smul_zero]; abel
  · obtain ⟨y, hy⟩ := mem_cyclesModulo_succ.1 hx
    have e := congrArg (fun F => F.hom x) (H.comm (i + 1))
    rw [Homotopy.dNext_succ_chainComplex, Homotopy.prevD_chainComplex] at e
    refine mem_boundariesModulo.2 ⟨(H.hom (i + 1) (i + 2)).hom x, (H.hom i (i + 1)).hom y, ?_⟩
    simp only [ModuleCat.hom_add, LinearMap.add_apply, ModuleCat.comp_apply] at e
    rw [e, hy, map_smul]; abel

section
variable {π : W}

theorem smul_inj [IsDomain W] {M : Type} [AddCommGroup M] [Module W M] [Module.Free W M]
    {c : W} (hc : c ≠ 0) {x y : M} (h : c • x = c • y) : x = y := smul_right_injective M hc h

variable [IsDomain W] [∀ i, Module.Free W (C.X i)] [∀ i, Module.Free W (P.X i)]

theorem homologyModInjective_pow (hπ : π ≠ 0) (u : C ⟶ P) (hs : HomologyModSurjective u π) (hi : HomologyModInjective u π) : ∀ a, HomologyModInjective u (π ^ a) := by
  intro a
  induction a with
  | zero => exact fun i x _ _ => mem_boundariesModulo.2 ⟨0, x, by simp⟩
  | succ a ih =>
    intro i x hx hux
    have h1 : π ^ (a + 1) = π * π ^ a := pow_succ' π a
    obtain ⟨s, hsx⟩ := mem_cyclesModulo.1 hx
    obtain ⟨w0, v, huv⟩ := mem_boundariesModulo.1 hux
    obtain ⟨z, y, hzy⟩ := mem_boundariesModulo.1 (hi i x (mem_cyclesModulo.2 ⟨π ^ a • s, by rw [smul_smul, ← h1, hsx]⟩)
      (mem_boundariesModulo.2 ⟨w0, π ^ a • v, by rw [smul_smul, ← h1, huv]⟩))
    have hy : (C.d i (i - 1)).hom y = π ^ a • s := smul_inj hπ (by
      rw [hzy, map_add, map_smul, dd, zero_add] at hsx
      rw [smul_smul, ← h1, hsx])
    obtain ⟨w, hw⟩ : ∃ w, w = w0 - (u.f (i + 1)).hom z := ⟨_, rfl⟩
    have hdw : (P.d (i + 1) i).hom w = π • ((u.f i).hom y - π ^ a • v) := by
      have : (u.f i).hom x = (P.d (i + 1) i).hom ((u.f (i + 1)).hom z) + π • (u.f i).hom y := by
        rw [hzy, map_add, map_smul, comm_apply]
      rw [huv, h1, mul_smul] at this
      rw [hw, map_sub, smul_sub, sub_eq_sub_iff_add_eq_add, this]; abel
    obtain ⟨w1, hw1, hd1⟩ := hs (i + 1) w (mem_cyclesModulo_succ.2 ⟨_, hdw⟩)
    obtain ⟨y1, hy1⟩ := mem_cyclesModulo_succ.1 hw1
    obtain ⟨q, w2, hq⟩ := mem_boundariesModulo.1 hd1
    have hdy1 : (C.d i (i - 1)).hom y1 = 0 := smul_inj hπ (by rw [← map_smul, ← hy1, dd, smul_zero])
    have key : (u.f i).hom (y - y1) ∈ BoundariesModulo P (π ^ a) i := by
      refine mem_boundariesModulo.2 ⟨-w2, v, smul_inj hπ ?_⟩
      rw [sub_eq_iff_eq_add] at hq
      have h2 := congrArg (P.d (i + 1) i).hom hq
      rw [map_add, map_add, map_smul, dd, zero_add, hdw, comm_apply, hy1, map_smul] at h2
      rw [map_sub, map_neg, smul_sub, smul_add, smul_neg, h2]
      module
    obtain ⟨z', t, ht⟩ := mem_boundariesModulo.1 (ih i (y - y1) (mem_cyclesModulo.2 ⟨s, by rw [map_sub, hy, hdy1, sub_zero]⟩) key)
    refine mem_boundariesModulo.2 ⟨z + w1 + π • z', t, ?_⟩
    rw [map_add, map_add, map_smul, hy1, hzy, h1, mul_smul, sub_eq_iff_eq_add.1 ht]
    module

theorem homologyModSurjective_pow (hπ : π ≠ 0) (u : C ⟶ P) (hs : HomologyModSurjective u π) (hi : HomologyModInjective u π) : ∀ a, HomologyModSurjective u (π ^ a) := by
  intro a
  induction a with
  | zero => exact fun i p _ => ⟨0, Submodule.zero_mem _, mem_boundariesModulo.2 ⟨0, -p, by simp⟩⟩
  | succ a ih =>
    intro i p hp
    have h1 : π ^ (a + 1) = π * π ^ a := pow_succ' π a
    obtain ⟨s, hsp⟩ := mem_cyclesModulo.1 hp
    obtain ⟨x1, hx1, hd1⟩ := hs i p (mem_cyclesModulo.2 ⟨π ^ a • s, by rw [smul_smul, ← h1, hsp]⟩)
    obtain ⟨q, r, hqr⟩ := mem_boundariesModulo.1 hd1
    rcases i with _ | i
    · obtain ⟨x2, -, hd2⟩ := ih 0 r (mem_cyclesModulo_zero r)
      obtain ⟨q2, r2, hqr2⟩ := mem_boundariesModulo.1 hd2
      refine ⟨x1 - π • x2, mem_cyclesModulo_zero _, mem_boundariesModulo.2 ⟨q - π • q2, -r2, ?_⟩⟩
      rw [map_sub, map_smul, map_sub, map_smul, h1, mul_smul, sub_eq_iff_eq_add.1 hqr,
        sub_eq_iff_eq_add.1 hqr2]
      module
    · obtain ⟨y, hy⟩ := mem_cyclesModulo_succ.1 hx1
      obtain ⟨s, hsp⟩ := mem_cyclesModulo_succ.1 hp
      have huy : (u.f i).hom y = (P.d (i + 1) i).hom r + π ^ a • s := smul_inj hπ (by
        rw [← map_smul, ← hy, ← comm_apply, sub_eq_iff_eq_add.1 hqr, map_add, map_add, map_smul, dd, hsp,
          smul_add, smul_smul, h1]
        abel)
      have hdy : (C.d i (i - 1)).hom y = 0 := smul_inj hπ (by rw [← map_smul, ← hy, dd, smul_zero])
      obtain ⟨z, t, hzt⟩ := mem_boundariesModulo.1 (homologyModInjective_pow hπ u hs hi a i y (mem_cyclesModulo.2 ⟨0, by rw [hdy, smul_zero]⟩)
        (mem_boundariesModulo.2 ⟨r, s, huy⟩))
      obtain ⟨m, hm⟩ : ∃ m, m = r - (u.f (i + 1)).hom z := ⟨_, rfl⟩
      have hdm : (P.d (i + 1) i).hom m = π ^ a • ((u.f i).hom t - s) := by
        rw [hzt, map_add, map_smul] at huy
        rw [hm, map_sub, comm_apply, smul_sub, sub_eq_sub_iff_add_eq_add, ← huy, add_comm]
      obtain ⟨x2, hx2, hd2⟩ := ih (i + 1) m (mem_cyclesModulo_succ.2 ⟨_, hdm⟩)
      obtain ⟨y2, hy2⟩ := mem_cyclesModulo_succ.1 hx2
      obtain ⟨q2, r2, hqr2⟩ := mem_boundariesModulo.1 hd2
      refine ⟨x1 - π • z - π • x2, mem_cyclesModulo_succ.2 ⟨t - y2, ?_⟩, mem_boundariesModulo.2 ⟨q - π • q2, -r2, ?_⟩⟩
      · rw [map_sub, map_sub, map_smul, map_smul, hy, hy2, hzt, h1, mul_smul]
        module
      · rw [map_sub, map_sub, map_sub, map_smul, map_smul, map_smul, h1, mul_smul,
          sub_eq_iff_eq_add.1 hqr, sub_eq_iff_eq_add.1 hqr2, hm]
        module

theorem zero_below (hπ : π ≠ 0) {j d : ℕ} (h : ∀ i < d, CyclesModulo C (π ^ j) i ≤ BoundariesModulo C (π ^ j) i) :
    ∀ i < d, ∀ a ≤ j, CyclesModulo C (π ^ a) i ≤ BoundariesModulo C (π ^ a) i := by
  intro i
  induction i with
  | zero => exact fun hd a ha x _ => Bc_pow_antitone π ha 0 (h 0 hd (mem_cyclesModulo_zero x))
  | succ i ih =>
    intro hd a ha x hx
    obtain ⟨y, hy⟩ := mem_cyclesModulo_succ.1 hx
    have hdy : (C.d i (i - 1)).hom y = 0 :=
      smul_inj (pow_ne_zero a hπ) (by rw [← map_smul, ← hy, dd, smul_zero])
    obtain ⟨z, w, hzw⟩ := mem_boundariesModulo.1 (ih (by omega) (j - a) (by omega) (mem_cyclesModulo.2 ⟨0, by rw [hdy, smul_zero]⟩))
    have : x - π ^ a • z ∈ CyclesModulo C (π ^ j) (i + 1) := mem_cyclesModulo_succ.2 ⟨w, by
      rw [map_sub, map_smul, hy, hzw, smul_add, add_sub_cancel_left, smul_smul, ← pow_add,
        Nat.add_sub_cancel' ha]⟩
    obtain ⟨z', w', hzw'⟩ := mem_boundariesModulo.1 (Bc_pow_antitone π ha (i + 1) (h (i + 1) hd this))
    exact mem_boundariesModulo.2 ⟨z', w' + z, by rw [sub_eq_iff_eq_add.1 hzw']; module⟩

theorem zero_above (hπ : π ≠ 0) {j d N : ℕ} (hN : ∀ i, N ≤ i → Subsingleton (C.X i))
    (h : ∀ i, d < i → CyclesModulo C (π ^ j) i ≤ BoundariesModulo C (π ^ j) i) :
    ∀ n i, N ≤ n + i → d < i → ∀ a ≤ j, CyclesModulo C (π ^ a) i ≤ BoundariesModulo C (π ^ a) i := by
  intro n
  induction n with
  | zero =>
    intro i hi _ a _ x _
    haveI := hN i (by omega)
    exact mem_boundariesModulo.2 ⟨0, 0, Subsingleton.elim _ _⟩
  | succ n ih =>
    intro i hi hd a ha x hx
    obtain ⟨y, hy⟩ := mem_cyclesModulo.1 hx
    obtain ⟨z, w, hzw⟩ := mem_boundariesModulo.1 (h i hd (show π ^ (j - a) • x ∈ CyclesModulo C (π ^ j) i from mem_cyclesModulo.2 ⟨y, by
      rw [map_smul, hy, smul_smul, ← pow_add, Nat.sub_add_cancel ha]⟩))
    have hj : π ^ j = π ^ (j - a) * π ^ a := by rw [← pow_add, Nat.sub_add_cancel ha]
    have hdz : (C.d (i + 1) i).hom z = π ^ (j - a) • (x - π ^ a • w) := by
      rw [smul_sub, hzw, smul_smul, ← hj, add_sub_cancel_right]
    obtain ⟨q, t, hqt⟩ := mem_boundariesModulo.1 (ih (i + 1) (by omega) (by omega) (j - a) (by omega) (mem_cyclesModulo_succ.2 ⟨_, hdz⟩))
    rw [hqt, map_add, map_smul, dd, zero_add] at hdz
    exact mem_boundariesModulo.2 ⟨t, w, by rw [smul_inj (pow_ne_zero _ hπ) hdz, sub_add_cancel]⟩

variable [IsNoetherianRing W]

theorem fg_below (hπ : π ≠ 0) {j : ℕ} (h : ∀ i, HomologyModFinite C (π ^ j) i) :
    ∀ i, ∀ a ≤ j, HomologyModFinite C (π ^ a) i := by
  intro i
  induction i with
  | zero =>
    intro a ha
    obtain ⟨S, hS, hle⟩ := h 0
    exact ⟨S, hS, fun x _ => sup_le_sup_left (Bc_pow_antitone π ha 0) S (hle (mem_cyclesModulo_zero x))⟩
  | succ i ih =>
    intro a ha
    obtain ⟨S1, hS1, hle1⟩ := h (i + 1)
    obtain ⟨Y, hY, hleY⟩ := ih (j - a) (by omega)
    choose δ hδ using fun x : CyclesModulo C (π ^ a) (i + 1) => mem_cyclesModulo_succ.1 x.2
    let δL : CyclesModulo C (π ^ a) (i + 1) →ₗ[W] C.X i :=
      { toFun := δ
        map_add' := fun x y => smul_inj (pow_ne_zero a hπ) (by
          rw [smul_add, ← hδ, ← hδ, ← hδ, ← map_add]; rfl)
        map_smul' := fun c x => smul_inj (pow_ne_zero a hπ) (by
          rw [RingHom.id_apply, smul_comm, ← hδ, ← hδ, ← map_smul]; rfl) }
    let ψ := (BoundariesModulo C (π ^ (j - a)) i).mkQ ∘ₗ δL
    have hψ : LinearMap.range ψ ≤ Y.map (BoundariesModulo C (π ^ (j - a)) i).mkQ := by
      rintro _ ⟨x, rfl⟩
      have hd : (C.d i (i - 1)).hom (δ x) = 0 :=
        smul_inj (pow_ne_zero a hπ) (by rw [← map_smul, ← hδ, dd, smul_zero])
      obtain ⟨y, hy, b, hb, hyb⟩ := Submodule.mem_sup.1 (hleY (mem_cyclesModulo.2 ⟨0, by rw [hd, smul_zero]⟩))
      refine ⟨y, hy, ?_⟩
      show _ = (BoundariesModulo C (π ^ (j - a)) i).mkQ (δ x)
      rw [← hyb, map_add, show (BoundariesModulo C (π ^ (j - a)) i).mkQ b = 0 from (Submodule.Quotient.mk_eq_zero _).2 hb,
        add_zero]
    haveI := Module.Finite.iff_fg.2 (hY.map (BoundariesModulo C (π ^ (j - a)) i).mkQ)
    haveI : IsNoetherian W (Y.map (BoundariesModulo C (π ^ (j - a)) i).mkQ) := isNoetherian_of_isNoetherianRing_of_finite W _
    haveI : IsNoetherian W (LinearMap.range ψ) := isNoetherian_of_le hψ
    obtain ⟨T, hT, hTr⟩ : ∃ T : Submodule W (CyclesModulo C (π ^ a) (i + 1)), T.FG ∧ LinearMap.range ψ ≤ T.map ψ := by
      classical
      obtain ⟨s, hs⟩ := Module.Finite.iff_fg.1 (inferInstance : Module.Finite W (LinearMap.range ψ))
      choose f hf using fun x : s => (show x.1 ∈ LinearMap.range ψ from hs ▸ Submodule.subset_span x.2)
      refine ⟨Submodule.span W (Set.range f), Submodule.fg_span (Set.finite_range f), ?_⟩
      rw [← hs, Submodule.span_le]
      intro x hx
      exact ⟨f ⟨x, hx⟩, Submodule.subset_span ⟨_, rfl⟩, hf ⟨x, hx⟩⟩
    refine ⟨T.map (CyclesModulo C (π ^ a) (i + 1)).subtype ⊔ S1, (hT.map _).sup hS1, fun x hx => ?_⟩
    obtain ⟨t, ht, htx⟩ := hTr ⟨⟨x, hx⟩, rfl⟩
    have h0 : δ ⟨x, hx⟩ - δ t ∈ BoundariesModulo C (π ^ (j - a)) i := (Submodule.Quotient.eq _).1 htx.symm
    obtain ⟨z, w, hzw⟩ := mem_boundariesModulo.1 h0
    have hmem : x - t.1 - π ^ a • z ∈ CyclesModulo C (π ^ j) (i + 1) := mem_cyclesModulo_succ.2 ⟨w, by
      rw [map_sub, map_sub, map_smul, hδ ⟨x, hx⟩, hδ t, ← smul_sub, hzw, smul_add, add_sub_cancel_left,
        smul_smul, ← pow_add, Nat.add_sub_cancel' ha]⟩
    obtain ⟨s1, hs1, b, hb, hsb⟩ := Submodule.mem_sup.1 (hle1 hmem)
    have : x = (t.1 + s1) + (b + π ^ a • z) := by
      rw [eq_sub_iff_add_eq, eq_sub_iff_add_eq] at hsb
      rw [← hsb]; abel
    rw [this]
    exact Submodule.add_mem_sup (Submodule.add_mem_sup ⟨t, ht, rfl⟩ hs1)
      (Submodule.add_mem _ (Bc_pow_antitone π ha _ hb) (mem_boundariesModulo.2 ⟨0, z, by rw [map_zero, zero_add]⟩))

theorem fg_pow (hπ : π ≠ 0) (h : ∀ i, HomologyModFinite C π i) : ∀ a i, HomologyModFinite C (π ^ a) i := by
  intro a
  induction a with
  | zero => exact fun i => ⟨⊥, Submodule.fg_bot, fun x _ => Submodule.mem_sup_right (mem_boundariesModulo.2 ⟨0, x, by simp⟩)⟩
  | succ a ih =>
    intro i
    obtain ⟨S1, hS1, hle1⟩ := h i
    obtain ⟨Sa, hSa, hlea⟩ := ih i
    have h1 : π ^ (a + 1) = π * π ^ a := pow_succ' π a
    let ψ := (BoundariesModulo C π i).mkQ ∘ₗ (CyclesModulo C (π ^ (a + 1)) i).subtype
    have hψ : LinearMap.range ψ ≤ S1.map (BoundariesModulo C π i).mkQ := by
      rintro _ ⟨x, rfl⟩
      obtain ⟨y, hy⟩ := mem_cyclesModulo.1 x.2
      obtain ⟨s, hs, b, hb, hsb⟩ := Submodule.mem_sup.1 (hle1
        (show x.1 ∈ CyclesModulo C π i from mem_cyclesModulo.2 ⟨π ^ a • y, by rw [smul_smul, ← h1, hy]⟩))
      refine ⟨s, hs, ?_⟩
      show _ = (BoundariesModulo C π i).mkQ x.1
      rw [← hsb, map_add, show (BoundariesModulo C π i).mkQ b = 0 from (Submodule.Quotient.mk_eq_zero _).2 hb, add_zero]
    haveI := Module.Finite.iff_fg.2 (hS1.map (BoundariesModulo C π i).mkQ)
    haveI : IsNoetherian W (S1.map (BoundariesModulo C π i).mkQ) := isNoetherian_of_isNoetherianRing_of_finite W _
    haveI : IsNoetherian W (LinearMap.range ψ) := isNoetherian_of_le hψ
    obtain ⟨T, hT, hTr⟩ : ∃ T : Submodule W (CyclesModulo C (π ^ (a + 1)) i), T.FG ∧ LinearMap.range ψ ≤ T.map ψ := by
      classical
      obtain ⟨s, hs⟩ := Module.Finite.iff_fg.1 (inferInstance : Module.Finite W (LinearMap.range ψ))
      choose f hf using fun x : s => (show x.1 ∈ LinearMap.range ψ from hs ▸ Submodule.subset_span x.2)
      refine ⟨Submodule.span W (Set.range f), Submodule.fg_span (Set.finite_range f), ?_⟩
      rw [← hs, Submodule.span_le]
      intro x hx
      exact ⟨f ⟨x, hx⟩, Submodule.subset_span ⟨_, rfl⟩, hf ⟨x, hx⟩⟩
    refine ⟨T.map (CyclesModulo C (π ^ (a + 1)) i).subtype ⊔ Sa.map (π • LinearMap.id), (hT.map _).sup (hSa.map _),
      fun x hx => ?_⟩
    obtain ⟨t, ht, htx⟩ := hTr ⟨⟨x, hx⟩, rfl⟩
    have h0 : x - t.1 ∈ BoundariesModulo C π i := (Submodule.Quotient.eq _).1 htx.symm
    obtain ⟨z, w, hzw⟩ := mem_boundariesModulo.1 h0
    obtain ⟨y, hy⟩ := mem_cyclesModulo.1 (sub_mem hx t.2)
    rw [hzw, map_add, map_smul, dd, zero_add, h1, mul_smul] at hy
    obtain ⟨s, hs, b, hb, hsb⟩ := Submodule.mem_sup.1 (hlea (mem_cyclesModulo.2 ⟨y, smul_inj hπ hy⟩))
    obtain ⟨z', w', rfl⟩ := mem_boundariesModulo.1 hb
    have : x = (t.1 + π • s) + ((C.d (i + 1) i).hom (z + π • z') + π ^ (a + 1) • w') := by
      have h2 : π ^ (a + 1) • w' = π • π ^ a • w' := by rw [h1, mul_smul]
      rw [sub_eq_iff_eq_add.1 hzw, map_add, map_smul, h2, ← hsb]
      module
    rw [this]
    exact Submodule.add_mem_sup (Submodule.add_mem_sup ⟨t, ht, rfl⟩ ⟨s, hs, rfl⟩) (mem_boundariesModulo.2 ⟨_, _, rfl⟩)

end
end ArtinAllFieldsProofs.LefschetzTraceCongruence
