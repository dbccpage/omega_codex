import Gln.ArtinConjecture.AllFieldsProofs.BlockStep.FiniteSlope.Defs
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.FiniteSlopeHomology
open CategoryTheory ArtinAllFields.CyclicPatchedModules ArtinAllFields.EF.Sh ArtinAllFields.EF.BlockStep₂ IsLocalRing HomologicalComplex

namespace TransferAux

theorem I_decomp {𝔒 : Type} [CommRing 𝔒] (a : DiscRing₂ 𝔒) (ha : a ∈ DiscRing₂.I 𝔒) :
    ∃ f g : DiscRing₂ 𝔒, a = DiscRing₂.s 𝔒 * f + DiscRing₂.γ 𝔒 * g := by
  classical
  have ha0 : MvPowerSeries.constantCoeff a = 0 := RingHom.mem_ker.mp ha
  let b : DiscRing₂ 𝔒 := fun n => if n 0 = 0 then MvPowerSeries.coeff n a else 0
  have hb : ∀ n, MvPowerSeries.coeff n b = if n 0 = 0 then MvPowerSeries.coeff n a else 0 :=
    fun n => rfl
  obtain ⟨f, hf⟩ : (MvPowerSeries.X 0 : DiscRing₂ 𝔒) ∣ a - b := by
    rw [MvPowerSeries.X_dvd_iff]
    intro m hm
    rw [map_sub, hb, if_pos hm, sub_self]
  obtain ⟨g, hg⟩ : (MvPowerSeries.X 1 : DiscRing₂ 𝔒) ∣ b := by
    rw [MvPowerSeries.X_dvd_iff]
    intro m hm
    rw [hb]
    split_ifs with h0
    · have hm0 : m = 0 := by
        ext i
        fin_cases i
        · simpa using h0
        · simpa using hm
      rw [hm0, MvPowerSeries.coeff_zero_eq_constantCoeff_apply, ha0]
    · rfl
  refine ⟨f, g, ?_⟩
  simp only [DiscRing₂.s, DiscRing₂.γ]
  rw [← hf, ← hg]
  ring

theorem reg_quot {𝔒 : Type} [CommRing 𝔒] [IsDomain 𝔒] {c : 𝔒} (hc : c ≠ 0) :
    IsSMulRegular (DiscRing₂ 𝔒 ⧸ DiscRing₂.I 𝔒) (MvPowerSeries.C c : DiscRing₂ 𝔒) := by
  intro x y hxy
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
  have h : Ideal.Quotient.mk (DiscRing₂.I 𝔒) (MvPowerSeries.C c * x) =
      Ideal.Quotient.mk (DiscRing₂.I 𝔒) (MvPowerSeries.C c * y) := hxy
  rw [Ideal.Quotient.eq] at h ⊢
  have h' : MvPowerSeries.constantCoeff (MvPowerSeries.C c * x - MvPowerSeries.C c * y) = 0 :=
    RingHom.mem_ker.mp h
  show MvPowerSeries.constantCoeff (x - y) = 0
  rw [map_sub, map_mul, map_mul, MvPowerSeries.constantCoeff_C, ← mul_sub] at h'
  rw [map_sub]
  exact (mul_eq_zero.mp h').resolve_left hc

theorem mem_I_of_smul {𝔒 : Type} [CommRing 𝔒] [IsDomain 𝔒] (N : ModuleCat.{0} (DiscRing₂ 𝔒))
    [Module.Flat (DiscRing₂ 𝔒) N] {c : 𝔒} (hc : c ≠ 0) {v : N}
    (h : (MvPowerSeries.C c : DiscRing₂ 𝔒) • v ∈ DiscRing₂.I 𝔒 • (⊤ : Submodule (DiscRing₂ 𝔒) N)) :
    v ∈ DiscRing₂.I 𝔒 • (⊤ : Submodule (DiscRing₂ 𝔒) N) := by
  have h1 := (reg_quot hc).rTensor N
  have h2 : IsSMulRegular (N ⧸ DiscRing₂.I 𝔒 • (⊤ : Submodule (DiscRing₂ 𝔒) N)) (MvPowerSeries.C c : DiscRing₂ 𝔒) :=
    (LinearEquiv.isSMulRegular_congr (TensorProduct.quotTensorEquivQuotSMul N (DiscRing₂.I 𝔒)) _).mp h1
  exact mem_of_isSMulRegular_quotient_of_smul_mem h2 h

theorem iota_I {𝔒 : Type} [CommRing 𝔒] (𝕄 : Tail 𝔒) (N : ModuleCat.{0} (DiscRing₂ 𝔒)) (v : N)
    (hv : v ∈ DiscRing₂.I 𝔒 • (⊤ : Submodule (DiscRing₂ 𝔒) N)) :
    ∃ w : 𝕄.G.obj N, DiscRing₂.s 𝔒 • w = 0 ∧ (𝕄.ι.app N).hom v = DiscRing₂.γ 𝔒 • w := by
  refine Submodule.smul_induction_on
    (p := fun x => ∃ w : 𝕄.G.obj N, DiscRing₂.s 𝔒 • w = 0 ∧ (𝕄.ι.app N).hom x = DiscRing₂.γ 𝔒 • w) hv ?_ ?_
  · intro r hr n _
    obtain ⟨f, g, rfl⟩ := I_decomp r hr
    refine ⟨g • (𝕄.ι.app N).hom n, ?_, ?_⟩
    · rw [smul_comm, 𝕄.s_ι, smul_zero]
    · rw [map_smul, add_smul, mul_smul, mul_smul, smul_comm (DiscRing₂.s 𝔒) f, 𝕄.s_ι, smul_zero, zero_add]
  · rintro x y ⟨w₁, h₁, e₁⟩ ⟨w₂, h₂, e₂⟩
    exact ⟨w₁ + w₂, by rw [smul_add, h₁, h₂, add_zero], by rw [map_add, e₁, e₂, smul_add]⟩

section Chase
variable {A : Type} [CommRing A] {𝔄 : Type 1} [Ring 𝔄] (M : ArtinAllFields.OperatorCalculus.Cx A) (Φ : 𝔄 → (M ⟶ M))
  (hΦ : ∀ t t', Φ (t * t') = Φ t' ≫ Φ t)

include hΦ in
theorem op_mul_apply (t t' : 𝔄) (m : ℤ) (x : M.X m) :
    ((Φ (t * t')).f m).hom x = ((Φ t).f m).hom (((Φ t').f m).hom x) := by
  rw [hΦ, HomologicalComplex.comp_f, ModuleCat.hom_comp, LinearMap.comp_apply]

omit [Ring 𝔄] in
theorem operator_differential_compat (t : 𝔄) (i j : ℤ) (x : M.X i) :
    ((Φ t).f j).hom ((M.d i j).hom x) = (M.d i j).hom (((Φ t).f i).hom x) := by
  have h := congrArg (fun φ => φ.hom x) ((Φ t).comm i j)
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at h
  exact h.symm

theorem d_d {i j l : ℤ} (x : M.X i) : (M.d j l).hom ((M.d i j).hom x) = 0 := by
  have h := congrArg (fun φ => φ.hom x) (M.d_comp_d i j l)
  simpa only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_zero, LinearMap.zero_apply] using h

include hΦ in
theorem ker_step (T a : ℕ → 𝔄) (s c : A) (o p m q : ℤ)
    (regc : IsSMulRegular (M.X m) c)
    (divo : ∀ y : M.X o, ∃ w, s • w = y) (divp : ∀ y : M.X p, ∃ w, s • w = y)
    (hm : ∀ y : M.X m, (∃ u, (M.d m q).hom y = c • u) →
      ∃ n : ℕ, ∃ b : M.X p, ∃ e : M.X m, ((Φ (T n)).f m).hom y = (M.d p m).hom b + c • e)
    (hp : ∀ y : M.X p, (∃ u, (M.d p m).hom y = c • u) →
      ∃ n : ℕ, ∃ b : M.X o, ∃ e : M.X p, ((Φ (T n)).f p).hom y = (M.d o p).hom b + c • e)
    (x : M.X m) (hx : s • x = 0) (hdx : ∃ u, (M.d m q).hom x = c • u) :
    ∃ n₁ n₂ : ℕ, ∃ z : M.X p, ∃ w : M.X m, s • z = 0 ∧ s • w = 0 ∧
      ((Φ (T n₂ * a n₁ * T n₁)).f m).hom x = (M.d p m).hom z + c • w := by
  obtain ⟨n₁, b, e, h1⟩ := hm x hdx
  have hsx : s • ((Φ (T n₁)).f m).hom x = 0 := by
    rw [← LinearMap.map_smul, hx, map_zero]
  have hdb : (M.d p m).hom b = ((Φ (T n₁)).f m).hom x - c • e := by rw [h1]; abel
  have hy : ∃ u, (M.d p m).hom (((Φ (a n₁)).f p).hom (s • b)) = c • u := by
    refine ⟨-(((Φ (a n₁)).f m).hom (s • e)), ?_⟩
    rw [← operator_differential_compat, LinearMap.map_smul, hdb, smul_sub, hsx, zero_sub, smul_comm s c e, map_neg,
      LinearMap.map_smul, smul_neg]
  obtain ⟨n₂, f, g, h2⟩ := hp _ hy
  obtain ⟨f', rfl⟩ := divo f
  obtain ⟨g', rfl⟩ := divp g
  have key : ((Φ (T n₂ * a n₁ * T n₁)).f m).hom x =
      (M.d p m).hom (((Φ (T n₂)).f p).hom (((Φ (a n₁)).f p).hom b) - (M.d o p).hom f' - c • g') +
        c • (((Φ (T n₂)).f m).hom (((Φ (a n₁)).f m).hom e) + (M.d p m).hom g') := by
    rw [op_mul_apply M Φ hΦ, op_mul_apply M Φ hΦ, h1, map_add, map_add, LinearMap.map_smul, LinearMap.map_smul,
      operator_differential_compat, operator_differential_compat, map_sub, map_sub, d_d, LinearMap.map_smul, smul_add]
    abel
  have hsz : s • (((Φ (T n₂)).f p).hom (((Φ (a n₁)).f p).hom b) - (M.d o p).hom f' - c • g') = 0 := by
    rw [smul_sub, smul_sub, ← LinearMap.map_smul, ← LinearMap.map_smul, ← LinearMap.map_smul,
      smul_comm s c g', h2]
    abel
  refine ⟨n₁, n₂, _, _, hsz, ?_, key⟩
  apply regc
  have hcw : c • (((Φ (T n₂)).f m).hom (((Φ (a n₁)).f m).hom e) + (M.d p m).hom g') =
      ((Φ (T n₂ * a n₁ * T n₁)).f m).hom x -
        (M.d p m).hom (((Φ (T n₂)).f p).hom (((Φ (a n₁)).f p).hom b) - (M.d o p).hom f' - c • g') := by
    rw [key]; abel
  show c • s • _ = c • (0 : M.X m)
  rw [smul_comm c s, hcw, smul_sub, ← LinearMap.map_smul, hx, map_zero, ← LinearMap.map_smul, hsz,
    map_zero, sub_zero, smul_zero]

end Chase

section Chase2
variable {A : Type} [CommRing A] {𝔄 : Type 1} [Ring 𝔄] (M : ArtinAllFields.OperatorCalculus.Cx A) (Φ : 𝔄 → (M ⟶ M))
  (hΦ : ∀ t t', Φ (t * t') = Φ t' ≫ Φ t)

include hΦ in
theorem quot_step (T a : ℕ → 𝔄) (s γ c : A) (o p m q r : ℤ)
    (regc : ∀ i, IsSMulRegular (M.X i) c) (div : ∀ i, ∀ y : M.X i, ∃ w, s • w = y)
    (sw : ∀ y t : M.X r, s • t = 0 → γ • y = c • t → ∃ y', s • y' = 0 ∧ y = c • y')
    (hq : ∀ y : M.X q, (∃ u, (M.d q r).hom y = c • u) →
      ∃ n : ℕ, ∃ b : M.X m, ∃ e : M.X q, ((Φ (T n)).f q).hom y = (M.d m q).hom b + c • e)
    (hm : ∀ y : M.X m, (∃ u, (M.d m q).hom y = c • u) →
      ∃ n : ℕ, ∃ b : M.X p, ∃ e : M.X m, ((Φ (T n)).f m).hom y = (M.d p m).hom b + c • e)
    (hp : ∀ y : M.X p, (∃ u, (M.d p m).hom y = c • u) →
      ∃ n : ℕ, ∃ b : M.X o, ∃ e : M.X p, ((Φ (T n)).f p).hom y = (M.d o p).hom b + c • e)
    (x : M.X m) (hx : s • x = 0) (u u' : M.X q) (hu : s • u = 0) (hu' : s • u' = 0)
    (hdx : (M.d m q).hom x = γ • u + c • u') :
    ∃ n₁ n₂ n₃ n₄ : ℕ, ∃ z : M.X p, ∃ w w' : M.X m, s • z = 0 ∧ s • w = 0 ∧ s • w' = 0 ∧
      ((Φ (T n₄ * a n₃ * T n₃ * a n₂ * T n₂ * a n₁ * T n₁)).f m).hom x =
        (M.d p m).hom z + γ • w + c • w' := by
  have hdu : ∃ y', s • y' = 0 ∧ (M.d q r).hom u = c • y' := by
    refine sw _ (-(M.d q r).hom u') ?_ ?_
    · rw [smul_neg, ← LinearMap.map_smul, hu', map_zero, neg_zero]
    · have h0 := d_d M (i := m) (j := q) (l := r) x
      rw [hdx, map_add, LinearMap.map_smul, LinearMap.map_smul] at h0
      rw [smul_neg]
      exact eq_neg_of_add_eq_zero_left h0
  obtain ⟨y', -, hy'⟩ := hdu
  obtain ⟨n₁, n₂, z₁, w₁, hz₁, hw₁, h1⟩ :=
    ker_step M Φ hΦ T a s c p m q r (regc q) (div p) (div m) hq hm u hu ⟨y', hy'⟩
  have hx's : s • ((Φ (a n₂)).f m).hom (((Φ (T n₂ * a n₁ * T n₁)).f m).hom x - γ • z₁) = 0 := by
    rw [← LinearMap.map_smul, smul_sub, ← LinearMap.map_smul, hx, map_zero, smul_comm s γ, hz₁,
      smul_zero, sub_zero, map_zero]
  have hx'd : ∃ v, (M.d m q).hom (((Φ (a n₂)).f m).hom (((Φ (T n₂ * a n₁ * T n₁)).f m).hom x - γ • z₁))
      = c • v := by
    refine ⟨((Φ (a n₂)).f q).hom (γ • w₁ + ((Φ (T n₂ * a n₁ * T n₁)).f q).hom u'), ?_⟩
    rw [← operator_differential_compat, map_sub, ← operator_differential_compat, hdx, map_add, LinearMap.map_smul, LinearMap.map_smul, h1,
      ← LinearMap.map_smul ((Φ (a n₂)).f q).hom c]
    congr 1
    rw [LinearMap.map_smul, smul_add, smul_add, smul_comm γ c]
    abel
  obtain ⟨n₃, n₄, z₂, w₂, hz₂, hw₂, h2⟩ :=
    ker_step M Φ hΦ T a s c o p m q (regc m) (div o) (div p) hm hp _ hx's hx'd
  refine ⟨n₁, n₂, n₃, n₄, z₂, ((Φ (T n₄ * a n₃ * T n₃)).f m).hom (((Φ (a n₂)).f m).hom z₁), w₂,
    hz₂, ?_, hw₂, ?_⟩
  · rw [← LinearMap.map_smul, ← LinearMap.map_smul, hz₁, map_zero, map_zero]
  · have hw : T n₄ * a n₃ * T n₃ * a n₂ * T n₂ * a n₁ * T n₁ =
        (T n₄ * a n₃ * T n₃) * (a n₂ * (T n₂ * a n₁ * T n₁)) := by noncomm_ring
    rw [hw, op_mul_apply M Φ hΦ (T n₄ * a n₃ * T n₃), op_mul_apply M Φ hΦ (a n₂)]
    have hsplit : ((Φ (a n₂)).f m).hom (((Φ (T n₂ * a n₁ * T n₁)).f m).hom x) =
        ((Φ (a n₂)).f m).hom (((Φ (T n₂ * a n₁ * T n₁)).f m).hom x - γ • z₁) +
          γ • ((Φ (a n₂)).f m).hom z₁ := by
      rw [map_sub, LinearMap.map_smul]; abel
    rw [hsplit, map_add, h2, LinearMap.map_smul]
    abel

end Chase2

section TailPart
variable {𝔒 : Type} [CommRing 𝔒]

theorem mem_span_C_pow_smul_top_iff {ϖ : 𝔒} {j : ℕ} (N : ModuleCat.{0} (DiscRing₂ 𝔒)) (x : N) :
    x ∈ Ideal.span {(MvPowerSeries.C ϖ : DiscRing₂ 𝔒)} ^ j • (⊤ : Submodule (DiscRing₂ 𝔒) N) ↔
      ∃ u : N, (MvPowerSeries.C ϖ : DiscRing₂ 𝔒) ^ j • u = x := by
  rw [Ideal.span_singleton_pow, Submodule.ideal_span_singleton_smul,
    Submodule.mem_smul_pointwise_iff_exists]
  simp

theorem exists_torsion_eq_pow_smul [IsDomain 𝔒] (𝕄 : Tail 𝔒) {ϖ : 𝔒} (hϖ : ϖ ≠ 0) (j : ℕ) (N : ModuleCat.{0} (DiscRing₂ 𝔒))
    [Module.Flat (DiscRing₂ 𝔒) N] (y t : 𝕄.G.obj N) (ht : DiscRing₂.s 𝔒 • t = 0)
    (h : DiscRing₂.γ 𝔒 • y = (MvPowerSeries.C ϖ : DiscRing₂ 𝔒) ^ j • t) :
    ∃ y', DiscRing₂.s 𝔒 • y' = 0 ∧ y = (MvPowerSeries.C ϖ : DiscRing₂ 𝔒) ^ j • y' := by
  obtain ⟨v, w, hw, rfl⟩ := 𝕄.ι_surj N t ht
  have hcv : (𝕄.ι.app N).hom ((MvPowerSeries.C ϖ : DiscRing₂ 𝔒) ^ j • v) =
      DiscRing₂.γ 𝔒 • (y - (MvPowerSeries.C ϖ : DiscRing₂ 𝔒) ^ j • w) := by
    rw [LinearMap.map_smul, smul_sub, h, smul_add, smul_comm (DiscRing₂.γ 𝔒) _ w]
    abel
  have h2 := 𝕄.ι_inj N _ _ hcv
  have hv : v ∈ DiscRing₂.I 𝔒 • (⊤ : Submodule (DiscRing₂ 𝔒) N) :=
    mem_I_of_smul N (pow_ne_zero j hϖ) (by rwa [map_pow])
  obtain ⟨w'', hw'', hιv⟩ := iota_I 𝕄 N v hv
  refine ⟨w'' + w, by rw [smul_add, hw'', hw, add_zero], ?_⟩
  apply (𝕄.reg N).1
  show DiscRing₂.γ 𝔒 • y = DiscRing₂.γ 𝔒 • ((MvPowerSeries.C ϖ : DiscRing₂ 𝔒) ^ j • (w'' + w))
  rw [h, hιv, ← smul_add, smul_comm]

variable {𝔄 : Type 1} [Ring 𝔄] [Algebra (DiscRing₂ 𝔒) 𝔄] (𝕄 : Tail 𝔒) {Y : ArtinAllFields.OperatorCalculus.Cx (DiscRing₂ 𝔒)}
  (op : 𝔄 →ₐ[DiscRing₂ 𝔒] End Y)

omit [Ring 𝔄] [Algebra (DiscRing₂ 𝔒) 𝔄] in
theorem iota_d (i j : ℤ) (v : Y.X i) :
    ((𝕄.cx.obj Y).d i j).hom ((𝕄.ι.app (Y.X i)).hom v) = (𝕄.ι.app (Y.X j)).hom ((Y.d i j).hom v) := by
  have h := congrArg (fun φ => φ.hom v) (𝕄.ι.naturality (Y.d i j))
  simp only [Functor.id_map, ModuleCat.hom_comp, LinearMap.comp_apply] at h
  exact h.symm

theorem iota_op (t : 𝔄) (i : ℤ) (v : Y.X i) :
    ((𝕄.cx.map (op t)).f i).hom ((𝕄.ι.app (Y.X i)).hom v) =
      (𝕄.ι.app (Y.X i)).hom (((op t).f i).hom v) := by
  have h := congrArg (fun φ => φ.hom v) (𝕄.ι.naturality ((op t).f i))
  simp only [Functor.id_map, ModuleCat.hom_comp, LinearMap.comp_apply] at h
  exact h.symm

theorem kill_of {ϖ : 𝔒} (T : ℕ → 𝔄) (k : ℤ) (j : ℕ)
    (hT : ∀ m, k - 1 ≤ m → m ≤ k + 1 → ∀ y ∈ cyc (𝕄.cx.obj Y) (Ideal.span {(MvPowerSeries.C ϖ : DiscRing₂ 𝔒)} ^ j) m,
      ∃ n : ℕ, ((𝕄.cx.map (op (T n))).f m).hom y ∈ boundary₂ (𝕄.cx.obj Y) (Ideal.span {(MvPowerSeries.C ϖ : DiscRing₂ 𝔒)} ^ j) m)
    (m : ℤ) (h1 : k - 1 ≤ m) (h2 : m ≤ k + 1) (p q : ℤ) (hp : p + 1 = m) (hq : m + 1 = q) :
    ∀ y : (𝕄.cx.obj Y).X m, (∃ u, ((𝕄.cx.obj Y).d m q).hom y = (MvPowerSeries.C ϖ : DiscRing₂ 𝔒) ^ j • u) →
      ∃ n : ℕ, ∃ b : (𝕄.cx.obj Y).X p, ∃ e : (𝕄.cx.obj Y).X m,
        ((𝕄.cx.map (op (T n))).f m).hom y = ((𝕄.cx.obj Y).d p m).hom b + (MvPowerSeries.C ϖ : DiscRing₂ 𝔒) ^ j • e := by
  subst hq
  obtain rfl : p = m - 1 := by omega
  rintro y ⟨u, hu⟩
  have hy : y ∈ cyc (𝕄.cx.obj Y) (Ideal.span {(MvPowerSeries.C ϖ : DiscRing₂ 𝔒)} ^ j) m := by
    show dif (𝕄.cx.obj Y) m (m + 1) y ∈
      Ideal.span {(MvPowerSeries.C ϖ : DiscRing₂ 𝔒)} ^ j • (⊤ : Submodule (DiscRing₂ 𝔒) ((𝕄.cx.obj Y).X (m + 1)))
    rw [mem_span_C_pow_smul_top_iff]
    exact ⟨u, hu.symm⟩
  obtain ⟨n, hn⟩ := hT m h1 h2 y hy
  obtain ⟨y₁, hy₁, y₂, hy₂, hsum⟩ := Submodule.mem_sup.mp hn
  obtain ⟨b, rfl⟩ := LinearMap.mem_range.mp hy₁
  obtain ⟨e, rfl⟩ := (mem_span_C_pow_smul_top_iff _ _).mp hy₂
  exact ⟨n, b, e, hsum.symm⟩

end TailPart

end TransferAux


theorem transfer {𝔒 : Type} [CommRing 𝔒] [IsDomain 𝔒] [IsDiscreteValuationRing 𝔒] [ArtinSoluble.CA.IsCNL 𝔒] {𝔄 : Type 1} [Ring 𝔄] [Algebra (DiscRing₂ 𝔒) 𝔄] (𝕄 : Tail 𝔒) {ϖ : 𝔒} (irr : Irreducible ϖ) {Y : ArtinAllFields.OperatorCalculus.Cx (DiscRing₂ 𝔒)} (flat : ∀ i, Module.Flat (DiscRing₂ 𝔒) (Y.X i))
    (op : 𝔄 →ₐ[DiscRing₂ 𝔒] End Y) (T : ℕ → 𝔄) (k : ℤ) (j : ℕ)
    (hT : ∀ m, k - 1 ≤ m → m ≤ k + 1 → ∀ y ∈ cyc (𝕄.cx.obj Y) (Ideal.span {(MvPowerSeries.C ϖ : DiscRing₂ 𝔒)} ^ j) m,
      ∃ n : ℕ, ((𝕄.cx.map (op (T n))).f m).hom y ∈ boundary₂ (𝕄.cx.obj Y) (Ideal.span {(MvPowerSeries.C ϖ : DiscRing₂ 𝔒)} ^ j) m)
    (a : ℕ → 𝔄) (v : Y.X k) (hv : v ∈ cyc Y (J ϖ j) k) :
    ∃ n₁ n₂ n₃ n₄ : ℕ, ((op (T n₄ * a n₃ * T n₃ * a n₂ * T n₂ * a n₁ * T n₁)).f k).hom v ∈ boundary₂ Y (J ϖ j) k := by
  open TransferAux in
  have hϖ : ϖ ≠ 0 := irr.ne_zero
  have hΦ : ∀ t t' : 𝔄, 𝕄.cx.map (op (t * t')) = 𝕄.cx.map (op t') ≫ 𝕄.cx.map (op t) := by
    intro t t'
    rw [map_mul, End.mul_def, Functor.map_comp]
  have regc : ∀ i, IsSMulRegular ((𝕄.cx.obj Y).X i) ((MvPowerSeries.C ϖ : DiscRing₂ 𝔒) ^ j) := by
    intro i
    have := flat i
    have h := (𝕄.reg (Y.X i)).2 (ϖ ^ j) (pow_ne_zero j hϖ)
    rwa [map_pow] at h
  have div : ∀ i, ∀ y : (𝕄.cx.obj Y).X i, ∃ w, DiscRing₂.s 𝔒 • w = y := fun i y => 𝕄.div (Y.X i) y
  have hv' : (Y.d k (k + 1)).hom v ∈ DiscRing₂.I 𝔒 • (⊤ : Submodule (DiscRing₂ 𝔒) (Y.X (k + 1))) ⊔
      Ideal.span {(MvPowerSeries.C ϖ : DiscRing₂ 𝔒)} ^ j • (⊤ : Submodule (DiscRing₂ 𝔒) (Y.X (k + 1))) := by
    have h : (Y.d k (k + 1)).hom v ∈ J ϖ j • (⊤ : Submodule (DiscRing₂ 𝔒) (Y.X (k + 1))) := hv
    rwa [J, Submodule.sup_smul] at h
  obtain ⟨i₀, hi₀, p₀, hp₀, hsum⟩ := Submodule.mem_sup.mp hv'
  obtain ⟨p₁, rfl⟩ := (mem_span_C_pow_smul_top_iff _ _).mp hp₀
  obtain ⟨w₀, hw₀, hιi⟩ := iota_I 𝕄 (Y.X (k + 1)) i₀ hi₀
  have hdx : ((𝕄.cx.obj Y).d k (k + 1)).hom ((𝕄.ι.app (Y.X k)).hom v) =
      DiscRing₂.γ 𝔒 • w₀ + (MvPowerSeries.C ϖ : DiscRing₂ 𝔒) ^ j • (𝕄.ι.app (Y.X (k + 1))).hom p₁ := by
    rw [iota_d, ← hsum, map_add, hιi, LinearMap.map_smul]
  have := flat (k + 1 + 1)
  obtain ⟨n₁, n₂, n₃, n₄, z, w, w', hz, -, hw', hword⟩ :=
    quot_step (𝕄.cx.obj Y) (fun t => 𝕄.cx.map (op t)) hΦ T a (DiscRing₂.s 𝔒) (DiscRing₂.γ 𝔒)
      ((MvPowerSeries.C ϖ : DiscRing₂ 𝔒) ^ j) (k - 1 - 1) (k - 1) k (k + 1) (k + 1 + 1) regc div
      (exists_torsion_eq_pow_smul 𝕄 hϖ j (Y.X (k + 1 + 1)))
      (kill_of 𝕄 op T k j hT (k + 1) (by omega) (by omega) k (k + 1 + 1) (by omega) rfl)
      (kill_of 𝕄 op T k j hT k (by omega) (by omega) (k - 1) (k + 1) (by omega) rfl)
      (kill_of 𝕄 op T k j hT (k - 1) (by omega) (by omega) (k - 1 - 1) k (by omega) (by omega))
      _ (𝕄.s_ι (Y.X k) v) w₀ _ hw₀ (𝕄.s_ι _ _) hdx
  rw [iota_op] at hword
  have := flat (k - 1)
  have := flat k
  obtain ⟨z₀, z₁, -, rfl⟩ := 𝕄.ι_surj (Y.X (k - 1)) z hz
  obtain ⟨w₀', w₁', -, rfl⟩ := 𝕄.ι_surj (Y.X k) w' hw'
  obtain ⟨z₀, rfl⟩ : ∃ z' : Y.X (k - 1), z' = z₀ := ⟨z₀, rfl⟩
  obtain ⟨w₀', rfl⟩ : ∃ w'' : Y.X k, w'' = w₀' := ⟨w₀', rfl⟩
  obtain ⟨w, rfl⟩ : ∃ w'' : 𝕄.G.obj (Y.X k), w'' = w := ⟨w, rfl⟩
  refine ⟨n₁, n₂, n₃, n₄, ?_⟩
  set wv := ((op (T n₄ * a n₃ * T n₃ * a n₂ * T n₂ * a n₁ * T n₁)).f k).hom v with hwv
  have hword' : (𝕄.ι.app (Y.X k)).hom wv =
      (𝕄.G.map (Y.d (k - 1) k)).hom ((𝕄.ι.app (Y.X (k - 1))).hom z₀ + DiscRing₂.γ 𝔒 • z₁) +
        DiscRing₂.γ 𝔒 • w +
        (MvPowerSeries.C ϖ : DiscRing₂ 𝔒) ^ j • ((𝕄.ι.app (Y.X k)).hom w₀' + DiscRing₂.γ 𝔒 • w₁') := hword
  have nat : (𝕄.ι.app (Y.X k)).hom ((Y.d (k - 1) k).hom z₀) =
      (𝕄.G.map (Y.d (k - 1) k)).hom ((𝕄.ι.app (Y.X (k - 1))).hom z₀) := by
    have h := congrArg (fun φ => φ.hom z₀) (𝕄.ι.naturality (Y.d (k - 1) k))
    simp only [Functor.id_map, ModuleCat.hom_comp, LinearMap.comp_apply] at h
    exact h
  have key : (𝕄.ι.app (Y.X k)).hom (wv - (Y.d (k - 1) k).hom z₀ -
      (MvPowerSeries.C ϖ : DiscRing₂ 𝔒) ^ j • w₀') =
      DiscRing₂.γ 𝔒 • ((𝕄.G.map (Y.d (k - 1) k)).hom z₁ + w +
        (MvPowerSeries.C ϖ : DiscRing₂ 𝔒) ^ j • w₁') := by
    rw [map_sub, map_sub, hword', nat]
    simp only [map_add, LinearMap.map_smul, smul_add]
    rw [smul_comm (DiscRing₂.γ 𝔒) ((MvPowerSeries.C ϖ : DiscRing₂ 𝔒) ^ j)]
    abel
  have hmem := 𝕄.ι_inj (Y.X k) _ _ key
  show wv ∈ (dif Y (k - 1) k).range ⊔ J ϖ j • (⊤ : Submodule (DiscRing₂ 𝔒) (Y.X k))
  refine Submodule.mem_sup.mpr ⟨(Y.d (k - 1) k).hom z₀, ⟨z₀, rfl⟩,
    (MvPowerSeries.C ϖ : DiscRing₂ 𝔒) ^ j • w₀' + (wv - (Y.d (k - 1) k).hom z₀ -
      (MvPowerSeries.C ϖ : DiscRing₂ 𝔒) ^ j • w₀'),
    ?_, by abel⟩
  refine Submodule.add_mem _ ?_ ?_
  · exact Submodule.smul_mono_left le_sup_right ((mem_span_C_pow_smul_top_iff _ _).mpr ⟨w₀', rfl⟩)
  · exact Submodule.smul_mono_left le_sup_left hmem


end ArtinAllFieldsProofs.FiniteSlopeHomology
