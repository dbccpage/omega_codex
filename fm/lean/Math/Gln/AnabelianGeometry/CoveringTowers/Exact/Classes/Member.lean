import Gln.AnabelianGeometry.CoveringTowers.Exact.Basic.Faithful
import Gln.AnabelianGeometry.CoveringTowers.Exact.Classes.Induction
import Gln.AnabelianGeometry.CoveringTowers.Exact.Members.Steps

set_option autoImplicit false

noncomputable section

namespace MainClauses.AnabelianReciprocity.Tower.Exact.Classes

open Characters Filter Matrix Topology

variable {p g n m k : ℕ} [Fact p.Prime]

section General

variable {E : Type} [Group E]

theorem exists_inv_mul_mem {U N : Subgroup E} [N.Normal] {x : E} (h : x ∈ U ⊔ N) :
    ∃ u : U, u.1⁻¹ * x ∈ N := by
  obtain ⟨u, hu, y, hy, rfl⟩ := Subgroup.mem_sup_of_normal_right.1 h
  exact ⟨⟨u, hu⟩, by simpa⟩

theorem exists_extension {R : Type} [Monoid R] {U : Subgroup E} (N : Subgroup E) [N.Normal] (V : U →* R)
    (h : ∀ u : U, u.1 ∈ N → V u = 1) :
    ∃ F : ↥(U ⊔ N) →* R, ∀ x (u : U), u.1⁻¹ * x.1 ∈ N → F x = V u := by
  choose r hr using fun x : ↥(U ⊔ N) => exists_inv_mul_mem x.2
  simp only [← QuotientGroup.eq] at hr ⊢
  have key (x) (u : U) (hu : (u.1 : E ⧸ N) = x.1) : V (r x) = V u := by
    rw [← mul_inv_cancel_left u (r x), map_mul,
      h (u⁻¹ * r x) (QuotientGroup.eq.1 (hu.trans (hr x).symm)), mul_one]
  exact ⟨⟨⟨fun x => V (r x), (key 1 1 rfl).trans V.map_one⟩,
    fun x y => (key _ _ (by simp [hr])).trans (V.map_mul _ _)⟩, key⟩

theorem exists_scalar_twist [NeZero k] {ζ : PadicAlgCl p} (hζ : ζ ^ k = 1) (f : E → ZMod k)
    (hf : ∀ x y, f (x * y) = f x + f y) (V : E →* Matrix (Fin n) (Fin n) (PadicAlgCl p)) :
    ∃ V' : E →* Matrix (Fin n) (Fin n) (PadicAlgCl p), ∀ x, V' x = ζ ^ (f x).val • V x := by
  have : f 1 = 0 := by simpa using hf 1 1
  refine ⟨⟨⟨fun x => ζ ^ (f x).val • V x, by simp [this]⟩, fun x y => ?_⟩, fun _ => rfl⟩
  simp only [hf, ZMod.val_add, ← pow_eq_pow_mod _ hζ, pow_add, map_mul, smul_mul_smul_comm]

theorem pow_val_neg [NeZero k] {ζ : PadicAlgCl p} (hζ : ζ ^ k = 1) (x : ZMod k) :
    ζ ^ (-x).val = ζ⁻¹ ^ x.val :=
  ((AddChar.zmodChar k hζ).map_neg_eq_inv x).trans (inv_pow _ _).symm

theorem exists_eq_pow_val {ω : PadicAlgCl p} (hω : IsPrimitiveRoot ω p)
    {ε : AddChar (ZMod p) (PadicAlgCl p)} (hε : Function.Injective ε) :
    ∃ c ≠ 0, ∀ x, ε x = ω ^ (c * x).val := by
  obtain ⟨c, -, hc⟩ := hω.eq_pow_of_pow_eq_one (ξ := ε 1) (by simp [← ε.map_nsmul_eq_pow])
  have (x : ZMod p) : ε x = ω ^ (c * x).val := by
    rw [ZMod.val_mul, ZMod.val_natCast, Nat.mod_mul_mod, ← pow_eq_pow_mod _ hω.pow_eq_one, pow_mul, hc]
    simp [← ε.map_nsmul_eq_pow]
  exact ⟨c, fun h => one_ne_zero (hε (by simp [this, h])), this⟩

variable (V : E →* Matrix (Fin n) (Fin n) (PadicAlgCl p))

theorem contragredient_apply (x : E) : contragredient V x = (V x⁻¹)ᵀ := rfl

end General

variable {G : ProfiniteGrp.{0}} {ρ : FullRepresentation p g G} {Φ : Extension (SurfaceGroup p g) G}
  {V₀ : derived Φ.kernel 1 →* Matrix (Fin n) (Fin n) (PadicAlgCl p)}
  {ψ : derived Φ.kernel 1 →ₜ* Multiplicative ℤ_[p]}

theorem isPrimitiveRoot_pow (D : RootTwist V₀ ψ k) : IsPrimitiveRoot (D.root ^ p ^ k) p :=
  D.isPrimitiveRoot.pow (NeZero.pos _) (pow_succ _ _)

def dualTwist (D : RootTwist V₀ ψ k) : RootTwist (contragredient V₀) ψ k where
  root := D.root⁻¹
  isPrimitiveRoot := D.isPrimitiveRoot.inv
  level := D.level
  isOpenIn := D.isOpenIn
  rep := contragredient D.rep
  rep_level x hx := (ker_contragredient D.rep).ge (D.rep_level x hx)
  rep_derived x := by
    rw [contragredient_apply, ← map_inv, D.rep_derived, map_inv ψ, toAdd_inv, map_neg,
      pow_val_neg D.isPrimitiveRoot.pow_eq_one]
    rfl

def IsIrreducibleTwist (D : RootTwist V₀ ψ k) (S : Finset (DualModule Φ)) : Prop :=
  ∀ (L : Subgroup Φ.group) (σ : L →* Matrix (Fin n) (Fin n) (PadicAlgCl p)), D.IsDeepTwist S σ →
    ∀ Z, IsStableSpace (magnusKernel Φ (derived Φ.kernel 1) ⊓ centralizerModulo Φ.kernel D.level) σ Z →
      (∀ z ∈ Z, ∃ v, z = fun x => σ x *ᵥ v - v) ∨ ∀ z, IsCocycle σ z → z ∈ Z

section Twist

variable {D : RootTwist V₀ ψ k} {S : Finset (DualModule Φ)} {L : Subgroup Φ.group}
  {σ : L →* Matrix (Fin n) (Fin n) (PadicAlgCl p)} (hσ : D.IsDeepTwist S σ)
include hσ

theorem isDeepTwist_mono {S' : Finset (DualModule Φ)} (h : S' ⊆ S) : D.IsDeepTwist S' σ :=
  let ⟨h₁, h₂, η, hη, hσ⟩ := hσ
  ⟨h₁, h₂, η, hη.mono h, hσ⟩

theorem isDeepTwist_dual : (dualTwist D).IsDeepTwist S (contragredient σ) := by
  obtain ⟨h₁, h₂, η, hη, hσ⟩ := hσ
  refine ⟨h₁, h₂, η, hη, fun x => ?_⟩
  rw [contragredient_apply, hσ, η.map_inv, pow_val_neg (isPrimitiveRoot_pow D).pow_eq_one, ← inv_pow]
  rfl

variable [Fintype (Φ.kernel ⧸ L.subgroupOf Φ.kernel)]
  {θ : Φ.kernel →* Matrix (Fin m) (Fin m) (PadicAlgCl p)}
  (I : Induced (L.subgroupOf Φ.kernel) (extendByZero Φ.kernel σ) θ)
include I

theorem ker_induced : IsOpen (θ.ker : Set Φ.kernel) ∧
    (D.level ⊓ proPFrattini p (derived Φ.kernel 1)).subgroupOf Φ.kernel ≤ θ.ker := by
  obtain ⟨h₁, h₂, η, hη, hσ⟩ := hσ
  have hL := η.ker.normalCore_le.trans η.isOpenIn_ker.le
  have : (D.level ⊓ η.ker.normalCore).subgroupOf Φ.kernel ≤ θ.ker :=
    I.le_ker (fun x hx => hL hx.2) fun x hx => by
      rw [extendByZero_of_mem _ (hL hx.2), hσ, D.rep_level _ hx.1,
        η.mem_ker.1 (η.ker.normalCore_le hx.2), ZMod.val_zero, pow_zero, one_smul]
  exact ⟨Subgroup.isOpen_mono this (D.isOpenIn.inf (η.isOpenIn_ker.trans hη.isOpenIn).normalCore).isOpen,
    fun x hx => this ⟨hx.1, Subgroup.normal_le_normalCore.2 ((proPFrattini_mono h₁).trans
      (η.proPFrattini_le_ker (hη.isOpenIn.isClosed Φ.isClosed_kernel))) hx.2⟩⟩

theorem span_induced (hV : Submodule.span (PadicAlgCl p) (Set.range V₀) = ⊤)
    (hS : ∀ s : DualModule Φ, D.level ⊓ derived Φ.kernel 1 ≤ s.ker → s ∈ S) :
    Submodule.span (PadicAlgCl p) (Set.range θ) = ⊤ := by
  obtain ⟨h₁, h₂, η, hη, hσ⟩ := hσ
  have h0 := D.isPrimitiveRoot.ne_zero (NeZero.ne _)
  refine I.span_eq_top (top_unique (hV ▸ Submodule.span_le.2 ?_)) fun y hy => ?_
  · rintro _ ⟨x, rfl⟩
    refine (Submodule.smul_mem_iff _ (pow_ne_zero ((ψ x).toAdd.toZModPow (k + 1)).val h0)).1
      ((Submodule.smul_mem_iff _ (pow_ne_zero (η ⟨x, h₁ x.2⟩).val (pow_ne_zero (p ^ k) h0))).1
        (Submodule.subset_span ⟨⟨x, derived_kernel_le Φ 1 x.2⟩, ?_⟩))
    rw [extendByZero_of_mem _ (by exact h₁ x.2), hσ, ← D.rep_derived]
    rfl
  obtain ⟨w, hw, hne⟩ := SetLike.not_le_iff_exists.1 fun h =>
    hy (hη.stabilizer y y.2 (Submodule.subset_span (hS _ h)))
  refine ⟨⟨w, derived_kernel_le Φ 1 hw.2⟩,
    fun x => (D.root ^ p ^ k) ^ (act x.1 (restrict h₁ η) ⟨w, hw.2⟩).val, fun h => hne ?_, fun x => ?_⟩
  · refine (Characters.mem_ker _ (x := ⟨w, hw.2⟩)).2 ?_
    rw [Characters.sub_apply,
      ← ZMod.val_injective p ((isPrimitiveRoot_pow D).pow_inj (ZMod.val_lt _) (ZMod.val_lt _) h)]
    simp
  · have hx := Subgroup.Normal.conj_mem' inferInstance w hw x.1
    refine ⟨h₁ hx.2, ?_⟩
    rw [extendByZero_of_mem _ (by exact h₁ hx.2), hσ, D.rep_level _ (by exact hx.1)]
    simp [act_apply]

theorem hasIrreducibleMember_induced (hρ : Φ.LiesOver ρ) (hD : IsIrreducibleTwist D S) :
    HasIrreducibleMember ρ Φ θ := by
  intro Z hB hZ hC
  have hL : L ≤ Φ.kernel := let ⟨_, _, _, hη, _⟩ := hσ; hη.isOpenIn.le
  let R := (I.proj.mulVecLin.compLeft L).comp (LinearMap.funLeft (PadicAlgCl p) _ (Subgroup.inclusion hL))
  have hR (z) (x : L) : R z x = I.proj *ᵥ z (Subgroup.inclusion hL x) := rfl
  have hθ (x : L) (v) : I.proj *ᵥ θ (Subgroup.inclusion hL x) *ᵥ v = σ x *ᵥ I.proj *ᵥ v := by
    rw [mulVec_mulVec, I.proj_mul (by exact x.2), extendByZero_of_mem _ (by exact x.2), mulVec_mulVec]
    rfl
  have boundary (v) : R (fun x => θ x *ᵥ I.incl *ᵥ v - I.incl *ᵥ v) = fun x => σ x *ᵥ v - v :=
    funext fun x => by rw [hR, mulVec_sub, hθ, mulVec_mulVec v, I.proj_mul_incl, one_mulVec]
  have cocycle (z) (hz : IsCocycle θ z) : IsCocycle σ (R z) :=
    ⟨continuous_const.matrix_mulVec (hz.1.comp (continuous_inclusion hL)),
      fun x y => by rw [hR, map_mul, hz.2, mulVec_add, hθ, hR, hR]⟩
  have shapiro {z z'} (hz : IsCocycle θ z) (hz' : IsCocycle θ z') (h : R z = R z') :
      ∃ v, z = (fun x => θ x *ᵥ v - v) + z' := by
    simp only [← sub_eq_iff_eq_add]
    exact I.exists_eq_coboundary (fun x y => by simp only [Pi.sub_apply, hz.2, hz'.2, mulVec_sub]; abel)
      fun x hx => (mulVec_sub ..).trans (sub_eq_zero.2 (congrFun h ⟨x, hx⟩))
  refine (hD L σ hσ (Z.map R) ⟨fun v => ⟨_, hB _, boundary v⟩, ?_, ?_⟩).imp
    (fun h z hz => ?_) fun h z hz => ?_
  · rintro _ ⟨z, hz, rfl⟩
    exact cocycle z (hZ z hz)
  · rintro c hc _ _ ⟨z, hz, rfl⟩
    refine ⟨_, hC c ((layerAction_eq_id_iff hρ).1 (layerAction_of_mem_magnusKernel hc.1))
      (fun x => ?_) z hz, rfl⟩
    have : θ (MulAut.conjNormal c x * x⁻¹) = 1 :=
      (ker_induced hσ I).2 ⟨mem_centralizerModulo.1 hc.2 x x.2, mem_magnusKernel.1 hc.1 x x.2⟩
    rw [← inv_mul_cancel_right (MulAut.conjNormal c x) x, map_mul, this, one_mul]
  · obtain ⟨v, hv⟩ := h _ ⟨z, hz, rfl⟩
    obtain ⟨w, rfl⟩ := shapiro (hZ z hz) (hZ _ (hB _)) (hv.trans (boundary v).symm)
    exact ⟨w + I.incl *ᵥ v, funext fun x => by simp only [Pi.add_apply, mulVec_add]; abel⟩
  · obtain ⟨z', hz', he⟩ := h _ (cocycle z hz)
    obtain ⟨w, rfl⟩ := shapiro hz (hZ z' hz') he.symm
    exact add_mem (hB w) hz'

end Twist

def AgreeOn (a b : Iwasawa p Φ.kernel) (f : Φ.kernel → PadicAlgCl p) : Prop :=
  ∀ᶠ O in atBot, ∃ ω, IsOfFinOrder ω ∧ riemannSum a O f = ω * riemannSum b O f

omit [Fact p.Prime] in
theorem isOpenIn_inf_derived {N : Subgroup Φ.group} (h : IsOpenIn N Φ.kernel) :
    IsOpenIn (N ⊓ derived Φ.kernel 1) (derived Φ.kernel 1) :=
  let ⟨_, hs, h⟩ := h.exists_nhds
  .of_nhds inf_le_right hs fun x hx hd => ⟨h x hx (derived_kernel_le Φ 1 hd), hd⟩

variable (h : Setting ρ Φ) {e : Φ.group} {a b : Iwasawa p Φ.kernel}
  (hab : AgreeOnIrreducibleMembers ρ Φ e a b) (hn : 0 < n)
  (hV : Submodule.span (PadicAlgCl p) (Set.range V₀) = ⊤)
include h hab hn hV

theorem agreeOn_deepTwist (D : RootTwist V₀ ψ k) (h₁ : ∃ S, IsIrreducibleTwist D S)
    (h₂ : ∃ S, IsIrreducibleTwist (dualTwist D) S) (B₀ : Matrix (Fin n) (Fin n) (PadicAlgCl p)) :
    ∀ᶠ S in atTop, ∀ (L : Subgroup Φ.group) (he : ∀ x ∈ L, e * x * e⁻¹ ∈ L)
      (σ : L →* Matrix (Fin n) (Fin n) (PadicAlgCl p)), D.IsDeepTwist S σ →
      (∀ x : L, σ ⟨_, he x x.2⟩ * B₀ = B₀ * σ x) →
        AgreeOn a b (cosetInduction Φ.kernel e fun x => (σ x * B₀).trace) := by
  obtain ⟨S₁, h₁⟩ := h₁
  obtain ⟨S₂, h₂⟩ := h₂
  obtain ⟨S₃, h₃⟩ := exists_isDeep_le_relIndex Φ h.two_le 2
  have h₄ := finite_setOf_le_ker (p := p) (isOpenIn_inf_derived D.isOpenIn)
  filter_upwards [eventually_ge_atTop S₁, eventually_ge_atTop S₂, eventually_ge_atTop S₃,
    eventually_ge_atTop h₄.toFinset] with S hS₁ hS₂ hS₃ hS₄ L he σ hσ hB₀
  obtain ⟨_, -, η, hη, -⟩ := id hσ
  have := hη.isOpenIn.finiteIndex Φ.isClosed_kernel
  have := Fintype.ofFinite (Φ.kernel ⧸ L.subgroupOf Φ.kernel)
  obtain ⟨θ, ⟨I⟩⟩ := (isHomOn_extendByZero Φ.kernel σ).exists_induced
  obtain ⟨B, hB, ht⟩ := I.exists_intertwiner (MulAut.conjNormal e) (fun x => he x) B₀ fun x hx => by
    rw [extendByZero_of_mem _ (by exact he x hx), extendByZero_of_mem _ hx]
    exact hB₀ ⟨x, hx⟩
  have hθ := (ker_induced hσ I).1
  have hspan := span_induced hσ I hV fun s hs => hS₄ (h₄.mem_toFinset.2 hs)
  have : (extendByZero Φ.kernel fun x => (σ x * B₀).trace) =
      fun x => (extendByZero Φ.kernel σ x * B₀).trace :=
    funext fun x => by unfold extendByZero; split_ifs <;> simp
  rw [cosetInduction, this, funext ht]
  filter_upwards [eventually_le_atBot (⟨⟨θ.ker, hθ⟩, θ.normal_ker⟩ : OpenNormalSubgroup Φ.kernel)] with O hO
  rw [riemannSum_trace a hθ hO, riemannSum_trace b hθ hO]
  obtain rfl | h0 := eq_or_ne B 0
  · exact ⟨1, .one, by simp⟩
  exact hab _ θ hθ B (Nat.mul_le_mul (h₃ L _ (hη.mono hS₃)) hn) hspan (isUnit_of_intertwines hspan hB h0) hB
    (hasIrreducibleMember_induced (isDeepTwist_mono hσ hS₁) I h.liesOver h₁)
    (hasIrreducibleMember_induced (isDeepTwist_dual (isDeepTwist_mono hσ hS₂)) I.dual h.liesOver h₂)

theorem eventually_agreeOn (hirr : IrreducibleStep Φ) (hopen : IsOpen (V₀.ker : Set (derived Φ.kernel 1)))
    {B₀ : Matrix (Fin n) (Fin n) (PadicAlgCl p)} (hB₀ : ∀ x, V₀ (MulAut.conjNormal e x) * B₀ = B₀ * V₀ x)
    {ε : AddChar (ZMod p) (PadicAlgCl p)} (hε : Function.Injective ε) :
    ∀ᶠ S₀ in atTop, ∀ ψ, Avoids ψ S₀ → (∀ x, ψ (MulAut.conjNormal e x) = ψ x) →
      ∀ᶠ k in atTop, ∀ (j : ℕ) (ζ : PadicAlgCl p), ζ ^ p ^ j = 1 → ζ ^ p ^ k ≠ 1 →
        ∀ᶠ O : OpenNormalSubgroup Φ.group in atBot, ∀ᶠ S in atTop,
          ∀ (L : Subgroup Φ.group) (hL : derived Φ.kernel 1 ≤ L) (he : ∀ x ∈ L, e * x * e⁻¹ ∈ L)
            (η : Characters p L) (r : L → derived Φ.kernel 1), (∀ x : L, η ⟨_, he x x.2⟩ = η x) →
            (∀ c : ZMod p, c ≠ 0 → IsDeep Φ S L (restrict hL (c • η))) →
            (∀ x, (r x).1⁻¹ * x ∈ O.toSubgroup ⊓ Φ.kernel) →
            AgreeOn a b (cosetInduction Φ.kernel e fun x =>
              ε (η x) * ζ ^ ((ψ (r x)).toAdd.toZModPow j).val * (V₀ (r x) * B₀).trace) := by
  obtain ⟨S₁, h₁⟩ := hirr n V₀ hn hopen hV
  obtain ⟨S₂, h₂⟩ := hirr n (contragredient V₀) hn (by rwa [ker_contragredient]) (span_range_contragredient hV)
  filter_upwards [eventually_ge_atTop S₁, eventually_ge_atTop S₂] with S₀ hS₁ hS₂ ψ hψ heψ
  filter_upwards [eventually_forall_ge_atTop.2
    ((h₁ ψ fun s hs => hψ s (hS₁ hs)).and (h₂ ψ fun s hs => hψ s (hS₂ hs)))] with k₀ hk₀ j ζ hj hne
  clear h₁ h₂
  obtain ⟨k, hk, hkj, hζ⟩ : ∃ k, k₀ ≤ k ∧ k + 1 ≤ j ∧ IsPrimitiveRoot ζ (p ^ (k + 1)) := by
    obtain ⟨i, hi, ho⟩ := (Nat.dvd_prime_pow Fact.out).1 (orderOf_dvd_of_pow_eq_one hj)
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt (not_le.1 fun h : i ≤ k₀ =>
      hne (orderOf_dvd_iff_pow_eq_one.1 (ho ▸ pow_dvd_pow p h)))
    exact ⟨k₀ + d, by omega, hi, ho ▸ .orderOf ζ⟩
  obtain ⟨V, hV'⟩ := exists_scalar_twist hζ.pow_eq_one (fun x => (ψ x).toAdd.toZModPow (k + 1)) (by simp) V₀
  have : ∀ᶠ x in 𝓝 1, V x = 1 := by
    filter_upwards [hopen.mem_nhds (one_mem _), ((continuous_toAdd.comp (map_continuous ψ)).tendsto' 1 0
      (by simp)).eventually (eventually_dvd (NeZero.ne ((p ^ (k + 1) : ℕ) : ℤ_[p])))]
    rintro x (hx : V₀ x = 1) ⟨c, hc : (ψ x).toAdd = _⟩
    rw [hV', hx, hc, map_mul, map_natCast, ZMod.natCast_self, zero_mul, ZMod.val_zero, pow_zero, one_smul]
  obtain ⟨s, hs, hsub⟩ := (mem_nhds_subtype _ _ _).1 this
  obtain ⟨O₀, hO₀⟩ := Profinite.exists_openNormal_subset hs
  filter_upwards [eventually_le_atBot O₀] with O hO
  obtain ⟨F, hF⟩ := exists_extension (O.toSubgroup ⊓ Φ.kernel) V fun u hu => hsub (hO₀ (hO hu.1))
  let D : RootTwist V₀ ψ k := ⟨ζ, hζ, O.toSubgroup ⊓ Φ.kernel, .of_isOpen O.isOpen _, F,
    fun x hx => (hF x 1 (mul_mem (inv_mem (one_mem _)) hx)).trans V.map_one,
    fun x => (hF _ x (QuotientGroup.eq.1 rfl)).trans (hV' x)⟩
  filter_upwards [agreeOn_deepTwist h hab hn hV D ((hk₀ k hk).1 D) ((hk₀ k hk).2 _) B₀]
    with S hS L hL he η r heη hη hr
  have hle : L ≤ derived Φ.kernel 1 ⊔ O.toSubgroup ⊓ Φ.kernel := fun x hx =>
    Subgroup.mem_sup_of_normal_right.2 ⟨_, (r ⟨x, hx⟩).2, _, hr _, mul_inv_cancel_left _ x⟩
  obtain ⟨c, hc, hεc⟩ := exists_eq_pow_val (isPrimitiveRoot_pow D) hε
  obtain ⟨σ, hσ⟩ := exists_scalar_twist (isPrimitiveRoot_pow D).pow_eq_one ⇑(c • η) (c • η).map_mul
    (F.comp (Subgroup.inclusion hle))
  have key (x : L) (u : derived Φ.kernel 1) (hu : u.1⁻¹ * x ∈ O.toSubgroup ⊓ Φ.kernel) :
      σ x = (ε (η x) * ζ ^ ((ψ u).toAdd.toZModPow j).val) • V₀ u := by
    rw [hσ, MonoidHom.comp_apply, hF _ u (by exact hu), hV', hεc, ← PadicInt.cast_toZModPow _ _ hkj,
      ZMod.cast_eq_val, ZMod.val_natCast, ← pow_eq_pow_mod _ hζ.pow_eq_one, mul_smul]
    rfl
  have := hS L he σ ⟨hL, hle, c • η, hη c hc, hσ⟩ fun x => by
    rw [key x _ (hr x), key _ (MulAut.conjNormal e (r x)), heη, heψ, smul_mul_assoc, hB₀, mul_smul_comm]
    convert Subgroup.Normal.conj_mem inferInstance _ (hr x) e using 1
    simp [mul_assoc]
  simpa only [fun x => key x _ (hr x), smul_mul_assoc, trace_smul, smul_eq_mul] using this

end MainClauses.AnabelianReciprocity.Tower.Exact.Classes
