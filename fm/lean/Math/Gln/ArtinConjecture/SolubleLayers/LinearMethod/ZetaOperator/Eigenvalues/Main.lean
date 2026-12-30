import Gln.ArtinConjecture.SolubleLayers.LinearMethod.ZetaOperator.Eigenvalues.DirichletSeries
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.ZetaOperator.Eigenvalues.SmallLevel
noncomputable section
open Matrix Filter Topology NumberField IsDedekindDomain
namespace ArtinSoluble.L.Op.ZetaEigenvalues
open Z.K (cob cob_add cob_smul cob_zero cob_apply map_cob)
open ArtinGalois.Z (FiniteAdeles₈ FiniteAdelicGeneralLinear₂ iK cpt finitePlaceInclusion₂)
open C.Rec (Pole M)
open Loc
variable {p : ℕ} [Fact p.Prime] {𝔈 : Curve p} {k : Type} [Field k] [NumberField k] {Q : Quad p k 𝔈}
  {K : IntermediateField ℚ Qb} [NumberField K] [Algebra k K] {P : Type} [Fintype P] [DecidableEq P] {𝒦 : P → PField p}
  [∀ v, FiniteDimensional ℚ_[p] (𝒦 v)] {F : ∀ v, Model 𝔈 (𝒦 v)} {N : ℕ}
  {R δ δ' : Type} [CommRing R] [Fintype δ] [DecidableEq δ] [Fintype δ'] [DecidableEq δ'] {X : Frame Q K 𝒦} {𝒱 : Weight N} {U U₁ : Subgroup (FiniteAdelicGeneralLinear₂ K N)} {hU : IsNeat U} {ϰ : U →* ℂ_[p]ˣ}
  {S : Set (RamanujanSelberg.Pl K)} {χ : (FiniteAdeles₈ K)ˣ →ₜ* ℂ_[p]ˣ} {χ₀ : (FiniteAdeles₈ K)ˣ →* ℂ} {Φ : ∀ v, GL (Fin N) (𝒦 v) → ℂ_[p]} {φ : AdelicMatrix K N → ℂ_[p]}
  {f f' : Z.Form} {𝔭 : Periods Q} {Z : Zeta F N 𝔭 X} {s : Bool} {ε : ℤˣ} {𝔠 : Cut p}
open AdelicRules
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000

theorem posOn (h : X.IsCrit s 𝒱 χ f f') (v) : (F v).PosOn s 𝒱 (χ.comp (X.inc v)) :=
  ⟨h.alg v, fun _ => let ⟨i, e⟩ := 𝒱.isLeast.1; e ▸ (h.crit v _ i).2 ((F v).side_emb _ _)⟩

variable (X ϰ Φ) in
def sc (a : FiniteAdelicGeneralLinear₂ K N) : ℂ_[p] := nebentypusIndicator U ϰ (part (tame p K) a) * fp X Φ a

theorem cor_eq (a) : X.cor 𝒱 ϰ Φ a = sc X ϰ Φ a • X.rep 𝒱 a⁻¹ := rfl

theorem compact_sc (hU : IsNeat U) (cc : ∀ v, IsCc (Φ v)) : HasCompactSupport (sc X ϰ Φ) := by
  obtain ⟨j, c, e⟩ := exists_lift (N := N) X
  refine .of_support_subset_isCompact (hU.compact.mul ((isCompact_univ_pi fun v => (cc v).compact).image c)) fun a n =>
    ⟨_, mem_of_nebentypusIndicator_ne_zero (left_ne_zero_of_mul n), _, ⟨fun v => a.map (X.π v),
      fun v _ => subset_closure (Finset.prod_ne_zero_iff.1 (right_ne_zero_of_mul n) v (by simp)), rfl⟩, cpt_ext fun w => ?_⟩
  have e := e fun v => a.map (X.π v)
  by_cases t : w ∈ tame p K
  · simpa [t] using congrArg (cpt w) e.1
  · obtain ⟨v, rfl⟩ := X.range_place.ge t
    have := e.2 v
    rw [map_π X v, map_π X v] at this
    simp only [map_mul, cpt_part, if_neg t, one_mul]
    exact Units.ext (Matrix.map_injective (X.iso v).injective (congrArg Units.val this))

variable (X 𝒱 U₁ ϰ S χ χ₀ φ) in
def HasValue (θ : AdelicCochain K N ℂ (AllEmbeddings 𝒦 → 𝒱.d)) (x : ℂ) : Prop := ∀ (Φ : ∀ v, GL (Fin N) (𝒦 v) → ℂ_[p]) (Ψ c : FiniteAdelicGeneralLinear₂ K N → ℂ),
  (∀ a, Q.ι (Ψ a) = φ a.val * fp X Φ a / Q.ι (χ₀ (part (tame p K \ S)ᶜ a.det))) → (∀ a, Q.ι (c a) = sc X ϰ Φ a / Q.ι (χ₀ a.det)) →
  HasCompactSupport c → U₁ ≤ stab c →
    HasZeta (complexTwistedRep X.emb 𝒱 (ws X χ)) U₁ Ψ θ (x • fun t a => ∑ᶠ y : FiniteAdelicGeneralLinear₂ K N ⧸ U₁, c y.out • θ t (a * y.out))

section
variable (hU)
variable (m : Small p U₁ ϰ S χ₀) (cc : ∀ v, IsCc (Φ v)) (st : ∀ u ∈ U₁, ∀ v, GeneralLinearGroup.map (X.π v) u ∈ stab (Φ v))
include m st

theorem stab_sc : U₁ ≤ stab (sc X ϰ Φ) := fun u hu a => by
  have t := m.prod (tame p K) u hu
  simp only [sc, fp, map_mul, nebentypusIndicator_mul₂ (.inl (m.le _ t).1), nebentypusIndicator_mul₂ (.inr (m.le _ t).1), m.neb t, st u hu _ _, one_mul, mul_one, and_self]

include hU cc

theorem isCor_small : IsCor (X.level 𝒱 m.neat 1) (X.level 𝒱 m.neat 1) (X.cor 𝒱 ϰ Φ) :=
  ⟨(compact_sc hU cc).smul_right, fun ⟨u, hu⟩ ⟨v, hv⟩ a => by
    change ((1 : ℂ_[p]) • X.rep 𝒱 v) * X.cor 𝒱 ϰ Φ (u * a * v) * ((1 : ℂ_[p]) • X.rep 𝒱 u) = _
    simp only [one_smul, cor_eq, stab_sc m st hu _, stab_sc m st hv _, Matrix.smul_mul, Matrix.mul_smul, ← map_mul]
    congr 2; group⟩

theorem IsSeries.piece (H : IsSeries Z s ε) (h : X.IsSmoothHeckeCharacter χ χ₀) (crit : X.IsCrit s 𝒱 χ f f') (reg : IsReg 𝔠 S φ) (tw : IsTwist p S (toChar χ))
    (inv : ∀ u ∈ U₁, ∀ x, φ (u.val * x) = φ x ∧ φ (x * u.val) = φ x) (rφ : ∀ x, φ x ∈ Q.ι.fieldRange) (rϰ : ∀ a, nebentypusIndicator U ϰ a ∈ Q.ι.fieldRange)
    (rΦ : ∀ v g, Φ v g ∈ Q.ι.fieldRange) {θ x} (cl : IsClass (IsComplexCochain (complexTwistedRep X.emb 𝒱 (ws X χ)) U₁) (eulerAt K f') θ) (val : HasValue X 𝒱 U₁ ϰ S χ χ₀ φ θ x) :
    Z.op 𝔠 S (toChar χ) φ (X.t F s 𝒱 χ Φ) U₁ (ofComplexCochain X 𝒱 χ₀ θ) -
      (toChar χ (up K (𝔭.b s)) ^ N * (Q.ι ((ε : ℤ) * gam K 𝒱 (ws X χ) s * x) * kernelPeriod Q K 𝒱 (ws X χ) s (𝔭.Ω s))) •
        tr (GeneralLinearGroup.scalar _ (up K (𝔭.b s))) (hecke U₁ (X.cor 𝒱 ϰ Φ) (ofComplexCochain X 𝒱 χ₀ θ)) ∈ bd (X.level 𝒱 m.neat 1) := by
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ : ℂ_[p] →+ ℂ, ∀ x ∈ Q.ι.fieldRange, Q.ι (ℓ x) = x := by
    obtain ⟨ℓ, e⟩ := Q.ι.toAddMonoidHom.toRatLinearMap.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 Q.ι.injective)
    exact ⟨ℓ.toAddMonoidHom, by rintro _ ⟨x, rfl⟩; exact congrArg Q.ι (DFunLike.congr_fun e x)⟩
  have h1 (u) (hu : u ∈ U₁) := (m.le u hu).2.2
  let w (x : AdelicMatrix K N) := ext0 (fun y : FiniteAdelicGeneralLinear₂ K N => toChar χ (1 / y.det)) (pr S x)
  have wv {x} (a : FiniteAdelicGeneralLinear₂ K N) (e : pr S x = pr S a.val) : w x = (Q.ι (χ₀ (part S a.det)))⁻¹ := by
    simp only [w, e]
    rw [← Units.coe_map, LocalModelProperties.extendByZeroFromUnits_val, one_div, map_inv, det_part, χ_tame h reg.sub]
  have ex {x} (n : φ x ≠ 0) : ∃ a : FiniteAdelicGeneralLinear₂ K N, pr S x = pr S a.val := (reg.unit x n).imp fun a e => by rw [e, adelicProj_adelicProj, Set.inter_self]
  obtain ⟨φ', reg', eφ⟩ : ∃ φ' : AdelicMatrix K N → ℂ, IsReg 𝔠 S φ' ∧ ∀ x, Q.ι (φ' x) = w x * φ x := by
    have r := reg.twist tw.ray 1
    have n {x} : ℓ x ≠ 0 → x ≠ 0 := ne_zero_of_map
    refine ⟨ℓ ∘ fun x => w x * φ x, ⟨r.finite, r.sub, r.smooth.comp ℓ, fun x => congrArg ℓ (r.off_p x), r.compact.imp fun _ c => ⟨c.1, fun x => c.2 x ∘ n⟩,
      fun x => r.unit x ∘ n, r.supp, r.freq.imp fun _ c => ⟨c.1, fun y e => Tm.kill_map ℓ (c.2 y e)⟩⟩, fun x => hℓ (w x * φ x) ?_⟩
    by_cases n : φ x = 0
    · rw [n, mul_zero]; exact zero_mem _
    · rw [wv _ (ex n).choose_spec]; exact mul_mem (inv_mem ⟨_, rfl⟩) (rφ x)
  obtain ⟨Φ', cc', eΦ⟩ : ∃ Φ' : ∀ v, GL (Fin N) (𝒦 v) → ℂ, (∀ v, IsCc (Φ' v)) ∧ ∀ v g, Q.ι (Φ' v g) = Φ v g / sm (χ.comp (X.inc v)) g.det :=
    ⟨_, fun v => ⟨(LocalModelProperties.isCc_div (cc v) (crit.alg v)).1.comp ℓ, (LocalModelProperties.isCc_div (cc v) (crit.alg v)).2.comp_left ℓ.map_zero⟩,
      fun v g => hℓ _ (div_mem (rΦ v g) ⟨_, (smoothPart_comp_inclusion_eq h v _).symm⟩)⟩
  choose c ec using fun a : FiniteAdelicGeneralLinear₂ K N => RingHom.mem_fieldRange.1 <|
    show sc X ϰ Φ a / Q.ι (χ₀ a.det) ∈ Q.ι.fieldRange from div_mem (mul_mem (rϰ _) (prod_mem fun v _ => rΦ v _)) ⟨_, rfl⟩
  have kc : HasCompactSupport c := (compact_sc (X := X) (ϰ := ϰ) hU cc).mono fun a n e => n (by simpa [e] using ec a)
  have hk : hecke U₁ (X.cor 𝒱 ϰ Φ) (ofComplexCochain X 𝒱 χ₀ θ) = ofComplexCochain X 𝒱 χ₀ fun t a => ∑ᶠ y : FiniteAdelicGeneralLinear₂ K N ⧸ U₁, c y.out • θ t (a * y.out) := by
    have e (a) : X.cor 𝒱 ϰ Φ a = Q.ι (c a) • T X 𝒱 χ₀ a⁻¹ := by
      rw [T_apply, smul_smul, ec, MonoidHom.map_inv GeneralLinearGroup.det a, map_inv, map_inv₀, inv_inv, div_mul_cancel₀ _ (χ0 _), cor_eq]
    obtain ⟨I, hI⟩ := Slant.exists_finset' m.neat kc
    funext t a
    simp only [hecke, ofComplexCochain, e, vecMul_smul, vecMul_vecMul, ← map_mul, mul_inv_cancel_right]
    rw [hI _ fun y e => by simp [e], hI _ fun y e => by simp [e]]
    simp only [← smul_vecMul, ← sum_vecMul]
    congr 1; ext i; simp
  have co : (X.level 𝒱 m.neat 1).IsCo (hecke U₁ (X.cor 𝒱 ϰ Φ) (ofComplexCochain X 𝒱 χ₀ θ)) := (isCor_small hU m cc st).isCo_hecke (isCo_ofCx_of_isCx h h1 cl.mem)
  rw [hk] at co ⊢
  refine H h crit h1 ⟨reg, tw, null_t, ?_⟩ reg' eφ (fun u hu y => ?_) cc' eΦ cl co
    (val Φ _ c (fun a => ?_) ec kc fun u hu a => by
      simp only [← Q.ι.injective.eq_iff, ec, stab_sc m st hu a, MonoidHom.map_mul, h1 u hu, one_mul, mul_one, and_self])
  · rintro ⟨u, hu⟩ ⟨v, hv⟩ y α
    have := act_t (F := F) (posOn crit) cc u v α
    simp only [st u hu _ _, st v hv _ _] at this
    change (toChar χ (part Sᶜ (u * v).det) * φ (u.val * y * v.val)) • (((1 : ℂ_[p]) • X.rep 𝒱 v) * X.act u v _ α * ((1 : ℂ_[p]) • X.rep 𝒱 u)) = _
    rw [← this, one_smul, one_smul, (inv v hv _).2, (inv u hu _).1, mul_comm, mul_smul, ← part_mul_compl (tame p K) (part Sᶜ _), map_mul (toChar χ),
      χ_tame h le_rfl, part_part, ← det_part, h1 _ (m.prod _ _ (U₁.mul_mem hu hv)), map_one, one_mul, part_part,
      Set.inter_eq_left.2 (Set.compl_subset_compl.2 reg.sub)]
  · suffices ∀ u ∈ U₁, ∀ v ∈ U₁, schwartz X φ' Φ' (u.val * y * v.val) = schwartz X φ' Φ' y from
      ⟨by simpa using this 1 U₁.one_mem u hu, by simpa using this u hu 1 U₁.one_mem⟩
    intro u hu v hv
    have h2 {u : FiniteAdelicGeneralLinear₂ K N} (hu : u ∈ U₁) (T : Set (RamanujanSelberg.Pl K)) : χ₀ (part T u.det) = 1 := by rw [← det_part]; exact h1 _ (m.prod T u hu)
    refine congrArg₂ (· * ·) (Q.ι.injective ?_) (Finset.prod_congr rfl fun i _ => ?_)
    · rw [eφ, eφ, (inv v hv _).2, (inv u hu _).1]
      by_cases n : φ y = 0
      · simp [n]
      obtain ⟨a, e⟩ := ex n
      rw [wv a e, wv (u * a * v) (by simp [e])]
      simp [h2 hu, h2 hv]
    · have h3 {u : FiniteAdelicGeneralLinear₂ K N} (hu : u ∈ U₁) : χ₀ (X.inc i (u.map (X.π i)).det) = 1 := by
        have := h2 (m.prod {X.pl i} u hu) (tame p K)ᶜ
        rwa [← prod_inc X, Fintype.prod_eq_single i fun j n => by simp [map_part, n], map_part, if_pos (Set.mem_singleton _)] at this
      rw [Matrix.map_mul, Matrix.map_mul]
      generalize y.map (X.π i) = g
      change ext0 _ ((u.map (X.π i)).val * g * (v.map (X.π i)).val) = _
      by_cases n : IsUnit g
      · obtain ⟨g, rfl⟩ := n
        rw [← Units.val_mul, ← Units.val_mul, LocalModelProperties.extendByZeroFromUnits_val, LocalModelProperties.extendByZeroFromUnits_val, ← Q.ι.injective.eq_iff, eΦ, eΦ, smoothPart_comp_inclusion_eq h, smoothPart_comp_inclusion_eq h]
        simp only [st u hu _ _, st v hv _ _, map_mul, h3 hu, h3 hv, one_mul, mul_one]
      · rw [LocalModelProperties.extendByZeroFromUnits_of_not_isUnit _ n, LocalModelProperties.extendByZeroFromUnits_of_not_isUnit _ (by rwa [Units.isUnit_mul_units, Units.isUnit_units_mul])]
  · have (v : P) : ext0 (Φ' v) (a.val.map (X.π v)) = Φ' v (a.map (X.π v)) := LocalModelProperties.extendByZeroFromUnits_val _ (a.map (X.π v))
    rw [Set.compl_diff, part_union (Set.disjoint_compl_right_iff_subset.2 reg.sub), ← prod_inc X]
    simp only [schwartz, this, map_mul, map_prod, eφ, eΦ, smoothPart_comp_inclusion_eq h, wv a rfl, Finset.prod_div_distrib, fp]
    ring
end

theorem lin_sum {I : Type} [Fintype I] (f : Chain K N) (J : Finset (FiniteAdelicGeneralLinear₂ K N ⧸ U)) (b) (C : R) (c : I → R) (κ : I → Ker K N R δ δ)
    (h : I → FiniteAdelicGeneralLinear₂ K N → Matrix δ δ R) (η) : cap f (∑ i, c i • κ i) η - C • tr b (hL J (∑ i, c i • h i) η) = ∑ i, c i • (cap f (κ i) η - C • tr b (hL J (h i) η)) := by
  have {A B M : Type} [AddCommGroup A] [AddCommGroup B] [AddCommGroup M] [Module R A] [Module R B] [Module R M] (f : A →ₗ[R] M) (g : B →ₗ[R] M)
      (x : I → A) (y : I → B) : f (∑ i, c i • x i) - C • g (∑ i, c i • y i) = ∑ i, c i • (f (x i) - C • g (y i)) := by
    simp only [map_sum, map_smul, smul_sub, Finset.sum_sub_distrib, Finset.smul_sum, smul_comm C]
  exact this ((capBilinearMap₂ f).flip η) (tr b ∘ₗ (hL J).flip η) κ h

theorem Sub.back {L L₁ : Level K N R δ} (sb : Sub L₁ L) (n0 : IsUnit (L₁.U.relIndex L.U : R)) (inj : ∀ η, L.IsCo η → L₁.IsCo η → Exact L₁.IsCo η → Exact L.IsCo η)
    {f κ η c} (hf : IsFund f) (hκ : IsKer L L (top K N) κ) (closed : cob κ = 0) (hη : L.IsCo η) (cη : cob η = 0) (cor : IsCor L L c)
    {b : FiniteAdelicGeneralLinear₂ K N} (cb : ∀ y, y * b = b * y) {z C : R} (cen : Exact L.IsCo ((fun t a => η t (a * b)) - z • η))
    (small : Op.cap (f L₁.U) κ η - C • tr b (Op.hecke L₁.U c η) ∈ bd L₁) : Exact L.IsCo (Op.cap (f L.U) κ η - (C * z) • Op.hecke L.U c η) := by
  have res {η} (h : L.IsCo η) : L₁.IsCo η := ⟨h.1, h.2, fun u => by obtain ⟨_, a, b⟩ := sb u; rw [a, b]; exact h.3 _⟩
  have le : bd L ≤ bd L₁ := Submodule.map_mono fun _ => res
  have e : tr b (Op.hecke L₁.U c η) = L₁.U.relIndex L.U • Op.hecke L.U c (tr b η) := by
    rw [sb.hecke cor hη]; funext t a; simp only [tr_apply, Pi.smul_apply, Op.hecke, mul_assoc, cb (Quotient.out _)]
  obtain ⟨θ, m, d⟩ := cen
  have a2 : Op.hecke L.U c (tr b η - z • η) ∈ bd L := ⟨_, cor.isCo_hecke m, (cor.cob_hecke θ).trans (congrArg _ d)⟩
  have co := co_sub (hκ.isCo_cap (f L.U) η) (cor.isCo_hecke hη) (C * z)
  obtain ⟨J, eJ⟩ := (hecke_eq L.neat cor.compact).exists
  rw [eJ, LinearMap.map_sub, LinearMap.map_smul, ← eJ] at a2
  rw [e] at small
  have {M : Type} [AddCommGroup M] [Module R M] (B : Submodule R M) {x x' y y' : M} (a : x' - C • L₁.U.relIndex L.U • y' ∈ B)
      (b : x' - L₁.U.relIndex L.U • x ∈ B) (c : y' - z • y ∈ B) : x - (C * z) • y ∈ B :=
    (B.smul_mem_iff_of_isUnit n0).1 (Set.mem_of_eq_of_mem (by module) (add_mem (sub_mem a b) (B.smul_mem (C * L₁.U.relIndex L.U) c)))
  exact inj _ co (res co) (mem_bd.1 (this (bd L₁) small (le (sb.cap hf hκ closed hη cη)) (le a2)))

theorem nebentypusIndicator_mem_fieldRange (hU : IsNeat U) (h : IsLocallyConstant ϰ) (a) : nebentypusIndicator U ϰ a ∈ Q.ι.fieldRange := by
  by_cases m : a ∈ U
  · have : CompactSpace U := isCompact_iff_compactSpace.1 hU.compact
    have : Finite ϰ.range := h.range_finite
    obtain ⟨n, n0, e⟩ := ((Units.coeHom _).isOfFinOrder (ϰ.range.subtype.isOfFinOrder (isOfFinOrder_of_finite (ϰ.rangeRestrict ⟨a, m⟩)⁻¹))).exists_pow_eq_one
    replace e : nebentypusIndicator U ϰ a ^ n = 1 := by rw [nebentypusIndicator_of_mem₂ m]; exact e
    exact (IsAlgClosed.splits _).mem_range_of_isRoot (Polynomial.X_pow_sub_C_ne_zero n0 (1 : ℂ)) (i := Q.ι) (by simp [e])
  · rw [nebentypusIndicator_of_not_mem m]; exact zero_mem _

theorem IsSeries.eigen (H : IsSeries Z s ε) {S₀} (std : (X.level 𝒱 hU ϰ).IsStd p S₀ ϰ) (fin : S₀.Finite) (sub : S ⊆ S₀) (crit : X.IsCrit s 𝒱 χ f f')
    (test : X.IsTest (X.level 𝒱 hU ϰ) (X.level 𝒱 hU ϰ) 𝔠 S (toChar χ) φ (X.t F s 𝒱 χ Φ))
    (inv : ∀ u ∈ U, (∀ T : Set (RamanujanSelberg.Pl K), nebentypusIndicator U ϰ (part T u) = 1) → ∀ x, φ (u.val * x) = φ x ∧ φ (x * u.val) = φ x) (rφ : ∀ x, φ x ∈ Q.ι.fieldRange)
    (cc : ∀ v, IsCc (Φ v)) (cor : IsCor (X.level 𝒱 hU ϰ) (X.level 𝒱 hU ϰ) (X.cor 𝒱 ϰ Φ))
    {η} (cl : IsClass (X.level 𝒱 hU ϰ).IsCo (fun w => (eulerAt K f w).map Q.ι) η) (A : Aux p K)
    (val : ∀ χ₀ U₁, X.IsSmoothHeckeCharacter χ χ₀ → Small p U₁ ϰ S χ₀ → ∀ ℓ : ℂ_[p] →+ ℂ, (∀ c x, ℓ (Q.ι c * x) = c * ℓ x) →
      IsClass (IsComplexCochain (complexTwistedRep X.emb 𝒱 (ws X χ)) U₁) (eulerAt K f') (X.toComplexCochain 𝒱 χ ℓ η) →
      HasValue X 𝒱 U₁ ϰ S χ χ₀ φ (X.toComplexCochain 𝒱 χ ℓ η) (DualHeckeEulerFactor A.q' (eulerAt K f' A.q') * f'.bracket (above p A.S) ∅ 0)) :
    Exact (X.level 𝒱 hU ϰ).IsCo (Z.op 𝔠 S (toChar χ) φ (X.t F s 𝒱 χ Φ) U η -
      (((ε * (-1) ^ low K N : ℤˣ) : ℤ) * 𝔭.value s A f') • hecke U (X.cor 𝒱 ϰ Φ) η) := by
  have : DecidableEq ℂ_[p] := Classical.decEq _
  obtain ⟨χ₀, h⟩ := X.exists_isSm_of_isAlg test.twist crit.alg
  obtain ⟨U₁, m, st⟩ := exists_small std fin sub h test.twist cc
  obtain ⟨n, c, θ, pj, cθ, rest⟩ := X.exists_sum h crit m.neat m.le cl
  obtain ⟨z, hz, cen⟩ := X.exists_central crit.wt
  set C := toChar χ (up K (𝔭.b s)) ^ N * (Q.ι ((ε : ℤ) * gam K 𝒱 (ws X χ) s * (DualHeckeEulerFactor A.q' (eulerAt K f' A.q') * f'.bracket (above p A.S) ∅ 0)) *
    kernelPeriod Q K 𝒱 (ws X χ) s (𝔭.Ω s))
  rw [show ((ε * (-1) ^ low K N : ℤˣ) : ℤ) * 𝔭.value s A f' = C * z (up K (𝔭.b s)) by
    have t := IsCentral.twist X hz test.twist crit
    rw [Periods.value, IsCentral.unique (Classical.epsilon_spec ⟨_, t⟩) t, val_eq (w := ws X χ) Z.pos (fun σ => crit.crit σ.1 σ.2) crit.wt' (𝔭.isEis s).ne]
    rcases (low K N).even_or_odd with e | e <;> rw [e.neg_one_pow (α := ℂ_[p])] <;> erw [e.neg_one_pow (α := ℤˣ)] <;> simp [C] <;> ring]
  have cen := cen U hU ϰ std.smooth η cl (up K (𝔭.b s))
  have cb := scalar_comm (N := N) (up K (𝔭.b s))
  set b := GeneralLinearGroup.scalar (Fin N) (up K (𝔭.b s))
  have sb : Sub (X.level 𝒱 m.neat 1) (X.level 𝒱 hU ϰ) := fun u =>
    ⟨⟨u.1, (m.le _ u.2).1⟩, rfl, congrArg (fun x : ℂ_[p]ˣ => x.val • X.rep 𝒱 u.1) (m.le _ u.2).2.1.symm⟩
  have hκ := Z.isKer test
  have closed := Z.cob_ker test.reg test.twist.ray test.null
  have hb {L : Level K N ℂ_[p] (AllEmbeddings 𝒦 → 𝒱.d)} {c η} (hc : IsCor L L c) : η ∈ bd L → hecke L.U c η ∈ bd L := by
    rintro ⟨θ, k, rfl⟩; exact ⟨_, hc.isCo_hecke k, hc.cob_hecke θ⟩
  have small : Z.op 𝔠 S (toChar χ) φ (X.t F s 𝒱 χ Φ) U₁ η - C • tr b (hecke U₁ (X.cor 𝒱 ϰ Φ) η) ∈ bd (X.level 𝒱 m.neat 1) := by
    have (v : P) : ∃ (I : Finset ℂ_[p]) (e : I → ℂ_[p] → ℕ), (∀ i, e i 0 = 0) ∧ ∀ g, Φ v g = ∑ i, i.1 * e i (Φ v g) := by
      have := isCompact_iff_compactSpace.1 (cc v).compact
      refine ⟨((cc v).smooth.comp_continuous (continuous_subtype_val (p := (· ∈ tsupport (Φ v))))).range_finite.toFinset,
        fun i x => if x = 0 then 0 else if i.1 = x then 1 else 0, by simp, fun g => ?_⟩
      by_cases n : Φ v g = 0
      · simp [n]
      · rw [Fintype.sum_eq_single ⟨Φ v g, (Set.Finite.mem_toFinset _).2 ⟨⟨g, subset_closure n⟩, rfl⟩⟩ fun i e => by simp [Subtype.coe_ne_coe.2 e]]
        simp [n]
    choose I e e0 sum using this
    let Ψ (v) (i : I v) (g) : ℂ_[p] := e v i (Φ v g)
    have cΨ' (v i) (r : ℂ_[p]) : IsCc (r • Ψ v i) := ⟨(cc v).1.comp fun x => r * e v i x, (cc v).2.comp_left (g := fun x => r * e v i x) (by simp [e0])⟩
    have cΨ (v i) : IsCc (Ψ v i) := by simpa using cΨ' v i 1
    obtain ⟨J, e1, e2⟩ := ((hecke_eq m.neat cor.compact).and (eventually_all.2 fun i : ∀ v, I v =>
      hecke_eq (h := X.cor 𝒱 ϰ fun v => Ψ v (i v)) m.neat (compact_sc hU fun v => cΨ v (i v)).smul_right)).exists
    let D (Φ) := capBilinearMap₂ (Z.fund U₁) (Z.ker 𝔠 S (toChar χ) φ (X.t F s 𝒱 χ Φ)) - C • tr b ∘ₗ hL J (X.cor 𝒱 ϰ Φ)
    have Dv (Φ η) : D Φ η = Z.op 𝔠 S (toChar χ) φ (X.t F s 𝒱 χ Φ) U₁ η - C • tr b (hL J (X.cor 𝒱 ϰ Φ) η) := rfl
    have Ds (η) : D Φ η = ∑ i : ∀ v, I v, (∏ v, (i v).1) • D (fun v => Ψ v (i v)) η := by
      have a : X.cor 𝒱 ϰ Φ = ∑ i : ∀ v, I v, (∏ v, (i v).1) • X.cor 𝒱 ϰ fun v => Ψ v (i v) := funext fun a => by
        simp only [Finset.sum_apply, Pi.smul_apply, Frame.cor, smul_smul, ← Finset.sum_smul, mul_left_comm _ (nebentypusIndicator U ϰ _), ← Finset.mul_sum, ← Finset.prod_mul_distrib]
        rw [Finset.prod_congr rfl fun v _ => sum v _, Fintype.prod_sum]
      have l (v : P) : (F v).t s 𝒱 (χ.comp (X.inc v)) (Φ v) = ∑ i : I v, i.1 • (F v).t s 𝒱 (χ.comp (X.inc v)) (Ψ v i) := by
        simp only [← (posOn crit v).t_smul (cΨ v _), ← ((posOn crit v).t_sum _ fun i _ => cΨ' v i i.1).2]
        exact congrArg _ (funext fun g => by rw [Finset.sum_apply]; exact sum v g)
      have k : Z.ker 𝔠 S (toChar χ) φ (X.t F s 𝒱 χ Φ) = ∑ i : ∀ v, I v, (∏ v, (i v).1) • Z.ker 𝔠 S (toChar χ) φ (X.t F s 𝒱 χ fun v => Ψ v (i v)) := by
        funext τ a a'
        simp only [Finset.sum_apply, Pi.smul_apply]
        refine .trans (tsum_congr fun α => ?_) (hasSum_sum fun i _ => (Z.hasSum_ker test.reg test.twist.ray null_t τ a a').const_smul _).tsum_eq
        simp only [smul_comm (Finset.prod _ _), ← Finset.smul_sum]
        congr 1; ext x y
        simp only [Frame.t, Op.tprod, l, of_apply, Finset.sum_apply, Matrix.sum_apply, Pi.smul_apply, Matrix.smul_apply, smul_eq_mul, Fintype.prod_sum, Finset.prod_mul_distrib]
      simp only [Dv, Zeta.op]
      rw [a, k]
      exact lin_sum ..
    rw [e1, ← Dv, ← sub_add_cancel η (∑ i, c i • ofComplexCochain X 𝒱 χ₀ (θ i)), ← Submodule.mem_comap]
    refine add_mem ?_ (sum_mem fun j _ => Submodule.smul_mem _ _ ?_) <;> rw [Submodule.mem_comap]
    · simp only [repTw_eq h, vecMul_smul, inv_smul_smul₀ (Units.ne_zero _)] at rest
      rw [Dv, ← e1]
      refine sub_mem ?_ (Submodule.smul_mem _ _ (tr_mem cb (hb (isCor_small hU m cc st) rest)))
      obtain ⟨ξ, k, e⟩ := rest
      have k1 : IsKer (X.level 𝒱 m.neat 1) (X.level 𝒱 m.neat 1) _ _ := ⟨hκ.deg, hκ.rel, hκ.left, fun u v => by
        obtain ⟨_, a, b⟩ := sb u; obtain ⟨_, c, d⟩ := sb v; rw [a, b, c, d]; exact hκ.right _ _⟩
      exact ⟨_, k1.isCo_cap _ ξ, (k1.cob_cap closed Z.isFund k).trans (congrArg _ e)⟩
    · rw [Ds]
      refine sum_mem fun i _ => Submodule.smul_mem _ _ ?_
      rw [Dv, ← e2]
      obtain ⟨ℓ, hℓ, eq⟩ := pj j
      exact IsSeries.piece hU m (fun v => cΨ v _) (fun u hu v g => by simp only [Ψ, st u hu v g, and_self]) H h crit test.reg test.twist
        (fun u hu => inv u (m.le u hu).1 fun T => m.neb (m.prod T u hu)) rφ (nebentypusIndicator_mem_fieldRange hU std.smooth) (fun _ _ => natCast_mem _ _) (cθ j)
        (by have := cθ j; rw [eq] at this ⊢; exact val χ₀ U₁ h m ℓ hℓ this)
  have := finite_rel hU m.neat
  have n0 : (U₁.relIndex U : ℂ_[p]) ≠ 0 := Nat.cast_ne_zero.2 Subgroup.index_ne_zero_of_finite
  exact sb.back n0.isUnit (fun η a b e => (X.exact_iff h m.neat m.le a).2 <|
    (X.exact_iff (hU := m.neat) (ϰ := 1) h m.neat (fun u hu => ⟨hu, rfl, (m.le u hu).2.2⟩) b).1 e) Z.isFund hκ closed cl.mem cl.closed cor cb cen small

end ArtinSoluble.L.Op.ZetaEigenvalues
