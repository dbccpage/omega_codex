import Gln.ArtinConjecture.AllFieldsProofs.PatchedComplexes.ArithmeticHomologyFiniteness.Levi.ArithmeticProducts
import Gln.ArtinConjecture.AllFieldsProofs.PatchedComplexes.ArithmeticHomologyFiniteness.Levi.AdelicBlocks
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Classical
set_option linter.unusedSectionVars false
open Topology

namespace ArtinAllFieldsProofs.NeatLevelResolution.ParabolicLevi
open ArtinAllFields.EF.Sh ArtinAllFields.Cx ArtinAllFields.Ch Matrix

variable {p N : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K]

def MixedCongruenceLevel₂ (S : Set (Pl K)) (J : Subgroup (GA K N)) : Subgroup (GA K N) :=
  J.comap (part S) ⊓ ((cong p K N).map (part Sᶜ)).comap (part Sᶜ)

theorem mem_lvl (X : Side p K) (S : Set (Pl K)) (J : Subgroup (GA K N)) (H : Subgroup (GeneralLinearOver K N)) (g : GA K N) (x : H) :
    x ∈ lvl X S J H g ↔ g⁻¹ * X.nat (rat (x : GeneralLinearOver K N)) * g ∈ MixedCongruenceLevel₂ (p := p) S J := by
  have e : conjEmb X H g x = g⁻¹ * X.nat (rat (x : GeneralLinearOver K N)) * g := by
    simp [conjEmb, Side.emb]
  simp only [lvl, MixedCongruenceLevel₂, Subgroup.mem_inf, Subgroup.mem_comap, MonoidHom.coe_comp, Function.comp_apply, e]

theorem isOpen_mixedCongruenceLevel {S : Set (Pl K)} {J : Subgroup (GA K N)} (h : IsCompactOpenSubgroupAt S J) : IsOpen (MixedCongruenceLevel₂ (p := p) S J : Set (GA K N)) := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  refine Subgroup.isOpen_mono (H₁ := J.comap (part S) ⊓ cong p K N) ?_ (h.isOpen.inter (Lc.isOpen_cong (p := p) (K := K) (N := N)))
  exact inf_le_inf_left _ fun x hx => Subgroup.mem_map_of_mem _ hx

theorem isCompact_mixedCongruenceLevel {S : Set (Pl K)} {J : Subgroup (GA K N)} (h : IsCompactOpenSubgroupAt S J) : IsCompact (MixedCongruenceLevel₂ (p := p) S J : Set (GA K N)) := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  refine IsCompact.of_isClosed_subset ((h.compact.prod ((Lc.isCompact_cong (p := p) (K := K) (N := N)).image (Lc.continuous_part Sᶜ))).image continuous_mul)
    ((MixedCongruenceLevel₂ S J).isClosed_of_isOpen (isOpen_mixedCongruenceLevel h)) fun x hx => ?_
  obtain ⟨h1, h2⟩ := Subgroup.mem_inf.1 hx
  obtain ⟨y, hy, e⟩ := Subgroup.mem_map.1 (Subgroup.mem_comap.1 h2)
  exact ⟨(part S x, part Sᶜ x), ⟨Subgroup.mem_comap.1 h1, y, hy, e⟩, part_mul_compl S x⟩

theorem finHom_levi_of_adapted (X : Side p K) {R : Type} [CommRing R] [IsNoetherianRing R] {S : Set (Pl K)}
    {J : Subgroup (GA K N)} (hJ : IsCompactOpenSubgroupAt S J) {σ : Set (CoordSubspace K N)} (g : GA K N)
    {Q : Type} [Group Q] (f : lvl X S J (flagStabilizer σ) g →* Q) (su : Function.Surjective f)
    (ker : f.ker = (flagUnipotentRadical σ).comap ((flagStabilizer σ).subtype.comp (lvl X S J (flagStabilizer σ) g).subtype))
    (g0 : GeneralLinearOver K N) (b : Fin N → Fin (N + 1))
    (A1 : ∀ h ∈ flagStabilizer σ, ∀ j l, b l < b j → (g0⁻¹ * h * g0).val j l = 0)
    (A2 : ∀ y : GeneralLinearOver K N, (∀ j l, b j ≠ b l → y.val j l = 0) → g0 * y * g0⁻¹ ∈ flagStabilizer σ)
    (A3 : ∀ h ∈ flagStabilizer σ, h ∈ flagUnipotentRadical σ ↔
      ∀ j l, b j = b l → (g0⁻¹ * h * g0).val j l = (1 : Matrix (Fin N) (Fin N) K) j l) :
    FinHom R Q := by
  have hBU : ∀ x ∈ flagStabilizer σ, g0⁻¹ * x * g0 ∈ BU b K := fun x hx =>
    ⟨A1 x hx, by
      have e : (g0⁻¹ * x * g0)⁻¹ = g0⁻¹ * x⁻¹ * g0 := by group
      rw [e]; exact A1 _ ((flagStabilizer σ).inv_mem hx)⟩
  let cj : GeneralLinearOver K N →* GeneralLinearOver K N := (MulAut.conj g0⁻¹).toMonoidHom
  have cj_apply : ∀ x, cj x = g0⁻¹ * x * g0 := fun x => by simp [cj]
  let Ψ : lvl X S J (flagStabilizer σ) g →* BU b K := (cj.comp ((flagStabilizer σ).subtype.comp (lvl X S J (flagStabilizer σ) g).subtype)).codRestrict (BU b K) fun x => by
    rw [MonoidHom.comp_apply, cj_apply]; exact hBU _ x.1.2
  have Ψ_val : ∀ x : lvl X S J (flagStabilizer σ) g, (Ψ x : GeneralLinearOver K N) = g0⁻¹ * ((x : flagStabilizer σ) : GeneralLinearOver K N) * g0 := fun x => cj_apply _
  let Λ' : lvl X S J (flagStabilizer σ) g →* (∀ c, GL (blk b c) K) := (Lev b).comp Ψ
  have Λ'_val : ∀ (x : lvl X S J (flagStabilizer σ) g) c (j l : blk b c), (Λ' x c).val j l = (g0⁻¹ * ((x : flagStabilizer σ) : GeneralLinearOver K N) * g0).val j.1 l.1 := by
    intro x c j l; show (DiagonalBlockHom b c (Ψ x)).val j l = _; rw [diagonalBlock_val_apply, Ψ_val]
  have one_iff : ∀ x : lvl X S J (flagStabilizer σ) g, Λ' x = 1 ↔ ((x : flagStabilizer σ) : GeneralLinearOver K N) ∈ flagUnipotentRadical σ := by
    intro x
    rw [A3 _ (x : flagStabilizer σ).2]
    constructor
    · intro e j l hjl
      have := congrArg (fun y : ∀ c, GL (blk b c) K => (y (b l)).val ⟨j, hjl⟩ ⟨l, rfl⟩) e
      simp only [Λ'_val] at this
      rw [this]
      simp [Matrix.one_apply, Subtype.ext_iff]
    · intro e
      funext c
      refine Units.ext (Matrix.ext fun j l => ?_)
      rw [Λ'_val, e j.1 l.1 (j.2.trans l.2.symm)]
      simp [Matrix.one_apply, Subtype.ext_iff]
  have kle : f.ker ≤ Λ'.ker := fun x hx => by
    rw [MonoidHom.mem_ker, one_iff]
    rw [ker] at hx
    exact hx
  let ΛQ : Q →* (∀ c, GL (blk b c) K) :=
    f.liftOfRightInverse (Function.surjInv su) (Function.rightInverse_surjInv su) ⟨Λ', kle⟩
  have ΛQ_f : ∀ x, ΛQ (f x) = Λ' x := fun x => f.liftOfRightInverse_comp_apply _ _ ⟨Λ', kle⟩ x
  have inj : Function.Injective ΛQ := by
    rw [injective_iff_map_eq_one]
    intro q hq
    obtain ⟨x, rfl⟩ := su q
    rw [ΛQ_f, one_iff] at hq
    have : x ∈ f.ker := by rw [ker]; exact hq
    exact this
  refine finHom_of_injective ΛQ inj ?_
  let Φ : (∀ c, GL (blk b c) (Af K)) →* GA K N :=
    (MulAut.conj g⁻¹).toMonoidHom.comp (X.nat.comp ((MulAut.conj (rat g0)).toMonoidHom.comp (iota b (Af K))))
  have Φ_apply : ∀ y, Φ y = g⁻¹ * X.nat (rat g0 * iota b (Af K) y * (rat g0)⁻¹) * g := fun y => by
    simp [Φ]
  have Φc : Continuous Φ := by
    have : Continuous fun y => g⁻¹ * X.nat (rat g0 * iota b (Af K) y * (rat g0)⁻¹) * g :=
      (continuous_const.mul ((Lc.continuous_nat X).comp
        ((continuous_const.mul (continuous_iota b)).mul continuous_const))).mul continuous_const
    convert this using 1; funext y; exact Φ_apply y
  let L : ∀ c, Subgroup (GL (blk b c) (Af K)) := fun c =>
    ((MixedCongruenceLevel₂ (p := p) S J).comap Φ).comap (MonoidHom.mulSingle (fun c => GL (blk b c) (Af K)) c)
  have hL : ∀ c, IsOpen (L c : Set (GL (blk b c) (Af K))) := fun c => (isOpen_mixedCongruenceLevel hJ).preimage (Φc.comp (continuous_mulSingle c))
  let Ξ : GA K N →* GA K N := (MulAut.conj (rat g0)⁻¹).toMonoidHom.comp (X.nat.comp (MulAut.conj g).toMonoidHom)
  have Ξ_apply : ∀ w, Ξ w = (rat g0)⁻¹ * X.nat (g * w * g⁻¹) * rat g0 := fun w => by simp [Ξ]
  have Ξc : Continuous Ξ := by
    have : Continuous fun w => (rat g0)⁻¹ * X.nat (g * w * g⁻¹) * rat g0 :=
      (continuous_const.mul ((Lc.continuous_nat X).comp
        ((continuous_const.mul continuous_id).mul continuous_const))).mul continuous_const
    convert this using 1; funext w; exact Ξ_apply w
  let J0 : Subgroup (GA K N) := (MixedCongruenceLevel₂ (p := p) S J).map Ξ
  have hJ0 : IsCompact (J0 : Set (GA K N)) := by
    rw [Subgroup.coe_map]; exact (isCompact_mixedCongruenceLevel hJ).image Ξc
  let L' : ∀ c, Subgroup (GL (blk b c) (Af K)) := fun c => (J0.subgroupOf (BU b (Af K))).map (DiagonalBlockHom b c)
  have hL' : ∀ c, IsCompact (L' c : Set (GL (blk b c) (Af K))) := fun c => isCompact_map_diagonalBlockHom b c hJ0
  refine finHom_pi X ΛQ.range L L' hL hL' ?_ ?_
  · intro y hy
    have hpi : (fun c => rationalToAdelicGL₇ (blk b c) (y c)) ∈ (MixedCongruenceLevel₂ (p := p) S J).comap Φ :=
      (Subgroup.pi_le_iff.2 fun c => Subgroup.map_comap_le _ _) ((Subgroup.mem_pi _).2 fun c _ => hy c)
    have hbd : ∀ j l, b j ≠ b l → (iota b K y).val j l = 0 := fun j l h => iota_ne b y h
    have h0H : g0 * iota b K y * g0⁻¹ ∈ flagStabilizer σ := A2 _ hbd
    have h0Γ : (⟨_, h0H⟩ : flagStabilizer σ) ∈ lvl X S J (flagStabilizer σ) g := by
      rw [mem_lvl]
      have e : rat (g0 * iota b K y * g0⁻¹) =
          rat g0 * iota b (Af K) (fun c => rationalToAdelicGL₇ (blk b c) (y c)) * (rat g0)⁻¹ := by
        rw [map_mul, map_mul, map_inv]; congr 2; exact iota_map b (algebraMap K (Af K)) y
      show g⁻¹ * X.nat (rat (g0 * iota b K y * g0⁻¹)) * g ∈ _
      rw [e, ← Φ_apply]; exact hpi
    refine ⟨f ⟨_, h0Γ⟩, ?_⟩
    rw [ΛQ_f]
    have e2 : Ψ ⟨_, h0Γ⟩ = ⟨iota b K y, iota_mem_blockUpperTriangular b y⟩ := Subtype.ext (by rw [Ψ_val]; group)
    show Lev b (Ψ ⟨_, h0Γ⟩) = y
    rw [e2, Lev_iota]
  · rintro _ ⟨q, rfl⟩ c
    obtain ⟨x, rfl⟩ := su q
    rw [ΛQ_f]
    have hx : g⁻¹ * X.nat (rat ((x : flagStabilizer σ) : GeneralLinearOver K N)) * g ∈ MixedCongruenceLevel₂ (p := p) S J := (mem_lvl X S J (flagStabilizer σ) g x).1 x.2
    have hmem : rat (Ψ x : GeneralLinearOver K N) ∈ J0 := by
      refine ⟨_, hx, ?_⟩
      have e : g * (g⁻¹ * X.nat (rat ((x : flagStabilizer σ) : GeneralLinearOver K N)) * g) * g⁻¹ = X.nat (rat ((x : flagStabilizer σ) : GeneralLinearOver K N)) := by group
      rw [Ξ_apply, e, Side.nat_nat, Ψ_val, map_mul, map_mul, map_inv]
    refine ⟨⟨rat (Ψ x : GeneralLinearOver K N), map_mem_blockUpperTriangular b _ (Ψ x).2⟩, hmem, ?_⟩
    exact diagonalBlock_map b _ c (Ψ x)

end ArtinAllFieldsProofs.NeatLevelResolution.ParabolicLevi
