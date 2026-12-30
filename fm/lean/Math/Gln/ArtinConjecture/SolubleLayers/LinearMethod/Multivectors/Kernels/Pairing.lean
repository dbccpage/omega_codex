import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Multivectors.Scalars.ReadingDefs
import Gln.ForMathlib.Compatibility.MemLp
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Multivectors.Kernels.PairingNormingCycle
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Multivectors.Kernels.HeckeOperator
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.ZetaOperator.Existence
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.ZetaOperator.ChainMap
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExplicitReciprocity.LocalFields.Main
noncomputable section
open Matrix Filter Topology NumberField
namespace ArtinSoluble.L.Multivectors
open Loc
open Op hiding Level
open Z.K (cob)
open ArtinGalois.Z (FiniteAdeles₈ FiniteAdelicGeneralLinear₂ iK finitePlaceInclusion₂)
variable {p : ℕ} [Fact p.Prime] {B : Base p} {𝔰 : Fam.Source B} {K : IntermediateField ℚ Qb} [NumberField K] [Algebra B.F₀ K]
  {P : Type} [Fintype P] [DecidableEq P] {𝒦 : P → PField p} [∀ v, FiniteDimensional ℚ_[p] (𝒦 v)] {F : ∀ v, Model 𝔰.𝔈 (𝒦 v)} {N : ℕ}
  {X : Frame 𝔰.Q K 𝒦} {𝒱 : Weight N} {U : Subgroup (FiniteAdelicGeneralLinear₂ K N)} {hU : IsNeat U} {ϰ : U →* ℂ_[p]ˣ} {S : Set (RamanujanSelberg.Pl K)}

theorem KernelPairing.norm_rep (g : GL (Fin N) ℂ_[p]) (h : ∀ i j, ‖g i j‖ ≤ 1) (h' : ∀ i j, ‖g⁻¹.1 i j‖ ≤ 1) (i j) : ‖𝒱.rep g i j‖ ≤ 1 := by
  have d : ∀ g : GL (Fin N) ℂ_[p], (∀ i j, ‖g i j‖ ≤ 1) → g.1.det ∈ C.Rec.LF.O ℂ_[p] := fun g h => by
    rw [det_apply']; exact sum_mem fun _ _ => mul_mem (intCast_mem _ _) (prod_mem fun _ _ => h _ _)
  exact (C.Rec.LF.O ℂ_[p]).mul_mem _ _ ((C.Rec.LF.O ℂ_[p]).toSubmonoid.units.zpow_mem (x := g.det) ⟨d g h, d _ h'⟩ 𝒱.shift).1
    (MvPolynomial.eval₂_mem (fun _ _ => intCast_mem _ _) fun _ => h _ _)

theorem KernelPairing.norm_σ {Λ} (fit : Fits X 𝒱 hU ϰ S Λ) (u : U) (i j) : ‖(X.level 𝒱 hU ϰ).σ u i j‖ ≤ 1 := by
  have int : ∀ (u : U) (σ : AllEmbeddings 𝒦) i j, ‖embIn ℂ_[p] σ.2 (X.π σ.1 (u.1 i j))‖ ≤ 1 := fun u σ i j =>
    (C.Rec.norm_emb ((IsScalarTower.toAlgHom ℚ_[p] _ ℂ_[p]).comp σ.2) _).trans_le ((Λ σ.1).int _ ((fit.mem u).1 (fit.std.prod _ _ u.2) σ.1) i j)
  change ‖(ϰ u : ℂ_[p]) * (1 * ∏ σ : AllEmbeddings 𝒦, 𝒱.rep (u.1.map ((embIn ℂ_[p] σ.2).comp (X.π σ.1))) (i σ) (j σ))‖ ≤ 1
  rw [one_mul, norm_mul, norm_prod]
  exact mul_le_one₀ (KernelPairing.norm_char ((Units.coeHom _).comp ϰ) 
    (@IsLocallyConstant.range_finite U ℝ _ (isCompact_iff_compactSpace.1 hU.compact) _ (IsLocallyConstant.comp (f := ϰ) fit.std.smooth (‖·.1‖))).bddAbove u) (by positivity)
    (Finset.prod_le_one₀ (by simp) fun σ _ => KernelPairing.norm_rep _ (int u σ) (int u⁻¹ σ) _ _)

variable (F 𝒱) in
theorem exists_reader_of_not_exact : ∃ C : ℝ, ∀ {K : IntermediateField ℚ Qb} [NumberField K] [Algebra B.F₀ K] {X : Frame 𝔰.Q K 𝒦} (Z : Zeta F N 𝔰.𝔭 X)
    {U : Subgroup (FiniteAdelicGeneralLinear₂ K N)} {hU : IsNeat U} {ϰ : U →* ℂ_[p]ˣ} {S Λ π η}, Fits X 𝒱 hU ϰ S Λ → ClassOf X hU ϰ π η →
    ¬ Exact (X.level 𝒱 hU ϰ).IsCo η → ∃ r : Reader K 𝒦 𝒱, r.Reads Z S Λ π C := by
  refine ⟨1, fun {K} _ _ {X} Z {U hU ϰ S Λ π η} fit hη ne => ?_⟩
  have := X.totallyComplex
  obtain ⟨w, hw, z, z1, z2, z3⟩ := KernelPairing.exists_cycle (KernelPairing.norm_σ fit) hη.mem hη.closed
  have n : z η ≠ 0 := fun e => ne (((KernelPairing.bd _).add_mem_iff_left hw).1 (by
    rw [show η + w = 0 from funext₃ fun s a i => by simpa [e] using z3 s a i]; exact zero_mem _))
  choose d m s' t a' _ e using exists_cap_eq (Z.fund U)
  obtain ⟨c, hc⟩ : ∃ c : Kern K 𝒦 𝒱 →L[ℂ_[p]] AdelicCochain K N ℂ_[p] (AllEmbeddings 𝒦 → 𝒱.d), ∀ k, c k = cap (Z.fund U) k (η + w) :=
    ⟨⟨⟨⟨fun k => cap (Z.fund U) k (η + w), fun x y => funext₂ fun s a => by simp only [Pi.add_apply, e, vecMul_add, smul_add, Finset.sum_add_distrib]⟩,
      fun r x => funext₂ fun s a => by simp only [Pi.smul_apply, e, vecMul_smul, RingHom.id_apply, Finset.smul_sum, smul_comm r]⟩,
      continuous_pi fun s => continuous_pi fun a => by simp only [e]; fun_prop⟩, fun _ => rfl⟩
  refine ⟨⟨U, ϰ, ((z η)⁻¹ • z).comp c⟩, hU, fit, fun k M M0 h => ?_, η, (z η)⁻¹ • z, hη, inv_mul_cancel₀ n, fun ξ h => mul_eq_zero_of_right _ (z2 ξ h), fun k T _ h _ line => ?_⟩
  · change ‖(z η)⁻¹ * z (c k)‖ ≤ _
    rw [norm_mul, norm_inv, inv_mul_le_iff₀ (norm_pos_iff.2 n), one_mul]
    exact z1 _ _ (by positivity) fun s a i => by rw [hc, e]; exact KernelPairing.norm_comb (by positivity) fun _ _ => KernelPairing.norm_vecMul (z3 _ _) (h _ _ _) i
  have fit' : Fits X 𝒱 hU ϰ (S ∪ T) Λ := ⟨fit.finite.union ‹_›, { fit.std with
    full := fun a l => by
      have := fit.std.full (part Tᶜ a) fun w => by rw [AdelicRules.cpt_part]; split_ifs; exacts [l w, one_mem _]
      rwa [AdelicRules.part_part, ← Set.diff_eq, Set.diff_diff] at this }, fit.mem, fit.neb⟩
  have h' : IsZeta X ϰ (S ∪ T) k := { h with sph := fun w l => h.sph w ⟨l.1, fun m => l.2 (.inr m)⟩ }
  have ker := (h'.isKer fit' Z.isFund line).1
  change (z η)⁻¹ * z (c k) = (z η)⁻¹ * z (cap (Z.fund U) k η)
  rw [show c k = cap (Z.fund U) k η + cap (Z.fund U) k w from funext₂ fun s a => by simp only [hc, Pi.add_apply, e, add_vecMul, smul_add, Finset.sum_add_distrib]]
  obtain ⟨θ, hθ, rfl⟩ := hw
  rw [z.map_add, z2 (cap (Z.fund U) k (cob θ)) ⟨_, ker.isCo_cap _ θ, ker.cob_cap h.closed Z.isFund hθ⟩, add_zero]

theorem isFun_recip [IsScalarTower B.F₀ K Qb] {g : P → GQ} (hX : X.Along g) (A : Op.Aux p K) {f} (hf : f ∈ CharacterLocallyConstantSpan p K.fixingSubgroup (above p A.S)) :
    IsFun p A.S (fun y => f (recip K y)) ∧ ∀ y v u, f (recip K (y * X.inc v u)) = f (recip K y * decompositionEmbedding₃ B (g v) (art (𝒦 v) u)) := by
  classical
  have := X.totallyComplex
  simp only [show ∀ x s, decompositionEmbedding₃ B x s = Fam.decompositionEmbedding₂ B x s from fun x s => show toAbsoluteGalois p ((ofAbsGaloisRat p x)⁻¹ * B.dec₀ s * ofAbsGaloisRat p x) = _ by simp [Fam.decompositionEmbedding₂]]
  have mem : ∀ v u, Fam.decompositionEmbedding₂ B (g v) (art (𝒦 v) u) ∈ K.fixingSubgroup := fun v u => by
    have c : Z.IsChar K.fixingSubgroup .univ fun x => if x ∈ K.fixingSubgroup then 1 else 0 :=
      ⟨continuousOn_const.congr fun _ h => if_pos h, if_pos (one_mem _), fun a h b l => by rw [if_pos h, if_pos l, if_pos (mul_mem h l), mul_one], by simp⟩
    have := (hX.idelic_inc c v u).symm.trans (((idelic_spec c).2 _).trans (if_pos (recip K _).2))
    exact by_contra fun n => zero_ne_one ((if_neg n).symm.trans this)
  induction hf using Submodule.span_induction with
  | zero => exact ⟨⟨fun _ _ => rfl, .of_forall fun _ _ => rfl, fun _ _ _ => rfl⟩, fun _ _ _ => rfl⟩
  | add _ _ _ _ a b => exact ⟨⟨fun y x => congrArg₂ (· + ·) (a.1.global y x) (b.1.global y x), (a.1.ray.and b.1.ray).mono fun _ h y => congrArg₂ (· + ·) (h.1 y) (h.2 y),
      fun y u h => congrArg₂ (· + ·) (a.1.unr y u h) (b.1.unr y u h)⟩, fun y v u => congrArg₂ (· + ·) (a.2 y v u) (b.2 y v u)⟩
  | smul r _ _ a => exact ⟨⟨fun y x => congrArg (r * ·) (a.1.global y x), Eventually.mono a.1.ray fun _ h y => congrArg (r * ·) (h y),
      fun y u h => congrArg (r * ·) (a.1.unr y u h)⟩, fun y v u => congrArg (r * ·) (a.2 y v u)⟩
  | mem f hf =>
  obtain ⟨M, _, _, _, χ, h, ray, fac⟩ : ∃ (M : Type) (_ : CommMonoid M) (_ : TopologicalSpace M) (_ : T2Space M) (χ : GQ → M), Z.IsChar K.fixingSubgroup (above p A.S) χ ∧
      (∀ᶠ u in 𝓝 1, idelic K χ (part A.S u) = 1) ∧ ∀ a b : K.fixingSubgroup, χ a = χ b → f a = f b := by
    obtain h | ⟨h, lc⟩ := hf
    · exact ⟨_, _, _, inferInstance, f, h, Eventually.mono (isTwist_idelic A.finite A.sub h).ray fun u h => by simpa using h 1, fun _ _ => id⟩
    have : CompactSpace K.fixingSubgroup := isCompact_iff_compactSpace.1 (InfiniteGalois.fixingSubgroup_isClosed K).isCompact
    obtain ⟨M, _, _, _, ψ, c, e⟩ := KernelPairing.exists_char lc fun g a b => h.comm g g.2 a a.2 b b.2
    obtain ⟨χ, hχ⟩ : ∃ χ : GQ → M, ∀ a : K.fixingSubgroup, χ a = ψ a := ⟨_, Subtype.val_injective.extend_apply ψ 1⟩
    refine ⟨M, _, _, inferInstance, χ, ⟨continuousOn_iff_continuous_restrict.2 (c.congr fun a => (hχ a).symm), (hχ 1).trans ψ.map_one,
      fun a h b l => by simpa [← hχ] using ψ.map_mul ⟨a, h⟩ ⟨b, l⟩, fun v n i m l => ?_⟩, ?_, fun a b l => ?_⟩
    · rw [hχ ⟨i, m⟩, ← ψ.map_one, e]; exact fun g => h.unr v n g g.2 i m l
    · exact (((map_continuous (idelic K χ)).comp (AdelicRules.continuous_part A.S)).tendsto' 1 1 (by simp)).eventually_mem (s := {1}) (by simp)
    · rw [hχ, hχ, e] at l; simpa using l 1
  have h' : Z.IsChar K.fixingSubgroup .univ χ := { h with unr := by simp }
  obtain ⟨i, e⟩ := idelic_spec h'
  have key : ∀ u, idelic K χ u = 1 → ∀ y, f (recip K (y * u)) = f (recip K y) := fun u h y => fac _ _ (by rw [← e, ← e, map_mul, h, mul_one])
  refine ⟨⟨fun y x => key _ (i.global x) y, ray.mono fun _ => key _, fun x y hy => key _ (i.unr _ h _ (fun w => ?_) ?_) x⟩, fun y v u => fac _ (_ * ⟨_, mem v u⟩) ?_⟩
  · refine (congrArg norm (CharacterCase.GlobalRankOne.localComponent_part (tame p K \ A.S) w y)).trans ?_
    split_ifs; exacts [hy w, norm_one]
  · rintro w ⟨v, m, u⟩
    refine (CharacterCase.GlobalRankOne.localComponent_part (tame p K \ A.S) w y).trans (if_neg fun k => m.elim ((CentralCharacterReciprocity.mem_tame u).1 k.1) fun ⟨w', a, b⟩ => k.2 ?_)
    rwa [IsDedekindDomain.HeightOneSpectrum.ext (u.trans b.symm)]
  · rw [← e, map_mul, Units.val_mul, hX.idelic_inc h', e]; exact (h.mul _ (recip K y).2 _ (mem v u)).symm

end ArtinSoluble.L.Multivectors
