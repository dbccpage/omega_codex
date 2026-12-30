import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Multivectors.Kernels.ApproximateEquivariance
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Multivectors.Kernels.Pairing
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Multivectors.NewVectorLines.ComponentsAboveP
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Multivectors.NewVectorLines.Existence
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Multivectors.Measures.MultilinearLimit
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.ZetaOperator.GaloisCentralCharacter
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Families.LimitFields.AlgebraicCharacters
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
  [IsScalarTower B.F₀ K Qb] {r : Reader K 𝒦 𝒱} {Z : Zeta F N 𝔰.𝔭 X} {Λ : ∀ v, Line (𝒦 v) N} {π : ArtinSoluble.Z.Form} {C : ℝ} {g : P → GQ}
  {A : Op.Aux p K} {T : Set QPlace}

variable (r Z A) in
def Reader.scalar : FinScalar F 𝒱 := Classical.epsilon fun μ =>
  ∀ t, ∀ f ∈ CharacterLocallyConstantSpan p K.fixingSubgroup (above p A.S), μ t f = r.read (kerOf r.ϰ Z A (fun y => f (recip K y)) t)

namespace Reader.Reads
variable (h : r.Reads Z S Λ π C) (hX : X.Along g)
include h hX

theorem scalar_eq (le : S ⊆ A.S) : ∀ t, ∀ f ∈ CharacterLocallyConstantSpan p K.fixingSubgroup (above p A.S),
    r.scalar Z A t f = r.read (kerOf r.ϰ Z A (fun y => f (recip K y)) t) := by
  obtain ⟨M, hM⟩ := exists_multilinear_kerOf Z (h.fits.std_of_le le)
  let l : (((FiniteAdeles₈ K)ˣ → ℂ_[p]) →ₗ[ℂ_[p]] Kern K 𝒦 𝒱) →ₗ[ℂ_[p]] FinMeas p :=
    ⟨⟨fun m => r.read.1 ∘ₗ m ∘ₗ .funLeft _ _ fun y => (recip K y).1, fun _ _ => LinearMap.ext fun _ => r.read.map_add _ _⟩,
      fun c _ => LinearMap.ext fun _ => r.read.map_smul c _⟩
  exact Classical.epsilon_spec (p := fun μ : FinScalar F 𝒱 => ∀ t, ∀ f ∈ CharacterLocallyConstantSpan p K.fixingSubgroup (above p A.S),
    μ t f = r.read (kerOf r.ϰ Z A (fun y => f (recip K y)) t))
    ⟨l.compMultilinearMap M, fun t f hf => congr_arg r.read (hM t _ (isFun_recip hX A hf).1.ray)⟩

theorem bounded (le : S ⊆ A.S) (sub : T ⊆ above p A.S) : Bounded C K.fixingSubgroup T (r.scalar Z A) := fun t f hf M hM => by
  have := (norm_nonneg _).trans (hM 1 (one_mem _))
  rw [h.scalar_eq hX le t f (characterLocallyConstantSpan_mono sub hf), mul_assoc]
  exact h.bound _ _ (by first | exact mul_nonneg (Finset.prod_nonneg fun v _ => norm_nonneg (t v)) this | exact mul_nonneg (Finset.prod_nonneg fun _ _ => NNReal.coe_nonneg _) this) (norm_kerOf Z (h.fits.std_of_le le) (isFun_recip hX A (characterLocallyConstantSpan_mono sub hf)).1.ray (fun y => hM _ (recip K y).2) t)

theorem nearly {η : ∀ v, Fin N → (𝒦 v)ˣ →* ℂ_[p]ˣ} {ω : ∀ v, GL (Fin N) (𝒦 v) → ℂ_[p]} (sph : ∀ v, (Λ v).IsSph (η v) (ω v))
    (has : ∀ v, HasSph X 𝒱 π (Λ v) (ω v)) (n : ℕ) : ∀ᶠ e : ℝ × Finset (RamanujanSelberg.Pl K) in 𝓝 0 ×ˢ atTop, ∀ (A : Op.Aux p K) T, S ⊆ A.S →
    (∀ w ∈ e.2, w ∈ A.S → w ∈ S) → T ⊆ above p A.S → Nearly Λ B ω K.fixingSubgroup T g n e.1 (r.scalar Z A) := by
  have inv (v) : ∃ c, ∀ s, Inv s c (ω v) := (NewVectorScalars.small (Λ v)).exists.imp fun c h s y hy => funext fun g => by
    obtain ⟨k, e, rfl⟩ := h y hy
    rw [Function.comp, (sph v).isSph_equivariant_onSide, e, Units.val_one, one_smul]
  choose c inv using inv
  filter_upwards [eventually_all.2 fun v => eventually_all.2 fun s => h.eventually (has v) (inv v !s) n]
  intro e k A T le avoid sub δ f hf al t ht v α lev bd s
  have fn := isFun_recip hX A (characterLocallyConstantSpan_mono sub hf)
  simp only [h.scalar_eq hX le _ f (characterLocallyConstantSpan_mono sub hf)]
  exact k v s ⟨e.1, e.2, A, le, avoid, fun v => onUnits (δ v), fun v u =>
    have : CompactSpace (𝒦 v).fixingSubgroup := isCompact_iff_compactSpace.1 (𝒦 v).fixingSubgroup_isClosed.isCompact
    norm_twist (δ v) _, _, fn.1, fun y v u => by rw [fn.2]; exact al.equi v _ _ (recip K y).2⟩ rfl t ht α lev bd

theorem value (le : S ⊆ A.S) {χ : GQ → ℂ_[p]} (hχ : ArtinSoluble.Z.IsChar K.fixingSubgroup (above p A.S) χ) {s π'} (crit : X.IsCrit s 𝒱 (idelic K χ) π π')
    (has : ∀ v, (Λ v).Has ((idelic K χ).comp (X.inc v)) ((Λ v).t (F v) 𝒱 s ((idelic K χ).comp (X.inc v)))) :
    r.scalar Z A (fun v => (Λ v).t (F v) 𝒱 s ((idelic K χ).comp (X.inc v))) χ = (Z.sign s : ℤ) * 𝔰.𝔭.value s A π' := by
  have := X.totallyComplex
  have mem : χ ∈ CharacterLocallyConstantSpan p _ _ := Submodule.subset_span (.inl hχ)
  have e : (fun y => χ (recip K y)) = toChar (idelic K χ) := funext fun y => ((idelic_spec { hχ with unr := by simp }).2 y).symm
  have fn := (isFun_recip hX A mem).1
  have std := h.fits.std_of_le le
  obtain ⟨η, z, hη, one, cyc, eq⟩ := h.eq
  rw [e] at fn
  rw [h.scalar_eq hX le _ _ mem, e, eq _ _ A.finite (isZeta_kerOf Z std fn _) (fun _ h => h _ _ _ le fn)]
  · have := cyc _ (kerOf_value Z std h.fits (isTwist_idelic A.finite A.sub hχ) crit hη)
    rwa [map_sub, map_smul, one, smul_eq_mul, mul_one, sub_eq_zero] at this
  intro w b k
  obtain ⟨M, hM⟩ := exists_multilinear_kerOf Z std
  generalize ht : (fun v => (Λ v).t (F v) 𝒱 s ((idelic K χ).comp (X.inc v))) = t
  replace has : (Λ w).Has ((idelic K χ).comp (X.inc w)) (t w) := ht ▸ has w
  have := kerOf_move Z std fn.ray t ((idelic K χ).comp (X.inc w)) b k
  rw [has, ← hM _ _ fn.ray, M.map_update_smul, Function.update_eq_self, LinearMap.smul_apply, hM _ _ fn.ray] at this
  rw [this]
  exact congr_arg (fun f => kernelTranslate X b _ (kerOf r.ϰ Z A f t)) (funext fun y => by simp [mul_comm y])

end Reader.Reads

theorem mem_above {v w} (u : ArtinGalois.Z.Under K v w) (h : w ∈ tame p K) : v ∈ above p S ↔ w ∈ S :=
  ⟨fun k => (k.resolve_left ((mem_tame u).1 h)).elim fun _ k => IsDedekindDomain.HeightOneSpectrum.ext (k.2.trans u.symm) ▸ k.1, fun k => .inr ⟨w, k, u⟩⟩

variable {G : Subgroup GQ} {d : ℕ}

theorem char_of_primeOf {v w : QPlace} (h : w ∈ ArtinSoluble.Z.primeOf G v) : w.char = v.char := by obtain ⟨g, -, rfl⟩ := h; simp

theorem isLev_plus (h : Fam.IsLev p G T) (q : Fin d → QPlace) : Fam.IsLev p G (plus G T q) := by
  refine ⟨⟨fun g hg v => Or.imp (h.1.stable g hg v) ?_, (h.1.finite.union (Set.finite_range fun j => (q j).char)).subset ?_⟩, fun v e => .inl (h.2 v e)⟩
  · simp only [Set.mem_iUnion]
    rintro ⟨j, a, ha, rfl⟩; exact ⟨j, g * a, mul_mem hg ha, mul_smul ..⟩
  · rintro _ ⟨v, k, rfl⟩
    exact k.imp (⟨v, ·, rfl⟩) fun k => (Set.mem_iUnion.1 k).imp fun _ h => (char_of_primeOf h).symm

theorem plus_cons (q₀) (q : Fin d → QPlace) : plus G T (Fin.cons q₀ q) = plus G T q ∪ ArtinSoluble.Z.primeOf G q₀ := by
  ext; simp only [plus, Set.mem_union, Set.mem_iUnion, Fin.exists_fin_succ, Fin.cons_zero, Fin.cons_succ, or_comm, or_left_comm]

theorem notMem_plus {v : QPlace} {q : Fin d → QPlace} (h : v ∉ T) (k : ∀ j, v.char ≠ (q j).char) : v ∉ plus G T q :=
  not_or.2 ⟨h, fun m => (Set.mem_iUnion.1 m).elim fun j m => k j (char_of_primeOf m)⟩

end ArtinSoluble.L.Multivectors
