import Gln.AnabelianGeometry.CoveringTowers.Forms.Clifford.DepthOne
import Gln.AnabelianGeometry.CoveringTowers.Forms.Families
import Gln.AnabelianGeometry.CoveringTowers.Forms.Steps

set_option autoImplicit false

noncomputable section

namespace MainClauses.AnabelianReciprocity.Tower

open NumberField Filter Topology Forms

open scoped Pointwise

variable {K : Type} [Field K] [NumberField K] {p g k : ℕ} {X : Level p g k (galoisGroup K)}

namespace AtAlmostAllFrobenius

variable {P Q S : AnabelianReciprocityLaw.Place K → Ideal (𝓞 (AlgebraicClosure K)) → X.group → Prop}

theorem mono (h : AtAlmostAllFrobenius X P) (H : ∀ v 𝔓 e, P v 𝔓 e → Q v 𝔓 e) :
    AtAlmostAllFrobenius X Q :=
  Eventually.mono h fun v h 𝔓 h₁ h₂ e he => H v 𝔓 e (h 𝔓 h₁ h₂ e he)

theorem and (h : AtAlmostAllFrobenius X P) (h' : AtAlmostAllFrobenius X Q) :
    AtAlmostAllFrobenius X fun v 𝔓 e => P v 𝔓 e ∧ Q v 𝔓 e :=
  (Eventually.and h h').mono fun _ h 𝔓 h₁ h₂ e he => ⟨h.1 𝔓 h₁ h₂ e he, h.2 𝔓 h₁ h₂ e he⟩

theorem comap {j : ℕ} {Y : Level p g j (galoisGroup K)} (h : AtAlmostAllFrobenius X P)
    (f : Y.Surjection X) : AtAlmostAllFrobenius Y fun v 𝔓 e => P v 𝔓 (f.hom e) :=
  Eventually.mono h fun _ h 𝔓 h₁ h₂ e he => h 𝔓 h₁ h₂ _ (by rwa [f.proj_hom])

variable [Fact p.Prime] (hR : ReciprocityStep K p)
include hR

theorem forall_mem {s : Set X.group} (h : AtAlmostAllFrobenius X fun _ _ e => e ∈ s) (hs : IsClosed s)
    (e : X.group) : e ∈ s := by
  refine closure_minimal ?_ hs
    ((hR.dense _ h).preimage (Profinite.isOpenMap_of_surjective X.proj X.proj_surjective) e)
  rintro x ⟨v, hv, 𝔓, h₁, h₂, hx⟩
  exact hv 𝔓 h₁ h₂ x hx

theorem eq {a : Ideal (𝓞 (AlgebraicClosure K)) → X.group → PadicAlgCl p} {s t : X.group → PadicAlgCl p}
    (h : AtAlmostAllFrobenius X fun _ 𝔓 e => a 𝔓 e = s e)
    (h' : AtAlmostAllFrobenius X fun _ 𝔓 e => a 𝔓 e = t e) (hs : Continuous s) (ht : Continuous t) :
    s = t :=
  funext <| forall_mem hR ((h.and h').mono fun _ _ _ h => h.1.symm.trans h.2) (isClosed_eq hs ht)

end AtAlmostAllFrobenius

namespace Forms

variable [Fact p.Prime] {ι : PadicAlgCl p ≃+* ℂ} {ρ : FullRepresentation p g (galoisGroup K)}
  {π : Form X} {R : ∀ i, OpenRep p (π.system.type i).base} {V W : Family p X.group}

theorem matches_congr (h : π.Matches ι V) (hV : Agree X V W) : π.Matches ι W :=
  fun N _ hN => hV N hN ▸ h N hN

theorem matches_inducedFamily (hI : InductionStep X) (h : ∀ i, Corresponds ι (R i) (π.component i)) :
    π.Matches ι (inducedFamily π.system R) := by
  intro N _ hN
  refine ((hI.finite π.system N hN).eventually_all.2 fun i _ => (h i).trace).mono
    fun v hv 𝔓 _ _ e he => finsum_congr fun i => finsum_congr fun hi => finsum_congr fun x => ?_
  by_cases hx : x.out⁻¹ * e * x.out ∈ (π.system.type i).domain
  · congr 1
    have : SMulCommClass (AnabelianReciprocityLaw.GaloisGroup K) (𝓞 K) (𝓞 (AlgebraicClosure K)) := ⟨fun σ a y => by
      rw [Algebra.smul_def, Algebra.smul_def, smul_mul']
      exact congrArg (· * _) (Subtype.ext (σ.commutes a))⟩
    refine (hv i hi _ inferInstance inferInstance _ (by simpa using hx) fun y => ?_).symm
    simpa [Ideal.mem_inv_pointwise_smul_iff, smul_sub, mul_smul] using he (X.proj x.out • y)
  · rw [ArtinType.character, Function.extend_apply' _ _ _ fun ⟨a, ha⟩ => hx (ha ▸ a.2)]
    simp

theorem hasDimensions (h : ∀ i, Corresponds ι (R i) (π.component i)) : HasDimensions π.system R :=
  fun i hi => (h i).dim.symm.trans (π.rank i hi)

theorem hasDeterminants_iff (hρ : ρ.IsCyclotomic) (hk : k = 1)
    (h : ∀ i, Corresponds ι (R i) (π.component i)) : HasDeterminants ρ π.system R ↔
    ∀ i, ¬ (π.system.type i).IsTrivialOn X.kernel →
      ∀ᶠ w in cofinite, ((π.component i).map fun f => (f.α w).prod).prod = 1 := by
  refine forall₂_congr fun i hi => ?_
  rw [(h i).det (g - 1) (by subst hk; rw [hasDimensions h i hi, Clifford.dim_eq_one]; omega)]
  exact forall_congr' fun γ => by rw [hρ]

theorem eigenvalue_eq_iff {n : ℕ} (hn : n ≠ 0) (t : PadicAlgCl p) (c a : ℤ_[p]) :
    (t - 1 - algebraMap ℚ_[p] _ c) / n = algebraMap ℚ_[p] _ a ↔
      t = algebraMap ℚ_[p] _ (1 + c + n * a : ℤ_[p]) := by
  rw [div_eq_iff (Nat.cast_ne_zero.2 hn)]
  simp only [PadicInt.coe_add, PadicInt.coe_mul, PadicInt.coe_one, PadicInt.coe_natCast, map_add,
    map_mul, map_one, map_natCast]
  constructor <;> intro h <;> linear_combination h

variable (hR : ReciprocityStep K p)
include hR

theorem agree_of_matches (hV : IsIntegralFamily ρ X V) (hW : IsIntegralFamily ρ X W)
    (h : π.Matches ι V) (h' : π.Matches ι W) : Agree X V W := fun N _ hN =>
  (h N hN).eq hR (h' N hN) (continuous_of_character (hV.character N hN))
    (continuous_of_character (hW.character N hN))

variable (hρ : ρ.IsCyclotomic)
include hρ

variable (X) in
theorem absNorm_eq_multiplier : AtAlmostAllFrobenius X fun v _ e =>
    (v.asIdeal.absNorm : PadicAlgCl p) = algebraMap ℚ_[p] _ (ρ.multiplier (X.proj e) : ℤ_[p]) :=
  hR.cyclotomic.mono fun v h 𝔓 h₁ h₂ e he => by simp only [hρ _, h _ ⟨𝔓, h₁, h₂, he⟩]; simp

theorem isIntegralFamily_inducedFamily (hI : InductionStep X) (hπ : π.IsEigenform ι ρ)
    (h : ∀ i, Corresponds ι (R i) (π.component i)) :
    IsIntegralFamily ρ X (inducedFamily π.system R) := by
  have hm := matches_inducedFamily hI h
  have hc N [Subgroup.Normal N] hN := continuous_of_character (hI.character π.system R N hN)
  have hi : Continuous fun a : ℤ_[p] => algebraMap ℚ_[p] (PadicAlgCl p) a :=
    (continuous_algebraMap _ _).comp continuous_subtype_val
  have base := congrFun <| (hm _ (.refl _)).eq hR hπ.base (hc _ (.refl _))
    (hi.comp (ρ.hom.comp X.proj).continuous.matrix_trace)
  refine ⟨hI.character _ R, hI.invariants _ R, hI.deck _ R (hasDimensions h) ?_, base,
    fun hk N _ hN hle => ?_, fun N _ hN e => ?_⟩
  · rw [base]
    simp [two_mul]
  · have : IsTopologicallyFG X.kernel := Level.isTopologicallyFG_kernel X
    have : IsTopologicallyFG N := hN.isTopologicallyFG X.isClosed_kernel
    exact (hm N hN).eq hR (hπ.abelian hk N hN hle) (hc N hN)
      (continuous_of_character (exists_representation_homologyTrace p N))
  · have hF := (((hc N hN).sub (continuous_const (y := 1))).sub
      (hi.comp (ρ.multiplier.comp X.proj).continuous)).div
      ((isLocallyConstant_centralizerOrder hN).comp Nat.cast).continuous
      fun e => Nat.cast_ne_zero.2 (centralizerOrder_ne_zero hN e)
    refine (AtAlmostAllFrobenius.forall_mem hR ?_ ((isCompact_range hi).isClosed.preimage hF) e).imp
      fun a ha => (eigenvalue_eq_iff (centralizerOrder_ne_zero hN e) _ _ a).1 ha.symm
    refine ((hπ.integral N hN).and ((hm N hN).and (absNorm_eq_multiplier X hR hρ))).mono ?_
    rintro v 𝔓 e ⟨⟨a, ha⟩, h₁, h₂⟩
    rw [h₁, h₂] at ha
    exact ⟨a, ha.symm⟩

theorem exists_eigenform (hI : InductionStep X) (hV : IsIntegralFamily ρ X V) {Θ : ArtinSystem p X}
    {R : ∀ i, OpenRep p (Θ.type i).base} (hd : HasDimensions Θ R) (ha : Agree X V (inducedFamily Θ R))
    (hw : ∀ i, IsWeilGerm (R i).character) (hk : k = 1 → Θ.IsSplit ∧ HasDeterminants ρ Θ R) :
    ∃ π : Form X, π.IsEigenform ι ρ ∧ π.Matches ι V := by
  choose f hf using fun i => hR.automorphic ι _ (R i) (hw i)
  let π : Form X := ⟨Θ, f, fun i hi => (hf i).dim.trans (hd i hi)⟩
  have hm : π.Matches ι V := matches_congr (matches_inducedFamily (π := π) hI hf) (agree_symm ha)
  refine ⟨π, ⟨(hm _ (.refl _)).mono fun _ _ e h => h.trans (hV.base e),
    fun h => ⟨(hk h).1, (hasDeterminants_iff (π := π) hρ h hf).1 (hk h).2⟩,
    fun h N _ hN hle => hV.abelian h N hN hle ▸ hm N hN, fun N _ hN => ?_⟩, hm⟩
  refine ((hm N hN).and (absNorm_eq_multiplier X hR hρ)).mono fun v 𝔓 e h => ?_
  rw [h.1, h.2]
  exact (hV.congruence N hN e).imp fun a => (eigenvalue_eq_iff (centralizerOrder_ne_zero hN e) _ _ a).2

end Forms

end MainClauses.AnabelianReciprocity.Tower
