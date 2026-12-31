import Gln.AnabelianGeometry.ReciprocityLaw.HodgeTateWeights.LocalBasic
import Gln.AnabelianGeometry.ReciprocityLaw.HodgeTateWeights.Dihedral
import Gln.AnabelianGeometry.ReciprocityLaw.Layers.Existence

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Weights
open NumberField Matrix Module Submodule
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal (padicAbsGaloisGroup padicAbsGalois_smul_algebraMap)
open AbsoluteGrothendieck.L0 (chi)

variable {K : Type} [Field K] {X : Extension K} {ℓ : ℕ} [Fact ℓ.Prime]
  {ι : AlgebraicClosure K →+* PadicAlgCl ℓ}

namespace DualBasis

variable (ℓ) in
theorem exists_character {G : Type} [Group G] [TopologicalSpace G] {g n : ℕ} {a b : Fin g → G}
    {c : Fin n → G} (h : IsSurfacePresentation a b c) :
    ∃ φ : G → ℤ_[ℓ], Continuous φ ∧ (∀ x y, φ (x * y) = φ x + φ y) ∧ ∀ i, φ (a i) = 1 := by
  choose f hf hu using fun m : ℕ => h.2 (Multiplicative (ZMod (ℓ ^ m))) (fun _ => .ofAdd 1)
    (fun _ => 1) (fun _ => 1) (by simp [surfaceWord])
  have hlim (x : G) : ∃ z : ℤ_[ℓ], ∀ m, PadicInt.toZModPow m z = (f m x).toAdd := by
    refine Dihedral.exists_padicInt _ fun m m' hm => ?_
    let r := ZMod.castHom (pow_dvd_pow ℓ hm) (ZMod (ℓ ^ m))
    let q := r.toAddMonoidHom.toMultiplicative
    obtain ⟨hl, ha, hb, hc⟩ := hf m'
    exact DFunLike.congr_fun (hu m (q.comp (f m')) ⟨hl.comp q,
      funext fun i => (congrArg q (congrFun ha i)).trans r.map_one,
      funext fun i => (congrArg q (congrFun hb i)).trans q.map_one,
      funext fun i => (congrArg q (congrFun hc i)).trans q.map_one⟩) x
  choose φ hφ using hlim
  refine ⟨φ, Dihedral.continuous_of_toZModPow fun m => ?_,
    fun x y => PadicInt.ext_of_toZModPow.1 fun m => by simp [hφ],
    fun i => PadicInt.ext_of_toZModPow.1 fun m => ?_⟩
  · simp only [hφ]
    exact (hf m).1.comp Multiplicative.toAdd
  · rw [hφ, map_one]
    exact congrFun (hf m).2.1 i

theorem rank_ne_zero [NumberField K] (hX : X.IsClosedSurface) (V : X.topLevel.Layer ℓ) :
    V.N ≠ 0 := by
  obtain ⟨g, hg, a, b, c, h, -⟩ := id hX
  obtain ⟨φ, hc, hφ, ha⟩ := exists_character ℓ h
  let j (x : X.topLevel.proj.ker) : X.Δ := ⟨x.1.1, x.2⟩
  have hj : Continuous j := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  let f : X.topLevel.H1 ℓ := ⟨fun x => φ (j x), continuous_subtype_val.comp (hc.comp hj),
    fun x y => congrArg Subtype.val (hφ (j x) (j y)),
    by simp [Extension.cuspidal, hX.cuspGroups]⟩
  intro hN
  have h0 : f = 0 := V.basis.ext_elem fun i => (i.cast hN).elim0
  let i : Fin g := ⟨0, by omega⟩
  have : (φ (a i) : ℚ_[ℓ]) = 0 := congrFun (congrArg Subtype.val h0) ⟨⟨a i, trivial⟩, (a i).2⟩
  simp [ha] at this

theorem exists_basis {k M : Type} [Field k] [AddCommGroup M] [Module k M] [FiniteDimensional k M]
    (S : ℕ → Set M) (h : span k (S 0) ⊔ span k (S 1) = ⊤) (h1 : span k (S 1) ≠ ⊥) :
    ∃ (I : Type) (_ : Fintype I) (b : Basis I k M) (w : I → ℕ),
      (∃ i, w i = 1) ∧ ∀ i, w i ≤ 1 ∧ b i ∈ S (w i) := by
  classical
  obtain ⟨x, hx, h0⟩ : ∃ x ∈ S 1, x ≠ 0 := by simpa [span_eq_bot] using h1
  have hl : LinearIndepOn k id {x} := .singleton h0
  have hs : {x} ⊆ S 0 ∪ S 1 := Set.singleton_subset_iff.2 (.inr hx)
  have ht : ⊤ ≤ span k (S 0 ∪ S 1) := by rw [span_union, h]
  let b := Basis.extendLe hl hs ht
  obtain ⟨i, hi⟩ : ∃ i, b i = x := Basis.subset_extendLe hl hs ht rfl
  refine ⟨_, FiniteDimensional.fintypeBasisIndex b, b, fun i => if b i ∈ S 1 then 1 else 0,
    ⟨i, by simp [hi, hx]⟩, fun j => ?_⟩
  have hj : b j ∈ S 0 ∪ S 1 := Basis.extendLe_subset hl hs ht ⟨j, rfl⟩
  by_cases hb : b j ∈ S 1
  · simp [hb]
  · simpa [hb] using hj

variable {Y : X.Level} (V : Y.Layer ℓ)

def act (r : Y.R) (s : padicAbsGaloisGroup ℓ) :
    (Fin V.N → ℂ_[ℓ]) →ₛₗ[MulSemiringAction.toRingHom _ ℂ_[ℓ] s] Fin V.N → ℂ_[ℓ] where
  toFun x := matrixOver V.ρ ℂ_[ℓ] (Y.proj r) *ᵥ fun i => s • x i
  map_add' x y := by
    rw [← mulVec_add]
    exact congrArg _ (funext fun i => smul_add s _ _)
  map_smul' c x := by
    rw [← mulVec_smul]
    exact congrArg _ (funext fun i => smul_mul' s _ _)

def cls (x : X.E) : Fin V.N → ℂ_[ℓ] := fun i => algebraMap ℚ_[ℓ] _ (V.cls x i)

theorem cls_conj (r : Y.R) (s : padicAbsGaloisGroup ℓ) (x : X.E) :
    cls V (r * x * (r : X.E)⁻¹) = act V r s (cls V x) := by
  ext i
  rw [cls, V.cls_conj, RingHom.map_mulVec]
  exact congrArg (fun y => (matrixOver V.ρ ℂ_[ℓ] (Y.proj r) *ᵥ y) i)
    (funext fun j => (padicAbsGalois_smul_algebraMap s _).symm)

theorem eq_zero_of_cls {l : Dual ℂ_[ℓ] (Fin V.N → ℂ_[ℓ])} (h : ∀ x ∈ Y.geom, l (cls V x) = 0) :
    l = 0 := by
  have h0 : l.restrictScalars ℚ_[ℓ] ∘ₗ (Algebra.linearMap ℚ_[ℓ] ℂ_[ℓ]).compLeft _ = 0 :=
    LinearMap.ext_on V.span_cls (Set.forall_mem_image.2 h)
  ext i
  refine (congrArg l ?_).trans (LinearMap.congr_fun h0 (Pi.single i 1))
  ext j
  by_cases hj : j = i <;> simp [hj]

theorem exists_eigenbasis [NumberField K] {v : Place K} (hv : Induces ι v) (hW : X.WeightsAt v) :
    ∃ (I : Type) (_ : Fintype I) (b : Basis I ℂ_[ℓ] (Fin V.N → ℂ_[ℓ])) (w : I → ℕ),
      (V.N ≠ 0 → ∃ i, w i = 1) ∧ ∀ i, w i ≤ 1 ∧ ∀ (z : localGroup X ι) (hz : z.1.1 ∈ Y.R),
        act V ⟨_, hz⟩ z.1.2 (b i) = chi ℓ z.1.2 ^ w i • b i := by
  by_cases hN : V.N = 0
  · exact ⟨_, inferInstance, Pi.basisFun _ _, 0, fun h => (h hN).elim, fun i => (i.cast hN).elim0⟩
  obtain ⟨h, -, h1⟩ := hW ℓ Y V ((algebraMap _ _).comp (ι.comp Y.τ.toRingHom))
    (fun x hx => by simpa using hv x hx) hN
  simp only [hodgeTatePart_eq_span] at h h1
  obtain ⟨I, _, b, w, hw, hb⟩ := exists_basis (fun w => {x | ∀ (σ : GaloisGroup Y.L) (s : padicAbsGaloisGroup ℓ),
    (∀ y, ι (Y.τ (σ y)) = s (ι (Y.τ y))) →
      matrixOver V.ρ ℂ_[ℓ] σ *ᵥ (fun i => s • x i) = chi ℓ s ^ w • x}) h h1
  exact ⟨I, ‹_›, b, w, fun _ => hw, fun i => ⟨(hb i).1, fun z hz => (hb i).2 _ _ fun y =>
    (congrArg ι (Y.proj_apply _ y)).trans (z.2 _)⟩⟩

variable {O : Subgroup (localProj X ι).ker} (hO : ∀ u, u ∈ O ↔ u.1.1.1 ∈ Y.R)

variable (O) in
def character : Dual ℂ_[ℓ] (Fin V.N → ℂ_[ℓ]) →ₗ[ℂ_[ℓ]] O → ℂ_[ℓ] where
  toFun l u := l (cls V u.1.1.1.1)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def geomEquiv : O ≃ₜ* Y.geom where
  toFun u := ⟨u.1.1.1.1, (hO _).1 u.2, (localKerEquiv X ι u).2⟩
  invFun x := ⟨(localKerEquiv X ι).symm ⟨x, x.2.2⟩, (hO _).2 x.2.1⟩
  left_inv u := Subtype.ext ((localKerEquiv X ι).left_inv u)
  right_inv _ := rfl
  map_mul' _ _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

include hO

theorem isHom_character (l : Dual ℂ_[ℓ] (Fin V.N → ℂ_[ℓ])) :
    AbsoluteGrothendieck.FreeProPHodgeTateWeights.isContinuousHomToCp ℓ O (character V O l) := by
  have hm (u : O) : u.1.1.1.1 ∈ Y.geom := (geomEquiv hO u).2
  have hc := V.continuousOn_cls.comp_continuous (f := fun u : O => u.1.1.1.1) (by fun_prop) hm
  refine ⟨l.continuous_on_pi.comp <| continuous_pi fun i =>
    (continuous_algebraMap _ _).comp ((continuous_apply i).comp hc), fun u u' => ?_⟩
  refine (congrArg l (funext fun i => ?_)).trans (map_add l _ _)
  exact (congrArg (algebraMap _ _) (congrFun (V.cls_mul (hm u) (hm u')) i)).trans (map_add _ _ _)

theorem character_injective : Function.Injective (character V O) :=
  (injective_iff_map_eq_zero _).2 fun _ h =>
    eq_zero_of_cls V fun x hx => congrFun h ((geomEquiv hO).symm ⟨x, hx⟩)

theorem exists_character_eq [NumberField K] (hX : X.IsClosedSurface) {φ : O → ℂ_[ℓ]}
    (hφ : AbsoluteGrothendieck.FreeProPHodgeTateWeights.isContinuousHomToCp ℓ O φ) : ∃ l, character V O l = φ := by
  obtain ⟨f, hf⟩ : ∃ f : X.E → ℂ_[ℓ], ∀ x : Y.geom, f x = φ ((geomEquiv hO).symm x) :=
    ⟨_, Subtype.val_injective.extend_apply _ fun _ => (0 : ℂ_[ℓ])⟩
  obtain ⟨g, hg⟩ := V.exists_linearMap hX.isHyperbolic f
    (continuousOn_iff_continuous_domRestrict.2 <|
      (hφ.1.comp (geomEquiv hO).symm.continuous).congr fun x => (hf x).symm)
    (fun x hx y hy => (hf (⟨x, hx⟩ * ⟨y, hy⟩)).trans (by rw [map_mul, hφ.2, ← hf, ← hf]))
    (by simp [Extension.cuspidal, hX.cuspGroups])
  refine ⟨Fintype.linearCombination _ fun i => g fun j => if i = j then 1 else 0,
    funext fun u => ?_⟩
  conv_rhs => rw [← (geomEquiv hO).symm_apply_apply u, ← hf, hg _ (geomEquiv hO u).2,
    g.pi_apply_eq_sum_univ]
  simp only [Algebra.smul_def]
  rfl

theorem character_coord_conj {I : Type} (b : Basis I ℂ_[ℓ] (Fin V.N → ℂ_[ℓ])) (c : I → ℂ_[ℓ])
    (z : localGroup X ι) (hz : z.1.1 ∈ Y.R) (hb : ∀ i, act V ⟨_, hz⟩ z.1.2 (b i) = c i • b i)
    (i : I) (u : O) (y : (localProj X ι).ker) (h : y.1 = z * u.1.1 * z⁻¹) :
    ∃ hy : y ∈ O, character V O (b.coord i) ⟨y, hy⟩ = c i * z.1.2 • character V O (b.coord i) u := by
  have hy : y.1.1.1 = z.1.1 * u.1.1.1.1 * z.1.1⁻¹ := congrArg (·.1.1) h
  refine ⟨(hO _).2 (hy ▸ mul_mem (mul_mem hz ((hO _).1 u.2)) (inv_mem hz)), ?_⟩
  have e : (b.coord i).comp (act V ⟨_, hz⟩ z.1.2) =
      c i • (MulSemiringAction.toRingHom _ ℂ_[ℓ] z.1.2).toSemilinearMap.comp (b.coord i) :=
    b.ext fun j => by by_cases hj : j = i <;> simp [hb, hj]
  exact (congrArg (b.coord i) ((congrArg (cls V) hy).trans (cls_conj V ⟨_, hz⟩ z.1.2 _))).trans
    (LinearMap.congr_fun e _)

end DualBasis

open DualBasis in
theorem localOfWeights : LocalOfWeights := by
  intro K _ _ X ℓ _ ι v hX hv hW
  constructor
  · intro O ho φ hφ
    obtain ⟨Y, hY⟩ := X.exists_level_geom
      (OpenSubgroup.comap (localKerEquiv X ι).symm.toMonoidHom (localKerEquiv X ι).symm.continuous
        ⟨O, ho⟩)
    have hO (u) : u ∈ O ↔ u.1.1.1 ∈ Y.R := by
      obtain ⟨x, rfl⟩ := (localKerEquiv X ι).symm.surjective u
      exact (hY x).symm
    obtain ⟨V⟩ := hX.isHyperbolic.nonempty_layer Y ℓ
    obtain ⟨I, _, b, w, -, hb⟩ := exists_eigenbasis V hv hW
    obtain ⟨l, rfl⟩ := exists_character_eq V hO hX hφ
    rw [← b.sum_dual_apply_smul_coord l, map_sum]
    refine sum_mem fun i _ => ?_
    rw [map_smul]
    refine smul_mem _ _ (subset_span ⟨isHom_character V hO _, w i,
      Y.R.toSubgroup.comap (localInclusion X ι), by have := (hb i).1; omega,
      Y.R.isOpen.preimage (continuous_localInclusion X ι), fun z hz => ?_⟩)
    rw [zpow_natCast]
    exact character_coord_conj V hO b _ z hz (fun j => (hb j).2 z hz) i
  · obtain ⟨V⟩ := hX.isHyperbolic.nonempty_layer X.topLevel ℓ
    have hO (u : (localProj X ι).ker) : u ∈ (⊤ : Subgroup _) ↔ u.1.1.1 ∈ X.topLevel.R := Iff.rfl
    obtain ⟨I, _, b, w, hw, hb⟩ := exists_eigenbasis V hv hW
    obtain ⟨i, hi⟩ := hw (rank_ne_zero hX V)
    refine ⟨⊤, character V ⊤ (b.coord i), ⊤, isOpen_univ, isOpen_univ, fun h => ?_,
      isHom_character V hO _, fun z _ => ?_⟩
    · simpa using LinearMap.congr_fun ((map_eq_zero_iff _ (character_injective V hO)).1 h) (b i)
    · have := character_coord_conj V hO b _ z trivial (fun j => (hb j).2 z trivial) i
      rwa [hi, pow_one] at this

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Weights
