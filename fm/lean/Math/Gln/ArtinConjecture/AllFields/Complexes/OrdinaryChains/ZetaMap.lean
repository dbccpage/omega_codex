import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.Transfer
import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.ZetaNaturality
noncomputable section
open scoped Classical TensorProduct Pointwise
open Matrix NumberField Function
namespace ArtinAllFields.Cx
open Ch
namespace Side
variable {p N N₁ N₂ g : ℕ} [Fact p.Prime] [NeZero N] [NeZero N₁] [NeZero N₂] {K R R' W W' M : Type} [Field K] [NumberField K] [CommRing R] [CommRing R']
  [Algebra ℤ_[p] R] [Algebra ℤ_[p] R'] [AddCommGroup W] [Module R W] [AddCommGroup W'] [Module R' W'] [AddCommGroup M] [Module R M] (X : Side p K)
  {S T : Set (Pl K)} {A A₀ : Set (Pos K)}

variable {X} {U U₁ U₂ : Subgroup (GA K N)} {Φ Φ' : Mat K N N → R} {c : Ker N N K R} {la la' : (Af K)ˣ → R} {π : Submodule R (GA K N → W)}

theorem IsZetaDatum.isTransfer (h : X.IsZetaDatum S U₁ U₂ Φ c la) (le : T ⊆ S) (hA : X.IsSupp S A) (same : T = S ∨ U₁ = U₂ := by simp) :
    X.IsTransfer A (coef T U₁ π) (X.sys (coef T U₂ π) A) (.id _) id (X.zetaKernel S U₂ Φ la) (X.zetaLattice S U₁) := by
  have main (π : Submodule R (GA K N → W)) : X.IsTransfer A (coef S U₁ π) (X.sys (coef S U₂ π) A) (.id _) id (X.zetaKernel S U₂ Φ la) (X.zetaLattice S U₁) := by
    have t := h.toZ'.isTransfer (π := π) hA
    have st {f : GA K N → W} {z} (n : X.zetaKernel S U₂ Φ la f z ≠ 0) {F} (s : X.Stable .univ F z.2) : (X.zetaShape N S S (1 : Kˣ →* R)).St F z.2 :=
      let ⟨_, r⟩ := Tr.rel_of_ne X (a := z.1) (y := z.2) n
      ⟨r.finrank_eq X h.lev fun v _ => s v trivial, fun v _ => s v trivial⟩
    exact { t with
      eqv := by simpa only [shapeCorrespondence_ρ, corr_ρ, funext_iff, zetaShape, MonoidHom.one_apply, mul_one] using t.eqv
      sub := fun s ne b m l => Lc.mem_schwartzTensor.2 ((Tr.mem_testsOn_iff_isSch.1 (t.sub s ne b m l)).imp_left (·.mono (Set.subset_univ _)))
      bd := fun j b m z n F al => (t.bd j b m z n F al).imp (· ∘ st n) (· ∘ st n)
      null := fun s ne b m o z ex => not_not.1 fun n => n (t.null s ne b m o z fun G sh => (ex G sh).imp fun _ => .imp_right (st n)) }
  obtain rfl | rfl := same
  · exact main π
  · obtain ⟨π', e⟩ := exists_coef (π := π) le h.lev.finite h.lv₁
    exact e ▸ main π'

variable (X S U₁ U₂) in
inductive IsPair : OrdinaryCoefficientSystem N K R W → OrdinaryCoefficientSystem N K R W → Prop
  | sys (π : Submodule R (GA K N → W)) (A : Set (Pos K)) : X.IsSupp S A → IsPair (X.sys (coef S U₂ π) A) (X.sys (coef S U₁ π) A)
  | rel (π : Submodule R (GA K N → W)) (A₀ A : Set (Pos K)) : X.IsSupp S A₀ → X.IsSupp S A → IsPair (X.rel (coef S U₂ π) A₀ A) (X.rel (coef S U₁ π) A₀ A)

variable (X S) in
abbrev IsOrd (Ψ : OrdinaryCoefficientSystem N K R W) : Prop := X.IsPair S (cong p K N) (cong p K N) Ψ Ψ

variable (X S c la) in
abbrev IsStdZ : Prop := X.IsZetaDatum S (cong p K N) (cong p K N) stdTest c la

theorem isStdZ (lev : IsLev p S) (nil : IsNilpotent (p : R)) (hc : X.IsKernel c) (hl : IsClassFn S la) : X.IsStdZ S c la := by
  let O : Subring (Mat K N N) := (ArtinSoluble.Z.K.Ad.integralFiniteAdeles₈ K).matrix
  have cpt : IsCompact (O : Set (Mat K N N)) := ArtinSoluble.Z.K.Ad.isCompact_integral_finiteAdeles.matrix
  have s : Lc.IsSch .univ (stdTest : Mat K N N → R) := by
    convert Lc.IsSch.ite ⟨cpt, ArtinSoluble.Z.K.Ad.isOpen_integral_finiteAdeles₂.matrix, Set.subset_univ _⟩ (1 : R) using 2
    unfold stdTest; congr
  have m {u} (h : u ∈ cong p K N) : u.val ∈ O := Lc.entry_mem_integers_of_mem_cong h
  refine ⟨lev, nil, isLv_congruence_group, isLv_congruence_group, s.1, s.2, fun u hu v hv y => if_congr (?_ : v.val * y * u.val ∈ O ↔ y ∈ O) rfl rfl, hc, hl⟩
  exact ⟨fun h => by simpa [-coe_units_inv, mul_assoc] using O.mul_mem (O.mul_mem (m (inv_mem hv)) h) (m (inv_mem hu)),
    fun h => O.mul_mem (O.mul_mem (m hv) h) (m hu)⟩

variable {Ψ Ψ' Ψ₁ Ψ₂ : OrdinaryCoefficientSystem N K R W}

omit [Fact p.Prime] [NeZero N] [Algebra ℤ_[p] R] in
theorem IsPair.toPair' (k : X.IsPair S U₁ U₂ Ψ₂ Ψ₁) : X.IsPair' S S U₁ U₂ Ψ₂ Ψ₁ := by
  cases k
  exacts [.sys _ _ ‹_›, .rel _ _ _ ‹_› ‹_›]

theorem IsPair.mono (h : X.IsPair T U U Ψ Ψ) (le : T ⊆ S) (fin : S.Finite) (hU : IsLevelSubgroup p U) : X.IsPair S U U Ψ Ψ := by
  have mono {A} (h : X.IsSupp T A) : X.IsSupp S A := fun I m I' s => h I m I' fun v hv => s v (le hv)
  obtain ⟨π, A, hA⟩ | ⟨π, A₀, A, h₀, hA⟩ := h.toPair'.cases_eq
  all_goals obtain ⟨π', e⟩ := exists_coef (π := π) le fin hU; rw [hA.2, e]
  exacts [.sys _ _ (mono hA.1), .rel _ _ _ (mono h₀) (mono hA.1)]

theorem IsZetaDatum.isCo (h : X.IsZetaDatum S U₁ U₂ Φ c la) (k : X.IsPair S U₁ U₂ Ψ₂ Ψ₁) {η : _ → _ → M} (hη : Ψ₁.IsCo η) :
    Ψ₂.IsCo (X.zetaCo S U₁ U₂ Φ c la η) ∧ Ψ₂.desc (X.zetaCo S U₁ U₂ Φ c la η) = Ψ₁.desc η ∘ₗ X.zetaGen S U₁ U₂ Φ c la Ψ₂ Ψ₁ := 
  h.toZ'.isCo k.toPair' hη

theorem IsZetaDatum.isHom (h : X.IsZetaDatum S U₁ U₂ Φ c la) (k : X.IsPair S U₁ U₂ Ψ₂ Ψ₁) : IsHom 0 (X.zetaGen S U₁ U₂ Φ c la Ψ₂ Ψ₁) := h.toZ'.isHom k.toPair'

theorem IsZetaDatum.linear (h : X.IsZetaDatum S U₁ U₂ Φ c la) (h' : X.IsZetaDatum S U₁ U₂ Φ' c la') (k : X.IsPair S U₁ U₂ Ψ₂ Ψ₁) (r : R) :
    let Z := fun Φ la => X.zetaGen S U₁ U₂ Φ c la Ψ₂ Ψ₁
    Z Φ (r • la + la') = r • Z Φ la + Z Φ la' ∧ Z (r • Φ + Φ') la = r • Z Φ la + Z Φ' la := h.toZ'.linear k.toPair' h'.toZ' r

theorem IsZetaDatum.natural {Ψ₁' Ψ₂' : OrdinaryCoefficientSystem N K R M} (h : X.IsZetaDatum S U₁ U₂ Φ c la) (k : X.IsPair S U₁ U₂ Ψ₂ Ψ₁) (k' : X.IsPair S U₁ U₂ Ψ₂' Ψ₁') (le : T ⊆ S) {φ}
    (m₂ : Ψ₂.IsMap Ψ₂' id id (locOp T φ)) (m₁ : Ψ₁.IsMap Ψ₁' id id (locOp T φ)) :
    X.zetaGen S U₁ U₂ Φ c la Ψ₂' Ψ₁' ∘ₗ Ψ₂.map _ id (locOp T φ) = Ψ₁.map _ id (locOp T φ) ∘ₗ X.zetaGen S U₁ U₂ Φ c la Ψ₂ Ψ₁ := 
  h.toZ'.natural k.toPair' k'.toPair' le m₂ m₁

theorem IsZetaDatum.change {Ψ₁' Ψ₂' : OrdinaryCoefficientSystem N K R' W'} (h : X.IsZetaDatum S U₁ U₂ Φ c la) (k : X.IsPair S U₁ U₂ Ψ₂ Ψ₁) (k' : X.IsPair S U₁ U₂ Ψ₂' Ψ₁') {φ : R →+* R'}
    {w : W →ₛₗ[φ] W'} (m₂ : IsChange w Ψ₂ Ψ₂') (m₁ : IsChange w Ψ₁ Ψ₁') (x) :
    X.zetaGen S U₁ U₂ (φ ∘ Φ) (φ ∘ c ·) (φ ∘ la) Ψ₂' Ψ₁' (change w Ψ₂ _ x) = change w Ψ₁ _ (X.zetaGen S U₁ U₂ Φ c la Ψ₂ Ψ₁ x) := 
  h.toZ'.change k.toPair' k'.toPair' m₂ m₁ x

theorem zeta_twist (h : X.IsStdZ S c la) (k : X.IsOrd S Ψ) (k' : X.IsOrd S Ψ') {χ : (Af K)ˣ →* R} (hχ : IsClassFn S χ) (m : Ψ'.IsMap Ψ id id (X.twist χ)) :
    X.zeta S c (la * χ) Ψ ∘ₗ Ψ'.map Ψ id (X.twist χ) = Ψ'.map Ψ id (X.twist χ) ∘ₗ X.zeta S c la Ψ' := 
  h.toZ'.twist k'.toPair' k.toPair' hχ m m

end ArtinAllFields.Cx.Side
