import Gln.AnabelianGeometry.Foundations.LFunctions.GroupRingDeterminant.ContinuousCocycles
import Gln.AnabelianGeometry.Foundations.LFunctions.GroupRingDeterminant.JacobsonUnits
noncomputable section
open Classical Matrix
namespace PadicSections.G.FunctionFieldLanglands.ProductFormulaTraceTheory.CocycleTrace
open UniversalCocycleFamily JacobsonUnits
variable {l : ℕ} [Fact l.Prime] {Γ : Type} [Group Γ] [TopologicalSpace Γ] {O Λ J : Type} [CommRing O] [Algebra O (PadicAlgCl l)]
  [Ring Λ] [Algebra O Λ] [Fintype J] {κ : Γ → Λ} {I : Set Γ} {ξ : J → Γ → Λ} {y : J → Γ}
theorem bas [IsLocalRing O] (h : Fam l O κ I ξ y) (ε : Λ →ₐ[O] O) (hε : ∀ x, ε x = 0 → x ∈ (⊥ : Ideal Λ).jacobson)
    {d₀ : Type} [Fintype d₀] [DecidableEq d₀] (ρ₀ : Λ →ₐ[O] Matrix d₀ d₀ (PadicAlgCl l)) (h₀ : Function.Injective ρ₀) :
    ∃ (m : ℕ) (η : Fin m → Γ → Λ) (q : Matrix (Fin m) J O), (∀ b c, ∑ j, q b j • η c (y j) = (1 : Matrix _ _ Λ) b c) ∧
    ∀ (d : Type) [Fintype d] [DecidableEq d] (ρ : Λ →ₐ[O] Matrix d d (PadicAlgCl l)), (∀ j w, (fun g => ρ (η j g) *ᵥ w) ∈ CocyclesVanishingOn (fun g => ρ (κ g)) I) ∧
      ∀ z ∈ CocyclesVanishingOn (fun g => ρ (κ g)) I, ∀ g, z g = ∑ b, ρ (η b g) *ᵥ ∑ j, q b j • z (y j) := by
  let X : Matrix Γ J Λ := Matrix.of fun g j => ξ j g
  let e : Matrix J J Λ := Matrix.of fun i j => ξ j (y i)
  have hX : X * e = X := by
    ext g j; apply h₀; apply toLin'.injective; refine LinearMap.ext fun w => ?_
    have := (h _ ρ₀).2 _ ((h _ ρ₀).1 j w) g
    simp only [toLin'_apply, mul_apply, X, e, of_apply, map_sum, map_mul, sum_mulVec, LinearMap.sum_apply]
    simpa using this.symm
  have he : e * e = e := by ext i j; exact congrFun (congrFun hX (y i)) j
  obtain ⟨m, p, q, h1, h2⟩ := fac (e.map ε) (by rw [← Matrix.map_mul, he])
  have mm : ∀ {a b : Type} (A : Matrix a b O), (A.map (algebraMap O Λ)).map ε = A := fun A => by ext; simp
  set p' := p.map (algebraMap O Λ)
  set q' := q.map (algebraMap O Λ)
  have w1 : (q' * e * p').map ε = 1 := by
    rw [Matrix.map_mul, Matrix.map_mul, mm, mm, ← h1, ← Matrix.mul_assoc, h2, Matrix.one_mul, h2]
  obtain ⟨w, hw⟩ := unit ε.toRingHom hε _ w1
  have w2 : w⁻¹.val.map ε = 1 := by
    have := congrArg (fun A => A.map ε) w.mul_inv
    simp only [Matrix.map_mul, hw, w1] at this
    simpa using this
  have k1 : q' * e * (e * p' * w⁻¹.val) = 1 := by
    rw [← w.mul_inv, hw]; simp only [← Matrix.mul_assoc]; rw [Matrix.mul_assoc q', he]
  have k2 : e * p' * w⁻¹.val * (q' * e) = e := by
    set t := e * p' * w⁻¹.val * (q' * e) with ht
    have t1 : t * t = t := by rw [ht, Matrix.mul_assoc, ← Matrix.mul_assoc (q' * e), k1, Matrix.one_mul]
    have t2 : e * t = t := by rw [ht]; simp only [← Matrix.mul_assoc, he]
    have t3 : t * e = t := by rw [ht]; simp only [Matrix.mul_assoc, he]
    have hu := unit ε.toRingHom hε (1 - (e - t)) (by
      have : t.map ε = e.map ε := by
        simp only [ht, Matrix.map_mul, w2, p', q', mm, Matrix.mul_one]
        rw [Matrix.mul_assoc, ← Matrix.mul_assoc p, h1, ← Matrix.map_mul, ← Matrix.map_mul, he, he]
      show ε.mapMatrix _ = 1
      rw [map_sub, map_sub, map_one]
      simp [this])
    have : (1 - (e - t)) * (e - t) = 0 := by simp [sub_mul, mul_sub, t1, t2, t3, he]
    exact (sub_eq_zero.1 (hu.mul_right_eq_zero.1 this)).symm
  have k3 : X * p' * w⁻¹.val * q' * e = X := by
    conv_rhs => rw [← hX, ← k2]
    simp only [← Matrix.mul_assoc, hX]
  refine ⟨m, fun b g => (X * (p' * w⁻¹.val)) g b, q, fun b c => ?_, fun d _ _ ρ => ⟨fun b v => ?_, fun z hz g => ?_⟩⟩
  · rw [← w.mul_inv, hw, Matrix.mul_assoc, Matrix.mul_assoc, mul_apply]
    exact Finset.sum_congr rfl fun j _ => Algebra.smul_def _ _
  · have := Submodule.sum_mem _ fun j (_ : j ∈ Finset.univ) => (h d ρ).1 j (ρ ((p' * w⁻¹.val) j b) *ᵥ v)
    convert this using 1
    ext1 g; show ρ (∑ j, ξ j g * (p' * w⁻¹.val) j b) *ᵥ v = _; simp [sum_mulVec]
  · have a1 : ∀ {a : Type} [Fintype a] (A : Matrix Γ a Λ) (B : Matrix a J Λ), ∑ i, ρ ((A * B) g i) *ᵥ z (y i) =
        ∑ b, ρ (A g b) *ᵥ ∑ i, ρ (B b i) *ᵥ z (y i) := fun A B => by
      simp only [mul_apply, map_sum, map_mul, sum_mulVec, mulVec_sum, mulVec_mulVec]; exact Finset.sum_comm
    have a2 : z g = ∑ i, ρ (X g i) *ᵥ z (y i) := (h d ρ).2 z hz g
    have a3 : ∀ j, ∑ i, ρ (e j i) *ᵥ z (y i) = z (y j) := fun j => ((h d ρ).2 z hz _).symm
    rw [a2]
    conv_lhs => rw [← k3]
    rw [a1]; simp only [a3]
    rw [a1, Matrix.mul_assoc]
    simp [q', Algebra.algebraMap_eq_smul_one, smul_mulVec]
theorem operatorDatum {m d : Type} [Fintype m] [DecidableEq m] [Fintype d] [DecidableEq d] (ρ : Λ →ₐ[O] Matrix d d (PadicAlgCl l)) (η : m → Γ → Λ) (q : Matrix m J O)
    (h1 : ∀ b c, ∑ j, q b j • η c (y j) = (1 : Matrix _ _ Λ) b c) (S : Submodule (PadicAlgCl l) (Γ → d → PadicAlgCl l))
    (h2 : ∀ j w, (fun g => ρ (η j g) *ᵥ w) ∈ S) (h3 : ∀ z ∈ S, ∀ g, z g = ∑ b, ρ (η b g) *ᵥ ∑ j, q b j • z (y j)) :
    ∃ α : S ≃ₗ[PadicAlgCl l] (m × d → PadicAlgCl l), ∀ (φ : Γ → Γ) (Φ : Matrix d d (PadicAlgCl l)) (z z' : S), (∀ g, z'.1 g = Φ *ᵥ z.1 (φ g)) →
      α z' = (Matrix.of fun a b : m × d => (Φ * ρ (∑ j, q a.1 j • η b.1 (φ (y j)))) a.2 b.2) *ᵥ α z := by
  let f : S →ₗ[PadicAlgCl l] (m × d → PadicAlgCl l) :=
    { toFun := fun z a => (∑ j, q a.1 j • z.1 (y j)) a.2
      map_add' := fun a b => by ext; simp [Finset.sum_add_distrib]
      map_smul' := fun c a => by ext; simp [Finset.mul_sum] }
  have key : ∀ (φ : Γ → Γ) (Φ : Matrix d d (PadicAlgCl l)) (w : m → d → PadicAlgCl l) b, ∑ j, q b j • Φ *ᵥ ∑ c, ρ (η c (φ (y j))) *ᵥ w c =
      ∑ c, (Φ * ρ (∑ j, q b j • η c (φ (y j)))) *ᵥ w c := fun φ Φ w b => by
    simp only [← mulVec_mulVec, map_sum, map_smul, sum_mulVec, mulVec_sum, smul_mulVec, mulVec_smul, Finset.smul_sum]; exact Finset.sum_comm
  refine ⟨LinearEquiv.ofBijective f ⟨(injective_iff_map_eq_zero _).2 fun z hz => ?_, fun w => ?_⟩, fun φ Φ z z' hz => ?_⟩
  · ext1; ext1 g
    rw [h3 _ z.2 g]
    refine Finset.sum_eq_zero fun b _ => ?_
    have : ∑ j, q b j • z.1 (y j) = 0 := funext fun i => congrFun hz (b, i)
    rw [this, mulVec_zero]
  · refine ⟨⟨_, Submodule.sum_mem _ fun c (_ : c ∈ Finset.univ) => h2 c fun i => w (c, i)⟩, funext fun a => ?_⟩
    have := congrFun (key id 1 (fun c i => w (c, i)) a.1) a.2
    simp only [id, h1, one_mulVec, Matrix.one_mul] at this
    show (∑ j, q a.1 j • (∑ c, fun g => ρ (η c g) *ᵥ fun i => w (c, i)) (y j)) a.2 = _
    simp only [Finset.sum_apply (y _)]
    rw [this, Finset.sum_eq_single a.1 (fun c _ hc => by simp [one_apply_ne hc.symm]) (by simp)]; simp
  · ext a
    show (∑ j, q a.1 j • z'.1 (y j)) a.2 = (_ *ᵥ fun a : m × d => (∑ j, q a.1 j • z.1 (y j)) a.2) a
    rw [Finset.sum_congr rfl fun j _ => by rw [hz, h3 _ z.2], key, Finset.sum_apply]
    simp only [mulVec, dotProduct, Fintype.sum_prod_type, of_apply]
def op {d : Type} [Fintype d] {κ : Γ → Matrix d d (PadicAlgCl l)} (φ : Γ →* Γ) (hc : Continuous φ) (hI : ∀ g ∈ I, φ g ∈ I)
    (Φ : Matrix d d (PadicAlgCl l)) (hΦ : ∀ g, Φ * κ (φ g) = κ g * Φ) : CocyclesVanishingOn κ I →ₗ[PadicAlgCl l] CocyclesVanishingOn κ I where
  toFun z := ⟨fun g => Φ *ᵥ z.1 (φ g), continuous_const.matrix_mulVec (z.2.1.comp hc), fun g hg => by
    simp [z.2.2.1 _ (hI g hg)], fun g h => by simp only [map_mul, z.2.2.2, mulVec_add, mulVec_mulVec, hΦ]⟩
  map_add' a b := by ext1; ext1; simp [mulVec_add]
  map_smul' a b := by ext1; ext1; simp [mulVec_smul]
theorem main [IsLocalRing O] (hi : Function.Injective (algebraMap O (PadicAlgCl l))) (h : Fam l O κ I ξ y) (ε : Λ →ₐ[O] O) (hε : ∀ x, ε x = 0 → x ∈ (⊥ : Ideal Λ).jacobson)
    {d₀ : Type} [Fintype d₀] [DecidableEq d₀] (ρ₀ : Λ →ₐ[O] Matrix d₀ d₀ (PadicAlgCl l)) (h₀ : Function.Injective ρ₀)
    (φ ψ : Γ →* Γ) (hc : Continuous φ) (hI : ∀ g ∈ I, φ g ∈ I) (hc' : Continuous ψ) (hI' : ∀ g ∈ I, ψ g ∈ I) (hψ : ∀ g, ψ (φ g) = g)
    (he : ∀ g, ε (κ (ψ g)) = ε (κ g)) : ∃ (m : ℕ) (A : Matrix (Fin m) (Fin m) Λ), IsUnit (A.map ε) ∧
    ∀ (d : Type) [Fintype d] [DecidableEq d] (ρ : Λ →ₐ[O] Matrix d d (PadicAlgCl l)) (Φ : Matrix d d (PadicAlgCl l)), (∀ g, Φ * ρ (κ (φ g)) = ρ (κ g) * Φ) →
      ∀ (n : ℕ) (T : CocyclesVanishingOn (fun g => ρ (κ g)) I →ₗ[PadicAlgCl l] CocyclesVanishingOn (fun g => ρ (κ g)) I), (∀ z g, (T z).1 g = Φ ^ n *ᵥ z.1 (φ^[n] g)) →
      LinearMap.trace _ _ T = ((Matrix.of fun a b : Fin m × d => (Φ * ρ (A a.1 b.1)) a.2 b.2) ^ n).trace := by
  obtain ⟨m, η, q, h1, h2⟩ := bas h ε hε ρ₀ h₀
  refine ⟨m, Matrix.of fun b c => ∑ j, q b j • η c (φ (y j)), ?_, fun d _ _ ρ Φ hΦ n T hT => ?_⟩
  · let ρ : Λ →ₐ[O] Matrix Unit Unit (PadicAlgCl l) := (Algebra.ofId _ _).comp ε
    obtain ⟨α, hα⟩ := operatorDatum ρ η q h1 _ (h2 _ ρ).1 (h2 _ ρ).2
    refine IsUnit.of_mul_eq_one ((Matrix.of fun b c => ∑ j, q b j • η c (ψ (y j))).map ε) ?_
    ext b c
    let z := α.symm (Pi.single (c, ()) 1)
    let z' := op (κ := fun g => ρ (κ g)) ψ hc' hI' 1 (fun g => by simp [ρ, he]) z
    have := hα φ 1 z' z fun g => by simp [z', op, hψ]
    rw [hα ψ 1 z z' fun g => rfl, α.apply_symm_apply, mulVec_mulVec, mulVec_single_one] at this
    have := congrFun this (b, ())
    apply hi
    simp only [Matrix.one_mul] at this
    simp only [col_apply, mul_apply, Fintype.sum_prod_type, of_apply, Fintype.sum_unique] at this
    simp only [mul_apply, map_sum (algebraMap O (PadicAlgCl l)), map_mul, map_apply, of_apply]
    refine Eq.trans this.symm ?_
    simp [Pi.single_apply, one_apply, apply_ite]
  obtain ⟨α, hα⟩ := operatorDatum ρ η q h1 _ (h2 _ ρ).1 (h2 _ ρ).2
  let S := op (κ := fun g => ρ (κ g)) φ hc hI Φ hΦ
  have e : ∀ (n : ℕ) z, (∀ g, ((S ^ n) z).1 g = Φ ^ n *ᵥ z.1 (φ^[n] g)) ∧ α ((S ^ n) z) =
      (Matrix.of fun a b : Fin m × d => (Φ * ρ (∑ j, q a.1 j • η b.1 (φ (y j)))) a.2 b.2) ^ n *ᵥ α z := fun n z => by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', pow_succ', pow_succ', Module.End.mul_apply]
      refine ⟨fun g => ?_, ?_⟩
      · rw [← mulVec_mulVec, Function.iterate_succ_apply, ← ih.1]; rfl
      · rw [← mulVec_mulVec, ← ih.2]; exact hα φ Φ _ _ fun g => rfl
  rw [← LinearMap.trace_conj' T α, ← trace_toLin'_eq]
  congr 1
  refine LinearMap.ext fun w => ?_
  have : T = S ^ n := LinearMap.ext fun z => Subtype.ext (funext fun g => by rw [hT, (e n z).1])
  rw [this, LinearEquiv.conj_apply_apply, (e n _).2, toLin'_apply, α.apply_symm_apply]; rfl
end PadicSections.G.FunctionFieldLanglands.ProductFormulaTraceTheory.CocycleTrace
