import Gln.ArtinConjecture.GaloisFields.Families.SplitWeightSpace.Statement
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
namespace ArtinGaloisProofs.WeightGaloisAction

def mkC {G H : Type} [Mul G] [Mul H] [TopologicalSpace G] [TopologicalSpace H] (e : G ≃* H)
    (h1 : Continuous e) (h2 : Continuous e.symm) : G ≃ₜ* H :=
  { e with continuous_toFun := h1, continuous_invFun := h2 }

theorem mkC_symm_apply {G H : Type} [Mul G] [Mul H] [TopologicalSpace G] [TopologicalSpace H] (e : G ≃* H)
    (h1 : Continuous e) (h2 : Continuous e.symm) (x : H) : (mkC e h1 h2).symm x = e.symm x := rfl

variable {p : ℕ} [Fact p.Prime]

theorem append_add {m0 r : ℕ} (u u' : Fin m0 → ℤ_[p]) (v v' : Fin r → ℤ_[p]) :
    Fin.append (u + u') (v + v') = Fin.append u v + Fin.append u' v' := by
  funext k
  refine Fin.addCases (fun i => ?_) (fun j => ?_) k <;> simp

def appendMulEquiv {W : Type} [CommGroup W] [TopologicalSpace W] {m0 r : ℕ} (ψ : W ≃ₜ* Multiplicative (Fin m0 → ℤ_[p])) :
    W × Multiplicative (Fin r → ℤ_[p]) ≃* Multiplicative (Fin (m0 + r) → ℤ_[p]) where
  toFun y := Multiplicative.ofAdd (Fin.append (Multiplicative.toAdd (ψ y.1)) (Multiplicative.toAdd y.2))
  invFun z := (ψ.symm (Multiplicative.ofAdd fun i => Multiplicative.toAdd z (Fin.castAdd r i)),
    Multiplicative.ofAdd fun j => Multiplicative.toAdd z (Fin.natAdd m0 j))
  left_inv y := by
    obtain ⟨w, d⟩ := y
    simp
  right_inv z := by
    simp only [ContinuousMulEquiv.apply_symm_apply, toAdd_ofAdd]
    exact congrArg Multiplicative.ofAdd (Fin.append_castAdd_natAdd (f := Multiplicative.toAdd z))
  map_mul' y y' := by
    simp only [Prod.fst_mul, Prod.snd_mul, map_mul, toAdd_mul]
    rw [append_add]; rfl

def appendContinuousMulEquiv {W : Type} [CommGroup W] [TopologicalSpace W] {m0 r : ℕ} (ψ : W ≃ₜ* Multiplicative (Fin m0 → ℤ_[p])) :
    W × Multiplicative (Fin r → ℤ_[p]) ≃ₜ* Multiplicative (Fin (m0 + r) → ℤ_[p]) :=
  mkC (appendMulEquiv ψ) (by
      show Continuous fun y : W × Multiplicative (Fin r → ℤ_[p]) =>
        (Fin.append (Multiplicative.toAdd (ψ y.1)) (Multiplicative.toAdd y.2) : Fin (m0 + r) → ℤ_[p])
      refine continuous_pi fun k => Fin.addCases (fun i => ?_) (fun j => ?_) k
      · simp only [Fin.append_left]
        exact (continuous_apply i).comp ((map_continuous ψ).comp continuous_fst)
      · simp only [Fin.append_right]
        exact (continuous_apply j).comp continuous_snd)
    (by
      show Continuous fun z : Multiplicative (Fin (m0 + r) → ℤ_[p]) =>
        (ψ.symm (Multiplicative.ofAdd fun i => Multiplicative.toAdd z (Fin.castAdd r i)),
          (Multiplicative.ofAdd fun j => Multiplicative.toAdd z (Fin.natAdd m0 j) : Multiplicative (Fin r → ℤ_[p])))
      refine Continuous.prodMk ((map_continuous ψ.symm).comp ?_) ?_
      · exact continuous_pi fun i => continuous_apply (Fin.castAdd r i)
      · exact continuous_pi fun j => continuous_apply (Fin.natAdd m0 j))

def curryPadicMulEquiv {H X : Type} [CommGroup H] [TopologicalSpace H] {m : ℕ} (Φ0 : H ≃ₜ* Multiplicative (Fin m → ℤ_[p])) :
    (X → H) ≃* Multiplicative (Fin m × X → ℤ_[p]) where
  toFun h := Multiplicative.ofAdd fun q => Multiplicative.toAdd (Φ0 (h q.2)) q.1
  invFun z g := Φ0.symm (Multiplicative.ofAdd fun i => Multiplicative.toAdd z (i, g))
  left_inv h := by
    funext g
    simp
  right_inv z := by
    simp
  map_mul' h h' := by
    simp only [Pi.mul_apply, map_mul, toAdd_mul]
    rfl

def curryPadicContinuousMulEquiv {H X : Type} [CommGroup H] [TopologicalSpace H] {m : ℕ} (Φ0 : H ≃ₜ* Multiplicative (Fin m → ℤ_[p])) :
    (X → H) ≃ₜ* Multiplicative (Fin m × X → ℤ_[p]) :=
  mkC (curryPadicMulEquiv Φ0) (by
      show Continuous fun h : X → H => (fun q => Multiplicative.toAdd (Φ0 (h q.2)) q.1 : Fin m × X → ℤ_[p])
      exact continuous_pi fun q => (continuous_apply q.1).comp ((map_continuous Φ0).comp (continuous_apply q.2)))
    (by
      show Continuous fun z : Multiplicative (Fin m × X → ℤ_[p]) =>
        fun g => Φ0.symm (Multiplicative.ofAdd fun i => Multiplicative.toAdd z (i, g))
      exact continuous_pi fun g => (map_continuous Φ0.symm).comp (continuous_pi fun i => continuous_apply (i, g)))

theorem curryPadicContinuousMulEquiv_symm_single {H X : Type} [CommGroup H] [TopologicalSpace H] [DecidableEq X] {m : ℕ}
    (Φ0 : H ≃ₜ* Multiplicative (Fin m → ℤ_[p])) (i : Fin m) (g : X) :
    (curryPadicContinuousMulEquiv Φ0).symm (Multiplicative.ofAdd (Pi.single (i, g) 1)) = Pi.mulSingle g (Φ0.symm (Multiplicative.ofAdd (Pi.single i 1))) := by
  funext g'
  rw [curryPadicContinuousMulEquiv, mkC_symm_apply]
  show Φ0.symm (Multiplicative.ofAdd fun i' => (Pi.single (i, g) (1 : ℤ_[p]) : Fin m × X → ℤ_[p]) (i', g')) = _
  by_cases h : g' = g
  · subst h
    rw [Pi.mulSingle_eq_same]
    congr 2
    funext i'
    by_cases hi : i' = i
    · subst hi; simp
    · rw [Pi.single_eq_of_ne (by simp [hi]), Pi.single_eq_of_ne hi]
  · rw [Pi.mulSingle_eq_of_ne h]
    have : (fun i' => (Pi.single (i, g) (1 : ℤ_[p]) : Fin m × X → ℤ_[p]) (i', g')) = 0 := by
      funext i'
      rw [Pi.single_eq_of_ne (by simp [h])]; rfl
    rw [this]
    exact map_one Φ0.symm

def prM {W W' Δ Δ' X : Type} [CommGroup W] [CommGroup W'] [CommGroup Δ] [CommGroup Δ'] [TopologicalSpace W]
    [TopologicalSpace W'] [TopologicalSpace Δ] [TopologicalSpace Δ'] (TW : W' ≃ₜ* (X → W)) (TD : Δ' ≃ₜ* (X → Δ)) :
    W' × Δ' ≃* (X → W × Δ) where
  toFun y g := (TW y.1 g, TD y.2 g)
  invFun h := (TW.symm fun g => (h g).1, TD.symm fun g => (h g).2)
  left_inv y := by
    obtain ⟨a, b⟩ := y
    simp
  right_inv h := by
    funext g
    simp
  map_mul' y y' := by
    funext g
    simp

def prE {W W' Δ Δ' X : Type} [CommGroup W] [CommGroup W'] [CommGroup Δ] [CommGroup Δ'] [TopologicalSpace W]
    [TopologicalSpace W'] [TopologicalSpace Δ] [TopologicalSpace Δ'] (TW : W' ≃ₜ* (X → W)) (TD : Δ' ≃ₜ* (X → Δ)) :
    W' × Δ' ≃ₜ* (X → W × Δ) :=
  mkC (prM TW TD)
    (continuous_pi fun g => Continuous.prodMk ((continuous_apply g).comp ((map_continuous TW).comp continuous_fst))
      ((continuous_apply g).comp ((map_continuous TD).comp continuous_snd)))
    (Continuous.prodMk ((map_continuous TW.symm).comp (continuous_pi fun g => continuous_fst.comp (continuous_apply g)))
      ((map_continuous TD.symm).comp (continuous_pi fun g => continuous_snd.comp (continuous_apply g))))

theorem prE_apply {W W' Δ Δ' X : Type} [CommGroup W] [CommGroup W'] [CommGroup Δ] [CommGroup Δ'] [TopologicalSpace W]
    [TopologicalSpace W'] [TopologicalSpace Δ] [TopologicalSpace Δ'] (TW : W' ≃ₜ* (X → W)) (TD : Δ' ≃ₜ* (X → Δ))
    (y : W' × Δ') (g : X) : prE TW TD y g = (TW y.1 g, TD y.2 g) := rfl

theorem prod_pair {X W Δ : Type} [Fintype X] [CommGroup W] [CommGroup Δ] (a : W) (b : Δ) (t : X → W × Δ)
    (ta : X → W) (tb : X → Δ) (ht : ∀ g, t g = (ta g, tb g)) (h1 : a = ∏ g, ta g) (h2 : b = ∏ g, tb g) :
    (a, b) = ∏ g, t g := by
  refine Prod.ext ?_ ?_
  · rw [Prod.fst_prod, h1]
    exact Finset.prod_congr rfl fun g _ => by rw [ht]
  · rw [Prod.snd_prod, h2]
    exact Finset.prod_congr rfl fun g _ => by rw [ht]

theorem hom_pair {W' Δ' W Δ : Type} [CommGroup W'] [CommGroup Δ'] [CommGroup W] [CommGroup Δ] (φ : W' × Δ' →* W × Δ)
    (y : W' × Δ') (ha : (φ (y.1, 1)).2 = 1) (hb : (φ (1, y.2)).1 = 1) : φ y = ((φ (y.1, 1)).1, (φ (1, y.2)).2) := by
  have e : y = (y.1, 1) * (1, y.2) := by simp
  rw [e, map_mul]
  exact Prod.ext (by simp [hb]) (by simp [ha])

theorem shift_basis {M H : Type} {f : ℕ} [CommGroup M] [TopologicalSpace M] [CommGroup H] [TopologicalSpace H]
    (σ : M →* M) (T : M ≃ₜ* (ZMod f → H)) (hσ : ∀ y, T (σ y) = fun g => T y (g - 1)) (b : H) (g : ZMod f) :
    σ (T.symm (Pi.mulSingle g b)) = T.symm (Pi.mulSingle (g + 1) b) := by
  classical
  apply T.injective
  rw [hσ, ContinuousMulEquiv.apply_symm_apply, ContinuousMulEquiv.apply_symm_apply]
  funext h
  by_cases hh : h = g + 1
  · subst hh
    rw [Pi.mulSingle_eq_same, add_sub_cancel_right, Pi.mulSingle_eq_same]
  · rw [Pi.mulSingle_eq_of_ne hh, Pi.mulSingle_eq_of_ne]
    intro h2
    exact hh (by rw [← h2, sub_add_cancel])

theorem sum_basis {M H : Type} {f : ℕ} [NeZero f] [CommGroup M] [TopologicalSpace M] [CommGroup H] [TopologicalSpace H]
    (ν : M →* H) (T : M ≃ₜ* (ZMod f → H)) (hν : ∀ y, ν y = ∏ g, T y g) (b : H) (g : ZMod f) :
    ν (T.symm (Pi.mulSingle g b)) = b := by
  classical
  rw [hν, ContinuousMulEquiv.apply_symm_apply]
  rw [Finset.prod_pi_mulSingle' g b Finset.univ, if_pos (Finset.mem_univ g)]
end ArtinGaloisProofs.WeightGaloisAction
