import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Crystalline.JetDefs
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Crystalline.WideLevels.Construction
noncomputable section
namespace ArtinSoluble.L.Crys
open Lines
variable {p : ℕ} [Fact p.Prime] {C A : Type} [NormedField C] [NormedAlgebra ℚ_[p] C] [NormedAlgebra (PadicAlgCl p) C]
  [IsUltrametricDist C] [CompleteSpace C] [IsAlgClosed C] [NormedCommRing A] [NormedAlgebra C A] [IsJet C A]
  [NormedAlgebra (PadicAlgCl p) A] [IsScalarTower (PadicAlgCl p) C A] [NormOneClass A] [IsUltrametricDist A] [CompleteSpace A]
  {R : Root p C A} {D D' : Setting p}

theorem Root.exists_line (R : Root p C A) : ∃ ℓ : Matrix (ZMod p) (ZMod p) R.Λ → ZMod p → R.Λ, ∀ (a : R.D.GK) (B : Type) [CommRing B]
    (f : R.Λ →+* B), IsUnit (p : B) → IsLineMat 1 (R.ρ.map f (a * R.γ * a⁻¹)) (f ∘ ℓ (R.ρ (a * R.γ * a⁻¹))) 0 0 := by
  choose! ℓ k using fun M => WideLevels.line (M := M) R
  exact ⟨ℓ, fun a => k _ (by rw [map_mul, Matrix.charpoly_mul_comm, ← map_mul, inv_mul_cancel_left])⟩

namespace Root.Level
variable (L : R.Level D)

def ψ (L : R.Level D) (b : D.B.PrimesAboveP D.K × ZMod p) : b.1.K.fixingSubgroup →ₜ* Aˣ :=
  ⟨.mk' (fun s => R.ψ (D.B.place b.1.emb) b.2 (D.B.dec b.1.emb s)) fun x y => (congrArg _ (map_mul (D.B.dec b.1.emb) x.1 y.1)).trans
    (R.ψ_mul _ (D.B.place_mem _) _ _ (WideLevels.dec_mem x L.toAbove) _ (WideLevels.dec_mem y L.toAbove)),
    (R.ψ_cont _ (D.B.place_mem _) _).comp_continuous ((D.B.dec _).continuous.comp continuous_subtype_val) fun x => WideLevels.dec_mem x L.toAbove⟩

theorem exists_eps : ∃ χ : Chars L.G C, ∀ g, (χ (L.tor g) : C) = algebraMap ℚ_[p] C (eps p g : ℤ_[p]) :=
  (BaseAux.descend _ L.onto (WideLevels.cyc C D) fun x e => (congrArg (Units.map _) (L.tor_eps x e)).trans (map_one _)).imp fun _ e g => congrArg Units.val (e g)

@[reducible] def site : Site p C A (ZMod p) :=
  { L with
    ι := D.B.PrimesAboveP D.K
    v := D.B.pr D.K R.g
    K u := u.K
    a u := Module.finrank ℚ_[p] u.K / 2
    π u := L.tor.comp (D.B.loc D.K u.emb)
    sign u := D.B.sign u.emb
    eps := Classical.epsilon fun χ : Chars L.G C => ∀ g, (χ (L.tor g) : C) = algebraMap ℚ_[p] C (eps p g : ℤ_[p])
    ψ := L.ψ
    wt b := R.seed.w (D.B.place b.1.emb) b.2
    top := D.basic.top
    up := {j | ∃ t, R.seed.w (R.D.B.place R.g) j t ≠ R.D.basic.top}
    odd := by have := D.B.seven_le; omega
    degree := fun u => by obtain ⟨a, -, e, -⟩ := WideLevels.halves u.K; omega
    two_le := fun u => by
      have : 2 * p ≤ Module.finrank ℚ_[p] u.K := (D.le_locDeg _ (D.B.place_mem u.emb)).trans D.B.finrank_fld.ge
      have := D.seven_le; omega
    D_eq := L.units.trans (WideLevels.unitsIn_eq _)
    ℓ_eq := fun u g d => (congrArg Multiplicative.toAdd (L.ell _)).trans ((D.B.ell_inertia (D.B.dec_mem_I.2 d)).trans (by rw [D.B.eps_dec]))
    eps_eq := fun u g => (Classical.epsilon_spec L.exists_eps (D.B.loc D.K u.emb g)).trans (by
      have := LocalCharacterWeights.tower (p := p) (A := C); rw [D.B.coe_loc, D.B.eps_dec, ← IsScalarTower.algebraMap_apply])
    wt_le := fun b s => L.basic_eq ▸ WideLevels.w_le _ (D.B.place_mem _) _ _
    crys := fun b x n => (R.ψ_inertia _ (D.B.place_mem _) _ _ ⟨D.B.dec_mem_I.2 (hasDeg_artinMap (by rw [n]; simp)), (WideLevels.dec_mem (art _ x) L.toAbove).2⟩).trans (by
      rw [WideLevels.crys R.seed L.B_eq L.le b.1.emb_mem _ x n, ← IsScalarTower.algebraMap_apply])
    toral := fun b => have := WideLevels.compact b.1.K
      (WideLevels.extend (fun u : D.B.PrimesAboveP D.K => L.tor.comp (D.B.loc D.K u.emb)) L.wide b.1 _ (WideLevels.null_vert L.toAbove b.1 b.2)).imp fun _ k g =>
        (WideLevels.red_ψ L.toAbove _ g).trans (congrArg Units.val (k.1 g).symm)
    algebraic := fun b => (R.ψ_algebraic _ (D.B.place_mem b.1.emb) b.2).imp fun _ k => ⟨k.1, Set.range_subset_iff.2 fun g => k.2 ⟨_, WideLevels.dec_mem g L.toAbove, rfl⟩⟩
    opposite := fun i a j b n => by dsimp only; rw [L.emb, L.B_eq]; exact WideLevels.w_opp _ R.g_bar a b n
    big := fun i a j b => by dsimp only; rw [L.emb, L.B_eq]; exact WideLevels.w_big _ (R.D.B.place_mem _) a b
    big_unique := WideLevels.w_unique _ (R.D.B.place_mem _)
    generic := fun u i j n x e N k N0 q => WideLevels.generic R.seed L.B_eq L.le u.emb_mem n x e k N0 ((algebraMap _ C).injective (by
      have : ∀ j, IsJet.r (C := C) (onUnits (L.ψ (u, j)) x).1 = _ := fun j => WideLevels.red_ψ L.toAbove j (art _ x)
      rw [div_eq_mul_inv, Units.val_mul, map_mul, map_units_inv, this, this] at q
      simpa [WideLevels.coe_vert, div_eq_mul_inv] using q)) }

@[reducible] def geo : Geo L.site :=
  { L, R with
    K := D.K
    T₀ := D.pR
    place u := D.B.place u.emb
    dec u := D.B.loc D.K u.emb
    tor_dec _ _ := rfl
    ρ := R.ρ.res L.le
    pivots := {g | L.tor g = 1 ∧ ∃ a ∈ R.D.K, (a * R.γ * a⁻¹)⁻¹ * g.1 ∈ ramKer D.K D.pR}
    ℓ := R.exists_line.choose
    complex := D.K_complex
    level₀ := D.isGoodModulus_basePlaces.toIsLevel
    sub := Set.union_subset L.level.2 L.modulus.R_subset
    eps_eq := Classical.epsilon_spec L.exists_eps
    reps := D.B.isReps _
    degree := fun u => D.B.finrank_fld.symm.trans (L.site.degree u)
    dec_injective := fun u _ _ e => Subtype.ext (D.B.dec_injective u.emb (congrArg Subtype.val e))
    dec_range := fun _ => WideLevels.loc_range
    rep := WideLevels.isRep L.toAbove
    cont := continuous_matrix fun i j => WideLevels.continuous_of_isCont R.point ((R.rep.res L.le).cont i j)
    spans := WideLevels.spans L.toAbove
    ρ_dec := fun u g i j => (congrFun₂ (WideLevels.red_loc L.toAbove u.emb g) i j).trans (if_congr .rfl (WideLevels.red_ψ L.toAbove i g).symm rfl)
    τ_mem := L.τ_mem.imp fun _ k => ⟨k.1.2, k.2⟩
    nonempty := ⟨_, L.through 1 (one_mem _), 1, one_mem _, by rw [inK_of_mem (L.good 1 (one_mem _)).fst]; simp⟩
    pivot_mul := fun γ ⟨t, a, m, r⟩ h k e => ⟨by rw [map_mul, t, one_mul]; exact e, a, m, by rw [Subgroup.coe_mul, ← mul_assoc]; exact mul_mem r k⟩
    pivot_triv := fun γ ⟨t, a, m, r⟩ => ⟨t, by
      have : eps p _ = 1 := (ramKer_le_iff (L := (eps p).toMonoidHom.ker) D.isGoodModulus_basePlaces.stable (isClosed_eq (eps p).continuous continuous_const)).2
        (fun w n x m => Place.eps_eq_one_of_mem_I (n ∘ .inl) m.1) r
      simpa [R.eps_γ] using this⟩
    line := fun γ ⟨t, a, m, r⟩ B _ f u => by
      let x : D.GK := ⟨_, (L.good a m).fst⟩
      have : R.ρ.res L.le γ = R.ρ (⟨a, m⟩ * R.γ * ⟨a, m⟩⁻¹) := by
        rw [← mul_inv_cancel_left x γ, map_mul, (WideLevels.isRep L.toAbove).ramKer D.isGoodModulus_basePlaces.stable (g := x⁻¹ * γ) r, mul_one]; rfl
      change IsLineMat 1 ((R.ρ.res L.le γ).map f) _ _ _
      rw [this]; exact R.exists_line.choose_spec _ B f u }

def HasSpecial : Prop := ∀ i ∈ L.site.up, ∃ χ, L.site.Special i χ

end Level

variable (R) in
structure Fields where
  I : Type
  low : I
  D : I → Setting p
  K_low : (D low).K = R.D.K
  above : ∀ i, R.Above (D i)
  kurihara₂ : ∀ i (L : R.Level (D i)), Σ F : L.site.Frames, L.geo.Kur F.blocks
  step : ∀ i (K : PField p), K = R.D.B.fld (D i).K R.g → ∀ μ : K.fixingSubgroup →ₜ* Cˣ, (∀ s, μ s ^ p = 1) → (∃ s, μ s ≠ 1) →
    ∃ j, R.IsStep (D i) (D j) ∧ (∀ s : K.fixingSubgroup, R.D.B.dec R.g s ∈ (D j).K → μ s = 1) ∧
      ∀ (L : R.Level (D i)) (L' : R.Level (D j)) (E : L.geo.Step L'.geo), E.Artin (kurihara₂ i L).2 (kurihara₂ j L').2

end Root

variable (p) in
def Statement : Prop :=
  ∀ {C A A₀ : Type} [NormedField C] [NormedAlgebra ℚ_[p] C] [NormedAlgebra (PadicAlgCl p) C] [IsUltrametricDist C] [CompleteSpace C]
    [IsAlgClosed C] [NormedCommRing A] [NormedAlgebra C A] [IsJet C A] [NormedAlgebra (PadicAlgCl p) A] [IsScalarTower (PadicAlgCl p) C A]
    [NormOneClass A] [IsUltrametricDist A] [CompleteSpace A] [CommRing A₀] [Algebra (PadicAlgCl p) A₀] [Module.Finite (PadicAlgCl p) A₀]
    (R : Root p C A) (_ : R.Fields) (f : A₀ →ₐ[PadicAlgCl p] A) (ρ₀ : PadicAbsoluteGaloisGroup₂ p → Matrix (ZMod p) (ZMod p) A₀) (K : PField p),
    K = R.D.B.fld R.D.K R.g → IsBaseChange C f.toLinearMap → (∀ s : K.fixingSubgroup, R.loc s = (ρ₀ s).map f) →
    Algebraic p C {a | ∃ (s : K.fixingSubgroup) (i j : _), R.loc s i j = a} →
    (∀ j (s : K.fixingSubgroup), (R.ψ (R.D.B.place R.g) j (R.D.B.dec R.g s) : A) ∈ f.range) →
    (∀ s : K.fixingSubgroup, HasDeg s.1 0 → ∃ c, (R.loc s).det = algebraMap C A c) → P.IsCrys K.fixingSubgroup (P.ofMatrix ρ₀)

end ArtinSoluble.L.Crys
