import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Characters.Boundary
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Characters.CharacterComparison
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Families.Galois.RankOneDefs
noncomputable section
namespace ArtinSoluble.L.CharacterCase
open Filter
variable {p : ℕ} [Fact p.Prime] {G Λ F : Type} [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G] [CommRing Λ] [CA.IsCNL Λ] [PComplete p Λ]

variable (Λ) in
def bal (E : Edge p G) : Submonoid (Bool → E.𝔸 Λ) where
  carrier := {b | (∀ t, (b t).IsOver) ∧ ∃ e : Iwasawa Λ G, IsUnit e ∧ b true * b false = algebraMap _ _ e}
  one_mem' := ⟨fun _ => (Bdry.dagger _ _).one_mem, 1, isUnit_one, by simp⟩
  mul_mem' := fun ⟨a, e, u, h⟩ ⟨b, f, v, k⟩ => ⟨fun t => (a t).mul (b t), _, u.mul v, by rw [map_mul, ← h, ← k]; exact mul_mul_mul_comm ..⟩

variable {E : Edge p G}

theorem agree_of_mem_bal {b} (hb : b ∈ bal Λ E.units) {Θ Ξ : Bool → E.𝔸 Λ}
    (h : ∀ t, ∃ e : (Iwasawa Λ G)ˣ, E.ofD Λ (b t) * Θ t = algebraMap _ _ e.1 * Ξ t) : Fam.Agree₁ E Θ Ξ := by
  obtain ⟨ov, _, ⟨u, rfl⟩, k⟩ := hb
  choose e he using h
  obtain ⟨v, hv⟩ : ∃ v : (Iwasawa Λ G)ˣ, E.ofD Λ (algebraMap _ _ u⁻¹.1) = algebraMap _ _ v.1 :=
    ⟨((u⁻¹.isUnit.map _).map (Iwasawa.push Λ E.incl)).unit, Edge.map_algebraMap ..⟩
  have one : b false * (b true * algebraMap _ _ u⁻¹.1) = 1 := by rw [← mul_assoc, mul_comm (b false), k, ← map_mul, u.mul_inv, map_one]
  have two := congrArg (E.ofD Λ) one
  rw [map_mul, map_mul, hv, map_one] at two
  refine ⟨fun t => cond t (b false) (b true * algebraMap _ _ u⁻¹.1), fun t => cond t (v * e t) (e t), one,
    Bool.forall_bool.2 ⟨⟨(ov _).mul (Bdry.isOver_algebraMap _), ?_⟩, ov _, ?_⟩⟩ <;> simp only [cond_true, cond_false, Units.val_mul, map_mul, hv, mul_assoc, ← he]
  · linear_combination -Θ false * two
  · linear_combination -Θ true * two

variable {K : PField p} [FiniteDimensional ℚ_[p] K] {a : ℕ} {s : Bool → Fin a → PadicAbsoluteGaloisGroup₂ p} [NormedField F] [NormedAlgebra ℂ_[p] F] [CompleteSpace F]
  [IsUltrametricDist F] {ι : Λ →+* F} {Fr : Blk.Frame K} {D : Blk.Bd Fr} {π : K.fixingSubgroup →ₜ* G} {j : Blk.Unr p →+* Λ} {𝔈 : Loc.Curve p}
  {M : Loc.Model 𝔈 K} (hp : 7 ≤ p) (mu : ∃ ζ : K, IsPrimitiveRoot ζ p) (V : Vec.Vectors M .one) (S : Vec.Site K E) (hι : IsPoint ι)
  (w : C.Rec.CompletedUnramifiedIntegers p K →+* Λ) [IsLocalHom w] (hw : ι.comp w = (algebraMap ℂ_[p] F).comp (Subring.subtype _))
include hp mu hι hw

variable (D) in
theorem exists_mem_bal_ratio [HasQuad K] {κ} (hκ : Scales Fr 𝔈.toRoots κ) : ∃ b ∈ bal Λ E.units, ∀ t, ∀ᶠ y in S.far 𝔈 ℂ_[p], M.PosOn t .one y.1.χ →
    ∃ x, Ratio D t y.1.χ x ∧ algebraMap _ F (CharacterBoundary.U V t y.1) = E.val ι (E.ofD Λ (b t)) y.2 * algebraMap _ F (CharacterBoundary.fac κ t (Loc.integerWeights y.1.χ) * x) := by
  obtain ⟨G₀, _, _, _, E₀, S₀, h₀⟩ := Vec.exists_isUniv K
  obtain ⟨b, ov, ⟨u, hu, pr⟩, val⟩ := exists_pair hp mu D hκ V S₀
  obtain ⟨φ, k, e⟩ := h₀.exists_hom S
  have k' : E₀.IsHom E.units ⟨φ.toMonoidHom.codRestrict E.D fun g => k.mem g (h₀.D_eq ▸ trivial), φ.continuous.subtype_mk _⟩ := ⟨fun _ _ => trivial, k.ker⟩
  have has t := Has.map hι k' w (has_val _ (ov t))
  refine ⟨fun t => Edge.map k' w (b t), ⟨fun t => (has t).1, ?_⟩, fun t => ?_⟩
  · dsimp only
    rw [← map_mul, pr, Edge.map_algebraMap]; exact ⟨_, (hu.map _).map _, rfl⟩
  filter_upwards [CharacterBoundary.far_pull k e (val t), (Has.map hι E.isHom_incl (.id Λ) (has t)).2 |> S.of_near] with y h v pos
  obtain ⟨x, r, h⟩ := h y.1.χ (fun _ _ => rfl) pos
  refine ⟨x, r, ?_⟩
  rw [v]
  rw [hw, CharacterBoundary.val_comp F (CharacterBoundary.pt K), ← map_mul, ← mul_assoc]; exact congrArg _ h

set_option maxHeartbeats 600000 in
theorem Halves.exists_dagger (H : Halves D E π j) (hj : ∀ a, ι (j a) = algebraMap ℂ_[p] F (a : PadicAlgCl p)) (hs : IsList K s) (hS : S.π = onUnits π) (ε : ℤˣ)
    (hℓ : ∀ u : Kˣ, ‖(u : K)‖ = 1 → (E.ℓ (S.π u)).toAdd = (ε : ℤ) * Vec.logNorm (u : K)) (z : Roots p ℂ_[p]) :
    ∃ b ∈ bal Λ E.units, ∀ t, ∃ d, C.Gal.IsLocDet (Iwasawa Λ G) (locUniv Λ π) d ∧ ∃ e : (Iwasawa Λ G)ˣ, E.Far fun n δ => ∀ χ : Chars G ℂ_[p], E.θ z n * δ = χ →
      (∀ σ : Emb p K, wt (onUnits (χ.comp π)) σ = if side σ = t then 1 else 0) → ∀ f : PadicAbsoluteGaloisGroup₂ p → PadicAlgCl p, (∀ g, (χ (π g) : ℂ_[p]) = f g) →
      ∀ h : Fin a → PadicAbsoluteGaloisGroup₂ p → ℂ_[p], (∀ i, C.Rec.IsExp K 𝔈.toRoots f (s t i) 1 (h i)) → ∃ x : Fin a → F,
        (C.Gal.IsDagger (fun g => algebraMap ℂ_[p] F (χ (π g))) (hι.evHom χ ∘ d) (fun i g => algebraMap _ F (h i g.1))
          fun i => x i • chainAt ι (H.c (resEmb K (s (!t) i))) χ) ∧ CharacterBoundary.U V t ⟨n, 1, onUnits (χ.comp π)⟩ ≠ 0 ∧
        E.val ι (E.ofD Λ (b t)) χ * ∏ i, x i = algebraMap _ F (CharacterBoundary.U V t ⟨n, 1, onUnits (χ.comp π)⟩) * hι.evHom χ e := by
  have := hs.quad
  have odd : p ≠ 2 := by omega
  have loc := hS ▸ CharacterBoundary.isLocal S ε hℓ
  obtain ⟨κ, hκ⟩ := exists_scales odd Fr 𝔈.toRoots
  obtain ⟨b, hb, val⟩ := exists_mem_bal_ratio D hp mu V S hι w hw hκ
  obtain ⟨g, ne⟩ := CharacterBoundary.exists_tau F loc
  obtain ⟨η, hη⟩ := Vec.exists_unit_roots 𝔈 z
  refine ⟨b, hb, fun t => ?_⟩
  obtain ⟨d, hd, u, vol⟩ := H.exists_det hι hs t
  obtain ⟨γ, sp⟩ := H.exists_spans hι hj loc odd hκ hs t
  refine ⟨d, hd, u⁻¹ * γ, ((S.far_of (Units.map (Int.castRingHom _).toMonoidHom ε) (by simpa using hℓ)
    ((val t).and (S.of_far (V.isScalars.ne_zero t 1 .one)))).and (E.far_of_near z (sp.and (ne.and ((vol g).and (H.val_hAt hι)))))).mono ?_⟩
  rintro n δ - ⟨val, rest⟩ χ e wt f hf h exp
  replace val := val z η hη (onUnits (χ.comp π))
  rw [e] at val rest
  obtain ⟨sp, ne, vol, du⟩ := rest
  obtain ⟨alg, wts⟩ := Loc.isAlg_of_wt (χ := onUnits (χ.comp π)) (k := fun σ => if side σ = t then 1 else 0) fun σ => by rw [wt]; simp
  have pos : M.PosOn t .one _ := CharacterBoundary.posOn_iff.2 ⟨alg, fun σ h => by simp [wts, h]⟩
  obtain ⟨val, u0⟩ := val alg fun u _ => by rw [hS]; rfl
  obtain ⟨x, r, val⟩ := val pos
  have fac : CharacterBoundary.fac κ t (Loc.integerWeights (onUnits (χ.comp π))) = ∏ i, (κ (resEmb K (s t i)) : ℂ_[p]) ^ (1 : ℤ) := by
    rw [CharacterBoundary.fac, ← (hs.equiv t).prod_comp, wts]
    simp only [show ∀ i, (hs.equiv t i).1 = resEmb K (s t i) from fun _ => rfl, hs.side, if_true, sub_self, Int.toNat_zero, Nat.factorial_zero, Nat.cast_one, one_mul]
  replace sp := sp f hf (fun _ => 1) h exp x r
  rw [← fac] at sp
  dsimp only at val
  generalize algebraMap _ F (CharacterBoundary.fac κ t (Loc.integerWeights (onUnits (χ.comp π))) * x) = y at sp val
  refine ⟨Pi.mulSingle (hs.bij.2 K.val).choose.2 (hι.evHom χ (u⁻¹ * γ).1 * y), sp.isDagger hs hd du ne (u.isUnit.map _).ne_zero vol ?_,
    mul_ne_zero (u0 pos) (pow_ne_zero _ (Units.ne_zero _)), ?_⟩ <;> rw [Fintype.prod_pi_mulSingle']
  · rw [← mul_assoc, ← map_mul, ← Units.val_mul, mul_inv_cancel_left]
  · rw [mul_left_comm, ← val]; exact mul_comm ..

end ArtinSoluble.L.CharacterCase
