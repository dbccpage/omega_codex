import Gln.ArtinConjecture.AllFields.EveryField.Operators.EulerCycles.Interpolation.BoundaryRingPoints
noncomputable section
open scoped Classical PowerSeries
open Filter Topology IsLocalRing
namespace ArtinAllFields.EF.Op.EulerCycleRatio.KernelInterpolation
open ArtinSoluble ArtinSoluble.L
open MC (𝕆 onePow)
open scoped MC
variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [CA.IsCNL O] {L : PField p} [FiniteDimensional ℚ_[p] L] {e : ℕ}

variable (O) in
def toO : BB O →+* 𝕆 O := .id _

theorem red_zero {x : BB O} : red O e (toO O x) = 0 ↔ x ∈ Bdry.ideal (PowerSeriesMaxIdealExtension O) .X ^ e := by
  rw [Bdry.ideal, Ideal.map_map, ← Ideal.map_pow]
  exact Ideal.Quotient.eq_zero_iff_mem

theorem red_eq {x y : BB O} : red O e (toO O x) = red O e (toO O y) ↔ x - y ∈ Bdry.ideal (PowerSeriesMaxIdealExtension O) .X ^ e := by rw [← red_zero, map_sub, map_sub, sub_eq_zero]

theorem red_ext {x y : 𝕆 O} (h : ∀ e, red O e x = red O e y) : x = y := LocalMeasure.eq_of_sub (Bdry.ideal (PowerSeriesMaxIdealExtension O) .X) fun e => red_eq.1 (h e)

theorem red_alg {a b : O} (h : a - b ∈ maximalIdeal O ^ e) : red O e (algebraMap O _ a) = red O e (algebraMap O _ b) :=
  Ideal.Quotient.eq.2 (by rw [← map_sub]; exact Ideal.mem_map_of_mem _ h)

theorem red_smul (s : O⟦X⟧) (x : BB O) : red O e (toO O (algebraMap _ _ s * x)) = s • red O e (toO O x) := by rw [map_mul, map_mul, Algebra.smul_def]; rfl

theorem fsum_red_toO_of_sums {ι : Type} {c} {x : ι → BB O} {y} (h : Vec.Sums c x y) : FSum O⟦X⟧ (fun i => red O e (toO O (x i))) (red O e (toO O y)) :=
  ⟨.span _ {1}, Submodule.fg_span_singleton _, fun n => (HasAdicSumModPowers.of_sums h e n).mono fun s ⟨r, m⟩ => by
    rw [← map_sum, ← map_sum, ← map_sub, ← map_sub, red_eq.2 m, ← mul_one (algebraMap _ _ _), red_smul, map_one, map_one]
    exact Submodule.smul_mem_smul (Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow (mem_max.2 (by simp)) n)) (Submodule.mem_span_singleton_self _)⟩

structure Spot (la : Lˣ →* Multiplicative ℤ_[p]) where
  G : Type
  [group : CommGroup G] [top : TopologicalSpace G] [fin : IsFiniteZpModule p G]
  D : GroupOverPadicInt p G
  S : Vec.Site L D.E
  l_π : ∀ u, D.l (S.π u) = la u
  log : ∀ u : Lˣ, ‖(u : L)‖ = 1 → (D.E.ℓ (S.π u)).toAdd = Vec.logNorm (u : L)
  sec : G →* Lˣ
  sec_π : ∀ᶠ u in 𝓝 1, sec (S.π u) = u

attribute [instance] Spot.group Spot.top Spot.fin
variable {la : Lˣ →* Multiplicative ℤ_[p]}

theorem nonempty_spot (h : ∀ u : Lˣ, ‖(u : L)‖ = 1 → ((la u).toAdd : ℚ_[p]) = Vec.logNorm (u : L)) : Nonempty (Spot la) := by
  obtain ⟨G, _, _, _, E, S, U⟩ := Vec.exists_isUniv L
  obtain ⟨s, hs⟩ := U.exists_sec
  have n : ∀ᶠ u : Lˣ in 𝓝 1, ‖u.val - 1‖ < 1 := ((Units.continuous_val.sub continuous_const).norm.tendsto (1 : Lˣ)).eventually_lt_const (by simp)
  have c : Continuous la := continuous_of_continuousAt_one la <| (IsInducing.subtypeVal.continuousAt_iff (f := fun u => (la u).toAdd)).2 <|
    (continuous_toAdd.comp (E.ℓ.continuous.comp S.π.continuous)).continuousAt.congr
      (n.mono fun u l => (U.ℓ_π u (Pow.norm_of_sub_one l)).trans (h u (Pow.norm_of_sub_one l)).symm)
  exact ⟨{
    G := Multiplicative ℤ_[p] × G, D := ⟨.fst _ _, (.ofAdd 1, 1), rfl⟩
    S := ⟨.prod ⟨la, c⟩ S.π, fun _ _ => trivial, fun u k => by rw [← h u k]; rfl⟩
    l_π := fun _ => rfl, log := h, sec := s.toMonoidHom.comp (.snd _ _), sec_π := n.mono hs }⟩

variable [PComplete p O] [Algebra (Witt p) O]

variable (p O) in
theorem exists_agree : ∃ _ : Algebra (Loc.Z2 p) O, Agree p O :=
  let _ := ((algebraMap (Witt p) O).comp (algebraMap (Loc.Z2 p) _)).toAlgebra
  ⟨‹_›, ⟨fun x y h => congrArg (algebraMap (Witt p) O) (WittRing.agree.out x y h)⟩⟩

variable (O e) [Algebra (Loc.Z2 p) O] [Agree p O] (σ : Spot la)

theorem Spot.nil : σ.D.E.𝕀 O ^ e ≤ RingHom.ker ((red O e).comp ((toO O).comp (σ.D.sp O))) := fun x m => by
  rw [RingHom.mem_ker, RingHom.comp_apply, RingHom.comp_apply, red_zero]
  exact (σ.D.extends_specialization (O := O)).mem_pow m

def Spot.bd : Bd O⟦X⟧ (LaurentQuotientRing O e) L where
  G := σ.G
  Λ₀ := O
  E := σ.D.E
  S := σ.S
  φ := (red O e).comp ((toO O).comp (σ.D.sp O))
  φ₀ := σ.D.sp₀ O
  φ_eq x := by rw [RingHom.comp_apply, RingHom.comp_apply, σ.D.extends_specialization.eq]; rfl
  φ₀_witt _ := by rw [GroupOverPadicInt.sp₀_alg, PowerSeries.algebraMap_apply]
  small := by rw [GroupOverPadicInt.sp₀_T, mem_max]; simp
  nil := ⟨e, σ.nil O e⟩

theorem Spot.char_eq (u) : ((σ.bd O e).char u).val = algebraMap O⟦X⟧ _ (onePow O (la u)) :=
  ((σ.bd O e).φ_eq (Iwasawa.of O (σ.S.π u))).trans (congrArg _ ((σ.D.sp₀_of _).trans (by rw [σ.l_π])))

end ArtinAllFields.EF.Op.EulerCycleRatio.KernelInterpolation
