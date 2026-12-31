import Gln.ArtinConjecture.SolubleLayers.LinearMethod.FixedPrimes.ArcAlgebra
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.FixedPrimes.Defs
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.BoundaryRing.LaurentCoefficients
noncomputable section
namespace ArtinSoluble.L.Fix.AA
open IsLocalRing Iwasawa PowerSeries
variable {p : ℕ} [hp : Fact p.Prime] {G H Λ F : Type} [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G]
  [CommGroup H] [TopologicalSpace H] [IsFiniteZpModule p H] [IsMulTorsionFree H] [Field F] [CommRing Λ] [CA.IsCNL Λ] [PComplete p Λ]

def powerSeriesOrderValuation {R : Type} [CommRing R] (w : R →+* F⟦X⟧) : AddValuation R ℕ∞ := .comap w (.of order order_zero order_one min_order_le_order_add order_mul)

theorem powerSeriesOrderValuation_apply {R : Type} [CommRing R] (w : R →+* F⟦X⟧) (x) : powerSeriesOrderValuation w x = (w x).order := rfl

theorem order_eq_zero {f : F⟦X⟧} : f.order = 0 ↔ constantCoeff f ≠ 0 := order_ne_zero_iff_constCoeff_eq_zero.not_right

theorem ker_map {R : Type} [CommRing R] [IsNoetherianRing R] (s : R →+* F) : RingHom.ker (map s) = (RingHom.ker s).map C :=
  Ideal.ext fun a => by
    rw [Bdry.mem_map_iff_of_pi C ⟨⟨fun (f : R⟦X⟧) n => coeff n f, PowerSeries.mk, fun _ => by ext; simp, fun _ => by simp⟩, fun _ _ => by ext; simp⟩ (by simp)]
    simp [PowerSeries.ext_iff]

theorem Dat.exists_disc {E : Edge p G} (d : Dat E H) {φ γ : G} (b : G →* Multiplicative ℤ_[p]) (hφ : d.π φ = 1 ∧ d.a φ = .ofAdd 1 ∧ b φ = 1)
    (hγ : d.π γ = 1 ∧ d.a γ = 1 ∧ b γ = .ofAdd 1) {ζ : Λ} {n : ℕ} (hζ : ζ ^ p ^ n = 1) :
    ∃ (C : Type) (_ : CommRing C) (_ : IsLocalRing C) (_ : IsNoetherianRing C) (_ : Algebra Λ C) (x : E.𝔸 Λ →ₐ[Λ] C) (v : AddValuation C ℕ∞),
      (x.comp (Polynomial.aeval (E.univ Λ φ).1)).toRingHom.Flat ∧ (∀ a, v (x a) = powerSeriesOrderValuation (d.res Λ) a) ∧
      (∀ c, v c = ⊤ ↔ c ∈ (maximalIdeal Λ).map (algebraMap Λ C)) ∧ (∀ c, v c = 0 ↔ IsUnit c) ∧ x (E.univ Λ γ).1 = algebraMap Λ _ ζ := by
  have pm := PComplete.mem_maximalIdeal p Λ
  obtain ⟨χ, hχ, one⟩ := exists_char_padicInt (b := ζ) _ pm
    ((maximalIdeal.isMaximal Λ).isPrime.isRadical (sub_one_mem_radical_of_pow hp.1 pm (n := n) (by simp [hζ])))
  obtain ⟨A, _, _, _, j, x, w, fl, xe, wx, loc, ker⟩ := exists_lift (d.ser Λ) (map (d.toF Λ)) (d.res Λ) (d.res_algebraMap Λ) fun _ h => d.ser_I Λ h
  obtain ⟨_, alg⟩ : ∃ _ : Algebra Λ A, algebraMap Λ A = j.comp (C.comp (algebraMap _ _)) := ⟨RingHom.toAlgebra _, RingHom.algebraMap_toAlgebra _⟩
  have hη : ∀ g, (χ.comp b g).1 - 1 ∈ maximalIdeal Λ := fun g => hχ _
  obtain ⟨y, ey⟩ : ∃ y : E.𝔸 Λ →ₐ[Λ] A, ∀ a, y a = x (E.twist _ hη a) := ⟨⟨x.comp (E.twist _ hη), fun c => by
    change x (E.twist _ hη _) = _
    rw [IsScalarTower.algebraMap_apply Λ (Iwasawa Λ G), Edge.twist_algebraMap, AlgEquiv.commutes, xe, alg, ser_algebraMap]; rfl⟩, fun _ => rfl⟩
  have val : ∀ g, d.π g = 1 → y (E.univ Λ g).1 = algebraMap Λ A (χ (b g)) * j (pw p _ (d.a g)).1 := fun g h => by simp [ey, xe, alg, h]
  refine ⟨A, _, ‹_›, ‹_›, _, y, powerSeriesOrderValuation w, ?_, fun a => ?_, fun c => ?_, fun c => ?_, by rw [val _ hγ.1]; simp [hγ, one]⟩
  · rw [← Polynomial.aeval_algHom, val _ hφ.1]
    exact (congrArg RingHom.Flat (Polynomial.ringHom_ext (by simp [alg, PowerSeries.algebraMap_apply]) (by simp [hφ, pw_ofAdd_one]))).mp
      ((flat_series (R := Λ) (R' := Iwasawa Λ H)).comp fl)
  · rw [powerSeriesOrderValuation_apply, powerSeriesOrderValuation_apply, ey, wx, (RingHom.sub_mem_ker_iff _).1 (d.res_zero (E.twist_sub_mem _ hη a))]
  · rw [powerSeriesOrderValuation_apply, order_eq_top, ← RingHom.mem_ker, ker, ker_map, show RingHom.ker (d.toF Λ) = d.P Λ from Ideal.ext fun _ => d.toF_eq_zero_iff₂ Λ,
      P_eq, alg, ← Ideal.map_map, ← Ideal.map_map]
  · rw [powerSeriesOrderValuation_apply, order_eq_zero, ← isUnit_iff_ne_zero, ← isUnit_iff_constantCoeff, isUnit_map_iff]

theorem Dat.ord_poly {E : Edge p G} (d : Dat E H) {g} (h : d.π g ≠ 1) {P : Polynomial Λ} (one : P.coeff 0 = 1) :
    powerSeriesOrderValuation (d.res Λ) (Polynomial.aeval (E.univ Λ g).1 P) = 0 := order_eq_zero.2 fun k => h <| by
  have := fix_poly (pr := RingHom.ker_isPrime _) _ d.le_const one k
  rwa [mem_fix, RingHom.sub_mem_ker_iff, map_one, RingHom.comp_apply, Edge.coe_univ, const_res, push_of, toF_of_eq_one_iff] at this

theorem Dat.ord_φ {E : Edge p G} (d : Dat E H) {g} (h : d.π g = 1) (k : d.a g = .ofAdd 1) : powerSeriesOrderValuation (d.res Λ) ((E.univ Λ g).1 - 1) = 1 := by
  simp [powerSeriesOrderValuation_apply, h, k, pw_ofAdd_one]

variable {B : Base p} {D : ArtinSoluble.R.Setting p} [B.Over D.K.toSubgroup]

theorem arc_of_chars (S : Lev D.K) (𝔫 : Ideal (𝔸 B Λ S)) [𝔫.IsPrime] (le : (S.edge B).𝕀 Λ ≤ 𝔫) {φ γ : D.GK}
    (a b c : Cl D.K.toSubgroup S.S →ₜ* Multiplicative ℤ_[p]) (wide : Wide D S c)
    (unr : ∀ w ∈ pPlaces p, ∀ g : D.GK, ↑g ∈ w.I → a (toCl _ _ g) = 1 ∧ c (toCl _ _ g) = 1)
    (hφ : (toTorus _ _ φ ∈ fix 𝔫 ∧ c (toCl _ _ φ) = 1) ∧ a (toCl _ _ φ) = .ofAdd 1 ∧ b (toCl _ _ φ) = 1)
    (hγ : (toTorus _ _ γ ∈ fix 𝔫 ∧ c (toCl _ _ γ) = 1) ∧ a (toCl _ _ γ) = 1 ∧ b (toCl _ _ γ) = .ofAdd 1) :
    ∃ α : Arc B D S φ γ, α.a = c ∧ ∀ x ∉ 𝔫, α.ord Λ x = 0 := by
  have : (S.edge B).D ≤ (Torus.lift a).ker ⊓ (Torus.lift c).ker := iSup₂_le fun w h => Subgroup.map_le_iff_le_comap.2 (unr w h)
  obtain ⟨H, _, _, _, _, d, ea, onto, ker⟩ := exists_dat 𝔫 le (Torus.lift a) (Torus.lift c) (fun _ h => (this h).1) fun _ h => (this h).2
  simp only [← Torus.lift_toTorus, ← ker, ← ea] at hφ hγ
  refine ⟨{
    ord := fun Λ _ _ _ => powerSeriesOrderValuation (d.res Λ), ord_push := fun Λ' Λ _ _ _ _ _ _ f _ y => d.order_spec f _ (fun a => ?_) y
    ord_φ := fun Λ _ _ _ => d.ord_φ hφ.1 hφ.2.1, a := c, wide
    ord_poly := fun Λ _ _ _ g h _ => d.ord_poly (g := toTorus _ _ g) fun k => h ((ker _).1 k).2
    disc := fun Λ _ _ _ ζ n h => ?_ }, rfl, fun x h => order_eq_zero.2 fun k => h (d.const_le onto le (fun g e => (mem_fix 𝔫).1 ((ker g).1 e).1) k)⟩
  · have : Torus.map (Cl.map (K := D.K.toSubgroup) le_rfl (subset_refl S.S)) = .id _ := DFunLike.ext _ _ (toTorus_surjective.forall.2 fun g =>
      congrArg (toTorus D.K.toSubgroup S.S) (Subtype.ext (by simp)))
    rw [Fix.push, Edge.map_algebraMap, this, push_id]
  obtain ⟨C, _, _, _, _, x, v, flat, v_x, v_top, v_zero, e⟩ := d.exists_disc (Torus.lift b).toMonoidHom hφ hγ h
  exact ⟨{ C, x, v, flat, v_x, v_top, v_zero }, e⟩

end ArtinSoluble.L.Fix.AA
