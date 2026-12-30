import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Characters.EulerFactors.NormRelations
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.MixedTypes.Directions
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Levels
noncomputable section
namespace ArtinSoluble.L.CharacterCase
open C C.Mix Filter
open PadicHodge (Qp)
variable {p : ℕ} [Fact p.Prime] {B : Base p} {K : LimitField p} {P : Places B K} {S T : Set (Place p)} {z : ArtinSoluble.P.Roots p} {t : Bool}
  {W : Type} [CommRing W] [IsDomain W] [Algebra ℤ_[p] W] [Algebra W (𝕌 p)] [CA.IsCNL W] [PComplete p W] [Mix.Coef p W] {u : WeightSign B} {ω : K.toSubgroup →ₜ* ℤ_[p]ˣ}
  {d : P.LocalDeterminantGenerators (Iwasawa W (Cl K.toSubgroup T))}

variable (hK : Ground B K) (hω : IsBranch ω) (un : Z.UnrOut S ω)
include hK hω un

theorem Places.Holds.of_chain (h : P.Holds W T z t u ω) (hF : P.HasForms W z t u) (hS : Wide (halfSystemType B t) K S) (c : Chain K.toSubgroup S T) :
    P.Holds W S z t u ω := by
  induction c with
  | refl => exact h
  | @step S T lv w _ φ hφ l hl _ ih =>
    have hU := lv.union (w.isPrimeSet_prime K)
    have le : S ⊆ S ∪ w.prime K := Set.subset_union_left
    obtain ⟨e, pr, -, H⟩ := CharacterEulerFactors.exists_euler P z t W u hK hω un lv hU le
    obtain ⟨𝔓, h𝔓, reg, dir⟩ := CharacterEulerFactors.exists_prime W lv
    refine fun d Δ hd hΔ => (H (ih (un.mono le) h (wide_mono hS hU le)) d Δ hd hΔ).imp fun c => .imp_right fun v =>
      CharacterEulerFactors.values_cancel hK hω un hS hd ((hΔ.isForm hK lv hω un).mul c) (reg e fun m => ?_) v fun χ k hχ _ => ?_
    · obtain ⟨w', k, φ', fr, m⟩ := pr 𝔓 h𝔓 m
      have a := C.Lev.isHom_dir l
      exact dir l _ (fun e => hl (TrivOn.of_mem (χ := a.hom.toMonoidHom) (a.frob fr (a.unr w' k.2) (by simpa using congrArg Multiplicative.toAdd e))
        (mem_prime_comm (k.1.resolve_left k.2)) φ hφ.mem_D)) m
    choose a ha using P.exists_far hK
    obtain ⟨N, -, h⟩ := hF a a
    exact ⟨_, h ω S hω hS un, by rw [map_pow]; exact pow_ne_zero _ (Places.den_ne_zero hK lv ha ha hχ)⟩

variable (P W z t u) in
theorem Places.exists_wide (hS : IsLevel K S) : ∃ T, S ⊆ T ∧ Wide (halfSystemType B t) K T ∧ (P.Holds W T z t u ω → P.Holds W S z t u ω) := by
  by_cases et : (S \ pPlaces p).Nonempty
  swap
  · obtain ⟨U, -, -, h, -⟩ := exists_two_directions B.odd (good B t) (hK.isOver t) hS
    exact ⟨S ∪ U, fun _ => .inl, wide_mono h (hS.union h.level.1) fun _ => .inr, fun _ _ _ _ ⟨w, m, _⟩ => (et ⟨w, m⟩).elim⟩
  obtain ⟨E, hE⟩ := exists_imagQuad (good B t) (hK.isOver t)
  obtain ⟨v, -⟩ := P.reps.surj _ E.v_mem
  obtain ⟨a, ha⟩ := P.exists_far hK v
  obtain ⟨Q, aux, -, o⟩ := Aux.exists_onto_class B.odd (E.complex.mono hE) hS _ ha.eps
  have hT := hS.union aux.primeSet
  obtain ⟨e, pr, -, H⟩ := CharacterEulerFactors.exists_euler P z t W u hK hω un hS hT fun _ => .inl
  refine ⟨S ∪ Q, fun _ => .inl, ⟨hT, by rw [etale_eq]; exact et.mono fun _ => .imp_left .inl, Q, fun _ => .inr, o.anti (isLevel_pPlaces _).stable hS.2⟩,
    fun h d Δ hd hΔ => (H h d Δ hd hΔ).imp fun c => .imp_right fun v χ ψ k S' X y pt eq cr al hy o => ?_⟩
  have ne : Mix.ev S W χ e ≠ 0 := fun m => by
    obtain ⟨w, k, φ, fr, m⟩ := pr _ (RingHom.ker_isPrime (Mix.ev S W χ)) m
    obtain ⟨b, q : _ = _, -, e⟩ := aux.cl_frob (k.1.resolve_left k.2) fr
    rw [← cl_coe, e S le_rfl, q] at m
    exact CharacterEulerFactors.far_ne hS ha ((crit_iff hK hS hω un eq).2 ⟨pt, cr, S', X, al⟩) m
  have := v χ ψ k S' X y pt eq cr al hy (by rwa [mul_one])
  rwa [CharacterEulerFactors.app_mul, map_mul, mul_left_comm, mul_div_mul_left _ _ ne] at this

end ArtinSoluble.L.CharacterCase
