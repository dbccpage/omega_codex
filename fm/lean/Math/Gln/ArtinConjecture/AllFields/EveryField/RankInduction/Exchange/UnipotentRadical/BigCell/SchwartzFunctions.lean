import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Exchange.UnipotentRadical.SmoothCohomology
import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.Trace
noncomputable section
open scoped Classical
namespace ArtinAllFields.EF.RankInduction₂.UnipotentRadical₂.BigCellCochains
open Topology Filter Function Sh _root_.ArtinAllFields.Cx Lc
open _root_.ArtinAllFields.Ch SmoothCohomology
variable {p g : ℕ} [Fact p.Prime] {R Q N Z W : Type} [CommRing R] [Group Q] [TopologicalSpace Q] [AddCommGroup N] [TopologicalSpace N] [AddCommGroup W] [Module R W]
  {ν : AddChar N Q} {X Y : Rep.{0} R Q} [Module.Projective R X] {e : N →+ Fin g → ℚ_[p]}

theorem isBd_of_period (h : IsRad p ν) (ad : IsAdic p e) (nil : IsNilpotent (p : R)) (sm : IsSmoothRep X) (l : IsLevi ν Y) {𝒮 : Submodule R (Z → W)} (E : X ≃ₗ[R] schwartzTensor N 𝒮)
    (eqv : ∀ t x z, (E (X.ρ (ν t) x)).1 z = (E x).1 (z.1, z.2 - t)) {L t} (st : Tori.Std e L (.id N) t) {φ : X → List Q → Y} (c : SmoothCohomology.IsCoch (g + 1) X Y φ)
    (cl : ∀ x s, cob (φ x) s = 0) (z : ∀ x, ∀ f ∈ 𝒮, (E x).1 = Tori.box R L f → Kron.kuhn (φ x) (fun I => ν (∑ i ∈ I, t i)) = 0) : IsBd g X Y φ := by
  have := ad.group; have := ad.t2
  let Φ : Sys R (Multiplicative N) N (Z × N → W) := ⟨(· • ·), fun t f z => f (z.1, z.2 - t.toAdd), fun _ => schwartzTensor N 𝒮, fun _ => ⊥⟩
  have all {P : _ → Prop} (k : ∀ x, P (E x).1) (a) (m : a ∈ schwartzTensor N 𝒮) : P a := by simpa using k (E.symm ⟨a, m⟩)
  have ρ (t x) : Φ.ρ t (E x) = E (X.ρ (ν t.toAdd) x) := (funext (eqv _ x)).symm
  have v : Φ.Valid := by
    constructor <;> first
      | exact fun t _ => all fun x => by rw [ρ]; exact (E _).2
      | exact fun _ => ⟨fun _ _ => rfl, fun _ _ => rfl⟩
      | simp [Φ, ← toAdd_vadd, sub_sub, add_assoc, ← Pi.zero_def]
  have k : IsAffSys p Φ 𝒮 .univ (fun _ => ()) fun t _ => t.toAdd := ⟨nil, v, fun _ _ _ => rfl, fun _ => rfl, fun _ => by ext; simp [Φ, funext_iff], isTopologicalBasis_isClopen,
    fun f m U _ => by rw [Set.preimage_const]; split_ifs <;> simp [m, ← Pi.zero_def], fun _ _ => ⟨_, isCompact_univ, by simp⟩, fun _ => continuous_const,
    fun _ => ⟨ad.homeo.bijective, fun _ _ => rfl, denseRange_id⟩⟩
  obtain ⟨F, hF : ∀ x, F (E x).1 = x⟩ := (Subtype.val_injective.comp E.injective).hasLeftInverse
  have a : (sys ν X).IsMap Φ id id fun x => (E x).1 := ⟨fun _ _ => rfl, fun _ _ => ⟨by simp, by simp⟩, by simp [ρ], by simp [Φ], by simp [Φ]⟩
  have b : Φ.IsMap (sys ν X) id id F := ⟨fun _ _ => rfl, fun _ _ => ⟨all fun x => all fun y => by simpa [hF] using hF (x + y), fun r => all fun x => by simpa [hF] using hF (r • x)⟩,
    fun _ _ _ => all (by simp [ρ, hF]), by simp, by simp +contextual [Φ, show F 0 = 0 by simpa using hF 0]⟩
  have ba (x) : Φ.map (sys ν X) id F (Sys.map _ Φ id (fun x => (E x).1) x) = x := by
    induction x using Sys.Ch.ind with
    | of s x m => rw [a.map_of m, b.map_of (E x).2, hF]; simp
    | add x y a b => rw [map_add, map_add, a, b]
  have A := a.isHom SmoothCohomology.valid v
  have B := b.isHom v SmoothCohomology.valid
  refine h.lowest nil sm l c cl (fun i lt x m dx => ?_) fun x _ dx => ?_
  · obtain ⟨y, e⟩ := k.exactAt ad (n := i + 0) (by omega) _ (A.deg m) (by rw [A.comm, dx, map_zero])
    exact ⟨_, by rw [B.comm y, e, ba]⟩
  rw [← ba x]
  refine Tori.local_gen k rfl ad (y₀ := ()) (F := ⊤) tendsto_const_nhds univ_mem (t₀ := fun i => .ofAdd (t i)) (L₀ := L) ⟨st.1, st.2, st.3, st.4⟩ 0
    (res ν φ ∘ₗ Φ.map _ id F) (fun y => ?_) (fun y m => ?_) (fun f => ?_) (by rw [A.comm, dx, map_zero])
  · rw [LinearMap.comp_apply, ← B.comm]
    induction Φ.map (sys ν X) id F y using Sys.Ch.ind with
    | of s x m => simp only [SmoothCohomology.valid.d_of m, lin_cob, c.res_of l, ← ArtinSoluble.Z.K.cob_map, cl]
    | add x y a b => rw [map_add, map_add, a, b, add_zero]
  · refine (Submodule.span_le (p := LinearMap.ker _)).2 ?_ m
    rintro _ ⟨s, f, m, e, rfl⟩
    rw [Φ.isCo_of.null s f m (funext fun z => e z.1 z.2)]; exact zero_mem _
  · have m := Tori.box_mem st.lat f.2
    rw [Tori.torus_boxGenerator, ← z _ f f.2 (all (P := fun a => (E (F a)).1 = a) (by simp [hF]) _ m), Tori.torus_eq, ← Kron.EulerLocalisation.kuhn_eq, Kron.map_kuhn]
    simp only [LinearMap.comp_apply, b.map_of m, c.res_of l, List.map_id, Kron.kuhn_map]
    exact congrArg _ (funext fun I => congrArg ν (add_zero _))

end ArtinAllFields.EF.RankInduction₂.UnipotentRadical₂.BigCellCochains
