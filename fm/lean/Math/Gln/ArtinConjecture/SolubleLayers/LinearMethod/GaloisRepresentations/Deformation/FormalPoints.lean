import Gln.ArtinConjecture.SolubleLayers.LinearMethod.GaloisRepresentations.Deformation.Representation
import Gln.ForMathlib.Compatibility.MemLp
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.GaloisRepresentations.Deformation.TranscendentalTwist
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.BoundaryRing.Specialisation
noncomputable section
namespace ArtinSoluble.L.Rep.CharacterDeformation
open IsLocalRing Iwasawa MvPowerSeries
open Fix (Lev 𝔸 univ chi lower at')
variable {p : ℕ} [Fact p.Prime] {D : Setting p} {σ : Type} [Finite σ]

section
variable {G A B R : Type} [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G] [CommRing A] [CommRing B] [CommRing R] [IsLocalRing B]
  [IsNoetherianRing B] [IsAdicComplete (maximalIdeal B) B] [PComplete p B]

theorem mem_series {f : MvPowerSeries σ B} (h : f.constantCoeff ∈ maximalIdeal B) : f ∈ maximalIdeal _ := fun u => h (u.map _)

include p
theorem exists_series (f : A →+* B) (η : G →* (MvPowerSeries σ A)ˣ) (h : ∀ g, (η g).1.constantCoeff = 1) :
    ∃ E : Iwasawa B G →ₐ[B] MvPowerSeries σ B, ∀ g, E (of _ g) = (η g).1.map f :=
  have c : AdicCont (maximalIdeal (MvPowerSeries σ B)) ((Units.map (MvPowerSeries.map f).toMonoidHom).comp η) :=
    .of_sub_one_mem (mem_series (by simpa using PComplete.mem_maximalIdeal p B)) fun g => mem_series (by simp [h])
  ⟨⟨Iwasawa.eval (algebraMap B _) _ _ c, eval_algebraMap _ _ _ c⟩, eval_of _ _ _ c⟩

theorem ext_series [PComplete p A] {F F' : Iwasawa A G →+* MvPowerSeries σ B} (h : ∀ g, (F (of _ g)).constantCoeff = 1)
    (a : ∀ a, F (algebraMap A _ a) = F' (algebraMap A _ a)) (b : ∀ g, F (of A g) = F' (of A g)) (x) : F x = F' x := by
  have hp : (p : MvPowerSeries σ B) ∈ maximalIdeal _ := mem_series (by simpa using PComplete.mem_maximalIdeal p B)
  rw [ringHom_ext' (F := F) (F' := F') (maximalIdeal (MvPowerSeries σ B)) hp (fun g => mem_series (by simp [h])) a b]

theorem map_series [PComplete p A] (f : A →+* B) (E₀ : Iwasawa A G →ₐ[A] MvPowerSeries σ A) (E : Iwasawa B G →ₐ[B] MvPowerSeries σ B)
    (h : ∀ g, (E₀ (of _ g)).constantCoeff = 1) (e : ∀ g, E (of _ g) = (E₀ (of _ g)).map f) (x) : E (mapCoeff _ f x) = (E₀ x).map f :=
  ext_series (F := E.toRingHom.comp (mapCoeff _ f)) (F' := (MvPowerSeries.map f).comp E₀.toRingHom) (by simp [e, h])
    (by simp [MvPowerSeries.algebraMap_apply]) (by simp [e]) x

theorem kill_series {H τ : Type} [CommGroup H] [TopologicalSpace H] (π : G →ₜ* H) (E' : Iwasawa B G →ₐ[B] MvPowerSeries (σ ⊕ τ) B)
    (E : Iwasawa B H →ₐ[B] MvPowerSeries σ B) (h : ∀ g, (E (of _ g)).constantCoeff = 1)
    (e : ∀ g, kill _ _ _ (E' (of _ g)) = E (of _ (π g))) (x) : kill _ _ _ (E' x) = E (push _ π x) :=
  ext_series (F := (kill _ _ _).comp E'.toRingHom) (F' := (E.comp (push _ π)).toRingHom) (by simp [e, h])
    (by simp [MvPowerSeries.algebraMap_apply]) (by simp [e]) x

theorem local_series [IsLocalRing A] [PComplete p A] (f : A →+* B) [IsLocalHom f] (F : Iwasawa A G →+* Iwasawa B G)
    (E : Iwasawa B G →ₐ[B] MvPowerSeries σ B) (h : ∀ g, (E (of _ g)).constantCoeff = 1)
    (a : ∀ a, F (algebraMap A _ a) = algebraMap B _ (f a))
    (b : ∀ g, ∃ c, c - 1 ∈ maximalIdeal B ∧ F (of _ g) = algebraMap B _ c * of _ g) : IsLocalHom (E.toRingHom.comp F) := by
  refine ((local_hom_TFAE _).out 4 1).1 ?_
  rw [maximalIdeal_eq]
  refine sup_le (Ideal.map_le_iff_le_comap.2 fun x m => mem_series (B := B) ?_) (augIdeal_le.2 fun g _ => mem_series (B := B) ?_)
  · simpa [a, MvPowerSeries.algebraMap_apply] using map_nonunit f x m
  · obtain ⟨c, m, e⟩ := b g
    simpa [e, h, MvPowerSeries.algebraMap_apply] using m
end

variable {X : ArtinSoluble.R.Slice D.toR} [X.Principal] {Y : SelmerModules X} {M : Y.Lift} {μ : Bool → Bool → System D.K.toSubgroup (BoundaryRing D X.Λ)}
  (Φ : Formal μ M) {S : Lev D.K} (F : 𝔸 D.B X.Λ S →+* Iwasawa (BoundaryRing D X.Λ) (Torus D.K.toSubgroup S.S))
  (η : Torus D.K.toSubgroup S.S →* (MvPowerSeries σ X.Λ)ˣ)
  (E : Iwasawa (BoundaryRing D X.Λ) (Torus D.K.toSubgroup S.S) →ₐ[BoundaryRing D X.Λ] MvPowerSeries σ (BoundaryRing D X.Λ))

structure IsShear : Prop where
  int : ∃ F₀ : Iwasawa X.Λ (Torus D.K.toSubgroup S.S) →+* Iwasawa (Iwasawa X.Λ D.Γ) (Torus D.K.toSubgroup S.S),
    ∀ a, F (algebraMap _ _ a) = mapCoeff _ (algebraMap _ _) (F₀ a)
  F_alg : ∀ a, F (algebraMap X.Λ _ a) = algebraMap _ _ (algebraMap X.Λ (BoundaryRing D X.Λ) a)
  F_univ : ∀ g : D.GK, F (univ D.B X.Λ S g) = algebraMap (BoundaryRing D X.Λ) _
    (algebraMap ℤ_[p] X.Λ (D.sqrtEps g) • ((edgeΓ D).univ X.Λ (D.toΓ g)).1) * of _ (toTorus _ S.S g)

structure Exp : Prop extends IsShear F where
  const : ∀ g, (η g).1.constantCoeff = 1
  E_of : ∀ g, E (of _ g) = (η g).1.map (algebraMap _ _)

def pt : 𝔸 D.B X.Λ S →+* MvPowerSeries σ Φ.k := (MvPowerSeries.map Φ.i).comp (E.toRingHom.comp F)

theorem pt_apply (a) : pt Φ F E a = (E (F a)).map Φ.i := rfl

theorem tower (a) : algebraMap X.Λ (BoundaryRing D X.Λ) a = algebraMap (Iwasawa X.Λ D.Γ) _ (algebraMap _ _ a) :=
  IsScalarTower.algebraMap_apply ..

theorem i_alg (a) : Φ.i (algebraMap X.Λ _ a) = algebraMap _ _ (toA M a) := by rw [tower, Φ.comm]; rfl

theorem map_tower (f : MvPowerSeries σ X.Λ) :
    f.map (algebraMap _ (BoundaryRing D X.Λ)) = (f.map (algebraMap _ (Iwasawa X.Λ D.Γ))).map (algebraMap _ _) := MvPowerSeries.ext fun _ => tower _

variable {F η E}
theorem IsShear.F_univ' (h : IsShear F) (g) :
    F (univ D.B X.Λ S g) = algebraMap (BoundaryRing D X.Λ) _ (algebraMap _ _ (shift X g)) * of _ (toTorus _ S.S g) := by
  rw [h.F_univ, shift_apply, RingHom.map_mul (algebraMap (Iwasawa X.Λ D.Γ) (BoundaryRing D X.Λ)), ← tower, Algebra.smul_def, Edge.coe_univ]

namespace Exp
variable (h : Exp F η E)
include h

theorem pt_alg (a) : pt Φ F E (algebraMap X.Λ _ a) = .C (algebraMap _ _ (toA M a)) := by
  rw [pt_apply, h.F_alg, E.commutes, ← i_alg]; exact map_C _ _

theorem pt_univ (g) : pt Φ F E (univ D.B X.Λ S g) =
    .C (algebraMap M.A _ (algebraMap _ _ (shift X g))) * (η (toTorus _ _ g)).1.map ((algebraMap _ Φ.k).comp (toA M)) := by
  rw [pt_apply, h.F_univ', map_mul E, RingHom.map_mul, E.commutes, ← Φ.comm, h.E_of]
  exact congrArg₂ _ (map_C _ _) (MvPowerSeries.ext fun _ => i_alg Φ _)

theorem based : Based (MvPowerSeries σ M.A) (pt Φ F E) := by
  obtain ⟨F₀, hF⟩ := h.int
  obtain ⟨E₀, hE⟩ := exists_series (algebraMap X.Λ (Iwasawa X.Λ D.Γ)) η h.const
  have c (g) : (E₀ (of _ g)).constantCoeff = 1 := by rw [hE, constantCoeff_map, h.const, map_one]
  have inj := mapCoeff_injective (G := Torus D.K.toSubgroup S.S) ((edgeΓ D).algebraMap_injective (Λ := X.Λ))
  have := local_series (algebraMap X.Λ _) F₀ E₀ c
    (fun a => inj (by rw [← hF, ← IsScalarTower.algebraMap_apply, h.F_alg, mapCoeff_algebraMap, tower]))
    (toTorus_surjective.forall.2 fun g => ⟨_, shift_sub_mem g, inj (by
      rw [← hF, RingHom.map_mul, mapCoeff_algebraMap, mapCoeff_of]; exact h.F_univ' g)⟩)
  refine ⟨(MvPowerSeries.map (algebraMap _ M.A)).comp (E₀.toRingHom.comp F₀), RingHom.isLocalHom_comp _ _, fun a => ?_⟩
  rw [pt_apply, hF, map_series _ E₀ E c fun g => by rw [h.E_of, hE, map_tower]]
  exact MvPowerSeries.ext fun _ => Φ.comm _

theorem divides {s b Θ} (hS : D.IsLarge S.S) (hc : D.CStable S.S)
    (a : Associated (F Θ) (push _ (Torus.ofCl _ S.S) ((μ s b).meas S.S))) :
    Divides (MvPowerSeries σ M.A) (tw (pt Φ F E) b (((rho M).base Φ.k).map MvPowerSeries.C)) S.S (half D.K (ZMod p)) (pt Φ F E Θ) := by
  obtain ⟨η', e⟩ : ∃ η' : Cl D.K.toSubgroup S.S →* (MvPowerSeries σ (Iwasawa X.Λ D.Γ))ˣ,
      ∀ g, (η' g).1 = (η (Torus.ofCl _ _ g)).1.map (algebraMap _ _) :=
    ⟨(Units.map (MvPowerSeries.map (algebraMap _ _)).toMonoidHom).comp (η.comp (Torus.ofCl _ _).toMonoidHom), fun _ => rfl⟩
  obtain ⟨ι, _, _, N, l, m, r, f, g⟩ := Φ.divides s b hS hc σ η' (fun g => by rw [e, constantCoeff_map, h.const, map_one])
    (E.comp (push _ (Torus.ofCl _ _))) fun g => by rw [AlgHom.comp_apply, push_of, h.E_of, e, map_tower]
  rw [show half D.K (ZMod p) = rk D.toR by simp [half, rk]]
  refine ⟨ι, _, _, N, l, m, ?_, f, fun t u v => (Ideal.span_singleton_le_span_singleton.2
    (((MvPowerSeries.map Φ.i).comp E.toRingHom).map_dvd a.dvd)) (g t u v)⟩
  refine (congrArg (Realises (MvPowerSeries σ M.A) · S.S N _) (MonoidHom.ext fun g => Matrix.ext fun i j => ?_)).mp r
  change (D.branch _ b g).1 * (η' (toCl _ _ g)).1.map (Φ.i.comp (algebraMap _ _)) * algebraMap M.A (MvPowerSeries σ Φ.k) (M.V g i j) =
    (D.branch _ b g).1 * pt Φ F E (univ D.B X.Λ S g) * MvPowerSeries.C (algebraMap _ _ (rho M g i j))
  have : (η' (toCl _ _ g)).1.map (Φ.i.comp (algebraMap _ _)) = (η (toTorus _ _ g)).1.map ((algebraMap _ Φ.k).comp (toA M)) := by
    rw [e]; exact MvPowerSeries.ext fun _ => Φ.comm _
  rw [MvPowerSeries.algebraMap_apply, this, h.pt_univ, V_eq, Matrix.smul_apply, smul_eq_mul, RingHom.map_mul, RingHom.map_mul]
  ring

end Exp
end ArtinSoluble.L.Rep.CharacterDeformation
