import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Families.Coefficients.Maps
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Setting
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.BoundaryRing.Maps
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.RegularPairs
import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.BasicData
noncomputable section
namespace ArtinSoluble.L.Fam.CentralTwist
open IsLocalRing Iwasawa
variable {p : ℕ} [Fact p.Prime] (D : Setting p) (Λ : Type) [CommRing Λ] [IsLocalRing Λ] [IsNoetherianRing Λ] [PComplete p Λ]
  [IsAdicComplete (maximalIdeal Λ) Λ]

section
variable {Λ} {G H : Type} [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G] [CommGroup H] [TopologicalSpace H] [IsFiniteZpModule p H]
  {E : Edge p G} {F : Edge p H} {φ : G →ₜ* H}

theorem map_twist (h : E.IsHom F φ) {η : G →* Λˣ} (hη) {ξ : H →* Λˣ} (hξ) (e : ∀ g, ξ (φ g) = η g) (x) :
    Edge.map h (.id Λ) (E.twist η hη x) = F.twist ξ hξ (Edge.map h (.id Λ) x) := by
  have m {x : Iwasawa Λ H} (h : aug Λ H x ∈ maximalIdeal Λ) : x ∈ maximalIdeal (Iwasawa Λ H) := fun u => h (u.map _)
  have k : (push Λ φ).toRingHom.comp (Edge.twist₀ η hη) = (Edge.twist₀ ξ hξ).comp (push Λ φ).toRingHom :=
    ringHom_ext' (p := p) (maximalIdeal _) (m (by rw [map_natCast]; exact PComplete.mem_maximalIdeal p Λ))
      (fun g => m (by simpa using hη g)) (by simp) (by simp [e])
  refine DFunLike.congr_fun (Bdry.hom_ext (F.𝕀 Λ) (F := (Edge.map h (.id Λ)).comp (E.twist η hη)) (F' := (F.twist ξ hξ).comp (Edge.map h (.id Λ)))
    (fun a ha => (Edge.extends_map _ h).mem ((E.extends_twist η hη).mem (Ideal.mem_map_of_mem _ ha))) fun a => ?_) x
  simpa using congrArg (algebraMap _ (F.𝔸 Λ)) (DFunLike.congr_fun k a)

theorem twist_eul {η : G →* Λˣ} (hη) (P : Polynomial Λ) (g : G) : E.twist η hη (eul E P g) = eul E (P.comp (.C (η g).1 * .X)) g := by
  rw [eul, Edge.twist_algebraMap, ← Polynomial.aeval_algHom_apply, eul, Polynomial.aeval_comp]; simp
end

variable [Algebra ℤ_[p] Λ] {L L₁ : LimitField p} (h : L ≤ D.K) (S : Set (Place p)) [Fact (IsLevel L.toSubgroup S)]

theorem dvd_of_toZMod {a : ℤ_[p]} (e : PadicInt.toZMod a = 1) : (p : ℤ_[p]) ∣ a - 1 := by
  rw [← Ideal.mem_span_singleton, ← PadicInt.maximalIdeal_eq_span_p, ← PadicInt.ker_toZMod, RingHom.mem_ker, map_sub, e, map_one, sub_self]

def half : Cl L.toSubgroup S →* Λˣ := (Units.map (algebraMap ℤ_[p] Λ).toMonoidHom).comp <|
  QuotientGroup.lift (clKer L.toSubgroup S) (D.sqrtEps.comp (Subgroup.inclusion h)) fun g hg => by
    obtain ⟨e, he⟩ := ArtinSoluble.C.exists_epsCl (K := L) (T := S) (fun g hg => dvd_of_toZMod (D.eps_K g (h hg))) Fact.out
    exact D.sqrtEps_eq_one ((he g).symm.trans ((congrArg e ((QuotientGroup.eq_one_iff g).2 hg)).trans (map_one e)))

theorem half_toCl (g : L.toSubgroup) : (half D Λ h S (toCl _ S g) : Λ) = algebraMap ℤ_[p] Λ (D.sqrtEps ⟨g, h g.2⟩) := rfl

theorem half_mem : ∀ g, (half D Λ h S g : Λ) - 1 ∈ maximalIdeal Λ := (toCl_surjective _ _).forall.2 fun g =>
  Ideal.mem_of_dvd _ (by simpa [half_toCl] using map_dvd (algebraMap ℤ_[p] Λ) (dvd_of_toZMod (D.sqrtEps_spec.2.1 ⟨g, h g.2⟩)))
    (PComplete.mem_maximalIdeal p Λ)

variable [D.B.Over L.toSubgroup] [D.B.Over L₁.toSubgroup]

def centre : (edge D.B L S).𝔸 Λ →+* (edge D.B L S).𝔸 Λ := Edge.twist _ (half D Λ h S) (half_mem D Λ h S)

variable {D Λ S} (h₁ : L₁ ≤ D.K) {T : Set (Place p)} [Fact (IsLevel L₁.toSubgroup T)]

theorem conj_centre (a : 𝔾 p) (hL : ∀ x ∈ L₁.toSubgroup, a * x * a⁻¹ ∈ L.toSubgroup) (k : ∀ w, a • w ∈ S → w ∈ T) (x) :
    Edge.map (isHom_conj D.B a hL k) (.id Λ) (centre D Λ h₁ T x) = centre D Λ h S (Edge.map (isHom_conj D.B a hL k) (.id Λ) x) :=
  map_twist _ _ _ ((toCl_surjective _ _).forall.2 fun g => Units.ext <| (half_toCl D Λ h S ⟨_, hL g g.2⟩).trans <| by
    rw [half_toCl, D.sqrtEps_eq_iff (h := ⟨g, h₁ g.2⟩) |>.2 (by simp)]) x

theorem down_centre (le : L₁ ≤ L) (k : S ⊆ T) (x) : down D.B le k (.id Λ) (centre D Λ h₁ T x) = centre D Λ h S (down D.B le k (.id Λ) x) :=
  conj_centre h h₁ 1 _ _ x

end ArtinSoluble.L.Fam.CentralTwist
