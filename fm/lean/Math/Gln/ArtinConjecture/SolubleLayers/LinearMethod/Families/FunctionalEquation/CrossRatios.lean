import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Families.FunctionalEquation.LimitValues
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Families.NormRelations.Main

noncomputable section
namespace ArtinSoluble.L.Fam.FamilyFunctionalEquation
open Filter Topology
open Z (Form IsFieldSeq IsSetSeq IsPadicAvatar₂ los los_eventually_forall)
open ArtinGalois.Z (epsF)
open C.Zeta (pl grp)
variable {p : ℕ} [hp : Fact p.Prime] {B : Base p} [IsIso B] {W : Basic} {t : Bool} {k l : GQ → ℤ}
  {L : LimitField p} [B.Over L.toSubgroup] {A : Type} [CommRing A] [IsLocalRing A] [IsNoetherianRing A] [PComplete p A]
  [IsAdicComplete (IsLocalRing.maximalIdeal A) A] {X : Z.Family B.toZ L A} {S T : Set (Place p)} [lev : Fact (IsLevel L.toSubgroup S)]
  [lev' : Fact (IsLevel L.toSubgroup T)] {ν χ ψ : Ch L} {c : 𝔾 p} {χ' : ℕ → GQ → ℂ_[p]} {o : ℕ → Form}
open Ultra
open C.Mix.MixedFunctionalEquation renaming sq → sets
open C.Mix.MixedFunctionalEquation (sq_spec sq_eq)

theorem exists_coef (C : Coef p) (f : IsOfFinOrder χ) : ∃ C', C ≤ C' ∧ ∀ g, (χ g : ℂ_[p]) ∈ C'.Br := by
  have := NeZero.of_pos f.orderOf_pos
  obtain ⟨z, hz⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (PadicAlgCl p) (orderOf χ)
  have := IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral (R := ℚ_[p]) z)
  refine ⟨C ⊔ ⟨.adjoin _ {z}⟩, le_sup_left, fun g => Coef.Br_le_Br_of_le le_sup_right (Coef.Oc_le_Br ?_)⟩
  obtain ⟨n, -, e⟩ := (hz.map_of_injective (algebraMap _ ℂ_[p]).injective).eq_pow_of_pow_eq_one (ξ := (χ g).1) (by
    rw [← Units.val_pow_eq_pow_val, ← ContinuousMonoidHom.pow_apply, pow_orderOf_eq_one]; rfl)
  rw [← e]
  refine (Coef.IntegersInComplexPadic _).pow_mem ?_ n
  exact ⟨z, ⟨IntermediateField.subset_adjoin _ _ rfl, ((hz.isOfFinOrder (NeZero.ne _)).norm_eq_one.le :)⟩, rfl⟩

theorem tw_apply (ξ : Chars (Cl L.toSubgroup S) ℂ_[p]) (g) : tw ν ξ g = ν g * ξ (toCl _ S g) := rfl

theorem conj_toCl (h : ∀ g ∈ L, c * g * c⁻¹ ∈ L) (k : ∀ w, c • w ∈ S → w ∈ T) (g : L.toSubgroup) :
    Cl.conj c h k (toCl _ T g) = toCl L.toSubgroup S ⟨_, h g g.2⟩ := by
  simpa only [cl, dif_pos g.2, dif_pos (show _ ∈ L.toSubgroup from h g g.2)] using Cl.conj_cl (K := L.toSubgroup) h k g.2

theorem tw_mul (ξ μ : Chars (Cl L.toSubgroup S) ℂ_[p]) : tw ν (ξ * μ) = tw (tw ν ξ) μ := ContinuousMonoidHom.ext fun _ => (mul_assoc ..).symm

theorem comp_fin {ξ : Chars (Cl L.toSubgroup S) ℂ_[p]} (f : IsOfFinOrder ξ) : IsOfFinOrder (ξ.comp (toCl _ S)) := by
  simpa only [tw, one_mul] using (IsFix.one.tw f).fin

theorem ell_toCl (g) : ((edge B L S).ℓ (toCl _ S g)).toAdd = B.ell g := by simp [Base.HasEll.ellOn_apply]

theorem θ_congr {G H : Type} [CommGroup G] [TopologicalSpace G] [CommGroup H] [TopologicalSpace H] {E : Edge p G} {E' : Edge p H} {a b}
    (e : (E.ℓ a).toAdd = (E'.ℓ b).toAdd) (z : Roots p ℂ_[p]) (n) : E.θ z n a = E'.θ z n b := congrArg (fun x => z.e (.ofAdd (x / _))) e

variable {V : Values B W} (hV : V.Laws)
include hV

variable (L S) in
theorem exists_scal (n) : ∃ a : Cl L.toSubgroup S, ∀ t ϰ ν (χ μ : Chars (Cl L.toSubgroup S) ℂ_[p]), (∀ d ∈ (edge B L S).D, μ d = 1) →
    V.scal t ϰ n (tw ν (χ * μ)) = V.scal t ϰ n (tw ν χ) * μ a := by
  refine ⟨(∏ v : B.PrimesAboveP L, B.comp v.emb (toCl _ S) (Values.pUnit _)) ^ (W.N * (n / 2)), fun t ϰ ν χ μ h => ?_⟩
  rw [tw_mul, hV.isU.scal_mul _ _ _ _ h]
  simp only [map_pow, map_prod, Units.val_pow_eq_pow_val, Units.coe_prod, B.comp_apply, tw, one_mul]; rfl

omit hV in
def restrict (hX : HasLims B W X) : Z.Family B.toZ L A := { X with
  pts := hX.forms.pts
  countable := X.countable.mono fun _ h => h.1
  dense := hX
  norm_lt x h := X.norm_lt x h.1
  consts c := (X.consts c).imp fun _ k x h => k x h.1
  residue a := let ⟨c, b, k, n⟩ := X.residue a; ⟨c, b, fun x h => k x h.1, n⟩
  field x h := X.field x h.1
  rank x h := X.rank x h.1
  unr x h := X.unr x h.1
  euler x h := X.euler x h.1 }

omit hV

theorem polarised (hX : HasLims B W X) (hc : X.Polarised c) : (restrict hX).Polarised c := { hc with
  forms c e x h := hc.forms c e x h.1
  toral w a b := let ⟨d, v, τ, δ, a, b, c, e, k⟩ := hc.toral w a b; ⟨d, v, τ, δ, a, b, c, e, fun x h => k x h.1⟩ }

theorem exists_half (η : Cl L.toSubgroup S →* Aˣ) (hη : ∀ g, (η g : A) - 1 ∈ IsLocalRing.maximalIdeal A) {x} (hx : x ∈ X.pts)
    (e : ∀ g : L.toSubgroup, x (η (toCl _ S g)) ^ 2 = Z.ofZp p (eps p g)) : ∃ η₀ : Chars (Cl L.toSubgroup S) ℂ_[p],
    (∀ g, x (η g) = algebraMap ℂ_[p] _ (η₀ g)) ∧ ∀ a b : L.toSubgroup, eps p a = eps p b → C.cyc p (toAbsoluteGalois p a) = η₀ (toCl _ S a) * η₀ (toCl _ S b) := by
  choose f hf using ((toCl_surjective L.toSubgroup S).forall (p := fun g => ∃ z, x (η g) ^ 2 = algebraMap ℂ_[p] _ z)).2 fun g => ⟨_, e g⟩
  have eq (g) : f (toCl _ S g) = C.cyc p (toAbsoluteGalois p g) := (algebraMap _ (Ultra ℂ_[p])).injective (by rw [← hf, e, C.Mix.MixedFunctionalEquation.cyc_eq]; rfl)
  have : CompactSpace L.toSubgroup := isCompact_iff_compactSpace.1 L.isClosed.isCompact
  refine (exists_sqrt B.odd (x.toMonoidHom.comp ((Units.coeHom A).comp η)) (fun g => by simpa using X.norm_lt x hx _ (hη g)) ?_ hf).imp
    fun η₀ h => ⟨h.1, fun a b e => eq a ▸ h.2 _ _ ?_⟩
  · rw [(IsQuotientMap.of_surjective_continuous (toCl_surjective L.toSubgroup S) (map_continuous _)).continuous_iff, Function.comp_def, funext eq]
    exact C.Mix.MixedFunctionalEquation.continuous_cyc.comp' (by fun_prop)
  · simp only [eq, C.Mix.MixedFunctionalEquation.cyc_eq, show Cheb.padicCyclotomicCharacter₂ p (toAbsoluteGalois p a) = Cheb.padicCyclotomicCharacter₂ p (toAbsoluteGalois p b) from e]

end ArtinSoluble.L.Fam.FamilyFunctionalEquation
