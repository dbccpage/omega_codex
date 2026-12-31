import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.MainTheorem.Fraction
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.ProductDefs
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Theta
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Core.Point
noncomputable section
open scoped Classical
namespace ArtinAllFields.EF.MC.Mn
open ArtinSoluble hiding eps
open ArtinSoluble.CA IsLocalRing RankInduction₂ Function
open Gal (frob wildLev Wild GPt Mat toMat)
open RingHom (ker mem_ker)
open Pat (OO)
open ArtinSoluble.L.Op (Witt)
variable {p n : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {W Λ Λ' R : Type} [CommRing Λ] [IsCNL Λ] [CommRing Λ'] [IsCNL Λ'] [CommRing R] [IsCNL R]
  {X S T : F.Lev} {B : L.Base p}

theorem sim_map [B.Over F.G] [PComplete p Λ] [PComplete p R] (f : Λ →+* R) [IsLocalHom f] {x : MatRep F.G (Fin (n + 1)) Λ} (sm : Small T x) (l : X ≤ T) {Q t j θ}
    (h : Sim (tameKer X.set Q T) θ (Xi B t j x T)) : Sim (tameKer X.set Q T) (measureRingMap f θ) (Xi B t (f.comp j) (x.map f) T) := by
  obtain ⟨b, hb, H⟩ := Xi_map B t j sm l f
  obtain ⟨u, hu, e⟩ := H T le_rfl
  have le : ArtinSoluble.L.localIn T.toCl X.set ≤ tameKer X.set Q T := iSup₂_le fun w hw => Subgroup.map_le_iff_le_comap.2 fun g hg => CoreGluing.mem_tameKer.2 fun γ t => t.triv w hw g hg
  refine (sim_equivalence _).trans ?_ ⟨u, _, hu, hb.map (glob X T), BoundaryRing₂.supp_mono (supp_glob l b) le, e⟩
  obtain ⟨u, b, hu, hb, s, rfl⟩ := h
  exact ⟨_, _, hu.map (Iwasawa.mapCoeff _ (PowerSeries.map f)), hb.map (measureRingMap f), BoundaryRing₂.supp_map s _, by rw [map_mul, map_mul, CoreGluing.MemberSystems.measureRingMap_inc]⟩

variable [CommRing W] [IsScal p W] [Algebra ℤ_[p] W] [Algebra (Witt p) W] {𝔣 : Frame W n S} {𝔫 : Sh.Num F} {θ : 𝔣.Ops 𝔫 → Λ} {θ' : 𝔣.Ops 𝔫 → Λ'}

theorem sys_eq {𝔷 : OperatorMeasure 𝔫} {Θ Θ'} (fx : IsFixedField F.G) (f : Λ' →+* Λ) [IsLocalHom f] (h' : 𝔷.IsSys 𝔣 θ' Θ') (h : 𝔷.IsSys 𝔣 θ Θ)
    (e : ∀ (c : ThetaCoefficientIndex F) c', 𝔷.X ⊔ S ≤ c.S → c.Terms c' → f (θ' (𝔷.seq 𝔣 c')) = θ (𝔷.seq 𝔣 c')) (l : 𝔷.X ⊔ S ≤ T) : measureRingMap f (Θ' T) = Θ T := CoreGluing.ext_co fun U g k => by
  obtain ⟨c, t⟩ := ThetaCoefficientIndex.exists_terms fx ⟨T, U, g, k⟩
  rw [CoreGluing.coeff_measureRingMap]
  exact (congrArg f (h' _ c l t)).trans ((e _ c l t).trans (h _ c l t).symm)

variable [Algebra (OO W) Λ] [Algebra (OO W) Λ'] [Algebra (OO W) R]

theorem comp_const (ρ : Λ →ₐ[OO W] R) : ρ.toRingHom.comp (MC.const W Λ) = MC.const W R := RingHom.ext fun _ => ρ.commutes _

theorem splits_residue {𝔨 : GlobalChoices₂ B} {𝔬 : FieldChoices 𝔨 𝔫} {κ 𝔯 χ} (h : 𝔬.Splits 𝔣 κ 𝔯 χ θ') (ne : 𝔯 ≠ ⊤) (res : Res (algebraMap (OO W) Λ'))
    (one : ∀ i g, χ i g - 1 ∈ maximalIdeal Λ') (ρ' : Λ' →ₐ[OO W] R) [IsLocalHom ρ'] (ρ : Λ →ₐ[OO W] R) (e : ∀ T, Central 𝔫 T → ρ' (θ' T) = ρ (θ T)) :
    𝔬.Splits 𝔣 κ (maximalIdeal Λ) 1 θ := by
  intro A _ _ _ _ f _ z χ' S' fin lz le sc st ch lim c sq
  obtain ⟨z', lz', le', eq⟩ := res.bridge ρ' ρ z le
  exact (eq _ _ (e _ (𝔬.central sq))).symm.trans <| h A f z' χ' S' fin lz' ((le_maximalIdeal ne).trans le')
    (fun c => (eq _ _ ((ρ'.commutes _).trans (ρ.commutes _).symm)).trans (sc c)) st ch
    (fun i s a b => ((RingHom.sub_mem_ker_iff z').1 (le' (one _ _))).trans (z'.map_one.trans (z.map_one.symm.trans (lim i s a b)))) c sq

end ArtinAllFields.EF.MC.Mn
