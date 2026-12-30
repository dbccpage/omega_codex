import Gln.ArtinConjecture.AllFields.EveryField.Companions.ParallelLocusDefs
import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.ParallelLoci.Local
import Gln.ArtinConjecture.AllFields.EveryField.Analysis.MatrixCoefficients.PatchedHomology.GaloisWeilCharacters
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Representability
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.ArcExistence.TriangularDeterminant
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.ArcExistence.NewtonMethod
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Classical Matrix PowerSeries
namespace ArtinAllFieldsProofs.ArcExistence
open IsLocalRing ArtinSoluble ArtinSoluble.CA ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.Companions₂ ArtinAllFields.EF.RankInduction₂ ArtinAllFields.EF.LocalAtP.Lo Gal
open ArtinSoluble.L MC
open ArtinAllFields.Pat (OO)
open ArtinAllFields.EF.LocalAtP (PlainUniversalRingEmpty plainDataHom uP plainSolutionIdeal Pl.uP_mem Pl.uP_mem' scaledMul)

variable {p : ℕ} [Fact p.Prime] [Fact (7 ≤ p)] {D : Setting p} {W : Type} [CommRing W] [IsScal p W]
  [Algebra ℤ_[p] W] [Algebra (L.Op.Witt p) W] [MC.Ints p W] [Fits p W] {n : ℕ} {S : D.K.Lev}

theorem wild_of_mem_V (u : D.B.PrimesAboveP D.K.K) : Gal.Wild (D.K.prime (D.B.place u.emb)) := by
  show (D.K.prime (D.B.place u.emb)).place ∈ pPlaces p
  rw [← D.K.mover_smul]
  exact ArtinSoluble.Place.smul_mem_pPlaces.2 (D.B.place_mem _)

theorem dmul_zero_assoc {R : Type} [CommRing R] (t : Fin n → R) (l : Empty → R) (x y z : Gal.Mat n R) :
    scaledMul 0 t l (scaledMul 0 t l x y) z = scaledMul 0 t l x (scaledMul 0 t l y z) := by
  simp only [LocalAtP.dmul_zero_exp_eq_omul]; exact orderMul_assoc ..

theorem dmul_zero_one_one_diag {R : Type} [CommRing R] (l : Empty → R) (i : Fin (n + 1)) :
    scaledMul 0 (0 : Fin n → R) l (1 : Gal.Mat n R) 1 i i = 1 := by
  simp [scaledMul, Matrix.one_apply, Gal.cst]
  exact Finset.prod_eq_one fun x _ => if_neg (by omega)

theorem diag_unit (a : 𝔾 p) (v : WildPrime D.K) (i : Fin (n + 1)) :
    IsUnit (scaledMul 0 (uP (OO W) D Empty n).t (uP (OO W) D Empty n).l ((uP (OO W) D Empty n).r a) ((uP (OO W) D Empty n).j v).y i i) := by
  set P := uP (OO W) D Empty n
  rw [← isUnit_map_iff (IsLocalRing.residue (PlainUniversalRingEmpty (OO W) D n))]
  have z (x) : IsLocalRing.residue (PlainUniversalRingEmpty (OO W) D n) (Ser.X (OO W) x) = 0 := (IsLocalRing.residue_eq_zero_iff _).2 (Ser.X_mem x)
  have ht : IsLocalRing.residue (PlainUniversalRingEmpty (OO W) D n) ∘ P.t = 0 := by
    funext j; exact z _
  have hr : (P.r a).map (IsLocalRing.residue (PlainUniversalRingEmpty (OO W) D n)) = 1 := by
    ext i k; simp [P, uP, LocalAtP.Pl.of, Matrix.one_apply, z, apply_ite (IsLocalRing.residue (PlainUniversalRingEmpty (OO W) D n))]
  have hj : (P.j v).y.map (IsLocalRing.residue (PlainUniversalRingEmpty (OO W) D n)) = 1 := by
    ext i k; simp [P, uP, LocalAtP.Pl.of, Sol.of, ElementCoordinate.of, Matrix.one_apply, z, apply_ite (IsLocalRing.residue (PlainUniversalRingEmpty (OO W) D n))]
  have := congrFun (congrFun (dmul_zero_map_ringHom (IsLocalRing.residue (PlainUniversalRingEmpty (OO W) D n)) P.t P.l (P.r a) (P.j v).y) i) i
  rw [ht, hr, hj, dmul_zero_one_one_diag, Matrix.map_apply] at this
  rw [this]; exact isUnit_one

theorem arc_frame [Big D W] (𝔣 : RankInduction₂.Frame W (2 * D.b) S) {B C : Type} [CommRing B] [IsCNL B] [Algebra (OO W) B]
    [IsLocalHom (algebraMap (OO W) B)] [CommRing C] (β : PlainUniversalRingEmpty (OO W) D (2 * D.b) →ₐ[OO W] B⟦X⟧) [IsLocalHom β] (φ : B →+* C)
    (α : PlainUniversalRingEmpty (OO W) D (2 * D.b) →+* C⟦X⟧) (hα : ∀ r, α r = PowerSeries.map φ (β r))
    (hs : plainSolutionIdeal (OO W) 0 D.F S ≤ RingHom.ker β)
    (hb : (RankInduction₂.blk D 0).ideal (OO W) (uP (OO W) D Empty (2 * D.b)).toLoc ≤ RingHom.ker β)
    (ht : ∀ i, PowerSeries.constantCoeff (β ((uP (OO W) D Empty (2 * D.b)).t i)) = 0)
    (hc : ∀ v g i k, ∃ b, β (((uP (OO W) D Empty (2 * D.b)).c v g).y i k) = PowerSeries.C b)
    (hd : ∀ v g i, ∃ b, β ((uP (OO W) D Empty (2 * D.b)).δ v g i) = PowerSeries.C b)
    (u : D.B.PrimesAboveP D.K.K) :
    (∀ dual i g, α (An.chars 𝔣 (plainDataHom (OO W) D _).toRingHom u dual i g) =
      PowerSeries.C (PowerSeries.constantCoeff (α (An.chars 𝔣 (plainDataHom (OO W) D _).toRingHom u dual i g)))) ∧
    ∃ J : Matrix _ _ C⟦X⟧, J.map PowerSeries.constantCoeff = 1 ∧ ∀ g : u.K.fixingSubgroup,
      J * Gal.toMat (α ∘ (uP (OO W) D Empty _).t) (cond (!An.inP u) (((uP (OO W) D Empty _).x ((D.B.loc D.K.K u.emb).toMonoidHom g)⁻¹).y.map α)ᵀ (((uP (OO W) D Empty _).x ((D.B.loc D.K.K u.emb).toMonoidHom g)).y.map α)) = (Gal.toMat (α ∘ (uP (OO W) D Empty _).t) (cond (!An.inP u) (((uP (OO W) D Empty _).x ((D.B.loc D.K.K u.emb).toMonoidHom g)⁻¹).y.map α)ᵀ (((uP (OO W) D Empty _).x ((D.B.loc D.K.K u.emb).toMonoidHom g)).y.map α))).map (PowerSeries.C ·.constantCoeff) * J := by
  have := isCompleteNoetherianLocal_powerSeries B
  have : IsLocalHom (algebraMap (OO W) B⟦X⟧) := ⟨fun o h => IsUnit.of_map (algebraMap (OO W) B) o (by
    rw [PowerSeries.algebraMap_apply, PowerSeries.isUnit_iff_constantCoeff, PowerSeries.constantCoeff_C] at h; exact h)⟩
  set w := D.B.place u.emb with hw
  set σ : 𝔾 p := D.K.mover w with hσ
  have σm : σ ∈ D.K.G := D.K.mover_mem w
  let v : WildPrime D.K := ⟨D.K.prime w, wild_of_mem_V u⟩
  have mem (g : u.K.fixingSubgroup) : σ * D.B.dec u.emb g * σ⁻¹ ∈ v.1.place.D ⊓ D.K.G := by
    obtain ⟨h1, h2⟩ := An.Find.dec_mem (F := D.K) D.B u.emb g
    refine ⟨?_, D.K.G.mul_mem (D.K.G.mul_mem σm h2) (D.K.G.inv_mem σm)⟩
    show σ * D.B.dec u.emb g * σ⁻¹ ∈ (D.K.prime w).place.D
    rw [← D.K.mover_smul]
    exact Place.conj_mem_D_smul.2 h1
  let g' (g : u.K.fixingSubgroup) : Dec v.1 := ⟨⟨σ * D.B.dec u.emb g * σ⁻¹, (mem g).2⟩, (mem g).1⟩
  have hP := (LocalAtP.Lo.std.plainSolutionIdeal_le β).1 hs
  have hdδ (v g i) : β (plainDataHom (OO W) D (2 * D.b) ((uT (OO W) D.K _).δ v g i)) = β ((uP (OO W) D Empty (2 * D.b)).δ v g i) :=
    congrArg (β ·) (congrArg (·.δ v g i) (Dat.map_hom (O := OO W) (Rep.dat_mem (P := (uP (OO W) D Empty (2 * D.b)).toSol) fun a => Pl.uP_mem' (.inl a))))
  have hdη (v i) : β (plainDataHom (OO W) D (2 * D.b) ((uT (OO W) D.K _).η v i)) = β ((uP (OO W) D Empty (2 * D.b)).η v i) :=
    congrArg (β ·) (congrArg (·.η v i) (Dat.map_hom (O := OO W) (Rep.dat_mem (P := (uP (OO W) D Empty (2 * D.b)).toSol) fun a => Pl.uP_mem' (.inl a))))
  have hrel : rel₀ (OO W) (2 * D.b) S ≤ RingHom.ker (β.comp (plainDataHom (OO W) D (2 * D.b))) := by
    refine (rel₀_le_ker _).2 ⟨fun v i => ?_, fun v hv i => ?_⟩
    · simp only [AlgHom.comp_apply, hdδ]
      exact ⟨fun g h => hP.δ_mul v g h i, hP.δ_cont v i, fun g h => hP.δ_tors v g i h⟩
    · simp only [AlgHom.comp_apply, hdη]
      exact congrFun (hP.η_zero v hv) i
  have hloc (g : u.K.fixingSubgroup) : S.loc w (D.B.dec u.emb g) = S.loc v.1.place (g' g).1 := by
    show _ = S.loc (D.K.prime w).place (σ * D.B.dec u.emb g * σ⁻¹)
    rw [← D.K.mover_smul w, S.loc_smul σm]
  constructor
  · intro dual i g
    set i' := if An.inP u = dual then i.rev else i
    set s := cond dual g⁻¹ g
    have e : β (An.chars 𝔣 (plainDataHom (OO W) D _).toRingHom u dual i g) = β ((uP (OO W) D Empty (2 * D.b)).δ v (g' s) i') := by
      rw [← hdδ]
      have := hrel (𝔣.δ v (g' s) i')
      rw [RingHom.mem_ker, map_sub, sub_eq_zero, AlgHom.comp_apply, AlgHom.comp_apply, ← hloc] at this
      exact this
    obtain ⟨b, hb'⟩ := hd v (g' s) i'
    rw [hα]
    erw [e, hb']
    simp
  · have hx (a : D.K.G) : ((uP (OO W) D Empty (2 * D.b)).x a).y.map β = ((uP (OO W) D Empty (2 * D.b)).r a).map β :=
      congrArg El.y (hP.x a)
    let ψ : B⟦X⟧ →+* C⟦X⟧ := PowerSeries.map φ
    let P := uP (OO W) D Empty (2 * D.b)
    let jb : Gal.Mat (2 * D.b) B⟦X⟧ := scaledMul 0 (β ∘ P.t) (β ∘ P.l) ((P.r σ⁻¹).map β) ((P.j v).y.map β)
    have hmul {a b : 𝔾 p} (ha : a ∈ D.K.G) (hb : b ∈ D.K.G) :
        (P.r (a * b)).map β = scaledMul 0 (β ∘ P.t) (β ∘ P.l) ((P.r a).map β) ((P.r b).map β) := by
      have := hP.mul a (D.K_le_F ha) b (D.K_le_F hb)
      rw [LocalAtP.star, if_pos (D.K.le ha)] at this
      exact this
    have frame (g : u.K.fixingSubgroup) : scaledMul 0 (β ∘ P.t) (β ∘ P.l) ((P.r (D.B.dec u.emb g)).map β) jb
        = scaledMul 0 (β ∘ P.t) (β ∘ P.l) jb ((P.c v (g' g)).y.map β) := by
      have h2 := (An.Find.dec_mem (F := D.K) D.B u.emb g).2
      have f : scaledMul 0 (β ∘ P.t) (β ∘ P.l) ((P.r (σ * D.B.dec u.emb g * σ⁻¹)).map β) ((P.j v).y.map β)
          = scaledMul 0 (β ∘ P.t) (β ∘ P.l) ((P.j v).y.map β) ((P.c v (g' g)).y.map β) := hP.frame v (g' g)
      simp only [jb]
      rw [← dmul_zero_assoc, ← hmul h2 (inv_mem σm), dmul_zero_assoc, ← f, ← dmul_zero_assoc, ← hmul (inv_mem σm) (mem g).2]
      congr 3
      group
    have hβα (r) : ψ (β r) = α r := (hα r).symm
    refine j_clause (b := An.inP u) (α ∘ P.t) (α ∘ P.l) (fun g => (P.x ((D.B.loc D.K.K u.emb).toMonoidHom g)).y.map α)
      (fun g => ((P.c v (g' g)).y.map β).map ψ) (jb.map ψ) (fun g => ?_) (fun g i k h => ?_) (fun g => ?_) ?_ |>.imp fun J hJ => ⟨hJ.1, fun g => ?_⟩
    · have := congrArg (fun M => M.map ψ) (frame g)
      simp only [dmul_zero_map_ringHom] at this
      have ex : (P.x ((D.B.loc D.K.K u.emb).toMonoidHom g)).y.map α = ((P.r (D.B.dec u.emb g)).map β).map ψ := by
        have e1 := congrArg (fun M => M.map ψ) (hx ((D.B.loc D.K.K u.emb).toMonoidHom g))
        simp only [Matrix.map_map] at e1 ⊢
        rw [show ⇑α = ψ ∘ β from funext fun r => hα r]
        exact e1
      rw [ex, show α ∘ P.t = ψ ∘ (β ∘ P.t) from funext fun _ => hα _, show α ∘ P.l = ψ ∘ (β ∘ P.l) from funext fun a => a.elim]
      exact this
    · have : Gal.up v.1 = An.inP u := An.Find.up_eq u
      simp only [Matrix.map_apply]
      rw [show β ((P.c v (g' g)).y i k) = 0 from hb (Ideal.subset_span (.tri v (g' g) i k (by rw [this]; exact h))), map_zero]
    · ext1 i k
      obtain ⟨b, e⟩ := hc v (g' g) i k
      simp [P, e, ψ]
    · have hu i : IsUnit (PowerSeries.constantCoeff (jb.map ψ i i)) := by
        have k : jb = (scaledMul 0 P.t P.l (P.r σ⁻¹) (P.j v).y).map β.toRingHom := (dmul_zero_map_ringHom β.toRingHom _ _ _ _).symm
        rw [k]
        exact (((diag_unit σ⁻¹ v i).map β.toRingHom).map ψ).map PowerSeries.constantCoeff
      have ht' i : PowerSeries.constantCoeff ((α ∘ P.t) i) = 0 := by
        show PowerSeries.constantCoeff (α (P.t i)) = 0
        rw [hα, ← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map, PowerSeries.coeff_zero_eq_constantCoeff_apply, ht, map_zero]
      cases An.inP u
      · exact isUnit_det_upMat _ ht' _ (IsUnit.prod_univ_iff.2 hu)
      · exact isUnit_det_toMat _ ht' _ (IsUnit.prod_univ_iff.2 hu)
    · have := hJ.2 g
      rwa [map_inv] at this

end ArtinAllFieldsProofs.ArcExistence
