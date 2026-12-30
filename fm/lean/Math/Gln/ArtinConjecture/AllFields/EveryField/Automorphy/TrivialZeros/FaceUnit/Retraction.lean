import Gln.ArtinConjecture.AllFields.EveryField.Companions.ParallelLocusDefs
import Gln.ArtinConjecture.AllFields.EveryField.Analysis.MatrixCoefficients.BoundedChains.WildIdeles
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Propagation.Theta.FaceUnit
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFields.EF.LocalAtP.TrivialZeros₂.FaceUnit₂
open ArtinSoluble ArtinSoluble.L ArtinAllFields.EF.MC
section
open _root_.ArtinAllFields.EF.Companions₂
open scoped ArtinAllFields.EF.An
variable {p : ℕ} [Fact p.Prime] [Fact (7 ≤ p)] {E : ImagQuad p} {B : L.Base p} {F : Fld E} [B.Over F.G] {u : B.PrimesAboveP F.K} {𝒯 : EF.Companions₂.Torus u.K} {X T : F.Lev}

theorem cl_loc (v : B.PrimesAboveP F.K) (g) : cl F.G T.set (B.dec v.emb g.1) = T.toCl (B.loc F.K v.emb g) :=
  cl_coe (B.loc F.K v.emb g)

theorem φ_away (r : Retr 𝒯 X T) {v : B.PrimesAboveP F.K} (h : v ≠ u) (g : F.G) (m : (g : 𝔾 p) ∈ (B.place v.emb).D) : r.φ (T.toCl g) = 1 := by
  refine r.away.triv _ ⟨X.isLevel.pPlaces_subset (B.place_mem _), fun k => h ?_⟩ g m
  simpa using ((B.pr_eq_iff_place_mem_prime (L := F.K)).2 k).symm

theorem isAt (r : Retr 𝒯 X T) : 𝒯.an.IsGlobalTwistAt T r.φ where
  here w := by
    rw [cl_loc, r.here]
    exact ((congrArg (fun q : _ →ₜ* 𝒯.G => q (Blk.recip w)) 𝒯.π₀).trans (𝒯.π_recip w)).symm
  away v h g m := by
    rw [show g = ((⟨g, m.2⟩ : F.G) : 𝔾 p) from rfl, cl_coe]
    exact φ_away r h _ (Place.I_le_D _ m.1)

end

variable {p : ℕ} [Fact p.Prime] [Fact (7 ≤ p)] {D : Setting p} {X T : D.K.Lev} {𝔫 : Sh.Num D.K} {𝔨 : GlobalChoices₂ D.B} {v : D.B.PrimesAboveP D.K.K} {𝒯 : EF.Companions₂.Torus v.K}

theorem phi_inc (𝔬 : FieldChoices 𝔨 𝔫) (r : EF.Companions₂.Retr 𝒯 X T) (z : (v.K)ˣ) :
    letI := 𝔬.alg; r.φ (T.art (𝔫.toH T (𝔬.𝔰.X.inc v z))) = 𝒯.an.S.π z := by
  let _ := 𝔬.alg
  have c : An.BlockExistence.IsCompletionAt (𝔬.𝔰.X.π v) (𝔬.𝔰.X.pl v) := by
    convert An.BlockExistence.IsCompletionAt.of_equiv (𝔬.𝔰.X.iso v) (𝔬.𝔰.X.homeo v).continuous using 1
    exact RingHom.ext fun x => 𝔬.𝔰.X.π_eq v x
  obtain ⟨-, -, hz⟩ := An.Core.frame_spec (B := D.B) 𝔬.𝔰.X c (𝔬.π_eq v) (𝔬.π_eq v)
  obtain ⟨e, pt, P, w⟩ := hz z
  exact An.Core.art_toH_eq_of_isWeil 𝔫 (isAt r) c e pt w

omit [Fact (7 ≤ p)] in
theorem part_one_of_ne {a : (Z.K.Af 𝔫.K)ˣ} {w : Z.K.Pl 𝔫.K} {P : QPlace} (n : Sh.FieldType₂.under 𝔫.fld P ≠ w) (h1 : Cx.part {Sh.FieldType₂.under 𝔫.fld P} a = a)
    (pt : Cx.part {w} a = a) : a = 1 := by
  rw [← h1, ← pt, Cx.part_part, Set.singleton_inter_of_notMem (s := {w}) n]
  exact Units.ext (Z.K.Ad.ev_ext fun _ => by rw [Cx.Lc.ev_part]; simp)

theorem phi_inc_away (𝔬 : FieldChoices 𝔨 𝔫) (r : EF.Companions₂.Retr 𝒯 X T) {v' : D.B.PrimesAboveP D.K.K} (hv : v' ≠ v) (z : (v'.K)ˣ) (hz : ‖(z : v'.K)‖ = 1) :
    letI := 𝔬.alg; r.φ (T.art (𝔫.toH T (𝔬.𝔰.X.inc v' z))) = 1 := by
  let _ := 𝔬.alg
  have c : An.BlockExistence.IsCompletionAt (𝔬.𝔰.X.π v') (𝔬.𝔰.X.pl v') := by
    convert An.BlockExistence.IsCompletionAt.of_equiv (𝔬.𝔰.X.iso v') (𝔬.𝔰.X.homeo v').continuous using 1
    exact RingHom.ext fun x => 𝔬.𝔰.X.π_eq v' x
  obtain ⟨-, -, hz'⟩ := An.Core.frame_spec (B := D.B) 𝔬.𝔰.X c (𝔬.π_eq v') (𝔬.π_eq v')
  obtain ⟨e, pt, P, w⟩ := hz' z
  obtain n | h := ne_or_eq (Sh.FieldType₂.under 𝔫.fld P) (𝔬.𝔰.X.pl v')
  · have h1 := part_one_of_ne (𝔫 := 𝔫) (a := 𝔬.𝔰.X.inc v' z) n w.1 pt
    erw [h1]
    show r.φ (T.art (𝔫.toH T 1)) = 1
    simp only [map_one]
  rw [An.Core.weil_cl 𝔫 w (by rw [h]; exact c.wild p)]
  have conj (s : PadicAbsoluteGaloisGroup₂ p) : cl D.K.G T.set (ofAbsGaloisRat p (D.B.toZ.loc (toAbsoluteGalois p v'.emb) s)) = cl D.K.G T.set (D.B.dec v'.emb s) := by
    obtain ⟨g, e, -⟩ := D.B.dec₀_spec s
    rw [← ArtinSoluble.System.cl_conj (g := (ofAbsGaloisRat p (toAbsoluteGalois p v'.emb))⁻¹ * v'.emb) ((An.BlockExistence.mem_G 𝔫).2 (by simp)) (D.B.dec v'.emb s), L.Op.CentralCharacterReciprocity.loc_eq, D.B.dec_apply, e]
    simp [mul_assoc]
  rw [conj]
  exact (isAt r).away v' hv _ ⟨(D.B.dec_mem_I).2 (L.hasDeg_artinMap (by simp [hz])), (D.B.loc D.K.K v'.emb (L.art v'.K z)).2⟩

omit [Fact (7 ≤ p)] in
theorem mapH_toH (x) : (Gal.wildLev D.K).mapH T le_rfl (𝔫.toH _ x) = 𝔫.toH T x := by
  rw [Sh.FixedFieldPlaces.wildPartLimit_apply, Sh.Num.map_lim_eq_lim_part, Sh.FixedFieldPlaces.wildPartLimit_apply]
  congr 1
  funext m
  rw [Cx.part_part, Set.inter_eq_right.2 ((𝔫.isLev _ m).wild)]

theorem phi_cen (𝔬 : FieldChoices 𝔨 𝔫) (r : EF.Companions₂.Retr 𝒯 X T) (y : D.B.PrimesAboveP D.K.K → (Loc.Z2 p)ˣ) :
    letI := 𝔬.alg; r.φ (T.art (𝔫.toH T (𝔬.𝔰.cen y))) = 𝒯.an.S.π ((y v).map (Vec.ofUnramifiedQuadraticIntegers (𝔬.M v)).toMonoidHom) := by
  let _ := 𝔬.alg
  simp only [EF.Op.Stage.cen]
  erw [map_prod (𝔫.toH T)]
  rw [map_prod, map_prod]
  refine (Finset.prod_eq_single v ?_ ?_).trans (phi_inc 𝔬 r _)
  · intro v' _ hv
    exact phi_inc_away 𝔬 r hv ((y v').map (Vec.ofUnramifiedQuadraticIntegers (𝔬.M v')).toMonoidHom) (Vec.FarTwistSite.norm_ofUnramifiedQuadraticIntegers (𝔬.M v') (y v'))
  · simp

theorem phi_pos (𝔬 : FieldChoices 𝔨 𝔫) (r : EF.Companions₂.Retr 𝒯 X T) (a b : ℕ) (z : D.B.PrimesAboveP D.K.K → (Loc.Z2 p)ˣ × (Loc.Z2 p)ˣ) :
    r.φ (T.art ((Gal.wildLev D.K).mapH T le_rfl ((MC.MainConjecturePropagation.ThetaPropagation.pos 𝔬 z).1 ^ (a + 1) * (MC.MainConjecturePropagation.ThetaPropagation.pos 𝔬 z).2 ^ (b + 1)))) =
      (𝒯.an.S.π ((z v).1.map (Vec.ofUnramifiedQuadraticIntegers (𝔬.M v)).toMonoidHom) ^ (a + 1) * 𝒯.an.S.π ((z v).2.map (Vec.ofUnramifiedQuadraticIntegers (𝔬.M v)).toMonoidHom) ^ (b + 1))⁻¹ := by
  let _ := 𝔬.alg
  simp only [MC.MainConjecturePropagation.ThetaPropagation.pos, MC.FieldChoices.blockCentres, Prod.fst_inv, Prod.snd_inv]
  simp only [map_mul, map_pow, map_inv]
  erw [mapH_toH, mapH_toH, phi_cen 𝔬 r, phi_cen 𝔬 r]
  rw [mul_inv, inv_pow, inv_pow]
  rfl

end ArtinAllFields.EF.LocalAtP.TrivialZeros₂.FaceUnit₂
