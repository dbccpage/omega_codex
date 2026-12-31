import Gln.ArtinConjecture.AllFields.EveryField.Compressions.ThinPolynomials.CompressionIndependence
import Gln.ArtinConjecture.AllFields.EveryField.Compressions.ThinPolynomials.Hartogs
import Gln.ArtinConjecture.AllFields.EveryField.Compressions.ThinPolynomials.CommonDenominator
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.GaloisRibbon
noncomputable section
namespace ArtinAllFields.EF.Rat.ThinPolynomials
open ArtinSoluble ArtinSoluble.CA Gal RankInduction₂ LocalAtP Filter IsLocalRing
open Pat (OO)
variable {p : ℕ} [Fact p.Prime] {W : Type} [CommRing W] [IsScal p W] [Algebra ℤ_[p] W] {D : Setting p} {A : D.Cls} {X : Ctx W A} {n b m : ℕ} {S : D.K.Lev}
variable {U R R' : Type} [CommRing U] [CommRing R] [CommRing R'] {y : 𝕋 (OO W) D.K n →+* R} {val : X.Ops n S → R} {𝔥 𝔥' : Ideal (𝕋 (OO W) D.K n)}

open CategoryTheory in
theorem HartogsFormExtension.finite {𝔣 : Frame W n S} {𝔫 : Sh.Num D.K} {τ : 𝔣.Tower 𝔫} {val} {c} (dp : S.IsDeep) (fin : 𝔫.IsFin 𝔣.y.st (p ^ c) τ) (h : 𝔣.Has τ y val) (un : IsUnit (y p)) :
    ∃ (k : ℕ) (α : Fin k → 𝔣.Ops 𝔫 → 𝔣.Ops 𝔫 → R), ∀ T, ∃ t : Fin k → 𝕋 (OO W) D.K n, ∀ F F', val (F * T * F') = ∑ i, y (t i) * α i F F' := by
  obtain ⟨r, B⟩ := fin.betti (𝒜 := ⊥) (x := 𝔣.x) (𝔣.small.ok dp fun u => IsScal.p_mem (O := W) (by simpa using u.map MvPowerSeries.constantCoeff)) (ThetaCoefficients.isAE_comp_lim 𝔣.ι) (.inl rfl)
  obtain ⟨e, nat⟩ : ∃ e : 𝔣.cx τ y ≅ (ArtinAllFields.OperatorCalculus.tens y).cx.obj ((𝔫.cx S 𝔣.x ⊥).obj ((𝔫.sharp 𝔣.y.st).obj τ)),
      ∀ T, ∃ f, 𝔣.op τ y T ≫ e.hom = e.hom ≫ (ArtinAllFields.OperatorCalculus.tens _).cx.map f := by
    obtain ⟨i⟩ := Sh.nonempty_patF_comp_tens_iso 𝔣.x y
    exact ⟨i.symm.app _, fun T => ⟨(𝔫.op _ ⊥ T).app _, i.inv.naturality _⟩⟩
  obtain ⟨v, hv⟩ := h.2
  obtain ⟨k, α, H⟩ := HartogsFormExtension.exists_coefs B (by rw [Nat.cast_pow, y.map_pow]; exact un.pow c) e nat v
  exact ⟨k, α, fun T => (H T).imp fun t H F F' => by rw [← hv, ThetaCoefficients.op_mul, ThetaCoefficients.op_mul, H]⟩

theorem Reads.finite [IsLocalRing R] (L : IsHighLevel X n b S) (r : Reads X b y val) : ∃ (k : ℕ) (α : Fin k → X.Ops n S → X.Ops n S → R),
    ∀ T, ∃ t : Fin k → 𝕋 (OO W) D.K n, ∀ F F', val (F * T * F') = ∑ i, y (t i) * α i F F' := by
  obtain ⟨c, fin⟩ := X.𝔱.isFin L.deep L.fits (X.𝔱.crit n b S) (.tail _ (.head _))
  obtain ⟨_, -, h⟩ := r.on_
  exact HartogsFormExtension.finite L.deep fin h.has (not_not.1 r.reg.char)

theorem HartogsFormExtension.regular (L : IsHighLevel X n b S) (pos : 0 < m) {𝔭} {g : X.Poly n S} (s : Site X b S 𝔭) (un : X.UnitAt b 𝔭 g) (γ : X.Gen n b m S)
    (sl : IsRankOneElement (lin X γ.val) (mp γ.x g)) (T) : ∃ a, ∃ u ∉ overK 𝔭, γ.x u * form (lin X γ.val) (mp γ.x g) (mp γ.x T) = γ.x a := by
  obtain ⟨r, pt, ke⟩ := L.gen γ
  obtain ⟨α, β, hβ, H⟩ := transfer L (plainDataHom (OO W) D n).toRingHom L.ribbonData.1.prime (by rw [← γ.pt, Ideal.comap_comap, pt]; exact L.pure_gen) r γ.pt.le ke.ge sl (.inl γ.pt) T
  have G := L.loc.ribbon L.unob L.fits
  rw [← show (plainToLadder (OO W) D n).toRingHom (uP _ D Empty _).w = (uS _ D.K _).w from congrArg (·.w) (JetLifting.map_plainToLadder (O := OO W) (D := D) (n := n))] at G
  refine (hartogs (α := α) (m := m) L.ribbonData.1 G rfl (fun m => (L.ribbonData.2 m).2.1.le) s.reg s.flat hβ fun 𝔯 pr ge le c => ?_).imp fun a => .imp fun u => .imp_right fun k => ?_
  · obtain ⟨𝔮, N, rfl, pu⟩ := s.pure 𝔯 pr ge le c
    obtain ⟨R, _, _, z, val, pt, ke, co, reg⟩ := pu m pos
    have r : Reads X b ((z.comp (plainToLadder (OO W) D n).toRingHom).comp (plainDataHom (OO W) D n).toRingHom) val := by
      rw [RingHom.comp_assoc, show (plainToLadder (OO W) D n).toRingHom.comp (plainDataHom (OO W) D n).toRingHom = (RankInduction₂.data (OO W) D.K n).toRingHom from RingHom.ext plainToLadder_dataP]
      exact L.reads co (by rw [← Ideal.comap_comap, pt]; rfl)
    have pt' : (maximalIdeal R).comap (z.comp (plainToLadder (OO W) D n).toRingHom) = X.PlainLocus n b S := by rw [← Ideal.comap_comap, pt]; rfl
    obtain ⟨sl, e⟩ := H R _ val r pt'.le (by rw [γ.ker, ← RingHom.comap_ker, ke]; exact (L.ribbonData.2 m).2.1.le)
    obtain ⟨u, -, v, hv, k⟩ := (unitAt_iff L r pt').1 un
    refine ⟨𝔮, N.prime, N.ge, rfl, ?_, ?_⟩
    · rw [show (plainToLadder (OO W) D n).toRingHom (uP _ D Empty _).w = (uS _ D.K _).w from congrArg (·.w) (JetLifting.map_plainToLadder (O := OO W) (D := D) (n := n))]
      exact s.up 𝔮 N le
    · rw [← ke]
      exact HartogsFormExtension.form_regular (v := fun T : X.polys n S => val T.1) N.prime (pt.le.trans N.ge) (r.isCoef L) (fun T => reg T.1 T.2) (fun h => hv (le h)) k sl e
  · rw [← γ.ker, RingHom.sub_mem_ker_iff, γ.x.map_mul, γ.x.map_mul, ← (H _ γ.x γ.val r γ.pt.le le_rfl).2, mul_comm (γ.x β), ← mul_assoc] at k
    exact (not_not.1 fun h => hβ (γ.pt.le h) : IsUnit (γ.x β)).mul_left_inj.1 k

theorem exists_form (L : IsHighLevel X n b S) (pos : 0 < m) {𝔭} {g : X.Poly n S} (s : Site X b S 𝔭) (t : X.IsThin b m 𝔭 g) : ∃ a, X.IsForm b m 𝔭 g a := by
  obtain ⟨γ⟩ := L.nonempty pos
  have r := (L.gen γ).1
  have sl := ((isThin_iff L s.reg.le).1 t).2 γ
  obtain ⟨k, α, H⟩ := r.finite L
  choose c H using H
  obtain ⟨u, hu, h⟩ := HartogsFormExtension.form_denom (v := fun T : X.polys n S => γ.val T.1) (x := γ.x) (𝔮 := overK 𝔭) (L.ribbonData.2 m).1 ((le_sat L.ribbonData.1.prime).trans γ.ker.ge) (s.prime.comap _)
    (fun i F F' => α i F.1 F'.1) (fun T i => plainDataHom (OO W) D n (c T.1 i)) (fun T F F' => H T.1 F.1 F'.1) (HartogsFormExtension.regular L pos s t.unit γ sl)
  obtain ⟨a, h⟩ : ∃ a : X.OperatorForm n S, ∀ T : X.polys n S, γ.x u * form (lin X γ.val) (mp γ.x g) (.single T 1) = γ.x (a T.1) := by
    choose! a h using fun T m => h ⟨T, m⟩
    exact ⟨a, fun T => h T.1 T.2⟩
  have o : γ.x u = γ.x (a 1) := by have := h 1; rwa [← MonoidAlgebra.one_def, form_one (sl.sq (r.isCoef L)), mul_one] at this
  refine ⟨a, (isForm_iff L s.reg.le).2 ⟨t, fun m => hu ?_, fun γ' T => ?_⟩⟩
  · exact (Submodule.sub_mem_iff_left _ m).1 (s.reg.le (γ.pt.le (Ideal.ker_le_comap γ.x ((RingHom.sub_mem_ker_iff γ.x).2 o))))
  · have := (slim_of_faithful_generic_compression L r γ.pt γ.ker sl le_rfl γ').2 (.single T 1) (a T.1) (a 1)
    rw [mp_single, mp_single, γ.x.map_one, γ'.x.map_one, ← o] at this
    exact this (h T)

end ArtinAllFields.EF.Rat.ThinPolynomials
