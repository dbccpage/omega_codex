import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalGlobalUnramified.Hypotheses
import Gln.Functoriality.SmallRank.LinearAlgebra.CharacteristicPolynomial.CayleyHamiltonRankFour
import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalGlobalTorsion.FrobeniusDensity
import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalGlobalTorsion.Statements
section

open CharactersWithLocalConditions LocalLiftingRing IsLocalRing Polynomial NumberField
open AutomorphyLiftingStatement hiding Pl
open scoped Matrix Classical
open UnitaryLift (cP)
open TameTaylorWilesSystems (Pl Fv)

noncomputable section
namespace LocalGlobalTorsion.T.UnramifiedFrobeniusForm
open LocalGlobalTorsion.T.TwistedTraceFamily
variable {l : ℕ} [Fact l.Prime] {ι : Ql l ≃+* ℂ} {E E' : Cf l} {F : Fld} [NumberField F] [IsCMField F]
  {D : PGL2HeckeData F E} {ρb : Rep 2 (kl l)} {ab : Pl F → kl l} {c : Pc D E'} {w₀ : Pl F} {X : Finset (Pl F)}

theorem run_mono {A I : Type} [CommRing A] {fr : I → G} {a b : I → A} {s s' : Set I} {θ θ' : G → Aˣ} {t : G → A}
    (h : Run (Gal F) fr a b s θ θ' t) (hs : s' ⊆ s) : Run (Gal F) fr a b s' θ θ' t :=
  ⟨h.lθ, h.lθ', h.lt, fun i hi => h.eq i (hs hi)⟩

theorem dense_family_of_subset {I : Type} {fr : I → G} {s s' : Set I} (h : Dns (Gal F) fr s) (hs : s ⊆ s')
    (h' : ∀ i ∈ s', fr i ∈ Gal F) : Dns (Gal F) fr s' :=
  ⟨h', h.2.trans (closure_mono (Set.image_mono hs))⟩

theorem good_mem {Z : Finset (Pl F)} {i : GeometricFrobeniusDensity.Index F} (h : i ∈ GeometricFrobeniusDensity.good D Z) : GeometricFrobeniusDensity.indexFrobenius i ∈ Gal F :=
  GeometricFrobeniusDensity.indexFrobenius_mem_gal h

theorem good_mono {Z Z' : Finset (Pl F)} (h : Z ⊆ Z') : GeometricFrobeniusDensity.good D Z' ⊆ GeometricFrobeniusDensity.good D Z :=
  fun _ hi => ⟨fun hm => hi.1 (Finset.union_subset_union (le_refl _) h hm), hi.2⟩

theorem exE (H : Hyp) {T : CompleteNoetherianLocalAlgebra E'} (fin : Finite T.R) : ∃ e : G → T.Rˣ, IsHom (Gal F) e ∧ IsInvSqCyclotomic E' e := by
  obtain ⟨hu, hmul, -⟩ := H.eps l E' T (Gal F) fin
  let u : G → T.Rˣ := fun g => Units.map (algebraMap (OE E') T.R).toMonoidHom (hu g).unit
  have uv : ∀ g, (u g : T.R) = algebraMap (OE E') T.R (PolarisedDeformation.integralCyclotomicChar E' g) := fun g => rfl
  refine ⟨fun g => (u g)⁻¹ ^ 2, fun a _ b _ => ?_, fun g => ?_⟩
  · have : u (a * b) = u a * u b := Units.ext (by simp only [Units.val_mul, uv, hmul, map_mul])
    show (u (a * b))⁻¹ ^ 2 = (u a)⁻¹ ^ 2 * (u b)⁻¹ ^ 2
    rw [this, mul_inv, mul_pow]
  · simp only [Units.val_pow_eq_pow_val, ← uv]
    rw [← mul_pow, Units.inv_mul, one_pow]

theorem runInv (H : Hyp) (hP : UnramifiedPieceHypotheses ι ρb ab c w₀ X) {θ : RC F (OE E')} {R : Finset (Pl F)} (hA : Adm c X θ R)
    {Θ : G → c.T.Rˣ} {J : Type} {r : J → Rep 4 (Ol l)} {σ : J → D.S →+* Ol l} {t : G → c.T.R}
    (hG : GaloisFamily ι c w₀ X θ R Θ r σ t) {s : G} (hs : s ∈ Gal (PolarisedDeformation.kp F)) (hs' : s ∉ Gal F) {e : G → c.T.Rˣ}
    (he : IsHom (Gal F) e) (hm : IsInvSqCyclotomic E' e) (S : Set (Pl F))
    (hS : ∀ v ∈ S, v ∉ D.Y ∪ X ∪ R ∧ v ∉ UnitaryTraceFormula.ovP F l ∧ cP (E := F) v ∉ UnitaryTraceFormula.ovP F l ∧ cP (E := F) v ≠ v) :
    IsRightInvariantOn (Gal F) (Nin F S) Θ ∧ IsRightInvariantOn (Gal F) (Nin F S) (cjT s Θ e) ∧ IsRightInvariantOn (Gal F) (Nin F S) t := by
  have key : ∀ v ∈ S, ∀ P, TameTaylorWilesSystems.Ov v P → ∀ n ∈ Ine P ⊓ Gal F, Θ n = 1 ∧ cjT s Θ e n = 1 := by
    intro v hv P hO n hn
    obtain ⟨h1, h2, h3, h4⟩ := hS v hv
    have hvR : v ∉ R := fun h => h1 (Finset.mem_union_right _ h)
    have hvX : v ∉ X := fun h => h1 (Finset.mem_union_left _ (Finset.mem_union_right _ h))
    have hcR : cP (E := F) v ∉ R := fun h => hvR (by simpa [cpp] using (hA.cj _ h).1)
    obtain ⟨k1, k2, -, k4⟩ := H.inert l ι E E' F D ρb ab c w₀ X θ Θ s e v P n hP hG.art hs hs' he hm hvX h2 h3 h4 hO hn
    refine ⟨Units.ext ?_, k4 (hA.unr _ hcR)⟩
    rw [k2, hA.unr v hvR _ k1]
    simp
  refine ⟨invariant_of_hom_trivial_on_inertia S Θ hG.art.1 fun v hv P hO n hn => (key v hv P hO n hn).1,
    invariant_of_hom_trivial_on_inertia S _ (isHom_conjugateTwist_gal H.conj hs hs' hG.art.1 he) fun v hv P hO n hn => (key v hv P hO n hn).2,
    invariant_of_inertia_generators S t fun v hv P hO n hn g hg => ?_⟩
  exact H.traceInertiaInvariance₃ l ι E E' F D ρb ab c w₀ X θ R Θ J r σ t v P n g hP hG (hS v hv).1 (hS v hv).2.1 (hS v hv).2.2.1 hO hn hg

theorem unitDet (H : Hyp) (hP : UnramifiedPieceHypotheses ι ρb ab c w₀ X) {θ : RC F (OE E')} {R : Finset (Pl F)} (hA : Adm c X θ R)
    {q : Pl F} (hq : q ∈ R) (hr : ¬ θ.Unr q) (hr' : θ.Unr (cP (E := F) q))
    {Θ₀ Θ₁ : G → c.T.Rˣ} (h0 : IsArtinGaloisCharacter F Θ₀ (c.eta θ)) (h1 : IsArtinGaloisCharacter F Θ₁ (c.eta θ.sq)) {s : G} (hs : s ∈ Gal (PolarisedDeformation.kp F))
    (hs' : s ∉ Gal F) {e : G → c.T.Rˣ} (he : IsHom (Gal F) e) (hm : IsInvSqCyclotomic E' e) :
    ∀ g ∈ Gal F, ∃ n ∈ Nin F R, IsUnit (((Θ₀ (g * n) * cjT s Θ₁ e (g * n) : c.T.Rˣ) : c.T.R) -
      ((Θ₁ (g * n) * cjT s Θ₀ e (g * n) : c.T.Rˣ) : c.T.R)) := by
  obtain ⟨hcR, hc, hl, hqX⟩ := hA.cj q hq
  have hcl : cP (E := F) q ∉ UnitaryTraceFormula.ovP F l := (hA.cj _ hcR).2.2.1
  obtain ⟨P, τ, N, ζ, hO, hτ, hN1, hN2, hpr, hval⟩ := H.ram l E' F θ q hA.ord hr hl
  obtain ⟨k1, v0, -, c0⟩ := H.inert l ι E E' F D ρb ab c w₀ X θ Θ₀ s e q P τ hP h0 hs hs' he hm hqX hl hcl hc hO hτ
  obtain ⟨-, v1, -, c1⟩ := H.inert l ι E E' F D ρb ab c w₀ X θ.sq Θ₁ s e q P τ hP h1 hs hs' he hm hqX hl hcl hc hO hτ
  rw [sq_loc] at v1
  have c0 := c0 hr'
  have c1 := c1 (sq_unr hr')
  have hT0 := isHom_conjugateTwist_gal H.conj hs hs' h0.1 he
  have hT1 := isHom_conjugateTwist_gal H.conj hs hs' h1.1 he
  set z : c.T.R := algebraMap (OE E') c.T.R ζ with hz
  have zv0 : (Θ₀ τ : c.T.R) = z := by rw [v0, hval]
  have zv1 : (Θ₁ τ : c.T.R) = z ^ 2 := by rw [v1]; simp [Units.val_pow_eq_pow_val, hval, hz]
  have zu : IsUnit (z - 1) := by
    have := (RankFourTraceIdentities.unit_root (E := E') hpr hN1 hN2).map (algebraMap (OE E') c.T.R)
    simpa [hz] using this
  have zz : IsUnit z := (hpr.isUnit (by omega)).map _
  intro g hg
  set A : c.T.R := (Θ₀ g : c.T.R) * (cjT s Θ₁ e g : c.T.R)
  set B : c.T.R := (Θ₁ g : c.T.R) * (cjT s Θ₀ e g : c.T.R)
  have hB : IsUnit B := (Units.isUnit _).mul (Units.isUnit _)
  by_cases hu : IsUnit (A - B)
  · exact ⟨1, one_mem _, by simpa [A, B] using hu⟩
  · refine ⟨τ, gen_mem hq hO hτ, ?_⟩
    have e1 : (((Θ₀ (g * τ) * cjT s Θ₁ e (g * τ) : c.T.Rˣ) : c.T.R) -
        ((Θ₁ (g * τ) * cjT s Θ₀ e (g * τ) : c.T.Rˣ) : c.T.R)) = z * (A - z * B) := by
      rw [h0.1 g hg τ hτ.2, h1.1 g hg τ hτ.2, hT0 g hg τ hτ.2, hT1 g hg τ hτ.2, c0, c1]
      simp only [Units.val_mul, Units.val_one, zv0, zv1, A, B]
      ring
    rw [e1]
    refine zz.mul ?_
    by_contra hv
    have m1 : A - B ∈ maximalIdeal c.T.R := hu
    have m2 : A - z * B ∈ maximalIdeal c.T.R := hv
    have m3 : (z - 1) * B ∈ maximalIdeal c.T.R := by
      have := (maximalIdeal c.T.R).sub_mem m1 m2
      rwa [show A - B - (A - z * B) = (z - 1) * B by ring] at this
    exact m3 (zu.mul hB)

end LocalGlobalTorsion.T.UnramifiedFrobeniusForm
end
end
section

open CharactersWithLocalConditions LocalLiftingRing IsLocalRing Polynomial NumberField
open AutomorphyLiftingStatement hiding Pl
open scoped Matrix Classical
open UnitaryLift (cP)
open TameTaylorWilesSystems (Pl Fv)

noncomputable section
namespace LocalGlobalTorsion.T.UnramifiedFrobeniusForm
open LocalGlobalTorsion.T.TwistedTraceFamily
variable {l : ℕ} [Fact l.Prime] {ι : Ql l ≃+* ℂ} {E E' : Cf l} {F : Fld} [NumberField F] [IsCMField F]
  {D : PGL2HeckeData F E} {ρb : Rep 2 (kl l)} {ab : Pl F → kl l} {c : Pc D E'} {w₀ : Pl F} {X : Finset (Pl F)}

structure SepOut (ι : Ql l ≃+* ℂ) (c : Pc D E') (w₀ : Pl F) (X : Finset (Pl F)) (a₀ b₀ : G → c.T.R)
    (Z : Finset (Pl F)) : Prop where
  la : LcOn (Gal F) a₀
  lb : LcOn (Gal F) b₀
  inv : ∀ v, v ∉ D.Y ∪ X ∪ Z → v ∉ UnitaryTraceFormula.ovP F l → cP (E := F) v ∉ UnitaryTraceFormula.ovP F l → cP (E := F) v ≠ v →
    IsRightInvariantOn (Gal F) (Nin F {v, cP (E := F) v}) a₀ ∧ IsRightInvariantOn (Gal F) (Nin F {v, cP (E := F) v}) b₀
  run : ∀ (θ : RC F (OE E')) (R : Finset (Pl F)) (Θ : G → c.T.Rˣ) (J : Type) (r : J → Rep 4 (Ol l))
    (σ : J → D.S →+* Ol l) (t : G → c.T.R) (s : G) (e : G → c.T.Rˣ), Adm c X θ R → Disjoint R Z →
    GaloisFamily ι c w₀ X θ R Θ r σ t → s ∈ Gal (PolarisedDeformation.kp F) → s ∉ Gal F → IsHom (Gal F) e → IsInvSqCyclotomic E' e →
    ∀ g ∈ Gal F, t g = Θ g * a₀ g + cjT s Θ e g * b₀ g

theorem pair_hypotheses_of_piece (hP : UnramifiedPieceHypotheses ι ρb ab c w₀ X) {Z R : Finset (Pl F)} (hZ : ∀ w ∈ Z, cP (E := F) w ∈ Z) (hR : R ⊆ Z)
    {v : Pl F} (hv : v ∉ D.Y ∪ X ∪ Z) (hl1 : v ∉ UnitaryTraceFormula.ovP F l) (hl2 : cP (E := F) v ∉ UnitaryTraceFormula.ovP F l)
    (hc : cP (E := F) v ≠ v) : ∀ u ∈ ({v, cP (E := F) v} : Set (Pl F)),
      u ∉ D.Y ∪ X ∪ R ∧ u ∉ UnitaryTraceFormula.ovP F l ∧ cP (E := F) u ∉ UnitaryTraceFormula.ovP F l ∧ cP (E := F) u ≠ u := by
  have h1 : ∀ u, u ∉ D.Y ∪ X ∪ Z → u ∉ D.Y ∪ X ∪ R := fun u hu hm => hu (by
    simp only [Finset.mem_union] at hm ⊢
    rcases hm with (h | h) | h
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr h)
    · exact Or.inr (hR h))
  have h2 : cP (E := F) v ∉ D.Y ∪ X ∪ Z := fun hm => hv (by
    simp only [Finset.mem_union] at hm ⊢
    rcases hm with (h | h) | h
    · exact Or.inl (Or.inl (by simpa [cpp] using (hP.ok.cj.2 _ h).1))
    · exact Or.inl (Or.inr (by simpa [cpp] using hP.xc _ h))
    · exact Or.inr (by simpa [cpp] using hZ _ h))
  rintro u (rfl | rfl)
  · exact ⟨h1 _ hv, hl1, hl2, hc⟩
  · refine ⟨h1 _ h2, hl2, by rwa [cpp], ?_⟩
    rw [cpp]; exact hc.symm

theorem base (H : Hyp) (hP : UnramifiedPieceHypotheses ι ρb ab c w₀ X) (Av : Finset (Pl F)) :
    ∃ (a₀ b₀ : G → c.T.R) (Z : Finset (Pl F)), SepOut ι c w₀ X a₀ b₀ Z ∧ Disjoint Z Av ∧
      (∀ w ∈ Z, w ∉ D.B ∪ X) ∧ (∀ w ∈ Z, cP (E := F) w ∈ Z) := by
  have hcm : PolarisedDeformation.CM (PolarisedDeformation.kp F) F := hP.res.bs.2.2
  obtain ⟨s, hs, hs'⟩ := H.exs F
  obtain ⟨e, he, hm⟩ := exE (F := F) H hP.pc.fin
  obtain ⟨θ₁, R₁, q₁, -, hR₁, hq₁, hq₁', hr₁, hr₁', hA₁, hA₁'⟩ := H.adm l ι E E' F D ρb ab c w₀ X ∅ (Av ∪ D.B ∪ X)
    (fun _ _ => 1) hP (Finset.disjoint_empty_left _) (by simp) (by simp) (by simp)
  have o₁ : ∀ w ∈ R₁, w ∉ Av ∪ D.B ∪ X := fun w hw hm => by simpa using hR₁ w hw hm
  obtain ⟨θ₂, R₂, q₂, -, hR₂, hq₂, hq₂', hr₂, hr₂', hA₂, hA₂'⟩ := H.adm l ι E E' F D ρb ab c w₀ X ∅
    (Av ∪ D.B ∪ X ∪ R₁) (fun _ _ => 1) hP (Finset.disjoint_empty_left _) (by simp) (by simp) (by simp)
  have o₂ : ∀ w ∈ R₂, w ∉ Av ∪ D.B ∪ X ∪ R₁ := fun w hw hm => by simpa using hR₂ w hw hm
  obtain ⟨Θa, Ja, ra, σa, ta, ga⟩ := H.gf l ι E E' F D ρb ab c w₀ X θ₁ R₁ hP (hP.lft θ₁ R₁ hA₁)
  obtain ⟨Θb, Jb, rb, σb, tb, gb⟩ := H.gf l ι E E' F D ρb ab c w₀ X θ₁.sq R₁ hP (hP.lft _ R₁ hA₁')
  obtain ⟨Θc, Jc, rc, σc, tc, gc⟩ := H.gf l ι E E' F D ρb ab c w₀ X θ₂ R₂ hP (hP.lft θ₂ R₂ hA₂)
  obtain ⟨Θd, Jd, rd, σd, td, gd⟩ := H.gf l ι E E' F D ρb ab c w₀ X θ₂.sq R₂ hP (hP.lft _ R₂ hA₂')
  set Z := R₁ ∪ R₂ with hZ
  have s1 : R₁ ⊆ Z := Finset.subset_union_left
  have s2 : R₂ ⊆ Z := Finset.subset_union_right
  have hBX : ∀ w ∈ Z, w ∉ D.B ∪ X := by
    intro w hw hm
    rcases Finset.mem_union.1 hw with h | h
    · exact o₁ w h (by simp only [Finset.mem_union] at hm ⊢; tauto)
    · exact o₂ w h (by simp only [Finset.mem_union] at hm ⊢; tauto)
  have hZc : ∀ w ∈ Z, cP (E := F) w ∈ Z := by
    intro w hw
    rcases Finset.mem_union.1 hw with h | h
    · exact s1 (hA₁.cj w h).1
    · exact s2 (hA₂.cj w h).1
  have hdis : Disjoint Z Av := by
    rw [Finset.disjoint_left]
    intro w hw hm
    rcases Finset.mem_union.1 hw with h | h
    · exact o₁ w h (by simp [hm])
    · exact o₂ w h (by simp [hm])
  have hYB : D.Y ⊆ D.B := hP.ok.sub.2.1
  have p12 : ∀ v ∈ R₂, v ∉ D.Y ∪ X ∪ R₁ ∧ v ∉ UnitaryTraceFormula.ovP F l ∧ cP (E := F) v ∉ UnitaryTraceFormula.ovP F l ∧ cP (E := F) v ≠ v :=
    fun v hv => by
    refine ⟨fun hm => ?_, (hA₂.cj v hv).2.2.1, (hA₂.cj _ (hA₂.cj v hv).1).2.2.1, (hA₂.cj v hv).2.1⟩
    simp only [Finset.mem_union] at hm
    rcases hm with (h | h) | h
    · exact o₂ v hv (by simp [hYB h])
    · exact o₂ v hv (by simp [h])
    · exact o₂ v hv (by simp [h])
  have p21 : ∀ v ∈ R₁, v ∉ D.Y ∪ X ∪ R₂ ∧ v ∉ UnitaryTraceFormula.ovP F l ∧ cP (E := F) v ∉ UnitaryTraceFormula.ovP F l ∧ cP (E := F) v ≠ v :=
    fun v hv => by
    refine ⟨fun hm => ?_, (hA₁.cj v hv).2.2.1, (hA₁.cj _ (hA₁.cj v hv).1).2.2.1, (hA₁.cj v hv).2.1⟩
    simp only [Finset.mem_union] at hm
    rcases hm with (h | h) | h
    · exact o₁ v hv (by simp [hYB h])
    · exact o₁ v hv (by simp [h])
    · exact o₂ v h (by simp [hv])
  have iA := runInv H hP hA₁ ga hs hs' he hm R₂ p12
  have iB := runInv H hP hA₁' gb hs hs' he hm R₂ p12
  have iC := runInv H hP hA₂ gc hs hs' he hm R₁ p21
  have iD := runInv H hP hA₂' gd hs hs' he hm R₁ p21
  have rA := run_mono (runOf H hP hA₁ ga hs hs' he hm) (good_mono (D := D) (Finset.union_subset_union (le_refl X) s1))
  have rB := run_mono (runOf H hP hA₁' gb hs hs' he hm) (good_mono (D := D) (Finset.union_subset_union (le_refl X) s1))
  have rC := run_mono (runOf H hP hA₂ gc hs hs' he hm) (good_mono (D := D) (Finset.union_subset_union (le_refl X) s2))
  have rD := run_mono (runOf H hP hA₂' gd hs hs' he hm) (good_mono (D := D) (Finset.union_subset_union (le_refl X) s2))
  have d1 := unitDet H hP hA₁ hq₁ hr₁ hr₁' ga.art gb.art hs hs' he hm
  have d2 := unitDet H hP hA₂ hq₂ hr₂ hr₂' gc.art gd.art hs hs' he hm
  obtain ⟨a₀, b₀, la, lb, hN, hl⟩ := H.sep F c.T.R (GeometricFrobeniusDensity.Index F) GeometricFrobeniusDensity.indexFrobenius (aI c) (bI c)
    (fun _ => GeometricFrobeniusDensity.good D (X ∪ Z)) ![Θa, Θb, Θc, Θd] ![cjT s Θa e, cjT s Θb e, cjT s Θc e, cjT s Θd e]
    ![ta, tb, tc, td] (Nin F R₁) (Nin F R₂) inferInstance (Nin_le_Gal _) (Nin_le_Gal _) (conj_mem_Nin H.galoisProperty _)
    (conj_mem_Nin H.galoisProperty _) (fun i => by fin_cases i; exacts [rA, rB, rC, rD])
    (dense_family_of_subset (GeometricFrobeniusDensity.dense_frobenius_good (D := D) hcm (X ∪ Z)) (fun i hi => Set.mem_iInter.2 fun _ => hi)
      fun i hi => good_mem (Set.mem_iInter.1 hi 0))
    (fun i hi => by fin_cases i; exacts [iA, iB, absurd hi (by decide), absurd hi (by decide)])
    (fun i hi => by fin_cases i; exacts [absurd hi (by decide), absurd hi (by decide), iC, iD]) d1 d2
  refine ⟨a₀, b₀, Z, ⟨la, lb, fun v hv hl1 hl2 hc => ?_, ?_⟩, hdis, hBX, hZc⟩
  · have pA := pair_hypotheses_of_piece hP hZc s1 hv hl1 hl2 hc
    have pB := pair_hypotheses_of_piece hP hZc s2 hv hl1 hl2 hc
    refine hN _ (Nin_le_Gal _) (conj_mem_Nin H.galoisProperty _) fun i => ?_
    fin_cases i
    · exact runInv H hP hA₁ ga hs hs' he hm _ pA
    · exact runInv H hP hA₁' gb hs hs' he hm _ pA
    · exact runInv H hP hA₂ gc hs hs' he hm _ pB
    · exact runInv H hP hA₂' gd hs hs' he hm _ pB
  · intro θ R Θ J r σ t s₅ e₅ hA hRZ hG h5 h5' he5 hm5 g hg
    have pR : ∀ v ∈ R₁, v ∉ D.Y ∪ X ∪ R ∧ v ∉ UnitaryTraceFormula.ovP F l ∧ cP (E := F) v ∉ UnitaryTraceFormula.ovP F l ∧ cP (E := F) v ≠ v :=
      fun v hv => by
      refine ⟨fun hm => ?_, (hA₁.cj v hv).2.2.1, (hA₁.cj _ (hA₁.cj v hv).1).2.2.1, (hA₁.cj v hv).2.1⟩
      simp only [Finset.mem_union] at hm
      rcases hm with (h | h) | h
      · exact o₁ v hv (by simp [hYB h])
      · exact o₁ v hv (by simp [h])
      · exact Finset.disjoint_left.1 hRZ h (s1 hv)
    obtain ⟨j1, j2, j3⟩ := runInv H hP hA hG h5 h5' he5 hm5 R₁ pR
    refine hl (GeometricFrobeniusDensity.good D (X ∪ R)) Θ (cjT s₅ Θ e₅) t (runOf H hP hA hG h5 h5' he5 hm5) ?_ j1 j2 j3 g hg
    refine dense_family_of_subset (GeometricFrobeniusDensity.dense_frobenius_good (D := D) hcm (X ∪ (R ∪ Z))) ?_ fun i hi => good_mem hi.1
    intro i hi
    refine ⟨good_mono (Finset.union_subset_union (le_refl X) Finset.subset_union_left) hi, ?_⟩
    simp only [Set.mem_iInter]
    exact fun _ => good_mono (Finset.union_subset_union (le_refl X) Finset.subset_union_right) hi

end LocalGlobalTorsion.T.UnramifiedFrobeniusForm
end
end
section

open CharactersWithLocalConditions LocalLiftingRing IsLocalRing Polynomial NumberField
open AutomorphyLiftingStatement hiding Pl
open scoped Matrix Classical
open UnitaryLift (cP)
open TameTaylorWilesSystems (Pl Fv)

noncomputable section
namespace LocalGlobalTorsion.T.UnramifiedFrobeniusForm
open LocalGlobalTorsion.T.TwistedTraceFamily
variable {l : ℕ} [Fact l.Prime] {ι : Ql l ≃+* ℂ} {E E' : Cf l} {F : Fld} [NumberField F] [IsCMField F]
  {D : PGL2HeckeData F E} {ρb : Rep 2 (kl l)} {ab : Pl F → kl l} {c : Pc D E'} {w₀ : Pl F} {X : Finset (Pl F)}

theorem eta_sq (c : Pc D E') (θ : RC F (OE E')) (w : Pl F) (y : Fv w) :
    c.eta θ.sq w y = c.eta θ w y * Units.map (algebraMap (OE E') c.T.R).toMonoidHom (θ.loc w y) := by
  simp only [Pc.eta, sq_loc, pow_two, map_mul, mul_assoc]

theorem conj_place_of_not_mem_bad_unramified (hP : UnramifiedPieceHypotheses ι ρb ab c w₀ X) {w : Pl F} (hw : w ∉ D.B ∪ X) : cP (E := F) w ∉ D.B ∪ X := fun hm => hw (by
  simp only [Finset.mem_union] at hm ⊢
  rcases hm with h | h
  · exact Or.inl (by simpa [cpp] using hP.ok.cj.1 _ h)
  · exact Or.inr (by simpa [cpp] using hP.xc _ h))

theorem prescribedChar_pow_53_and_mul_and_tame {M : Type} [CommGroup M] {w : Pl F} {u : M} (hu : u ^ 53 = 1) (v : Pl F) :
    (∀ y, chi w u v y ^ 53 = 1) ∧ (∀ y z, y ≠ 0 → z ≠ 0 → chi w u v (y * z) = chi w u v y * chi w u v z) ∧
    ∀ y, Valued.v (y - 1) < 1 → chi w u v y = 1 := by
  refine ⟨fun y => ?_, fun y z hy hz => ?_, fun y hy => ?_⟩
  · unfold chi; split_ifs
    · rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, hu, one_zpow]
    · exact one_pow _
  · unfold chi; split_ifs
    · rw [valuationExponent_mul hy hz, zpow_add]
    · exact (mul_one 1).symm
  · unfold chi; split_ifs
    · rw [valExp_eq_zero_of_valued_eq_one (v_one_of hy), zpow_zero]
    · rfl

theorem frobVal (H : Hyp) (hP : UnramifiedPieceHypotheses ι ρb ab c w₀ X) {a₀ b₀ : G → c.T.R} {Z : Finset (Pl F)}
    (hS : SepOut ι c w₀ X a₀ b₀ Z) {w : Pl F} (hw : w ∉ D.B ∪ X) (hc : cP (E := F) w ≠ w) {P : Ideal Zb} {φ : G}
    (hO : TameTaylorWilesSystems.Ov w P) (hφ : IsFrob F P φ) :
    a₀ φ⁻¹ = c.ev (D.t w) ∧ a₀ (φ⁻¹ * φ⁻¹) = c.ev (D.t w) ^ 2 - 2 * (qw w : c.T.R) ∧
      b₀ φ⁻¹ = c.ev (D.t (cP (E := F) w)) := by
  obtain ⟨ζ, hζ⟩ := hP.ζ
  have hl : 60 < l := hP.big
  have hζu : IsUnit ζ := hζ.isUnit (by norm_num)
  have hl53 : ¬ l ∣ 53 := fun h => by have := Nat.le_of_dvd (by norm_num) h; omega
  set u : (OE E')ˣ := hζu.unit with hu
  have u53 : u ^ 53 = 1 := Units.ext (by simp [hu, hζ.pow_eq_one])
  have hcw := conj_place_of_not_mem_bad_unramified hP hw
  have hlw : ∀ v ∈ ({w, cP (E := F) w} : Finset (Pl F)), v ∉ D.B ∪ X := by
    intro v hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl; exacts [hw, hcw]
  obtain ⟨s, hs, hs'⟩ := H.exs F
  obtain ⟨e, he, hm⟩ := exE (F := F) H hP.pc.fin
  obtain ⟨θ, R, -, hloc, hR, -, -, -, -, hA, hA'⟩ := H.adm l ι E E' F D ρb ab c w₀ X {w, cP (E := F) w}
    (D.B ∪ X ∪ Z ∪ {w, cP (E := F) w}) (chi w u) hP
    (Finset.disjoint_left.2 fun v hv hX => hlw v hv (Finset.mem_union_right _ hX))
    (fun v hv hl' => hlw v hv (Finset.mem_union_left _ (hP.ok.sub.2.2 hl')))
    (fun v hv => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl
      · exact hc
      · rw [cpp]; exact hc.symm)
    (fun v _ => ⟨53, by norm_num, by norm_num, by omega, prescribedChar_pow_53_and_mul_and_tame u53 v⟩)
  have lw : ∀ y, y ≠ 0 → θ.loc w y = u ^ vex w y := fun y hy => by
    rw [hloc w (by simp) y hy]; simp [chi]
  have lc : ∀ y, y ≠ 0 → θ.loc (cP (E := F) w) y = 1 := fun y hy => by
    rw [hloc _ (by simp) y hy]; simp [chi, hc]
  have uw : θ.Unr w := fun y hy => by
    have hy0 : y ≠ 0 := fun e => by simp [e] at hy
    rw [lw y hy0, valExp_eq_zero_of_valued_eq_one hy, zpow_zero]
  have uc : θ.Unr (cP (E := F) w) := fun y hy => lc y (fun e => by simp [e] at hy)
  set R' := (R.erase w).erase (cP (E := F) w) with hR'
  have hA1 := adm_erase hA uw uc
  have hA2 := adm_erase hA' (sq_unr uw) (sq_unr uc)
  have hRZ : Disjoint R' Z := by
    rw [Finset.disjoint_left]
    intro v hv hvZ
    simp only [hR', Finset.mem_erase] at hv
    obtain ⟨h1, h2, h3⟩ := hv
    rcases hR v h3 (by simp [hvZ]) with h | h <;> simp only [Finset.mem_insert, Finset.mem_singleton] at h
    · tauto
    · rcases h with h | h
      · exact h1 (by rw [← h, cpp])
      · exact h2 (by rw [← cpp v, h, cpp])
  have hwR : w ∉ R' := by simp [hR']
  obtain ⟨Θ₀, J₀, r₀, σ₀, t₀, g₀⟩ := H.gf l ι E E' F D ρb ab c w₀ X θ R' hP (hP.lft θ R' hA1)
  obtain ⟨Θ₁, J₁, r₁, σ₁, t₁, g₁⟩ := H.gf l ι E E' F D ρb ab c w₀ X θ.sq R' hP (hP.lft _ R' hA2)
  have hmem : ∀ b : Bool, ((w, P, φ, b) : GeometricFrobeniusDensity.Index F) ∈ GeometricFrobeniusDensity.good D (X ∪ R') := fun b =>
    ⟨fun hm => by
      simp only [Finset.mem_union] at hm
      rcases hm with h | h | h
      · exact hw (Finset.mem_union_left _ h)
      · exact hw (Finset.mem_union_right _ h)
      · exact hwR h, hc, hO, hφ⟩
  have E0 := fun b => (runOf H hP hA1 g₀ hs hs' he hm).eq _ (hmem b)
  have E1 := fun b => (runOf H hP hA2 g₁ hs hs' he hm).eq _ (hmem b)
  have hφ' : φ⁻¹ ∈ Gal F := inv_mem hφ.1
  have S0 := hS.run θ R' Θ₀ J₀ r₀ σ₀ t₀ s e hA1 hRZ g₀ hs hs' he hm
  have S1 := hS.run θ.sq R' Θ₁ J₁ r₁ σ₁ t₁ s e hA2 hRZ g₁ hs hs' he hm
  obtain ⟨-, f0a, f0b⟩ := H.frob l ι E E' F D ρb ab c w₀ X θ Θ₀ s e w P φ hP g₀.art hs hs' he hm hw hc uw uc hO hφ
  obtain ⟨-, f1a, f1b⟩ := H.frob l ι E E' F D ρb ab c w₀ X θ.sq Θ₁ s e w P φ hP g₁.art hs hs' he hm hw hc
    (sq_unr uw) (sq_unr uc) hO hφ
  set z : c.T.R := algebraMap (OE E') c.T.R ζ with hz
  have hvw : θ.loc w (D.ϖ w) = u := by rw [lw _ (D.ϖ w).ne_zero, valuationExponent_uniformizer (hP.ok.unif w), zpow_one]
  have hvc : θ.loc (cP (E := F) w) (D.ϖ (cP (E := F) w)) = 1 := lc _ (D.ϖ _).ne_zero
  have k1 : (Θ₁ φ⁻¹ : c.T.R) = Θ₀ φ⁻¹ * z := by
    rw [f1a, f0a, eta_sq, hvw, Units.val_mul]; rfl
  have k2 : (cjT s Θ₁ e φ⁻¹ : c.T.R) = cjT s Θ₀ e φ⁻¹ := by
    rw [f1b, f0b, eta_sq, hvc, map_one, mul_one]
  have zu : IsUnit (1 - z) := by
    have := (RankFourTraceIdentities.unit_root (E := E') hζ (by norm_num) hl53).map (algebraMap (OE E') c.T.R)
    rw [map_sub, map_one] at this
    simpa [hz] using this.neg
  have hζ2 : IsPrimitiveRoot (ζ ^ 2) 53 := hζ.pow_of_coprime 2 (by norm_num)
  have zu2 : IsUnit (1 - z ^ 2) := by
    have := (RankFourTraceIdentities.unit_root (E := E') hζ2 (by norm_num) hl53).map (algebraMap (OE E') c.T.R)
    rw [map_sub, map_one, map_pow] at this
    simpa [hz] using this.neg
  have hT0 := isHom_conjugateTwist_gal H.conj hs hs' g₀.art.1 he
  have hT1 := isHom_conjugateTwist_gal H.conj hs hs' g₁.art.1 he
  have e0 := E0 false
  have e1 := E1 false
  simp only [GeometricFrobeniusDensity.indexFrobenius, aI, bI, if_false, Bool.false_eq_true] at e0 e1
  have s0 := S0 φ⁻¹ hφ'
  have s1 := S1 φ⁻¹ hφ'
  have det1 : IsUnit ((Θ₀ φ⁻¹ : c.T.R) * cjT s Θ₁ e φ⁻¹ - Θ₁ φ⁻¹ * cjT s Θ₀ e φ⁻¹) := by
    rw [k1, k2, show (Θ₀ φ⁻¹ : c.T.R) * cjT s Θ₀ e φ⁻¹ - Θ₀ φ⁻¹ * z * cjT s Θ₀ e φ⁻¹ =
      (Θ₀ φ⁻¹ : c.T.R) * cjT s Θ₀ e φ⁻¹ * (1 - z) by ring]
    exact ((Units.isUnit _).mul (Units.isUnit _)).mul zu
  obtain ⟨x1, y1⟩ := solve2 (x := a₀ φ⁻¹ - c.ev (D.t w)) (y := b₀ φ⁻¹ - c.ev (D.t (cP (E := F) w))) det1
    (by linear_combination s0.symm.trans e0) (by linear_combination s1.symm.trans e1)
  have e0' := E0 true
  have e1' := E1 true
  simp only [GeometricFrobeniusDensity.indexFrobenius, aI, bI, if_true] at e0' e1'
  have s0' := S0 _ (mul_mem hφ' hφ')
  have s1' := S1 _ (mul_mem hφ' hφ')
  have det2 : IsUnit ((Θ₀ (φ⁻¹ * φ⁻¹) : c.T.R) * cjT s Θ₁ e (φ⁻¹ * φ⁻¹) -
      Θ₁ (φ⁻¹ * φ⁻¹) * cjT s Θ₀ e (φ⁻¹ * φ⁻¹)) := by
    rw [g₀.art.1 _ hφ' _ hφ', g₁.art.1 _ hφ' _ hφ', hT0 _ hφ' _ hφ', hT1 _ hφ' _ hφ']
    simp only [Units.val_mul]
    rw [k1, k2, show (Θ₀ φ⁻¹ : c.T.R) * Θ₀ φ⁻¹ * (cjT s Θ₀ e φ⁻¹ * cjT s Θ₀ e φ⁻¹) -
      Θ₀ φ⁻¹ * z * (Θ₀ φ⁻¹ * z) * (cjT s Θ₀ e φ⁻¹ * cjT s Θ₀ e φ⁻¹) =
      ((Θ₀ φ⁻¹ : c.T.R) * cjT s Θ₀ e φ⁻¹) ^ 2 * (1 - z ^ 2) by ring]
    exact (((Units.isUnit _).mul (Units.isUnit _)).pow 2).mul zu2
  obtain ⟨x2, -⟩ := solve2 (x := a₀ (φ⁻¹ * φ⁻¹) - (c.ev (D.t w) ^ 2 - 2 * (qw w : c.T.R)))
    (y := b₀ (φ⁻¹ * φ⁻¹) - (c.ev (D.t (cP (E := F) w)) ^ 2 - 2 * (qw w : c.T.R))) det2
    (by linear_combination s0'.symm.trans e0') (by linear_combination s1'.symm.trans e1')
  exact ⟨sub_eq_zero.1 x1, sub_eq_zero.1 x2, sub_eq_zero.1 y1⟩

end LocalGlobalTorsion.T.UnramifiedFrobeniusForm
end
end
