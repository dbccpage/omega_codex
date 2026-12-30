import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalGlobalUnramified.FrobeniusValues
import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalGlobalTorsion.UnipotentFixedVector
import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalGlobalTorsion.TaylorWilesPlaces
import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalGlobalUnramified.FrobeniusInertiaTraces
import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalGlobalTorsion.SphericalInertiaTraces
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

theorem hom_conj {M : Type} [CommGroup M] {H : Subgroup G} {f : G → M} (hf : IsHom H f) {h x : G} (hh : h ∈ H)
    (hx : x ∈ H) : f (h * x * h⁻¹) = f x := by
  have e : f h * f h⁻¹ = 1 := by rw [← hf _ hh _ (inv_mem hh), mul_inv_cancel, one_of_hom hf]
  rw [hf _ (mul_mem hh hx) _ (inv_mem hh), hf _ hh _ hx, mul_right_comm, e, one_mul]

theorem family_emptyElim_of_family {k : Fld} {T : CompleteNoetherianLocalAlgebra E'} {Y : Type} {x : Y → T.R} {t : G → T.R} {J : Type} {r : J → Rep 4 (Ol l)}
    {val : J → Y → Ol l} (h : Fam (Gal k) T 4 x t r val) :
    Fam (Gal k) T 4 (Empty.elim : Empty → T.R) t r (fun _ => Empty.elim) := by
  refine ⟨h.fin, h.rep, ?_, fun _ a => a.elim, h.mt, h.lc⟩
  refine GeometricFrobeniusDensity.satisfiesPointRelations_subst (Sum.elim Empty.elim fun g => MvPolynomial.X (Sum.inr g)) h.clo (fun j b => ?_)
    (fun R _ u v _ b => ?_)
  · rcases b with b | b
    · exact b.elim
    · simp
  · rcases b with b | b
    · exact b.elim
    · simp

theorem locallyConstantOn_of_isHom_of_smooth {A : Type} [Monoid A] {H : Subgroup G} {f : G → A} (hh : IsHom H f) (hs : Sm H f) : LcOn H f := by
  obtain ⟨N, fN, hN⟩ := hs
  exact ⟨N, fN, fun g hg u hu hu' => by rw [hh g hg u hu, hN u hu hu', mul_one]⟩

theorem second_eq_first_conj (H : Hyp) (hP : UnramifiedPieceHypotheses ι ρb ab c w₀ X) {a₀ b₀ : G → c.T.R} {Z : Finset (Pl F)}
    (hS : SepOut ι c w₀ X a₀ b₀ Z) {s : G} (hs : s ∈ Gal (PolarisedDeformation.kp F)) (hs' : s ∉ Gal F) :
    ∀ g ∈ Gal F, b₀ g = a₀ (s * g * s⁻¹) :=
  dens_eq hP.res.bs.2.2 (D.B ∪ X) hS.lb (lc_conj H.conj hs hs' hS.la) fun w hw hc P φ hO hφ => by
    obtain ⟨-, -, h3⟩ := H.conj F s hs hs'
    obtain ⟨o1, o2, -⟩ := h3 w P hO
    have hcw := conj_place_of_not_mem_bad_unramified hP hw
    have hcc : cP (E := F) (cP (E := F) w) ≠ cP (E := F) w := by rw [cpp]; exact hc.symm
    have e : s * φ⁻¹ * s⁻¹ = (s * φ * s⁻¹)⁻¹ := by group
    show b₀ φ⁻¹ = a₀ (s * φ⁻¹ * s⁻¹)
    rw [(frobVal H hP hS hw hc hO hφ).2.2, e, (frobVal H hP hS hcw hcc o1 (o2 φ hφ)).1]

theorem res_a (H : Hyp) (hP : UnramifiedPieceHypotheses ι ρb ab c w₀ X) {a₀ b₀ : G → c.T.R} {Z : Finset (Pl F)}
    (hS : SepOut ι c w₀ X a₀ b₀ Z) : ∀ g ∈ Gal F, LocalLiftingRing.A.rr c.T (a₀ g) = (ρb g).val.trace := by
  have lb : LcOn (Gal F) ρb := locallyConstantOn_of_isHom_of_smooth hP.res.ovr.1 hP.res.ovr.2.1
  refine dens_all hP.res.bs.2.2 (D.B ∪ X) (LocalGlobalTorsion.LocallyConstantGluing₂.lcPair hS.la lb)
    (fun p => LocalLiftingRing.A.rr c.T p.1 = p.2.val.trace) fun w hw hc P φ hO hφ => ?_
  simp only
  rw [(frobVal H hP hS hw hc hO hφ).1]
  have hB : w ∉ D.B := fun h => hw (Finset.mem_union_left _ h)
  exact (isResidue_iff_residueMap_eq.1 (hP.pc.res w hB hc)).trans (hP.abr w hB hc P φ hO hφ)

theorem two_unit (hP : UnramifiedPieceHypotheses ι ρb ab c w₀ X) : IsUnit (2 : c.T.R) := by
  have hl : 60 < l := hP.big
  have h2 : ¬ l ∣ 2 := fun h => by have := Nat.le_of_dvd (by norm_num) h; omega
  have := (RankFourTraceIdentities.unit_nat (E := E') h2).map (algebraMap (OE E') c.T.R)
  have e : algebraMap (OE E') c.T.R ((2 : ℕ) : OE E') = 2 := by rw [map_natCast]; norm_num
  rwa [e] at this

theorem splStep (H : Hyp) (hP : UnramifiedPieceHypotheses ι ρb ab c w₀ X) {a₀ b₀ : G → c.T.R} {Z : Finset (Pl F)}
    (hS : SepOut ι c w₀ X a₀ b₀ Z) (hZ : ∀ w ∈ Z, w ∉ D.B ∪ X) :
    ∃ ρ : Rep 2 c.T.R, IsLift E' (Gal F) ρb (maximalIdeal c.T.R) ρ ∧ (∀ g ∈ Gal F, (ρ g).val.trace = a₀ g) ∧
      LcOn (Gal F) ρ ∧ a₀ 1 = 2 := by
  have hl : 60 < l := hP.big
  obtain ⟨s, hs, hs'⟩ := H.exs F
  obtain ⟨e, he, hm⟩ := exE (F := F) H hP.pc.fin
  obtain ⟨θ, R, q, -, hR, hq, hq', hr, hr', hA, -⟩ := H.adm l ι E E' F D ρb ab c w₀ X ∅ (D.B ∪ X ∪ Z)
    (fun _ _ => 1) hP (Finset.disjoint_empty_left _) (by simp) (by simp) (by simp)
  have oR : ∀ w ∈ R, w ∉ D.B ∪ X ∪ Z := fun w hw hm => by simpa using hR w hw hm
  have hdis : Disjoint R Z := Finset.disjoint_left.2 fun w hw hz => oR w hw (Finset.mem_union_right _ hz)
  obtain ⟨Θ, J, r, σ, t, hG⟩ := H.gf l ι E E' F D ρb ab c w₀ X θ R hP (hP.lft θ R hA)
  have sep := hS.run θ R Θ J r σ t s e hA hdis hG hs hs' he hm
  have hT := isHom_conjugateTwist_gal H.conj hs hs' hG.art.1 he
  have bc := second_eq_first_conj H hP hS hs hs'
  have ha1 : a₀ 1 = 2 := by
    have h4 := H.traceOneEqFour₃ l ι E E' F D c w₀ X θ R Θ J r σ t hP.fd hP.pc.fin hG
    have h1 := sep 1 (one_mem _)
    rw [one_of_hom hG.art.1, one_of_hom hT, bc 1 (one_mem _), mul_one, mul_inv_cancel, h4] at h1
    simp only [Units.val_one, one_mul] at h1
    have : (2 : c.T.R) * (a₀ 1 - 2) = 0 := by linear_combination -h1
    exact sub_eq_zero.1 ((two_unit hP).mul_right_eq_zero.1 this)
  obtain ⟨hcR, hc, hlq, hqX⟩ := hA.cj q hq
  have hcl : cP (E := F) q ∉ UnitaryTraceFormula.ovP F l := (hA.cj _ hcR).2.2.1
  obtain ⟨P, τ, N, ζ, hO, hτ, hN1, hN2, hpr, hval⟩ := H.ram l E' F θ q hA.ord hr hlq
  obtain ⟨-, v0, -, c0⟩ := H.inert l ι E E' F D ρb ab c w₀ X θ Θ s e q P τ hP hG.art hs hs' he hm hqX hlq hcl hc hO hτ
  have c0 := c0 hr'
  have hqZ : q ∉ D.Y ∪ X ∪ Z := fun hm => oR q hq (by
    simp only [Finset.mem_union] at hm ⊢
    rcases hm with (h | h) | h
    · exact Or.inl (Or.inl (hP.ok.sub.2.1 h))
    · exact Or.inl (Or.inr h)
    · exact Or.inr h)
  obtain ⟨ia, ib⟩ := hS.inv q hqZ hlq hcl hc
  let f : G → c.T.R := fun g => (Θ g : c.T.R) * a₀ g
  let f' : G → c.T.R := fun g => (cjT s Θ e g : c.T.R) * b₀ g
  have hconj : ∀ g ∈ Gal F, ∀ h ∈ Gal F, f (g * (h * τ * h⁻¹)) = algebraMap _ c.T.R ζ * f g ∧
      f' (g * (h * τ * h⁻¹)) = f' g := by
    intro g hg h hh
    obtain ⟨p1, p2⟩ := H.galoisProperty F h q P hh hO
    have hx : h * τ * h⁻¹ ∈ Gal F := (p2 τ hτ).2
    have hn : h * τ * h⁻¹ ∈ Nin F {q, cP (E := F) q} := gen_mem (by simp) p1 (p2 τ hτ)
    refine ⟨?_, ?_⟩
    · simp only [f]
      rw [hG.art.1 g hg _ hx, hom_conj hG.art.1 hh hτ.2, ia g hg _ hn, Units.val_mul, v0, hval]
      ring
    · simp only [f']
      rw [hT g hg _ hx, hom_conj hT hh hτ.2, c0, ib g hg _ hn, mul_one]
  have lf : LcOn (Gal F) f := LocalGlobalTorsion.LocallyConstantGluing₂.lcMap (LocalGlobalTorsion.LocallyConstantGluing₂.lcPair hG.art.2.1 hS.la) fun p => (p.1 : c.T.R) * p.2
  have hf1 : f 1 = 2 := by simp only [f]; rw [one_of_hom hG.art.1, ha1, Units.val_one, one_mul]
  have ra := res_a H hP hS
  obtain ⟨ρs, -, cs, ls, ts⟩ := H.spl l E' F c.T t f f' J r τ ζ N (Gal F) (residualTwist c.T Θ ρb)
    ⟨inferInstance, hP.fd, hP.pc.fin, by omega⟩ (family_emptyElim_of_family hG.fam) (fun g hg => sep g hg) hτ.2 hpr hN1 hN2 lf hf1
    hconj le_rfl (over_residualTwist hP.le hP.res.ovr c.T hG.art.1 hG.art.2.1) (irr_twist₂ hP.res.irr _)
    (fun g hg => isResidue_iff_residueMap_eq.2 (by
      simp only [f, residualTwist, trace_twist_eq_mul, map_mul, Units.coe_map, MonoidHom.coe_coe, RingHom.toMonoidHom_eq_coe]
      rw [ra g hg]))
  have hinv : IsHom (Gal F) fun g => (Θ g)⁻¹ := fun a ha b hb => by
    show (Θ (a * b))⁻¹ = (Θ a)⁻¹ * (Θ b)⁻¹
    rw [hG.art.1 a ha b hb, mul_inv]
  have linv : LcOn (Gal F) fun g => (Θ g)⁻¹ := LocalGlobalTorsion.LocallyConstantGluing₂.lcMap hG.art.2.1 fun u => u⁻¹
  refine ⟨twistAux₂ (fun g => (Θ g)⁻¹) ρs, ?_, fun g hg => ?_, ?_, ha1⟩
  · have L := isLift_twist₂ ls hinv linv
    have e : residualTwist c.T (fun g => (Θ g)⁻¹) (residualTwist c.T Θ ρb) = ρb := by
      funext g
      refine Units.ext ?_
      simp only [residualTwist, val_twist_eq_smul, smul_smul, ← Units.val_mul, ← map_mul, inv_mul_cancel, map_one, Units.val_one,
        one_smul]
    rwa [e] at L
  · rw [trace_twist_eq_mul, ts g hg]
    simp only [f, ← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]
  · obtain ⟨N', fN', hN'⟩ := MonoidAlgebraMatrixRelations.triv_open hP.pc.fin cs
    have lρ : LcOn (Gal F) ρs := ⟨N', fN', fun g hg u hu hu' => by
      rw [ls.hom g hg u hu, hN' u hu hu', mul_one]⟩
    exact LocalGlobalTorsion.LocallyConstantGluing₂.lcMap (LocalGlobalTorsion.LocallyConstantGluing₂.lcPair linv lρ) fun p => p.1 • p.2

end LocalGlobalTorsion.T.UnramifiedFrobeniusForm
end
end
section

open CharactersWithLocalConditions LocalLiftingRing IsLocalRing Polynomial NumberField
open AutomorphyLiftingStatement hiding Pl
open scoped Matrix Classical Pointwise
open UnitaryLift (cP)
open TameTaylorWilesSystems (Pl Fv)

noncomputable section
namespace LocalGlobalTorsion.T.UnramifiedFrobeniusForm
open LocalGlobalTorsion.T.TwistedTraceFamily
variable {l : ℕ} [Fact l.Prime] {E : Cf l} {F : Fld} [NumberField F]

def trivRC (F : Fld) [NumberField F] (A : Type) [CommRing A] : RC F A where
  η := 1
  op := by rw [MonoidHom.ker_one, Subgroup.coe_top]; exact isOpen_univ
  triv _ := rfl

theorem unramified_trivialRayClassChar {A : Type} [CommRing A] (w : Pl F) : (trivRC F A).Unr w := fun y _ => by
  by_cases h : y = 0 <;> simp [RC.loc, trivRC, h]

theorem residueMap_trace_eq_of_isLift_rankTwo {T : CompleteNoetherianLocalAlgebra E} {H : Subgroup G} {ρb : Rep 2 (kl l)} {ρ : Rep 2 T.R}
    (L : IsLift E H ρb (maximalIdeal T.R) ρ) {g : G} (hg : g ∈ H) :
    LocalLiftingRing.A.rr T (ρ g).val.trace = (ρb g).val.trace := by
  have e : ∀ i j, LocalLiftingRing.A.rr T ((ρ g).val i j) = (ρb g).val i j := fun i j => by
    obtain ⟨o, h1, h2⟩ := L.red g hg i j
    rw [(LocalLiftingRing.A.residueMap_eq_iff_sub_mem_maximalIdeal T).2 h1, h2]
  rw [Matrix.trace_fin_two, Matrix.trace_fin_two, map_add, e, e]

theorem isUnit_of_residue_ne_zero₄ {T : CompleteNoetherianLocalAlgebra E} {x : T.R} (h : LocalLiftingRing.A.rr T x ≠ 0) : IsUnit x := by
  by_contra hx
  have : x ∈ maximalIdeal T.R := hx
  rw [← LocalLiftingRing.A.ker_residueMap, RingHom.mem_ker] at this
  exact h this

theorem core_hyp (H : Hyp) : RankTwoFactorUnramified := by
  intro l _ ι E E' F _ _ D ρb ab c w₀ X Av hP
  obtain ⟨a₀, b₀, Z, hS, hdis, hZ, -⟩ := base H hP Av
  obtain ⟨ρ, lift, trρ, lρ, ha1⟩ := splStep H hP hS hZ
  have hcm : PolarisedDeformation.CM (PolarisedDeformation.kp F) F := hP.res.bs.2.2
  have hl : 60 < l := hP.big
  refine ⟨ρ, Z, ⟨lift, ?_, ?_, ?_⟩, hdis⟩
  · obtain ⟨s, hs, hs'⟩ := H.exs F
    obtain ⟨e, he, hm⟩ := exE (F := F) H hP.pc.fin
    obtain ⟨Θ₀, hΘ₀⟩ := H.rayClassCharacters₂ F c.T.R (GeometricFrobeniusDensity.productRayClassCharacter c (trivRC F (OE E'))) hP.pc.fin
    rw [GeometricFrobeniusDensity.productRayClassCharacter_loc] at hΘ₀
    have lε := (H.eps l E' c.T (Gal F) hP.pc.fin).2.2
    refine dens_all hcm (D.B ∪ X) (LocalGlobalTorsion.LocallyConstantGluing₂.lcPair lε lρ) (fun p => p.1 * p.2.val.det = 1)
      fun w hw hc P φ hO hφ => ?_
    simp only
    have hφ' : φ⁻¹ ∈ Gal F := inv_mem hφ.1
    obtain ⟨f1, f2, -⟩ := frobVal H hP hS hw hc hO hφ
    obtain ⟨q1, -, -⟩ := H.frob l ι E E' F D ρb ab c w₀ X (trivRC F (OE E')) Θ₀ s e w P φ hP hΘ₀ hs hs' he hm hw hc
      (unramified_trivialRayClassChar _) (unramified_trivialRayClassChar _) hO hφ
    have t1 := trρ _ hφ'
    have t2 := trρ _ (mul_mem hφ' hφ')
    rw [lift.hom _ hφ' _ hφ', Units.val_mul, tr_sq2, t1, f1, f2] at t2
    have hd : (ρ φ⁻¹).val.det = (qw w : c.T.R) := by
      have : (2 : c.T.R) * ((ρ φ⁻¹).val.det - qw w) = 0 := by linear_combination -t2
      exact sub_eq_zero.1 ((two_unit hP).mul_right_eq_zero.1 this)
    rw [hd]; exact q1
  · intro w hw hc P φ hO hφ
    rw [trρ _ (inv_mem hφ.1)]
    exact (frobVal H hP hS hw hc hO hφ).1
  · intro θ R hA hRZ hq Θ J r σ t hG s e hs hs' he hm
    obtain ⟨q, hqR, hr, hr', hqy⟩ := hq
    obtain ⟨h1, h2, h3⟩ := H.conj F s hs hs'
    have hin : ∀ g ∈ Gal F, s⁻¹ * g * s ∈ Gal F := fun g hg => by
      have : s⁻¹ * g * s = (s * s)⁻¹ * (s * g * s⁻¹) * (s * s) := by group
      rw [this]; exact mul_mem (mul_mem (inv_mem h2) (h1 g hg)) h2
    have hT := isHom_conjugateTwist_gal H.conj hs hs' hG.art.1 he
    have Lc := lift_conj lift h1
    have L1 := isLift_twist₂ lift hG.art.1 hG.art.2.1
    have L2 := isLift_twist₂ Lc hT (locallyConstantOn_conjugateTwist_gal H hP.pc.fin hs hs' hG.art.2.1 hm)
    have bc := second_eq_first_conj H hP hS hs hs'
    have sep := hS.run θ R Θ J r σ t s e hA hRZ hG hs hs' he hm
    have e2 : ∀ g, (conjugateTwistBlock s Θ e ρ g).val.trace = (cjT s Θ e g : c.T.R) * (ρ (s * g * s⁻¹)).val.trace :=
      fun g => trace_twist_eq_mul (cjT s Θ e) (fun g => ρ (s * g * s⁻¹)) g
    refine ⟨L1.hom, L2.hom, fun g hg => ?_, ?_⟩
    · rw [sep g hg, trace_twist_eq_mul, trρ g hg, e2, trρ _ (h1 g hg), bc g hg]
    · refine H.srj l E' c.T 2 (Gal F) (Gal F) (twistAux₂ Θ ρ) (conjugateTwistBlock s Θ e ρ) (residualTwist c.T Θ ρb)
        (residualTwist c.T (cjT s Θ e) fun g => ρb (s * g * s⁻¹)) hP.fd le_rfl L1.hom L2.hom L1 L2
        (irr_twist₂ hP.res.irr _) (irr_twist₂ (irr_conj hP.res.irr hin) _) ?_
      obtain ⟨hcR, hc, hlq, hqX⟩ := hA.cj q hqR
      have hcl : cP (E := F) q ∉ UnitaryTraceFormula.ovP F l := (hA.cj _ hcR).2.2.1
      obtain ⟨P, τ, N, ζ, hO, hτ, hN1, hN2, hpr, hval⟩ := H.ram l E' F θ q hA.ord hr hlq
      obtain ⟨-, v0, -, c0⟩ := H.inert l ι E E' F D ρb ab c w₀ X θ Θ s e q P τ hP hG.art hs hs' he hm hqX hlq hcl hc
        hO hτ
      have c0 := c0 hr'
      obtain ⟨o1, -, o3⟩ := h3 q P hO
      have hsτ := o3 τ hτ
      have zu := RankFourTraceIdentities.unit_root (E := E') hpr hN1 (by omega)
      refine ⟨τ, hτ.2, ?_⟩
      rw [trace_twist_eq_mul, e2, c0, v0, hval, Units.val_one, one_mul]
      rcases hqy with hqy | hqy
      · have hqZ : q ∉ D.Y ∪ X ∪ Z := fun hm => by
          simp only [Finset.mem_union] at hm
          rcases hm with (h | h) | h
          · exact hqy h
          · exact hqX h
          · exact Finset.disjoint_left.1 hRZ hqR h
        obtain ⟨ia, -⟩ := hS.inv q hqZ hlq hcl hc
        have a1 := ia 1 (one_mem _) τ (gen_mem (by simp) hO hτ)
        have a2 := ia 1 (one_mem _) _ (gen_mem (by simp) o1 hsτ)
        rw [one_mul] at a1 a2
        rw [trρ _ hτ.2, trρ _ hsτ.2, a1, a2, ha1,
          show algebraMap (OE E') c.T.R ζ * 2 - 2 = 2 * algebraMap (OE E') c.T.R (ζ - 1) by
            rw [map_sub, map_one]; ring]
        exact (two_unit hP).mul (zu.map _)
      · refine isUnit_of_residue_ne_zero₄ ?_
        rw [map_sub, map_mul, LocalLiftingRing.A.residueMap_algebraMap₃, residueMap_trace_eq_of_isLift_rankTwo lift hτ.2, residueMap_trace_eq_of_isLift_rankTwo lift hsτ.2, hqy P (Or.inl hO) τ hτ,
          hqy _ (Or.inr o1) _ hsτ]
        have h2 : (2 : kl l) ≠ 0 := by
          have := ((two_unit hP).map (LocalLiftingRing.A.rr c.T)).ne_zero
          have e : LocalLiftingRing.A.rr c.T (2 : c.T.R) = 2 := by
            rw [show (2 : c.T.R) = ((2 : ℕ) : c.T.R) by norm_num, map_natCast]; norm_num
          rwa [e] at this
        have hz : rs E' ζ - 1 ≠ 0 := by
          have := (zu.map (rs E')).ne_zero
          simpa using this
        simp only [Units.val_one, Matrix.trace_one, Fintype.card_fin, Nat.cast_ofNat]
        rw [show rs E' ζ * 2 - 2 = 2 * (rs E' ζ - 1) by ring]
        exact mul_ne_zero h2 hz

end LocalGlobalTorsion.T.UnramifiedFrobeniusForm
end
end
section

namespace LocalGlobalTorsion.T
theorem rankTwoFactorUnramified_of_galoisFamilyExists (hext : Ext) (hsep : Sep) (hspl : Spl) (hsrj : SurjectiveOfResidualTraceNe) (hgf : GaloisFamilyExistsUnramified) (hadm : AdmExU) (hcft : RayClassGaloisCharacters) : RankTwoFactorUnramified :=
  UnramifiedFrobeniusForm.core_hyp ⟨hext, hsep, hspl, hsrj, hgf, hadm, hcft, TwistedTraceFamily.conjF_holds₂, TwistedTraceFamily.galP_holds, TwistedTraceFamily.epsF_holds₂,
    UnramifiedFrobeniusForm.frobeniusCharacterValues_unramified TwistedTraceFamily.conjF_holds₂, UnramifiedFrobeniusForm.inertiaCharacterValues_unramified TwistedTraceFamily.conjF_holds₂, TwistedTraceFamily.ramEx_holds, UnramifiedFrobeniusForm.traceInertiaInvariance_unramified, TwistedTraceFamily.tOne_holds,
    TwistedTraceFamily.exS_holds⟩
end LocalGlobalTorsion.T
end
