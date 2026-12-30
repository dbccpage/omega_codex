import Gln.ArtinConjecture.GaloisFields.Families.HidaNeighbourhood.AbstractSeparation
import Gln.ArtinConjecture.GaloisFields.Families.HidaNeighbourhood.Statements
import Gln.ArtinConjecture.GaloisFields.Families.AuxiliaryFamilies.UniquenessThroughGoodPoint
import Gln.ArtinConjecture.GaloisFields.Families.Bases.OccurringPointsFinite
import Gln.ArtinConjecture.GaloisFields.Families.EtaleNeighbourhood.OccurringPoints
import Gln.ArtinConjecture.GaloisFields.Families.HidaLimit.LimitFormula
set_option autoImplicit false
set_option linter.style.haveILetI false
open Filter Topology Polynomial
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.ComponentSeparation
open ArtinGalois.Fam ArtinGalois.Fam.HidaExistenceSeparation ArtinGalois.Fam.NearbyPoints
open DworkFamily.St (Ql)

section jt
variable {B : Base} {D : Datum B} {c : Coef B}

def iwasawaBaseThrough (b : FiniteOrderDiamondBase D c) (l : bS D c →+* WeightDiamondIwasawaAlgebra D c) (hl : ∀ s x, IsLimS D c s x ↔ l s = x) (f : WeightDiamondIwasawaAlgebra D c →+* WeightIwasawaAlgebra D b.c')
    (hf : b.IsTo f) : Bse D c where
  A := WeightIwasawaAlgebra D b.c'
  s := f.comp l
  kind := Or.inr ⟨b, RingEquiv.refl _, f, hf, Or.inl fun x z h => by simp [(hl x z).1 h]⟩

theorem xi_reduced (bb : Bse D c) {H : Type} (C : Cx D c H) : IsReduced (bb.X C) := by
  refine ⟨fun x ⟨n, hn⟩ => ?_⟩
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem] at hn
  rw [Ideal.Quotient.eq_zero_iff_mem]
  refine Ideal.mem_sInf.2 fun P hP => ?_
  have h1 := Ideal.mem_sInf.1 hn hP
  obtain ⟨L, hL, y, rfl, -⟩ := hP
  rw [RingHom.mem_ker, map_pow] at h1
  exact RingHom.mem_ker.2 (IsReduced.eq_zero _ ⟨n, h1⟩)

theorem T_ext (bb : Bse D c) {L : Type} [CommRing L] (φ ψ : bb.T →+* L)
    (ha : ∀ a, φ (algebraMap bb.A bb.T a) = ψ (algebraMap bb.A bb.T a)) (hi : ∀ t, φ (bb.incl t) = ψ (bb.incl t)) :
    φ = ψ := by
  refine RingHom.ext fun w => ?_
  induction w using TensorProduct.induction_on with
  | zero => simp
  | tmul a t =>
    have : (a ⊗ₜ[bS D c] t : bb.T) = algebraMap bb.A bb.T a * bb.incl t := by
      simp [Bse.incl, Algebra.TensorProduct.algebraMap_apply]
    rw [this, map_mul, map_mul, ha, hi]
  | add u v hu hv => rw [map_add, map_add, hu, hv]

set_option maxHeartbeats 800000 in
theorem main : ArtinGalois.Fam.NearbyPoints.NearSep := by
  unfold ArtinGalois.Fam.NearbyPoints.NearSep
  intro _ hH _ h13one _ _ _ _ B D c 𝔊 φ0 𝓕 b Z hZ Zn _ χ y Fs hy _ s P hsd _
  have hUp : Up := hH.1
  have hS : WeightRingProperties := hH.2.2.1
  obtain ⟨H, C, rfl, hC0, -⟩ := hUp.spec B D c 𝔊 𝓕.ok.1 𝓕.can
  obtain ⟨i1, i2, i3⟩ := ArtinGaloisProofs.F11_one.SW_isDomain_isIntegrallyClosed_isNoetherianRing (D := D) b.c'
  have hcz : CharZero (WeightIwasawaAlgebra D b.c') := RingHom.charZero (y.comp Z.bB)
  obtain ⟨-, ⟨l, -, hl⟩, -, -, -, hbf, -⟩ := hS B D c
  obtain ⟨f, hf, hfu⟩ := hbf b
  set bb := iwasawaBaseThrough b l hl f hf with hbb
  haveI : IsDomain bb.A := i1
  haveI : IsIntegrallyClosed bb.A := i2
  haveI : IsNoetherianRing bb.A := i3
  haveI : CharZero bb.A := hcz
  haveI : Module.Finite bb.A (bb.X C) := ArtinGaloisProofs.f6_64.x_finite bb C hC0
  haveI : IsNoetherianRing (bb.X C) :=
    isNoetherian_of_tower bb.A (isNoetherian_of_isNoetherianRing_of_finite bb.A (bb.X C))
  haveI : IsReduced (bb.X C) := xi_reduced bb C
  have hs : ∀ u, bb.s u = f (l u) := fun _ => rfl
  obtain ⟨Φ, hΦa, hΦi⟩ := ArtinGaloisProofs.F8F_rec.lift_base bb (algebraMap (WeightIwasawaAlgebra D b.c') Z.Z) (Z.ρ.comp 𝓕.π) (fun u => by
    show Z.ρ (𝓕.π (levelwiseAlgebraMap D c u)) = algebraMap _ Z.Z (f (l u))
    rw [𝓕.compat u (l u) ((hl u (l u)).2 rfl)]
    exact hZ.1 f hf (l u))
  have hΦs : Function.Surjective Φ := fun z => by
    have hz : z ∈ Algebra.adjoin (WeightIwasawaAlgebra D b.c') (Set.range Z.ρ) := by rw [Z.gen]; trivial
    induction hz using Algebra.adjoin_induction with
    | mem x hx =>
      obtain ⟨t, rfl⟩ := hx
      obtain ⟨t', rfl⟩ := 𝓕.surj t
      exact ⟨bb.incl t', hΦi t'⟩
    | algebraMap r => exact ⟨_, hΦa r⟩
    | add x y _ _ hx hy =>
      obtain ⟨u, rfl⟩ := hx
      obtain ⟨v, rfl⟩ := hy
      exact ⟨u + v, map_add _ _ _⟩
    | mul x y _ _ hx hy =>
      obtain ⟨u, rfl⟩ := hx
      obtain ⟨v, rfl⟩ := hy
      exact ⟨u * v, map_mul _ _ _⟩
  have hinjΦ : Function.Injective (Φ.comp (algebraMap bb.A bb.T)) := fun a a' h => Z.inj (by
    simp only [RingHom.comp_apply, hΦa] at h; exact h)
  have hgoodΦ : C.Good (((algebraMap Z.Z (FractionRing Z.Z)).comp Φ).comp bb.incl) := by
    have : ((algebraMap Z.Z (FractionRing Z.Z)).comp Φ).comp bb.incl =
        (algebraMap Z.Z (FractionRing Z.Z)).comp (Z.ρ.comp 𝓕.π) := RingHom.ext fun t => by
      simp only [RingHom.comp_apply, hΦi]
    rw [this]
    exact hZ.2
  have hmin := ArtinGaloisProofs.AnchorFamilyExistence.min_of_good (C := C) hC0 hUp.f64 bb Φ hinjΦ hgoodΦ
  have hXI : bb.OccurringPointsIdeal C ≤ RingHom.ker Φ := hmin.1.2
  rw [Ideal.minimalPrimes_eq_comap] at hmin
  obtain ⟨Q0, hQ0, hQc⟩ := hmin
  let Φ' : bb.X C →+* Z.Z := Ideal.Quotient.lift (bb.OccurringPointsIdeal C) Φ (fun a ha => RingHom.mem_ker.1 (hXI ha))
  have hΦ'mk : ∀ a, Φ' (Ideal.Quotient.mk _ a) = Φ a := fun a => Ideal.Quotient.lift_mk _ _ _
  have hkerIffMem : ∀ x, Φ' x = 0 ↔ x ∈ Q0 := fun x => by
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [hΦ'mk, ← RingHom.mem_ker, ← hQc, Ideal.mem_comap]
  have halgX : ∀ a, algebraMap bb.A (bb.X C) a = Ideal.Quotient.mk _ (algebraMap bb.A bb.T a) := fun _ => rfl
  let jZ := algebraMap Z.Z Z.bar
  let Yw : (Z.bar →+* Ql B.p) → (bb.X C →+* Ql B.p) := fun w => (w.comp jZ).comp Φ'
  have hYle : ∀ w, Q0 ≤ RingHom.ker (Yw w) := fun w x hx => by
    rw [RingHom.mem_ker]
    show w (jZ (Φ' x)) = 0
    rw [(hkerIffMem x).2 hx, map_zero, map_zero]
  have hYa : ∀ w a, Yw w (algebraMap bb.A (bb.X C) a) = w (Z.bB a) := fun w a => by
    show w (jZ (Φ' _)) = _
    rw [halgX, hΦ'mk, hΦa]; rfl
  have hYi : ∀ w t, Yw w (Ideal.Quotient.mk _ (bb.incl t)) = w (Z.bT (𝓕.π t)) := fun w t => by
    show w (jZ (Φ' _)) = _
    rw [hΦ'mk, hΦi]; rfl
  set σ : bb.X C := Ideal.Quotient.mk _ (bb.incl s) with hσ
  set y0 := Yw y with hy0
  have hgood : C.Good (y.comp (Z.bT.comp 𝓕.π)) := hy.2.1
  have hpt : bb.pt C y0 = y.comp (Z.bT.comp 𝓕.π) := RingHom.ext fun t => hYi y t
  have hsimple : C.Simple D.β (bb.pt C y0) := by rw [hpt]; exact hgood.2.1.1
  have hinjQ0 : Function.Injective ((Ideal.Quotient.mk Q0).comp (algebraMap bb.A (bb.X C))) := fun a a' h => by
    simp only [RingHom.comp_apply] at h
    rw [Ideal.Quotient.eq, ← hkerIffMem, map_sub, sub_eq_zero, halgX, halgX, hΦ'mk, hΦ'mk, hΦa, hΦa] at h
    exact Z.inj h
  have huniq := (h13one B D c H C hC0 bb (Ql B.p) y0 hsimple Q0 hQ0 (hYle y) hinjQ0).1
  obtain ⟨g, hg, het, -⟩ := hUp.f63 B D c H C hC0 bb (Ql B.p) y0 hsimple (Or.inl (by rw [hpt]; exact hgood.2.1))
  have hsep : ∀ y1 : bb.X C →+* Ql B.p, y1.comp (algebraMap bb.A (bb.X C)) = y0.comp (algebraMap bb.A (bb.X C)) →
      y1 σ = y0 σ → y1 = y0 := by
    intro y1 hb1 hv1
    have hocc : C.OccursInDegree D.β ((y1.comp (Ideal.Quotient.mk _)).comp bb.incl) :=
      ArtinGaloisProofs.f6_63u.occurs_of_ideal_le_ker C hUp.occurringPointsClosed₂ hC0 bb (y1.comp (Ideal.Quotient.mk _)) (fun a ha => by
        rw [RingHom.mem_ker, RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem.2 ha, map_zero])
    have hb1' : ∀ a, y1 (algebraMap bb.A (bb.X C) a) = y (Z.bB a) := fun a => by
      rw [← hYa y a]; exact RingHom.congr_fun hb1 a
    have he := hsd.2.2.2.2 ((y1.comp (Ideal.Quotient.mk _)).comp bb.incl) hocc (fun f' hf' u z hz => by
        obtain rfl : f' = f := hfu f' hf'
        simp only [RingHom.comp_apply]
        rw [ArtinGaloisProofs.F8F_rec.incl_levelwiseAlgebraMap₂, ← halgX, hb1', hs, (hl u z).1 hz]) (by
        simp only [RingHom.comp_apply]
        rw [← hσ, hv1, hy0, hYi])
    refine Ideal.Quotient.ringHom_ext (T_ext bb _ _ (fun a => ?_) (fun t => ?_))
    · simp only [RingHom.comp_apply]
      rw [← halgX, hb1', hYa]
    · have := RingHom.congr_fun he t
      simp only [RingHom.comp_apply] at this ⊢
      rw [this, hYi]
  obtain ⟨e, he0, heP⟩ := abs_sep (B := bb.A) (R := bb.X C) (L := Ql B.p) hH.2.2.2.2.2.1 σ Q0 hQ0 hinjQ0 y0
    (hYle y) huniq g hg (by haveI := het; infer_instance) hsep
  refine ⟨jZ (Φ' e), he0, fun χ' y' Fs' _ hne => ?_⟩
  intro y'' hocc hbase hval
  obtain ⟨W, hWa, hWi⟩ := ArtinGaloisProofs.F8F_rec.lift_base bb (show bb.A →+* Ql B.p from y'.comp Z.bB) y'' (fun u => by
    show y'' (levelwiseAlgebraMap D c u) = y' (Z.bB (f (l u)))
    exact hbase f hf u (l u) ((hl u (l u)).2 rfl))
  have hWle : bb.OccurringPointsIdeal C ≤ RingHom.ker W := fun a ha => by
    have hoccW : C.OccursInDegree D.β (W.comp bb.incl) := by
      have : W.comp bb.incl = y'' := RingHom.ext hWi
      rw [this]; exact hocc
    exact Ideal.mem_sInf.1 ha ⟨Ql B.p, inferInstance, W, rfl, hoccW⟩
  let W' : bb.X C →+* Ql B.p := Ideal.Quotient.lift _ W (fun a ha => RingHom.mem_ker.1 (hWle ha))
  have hW'mk : ∀ a, W' (Ideal.Quotient.mk _ a) = W a := fun a => Ideal.Quotient.lift_mk _ _ _
  have heq := heP (Yw y') W' (hYle y') hne (RingHom.ext fun a => by
      simp only [RingHom.comp_apply]
      rw [halgX, hW'mk, hWa, ← halgX, hYa]; rfl) (by
      rw [hσ, hW'mk, hWi, hYi, hval])
  refine RingHom.ext fun t => ?_
  have := RingHom.congr_fun heq (Ideal.Quotient.mk _ (bb.incl t))
  rw [hW'mk, hWi, hYi] at this
  exact this

end jt
end ArtinGaloisProofs.ComponentSeparation
