import Gln.ArtinConjecture.GaloisFields.Families.CyclicAction.PermutationMap
set_option autoImplicit false
open IsDedekindDomain NumberField DworkFamily.St ArtinGalois.Fam
open scoped Pointwise Classical
noncomputable section
namespace ArtinGaloisProofs.rk_cyc
variable [CanP] {B : Base} {D D' : Datum B} (L : DatumLiesOver D D') (γ : AbsGaloisRat) (hγF : γ ∈ Gal D.F)
  (hn : ∀ g ∈ Gal D.F, ∀ x ∈ D'.F, g x ∈ D'.F)

omit [CanP] in
theorem fixF {A : Fld} {g : AbsGaloisRat} (hg : g ∈ Gal A) : ∀ x ∈ A, g x = x := fun x hx =>
  (IntermediateField.mem_fixingSubgroup_iff _ _).1 hg x hx

def gR : D'.F ≃+* D'.F := restrictToStableField D'.F γ (hn γ hγF) (hn γ⁻¹ (inv_mem hγF))

def eP : D'.P ≃ D'.P where
  toFun v := ⟨plMap (RingOfIntegers.mapRingEquiv (gR γ hγF hn)) v.1, by
    obtain ⟨u, hu, hov⟩ := (L.hP v.1).1 v.2
    exact (L.hP _).2 ⟨u, hu, liesOver_plMap γ D.F D'.F _ (coe_mapRingEquiv_restrictToStableField _ _ _ _) (fixF hγF) v.1 u hov⟩⟩
  invFun v := ⟨plMap (RingOfIntegers.mapRingEquiv (gR γ hγF hn)).symm v.1, by
    obtain ⟨u, hu, hov⟩ := (L.hP v.1).1 v.2
    exact (L.hP _).2 ⟨u, hu, liesOver_plMap γ⁻¹ D.F D'.F _ (coe_ringOfIntegersEquiv_symm _ γ _ (coe_mapRingEquiv_restrictToStableField _ _ _ _)) (fixF (inv_mem hγF))
      v.1 u hov⟩⟩
  left_inv v := Subtype.ext (HeightOneSpectrum.ext (Ideal.map_of_equiv (RingOfIntegers.mapRingEquiv (gR γ hγF hn))))
  right_inv v := Subtype.ext (HeightOneSpectrum.ext
    (Ideal.map_of_equiv (RingOfIntegers.mapRingEquiv (gR γ hγF hn)).symm))

theorem valuation_eP_gR (v : D'.P) (x : D'.F) :
    (eP L γ hγF hn v).1.valuation D'.F (gR γ hγF hn x) = v.1.valuation D'.F x :=
  val_map (gR γ hγF hn) v.1 _ rfl x

def tI (n : ℕ) (i : Fin D'.r) : Fin D'.r :=
  if h : ∃ i', plMap (RingOfIntegers.mapRingEquiv (gR γ hγF hn)) (D'.q i n) = D'.q i' n then h.choose else i

def πI (i : Fin D'.r) : Fin D'.r := (ev_const fun n => tI γ hγF hn n i).choose

theorem πI_eq (i i' : Fin D'.r) (h : ∀ᶠ n in NatHyperfilter₂, MvP γ (D'.q i n) (D'.q i' n)) : πI γ hγF hn i = i' := by
  obtain ⟨n, h1, h2⟩ := (h.and (ev_const fun n => tI γ hγF hn n i).choose_spec).exists
  have e := eq_plMap_of_moves_place γ D'.F (RingOfIntegers.mapRingEquiv (gR γ hγF hn))
    (coe_mapRingEquiv_restrictToStableField D'.F γ (hn γ hγF) (hn γ⁻¹ (inv_mem hγF))) _ _ h1
  have ex : ∃ i'', plMap (RingOfIntegers.mapRingEquiv (gR γ hγF hn)) (D'.q i n) = D'.q i'' n := ⟨i', e.symm⟩
  have ht : tI γ hγF hn n i = ex.choose := dif_pos ex
  have hq : D'.q (tI γ hγF hn n i) n = D'.q i' n := by rw [ht, ← ex.choose_spec, e]
  have h3 := D'.hq (a₁ := (tI γ hγF hn n i, n)) (a₂ := (i', n)) hq
  have h4 : tI γ hγF hn n i = i' := (Prod.ext_iff.1 h3).1
  rw [← h4]
  exact h2.symm

def sig : WeightGroup D' × Dg D' →* WeightGroup D' × Dg D' :=
  MonoidHom.prodMap (torsionQuotientMap D'.P (gR γ hγF hn) (eP L γ hγF hn) (valuation_eP_gR L γ hγF hn)) (dmap D'.r B.p (πI γ hγF hn))

theorem sig_cont : Continuous (sig L γ hγF hn) :=
  (continuous_qmap _ _ _ _).prodMap (continuous_dmap _ _ _)

theorem sig_W (v v' : D'.P) (x x' : D'.F) (u : (v.1.adicCompletionIntegers D'.F)ˣ)
    (u' : (v'.1.adicCompletionIntegers D'.F)ˣ) (hm : MvP γ v.1 v'.1) (hx : (x' : Qb) = γ x)
    (hu : ((u : v.1.adicCompletionIntegers D'.F) : v.1.adicCompletion D'.F) = algebraMap D'.F _ x)
    (hu' : ((u' : v'.1.adicCompletionIntegers D'.F) : v'.1.adicCompletion D'.F) = algebraMap D'.F _ x') :
    sig L γ hγF hn (QuotientGroup.mk (atv v u), 1) = (QuotientGroup.mk (atv v' u'), 1) := by
  have hv : eP L γ hγF hn v = v' := Subtype.ext (eq_plMap_of_moves_place γ D'.F (RingOfIntegers.mapRingEquiv (gR γ hγF hn))
    (coe_mapRingEquiv_restrictToStableField D'.F γ (hn γ hγF) (hn γ⁻¹ (inv_mem hγF))) _ _ hm).symm
  subst hv
  have hgx : gR γ hγF hn x = x' := Subtype.ext hx.symm
  have hU : umap (gR γ hγF hn) v.1 (eP L γ hγF hn v).1 (valuation_eP_gR L γ hγF hn v) u = u' := by
    apply Units.ext; apply Subtype.ext
    rw [coe_umap_eq_algebraMap _ _ _ _ u x hu, hgx, hu']
  refine Prod.ext ?_ (show dmap D'.r B.p (πI γ hγF hn) 1 = 1 from map_one _)
  show torsionQuotientMap _ _ _ _ (QuotientGroup.mk (Pi.mulSingle v u)) = QuotientGroup.mk (Pi.mulSingle (eP L γ hγF hn v) u')
  rw [torsionQuotientMap_mk, pmap_single, hU]

theorem sig_D (i i' : Fin D'.r) (h : ∀ᶠ n in NatHyperfilter₂, MvP γ (D'.q i n) (D'.q i' n)) (z : ℤ_[B.p]) :
    sig L γ hγF hn (1, Multiplicative.ofAdd (Pi.single i z)) = (1, Multiplicative.ofAdd (Pi.single i' z)) := by
  refine Prod.ext (show torsionQuotientMap D'.P (gR γ hγF hn) (eP L γ hγF hn) (valuation_eP_gR L γ hγF hn) 1 = 1 from map_one _) ?_
  show Multiplicative.ofAdd (coordinatePushforward D'.r B.p (πI γ hγF hn) (Pi.single i z)) = _
  rw [dadd_pi_single, πI_eq γ hγF hn i i' h]

end ArtinGaloisProofs.rk_cyc
