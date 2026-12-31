import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Bundles.AnticyclotomicTori
import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.Layers.Main
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.BoundaryRing.QuotientGroups
noncomputable section
namespace ArtinSoluble.L.Rep
open R hiding Setting
open IsLocalRing Iwasawa
variable {p : ℕ} [Fact p.Prime] {D : Setting p} {X : Slice D.toR} [X.Principal]

variable (D) in
def edgeΓ : Edge p D.Γ := (⊥ : LagrangianBundles.Lev D).edge

variable (D) in
abbrev BoundaryRing (Λ : Type) [CommRing Λ] [IsLocalRing Λ] : Type := (edgeΓ D).𝔸 Λ

variable (D) in
def General (w : Place p) : Prop := ∀ φ, w.IsFrob D.K φ → D.B.ell φ ≠ 0

theorem BoundaryRing.ℓ_toΓ (g : D.GK) : (edgeΓ D).ℓ (D.toΓ g) = .ofAdd (D.B.ell g) := (LagrangianBundles.Lev.hasEll (⊥ : LagrangianBundles.Lev D)).ellOn_apply g

theorem BoundaryRing.eq_one_of_unr {K : LimitField p} (hK : IsFixedField K.toSubgroup) (a : K.toSubgroup →ₜ* Multiplicative ℤ_[p])
    (h : ∀ (w : Place p) x, x.1 ∈ w.I → a x = 1) (x) : a x = 1 := by
  have k (x : K.toSubgroup) (e : toAbsoluteGalois p x = 1) : a x = 1 := by
    refine IsFiniteZpModule.eq_one (p := p) fun U => ?_
    obtain ⟨y, hy, k⟩ := isFixedField_of_unramOutside (K := K) hK (isPrimeSet_empty _) (by simp)
      (L := ⟨(U.toSubgroup.comap a.toMonoidHom).map (Subgroup.subtype _), K.isOpen.isOpenMap_subtype_val _ (U.isOpen.preimage a.continuous)⟩)
      (fun w _ y hy => ⟨⟨y, hy.2⟩, Set.mem_of_eq_of_mem (s := (U : Set _)) (h w ⟨y, hy.2⟩ hy.1) (one_mem U), rfl⟩) x e
    exact (Subtype.ext k : y = x) ▸ hy
  obtain ⟨E, hE⟩ : ∃ E : Subgroup GQ, ∀ g, toAbsoluteGalois p g ∈ E ↔ g ∈ K :=
    ⟨K.toSubgroup.map (toAbsoluteGalois p).toMonoidHom, SetLike.ext_iff.1 (Subgroup.comap_map_eq_self (f := (toAbsoluteGalois p).toMonoidHom) (H := K.toSubgroup) hK)⟩
  have o : IsOpen (E : Set GQ) := ((toAbsoluteGalois p).continuous.isClosedMap.isQuotientMap (toAbsoluteGalois p).continuous toAbsGaloisRat_surjective).isOpen_preimage.1
    ((congrArg IsOpen (Set.ext hE : toAbsoluteGalois p ⁻¹' E = K)).mpr K.isOpen)
  let t : K.toSubgroup →ₜ* E := ⟨((toAbsoluteGalois p).toMonoidHom.comp (Subgroup.subtype _)).codRestrict E fun x => (hE x).2 x.2,
    ((toAbsoluteGalois p).continuous.comp continuous_subtype_val).subtype_mk _⟩
  have s (y : E) : t ⟨ofAbsGaloisRat p y, (hE _).1 (by simp)⟩ = y := Subtype.ext (toAbsGaloisRat_ofAbsGaloisRat _)
  obtain ⟨b, hb⟩ := BaseAux.descend t (fun y => ⟨_, s y⟩) a fun x e => k x (congrArg Subtype.val e)
  refine (hb x).symm.trans (ClassicalResults.padicInt_character_trivial_of_unramified o b (fun v y hy => ?_) _)
  rw [← s y, hb]; exact h (.ofQ p v) _ (Place.ofAbsGaloisRat_mem_I_ofQ.2 hy)

variable (D) in
theorem BoundaryRing.pow_mem (g : D.Γ) : ∃ n : ℕ, g ^ p ^ n ∈ (edgeΓ D).D := by
  have m w (x : D.GK) (h : x.1 ∈ Place.I w) : D.toΓ x ∈ (edgeΓ D).D := by
    by_cases k : w ∈ pPlaces p
    · exact Subgroup.mem_iSup_of_mem w (Subgroup.mem_iSup_of_mem k ⟨x, h, rfl⟩)
    · rw [show D.toΓ x = 1 from toTor_inertia k h]; exact one_mem _
  have c := (edgeΓ D).isClosed_D
  generalize (edgeΓ D).D = N at m c
  suffices IsOfFinOrder (g : D.Γ ⧸ N) from (IsFiniteZpModule.exists_pow_eq_one this).imp fun n => (QuotientGroup.eq_one_iff _).1
  obtain ⟨n, ⟨e⟩⟩ := IsFiniteZpModule.exists_basis (p := p) (G := (D.Γ ⧸ N) ⧸ CommGroup.torsion _)
  refine (QuotientGroup.eq_one_iff (N := CommGroup.torsion _) _).1 ((map_eq_one_iff e e.injective).1 (funext fun i => ?_))
  let f : D.Γ ⧸ N →* Multiplicative ℤ_[p] := (Pi.evalAddMonoidHom (fun _ => ℤ_[p]) i).toMultiplicative.comp (e.toMonoidHom.comp (QuotientGroup.mk' _))
  obtain ⟨g, rfl⟩ := toTor_surjective g
  exact BoundaryRing.eq_one_of_unr D.K_fixed (.comp ⟨f.comp (QuotientGroup.mk' N), IsFiniteZpModule.continuous (p := p) _⟩ D.toΓ)
    (fun w x h => (congrArg f ((QuotientGroup.eq_one_iff _).2 (m w x h))).trans (map_one f)) g

section
variable (Λ : Type) [CommRing Λ] [IsLocalRing Λ] [IsNoetherianRing Λ] [IsAdicComplete (maximalIdeal Λ) Λ] [PComplete p Λ]
theorem isCNL_boundaryRing : CA.IsCNL (BoundaryRing D Λ) := ((edgeΓ D).exists_isCompleteNoetherianLocal Λ (BoundaryRing.pow_mem D)).1
theorem pComplete_boundaryRing : PComplete p (BoundaryRing D Λ) := inferInstance
theorem isDomain_boundaryRing [IsDomain Λ] : IsDomain (BoundaryRing D Λ) := inferInstance
theorem flat_boundaryRing_iwasawa : Module.Flat (Iwasawa Λ D.Γ) (BoundaryRing D Λ) := inferInstance
attribute [instance] isCNL_boundaryRing pComplete_boundaryRing isDomain_boundaryRing flat_boundaryRing_iwasawa

theorem comap_maximalIdeal_boundaryRing : (maximalIdeal (BoundaryRing D Λ)).comap (algebraMap (Iwasawa Λ D.Γ) _) =
    (maximalIdeal Λ).map (algebraMap _ _) ⊔ augIdeal Λ {d | (edgeΓ D).ℓ d = 1} := 
  ((edgeΓ D).exists_isCompleteNoetherianLocal Λ (BoundaryRing.pow_mem D)).2.trans (congrArg (_ ⊔ augIdeal Λ ·) (Set.ext fun _ => and_iff_right trivial))

variable (D) in
def lineIdeal : Ideal (BoundaryRing D Λ) := (augIdeal Λ {d | (edgeΓ D).ℓ d = 1}).map (algebraMap (Iwasawa Λ D.Γ) _)

theorem isPrime_lineIdeal [IsDomain Λ] : (lineIdeal D Λ).IsPrime := by
  obtain ⟨Z, _, _, _, EZ, r, h, -, -, i, -, k⟩ := (edgeΓ D).exists_line Λ (BoundaryRing.pow_mem D)
  have := i.isMulTorsionFree EZ.ℓ.toMonoidHom
  rw [lineIdeal, ← k]; exact RingHom.ker_isPrime _

theorem BoundaryRing.eq_zero_of_line {a : Λ} (m : algebraMap Λ _ a ∈ lineIdeal D Λ) : a = 0 := by
  obtain ⟨Z, _, _, _, EZ, r, h, -, -, i, -, k⟩ := (edgeΓ D).exists_line Λ (BoundaryRing.pow_mem D)
  have := i.isMulTorsionFree EZ.ℓ.toMonoidHom
  rwa [lineIdeal, ← k, RingHom.mem_ker, h.map_coeff, FaithfulSMul.algebraMap_eq_zero_iff] at m
end

instance : PComplete p X.Λ := .of_mem _ X.p_mem_maximalIdeal
instance : IsLocalHom (Ideal.Quotient.mk X.𝔓) := .of_surjective _ Ideal.Quotient.mk_surjective

variable (X) in
def boundaryRingReduction : Reduction (BoundaryRing D X.Λ) (BoundaryRing D X.Λbar) where
  u := algebraMap _ _ (X.reduction D.Γ).u
  π := (edgeΓ D).spec (Ideal.Quotient.mk X.𝔓)
  surj := (edgeΓ D).spec_surjective _ Ideal.Quotient.mk_surjective
  ker := fun a => by
    rw [← RingHom.mem_ker, Edge.ker_spec, Ideal.mk_ker, congrArg (Ideal.map (algebraMap X.Λ (BoundaryRing D X.Λ))) X.span_u, Ideal.map_span, Set.image_singleton,
      Ideal.mem_span_singleton, IsScalarTower.algebraMap_apply X.Λ (Iwasawa X.Λ D.Γ)]; rfl
  reg := fun a h => (mul_eq_zero.1 h).resolve_left fun e =>
    one_ne_zero ((X.reduction D.Γ).reg 1 (by rw [(map_eq_zero_iff _ (edgeΓ D).algebraMap_injective).1 e, zero_mul]))

def under (x : PrimeSpectrum (BoundaryRing D X.Λbar)) : D.Pt X.toSliceRing := x.comap (algebraMap (Iwasawa X.Λbar D.Γ) _)

theorem boundaryRing_pi_algebraMap (a) : (boundaryRingReduction X).π (algebraMap _ _ a) = algebraMap _ _ ((X.reduction D.Γ).π a) := ((edgeΓ D).extends_spec _).eq a
theorem under_bot : under (X := X) ⊥ = ⊥ := PrimeSpectrum.ext (Ideal.comap_bot_of_injective _ (edgeΓ D).algebraMap_injective)

theorem BoundaryRing.ℓ_of_ptKer {x : PrimeSpectrum (BoundaryRing D X.Λbar)} {a} (h : a ∈ D.ptKer (under x)) : (edgeΓ D).ℓ a.2 = 1 := by
  have h1 := ((edgeΓ D).exists_isCompleteNoetherianLocal X.Λbar (BoundaryRing.pow_mem D)).2.le (le_maximalIdeal x.2.ne_top (R.Setting.mem_ptKer.1 h))
  have h2 := R.Setting.PointWeights.θtw_sub_one (X := X.toSliceRing) (G := D.Γ) a.1
  rw [R.Setting.PointWeights.bracket_apply] at h1
  rw [R.Setting.PointWeights.coe_θtw] at h1 h2
  generalize X.axis₀ (D.θ₀ a.1).1 = c at h1 h2
  have := (edgeΓ D).top.algebraMap_mem_I (a := c - 1) fun u => h2 (by simpa using u.map (algebraMap _ (Iwasawa X.Λbar D.Γ)))
  exact (((edgeΓ D).top.of_sub_one_mem_I_iff (Λ := X.Λbar)).1
    (Set.mem_of_eq_of_mem (by rw [map_sub, map_one]; ring) (sub_mem h1 (Ideal.mul_mem_left _ (Iwasawa.of _ a.2) this)))).2

theorem BoundaryRing.ℓ_wt {g} (h : g ∈ D.K) (j) : (edgeΓ D).ℓ (D.wt j g).2 = .ofAdd (D.B.ell g) := by
  rw [R.Setting.PointWeights.wt_eq j h]; exact BoundaryRing.ℓ_toΓ _

theorem BoundaryRing.noInv (x : PrimeSpectrum (BoundaryRing D X.Λbar)) {w : Place p} {g} (hw : g ∈ w.D) (hg : g ∈ D.K) (h : D.B.ell g ≠ 0) : D.NoInv (under x) w := fun j => by
  refine ⟨_, _root_.pow_mem hw _, R.Setting.PointWeights.pow_mem_K1 hg, fun k => h ?_⟩
  rw [R.Setting.PointWeights.wt_eq j (_root_.pow_mem hg _)] at k
  have : (edgeΓ D).ℓ (D.toΓ (⟨g, hg⟩ ^ (2 * p))) = 1 := BoundaryRing.ℓ_of_ptKer k
  rwa [map_pow, map_pow, pow_eq_one_iff_left (NeZero.ne _), BoundaryRing.ℓ_toΓ] at this

variable (X) in
def toBoundaryRing : X.O (⊥ : D.Pt X.toSliceRing) →+* (boundaryRingReduction X).O ⊥ :=
  (X.reduction D.Γ).map ⊥ (boundaryRingReduction X) ⊥ (algebraMap _ _) dvd_rfl fun a h => by
    rw [boundaryRing_pi_algebraMap] at h; exact (under_bot (X := X)).le h

theorem General.harmless {w} (h : General D w) (hg : D.Good w) (hd : w.IsDeep D.K) (x : PrimeSpectrum (BoundaryRing D X.Λbar)) :
    w ∈ Cube.harmlessSet (under x) := 
  .inr ⟨hg, (Place.exists_isFrob D.K w).elim fun φ k => BoundaryRing.noInv x k.mem_D k.1 (h φ k)⟩

variable (X) in
theorem exists_linePoint : ∃ x : PrimeSpectrum (BoundaryRing D X.Λbar), lineIdeal D X.Λ ≤ x.asIdeal.comap (boundaryRingReduction X).π ∧
    (under x).asIdeal.comap (algebraMap X.Λbar _) = ⊥ ∧ D.MemOpenSet (under x) := by
  obtain ⟨x, hx⟩ : ∃ x : PrimeSpectrum (BoundaryRing D X.Λbar), x.asIdeal = lineIdeal D X.Λbar := ⟨⟨_, isPrime_lineIdeal X.Λbar⟩, rfl⟩
  have z (a : X.Λbar) (h : algebraMap _ _ a ∈ (under x).asIdeal) : a = 0 :=
    BoundaryRing.eq_zero_of_line (D := D) _ (by rw [← hx, IsScalarTower.algebraMap_apply _ (Iwasawa X.Λbar D.Γ)]; exact h)
  refine ⟨x, Ideal.map_le_iff_le_comap.2 (augIdeal_le.2 fun g h => ?_), le_bot_iff.1 z, ?_, ?_, fun w hw => ?_⟩
  · rw [Ideal.mem_comap, Ideal.mem_comap, boundaryRing_pi_algebraMap, hx, map_sub (X.reduction D.Γ).π, map_one, show (X.reduction D.Γ).π (Iwasawa.of _ g) = _ from mapCoeff_of ..]
    exact Ideal.mem_map_of_mem _ (of_sub_one_mem_augIdeal h)
  · refine (R.Setting.memOpenSet_bot (X := X.toSliceRing)).axis.imp fun a => mt fun h => ?_
    rw [R.Setting.mem_ptKer, R.Setting.PointWeights.bracket_apply, map_one, mul_one, R.Setting.PointWeights.coe_θtw,
      ← map_one (algebraMap X.Λbar (Iwasawa X.Λbar D.Γ)), ← map_sub] at h ⊢
    rw [z _ h, map_zero]; exact zero_mem _
  · obtain ⟨g, -, hg, h⟩ := D.B.exists_ell_ne D.K1 (D.B.place_mem 1)
    refine ⟨g, hg, fun k => h ?_⟩
    simpa [Prod.snd_prod, BoundaryRing.ℓ_wt (D.K1_le_K hg), NeZero.ne p] using BoundaryRing.ℓ_of_ptKer k
  · obtain ⟨g, a, b, c⟩ := D.B.exists_ell_ne D.K hw
    exact BoundaryRing.noInv x (w.I_le_D a) b c

def boundarySite (s : Layers.Site D.toR (X.reduction D.Γ)) : Layers.Site D.toR (boundaryRingReduction X) :=
  { s with dvd := map_natCast (algebraMap (Iwasawa X.Λ D.Γ) (BoundaryRing D X.Λ)) p ▸ map_dvd _ s.dvd }

end ArtinSoluble.L.Rep
