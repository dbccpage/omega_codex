import Gln.ArtinConjecture.AllFields.SphereSpectrum.SmithTheory.LatticeSpaceDefs
import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.Basic.BorelIwasawa
noncomputable section
namespace ArtinAllFields.SphereSpectrum.SmithTheory.InducedSpace₂
open Ch ArtinAllFields.Cx ArtinAllFields.Cx.Lc ArtinAllFields.Cx.BorelIwasawa Topology Function Space
variable {p N : ℕ} {K R Q : Type} [Field K] [NumberField K] [CommRing R] (X : Side p K) (S : Set (Pl K)) {θ : Torus N K →* Equiv.Perm Q}

def stabilizerDiagonal : standardFlagStabilizer p N S →* Torus N K :=
  ((part S).compLeft _).comp ((tor X).comp (((part S).comp (standardFlagStabilizer p N S).subtype).codRestrict _ fun h => h.2.1))

variable {X S} {a a' : GA K N} {q q' : Q}

theorem stabilizerDiagonal_eq {h : standardFlagStabilizer p N S} {t} (k : X.IsTri (part S h.1) t) : stabilizerDiagonal X S h = part S ∘ t := congrArg (part S ∘ ·) ((isTri_iff_tor X).1 k).2

theorem dia_part_of_isTri {b : GA K N} {t} (k : X.IsTri b t) (h) : stabilizerDiagonal X S ⟨part S b, h⟩ = part S ∘ t := by
  rw [stabilizerDiagonal_eq (h := ⟨part S b, h⟩) (isTri_part X (isTri_part X k S) S)]; funext i; simp [part_part]

theorem dia_part_compl_eq_one (u : GA K N) (h) : stabilizerDiagonal X S ⟨part Sᶜ u, h⟩ = 1 := by
  rw [stabilizerDiagonal_eq (t := 1) (by simp [part_part, Side.IsTri])]; funext i; simp

variable (X) in
theorem isLocallyConstant_comp_dia [Fact p.Prime] {D : Type} {f : Torus N K → D} (sm : Smooth S f) : IsLocallyConstant fun h => f (stabilizerDiagonal X S h) :=
  IsLocallyConstant.comp_continuous (g := fun t => f (part S ∘ t)) sm
    ((continuous_tor X).comp (((continuous_part S).comp continuous_subtype_val).subtype_mk fun h : standardFlagStabilizer p N S => h.2.1))

theorem mk_flag {b t} (k : X.IsTri b t) (a q) : mk X S θ (a * part S b) q = mk X S θ a (θ (part S ∘ t) q) := Quot.sound (.flag q a b t k)

theorem mk_lat {u} (k : u ∈ cong p K N) (a q) : mk X S θ (a * part Sᶜ u) q = mk X S θ a q := Quot.sound (.lat q a u k)

theorem mk_mul (a : GA K N) (h : standardFlagStabilizer p N S) (q) : mk X S θ (a * h) q = mk X S θ a (θ (stabilizerDiagonal X S h) q) := by
  have := (mk_lat (X := X) (S := S) (θ := θ) (mem_stb_iff_part_mem.1 h.2).2 _ q).trans (mk_flag (isTri_tor X ⟨part S h.1, h.2.1⟩) a q)
  simp only [part_part, Set.inter_self, mul_assoc, part_mul_compl] at this
  exact this

theorem mk_eq : mk X S θ a q = mk X S θ a' q' ↔ ∃ h : standardFlagStabilizer p N S, a = a' * h ∧ θ (stabilizerDiagonal X S h) q = q' := by
  refine ⟨fun e => ?_, by rintro ⟨h, rfl, rfl⟩; exact mk_mul ..⟩
  suffices ∀ x y, Relation.EqvGen (Space.Rel X S θ) x y → ∃ h : standardFlagStabilizer p N S, x.2 = y.2 * h ∧ θ (stabilizerDiagonal X S h) x.1 = y.1 from this _ _ (Quot.eqvGen_exact e)
  intro x y e
  induction e with
  | rel x y e =>
    cases e with
    | flag q a b t k => exact ⟨⟨_, part_mem_stb_of_mem_borel ((isTri_iff X).1 k).1⟩, rfl, by rw [dia_part_of_isTri k]⟩
    | lat q a u k => exact ⟨⟨_, part_compl_mem_stb_of_mem_cong k⟩, rfl, by rw [dia_part_compl_eq_one, map_one]; rfl⟩
  | refl => exact ⟨1, by simp⟩
  | symm x y _ i => obtain ⟨h, e, f⟩ := i; exact ⟨h⁻¹, by simp [e, ← f]⟩
  | trans x y z _ _ i j => obtain ⟨h, e, f⟩ := i; obtain ⟨k, e', f'⟩ := j; exact ⟨k * h, by simp [e, e', f, f', mul_assoc]⟩

theorem mk_left (e : mk X S θ a q = mk X S θ a' q') (g) : mk X S θ (g * a) q = mk X S θ (g * a') q' := by
  obtain ⟨h, rfl, rfl⟩ := mk_eq.1 e; rw [← mul_assoc, mk_mul]

theorem mk_inj (a) : Injective (mk X S θ a) := fun q q' e => by
  obtain ⟨h, k, rfl⟩ := mk_eq.1 e
  obtain rfl : h = 1 := by simpa using k
  simp

theorem congr_mk {D : Type} (F : GA K N → Q → D) (h₁ : ∀ a q b t, X.IsTri b t → F (a * part S b) q = F a (θ (part S ∘ t) q))
    (h₂ : ∀ a q, ∀ u ∈ cong p K N, F (a * part Sᶜ u) q = F a q) (e : mk X S θ a q = mk X S θ a' q') : F a q = F a' q' :=
  congrArg (Quot.lift (r := Space.Rel X S θ) (fun x => F x.2 x.1) fun _ _ r => by cases r; exacts [h₁ _ _ _ _ ‹_›, h₂ _ _ _ ‹_›]) e

theorem mk_out (y : Space X S θ) : mk X S θ (Quot.out y).2 (Quot.out y).1 = y := Quot.out_eq y

theorem lat_iff : (a : Lat p N S) = a' ↔ part Sᶜ (a⁻¹ * a') ∈ cong p K N := QuotientGroup.eq

theorem lat_left (a b : GA K N) : ((a * part S b : GA K N) : Lat p N S) = a := lat_iff.2 (by simp [part_part])

theorem lat_of (a q) : (mk X S θ a q).lat = (a : Lat p N S) :=
  congr_mk (fun a _ => (a : Lat p N S)) (fun a _ b _ _ => lat_left a b)
    (fun a _ _ h => QuotientGroup.mk_mul_of_mem a (Subgroup.mem_comap.2 (part_mem_cong _ (part_mem_cong _ h)))) (mk_out (mk X S θ a q))

@[fun_prop] theorem continuous_mk (q) : Continuous (mk X S θ · q) := continuous_quot_mk.comp continuous_sigmaMk

theorem isOpen_iff {U : Set (Space X S θ)} : IsOpen U ↔ ∀ q, IsOpen {a | mk X S θ a q ∈ U} :=
  isOpen_sigma_iff (s := Quot.mk (Space.Rel X S θ) ⁻¹' U)

theorem continuous_of {D : Type} [TopologicalSpace D] {φ : Space X S θ → D} (h : ∀ q, Continuous fun a => φ (mk X S θ a q)) : Continuous φ :=
  ⟨fun _ o => isOpen_iff.2 fun q => o.preimage (h q)⟩

theorem lc_of {D : Type} {φ : Space X S θ → D} (h : ∀ q, IsLocallyConstant fun a => φ (mk X S θ a q)) : IsLocallyConstant φ :=
  fun U => isOpen_iff.2 fun q => h q U

theorem continuous_mk₂ {D : Type} [TopologicalSpace D] {s : D → GA K N} {c : D → Q} (hs : Continuous s) (hc : IsLocallyConstant c) :
    Continuous fun x => mk X S θ (s x) (c x) := continuous_iff_continuousAt.2 fun x =>
  ((continuous_mk (c x)).comp hs).continuousAt.congr ((hc.eventually_eq x).mono fun y e => congrArg (mk X S θ (s y)) e.symm)

theorem secondCountable_adelicGeneralLinear : SecondCountableTopology (GA K N) := by
  have : Countable K := (Module.finBasis ℚ K).equivFun.injective.countable
  have := (ArtinSoluble.Z.K.Ad.dense_diag (k := K) (n := Fin N)).separableSpace'
  have := (ArtinSoluble.Z.K.Ad.hasBasis_box (0 : Fin N → Af K)).isCountablyGenerated
  have H (A : Type) [AddCommGroup A] [TopologicalSpace A] [IsTopologicalAddGroup A] [TopologicalSpace.SeparableSpace A]
      [(𝓝 (0 : A)).IsCountablyGenerated] : SecondCountableTopology A :=
    let := IsTopologicalAddGroup.rightUniformSpace A
    have : (uniformity A).IsCountablyGenerated := Filter.comap.isCountablyGenerated ..
    UniformSpace.secondCountable_of_separable A
  have := H (Fin N → Af K)
  have : SecondCountableTopology (Mat K N N) := inferInstanceAs (SecondCountableTopology (Fin N → Fin N → Af K))
  have := (MulOpposite.opHomeomorph (M := Mat K N N)).symm.secondCountableTopology
  exact Units.isEmbedding_embedProduct.secondCountableTopology

theorem exists_of_isSec [Fact p.Prime] (sm : Smooth S θ) {σ} (hσ : Ind.IsSec (standardFlagStabilizer p N S) σ) : ∃ (s : Space X S θ → GA K N) (c : Space X S θ → Q),
    Continuous s ∧ IsLocallyConstant c ∧ (∀ y, mk X S θ (s y) (c y) = y) ∧ ∀ a q, s (mk X S θ a q) = σ a := by
  have H (a q) : mk X S θ (σ a) (θ (stabilizerDiagonal X S ⟨_, hσ.mem a⟩) q) = mk X S θ a q := by rw [← mk_mul, mul_inv_cancel_left]
  have (y : Space X S θ) : ∃ s c, mk X S θ s c = y ∧ ∀ a q, mk X S θ a q = y → s = σ a := by
    obtain ⟨a, q, rfl⟩ := mk_surjective y
    exact ⟨_, _, H a q, fun b r e => by obtain ⟨h, rfl, -⟩ := mk_eq.1 e; exact (hσ.inv _ _ h.2).symm⟩
  choose s c e hs using this
  replace hs (a q) := hs _ a q rfl
  have hc (a q) : c (mk X S θ a q) = θ (stabilizerDiagonal X S ⟨_, hσ.mem a⟩) q := mk_inj (X := X) (S := S) (θ := θ) (σ a) (by rw [H, ← hs a q, e])
  refine ⟨s, c, continuous_of fun q => by simpa only [hs] using hσ.cont, lc_of fun q => ?_, e, hs⟩
  simp only [hc]
  exact ((isLocallyConstant_comp_dia X sm).comp_continuous ((hσ.cont.inv.mul continuous_id).subtype_mk hσ.mem)).comp (· q)

variable [Fact p.Prime]

variable (X) in
theorem exists_sec (sm : Smooth S θ) : ∃ (s : Space X S θ → GA K N) (c : Space X S θ → Q),
    Continuous s ∧ IsLocallyConstant c ∧ ∀ y, mk X S θ (s y) (c y) = y := by
  obtain ⟨σ, hσ⟩ := BorelIwasawa.tower.exists_sec (isClosed_stb_coe (p := p) (N := N) (S := S))
  obtain ⟨s, c, h₁, h₂, h₃, -⟩ := exists_of_isSec (X := X) sm hσ
  exact ⟨s, c, h₁, h₂, h₃⟩

variable (X) in
theorem homeo [TopologicalSpace Q] [DiscreteTopology Q] (sm : Smooth S θ) : ∃ C L : Set (GA K N), IsCompact C ∧ (∀ c ∈ C, part S c = c) ∧
    (∀ l ∈ L, part S l = 1) ∧ DiscreteTopology L ∧ IsHomeomorph fun x : L × C × Q => mk X S θ (x.1.1 * x.2.1.1) x.2.2 := by
  obtain ⟨C, L, c, l, cpt, hC, hL, cc, lc, mem, inv, fix⟩ := exists_coords p N S
  obtain ⟨s, k, h₁, h₂, h₃, h₄⟩ := exists_of_isSec (X := X) sm (σ := fun a => (l a).1 * c a)
    ⟨lc.continuous.subtype_val.mul cc.subtype_val, mem, fun a h m => by simp only [inv a h m]⟩
  refine ⟨C, L, cpt, hC, hL, discreteTopology_iff_forall_isOpen.2 ?_, isHomeomorph_iff_exists_inverse.2
    ⟨continuous_mk₂ (continuous_fst.subtype_val.mul continuous_snd.fst.subtype_val) ((IsLocallyConstant.iff_continuous _).2 continuous_snd.snd),
      fun y => (l (s y), c (s y), k y), fun x => ?_, fun y => ?_, (lc.continuous.comp h₁).prodMk ((cc.comp h₁).prodMk h₂.continuous)⟩⟩
  · have : IsLocallyConstant fun x : L => l (x * c 1) := lc.comp_continuous (continuous_subtype_val.mul continuous_const)
    simp only [fix] at this
    exact this
  · have := h₃ (mk X S θ (x.1.1 * x.2.1.1) x.2.2)
    simp only [h₄, fix] at this ⊢
    rw [mk_inj _ this]
  · obtain ⟨a, q, rfl⟩ := mk_surjective y
    simpa only [h₄, fix] using h₃ (mk X S θ a q)

instance discrete_lat : DiscreteTopology (Lat p N S) := QuotientGroup.discreteTopology (isOpen_cong.preimage (continuous_part Sᶜ))

theorem continuous_lat : Continuous (lat : Space X S θ → _) := continuous_of fun q => by simp only [lat_of]; exact QuotientGroup.continuous_mk

variable (X) in
theorem separated (sm : Smooth S θ) : TotallySeparatedSpace (Space X S θ) := by
  obtain ⟨s, c, hs, hc, e⟩ := exists_sec X sm
  refine totallySeparatedSpace_iff_exists_isClopen.2 fun y z n => ?_
  by_cases h : s y = s z
  · exact ⟨_, hc.isClopen_fiber (c y), rfl, fun k : c z = c y => n (by rw [← e y, h, ← k, e])⟩
  · obtain ⟨U, o, k⟩ := exists_isClopen_of_totally_separated h
    exact ⟨_, o.preimage hs, k⟩

theorem eventually_left (sm : Smooth S θ) {D : Type} {φ : Space X S θ → D} (hφ : IsLocallyConstant φ) {C : Set (Space X S θ)} (k : IsCompact C) :
    ∀ᶠ x in 𝓝 1, ∀ a q, mk X S θ a q ∈ C → φ (mk X S θ (x * a) q) = φ (mk X S θ a q) := by
  obtain ⟨s, c, hs, hc, e⟩ := exists_sec X sm
  have h₁ : IsLocallyConstant fun z : GA K N × Space X S θ => φ (mk X S θ (z.1 * s z.2) (c z.2)) :=
    hφ.comp_continuous (continuous_mk₂ (continuous_fst.mul hs.snd') (hc.comp_continuous continuous_snd))
  have : ∀ᶠ x in 𝓝 1, ∀ y ∈ C, φ (mk X S θ (x * s y) (c y)) = φ y := k.eventually_forall_of_forall_eventually fun y _ => by
    filter_upwards [h₁.eventually_eq (1, y), (hφ.comp_continuous continuous_snd).eventually_eq ((1 : GA K N), y)] with z h h'
    rw [h, one_mul, e]; exact h'.symm
  exact this.mono fun x h a q m => by rw [← h _ m, mk_left (e _)]

variable [Finite Q]

variable (X) in
theorem second (sm : Smooth S θ) : SecondCountableTopology (Space X S θ) := by
  obtain ⟨s, c, hs, hc, e⟩ := exists_sec X sm
  let : TopologicalSpace Q := ⊥
  have : DiscreteTopology Q := ⟨rfl⟩
  have := secondCountable_adelicGeneralLinear (K := K) (N := N)
  exact (IsEmbedding.of_leftInverse (f := fun z : GA K N × Q => mk X S θ z.1 z.2) (g := fun y => (s y, c y)) e
    (continuous_mk₂ continuous_fst ((IsLocallyConstant.iff_continuous _).2 continuous_snd)) (hs.prodMk hc.continuous)).secondCountableTopology

theorem proper_lat {F : Set (Lat p N S)} (h : IsCompact F) : IsCompact (lat ⁻¹' F : Set (Space X S θ)) := by
  refine (h.finite_of_discrete.isCompact_biUnion fun x _ => isCompact_iUnion fun q : Q => (isCompact_cong (p := 1)).image
    ((continuous_mk (X := X) (S := S) (θ := θ) q).comp ((continuous_part S).const_mul x.out))).of_isClosed_subset
    ((isClosed_discrete F).preimage continuous_lat) fun y m => Set.mem_biUnion (x := y.lat) m ?_
  obtain ⟨a, q, rfl⟩ := mk_surjective y
  have e := lat_iff.1 ((QuotientGroup.out_eq' _).trans (lat_of (X := X) (S := S) (θ := θ) a q))
  generalize (mk X S θ a q).lat.out = x at e ⊢
  obtain ⟨b, hb, k⟩ := iwasawa (x⁻¹ * a)
  have : (x * part S (x⁻¹ * a * b))⁻¹ * a ∈ standardFlagStabilizer p N S :=
    mem_stb_iff_part_mem.2 ⟨by simpa [part_part, mul_assoc] using part_mem_borel hb S, by simpa [part_part] using e⟩
  exact Set.mem_iUnion.2 ⟨_, _, k, (mk_eq (a' := x * part S (x⁻¹ * a * b)).2 ⟨⟨_, this⟩, (mul_inv_cancel_left ..).symm, rfl⟩).symm⟩

instance weaklyLocallyCompact : WeaklyLocallyCompactSpace (Space X S θ) :=
  ⟨fun y => ⟨_, proper_lat (isCompact_singleton (x := y.lat)), ((isOpen_discrete _).preimage continuous_lat).mem_nhds rfl⟩⟩

end ArtinAllFields.SphereSpectrum.SmithTheory.InducedSpace₂
