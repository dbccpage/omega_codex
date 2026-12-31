import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.TypesAndPlaces
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.ArtinReciprocity
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.LimitKatzMeasure

namespace ArtinSoluble.C.Zeta.Dist
open Z Filter Topology
variable {p : ℕ} [Fact p.Prime] {B : Base p} {t : Typ B} {G : Subgroup GQ} {S : Set QPlace} {A : Type} [CommGroup A] {f χ : GQ → ℂ_[p]}

theorem char_of_conn {v} (h : v ∈ t.conn) : v.char = p := by
  obtain ⟨g, -, rfl⟩ := (B.placesOf_eq _).le h
  simp

theorem conn_fin (h : t.Good) (le : G ≤ t.k) : IsFinitePlaceSet G t.conn := by
  refine ⟨fun a ha v m => ?_, (Set.finite_singleton p).subset (Set.image_subset_iff.2 fun _ => char_of_conn)⟩
  obtain ⟨g, hg, rfl⟩ := (B.placesOf_eq _).le m
  exact (B.placesOf_eq _).ge ⟨_, (h.mul_mem g _ (le (inv_mem ha))).2 hg, by rw [B.inducedPlace_mul, inv_inv]⟩

variable (G f) in
def per : Subgroup G where
  carrier := {h | ∀ g : G, f ↑(g * h) = f g}
  one_mem' := by simp
  mul_mem' a b g := by rw [← mul_assoc, b, a]
  inv_mem' {h} a g := by rw [← a (g * h⁻¹)]; simp

variable (S) in
structure IsRay (H : Subgroup G) : Prop where
  isOpen : IsOpen (H : Set G)
  comm : commutator G ≤ H
  unr : ∀ v ∉ S, ∀ g : G, ↑g ∈ v.I → g ∈ H

theorem IsRay.inf {H H' : Subgroup G} (h : IsRay S H) (h' : IsRay S H') : IsRay S (H ⊓ H') :=
  ⟨h.1.inter h'.1, le_inf h.2 h'.2, fun v n g i => ⟨h.3 v n g i, h'.3 v n g i⟩⟩

theorem isRay_per [CompactSpace G] (h : IsFn G S f) (fin : (f '' G).Finite) : IsRay S (per G f) := by
  refine ⟨Subgroup.isOpen_of_mem_nhds _ (g := 1) ?_, Subgroup.commutator_le.2 fun a _ b _ g => ?_, fun v n i m g => h.unr v n g g.2 i i.2 m⟩
  · have := fin.to_subtype
    have c : Continuous fun g : G => (⟨f g, g, g.2, rfl⟩ : f '' G) := h.cont.restrict.subtype_mk _
    have o : IsOpen {x : G × G | f ↑(x.2 * x.1) = f x.2} := (isOpen_discrete {x : f '' G × f '' G | x.1.1 = x.2.1}).preimage
      ((c.comp (continuous_snd.mul continuous_fst)).prodMk (c.comp continuous_snd))
    exact (isCompact_univ.eventually_forall_of_forall_eventually (P := fun h g : G => f ↑(g * h) = f g)
      fun g _ => o.mem_nhds (by simp)).mono fun _ e g => e g trivial
  · simpa [commutatorElement_def, mul_assoc] using h.comm _ (g * a * b).2 _ a⁻¹.2 _ b⁻¹.2

theorem exists_factor {q : G →* A} (h : q.ker ≤ per G f) : ∃ f' : A → ℂ_[p], ∀ g, f' (q g) = f g :=
  ⟨_, Function.FactorsThrough.extend_apply (f := q) (g := fun g => f g)
    (fun a b e => by simpa using h (x := b⁻¹ * a) (by simp [e]) b) 0⟩

theorem diff_eq {q : G →* A} {f' : A → ℂ_[p]} (h : ∀ g, f' (q g) = f g) :
    ∀ r (a : Fin r → G) (b : G), diff f' r (q ∘ a) (q b) = diff f r (a ·) b
  | 0, _, b => h b
  | r + 1, a, b => congrArg₂ (· - ·) (map_mul q b (a 0) ▸ diff_eq h r (Fin.tail a) (b * a 0) :) (diff_eq h r (Fin.tail a) b)

noncomputable def hom (h : Z.IsChar G S χ) : G →* ℂ_[p] := ⟨⟨(χ ·), h.one⟩, fun a b => h.mul a a.2 b b.2⟩

theorem exists_pow (h : Z.IsChar G S χ) (fin : (χ '' G).Finite) : ∃ n > 0, ∀ g ∈ G, χ g ^ n = 1 := by
  have : Finite (hom h).toHomUnits.range :=
    ((fin.preimage Units.val_injective.injOn).subset (Set.range_subset_iff.2 fun g => ⟨g, g.2, rfl⟩) : (Set.range (hom h).toHomUnits).Finite)
  exact ⟨_, Nat.card_pos (α := (hom h).toHomUnits.range), fun g hg =>
    congrArg (·.1.1) (pow_card_eq_one' (x := (hom h).toHomUnits.rangeRestrict ⟨g, hg⟩))⟩

theorem exists_complex (ι : ℂ →+* ℂ_[p]) (h : Z.IsChar G S χ) (fin : (χ '' G).Finite) {q : G →* A} (s : Function.Surjective q)
    (k : q.ker ≤ per G χ) : ∃ f : A →* ℂ, ∀ g, ι (f (q g)) = χ g := by
  obtain ⟨n, hn, pow⟩ := exists_pow h fin
  obtain ⟨f', e⟩ := exists_factor k
  have : ∀ a, ∃ z, ι z = f' a := s.forall.2 fun g => (IsAlgClosed.splits _).mem_range_of_isRoot
    (Polynomial.X_pow_sub_C_ne_zero hn (1 : ℂ)) (i := ι) (by simp [e, pow g g.2])
  choose f hf using this
  exact ⟨⟨⟨f, ι.injective (by rw [← q.map_one, hf, e, map_one]; exact h.one)⟩, s.forall₂.2 fun a b => ι.injective (by
    simp only [ι.map_mul, ← q.map_mul, hf, e]; exact h.mul a a.2 b b.2)⟩, fun g => (hf _).trans (e g)⟩

theorem eventually_pow (hG : IsOpen (G : Set GQ)) (h : Z.IsChar G S χ) {ε : ℝ} (pos : 0 < ε) :
    ∀ᶠ j : ℕ in atTop, ∀ g ∈ G, ‖χ g ^ j.factorial - 1‖ < ε := by
  obtain ⟨U, hU⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
    (h.cont.isOpen_inter_preimage hG (Metric.isOpen_ball (x := 1) (ε := ε))) ⟨G.one_mem, by simpa [h.one]⟩
  filter_upwards [eventually_ge_atTop U.toSubgroup.index] with j le g hg
  obtain ⟨k, e⟩ := Nat.dvd_factorial (Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite) le
  rw [← show χ (g ^ j.factorial) = χ g ^ j.factorial from map_pow (hom h) ⟨g, hg⟩ _, e, pow_mul]
  exact mem_ball_iff_norm.1 (hU (pow_mem (U.toSubgroup.pow_index_mem g) k)).2

variable {F : IntermediateField ℚ Qb} [NumberField F]

instance : CompactSpace (grp F) := isCompact_iff_compactSpace.1 (InfiniteGalois.fixingSubgroup_isClosed F).isCompact

theorem place_mem_image_iff (h : IsFinitePlaceSet (grp F) S) {v} : pl F v ∈ pl F '' S ↔ v ∈ S :=
  ⟨fun ⟨w, m, e⟩ => ((place_eq_iff_exists_smul F).1 e).elim fun g e => e.2 ▸ h.stable g e.1 w m, Set.mem_image_of_mem _⟩

noncomputable def artinMapElement (v : QPlace) (x : Fˣ) : grp F := ⟨art F v x, ((isArt F).mem v x).2⟩

def Match (q : grp F →* A) (r : Ray (pl F '' S) A) : Prop := ∀ v x, r.loc (pl F v) x = q (artinMapElement v x)

theorem IsRay.exists_ray [NumberField.IsTotallyComplex F] {H : Subgroup (grp F)} (h : IsRay S H) (hS : IsFinitePlaceSet (grp F) S) :
    ∃ (A : Type) (_ : CommGroup A) (_ : Finite A) (q : grp F →* A) (r : Ray (pl F '' S) A), Function.Surjective q ∧ q.ker = H ∧ Match q r := by
  classical
  have : H.Normal := ⟨fun n m g => by
    simpa [commutatorElement_def] using mul_mem (h.2 (Subgroup.commutator_mem_commutator (g₁ := g) (g₂ := n) trivial trivial)) m⟩
  let _ : CommGroup (grp F ⧸ H) := { mul_comm := QuotientGroup.mk_surjective.forall₂.2 fun a b =>
    commutatorElement_eq_one_iff_mul_comm.1 ((QuotientGroup.eq_one_iff _).2
      (h.2 (Subgroup.commutator_mem_commutator (g₁ := a) (g₂ := b) trivial trivial))) }
  have fin := H.quotient_finite_of_isOpen h.1
  have := QuotientGroup.discreteTopology h.1
  obtain ⟨χ, e⟩ : ∃ χ : GQ → grp F ⧸ H, ∀ g : grp F, χ g = QuotientGroup.mk g := ⟨_, Subtype.val_injective.extend_apply _ (1 : GQ → grp F ⧸ H)⟩
  obtain ⟨r, hr⟩ := ((isArt F).recip _).glob S χ hS ⟨continuousOn_iff_continuous_restrict.2
    (QuotientGroup.continuous_mk.congr fun g => (e g).symm), e 1,
    fun a x b y => by rw [e ⟨a, x⟩, e ⟨b, y⟩]; exact e (⟨a, x⟩ * ⟨b, y⟩),
    fun v n i x y => (e ⟨i, x⟩).trans ((QuotientGroup.eq_one_iff _).2 (h.3 v n _ y))⟩
  exact ⟨_, inferInstance, fin, QuotientGroup.mk' H, r, QuotientGroup.mk_surjective, QuotientGroup.ker_mk' H,
    fun v x => (hr v x).symm.trans (e (artinMapElement v x))⟩

theorem exists_unif {K : Type} [Field K] [NumberField K] (v : Pl K) : ∃ x : Kˣ, ord v x = 1 := by
  obtain ⟨x, h⟩ := v.valuation_exists_uniformizer K
  exact ⟨.mk0 x ((v.valuation K).ne_zero_iff.1 (by simp [h])), by simp [ord, h]⟩

variable {q : grp F →* A} {r : Ray (pl F '' S) A}

theorem Match.frob (m : Match q r) {v} (n : pl F v ∉ pl F '' S) {x : Fˣ} (h : ord (pl F v) x = 1) : r.frob (pl F v) = q (artinMapElement v x) := by
  rw [← m, r.unr _ n, h, zpow_one]

theorem Match.cond (m : Match q r) {N : ℕ} (h : ∀ v ∈ t.mixed, ∀ g : grp F, ↑g ∈ v.I → g ^ N ∈ q.ker) :
    ∀ v ∈ pl F '' t.mixed, ∀ x ∈ UnitsAt (pl F '' t.conn), r.loc v x ^ N = 1 := by
  rintro _ ⟨v, hv, rfl⟩ x hx
  rw [m, ← map_pow]
  exact h v hv _ ((isArt F).inertia v x (by simp [ord, hx _ ⟨v, hv.1, rfl⟩]))

theorem exists_test (hS : IsFinitePlaceSet (grp F) S) {Cn : Set (Pl F)} (hC : Cn.Finite) (a : Pl F →₀ ℤ) :
    ∃ T : (GQ → ℂ_[p]) →ₗ[ℂ_[p]] F × UnitsAt Cn → ℂ_[p], ∀ {A : Type} [CommGroup A] {q : grp F →* A} {r : Ray (pl F '' S) A},
      Match q r → ∀ {f : GQ → ℂ_[p]} (f' : A → ℂ_[p]), (∀ g, f' (q g) = f g) → T f = r.test Cn f' a := by
  classical
  choose up hup using place_surjective_of_field F
  choose ϖ hϖ using exists_unif (K := F)
  have hD := (finite_place_image F hS.finite).diff (t := Cn)
  let b := fun v x => Abelianization.of (artinMapElement (F := F) (up v) x)
  choose g hg using fun x y : Fˣ => (QuotientGroup.mk_surjective _ : ∃ g, Abelianization.of g =
    (∏ v ∈ a.support with v ∉ pl F '' S, b v (ϖ v) ^ a v) / (∏ v ∈ hD.toFinset, b v x) / ∏ v ∈ hC.toFinset, b v y)
  refine ⟨.pi fun z => if h : z.1 ≠ 0 ∧ ∀ v ∉ Cn, 0 ≤ ord v z.1 + a v ∧ (v ∈ pl F '' S → ord v z.1 + a v = 0) then
    .proj (g (.mk0 _ h.1) z.2).1 else 0, fun {A} _ {q r} m f f' e => funext fun z => ?_⟩
  have hb : ∀ v x, Abelianization.lift q (b v x) = r.loc v x := fun v x => (m _ _).symm.trans (by rw [hup])
  have hg : ∀ x y, Abelianization.of (g x y) = _ := hg
  rw [LinearMap.pi_apply, Ray.test]
  split_ifs with h
  swap; rfl
  rw [LinearMap.proj_apply, ← e, ← Abelianization.lift_apply_of q, hg, finprod_mem_eq_finite_toFinset_prod _ hD,
    finprod_mem_eq_finite_toFinset_prod _ hC, finprod_mem_eq_prod_of_subset (t := a.support.filter (· ∉ pl F '' S))]
  · simp only [map_div, map_prod, map_zpow, hb]
    rw [Finset.prod_congr rfl (g := fun v => r.frob v ^ a v)]
    intro v n
    rw [r.unr _ (Finset.mem_filter.1 n).2, hϖ, zpow_one]
  · exact fun v n => Finset.mem_filter.2 ⟨Finsupp.mem_support_iff.2 fun z => n.2 (by simp [z]), n.1⟩
  · exact fun v n => (Finset.mem_filter.1 n).2

end ArtinSoluble.C.Zeta.Dist
