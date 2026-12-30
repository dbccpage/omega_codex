import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.ResidueDiscCovers.PairingSemilocalRing
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.ResidueDiscCovers.CoverDensity
noncomputable section
open NumberField Filter Topology Set
open scoped Matrix
open ArtinSoluble.C.Rec (Disc)
namespace ArtinSoluble.Z.K.ResidueDiscCover.Pair
variable {k : Type} [Field k] [NumberField k] {p : ℕ} [Fact p.Prime] {X : CMTypeData k p} {n : Type} [Fintype n]
  {Z U : Set (n → Af k)} {hZ : X.IsFin Z} {f : (n → Af k) → ℂ_[p]} {x y : n → Af k} {ε : ℝ} {L : Submodule ℤ (n × X.Φ → ℂ)}
  {𝔾 : Grp k p} {Y : CoverType 𝔾 X.ι X.Φ X.conn} {ev : AuxiliaryCoverData 𝔾} {c : Chart X.ι L} {av : c.ring →+* A hZ}
  {F : A hZ} {a b : Fin (dim k n) → A hZ} {ν : A hZ → (Fin (dim k n) → A hZ) → ℂ_[p]}

theorem zero_add' {P : Set (Pl k)} (h : x ∈ zeroAt P) (h' : y ∈ zeroAt P) : x + y ∈ zeroAt P :=
  fun i w hw => (congrArg₂ (· + ·) (h i w hw) (h' i w hw)).trans (add_zero _)

theorem lim_tr {P} (hy : y ∈ zeroAt P) (h : X.IsLimit (U ∩ zeroAt P) f) : X.IsLimit ((· + y) ⁻¹' U ∩ zeroAt P) fun x => f (y + x) := by
  simp only [add_comm y]; exact TowerCechCohomology.lim_mono (h.translate y) fun x hx => ⟨hx.1, zero_add' hx.2 hy⟩

variable (X y ε f) in
def Loc : Prop := ∃ U, X.IsTube U ∧ y ∈ U ∩ zeroAt X.conn ∧ ∃ V, U ∩ zeroAt X.conn ⊆ V ∧ X.IsLimit V f ∧ ∀ x ∈ V, ‖f x‖ ≤ ε

theorem Loc.germ : Loc X f y ε → Germ X fun x => f (y + x) := fun ⟨_, h, hy, _, le, l, _⟩ =>
  ⟨_, h.translate y, by simpa using hy.1, lim_tr hy.2 (TowerCechCohomology.lim_mono l le)⟩
theorem Loc.bound (l : Loc X f y ε) (h : IsUnif X Y ev) : ∀ z, ‖ev n (fun x => f (y + x)) z‖ ≤ ε := by
  have ⟨U, hU, hy, V, le, _, b⟩ := l
  exact h.bound l.germ (hU.translate y) (by simpa using hy.1) fun x hx => add_comm x y ▸ b _ (le ⟨hx.1, zero_add' hx.2 hy.2⟩)
theorem IsEventuallyNormLE.loc (s : IsEventuallyNormLE ε F) (hy : y ∈ Z ∩ zeroAt X.conn) : Loc X F.1 y ε :=
  let ⟨U, h, le, l, b⟩ := pick ((ev_lim F).and (Eventually.smallSets s)); ⟨U, h, ⟨le hy.1, hy.2⟩, _, TowerCechCohomology.etale_subset, l.1, b⟩

theorem exists_hom (h : IsUnif X Y ev) {R : Type} [CommRing R] (θ : R →+* A hZ) (l : ∀ g, Loc X (θ g).1 y 1) :
    ∃ φ : R →+* (𝔾.ProductDisc n).int, ∀ g, (φ g).1 = ev n fun x => (θ g).1 (y + x) := by
  obtain ⟨φ, e⟩ : ∃ φ : R → (𝔾.ProductDisc n).int, ∀ g, (φ g).1 = ev n fun x => (θ g).1 (y + x) :=
    ⟨fun g => ⟨_, Disc.mem_int.2 ⟨h.mem (l g).germ, (l g).bound h⟩⟩, fun _ => rfl⟩
  have one : φ 1 = 1 := Subtype.ext (by rw [e, map_one]; exact h.const 1)
  have mul g g' : φ (g * g') = φ g * φ g' := Subtype.ext (by rw [Subring.coe_mul, e, e, e, map_mul]; exact h.mul (l g).germ (l g').germ)
  have add g g' : φ (g + g') = φ g + φ g' := Subtype.ext (by rw [Subring.coe_add, e, e, e, map_add]; exact h.add (l g).germ (l g').germ)
  exact ⟨.mk' ⟨⟨φ, one⟩, mul⟩ add, e⟩

theorem ev_zero (h : IsUnif X Y ev) (g : Germ X f) : ev n f 0 = f 0 := by
  simpa [h.const, ← Pi.zero_def] using (h.comap g (0 : Matrix n n k) 0).symm

theorem isInts : C.Rec.IsRingOfIntegersOfClosed (Witt p) := ⟨isClosed_closure, fun a h => Witt.norm_le ⟨a, h⟩, fun a ha b hb h => by
  obtain ⟨c, e⟩ := (Witt.dvd_iff (a := ⟨b, hb⟩) (b := ⟨a, ha⟩)).2 h
  rw [show a = b * c from congrArg Subtype.val e]
  by_cases h : b = 0 <;> simp [h]⟩

theorem res_sym (h : IsUnif X Y ev) (hW : IsWitt X ev) (hZ : X.IsFin Z) (hy : y ∈ Z ∩ zeroAt X.conn) (m) :
    Res (hZ := hZ) fun F a => sym ev F.1 (fun i => (a i).1) y m := by
  obtain ⟨φ, e⟩ := exists_hom h (.id (A hZ)) fun g => IsEventuallyNormLE.loc (F := g) g.2.2 hy
  simp only [RingHom.id_apply] at e
  have S {a : Fin (dim k n) → A hZ} (P : Par a) : Sys φ a := by simpa only [Sys, e] using h.isSys hZ P.param hy
  have W {F : A hZ} : F.1 ∈ X.stalk (Witt p) Z → (φ F).1 ∈ (𝔾.ProductDisc n).holIn (Witt p) := fun ⟨U, hU, le, l, w⟩ => by
    rw [e]
    exact hW _ ⟨_, hU.translate y, by simpa using le hy.1, lim_tr (fun i w hw => hy.2 i w hw.1) l,
      fun x hx => w _ (add_comm x y ▸ ⟨hx.1, zero_add' hx.2 hy.2⟩)⟩
  suffices Res fun F a => sy φ F a m by simpa only [sy, e, sym] using this
  have I := isInts (p := p)
  refine ⟨fun _ F G => by rw [coverSymbol_add]; rfl, fun _ G c k F => ?_,
    fun P _ s => C.Rec.M.norm_le_iff.1 (norm_symbol_le (S P) (by rw [e]; exact (s.loc hy).bound h)) m,
    fun P F i => by rw [symbol_mul_generator_eq_zero (S P)]; rfl, fun _ Q k F => by rw [(symbol_mul_det k (S Q)).2], fun {a F} P wa wF => ?_⟩
  · rw [coverSymbol_mul, e, k, h.const, Disc.mul_const]; rfl
  · exact I.closed.mem_of_tendsto (Disc.hasSum_mul (φ F).2 _ m) (.of_forall fun s => sum_mem fun b _ =>
      mul_mem (Disc.coeff_mem I.closed (W wF) b) ((S P).inv_mem (fun i => W (wa i)) _))

abbrev pt {z} (hz : z ∈ c.tube) : Ideal c.ring := Model.idealAt ⟨z, c.tube_subset_gen hz⟩ hz
theorem notMem_pt {z} (hz : z ∈ c.tube) {g} : g ∉ pt hz ↔ ‖X.ι (g.1 ⟨z, c.tube_subset_gen hz⟩)‖ = 1 := by
  rw [Model.mem_idealAt, not_lt]; exact ⟨le_antisymm (Model.ring_le g _ hz), Eq.ge⟩

theorem Ch.isTube (C : Ch c av) : X.IsTube (X.tube c) := ⟨L, C.tors, c, rfl⟩

theorem Ch.at (C : Ch c av) (h : IsUnif X Y ev) {z} (hz : emb X.Φ z ∈ c.tube) : ∃ φ : c.ring →+* (𝔾.ProductDisc n).int,
    (∀ g, (φ g).1 = ev n fun x => (av g).1 (et X (X.co z) + x)) ∧ (∀ g, IsUnit (φ g) ↔ g ∉ pt hz) ∧
      ∀ g, ‖(av g).1 (et X (X.co z))‖ = 1 ↔ g ∉ pt hz := by
  have M := CMTypeData.co_mem_tube C.tors c
  have hy := et_tube C.isTube ((M z).2 hz)
  obtain ⟨φ, e⟩ := exists_hom h av fun g => ⟨_, C.isTube, hy, _, inter_subset_left, C.lim g,
    TowerCechCohomology.of_rat X C.isTube.isClopen.2 (C.lim g).continuousOn.norm (isClosed_Iic (a := 1)) fun x hx => by
      rw [C.val g x ((M x).1 hx)]; exact Model.ring_le g _ ((M x).1 hx)⟩
  have T g y : X.IsLimit ((· + y) ⁻¹' X.tube c) fun x => (av g).1 (y + x) := by simpa only [add_comm y] using (C.lim g).translate y
  have key g x (hx : x ∈ X.tube c) (k : x - et X (X.co z) ∈ zeroAt X.connᶜ) : IsUnit (φ g) ↔ ‖(av g).1 x‖ = 1 := by
    rw [Disc.isUnit_iff _ (pts X Y ⟨_, k⟩ + 0), e, ← h.shift (C.isTube.translate _) (by simpa using hy.1) (T g _)]
    simp only [← add_assoc, add_sub_cancel]
    rw [ev_zero h ⟨_, C.isTube.translate x, by simpa, TowerCechCohomology.lim_mono (T g x) inter_subset_left⟩, add_zero]
  have u g : IsUnit (φ g) ↔ g ∉ pt hz := by rw [key g _ ((M z).2 hz) (sub_conn.2 (et_eq et_mem).symm), C.val g z hz, notMem_pt]
  exact ⟨φ, e, u, fun g => (key g _ hy.1 (sub_conn.2 rfl)).symm.trans (u g)⟩

theorem isMaximal_of_finite {O B : Type} [CommRing O] [CommRing B] [Algebra O B] [Algebra.FiniteType O B] (M : Ideal O)
    [M.IsMaximal] (Q : Ideal B) [hQ : Q.IsPrime] (le : M ≤ Q.comap (algebraMap O B)) (h : {P | Q ≤ P ∧ P.IsMaximal}.Finite) : Q.IsMaximal := by
  have : IsJacobsonRing (O ⧸ M) := let := Ideal.Quotient.field M; inferInstance
  let := Ideal.Quotient.algebraQuotientOfLEComap le
  have : IsScalarTower O (O ⧸ M) (B ⧸ Q) := .of_algebraMap_eq' rfl
  have := Algebra.FiniteType.of_restrictScalars_finiteType O (O ⧸ M) (B ⧸ Q)
  have J : IsJacobsonRing (B ⧸ Q) := isJacobsonRing_of_finiteType (A := O ⧸ M)
  have := Ideal.jacobson_eq_iff_jacobson_quotient_eq_bot.2 (J.out Ideal.isRadical_bot)
  obtain ⟨P, m, l⟩ := (hQ.inf_le' (s := h.toFinset) (f := id)).1 (by rw [Finset.inf_id_eq_sInf, h.coe_toFinset]; exact this.le)
  rw [h.mem_toFinset] at m
  exact le_antisymm m.1 l ▸ m.2

theorem Ch.primes (C : Ch c av) (h : IsUnif X Y ev) {g : Fin (dim k n) → c.ring} {r : complexPadicIntegers X.ι} (r0 : r ≠ 0) (h1 : ε < 1)
    (P : ∀ x ∈ X.core (X.tube c), x ∉ Z → ∃ i, ‖(a i).1 x‖ = 1) (e : ∀ i, ∀ x ∈ X.core (X.tube c), ‖(a i).1 x - (av (g i)).1 x‖ ≤ ε)
    (Q : Ideal c.ring) (hQ : Q.IsPrime) (le : GeneratedIdeal (algebraMap _ _ r) g ≤ Q) :
    Q.IsMaximal ∧ ∃ (z : _) (hz : emb X.Φ z ∈ c.tube), X.co z ∈ Z ∧ Q = pt hz := by
  have M := CMTypeData.co_mem_tube C.tors c
  have gd := Model.isGood X C.tors
  have sm (d : complexPadicIntegers X.ι) (k : ‖X.ι d‖ < 1) : algebraMap _ _ d ∈ Q := hQ.isRadical (const_rad r0 (le rho_mem) k)
  have key (R) (l : Q ≤ R) (_ : R.IsMaximal) : ∃ (z : _) (hz : emb X.Φ z ∈ c.tube), X.co z ∈ Z ∧ R = pt hz := by
    obtain ⟨⟨z, _⟩, hz, k⟩ := gd.points c R (l (by simpa using sm p Model.norm_p))
    obtain ⟨z, rfl⟩ : z ∈ X.M n := C.tors ▸ hz.1
    obtain rfl : R = pt hz := Ideal.ext fun g => (k g).trans Model.mem_idealAt.symm
    refine ⟨z, hz, (et_fin hZ).1 (by_contra fun ne => ?_), rfl⟩
    have hy := TowerCechCohomology.etale_subset (et_tube C.isTube ((M z).2 hz))
    obtain ⟨i, hi⟩ := P _ hy ne
    obtain ⟨_, -, -, u⟩ := C.at h hz
    exact (u _).1 ((norm_eq_one_of_norm_sub_lt_one ((e i _ hy).trans_lt h1)).1 hi) (l (le (gen_mem g i)))
  suffices Q.IsMaximal from ⟨this, key Q le_rfl this⟩
  have := gd.finiteType c
  refine isMaximal_of_finite (IsLocalRing.maximalIdeal (complexPadicIntegers X.ι)) Q (fun d k => sm d (Model.mem_max.1 k)) ?_
  obtain ⟨B, l⟩ := C.lev
  obtain ⟨s, hs⟩ := (compact_et hZ).elim_finite_subcover (fun y : n → Af k => (· - y) ⁻¹' (B : Set (n → Af k)))
    (fun y => l.isOpen.preimage (continuous_sub_right y)) fun y _ => mem_iUnion.2 ⟨y, by simp⟩
  refine (s.finite_toSet.biUnion (t := fun y => {R | ∃ (z : _) (hz : emb X.Φ z ∈ c.tube), et X (X.co z) - y ∈ B ∧ R = pt hz})
    fun y _ => Set.Subsingleton.finite ?_).subset fun R m => ?_
  · rintro _ ⟨z, hz, m, rfl⟩ _ ⟨z', hz', m', rfl⟩
    have := (l.conn (z - z')).2 ⟨_, B.sub_mem m m', sub_conn.2 (by
      rw [sub_sub_sub_cancel_right, map_sub, ← show et X (X.co z - X.co z') = et X _ - et X _ from smul_sub _ _ _, et_eq et_mem])⟩
    refine Ideal.ext fun g => not_iff_not.1 ?_
    obtain ⟨G, hG, rfl⟩ := Model.exists_eq_chartElement g
    rw [notMem_pt, notMem_pt]
    exact norm_eq_one_of_norm_sub_lt_one (by rw [← map_sub]; exact (this.congr X l.level c hz').2 G hG)
  · obtain ⟨z, hz, m, e⟩ := key R m.1 m.2
    obtain ⟨y, hy, m⟩ := mem_iUnion₂.1 (hs ⟨(et_fin hZ).2 m, et_mem⟩)
    exact mem_iUnion₂.2 ⟨y, hy, z, hz, m, e⟩

theorem Ch.sm (C : Ch c av) {r : complexPadicIntegers X.ι} (h : ‖X.ι r‖ ≤ ε) : IsEventuallyNormLE ε (av (algebraMap _ _ r)) := .of_forall fun _ => by rwa [C.const]

theorem null (h : IsUnif X Y ev) (P : Par a) (Q : Full b) (h0 : 0 < ε) (h1 : ε < 1) :
    ∃ (N : ℕ) (M : Matrix _ _ (A hZ)), ∀ i, IsEventuallyNormLE ε ((b ^ N) i - (M *ᵥ a) i) := by
  obtain e | _ := (nb hZ).eq_or_neBot
  · exact ⟨0, 0, by simp [IsEventuallyNormLE, e]⟩
  obtain ⟨L, c, av, g, C, hP, e⟩ := approx (Sum.elim a b) h0 h1 P
  obtain ⟨r, r0, r1⟩ := exists_norm X.ι le_rfl h0
  lift r to complexPadicIntegers X.ι using (r1.trans h1).le
  obtain ⟨N, M, hM⟩ := exists_pow (ρ := algebraMap _ _ r) (a := g ∘ .inl) (b := g ∘ .inr) fun i => by
    rw [Ideal.radical_eq_sInf]
    refine Ideal.mem_sInf.2 fun R m => by_contra fun ne => ?_
    obtain ⟨-, z, hz, mZ, rfl⟩ := C.primes h (by simpa using r0) h1 hP (fun i => e (.inl i)) R m.2 m.1
    obtain ⟨_, -, -, u⟩ := C.at h hz
    exact Q i _ ⟨(et_fin hZ).2 mZ, et_mem⟩
      ((norm_eq_one_of_norm_sub_lt_one ((e (.inr i) _ (TowerCechCohomology.etale_subset (et_tube C.isTube (C.le mZ)))).trans_lt h1)).2 ((u _).2 ne))
  obtain ⟨S, _, q, hq⟩ : ∃ (S : Type) (_ : CommRing S) (q : A hZ →+* S), ∀ F, q F = 0 ↔ IsEventuallyNormLE ε F :=
    let I : Ideal (A hZ) := ⟨⟨⟨{F | IsEventuallyNormLE ε F}, IsEventuallyNormLE.add⟩, by simp [IsEventuallyNormLE, h0.le]⟩, fun G _ s => IsEventuallyNormLE.mul s G⟩
    ⟨_, inferInstance, Ideal.Quotient.mk I, fun _ => Ideal.Quotient.eq_zero_iff_mem⟩
  have E i : q (av (g i)) = q (Sum.elim a b i) := by rw [eq_comm, ← sub_eq_zero, ← map_sub, hq]; exact ⟨_, C.isTube, C.le, e i⟩
  refine ⟨N + 1, M.map av, fun i => (hq _).1 ?_⟩
  simpa [(hq _).2 (C.sm r1.le), Matrix.mulVec, dotProduct, E] using map_dvd (q.comp av) (hM i)

theorem params (hL : tors L = X.M n) {z} (hz : z ∈ c.tube) : ∃ t : Fin (dim k n) → c.ring, (∀ j, t j ∈ pt hz) ∧
    ∀ G : c.ring, ∃ d : complexPadicIntegers X.ι, ∃ u ∉ pt hz, u * (G - algebraMap _ _ d) ∈ Fr.sp t := by
  have gd := Model.isGood X hL
  obtain ⟨c', t, hz', ht, -, sp⟩ := X.exists_params c.pol.lat hL (hL ▸ hz.1)
  obtain ⟨u, hu, u1, le'⟩ := gd.principal (w := .inr z) (c := c) (c' := c') hz hz'
  obtain ⟨d, e, cl⟩ := Model.exists_principal hu
  rw [← e] at le'
  have le : Model.pts d ⊆ Model.pts c := e ▸ inter_subset_left
  have zd : z ∈ d.tube := (Set.ext_iff.1 e (.inr z)).2 ⟨hz, u1⟩
  choose m T hT eT using fun j => cl _ (gd.restrict le' (ht j).1)
  refine ⟨fun j => Model.elt (hT (X.ord n j)), fun j => by simp [Model.mem_idealAt, ← eT _ z (d.tube_subset_gen zd), (ht _).2], fun G => ?_⟩
  obtain ⟨G, hG, rfl⟩ := Model.exists_eq_chartElement G
  obtain ⟨g, hg, eg⟩ := sp d (Model.pts_subset.1 le').1 (Model.pts_subset.1 le').2 zd G (gd.restrict le hG)
  choose m' S hS eS using fun j => cl _ (hg j)
  obtain ⟨N, hN⟩ := Finite.exists_le fun j => m j + m' j
  choose l hl using fun j => Nat.exists_eq_add_of_le (hN j)
  refine ⟨⟨G z, hG.norm_le hz⟩, Model.elt hu ^ (N + 1), (notMem_pt hz).2 (by simp [show ‖X.ι (u z)‖ = 1 from u1]),
    Fr.mem_spanRange_iff.2 ⟨_, ((X.ord n).sum_comp fun j => Model.elt hu ^ (l j + 1) * Model.elt (hS j) * Model.elt (hT j)).trans
      (Model.ring_ext fun x hx => ?_)⟩⟩
  rw [AddSubmonoidClass.coe_finset_sum, Finset.sum_apply]
  show ∑ j, u x ^ (l j + 1) * S j x * T j x = u x ^ (N + 1) * (G x - G z)
  by_cases h : u x = 0
  · simp [h]
  have xd : x.1 ∈ d.gen := (Set.ext_iff.1 e (.inl x)).2 ⟨hx, h⟩
  rw [eg x xd, add_sub_cancel_left, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by rw [← eS j x xd, ← eT j x xd, hl j]; ring

theorem Res.le_of_sat (R : Res ν) {B : Type} [CommRing B] (θ : B →+* A hZ) {g : Fin (dim k n) → B} {ρ G : B} (P : Par (θ ∘ g))
    (h0 : 0 ≤ ε) (s : IsEventuallyNormLE ε (θ ρ))
    (h : ∀ Q : Ideal B, Q.IsPrime → GeneratedIdeal ρ g ≤ Q → ∃ N : ℕ, ∃ u ∉ Q, u * (G * ∏ j, g j ^ N) ∈ GeneratedIdeal ρ (g ^ (N + 1))) :
    ‖ν (θ G) (θ ∘ g)‖ ≤ ε := by
  have key {g} (P : Par (θ ∘ g)) : ∃ I : Ideal B, GeneratedIdeal ρ g ≤ I ∧ ∀ G, G ∈ I ↔ ∀ u, ‖ν (θ (u * G)) (θ ∘ g)‖ ≤ ε :=
    ⟨⟨⟨⟨{G | ∀ u, ‖ν (θ (u * G)) (θ ∘ g)‖ ≤ ε}, fun a b u => by rw [mul_add, map_add, R.add P]; exact ultrametric_norm_add_le₈ (a u) (b u)⟩,
      fun u => R.bound P h0 (by simp [IsEventuallyNormLE, h0])⟩, fun v G h u => by rw [smul_eq_mul, ← mul_assoc]; exact h _⟩,
      generatedIdeal_le (fun u => R.bound P h0 (by rw [map_mul]; exact s.mul _))
        fun j u => by rw [map_mul]; exact (norm_le_zero_iff.2 (R.ideal P _ j)).trans h0, fun _ => .rfl⟩
  obtain ⟨I, le, hI⟩ := key P
  suffices Submodule.comap (LinearMap.mulRight B G) I = ⊤ by simpa using (hI _).1 (Submodule.eq_top_iff'.1 this 1) 1
  by_contra ne
  obtain ⟨Q, hQ, l⟩ := Ideal.exists_le_maximal _ ne
  obtain ⟨N, u, hu, m⟩ := h Q hQ.isPrime fun v hv => l (I.mul_mem_right G (le hv))
  have e : θ ∘ (g ^ (N + 1)) = (θ ∘ g) ^ N * θ ∘ g := funext fun i => by simp [pow_succ]
  have P' := P.pow (N + 1); rw [pow_succ] at P'
  obtain ⟨J, le, hJ⟩ := key (g := g ^ (N + 1)) (by rwa [e])
  refine hu (l ((hI (u * G)).2 fun v => ?_))
  rw [← R.mul P P']
  simpa [e, mul_assoc] using (hJ _).1 (le m) v

theorem Res.le_sym (R : Res ν) (h : IsUnif X Y ev) (hW : IsWitt X ev) (P : Par a) (h0 : 0 ≤ ε)
    (s : ∀ y ∈ Z ∩ zeroAt X.conn, ∀ m, ‖sym ev F.1 (fun i => (a i).1) y m‖ ≤ ε) : ‖ν F a‖ ≤ ε := by
  obtain e | _ := (nb hZ).eq_or_neBot
  · exact R.bound P h0 (by simp [IsEventuallyNormLE, e])
  by_contra! lt
  obtain ⟨r, ge, lt⟩ := exists_norm X.ι h0 lt
  have r1 := lt.trans_le (R.bound P zero_le_one F.2.2)
  lift r to complexPadicIntegers X.ι using r1.le
  have r0 : r ≠ 0 := by simpa using h0.trans_lt ge
  obtain ⟨L, c, av, g, C, hP, e⟩ := approx (fun i : Option _ => i.elim F a) (h0.trans_lt ge) r1 P
  have E i : IsEventuallyNormLE ‖X.ι r‖ (a i - (av ∘ g ∘ some) i) := ⟨_, C.isTube, C.le, e (some i)⟩
  have cl {ν} (R : Res ν) := norm_le_iff_of_norm_sub_le (R.close (F := F) (G := av (g none)) P (norm_nonneg _) r1 E ⟨_, C.isTube, C.le, e none⟩)
  have PR := C.primes (g := g ∘ some) h r0 r1 hP fun i => e (some i)
  refine lt.not_ge ((cl R).2 (R.le_of_sat av (P.near r1 E).1 (norm_nonneg _) (C.sm le_rfl) fun Q hQ le => ?_))
  obtain ⟨-, z, hz, mZ, rfl⟩ := PR Q hQ le
  have hy : et X (X.co z) ∈ Z ∩ zeroAt X.conn := ⟨(et_fin hZ).2 mZ, et_mem⟩
  obtain ⟨φ, eφ, u, -⟩ := C.at h hz
  obtain ⟨t, ht, gen⟩ := params C.tors hz
  refine prime_sat (φ := φ) (fun d x => by rw [eφ, C.const, h.const]) r0 r1 ?_ _ u
    ⟨⟨hQ, le⟩, fun Q m l => ((PR Q m.1 m.2).1.eq_of_le hQ.ne_top l).ge⟩ ht gen (ArtinSoluble.C.Rec.M.norm_le_iff.2 fun m => ?_)
  · simpa only [Sys, eφ, Function.comp] using h.isSys hZ (P.near r1 E).1.param hy
  · simpa only [sy, sym, eφ, Function.comp] using (cl (res_sym h hW hZ hy m)).1 ((s _ hy m).trans ge.le)

end ArtinSoluble.Z.K.ResidueDiscCover.Pair
