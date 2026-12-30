import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Representations.Defs
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Cochains.Continuity
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.LimitFields.Main

open Matrix IsLocalRing

namespace ArtinSoluble

section Generic

variable {A R R' G H X Y Ω : Type} [CommRing A] [CommRing R] [CommRing R'] [Group G] [TopologicalSpace G]
  [Group H] [TopologicalSpace H] [AddCommGroup X] [Module R X] [Module A X] [AddCommGroup Y] [Module R' Y] [Module A Y]
  [MulAction G Ω] {π : Representation R G X} {J J' : Set G} {Z : Set Ω} {h : G → X} {b b' : Ω × Ω → X} {z z' : Ω}

namespace IsContCocycle

theorem one (a : IsContCocycle A π J h) : h 1 = 0 := by simpa using a.mul 1 1

theorem inv (a : IsContCocycle A π J h) (g : G) : h g⁻¹ = -π g⁻¹ (h g) := by
  rw [eq_neg_iff_add_eq_zero, ← a.mul, inv_mul_cancel, a.one]

theorem anti (a : IsContCocycle A π J h) (hJ : J' ⊆ J) : IsContCocycle A π J' h :=
  ⟨a.mul, a.cont, fun g hg => a.unr g (hJ hg)⟩

theorem conj (a : IsContCocycle A π J h) (g : G) {x : G} (hx : ∀ v, π x v = v) : h (g * x * g⁻¹) = π g (h x) := by
  simp [a.mul, a.inv, hx]

def zeros (a : IsContCocycle A π J h) : Subgroup G where
  carrier := {g | h g = 0}
  one_mem' := a.one
  mul_mem' {g g'} (x : h g = 0) (y : h g' = 0) := by simp [a.mul, x, y]
  inv_mem' {g} (x : h g = 0) := by simp [a.inv, x]

theorem transport (a : IsContCocycle A π J h) {π' : Representation R' H Y} {J' : Set H} (φ : H →* G)
    (hφ : Continuous φ) (hJ : ∀ g ∈ J', φ g ∈ J) (f : X →ₗ[A] Y) (hf : ∀ g x, f (π (φ g) x) = π' g (f x)) :
    IsContCocycle A π' J' fun g => f (h (φ g)) :=
  ⟨fun g g' => by simp [a.mul, hf], (a.cont.comp hφ).map f, fun g hg => by simp [a.unr _ (hJ g hg)]⟩

theorem map (a : IsContCocycle A π J h) {π' : Representation R' G Y} (f : X →ₗ[A] Y)
    (hf : ∀ g x, f (π g x) = π' g (f x)) : IsContCocycle A π' J fun g => f (h g) :=
  a.transport (.id G) continuous_id (fun _ => id) f hf

theorem cobd {x : X} (hc : IsCont A fun g => π g x) (hJ : ∀ g ∈ J, π g x = x) : IsContCocycle A π J (cobd π x) :=
  ⟨fun g g' => by simp, hc.sub (.const x), fun g hg => by simp [hJ g hg]⟩

theorem trivial_smul (a : IsContCocycle A π J h) {x : X} (hx : ∀ d : G, d • z = z → h d = π d x - x) (g d : G)
    (hd : d • g • z = g • z) : h d = π d (π g x - h g) - (π g x - h g) := by
  have e := a.mul g (g⁻¹ * (d * g))
  rw [hx (g⁻¹ * (d * g)) (by simp [mul_smul, hd]), mul_inv_cancel_left, a.mul] at e
  simp only [map_sub, _root_.map_mul, Module.End.mul_apply, Representation.self_inv_apply] at e ⊢
  linear_combination (norm := abel) e

theorem exists_family (a : IsContCocycle A π J h) {κ : Type} {v : κ → Ω} (hv : ∀ i j (g : G), g • v i = v j → i = j)
    (x : κ → X) (hx : ∀ i (d : G), d • v i = v i → h d = π d (x i) - x i) :
    ∃ y : Ω → X, ∀ i (g : G), y (g • v i) = π g (x i) - h g := by
  have F : Function.FactorsThrough (fun q : κ × G => π q.2 (x q.1) - h q.2) fun q => q.2 • v q.1 := by
    rintro ⟨i, g⟩ ⟨j, g'⟩ (e : g • v i = g' • v j)
    obtain ⟨d, rfl⟩ := mul_left_surjective g' g
    rw [mul_smul, smul_left_cancel_iff] at e
    obtain rfl := hv _ _ _ e
    simp only [a.mul, hx i d e, map_sub, _root_.map_mul, Module.End.mul_apply]; abel
  exact ⟨_, fun i g => F.extend_apply 0 (i, g)⟩

theorem exists_symbol (a : IsContCocycle A π J h) (hπ : ∀ x, IsContCocycle A π J (ArtinSoluble.cobd π x)) {κ : Type} {v : κ → Ω}
    (hZ : ∀ z, z ∈ Z ↔ ∃ i, ∃ g : G, g • v i = z) (hv : ∀ i j (g : G), g • v i = v j → i = j)
    (x : κ → X) (hx : ∀ i (d : G), d • v i = v i → h d = π d (x i) - x i) :
    ∃ b, IsSymbol A π J Z b ∧ ∀ i j (g : G), b (v i, g • v j) = h g - (π g (x j) - x i) := by
  classical
  obtain ⟨y, hy⟩ := a.exists_family hv x hx
  have m : ∀ i (g : G), g • v i ∈ Z := fun i g => (hZ _).2 ⟨i, g, rfl⟩
  have k : ∀ g : G, ∀ z ∈ Z, g • z ∈ Z ∧ y (g • z) = π g (y z) - h g := fun g z hz => by
    obtain ⟨i, d, rfl⟩ := (hZ z).1 hz
    rw [smul_smul]
    exact ⟨m _ _, by simp only [hy, a.mul, map_sub, _root_.map_mul, Module.End.mul_apply]; abel⟩
  have e : ∀ (g : G) z, g • z ∈ Z ↔ z ∈ Z := fun g z => ⟨fun h => by simpa using (k g⁻¹ _ h).1, fun h => (k g z h).1⟩
  have c : ∀ g : G, ∀ z ∈ Z, y z - y (g • z) = h g - ArtinSoluble.cobd π (y z) g := fun g z hz => by
    rw [(k g z hz).2, cobd_apply]; abel
  refine ⟨fun t => if t.1 ∈ Z ∧ t.2 ∈ Z then y t.1 - y t.2 else 0, ⟨fun z z' n => if_neg n,
    fun z a z' b z'' c => by simp [a, b, c], fun g z z' => ?_, fun z hz g hg => ?_, fun z hz => ?_⟩, fun i j g => ?_⟩
  · simp only [e]
    split_ifs with n
    · simp [(k g z n.1).2, (k g z' n.2).2]
    · simp
  · simp only [c g z hz, a.unr g hg, (hπ _).unr g hg, sub_self, ite_self]
  · simpa only [e, hz, and_self, if_true, c _ z hz] using a.cont.sub (hπ _).cont
  · have : y (v i) = x i := by simpa [a.one] using hy i 1
    simp only [m, (e 1 _).1 (m i 1), and_self, if_true, hy, this]; abel

end IsContCocycle

namespace IsSymbol

theorem self (a : IsSymbol A π J Z b) (z : Ω) : b (z, z) = 0 := by
  by_cases hz : z ∈ Z
  · simpa using a.add z hz z hz z hz
  · exact a.zero z z (by simpa)

theorem eq_sub (a : IsSymbol A π J Z b) {o : Ω} (ho : o ∈ Z) (hz : z ∈ Z) (hz' : z' ∈ Z) :
    b (z, z') = b (z, o) - b (z', o) := eq_sub_of_add_eq (a.add z hz z' hz' o ho)

theorem swap (a : IsSymbol A π J Z b) (z z' : Ω) : b (z, z') = -b (z', z) := by
  by_cases n : z ∈ Z ∧ z' ∈ Z
  · rw [a.eq_sub n.1 n.1 n.2, a.self, zero_sub]
  · rw [a.zero _ _ n, a.zero _ _ (mt And.symm n), neg_zero]

theorem cocycle (a : IsSymbol A π J Z b) (hZ : ∀ g : G, ∀ z ∈ Z, g • z ∈ Z) (hz : z ∈ Z) :
    IsContCocycle A π J fun g => b (z, g • z) :=
  ⟨fun g g' => by rw [← a.equiv, a.add _ hz _ (hZ _ _ hz) _ (hZ _ _ (hZ _ _ hz)), mul_smul], a.cont z hz, a.unr z hz⟩

theorem cocycle_eq (a : IsSymbol A π J Z b) (hZ : ∀ g : G, ∀ z ∈ Z, g • z ∈ Z) (hz : z ∈ Z) (hz' : z' ∈ Z) (g : G) :
    b (z, g • z) = π g (b (z', z)) - b (g • z', z) := by
  rw [← a.equiv, ← a.add _ (hZ g _ hz') _ hz _ (hZ g _ hz), add_sub_cancel_left]

theorem mem_trivialOn (a : IsSymbol A π J Z b) (hZ : ∀ g : G, ∀ z ∈ Z, g • z ∈ Z) (hz : z ∈ Z) :
    (fun g : G => b (z, g • z)) ∈ trivialOn π Z :=
  fun z' hz' => ⟨b (z', z), fun g hg => by simpa only [hg] using a.cocycle_eq hZ hz hz' g⟩

theorem ext (a : IsSymbol A π J Z b) (a' : IsSymbol A π J Z b') (hZ : ∀ g : G, ∀ z ∈ Z, g • z ∈ Z) (hz : z ∈ Z)
    (h1 : ∀ g : G, b (z, g • z) = b' (z, g • z)) (h2 : ∀ z' ∈ Z, ∃ g : G, b (g • z', z) = b' (g • z', z)) : b = b' := by
  have k : ∀ z' ∈ Z, b (z', z) = b' (z', z) := fun z' hz' => by
    obtain ⟨g, hg⟩ := h2 z' hz'
    have := h1 g
    rw [a.cocycle_eq hZ hz hz', a'.cocycle_eq hZ hz hz', hg, sub_left_inj] at this
    exact (π.apply_bijective g).1 this
  ext ⟨x, y⟩
  by_cases n : x ∈ Z ∧ y ∈ Z
  · rw [a.eq_sub hz n.1 n.2, a'.eq_sub hz n.1 n.2, k _ n.1, k _ n.2]
  · rw [a.zero _ _ n, a'.zero _ _ n]

theorem anti (a : IsSymbol A π J Z b) (hJ : J' ⊆ J) : IsSymbol A π J' Z b :=
  { a with unr := fun z hz g hg => a.unr z hz g (hJ hg) }

theorem map (a : IsSymbol A π J Z b) {π' : Representation R' G Y} (f : X →ₗ[A] Y)
    (hf : ∀ g x, f (π g x) = π' g (f x)) : IsSymbol A π' J Z fun t => f (b t) :=
  ⟨fun z z' n => by simp [a.zero z z' n], fun z h z' h' z'' h'' => by rw [← map_add, a.add z h z' h' z'' h''],
    fun g z z' => by rw [a.equiv, hf], fun z hz g hg => by simp [a.unr z hz g hg], fun z hz => (a.cont z hz).map f⟩

end IsSymbol

end Generic

variable {p : ℕ} {K L : Subgroup (𝔾 p)} {S T : Set (Place p)} {A B R ι : Type} [CommRing A] [CommRing B] [CommRing R]
  [Algebra A R] [Fintype ι] [DecidableEq ι]

theorem inertiaOff_anti (h : S ⊆ T) : inertiaOff K T ⊆ inertiaOff K S := fun _ ⟨w, a, b⟩ => ⟨w, fun c => a (h c), b⟩

section Eps

variable [Fact p.Prime] [IsLocalRing A]

theorem padicHom_unique [IsNoetherianRing A] (hp : (p : A) ∈ maximalIdeal A) (φ ψ : ℤ_[p] →+* A) : φ = ψ :=
  RingHom.ext fun x => PadicInt.denseRange_natCast.induction_on x
    ((IsCont.padic hp φ continuous_id).isClosed_eq (IsCont.padic hp ψ continuous_id)) (by simp)

theorem padicHom_nonempty [IsAdicComplete (maximalIdeal A) A] (hp : (p : A) ∈ maximalIdeal A) :
    Nonempty (ℤ_[p] →+* A) := by
  have h0 : ∀ n : ℕ, (p : A ⧸ maximalIdeal A ^ n) ^ n = 0 := fun n => by
    simpa using Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.pow_mem_pow hp n)
  have k : ∀ (n : ℕ) (φ : ℤ_[p] →+* A ⧸ maximalIdeal A ^ n) x, φ x = x.appr n := fun n φ x => by
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.1 (PadicInt.appr_spec n x)
    simpa [h0, sub_eq_zero] using congrArg φ hc
  exact ⟨IsAdicComplete.liftRingHom (maximalIdeal A) (fun n => (ZMod.castHom
    (ringChar.dvd (R := A ⧸ maximalIdeal A ^ n) (by simpa using h0 n)) _).comp (PadicInt.toZModPow n))
    fun _ => RingHom.ext fun x => (k _ _ x).trans (k _ _ x).symm⟩

theorem epsChar_eq [IsNoetherianRing A] (hp : (p : A) ∈ maximalIdeal A) (φ : ℤ_[p] →+* A) (g : K) :
    (epsChar K A R g : R) = algebraMap A R (φ (eps p g)) := by
  rw [epsChar, dif_pos ⟨φ⟩, padicHom_unique hp (Nonempty.some _) φ]; rfl

theorem isCont_epsChar (hp : (p : A) ∈ maximalIdeal A) : IsCont A fun g => (epsChar K A R g : R) := by
  unfold epsChar
  split_ifs with h
  · exact (IsCont.padic hp h.some (Units.continuous_val.comp ((eps p).continuous.comp continuous_subtype_val))).algebraMap R
  · exact .const 1

omit [IsLocalRing A] in
theorem epsChar_eq_one {g : K} (h : eps p g = 1) : epsChar K A R g = 1 := by
  unfold epsChar
  split_ifs <;> simp [h]

omit [IsLocalRing A] in
theorem map_epsChar {R' : Type} [CommRing R'] [Algebra A R'] (f : R →ₐ[A] R') (g : K) :
    f (epsChar K A R g) = epsChar K A R' g := by
  unfold epsChar
  split_ifs <;> simp

theorem epsChar_eq_one_of_char {A : Type} [CommRing A] [Algebra A R] (hp : (p : R) = 0) {g : K}
    (h : (p : ℤ_[p]) ∣ eps p g - 1) : epsChar K A R g = 1 := by
  obtain ⟨c, hc⟩ := h
  unfold epsChar
  split_ifs
  · ext; simp [eq_add_of_sub_eq hc, hp]
  · rfl

theorem epsChar_extend [IsNoetherianRing A] [IsAdicComplete (maximalIdeal A) A] [IsLocalRing B] [IsNoetherianRing B]
    [Algebra A B] [Algebra B R] [IsScalarTower A B R] [IsLocalHom (algebraMap A B)] (hp : (p : A) ∈ maximalIdeal A) :
    epsChar K B R = epsChar K A R := by
  obtain ⟨φ⟩ := padicHom_nonempty hp
  ext g
  rw [epsChar_eq hp φ, epsChar_eq (by simpa using map_nonunit (algebraMap A B) _ hp) ((algebraMap A B).comp φ)]
  exact (IsScalarTower.algebraMap_apply A B R _).symm

end Eps

namespace MatRep

variable {ρ : MatRep K ι R}

theorem tate_apply [Fact p.Prime] (g : K) : ρ.tate A g = (epsChar K A R g : R) • (ρ g⁻¹)ᵀ := rfl

@[simp] theorem tate_tate [Fact p.Prime] : (ρ.tate A).tate A = ρ := MonoidHom.ext fun g => by simp [tate_apply, smul_smul]

theorem tate_base [Fact p.Prime] (R' : Type) [CommRing R'] [Algebra A R'] [Algebra R R'] [IsScalarTower A R R'] :
    (ρ.base R').tate A = (ρ.tate A).base R' := by
  ext g i j
  simp [tate_apply, ← map_epsChar (IsScalarTower.toAlgHom A R R')]

theorem tate_res [Fact p.Prime] (h : L ≤ K) : (ρ.res h).tate A = (ρ.tate A).res h := by
  unfold tate epsChar
  split_ifs <;> rfl

theorem tate_twist [Fact p.Prime] (χ : K →* Rˣ) : (ρ.twist χ).tate A = (ρ.tate A).twist χ⁻¹ :=
  MonoidHom.ext fun g => by simp [tate_apply, smul_smul, mul_comm]

theorem tate_eq_dual [Fact p.Prime] (hp : (p : R) = 0) (h : ∀ g ∈ K, (p : ℤ_[p]) ∣ eps p g - 1) : ρ.tate A = ρ.dual :=
  MonoidHom.ext fun g => by simp [tate_apply, epsChar_eq_one_of_char hp (h g g.2)]

namespace IsRep

theorem mono (a : ρ.IsRep A S) (h : S ⊆ T) : ρ.IsRep A T := ⟨a.p_mem, a.cont, fun g hg => a.unr g (inertiaOff_anti h hg)⟩

theorem map (a : ρ.IsRep A S) {R' : Type} [CommRing R'] [Algebra A R'] (f : R →ₐ[A] R') :
    (ρ.map f.toRingHom).IsRep A S := ⟨a.p_mem, a.cont.map f, fun g hg => by simp [a.unr g hg]⟩

theorem base (a : ρ.IsRep A S) (R' : Type) [CommRing R'] [Algebra A R'] [Algebra R R'] [IsScalarTower A R R'] :
    (ρ.base R').IsRep A S := a.map (IsScalarTower.toAlgHom A R R')

theorem extend [IsLocalRing A] (a : ρ.IsRep A S) (B : Type) [CommRing B] [IsLocalRing B] [Algebra A B] [Algebra B R]
    [IsScalarTower A B R] [IsLocalHom (algebraMap A B)] : ρ.IsRep B S :=
  ⟨by simpa using map_nonunit (algebraMap A B) _ a.p_mem, a.cont.extend B, a.unr⟩

theorem localHom [IsLocalRing A] [IsLocalRing B] {ρ : MatRep K ι A} (a : ρ.IsRep A S) (φ : A →+* B) [IsLocalHom φ] :
    (ρ.map φ).IsRep B S := ⟨by simpa using map_nonunit φ _ a.p_mem, a.cont.localHom φ, fun g hg => by simp [a.unr g hg]⟩

theorem res (a : ρ.IsRep A S) (h : L ≤ K) : (ρ.res h).IsRep A S :=
  ⟨a.p_mem, a.cont.pull (continuous_inclusion h), fun _ hg => a.unr _ hg⟩

theorem conj (a : ρ.IsRep A S) (g : 𝔾 p) (h : ∀ x ∈ L, g * x * g⁻¹ ∈ K) (hS : ∀ w, g • w ∈ S → w ∈ T) :
    (ρ.conj g h).IsRep A T :=
  ⟨a.p_mem, a.cont.pull (((IsTopologicalGroup.continuous_conj g).comp continuous_subtype_val).subtype_mk _),
    fun _ ⟨w, hw, hx⟩ => a.unr _ ⟨g • w, mt (hS w) hw, Place.conj_mem_I_smul.2 hx⟩⟩

theorem twist (a : ρ.IsRep A S) {χ : K →* Rˣ} (hc : IsCont A fun g => (χ g : R)) (hu : ∀ g ∈ inertiaOff K S, χ g = 1) :
    (ρ.twist χ).IsRep A S := ⟨a.p_mem, a.cont.twist hc, fun g hg => by simp [a.unr g hg, hu g hg]⟩

theorem twist_cl (a : ρ.IsRep A S) {χ : Cl K S →* Rˣ} (hc : IsCont A fun g => (χ g : R)) :
    (ρ.twist (χ.comp (toCl K S).toMonoidHom)).IsRep A S :=
  a.twist (hc.comp (toCl K S).continuous) fun g ⟨_, hw, hg⟩ =>
    (congrArg χ ((cl_coe g).symm.trans (cl_eq_one_of_mem_I hw hg))).trans χ.map_one

theorem dual (a : ρ.IsRep A S) : ρ.dual.IsRep A S :=
  ⟨a.p_mem, a.cont.dual, fun g ⟨w, hw, hg⟩ => by simp [a.unr g⁻¹ ⟨w, hw, w.I.inv_mem hg⟩]⟩

theorem tate [Fact p.Prime] [IsLocalRing A] (a : ρ.IsRep A S) (hS : pPlaces p ⊆ S) : (ρ.tate A).IsRep A S :=
  a.dual.twist (isCont_epsChar a.p_mem) fun _ ⟨_, hw, hg⟩ =>
    epsChar_eq_one (Place.eps_eq_one_of_mem_I (fun h => hw (hS h)) hg)

theorem one (hp : (p : A) ∈ nonunits A) : (1 : MatRep K ι R).IsRep A S := ⟨hp, .one, fun _ _ => rfl⟩

theorem ofChar (hp : (p : A) ∈ nonunits A) {χ : K →* Rˣ} (hc : IsCont A fun g => (χ g : R))
    (hu : ∀ g ∈ inertiaOff K S, χ g = 1) : (ofChar χ).IsRep A S := (one hp).twist hc hu

theorem cobd (a : ρ.IsRep A S) {M : Type} [AddCommGroup M] [Module R M] [Module A M] [IsScalarTower A R M] (x : ι → M) :
    IsContCocycle A (ρ.tensor M) (inertiaOff K S) (cobd (ρ.tensor M) x) :=
  .cobd (a.cont.orbit x) fun g hg => by simp [a.unr g hg]

theorem range_cobd_le (a : ρ.IsRep A S) (Z : Set (Place p)) : LinearMap.range (ArtinSoluble.cobd ρ.lin) ≤ ρ.selmerCocyclesTrivialOn A S Z := by
  rintro _ ⟨x, rfl⟩
  exact ⟨a.cobd x, fun _ _ => ⟨x, fun _ _ => rfl⟩⟩

end IsRep

theorem cocycles_mono (h : S ⊆ T) : ρ.cocycles A S ≤ ρ.cocycles A T := fun _ a => IsContCocycle.anti a (inertiaOff_anti h)

end MatRep

section Field

variable {K : LimitField p} [IsNoetherianRing A] {X : Type} [AddCommGroup X] [Module R X] [Module A X]

theorem isClosed_map_subtype {H : Subgroup K.toSubgroup} (hH : IsClosed (H : Set K.toSubgroup)) :
    IsClosed (H.map K.toSubgroup.subtype : Set (𝔾 p)) := (hH.isCompact.image continuous_subtype_val).isClosed

theorem mem_of_mem_ramKer (hS : IsStable K S) {H : Subgroup K.toSubgroup} (hH : IsClosed (H : Set K.toSubgroup))
    (hI : ∀ g ∈ inertiaOff K.toSubgroup S, g ∈ H) {g : K.toSubgroup} (hg : (g : 𝔾 p) ∈ ramKer K S) : g ∈ H :=
  (Subgroup.mem_map_iff_mem K.toSubgroup.subtype_injective).1 <| (ramKer_le_iff hS (isClosed_map_subtype hH)).2
    (fun w hw x hx => ⟨⟨x, hx.2⟩, hI _ ⟨w, hw, hx.1⟩, rfl⟩) hg

theorem MatRep.IsRep.ramKer {ρ : MatRep K.toSubgroup ι R} (a : ρ.IsRep A S) (hS : IsStable K S) {g : K.toSubgroup}
    (hg : (g : 𝔾 p) ∈ ramKer K S) : ρ g = 1 :=
  mem_of_mem_ramKer hS (H := MonoidHom.ker ρ) (a.cont.isCont.isClosed_eq (.const 1)) a.unr hg

omit [Algebra A R] in
theorem IsContCocycle.ramKer {π : Representation R K.toSubgroup X} {h} (a : IsContCocycle A π (inertiaOff K S) h)
    (hS : IsStable K S) {g : K.toSubgroup} (hg : (g : 𝔾 p) ∈ ramKer K S) : h g = 0 :=
  mem_of_mem_ramKer hS (H := a.zeros) a.cont.isClosed_zero a.unr hg

omit [Algebra A R] in
theorem IsContCocycle.eq_on_D [Fact p.Prime] {π : Representation R K.toSubgroup X} {J J' h h'} (a : IsContCocycle A π J h)
    (a' : IsContCocycle A π J' h') {q : Marked p} (hq : q.IsOver K)
    (hτ : h ⟨q.τ, hq.isTau.1.2⟩ = h' ⟨q.τ, hq.isTau.1.2⟩) (hφ : h ⟨q.φ, hq.isFrob.1⟩ = h' ⟨q.φ, hq.isFrob.1⟩)
    {g : K.toSubgroup} (hg : g • q.w = q.w) : h g = h' g := by
  have c : IsContCocycle A π ∅ fun g => h g - h' g :=
    ⟨fun g g' => by simp only [a.mul, a'.mul, map_sub]; abel, a.cont.sub a'.cont, by simp⟩
  exact sub_eq_zero.1 <| (Subgroup.mem_map_iff_mem (K := c.zeros) (x := g) K.toSubgroup.subtype_injective).1 <|
    hq.D_le (isClosed_map_subtype c.cont.isClosed_zero) ⟨_, sub_eq_zero.2 hτ, rfl⟩ ⟨_, sub_eq_zero.2 hφ, rfl⟩ ⟨hg, g.2⟩

theorem IsBalanced.xi {E : ImagQuad p} (hK : K ≤ E.E) (hS : IsLevel K S) : IsBalanced E K S (S \ E.P) :=
  ⟨hK, hS, (hS.toIsPrimeSet.diff (E.isPrimeSet_P hK).stable).stable, fun _ h => ⟨hS.pPlaces_subset h.1, h.2⟩, le_rfl⟩

theorem IsBalanced.tilde {E : ImagQuad p} (hK : K ≤ E.E) (hS : IsLevel K S) : IsBalanced E K S E.ConjugatePlaces :=
  ⟨hK, hS, (E.isPrimeSet_conjugatePlaces hK).stable, le_rfl, fun _ h => ⟨hS.pPlaces_subset h.1, h.2⟩⟩

theorem IsBalanced.isPrimeSet {E : ImagQuad p} {Z} (h : IsBalanced E K S Z) : IsPrimeSet K Z :=
  ⟨h.stable, h.level.finite.subset (Set.image_mono fun _ hz => (h.upper hz).1)⟩

end Field

end ArtinSoluble
