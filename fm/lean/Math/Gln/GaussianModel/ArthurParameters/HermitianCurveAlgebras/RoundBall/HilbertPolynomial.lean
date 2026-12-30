import Gln.GaussianModel.ArthurParameters.HermitianCurveAlgebras.RoundBall.Frame
import Gln.GaussianModel.Ramanujan.Variety.GradedModule.Basic

namespace ArthurParameters.Spectator

open RamanujanBound Variety Function Module Filter

noncomputable section

namespace Round

variable {k : Type} [Field k] {r : ℕ} {ℜ : (base k r).Alg} [IsMulCommutative ℜ.B]

scoped instance (priority := 50) instCommRingB_gaussianModel : CommRing ℜ.B := { toRing := ℜ.ring, mul_comm := mul_comm' }

variable (ℜ) in
abbrev variety : Variety k where
  G := ℤ
  A := ℜ.B
  deg := ℜ.deg
  graded := ℜ.graded
  irr := .span (.range (coord ℜ))
  irr_fg := Submodule.fg_span (Set.finite_range _)
  irr_homog := Ideal.homogeneous_span ℜ.deg _ (Set.forall_mem_range.2 fun i => ⟨_, coord_mem i⟩)

scoped instance instModuleBCarrier (N : (variety ℜ).Mod) : Module ℜ.B N := N.module
scoped instance instIsScalarTowerBCarrier (N : (variety ℜ).Mod) : IsScalarTower k ℜ.B N := N.tower

theorem finrank_eq_of_bijOn {A B : Type} [AddCommGroup A] [Module k A] [AddCommGroup B] [Module k B] {U : Submodule k A} {V : Submodule k B} (f : A →ₗ[k] B)
    (h : Set.BijOn f U V) : finrank k U = finrank k V := (LinearEquiv.ofBijective (f.restrict h.1) h.bijective).finrank_eq

variable {M N P : (variety ℜ).Mod} {ι κ : Type} [Fintype ι] [Fintype κ] {U V W : Bundle ℜ} {i : Fin (r + 1)}

def hilb (N : (variety ℜ).Mod) : Germ (atTop : Filter ℤ) ℝ := ↑fun j : ℤ => (finrank k (N.deg j) : ℝ)

theorem hilb_congr (h : ∀ j : ℤ, finrank k (M.deg j) = finrank k (N.deg j)) : hilb M = hilb N := by simp only [hilb, h]

variable (N i) in
def loc : N →ₗ[ℜ.B] LocalizedModule (.powers (coord ℜ i)) N := LocalizedModule.mkLinearMap ..

theorem loc_eq_zero {x : N} : loc N i x = 0 ↔ ∃ n : ℕ, coord ℜ i ^ n • x = 0 :=
  (IsLocalizedModule.eq_zero_iff (.powers (coord ℜ i)) (LocalizedModule.mkLinearMap _ N)).trans
    ⟨fun ⟨⟨_, n, rfl⟩, h⟩ => ⟨n, h⟩, fun ⟨n, h⟩ => ⟨⟨_, n, rfl⟩, h⟩⟩

theorem loc_eq_zero' {x : N} : loc N i x = 0 ↔ ∀ᶠ n : ℕ in atTop, coord ℜ i ^ n • x = 0 := loc_eq_zero.trans
  ⟨fun ⟨n, h⟩ => eventually_atTop.2 ⟨n, fun m l => by rw [← pow_sub_mul_pow _ l, mul_smul, h, smul_zero]⟩, Eventually.exists⟩

variable (N i) in
theorem loc_bijective : Bijective fun x : LocalizedModule (.powers (coord ℜ i)) N => coord ℜ i • x :=
  (Module.End.isUnit_iff _).1 (IsLocalizedModule.map_units (S := .powers (coord ℜ i)) (LocalizedModule.mkLinearMap _ N) ⟨_, Submonoid.mem_powers _⟩)

variable (N) in
def columnHom {a b : ℤ} (A : Matrix κ ι ℜ.B) (h : ∀ x y, A x y ∈ ℜ.deg (b - a : ℤ)) : (Mod.pi fun _ : ι => N.twist a) ⟶ Mod.pi fun _ : κ => N.twist b where
  hom.toFun := column (F := N) A
  hom.map_add' _ _ := funext fun _ => by simp [column, Finset.sum_add_distrib]
  hom.map_smul' z _ := funext fun _ => by simp [column, Finset.smul_sum, smul_smul, mul_comm z]
  map_mem m _ _ := sum_mem fun y _ => N.smul_mem' (h ..) (m y trivial) (by abel)

variable (N V) in
def inside : Submodule ℜ.B (V.ι → N) := ⨅ (i) (a), (loc N i ∘ₗ .proj a ∘ₗ
  ((columnHom N (a := 0) (b := V.c) (V.e i) (by simpa using V.mem i)).hom - LinearMap.lsmul ℜ.B _ (coord ℜ i ^ V.c))).ker

theorem mem_inside {x} : x ∈ inside N V ↔ ∀ i a, loc N i (column (V.e i) x a - coord ℜ i ^ V.c • x a) = 0 := by
  simp only [inside, Submodule.mem_iInf]; rfl

theorem mem_inside' {x} : x ∈ inside N V ↔ ∀ i, column (V.e i) (loc N i ∘ x) = coord ℜ i ^ V.c • (loc N i ∘ x) := by
  simp only [mem_inside, column_comp, funext_iff, map_sub, sub_eq_zero, map_smul]; rfl

instance (d : ℤ) : (Mod.pi fun _ : V.ι => N.twist d).Homog (inside N V) := Mod.homog_of_proj _ fun g x m => mem_inside.2 fun i a => by
  obtain ⟨n, h⟩ := loc_eq_zero.1 (mem_inside.1 m i a)
  let f := columnHom N (a := d) (b := d + V.c) (V.e i) (by simpa using V.mem i)
  let φ : (V.ι → N) →ₗ[ℜ.B] N := LinearMap.lsmul ℜ.B N (coord ℜ i ^ n) ∘ₗ LinearMap.proj (φ := fun _ => N) a ∘ₗ (f.hom - LinearMap.lsmul ℜ.B (V.ι → N) (coord ℜ i ^ V.c))
  have := Mod.proj_comm (Mod.pi fun _ : V.ι => N.twist d) N φ (add_left_injective (d + V.c + n))
    (fun g x m => N.smul_mem' (h := g + (d + V.c)) (deg_pow i n) (Submodule.sub_mem _ (f.map_mem m a trivial) (N.smul_mem' (h := g + d) (deg_pow i V.c) (m a trivial)))) g x
  exact loc_eq_zero.2 ⟨n, this.symm.trans ((congrArg _ h).trans (map_zero _))⟩

variable (N V) in
abbrev times : (variety ℜ).Mod := (Mod.pi fun _ : V.ι => N.twist V.twist).sub (inside N V)

section
variable {B X : Type} [CommRing B] [AddCommGroup X] [Module B X]

omit [Fintype κ] in
theorem column_smul (A : Matrix κ ι B) (z : B) (x : ι → X) : column A (z • x) = z • column A x := column_comp A (.lsmul B X z) x

omit [Fintype κ] in
theorem smul_column (A : Matrix κ ι B) (z : B) (x : ι → X) : column (z • A) x = z • column A x := funext fun _ => by simp [column, Finset.smul_sum, smul_smul]

end

theorem column_e {X : Type} [AddCommGroup X] [Module ℜ.B X] (i) (x : V.ι → X) : column (V.e i) x ∈ V.sections X := fun j => by
  rw [← column_mul, V.mul]; exact smul_column ..

theorem inside_of {x} (h : x ∈ V.sections N) : x ∈ inside N V := mem_inside.2 fun i a => by simp [h i]

theorem loc_mem {x} (h : x ∈ inside N V) (i) : loc N i ∘ x ∈ V.sections _ := fun j => by
  have := column_e i (loc N i ∘ x) j
  rw [mem_inside'.1 h i, column_smul, smul_comm (coord ℜ j ^ V.c)] at this
  exact funext fun a => Frame.pow_injective (ℜ := ℜ) (loc_bijective N i).1 V.c (congrFun this a)

def timesMap (f : M ⟶ N) (V : Bundle ℜ) : times M V ⟶ times N V := Mod.subMap (Mod.piMap fun _ => Mod.twistMap f _) _ _ fun x m => mem_inside.2 fun i a =>
  loc_eq_zero.2 <| (loc_eq_zero.1 (mem_inside.1 m i a)).imp fun n e => show _ • (column _ (f.hom ∘ x) a - _ • f.hom (x a)) = 0 by
    simpa [column_comp] using congrArg f.hom e

theorem hilb_equiv (σ : U.ι ≃ V.ι) (tw : U.twist = V.twist) (c : U.c = V.c) (e : ∀ i a b, U.e i a b = V.e i (σ a) (σ b)) : hilb (times N V) = hilb (times N U) := by
  have (x : V.ι → N) : x ∘ σ ∈ inside N U ↔ x ∈ inside N V := by
    simp only [mem_inside, column, σ.surjective.forall, ← σ.sum_comp, e, c, comp_apply]
  refine hilb_congr fun j => finrank_eq_of_bijOn (((LinearMap.funLeft ℜ.B N σ).restrict fun x => (this x).2).restrictScalars k)
    ⟨fun x m a _ => N.mem_of_eq (m (σ a) trivial) (by rw [tw]), fun x _ y _ e => Subtype.ext (σ.surjective.injective_comp_right congr(($e).1)), fun x m => ?_⟩
  have e : (x.1 ∘ σ.symm) ∘ σ = x.1 := by ext; simp
  exact ⟨⟨_, (this _).1 (e.symm ▸ x.2)⟩, fun a _ => N.mem_of_eq (m (σ.symm a) trivial) (by rw [tw]), Subtype.ext e⟩

variable [Module.Finite (base k r).A ℜ.B]

variable (ℜ) in
theorem ordinary : (variety ℜ).Ordinary (1 : ℤ) (coord ℜ) := by
  refine ⟨by simpa [← Function.id_def] using bijective_id, coord_mem, ?_, rfl⟩
  rw [show MvPolynomial.aeval (coord ℜ) = IsScalarTower.toAlgHom k (base k r).A ℜ.B from MvPolynomial.algHom_ext (MvPolynomial.aeval_X _)]
  exact (RingHom.finite_algebraMap (A := (base k r).A)).2 ‹_›

instance : (variety ℜ).Projective := (ordinary ℜ).projective

scoped instance instIsNoetherianRingB : IsNoetherianRing ℜ.B := .of_finite (base k r).A _

theorem eventually_int {p : ℤ → Prop} (h : ∀ᶠ n : ℕ in atTop, p (0 + n • 1)) : ∀ᶠ j in atTop, p j := by
  rw [← Nat.map_cast_int_atTop, eventually_map]; simpa using h

variable (N) in
theorem eventually_loc [Module.Finite ℜ.B N] : ∀ᶠ j : ℤ in atTop, ∀ x ∈ N.deg j, (∀ i, loc N i x = 0) → x = 0 :=
  eventually_int <| ((ordinary ℜ).polarises.eventually_torsion N 0).mono fun _ h x m e => h x m <|
    (Ideal.span_le (I := Ideal.radical (LinearMap.toSpanSingleton ℜ.B N x).ker)).2 (Set.forall_mem_range.2 fun i => loc_eq_zero.1 (e i))

theorem eventually_range [Module.Finite ℜ.B N] (f : M ⟶ N) :
    ∀ᶠ j : ℤ in atTop, ∀ y ∈ N.deg j, (∀ i, ∃ (n : ℕ) (x : M), f x = coord ℜ i ^ n • y) → ∃ x ∈ M.deg j, f x = y :=
  (eventually_loc (Mod.coker f)).mono fun _ h y m e => Mod.exists_preimage f m <| (Submodule.Quotient.mk_eq_zero _).1 <|
    h _ ⟨y, m, rfl⟩ fun i => loc_eq_zero.2 ((e i).imp fun _ => (Submodule.Quotient.mk_eq_zero f.hom.range).2)

variable [Module.Finite ℜ.B M] [Module.Finite ℜ.B N] [Module.Finite ℜ.B P]

instance : Module.Finite ℜ.B (times N V) :=
  have : IsNoetherian ℜ.B N := isNoetherian_of_isNoetherianRing_of_finite ..
  .of_injective (inside N V).subtype Subtype.val_injective

theorem hilb_exact (f : M ⟶ N) (g : N ⟶ P) (inj : ∀ i x, f x = 0 → loc M i x = 0) (comp : ∀ i x, loc P i (g (f x)) = 0)
    (exact : ∀ i y, g y = 0 → ∃ (n : ℕ) (x : M), f x = coord ℜ i ^ n • y) (surj : ∀ i z, ∃ (n : ℕ) (y : N), g y = coord ℜ i ^ n • z) : hilb N = hilb M + hilb P := by
  refine Germ.coe_eq.2 ?_
  filter_upwards [eventually_loc M, eventually_loc P, eventually_range f, eventually_range g] with j a b c d
  have e : (g.part j).ker = (f.part j).range := le_antisymm
    (fun (y : N.deg j) (h : g.part j y = 0) => let ⟨x, m, e⟩ := c y.1 y.2 (exact · y.1 congr(($h).1)); ⟨⟨x, m⟩, Subtype.ext e⟩) (by rintro _ ⟨x, rfl⟩; exact Subtype.ext (b _ (Subtype.property _) (comp · x)))
  rw [← (g.part j).finrank_range_add_finrank_ker, e, LinearMap.range_eq_top.2 fun z : P.deg j => let ⟨y, m, e⟩ := d z z.2 (surj · z); ⟨⟨y, m⟩, Subtype.ext e⟩, finrank_top,
    LinearMap.finrank_range_of_inj ((injective_iff_map_eq_zero _).2 fun (x : M.deg j) (h : f.part j x = 0) => Subtype.ext (a x x.2 (inj · x congr(($h).1)))), add_comm]
  exact Nat.cast_add ..

variable (N) in
theorem additiveOn_hilb {z : ℜ.B} (h : ∀ x : N, z • x = 0) : AdditiveOn z fun V => hilb (times N V) := by
  rintro U V W ⟨A, B, hA, hB, H⟩
  replace H (i) := H _ i (loc_bijective N i) (LocalizedModule.induction_on fun x s => by rw [LocalizedModule.smul'_mk, h, LocalizedModule.zero_mk])
  have zero {V i} {x : times N V} (h : loc N i ∘ x.1 = 0) : loc _ i x = 0 :=
    loc_eq_zero'.2 ((eventually_all.2 fun a => loc_eq_zero'.1 (congrFun h a)).mono fun n e => Subtype.ext (funext e))
  have onto {U V i} (f : times N U ⟶ times N V) (A : Matrix V.ι U.ι ℜ.B) (hf : ∀ x, (f x).1 = column (F := N) A x.1) (y : times N V)
      (h : loc N i ∘ y.1 ∈ column A '' U.sections _) : ∃ (n : ℕ) (x : times N U), f x = coord ℜ i ^ n • y := by
    obtain ⟨ξ, m, e⟩ := h
    obtain ⟨⟨_, n, rfl⟩, h⟩ := IsLocalizedModule.exist_integer_multiples_of_finite (.powers (coord ℜ i)) (LocalizedModule.mkLinearMap _ N) ξ
    choose x h using h
    replace h : loc N i ∘ x = coord ℜ i ^ n • ξ := funext h
    let x' : times N U := ⟨_, inside_of (column_e i x)⟩
    obtain ⟨l, z⟩ := loc_eq_zero.1 <| zero (i := i) (x := f x' - coord ℜ i ^ (n + U.c) • y) <| by
      have : loc N i ∘ (f x').1 = coord ℜ i ^ (n + U.c) • loc N i ∘ y.1 := by
        rw [hf, ← column_comp, ← column_comp, h, column_smul, m i, smul_smul, column_smul, e, pow_add]
      exact funext fun a => (map_sub ..).trans (sub_eq_zero.2 ((congrFun this a).trans ((loc N i).map_smul _ (y.1 a)).symm))
    exact ⟨l + (n + U.c), coord ℜ i ^ l • x', by rw [pow_add, mul_smul, ← sub_eq_zero, map_smul, ← smul_sub, z]⟩
  let f : times N U ⟶ times N V := Mod.subMap (columnHom N A hA) _ _ fun x m => mem_inside'.2 fun i => (column_comp A (loc N i) x ▸ (H i).1.1 (loc_mem m i)).1 i
  let g : times N V ⟶ times N W := Mod.subMap (columnHom N B hB) _ _ fun x m => mem_inside'.2 fun i => (H i).2.le ⟨_, loc_mem m i, column_comp B (loc N i) x⟩ i
  have nil {U V : Bundle ℜ} {i} (A : Matrix V.ι U.ι ℜ.B) {x : U.ι → N} (h : column A x = 0) : column A (loc N i ∘ x) = 0 := by rw [column_comp, h]; ext; simp
  refine hilb_exact f g (fun i x e => zero ?_) (fun i x => zero ?_) (fun i y e => onto f A (fun _ => rfl) y ((H i).1.2.2 ⟨loc_mem y.2 i, nil B congr(($e).1)⟩))
    fun i y => onto g B (fun _ => rfl) y ((H i).2.ge (loc_mem y.2 i))
  · exact (H i).1.2.1 (loc_mem x.2 i) (fun j => by ext; simp [column]) ((nil A congr(($e).1)).trans (by ext; simp [column]))
  · have := ((H i).1.1 (loc_mem x.2 i)).2
    rwa [column_comp, column_comp] at this

theorem hilb_times_exact (f : M ⟶ N) (g : N ⟶ P) (inj : Injective f) (surj : Surjective g) (exact : Exact f g) (V) :
    hilb (times N V) = hilb (times M V) + hilb (times P V) := by
  have onto {M N : (variety ℜ).Mod} (f : M ⟶ N) (i) (y : times N V) (h : ∀ a, ∃ x, f x = y.1 a) : ∃ (n : ℕ) (x : times M V), timesMap f V x = coord ℜ i ^ (n + V.c) • y := by
    choose x h using h
    obtain ⟨n, e⟩ := (eventually_all.2 fun a => loc_eq_zero'.1 (mem_inside.1 y.2 i a)).exists
    let x' : times M V := ⟨_, inside_of (column_e i x)⟩
    refine ⟨n, coord ℜ i ^ n • x', Subtype.ext (funext fun a => show f (coord ℜ i ^ n • column (V.e i) x a) = coord ℜ i ^ (n + V.c) • y.1 a from ?_)⟩
    simpa [column, h, smul_sub, sub_eq_zero, pow_add, mul_smul] using e a
  refine hilb_exact (timesMap f V) (timesMap g V) (fun i x e => ?_) (fun i x => ?_)
    (fun i y e => let ⟨_, h⟩ := onto f i y fun a => (exact _).1 congr(($e).1 a); ⟨_, h⟩) fun i y => let ⟨_, h⟩ := onto g i y fun _ => surj _; ⟨_, h⟩
  · rw [show x = 0 from Subtype.ext (funext fun a => inj (congr(($e).1 a).trans f.hom.map_zero.symm)), map_zero]
  · rw [show timesMap g V (timesMap f V x) = 0 from Subtype.ext (funext fun a => exact.apply_apply_eq_zero _), map_zero]

end Round

end

end ArthurParameters.Spectator
