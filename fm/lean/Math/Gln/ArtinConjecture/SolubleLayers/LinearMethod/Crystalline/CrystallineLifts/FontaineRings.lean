import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Crystalline.CrystallineLifts.HodgeFiltration
import Gln.ArtinConjecture.SolubleLayers.PadicPeriods.PeriodRings.PartialExponential
import Gln.ArtinConjecture.SolubleLayers.PadicPeriods.Continuity
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.ArtinMap
set_option linter.unusedSectionVars false
open TensorProduct Matrix
noncomputable section
namespace ArtinSoluble.L.Crys.CrystallineLifts
section
variable {k A B B' G ν N : Type} [NormedField k] [CommRing A] [Algebra k A] [CommRing B] [Algebra k B] [CommRing B'] [Algebra k B']
  [Module.Finite k A] [Fintype ν] [DecidableEq ν] [Fintype N] [DecidableEq N] [Group G] [TopologicalSpace G] [R : Aug k A]

variable (B) in
theorem flatten (θ : Matrix ν ν A →ₐ[k] Matrix N N k) : ∃ Θ : Matrix ν ν (A ⊗[k] B) →* Matrix N N B,
    (∀ M, Θ (inc k B M) = (θ M).map (algebraMap k B)) ∧ ∀ (f : B →ₐ[k] B) W, Θ ((tm A f).mapMatrix W) = (Θ W).map f := by
  let t (M : Matrix ν ν A) (x : B) : Matrix ν ν (A ⊗[k] B) := of fun i j => M i j ⊗ₜ x
  obtain ⟨Θ, h⟩ : ∃ Θ : Matrix ν ν (A ⊗[k] B) →+ Matrix N N B, ∀ M x, Θ (t M x) = (θ M).map (· • x) := by
    refine ⟨.mk' (fun W => of fun a b => ∑ i, ∑ j, co (entryLinearMap k k a b ∘ₗ θ.toLinearMap ∘ₗ singleLinearMap k i j) (W i j))
      fun _ _ => by ext; simp [Finset.sum_add_distrib], fun M x => ?_⟩
    conv_rhs => rw [matrix_eq_sum_single M]
    ext; simp [t, Matrix.sum_apply, Finset.sum_smul]
  have ind (W) (P : Matrix ν ν (A ⊗[k] B) → Prop) (add : ∀ x y, P x → P y → P (x + y)) (h : ∀ M x, P (t M x)) : P W := by
    have z : P 0 := by convert h 0 0; ext; simp [t]
    refine Matrix.induction_on' W z add fun i j x => co_ind x (fun x => P (single i j x)) (fun _ _ => by rw [single_add]; exact add _ _) fun a μ => ?_
    convert h (single i j a) (co μ x); ext; simp [t, single, ite_tmul]
  have i (M) : Θ (inc k B M) = (θ M).map (algebraMap k B) := (h M 1).trans (by simp [Algebra.smul_def])
  refine ⟨⟨⟨Θ, by simpa using i 1⟩, fun V W => ?_⟩, i, fun f W => ?_⟩
  · refine ind V (fun V => Θ (V * W) = Θ V * Θ W) (by simp +contextual [add_mul]) fun M x =>
      ind W (fun W => Θ (t M x * W) = Θ (t M x) * Θ W) (by simp +contextual [mul_add]) fun M' y => ?_
    rw [show t M x * t M' y = t (M * M') (x * y) by ext; simp [t, mul_apply, sum_tmul], h, h, h, map_mul]
    ext; simp only [mul_apply, map_apply, Finset.sum_smul, smul_mul_smul_comm]
  · exact ind W (fun W => Θ ((tm A f).mapMatrix W) = f.mapMatrix (Θ W)) (fun _ _ a b => by simp only [map_add, a, b]) fun M x => (h M (f x)).trans (by ext; simp [h])

theorem Fund.Const.adm {F : Fund k B G ν} {V : G → Matrix ν ν A} (h : F.Const V) {ι : B' →ₐ[k] B} (inj : Function.Injective ι) (le : F.Cr ≤ ι.range)
    (τ : G → B' →ₐ[k] B') (c : ∀ g x, ι (τ g x) = F.σ g (ι x)) (per : ∀ j, ∃ w, IsUnit w ∧ ∀ g, (F.χ j g : k) • τ g w = w) (θ : Matrix ν ν A →ₐ[k] Matrix N N k) :
    ∃ W : GL N B', ∀ g, (θ (V g)).map (algebraMap k B') * W.val.map (τ g) = W.val := by
  obtain ⟨W, m, r, e⟩ := h
  obtain ⟨W, rfl⟩ : ∃ X, (tm A ι).mapMatrix X = W := by
    choose X h using fun i j => co_ind (W i j) (fun y => ∃ x, tm A ι x = y) (fun _ _ => (tm A ι).range.add_mem) fun a μ =>
      (le (m i j μ)).elim fun x h => ⟨a ⊗ₜ x, congrArg (a ⊗ₜ ·) h⟩
    exact ⟨of X, ext h⟩
  choose w u hw using per
  obtain ⟨Θ, a, b⟩ := flatten B' θ
  have r : rd.mapMatrix W = 1 := ext fun i j => inj (by simpa [one_apply] using congrFun₂ r i j)
  refine ⟨(((isUnit_of_rd_mapMatrix_eq_one r).mul (isUnit_diagonal.2 (Pi.isUnit_iff.2 fun j => (u j).map (Algebra.TensorProduct.includeRight (R := k) (A := A))))).map Θ).unit, fun g => ?_⟩
  have c (x) : tm A ι (tm A (τ g) x) = tm A (F.σ g) (tm A ι x) := by induction x <;> simp [*]
  have inj : Function.Injective (tm A ι) := Module.Flat.lTensor_preserves_injective_linearMap ι.toLinearMap inj
  have : inc k B' (V g) * (tm A (τ g)).mapMatrix W = W * inc k B' (F.seed A g) := ext fun i j => inj <| by
    simpa [Fund.seed, inc_mul, mul_diag, Fund.act_apply, c, AlgHom.map_smul_of_tower] using congrFun₂ (e g) i j
  rw [IsUnit.unit_spec, ← a, ← b, ← map_mul, map_mul (AlgHom.mapMatrix _), ← mul_assoc, this, mul_assoc]
  congr 2; ext i j
  rw [Fund.seed, diag_mul]
  by_cases h : i = j <;> simp [h]
  rw [← tmul_smul, hw]

theorem exists_unit_period (τ : G → B →ₐ[k] B) (e : B →ₗ[k] B) (e1 : e 1 = 1) (e2 : ∀ g x, τ g (e x) = e x) (e3 : ∀ c, (∀ g, τ g c = c) → ∀ x, e (c * x) = c * e x)
    {η : G → A} (r : ∀ g, R.r (η g) = 1) (a : Module.Basis N k A) {W : Matrix N N B} (u : IsUnit W)
    (h : ∀ g i j, ∑ l, Algebra.leftMulMatrix a (η g) i l • τ g (W l j) = W i j) : ∃ u, rd u = 1 ∧ ∀ g, η g • tm A (τ g) u = u := by
  let v (j) := ∑ l, a l ⊗ₜ[k] W l j
  have inv (j g) : η g • tm A (τ g) (v j) = v j := by
    dsimp only [v]
    conv_rhs => enter [2, i]; rw [← h g, tmul_sum]
    rw [Finset.sum_comm]
    simp only [v, ← smul_tmul, ← sum_tmul, Algebra.leftMulMatrix_eq_repr_mul, a.sum_repr, map_sum, Finset.smul_sum]; rfl
  obtain ⟨y, hy⟩ := mulVec_surjective_iff_isUnit.2 u fun l => a.repr 1 l • 1
  refine ⟨∑ j, v j * 1 ⊗ₜ e (y j), ?_, fun g => by simp only [map_sum, Finset.smul_sum, map_mul, ← smul_mul_assoc, inv, tensorMap_tmul₃, e2]⟩
  have : ∑ j, rd (v j) * y j = 1 := by
    have := congrArg (fun z : N → B => rd (∑ l, a l ⊗ₜ[k] z l)) hy
    simp only [← smul_tmul, ← sum_tmul, a.sum_repr] at this
    simp only [v, map_sum, Finset.sum_mul]
    rw [Finset.sum_comm]; simpa [mulVec, dotProduct, Finset.smul_sum] using this
  simpa [e1, fun j => e3 (rd (v j)) fun g => by simpa [r] using congrArg rd (inv j g)] using congrArg e this

theorem exists_retraction {Z D : Type} [CommRing Z] [CommRing D] [Algebra Z D] [Nontrivial D] (S : Subalgebra Z D) (h : ∀ c ∈ S, c ≠ 0 → ∃ d ∈ S, 1 = d * c) :
    ∃ e : D →ₗ[Z] D, e 1 = 1 ∧ (∀ x, e x ∈ S) ∧ ∀ c ∈ S, ∀ x, e (c * x) = c * e x := by
  let _ := IsField.toField (R := S) ⟨⟨0, 1, zero_ne_one⟩, mul_comm, fun {c} n =>
    (h c c.2 (by simpa using n)).elim fun d h => ⟨⟨d, h.1⟩, Subtype.ext ((mul_comm ..).trans h.2.symm)⟩⟩
  obtain ⟨e, h⟩ := Module.Projective.exists_dual_eq_one S (one_ne_zero' D)
  exact ⟨S.val.toLinearMap ∘ₗ e.restrictScalars Z, congrArg Subtype.val h, fun x => (e x).2, fun c m x => congrArg Subtype.val (e.map_smul ⟨c, m⟩ x)⟩

theorem push_period {ι : B' →ₐ[k] B} {τ : G → B' →ₐ[k] B'} {σ : G → B →ₐ[k] B} (c : ∀ g x, ι (τ g x) = σ g (ι x)) {d : G → A} {d₀ : G → k} (ne : ∀ g, d₀ g ≠ 0) :
    (∃ u, rd u = 1 ∧ ∀ g, ((d₀ g)⁻¹ • d g) • tm A (τ g) u = u) → ∃ u ∈ tensorSubalgebra A ι.range, rd u = 1 ∧ ∀ g, d g • tm A (σ g) u = d₀ g • u := by
  refine fun ⟨u, r, h⟩ => ⟨tm A ι u, fun μ => ⟨_, (coord_tensorMap ..).symm⟩, by simp [r], fun g => ?_⟩
  have c (x) : tm A ι (tm A (τ g) x) = tm A (σ g) (tm A ι x) := by induction x <;> simp [*]
  rw [← inv_smul_eq_iff₀ (ne g), ← smul_assoc, ← c, ← map_smul, h]
end

open PadicHodge (Γ Qp algClosureTensorMap σB LRep IsRepL)
open P (BdRScalarExtension toPadicComplex₂)
open P.Cris (BcrisScalarExtension)
open P.DeRhamPeriods₂ hiding co
variable {p : ℕ} [hp : Fact p.Prime] {K : PField p} [FiniteDimensional ℚ_[p] K] {ν A : Type} [CommRing A] [Algebra (Qp p) A] [Module.Finite (Qp p) A]
  [R : Aug (Qp p) A] [Fintype ν] [DecidableEq ν] {χ : ν → K.fixingSubgroup →ₜ* (Qp p)ˣ} {V : K.fixingSubgroup → Matrix ν ν A}

variable (p) in
def toDeRham₂ : BcrisScalarExtension p →ₐ[Qp p] BdRScalarExtension p := PadicHodge.coeffTensorMap _ (P.Cris.incl p)
theorem toDR_equivariant (g : Γ p) (x) : toDeRham₂ p (algClosureTensorMap (σB g) x) = ga g (toDeRham₂ p x) := P.Cris.cmap_tmap_comm (P.Cris.incl_σ g) x

open Classical in
def ext1 {M : Type} [One M] (f : K.fixingSubgroup → M) (g : Γ p) : M := if h : g ∈ K.fixingSubgroup then f ⟨g, h⟩ else 1
theorem ext1_mem {M : Type} [One M] (f : K.fixingSubgroup → M) {g} (h) : ext1 f g = f ⟨g, h⟩ := dif_pos h
@[simp] theorem ext1_coe {M : Type} [One M] (f : K.fixingSubgroup → M) (g : K.fixingSubgroup) : ext1 f g = f g := dif_pos g.2

theorem isChar_ext {M : Type} [Monoid M] [TopologicalSpace M] (f : K.fixingSubgroup →* Mˣ) (c : Continuous fun g => (f g).val) :
    (∀ a ∈ K.fixingSubgroup, ∀ b ∈ K.fixingSubgroup, ext1 f (a * b) = ext1 f a * ext1 f b) ∧ ContinuousOn (fun g => (ext1 f g).val) K.fixingSubgroup :=
  ⟨fun a x b y => by rw [ext1_mem _ x, ext1_mem _ y, ext1_mem _ (mul_mem x y), ← map_mul]; rfl,
    continuousOn_iff_continuous_restrict.2 (c.congr fun g => congrArg Units.val (ext1_coe f g).symm)⟩

theorem isChar (χ : K.fixingSubgroup →ₜ* (Qp p)ˣ) : P.IsChar K.fixingSubgroup (ext1 χ) := isChar_ext χ.toMonoidHom (Units.continuous_val.comp χ.continuous)

variable (χ) in
def fund : Fund (Qp p) (BdRScalarExtension p) K.fixingSubgroup ν where
  σ g := ga g.1
  σ_mul g h x := component_ext fun s => by simp [mul_assoc]
  χ := χ
  E := ee p
  P := { carrier := {x | ∀ s, cp s x ∈ Fil p 0}
         add_mem' a b s := by rw [map_add]; exact add_mem (a s) (b s)
         mul_mem' a b s := by rw [map_mul]; exact fil_mul (a s) (b s)
         algebraMap_mem' a s := by rw [component_algebraMap]; exact (leadingTerm_zero_al a).mem }
  Cr := (toDeRham₂ p).range
  le x h := by
    obtain ⟨n, a, b, m, rfl⟩ := mem_spn_iff_exists_sum_tmul.1 (mem_ee_iff_mem_span_frobeniusInvariants.1 h)
    exact sum_mem fun i _ => (P.Cris.mem_bcrisFrobeniusInvariants_iff.1 (m i)).elim fun c h => ⟨a i ⊗ₜ c, congrArg (a i ⊗ₜ ·) h.2⟩
  σE g _ := ga_mem_ee g.1
  σP g x h s := by rw [component_galoisAction]; exact h _
  surj x := (exists_mem_ee_component_sub_mem_fil x).imp fun _ h => ⟨h.1, fun s => by rw [map_sub]; exact h.2 s⟩
  const _ := exists_eq_smul_one_of_mem_ee
  nontrivial := ⟨algebraMap (Qp p) _ 1, 0, fun h => (leadingTerm_zero_al (p := p) 1).ne (by simp) (by rw [← component_algebraMap (s := 1), h, map_zero])⟩
  cont f h := by
    obtain ⟨v, c, e⟩ := Submodule.span_induction (p := fun (w : K.fixingSubgroup → BdRScalarExtension p) _ => ∃ v, DeRhamContinuousOn K.fixingSubgroup v ∧ ∀ g, cp 1 (w g) = v g.1)
      (by rintro _ ⟨j, x, y, rfl⟩
          exact ⟨_, (DeRhamContinuousOn.of (continuousOnInFiniteExtension_char K.fixingSubgroup_isOpen (isChar (χ j)))).mul ((DeRhamContinuousOn.const (cp 1 x)).mul (cts_component_mul _ 1 y)), fun g => by
            simp only [component_smul, map_mul, component_galoisAction, ext1_coe]⟩)
      ⟨_, .const 0, fun _ => map_zero _⟩ (fun _ _ _ _ ⟨v, a, b⟩ ⟨w, c, d⟩ => ⟨fun g => v g + w g, a.add c, fun g => by rw [Pi.add_apply, map_add, b, d]⟩)
      (fun a _ _ ⟨_, c, d⟩ => ⟨_, (DeRhamContinuousOn.const (al a)).mul c, fun g => by rw [Pi.smul_apply, component_smul, d]⟩) h
    refine (algebraMap_isometry (Qp p) ℂ_[p]).isEmbedding.continuous_iff.2 ((c.lead (n := 0) (c := fun g => toPadicComplex₂ (ext1 f g)) fun g m => ?_).restrict.congr
      fun g => congrArg toPadicComplex₂ (ext1_coe f g))
    rw [← e ⟨g, m⟩, ext1_mem _ m, component_smul, map_one, mul_one]; exact leadingTerm_zero_al _

theorem unramified {n : ℕ} (M : K.fixingSubgroup →* Matrix (Fin n) (Fin n) (Qp p)) (c : Continuous M) (u : ∀ g, HasDeg g.1 0 → M g = 1) :
    ∃ W : Matrix (Fin n) (Fin n) (BcrisScalarExtension p), IsUnit W ∧ ∀ g i j, ∑ l, M g i l • algClosureTensorMap (σB g.1) (W l j) = W i j := by
  obtain ⟨W, h⟩ := ((PadicHodge.local_admissibility_laws p).unr n _ _ ⟨K.fixingSubgroup_isOpen, isChar_ext M.toHomUnits c⟩ fun g m d =>
    (ext1_mem _ m).trans (Units.ext (u _ fun x h => by simpa using d x h))).1.2
  refine ⟨W, W.isUnit, fun g i j => .trans ?_ (congrFun₂ (h g g.2) i j)⟩
  simp only [PadicHodge.act, mul_apply, map_apply, ext1_coe, MonoidHom.coe_toHomUnits, Algebra.smul_def]

theorem exists_triv {d : K.fixingSubgroup → A} {d₀ : K.fixingSubgroup → Qp p} (r : ∀ g, R.r (d g) = d₀ g) (ne : ∀ g, d₀ g ≠ 0) (mul : ∀ g h, d (g * h) = d g * d h)
    (c : ∀ μ : A →ₗ[Qp p] Qp p, Continuous (μ <| d ·)) (u : ∀ g, HasDeg g.1 0 → d g = d₀ g • 1) :
    ∃ u ∈ tensorSubalgebra A (toDeRham₂ p).range, rd u = 1 ∧ ∀ g, d g • tm A (ga g.1) u = d₀ g • u := by
  have a := Module.finBasis (Qp p) A
  have u (g : K.fixingSubgroup) (h : HasDeg g.1 0) : (d₀ g)⁻¹ • d g = 1 := (inv_smul_eq_iff₀ (ne g)).2 (u g h)
  obtain ⟨W, w, h⟩ := unramified ((Algebra.leftMulMatrix a).toMonoidHom.comp ⟨⟨fun g => (d₀ g)⁻¹ • d g, u 1 (by simp [HasDeg])⟩, fun g h => by
    simp only [← r, mul, map_mul, mul_inv, smul_mul_smul_comm]⟩) (continuous_matrix fun i j =>
      ((((c R.r.toLinearMap).congr r).inv₀ ne).mul (c (entryLinearMap (Qp p) _ i j ∘ₗ (Algebra.leftMulMatrix a).toLinearMap))).congr fun g => by simp)
    fun g h => (congrArg (Algebra.leftMulMatrix a) (u g h)).trans (map_one _)
  have reg := P.Cris.regular K
  have := reg.dom
  obtain ⟨S, hS⟩ : ∃ S : Subalgebra ℤ_[p] (PadicHodge.Bcris p), ∀ x, x ∈ S ↔ ∀ g ∈ K.fixingSubgroup, σB g x = x :=
    ⟨⨅ g ∈ K.fixingSubgroup, AlgHom.equalizer (σB g) (AlgHom.id ℤ_[p] _), fun x => by simp only [Algebra.mem_iInf]; rfl⟩
  obtain ⟨e, e1, e2, e3⟩ := exists_retraction S fun c m n => by
    simp only [hS] at m ⊢; exact reg.frac 1 c n fun g h => by rw [map_one, m g h]
  refine push_period (σ := fun g : K.fixingSubgroup => ga g.1) (fun g => toDR_equivariant g.1) ne (exists_unit_period (fun g : K.fixingSubgroup => algClosureTensorMap (σB g.1)) (e.baseChange (Qp p))
    (congrArg ((1 : Qp p) ⊗ₜ ·) e1) (fun g x => ?_) (fun c h x => ?_) (fun g => by simp [r, ne]) a w h)
  · induction x with
    | zero => simp only [map_zero]
    | add _ _ a b => simp only [map_add, a, b]
    | tmul a x => exact congrArg (a ⊗ₜ ·) ((hS _).1 (e2 x) g g.2)
  · induction x with
    | zero => simp only [mul_zero, map_zero]
    | add _ _ a b => simp only [mul_add, map_add, a, b]
    | tmul a x =>
      refine P.Cris.fixed_induction reg.unit.ne_zero c (LinearMap.eqLocus (e.baseChange (Qp p) ∘ₗ .mulRight (Qp p) (a ⊗ₜ x)) (LinearMap.mulRight (Qp p) (a ⊗ₜ e x))) fun b k => ?_
      simp [e3 b ((hS _).2 fun g m => k _ (h ⟨g, m⟩))]

def HasPeriod (χ : K.fixingSubgroup →ₜ* (Qp p)ˣ) : Prop := ∃ w : BcrisScalarExtension p, IsUnit w ∧ ∀ g, (χ g : Qp p) • algClosureTensorMap (σB g.1) w = w

theorem Fund.Const.isCrys (h : (fund χ).Const V) (per : ∀ j, HasPeriod (χ j)) {ρ : Γ p → Matrix ν ν A} {T : Matrix ν ν A} (u : IsUnit T)
    (k : ∀ g, V g * T = T * ρ g) : P.IsCrys K.fixingSubgroup (P.ofMatrix ρ) := by
  obtain ⟨t, ht⟩ : ∃ t : (ν → A) ≃ₗ[Qp p] ν → A, ∀ (g : K.fixingSubgroup) x, t (P.ofMatrix ρ g x) = V g • t x :=
    ⟨DistribMulAction.toLinearEquiv (Qp p) _ u.unit, fun g x => show T • ρ g • x = V g • T • x by rw [smul_smul, smul_smul, k]⟩
  have b := Module.finBasis (Qp p) (ν → A)
  let θ := (LinearMap.toMatrixAlgEquiv b).toAlgHom.comp (Algebra.lsmul (Qp p) (Qp p) (ν → A) (A := Matrix ν ν A))
  let M := θ.toMonoidHom.comp ⟨⟨V, ((isUnit_iff_isUnit_det _).2 (h.rep.unit 1)).mul_left_cancel (by rw [← h.rep.mul, mul_one, mul_one])⟩, h.rep.mul⟩
  obtain ⟨W, e⟩ := h.adm (ι := toDeRham₂ p) (PadicHodge.W.coeffTensorMap_injective P.Cris.incl_injective) le_rfl (fun g => algClosureTensorMap (σB g.1)) (fun g => toDR_equivariant g.1) per θ
  refine ⟨_, ext1 M.toHomUnits, ⟨b.map t.symm, fun g m => by
    rw [ext1_mem _ m]; ext; simp [M, θ, LinearMap.toMatrixAlgEquiv_apply, LinearMap.toMatrix_apply, ht ⟨g, m⟩]⟩, ⟨K.fixingSubgroup_isOpen, isChar_ext _ ?_⟩, W,
    fun g m => by rw [PadicHodge.act, ext1_mem _ m]; exact e ⟨g, m⟩⟩
  refine .congr (f := fun g => ∑ i, ∑ j, θ (single i j (V g i j))) (continuous_finset_sum _ fun i _ => continuous_finset_sum _ fun j _ => continuous_matrix fun a b =>
    h.rep.cont (entryLinearMap (Qp p) _ a b ∘ₗ θ.toLinearMap ∘ₗ singleLinearMap (Qp p) i j) i j) fun g => ?_
  simp only [← map_sum, ← matrix_eq_sum_single]; rfl

theorem Fund.Rep.finite [Algebra ℚ_[p] A] [IsScalarTower ℚ_[p] (Qp p) A] (h : (fund χ).Rep V) : ∃ B : Subalgebra ℚ_[p] A, B.toSubmodule.FG ∧ ∀ g i j, V g i j ∈ B := by
  let _ := Algebra.compHom A (algebraMap ℤ_[p] (Qp p))
  have : IsScalarTower ℤ_[p] (Qp p) A := .of_algebraMap_eq' rfl
  have : IsScalarTower ℤ_[p] ℚ_[p] A := .to₁₂₄ _ _ (Qp p) _
  have : CompactSpace K.fixingSubgroup := P.PadicPeriodWeights.compactSpace K.fixingSubgroup_isOpen
  obtain ⟨_, ⟨s, rfl⟩, m, -⟩ := (P.isCont_cocycle (p := p) (fun g => LinearMap.mulLeft (Qp p) (V g)) (c := fun g => V g - 1) (by simp [h.mul, mul_sub]) fun φ =>
    .congr (f := fun g => ∑ i, ∑ j, φ (single i j (V g i j)) - φ 1) (.sub (continuous_finset_sum _ fun i _ => continuous_finset_sum _ fun j _ =>
      h.cont (φ ∘ₗ singleLinearMap (Qp p) i j) i j) continuous_const) fun g => by simp only [← map_sum, ← matrix_eq_sum_single, map_sub]).add (.const 1)
  let B := Algebra.adjoin ℚ_[p] (.range fun x : s × ν × ν => x.1.1 x.2.1 x.2.2)
  exact ⟨B, fg_adjoin_of_finite (Set.finite_range _) fun x _ => isIntegral_trans x (.of_finite (Qp p) x), fun g =>
    (Submodule.span_le (p := (B.restrictScalars ℤ_[p]).matrix.toSubmodule) (s := (s : Set _))).2 (fun x m i j => Algebra.subset_adjoin ⟨(⟨x, m⟩, i, j), rfl⟩) (by simpa using m g : V g ∈ _)⟩

end ArtinSoluble.L.Crys.CrystallineLifts
