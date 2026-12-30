import Gln.ArtinConjecture.GaloisFields.Families.OccurrenceLocus.ClearDenominators
import Gln.ArtinConjecture.GaloisFields.Statements.Families.SimplePoints
set_option autoImplicit false
open Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.f6_61

def Hom2 {B : Type} [CommRing B] {n m l : ℕ} (d : Matrix (Fin l) (Fin n) B) (e : Matrix (Fin n) (Fin m) B)
    (a b : Matrix (Fin n) (Fin n) B) : Prop :=
  ∃ (h0 : Matrix (Fin m) (Fin n) B) (h1 : Matrix (Fin n) (Fin l) B), a - b = e * h0 + h1 * d

structure Deg (B Z : Type) [CommRing B] [CommRing Z] (n m l : ℕ) where
  P : Matrix (Fin n) (Fin n) B
  d : Matrix (Fin l) (Fin n) B
  e : Matrix (Fin n) (Fin m) B
  op : Z → Matrix (Fin n) (Fin n) B
  PP : P * P = P
  dP : d * P = d
  MulEqSelf : P * e = e
  de : d * e = 0
  Pop : ∀ z, P * op z = op z
  operator_differential_compat : ∀ z, ∃ X : Matrix (Fin l) (Fin l) B, d * op z = X * d
  ope : ∀ z, ∃ Y : Matrix (Fin m) (Fin m) B, op z * e = e * Y
  opMul : ∀ z z', Hom2 d e (op (z * z')) (op z * op z')
  opAdd₂ : ∀ z z', Hom2 d e (op (z + z')) (op z + op z')
  op1 : Hom2 d e (op 1) P

namespace Deg
variable {B Z : Type} [CommRing B] [CommRing Z] {n m l : ℕ} (G : Deg B Z n m l) {L : Type} [Field L] (f : B →+* L)

theorem map_mul_mulVec {a b c : ℕ} (M : Matrix (Fin a) (Fin b) B) (N : Matrix (Fin b) (Fin c) B) (x : Fin c → L) :
    (M * N).map f *ᵥ x = M.map f *ᵥ N.map f *ᵥ x := by
  rw [Matrix.map_mul, mulVec_mulVec]

def FixedCycles : Submodule L (Fin n → L) :=
  LinearMap.ker (G.d.map f).mulVecLin ⊓ LinearMap.ker ((G.P.map f).mulVecLin - LinearMap.id)
def OneDegreeBoundaries : Submodule L (Fin n → L) := LinearMap.range (G.e.map f).mulVecLin
abbrev OneDegreeCohomology : Type := G.FixedCycles f ⧸ (G.OneDegreeBoundaries f).comap (G.FixedCycles f).subtype

theorem mem_fixedCycles_iff {x : Fin n → L} : x ∈ G.FixedCycles f ↔ G.d.map f *ᵥ x = 0 ∧ G.P.map f *ᵥ x = x := by
  simp [FixedCycles, sub_eq_zero]

theorem Bs_le_Zs₂ : G.OneDegreeBoundaries f ≤ G.FixedCycles f := by
  rintro _ ⟨w, rfl⟩
  rw [mulVecLin_apply, G.mem_fixedCycles_iff f, ← map_mul_mulVec, ← map_mul_mulVec, G.de, G.MulEqSelf]
  simp

theorem op_mulVec_mem_fixedCycles (z : Z) {x : Fin n → L} (hx : x ∈ G.FixedCycles f) : (G.op z).map f *ᵥ x ∈ G.FixedCycles f := by
  rw [G.mem_fixedCycles_iff f] at hx ⊢
  obtain ⟨X, hX⟩ := G.operator_differential_compat z
  refine ⟨?_, ?_⟩
  · rw [← map_mul_mulVec, hX, map_mul_mulVec, hx.1, mulVec_zero]
  · rw [← map_mul_mulVec, G.Pop]

theorem op_mulVec_mem_boundaries (z : Z) {x : Fin n → L} (hx : x ∈ G.OneDegreeBoundaries f) : (G.op z).map f *ᵥ x ∈ G.OneDegreeBoundaries f := by
  obtain ⟨w, rfl⟩ := hx
  obtain ⟨Y, hY⟩ := G.ope z
  exact ⟨Y.map f *ᵥ w, by simp only [mulVecLin_apply]; rw [← map_mul_mulVec, ← hY, map_mul_mulVec]⟩

theorem sub_mulVec_mem_boundaries_of_homotopic {a b : Matrix (Fin n) (Fin n) B} (h : Hom2 G.d G.e a b) {x : Fin n → L} (hx : x ∈ G.FixedCycles f) :
    a.map f *ᵥ x - b.map f *ᵥ x ∈ G.OneDegreeBoundaries f := by
  obtain ⟨h0, h1, h⟩ := h
  refine ⟨h0.map f *ᵥ x, ?_⟩
  rw [← sub_mulVec, ← Matrix.map_sub _ (map_sub f), h, Matrix.map_add _ (map_add f), add_mulVec, map_mul_mulVec, map_mul_mulVec,
    ((G.mem_fixedCycles_iff f).1 hx).1, mulVec_zero, add_zero, mulVecLin_apply]

def opZ (z : Z) : G.FixedCycles f →ₗ[L] G.FixedCycles f := ((G.op z).map f).mulVecLin.restrict fun _ hx => G.op_mulVec_mem_fixedCycles f z hx

def rho : Z →+* Module.End L (G.OneDegreeCohomology f) :=
  RingHom.mk'
    ({
      toFun := fun z => Submodule.mapQ ((G.OneDegreeBoundaries f).comap (G.FixedCycles f).subtype) ((G.OneDegreeBoundaries f).comap (G.FixedCycles f).subtype)
        (G.opZ f z) fun _ hx => G.op_mulVec_mem_boundaries f z hx
      map_one' := LinearMap.ext fun q => by
        induction q using Submodule.Quotient.induction_on with | _ x =>
        refine (Submodule.Quotient.eq _).2 ?_
        show (G.op 1).map f *ᵥ x.1 - x.1 ∈ G.OneDegreeBoundaries f
        have := G.sub_mulVec_mem_boundaries_of_homotopic f G.op1 x.2
        rwa [((G.mem_fixedCycles_iff f).1 x.2).2] at this
      map_mul' := fun z z' => LinearMap.ext fun q => by
        induction q using Submodule.Quotient.induction_on with | _ x =>
        refine (Submodule.Quotient.eq _).2 ?_
        show (G.op (z * z')).map f *ᵥ x.1 - (G.op z).map f *ᵥ (G.op z').map f *ᵥ x.1 ∈ G.OneDegreeBoundaries f
        rw [← map_mul_mulVec]
        exact G.sub_mulVec_mem_boundaries_of_homotopic f (G.opMul z z') x.2 } : Z →* Module.End L (G.OneDegreeCohomology f))
    fun z z' => LinearMap.ext fun q => by
        induction q using Submodule.Quotient.induction_on with | _ x =>
        refine (Submodule.Quotient.eq _).2 ?_
        show (G.op (z + z')).map f *ᵥ x.1 - ((G.op z).map f *ᵥ x.1 + (G.op z').map f *ᵥ x.1) ∈ G.OneDegreeBoundaries f
        rw [← add_mulVec, ← Matrix.map_add _ (map_add f)]
        exact G.sub_mulVec_mem_boundaries_of_homotopic f (G.opAdd₂ z z') x.2

def Rep (u : Matrix (Fin n) (Fin n) B) (a : Module.End L (G.OneDegreeCohomology f)) : Prop :=
  ∀ x : G.FixedCycles f, ∃ h : u.map f *ᵥ x.1 ∈ G.FixedCycles f,
    a (Submodule.Quotient.mk x) = Submodule.Quotient.mk ⟨u.map f *ᵥ x.1, h⟩

variable {G f}
theorem Rep.add {u v : Matrix (Fin n) (Fin n) B} {a b : Module.End L (G.OneDegreeCohomology f)} (hu : G.Rep f u a) (hv : G.Rep f v b) :
    G.Rep f (u + v) (a + b) := fun x => by
  obtain ⟨h, e⟩ := hu x; obtain ⟨h', e'⟩ := hv x
  have he : (u + v).map f *ᵥ x.1 = u.map f *ᵥ x.1 + v.map f *ᵥ x.1 := by rw [Matrix.map_add _ (map_add f), add_mulVec]
  refine ⟨he ▸ add_mem h h', ?_⟩
  rw [LinearMap.add_apply, e, e', ← Submodule.Quotient.mk_add]
  exact congrArg _ (Subtype.ext he.symm)

theorem Rep.smul {u : Matrix (Fin n) (Fin n) B} {a : Module.End L (G.OneDegreeCohomology f)} (hu : G.Rep f u a) (b : B) :
    G.Rep f (b • u) (f b • a) := fun x => by
  obtain ⟨h, e⟩ := hu x
  have he : (b • u).map f *ᵥ x.1 = f b • (u.map f *ᵥ x.1) := by
    rw [← smul_mulVec]; congr 1; ext i j; simp [map_mul]
  refine ⟨he ▸ Submodule.smul_mem _ _ h, ?_⟩
  rw [LinearMap.smul_apply, e, ← Submodule.Quotient.mk_smul]
  exact congrArg _ (Subtype.ext he.symm)

variable (G f)
theorem rep_op (z : Z) : G.Rep f (G.op z) (G.rho f z) := fun x => ⟨G.op_mulVec_mem_fixedCycles f z x.2, by rfl⟩

theorem rep_P : G.Rep f G.P 1 := fun x =>
  have e := ((G.mem_fixedCycles_iff f).1 x.2).2
  ⟨e.symm ▸ x.2, congrArg Submodule.Quotient.mk (Subtype.ext e.symm : x = _)⟩

variable (θ : Z →+* B)
def J : Submodule B (Matrix (Fin n) (Fin n) B) := Submodule.span B (Set.range fun z => G.op z - θ z • G.P)

theorem rep_gen (z : Z) : G.Rep f (G.op z - θ z • G.P) (G.rho f z - f (θ z) • 1) := by
  have := (G.rep_op f z).add ((G.rep_P f).smul (-θ z))
  simp only [neg_smul, map_neg, ← sub_eq_add_neg] at this
  have e : G.rho f z - f (θ z) • (1 : Module.End L (G.OneDegreeCohomology f)) = G.rho f z + (-f (θ z)) • (1 : Module.End L (G.OneDegreeCohomology f)) := by
    refine LinearMap.ext fun q => ?_
    simp [sub_eq_add_neg]
  exact e ▸ this

theorem rep_J {u : Matrix (Fin n) (Fin n) B} (hu : u ∈ G.J θ) :
    ∃ a ∈ EigenDifferenceSpan (G.rho f) (f.comp θ), G.Rep f u a := by
  induction hu using Submodule.span_induction with
  | mem x hx => obtain ⟨z, rfl⟩ := hx; exact ⟨_, Submodule.subset_span ⟨z, rfl⟩, G.rep_gen f θ z⟩
  | zero => exact ⟨0, zero_mem _, fun x => ⟨by simp, by simp only [LinearMap.zero_apply]; symm; simp [Submodule.Quotient.mk_eq_zero]⟩⟩
  | add x y _ _ hx hy =>
    obtain ⟨a, ha, h⟩ := hx; obtain ⟨b, hb, h'⟩ := hy
    exact ⟨a + b, add_mem ha hb, h.add h'⟩
  | smul r x _ hx =>
    obtain ⟨a, ha, h⟩ := hx
    exact ⟨_, Submodule.smul_mem _ (f r) ha, h.smul r⟩

def Fac : Prop := ∃ x : Fin n → L, G.P.map f *ᵥ x = x ∧ G.d.map f *ᵥ x = 0 ∧
  (∀ z : Z, ∃ k : ℕ, ((G.op z).map f - f (θ z) • (1 : Matrix (Fin n) (Fin n) L)) ^ k *ᵥ x ∈ G.OneDegreeBoundaries f) ∧ x ∉ G.OneDegreeBoundaries f

theorem pow_mk (z : Z) (k : ℕ) (x : G.FixedCycles f) :
    ∃ h : ((G.op z).map f - f (θ z) • (1 : Matrix (Fin n) (Fin n) L)) ^ k *ᵥ x.1 ∈ G.FixedCycles f,
      ((G.rho f z - f (θ z) • (1 : Module.End L (G.OneDegreeCohomology f))) ^ k) (Submodule.Quotient.mk x) =
        Submodule.Quotient.mk ⟨_, h⟩ := by
  induction k with
  | zero => simp
  | succ k ih =>
    obtain ⟨h, e⟩ := ih
    have he : ((G.op z).map f - f (θ z) • (1 : Matrix (Fin n) (Fin n) L)) ^ (k + 1) *ᵥ x.1 =
        (G.op z).map f *ᵥ (((G.op z).map f - f (θ z) • (1 : Matrix (Fin n) (Fin n) L)) ^ k *ᵥ x.1) -
          f (θ z) • (((G.op z).map f - f (θ z) • (1 : Matrix (Fin n) (Fin n) L)) ^ k *ᵥ x.1) := by
      rw [pow_succ', ← mulVec_mulVec, sub_mulVec, smul_mulVec, one_mulVec]
    refine ⟨he.symm ▸ sub_mem (G.op_mulVec_mem_fixedCycles f z h) (Submodule.smul_mem _ _ h), ?_⟩
    rw [pow_succ', Module.End.mul_apply, e, LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply]
    exact congrArg Submodule.Quotient.mk (Subtype.ext he.symm)

theorem fac_iff : G.Fac f θ ↔
    ∃ q : G.OneDegreeCohomology f, (∀ z, ∃ k : ℕ, ((G.rho f z - f (θ z) • (1 : Module.End L (G.OneDegreeCohomology f))) ^ k) q = 0) ∧ q ≠ 0 := by
  constructor
  · rintro ⟨x, hP, hd, hk, hx⟩
    refine ⟨Submodule.Quotient.mk ⟨x, (G.mem_fixedCycles_iff f).2 ⟨hd, hP⟩⟩, fun z => ?_, ?_⟩
    · obtain ⟨k, hk⟩ := hk z
      obtain ⟨h, e⟩ := G.pow_mk f θ z k ⟨x, (G.mem_fixedCycles_iff f).2 ⟨hd, hP⟩⟩
      exact ⟨k, e.trans ((Submodule.Quotient.mk_eq_zero _).2 hk)⟩
    · exact fun h => hx ((Submodule.Quotient.mk_eq_zero ((G.OneDegreeBoundaries f).comap (G.FixedCycles f).subtype)).1 h)
  · rintro ⟨q, hk, hq⟩
    induction q using Submodule.Quotient.induction_on with | _ x =>
    refine ⟨x.1, ((G.mem_fixedCycles_iff f).1 x.2).2, ((G.mem_fixedCycles_iff f).1 x.2).1, fun z => ?_,
      fun h => hq ((Submodule.Quotient.mk_eq_zero ((G.OneDegreeBoundaries f).comap (G.FixedCycles f).subtype)).2 h)⟩
    obtain ⟨k, hk⟩ := hk z
    obtain ⟨h, e⟩ := G.pow_mk f θ z k x
    exact ⟨k, (Submodule.Quotient.mk_eq_zero ((G.OneDegreeBoundaries f).comap (G.FixedCycles f).subtype)).1 (e.symm.trans hk)⟩

omit f in
theorem isOpen_not_fac :
    IsOpen {p : PrimeSpectrum B | ¬ G.Fac (algebraMap B p.asIdeal.ResidueField) θ} := by
  refine isOpen_iff_forall_mem_open.2 fun p hp => ?_
  set g := algebraMap B p.asIdeal.ResidueField with hg
  have h1 : (1 : Module.End _ (G.OneDegreeCohomology g)) ∈ EigenDifferenceSpan (G.rho g) (g.comp θ) := crit _ _ fun q hq => by
    by_contra h0
    exact hp ((G.fac_iff g θ).2 ⟨q, hq, h0⟩)
  have hl : ∀ a ∈ EigenDifferenceSpan (G.rho g) (g.comp θ),
      ∃ s : B, s ∉ p.asIdeal ∧ ∃ u ∈ G.J θ, G.Rep g u (g s • a) := by
    intro a ha
    induction ha using Submodule.span_induction with
    | mem a ha =>
      obtain ⟨z, rfl⟩ := ha
      exact ⟨1, p.2.one_notMem, _, Submodule.subset_span ⟨z, rfl⟩, by rw [map_one, one_smul]; exact G.rep_gen g θ z⟩
    | zero =>
      refine ⟨1, p.2.one_notMem, (0 : Matrix (Fin n) (Fin n) B), zero_mem _, ?_⟩
      have := (G.rep_P g).smul 0
      simpa using this
    | add a b _ _ ha hb =>
      obtain ⟨s, hs, u, hu, h⟩ := ha; obtain ⟨t, ht, v, hv, h'⟩ := hb
      refine ⟨s * t, p.2.mul_notMem hs ht, t • u + s • v, add_mem (Submodule.smul_mem _ _ hu) (Submodule.smul_mem _ _ hv), ?_⟩
      have := (h.smul t).add (h'.smul s)
      rwa [smul_smul, smul_smul, ← map_mul, ← map_mul, mul_comm t s, ← smul_add] at this
    | smul r a _ ha =>
      obtain ⟨s, hs, u, hu, h⟩ := ha
      obtain ⟨t, ht, N, hN⟩ := clear p.asIdeal (Matrix.of fun (_ : Fin 1) (_ : Fin 1) => r)
      have hb : g (N 0 0) = g t * r := by simpa using congrFun (congrFun hN 0) 0
      refine ⟨s * t, p.2.mul_notMem hs ht, N 0 0 • u, Submodule.smul_mem _ _ hu, ?_⟩
      have := h.smul (N 0 0)
      rwa [hb, smul_smul, mul_right_comm, mul_comm (g t), ← map_mul, ← smul_smul] at this
  obtain ⟨s, hs, u, huJ, hu⟩ := hl 1 h1
  let D : Matrix (Fin n) (Fin n) p.asIdeal.ResidueField := (u * G.P - s • G.P).map g
  have hD : ∀ x, G.d.map g *ᵥ x = 0 → D *ᵥ x ∈ LinearMap.range (G.e.map g).mulVecLin := by
    intro x hx
    have hy : G.P.map g *ᵥ x ∈ G.FixedCycles g := by
      rw [G.mem_fixedCycles_iff g, ← map_mul_mulVec, ← map_mul_mulVec, G.dP, G.PP]; exact ⟨hx, rfl⟩
    obtain ⟨h, e⟩ := hu ⟨_, hy⟩
    rw [LinearMap.smul_apply, Module.End.one_apply, ← Submodule.Quotient.mk_smul, eq_comm, Submodule.Quotient.eq] at e
    show D *ᵥ x ∈ G.OneDegreeBoundaries g
    have e2 : u.map g *ᵥ (G.P.map g *ᵥ x) - g s • (G.P.map g *ᵥ x) ∈ G.OneDegreeBoundaries g := e
    convert e2 using 1
    rw [← map_mul_mulVec, ← smul_mulVec, ← sub_mulVec]
    congr 1
    ext i j
    simp [D, map_mul, ← Matrix.map_mul]
  obtain ⟨a, b, hab⟩ := split D (G.d.map g) (G.e.map g) hD
  obtain ⟨t1, ht1, a', ha'⟩ := clear p.asIdeal a
  obtain ⟨t2, ht2, b', hb'⟩ := clear p.asIdeal b
  let t := t1 * t2
  let u' := (t • (u * G.P) - G.e * (t2 • a') - t1 • b' * G.d) * G.P
  let M := G.P * u' + (1 - G.P)
  have hu' : u'.map g = g (t * s) • G.P.map g := by
    have e : (t • (u * G.P) - G.e * (t2 • a') - t1 • b' * G.d).map g = g (t * s) • G.P.map g := by
      have hsm : ∀ {a b : ℕ} (r : B) (X : Matrix (Fin a) (Fin b) B), (r • X).map g = g r • X.map g := by
        intro a b r X; ext i j; simp [map_mul]
      rw [Matrix.map_sub _ (map_sub g), Matrix.map_sub _ (map_sub g), Matrix.map_mul, Matrix.map_mul, hsm, hsm, hsm,
        ha', hb', smul_smul, smul_smul, ← map_mul, ← map_mul, mul_comm t2 t1, Matrix.mul_smul, Matrix.smul_mul,
        sub_sub, ← smul_add, ← hab, ← smul_sub]
      simp only [D, Matrix.map_sub _ (map_sub g), hsm, sub_sub_cancel, smul_smul, ← map_mul, t]
    rw [Matrix.map_mul, e, Matrix.smul_mul, ← Matrix.map_mul, G.PP]
  have hts : g (t * s) ≠ 0 := mt Ideal.algebraMap_residueField_eq_zero.1 (p.2.mul_notMem (p.2.mul_notMem ht1 ht2) hs)
  have hdet : M.det ∉ p.asIdeal := by
    intro hm
    have h0 : g M.det = 0 := Ideal.algebraMap_residueField_eq_zero.2 hm
    rw [RingHom.map_det, RingHom.mapMatrix_apply] at h0
    obtain ⟨v, hv, hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
    simp only [M, Matrix.map_add _ (map_add g), Matrix.map_sub _ (map_sub g), Matrix.map_one _ (map_zero g) (map_one g),
      Matrix.map_mul, hu', add_mulVec, sub_mulVec, one_mulVec, Matrix.mul_smul, smul_mulVec, ← mulVec_mulVec] at hv0
    have hPP : G.P.map g *ᵥ G.P.map g *ᵥ v = G.P.map g *ᵥ v := by rw [← map_mul_mulVec, G.PP]
    rw [hPP] at hv0
    have h2 := congrArg (fun w => G.P.map g *ᵥ w) hv0
    simp only [mulVec_add, mulVec_sub, mulVec_smul, hPP, mulVec_zero, sub_self, add_zero] at h2
    rw [(smul_eq_zero.1 h2).resolve_left hts, smul_zero, zero_add, sub_zero] at hv0
    exact hv hv0
  refine ⟨(PrimeSpectrum.basicOpen M.det : Set (PrimeSpectrum B)), fun q hq hf => ?_,
    (PrimeSpectrum.basicOpen M.det).isOpen, hdet⟩
  set f := algebraMap B q.asIdeal.ResidueField with hfdef
  have hinj : ∀ v, M.map f *ᵥ v = 0 → v = 0 := by
    intro v hv
    by_contra hv0
    have h0 := Matrix.exists_mulVec_eq_zero_iff.1 ⟨v, hv0, hv⟩
    rw [← RingHom.mapMatrix_apply, ← RingHom.map_det] at h0
    exact hq (Ideal.algebraMap_residueField_eq_zero.1 h0)
  obtain ⟨A, hA, hrep⟩ := G.rep_J f θ (Submodule.smul_mem _ t huJ)
  have hM : ∀ x ∈ G.FixedCycles f, M.map f *ᵥ x - (t • u).map f *ᵥ x ∈ G.OneDegreeBoundaries f := by
    intro x hx
    obtain ⟨hd, hP⟩ := (G.mem_fixedCycles_iff f).1 hx
    obtain ⟨hy, -⟩ := hrep ⟨x, hx⟩
    refine ⟨-((t2 • a').map f *ᵥ x), ?_⟩
    simp only [M, u', Matrix.map_add _ (map_add f), Matrix.map_sub _ (map_sub f), Matrix.map_one _ (map_zero f) (map_one f),
      add_mulVec, sub_mulVec, one_mulVec, map_mul_mulVec, hP, hd, mulVec_zero, sub_zero, sub_self, add_zero, mulVec_sub,
      mulVecLin_apply, mulVec_neg]
    have h1 : (t • (u * G.P)).map f *ᵥ x = (t • u).map f *ᵥ x := by rw [← Matrix.smul_mul, map_mul_mulVec, hP]
    have h2 : G.P.map f *ᵥ G.e.map f *ᵥ ((t2 • a').map f *ᵥ x) = G.e.map f *ᵥ ((t2 • a').map f *ᵥ x) := by
      rw [← map_mul_mulVec f G.P, G.MulEqSelf]
    rw [h1, h2, ((G.mem_fixedCycles_iff f).1 hy).2]
    abel
  obtain ⟨q0, hk, hq0⟩ := (G.fac_iff f θ).1 hf
  refine hq0 (crit_conv _ _ hA (fun y hy => ?_) hk)
  induction y using Submodule.Quotient.induction_on with | _ x =>
  obtain ⟨h, e⟩ := hrep x
  have hxB : (t • u).map f *ᵥ x.1 ∈ G.OneDegreeBoundaries f :=
    (Submodule.Quotient.mk_eq_zero ((G.OneDegreeBoundaries f).comap (G.FixedCycles f).subtype)).1 (e.symm.trans hy)
  have hMx : M.map f *ᵥ x.1 ∈ G.OneDegreeBoundaries f := by simpa using add_mem (hM x.1 x.2) hxB
  have hMB : ∀ w ∈ G.OneDegreeBoundaries f, (M.map f).mulVecLin w ∈ G.OneDegreeBoundaries f := by
    intro w hw
    obtain ⟨h, e⟩ := hrep ⟨w, G.Bs_le_Zs₂ f hw⟩
    rw [(Submodule.Quotient.mk_eq_zero _).2 (show (⟨w, G.Bs_le_Zs₂ f hw⟩ : G.FixedCycles f) ∈ (G.OneDegreeBoundaries f).comap (G.FixedCycles f).subtype from hw),
      map_zero, eq_comm, Submodule.Quotient.mk_eq_zero] at e
    simpa using add_mem (hM w (G.Bs_le_Zs₂ f hw)) (show (t • u).map f *ᵥ w ∈ G.OneDegreeBoundaries f from e)
  have hi : Function.Injective ((M.map f).mulVecLin.restrict hMB) := by
    refine (injective_iff_map_eq_zero _).2 fun w hw => Subtype.ext (hinj _ ?_)
    exact congrArg Subtype.val hw
  obtain ⟨w, hw⟩ := LinearMap.injective_iff_surjective.1 hi ⟨_, hMx⟩
  have hxw : x.1 = w.1 := sub_eq_zero.1 (hinj _ (by
    rw [mulVec_sub, show M.map f *ᵥ w.1 = M.map f *ᵥ x.1 from congrArg Subtype.val hw, sub_self]))
  exact (Submodule.Quotient.mk_eq_zero _).2 (show x.1 ∈ G.OneDegreeBoundaries f from hxw ▸ w.2)

end Deg
end ArtinGaloisProofs.f6_61
