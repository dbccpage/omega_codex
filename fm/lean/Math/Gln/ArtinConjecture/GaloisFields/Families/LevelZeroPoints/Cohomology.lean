import Gln.ArtinConjecture.GaloisFields.Families.LevelZeroPoints.CommutingOperators
import Gln.ArtinConjecture.GaloisFields.Families.LevelZeroPoints.MatrixFamilies
import Gln.ArtinConjecture.GaloisFields.Families.LevelZeroPoints.LevelMaps
import Gln.ArtinConjecture.GaloisFields.Families.EigenSystemBounds.FiniteSystems
set_option autoImplicit false
open Matrix Filter Topology
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.f7_72
open ArtinGalois.Fam
open DworkFamily.St (Ql AbsGaloisRat)
variable {B : Base} {D : Datum B} {c : Coef B} {H : Type} (C : Cx D c H) (f0 : LevelWeightDiamondAlgebra D c 0 →+* Ql B.p) (i : ℕ)

abbrev LevelZeroCycles := Z0 f0 C.rk C.d i

abbrev LevelZeroBoundaries : Submodule (Ql B.p) ↥(LevelZeroCycles C f0 i) := (B0 f0 C.rk C.d i).comap (LevelZeroCycles C f0 i).subtype

abbrev LevelZeroCohomology : Type := ↥(LevelZeroCycles C f0 i) ⧸ LevelZeroBoundaries C f0 i

theorem b0_le : B0 f0 C.rk C.d i ≤ Z0 f0 C.rk C.d i := by
  cases i with
  | zero => exact bot_le
  | succ i =>
    rintro _ ⟨z, rfl⟩
    rw [Z0, LinearMap.mem_ker, mulVecLin_apply, mulVecLin_apply, mulVec_mulVec, ← Matrix.map_mul, C.dd,
      Matrix.map_zero _ (map_zero f0), zero_mulVec]

theorem chain_z {u : ∀ i, Matrix (Fin (C.rk 0 i)) (Fin (C.rk 0 i)) (LevelWeightDiamondAlgebra D c 0)} (hu : IsChain (C.d 0) u) :
    ∀ x ∈ Z0 f0 C.rk C.d i, (u i).map f0 *ᵥ x ∈ Z0 f0 C.rk C.d i := by
  intro x hx
  rw [Z0, LinearMap.mem_ker, mulVecLin_apply] at hx ⊢
  rw [mulVec_mulVec, ← Matrix.map_mul, hu i, Matrix.map_mul, ← mulVec_mulVec, hx, mulVec_zero]

theorem chain_b {u : ∀ i, Matrix (Fin (C.rk 0 i)) (Fin (C.rk 0 i)) (LevelWeightDiamondAlgebra D c 0)} (hu : IsChain (C.d 0) u) :
    ∀ x ∈ B0 f0 C.rk C.d i, (u i).map f0 *ᵥ x ∈ B0 f0 C.rk C.d i := by
  intro x hx
  cases i with
  | zero => simp only [B0, Submodule.mem_bot] at hx ⊢; rw [hx, mulVec_zero]
  | succ i =>
    obtain ⟨z, rfl⟩ := hx
    exact ⟨(u i).map f0 *ᵥ z, by simp only [mulVecLin_apply, mulVec_mulVec, ← Matrix.map_mul, hu i]⟩

def cls (x : Fin (C.rk 0 i) → Ql B.p) (hx : x ∈ Z0 f0 C.rk C.d i) : LevelZeroCohomology C f0 i := Submodule.Quotient.mk ⟨x, hx⟩

theorem cls_eq {x x' : Fin (C.rk 0 i) → Ql B.p} (hx hx') :
    cls C f0 i x hx = cls C f0 i x' hx' ↔ x - x' ∈ B0 f0 C.rk C.d i := Submodule.Quotient.eq _

theorem cls_surj (v : LevelZeroCohomology C f0 i) : ∃ x hx, cls C f0 i x hx = v := by
  obtain ⟨⟨x, hx⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ v
  exact ⟨x, hx, rfl⟩

def opQ (u : ∀ i, Matrix (Fin (C.rk 0 i)) (Fin (C.rk 0 i)) (LevelWeightDiamondAlgebra D c 0)) (hu : IsChain (C.d 0) u) :
    Module.End (Ql B.p) (LevelZeroCohomology C f0 i) :=
  (LevelZeroBoundaries C f0 i).mapQ (LevelZeroBoundaries C f0 i) (((u i).map f0).mulVecLin.restrict (chain_z C f0 i hu)) fun x hx => chain_b C f0 i hu _ hx

theorem opQ_cls {u} (hu : IsChain (C.d 0) u) (x hx) :
    opQ C f0 i u hu (cls C f0 i x hx) = cls C f0 i ((u i).map f0 *ᵥ x) (chain_z C f0 i hu x hx) := rfl

theorem opQ_eq_of_sub_mem_coboundaries {u} (hu : IsChain (C.d 0) u) (A : Matrix (Fin (C.rk 0 i)) (Fin (C.rk 0 i)) (Ql B.p))
    {E : Module.End (Ql B.p) (LevelZeroCohomology C f0 i)}
    (hE : ∀ x hx, ∃ h', E (cls C f0 i x hx) = cls C f0 i (A *ᵥ x) h')
    (h : ∀ x ∈ Z0 f0 C.rk C.d i, (u i).map f0 *ᵥ x - A *ᵥ x ∈ B0 f0 C.rk C.d i) : opQ C f0 i u hu = E := by
  refine LinearMap.ext fun v => ?_
  obtain ⟨x, hx, rfl⟩ := cls_surj C f0 i v
  obtain ⟨h', e⟩ := hE x hx
  rw [opQ_cls, e, cls_eq]
  exact h x hx

theorem sub_mem_B0_of_chainHomotopic {u v : ∀ i, Matrix (Fin (C.rk 0 i)) (Fin (C.rk 0 i)) (LevelWeightDiamondAlgebra D c 0)} (h : ChainHomotopic (C.d 0) u v) :
    ∀ x ∈ Z0 f0 C.rk C.d i, (u i).map f0 *ᵥ x - (v i).map f0 *ᵥ x ∈ B0 f0 C.rk C.d i := by
  intro x hx
  have := ArtinGaloisProofs.ComplexRankBound.sub_mem_boundaries_of_chainHomotopic C 0 f0 i h x hx
  cases i <;> exact this

def opF (t : AbstractLevelHeckeAlgebra D c 0) : Module.End (Ql B.p) (LevelZeroCohomology C f0 i) := opQ C f0 i (C.opT 0 t) (C.opT_isChain 0 t)

theorem opF_one : opF C f0 i 1 = 1 :=
  opQ_eq_of_sub_mem_coboundaries C f0 i _ 1 (fun x hx => ⟨by simpa using hx, by simp⟩) (fun x hx => by
    simpa [Matrix.map_one] using sub_mem_B0_of_chainHomotopic C f0 i (C.opT1 0) x hx)

theorem opF_mul (s t : AbstractLevelHeckeAlgebra D c 0) : opF C f0 i (s * t) = opF C f0 i s * opF C f0 i t :=
  opQ_eq_of_sub_mem_coboundaries C f0 i _ ((C.opT 0 s i).map f0 * (C.opT 0 t i).map f0) (fun x hx =>
    ⟨by rw [← mulVec_mulVec]; exact chain_z C f0 i (C.opT_isChain 0 s) _ (chain_z C f0 i (C.opT_isChain 0 t) x hx),
      by simp only [Module.End.mul_apply, opF, opQ_cls, mulVec_mulVec]⟩) (fun x hx => by
    simpa [Matrix.map_mul] using sub_mem_B0_of_chainHomotopic C f0 i (C.opT_mul 0 s t) x hx)

theorem opF_add (s t : AbstractLevelHeckeAlgebra D c 0) : opF C f0 i (s + t) = opF C f0 i s + opF C f0 i t :=
  opQ_eq_of_sub_mem_coboundaries C f0 i _ ((C.opT 0 s i).map f0 + (C.opT 0 t i).map f0) (fun x hx =>
    ⟨by rw [add_mulVec]; exact add_mem (chain_z C f0 i (C.opT_isChain 0 s) x hx) (chain_z C f0 i (C.opT_isChain 0 t) x hx),
      by simp only [add_mulVec]; rfl⟩) (fun x hx => by
    simpa [Matrix.map_add f0 (map_add f0)] using sub_mem_B0_of_chainHomotopic C f0 i (C.opT_add 0 s t) x hx)

def Phi : AbstractLevelHeckeAlgebra D c 0 →+* Module.End (Ql B.p) (LevelZeroCohomology C f0 i) :=
  RingHom.mk' ⟨⟨opF C f0 i, opF_one C f0 i⟩, opF_mul C f0 i⟩ (opF_add C f0 i)

theorem Phi_cls (t : AbstractLevelHeckeAlgebra D c 0) (x hx) :
    Phi C f0 i t (cls C f0 i x hx) = cls C f0 i ((C.opT 0 t i).map f0 *ᵥ x) (chain_z C f0 i (C.opT_isChain 0 t) x hx) := rfl

theorem Phi_alg (s : LevelWeightDiamondAlgebra D c 0) : Phi C f0 i (algebraMap (LevelWeightDiamondAlgebra D c 0) (AbstractLevelHeckeAlgebra D c 0) s) = f0 s • 1 :=
  opQ_eq_of_sub_mem_coboundaries C f0 i (C.opT_isChain 0 _) (f0 s • 1) (fun x hx => ⟨by simpa [smul_mulVec] using Submodule.smul_mem _ (f0 s) hx,
    by simp [cls, smul_mulVec, ← Submodule.Quotient.mk_smul]⟩) fun x hx => by
    have e : (s • (1 : Matrix (Fin (C.rk 0 i)) (Fin (C.rk 0 i)) (LevelWeightDiamondAlgebra D c 0))).map f0 = f0 s • 1 := by
      ext a b; by_cases h : a = b <;> simp [Matrix.one_apply, h]
    simpa [e] using sub_mem_B0_of_chainHomotopic C f0 i (C.opT_algebraMap 0 s) x hx

theorem Phi_comm (s t : AbstractLevelHeckeAlgebra D c 0) : Commute (Phi C f0 i s) (Phi C f0 i t) := (Commute.all s t).map _

theorem commute_phi_opQ_opH (h : H) (t : AbstractLevelHeckeAlgebra D c 0) : Commute (Phi C f0 i t) (opQ C f0 i (C.opH 0 h) (C.opHc 0 h)) := by
  refine LinearMap.ext fun v => ?_
  obtain ⟨x, hx, rfl⟩ := cls_surj C f0 i v
  simp only [Module.End.mul_apply, Phi_cls, opQ_cls, cls_eq]
  have := sub_mem_B0_of_chainHomotopic C f0 i (C.operatorsCommuteHomotopic 0 h t) x hx
  rw [Matrix.map_mul, Matrix.map_mul, ← mulVec_mulVec, ← mulVec_mulVec] at this
  simpa using neg_mem this

section emb
variable {C f0 i} {y : bT D c →+* Ql B.p}
  {ι : (Fin (rankAtPoint y fun n => C.rk n i) → Ql B.p) →ₗ[Ql B.p] (Fin (C.rk 0 i) → Ql B.p)}

def iot (hem : IsLevelZeroEmbedding y f0 C.rk C.d C.opT i ι) : ↥(C.CyclesAtPoint y i) →ₗ[Ql B.p] LevelZeroCohomology C f0 i :=
  (LevelZeroBoundaries C f0 i).mkQ.comp ((ι.comp (C.CyclesAtPoint y i).subtype).codRestrict (LevelZeroCycles C f0 i) fun x => hem.1 x.1 x.2)

variable (hem : IsLevelZeroEmbedding y f0 C.rk C.d C.opT i ι)

theorem iot_mk_eq_cls (x hx) : iot hem ⟨x, hx⟩ = cls C f0 i (ι x) (hem.1 x hx) := rfl

theorem iot_eq_zero_iff {x : ↥(C.CyclesAtPoint y i)} : iot hem x = 0 ↔ x.1 ∈ C.Bc y i := by
  refine (Submodule.Quotient.mk_eq_zero _).trans ⟨hem.2.2.1 x.1 x.2, hem.2.1 x.1⟩

theorem iot_mulVec_eq_opQ {u : ∀ i, Matrix (Fin (C.rk 0 i)) (Fin (C.rk 0 i)) (LevelWeightDiamondAlgebra D c 0)} (hu : IsChain (C.d 0) u)
    {M : Matrix (Fin (rankAtPoint y fun n => C.rk n i)) (Fin (rankAtPoint y fun n => C.rk n i)) (Ql B.p)}
    (h : ∀ x ∈ C.CyclesAtPoint y i, ι (M *ᵥ x) - (u i).map f0 *ᵥ ι x ∈ B0 f0 C.rk C.d i) (x : ↥(C.CyclesAtPoint y i)) (hMx : M *ᵥ x.1 ∈ C.CyclesAtPoint y i) :
    iot hem ⟨_, hMx⟩ = opQ C f0 i u hu (iot hem x) := by
  obtain ⟨x, hx⟩ := x
  rw [iot_mk_eq_cls, iot_mk_eq_cls, opQ_cls, cls_eq]
  exact h x hx

def lift' (P : Submodule (Ql B.p) (LevelZeroCohomology C f0 i)) : Submodule (Ql B.p) (Fin (C.rk 0 i) → Ql B.p) :=
  (P.comap (LevelZeroBoundaries C f0 i).mkQ).map (LevelZeroCycles C f0 i).subtype

theorem mem_lift {P : Submodule (Ql B.p) (LevelZeroCohomology C f0 i)} {x} :
    x ∈ lift' P ↔ ∃ hx, cls C f0 i x hx ∈ P := by
  constructor
  · rintro ⟨⟨x, hx⟩, h, rfl⟩; exact ⟨hx, h⟩
  · rintro ⟨hx, h⟩; exact ⟨⟨x, hx⟩, h, rfl⟩

theorem b0_lift (P : Submodule (Ql B.p) (LevelZeroCohomology C f0 i)) {x} (hx : x ∈ B0 f0 C.rk C.d i) : x ∈ lift' P :=
  mem_lift.2 ⟨b0_le C f0 i hx, by rw [cls, (Submodule.Quotient.mk_eq_zero _).2 (show (⟨x, _⟩ : ↥(LevelZeroCycles C f0 i)) ∈ LevelZeroBoundaries C f0 i from hx)]; exact zero_mem _⟩

include hem

theorem emb_mem (P : Submodule (Ql B.p) (LevelZeroCohomology C f0 i)) (x : ↥(C.CyclesAtPoint y i)) (t : bT D c)
    (hMx : (matrixFamilyAtPoint y fun n => C.opT n (t.at n) i) *ᵥ x.1 ∈ C.CyclesAtPoint y i) (z : LevelZeroCohomology C f0 i)
    (h : ∀ᶠ n in NatHyperfilter₂, Phi C f0 i (psi n (t.at n)) (iot hem x) - z ∈ P) : iot hem ⟨_, hMx⟩ - z ∈ P := by
  obtain ⟨x, hx⟩ := x
  obtain ⟨z, hz, rfl⟩ := cls_surj C f0 i z
  obtain ⟨b, hb, hlim⟩ := hem.2.2.2 t (fun n => psi n (t.at n)) (fun n => psi_heckeMapsToLevelZero n _) x hx
  have := lim_mem (P := lift' P) ?_ (hlim.sub_const z)
  · obtain ⟨h1, h2⟩ := mem_lift.1 this
    exact h2
  · filter_upwards [h] with n hn
    rw [add_sub_right_comm]
    refine add_mem ?_ (b0_lift P (hb n))
    exact mem_lift.2 ⟨sub_mem (chain_z C f0 i (C.opT_isChain 0 _) _ (hem.1 x hx)) hz, hn⟩

theorem emb_scal (P : Submodule (Ql B.p) (LevelZeroCohomology C f0 i)) (x : ↥(C.CyclesAtPoint y i)) (hxP : iot hem x ∉ P) (t : bT D c)
    (hMx : (matrixFamilyAtPoint y fun n => C.opT n (t.at n) i) *ᵥ x.1 ∈ C.CyclesAtPoint y i) (a : ℕ → Ql B.p)
    (h : ∀ n, Phi C f0 i (psi n (t.at n)) (iot hem x) - a n • iot hem x ∈ P) :
    ∃ e, Tendsto a NatHyperfilter₂ (𝓝 e) ∧ iot hem ⟨_, hMx⟩ - e • iot hem x ∈ P := by
  obtain ⟨x, hx⟩ := x
  obtain ⟨b, hb, hlim⟩ := hem.2.2.2 t (fun n => psi n (t.at n)) (fun n => psi_heckeMapsToLevelZero n _) x hx
  have hιx : ι x ∉ lift' P := fun hm => hxP (mem_lift.1 hm).2
  have hu : ∀ n, ((C.opT 0 (psi n (t.at n)) i).map f0 *ᵥ ι x + b n) - a n • ι x ∈ lift' P := fun n => by
    rw [add_sub_right_comm]
    refine add_mem ?_ (b0_lift P (hb n))
    exact mem_lift.2 ⟨sub_mem (chain_z C f0 i (C.opT_isChain 0 _) _ (hem.1 x hx)) (Submodule.smul_mem _ _ (hem.1 x hx)), h n⟩
  obtain ⟨e, he, hmem⟩ := lim_scal hιx hu hlim
  obtain ⟨h1, h2⟩ := mem_lift.1 hmem
  exact ⟨e, he, h2⟩

end emb
end ArtinGaloisProofs.f7_72
