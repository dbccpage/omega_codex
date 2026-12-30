import Gln.ArtinConjecture.AllFields.EveryField.Operators.EulerCycles.HidaTheory.TorsionFreeComplex
noncomputable section
open scoped Classical
namespace ArtinAllFields.EF.Sh.PatchedCuspForms.LatticeGroupHomology
open Ch Function
open _root_.ArtinAllFields.EF.Op.EulerCycleRatio
variable {ι C E Z H : Type} [AddCommGroup C] [DifferentialGrading C] [AddCommGroup E] [DifferentialGrading E] [AddCommGroup Z] [AddCommGroup H]

section
variable {R : Type} [CommRing R] [Module R C] [Module R Z] [Module R H]

structure Ops (T : ι → Module.End R C) : Prop where
  dg : IsDifferentialGraded R C
  hom : ∀ j, IsHom 0 (T j)

structure IsHomologyWithOperators (T : ι → Module.End R C) (U : ι → Module.End R H) (k : ℤ) (i : Z →ₗ[R] C) (c : Z →ₗ[R] H) : Prop where
  deg : ∀ z, i z ∈ DifferentialGrading.X k
  cyc : ∀ z, d (i z) = 0
  all : ∀ x ∈ DifferentialGrading.X k, d x = 0 → ∃ z y, x = i z + d y
  onto : Surjective c
  ker : ∀ z, c z = 0 ↔ ∃ y, i z = d y
  op : ∀ j z, ∃ w, i w = T j (i z) ∧ c w = U j (c z)

def pw (t : ι → R) (j : ι) (n : ℕ) : FreeAlgebra R ι := (FreeAlgebra.ι R j - t j • 1) ^ n

theorem lift_eq_sub_smul_pow (U : ι → Module.End R H) (t j n) : FreeAlgebra.lift R U (pw t j n) = (U j - t j • 1) ^ n := by simp [pw]

theorem mkQ_eq_zero (h : IsDifferentialGraded R C) {x} : (HidaTheory.dL h).range.mkQ x = 0 ↔ ∃ y, x = d y :=
  (Submodule.Quotient.mk_eq_zero _).trans (exists_congr fun _ => eq_comm)

variable {T : ι → Module.End R C} {U : ι → Module.End R H} {t : ι → R} {k : ℤ} {i : Z →ₗ[R] C} {c : Z →ₗ[R] H}

namespace Ops
variable (o : Ops T)
include o

theorem isHom (a) : IsHom 0 (FreeAlgebra.lift R T a) := by
  induction a using FreeAlgebra.induction with
  | grade0 r => rw [AlgHom.commutes]; exact IsHom.id.smul o.dg r
  | grade1 j => rw [FreeAlgebra.lift_ι_apply]; exact o.hom j
  | mul a b x y => rw [map_mul]; exact x.comp y
  | add a b x y => rw [map_add]; exact x.add y

theorem deg (a) {x : C} (m : x ∈ DifferentialGrading.X k) : FreeAlgebra.lift R T a x ∈ DifferentialGrading.X k := by simpa using (o.isHom a).deg m

theorem cyc (a) {x : C} (m : d x = 0) : d (FreeAlgebra.lift R T a x) = 0 := by rw [(o.isHom a).comm, m, map_zero]

variable (t k) in
def eig : Submodule R C where
  carrier := {z | z ∈ DifferentialGrading.X k ∧ d z = 0 ∧ ∀ j, ∃ n y, FreeAlgebra.lift R T (pw t j n) z = d y}
  zero_mem' := ⟨zero_mem _, map_zero _, fun _ => ⟨0, 0, by simp⟩⟩
  add_mem' {x x'} a b := ⟨add_mem a.1 b.1, by rw [map_add, a.2.1, b.2.1, add_zero], fun j => by
    have up {n x y} (m) (e : FreeAlgebra.lift R T (pw t j n) x = d y) : FreeAlgebra.lift R T (pw t j (m + n)) x = d (FreeAlgebra.lift R T (pw t j m) y) := by
      rw [(o.isHom _).comm, ← e, pw, pow_add, map_mul]; rfl
    obtain ⟨n, y, e⟩ := a.2.2 j
    obtain ⟨m, y', e'⟩ := b.2.2 j
    exact ⟨m + n, _, by rw [map_add, up m e, add_comm m, up n e', ← map_add]⟩⟩
  smul_mem' r x a := ⟨o.dg.smul_mem r a.1, by rw [o.dg.d_smul, a.2.1, smul_zero], fun j =>
    let ⟨n, y, e⟩ := a.2.2 j; ⟨n, r • y, by rw [map_smul, e, o.dg.d_smul]⟩⟩

variable (t k) in
def rk : ℕ := Module.finrank R ((o.eig t k).map (HidaTheory.dL o.dg).range.mkQ)

theorem rk_of {S : Submodule R Z} (mem : ∀ z ∈ S, i z ∈ o.eig t k) (all : ∀ x ∈ o.eig t k, ∃ z ∈ S, ∃ y, x = i z + d y) (ker : ∀ z ∈ S, c z = 0 ↔ ∃ y, i z = d y) :
    o.rk t k = Module.finrank R (S.map c) := by
  let f := (HidaTheory.dL o.dg).range.mkQ ∘ₗ i.domRestrict S
  have a : (o.eig t k).map (HidaTheory.dL o.dg).range.mkQ = f.range := by
    refine le_antisymm ?_ fun _ ⟨z, e⟩ => ⟨_, mem _ z.2, e⟩
    rintro _ ⟨x, m, rfl⟩
    obtain ⟨z, n, y, rfl⟩ := all x m
    exact ⟨⟨z, n⟩, by rw [map_add, (mkQ_eq_zero o.dg).2 ⟨y, rfl⟩, add_zero]; rfl⟩
  have b : f.ker = (c.domRestrict S).ker := Submodule.ext fun z => (mkQ_eq_zero o.dg).trans (ker z z.2).symm
  exact (LinearEquiv.ofEq _ _ a ≪≫ₗ f.quotKerEquivRange.symm ≪≫ₗ Submodule.quotEquivOfEq _ _ b ≪≫ₗ LinearMap.quotKerEquivRange _ ≪≫ₗ
    LinearEquiv.ofEq _ _ (LinearMap.range_domRestrict S c)).finrank_eq

end Ops

theorem IsHomologyWithOperators.lift (h : IsHomologyWithOperators T U k i c) (a z) : ∃ w, i w = FreeAlgebra.lift R T a (i z) ∧ c w = FreeAlgebra.lift R U a (c z) := by
  induction a using FreeAlgebra.induction generalizing z with
  | grade0 r => exact ⟨r • z, by simp⟩
  | grade1 j => simpa using h.op j z
  | mul a b x y => obtain ⟨w, p, q⟩ := y z; simpa [p, q] using x w
  | add a b x y => obtain ⟨w, p⟩ := x z; obtain ⟨w', q⟩ := y z; exact ⟨w + w', by simp [p, q]⟩

theorem IsHomologyWithOperators.rk_eq (h : IsHomologyWithOperators T U k i c) (o : Ops T) (t) : o.rk t k = Module.finrank R ↥(⨅ j, (U j).maxGenEigenspace (t j)) := by
  have key (z) : c z ∈ ⨅ j, (U j).maxGenEigenspace (t j) ↔ ∀ j, ∃ n y, FreeAlgebra.lift R T (pw t j n) (i z) = d y := by
    simp only [Submodule.mem_iInf, Module.End.mem_maxGenEigenspace]
    refine forall_congr' fun j => exists_congr fun n => ?_
    obtain ⟨w, p, q⟩ := h.lift (pw t j n) z
    rw [← p, ← h.ker, q, lift_eq_sub_smul_pow]
  rw [← Submodule.map_comap_eq_of_surjective h.onto (⨅ j, _)]
  refine o.rk_of (fun z m => ⟨h.deg z, h.cyc z, (key z).1 m⟩) (fun x m => ?_) fun z _ => h.ker z
  obtain ⟨z, y, rfl⟩ := h.all x m.1 m.2.1
  exact ⟨z, (key z).2 fun j => let ⟨n, w, e⟩ := m.2.2 j
    ⟨n, w - FreeAlgebra.lift R T (pw t j n) y, by rw [map_sub, ← e, map_add, (o.isHom _).comm, add_sub_cancel_right]⟩, y, rfl⟩

theorem commute_lift (h : ∀ a b, Commute (U a) (U b)) (a b) : Commute (FreeAlgebra.lift R U a) (FreeAlgebra.lift R U b) := by
  have this (x) (h : ∀ j, Commute (U j) x) (a) : Commute (FreeAlgebra.lift R U a) x := by
    induction a using FreeAlgebra.induction with
    | grade0 r => rw [AlgHom.commutes]; exact Algebra.commutes r x
    | grade1 j => simpa using h j
    | mul a b x y => rw [map_mul]; exact x.mul_left y
    | add a b x y => rw [map_add]; exact x.add_left y
  exact this _ (fun j => (this _ (h · j) b).symm) a

end

variable {L : Type} [Field L] [Module L C] [Module L E] {T : ι → Module.End L C} {T' : ι → Module.End L E} {t : ι → L} {k : ℤ}

theorem exists_inv {A : Type} [Ring A] [Algebra L A] (comm : ∀ a b : A, a * b = b * a) (φ : FreeAlgebra L ι →ₐ[L] A) (I : Ideal A) (h : ∀ j, ∃ n, φ (pw t j n) ∈ I)
    {a} (ne : FreeAlgebra.lift L t a ≠ 0) : ∃ b, ∃ x ∈ I, b * φ a + x = 1 := by
  let _ : CommRing A := { ‹Ring A› with mul_comm := comm }
  refine Ideal.mem_span_singleton_sup.1 ((Ideal.eq_top_iff_one _).1 (by_contra fun n => ne ?_))
  obtain ⟨M, mx, le⟩ := Ideal.exists_le_maximal _ n
  have e : (Ideal.Quotient.mkₐ L M).comp φ = (Algebra.ofId L _).comp (FreeAlgebra.lift L t) := by
    ext j
    obtain ⟨n, m⟩ := h j
    rw [pw, map_pow, map_sub, ← Algebra.algebraMap_eq_smul_one, φ.commutes] at m
    simpa using Ideal.Quotient.eq.2 (mx.isPrime.mem_of_pow_mem _ (le (Ideal.mem_sup_right m)))
  exact (map_eq_zero (algebraMap L (A ⧸ M))).1 ((DFunLike.congr_fun e a).symm.trans
    (Ideal.Quotient.eq_zero_iff_mem.2 (le (Ideal.mem_sup_left (Ideal.mem_span_singleton_self _)))))

theorem Ops.inv (o : Ops T) (cm : ∀ a b, Commute (T a) (T b)) {z} (m : z ∈ o.eig t k) {a} (ne : FreeAlgebra.lift L t a ≠ 0) :
    ∃ b y, z = FreeAlgebra.lift L T b (FreeAlgebra.lift L T a z) + d y := by
  obtain ⟨⟨_, b, rfl⟩, x, ⟨y, p⟩, e⟩ := exists_inv (A := (FreeAlgebra.lift L T).range)
    (by rintro ⟨_, a, rfl⟩ ⟨_, b, rfl⟩; exact Subtype.ext (commute_lift cm a b)) (FreeAlgebra.lift L T).rangeRestrict
    { carrier := {x | ∃ y, x.1 z = d y}
      zero_mem' := ⟨0, by simp⟩
      add_mem' := fun ⟨x, a⟩ ⟨y, b⟩ => ⟨x + y, by simp [a, b]⟩
      smul_mem' := by rintro ⟨_, a, rfl⟩ x ⟨y, e⟩; exact ⟨FreeAlgebra.lift L T a y, by rw [(o.isHom a).comm, ← e]; rfl⟩ } m.2.2 ne
  exact ⟨b, y, p ▸ (congrArg (·.1 z) e).symm⟩

theorem Ops.rk_quot (o : Ops T) (o' : Ops T') (cm : ∀ a b, Commute (T a) (T b)) {q : C →ₗ[L] E} (hq : IsHom 0 q) (su : Surjective q)
    (op : ∀ a x, q (FreeAlgebra.lift L T a x) = FreeAlgebra.lift L T' a (q x))
    (ab : ∀ n, ∃ a, FreeAlgebra.lift L t a ≠ 0 ∧ ∀ x ∈ DifferentialGrading.X n, d x = 0 → q x = 0 → ∃ y, q y = 0 ∧ FreeAlgebra.lift L T a x = d y) :
    (∀ a b, Commute (T' a) (T' b)) ∧ o'.rk t k = o.rk t k := by
  have sw (a b x) : FreeAlgebra.lift L T a (FreeAlgebra.lift L T b x) = FreeAlgebra.lift L T b (FreeAlgebra.lift L T a x) := LinearMap.congr_fun (commute_lift cm a b) x
  have cm' (a b) : Commute (T' a) (T' b) := LinearMap.ext <| su.forall.2 fun x => by
    have := congrArg q (sw (.ι L a) (.ι L b) x)
    simp only [op] at this; simpa using this
  have pt (n x) : q (o.dg.part n x) = o'.dg.part n (q x) := by simpa using hq.deg.map_part o.dg o'.dg n x
  have up {n} {z : E} (m : z ∈ DifferentialGrading.X n) : ∃ x ∈ DifferentialGrading.X n, q x = z := (su z).elim fun x e => ⟨_, o.dg.part_mem n x, by rw [pt, e, o'.dg.part_self m]⟩
  have dq {z : C} (m : z ∈ DifferentialGrading.X k) : q z ∈ DifferentialGrading.X k := by simpa using hq.deg m
  obtain ⟨a, a0, ha⟩ := ab k
  obtain ⟨b, b0, hb⟩ := ab (k - 1)
  have ker {z y} (m : z ∈ DifferentialGrading.X k) (c : d z = 0) (e : q z = d y) : ∃ y, FreeAlgebra.lift L T a z = d y := by
    obtain ⟨y, n, e⟩ := o'.dg.exists_homog (dq m) ⟨y, e.symm⟩
    obtain ⟨y, n', rfl⟩ := up n
    obtain ⟨w, -, p⟩ := ha (z - d y) (sub_mem m (by simpa using o.dg.d_mem n')) (by simp [c, o.dg.dd]) (by rw [map_sub, ← hq.comm, e, sub_self])
    exact ⟨w + FreeAlgebra.lift L T a y, by rw [map_add, ← p, map_sub, (o.isHom a).comm, sub_add_cancel]⟩
  refine ⟨cm', o'.rk_of (i := q) (fun z m => ⟨dq m.1, by rw [hq.comm, m.2.1, map_zero], fun j => let ⟨n, y, e⟩ := m.2.2 j; ⟨n, q y, by rw [← op, e, hq.comm]⟩⟩)
    (fun z m => ?_) fun z m => (mkQ_eq_zero o.dg).trans ⟨fun ⟨y, e⟩ => ⟨q y, by rw [e, hq.comm]⟩, fun ⟨y, e⟩ => ?_⟩⟩
  · obtain ⟨w, mw, cw, qw⟩ : ∃ w ∈ DifferentialGrading.X k, d w = 0 ∧ q w = FreeAlgebra.lift L T' b z := by
      obtain ⟨x, n, rfl⟩ := up m.1
      obtain ⟨y, y0, e⟩ := hb _ (o.dg.d_mem n) (o.dg.dd x) (by rw [← hq.comm, m.2.1])
      exact ⟨_, o.dg.part_mem k (FreeAlgebra.lift L T b x - y), by rw [o.dg.d_part, map_sub, (o.isHom b).comm, e, sub_self, map_zero],
        by rw [pt, map_sub, y0, sub_zero, op, o'.dg.part_self (o'.deg b m.1)]⟩
    obtain ⟨c, y, e⟩ := o'.inv cm' m (a := a * b) (by simp [a0, b0])
    refine ⟨_, ⟨o.deg c (o.deg a mw), o.cyc c (o.cyc a cw), fun j => ?_⟩, y, by rw [op, op, qw]; rwa [map_mul] at e⟩
    obtain ⟨n, y, e⟩ := m.2.2 j
    obtain ⟨y, e⟩ := ker (y := FreeAlgebra.lift L T' b y) (o.deg (pw t j n) mw) (o.cyc _ cw) (by
      rw [op, qw, (o'.isHom b).comm, ← e]; exact LinearMap.congr_fun (commute_lift cm' _ _) z)
    exact ⟨n, _, by rw [sw, sw (pw t j n), e, ← (o.isHom c).comm]⟩
  · obtain ⟨y, e⟩ := ker m.1 m.2.1 e
    obtain ⟨c, w, p⟩ := o.inv cm m a0
    rw [e, ← (o.isHom c).comm, ← map_add] at p
    exact ⟨_, p⟩

end ArtinAllFields.EF.Sh.PatchedCuspForms.LatticeGroupHomology
