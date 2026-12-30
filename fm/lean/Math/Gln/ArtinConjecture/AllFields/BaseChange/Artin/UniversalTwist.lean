import Gln.ArtinConjecture.AllFields.Monodromy.PointsAndMoments
noncomputable section
namespace ArtinAllFields.BaseChange₃.UniversalTwistPairs
open ArtinSoluble Iwasawa IsLocalRing
variable {p : ℕ} [Fact p.Prime] {O A R Γ Γ' Δ Δ' : Type} [CommRing O] [CommRing A] [CommRing R] [CommGroup Γ] [CommGroup Γ'] [CommGroup Δ] [CommGroup Δ']
  [TopologicalSpace Γ] [TopologicalSpace Γ'] [TopologicalSpace Δ] [TopologicalSpace Δ']

theorem fst_pull (y : Pt O (Γ × Δ) R) (α : Γ' →ₜ* Γ) (ν : Δ' →ₜ* Δ) : (y.pull (α.prodMap ν)).fst = y.fst.pull α := by
  simp only [Pt.fst, Pt.pull_pull]; congr 1; ext <;> simp

theorem snd_pull (y : Pt O (Γ × Δ) R) (α : Γ' →ₜ* Γ) (ν : Δ' →ₜ* Δ) : (y.pull (α.prodMap ν)).snd = y.snd.pull ν := by
  simp only [Pt.snd, Pt.pull_pull]; congr 1; ext <;> simp

theorem pull_sq (x : Pt O Γ R) {a : Γ' →ₜ* Γ} {b : Δ' →ₜ* Γ'} {c : Δ →ₜ* Γ} {d : Δ' →ₜ* Δ} (h : ∀ t, a (b t) = c (d t)) :
    (x.pull a).pull b = (x.pull c).pull d := by rw [Pt.pull_pull, Pt.pull_pull]; exact congrArg _ (ContinuousMonoidHom.ext h)

theorem pull_tri (x : Pt O Γ R) {a : Γ' →ₜ* Γ} {b : Δ →ₜ* Γ'} {c : Δ →ₜ* Γ} (h : ∀ t, a (b t) = c t) :
    (x.pull a).pull b = x.pull c := by rw [Pt.pull_pull]; exact congrArg _ (ContinuousMonoidHom.ext h)

theorem tors_pull {x : Pt O Γ R} (h : tors O _ ≤ RingHom.ker x) (α : Γ' →ₜ* Γ) : tors O _ ≤ RingHom.ker (x.pull α) :=
  (Pt.augIdeal_le_ker _).2 fun a m => (x.chr_pull α a).trans (x.augIdeal_le_ker.1 h _ (α.toMonoidHom.isOfFinOrder m))

theorem chr_sub_iff (x : Pt O Γ R) {J : Ideal R} {a b : Γ} : (x.chr a : R) - x.chr b ∈ J ↔ of O (a / b) - 1 ∈ J.comap x := by
  rw [Ideal.mem_comap, ← Ideal.mul_unit_mem_iff_mem J (x.chr b).isUnit (x := x _), map_sub, map_one, ← Pt.coe_chr, sub_mul, ← Units.val_mul,
    ← map_mul, div_mul_cancel, one_mul]

theorem chr_sub_mem (y : Pt O (Γ × Δ) R) {J : Ideal R} {a b : Γ} (h : of O (a / b) - 1 ∈ J.comap y.fst) (c : Δ) :
    (y.chr (a, c) : R) - y.chr (b, c) ∈ J := (chr_sub_iff y).2 (by simpa [Pt.pull_apply] using h)

variable [IsCoef p O] [IsFiniteZpModule p Γ] [IsFiniteZpModule p Γ'] [IsFiniteZpModule p Δ] [IsFiniteZpModule p Δ']

def vary (y : Pt O (Γ × Δ) R) : Pt O (Γ × Δ) (Iwasawa R Δ) := (y.germ Δ).pull ((ContinuousMonoidHom.id _).prod (.snd _ _))

theorem vary_fst (y : Pt O (Γ × Δ) R) : (vary y).fst = y.fst.map (algebraMap R _) := by
  rw [← Pt.map_pull, ← Pt.germ_fst]; exact pull_sq _ fun _ => rfl

theorem vary_pull (y : Pt O (Γ × Δ) R) (α : Γ' →ₜ* Γ) (ν : Δ' →ₜ* Δ) :
    (vary y).pull (α.prodMap ν) = (vary (y.pull (α.prodMap ν))).map (push R ν).toRingHom := by
  rw [vary, vary, ← Pt.map_pull, Pt.germ_push, Pt.germ_pull]; simp only [Pt.pull_pull]; rfl

theorem vary_pull_left (y : Pt O (Γ × Δ) R) (α : Γ' →ₜ* Γ) : (vary y).pull (α.prodMap (.id _)) = vary (y.pull (α.prodMap (.id _))) :=
  (vary_pull _ _ _).trans (RingHom.ext fun _ => push_id _)

theorem taylor_one [PComplete p A] (ρ : Pt O Γ A) : (ρ.pull (1 : Δ →ₜ* Γ)).zp.taylor = mapCoeff Δ (padicIntHom p A) := by
  have := PComplete.out (p := p) (A := A)
  have := isAdicComplete Δ (Ideal.span {(p : A)}) (Ideal.mem_span_singleton_self _)
  refine (ringHom_ext' (adicIdeal Δ (Ideal.span {(p : A)})) (by simp [mem_adicIdeal]) (by simp [mem_adicIdeal]) (fun a => ?_) (by simp [Pt.taylor_of])).symm
  rw [Pt.taylor_algebraMap, mapCoeff_algebraMap, ← padicIntHom_unique (RingHom.comp (ρ.pull (1 : Δ →ₜ* Γ)).zp (algebraMap _ _))]; rfl

variable [IsTopologicalGroup Γ] [IsTopologicalGroup Γ'] (ρ : Pt O Γ A) (φ : Δ →ₜ* Γ)

def shift : Pt O (Γ × Δ) (Iwasawa A Δ) := (ρ.germ Δ).pull (((ContinuousMonoidHom.id _).coprod φ⁻¹).prod (.snd _ _))

theorem shift_fst : (shift ρ φ).fst = ρ.map (algebraMap A _) := by
  rw [← Pt.germ_fst]; exact pull_tri _ fun _ => by simp

theorem shift_of (a) : shift ρ φ (of O a) = algebraMap A _ (ρ.chr (a.1 * (φ a.2)⁻¹) : A) * of A a.2 := by
  rw [shift, Pt.pull_apply, push_of, Pt.germ_of]; rfl

theorem shift_snd (a) : ((shift ρ φ).snd.chr a : Iwasawa A Δ) = algebraMap A _ ((ρ.chr (φ a))⁻¹ : Aˣ) * of A a := by
  rw [Pt.chr_pull, Pt.coe_chr, shift_of]; simp

theorem shift_left (α : Γ' →ₜ* Γ) (φ : Δ →ₜ* Γ') : (shift ρ (α.comp φ)).pull (α.prodMap (.id _)) = shift (ρ.pull α) φ := by
  rw [shift, shift, Pt.germ_pull]; exact pull_sq _ fun t => Prod.ext (map_mul_inv α t.1 (φ t.2)).symm rfl

theorem shift_right (ν : Δ' →ₜ* Δ) : (shift ρ φ).pull (.prodMap (.id _) ν) = (shift ρ (φ.comp ν)).map (push A ν).toRingHom := by
  rw [shift, shift, ← Pt.map_pull, Pt.germ_push]; exact pull_sq _ fun _ => rfl

theorem shift_graph (χ : Δ →ₜ* Γ) : ((shift ρ φ).pull (χ.prod (.id _))).zp = (ρ.pull (χ / φ)).zp.taylor := by
  have : (shift ρ φ).pull (χ.prod (.id _)) = (ρ.pull (χ / φ)).taylor := by
    rw [← Pt.germ_pull_prod, div_eq_mul_inv]; exact pull_tri _ fun _ => rfl
  rw [this]; exact RingHom.ext (Pt.taylor_mapCoeff _ _)

theorem vary_shift [PComplete p A] [h : PComplete p R] (g : Pt A Δ R) : vary ((shift ρ φ).map g) = (shift ρ φ).map g.taylor := by
  have := h.out
  have := isAdicComplete Δ (Ideal.span {(p : R)}) (Ideal.mem_span_singleton_self _)
  have k (y : Pt O (Γ × Δ) R) (μ) : aug R Δ (vary y μ) = y μ := by
    refine RingHom.congr_fun (f := (vary y).map (aug R Δ).toRingHom) ?_ μ
    rw [vary, ← Pt.map_pull, Pt.germ_aug]; exact (pull_tri _ fun _ => rfl).trans y.pull_id
  refine Pt.ext_of_sub_mem (adicIdeal Δ (Ideal.span {(p : R)})) (by simp [mem_adicIdeal]) (by simp [mem_adicIdeal, k, Pt.map_apply])
    (MonoidHom.ext fun a => Units.ext ?_)
  simp [vary, Pt.coe_chr, Pt.germ_of, Pt.map_apply, shift_of, Pt.taylor_of, mul_assoc]

end ArtinAllFields.BaseChange₃.UniversalTwistPairs
