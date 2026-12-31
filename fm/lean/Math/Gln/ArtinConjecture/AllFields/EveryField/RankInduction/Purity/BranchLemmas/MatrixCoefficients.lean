import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.BranchLemmas.SimpleEigenvalue
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.ThetaCoefficients.MatrixCoefficients
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Complexes.LongExactSequences
noncomputable section
namespace ArtinAllFields.EF.RankInduction₂.Purity₃.BranchLemmas
open CategoryTheory HomologicalComplex
open scoped Matrix
open ArtinAllFields.OperatorCalculus (tens)
variable {A R : Type} {Ω : Type*} [CommRing A] [CommRing R] {Y Y' Z P : ArtinAllFields.OperatorCalculus.Cx A} {j : ℤ}

def Cyc (v : Y.X j) : Prop := (Y.d j (j + 1)).hom v = 0
def Coc (l : Y.X j →ₗ[A] A) : Prop := l ∘ₗ (Y.d (j - 1) j).hom = 0
def RepresentsClass₅ (h : Y.homology j) (v : Y.X j) : Prop := ∃ z, (Y.homologyπ j).hom z = h ∧ (Y.iCycles j).hom z = v

section
variable {v v' : Y.X j} {l : Y.X j →ₗ[A] A} {h : Y.homology j}
theorem Cyc.map (c : Cyc v) (f : Y ⟶ Y') : Cyc ((f.f j).hom v) :=
  (congrArg (fun g : Y.X j ⟶ Y'.X (j + 1) => g.hom v) (f.comm j (j + 1))).trans ((congrArg (f.f (j + 1)).hom c).trans (map_zero _))
theorem Coc.map (c : Coc l) (f : Y' ⟶ Y) : Coc (l ∘ₗ (f.f j).hom) :=
  LinearMap.ext fun x => (congrArg (fun g => l (g.hom x)) (f.comm (j - 1) j)).symm.trans (LinearMap.congr_fun c _)

theorem Cyc.rp (c : Cyc v) : ∃ h, RepresentsClass₅ h v :=
  ⟨_, _, rfl, congrArg (·.hom ⟨v, c⟩) (Y.liftCycles_i (ModuleCat.ofHom (LinearMap.ker (Y.d j (j + 1)).hom).subtype) (j + 1) (by simp) (by ext x; exact x.2))⟩

theorem exists_cycle_representsClass (h : Y.homology j) : ∃ v, Cyc v ∧ RepresentsClass₅ h v :=
  have ⟨z, e⟩ := (ModuleCat.epi_iff_surjective (Y.homologyπ j)).1 inferInstance h
  ⟨(Y.iCycles j).hom z, congrArg (fun g : Y.cycles j ⟶ Y.X (j + 1) => g.hom z) (Y.iCycles_d j (j + 1)), z, e, rfl⟩

theorem RepresentsClass₅.map (r : RepresentsClass₅ h v) (f : Y ⟶ Y') : RepresentsClass₅ ((homologyMap f j).hom h) ((f.f j).hom v) := by
  obtain ⟨z, rfl, rfl⟩ := r
  exact ⟨(cyclesMap f j).hom z, congrArg (·.hom z) (homologyπ_naturality f j).symm, congrArg (·.hom z) (cyclesMap_i f j)⟩

theorem Coc.form (c : Coc l) : ∃ L : Y.homology j →ₗ[A] A, ∀ h v, RepresentsClass₅ h v → L h = l v := by
  obtain ⟨L, e⟩ : ∃ L, Y.homologyπ j ≫ L = Y.iCycles j ≫ ModuleCat.ofHom l :=
    ⟨Y.homologyι j ≫ Y.descOpcycles (ModuleCat.ofHom l) (j - 1) (by simp) (ModuleCat.hom_ext c), by simp⟩
  exact ⟨L.hom, by rintro _ _ ⟨z, rfl, rfl⟩; exact congrArg (·.hom z) e⟩

theorem pair_zero (c : Coc l) (z : Cyc v) {f : Y ⟶ Y} (e : homologyMap f j = 0) : l ((f.f j).hom v) = 0 := by
  obtain ⟨⟨L, k⟩, h, r⟩ := And.intro c.form z.rp
  rw [← k _ _ (r.map f), e]; exact L.map_zero

theorem pair_rank (c : Coc l) (z : Cyc v) {f : Y ⟶ Y} (e : ArtinAllFields.OperatorCalculus.RankAt (.id A) f j 0) : l ((f.f j).hom v) = 0 := by
  obtain ⟨u, hu, a, b, s, t, e⟩ := e
  rw [show RingHom.ker (RingHom.id A) = ⊥ from rfl, Submodule.bot_smul, Submodule.mem_bot] at e
  have c (x) : l ((Y.d (j - 1) j).hom x) = 0 := LinearMap.congr_fun c x
  have z : (Y.d j (j + 1)).hom v = 0 := z
  have s0 : t.hom (s.hom v) = 0 := (congrArg t.hom (Subsingleton.elim (α := Fin 0 → A) _ 0)).trans (map_zero _)
  exact hu.mul_right_eq_zero.1 (by simpa [c, z, s0] using congrArg (fun g => l (g.hom v)) e)

theorem pair_comb (a : Ω → (Y ⟶ Y)) (e : Ω →₀ A) : l (((Finsupp.linearCombination A a e).f j).hom v) = ∑ T ∈ e.support, e T * l (((a T).f j).hom v) :=
  Finsupp.apply_linearCombination A (⟨⟨fun f => l ((f.f j).hom v), fun _ _ => l.map_add _ _⟩, fun _ _ => l.map_smul _ _⟩ : (Y ⟶ Y) →ₗ[A] A) a e
end

theorem tri_lift {a : Ω → (Y' ⟶ Y')} {b : Ω → (Y ⟶ Y)} {c : Ω → (Z ⟶ Z)} (t : InductionComplexes.Tri a b c) {U} (z : homologyMap (c U) j = 0) :
    ∃ f : Y' ⟶ Y, ∀ v : Y.X j, Cyc v → ∃ v' : Y'.X j, Cyc v' ∧ ∀ l, Coc l → ∀ T, l (((b U ≫ b T).f j).hom v) = (l ∘ₗ (f.f j).hom) (((a T).f j).hom v') := by
  obtain ⟨f, g, ht, ex⟩ := t
  obtain ⟨_, -, ex, -⟩ := ex j
  refine ⟨f, fun v cy => ?_⟩
  obtain ⟨h, r⟩ := cy.rp
  have k := (ht U).2.some.homologyMap_eq j
  rw [homologyMap_comp, homologyMap_comp, z, Limits.comp_zero] at k
  obtain ⟨h', e⟩ := (ex ((homologyMap (b U) j).hom h)).1 (congrArg (·.hom h) k)
  obtain ⟨v', cy', r'⟩ := exists_cycle_representsClass h'
  refine ⟨v', cy', fun l co T => ?_⟩
  obtain ⟨L, k⟩ := co.form
  refine (k _ _ (r.map _)).symm.trans (.trans (congrArg L ?_) (k _ _ (r'.map (a T ≫ f))))
  rw [(ht T).1.some.homologyMap_eq j, homologyMap_comp, homologyMap_comp]
  exact congrArg (homologyMap (b T) j).hom e.symm

variable [Ring Ω] {r : ℤ → ℕ} (B : ∀ j, Module.Basis (Fin (r j)) A (P.X j)) (h : HomotopyEquiv P Y)

def mat {i j} (f : P.X i ⟶ P.X j) := LinearMap.toMatrix (B i) (B j) f.hom
theorem mat_comp {i j k} (f : P.X i ⟶ P.X j) (g : _ ⟶ P.X k) : mat B (f ≫ g) = mat B g * mat B f := LinearMap.toMatrix_comp ..
theorem mat_add {i j} (f g : P.X i ⟶ P.X j) : mat B (f + g) = mat B f + mat B g := map_add (LinearMap.toMatrix (B i) (B j)) f.hom g.hom
theorem mat_id : mat B (𝟙 (P.X j)) = 1 := LinearMap.toMatrix_id _
theorem mat_vec {i j} (f : P.X i ⟶ P.X j) (x) : mat B f *ᵥ (B i).equivFun x = (B j).equivFun (f.hom x) := LinearMap.toMatrix_mulVec_repr ..

theorem mat_htpy {f g : P ⟶ P} (H : Homotopy f g) (j) : ∃ (x : Matrix (Fin (r (j - 1))) (Fin (r j)) A) (y : Matrix (Fin (r j)) (Fin (r (j + 1))) A),
    mat B (f.f j) = y * mat B (P.d j (j + 1)) + mat B (P.d (j - 1) j) * x + mat B (g.f j) := by
  rw [H.comm j, dNext_eq _ (i' := j + 1) rfl, prevD_eq _ (j' := j - 1) (by simp), mat_add, mat_add, mat_comp, mat_comp]
  exact ⟨_, _, rfl⟩

def mats (ρ : Ω →+* End Y) (j) : Ω →+ Matrix (Fin (r j)) (Fin (r j)) A := .mk' (fun T => mat B ((h.hom ≫ ρ T ≫ h.inv).f j)) fun T U => by
  have (x y : Y ⟶ Y) : (h.hom ≫ (x + y) ≫ h.inv).f j = (h.hom ≫ x ≫ h.inv).f j + (h.hom ≫ y ≫ h.inv).f j := by simp
  rw [← mat_add, map_add]; exact congrArg _ (this _ _)

def model (ρ : Ω →+* End Y) (j) : Model A Ω (r (j - 1)) (r j) (r (j + 1)) where
  d := mat B (P.d _ _)
  e := mat B (P.d _ _)
  M := mats B h ρ j
  N := mats B h ρ _
  left T := ⟨mats B h ρ _ T, (mat_comp ..).symm.trans ((congrArg _ (Hom.comm ..).symm).trans (mat_comp ..))⟩
  right _ := (mat_comp ..).symm.trans ((congrArg _ (Hom.comm ..)).trans (mat_comp ..))
  one := by
    rw [← mat_id B]
    exact mat_htpy B ((Homotopy.ofEq (f := h.hom ≫ ρ 1 ≫ h.inv) (by rw [map_one]; rfl)).trans h.homotopyHomInvId) j
  mul T U := by
    have (x y : Y ⟶ Y) : Homotopy (h.hom ≫ (x ≫ y) ≫ h.inv) ((h.hom ≫ x ≫ h.inv) ≫ h.hom ≫ y ≫ h.inv) := by
      simpa using (h.homotopyInvHomId.symm.compRight (y ≫ h.inv)).compLeft (h.hom ≫ x)
    simp only [mats, AddMonoidHom.mk'_apply, ← mat_comp, map_mul]
    exact mat_htpy B (this _ _) j

structure Sim {a b c} (m : Model A Ω a b c) (op : Ω → (Y ⟶ Y)) (j : ℤ) : Prop where
  out : ∃ (ι : _ → Y.X j) (π : _ → Y.X j →ₗ[A] A), (∀ v, m.e *ᵥ v = 0 → Cyc (ι v)) ∧ (∀ l, l ᵥ* m.d = 0 → Coc (π l)) ∧
    ∀ l v T, π l (((op T).f j).hom (ι v)) = l ⬝ᵥ m.M T *ᵥ v
  coef : ∀ c : Vec Y j, m.Coef fun T => c.val (op T)
  nil : ∀ T (n : ℕ), m.M T ^ n = 0 → homologyMap (End.of (op T) ^ n : End Y) j = 0

theorem sim_of (m : Model A Ω (r (j - 1)) (r j) (r (j + 1))) (op : Ω → (Y ⟶ Y)) (hd : m.d = mat B (P.d _ _)) (he : m.e = mat B (P.d _ _))
    (hM : ∀ T, m.M T = mat B ((h.hom ≫ op T ≫ h.inv).f j)) : Sim m op j := by
  have dot (l x) : l ⬝ᵥ (B j).equivFun x = (B j).constr A l x := by simp [dotProduct, mul_comm]
  have cy (x : P.X j) : m.e *ᵥ (B j).equivFun x = 0 ↔ Cyc x := by rw [he, mat_vec, LinearEquiv.map_eq_zero_iff]; rfl
  have co (l) : l ᵥ* m.d = 0 ↔ Coc ((B j).constr A l) := by
    rw [← dotProduct_eq_zero_iff, (B (j - 1)).equivFun.surjective.forall, Coc, LinearMap.ext_iff]
    simp only [← Matrix.dotProduct_mulVec, hd, mat_vec, dot]; rfl
  refine ⟨⟨fun v => (h.hom.f j).hom ((B j).equivFun.symm v), fun l => (B j).constr A l ∘ₗ (h.inv.f j).hom,
    fun v k => ((cy _).1 (by rwa [LinearEquiv.apply_symm_apply])).map _, fun l k => ((co l).1 k).map _, fun l => (B j).equivFun.surjective.forall.2 fun x T => ?_⟩,
    fun c => ?_, fun T n z => ?_⟩
  · simp only [hM, mat_vec, dot, LinearEquiv.symm_apply_apply]; rfl
  · obtain ⟨l, e⟩ := ((B j).constr A).surjective (c.ℓ ∘ₗ (h.hom.f j).hom)
    refine ⟨l, _, (co l).2 (e ▸ Coc.map c.cocyc _), (cy _).2 (Cyc.map c.cyc h.inv), fun T => ?_⟩
    rw [hM, mat_vec, dot, e]
    exact (ThetaCoefficients.val_htpy c (h.homotopyInvHomId.comp (h.homotopyInvHomId.compLeft (op T)))).symm
  · have i : homologyMap h.inv j ≫ homologyMap h.hom j = 𝟙 _ := by rw [← homologyMap_comp, h.homotopyInvHomId.homologyMap_eq, homologyMap_id]
    have (n : ℕ) : ∃ (f : P ⟶ P) (g : Y ⟶ Y), End.of (op T) ^ n = g ∧ mat B (f.f j) = m.M T ^ n ∧
        homologyMap g j = homologyMap h.inv j ≫ homologyMap f j ≫ homologyMap h.hom j := by
      induction n with
      | zero => exact ⟨𝟙 _, 𝟙 _, pow_zero _, mat_id B, by simp [i]⟩
      | succ n ih =>
        obtain ⟨f, g, e, a, b⟩ := ih
        exact ⟨(h.hom ≫ op T ≫ h.inv) ≫ f, op T ≫ g, by rw [pow_succ, e]; rfl, by rw [comp_f, mat_comp, a, ← hM, pow_succ],
          by simp only [homologyMap_comp, b, Category.assoc, reassoc_of% i]⟩
    obtain ⟨f, g, e, a, b⟩ := this n
    have : f.f j = 0 := ModuleCat.hom_ext ((LinearEquiv.map_eq_zero_iff _).1 (a.trans z))
    have : cyclesMap f j = 0 := (cancel_mono (P.iCycles j)).1 (by simp [this])
    have : homologyMap f j = 0 := (cancel_epi (P.homologyπ j)).1 (by simp [this])
    rw [e]; exact b.trans (by simp [this])

theorem exists_basis (φ : A →+* R) : ∃ B' : ∀ j, Module.Basis (Fin (r j)) R ((tens φ).F.obj (P.X j)), ∀ i j (f : P.X i ⟶ P.X j),
    (mat B f).map φ = LinearMap.toMatrix (B' i) (B' j) ((tens φ).F.map f).hom := by
  let := φ.toAlgebra
  have : ∃ B' : ∀ j, Module.Basis (Fin (r j)) R (TensorProduct A R (P.X j)), ∀ i j (f : P.X i ⟶ P.X j),
      (mat B f).map (algebraMap A R) = LinearMap.toMatrix (B' i) (B' j) (f.hom.baseChange R) :=
    ⟨fun j => Algebra.TensorProduct.basis R (B j), fun i j f => by rw [LinearMap.toMatrix_baseChange, mat]⟩
  exact this

theorem sim_iso (m : Model A Ω (r (j - 1)) (r j) (r (j + 1))) (a : Ω → (Y ⟶ Y)) (op : Ω → (Z ⟶ Z)) (e : Y ≅ Z) (c : ∀ T, a T ≫ e.hom = e.hom ≫ op T)
    (hd : m.d = mat B (P.d _ _)) (he : m.e = mat B (P.d _ _)) (hM : ∀ T, m.M T = mat B ((h.hom ≫ a T ≫ h.inv).f j)) : Sim m op j :=
  sim_of B (h.trans (.ofIso e)) m op hd he fun T => by
    rw [show (h.trans (.ofIso e)).hom = h.hom ≫ e.hom from rfl, show (h.trans (.ofIso e)).inv = e.inv ≫ h.inv from rfl, Category.assoc, ← reassoc_of% (c T), e.hom_inv_id_assoc, hM]

theorem sim_map (ρ : Ω →+* End Y) (j) (φ : A →+* R) {Z : ArtinAllFields.OperatorCalculus.Cx R} (op : Ω → (Z ⟶ Z)) : ∀ e : (tens φ).cx.obj Y ≅ Z,
    (∀ T, (tens φ).cx.map (ρ T) ≫ e.hom = e.hom ≫ op T) → Sim ((model B h ρ j).map φ) op j := by
  have := exists_basis B φ
  revert this
  generalize tens φ = G
  rintro ⟨B', k⟩ e c
  refine sim_iso (P := G.cx.obj P) (Y := G.cx.obj Y) (r := r) (j := j) B' (G.F.mapHomotopyEquiv h) ((model B h ρ j).map φ) (fun T => G.cx.map (ρ T)) op e c
    (k _ _ (P.d (j - 1) j)) (k _ _ (P.d j (j + 1))) fun T => ?_
  have := k j j (h.hom.f j ≫ (ρ T).f j ≫ h.inv.f j)
  rw [G.F.map_comp, G.F.map_comp] at this
  exact this

theorem Sim.entries {a b c} {m : Model A Ω a b c} {op : Ω → (Y ⟶ Y)} (s : Sim m op j) (z : m.d = 0 ∧ m.e = 0) :
    ∃ (v : Fin b → Y.X j) (l : Fin b → Y.X j →ₗ[A] A), (∀ i, Cyc (v i)) ∧ (∀ i, Coc (l i)) ∧ ∀ T i k, m.M T i k = l i (((op T).f j).hom (v k)) := by
  obtain ⟨ι, π, cy, co, e⟩ := s.out
  exact ⟨fun i => ι (Pi.single i 1), fun i => π (Pi.single i 1), fun _ => cy _ (by rw [z.2, Matrix.zero_mulVec]), fun _ => co _ (by rw [z.1, Matrix.vecMul_zero]),
    fun T i k => by rw [e]; simp⟩
end ArtinAllFields.EF.RankInduction₂.Purity₃.BranchLemmas
