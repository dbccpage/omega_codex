import Gln.ArtinConjecture.AllFieldsProofs.Finiteness.FineGroupModule.CoefficientModule
import Gln.ArtinConjecture.AllFieldsProofs.Finiteness.FineGroupModule.CoefficientModuleNaturality
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.ChainsInduction
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.ParabolicInduction.ParabolicGroup
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
noncomputable section
open scoped Classical
namespace ArtinAllFieldsProofs.StepFrameModP
open CategoryTheory ArtinAllFields.Cx ArtinAllFields.EF.Sh ArtinAllFields.EF.BlockStep₂ ArtinAllFieldsProofs.FineGroupModule

variable {p n M : ℕ} [Fact p.Prime] {K R : Type} [Field K] [NumberField K] [CommRing R] [Algebra ℤ_[p] R]
  (X : Side p K) {B : Blk n M K} (𝔫 : NeatLevel p B) (S : Set (Pl K)) (δ : Fin n → (Af K)ˣ →* Rˣ)

def ev (F : Type) [AddCommGroup F] [Module R F] : 𝔫.basic R S F →ₗ[R] F :=
  (LinearMap.proj (1 : GroupTimesTorus n M K)).comp (Submodule.subtype _)

def blockDiagonalScalar (x : GA K n) : Rˣ :=
  if h : ∃ a ∈ 𝔫.set S, B.IsTri X (part S x) a.1 a.2 then
    ((X.wt S δ) h.choose.2)⁻¹ * ∏ᶠ (v : Pl K) (_ : v ∈ B.V), eps p {v} R (X.cls h.choose.1) ^ (if v ∈ X.P then B.o v else n - M - B.o v)
  else 1

variable {S} {T : Set (Pl K)} {F : Type} [AddCommGroup F] [Module R F] {V : Rep.{0} R (GroupTimesTorus n M K)} (e : V ≅ 𝔫.basic R S F)

abbrev evalOneCompIso : V →ₗ[R] F := ev 𝔫 S F ∘ₗ e.hom.hom.toLinearMap


section lemmas
variable {S : Set (Pl K)}

theorem cut_mul₂ (a b : GroupTimesTorus n M K) : cut S B (a * b) = cut S B a * cut S B b :=
  Prod.ext (by simp [cut]) (funext fun i => by simp [cut])

theorem cut_inv₂ (a : GroupTimesTorus n M K) : cut S B a⁻¹ = (cut S B a)⁻¹ :=
  Prod.ext (by simp [cut]) (funext fun i => by simp [cut])

theorem cut_cut₂ (a : GroupTimesTorus n M K) : cut S B (cut S B a) = cut S B a :=
  Prod.ext (by simp [cut, part_part]) (funext fun i => by simp [cut, part_part])

theorem mem_set_of_cut (𝔫 : NeatLevel p B) {a : GroupTimesTorus n M K} (h : cut S B a = 1) : a ∈ 𝔫.set S :=
  ⟨by rw [h]; exact 𝔫.𝕂.one_mem, 1, by rw [h, one_pow]; rfl⟩

theorem basic_right (𝔫 : NeatLevel p B) {F : Type} [AddCommGroup F] [Module R F] (φ : 𝔫.basic R S F) {m : GroupTimesTorus n M K} (hm : m ∈ 𝔫.set S) (y : GroupTimesTorus n M K) :
    φ.1 (y * m) = φ.1 y := by
  have := φ.2.1 ⟨m, (), 1⟩ ⟨hm, rfl⟩ y
  simpa using this

theorem basic_cut (𝔫 : NeatLevel p B) {F : Type} [AddCommGroup F] [Module R F] (φ : 𝔫.basic R S F) (y : GroupTimesTorus n M K) : φ.1 y = φ.1 (cut S B y) := by
  have m : (cut S B y)⁻¹ * y ∈ 𝔫.set S := mem_set_of_cut 𝔫 (by rw [cut_mul₂, cut_inv₂, cut_cut₂, inv_mul_cancel])
  rw [← basic_right 𝔫 φ m (cut S B y), mul_inv_cancel_left]

theorem tri_nat {t : Fin n → (Af K)ˣ} (h : ∀ v (i : Fin n), B.Has v i → Lc.evU v (t i) = 1) : B.IsTri X (X.nat (ArtinAllFields.Cx.diag t)) 1 t := by
  rw [Par.isTri_iff]; intro v
  have hd : ((Lc.evG v (X.nat (ArtinAllFields.Cx.diag t))) : Matrix (Fin n) (Fin n) _) = Matrix.diagonal fun i => Par.nv X v (t i) := by
    refine Matrix.ext fun i j => ?_; rw [Matrix.diagonal_apply]; exact Par.ev_nat (X := X) (v := v) (t := t) i j
  have hn : ∀ i : Fin n, B.Has v i → Par.nv X v (t i) = 1 := fun i hi => by
    rw [← Par.localValue_one (X := X) (v := v)]; exact Par.localValue_eq_iff.2 (by rw [h v i hi, map_one])
  refine ⟨by rw [hd]; exact Matrix.blockTriangular_diagonal _, ?_, fun i => ?_⟩
  · rw [hd, map_one, Units.val_one]; unfold Par.bl; split_ifs with hv
    · refine Matrix.ext fun i j => ?_
      simp only [Matrix.submatrix_apply, Matrix.diagonal_apply, Matrix.one_apply, (Par.idx_mono B v).injective.eq_iff]
      split_ifs with hij
      · exact (hn _ (Par.has_idx hv _)).symm
      · rfl
    · rfl
  · rw [hd]; unfold Par.dl; split_ifs with hi
    · exact hn i hi
    · simp

theorem exists_tri_cut (fin : B.V.Finite) (hBS : B.V ⊆ S) (y : GroupTimesTorus n M K) : ∃ x : GA K n, B.IsTri X (part S x) (cut S B y).1 (cut S B y).2 := by
  obtain ⟨ι, -, hι⟩ := Par.exists_levi X (B := B) fin
  have h2 : B.IsTri X (X.nat (ArtinAllFields.Cx.diag (cut S B y).2)) 1 (cut S B y).2 := tri_nat X fun v i hi => by
    simp only [cut, Lc.evalUnits_part]; rw [if_neg fun m => m.2 hi]
  have h4 := Par.tri_on (Par.tri_mul (hι y.1).2 h2) hBS
  refine ⟨ι y.1 * X.nat (ArtinAllFields.Cx.diag (cut S B y).2), ?_⟩
  convert h4 using 1
  · simp [cut]
  · funext i
    simp only [cut, Pi.mul_apply, Pi.one_apply, one_mul]
    rw [part_part, Set.inter_eq_right.2 (Set.sep_subset _ _)]
end lemmas


theorem set_inv {S : Set (Pl K)} {a : GroupTimesTorus n M K} (h : a ∈ 𝔫.set S) : a⁻¹ ∈ 𝔫.set S := by
  obtain ⟨h1, t, ht⟩ := h
  refine ⟨?_, t⁻¹, ?_⟩
  · rw [cut_inv₂]; exact 𝔫.𝕂.inv_mem h1
  · rw [cut_inv₂, Prod.snd_inv, ht, inv_pow]


theorem evw_rho_of_mem_set {a : GroupTimesTorus n M K} (am : a ∈ 𝔫.set S) (ψ : V) : evalOneCompIso 𝔫 e (V.ρ a ψ) = evalOneCompIso 𝔫 e ψ := by
  have hρ : ∀ (g z : GroupTimesTorus n M K) (φ : 𝔫.basic R S F), ((𝔫.basic R S F).ρ g φ).1 z = φ.1 (g⁻¹ * z) := fun _ _ _ => rfl
  change ((e.hom.hom (V.ρ a ψ)).1 1 : F) = (e.hom.hom ψ).1 1
  rw [Rep.hom_comm_apply, hρ, mul_one, ← one_mul a⁻¹, basic_right 𝔫 _ (set_inv 𝔫 am)]

theorem sub_rel {h : GA K n → V} (hh : h ∈ indSub (torRel X S δ B id) V) :
    ∀ b ∈ {b : GA K n × Unit × R | b.1 ∈ 𝔫.fine X S ∧ b.2.2 = blockDiagonalScalar X 𝔫 S δ b.1}, ∀ g,
      b.2.2 • (Representation.trivial R Unit F) b.2.1 (evalOneCompIso 𝔫 e (h (g * b.1))) = evalOneCompIso 𝔫 e (h g) := by
  rintro ⟨y, u, c⟩ ⟨hy, hc⟩ g
  dsimp only at hy hc ⊢
  have hy' : ∃ a ∈ 𝔫.set S, B.IsTri X (part S y) a.1 a.2 := hy
  obtain ⟨am, at_⟩ := hy'.choose_spec
  have hb : (y, hy'.choose, (((X.wt S δ hy'.choose.2)⁻¹ * ∏ᶠ (v : Pl K) (_ : v ∈ B.V),
      eps p {v} R (X.cls hy'.choose.1) ^ (if v ∈ X.P then B.o v else n - M - B.o v) : Rˣ) : R)) ∈ torRel X S δ B id :=
    ⟨⟨hy'.choose.2, at_, rfl⟩, hy'.choose.2, at_, rfl⟩
  have hrel := hh.1 _ hb g
  dsimp only at hrel
  rw [← hrel, LinearMap.map_smul, evw_rho_of_mem_set 𝔫 e am, hc, blockDiagonalScalar, dif_pos hy']
  simp

end ArtinAllFieldsProofs.StepFrameModP
