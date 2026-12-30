import Gln.Functoriality.SmallRank.GaloisRepresentations.AbelianSurfaces.Defs
import Gln.Functoriality.SmallRank.AbelianVarieties.PotentialGoodReduction.FibrewiseSmoothness
import Gln.Functoriality.SmallRank.GaloisRepresentations.AutomorphyLifting.Descent
import Gln.Functoriality.SmallRank.EtaleCohomology.Lefschetz.ArithmeticFrobenius
import Gln.Functoriality.SmallRank.EllipticCurves.GaloisImage.ImaginaryQuadraticHeckeCharacter
import Gln.Functoriality.SmallRank.ClassFieldTheory.ArtinMap.ReciprocityStatements
import Gln.Functoriality.SmallRank.ClassFieldTheory.Reciprocity.Chebotarev
import Gln.Functoriality.SmallRank.EllipticCurves.GaloisImage.SplitPrimes
import Gln.Functoriality.SmallRank.GaloisRepresentations.ModularityWeightTwo.PowerSums
import Gln.Functoriality.SmallRank.Curves.DiagonalCurves.PlacesAndInertia
import Gln.Functoriality.SmallRank.LFunctions.EpsilonFactors.Statement
section
open CharactersWithLocalConditions AutomorphyLiftingStatement Polynomial Module
open scoped Matrix
noncomputable section
set_option linter.unusedSectionVars false
namespace AbelianSurfaceModularity.RepresentationJordanHolderBlocks
variable {l n m : ℕ} [Fact l.Prime]

def Ch (H : Subgroup G) {n : ℕ} (r : Rep n (Ql l)) : Prop := ∃ χ : Fin n → G → (Ql l)ˣ,
  (∀ i, IsHom H (χ i) ∧ ContinuousOn (fun g => (χ i g : Ql l)) H) ∧
  ∀ g ∈ H, (r g).val.charpoly = ∏ i, (X - C (χ i g : Ql l))

section blocks
variable {K ι₁ ι₂ : Type} [Field K] [Fintype ι₁] [Fintype ι₂] [DecidableEq ι₁] [DecidableEq ι₂]
abbrev SquareBlockMatrix (ι₁ ι₂ K : Type) := Matrix (ι₁ ⊕ ι₂) (ι₁ ⊕ ι₂) K

lemma tb {x y : SquareBlockMatrix ι₁ ι₂ K} (hx : x.toBlocks₂₁ = 0) (hy : y.toBlocks₂₁ = 0) :
    (x * y).toBlocks₁₁ = x.toBlocks₁₁ * y.toBlocks₁₁ ∧ (x * y).toBlocks₂₂ = x.toBlocks₂₂ * y.toBlocks₂₂ ∧
      (x * y).toBlocks₂₁ = 0 := by
  obtain ⟨a, b, d, rfl⟩ : ∃ a b d, x = Matrix.fromBlocks a b 0 d :=
    ⟨_, _, _, by rw [← hx, Matrix.fromBlocks_toBlocks]⟩
  obtain ⟨a', b', d', rfl⟩ : ∃ a b d, y = Matrix.fromBlocks a b 0 d :=
    ⟨_, _, _, by rw [← hy, Matrix.fromBlocks_toBlocks]⟩
  simp [Matrix.fromBlocks_multiply]

lemma tb1 : (1 : SquareBlockMatrix ι₁ ι₂ K).toBlocks₁₁ = 1 ∧ (1 : SquareBlockMatrix ι₁ ι₂ K).toBlocks₂₂ = 1 ∧
    (1 : SquareBlockMatrix ι₁ ι₂ K).toBlocks₂₁ = 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> ext i j <;> simp [Matrix.toBlocks₁₁, Matrix.toBlocks₂₂, Matrix.toBlocks₂₁, Matrix.one_apply]

lemma tbs (x : SquareBlockMatrix ι₁ ι₂ K) : (x - 1).toBlocks₁₁ = x.toBlocks₁₁ - 1 ∧ (x - 1).toBlocks₂₂ = x.toBlocks₂₂ - 1 ∧
    (x - 1).toBlocks₂₁ = x.toBlocks₂₁ := by
  refine ⟨?_, ?_, ?_⟩ <;> ext i j <;> simp [Matrix.toBlocks₁₁, Matrix.toBlocks₂₂, Matrix.toBlocks₂₁, Matrix.one_apply]

lemma isNilpotent_diagonal_blocks {y : SquareBlockMatrix ι₁ ι₂ K} (h : IsNilpotent y) (h0 : y.toBlocks₂₁ = 0) :
    IsNilpotent y.toBlocks₁₁ ∧ IsNilpotent y.toBlocks₂₂ := by
  have e : ∀ k : ℕ, (y ^ k).toBlocks₁₁ = y.toBlocks₁₁ ^ k ∧ (y ^ k).toBlocks₂₂ = y.toBlocks₂₂ ^ k ∧
      (y ^ k).toBlocks₂₁ = 0 := fun k => by
    induction k with
    | zero => simpa using tb1
    | succ k ih =>
      obtain ⟨a, b, c⟩ := tb ih.2.2 h0
      rw [pow_succ, a, b, ih.1, ih.2.1, pow_succ, pow_succ]; exact ⟨rfl, rfl, c⟩
  obtain ⟨k, hk⟩ := h
  refine ⟨⟨k, ?_⟩, ⟨k, ?_⟩⟩
  · rw [← (e k).1, hk]; rfl
  · rw [← (e k).2.1, hk]; rfl

lemma adapted {n : ℕ} (V : Submodule K (Fin n → K)) : ∃ (n₁ n₂ : ℕ) (P : Matrix (Fin n₁ ⊕ Fin n₂) (Fin n) K)
    (Q : Matrix (Fin n) (Fin n₁ ⊕ Fin n₂) K), n₁ = finrank K V ∧ n₁ + n₂ = n ∧ P * Q = 1 ∧ Q * P = 1 ∧
      ∀ A : Matrix (Fin n) (Fin n) K, (∀ v ∈ V, A *ᵥ v ∈ V) → (P * A * Q).toBlocks₂₁ = 0 := by
  obtain ⟨W, hW⟩ := V.exists_isCompl
  let b := ((finBasis K V).prod (finBasis K W)).map (Submodule.prodEquivOfIsCompl V W hW)
  let s := Pi.basisFun K (Fin n)
  have hn : finrank K V + finrank K W = n := by
    simpa using Submodule.finrank_add_eq_of_isCompl hW
  refine ⟨_, _, b.toMatrix s, s.toMatrix b, rfl, hn, b.toMatrix_mul_toMatrix_flip s,
    s.toMatrix_mul_toMatrix_flip b, fun A hA => ?_⟩
  have f1 : ∀ v ∈ V, ∀ c, b.repr v (Sum.inr c) = 0 := fun v hv c => by
    have e : Submodule.prodEquivOfIsCompl V W hW (⟨v, hv⟩, 0) = v := by simp
    rw [← e]; simp only [b, Basis.map_repr, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply]
    simp
  have f2 : ∀ a, b (Sum.inl a) ∈ V := fun a => by simp [b]
  ext i j
  have e : (b.toMatrix s * A * s.toMatrix b) (Sum.inr i) (Sum.inl j) =
      (b.toMatrix s *ᵥ (A *ᵥ b (Sum.inl j))) (Sum.inr i) := by
    rw [Matrix.mul_assoc]
    have : (fun x => (s.toMatrix b) x (Sum.inl j)) = b (Sum.inl j) := by
      ext x; simp [Basis.toMatrix_apply, s]
    rw [← this]; rfl
  have e2 : ∀ w, b.toMatrix s *ᵥ w = b.repr w := fun w => by
    have := s.toMatrix_mulVec_repr b w
    rwa [show (s.repr w : Fin n → K) = w from by ext; simp [s]] at this
  simp only [Matrix.toBlocks₂₁, Matrix.of_apply, Matrix.zero_apply]
  rw [e, e2]; exact f1 _ (hA _ (f2 j)) i
end blocks

open Classical in
def bl (H : Subgroup G) (A : G → Matrix (Fin m) (Fin m) (Ql l)) : Rep m (Ql l) := fun g =>
  if h : g ∈ H ∧ A g * A g⁻¹ = 1 ∧ A g⁻¹ * A g = 1 then ⟨A g, A g⁻¹, h.2.1, h.2.2⟩ else 1

lemma blockRep_val {H : Subgroup G} {A : G → Matrix (Fin m) (Fin m) (Ql l)} (hA : IsHom H A) (h1 : A 1 = 1) {g : G}
    (hg : g ∈ H) : (bl H A g).val = A g := by
  have e1 : A g * A g⁻¹ = 1 := by rw [← hA _ hg _ (H.inv_mem hg), mul_inv_cancel, h1]
  have e2 : A g⁻¹ * A g = 1 := by rw [← hA _ (H.inv_mem hg) _ hg, inv_mul_cancel, h1]
  rw [bl, dif_pos ⟨hg, e1, e2⟩]

lemma isHom_bl {H : Subgroup G} {A : G → Matrix (Fin m) (Fin m) (Ql l)} (hA : IsHom H A) (h1 : A 1 = 1) :
    IsHom H (bl H A) := fun a ha b hb => Units.ext (by
  rw [Units.val_mul, blockRep_val hA h1 (H.mul_mem ha hb), blockRep_val hA h1 ha, blockRep_val hA h1 hb, hA a ha b hb])

lemma hom_one {M : Type} [Group M] {H : Subgroup G} {f : G → M} (hf : IsHom H f) : f 1 = 1 := by
  simpa using hf 1 H.one_mem 1 H.one_mem

structure Blk (H : Subgroup G) (r : Rep n (Ql l)) {n₁ n₂ : ℕ} (r₁ : Rep n₁ (Ql l)) (r₂ : Rep n₂ (Ql l)) : Prop where
  p1 : 0 < n₁
  p2 : 0 < n₂
  sum : n₁ + n₂ = n
  h1 : IsHom H r₁
  h2 : IsHom H r₂
  c1 : ContinuousOn (fun g => (r₁ g).val) H
  c2 : ContinuousOn (fun g => (r₂ g).val) H
  cp : ∀ g ∈ H, (r g).val.charpoly = (r₁ g).val.charpoly * (r₂ g).val.charpoly
  one : ∀ g ∈ H, r g = 1 → r₁ g = 1 ∧ r₂ g = 1
  nil : ∀ g ∈ H, IsNilpotent ((r g).val - 1) → IsNilpotent ((r₁ g).val - 1) ∧ IsNilpotent ((r₂ g).val - 1)

lemma charpoly_conj_of_mul_eq_one₂ {K ι : Type} [Field K] [Fintype ι] [DecidableEq ι] {P : Matrix ι (Fin n) K} {Q : Matrix (Fin n) ι K}
    (hc : Fintype.card ι = n) (h : Q * P = 1) (A : Matrix (Fin n) (Fin n) K) : (P * A * Q).charpoly = A.charpoly := by
  have := Matrix.charpoly_mul_comm' (P * A) Q
  rw [← Matrix.mul_assoc Q, h, Matrix.one_mul, Fintype.card_fin, hc] at this
  exact mul_left_cancel₀ (pow_ne_zero _ X_ne_zero) this

lemma conj_pow {K ι : Type} [Field K] [Fintype ι] [DecidableEq ι] {P : Matrix ι (Fin n) K} {Q : Matrix (Fin n) ι K}
    (h : Q * P = 1) (h' : P * Q = 1) (x : Matrix (Fin n) (Fin n) K) (k : ℕ) : (P * x * Q) ^ k = P * x ^ k * Q := by
  induction k with
  | zero => simpa using h'.symm
  | succ k ih =>
    rw [pow_succ, ih, pow_succ]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Q P, h, Matrix.one_mul]

lemma blk {H : Subgroup G} {r : Rep n (Ql l)} (hr : IsHom H r) (hc : ContinuousOn (fun g => (r g).val) H)
    {V : Submodule (Ql l) (Fin n → Ql l)} (inv : ∀ h ∈ H, ∀ v ∈ V, (r h).val *ᵥ v ∈ V) (h0 : V ≠ ⊥) (h1 : V ≠ ⊤) :
    ∃ (n₁ n₂ : ℕ) (r₁ : Rep n₁ (Ql l)) (r₂ : Rep n₂ (Ql l)), Blk H r r₁ r₂ := by
  obtain ⟨n₁, n₂, P, Q, e, hs, PQ, QP, hz⟩ := adapted V
  let M : G → SquareBlockMatrix (Fin n₁) (Fin n₂) (Ql l) := fun g => P * (r g).val * Q
  have z : ∀ g ∈ H, (M g).toBlocks₂₁ = 0 := fun g hg => hz _ (inv g hg)
  have Mh : IsHom H M := fun a ha b hb => by
    show P * (r (a * b)).val * Q = P * (r a).val * Q * (P * (r b).val * Q)
    rw [hr a ha b hb, Units.val_mul]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Q P, QP, Matrix.one_mul]
  have M1 : M 1 = 1 := by
    show P * (r 1).val * Q = 1
    rw [hom_one hr]; simpa using PQ
  let A₁ : G → Matrix (Fin n₁) (Fin n₁) (Ql l) := fun g => (M g).toBlocks₁₁
  let A₂ : G → Matrix (Fin n₂) (Fin n₂) (Ql l) := fun g => (M g).toBlocks₂₂
  have a1 : IsHom H A₁ := fun a ha b hb => by
    show (M (a * b)).toBlocks₁₁ = _
    rw [Mh a ha b hb]; exact (tb (z a ha) (z b hb)).1
  have a2 : IsHom H A₂ := fun a ha b hb => by
    show (M (a * b)).toBlocks₂₂ = _
    rw [Mh a ha b hb]; exact (tb (z a ha) (z b hb)).2.1
  have o1 : A₁ 1 = 1 := by show (M 1).toBlocks₁₁ = 1; rw [M1]; exact tb1.1
  have o2 : A₂ 1 = 1 := by show (M 1).toBlocks₂₂ = 1; rw [M1]; exact tb1.2.1
  have cM : Continuous fun y : Matrix (Fin n) (Fin n) (Ql l) => P * y * Q :=
    (continuous_const.matrix_mul continuous_id).matrix_mul continuous_const
  have c1 : Continuous fun y : Matrix (Fin n) (Fin n) (Ql l) => (P * y * Q).toBlocks₁₁ :=
    continuous_matrix fun i j => cM.matrix_elem _ _
  have c2 : Continuous fun y : Matrix (Fin n) (Fin n) (Ql l) => (P * y * Q).toBlocks₂₂ :=
    continuous_matrix fun i j => cM.matrix_elem _ _
  have p1 : 0 < n₁ := by
    rw [e]; exact Nat.pos_of_ne_zero fun h => h0 (Submodule.finrank_eq_zero.1 h)
  have p2 : 0 < n₂ := Nat.pos_of_ne_zero fun h => h1 (Submodule.eq_top_of_finrank_eq (by simp; omega))
  refine ⟨n₁, n₂, bl H A₁, bl H A₂, p1, p2, hs, isHom_bl a1 o1, isHom_bl a2 o2, ?_, ?_, ?_, ?_, ?_⟩
  · exact (c1.comp_continuousOn hc).congr fun g hg => blockRep_val a1 o1 hg
  · exact (c2.comp_continuousOn hc).congr fun g hg => blockRep_val a2 o2 hg
  · intro g hg
    have d : M g = Matrix.fromBlocks (A₁ g) (M g).toBlocks₁₂ 0 (A₂ g) := by
      rw [← z g hg]; exact (Matrix.fromBlocks_toBlocks _).symm
    rw [blockRep_val a1 o1 hg, blockRep_val a2 o2 hg, ← charpoly_conj_of_mul_eq_one₂ (P := P) (Q := Q) (by simpa using hs) QP,
      show P * (r g).val * Q = M g from rfl, d, Matrix.charpoly_fromBlocks_zero₂₁]
  · intro g hg e1
    have m1 : M g = 1 := by
      show P * (r g).val * Q = 1
      rw [e1]; simpa using PQ
    refine ⟨Units.ext ?_, Units.ext ?_⟩
    · rw [blockRep_val a1 o1 hg]; show (M g).toBlocks₁₁ = 1; rw [m1]; exact tb1.1
    · rw [blockRep_val a2 o2 hg]; show (M g).toBlocks₂₂ = 1; rw [m1]; exact tb1.2.1
  · intro g hg hn
    have y : M g - 1 = P * ((r g).val - 1) * Q := by
      show P * (r g).val * Q - 1 = _
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, PQ]
    have ny : IsNilpotent (M g - 1) := by
      obtain ⟨k, hk⟩ := hn
      exact ⟨k, by rw [y, conj_pow QP PQ, hk]; simp⟩
    have q := isNilpotent_diagonal_blocks ny ((tbs _).2.2.trans (z g hg))
    rw [(tbs _).1, (tbs _).2.1] at q
    rw [blockRep_val a1 o1 hg, blockRep_val a2 o2 hg]
    exact q

end AbelianSurfaceModularity.RepresentationJordanHolderBlocks
end
end
section
open CharactersWithLocalConditions AutomorphyLiftingStatement Polynomial Module
open scoped Matrix
noncomputable section
set_option linter.unusedSectionVars false
namespace AbelianSurfaceModularity.RepresentationJordanHolderBlocks
variable {l n m : ℕ} [Fact l.Prime]

lemma red {H H' : Subgroup G} (hle : H' ≤ H) (cm : ∀ a ∈ H, ∀ b ∈ H, a * b * a⁻¹ * b⁻¹ ∈ H') {r : Rep n (Ql l)}
    (hr : IsHom H r) (nil : ∀ h ∈ H', IsNilpotent ((r h).val - 1)) (hn : 2 ≤ n) : ¬ Irr H r := by
  intro hI
  have hm : 0 < n := by omega
  let T := Matrix.toLinAlgEquiv' (R := Ql l) (n := Fin n)
  have : Nonempty (Fin n) := ⟨⟨0, hm⟩⟩
  let S : Submonoid (Module.End (Ql l) (Fin n → Ql l)) :=
    { carrier := {s | ∃ h ∈ H', s = T (r h).val}
      mul_mem' := by
        rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
        exact ⟨a * b, H'.mul_mem ha hb, by rw [hr a (hle ha) b (hle hb), Units.val_mul, map_mul]⟩
      one_mem' := ⟨1, H'.one_mem, by rw [hom_one hr]; simp⟩ }
  obtain ⟨v, v0, hv⟩ := Crystallinity.KolchinFixedTorsion.kolchin S (by
    rintro _ ⟨h, hh, rfl⟩
    have := (nil h hh).map T
    rwa [map_sub, map_one] at this)
  let W : Submodule (Ql l) (Fin n → Ql l) :=
    { carrier := {w | ∀ h ∈ H', (r h).val *ᵥ w = w}
      add_mem' := fun ha hb h hh => by rw [Matrix.mulVec_add, ha h hh, hb h hh]
      zero_mem' := fun h _ => Matrix.mulVec_zero _
      smul_mem' := fun c w hw h hh => by rw [Matrix.mulVec_smul, hw h hh] }
  have mW : v ∈ W := fun h hh => by simpa [T] using hv _ ⟨h, hh, rfl⟩
  have inv : ∀ a ∈ H, ∀ w ∈ W, (r a).val *ᵥ w ∈ W := fun a ha w hw h hh => by
    have c : a⁻¹ * h * a ∈ H' := by
      have := H'.mul_mem (cm a⁻¹ (H.inv_mem ha) h (hle hh)) hh
      simpa [mul_assoc] using this
    have e : h * a = a * (a⁻¹ * h * a) := by group
    have := hw _ c
    rw [Matrix.mulVec_mulVec, ← Units.val_mul, ← hr h (hle hh) a ha, e, hr a ha _ (hle c), Units.val_mul,
      ← Matrix.mulVec_mulVec, this]
  rcases hI W inv with hW | hW
  · exact v0 (by have : v ∈ (⊥ : Submodule (Ql l) (Fin n → Ql l)) := hW ▸ mW; simpa using this)
  have tv : ∀ h ∈ H', r h = 1 := fun h hh => Units.ext (T.injective (LinearMap.ext fun w => by
    have : w ∈ W := hW ▸ Submodule.mem_top
    simpa [T] using this h hh))
  have cmt : ∀ a ∈ H, ∀ b ∈ H, r a * r b = r b * r a := fun a ha b hb => by
    have t := tv _ (cm a ha b hb)
    have e : a * b = (a * b * a⁻¹ * b⁻¹) * (b * a) := by group
    rw [← hr a ha b hb, ← hr b hb a ha, e, hr _ (hle (cm a ha b hb)) _ (H.mul_mem hb ha), t, one_mul]
  have sc : ∀ a ∈ H, ∃ c : Ql l, (r a).val = c • 1 := fun a ha => hI.schur hm _ fun g hg => by
    rw [← Units.val_mul, ← Units.val_mul, cmt a ha g hg]
  let e₀ : Fin n → Ql l := Pi.single ⟨0, hm⟩ 1
  rcases hI (Submodule.span _ {e₀}) (fun a ha v hv => by
      obtain ⟨c, hc⟩ := sc a ha
      rw [hc, Matrix.smul_mulVec, Matrix.one_mulVec]; exact Submodule.smul_mem _ _ hv) with h | h
  · have t : e₀ ∈ (⊥ : Submodule (Ql l) (Fin n → Ql l)) := h ▸ Submodule.mem_span_singleton_self e₀
    have := congrFun ((Submodule.mem_bot _).1 t) ⟨0, hm⟩
    simp [e₀] at this
  · have t : (Pi.single ⟨1, hn⟩ 1 : Fin n → Ql l) ∈ Submodule.span (Ql l) {e₀} := h ▸ Submodule.mem_top
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 t
    have := congrFun hc ⟨1, hn⟩
    simp [e₀] at this

lemma hasCharacterDecomposition_rank_zero (H : Subgroup G) (r : Rep 0 (Ql l)) : Ch H r :=
  ⟨fun i => i.elim0, fun i => i.elim0, fun g _ => by simp [Matrix.charpoly_isEmpty]⟩

lemma hasCharacterDecomposition_rank_one {H : Subgroup G} {r : Rep 1 (Ql l)} (hr : IsHom H r) (hc : ContinuousOn (fun g => (r g).val) H) :
    Ch H r := by
  refine ⟨fun _ g => Matrix.GeneralLinearGroup.det (r g), fun _ => ⟨fun a ha b hb => by
      show Matrix.GeneralLinearGroup.det (r (a * b)) = _
      rw [hr a ha b hb, map_mul], ?_⟩,
    fun g _ => ?_⟩
  · exact ((continuous_id.matrix_det).comp_continuousOn hc).congr fun g _ => by simp
  · simp [Matrix.charpoly]

lemma hasCharacterDecomposition_of_charpoly_eq_mul {H : Subgroup G} {n₁ n₂ : ℕ} {r : Rep n (Ql l)} {r₁ : Rep n₁ (Ql l)} {r₂ : Rep n₂ (Ql l)} (h1 : Ch H r₁)
    (h2 : Ch H r₂) (hs : n₁ + n₂ = n)
    (hp : ∀ g ∈ H, (r g).val.charpoly = (r₁ g).val.charpoly * (r₂ g).val.charpoly) : Ch H r := by
  subst hs
  obtain ⟨χ₁, a₁, b₁⟩ := h1
  obtain ⟨χ₂, a₂, b₂⟩ := h2
  refine ⟨fun i => Fin.addCases (motive := fun _ => G → (Ql l)ˣ) χ₁ χ₂ i, fun i => ?_, fun g hg => ?_⟩
  · refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · simpa using a₁ i
    · simpa using a₂ i
  · rw [hp g hg, b₁ g hg, b₂ g hg, Fin.prod_univ_add]; simp

theorem tri {H H' : Subgroup G} (hle : H' ≤ H) (cm : ∀ a ∈ H, ∀ b ∈ H, a * b * a⁻¹ * b⁻¹ ∈ H') :
    ∀ (n : ℕ) (r : Rep n (Ql l)), IsHom H r → ContinuousOn (fun g => (r g).val) H →
      (∀ h ∈ H', IsNilpotent ((r h).val - 1)) → Ch H r := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro r hr hc hn
    rcases Nat.lt_or_ge n 2 with h2 | h2
    · interval_cases n
      · exact hasCharacterDecomposition_rank_zero _ _
      · exact hasCharacterDecomposition_rank_one hr hc
    · have := red hle cm hr hn h2
      unfold Irr at this
      push_neg at this
      obtain ⟨V, inv, h0, h1⟩ := this
      obtain ⟨n₁, n₂, r₁, r₂, b⟩ := blk hr hc inv h0 h1
      have s := b.sum
      have q1 := b.p1
      have q2 := b.p2
      exact hasCharacterDecomposition_of_charpoly_eq_mul (ih n₁ (by omega) r₁ b.h1 b.c1 fun h hh => (b.nil h (hle hh) (hn h hh)).1)
        (ih n₂ (by omega) r₂ b.h2 b.c2 fun h hh => (b.nil h (hle hh) (hn h hh)).2) b.sum b.cp

def HomKernelOn {M : Type} [Group M] (H : Subgroup G) (f : G → M) (hf : IsHom H f) : Subgroup G where
  carrier := {h | h ∈ H ∧ f h = 1}
  mul_mem' := fun {a b} ha hb => ⟨H.mul_mem ha.1 hb.1, by rw [hf a ha.1 b hb.1, ha.2, hb.2, one_mul]⟩
  one_mem' := ⟨H.one_mem, hom_one hf⟩
  inv_mem' := fun {a} ha => ⟨H.inv_mem ha.1, by
    have := hf a ha.1 a⁻¹ (H.inv_mem ha.1)
    rw [mul_inv_cancel, hom_one hf, ha.2, one_mul] at this
    exact this.symm⟩

lemma commutator_mem_homKernelOn {M : Type} [Group M] {H : Subgroup G} {f : G → M} (hf : IsHom H f)
    (hc : ∀ a ∈ H, ∀ b ∈ H, f a * f b = f b * f a) (a) (ha : a ∈ H) (b) (hb : b ∈ H) :
    a * b * a⁻¹ * b⁻¹ ∈ HomKernelOn H f hf := by
  have ia : ∀ x ∈ H, f x⁻¹ = (f x)⁻¹ := fun x hx => by
    have := hf x hx x⁻¹ (H.inv_mem hx)
    rw [mul_inv_cancel, hom_one hf] at this
    exact (inv_eq_of_mul_eq_one_right this.symm).symm
  have ia' := H.inv_mem ha
  have ib' := H.inv_mem hb
  refine ⟨H.mul_mem (H.mul_mem (H.mul_mem ha hb) ia') ib', ?_⟩
  rw [hf _ (H.mul_mem (H.mul_mem ha hb) ia') _ ib', hf _ (H.mul_mem ha hb) _ ia', hf a ha b hb, ia a ha, ia b hb,
    hc a ha b hb]
  group

end AbelianSurfaceModularity.RepresentationJordanHolderBlocks
end
end
section
open CharactersWithLocalConditions AutomorphyLiftingStatement Polynomial Module
open scoped Matrix
noncomputable section
set_option linter.unusedSectionVars false
namespace AbelianSurfaceModularity.RepresentationJordanHolderBlocks
variable {l n m : ℕ} [Fact l.Prime]

lemma hasCharacterDecomposition_of_unipotent_imp {N : Fld} {H : Subgroup G} (hle : Gal N ≤ H) {r : Rep n (Ql l)} {χ : Fin n → G → (Ql l)ˣ}
    (hχ : ∀ i, IsHom (Gal N) (χ i)) (hp : ∀ g ∈ Gal N, (r g).val.charpoly = ∏ i, (X - C (χ i g : Ql l)))
    {r' : Rep m (Ql l)} (h : IsHom H r') (c : ContinuousOn (fun g => (r' g).val) H)
    (hn : ∀ g ∈ H, IsNilpotent ((r g).val - 1) → IsNilpotent ((r' g).val - 1)) : Ch (Gal N) r' := by
  let f : G → (Fin n → (Ql l)ˣ) := fun g i => χ i g
  have hf : IsHom (Gal N) f := fun a ha b hb => funext fun i => hχ i a ha b hb
  refine tri (H' := HomKernelOn (Gal N) f hf) (fun h hh => hh.1) (commutator_mem_homKernelOn hf fun a _ b _ => mul_comm _ _) m r'
    (fun a ha b hb => h a (hle ha) b (hle hb)) (c.mono hle) fun g hg => hn g (hle hg.1) ?_
  have e : ∏ i, (X - C (χ i g : Ql l)) = (X - 1) ^ n := by
    have : ∀ i, (χ i g : Ql l) = 1 := fun i => by
      have := congrFun hg.2 i
      simp only [f] at this
      rw [this]; rfl
    simp [this]
  have := Matrix.aeval_self_charpoly (r g).val
  rw [hp g hg.1, e] at this
  exact ⟨n, by simpa using this⟩

lemma mono_hom {M : Type} [Monoid M] {H H' : Subgroup G} (h : H' ≤ H) {f : G → M} (hf : IsHom H f) : IsHom H' f :=
  fun a ha b hb => hf a (h ha) b (h hb)

end AbelianSurfaceModularity.RepresentationJordanHolderBlocks
open AbelianSurfaceModularity.RepresentationJordanHolderBlocks

theorem AbelianSurfaceModularity.jh : AbelianSurfaceModularity.T.JordanHolderCharpoly := fun l n _ k r hR _ => by
  by_cases hI : Irr (Gal k) r
  · exact Or.inl hI
  right
  unfold Irr at hI
  push_neg at hI
  obtain ⟨V, inv, h0, h1⟩ := hI
  obtain ⟨n₁, n₂, r₁, r₂, b⟩ := blk hR.hom hR.cont inv h0 h1
  obtain ⟨B, hB⟩ := hR.fin
  refine ⟨n₁, n₂, r₁, r₂, b.p1, b.p2, b.sum, ⟨b.h1, b.c1, B, fun P hP off g hg => (b.one g hg.2 (hB P hP off g hg)).1⟩,
    ⟨b.h2, b.c2, B, fun P hP off g hg => (b.one g hg.2 (hB P hP off g hg)).2⟩, b.cp, ?_⟩
  rintro ⟨N, χ, kN, fd, hχ, hp⟩
  have hle := Gal_anti kN
  obtain ⟨χ₁, a₁, c₁⟩ := hasCharacterDecomposition_of_unipotent_imp hle (fun i => (hχ i).1) hp b.h1 b.c1 fun g hg h => (b.nil g hg h).1
  obtain ⟨χ₂, a₂, c₂⟩ := hasCharacterDecomposition_of_unipotent_imp hle (fun i => (hχ i).1) hp b.h2 b.c2 fun g hg h => (b.nil g hg h).2
  exact ⟨⟨N, χ₁, kN, fd, a₁, c₁⟩, ⟨N, χ₂, kN, fd, a₂, c₂⟩⟩

lemma AbelianSurfaceModularity.RepresentationJordanHolderBlocks.vanish {l : ℕ} [Fact l.Prime] {k' K : Fld} {r : Rep 2 (Ql l)} {B : Finset ℕ} (hk : FiniteDimensional ℚ k')
    (hc : ContinuousOn (fun g => (r g).val) (Gal k'))
    (hfr : ∀ P : Ideal Zb, P.IsMaximal → Off B P → ¬ loc k' P ≤ Gal K → ∀ φ, IsFrob k' P φ → (r φ).val.trace = 0)
    {g : G} (hg : g ∈ Gal k') (hn : g ∉ Gal K) : (r g).val.trace = 0 := by
  have c0 : Continuous fun x : Gal k' => (r x.1).val := continuousOn_iff_continuous_domRestrict.1 hc
  have c : Continuous fun x : Gal k' => (r (x⁻¹ : Gal k').1).val := c0.comp continuous_inv
  have hZ : IsClosed {x : Gal k' | (x⁻¹ : Gal k').1 ∈ Gal K ∨ (r (x⁻¹ : Gal k').1).val.trace = 0} :=
    IsClosed.union ((isClosed_Gal K).preimage (continuous_subtype_val.comp continuous_inv))
      (isClosed_eq c.matrix_trace continuous_const)
  have all := EllipticTateModule.ImaginaryQuadraticHeckeChar.mem_of_isClosed_of_frobenius_inv_mem (WeilDeligneTheory.chebotarev ClassFieldsTheory.chebotarev_holds₂) (B.filter Nat.Prime) (by simp +contextual) hZ
    (fun P hP off φ hφ => by
      simp only [Set.mem_ofPred_eq, inv_inv]
      by_cases h : loc k' P ≤ Gal K
      · exact Or.inl (h ⟨(haveI := hP; EtaleCohomologyTheory.Frob.frob_mem_dec hφ), φ.2⟩)
      · exact Or.inr (hfr P hP (fun p hp hpp => off p (by simp [hp, hpp])) h φ hφ)) (⟨g, hg⟩ : Gal k')⁻¹
  simp only [Set.mem_ofPred_eq, inv_inv] at all
  exact all.resolve_left hn

theorem AbelianSurfaceModularity.pac : AbelianSurfaceModularity.T.PotentiallyAbelianCriterion := fun l n _ k r hR fk => by
  refine ⟨?_, ?_⟩
  · rintro ⟨N, fN, hc⟩
    have e : Gal (N ⊔ k) = Gal N ⊓ Gal k := IntermediateField.fixingSubgroup_sup
    have hf : IsHom (Gal (N ⊔ k)) r := mono_hom (Gal_anti le_sup_right) hR.hom
    obtain ⟨χ, a, b⟩ := tri (H' := HomKernelOn (Gal (N ⊔ k)) r hf) (fun h hh => hh.1)
      (commutator_mem_homKernelOn hf fun x hx y hy => hc x (e ▸ hx) y (e ▸ hy)) n r hf (hR.cont.mono (Gal_anti le_sup_right))
      fun h hh => by simp [hh.2]
    exact ⟨N ⊔ k, χ, le_sup_right, inferInstance, a, b⟩
  · rintro rfl k' K B kk hq hfr
    have fK := hq.fd
    have fk' : FiniteDimensional ℚ k' := FiniteDimensional.of_injective (IntermediateField.inclusion hq.le).toLinearMap
      (IntermediateField.inclusion hq.le).toRingHom.injective
    have l1 : Gal k' ≤ Gal k := Gal_anti kk
    have l2 : Gal K ≤ Gal k' := Gal_anti hq.le
    have h' := mono_hom l1 hR.hom
    by_cases hI : Irr (Gal K) r
    · exfalso
      obtain ⟨c, cm, cn⟩ := hq.ne
      have sp := burnside (by norm_num) (mono_hom l2 h') hI
      have tr : ∀ a, ((r c).val * a).trace = 0 := fun a => by
        have ha : a ∈ Submodule.span (Ql l) ((fun g => (r g).val) '' (Gal K : Set G)) := sp ▸ Submodule.mem_top
        induction ha using Submodule.span_induction with
        | mem x hx =>
          obtain ⟨g, hg, rfl⟩ := hx
          rw [← Units.val_mul, ← h' c cm g (l2 hg)]
          exact vanish fk' (hR.cont.mono l1) hfr (Subgroup.mul_mem _ cm (l2 hg)) fun h => cn (by simpa using (Gal K).mul_mem h ((Gal K).inv_mem hg))
        | zero => simp
        | add x y _ _ hx hy => rw [mul_add, Matrix.trace_add, hx, hy, add_zero]
        | smul z x _ hx => rw [Matrix.mul_smul, Matrix.trace_smul, hx, smul_zero]
      refine (r c).ne_zero (Matrix.ext fun i j => ?_)
      have := tr (Matrix.single j i 1)
      revert this
      fin_cases i <;> fin_cases j <;> simp [Matrix.trace, Matrix.mul_apply, Matrix.single_apply, Fin.sum_univ_two]
    · unfold Irr at hI
      push_neg at hI
      obtain ⟨V, inv, h0, h1⟩ := hI
      have hK := mono_hom l2 h'
      have cK := (hR.cont.mono l1).mono l2
      obtain ⟨n₁, n₂, r₁, r₂, b⟩ := blk hK cK inv h0 h1
      have s := b.sum
      have q1 := b.p1
      have q2 := b.p2
      obtain rfl : n₁ = 1 := by omega
      obtain rfl : n₂ = 1 := by omega
      obtain ⟨χ, a, c⟩ := hasCharacterDecomposition_of_charpoly_eq_mul (hasCharacterDecomposition_rank_one b.h1 b.c1) (hasCharacterDecomposition_rank_one b.h2 b.c2) b.sum b.cp
      exact ⟨K, χ, kk.trans hq.le, fK, a, c⟩
end
end
section
open CharactersWithLocalConditions AutomorphyLiftingStatement Polynomial
open EllipticTateModule (ez SplC normOfPlaceUnder)
open scoped Classical Matrix Pointwise
noncomputable section
namespace AbelianSurfaceModularity.OrdinaryDistinguishedPrimeSearch
variable {S : Sys}

abbrev rr (S : Sys) (g : G) : M4 ℤ_[13] := (S.ρ 13 g).val
abbrev e13 (g : G) : ℤ_[13] := (ez 13 g : ℤ_[13])

lemma ez_pow_eq_pow (p : ℕ) [Fact p.Prime] (g : G) (n : ℕ) : ez p (g ^ n) = ez p g ^ n :=
  map_pow (MonoidHom.mk' (ez p) fun a b => map_mul (cyclotomicCharacter Qb p) a.toRingEquiv b.toRingEquiv) g n
lemma rho_pow (hS : S.SystemConsequences) (g : G) (n : ℕ) : S.ρ 13 (g ^ n) = S.ρ 13 g ^ n :=
  map_pow (MonoidHom.mk' (S.ρ 13) fun a b => hS.hom 13 a trivial b trivial) g n
lemma rho_inv (hS : S.SystemConsequences) (g : G) : S.ρ 13 g⁻¹ = (S.ρ 13 g)⁻¹ :=
  map_inv (MonoidHom.mk' (S.ρ 13) fun a b => hS.hom 13 a trivial b trivial) g

lemma c1r (hS : S.SystemConsequences) (g : G) : (rr S g).charpoly.coeff 1 = e13 g * (rr S g).charpoly.coeff 3 := by
  have m : rr S g * rr S g⁻¹ = 1 := by
    rw [rr, rr, rho_inv hS]; exact congrArg Units.val (mul_inv_cancel (S.ρ 13 g))
  rw [cf1 _ _ m, cf3, hS.det 13, hS.dual 13 g]; ring

lemma ct3 (hS : S.SystemConsequences) : Continuous fun g => (rr S g).charpoly.coeff 3 := by
  simp only [cf3]; exact (hS.cts 13).matrix_trace.neg
lemma cf2 (hS : S.SystemConsequences) (g : G) : (rr S g).charpoly.coeff 2 =
    (1 - rr S g).det - 1 - (rr S g).charpoly.coeff 3 - e13 g * (rr S g).charpoly.coeff 3 - e13 g ^ 2 := by
  have := ev1 (rr S g)
  rw [c1r hS, cf0, hS.det 13] at this
  rw [this]; ring
lemma ct2 (hS : S.SystemConsequences) : Continuous fun g => (rr S g).charpoly.coeff 2 := by
  simp only [cf2 hS]
  have e : Continuous e13 := EllipticTateModule.InertiaCyclotomicReciprocity.continuous_ez
  have t := ct3 hS
  exact ((((continuous_const.sub (hS.cts 13)).matrix_det.sub continuous_const).sub t).sub (e.mul t)).sub (e.pow 2)

lemma opn (hS : S.SystemConsequences) : IsOpen {g | Gd (rr S g) (e13 g)} := by
  have e : Continuous e13 := EllipticTateModule.InertiaCyclotomicReciprocity.continuous_ez
  have t3 := ct3 hS
  have t2 := ct2 hS
  have : {g | Gd (rr S g) (e13 g)} = ⋂ j ∈ Finset.Icc (-7 : ℤ) 7, {g | (j ≠ 6 → (rr S g).charpoly.coeff 2 - j * e13 g ≠ 0) ∧
      1 + (rr S g).charpoly.coeff 3 + (rr S g).charpoly.coeff 2 - j * e13 g ≠ 0 ∧
      1 - (rr S g).charpoly.coeff 3 + (rr S g).charpoly.coeff 2 - j * e13 g ≠ 0} := by
    ext g; simp only [Set.mem_setOf_eq, Set.mem_iInter, Finset.mem_Icc, Gd, and_imp]
  rw [this]
  refine isOpen_biInter_finset fun j _ => ?_
  have o : ∀ f : G → ℤ_[13], Continuous f → IsOpen {g | f g ≠ 0} := fun f hf => isOpen_ne_fun hf continuous_const
  have jc : Continuous fun g => (j : ℤ_[13]) * e13 g := continuous_const.mul e
  refine IsOpen.and ?_ (IsOpen.and (o _ (((continuous_const.add t3).add t2).sub jc)) (o _ (((continuous_const.sub t3).add t2).sub jc)))
  by_cases h : j = 6
  · simp [h]
  · simpa [h] using o _ (t2.sub jc)

lemma n13 {q : ℕ} (qp : q.Prime) (q1 : (q : ZMod (13 ^ 2)) = 1) : ¬ 13 ∣ q := fun d => by
  have := (Nat.prime_dvd_prime_iff_eq (by norm_num) qp).1 d
  subst this
  exact absurd q1 (by decide)

theorem pt (hS : S.SystemConsequences) {N' : Fld} (h2 : ∀ g ∈ Gal N', ∀ i j, ((13 : ℕ) : ℤ_[13]) ^ 2 ∣ ((S.ρ 13 g).val - 1) i j)
    {q n : ℕ} (qp : q.Prime) (q1 : (q : ZMod (13 ^ 2)) = 1) {P : Ideal Zb} (hP : P.IsMaximal) (hqP : (q : Zb) ∈ P)
    {σ : G} (hσ : IsFrob ⊥ P σ) (n0 : n ≠ 0) (hn : σ ^ n ∈ Gal N') :
    ∃ m, m ≠ 0 ∧ σ ^ m ∈ Gal N' ∧ Gd (rr S (σ ^ m)) (e13 (σ ^ m)) := by
  have nq := n13 qp q1
  have c13 : ((13 : ℕ) : Zb) ∉ P := fun c => by
    have h : q ∣ 13 := by exact_mod_cast (int_mem qp hP hqP 13).1 (by exact_mod_cast c)
    exact nq ((Nat.prime_dvd_prime_iff_eq qp (by norm_num)).1 h ▸ dvd_rfl)
  set r := padicValNat 13 (q ^ n - 1) with hr
  have hM : IsOneModThirteenPow 2 (rr S (σ ^ n)) := by
    choose A hA using h2 _ hn
    refine ⟨Matrix.of A, eq_add_of_sub_eq' ?_⟩
    ext i j; simpa using hA i j
  obtain ⟨A, hA⟩ := hM.pows r
  have hA' : rr S (σ ^ (n * 13 ^ r)) = 1 + ((13 : ℤ_[13]) ^ (r + 2)) • A := by
    rw [← hA, pow_mul, rr, rho_pow hS, Units.val_pow_eq_pow_val]
  have ee : e13 (σ ^ (n * 13 ^ r)) = ((q ^ (n * 13 ^ r) : ℕ) : ℤ_[13]) := by
    have := TotallyRealModularity.ResidualImagePowerSums.ez_eq_qP_of_isFrob (l := 13) inferInstance hP c13 hσ
    rw [e13, ez_pow_eq_pow, Units.val_pow_eq_pow_val, this]
    have : normOfPlaceUnder ⊥ P = q := card_bot qp hP hqP
    rw [this]; simp
  have q1' : 1 ≤ q ^ n := Nat.one_le_pow _ _ qp.pos
  have qn1 : 1 < q ^ n := Nat.one_lt_pow n0 qp.one_lt
  have dv : 13 ∣ q ^ n - 1 := by
    have : ((q ^ n - 1 : ℕ) : ZMod (13 ^ 2)) = 0 := by rw [Nat.cast_sub q1']; simp [q1]
    exact (dvd_pow_self 13 two_ne_zero).trans ((ZMod.natCast_eq_zero_iff _ _).1 this)
  have lte := padicValNat.pow_sub_pow (p := 13) (x := q ^ n) (y := 1) (by decide) qn1 dv
    (fun c => nq ((by norm_num : Nat.Prime 13).dvd_of_dvd_pow c)) (n := 13 ^ r) (by positivity)
  rw [one_pow, ← pow_mul, padicValNat.prime_pow, ← hr] at lte
  refine ⟨n * 13 ^ r, by positivity, by rw [pow_mul]; exact pow_mem hn _, ?_⟩
  rw [hA']
  refine good A (r + 2) _ (by omega) ?_ ?_ (Units.isUnit _) ?_ ?_
  · rw [← hA']; exact hS.det 13 _
  · rw [← hA']; exact c1r hS _
  · rw [ee, map_natCast]; simp [q1]
  · intro d
    rw [ee] at d
    have E1 : 1 ≤ q ^ (n * 13 ^ r) := Nat.one_le_pow _ _ qp.pos
    have E2 : q ^ (n * 13 ^ r) - 1 ≠ 0 := by
      have : 1 < q ^ (n * 13 ^ r) := Nat.one_lt_pow (by positivity) qp.one_lt
      omega
    have d' : (((13 : ℕ) : ℤ_[13])) ^ ((r + 2) * 2) ∣ (((q ^ (n * 13 ^ r) : ℕ) - 1 : ℤ) : ℤ_[13]) := by
      rw [pow_mul]; push_cast; push_cast at d; exact d
    have d2 := (PadicInt.pow_p_dvd_int_iff _ _).1 d'
    have d3 : 13 ^ ((r + 2) * 2) ∣ q ^ (n * 13 ^ r) - 1 := by
      zify [E1]; exact_mod_cast d2
    have := (padicValNat_dvd_iff_le E2).1 d3
    omega
end AbelianSurfaceModularity.OrdinaryDistinguishedPrimeSearch
end
end
section
open CharactersWithLocalConditions AutomorphyLiftingStatement Polynomial
open EllipticTateModule (ez SplC normOfPlaceUnder)
open scoped Classical Matrix Pointwise Topology
noncomputable section
namespace AbelianSurfaceModularity.OrdinaryDistinguishedPrimeSearch
variable {S : Sys}

lemma ev (Q : ℤ[X]) (hm : Q.Monic) (hd : Q.natDegree = 4) (x : ℤ) :
    Q.eval x = x ^ 4 + Q.coeff 3 * x ^ 3 + Q.coeff 2 * x ^ 2 + Q.coeff 1 * x + Q.coeff 0 := by
  have m := hm.coeff_natDegree
  rw [eval_eq_sum_range, hd]
  rw [hd] at m
  simp [Finset.sum_range_succ, m]
  ring

lemma not_dvd_coeff_two_and_not_dvd_eval_mul {l : ℕ} {Q : ℤ[X]} (lp : l.Prime) (l16 : 16 < l) (hm : Q.Monic) (hd : Q.natDegree = 4) (hP : Pure l Q)
    (h0 : Q.coeff 0 = (l : ℤ) ^ 2) (h1 : Q.coeff 1 = l * Q.coeff 3)
    (W : ∀ j : ℤ, -7 ≤ j → j ≤ 7 → (j ≠ 6 → ((Q.coeff 2 : ℤ) : ℤ_[13]) - j * l ≠ 0) ∧
      1 + ((Q.coeff 3 : ℤ) : ℤ_[13]) + ((Q.coeff 2 : ℤ) : ℤ_[13]) - j * l ≠ 0 ∧
      1 - ((Q.coeff 3 : ℤ) : ℤ_[13]) + ((Q.coeff 2 : ℤ) : ℤ_[13]) - j * l ≠ 0) :
    ¬ (l : ℤ) ∣ Q.coeff 2 ∧ ¬ (l : ℤ) ∣ Q.eval 1 * Q.eval (-1) := by
  refine ⟨fun dv => ?_, fun dv => ?_⟩
  · obtain ⟨j, j0, j1, j6, e⟩ := coeff_two_eq_small_mul_of_dvd lp l16 hm hd hP h0 h1 dv
    exact (W j j0 j1).1 j6 (by rw [e]; push_cast; ring)
  · rw [ev _ hm hd, ev _ hm hd, h0, h1] at dv
    rcases (Nat.prime_iff_prime_int.1 lp).dvd_or_dvd dv with ⟨t, ht⟩ | ⟨t, ht⟩
    · obtain ⟨j, j0, j1, e⟩ := disj l16 hm hd hP 1 _ (.inl rfl) rfl ⟨t - Q.coeff 3 - l, by linear_combination ht⟩
      refine (W j j0 j1).2.1 ?_
      have := congrArg (Int.cast : ℤ → ℤ_[13]) e
      push_cast at this
      linear_combination this
    · obtain ⟨j, j0, j1, e⟩ := disj l16 hm hd hP (-1) _ (.inr rfl) rfl ⟨t + Q.coeff 3 - l, by linear_combination ht⟩
      refine (W j j0 j1).2.2 ?_
      have := congrArg (Int.cast : ℤ → ℤ_[13]) e
      push_cast at this
      linear_combination this

lemma same (hS : S.SystemConsequences) {l : ℕ} (lp : l.Prime) {P P' : Ideal Zb} (hP : P.IsMaximal) (hP' : P'.IsMaximal)
    (lP : (l : Zb) ∈ P) (h' : (l : Zb) ∈ P') {φ : G} (f : IsFrob ⊥ P φ)
    (o : Off S.B P) (o' : Off S.B P') (c : ((13 : ℕ) : Zb) ∉ P) (c' : ((13 : ℕ) : Zb) ∉ P') : S.Q P' = S.Q P := by
  obtain ⟨g, rfl⟩ := same_bot lp hP hP' lP h'
  have f' := ClassFieldsTheory.A.frob_conj f (Gal_bot g⁻¹)
  rw [inv_inv] at f'
  have e := (hS.frob 13 _ hP' o' c').2 _ f'
  have fr := (hS.frob 13 P hP o c).2 φ f
  apply Polynomial.map_injective (Int.castRingHom ℤ_[13]) (RingHom.injective_int _)
  rw [← e, ← fr, hS.hom 13 _ trivial _ trivial, hS.hom 13 _ trivial _ trivial, rho_inv hS, Units.val_mul, Units.val_mul,
    Matrix.coe_units_inv, Matrix.charpoly_units_conj]

theorem ordinary_and_distinguished (hS : S.SystemConsequences) {l : ℕ} (lp : l.Prime) (l16 : 16 < l) (lB : l ∉ S.B) {P : Ideal Zb} (hP : P.IsMaximal)
    (lP : (l : Zb) ∈ P) {φ : G} (f : IsFrob ⊥ P φ) (W : Gd (rr S φ) (e13 φ)) : S.Ord l ∧ S.IsDistinguishedAt₂ l := by
  have off : ∀ P' : Ideal Zb, P'.IsMaximal → (l : Zb) ∈ P' → Off S.B P' := fun P' hP' h' p hp pp c => by
    have d : l ∣ p := by exact_mod_cast (int_mem lp hP' h' p).1 (by exact_mod_cast c)
    exact lB ((Nat.prime_dvd_prime_iff_eq lp pp).1 d ▸ hp)
  have c13 : ∀ P' : Ideal Zb, P'.IsMaximal → (l : Zb) ∈ P' → ((13 : ℕ) : Zb) ∉ P' := fun P' hP' h' c => by
    have d : l ∣ 13 := by exact_mod_cast (int_mem lp hP' h' 13).1 (by exact_mod_cast c)
    have := Nat.le_of_dvd (by norm_num) d
    omega
  have fr := (hS.frob 13 P hP (off P hP lP) (c13 P hP lP)).2 φ f
  have sm : ∀ P' : Ideal Zb, P'.IsMaximal → (l : Zb) ∈ P' → S.Q P' = S.Q P := fun P' hP' h' =>
    same hS lp hP hP' lP h' f (off P hP lP) (off P' hP' h') (c13 P hP lP) (c13 P' hP' h')
  obtain ⟨hm, hd, hPu, h0⟩ := hS.pol P hP (off P hP lP)
  have ql : normOfPlaceUnder ⊥ P = l := card_bot lp hP lP
  rw [ql] at hPu h0
  have ce : ∀ i, (rr S φ).charpoly.coeff i = ((S.Q P).coeff i : ℤ_[13]) := fun i => by
    rw [rr, fr, coeff_map]; rfl
  have ee : e13 φ = l := by rw [e13, TotallyRealModularity.ResidualImagePowerSums.ez_eq_qP_of_isFrob inferInstance hP (c13 P hP lP) f, ql]
  have h1 : (S.Q P).coeff 1 = l * (S.Q P).coeff 3 := by
    have := c1r hS φ
    rw [ce, ce, ee] at this
    exact_mod_cast this
  have := not_dvd_coeff_two_and_not_dvd_eval_mul lp l16 hm hd hPu h0 h1 (by simpa only [Gd, ce, ee] using W)
  exact ⟨⟨lB, fun P' hP' h' => sm P' hP' h' ▸ this.1⟩, fun P' hP' h' => sm P' hP' h' ▸ this.2⟩

theorem ordinaryDistinguishedPrimes_of_chebotarev (hc : Chebotarev) : T.OrdinaryDistinguishedPrimes := by
  intro S N B hS hN
  have := nf (⊥ : Fld)
  obtain ⟨N₀, fN₀, h₀⟩ := hS.cont 13 2
  have := fd_sup hN fN₀
  obtain ⟨N', f', hle, nN⟩ := exists_normal (N ⊔ N₀)
  obtain ⟨q, hq1, qp, qm⟩ := Nat.forall_exists_prime_gt_and_eq_mod (q := 13 ^ 2) (a := 1) isUnit_one (B.sup id + 1)
  have qB : ∀ p ∈ B, p < q := fun p hp => by have := Finset.le_sup (f := id) hp; simp at this; omega
  obtain ⟨P, hP, hqP⟩ := exists_over qp
  obtain ⟨σ, hσ⟩ := exists_frob ⊥ P
  have : (Gal N').Normal := ⟨fun x hx g => nN g x hx⟩
  have : Finite (G ⧸ Gal N') := Subgroup.quotient_finite_of_isOpen _ (isOpen_Gal N')
  have : (Gal N').FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  obtain ⟨n, n0, gN, W⟩ := pt hS (fun g hg i j => h₀ g (Gal_anti (le_sup_right.trans hle) hg) i j) qp qm hP hqP hσ
    Subgroup.FiniteIndex.index_ne_zero (Subgroup.pow_index_mem _ σ)
  refine ⟨q ^ n, fun b => ?_⟩
  set Mc := ∏ p ∈ B.filter Nat.Prime, p ^ q ^ n
  have M0 : 0 < Mc := Finset.prod_pos fun p hp => pow_pos (Finset.mem_filter.1 hp).2.pos _
  have := f'; have fc := fd_cyc M0
  have c : ContinuousAt (fun x : G => σ ^ n * x) 1 := by fun_prop
  obtain ⟨N₃, hN₃, hs⟩ := (krullTopology_mem_nhds_one_iff ℚ Qb _).1
    (c.tendsto (by rw [mul_one]; exact (opn hS).mem_nhds W))
  have := fd_sup (fd_sup f' fc) hN₃
  obtain ⟨Ω, fΩ, hΩ, nΩ⟩ := exists_normal (N' ⊔ cyc Mc ⊔ N₃)
  obtain ⟨P₂, hP₂, o, tu, φ, f1, f2⟩ := hc ⊥ Ω fΩ (IsGaloisOverRat₂.over nΩ bot_le) (σ ^ n) (Gal_bot _)
    ((Finset.range (b + S.B.sup id + 17) ∪ B).filter Nat.Prime) (by simp)
  obtain ⟨l, lp, lP⟩ := exists_prime_under P₂
  have lgt : b + S.B.sup id + 17 ≤ l := by_contra fun c => o l (by simp [lp]; omega) lP
  have lB : ∀ p ∈ B, p.Prime → p ≠ l := fun p hp pp e => o l (by simp [pp, ← e, hp]) lP
  have hN' : Gal Ω ≤ Gal N' := Gal_anti (le_sup_left.trans (le_sup_left.trans hΩ))
  have hφ : φ ∈ Gal N' := by simpa using mul_mem gN (inv_mem (hN' f2))
  have hW : Gd (rr S φ) (e13 φ) := by
    have := hs (Gal_anti (le_sup_right.trans hΩ) (inv_mem f2))
    rwa [Set.mem_preimage, show σ ^ n * (φ⁻¹ * σ ^ n)⁻¹ = φ by group] at this
  have lS : l ∉ S.B := fun c => by have := Finset.le_sup (f := id) c; simp at this; omega
  have od := ordinary_and_distinguished hS lp (by omega) lS hP₂ lP f1 hW
  refine ⟨l, lp, by omega, fun P' hP' h' => (dec_all nN lp hP₂ lP (dec_le f' hP₂ (fun g hg => hN' (tu ⟨hg, Gal_bot g⟩)) f1 hφ)
    P' hP' h').trans (Gal_anti (le_sup_left.trans hle)), fun p hp pp d => ?_, od.1, od.2⟩
  have : NeZero (p ^ q ^ n) := ⟨pow_ne_zero _ pp.ne_zero⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot Qb (p ^ q ^ n)
  have nd : ∀ r : ℕ, r.Prime → r ≠ p → ¬ r ∣ p ^ q ^ n := fun r rp ne c =>
    ne ((Nat.prime_dvd_prime_iff_eq rp pp).1 (rp.dvd_of_dvd_pow c))
  have e1 := EllipticTateModule.Se.frob_root hP₂ lp lP f1 (nd l lp (lB p hp pp).symm) hζ.pow_eq_one 1
  have e2 := EllipticTateModule.Se.frob_root hP qp hqP hσ (nd q qp (qB p hp).ne') hζ.pow_eq_one n
  have zM : ζ ∈ Ω := hΩ (le_sup_left (a := N' ⊔ cyc Mc) (le_sup_right (a := N') (IntermediateField.subset_adjoin _ _ (show ζ ^ Mc = 1 from
    hζ.pow_eq_one_iff_dvd _ |>.2 (Finset.dvd_prod_of_mem _ (Finset.mem_filter.2 ⟨hp, pp⟩))))))
  have e3 : (φ⁻¹ * σ ^ n) ζ = ζ := mem_Gal.1 f2 ζ zM
  have e5 : (σ ^ n) ζ = φ ζ := by
    have := congrArg φ e3; rwa [← AlgEquiv.mul_apply, mul_inv_cancel_left] at this
  have e4 : ζ ^ l = ζ := by
    rw [← Nat.sub_add_cancel lp.one_le, pow_succ, (hζ.pow_eq_one_iff_dvd _).2 d, one_mul]
  have e6 : ζ ^ q ^ n = ζ := by rw [← e2, e5, ← pow_one φ, e1, pow_one, e4]
  have h1 : ζ ^ (q ^ n - 1) = 1 := by
    have z0 : ζ ≠ 0 := hζ.ne_zero (pow_ne_zero _ pp.ne_zero)
    apply mul_right_cancel₀ z0
    rw [← pow_succ, Nat.sub_add_cancel (Nat.one_le_pow _ _ qp.pos), e6, one_mul]
  have := Nat.le_of_dvd (Nat.sub_pos_of_lt (Nat.one_lt_pow n0 qp.one_lt)) ((hζ.pow_eq_one_iff_dvd _).1 h1)
  have := Nat.lt_pow_self pp.one_lt (n := q ^ n)
  omega
end AbelianSurfaceModularity.OrdinaryDistinguishedPrimeSearch
end
end
section
namespace AbelianSurfaceModularity
theorem ordinaryDistinguishedPrimes_holds : T.OrdinaryDistinguishedPrimes := OrdinaryDistinguishedPrimeSearch.ordinaryDistinguishedPrimes_of_chebotarev (WeilDeligneTheory.chebotarev ClassFieldsTheory.chebotarev_holds₂)
end AbelianSurfaceModularity
end
