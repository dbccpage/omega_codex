import Gln.ArtinConjecture.SolubleLayers.LinearMethod.ZetaOperator.ThetaComparison.AbsoluteCoboundary
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.ZetaOperator.ThetaComparison.Equivariance
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.ZetaOperator.ThetaComparison.Local
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.ZetaOperator.Existence
noncomputable section
open Matrix
namespace ArtinSoluble.L.Op.ThetaComparison
set_option linter.unusedSectionVars false
open Loc
open C.Rec (Pole M)
open Z.K (cob push)
open ArtinGalois.Z (FiniteAdeles₈ FiniteAdelicGeneralLinear₂ iK)
open ArtinSoluble.L.Op.Ker (Data)
variable {p : ℕ} [Fact p.Prime] {𝔈 : Curve p} {k : Type} [Field k] [NumberField k] {Q : Quad p k 𝔈}
  {K : IntermediateField ℚ Qb} [NumberField K] [Algebra k K] {P : Type} [Fintype P] [DecidableEq P] {𝒦 : P → PField p}
  [∀ v, FiniteDimensional ℚ_[p] (𝒦 v)] {F : ∀ v, Model 𝔈 (𝒦 v)} {N : ℕ} {𝔭 : Periods Q} {X : Frame Q K 𝒦} (Z : Zeta F N 𝔭 X) (s : Bool)
  {𝒱 : Weight N} {w : AllEmbeddings 𝒦 → ℤ}

variable (𝒦) in
def tp : Finset (AllEmbeddings 𝒦) := {σ | side σ.2 = s}

theorem mem_embeddingsOfSide {σ : AllEmbeddings 𝒦} : σ ∈ tp 𝒦 s ↔ side σ.2 = s := by simp [tp]

variable (F) in
def ot : (Σ v, Fin (F v).a) ≃ tp 𝒦 s := .ofBijective (fun i => ⟨⟨i.1, (F i.1).emb (s, i.2)⟩, by simp [mem_embeddingsOfSide]⟩) <| by
  refine ⟨fun ⟨v, i⟩ ⟨v', i'⟩ h => ?_, fun ⟨⟨v, σ⟩, h⟩ => ?_⟩
  · obtain rfl : v = v' := congrArg (·.1.1) h
    simpa using h
  · obtain ⟨⟨t, i⟩, rfl⟩ := (F v).emb.surjective σ
    obtain rfl : t = s := by simpa [mem_embeddingsOfSide] using h
    exact ⟨⟨v, i⟩, rfl⟩

variable (F N) in
def oo : Idx F N ≃ tp 𝒦 s × Fin N × Fin N :=
  Equiv.trans ⟨fun i => (⟨i.1, i.2.1⟩, i.2.2), fun i => ⟨i.1.1, i.1.2, i.2⟩, fun _ => rfl, fun _ => rfl⟩ ((ot F s).prodCongr (.refl _))

variable (F) in
theorem sum_embeddingsOfSide (f : AllEmbeddings 𝒦 → ℤ) : ∑ σ ∈ tp 𝒦 s, f σ = ∑ v, ∑ i, f ⟨v, (F v).emb (s, i)⟩ := by
  rw [← Finset.sum_coe_sort, ← (ot F s).sum_comp, Fintype.sum_sigma]; rfl

def EmbeddingMatrix₄ : Matrix (Idx F N) (Idx F N) ℂ := .of fun i j => zof X.emb (tp 𝒦 s) (Z.basis j) (oo F N s i)

theorem zof_oo_eq_emb (l) (i : Idx F N) : zof X.emb (tp 𝒦 s) l (oo F N s i) = X.emb ⟨i.1, (F i.1).emb (s, i.2.1)⟩ (l i.2.2.1 i.2.2.2) := rfl

theorem Em_mulVec (l) : EmbeddingMatrix₄ Z s *ᵥ Q.emb s ∘ Z.basis.equivFun l = zof X.emb (tp 𝒦 s) l ∘ oo F N s := by
  have e (σ x) : X.emb σ (algebraMap k K x) = Q.emb (side σ.2) x := RingHom.congr_fun (X.emb_comp σ) x
  ext i
  conv_rhs => rw [← Z.basis.sum_equivFun l]
  simp only [EmbeddingMatrix₄, mulVec, dotProduct, Function.comp_apply, zof_oo_eq_emb, of_apply, Matrix.sum_apply, Matrix.smul_apply, map_sum]
  exact Fintype.sum_congr _ _ fun j => by rw [Algebra.smul_def, map_mul, e, Model.side_emb, mul_comm]

theorem Em_rho (γ) : EmbeddingMatrix₄ Z s * (Z.ρ γ).val.map (Q.emb s) = (rho X.emb (tp 𝒦 s) γ).val.submatrix (oo F N s) (oo F N s) * EmbeddingMatrix₄ Z s := by
  refine ext_of_mulVec_single fun j => ?_
  rw [show Pi.single j 1 = Q.emb s ∘ Z.basis.equivFun (Z.basis j) by ext; simp [Pi.single_apply, Finsupp.single_apply, eq_comm],
    ← mulVec_mulVec, ← mulVec_mulVec, ← show Q.emb s ∘ _ = _ from funext ((Q.emb s).map_mulVec _ _), Z.ρ_eq, Em_mulVec, Em_mulVec,
    submatrix_mulVec_equiv, Function.comp_assoc, Equiv.self_comp_symm, Function.comp_id, rho_mulVec_zof]

theorem Em_map : (EmbeddingMatrix₄ Z s).map Q.ι = blockDiagonal' (fun v => (F v).jac s N) * Z.chart.map (e2 s) := by
  ext ⟨v, i⟩ j
  refine .trans ?_ (congrFun (blocks_mulVec (fun v => (F v).jac s N) (fun i => e2 s (Z.chart i j)) v) i).symm
  refine (congrArg (algebraMap _ ℂ_[p]) (X.j_emb ⟨v, (F v).emb (s, i.1)⟩ (Z.basis j i.2.1 i.2.2))).trans (((F v).sum_embIn_repr _ _).symm.trans ?_)
  rw [mulVec, dotProduct, Fintype.sum_prod_type]
  simp [Model.jac, Zeta.chart, Model.vec]

theorem isUnit_Em : IsUnit (EmbeddingMatrix₄ Z s) := by
  rw [isUnit_iff_isUnit_det, isUnit_iff_ne_zero, ← map_ne_zero Q.ι, Q.ι.map_det, RingHom.mapMatrix_apply, Em_map, det_mul, det_blocks]
  exact mul_ne_zero (Finset.prod_ne_zero_iff.2 fun v _ => (F v).det_jac_ne_zero s)
    ((isUnit_iff_isUnit_det _).1 (Z.isUnit_chart.map (e2 (p := p) s).mapMatrix)).ne_zero

include Z in
theorem nonempty : Nonempty (Idx F N) := ⟨⟨(X.emb.symm (Classical.arbitrary _)).1, 0, ⟨0, Z.pos⟩, ⟨0, Z.pos⟩⟩⟩

include Z in
theorem sum_deg : ∑ σ ∈ tp 𝒦 s, deg 𝒱 (w σ) = low K N + ∑ σ ∈ tp 𝒦 s, ∑ i, (𝒱.wt i + w σ) := by
  have h := X.card_idx.symm.trans (Fintype.card_congr (oo F N s))
  simp only [top, Fintype.card_prod, Fintype.card_coe, Fintype.card_fin] at h
  simp only [deg_eq]
  rw [low, Nat.eq_of_mul_eq_mul_left (mul_pos Z.pos Z.pos) (h.trans (mul_comm _ _)), Finset.sum_add_distrib, Finset.sum_const,
    nsmul_eq_mul', Nat.cast_mul]

variable (𝒱 w) in
structure IsEntry {d d'} (Φ : ∀ v, GL (Fin N) (𝒦 v) → ℂ) (a b : AllEmbeddings 𝒦 → 𝒱.d) (x : Data p (Idx F N) d d') : Prop where
  vec : ∃ W, 𝔈.pull Z.chart W = x.vec Q s ∧ ∀ α, W α = Op.tprod (fun v => (F v).t s 𝒱 (algHom (w ⟨v, ·⟩)) (Q.ι ∘ Φ v)) α a b
  fn : ∀ l u, x.fn (Q.e ∘ Z.basis.equivFun l) u (star (Q.emb s ∘ Z.basis.equivFun l)) = (EmbeddingMatrix₄ Z s).det⁻¹ *
    ((∏ v, ext0 (Φ v) (l.map ((X.π v).comp (algebraMap K _)))) * SymbolMatrix X.emb (tp 𝒦 s) 𝒱 w l ((u ᵥ* (EmbeddingMatrix₄ Z s)⁻¹) ∘ (oo F N s).symm) a b)

theorem isUnit_map' {R S : Type} [Field R] [Field S] (f : R →+* S) (A : Matrix (Fin N) (Fin N) R) : IsUnit (A.map f) ↔ IsUnit A := by
  simp [isUnit_iff_isUnit_det, det_map']

variable {s} {Φ : ∀ v, GL (Fin N) (𝒦 v) → ℂ}

theorem exists_entry (hw : ∀ σ i, 1 ≤ 𝒱.wt i + w σ ↔ side σ.2 = s) (hΦ : ∀ v, IsCc (Φ v)) (a b) :
    ∃ (d d' : ℕ) (x : Data p (Idx F N) d d'), d = ∑ σ ∈ tp 𝒦 s, (deg 𝒱 (w σ) - N * N) ∧ d' = ∑ σ ∈ tp 𝒦 (!s), -deg 𝒱 (w σ) ∧
      IsEntry Z s 𝒱 w Φ a b x := by
  choose d d' x hd hd' vx fx using fun v => exists_local Q (F v) (w := (w ⟨v, ·⟩)) (fun σ => hw ⟨v, σ⟩) (hΦ v) (a ⟨v, ·⟩) (b ⟨v, ·⟩)
  obtain ⟨y, vy, fy⟩ := exists_sigma Q s (fun v t => (F v).jac t N) (fun v => (F v).det_jac_ne_zero s) x
  obtain ⟨z, vz, fz⟩ := pull_vecAt Q s Z.isUnit_chart (Em_map Z) y
  refine ⟨_, _, z, by simp only [Nat.cast_sum, hd, sum_embeddingsOfSide F], by simp only [Nat.cast_sum, hd', sum_embeddingsOfSide F], ⟨_, vz, fun α => ?_⟩, fun l u => ?_⟩
  · simp only [vy, vx]; rfl
  rw [fz, fy, show star (Q.emb s ∘ Z.basis.equivFun l) = Q.emb (!s) ∘ Z.basis.equivFun l from funext fun _ => (Ker.emb_not Q s _).symm, Em_mulVec]
  obtain ⟨u', hu : u' ∘ oo F N s = _⟩ := (oo F N s).injective.surjective_comp_right (u ᵥ* (EmbeddingMatrix₄ Z s)⁻¹)
  rw [← hu, Function.comp_assoc u' _ (oo F N s).symm, Equiv.self_comp_symm, Function.comp_id]
  simp only [SymbolMatrix, Weight.tens, MonoidHom.coe_mk, OneHom.coe_mk, of_apply, Fintype.prod_sigma]
  refine congrArg _ ((Fintype.prod_congr _ _ fun v => ?_).trans Finset.prod_mul_distrib)
  rw [show (Z.chart *ᵥ Q.e ∘ Z.basis.equivFun l) ∘ Sigma.mk v = (F v).vec (l.map ((X.π v).comp (algebraMap K _))) from
    funext fun i => Z.chart_mulVec l ⟨v, i⟩, (F v).prod_sides s]
  refine (fx v _ (fun i => .of fun r c => u' (ot F s ⟨v, i⟩, c, r)) (fun i => l.map (X.emb ⟨v, (F v).emb (!s, i)⟩))
    fun h i => det_ne _ ((isUnit_map' _ l).1 h).unit).trans ?_
  simp only [mem_embeddingsOfSide, Model.side_emb, Bool.not_eq_self, dite_true, dite_false]
  rfl

theorem exists_degrees (hw : ∀ σ i, 1 ≤ 𝒱.wt i + w σ ↔ side σ.2 = s) : ∃ d d' : ℕ,
    (low K N + ∑ σ ∈ tp 𝒦 s, ∑ i, (𝒱.wt i + w σ)).toNat = d + Fintype.card (Idx F N) ∧
    (-(low K N + ∑ σ ∈ tp 𝒦 (!s), ∑ i, (𝒱.wt i + w σ))).toNat = d' ∧
    ∀ Φ : ∀ v, GL (Fin N) (𝒦 v) → ℂ, (∀ v, IsCc (Φ v)) → ∀ a b, ∃ x : Data p (Idx F N) d d', IsEntry Z s 𝒱 w Φ a b x := by
  obtain ⟨i, -⟩ := Function.ne_iff.1 𝒱.vec_ne
  obtain ⟨d, d', -, h, h', -⟩ := exists_entry Z hw (Φ := 0) (fun _ => (Ker.cc _).zero_mem) (fun _ => i) fun _ => i
  refine ⟨d, d', ?_, by rw [← sum_deg Z, ← Finset.sum_neg_distrib, ← h', Int.toNat_natCast], fun Φ hΦ a b => ?_⟩
  · rw [← sum_deg Z, Fintype.card_congr (oo F N s)]
    exact (congrArg Int.toNat (by simp [h])).trans (Int.toNat_natCast _)
  obtain ⟨n, n', x, e, e', H⟩ := exists_entry Z hw hΦ a b
  obtain rfl := Nat.cast_injective (e.trans h.symm)
  obtain rfl := Nat.cast_injective (e'.trans h'.symm)
  exact ⟨x, H⟩

variable {Z} in
theorem IsEntry.symbol_eq {d d' n a b} {x : Data p (Idx F N) d d'} (h : IsEntry Z s 𝒱 w Φ a b x) (φ : AdelicMatrix K N → ℂ)
    {ψ : Fin n → (Idx F N → k) → ℤ} {c : Fin n → ℂ} (e : ∀ l, φ ((Z.basis.equivFun.symm l).map (algebraMap K (FiniteAdeles₈ K))) = ∑ i, ψ i l • c i) :
    push (isUnit_Em Z s).unit⁻¹ (re (oo F N s) (symbol X.emb (tp 𝒦 s) 𝒱 w
      (fun l => φ (iK K N l).val * ∏ v, Φ v ((iK K N l).map (X.π v))) a b)) = ∑ i, c i • x.fr Q s (ψ i) := by
  obtain ⟨i₀⟩ := nonempty Z
  have : Nonempty (tp 𝒦 s) := ⟨(oo F N s i₀).1⟩
  ext z u
  simp only [push, re, LinearMap.coe_mk, AddHom.coe_mk, inv_inv, coe_units_inv, IsUnit.unit_spec, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  obtain n | ⟨l, rfl⟩ := em' (∃ l, Q.emb s ∘ l = z)
  · rw [symbol_zero _ _ _ fun l k => n ⟨Z.basis.equivFun l.val, mulVec_injective_of_isUnit (isUnit_Em Z s) (by
      rw [Em_mulVec, ← k, Function.comp_assoc, Equiv.symm_comp_self, Function.comp_id])⟩]
    simp [Data.fr_eq_zero Q s _ _ n]
  simp only [zsmul_eq_mul'] at e
  simp only [Data.fr_apply, ← mul_assoc, ← Finset.sum_mul, ← e]
  obtain ⟨l, rfl⟩ := Z.basis.equivFun.surjective l
  rw [h.fn, Em_mulVec, Function.comp_assoc, Equiv.self_comp_symm, Function.comp_id, LinearEquiv.symm_apply_apply]
  obtain n | ⟨l, rfl⟩ := em' (IsUnit l)
  · rw [symbol_zero _ _ _ fun g k => n ⟨g, rationalCoord_injective k.symm⟩,
      Finset.prod_eq_zero (Finset.mem_univ i₀.1) (by exact LocalModelProperties.extendByZeroFromUnits_of_not_isUnit _ (mt (isUnit_map' _ l).1 n))]
    simp
  · have k (v) : ext0 (Φ v) (l.val.map ((X.π v).comp (algebraMap K _))) = _ := LocalModelProperties.extendByZeroFromUnits_val (Φ v) ((iK K N l).map (X.π v))
    simp only [symbol_apply, k, det_nonsing_inv, Ring.inverse_eq_inv, mul_assoc]
    exact mul_left_comm _ _ _

end ArtinSoluble.L.Op.ThetaComparison
