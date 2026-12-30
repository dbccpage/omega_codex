import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.FlaggedLoci.GenericComponentSpan
import Gln.ArtinConjecture.AllFields.GaloisPoints.DualCocycles.TopologicalGenerators
noncomputable section
open scoped Classical
namespace ArtinAllFields.EF.RankInduction₂.LociLemmas
open ArtinSoluble ArtinSoluble.CA Gal Filter IsLocalRing Ideal.Quotient
set_option linter.unusedSectionVars false
variable {p n : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {v : F.Prime} {B R M : Type} [CommRing B] [IsCNL B] [CommRing R] [AddCommGroup M] [Module B M]

section
variable {u : Dec v → M} (c : IsCont B u) (add : ∀ g h, u (g * h) = u g + u h)
include c add
theorem hom_zero (b : LocBasis v) (z : ∀ i, u (b.g i) = 0) (t : ∀ g : Dec v, ↑g ∈ Tors v → u g = 0) (g) : u g = 0 :=
  have : CompactSpace (Dec v) := isCompact_iff_compactSpace.1
    (show IsClosed (Dec v : Set F.G) from v.place.isClosed_D.preimage continuous_subtype_val).isCompact
  Det.mem_of_dual b.l b.g b.dual (H := (MonoidHom.mk' (fun g => Multiplicative.ofAdd (u g)) add).ker) c.isClosed_zero z (fun g h => t g ((b.tors g).2 h)) g

theorem hom_tors [Module.Finite B M] (hp : (p : B) ∈ maximalIdeal B) {g : Dec v} (h : ↑g ∈ Tors v) : ∃ m : ℕ, m ≠ 0 ∧ m • u g = 0 := by
  let i : v.D →ₜ* Dec v := ⟨⟨⟨fun g => ⟨⟨g, g.2.2⟩, g.2.1⟩, rfl⟩, fun _ _ => rfl⟩, by dsimp; fun_prop⟩
  obtain ⟨x, rfl⟩ : ∃ x, i x = g := ⟨⟨g.1, g.2, g.1.2⟩, rfl⟩
  obtain ⟨m, m0, e⟩ := h.2.exists_pow_eq_one
  have k : toCl v.D Set.univ (x ^ m) = 1 := by rw [map_pow, ← cl_coe]; exact e
  let f := (MonoidHom.mk' (fun g => Multiplicative.ofAdd (u g)) add).comp i.toMonoidHom
  have pw (x) (m : ℕ) : u (i (x ^ m)) = m • u (i x) := f.map_pow x m
  refine ⟨m, m0.ne', IsCont.krull (A := B) (N := ⊤) Module.Finite.fg_top fun a => ?_⟩
  let f' := (Ring.jacobson B ^ a • ⊤ : Submodule B M).mkQ.toAddMonoidHom.toMultiplicative.comp f
  have K (x) : x ∈ f'.ker ↔ u (i x) ∈ (Ring.jacobson B ^ a • ⊤ : Submodule B M) := Submodule.Quotient.mk_eq_zero _
  rw [← pw, ← K]
  refine (show clKer v.D .univ ≤ f'.ker from sInf_le ⟨isOpen_iff_mem_nhds.2 fun y hy => ?_, Abelianization.commutator_subset_ker _, ⟨a, fun y => ?_⟩, by simp⟩) ((QuotientGroup.eq_one_iff _).1 k)
  · filter_upwards [(c.comp (map_continuous i)).eventually_mem_top a y] with z hz
    exact (K z).2 ((Submodule.sub_mem_iff_left _ ((K y).1 hy)).1 hz)
  · rw [K, pw, ← Nat.cast_smul_eq_nsmul B, Nat.cast_pow, ringJacobson_eq_maximalIdeal]
    exact Submodule.smul_mem_smul (Ideal.pow_mem_pow hp _) trivial
end

theorem span_cocycle_le_span_basis [IsLocalRing R] [IsNoetherianRing R] (b : LocBasis v) (hp : (p : B) ∈ maximalIdeal B) (θ : B →+* R) (ch : ∀ m : ℕ, m ≠ 0 → IsUnit (m : R))
    (α : Dec v →* B) (β z : Dec v → B) (ca : IsCont B α) (cz : IsCont B z) (mul : ∀ g h, z (g * h) = α g * z h + z g * β h) (e : ∀ g, θ (β g - α g) ∈ maximalIdeal R) :
    Ideal.span (.range fun g => θ (z g)) ≤ .span (.range fun i => θ (z (b.g i))) := by
  refine Submodule.le_of_le_smul_of_le_jacobson_bot (IsNoetherian.noetherian _) (maximalIdeal_le_jacobson _) (Ideal.span_le.2 (Set.range_subset_iff.2 fun g => ?_))
  let K : Ideal B := (Ideal.span (.range fun i => θ (z (b.g i))) ⊔ maximalIdeal R * Ideal.span (.range fun g => θ (z g))).comap θ
  have c : IsCont B fun g => Ideal.Quotient.mk K (α g⁻¹ * z g) := ((ca.comp continuous_inv).mul cz).map K.mkQ
  have add (g h) : Ideal.Quotient.mk K (α (g * h)⁻¹ * z (g * h)) = Ideal.Quotient.mk K (α g⁻¹ * z g) + Ideal.Quotient.mk K (α h⁻¹ * z h) := by
    have : (β h - α h) * z g ∈ K := Ideal.mem_comap.2 (Ideal.mem_sup_right (by rw [map_mul]; exact Ideal.mul_mem_mul (e h) (Ideal.subset_span ⟨g, rfl⟩)))
    have inv (g) : α g * α g⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
    rw [← map_add, Ideal.Quotient.eq, mul, mul_inv_rev, map_mul]
    convert K.mul_mem_left (α g⁻¹ * α h⁻¹) this using 1
    linear_combination α h⁻¹ * z h * inv g + α g⁻¹ * z g * inv h
  refine (K.unit_mul_mem_iff_mem ((Group.isUnit _).map α)).1 (eq_zero_iff_mem.1 (hom_zero c add b
    (fun i => eq_zero_iff_mem.2 (K.mul_mem_left _ (Ideal.mem_comap.2 (Ideal.mem_sup_left (Ideal.subset_span ⟨i, rfl⟩))))) (fun g t => ?_) g))
  obtain ⟨m, m0, e⟩ := hom_tors c add hp t
  rw [← map_nsmul, eq_zero_iff_mem, Ideal.mem_comap, map_nsmul, nsmul_eq_mul, Ideal.unit_mul_mem_iff_mem _ (ch m m0)] at e
  exact eq_zero_iff_mem.2 e

variable [IsDomain B] (hp : (p : B) ∈ maximalIdeal B) (hv : Wild v) (g₀ : Dec v)
include hp hv

theorem exists_linearIndependent_cocycles {ι : Type} [Fintype ι] [DecidableEq ι] (ρ : Dec v →* Matrix ι ι B) (c : ∀ i k, IsCont B (ρ · i k)) :
    ∃ z : Fin (v.place.locDeg F.G * Fintype.card ι) → Dec v → ι → B, LinearIndependent B z ∧
      ∀ a, (∀ i, IsCont B (z a · i)) ∧ (∀ g h, z a (g * h) = z a g + (ρ g).mulVec (z a h)) ∧ z a g₀ = 0 := by
  obtain ⟨K, _, _, _⟩ : ∃ (K : Type) (_ : Field K) (_ : Algebra B K), IsFractionRing B K := ⟨FractionRing B, inferInstance, inferInstance, inferInstance⟩
  have inj := IsFractionRing.injective B K
  obtain ⟨e, ec, e1, e2⟩ : ∃ e : Tate.Loc F.G v.place →* Dec v, Continuous e ∧ (∀ g, e (FlaggedLoci.toD v g) = g) ∧ ∀ g, FlaggedLoci.toD v (e g) = g :=
    ⟨.mk' (fun g => ⟨⟨g, g.2.2⟩, g.2.1⟩) fun _ _ => rfl, (continuous_subtype_val.subtype_mk _).subtype_mk _, fun _ => rfl, fun _ => rfl⟩
  obtain ⟨r, hr⟩ : ∃ r : MatRep (Tate.Loc F.G v.place) ι K, ∀ g i k, r g i k = algebraMap B K (ρ (e g) i k) :=
    ⟨(algebraMap B K).mapMatrix.toMonoidHom.comp (ρ.comp e), fun _ _ _ => rfl⟩
  have t : Tate.IsTate B r (r.tate B) := ⟨hp, fun i k => (((c i k).algebraMap K).comp ec).congr fun _ => (hr ..).symm, rfl⟩
  obtain ⟨fd, d⟩ := t.finrank_contCocycles
  rw [Dual.pDeg, if_pos (show v.place ∈ pPlaces p from hv), add_mul] at d
  let ev : contCocycles B r.lin ∅ →ₗ[K] ι → K := ⟨⟨fun h => h.1 (FlaggedLoci.toD v g₀), fun _ _ => rfl⟩, fun _ _ => rfl⟩
  obtain ⟨h, li⟩ := exists_linearIndependent_of_le_finrank (R := K) (M := ev.ker) (n := v.place.locDeg F.G * Fintype.card ι) (by
    have := ev.finrank_range_add_finrank_ker
    have := ev.range.finrank_le.trans_eq (Module.finrank_pi K)
    change Module.finrank K (contCocycles B r.lin ∅) = _ + (_ + v.place.locDeg F.G * _) at d; omega)
  obtain ⟨h, li, co, h0⟩ : ∃ h : Fin (v.place.locDeg F.G * Fintype.card ι) → Tate.Loc F.G v.place → ι → K, LinearIndependent K h ∧ (∀ a, h a ∈ contCocycles B r.lin ∅) ∧ ∀ a, h a (FlaggedLoci.toD v g₀) = 0 :=
    ⟨_, (li.map' _ (Submodule.ker_subtype _)).map' _ (Submodule.ker_subtype _), fun a => (h a).1.2, fun a => (h a).2⟩
  have c (a i) : IsCont B fun g => h a (FlaggedLoci.toD v g) i := ((co a).cont.apply i).comp (FlaggedLoci.toD v).continuous
  obtain ⟨s, s0, H⟩ := FractionalIdeal.isFractional_of_fg (S := nonZeroDivisors B) (Submodule.fg_iSup _ fun a => Submodule.fg_iSup _ fun i => (c a i).fg_span)
  choose z hz using fun a g i => H (h a (FlaggedLoci.toD v g) i) (Submodule.mem_iSup_of_mem a (Submodule.mem_iSup_of_mem i (Submodule.subset_span ⟨g, rfl⟩)))
  refine ⟨z, Fintype.linearIndependent_iff.2 fun b k a => inj ?_, fun a => ⟨fun i => .of_injective (Algebra.linearMap B K) inj (((c a i).const_smul s).congr fun g => (hz a g i).symm),
    fun g g' => funext fun i => inj ?_, funext fun i => inj (by simp [hz, h0])⟩⟩
  · rw [map_zero]
    refine Fintype.linearIndependent_iff.1 li (fun a => algebraMap B K (b a)) (funext₂ fun g i => ?_) a
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    simpa [hz, e2, ← Finset.smul_sum, nonZeroDivisors.ne_zero s0] using congr(algebraMap B K ($k (e g) i))
  · simp [hz, (co a).mul, Matrix.mulVec, dotProduct, e1, hr, Finset.smul_sum]

theorem exists_block (ρ : Dec v →* Mat n B) (c : ∀ i k, IsCont B (ρ · i k)) (s : Finset (Fin (n + 1))) (bl : ∀ g, ∀ i ∉ s, ∀ k ∈ s, ρ g i k = 0)
    {m} (hm : v.place.locDeg F.G * (s.card * sᶜ.card) = m) : ∃ z : Fin m → Dec v → Mat n B, (∀ b : Fin m → B, (∀ g, ∀ i ∈ s, ∀ k ∉ s, ∑ a, b a * z a g i k = 0) → ∀ a, b a = 0) ∧
      ∀ a, (∀ i k, IsCont B (z a · i k)) ∧ (∀ g h, z a (g * h) = ρ g * z a h + z a g * ρ h) ∧ z a g₀ = 0 ∧ ∀ g i k, z a g i k ≠ 0 → i ∈ s ∧ k ∉ s := by
  let ι := s × ↥sᶜ
  let Bl (y : Mat n B) := ∀ i k, y i k ≠ 0 → i ∈ s ∧ k ∉ s
  let e : (ι → B) →ₗ[B] Mat n B := Fintype.linearCombination B fun a : ι => Matrix.single a.1.1 a.2.1 1
  have ea (x i k) : e x i k = ∑ a : ι, if a.1.1 = i ∧ a.2.1 = k then x a else 0 := by simp [e, Fintype.linearCombination_apply, Matrix.sum_apply, Matrix.single_apply]
  have e1 (x) (a : ι) : e x a.1 a.2 = x a := by rw [ea, Fintype.sum_eq_single a fun b h => if_neg fun k => h (Prod.ext (Subtype.ext k.1) (Subtype.ext k.2))]; simp
  have e2 (x) : Bl (e x) := fun i k h => by
    rw [ea] at h
    obtain ⟨a, -, h⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    obtain ⟨rfl, rfl⟩ := (ite_ne_right_iff.1 h).1
    exact ⟨a.1.2, Finset.mem_compl.1 a.2.2⟩
  have ext {x y} (a : Bl x) (b : Bl y) (h : ∀ a : ι, x a.1 a.2 = y a.1 a.2) : x = y := Matrix.ext fun i k =>
    if m : i ∈ s ∧ k ∉ s then h (⟨i, m.1⟩, ⟨k, Finset.mem_compl.2 m.2⟩) else (not_not.1 (mt (a i k) m)).trans (not_not.1 (mt (b i k) m)).symm
  have L (g) {y} (h : Bl y) : Bl (ρ g * y) := fun i k n =>
    let ⟨l, _, n⟩ := Finset.exists_ne_zero_of_sum_ne_zero (Matrix.mul_apply.symm.trans_ne n)
    (h l k (right_ne_zero_of_mul n)).imp_left fun m => by_contra fun o => left_ne_zero_of_mul n (bl g i o l m)
  have R (g) {y} (h : Bl y) : Bl (y * ρ g) := fun i k n =>
    let ⟨l, _, n⟩ := Finset.exists_ne_zero_of_sum_ne_zero (Matrix.mul_apply.symm.trans_ne n)
    (h i l (left_ne_zero_of_mul n)).imp_right fun m o => right_ne_zero_of_mul n (bl g l m k o)
  let r (g) : Matrix ι ι B := .of fun a b => (ρ g * Matrix.single b.1.1 b.2.1 (1 : B) * ρ g⁻¹ : Mat n B) a.1 a.2
  have er (g x) : e ((r g).mulVec x) = ρ g * e x * ρ g⁻¹ := ext (e2 _) (R _ (L _ (e2 _))) fun a => by
    rw [e1]
    simp only [e, Fintype.linearCombination_apply, Finset.mul_sum, Finset.sum_mul, Matrix.sum_apply, mul_smul_comm, smul_mul_assoc]
    exact dotProduct_comm _ _
  have inj : Function.Injective e := fun x y h => funext fun a => by rw [← e1 x, h, e1]
  have cm {x y : Dec v → Mat n B} (a : ∀ i k, IsCont B (x · i k)) (b : ∀ i k, IsCont B (y · i k)) (i k) : IsCont B fun g => (x g * y g) i k := .sum .univ fun l _ => (a i l).mul (b l k)
  obtain ⟨z, li, H⟩ := exists_linearIndependent_cocycles hp hv g₀ ⟨⟨r, Matrix.ext_iff_mulVec.2 fun x => inj (by simp [er])⟩, fun g h => Matrix.ext_iff_mulVec.2 fun x => inj (by
    simp only [← Matrix.mulVec_mulVec, er, map_mul, mul_inv_rev, mul_assoc])⟩ fun a b =>
      cm (cm c (y := fun _ => Matrix.single b.1.1 b.2.1 1) fun _ _ => .const _) (y := fun g => ρ g⁻¹) (fun i k => (c i k).comp continuous_inv) _ _
  obtain rfl : v.place.locDeg F.G * Fintype.card ι = m := by rwa [Fintype.card_prod, Fintype.card_coe, Fintype.card_coe]
  refine ⟨fun a g => e (z a g) * ρ g, fun b h => Fintype.linearIndependent_iff.1 li b (funext fun g => inj <| ((Group.isUnit g).map ρ).mul_right_cancel <|
    ext (R _ (e2 _)) (R _ (e2 _)) fun a => ?_), fun a => ⟨cm (fun i k => ?_) c, fun g h => ?_, by simp [(H a).2.2], fun g => R g (e2 _)⟩⟩
  · simpa [Finset.sum_mul, Matrix.sum_apply] using h g _ a.1.2 _ (Finset.mem_compl.1 a.2.2)
  · simp only [ea]; exact .sum _ fun b _ => by split_ifs; exacts [(H a).1 b, .const _]
  · simp only [show z a (g * h) = z a g + (r g).mulVec (z a h) from (H a).2.1 g h, map_add, er, add_mul, mul_assoc, ← ρ.map_mul, inv_mul_cancel_left]
    exact add_comm _ _

end ArtinAllFields.EF.RankInduction₂.LociLemmas
