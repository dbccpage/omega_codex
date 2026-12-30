import Gln.Functoriality.Statements.Statements.AutomorphicRepresentations.CasimirStatements
import Gln.Functoriality.Statements.AutomorphicForms.Parameters.LocalComponent
import Gln.Functoriality.Statements.AutomorphicRepresentations.SubquotientSatake
import Gln.Functoriality.Statements.AutomorphicForms.ModelComparison.Archimedean
section
open NumberField IsDedekindDomain Matrix Complex Filter
open scoped Classical ContDiff Matrix.Norms.Operator
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace AutomorphicRepComparison.LocalComponentSatake
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk Langlands
open AutomorphicRepresentation hiding rt HasVanishingConstantTerms
open RamanujanSelberg (GK GLFin Pl)
open SymplecticTransfer (rt)
open AutomorphicComparison (Rp GLv)
section wd
variable {x : LocalCorrespondence.LF} {n : ℕ}
theorem conj_sym {M : Type} [Monoid M] {a b A B : M} (h1 : A * B = 1) (h2 : B * A = 1) (h : a * A = A * b) :
    b * B = B * a := by
  calc b * B = (B * A) * b * B := by rw [h2, one_mul]
    _ = B * (A * b) * B := by simp only [mul_assoc]
    _ = B * (a * A) * B := by rw [h]
    _ = B * a * (A * B) := by simp only [mul_assoc]
    _ = B * a := by rw [h1, mul_one]
theorem iso_symm {V U : LocalCorrespondence.WD x n} (h : V.Iso U) : U.Iso V := by
  obtain ⟨X, hN, hρ⟩ := h
  have h1 : X.val * (X⁻¹).val = 1 := X.mul_inv
  have h2 : (X⁻¹).val * X.val = 1 := X.inv_mul
  exact ⟨X⁻¹, conj_sym h1 h2 hN, fun w => conj_sym h1 h2 (hρ w)⟩
theorem inv_top {V : LocalCorrespondence.WD x n} : V.inv = ⊤ ↔ ∀ w, LocalCorrespondence.LF.deg w = 0 → V.ρ w = 1 := by
  constructor
  · intro h w hw
    refine sub_eq_zero.1 (Matrix.mulVec_injective (funext fun a => ?_))
    have ha : a ∈ V.inv := h ▸ Submodule.mem_top
    have hb := (Submodule.mem_iInf _).1 ((Submodule.mem_iInf _).1 ha w) hw
    simpa [Matrix.sub_mulVec] using hb
  · intro h
    refine eq_top_iff.2 fun a _ => (Submodule.mem_iInf _).2 fun w => (Submodule.mem_iInf _).2 fun hw => ?_
    simp [h w hw]
theorem unr_iso {V U : LocalCorrespondence.WD x n} (h : V.Iso U) (hV : V.Unr) : U.Unr := by
  obtain ⟨X, hN, hρ⟩ := h
  have h1 : X.val * (X⁻¹).val = 1 := X.mul_inv
  refine ⟨?_, inv_top.2 fun w hw => ?_⟩
  · have e : U.N * X.val = 0 := by rw [hN, hV.1, mul_zero]
    calc U.N = U.N * (X.val * (X⁻¹).val) := by rw [h1, mul_one]
      _ = 0 := by rw [← mul_assoc, e, zero_mul]
  · have e : U.ρ w * X.val = X.val := by rw [hρ, inv_top.1 hV.2 w hw, mul_one]
    calc U.ρ w = U.ρ w * (X.val * (X⁻¹).val) := by rw [h1, mul_one]
      _ = 1 := by rw [← mul_assoc, e, h1]
theorem charpoly_iso {V U : LocalCorrespondence.WD x n} (h : V.Iso U) (w) : (U.ρ w).charpoly = (V.ρ w).charpoly := by
  obtain ⟨X, hN, hρ⟩ := h
  have h1 : X.val * (X⁻¹).val = 1 := X.mul_inv
  have e : U.ρ w = X.val * V.ρ w * (X⁻¹).val := by
    rw [← hρ, mul_assoc, h1, mul_one]
  rw [e, Matrix.coe_units_inv]
  exact Matrix.charpoly_units_conj X (V.ρ w)
end wd
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
variable {W V : Submodule ℂ (Fa K n)} {v : Pl K} {Y : Type} [AddCommGroup Y] [Module ℂ Y]
  {σ : Representation ℂ (GLv (Fin n) v) Y} {a : Multiset ℂ}
def IsSphericalWithSatake (σ : Representation ℂ (GLv (Fin n) v) Y) (a : Multiset ℂ) : Prop := a.card = n ∧ ∃ y : Y, y ≠ 0 ∧
  (∀ k ∈ RamanujanSelberg.KO v n, σ k y = y) ∧ ∀ ϖ, RamanujanSelberg.Unif v ϖ → ∀ i ≤ n,
    ∑ᶠ h ∈ MulAction.orbit (RamanujanSelberg.KO v n) ((RamanujanSelberg.blockScalarDiagonal i ϖ : GLv (Fin n) v) : _ ⧸ RamanujanSelberg.KO v n), σ h.out y =
      ((√(RamanujanSelberg.q v) : ℂ) ^ (i * (n - i)) * a.esymm i) • y
theorem inj_T (hW : IsAdelicLieCompactSubmodule W) (hσ : ∀ U : Submodule ℂ Y, (∀ g, ∀ y ∈ U, σ g y ∈ U) → U = ⊥ ∨ U = ⊤)
    {T : Y →ₗ[ℂ] Fa K n} (hT : ∀ y, T y ∈ V ∧ ∀ g, T (σ g y) - rt (finitePlaceEmbeddingGL v g) (T y) ∈ W) (hy : ∃ y, T y ∉ W)
    {y : Y} (y0 : y ≠ 0) : T y ∉ W := by
  intro hw
  obtain ⟨y1, h1⟩ := hy
  have st : ∀ g, ∀ z ∈ W.comap T, σ g z ∈ W.comap T := fun g z hz => by
    have h2 := W.add_mem ((hT z).2 g) (LocalComponent.rtF hW g _ hz)
    simpa using h2
  rcases hσ _ st with e | e
  · have h3 : y ∈ W.comap T := hw
    rw [e] at h3
    exact y0 (by simpa using h3)
  · exact h1 (show y1 ∈ W.comap T by rw [e]; trivial)
theorem sat_of (h2 : IsRep W V) (hL : IsSubquotientLocalComponent W V v σ)
    (hσ : ∀ U : Submodule ℂ Y, (∀ g, ∀ y ∈ U, σ g y ∈ U) → U = ⊥ ∨ U = ⊤) (h : IsSphericalWithSatake σ a) : HasSubquotientSatakeParameter W V v a := by
  obtain ⟨T, hy, hT⟩ := hL
  obtain ⟨hc, y, y0, hk, hh⟩ := h
  have hSW := h2.1.1
  have hSV := h2.1.2.1
  have hφ0 := inj_T hSW hσ hT hy y0
  have hTV := (hT y).1
  have hq : ∀ k ∈ RamanujanSelberg.KO v n, rt (finitePlaceEmbeddingGL v k) (T y) - T y ∈ W := fun k hk' => by
    have h3 := (hT y).2 k
    rw [hk k hk'] at h3
    simpa using W.neg_mem h3
  obtain ⟨ψ, hψ, hd, hfix⟩ := Up.avg hSV hTV hSW ((h2.2 _ hTV).1.lev) hq
  refine ⟨hc, ψ, hψ, fun hw => hφ0 ?_, hfix, fun ϖ hϖ i hi => ?_⟩
  · simpa using W.sub_mem hw hd
  · have hfin := ((RamanujanSelberg.hkL K n v).2.2.2 ϖ hϖ i hi).1
    have hh' := hh ϖ hϖ i hi
    rw [finsum_mem_eq_finite_toFinset_sum _ hfin] at hh'
    rw [Up.hecke_eq_sum_rightTranslate hfin]
    generalize ((√(RamanujanSelberg.q v) : ℂ) ^ (i * (n - i)) * a.esymm i) = c at hh' ⊢
    have hA : ∑ h ∈ hfin.toFinset, rt (finitePlaceEmbeddingGL v h.out) ψ - ∑ h ∈ hfin.toFinset, rt (finitePlaceEmbeddingGL v h.out) (T y) ∈ W := by
      rw [← Finset.sum_sub_distrib]
      refine W.sum_mem fun h _ => ?_
      rw [← SymplecticTransfer.rightTranslate_sub]
      exact Up.rightTranslate_finitePlace_mem hSW hd v _
    have hB : T (∑ h ∈ hfin.toFinset, σ h.out y) - ∑ h ∈ hfin.toFinset, rt (finitePlaceEmbeddingGL v h.out) (T y) ∈ W := by
      rw [map_sum, ← Finset.sum_sub_distrib]
      exact W.sum_mem fun h _ => (hT y).2 _
    rw [hh', map_smul] at hB
    have hD := W.smul_mem c hd
    convert W.sub_mem (W.sub_mem hA hB) hD using 1
    rw [smul_sub]
    abel
theorem lift (hI : IsIrreducibleAdelicSubquotient W V) (hsm : ∀ φ ∈ V, RankinSelbergTheory.Sm φ) (hL : IsSubquotientLocalComponent W V v σ)
    (hσ : ∀ U : Submodule ℂ Y, (∀ g, ∀ y ∈ U, σ g y ∈ U) → U = ⊥ ∨ U = ⊤) {φ : Fa K n} (hφ : φ ∈ V) (h0 : φ ∉ W) :
    ∃ p : (Fa K n ⧸ W) →ₗ[ℂ] Y, (∀ g, ∀ f ∈ V, p (W.mkQ (rt (finitePlaceEmbeddingGL v g) f)) = σ g (p (W.mkQ f))) ∧ p (W.mkQ φ) ≠ 0 := by
  obtain ⟨hW, hV, hlt, hmin⟩ := hI
  have hWV := hlt.le
  obtain ⟨T, ⟨y₀, hy₀⟩, hT⟩ := hL
  have hS : LocalComponent.LocalComponentSpan W V σ = V := (hmin _ (LocalComponent.stb_SS hW hV hWV hsm) LocalComponent.W_le (LocalComponent.localIsotypic_le hWV)).resolve_left fun e =>
    hy₀ (e ▸ Submodule.subset_span (Or.inr ⟨T, hT, y₀, rfl⟩))
  let ρ : GLv (Fin n) v → (Fa K n ⧸ W) →ₗ[ℂ] (Fa K n ⧸ W) := fun g =>
    W.mapQ W (AutomorphicRepresentationsGL.Loc.rtL (finitePlaceEmbeddingGL v g)) fun f hf => LocalComponent.rtF hW g f hf
  let 𝓣 : Set (Y →ₗ[ℂ] (Fa K n ⧸ W)) := {S | ∃ T, LocalComponent.Good W V σ T ∧ S = W.mkQ ∘ₗ T}
  have le : LocalComponent.LocalComponentSpan W V σ ≤ (Submodule.span ℂ {y | ∃ T ∈ 𝓣, y ∈ LinearMap.range T}).comap W.mkQ :=
    Submodule.span_le.2 (by
      rintro f (b | ⟨T, hT, y, rfl⟩)
      · have z : W.mkQ f = 0 := (Submodule.Quotient.mk_eq_zero W).2 b
        rw [SetLike.mem_coe, Submodule.mem_comap, z]
        exact zero_mem _
      · exact Submodule.subset_span ⟨_, ⟨T, hT, rfl⟩, y, rfl⟩)
  rw [hS] at le
  obtain ⟨p, h1, h2⟩ := AutomorphicRepresentationsGL.Loc.exists_back' (fun i : GLv (Fin n) v => LinearMap.graph (ρ i))
    (fun i y h => by simpa [LinearMap.mem_graph_iff] using h) (fun i => σ i) (fun U hU => hσ U fun g y hy => hU g y hy) 𝓣
    (by
      rintro _ ⟨T, hT, rfl⟩ i m
      exact (LinearMap.mem_graph_iff _ _).2 ((Submodule.Quotient.eq W).2 ((hT m).2 i))) rfl
    (le hφ) (fun e => h0 ((Submodule.Quotient.mk_eq_zero W).1 e))
  exact ⟨p, fun g f hf => h1 g _ (le hf) _ ((LinearMap.mem_graph_iff _ _).2 rfl), h2⟩
theorem spherical_of_satake_subquotient (hI : IsIrreducibleAdelicSubquotient W V) (hsm : ∀ φ ∈ V, RankinSelbergTheory.Sm φ) (hL : IsSubquotientLocalComponent W V v σ)
    (hσ : ∀ U : Submodule ℂ Y, (∀ g, ∀ y ∈ U, σ g y ∈ U) → U = ⊥ ∨ U = ⊤) (h : HasSubquotientSatakeParameter W V v a) : IsSphericalWithSatake σ a := by
  obtain ⟨hc, φ, hφ, h0, hk, hh⟩ := h
  obtain ⟨p, h1, hp⟩ := lift hI hsm hL hσ hφ h0
  refine ⟨hc, p (W.mkQ φ), hp, fun k hk' => ?_, fun ϖ hϖ i hi => ?_⟩
  · rw [← h1 k φ hφ, hk k hk']
  · have hfin := ((RamanujanSelberg.hkL K n v).2.2.2 ϖ hϖ i hi).1
    have hh' := hh ϖ hϖ i hi
    rw [Up.hecke_eq_sum_rightTranslate hfin] at hh'
    rw [finsum_mem_eq_finite_toFinset_sum _ hfin]
    generalize ((√(RamanujanSelberg.q v) : ℂ) ^ (i * (n - i)) * a.esymm i) = c at hh' ⊢
    have e : W.mkQ (∑ h ∈ hfin.toFinset, rt (finitePlaceEmbeddingGL v h.out) φ) = c • W.mkQ φ := by
      rw [← map_smul]
      exact (Submodule.Quotient.eq W).2 hh'
    calc ∑ h ∈ hfin.toFinset, σ h.out (p (W.mkQ φ)) = ∑ h ∈ hfin.toFinset, p (W.mkQ (rt (finitePlaceEmbeddingGL v h.out) φ)) :=
          Finset.sum_congr rfl fun h _ => (h1 _ φ hφ).symm
      _ = p (W.mkQ (∑ h ∈ hfin.toFinset, rt (finitePlaceEmbeddingGL v h.out) φ)) := by rw [map_sum, map_sum]
      _ = c • p (W.mkQ φ) := by rw [e, map_smul]
end AutomorphicRepComparison.LocalComponentSatake
end
end
section
open NumberField IsDedekindDomain Matrix Complex Filter
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicRepComparison
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk Langlands
open AutomorphicRepresentation hiding rt HasVanishingConstantTerms
open RamanujanSelberg (GK GLFin Pl)
open AutomorphicComparison (Rp GLv)
theorem tLa : TLa := by
  intro hC a ε rec hL F _ _ n π φ hR v
  obtain ⟨hU, -⟩ := hC a ε rec hL
  obtain ⟨σ, l, hi⟩ := hR v
  obtain ⟨s1, s2, s3⟩ := hU (LocalCorrespondence.lf v) n σ
  obtain ⟨e, he⟩ := RamanujanSelberg.exists_adelicModelComparison F n
  have E := e2 e0 F n e he
  obtain ⟨W, hW⟩ := E.1 π.W
  obtain ⟨V, hV⟩ := E.1 π.V
  have E' := E.2 W V
  have irr : IsIrreducibleAdelicSubquotient W V := E'.2.1.1 (hW ▸ hV ▸ π.irr)
  have L := E'.2.2 π hW hV
  have hrep : IsRep W V := ⟨irr, fun f hf => (e1 e0 F n e he f).2.1.1
    (π.aut _ (by rw [hV]; exact Up.mem_pullbackSubmodule_iff.2 ⟨f, hf, rfl⟩))⟩
  have hsm : ∀ f ∈ V, RankinSelbergTheory.Sm f := fun f hf => (hrep.2 f hf).1.sm
  have hl : IsSubquotientLocalComponent W V v σ.π := (L.1 v _ σ.π).1 l
  have i1 := (LocalComponent.irred_of (H := GLv (Fin n) v) σ.π σ.irr).2
  have S1 : ∀ b, π.HasSatakeParameters v b → WeilDeligneDictionary.Spherical σ b := fun b hb =>
    LocalComponentSatake.spherical_of_satake_subquotient irr hsm hl i1 ((L.2.2.1 v b).1 hb)
  have S2 : ∀ b, WeilDeligneDictionary.Spherical σ b → π.HasSatakeParameters v b := fun b hb =>
    (L.2.2.1 v b).2 (LocalComponentSatake.sat_of hrep hl i1 hb)
  refine ⟨⟨fun hu => ?_, fun ⟨b, hb⟩ => ?_⟩, fun b hb Φ hΦ => ?_⟩
  · obtain ⟨c, hc⟩ := s2 (LocalComponentSatake.unr_iso (LocalComponentSatake.iso_symm hi) hu)
    exact ⟨c, S2 c hc⟩
  · obtain ⟨-, y, y0, hy, -⟩ := S1 b hb
    exact LocalComponentSatake.unr_iso hi (s1.1 ⟨y, y0, hy⟩)
  · rw [LocalComponentSatake.charpoly_iso hi]
    exact s3 b (S1 b hb) Φ hΦ
end AutomorphicRepComparison
end
end
