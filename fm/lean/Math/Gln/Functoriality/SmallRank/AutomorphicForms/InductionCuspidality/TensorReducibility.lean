import Gln.Functoriality.SmallRank.GaloisRepresentations.HarrisTrick.Statement
import Gln.ForMathlib.Compatibility.MemLp
import Gln.Functoriality.SmallRank.GaloisRepresentations.HarrisTrick.BaseChangeSupport
import Gln.Functoriality.SmallRank.AutomorphicForms.AutomorphicInduction.Main
import Gln.Functoriality.SmallRank.RealGroups.ArchimedeanTransfer.TwoTwists
import Gln.Functoriality.SmallRank.RealGroups.LanglandsClassification.Main
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing

noncomputable section
namespace AutomorphyLifting.CommutingMatrixReducibility
open PolarisedDeformation
variable {A : Type} [Field A] {n c : ℕ}

lemma tensor_val_finProdFinEquiv (r : Rep n A) (w : Rep c A) (g : G) (a i b j) :
    (tn r w g).val (finProdFinEquiv (a, i)) (finProdFinEquiv (b, j)) = (r g).val a b * (w g).val i j := by
  simp [tn, Matrix.GeneralLinearGroup.kronecker, Matrix.reindexAlgEquiv, Matrix.kroneckerMap_apply]

def E (τ : Equiv.Perm (Fin c)) (B : Fin c → Matrix (Fin n) (Fin n) A) : Matrix (Fin (n * c)) (Fin (n * c)) A :=
  fun x y => if (finProdFinEquiv.symm x).2 = τ (finProdFinEquiv.symm y).2 then
    B (finProdFinEquiv.symm y).2 (finProdFinEquiv.symm x).1 (finProdFinEquiv.symm y).1 else 0

lemma E_v (τ : Equiv.Perm (Fin c)) (B : Fin c → Matrix (Fin n) (Fin n) A) (a i b j) :
    E τ B (finProdFinEquiv (a, i)) (finProdFinEquiv (b, j)) = if i = τ j then B j a b else 0 := by
  simp [E]

lemma E_comm (r : Rep n A) (w : Rep c A) (g : G) (τ : Equiv.Perm (Fin c)) (B : Fin c → Matrix (Fin n) (Fin n) A)
    (key : ∀ k j, (w g).val k j • (B k * (r g).val) = (w g).val (τ k) (τ j) • ((r g).val * B j)) :
    E τ B * (tn r w g).val = (tn r w g).val * E τ B := by
  ext x y
  obtain ⟨⟨a, i⟩, rfl⟩ := finProdFinEquiv.surjective x
  obtain ⟨⟨b, j⟩, rfl⟩ := finProdFinEquiv.surjective y
  obtain ⟨k, rfl⟩ := τ.surjective i
  have := congrFun (congrFun (key k j) a) b
  simp only [Matrix.smul_apply, Matrix.mul_apply, smul_eq_mul] at this
  rw [Matrix.mul_apply, Matrix.mul_apply, ← finProdFinEquiv.sum_comp, ← finProdFinEquiv.sum_comp,
    Fintype.sum_prod_type_right, Fintype.sum_prod_type_right]
  simp only [E_v, tensor_val_finProdFinEquiv, EmbeddingLike.apply_eq_iff_eq, ite_mul, mul_ite, zero_mul, mul_zero]
  simp only [Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rw [Finset.mul_sum] at this
  rw [Finset.mul_sum] at this
  refine (Finset.sum_congr rfl fun x _ => ?_).trans (this.trans (Finset.sum_congr rfl fun x _ => ?_))
  · ring
  · ring

theorem not_irr [IsAlgClosed A] {H : Subgroup G} (r : Rep n A) (w : Rep c A) (τ : Equiv.Perm (Fin c))
    (B : Fin c → Matrix (Fin n) (Fin n) A) (hn : 0 < n)
    (key : ∀ g ∈ H, ∀ k j, (w g).val k j • (B k * (r g).val) = (w g).val (τ k) (τ j) • ((r g).val * B j))
    (hτ : ∀ j, τ j ≠ j) (j₀ : Fin c) (hB : B j₀ ≠ 0) : ¬ Irr H (tn r w) := by
  intro I
  have hc : 0 < c := j₀.pos
  have : Nonempty (Fin (n * c)) := ⟨⟨0, Nat.mul_pos hn hc⟩⟩
  let f : Module.End A (Fin (n * c) → A) := Matrix.toLin' (E τ B)
  obtain ⟨μ, hμ⟩ := Module.End.exists_eigenvalue f
  have mem : ∀ v, v ∈ Module.End.eigenspace f μ ↔ (E τ B).mulVec v = μ • v := fun v => by
    rw [Module.End.mem_eigenspace_iff]; rfl
  have inv : ∀ h ∈ H, ∀ v ∈ Module.End.eigenspace f μ, (tn r w h).val.mulVec v ∈ Module.End.eigenspace f μ := fun h hh v hv => by
    rw [mem] at hv ⊢
    rw [Matrix.mulVec_mulVec, E_comm r w h τ B (key h hh), ← Matrix.mulVec_mulVec, hv, Matrix.mulVec_smul]
  rcases I (Module.End.eigenspace f μ) inv with e | e
  · exact hμ e
  · have all : ∀ v, (E τ B).mulVec v = μ • v := fun v => (mem v).1 (e ▸ Submodule.mem_top)
    have ent : ∀ x y, E τ B x y = if x = y then μ else 0 := fun x y => by
      have := congrFun (all (Pi.single y 1)) x
      simpa [Matrix.mulVec_single, Pi.single_apply] using this
    have a₀ : Fin n := ⟨0, hn⟩
    have h0 : μ = 0 := by
      have := ent (finProdFinEquiv (a₀, j₀)) (finProdFinEquiv (a₀, j₀))
      rw [E_v, if_neg (hτ j₀).symm, if_pos rfl] at this
      exact this.symm
    refine hB (Matrix.ext fun a b => ?_)
    have := ent (finProdFinEquiv (a, τ j₀)) (finProdFinEquiv (b, j₀))
    rw [E_v, if_pos rfl, h0, ite_self] at this
    exact this

end AutomorphyLifting.CommutingMatrixReducibility
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing

noncomputable section
namespace AutomorphyLifting.CommutingMatrixReducibility
open PolarisedDeformation
variable {A : Type} [Field A] {n c : ℕ}

lemma ex_tau {L M : Fld} {σ : Fin c → G} (N : ∀ g ∈ Gal L, ∀ h ∈ Gal M, g * h * g⁻¹ ∈ Gal M)
    (h1 : ∀ j, σ j ∈ Gal L) (h2 : ∀ g ∈ Gal L, ∃! j, (σ j)⁻¹ * g ∈ Gal M) {t : G} (ht : t ∈ Gal L) :
    ∃ τ : Equiv.Perm (Fin c), ∀ j, (σ (τ j))⁻¹ * (σ j * t) ∈ Gal M := by
  choose f hf _ using fun j => h2 (σ j * t) (mul_mem (h1 j) ht)
  have inj : Function.Injective f := fun i j e => by
    have a := hf i
    have b := hf j
    rw [e] at a
    have c₁ : (σ (f j))⁻¹ * σ i * (σ j)⁻¹ * σ (f j) ∈ Gal M := by
      have := mul_mem a (inv_mem b)
      simpa [mul_assoc] using this
    have c₂ : σ i * (σ j)⁻¹ ∈ Gal M := by
      have := N _ (h1 (f j)) _ c₁
      simpa [mul_assoc] using this
    have c₃ : (σ j)⁻¹ * σ i ∈ Gal M := by
      have := N _ (inv_mem (h1 j)) _ c₂
      simpa [mul_assoc] using this
    exact (h2 (σ i) (h1 i)).unique (by simp [one_mem]) c₃
  exact ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.1 inj), hf⟩

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem red_of_iso [IsAlgClosed A] {L M : Fld} {σ : Fin c → G} {θ : G → Aˣ} {r : Rep n A} {w : Rep c A}
    (hn : 0 < n) (hr : IsHom (Gal L) r) (hθ : IsHom (Gal M) θ) (I : TensorProductLifting.IsInd L M σ θ w)
    (N : ∀ g ∈ Gal L, ∀ h ∈ Gal M, g * h * g⁻¹ ∈ Gal M) (le : Gal M ≤ Gal L)
    (h1 : ∀ j, σ j ∈ Gal L) (h2 : ∀ g ∈ Gal L, ∃! j, (σ j)⁻¹ * g ∈ Gal M) {t : G} (ht : t ∈ Gal L)
    (tn' : t ∉ Gal M) (C : GL (Fin n) A)
    (hC : ∀ h ∈ Gal M, (θ h : A) • (C * r h).val = (θ (t⁻¹ * h * t) : A) • (r h * C).val) :
    ¬ Irr (Gal L) (tn r w) := by
  obtain ⟨τ, hτ⟩ := ex_tau N h1 h2 ht
  obtain ⟨j₀, -⟩ := h2 1 (one_mem _)
  let u : Fin c → G := fun j => (σ (τ j))⁻¹ * (σ j * t)
  let D : Fin c → GL (Fin n) A := fun j => r (σ j) * C * (r (σ j))⁻¹
  have rinv : ∀ g ∈ Gal L, r g⁻¹ = (r g)⁻¹ := fun g hg => eq_inv_of_mul_eq_one_left (by
    have e1 := hr _ (inv_mem hg) _ hg
    have e2 := hr 1 (one_mem _) 1 (one_mem _)
    rw [inv_mul_cancel] at e1
    rw [mul_one] at e2
    have : r 1 = 1 := by simpa using e2.symm
    rw [← e1, this])
  refine not_irr r w τ (fun j => (θ (u j) : A) • (D j).val) hn (fun g hg k j => ?_) (fun j e => tn' ?_) j₀ ?_
  · rw [I g hg, I g hg]
    set h := (σ k)⁻¹ * g * σ j with hh
    have e : (σ (τ k))⁻¹ * g * σ (τ j) = u k * (t⁻¹ * h * t) * (u j)⁻¹ := by
      simp only [u, hh]; group
    have tnor : ∀ x, x ∈ Gal M ↔ t⁻¹ * x * t ∈ Gal M := fun x => ⟨fun q => by
      simpa using N _ (inv_mem ht) _ q, fun q => by simpa [mul_assoc] using N _ ht _ q⟩
    have uM : ∀ i, u i ∈ Gal M := hτ
    have iff : (σ (τ k))⁻¹ * g * σ (τ j) ∈ Gal M ↔ h ∈ Gal M := by
      rw [e, tnor h]
      exact ⟨fun q => by simpa [mul_assoc] using mul_mem (mul_mem (inv_mem (uM k)) q) (uM j),
        fun q => mul_mem (mul_mem (uM k) q) (inv_mem (uM j))⟩
    by_cases m : h ∈ Gal M
    · rw [if_pos m, if_pos (iff.2 m), e]
      have m' := (tnor h).1 m
      have θ1 : θ (u k * (t⁻¹ * h * t) * (u j)⁻¹) * θ (u j) = θ (u k) * θ (t⁻¹ * h * t) := by
        rw [← hθ _ (mul_mem (mul_mem (uM k) m') (inv_mem (uM j))) _ (uM j), inv_mul_cancel_right, hθ _ (uM k) _ m']
      have θ2 : ((θ (u k * (t⁻¹ * h * t) * (u j)⁻¹) : A) * (θ (u j) : A)) = (θ (u k) : A) * (θ (t⁻¹ * h * t) : A) := by
        rw [← Units.val_mul, θ1, Units.val_mul]
      have rg : r g = r (σ k) * r h * (r (σ j))⁻¹ := by
        have e1 : g = σ k * h * (σ j)⁻¹ := by simp only [hh]; group
        have hm := le m
        rw [e1, hr _ (mul_mem (h1 k) hm) _ (inv_mem (h1 j)), hr _ (h1 k) _ hm, rinv _ (h1 j)]
      have d1 : D k * r g = r (σ k) * (C * r h) * (r (σ j))⁻¹ := by
        simp only [D, rg]; group
      have d2 : r g * D j = r (σ k) * (r h * C) * (r (σ j))⁻¹ := by
        simp only [D, rg]; group
      have q := congrArg (fun X => (θ (u k) : A) • ((r (σ k)).val * X * ((r (σ j))⁻¹).val)) (hC h m)
      simp only [Matrix.mul_smul, Matrix.smul_mul, smul_smul] at q
      simp only [Matrix.mul_smul, Matrix.smul_mul, smul_smul, ← Units.val_mul, d1, d2]
      rw [← θ2] at q
      simpa [mul_comm, mul_assoc, mul_left_comm] using q
    · rw [if_neg m, if_neg (fun q => m (iff.1 q))]
      simp
  · have := hτ j
    rw [e] at this
    simpa using this
  · intro z
    have := congrArg (fun X => ((θ (u j₀) : A)⁻¹) • X) z
    simp only [smul_smul, smul_zero] at this
    rw [inv_mul_cancel₀ (Units.ne_zero _), one_smul] at this
    have hn' : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    exact (D j₀).ne_zero this

end AutomorphyLifting.CommutingMatrixReducibility
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing
open AutomorphicRepresentationsGL (Cusp Hecke)
open AutomorphicTensorProduct (cf satI)

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace AutomorphyLifting.CommutingMatrixReducibility
open PolarisedDeformation
variable {l n c : ℕ} [Fact l.Prime] {M L : Fld} [NumberField M] [NumberField L]

def e1 (n : ℕ) : Fin n ≃ Fin (n * 1) := (Equiv.prodUnique (Fin n) (Fin 1)).symm.trans finProdFinEquiv

lemma c1_v (θ : G → (Ol l)ˣ) (g : G) (i j : Fin 1) : (gen (c1 θ) g).val i j = ((θ g : Ol l) : Ql l) := by
  have : (gen (c1 θ) g).val = Matrix.diagonal fun _ => ((θ g : Ol l) : Ql l) := by
    ext i j; rw [Subsingleton.elim i j, Matrix.diagonal_apply_eq]; exact congrArg Subtype.val (Matrix.diagonal_apply_eq _ _)
  rw [this, Subsingleton.elim i j, Matrix.diagonal_apply_eq]

lemma gen_tensor_character_eq_reindex_twist (ρ : Rep n (Ol l)) (θ : G → (Ol l)ˣ) (g : G) :
    (gen (tn ρ (c1 θ)) g).val = Matrix.reindex (e1 n) (e1 n) (gen (TensorProductLifting.tw ρ θ) g).val := by
  ext x y
  obtain ⟨⟨a, i⟩, rfl⟩ := finProdFinEquiv.surjective x
  obtain ⟨⟨b, j⟩, rfl⟩ := finProdFinEquiv.surjective y
  rw [ka.generic_tensorRep_apply, tensor_val_finProdFinEquiv, c1_v, hu.gen_tw_val, Matrix.reindex_apply, Matrix.submatrix_apply]
  have e : ∀ a i, (e1 n).symm (finProdFinEquiv (a, i)) = a := fun a i => by
    rw [Equiv.symm_apply_eq]
    simp [e1, Subsingleton.elim i default]
  rw [e, e, Matrix.smul_apply, smul_eq_mul, mul_comm]

lemma fr_tw {K : Fld} {ι : Ql l ≃+* ℂ} {t} {ρ : Rep n (Ol l)} {θ : G → (Ol l)ˣ}
    (f : AutomorphicRepresentationsGL.HasFr K ι (gen (tn ρ (c1 θ))) t) : AutomorphicRepresentationsGL.HasFr K ι (gen (TensorProductLifting.tw ρ θ)) t := by
  obtain ⟨B, H⟩ := f
  refine ⟨B, fun P hP o => ⟨fun g hg => Units.ext ?_, fun φ hφ => ?_⟩⟩
  · have := congrArg Units.val ((H P hP o).1 g hg)
    rw [gen_tensor_character_eq_reindex_twist, Units.val_one] at this
    refine (Matrix.reindex (e1 n) (e1 n)).injective (this.trans ?_)
    simp
  · have := (H P hP o).2 φ hφ
    rwa [gen_tensor_character_eq_reindex_twist, Matrix.charpoly_reindex] at this

lemma rep_tw {ρ : Rep n (Ol l)} {θ : G → (Ol l)ˣ} {H : Subgroup G} (r : IsRep H ρ) (r' : IsRep H (c1 θ))
    (hθ : IsHom H θ) : IsRep H (TensorProductLifting.tw ρ θ) := by
  refine ⟨fun x hx y hy => gen_inj ((hv.tw_hom hθ r x hx y hy).trans
    (map_mul (Matrix.GeneralLinearGroup.map (algebraMap (Ol l) (Ql l))) _ _).symm), ?_⟩
  have cθ : ContinuousOn (fun g => ((θ g : Ol l) : Ql l)) H := by
    have := (continuous_id.matrix_elem (0 : Fin 1) (0 : Fin 1)).comp_continuousOn r'.2
    simpa [Function.comp_def, c1_v] using this
  simp only [hu.gen_tw_val]
  exact cθ.smul r.2

theorem attached_twist_heckeCharacter (gl : BaseChangeAndInduction.Glob) (hn : 0 < n) {ι : Ql l ≃+* ℂ} {A₁ : Cusp M (Fin n)} {κ : Hecke M} {e e' : ℤ}
    {ρ : Rep n (Ol l)} {θ : G → (Ol l)ˣ} (a : IsAttachedIntegerExponent A₁ ι e ρ) (a' : IsAttachedIntegerExponent κ.cusp ι e' (c1 θ)) (hθ : IsHom (Gal M) θ) :
    IsAttachedIntegerExponent (A₁.tw κ) ι (e + e') (TensorProductLifting.tw ρ θ) := by
  obtain ⟨r1, -, f1⟩ := ka.isAttachedIntegerExponent_iff.1 a
  obtain ⟨r2, -, f2⟩ := ka.isAttachedIntegerExponent_iff.1 a'
  have rep := rep_tw r1 r2 hθ
  refine ka.isAttachedIntegerExponent_iff.2 ⟨rep, ka.sph_AE _, (AutomorphicRepresentationsGL.GaloisRepresentationBasics.frOps n l M ι _ _ inferInstance (AutomorphicRepresentationsGL.isRep_genericFibre rep)
    (fr_tw (ka.hasFrobenius_tensorRep f1 f2))).2.1 _ ((AutomorphicRepresentationsGL.GaloisRepresentationBasics.cof_ae inferInstance (hv.sat_tens gl {cf A₁ hn} κ)).mono fun P hP' a4 => ?_)⟩
  have hP := hP'
  have a4 : satI {cf (A₁.tw κ) hn} (pt M P hP).v = AutomorphicTensorProduct.tens (satI {cf A₁ hn} (pt M P hP).v)
      (satI {cf κ.cusp one_pos} (pt M P hP).v) := a4 hP
  have a5 : AutomorphicTensorProduct.sat ((A₁.tw κ).loc (pt M P hP).v) = AutomorphicTensorProduct.tens (AutomorphicTensorProduct.sat (A₁.loc (pt M P hP).v))
      (AutomorphicTensorProduct.sat (κ.cusp.loc (pt M P hP).v)) := by
    rw [ka.satake_isobaric_singleton, ka.satake_isobaric_singleton, ka.satake_isobaric_singleton] at a4
    exact a4
  rw [ka.tF, ka.tF, ka.tF, dif_pos hP, dif_pos hP, dif_pos hP, ka.tens_map, a5,
    zpow_add₀ (by exact_mod_cast (zero_lt_one.trans (WeilDeligneTheory.one_lt_residueCard₁₃ M P)).ne')]

theorem iso_conj_of_cj_eq (hAt : K.At) (gl : BaseChangeAndInduction.Glob) (hn : 0 < n) {ι : Ql l ≃+* ℂ} {Ψ : Cusp M (Fin n)} {E : ℤ} {R : Rep n (Ol l)}
    {s : G} (N : da.Nor L M) (hs : s ∈ Gal L) (u : Ψ.Unitary) (a : IsAttachedIntegerExponent Ψ ι E R) (fix : Ψ.cj (da.rs M s) = Ψ)
    (irr : Irr (Gal M) (gen R)) : Iso (Gal M) (gen R) (gen fun g => R (s * g * s⁻¹)) := by
  obtain ⟨r, -, f⟩ := ka.isAttachedIntegerExponent_iff.1 a
  have hsk := N.tr hs
  have f2 := hv.hasFrobenius_conj gl N hs hn (AutomorphicRepresentationsGL.isRep_genericFibre r) f
  rw [fix] at f2
  have rep' : IsRep (Gal M) fun g => R (s * g * s⁻¹) := by
    refine ⟨fun x hx y hy => ?_, r.2.comp ((continuous_const.mul continuous_id).mul continuous_const).continuousOn
      fun g hg => (hsk g).1 hg⟩
    have := r.1 _ ((hsk x).1 hx) _ ((hsk y).1 hy)
    rw [← this]; simp [mul_assoc]
  exact ((hAt l n M ι Ψ E R hn u a).2.2.2.1 _ (ka.isAttachedIntegerExponent_iff.2 ⟨rep', ka.sph_AE _, f2⟩)).2.1 irr

lemma irr_tw {ρ : Rep n (Ol l)} {θ : G → (Ol l)ˣ} {H : Subgroup G} (i : Irr H (gen ρ)) : Irr H (gen (TensorProductLifting.tw ρ θ)) := by
  intro V hV
  refine i V fun h hh v hv => ?_
  have := V.smul_mem (((θ h : Ol l) : Ql l)⁻¹) (hV h hh v hv)
  have ne : ((θ h : Ol l) : Ql l) ≠ 0 := fun z => (θ h).ne_zero (Subtype.ext z)
  rwa [hu.gen_tw_val, Matrix.smul_mulVec, smul_smul, inv_mul_cancel₀ ne, one_smul] at this

set_option backward.isDefEq.respectTransparency false in
theorem no_fix (hAt : K.At) (gl : BaseChangeAndInduction.Glob) (hn : 0 < n) (ι : Ql l ≃+* ℂ) {Ψ : Cusp M (Fin n)} {E : ℤ}
    {ρ : Rep n (Ol l)} {θ : G → (Ol l)ˣ} {W : Rep c (Ol l)} {σ : Fin c → G} {s : G} (N : da.Nor L M) (le : L ≤ M)
    (h1 : ∀ j, σ j ∈ Gal L) (h2 : ∀ g ∈ Gal L, ∃! j, (σ j)⁻¹ * g ∈ Gal M) (I : TensorProductLifting.IsInd L M σ θ W)
    (hs : s ∈ Gal L) (hs' : s ∉ Gal M) (rρ : IsRep (Gal L) ρ) (hθ : IsHom (Gal M) θ) (u : Ψ.Unitary)
    (a : IsAttachedIntegerExponent Ψ ι E (TensorProductLifting.tw ρ θ)) (fix : Ψ.cj (da.rs M s) = Ψ) (irr : Irr (Gal M) (gen ρ)) :
    ¬ Irr (Gal L) (gen (tn ρ W)) := by
  have : IsAlgClosed (Ql l) := IsAlgClosed.of_ringEquiv _ _ ι.symm
  obtain ⟨X, hX⟩ := iso_conj_of_cj_eq hAt gl hn N hs u a fix (irr_tw irr)
  rw [show gen (tn ρ W) = tn (gen ρ) (gen W) from funext (ka.generic_tensorRep_apply ρ W)]
  have hr : IsHom (Gal L) (gen ρ) := rρ.1.gen
  let θ' : G → (Ql l)ˣ := fun g => Units.map (algebraMap (Ol l) (Ql l)).toMonoidHom (θ g)
  have θv : ∀ g, (θ' g : Ql l) = ((θ g : Ol l) : Ql l) := fun g => rfl
  have hθ' : IsHom (Gal M) θ' := fun x hx y hy => by simp only [θ', hθ x hx y hy, map_mul]
  have I' : TensorProductLifting.IsInd L M σ θ' (gen W) := fun g hg i j => by
    have := congrArg (algebraMap (Ol l) (Ql l)) (I g hg i j)
    refine this.trans ?_
    split_ifs <;> simp [θv]
  have nM : ∀ h ∈ Gal M, s * h * s⁻¹ ∈ Gal M := fun h hh => N s hs h hh
  refine red_of_iso hn hr hθ' I' N (Gal_anti le) h1 h2 (inv_mem hs) (fun q => hs' (by simpa using inv_mem q))
    (gen ρ s⁻¹ * X) fun h hh => ?_
  have lh := Gal_anti le hh
  have q := congrArg Units.val ((eq_mul_inv_iff_mul_eq).1 (hX h hh))
  simp only [Units.val_mul] at q
  have q' : (θ' (s * h * s⁻¹) : Ql l) • ((gen ρ (s * h * s⁻¹)).val * X.val) = (θ' h : Ql l) • (X.val * (gen ρ h).val) := by
    have e1 := hu.gen_tw_val ρ θ (s * h * s⁻¹)
    have e2 := hu.gen_tw_val ρ θ h
    rw [θv, θv, ← Matrix.smul_mul, ← Matrix.mul_smul, ← e1, ← e2]
    exact q
  have e3 : gen ρ s⁻¹ * gen ρ (s * h * s⁻¹) = gen ρ h * gen ρ s⁻¹ := by
    rw [← hr _ (inv_mem hs) _ (mul_mem (mul_mem hs lh) (inv_mem hs)), ← hr _ lh _ (inv_mem hs)]
    congr 1; group
  have e3v : (gen ρ s⁻¹).val * (gen ρ (s * h * s⁻¹)).val = (gen ρ h).val * (gen ρ s⁻¹).val := by
    rw [← Units.val_mul, e3, Units.val_mul]
  have q2 : (θ' (s * h * s⁻¹) : Ql l) • ((gen ρ s⁻¹).val * ((gen ρ (s * h * s⁻¹)).val * X.val)) =
      (θ' h : Ql l) • ((gen ρ s⁻¹).val * (X.val * (gen ρ h).val)) := by
    simpa only [Matrix.mul_smul] using congrArg (fun Y => (gen ρ s⁻¹).val * Y) q'
  rw [← Matrix.mul_assoc, e3v, Matrix.mul_assoc, ← Matrix.mul_assoc _ X.val] at q2
  simp only [Units.val_mul, inv_inv]
  exact q2.symm

end AutomorphyLifting.CommutingMatrixReducibility
end
end
section

open scoped Classical Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField Filter Polynomial
open AutomorphicRepresentationsGL (Cusp Hecke CycExt incl)
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm)
open AutomorphicTensorProduct (Isob WBC IsWeakAutomorphicInduction isobaricSupport satI SphI und fd cf localComponentClass eulerPolynomial₂)
open BaseChangeAndInduction (cjI orb pull tw IsSplitCompletionIso nu ov isobaricInfinitesimalCharacter ch lch cN)
open WeilDeligneTheory (ptV chQ)
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace AutomorphyLifting.CommutingMatrixReducibility
open PolarisedDeformation PolarisedDeformation.da
open AutomorphicRepresentationsGL.PotentialAutomorphyCyclicTowers (hcj)
variable {K K' : Fld} [NumberField K] [NumberField K'] {n : ℕ}

lemma one_of {B : Isob K} (h : B.card = 1) {N : ℕ} (r : AutomorphicTensorProduct.rank B = N) :
    ∃ (hN : 0 < N) (π : Cusp K (Fin N)), B = {cf π hN} := by
  obtain ⟨π, rfl⟩ := Multiset.card_eq_one.1 h
  obtain rfl : π.rk = N := by simpa [AutomorphicTensorProduct.rank] using r
  exact ⟨π.2, π.f, rfl⟩

theorem aiC (S : Sp) {c : ℕ} {σ : Fin c → G} {A₀ : Cusp K (Fin n)} {A : Cusp K' (Fin n)} {χ : Cusp K' (Fin 1)}
    (fK : Fd K) (t : FieldTower₃ K K') (N : Nor K K') (h1 : ∀ j, σ j ∈ Gal K) (h2 : ∀ g ∈ Gal K, ∃! j, (σ j)⁻¹ * g ∈ Gal K')
    (uA₀ : A₀.Unitary) (uA : A.Unitary) (uχ : χ.Unitary) (b : IsWeakBaseChangeOf A₀ A)
    (sg : ∀ (h : K ≤ K') (hn : 0 < n) (κ : Hecke K') (B : Isob K), κ.cusp = χ → AutomorphicTensorProduct.Unit B →
      IsWeakAutomorphicInduction h {cf (A.tw κ) hn} B → B.card = 1) :
    ∃ B : Cusp K (Fin (n * c)), B.Unitary ∧ (IsUnitaryConjSelfDual A → IsUnitaryConjSelfDual χ → IsUnitaryConjSelfDual B) ∧
      (∀ (l : ℕ) [Fact l.Prime] (ι : Ql l ≃+* ℂ) (e' : ℤ) (θ : G → (Ol l)ˣ) (W : Rep c (Ol l)), IsAttachedIntegerExponent χ ι e' (c1 θ) →
        TensorProductLifting.IsInd K K' σ θ W → IsRep (Gal K) W → ∀ e ρ, IsAttachedIntegerExponent A₀ ι e ρ → IsAttachedIntegerExponent B ι (e + e') (tn ρ W)) ∧
      (∀ φ : Qb →+* ℂ, B.inf (rsC K φ) = ∑ j, multisetSumset (A₀.inf (rsC K φ)) (χ.inf (rsC K' (φ.comp (σ j : Qb →+* Qb))))) ∧
      ∀ P : Ideal Zb, P.IsMaximal → Ine P ⊓ Gal K ≤ Gal K' → (∀ g ∈ Gal K, Sph A (g • P) ∧ Sph χ (g • P)) → Sph B P := by
  obtain ⟨h, hn, b⟩ := b
  obtain ⟨κ, rfl⟩ := AutomorphicRepresentationsGL.exists_hecke χ
  have uκ : BaseChangeAndInduction.UH κ := κ.unitary_iff.1 uχ
  have uX := unit_one (hn := hn) (BaseChangeAndInduction.CuspFormLocalComponents₂.tw_unitary A κ uκ uA)
  have fx := fun g hg => conj_eq_self_of_weakBaseChange S N uA b (g := g) hg
  obtain ⟨B, I⟩ := exists_isAI_of_tower S t h N _ uX
  have R := reps_inv h1 h2
  let κ' := fun j => hcj κ (rs K' (σ j)⁻¹)
  have uκ' : ∀ j, BaseChangeAndInduction.UH (κ' j) := fun j x => uκ _
  have ecj : ∀ j, cjI (rs K' (σ j)⁻¹) {cf (A.tw κ) hn} = {cf (A.tw (κ' j)) hn} := fun j => by
    rw [show cjI _ {cf (A.tw κ) hn} = {cf ((A.tw κ).cj _) hn} from rfl, AutomorphicRepresentationsGL.PotentialAutomorphyCyclicTowers.cusp_conj_twist, fx _ (inv_mem (h1 j))]
  have bc := I.wbc N R
  simp only [ecj] at bc
  obtain ⟨hB, B, rfl⟩ := one_of (sg h hn κ B rfl I.u I.ai) (N := n * c) (by
    rw [← ((S.wops K K' h B B _ 0).2 bc).2.1, AutomorphicTensorProduct.rank, multiset_map_finset_sum₂₃, Multiset.sum_sum]; simp [mul_comm])
  have uB : B.Unitary := I.u _ (Multiset.mem_singleton_self _)
  have hc : 0 < c := Nat.pos_of_mul_pos_left hB
  have up := spherical_and_infinitesimal_up_tower S t h _ _ (unit_one uA₀) (unit_one uA) b
  refine ⟨B, uB, csd_of_isWeakInduction S fK uB I.ai, fun l _ ι e' θ W aχ iW rW e ρ aρ => ?_, fun φ => ?_,
    fun P hP i H => ⟨hP, I.sph P hP i (fun g hg Q hQ e π m => ?_) _ (Multiset.mem_singleton_self _)⟩⟩
  · obtain ⟨T, J⟩ := exists_isAI_of_tower S t h N _ (unit_one (hn := one_pos) uχ)
    have f := fr_ind S N h1 h2 iW rW aχ J.ai (J.wbc N R)
    have sa := eventually_satake_induction_eq_tensor S b I.ai J.ai
    obtain ⟨r, -, f'⟩ := ka.isAttachedIntegerExponent_iff.1 aρ
    have rt := ka.isRep_tensorRep r rW
    refine ka.isAttachedIntegerExponent_iff.2 ⟨rt, ka.sph_AE B, (AutomorphicRepresentationsGL.GaloisRepresentationBasics.frOps _ l K ι _ _ inferInstance (AutomorphicRepresentationsGL.isRep_genericFibre rt) (ka.hasFrobenius_tensorRep f' f)).2.1 _
      ((AutomorphicRepresentationsGL.GaloisRepresentationBasics.cof_ae inferInstance sa).mono fun P hP e1 => ?_)⟩
    have e1 : satI _ (pt K P hP).v = AutomorphicTensorProduct.tens (satI _ (pt K P hP).v) (satI T (pt K P hP).v) := e1 hP
    rw [ka.satake_isobaric_singleton, ka.satake_isobaric_singleton] at e1
    have := hP
    rw [tI, ka.tF, ka.tF, dif_pos hP, dif_pos hP, dif_pos hP, ka.tens_map, e1,
      zpow_add₀ (by exact_mod_cast (zero_lt_one.trans (WeilDeligneTheory.one_lt_residueCard₁₃ K P)).ne')]
  · obtain ⟨_, -⟩ := fd_cm K' (ke.fieldTower_isUnramifiedCMField_and_le t fK).1
    have := I.inf (rsC K φ)
    rw [sum_emb h h1 h2] at this
    refine ((Multiset.singleton_bind _ _).symm.trans this).trans (Finset.sum_congr rfl fun j _ => ?_)
    refine ((Multiset.singleton_bind _ _).trans (inf_tw A κ _)).trans (congrArg (multisetSumset · _) ?_)
    refine ((Multiset.singleton_bind _ _).symm.trans (up.1 _)).trans ((Multiset.singleton_bind _ _).trans ?_)
    exact congrArg A₀.inf (RingHom.ext fun x => congrArg φ (mem_Gal.1 (h1 j) _ x.2))
  · subst e
    rw [Multiset.mem_singleton.1 m]
    exact (sph_tw (H g hg).1.2 (H g hg).2.2).1

end AutomorphyLifting.CommutingMatrixReducibility
end
end
section

open scoped Classical Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField
open AutomorphicRepresentationsGL (Cusp Hecke CycExt incl)
open AutomorphicTensorProduct (Isob IsWeakAutomorphicInduction)
open BaseChangeAndInduction (cjI isobaricInfinitesimalCharacter)
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace AutomorphyLifting.CuspidalInductionTower
open PolarisedDeformation PolarisedDeformation.da

lemma inf_fix {k : Fld} [NumberField k] [IsTotallyComplex k] {A : Isob k} {σ : k ≃+* k} (f : cjI σ A = A) (ψ : k →+* ℂ) :
    isobaricInfinitesimalCharacter A (ψ.comp σ.toRingHom) = isobaricInfinitesimalCharacter A ψ := by
  rw [BaseChangeAndInduction.Ar.isobaricInfChar_eq_pPart, BaseChangeAndInduction.Ar.isobaricInfChar_eq_pPart, BaseChangeAndInduction.Ar.pE_comp_eq_of_cjI_eq LocalHarmonicAnalysis.locAll.2.1 A σ f ψ]

lemma inf_ne {k : Fld} [NumberField k] [IsTotallyComplex k] (b : AutomorphicTensorProduct.CF k) (ψ : k →+* ℂ) : isobaricInfinitesimalCharacter {b} ψ ≠ 0 := fun e => by
  have := congrArg Multiset.card e
  rw [BaseChangeAndInduction.Ar.isobaricInfChar_eq_pPart, AutomorphicRepresentationsGL.pz, Multiset.card_map, BaseChangeAndInduction.Ar.card_isobaricEmbeddingParam LocalHarmonicAnalysis.locAll.2.1] at this
  exact b.2.ne' (by simpa [AutomorphicTensorProduct.rank] using this)

lemma not_nodup {s : Multiset ℂ} (h : s ≠ 0) : ¬ (s + s).Nodup := fun n => by
  obtain ⟨a, ha⟩ := Multiset.exists_mem_of_ne_zero h
  exact Multiset.disjoint_left.1 (Multiset.nodup_add.1 n).2.2 ha ha

theorem card_one (S : Sp) (D : BaseChangeAndInduction.Desc) {K K' : Fld} [NumberField K] [NumberField K'] (x : AutomorphicTensorProduct.CF K')
    (ux : AutomorphicTensorProduct.Unit {x}) (t : FieldTower₃ K K') (h : K ≤ K') (N : Nor K K')
    (H : ∀ φ : K →+* ℂ, (∑ φ' ∈ Finset.univ.filter (fun φ' : K' →+* ℂ => φ'.comp (incl h) = φ), isobaricInfinitesimalCharacter {x} φ').Nodup) :
    ∀ B : Isob K, AutomorphicTensorProduct.Unit B → IsWeakAutomorphicInduction h {x} B → Multiset.card B = 1 := by
  refine fieldTower_induction_bottom (Q := fun a _ h => Nor a K' →
    (∀ φ : a →+* ℂ, (∑ φ' ∈ Finset.univ.filter (fun φ' : K' →+* ℂ => φ'.comp (incl h) = φ), isobaricInfinitesimalCharacter {x} φ').Nodup) →
    ∀ B : Isob a, AutomorphicTensorProduct.Unit B → IsWeakAutomorphicInduction h {x} B → Multiset.card B = 1) (fun _ _ B uB w => ?_)
    (fun a a' _ _ _ _ d s σ η C h st u u' t ih N H B uB w => ?_) t h N H
  · rw [isWeakInduction_unique₂ S uB ux w (isWeakInduction_refl _)]; simp
  have hd := st.2.2.1
  obtain ⟨B', I⟩ := exists_isAI_of_tower S t h (N.mono C.le) {x} ux
  have sub : ∀ ψ : a' →+* ℂ, Finset.univ.filter (fun φ' : K' →+* ℂ => φ'.comp (incl h) = ψ) ⊆
      Finset.univ.filter (fun φ' : K' →+* ℂ => φ'.comp (incl (C.le.trans h)) = ψ.comp (incl C.le)) := by
    intro ψ φ' m
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at m ⊢
    rw [← m]; rfl
  have c1 := ih (N.mono C.le) (fun ψ => Multiset.nodup_of_le
    (Finset.sum_le_sum_of_subset (sub ψ)) (H (ψ.comp (incl C.le)))) B' I.u I.ai
  obtain ⟨b, rfl⟩ := Multiset.card_eq_one.1 c1
  obtain ⟨B₂, u₂, ai₂, -⟩ := S.ai a a' d s σ η C hd u u' {b} I.u
  have eB : B = B₂ := isWeakInduction_unique₂ S uB u₂ w (isWeakInduction_trans₂ ai₂ I.ai)
  rw [eB]
  refine ((D a a' d s σ η C hd u u').2.1 b B₂ I.u u₂ ai₂).1 fun fix => ?_
  obtain ⟨ψ⟩ : Nonempty (a' →+* ℂ) := inferInstance
  have ne : ψ.comp σ.toRingHom ≠ ψ := fun e => by
    refine cyc_not C hd (mem_Gal.2 fun y hy => ?_)
    have : ψ (σ ⟨y, hy⟩) = ψ ⟨y, hy⟩ := DFunLike.congr_fun e _
    have := ψ.injective this
    exact (C.res ⟨y, hy⟩).symm.trans (congrArg Subtype.val this)
  have e1 : (ψ.comp σ.toRingHom).comp (incl C.le) = ψ.comp (incl C.le) := RingHom.ext fun y => by
    have : σ (incl C.le y) = incl C.le y := Subtype.ext ((C.res _).trans (mem_Gal.1 C.mem _ y.2))
    exact congrArg ψ this
  have E := inf_fix fix ψ
  have dj : Disjoint (Finset.univ.filter (fun φ' : K' →+* ℂ => φ'.comp (incl h) = ψ))
      (Finset.univ.filter (fun φ' : K' →+* ℂ => φ'.comp (incl h) = ψ.comp σ.toRingHom)) :=
    Finset.disjoint_filter.2 fun φ' _ p q => ne (q.symm.trans p)
  have su := Finset.union_subset (sub ψ) (e1 ▸ sub (ψ.comp σ.toRingHom))
  have nd := Multiset.nodup_of_le (Finset.sum_le_sum_of_subset su) (H (ψ.comp (incl C.le)))
  rw [Finset.sum_union dj, ← I.inf ψ, ← I.inf (ψ.comp σ.toRingHom), E] at nd
  exact not_nodup (inf_ne b ψ) nd

end AutomorphyLifting.CuspidalInductionTower
end
end
