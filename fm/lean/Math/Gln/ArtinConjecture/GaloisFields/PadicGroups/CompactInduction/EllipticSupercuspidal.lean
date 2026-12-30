import Gln.ArtinConjecture.GaloisFields.PadicGroups.CompactInduction.TypeData
import Gln.Functoriality.SmallRank.Adeles.AdelicGroups.IwasawaDecomposition
import Gln.Functoriality.SmallRank.AutomorphicForms.CuspFormVectors.LocalHeckeOperators
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.EllipticImpliesSupercuspidal
open LocalCorrespondence LocalCorrespondence.LF

variable {x : LocalCorrespondence.LF} {n : ℕ}

theorem exists_low {κ : Type} [Field κ] {β : Matrix (Fin n) (Fin n) κ} (hβ : Irreducible β.charpoly) {i : ℕ}
    (h0 : 0 < i) (hi : i < n) : ∃ a c : Fin n, a.val < i ∧ i ≤ c.val ∧ β c a ≠ 0 := by
  by_contra hne
  push Not at hne
  let e := Equiv.sumCompl (fun a : Fin n => a.val < i)
  have hblk : (Matrix.reindex e.symm e.symm β) = Matrix.fromBlocks (Matrix.reindex e.symm e.symm β).toBlocks₁₁
      (Matrix.reindex e.symm e.symm β).toBlocks₁₂ 0 (Matrix.reindex e.symm e.symm β).toBlocks₂₂ := by
    conv_lhs => rw [← Matrix.fromBlocks_toBlocks (Matrix.reindex e.symm e.symm β)]
    congr 1
    ext c a
    exact hne a.1 c.1 a.2 (not_lt.1 c.2)
  have hc := Matrix.charpoly_reindex e.symm β
  rw [hblk, Matrix.charpoly_fromBlocks_zero₂₁] at hc
  rw [← hc] at hβ
  have : Nonempty {a : Fin n // a.val < i} := ⟨⟨⟨0, by omega⟩, h0⟩⟩
  have : Nonempty {a : Fin n // ¬ a.val < i} := ⟨⟨⟨i, hi⟩, lt_irrefl i⟩⟩
  rcases hβ.isUnit_or_isUnit rfl with h | h <;>
  · have hd := Polynomial.natDegree_eq_zero_of_isUnit h
    rw [Matrix.charpoly_natDegree_eq_dim] at hd
    exact Fintype.card_ne_zero hd

theorem upper_conj {i : ℕ} {b : x.G n} (hb : b.val.BlockTriangular id) (u : RamanujanSelberg.Blk n i → x.K) :
    ∃ u' : RamanujanSelberg.Blk n i → x.K, b * RamanujanSelberg.uni u = RamanujanSelberg.uni u' * b := by
  let : Invertible b.val := b.invertible
  have hbi : (b⁻¹).val.BlockTriangular id := by
    rw [Matrix.coe_units_inv]; exact Matrix.blockTriangular_inv_of_blockTriangular hb
  let P : Matrix (Fin n) (Fin n) x.K := b.val * RamanujanSelberg.blk u * (b⁻¹).val
  have hP : ∀ p q : Fin n, ¬(p.val < i ∧ i ≤ q.val) → P p q = 0 := by
    intro p q hpq
    simp only [P, Matrix.mul_apply, Finset.sum_mul]
    refine Finset.sum_eq_zero fun s _ => Finset.sum_eq_zero fun r _ => ?_
    by_cases h1 : r < p
    · rw [hb h1, zero_mul, zero_mul]
    by_cases h2 : q < s
    · rw [hbi h2, mul_zero]
    have : ¬(r.val < i ∧ i ≤ s.val) := by
      rw [Fin.lt_def] at h1 h2; omega
    simp [RamanujanSelberg.blk, this]
  refine ⟨fun p => P p.1.1 p.1.2, ?_⟩
  have hblk : RamanujanSelberg.blk (fun p : RamanujanSelberg.Blk n i => P p.1.1 p.1.2) = P := by
    refine Matrix.ext fun p q => ?_
    simp only [RamanujanSelberg.blk, Matrix.of_apply]
    split_ifs with h
    · rfl
    · exact (hP p q h).symm
  apply Units.ext
  show b.val * (1 + RamanujanSelberg.blk u) = (1 + RamanujanSelberg.blk _) * b.val
  rw [hblk]
  simp only [P, mul_add, add_mul, mul_one, one_mul, Matrix.mul_assoc, Units.inv_mul]

variable (σ : LocalCorrespondence.Irr x n)

def S (i : ℕ) : Submodule ℂ σ.V :=
  Submodule.span ℂ {c | ∃ (u : RamanujanSelberg.Blk n i → x.K) (a : σ.V), c = σ.π (RamanujanSelberg.uni u) a - a}

theorem S_upper {i : ℕ} {b : x.G n} (hb : b.val.BlockTriangular id) {a : σ.V} (ha : a ∈ S σ i) :
    σ.π b a ∈ S σ i := by
  unfold S at ha ⊢
  induction ha using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨u, c, rfl⟩ := hy
    obtain ⟨u', h⟩ := upper_conj hb u
    refine Submodule.subset_span ⟨u', σ.π b c, ?_⟩
    rw [map_sub, ← Module.End.mul_apply, ← map_mul, h, map_mul, Module.End.mul_apply]
  | zero => simp
  | add y z _ _ hy hz => rw [map_add]; exact Submodule.add_mem _ hy hz
  | smul r y _ hy => rw [map_smul]; exact Submodule.smul_mem _ r hy

theorem orbit_span {a : σ.V} (ha : a ≠ 0) {T : Submodule ℂ σ.V} (hT : ∀ g, σ.π g a ∈ T) : T = ⊤ := by
  have hirr := σ.irr
  let W : Subrepresentation σ.π :=
    { toSubmodule := Submodule.span ℂ (Set.range fun g => σ.π g a)
      apply_mem_toSubmodule := fun g y hy => by
        induction hy using Submodule.span_induction with
        | mem y hy =>
          obtain ⟨h, rfl⟩ := hy
          exact Submodule.subset_span ⟨g * h, by simp [map_mul]⟩
        | zero => simp
        | add y z _ _ hy hz => rw [map_add]; exact Submodule.add_mem _ hy hz
        | smul r y _ hy => rw [map_smul]; exact Submodule.smul_mem _ r hy }
  rcases hirr.eq_bot_or_eq_top W with h | h
  · exfalso
    apply ha
    have : a ∈ W.toSubmodule := Submodule.subset_span ⟨1, by simp⟩
    rw [h] at this
    exact (Submodule.mem_bot ℂ).1 this
  · refine eq_top_iff.2 (le_trans ?_ (Submodule.span_le.2 (Set.range_subset_iff.2 hT)))
    have := congrArg Subrepresentation.toSubmodule h
    exact this.ge

theorem compact_translate {i : ℕ} {e : ℕ} {ϖ : x.Kˣ} {ψ₀ : AddChar (ArtinGalois.EllipticPrimeRank.LocalResidueField₂ x) ℂ}
    {β : Matrix (Fin n) (Fin n) (ArtinGalois.EllipticPrimeRank.LocalResidueField₂ x)} {a : σ.V} (hψ : ψ₀ ≠ 1) (hβ : Irreducible β.charpoly)
    (ha : ArtinGalois.EllipticPrimeRank.IsoVec e ϖ ψ₀ β σ a) (h0 : 0 < i) (hi : i < n) (k₀ : GL (Fin n) (x.v.adicCompletionIntegers x.F)) :
    σ.π (GeneralLinearGroup.map (x.v.adicCompletionIntegers x.F).subtype k₀) a ∈ S σ i := by
  let f : x.v.adicCompletionIntegers x.F →+* x.K := (x.v.adicCompletionIntegers x.F).subtype
  let res : x.v.adicCompletionIntegers x.F →+* ArtinGalois.EllipticPrimeRank.LocalResidueField₂ x := IsLocalRing.residue _
  let k : x.G n := GeneralLinearGroup.map f k₀
  let kb : GL (Fin n) (ArtinGalois.EllipticPrimeRank.LocalResidueField₂ x) := GeneralLinearGroup.map res k₀
  have hβ' : Irreducible (kb.val * β * (kb⁻¹).val).charpoly := by
    have := Matrix.charpoly_units_conj kb β
    simp only [Matrix.coe_units_inv] at this ⊢
    rw [this]; exact hβ
  obtain ⟨p, q, hp, hq, hne⟩ := exists_low hβ' h0 hi
  obtain ⟨t, ht⟩ := (AddChar.ne_one_iff.1 hψ)
  obtain ⟨r, hr⟩ := IsLocalRing.residue_surjective (((kb.val * β * (kb⁻¹).val) q p)⁻¹ * t)
  let M : Matrix (Fin n) (Fin n) (x.v.adicCompletionIntegers x.F) := Matrix.single p q r
  let u : RamanujanSelberg.Blk n i → x.K := fun z => ϖ.val ^ (e - 1) * f (M z.1.1 z.1.2)
  have hblk : RamanujanSelberg.blk u = ϖ.val ^ (e - 1) • M.map f := by
    refine Matrix.ext fun y z => ?_
    simp only [RamanujanSelberg.blk, Matrix.of_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, u]
    split_ifs with h
    · rfl
    · have : M y z = 0 := Matrix.single_apply_of_ne (i := p) (j := q) (c := r) y z
        (fun e => h ⟨e.1 ▸ hp, e.2 ▸ hq⟩)
      rw [this, map_zero, mul_zero]
  let Y : Matrix (Fin n) (Fin n) (x.v.adicCompletionIntegers x.F) := (k₀⁻¹).val * M * k₀.val
  have hg : (k⁻¹ * RamanujanSelberg.uni u * k).val = 1 + ϖ.val ^ (e - 1) • Y.map f := by
    have e1 : k.val = k₀.val.map f := rfl
    have e2 : (k⁻¹).val = (k₀⁻¹).val.map f := rfl
    rw [Units.val_mul, Units.val_mul]
    show (k⁻¹).val * (1 + RamanujanSelberg.blk u) * k.val = _
    rw [hblk, mul_add, add_mul, mul_one, Units.inv_mul, Matrix.mul_smul, Matrix.smul_mul, e1, e2,
      Matrix.map_mul, Matrix.map_mul]
  have htr : Matrix.trace (β * Y.map res) = t := by
    have e1 : kb.val = k₀.val.map res := rfl
    have e2 : (kb⁻¹).val = (k₀⁻¹).val.map res := rfl
    have e3 : Matrix.trace (β * Y.map res) = Matrix.trace (kb.val * β * (kb⁻¹).val * M.map res) := by
      simp only [Y, Matrix.map_mul, ← e1, ← e2]
      rw [← Matrix.mul_assoc, Matrix.trace_mul_comm, ← Matrix.mul_assoc, ← Matrix.mul_assoc]
    have e4 : M.map res = Matrix.single p q (res r) := Matrix.map_single p q r res
    rw [e3, e4, Matrix.trace_mul_single]
    rw [show res r = _ from hr]
    exact mul_inv_cancel_left₀ hne t
  have hθ := ha Y _ hg
  rw [show Matrix.trace (β * Y.map (IsLocalRing.residue _)) = t from htr] at hθ
  have hu : σ.π (RamanujanSelberg.uni u) (σ.π k a) = ψ₀ t • σ.π k a := by
    rw [← map_smul, ← hθ, ← Module.End.mul_apply, ← map_mul, ← Module.End.mul_apply, ← map_mul]
    congr 2
    group
  have hmem : σ.π (RamanujanSelberg.uni u) (σ.π k a) - σ.π k a ∈ S σ i := Submodule.subset_span ⟨u, σ.π k a, rfl⟩
  rw [hu] at hmem
  have h' := Submodule.smul_mem _ (ψ₀ t - 1)⁻¹ hmem
  have he : ψ₀ t • σ.π k a - σ.π k a = (ψ₀ t - 1) • σ.π k a := by rw [sub_smul, one_smul]
  rw [he, smul_smul, inv_mul_cancel₀ (sub_ne_zero.2 ht), one_smul] at h'
  exact h'

theorem main (e : ℕ) (h : ArtinGalois.EllipticPrimeRank.Ell e σ) : σ.SC := by
  obtain ⟨_, ϖ, ψ₀, β, a, _, hψ, hβ, ha0, ha⟩ := h
  intro i h0 hi
  show S σ i = ⊤
  refine orbit_span σ ha0 fun g => ?_
  obtain ⟨k, hk, H⟩ := SymplecticTransfer.exists_upper g n
  rw [← RamanujanSelberg.HeckeCosetSatake.integralGeneralLinearAt_eq_integralGL] at hk
  obtain ⟨k₀, hk₀⟩ := inv_mem hk
  have hb : (g * k).val.BlockTriangular id := fun p q hpq => H p q hpq (by omega)
  have := S_upper σ hb (compact_translate σ hψ hβ ha h0 hi k₀)
  rw [hk₀, ← Module.End.mul_apply, ← map_mul, mul_inv_cancel_right] at this
  exact this

end ArtinGaloisProofs.EllipticImpliesSupercuspidal

namespace ArtinGalois.EllipticWhittakerLocal

theorem ellipticSupercuspidalClaim_holds : ArtinGalois.EllipticWhittakerLocal.EllipticSupercuspidalClaim := by
  unfold ArtinGalois.EllipticWhittakerLocal.EllipticSupercuspidalClaim ArtinGalois.EllipticWhittakerLocal.EllipticLevelIsSupercuspidal
  intro x n e σ _ h
  exact ArtinGaloisProofs.EllipticImpliesSupercuspidal.main σ e h

end ArtinGalois.EllipticWhittakerLocal
