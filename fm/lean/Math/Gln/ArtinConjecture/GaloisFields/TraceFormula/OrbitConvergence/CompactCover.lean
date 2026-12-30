import Gln.ArtinConjecture.GaloisFields.Adeles.Unimodularity.Unitriangular
import Gln.Functoriality.SmallRank.AutomorphicForms.AdelicDefinitionsGL2.FundamentalDomain
set_option autoImplicit false
open NumberField Matrix MeasureTheory Topology
noncomputable section
namespace ArtinGaloisProofs.OrbitalConvergence
open ArtinGalois.AdelicMeasuresSpectralDensities
variable {k : Type} [Field k] [NumberField k] {N : ℕ}

theorem row_rep (u : Matrix (Fin N) (Fin N) (RamanujanSelberg.Ad k)) (hl : ∀ l j : Fin N, j < l → u l j = 0)
    (hd : ∀ j, u j j = 1) (i : Fin N) :
    ∃ r : Fin N → k, r i = 1 ∧ (∀ l, l < i → r l = 0) ∧
      ∀ j, i < j → (∑ l, algebraMap k (RamanujanSelberg.Ad k) (r l) * u l j) ∈ GT.San.D0 k := by
  have key : ∀ m : ℕ, ∃ r : Fin N → k, r i = 1 ∧ (∀ l, l < i → r l = 0) ∧
      (∀ l : Fin N, m ≤ l.val → l ≠ i → r l = 0) ∧
      ∀ j : Fin N, i < j → j.val < m → (∑ l, algebraMap k (RamanujanSelberg.Ad k) (r l) * u l j) ∈ GT.San.D0 k := by
    intro m
    induction m with
    | zero =>
      refine ⟨fun l => if l = i then 1 else 0, by simp, fun l hl => by simp [ne_of_lt hl],
        fun l _ hl => by simp [hl], fun j _ hj => absurd hj (Nat.not_lt_zero _)⟩
    | succ m ih =>
      obtain ⟨r, h1, h2, h3, h4⟩ := ih
      by_cases hm : ∃ _ : m < N, i.val < m
      · obtain ⟨hN, him⟩ := hm
        obtain ⟨c, hc⟩ := GT.San.exists_rep (K := k) (∑ l, algebraMap k (RamanujanSelberg.Ad k) (r l) * u l ⟨m, hN⟩)
        have hne : (⟨m, hN⟩ : Fin N) ≠ i := fun h => by rw [← h] at him; exact lt_irrefl _ him
        have hrjm : r ⟨m, hN⟩ = 0 := h3 ⟨m, hN⟩ le_rfl hne
        refine ⟨fun l => if l = ⟨m, hN⟩ then c else r l, ?_, ?_, ?_, ?_⟩
        · simp [Ne.symm hne, h1]
        · intro l hl
          have : l ≠ ⟨m, hN⟩ := fun h => by
            rw [h, Fin.lt_def] at hl; exact absurd (hl.trans him) (lt_irrefl _)
          simp [this, h2 l hl]
        · intro l hl hli
          have : l ≠ ⟨m, hN⟩ := fun h => by rw [h] at hl; exact absurd hl (by simp)
          simp only [this, if_false]; exact h3 l (by omega) hli
        · intro j hij hj
          have hsum : (∑ l, algebraMap k (RamanujanSelberg.Ad k) (if l = ⟨m, hN⟩ then c else r l) * u l j) =
              (∑ l, algebraMap k (RamanujanSelberg.Ad k) (r l) * u l j) + algebraMap k (RamanujanSelberg.Ad k) c * u ⟨m, hN⟩ j := by
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ ⟨m, hN⟩),
              ← Finset.add_sum_erase _ _ (Finset.mem_univ ⟨m, hN⟩),
              Finset.sum_congr rfl (fun l hl => by rw [if_neg (Finset.ne_of_mem_erase hl)])]
            simp only [if_true, hrjm, map_zero, zero_mul, zero_add]
            ring
          rw [hsum]
          rcases Nat.lt_or_ge j.val m with hjm' | hjm'
          · have : u ⟨m, hN⟩ j = 0 := hl ⟨m, hN⟩ j (by rw [Fin.lt_def]; exact hjm')
            rw [this, mul_zero, add_zero]; exact h4 j hij hjm'
          · have : j = ⟨m, hN⟩ := Fin.ext (by simp only; omega)
            rw [this, hd, mul_one, add_comm]; exact hc
      · refine ⟨r, h1, h2, fun l hl hli => h3 l (by omega) hli, fun j hij hj => ?_⟩
        rcases Nat.lt_or_ge j.val m with hjm' | hjm'
        · exact h4 j hij hjm'
        · exact absurd ⟨(by omega : m < N), (by rw [Fin.lt_def] at hij; omega)⟩ hm
  obtain ⟨r, h1, h2, -, h4⟩ := key N
  exact ⟨r, h1, h2, fun j hij => h4 j hij j.isLt⟩

theorem cover (u : AdelicUpperUnipotent k N) : ∃ h : (RationalGeneralLinear k N).subgroupOf (AdelicUpperUnipotent k N),
    ∀ i j : Fin N, i < j → (h • u).1.val i j ∈ GT.San.D0 k := by
  have hu : u.1 ∈ ArtinGaloisProofs.a12_unimod.Uset k N := by rw [← ArtinGaloisProofs.a12_unimod.adelicUnitriangular_eq]; exact u.2
  have hl : ∀ l j : Fin N, j < l → u.1.val l j = 0 := fun l j h => hu.1 h
  have hd : ∀ j, u.1.val j j = 1 := hu.2
  choose r hr1 hr2 hr3 using row_rep u.1.val hl hd
  let M : Matrix (Fin N) (Fin N) k := Matrix.of fun i l => r i l
  have hMt : M.BlockTriangular id := fun i l h => hr2 i l h
  have hMdet : M.det = 1 := by
    rw [Matrix.det_of_upperTriangular hMt]; simp [M, hr1]
  let γ0 : GL (Fin N) k := ((Matrix.isUnit_iff_isUnit_det M).2 (by rw [hMdet]; exact isUnit_one)).unit
  let γ : RamanujanSelberg.G k N := GeneralLinearGroup.map (algebraMap k (RamanujanSelberg.Ad k)) γ0
  have hγv : ∀ i l, γ.val i l = algebraMap k (RamanujanSelberg.Ad k) (r i l) := fun i l => rfl
  have hγU : γ ∈ AdelicUpperUnipotent k N := by
    rw [ArtinGaloisProofs.a12_unimod.adelicUnitriangular_eq]
    refine ⟨fun i l h => ?_, fun i => ?_⟩
    · rw [hγv, hr2 i l h, map_zero]
    · rw [hγv, hr1, map_one]
  have hγQ : γ ∈ RationalGeneralLinear k N := ⟨γ0, rfl⟩
  refine ⟨⟨⟨γ, hγU⟩, Subgroup.mem_subgroupOf.2 hγQ⟩, fun i j hij => ?_⟩
  show (γ * u.1).val i j ∈ _
  rw [Units.val_mul, Matrix.mul_apply]
  simp only [hγv]
  exact hr3 i j hij

def UnipotentEntriesIn (C : Set (RamanujanSelberg.Ad k)) : Set (AdelicUpperUnipotent k N) := {u | ∀ i j : Fin N, i < j → u.1.val i j ∈ C}

theorem isCompact_unipotentEntriesIn {C : Set (RamanujanSelberg.Ad k)} (hC : IsCompact C) : IsCompact (UnipotentEntriesIn (N := N) C) := by
  let C' : Set (RamanujanSelberg.Ad k) := C ∪ {0, 1}
  have hC' : IsCompact C' := hC.union ((Set.finite_singleton (1 : RamanujanSelberg.Ad k)).insert 0).isCompact
  let Mc : Set (Matrix (Fin N) (Fin N) (RamanujanSelberg.Ad k)) := Set.univ.pi fun _ => Set.univ.pi fun _ => C'
  have hMc : IsCompact Mc := isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => hC'
  let Q : Set (Matrix (Fin N) (Fin N) (RamanujanSelberg.Ad k) × (Matrix (Fin N) (Fin N) (RamanujanSelberg.Ad k))ᵐᵒᵖ) :=
    Mc ×ˢ (MulOpposite.op '' (Matrix.adjugate '' Mc))
  have hQ : IsCompact Q :=
    hMc.prod ((hMc.image (continuous_id.matrix_adjugate)).image MulOpposite.continuous_op)
  let KG : Set (RamanujanSelberg.G k N) := {g | g ∈ AdelicUpperUnipotent k N ∧ ∀ i j : Fin N, i < j → g.val i j ∈ C}
  have hcl : IsClosed KG := by
    have e : KG = (AdelicUpperUnipotent k N : Set (RamanujanSelberg.G k N)) ∩ ⋂ i, ⋂ j, ⋂ (_ : i < j), {g : RamanujanSelberg.G k N | g.val i j ∈ C} := by
      ext g; simp [KG]
    rw [e]
    exact ArtinGaloisProofs.a12_unimod.U_closed.inter (isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun _ =>
      hC.isClosed.preimage (Units.continuous_val.matrix_elem i j))
  have hsub : KG ⊆ Units.embedProduct _ ⁻¹' Q := by
    intro g hg
    have hu : g ∈ ArtinGaloisProofs.a12_unimod.Uset k N := by rw [← ArtinGaloisProofs.a12_unimod.adelicUnitriangular_eq]; exact hg.1
    have hval : g.val ∈ Mc := by
      intro i _ j _
      rcases lt_trichotomy i j with h | h | h
      · exact Or.inl (hg.2 i j h)
      · subst h; exact Or.inr (Or.inr (hu.2 i))
      · exact Or.inr (Or.inl (hu.1 h))
    have hinv : ((g⁻¹ : RamanujanSelberg.G k N) : Matrix (Fin N) (Fin N) (RamanujanSelberg.Ad k)) = g.val.adjugate := by
      rw [Matrix.coe_units_inv, Matrix.inv_def, Matrix.det_of_upperTriangular hu.1]
      simp [hu.2]
    refine ⟨hval, ⟨g.val.adjugate, ⟨g.val, hval, rfl⟩, ?_⟩⟩
    rw [← hinv]; rfl
  have hKG : IsCompact KG :=
    (Units.isClosedEmbedding_embedProduct.isCompact_preimage hQ).of_isClosed_subset hcl hsub
  have e : UnipotentEntriesIn (N := N) C = Subtype.val ⁻¹' KG := by
    ext u; simp [UnipotentEntriesIn, KG, u.2]
  rw [e]
  exact ArtinGaloisProofs.a12_unimod.U_closed.isClosedEmbedding_subtypeVal.isCompact_preimage hKG

end ArtinGaloisProofs.OrbitalConvergence
