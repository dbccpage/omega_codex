import Gln.Functoriality.SmallRank.EtaleCohomology.DworkFamily.DiagonalHypersurfaceVanishing
section

open CharactersWithLocalConditions AutomorphyLiftingStatement
open scoped Classical
noncomputable section
namespace DworkFamily.G
namespace DworkFibreLabels
open DworkFibreRepresentation

section lab
variable {M n u : ℕ}

theorem u_unit (h : DworkFamily.Par (M + 1) n u) : IsUnit (u : ZMod (M + 1)) := by
  have : 0 < orderOf (u : ZMod (M + 1)) := by rw [h.ord]; exact h.np.pos
  exact (orderOf_pos_iff.1 this).isUnit

theorem mulPerm_val_cast {b : ZMod (M + 1)} (hb : IsUnit b) (k : Fin (M + 1)) :
    (((pm M b k).val : ℕ) : ZMod (M + 1)) = b * ((k.val : ℕ) : ZMod (M + 1)) := by
  have e : ∀ x : ZMod (M + 1), ((ZMod.val x : ℕ) : ZMod (M + 1)) = x := ZMod.natCast_zmod_val
  have hp : pm M b = (Units.mulLeft hb.unit : Equiv.Perm (ZMod (M + 1))) := dif_pos hb
  have hk : pm M b k = (b * (show ZMod (M + 1) from k) : ZMod (M + 1)) :=
    congrArg (fun p : Equiv.Perm (Fin (M + 1)) => p k) hp
  rw [hk]
  show ((ZMod.val (b * (show ZMod (M + 1) from k)) : ℕ) : ZMod (M + 1)) =
    b * ((ZMod.val (show ZMod (M + 1) from k) : ℕ) : ZMod (M + 1))
  rw [e, e]

theorem memPowersMod_of_pow_mul (h : DworkFamily.Par (M + 1) n u) {m : ℕ} (hm : m < n) {κ : ZMod (M + 1)}
    (hA : DworkFamily.MemPowersMod (M + 1) n u ((u : ZMod (M + 1)) ^ m * κ)) : DworkFamily.MemPowersMod (M + 1) n u κ := by
  obtain ⟨i, -, e⟩ := hA
  have hn : (u : ZMod (M + 1)) ^ n = 1 := by rw [← h.ord]; exact pow_orderOf_eq_one _
  have h1 : κ = (u : ZMod (M + 1)) ^ (i + (n - m)) := by
    calc κ = (u : ZMod (M + 1)) ^ (n - m + m) * κ := by rw [Nat.sub_add_cancel hm.le, hn, one_mul]
      _ = (u : ZMod (M + 1)) ^ (n - m) * ((u : ZMod (M + 1)) ^ m * κ) := by rw [pow_add, mul_assoc]
      _ = _ := by rw [e, ← pow_add, Nat.add_comm (n - m) i]
  refine ⟨(i + (n - m)) % n, Nat.mod_lt _ h.np.pos, ?_⟩
  have h2 := pow_mod_orderOf (u : ZMod (M + 1)) (i + (n - m))
  rw [h.ord] at h2
  rw [h1, h2]

theorem exists_k (h : DworkFamily.Par (M + 1) n u) : ∃ κ : ZMod (M + 1), κ ≠ 0 ∧ ¬ DworkFamily.MemPowersMod (M + 1) n u κ := by
  by_contra hc
  push Not at hc
  have : Fact (1 < M + 1) := ⟨by have := h.three; omega⟩
  set S : Finset (ZMod (M + 1)) := (Finset.range n).image fun i => (u : ZMod (M + 1)) ^ i with hS
  have hcard : S.card = n := by
    rw [hS, Finset.card_image_of_injOn, Finset.card_range]
    intro x hx y hy e
    have := pow_injOn_Iio_orderOf (x := (u : ZMod (M + 1)))
    rw [h.ord] at this
    exact this (by simpa using hx) (by simpa using hy) e
  have h0 : (0 : ZMod (M + 1)) ∉ S := by
    intro h0
    obtain ⟨i, -, e⟩ := Finset.mem_image.1 h0
    exact ((u_unit h).pow i).ne_zero e
  have hu : Finset.univ = insert (0 : ZMod (M + 1)) S := by
    ext κ
    simp only [Finset.mem_univ, Finset.mem_insert, true_iff]
    by_cases e : κ = 0
    · exact Or.inl e
    · obtain ⟨i, hi, e'⟩ := hc κ e
      exact Or.inr (Finset.mem_image.2 ⟨i, Finset.mem_range.2 hi, e'.symm⟩)
  have h2 := congrArg Finset.card hu
  rw [Finset.card_insert_of_notMem h0, hcard, Finset.card_univ, ZMod.card] at h2
  obtain ⟨x, hx⟩ := h.odd
  obtain ⟨y, hy⟩ := h.np.odd_of_ne_two h.n2
  omega

theorem labelNat_zero : DworkFamily.labelNat (M + 1) n u 0 = 0 := by
  simp [DworkFamily.labelNat, DworkFamily.lab]

theorem labelNat_eq_val_of_not_memPowersMod {k : Fin (M + 1)} (h0 : ((k.val : ℕ) : ZMod (M + 1)) ≠ 0)
    (hA : ¬ DworkFamily.MemPowersMod (M + 1) n u ((k.val : ℕ) : ZMod (M + 1))) :
    DworkFamily.labelNat (M + 1) n u k = ZMod.val ((k.val : ℕ) : ZMod (M + 1)) := by
  unfold DworkFamily.labelNat DworkFamily.lab
  rw [if_neg (by tauto)]

theorem ex_xi (l : ℕ) [Fact l.Prime] (j : Qb →+* Ql l) (h : DworkFamily.Par (M + 1) n u) {m : ℕ} (hm0 : 0 < m) (hm : m < n) :
    ∃ ξ0 ∈ DiagonalProductOneGroup M, diagonalCharacterValue l j (fun k => DworkFamily.labelNat (M + 1) n u (pm M ((u : ZMod (M + 1)) ^ m) k)) ξ0 ≠
      diagonalCharacterValue l j (DworkFamily.labelNat (M + 1) n u) ξ0 := by
  obtain ⟨κ, hk0, hkA⟩ := exists_k h
  obtain ⟨ζ, hζ⟩ := prim M
  have hζ0 : ζ ≠ 0 := hζ.ne_zero (Nat.succ_ne_zero _)
  obtain ⟨k, hk⟩ : ∃ k : Fin (M + 1), ((k.val : ℕ) : ZMod (M + 1)) = κ := ⟨κ, ZMod.natCast_zmod_val κ⟩
  have hkne : k ≠ 0 := fun e => hk0 (by rw [← hk, e]; simp)
  have hb : IsUnit ((u : ZMod (M + 1)) ^ m) := (u_unit h).pow m
  set b := (u : ZMod (M + 1)) ^ m with hbd
  let ξ0 : Fin (M + 1) → Qb := fun i => if i = k then ζ else if i = 0 then ζ⁻¹ else 1
  have hx0 : ξ0 0 = ζ⁻¹ := by simp [ξ0, hkne.symm]
  have hxk : ξ0 k = ζ := by simp [ξ0]
  have hxo : ∀ i, i ≠ k → i ≠ 0 → ξ0 i = 1 := fun i h1 h2 => by simp [ξ0, h1, h2]
  have hmem : ξ0 ∈ DiagonalProductOneGroup M := by
    refine ⟨fun i => ?_, ?_⟩
    · by_cases h1 : i = k
      · rw [h1, hxk]; exact hζ.pow_eq_one
      · by_cases h2 : i = 0
        · rw [h2, hx0, inv_pow, hζ.pow_eq_one, inv_one]
        · rw [hxo i h1 h2, one_pow]
    · rw [Finset.prod_eq_mul k 0 hkne (fun i _ hi => hxo i hi.1 hi.2) (fun h => absurd (Finset.mem_univ _) h)
        (fun h => absurd (Finset.mem_univ _) h), hxk, hx0,
        mul_inv_cancel₀ hζ0]
  have hchv : ∀ a' : Fin (M + 1) → ℕ, a' 0 = 0 → diagonalCharacterValue l j a' ξ0 = j ζ ^ a' k := fun a' h0 => by
    unfold diagonalCharacterValue
    rw [Finset.prod_eq_single k, hxk]
    · intro i _ hi
      by_cases h2 : i = 0
      · rw [h2, h0, pow_zero]
      · rw [hxo i hi h2, map_one, one_pow]
    · simp
  have hp0 : pm M b 0 = 0 := by
    have := mulPerm_val_cast hb 0
    simp only [Fin.val_zero, Nat.cast_zero, mul_zero] at this
    have h3 := (ZMod.natCast_eq_zero_iff _ _).1 this
    exact Fin.ext (Nat.eq_zero_of_dvd_of_lt h3 (pm M b 0).isLt)
  refine ⟨ξ0, hmem, ?_⟩
  rw [hchv _ (by simp only [hp0, labelNat_zero]), hchv _ labelNat_zero, labelNat_eq_val_of_not_memPowersMod (k := k) (by rwa [hk]) (by rwa [hk])]
  have hbk : (((pm M b k).val : ℕ) : ZMod (M + 1)) = b * κ := by rw [mulPerm_val_cast hb, hk]
  have hbk0 : b * κ ≠ 0 := fun e => hk0 ((hb.mul_right_eq_zero).1 e)
  rw [labelNat_eq_val_of_not_memPowersMod (k := pm M b k) (by rw [hbk]; exact hbk0) (by rw [hbk]; exact fun e => hkA (memPowersMod_of_pow_mul h hm e)), hbk, hk]
  intro e
  have e1 : ζ ^ ZMod.val (b * κ) = ζ ^ ZMod.val κ := by
    apply j.injective
    simpa only [map_pow] using e
  have e2 := hζ.pow_inj (ZMod.val_lt _) (ZMod.val_lt _) e1
  have e3 : b * κ = κ := ZMod.val_injective _ e2
  have e4 : (1 - b) * κ = 0 := by rw [sub_mul, one_mul, e3, sub_self]
  exact hk0 (((h.unit m hm0 hm).mul_right_eq_zero).1 e4)
end lab

section sys
variable {l : ℕ} [Fact l.Prime] {M n u : ℕ} {W : Type} [AddCommGroup W] [Module (Ql l) W]
  {L : Submodule (Ol l) W} {D : (Fin (M + 1) → Qb) → (W →ₗ[Ql l] W)} {P : ZMod (M + 1) → (W →ₗ[Ql l] W)}
  (j : Qb →+* Ql l) (hs : Sys l n u L D P)
include hs

theorem projector_comp_permutation (a : Fin (M + 1) → ℕ) {b : ZMod (M + 1)} (hb : DworkFamily.MemPowersMod (M + 1) n u b) :
    CharacterProjector l j a D ∘ₗ P b = P b ∘ₗ CharacterProjector l j (fun k => a (pm M b k)) D := by
  rw [characterAverage_eq_smul_sum, characterAverage_eq_smul_sum, LinearMap.smul_comp, LinearMap.comp_smul, sum_comp', comp_sum']
  congr 1
  rw [← sum_diagonalProductOneFinset_comp_perm (pm M b) (fun ξ => P b ∘ₗ (diagonalCharacterValue l j (fun k => a (pm M b k)) ξ • D ξ))]
  refine Finset.sum_congr rfl fun ξ hξ => ?_
  rw [LinearMap.smul_comp, LinearMap.comp_smul, diagonalCharacter_comp_perm, hs.PD b hb ξ (mem_HF.1 hξ)]

theorem projector_fixes_symmetrisation {v : W} (hv : CharacterProjector l j (DworkFamily.labelNat (M + 1) n u) D v = v) :
    CharacterProjector l j (DworkFamily.labelNat (M + 1) n u) D (SumOverPowers l n u P v) = v := by
  have hn : 0 < n := hs.par.np.pos
  unfold SumOverPowers
  rw [LinearMap.sum_apply, map_sum, Finset.sum_eq_single 0]
  · rw [pow_zero, hs.P1, LinearMap.id_apply, hv]
  · intro m hm hm0
    have hmn := Finset.mem_range.1 hm
    obtain ⟨ξ0, h0, hne⟩ := ex_xi l j hs.par (Nat.pos_of_ne_zero hm0) hmn
    have hz := E_orth j _ hs.Dm _ h0 hne
    have h1 := LinearMap.congr_fun (projector_comp_permutation j hs (DworkFamily.labelNat (M + 1) n u) (b := (u : ZMod (M + 1)) ^ m) ⟨m, hmn, rfl⟩) v
    rw [LinearMap.comp_apply, LinearMap.comp_apply] at h1
    rw [h1]
    conv_lhs => rw [← hv]
    have h2 := LinearMap.congr_fun hz v
    rw [LinearMap.comp_apply] at h2
    rw [h2]
    simp
  · intro h0
    exact absurd (Finset.mem_range.2 hn) h0

theorem eigenProjector_mem_lattice {v : W} (a : Fin (M + 1) → ℕ) (hv : v ∈ L) : CharacterProjector l j a D v ∈ L := by
  rw [characterAverage_eq_smul_sum, LinearMap.smul_apply, LinearMap.sum_apply]
  refine L.smul_mem (⟨_, inv_card_diagonalGroup_mem_integers l hs.lN⟩ : Ol l) (L.sum_mem fun ξ hξ => ?_)
  exact L.smul_mem (⟨_, diagonalCharacter_mem_integers l j a (mem_HF.1 hξ)⟩ : Ol l) (hs.DL ξ (mem_HF.1 hξ) v hv)

omit j in
theorem SL {v : W} (hv : v ∈ L) : SumOverPowers l n u P v ∈ L := by
  unfold SumOverPowers
  rw [LinearMap.sum_apply]
  exact L.sum_mem fun m hm => hs.PermMem _ ⟨m, Finset.mem_range.1 hm, rfl⟩ v hv

theorem mem_symmetrisedLattice_iff (v : W) : v ∈ SymmetrisedEigenlattice l j n u L D P ↔
    ∃ w ∈ L, CharacterProjector l j (DworkFamily.labelNat (M + 1) n u) D w = w ∧ SumOverPowers l n u P w = v := by
  have hEE := fun x => LinearMap.congr_fun (projector_idempotent j (DworkFamily.labelNat (M + 1) n u) hs.Dm) x
  simp only [LinearMap.comp_apply] at hEE
  constructor
  · rintro ⟨hL, x, rfl⟩
    simp only [LinearMap.comp_apply] at hL ⊢
    refine ⟨_, eigenProjector_mem_lattice j hs _ hL, hEE _, ?_⟩
    rw [projector_fixes_symmetrisation j hs (hEE x)]
  · rintro ⟨w, hw, hE, rfl⟩
    exact ⟨SL hs hw, w, by rw [LinearMap.comp_apply, hE]⟩
end sys

end DworkFibreLabels
end DworkFamily.G
end
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement
open scoped Classical
noncomputable section
namespace DworkFamily.G
namespace DworkFibreLabels
open DworkFibreRepresentation

section sys
variable {l : ℕ} [Fact l.Prime] {M n u : ℕ} {W : Type} [AddCommGroup W] [Module (Ql l) W]
  {L : Submodule (Ol l) W} {D : (Fin (M + 1) → Qb) → (W →ₗ[Ql l] W)} {P : ZMod (M + 1) → (W →ₗ[Ql l] W)}
  (j : Qb →+* Ql l) (hs : Sys l n u L D P)
include hs

theorem symmetrisedLattice_fg : (SymmetrisedEigenlattice l j n u L D P).FG := by
  have e : SymmetrisedEigenlattice l j n u L D P = ((L.map ((CharacterProjector l j (DworkFamily.labelNat (M + 1) n u) D).restrictScalars (Ol l))).map
      ((SumOverPowers l n u P).restrictScalars (Ol l))) := by
    have hEE := fun x => LinearMap.congr_fun (projector_idempotent j (DworkFamily.labelNat (M + 1) n u) hs.Dm) x
    simp only [LinearMap.comp_apply] at hEE
    ext v
    rw [mem_symmetrisedLattice_iff j hs]
    constructor
    · rintro ⟨w, hw, hE, rfl⟩
      exact ⟨w, ⟨w, hw, hE⟩, rfl⟩
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨_, eigenProjector_mem_lattice j hs _ hx, hEE x, rfl⟩
  rw [e]
  exact (hs.fg.map _).map _

omit hs j in
theorem tors_free (K : Submodule (Ol l) W) : Submodule.torsion (Ol l) K = ⊥ := by
  refine eq_bot_iff.2 fun x hx => ?_
  obtain ⟨a, ha⟩ := (Submodule.mem_torsion_iff x).1 hx
  have h1 : ((a : Ol l) : Ql l) • (x : W) = 0 := congrArg Subtype.val ha
  have h2 : ((a : Ol l) : Ql l) ≠ 0 := fun e =>
    nonZeroDivisors.ne_zero a.2 (Subtype.ext e)
  exact Subtype.ext ((smul_eq_zero.1 h1).resolve_left h2)

theorem symmetrisedLattice_basis_linearIndependent_span {m : ℕ} (b : Module.Basis (Fin m) (Ol l) (SymmetrisedEigenlattice l j n u L D P)) :
    LinearIndependent (Ql l) (fun i => (b i : W)) ∧
      Submodule.span (Ql l) (Set.range fun i => (b i : W)) = SymmetrisedEigenspace l j n u D P := by
  refine ⟨?_, le_antisymm ?_ ?_⟩
  · have h1 : LinearIndependent (Ol l) (fun i => (b i : W)) :=
      b.linearIndependent.map' (SymmetrisedEigenlattice l j n u L D P).subtype (Submodule.ker_subtype _)
    exact (LinearIndependent.iff_fractionRing (Ol l) (Ql l)).1 h1
  · refine Submodule.span_le.2 ?_
    rintro _ ⟨i, rfl⟩
    exact (b i).2.2
  · rintro _ ⟨y, rfl⟩
    set B := Submodule.span (Ql l) (Set.range fun i => (b i : W)) with hB
    have hL : ∀ x ∈ L, (SumOverPowers l n u P ∘ₗ CharacterProjector l j (DworkFamily.labelNat (M + 1) n u) D) x ∈ B := fun x hx => by
      have hEE := LinearMap.congr_fun (projector_idempotent j (DworkFamily.labelNat (M + 1) n u) hs.Dm) x
      rw [LinearMap.comp_apply] at hEE
      have h1 : (SumOverPowers l n u P ∘ₗ CharacterProjector l j (DworkFamily.labelNat (M + 1) n u) D) x ∈ SymmetrisedEigenlattice l j n u L D P :=
        (mem_symmetrisedLattice_iff j hs _).2 ⟨_, eigenProjector_mem_lattice j hs _ hx, hEE, rfl⟩
      have h2 := b.linearCombination_repr ⟨_, h1⟩
      have h3 := congrArg Subtype.val h2
      simp only [] at h3
      rw [← h3, Finsupp.linearCombination_apply, Finsupp.sum, Submodule.coe_sum]
      refine B.sum_mem fun i _ => ?_
      exact B.smul_mem ((b.repr ⟨_, h1⟩ i : Ol l) : Ql l) (Submodule.subset_span ⟨i, rfl⟩)
    have hT : (⊤ : Submodule (Ql l) W) ≤ B.comap (SumOverPowers l n u P ∘ₗ CharacterProjector l j (DworkFamily.labelNat (M + 1) n u) D) := by
      rw [← hs.span]
      exact Submodule.span_le.2 fun x hx => hL x hx
    exact hT Submodule.mem_top

theorem symmetrisedLattice_nonempty_basis : Nonempty (Module.Basis (Fin (Module.finrank (Ql l) (SymmetrisedEigenspace l j n u D P))) (Ol l) (SymmetrisedEigenlattice l j n u L D P)) := by
  have : Module.Finite (Ol l) (SymmetrisedEigenlattice l j n u L D P) := Module.Finite.iff_fg.2 (symmetrisedLattice_fg j hs)
  have : Module.Flat (Ol l) (SymmetrisedEigenlattice l j n u L D P) :=
    Module.Flat.flat_iff_torsion_eq_bot_of_isBezout.2 (tors_free _)
  have : Module.Free (Ol l) (SymmetrisedEigenlattice l j n u L D P) := Module.free_of_flat_of_isLocalRing
  let b0 := (Module.Free.chooseBasis (Ol l) (SymmetrisedEigenlattice l j n u L D P)).reindex
    (Fintype.equivFin (Module.Free.ChooseBasisIndex (Ol l) (SymmetrisedEigenlattice l j n u L D P)))
  obtain ⟨h1, h2⟩ := symmetrisedLattice_basis_linearIndependent_span j hs b0
  have h3 := finrank_span_eq_card h1
  rw [h2, Fintype.card_fin] at h3
  exact ⟨b0.reindex (finCongr h3.symm)⟩
end sys
end DworkFibreLabels

open DworkFibreRepresentation DworkFibreLabels in
theorem eigenProjectorBasicFacts_holds : T.EigenProjectorBasicFacts := by
  intro l _ M n u W _ _ L D P j hs E S
  exact ⟨projector_idempotent j _ hs.Dm, fun v hv => eigenProjector_mem_lattice j hs _ hv, fun ξ hξ => operator_comp_projector j _ hs.Dm hξ, fun v hv => projector_fixes_symmetrisation j hs hv,
    fun v => mem_symmetrisedLattice_iff j hs v⟩

open DworkFibreRepresentation DworkFibreLabels in
theorem symmetrisedLatticeFree_holds : T.SymmetrisedLatticeFree := by
  intro l _ M n u W _ _ L D P j hs
  exact ⟨symmetrisedLattice_nonempty_basis j hs, fun b => symmetrisedLattice_basis_linearIndependent_span j hs b⟩

end DworkFamily.G

end
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement
open scoped Classical
noncomputable section
namespace DworkFamily.G
namespace FermatFibreRanks
open DworkFibreRepresentation

section ar
variable {M n u : ℕ}

def fk (x : ZMod (M + 1)) : Fin (M + 1) := ⟨x.val, ZMod.val_lt x⟩
theorem fk_val_cast (x : ZMod (M + 1)) : (((fk x).val : ℕ) : ZMod (M + 1)) = x := ZMod.natCast_zmod_val x

theorem sum_fin (f : ZMod (M + 1) → ZMod (M + 1)) :
    ∑ k : Fin (M + 1), f ((k.val : ℕ) : ZMod (M + 1)) = ∑ x, f x := by
  refine Fintype.sum_equiv (ZMod.finEquiv (M + 1)).toEquiv _ _ fun k => ?_
  show _ = f (ZMod.finEquiv (M + 1) k)
  rw [zmod_finEquiv_eq_val]

theorem sum_self (h : Odd (M + 1)) : ∑ x : ZMod (M + 1), x = 0 := by
  have e : ∑ x : ZMod (M + 1), x = - ∑ x : ZMod (M + 1), x := by
    rw [← Finset.sum_neg_distrib]
    exact Fintype.sum_equiv (Equiv.neg _) _ _ fun x => by simp
  obtain ⟨t, ht⟩ := h
  set s := ∑ x : ZMod (M + 1), x
  have h2 : 2 * s = 0 := by linear_combination e
  have hN : ((2 * t + 1 : ℕ) : ZMod (M + 1)) = 0 := by rw [← ht]; exact ZMod.natCast_self _
  push_cast at hN
  linear_combination s * hN - (t : ZMod (M + 1)) * h2

theorem label_eq_sub_ite₂ (x : ZMod (M + 1)) :
    DworkFamily.lab (M + 1) n u x = x - if DworkFamily.MemPowersMod (M + 1) n u x then x else 0 := by
  unfold DworkFamily.lab
  by_cases h0 : x = 0 <;> by_cases h1 : DworkFamily.MemPowersMod (M + 1) n u x <;> simp [h0, h1]

theorem pow_inj (hP : DworkFamily.Par (M + 1) n u) : Set.InjOn (fun i => (u : ZMod (M + 1)) ^ i) (Finset.range n : Set ℕ) := by
  intro a ha b hb e
  refine pow_injOn_Iio_orderOf (x := (u : ZMod (M + 1))) ?_ ?_ e
  · simpa [hP.ord] using ha
  · simpa [hP.ord] using hb

theorem sum_A (hP : DworkFamily.Par (M + 1) n u) :
    ∑ x : ZMod (M + 1), (if DworkFamily.MemPowersMod (M + 1) n u x then x else 0) = 0 := by
  have hf : (Finset.univ.filter fun x : ZMod (M + 1) => DworkFamily.MemPowersMod (M + 1) n u x) =
      (Finset.range n).image fun i => (u : ZMod (M + 1)) ^ i := by
    ext x
    rw [Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨-, i, h, rfl⟩
      exact ⟨i, Finset.mem_range.2 h, rfl⟩
    · rintro ⟨i, h, rfl⟩
      exact ⟨Finset.mem_univ _, i, Finset.mem_range.1 h, rfl⟩
  rw [← Finset.sum_filter, hf, Finset.sum_image (pow_inj hP)]
  have hn : 1 < n := hP.np.one_lt
  have e1 : (u : ZMod (M + 1)) ^ n = 1 := by rw [← hP.ord]; exact pow_orderOf_eq_one _
  have g := geom_sum_mul (u : ZMod (M + 1)) n
  rw [e1, sub_self] at g
  have hu : IsUnit ((u : ZMod (M + 1)) - 1) := by
    have := (hP.unit 1 one_pos hn).neg
    rwa [neg_sub, pow_one] at this
  exact hu.mul_left_eq_zero.1 g

abbrev ab (M n u : ℕ) (b : ZMod (M + 1)) : Fin (M + 1) → ZMod (M + 1) :=
  fun k => DworkFamily.lab (M + 1) n u ((k.val : ℕ) : ZMod (M + 1)) + b

theorem sum_ab (hP : DworkFamily.Par (M + 1) n u) (b : ZMod (M + 1)) : ∑ k, ab M n u b k = 0 := by
  rw [Finset.sum_add_distrib, sum_fin (DworkFamily.lab (M + 1) n u)]
  simp only [label_eq_sub_ite₂, Finset.sum_sub_distrib, sum_self hP.odd, sum_A hP]
  simp

theorem ab_zero (b : ZMod (M + 1)) : ab M n u b 0 = b := by
  simp [DworkFamily.lab]

theorem ne_zero_of_memPowersMod₂ (hP : DworkFamily.Par (M + 1) n u) {b : ZMod (M + 1)} (h : DworkFamily.MemPowersMod (M + 1) n u b) : b ≠ 0 := by
  have : Fact (1 < M + 1) := ⟨by have := hP.three; omega⟩
  obtain ⟨i, _, rfl⟩ := h
  exact ((DworkFibreLabels.u_unit hP).pow i).ne_zero

theorem ab_ne (hP : DworkFamily.Par (M + 1) n u) (b : ZMod (M + 1)) : ∃ k, ab M n u b k ≠ 0 := by
  by_cases hb : b = 0
  · obtain ⟨κ, h0, h1⟩ := DworkFibreLabels.exists_k hP
    refine ⟨fk κ, ?_⟩
    simp only [ab, fk_val_cast, hb, add_zero, DworkFamily.lab]
    rw [if_neg (by tauto)]
    exact h0
  · exact ⟨0, by rwa [ab_zero]⟩

theorem ab_all (hP : DworkFamily.Par (M + 1) n u) {b : ZMod (M + 1)} (hb : DworkFamily.MemPowersMod (M + 1) n u (-b)) (k : Fin (M + 1)) :
    ab M n u b k ≠ 0 := by
  have hb0 : b ≠ 0 := fun e => ne_zero_of_memPowersMod₂ hP hb (by simp [e])
  simp only [ab, DworkFamily.lab]
  split_ifs with h
  · simpa using hb0
  · intro e
    rw [add_eq_zero_iff_eq_neg] at e
    exact h (Or.inr (e ▸ hb))

theorem ab_ex {b : ZMod (M + 1)} (hb : ¬ DworkFamily.MemPowersMod (M + 1) n u (-b)) : ∃ k, ab M n u b k = 0 := by
  by_cases h0 : b = 0
  · exact ⟨0, by rw [ab_zero, h0]⟩
  · refine ⟨fk (-b), ?_⟩
    simp only [ab, fk_val_cast, DworkFamily.lab]
    rw [if_neg (by simp [h0, hb])]
    simp

theorem pow_zmod_val_add₃ {K : Type*} [Monoid K] {y : K} (h : y ^ (M + 1) = 1) (x x' : ZMod (M + 1)) :
    y ^ (x + x').val = y ^ x.val * y ^ x'.val := by
  rw [ZMod.val_add, ← pow_eq_pow_mod _ h, pow_add]

theorem pow_zmod_val_neg_mul {K : Type*} [Monoid K] {y : K} (h : y ^ (M + 1) = 1) (x : ZMod (M + 1)) :
    y ^ (-x).val * y ^ x.val = 1 := by
  rw [← pow_zmod_val_add₃ h, neg_add_cancel, ZMod.val_zero, pow_zero]

theorem prod_ab {l : ℕ} [Fact l.Prime] (j : Qb →+* Ql l) {ξ : Fin (M + 1) → Qb} (hξ : ∀ k, ξ k ^ (M + 1) = 1)
    (b : ZMod (M + 1)) : ∏ k, j (ξ k) ^ (ab M n u b k).val =
      diagonalCharacterValue l j (DworkFamily.labelNat (M + 1) n u) ξ * j (∏ k, ξ k) ^ b.val := by
  have hj : ∀ k, j (ξ k) ^ (M + 1) = 1 := fun k => by rw [← map_pow, hξ, map_one]
  have : ∀ k, j (ξ k) ^ (ab M n u b k).val = j (ξ k) ^ DworkFamily.labelNat (M + 1) n u k * j (ξ k) ^ b.val :=
    fun k => pow_zmod_val_add₃ (hj k) _ _
  rw [Finset.prod_congr rfl fun k _ => this k, Finset.prod_mul_distrib, map_prod, Finset.prod_pow]
  rfl
end ar

section proj
variable {l : ℕ} [Fact l.Prime] {M : ℕ} {W : Type} [AddCommGroup W] [Module (Ql l) W] (j : Qb →+* Ql l)
  (Z : Qb → (W →ₗ[Ql l] W))

def pj (b : ZMod (M + 1)) : W →ₗ[Ql l] W :=
  ((M + 1 : ℕ) : Ql l)⁻¹ • ∑ z ∈ Polynomial.nthRootsFinset (M + 1) (1 : Qb), (j z ^ b.val) • Z z

theorem rootOfUnityProjector_apply (b : ZMod (M + 1)) (x : W) : pj j Z b x =
    ((M + 1 : ℕ) : Ql l)⁻¹ • ∑ z ∈ Polynomial.nthRootsFinset (M + 1) (1 : Qb), (j z ^ b.val) • Z z x := by
  simp [pj, LinearMap.sum_apply]

theorem N_ne : ((M + 1 : ℕ) : Ql l) ≠ 0 := Nat.cast_ne_zero.2 (Nat.succ_ne_zero _)

theorem sum_chr {y : Ql l} (h : y ^ (M + 1) = 1) (h1 : y ≠ 1) : ∑ b : ZMod (M + 1), y ^ b.val = 0 := by
  have e : ∑ b : ZMod (M + 1), y ^ b.val = ∑ i ∈ Finset.range (M + 1), y ^ i :=
    Fin.sum_univ_eq_sum_range (fun i => y ^ i) (M + 1)
  rw [e]
  have g := geom_sum_mul y (M + 1)
  rw [h, sub_self] at g
  exact (mul_eq_zero.1 g).resolve_right (sub_ne_zero.2 h1)

theorem sum_rootOfUnityProjector (h1 : Z 1 = LinearMap.id) (x : W) : ∑ b : ZMod (M + 1), pj j Z b x = x := by
  simp only [rootOfUnityProjector_apply]
  rw [← Finset.smul_sum, Finset.sum_comm]
  simp only [← Finset.sum_smul]
  rw [Finset.sum_eq_single 1]
  · have hN := N_ne (l := l) (M := M)
    push_cast at hN
    simp [h1, ZMod.card, smul_smul]
    rw [inv_mul_cancel₀ hN, one_smul]
  · intro z hz hz1
    rw [sum_chr (by rw [← map_pow, DworkFibreLabels.T_mem.1 hz, map_one]) (fun e => hz1 (j.injective (by rw [e, map_one]))), zero_smul]
  · intro h
    exact absurd (DworkFibreLabels.T_mem.2 (one_pow _)) h

theorem rootOfUnityProjector_eigenvector (hm : ∀ z z' : Qb, z ^ (M + 1) = 1 → z' ^ (M + 1) = 1 → Z (z * z') = Z z ∘ₗ Z z') (b : ZMod (M + 1))
    {z' : Qb} (hz : z' ^ (M + 1) = 1) (x : W) : Z z' (pj j Z b x) = (j z' ^ b.val)⁻¹ • pj j Z b x := by
  have h0 : z' ≠ 0 := fun e => by simp [e] at hz
  have hj0 : j z' ^ b.val ≠ 0 := pow_ne_zero _ ((map_ne_zero j).2 h0)
  rw [rootOfUnityProjector_apply, map_smul, map_sum, smul_comm]
  congr 1
  rw [Finset.smul_sum]
  refine Finset.sum_nbij' (fun z => z' * z) (fun z => z'⁻¹ * z) ?_ ?_ ?_ ?_ ?_
  · exact fun z h => DworkFibreLabels.T_mem.2 (by rw [mul_pow, hz, DworkFibreLabels.T_mem.1 h, one_mul])
  · exact fun z h => DworkFibreLabels.T_mem.2 (by rw [mul_pow, inv_pow, hz, DworkFibreLabels.T_mem.1 h, inv_one, one_mul])
  · intro z _; simp [h0]
  · intro z _; simp [h0]
  · intro z hz'
    rw [map_smul, hm z' z hz (DworkFibreLabels.T_mem.1 hz'), LinearMap.comp_apply, smul_smul, map_mul, mul_pow, ← mul_assoc,
      inv_mul_cancel₀ hj0, one_mul]
end proj

section core
variable {l : ℕ} [Fact l.Prime] {M n u : ℕ} {W : Type} [AddCommGroup W] [Module (Ql l) W]
  {L : Submodule (Ol l) W} {D : (Fin (M + 1) → Qb) → (W →ₗ[Ql l] W)} {P : ZMod (M + 1) → (W →ₗ[Ql l] W)}
  (j : Qb →+* Ql l) (hs : Sys l n u L D P) {Z : Qb → (W →ₗ[Ql l] W)}
  (hN : ∀ z : Qb, z ^ (M + 1) = 1 → Nrm l n u D P 1 (Z z)) (h1 : Z 1 = LinearMap.id)
  (hm : ∀ z z' : Qb, z ^ (M + 1) = 1 → z' ^ (M + 1) = 1 → Z (z * z') = Z z ∘ₗ Z z')
  {Lz : ZMod (M + 1) → Submodule (Ql l) W}
  (a2 : ∀ b v, CharacterProjector l j (DworkFamily.labelNat (M + 1) n u) D v = v →
    (∀ z : Qb, z ^ (M + 1) = 1 → Z z v = (j z ^ b.val)⁻¹ • v) → v ∈ Lz b)

include hs in
theorem projector_comm_of_normalises {G : W →ₗ[Ql l] W} (hG : Nrm l n u D P 1 G) (a : Fin (M + 1) → ℕ) :
    G ∘ₗ CharacterProjector l j a D = CharacterProjector l j a D ∘ₗ G := by
  have : Fact (1 < M + 1) := ⟨by have := hs.par.three; omega⟩
  rw [DworkFibreLabels.characterAverage_eq_smul_sum, LinearMap.comp_smul, LinearMap.smul_comp, DworkFibreLabels.comp_sum', DworkFibreLabels.sum_comp']
  congr 1
  refine Finset.sum_congr rfl fun ξ hξ => ?_
  rw [LinearMap.smul_comp, LinearMap.comp_smul, hG.2 ξ (DworkFibreLabels.mem_HF.1 hξ)]
  simp [ZMod.val_one]

include hs hN a2 hm in
theorem rootOfUnityProjector_mem {x : W} (hx : CharacterProjector l j (DworkFamily.labelNat (M + 1) n u) D x = x) (b : ZMod (M + 1)) : pj j Z b x ∈ Lz b := by
  refine a2 b _ ?_ fun z hz => rootOfUnityProjector_eigenvector j Z hm b hz x
  have : ∀ z : Qb, z ^ (M + 1) = 1 → ∀ v, CharacterProjector l j (DworkFamily.labelNat (M + 1) n u) D (Z z v) = Z z (CharacterProjector l j (DworkFamily.labelNat (M + 1) n u) D v) :=
    fun z hz v => (LinearMap.congr_fun (projector_comm_of_normalises j hs (hN z hz) _) v).symm
  rw [rootOfUnityProjector_apply, map_smul, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun z hz => ?_
  rw [map_smul, this z (DworkFibreLabels.T_mem.1 hz), hx]

include hs hN h1 hm a2 in
theorem vanish (a0 : ∀ b, Lz b = ⊥) : CharacterProjector l j (DworkFamily.labelNat (M + 1) n u) D = 0 := by
  obtain ⟨e1, -⟩ := eigenProjectorBasicFacts_holds l j hs
  refine LinearMap.ext fun y => ?_
  have hx : CharacterProjector l j (DworkFamily.labelNat (M + 1) n u) D (CharacterProjector l j (DworkFamily.labelNat (M + 1) n u) D y) = CharacterProjector l j (DworkFamily.labelNat (M + 1) n u) D y :=
    LinearMap.congr_fun e1 y
  rw [LinearMap.zero_apply, ← sum_rootOfUnityProjector j Z h1 (CharacterProjector l j (DworkFamily.labelNat (M + 1) n u) D y)]
  refine Finset.sum_eq_zero fun b _ => ?_
  have := rootOfUnityProjector_mem j hs hN hm a2 hx b
  rwa [a0 b, Submodule.mem_bot] at this

include hs hN h1 hm a2 in
theorem core (a1 : ∀ b, ∀ v ∈ Lz b, CharacterProjector l j (DworkFamily.labelNat (M + 1) n u) D v = v ∧
      ∀ z : Qb, z ^ (M + 1) = 1 → Z z v = (j z ^ b.val)⁻¹ • v)
    (a3 : ∀ b, DworkFamily.MemPowersMod (M + 1) n u (-b) → Module.finrank (Ql l) (Lz b) = 1)
    (a4 : ∀ b, ¬ DworkFamily.MemPowersMod (M + 1) n u (-b) → Lz b = ⊥) :
    Module.finrank (Ql l) (SymmetrisedEigenspace l j n u D P) = n ∧
    ∀ m < n, ∃ v ∈ SymmetrisedEigenspace l j n u D P, v ≠ 0 ∧ ∀ z : Qb, z ^ (M + 1) = 1 →
      Z z v = (j z ^ (((u : ZMod (M + 1)) ^ m).val)) • v := by
  have hP := hs.par
  obtain ⟨e1, -, -, e4, -⟩ := eigenProjectorBasicFacts_holds l j hs
  set E := CharacterProjector l j (DworkFamily.labelNat (M + 1) n u) D with hE
  set S := SumOverPowers l n u P with hS
  have hv : ∀ m : Fin n, ∃ v ∈ Lz (-(u : ZMod (M + 1)) ^ m.val), v ≠ 0 ∧
      ∀ w ∈ Lz (-(u : ZMod (M + 1)) ^ m.val), ∃ c : Ql l, c • v = w := by
    intro m
    obtain ⟨v, h0, hv⟩ := finrank_eq_one_iff'.1 (a3 (-(u : ZMod (M + 1)) ^ m.val) ⟨m.val, m.2, by simp⟩)
    refine ⟨v, v.2, fun e => h0 (Subtype.ext e), fun w hw => ?_⟩
    obtain ⟨c, hc⟩ := hv ⟨w, hw⟩
    exact ⟨c, congrArg Subtype.val hc⟩
  choose v vL v0 vs using hv
  obtain ⟨ζ, hζ⟩ := DworkFibreLabels.prim M
  have hζ1 : ζ ^ (M + 1) = 1 := hζ.pow_eq_one
  have hω : IsPrimitiveRoot (j ζ) (M + 1) := hζ.map_of_injective j.injective
  have li : LinearIndependent (Ql l) v := by
    refine Module.End.eigenvectors_linearIndependent' (Z ζ)
      (fun m : Fin n => (j ζ ^ (-(u : ZMod (M + 1)) ^ m.val).val)⁻¹) ?_ v fun m => ?_
    · intro m m' e
      have e2 := hω.pow_inj (ZMod.val_lt _) (ZMod.val_lt _) (inv_injective e)
      have e3 := neg_injective (ZMod.val_injective _ e2)
      exact Fin.ext (pow_inj hP (Finset.mem_coe.2 (Finset.mem_range.2 m.2)) (Finset.mem_coe.2 (Finset.mem_range.2 m'.2)) e3)
    · exact Module.End.hasEigenvector_iff.2 ⟨Module.End.mem_eigenspace_iff.2 ((a1 _ _ (vL m)).2 ζ hζ1), v0 m⟩
  have fixv : ∀ m, E (v m) = v m := fun m => (a1 _ _ (vL m)).1
  have sp : ∀ x, E x = x → x ∈ Submodule.span (Ql l) (Set.range v) := by
    intro x hx
    rw [← sum_rootOfUnityProjector j Z h1 x]
    refine Submodule.sum_mem _ fun b _ => ?_
    have hb := rootOfUnityProjector_mem j hs hN hm a2 hx b
    by_cases hA : DworkFamily.MemPowersMod (M + 1) n u (-b)
    · obtain ⟨i, hi, e⟩ := hA
      have e' : b = -(u : ZMod (M + 1)) ^ (⟨i, hi⟩ : Fin n).val := by rw [← e, neg_neg]
      rw [e'] at hb ⊢
      obtain ⟨c, hc⟩ := vs _ _ hb
      rw [← hc]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)
    · rw [a4 b hA, Submodule.mem_bot] at hb
      rw [hb]
      exact Submodule.zero_mem _
  have liS : LinearIndependent (Ql l) (S ∘ v) := by
    refine LinearIndependent.of_comp E ?_
    have : (E ∘ S ∘ v) = v := funext fun m => e4 _ (fixv m)
    rw [show (⇑E ∘ ⇑S ∘ v) = v from this]
    exact li
  have eq : SymmetrisedEigenspace l j n u D P = Submodule.span (Ql l) (Set.range (S ∘ v)) := by
    apply le_antisymm
    · rintro _ ⟨y, rfl⟩
      have hy : E y ∈ Submodule.span (Ql l) (Set.range v) := sp _ (LinearMap.congr_fun e1 y)
      rw [Set.range_comp, ← Submodule.map_span]
      exact ⟨_, hy, rfl⟩
    · rw [Submodule.span_le]
      rintro _ ⟨m, rfl⟩
      exact ⟨v m, by show S (E (v m)) = S (v m); rw [fixv m]⟩
  refine ⟨by rw [eq, finrank_span_eq_card liS, Fintype.card_fin], fun m hmn => ?_⟩
  refine ⟨S (v ⟨m, hmn⟩), by rw [eq]; exact Submodule.subset_span ⟨_, rfl⟩, liS.ne_zero (⟨m, hmn⟩ : Fin n), fun z hz => ?_⟩
  have cs : ∀ w, Z z (S w) = S (Z z w) := by
    intro w
    simp only [hS, SumOverPowers, LinearMap.sum_apply, map_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    exact LinearMap.congr_fun ((hN z hz).1 _ ⟨i, Finset.mem_range.1 hi, rfl⟩) w
  have hjz : j z ^ (M + 1) = 1 := by rw [← map_pow, hz, map_one]
  rw [cs, (a1 _ _ (vL ⟨m, hmn⟩)).2 z hz, map_smul]
  congr 1
  exact inv_eq_of_mul_eq_one_right (pow_zmod_val_neg_mul hjz _)
end core
end FermatFibreRanks
end DworkFamily.G
end
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement
open scoped Classical
noncomputable section
namespace DworkFamily.G
namespace DworkPolarisationAlgebra
open DworkFibreRepresentation DworkFibreLabels

section arith
variable {M n u : ℕ}

theorem pow_cong {z : Qb} {N : ℕ} (hz : z ^ N = 1) {m m' : ℕ} (h : (m : ZMod N) = m') : z ^ m = z ^ m' := by
  rw [pow_eq_pow_mod m hz, pow_eq_pow_mod m' hz, (ZMod.natCast_eq_natCast_iff' m m' N).1 h]

theorem inv_pow_cong {z : Qb} {N : ℕ} (hz : z ^ N = 1) {m m' : ℕ} (h : ((m + m' : ℕ) : ZMod N) = 0) :
    (z⁻¹) ^ m = z ^ m' := by
  rw [inv_pow]
  refine inv_eq_of_mul_eq_one_right ?_
  rw [← pow_add, pow_cong hz (m' := 0) (by simpa using h), pow_zero]

theorem H_pow {ξ : Fin (M + 1) → Qb} (h : ξ ∈ DiagonalProductOneGroup M) (s : ℕ) : (fun k => ξ k ^ s) ∈ DiagonalProductOneGroup M :=
  ⟨fun k => by rw [← pow_mul, mul_comm, pow_mul, h.1, one_pow], by rw [Finset.prod_pow, h.2, one_pow]⟩

theorem pow_pow_H {ξ : Fin (M + 1) → Qb} (h : ξ ∈ DiagonalProductOneGroup M) {c c' : ℕ} (hc : ((c * c' : ℕ) : ZMod (M + 1)) = 1) :
    (fun k => (ξ k ^ c) ^ c') = ξ := by
  funext k
  rw [← pow_mul, pow_cong (h.1 k) (m' := 1) (by simpa using hc), pow_one]

theorem sum_pow {X : Type*} [AddCommMonoid X] {s s' : ℕ} (hs : ((s * s' : ℕ) : ZMod (M + 1)) = 1)
    (f : (Fin (M + 1) → Qb) → X) : ∑ ξ ∈ DiagonalProductOneFinset M, f (fun k => ξ k ^ s) = ∑ ξ ∈ DiagonalProductOneFinset M, f ξ := by
  have h1 : ((s' * s : ℕ) : ZMod (M + 1)) = 1 := by rwa [mul_comm]
  refine Finset.sum_nbij' (fun ξ k => ξ k ^ s) (fun ξ k => ξ k ^ s') ?_ ?_ ?_ ?_ ?_
  · exact fun ξ h => mem_HF.2 (H_pow (mem_HF.1 h) s)
  · exact fun ξ h => mem_HF.2 (H_pow (mem_HF.1 h) s')
  · exact fun ξ h => pow_pow_H (mem_HF.1 h) hs
  · exact fun ξ h => pow_pow_H (mem_HF.1 h) h1
  · exact fun _ _ => rfl

theorem sum_inv {X : Type*} [AddCommMonoid X] (f : (Fin (M + 1) → Qb) → X) :
    ∑ ξ ∈ DiagonalProductOneFinset M, f ξ⁻¹ = ∑ ξ ∈ DiagonalProductOneFinset M, f ξ := by
  refine Finset.sum_nbij' (fun ξ => ξ⁻¹) (fun ξ => ξ⁻¹) ?_ ?_ ?_ ?_ ?_
  · exact fun ξ h => mem_HF.2 (H_inv (mem_HF.1 h))
  · exact fun ξ h => mem_HF.2 (H_inv (mem_HF.1 h))
  · exact fun ξ _ => inv_inv ξ
  · exact fun ξ _ => inv_inv ξ
  · exact fun _ _ => rfl

theorem memPowersMod_mul₃ (h : DworkFamily.Par (M + 1) n u) {a b : ZMod (M + 1)} (ha : DworkFamily.MemPowersMod (M + 1) n u a)
    (hb : DworkFamily.MemPowersMod (M + 1) n u b) : DworkFamily.MemPowersMod (M + 1) n u (a * b) := by
  obtain ⟨i, _, rfl⟩ := ha
  obtain ⟨k, _, rfl⟩ := hb
  refine ⟨(i + k) % n, Nat.mod_lt _ h.np.pos, ?_⟩
  rw [← pow_add, ← pow_mod_orderOf, h.ord]

theorem exists_memPowersMod_inverse (h : DworkFamily.Par (M + 1) n u) {b : ZMod (M + 1)} (hb : DworkFamily.MemPowersMod (M + 1) n u b) :
    ∃ b', DworkFamily.MemPowersMod (M + 1) n u b' ∧ b * b' = 1 := by
  obtain ⟨i, hi, rfl⟩ := hb
  refine ⟨(u : ZMod (M + 1)) ^ ((n - i) % n), ⟨_, Nat.mod_lt _ h.np.pos, rfl⟩, ?_⟩
  have e : (u : ZMod (M + 1)) ^ ((n - i) % n) = (u : ZMod (M + 1)) ^ (n - i) := by
    rw [← h.ord, pow_mod_orderOf]
  rw [e, ← pow_add, Nat.add_sub_cancel' hi.le]
  have := pow_orderOf_eq_one (u : ZMod (M + 1))
  rwa [h.ord] at this

theorem label_mul_of_memPowersMod (h : DworkFamily.Par (M + 1) n u) {a : ZMod (M + 1)} (ha : DworkFamily.MemPowersMod (M + 1) n u a) (k : ZMod (M + 1)) :
    DworkFamily.lab (M + 1) n u (a * k) = a * DworkFamily.lab (M + 1) n u k := by
  obtain ⟨a', ha', e⟩ := exists_memPowersMod_inverse h ha
  have h0 : a * k = 0 ↔ k = 0 := ⟨fun h1 => by
    have := congrArg (a' * ·) h1
    simpa [← mul_assoc, mul_comm a' a, e] using this, fun h1 => by simp [h1]⟩
  have hA : DworkFamily.MemPowersMod (M + 1) n u (a * k) ↔ DworkFamily.MemPowersMod (M + 1) n u k := ⟨fun h' => by
    have := memPowersMod_mul₃ h ha' h'
    rwa [← mul_assoc, mul_comm a' a, e, one_mul] at this, memPowersMod_mul₃ h ha⟩
  unfold DworkFamily.lab
  simp only [h0, hA]
  split_ifs <;> simp

theorem labelNat_cast_eq_label (k : Fin (M + 1)) :
    ((DworkFamily.labelNat (M + 1) n u k : ℕ) : ZMod (M + 1)) = DworkFamily.lab (M + 1) n u ((k.val : ℕ) : ZMod (M + 1)) :=
  ZMod.natCast_zmod_val _
end arith

section ops
variable {l : ℕ} [Fact l.Prime] {M : ℕ} {W : Type} [AddCommGroup W] [Module (Ql l) W]

def WeightedGroupAverage (D : (Fin (M + 1) → Qb) → (W →ₗ[Ql l] W)) (f : (Fin (M + 1) → Qb) → Ql l) : W →ₗ[Ql l] W :=
  ((Nat.card (DiagonalProductOneGroup M) : Ql l))⁻¹ • ∑ ξ ∈ DiagonalProductOneFinset M, f ξ • D ξ

variable {D : (Fin (M + 1) → Qb) → (W →ₗ[Ql l] W)}

theorem weightedGroupAverage_congr {f g : (Fin (M + 1) → Qb) → Ql l} (h : ∀ ξ ∈ DiagonalProductOneGroup M, f ξ = g ξ) : WeightedGroupAverage D f = WeightedGroupAverage D g := by
  unfold WeightedGroupAverage
  congr 1
  exact Finset.sum_congr rfl fun ξ hξ => by rw [h ξ (mem_HF.1 hξ)]

theorem weightedGroupAverage_conj (φ : (Fin (M + 1) → Qb) → (Fin (M + 1) → Qb))
    (hφ : ∀ g : (Fin (M + 1) → Qb) → (W →ₗ[Ql l] W), ∑ ξ ∈ DiagonalProductOneFinset M, g (φ ξ) = ∑ ξ ∈ DiagonalProductOneFinset M, g ξ)
    (A A' : W →ₗ[Ql l] W) (h : ∀ ξ ∈ DiagonalProductOneGroup M, A' ∘ₗ D (φ ξ) ∘ₗ A = D ξ) (f : (Fin (M + 1) → Qb) → Ql l) :
    A' ∘ₗ WeightedGroupAverage D f ∘ₗ A = WeightedGroupAverage D (fun ξ => f (φ ξ)) := by
  unfold WeightedGroupAverage
  rw [LinearMap.smul_comp, LinearMap.comp_smul, sum_comp', comp_sum', ← hφ (fun ξ => A' ∘ₗ (f ξ • D ξ) ∘ₗ A)]
  congr 1
  refine Finset.sum_congr rfl fun ξ hξ => ?_
  rw [LinearMap.smul_comp, LinearMap.comp_smul, h ξ (mem_HF.1 hξ)]

theorem weightedGroupAverage_adjoint (B : W →ₗ[Ql l] W →ₗ[Ql l] Ql l) (h : ∀ ξ ∈ DiagonalProductOneGroup M, ∀ x y, B (D ξ⁻¹ x) y = B x (D ξ y))
    (f : (Fin (M + 1) → Qb) → Ql l) (x y : W) : B (WeightedGroupAverage D (fun ξ => f ξ⁻¹) x) y = B x (WeightedGroupAverage D f y) := by
  have e : WeightedGroupAverage D (fun ξ => f ξ⁻¹) = ((Nat.card (DiagonalProductOneGroup M) : Ql l))⁻¹ • ∑ ξ ∈ DiagonalProductOneFinset M, f ξ • D ξ⁻¹ := by
    unfold WeightedGroupAverage
    rw [← sum_inv (fun ξ => f ξ • D ξ⁻¹)]
    simp only [inv_inv]
  rw [e]
  unfold WeightedGroupAverage
  simp only [LinearMap.smul_apply, LinearMap.sum_apply, map_smul, map_sum, smul_eq_mul]
  congr 1
  exact Finset.sum_congr rfl fun ξ hξ => by rw [h ξ (mem_HF.1 hξ)]

theorem trace_adj [FiniteDimensional (Ql l) W] (B : W →ₗ[Ql l] W →ₗ[Ql l] Ql l) (hB : ∀ x, (∀ y, B x y = 0) → x = 0)
    (S S' : W →ₗ[Ql l] W) (h : ∀ x y, B (S' x) y = B x (S y)) :
    LinearMap.trace (Ql l) W S' = LinearMap.trace (Ql l) W S := by
  have hinj : Function.Injective B :=
    (injective_iff_map_eq_zero B).2 fun x hx => hB x fun y => by rw [hx]; rfl
  have hbij : Function.Bijective (show W →ₗ[Ql l] Module.Dual (Ql l) W from B) :=
    ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (Subspace.dual_finrank_eq).symm).1 hinj⟩
  let e : W ≃ₗ[Ql l] Module.Dual (Ql l) W := LinearEquiv.ofBijective _ hbij
  have h1 : e.conj S' = Module.Dual.transpose (R := Ql l) S := by
    ext φ w
    obtain ⟨x, rfl⟩ := e.surjective φ
    simp [LinearEquiv.conj_apply, e, h, Module.Dual.transpose_apply]
  rw [← LinearMap.trace_conj' S' e, h1, LinearMap.trace_transpose']
end ops
end DworkPolarisationAlgebra
end DworkFamily.G
end
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement
open scoped Classical
noncomputable section
namespace DworkFamily.G
namespace DworkPolarisationAlgebra
open DworkFibreRepresentation DworkFibreLabels

variable {l : ℕ} [Fact l.Prime] {M n u : ℕ} {W : Type} [AddCommGroup W] [Module (Ql l) W]

theorem neg_mul_labelNat_add_labelNat_perm_cast (hp : DworkFamily.Par (M + 1) n u) {a : ZMod (M + 1)} (ha : DworkFamily.MemPowersMod (M + 1) n u a) (hu : IsUnit a)
    (k : Fin (M + 1)) : (((-a).val * DworkFamily.labelNat (M + 1) n u k + DworkFamily.labelNat (M + 1) n u (pm M a k) : ℕ) : ZMod (M + 1)) = 0 := by
  rw [Nat.cast_add, Nat.cast_mul, labelNat_cast_eq_label, labelNat_cast_eq_label, DworkFibreLabels.mulPerm_val_cast hu, label_mul_of_memPowersMod hp ha, ZMod.natCast_zmod_val]
  ring

theorem character_labelNat_substitution_eq (j : Qb →+* Ql l) (hp : DworkFamily.Par (M + 1) n u) {a : ZMod (M + 1)} (ha : DworkFamily.MemPowersMod (M + 1) n u a)
    (hu : IsUnit a) {ξ : Fin (M + 1) → Qb} (hξ : ξ ∈ DiagonalProductOneGroup M) :
    diagonalCharacterValue l j (DworkFamily.labelNat (M + 1) n u) (fun k => ((fun k => ξ (pm M a k))⁻¹ k) ^ (-a).val) =
      diagonalCharacterValue l j (DworkFamily.labelNat (M + 1) n u) ξ := by
  have key : ∀ k, j (((fun k => ξ (pm M a k))⁻¹ k) ^ (-a).val) ^ DworkFamily.labelNat (M + 1) n u k =
      j (ξ (pm M a k)) ^ DworkFamily.labelNat (M + 1) n u (pm M a k) := fun k => by
    rw [← map_pow, ← map_pow, ← pow_mul]
    exact congrArg j (inv_pow_cong (hξ.1 _) (neg_mul_labelNat_add_labelNat_perm_cast hp ha hu k))
  unfold diagonalCharacterValue
  rw [← Equiv.prod_comp (pm M a) (fun k => j (ξ k) ^ DworkFamily.labelNat (M + 1) n u k)]
  exact Finset.prod_congr rfl fun k _ => key k

theorem symmetrisedLatticePolarisation_aux {L : Submodule (Ol l) W} {D : (Fin (M + 1) → Qb) → (W →ₗ[Ql l] W)}
    {P : ZMod (M + 1) → (W →ₗ[Ql l] W)} (j : Qb →+* Ql l) (B : W →ₗ[Ql l] W →ₗ[Ql l] Ql l)
    (a t t' : ZMod (M + 1)) (Gs Gs' G G' : W →ₗ[Ql l] W) (e : Ql l)
    (hs : Sys l n u L D P) (hB : ∀ x, (∀ y, B x y = 0) → x = 0)
    (hBD : ∀ ξ ∈ DiagonalProductOneGroup M, ∀ x y, B (D ξ x) (D ξ y) = B x y)
    (hBP : ∀ b, DworkFamily.MemPowersMod (M + 1) n u b → ∀ x y, B (P b x) (P b y) = B x y)
    (ha : DworkFamily.MemPowersMod (M + 1) n u a) (ht : DworkFamily.MemPowersMod (M + 1) n u t) (htt : t * t' = 1)
    (hNs : Nrm l n u D P (-a) Gs) (hs1 : Gs ∘ₗ Gs' = LinearMap.id) (hs2 : Gs' ∘ₗ Gs = LinearMap.id)
    (hN : Nrm l n u D P t G) (hG1 : G ∘ₗ G' = LinearMap.id) (hG2 : G' ∘ₗ G = LinearMap.id)
    (hBG : ∀ x y, e * B (G x) (G y) = B x y) :
    e * LinearMap.trace (Ql l) W (P t' ∘ₗ (Gs ∘ₗ G ∘ₗ Gs') ∘ₗ CharacterProjector l j (DworkFamily.labelNat (M + 1) n u) D) =
      LinearMap.trace (Ql l) W (P t ∘ₗ G' ∘ₗ CharacterProjector l j (DworkFamily.labelNat (M + 1) n u) D) := by
  have := hs.fd
  have hp := hs.par
  have tc : ∀ f g : W →ₗ[Ql l] W, LinearMap.trace (Ql l) W (f ∘ₗ g) = LinearMap.trace (Ql l) W (g ∘ₗ f) :=
    fun f g => LinearMap.trace_mul_comm _ f g
  obtain ⟨a', ha', haa⟩ := exists_memPowersMod_inverse hp ha
  obtain ⟨t'', ht'', e2⟩ := exists_memPowersMod_inverse hp ht
  have ett : t'' = t' := by
    calc t'' = t'' * (t * t') := by rw [htt, mul_one]
      _ = (t * t'') * t' := by ring
      _ = t' := by rw [e2, one_mul]
  subst ett
  have hu : IsUnit a := ⟨⟨a, a', haa, by rw [mul_comm]; exact haa⟩, rfl⟩
  have hPP : ∀ b b', DworkFamily.MemPowersMod (M + 1) n u b → DworkFamily.MemPowersMod (M + 1) n u b' → b * b' = 1 → P b ∘ₗ P b' = LinearMap.id :=
    fun b b' hb hb' h => by rw [← hs.Pm b b' hb hb', h, hs.P1]
  have hG'c : ∀ b, DworkFamily.MemPowersMod (M + 1) n u b → G' ∘ₗ P b = P b ∘ₗ G' := fun b hb => by
    calc G' ∘ₗ P b = G' ∘ₗ P b ∘ₗ (G ∘ₗ G') := by rw [hG1, LinearMap.comp_id]
      _ = G' ∘ₗ (P b ∘ₗ G) ∘ₗ G' := by simp only [LinearMap.comp_assoc]
      _ = (G' ∘ₗ G) ∘ₗ P b ∘ₗ G' := by rw [← hN.1 b hb]; simp only [LinearMap.comp_assoc]
      _ = P b ∘ₗ G' := by rw [hG2, LinearMap.id_comp]
  set f0 := diagonalCharacterValue l j (DworkFamily.labelNat (M + 1) n u) with hf0
  have hE : CharacterProjector l j (DworkFamily.labelNat (M + 1) n u) D = WeightedGroupAverage D f0 := characterAverage_eq_smul_sum j _ D
  rw [hE]
  have hss : (((-a).val * (-a').val : ℕ) : ZMod (M + 1)) = 1 := by
    push_cast
    rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, neg_mul_neg, haa]
  have E1 : Gs' ∘ₗ WeightedGroupAverage D f0 ∘ₗ Gs = WeightedGroupAverage D (fun ξ => f0 (fun k => ξ k ^ (-a).val)) :=
    weightedGroupAverage_conj (fun ξ k => ξ k ^ (-a).val) (fun g => sum_pow hss g) Gs Gs' (fun ξ hξ => by
      rw [← hNs.2 ξ hξ, ← LinearMap.comp_assoc, hs2, LinearMap.id_comp]) f0
  set f1 : (Fin (M + 1) → Qb) → Ql l := fun ξ => f0 (fun k => ξ k ^ (-a).val) with hf1
  have T1 : LinearMap.trace (Ql l) W (P t'' ∘ₗ (Gs ∘ₗ G ∘ₗ Gs') ∘ₗ WeightedGroupAverage D f0) =
      LinearMap.trace (Ql l) W (P t'' ∘ₗ G ∘ₗ WeightedGroupAverage D f1) := by
    have hc : Gs ∘ₗ P t'' = P t'' ∘ₗ Gs := hNs.1 t'' ht''
    have e1 : P t'' ∘ₗ (Gs ∘ₗ G ∘ₗ Gs') ∘ₗ WeightedGroupAverage D f0 = Gs ∘ₗ (P t'' ∘ₗ G ∘ₗ Gs' ∘ₗ WeightedGroupAverage D f0) := by
      calc P t'' ∘ₗ (Gs ∘ₗ G ∘ₗ Gs') ∘ₗ WeightedGroupAverage D f0 = (P t'' ∘ₗ Gs) ∘ₗ (G ∘ₗ Gs' ∘ₗ WeightedGroupAverage D f0) := by
            simp only [LinearMap.comp_assoc]
        _ = _ := by rw [← hc]; simp only [LinearMap.comp_assoc]
    rw [e1, tc, ← E1]
    simp only [LinearMap.comp_assoc]
  have hDinv : ∀ ξ ∈ DiagonalProductOneGroup M, ∀ x y, B (D ξ⁻¹ x) y = B x (D ξ y) := fun ξ hξ x y => by
    have h1 : D ξ⁻¹ ∘ₗ D ξ = LinearMap.id := by
      rw [← hs.Dm _ (H_inv hξ) _ hξ]
      have : ξ⁻¹ * ξ = fun _ => 1 := by
        funext k
        simp [H_ne hξ k]
      rw [this, hs.D1]
    have h2 := hBD _ (H_inv hξ) x (D ξ y)
    rw [← h2, ← LinearMap.comp_apply (D ξ⁻¹) (D ξ), h1, LinearMap.id_apply]
  set f2 : (Fin (M + 1) → Qb) → Ql l := fun ξ => f1 ξ⁻¹ with hf2
  have T2 : e * LinearMap.trace (Ql l) W (P t'' ∘ₗ G ∘ₗ WeightedGroupAverage D f1) =
      LinearMap.trace (Ql l) W (WeightedGroupAverage D f2 ∘ₗ G' ∘ₗ P t) := by
    rw [← smul_eq_mul, ← map_smul]
    refine (trace_adj B hB _ _ fun x y => ?_).symm
    have g1 : ∀ w, G (G' w) = w := fun w => LinearMap.congr_fun hG1 w
    have p1 : ∀ w, P t'' (P t w) = w := fun w => LinearMap.congr_fun (hPP t'' t ht'' ht (by rw [mul_comm]; exact e2)) w
    simp only [LinearMap.comp_apply, LinearMap.smul_apply, map_smul, smul_eq_mul]
    rw [weightedGroupAverage_adjoint B hDinv f1, ← hBG, g1, ← hBP t'' ht'', p1]
  have E3 : P a ∘ₗ WeightedGroupAverage D f2 ∘ₗ P a' = WeightedGroupAverage D (fun ξ => f2 (fun k => ξ (pm M a k))) :=
    weightedGroupAverage_conj (fun ξ k => ξ (pm M a k)) (fun g => sum_diagonalProductOneFinset_comp_perm (pm M a) g) (P a') (P a) (fun ξ hξ => by
      rw [← LinearMap.comp_assoc, ← hs.PD a ha ξ hξ, LinearMap.comp_assoc, hPP a a' ha ha' haa, LinearMap.comp_id]) f2
  have E4 : WeightedGroupAverage D (fun ξ => f2 (fun k => ξ (pm M a k))) = WeightedGroupAverage D f0 :=
    weightedGroupAverage_congr fun ξ hξ => character_labelNat_substitution_eq j hp ha hu hξ
  have hPt : P a' ∘ₗ P t ∘ₗ P a = P t := by
    rw [← hs.Pm t a ht ha, ← hs.Pm a' _ ha' (memPowersMod_mul₃ hp ht ha)]
    congr 1
    calc a' * (t * a) = (a * a') * t := by ring
      _ = t := by rw [haa, one_mul]
  have T3 : LinearMap.trace (Ql l) W (WeightedGroupAverage D f2 ∘ₗ G' ∘ₗ P t) =
      LinearMap.trace (Ql l) W (P t ∘ₗ G' ∘ₗ WeightedGroupAverage D f0) := by
    rw [← E4, ← E3]
    calc LinearMap.trace (Ql l) W (WeightedGroupAverage D f2 ∘ₗ G' ∘ₗ P t)
        = LinearMap.trace (Ql l) W ((G' ∘ₗ P t) ∘ₗ WeightedGroupAverage D f2) := tc _ _
      _ = LinearMap.trace (Ql l) W ((P t ∘ₗ G') ∘ₗ WeightedGroupAverage D f2) := by rw [hG'c t ht]
      _ = LinearMap.trace (Ql l) W (((P a' ∘ₗ P t ∘ₗ P a) ∘ₗ G') ∘ₗ WeightedGroupAverage D f2) := by rw [hPt]
      _ = LinearMap.trace (Ql l) W (P a' ∘ₗ (P t ∘ₗ (P a ∘ₗ G') ∘ₗ WeightedGroupAverage D f2)) := by
          simp only [LinearMap.comp_assoc]
      _ = LinearMap.trace (Ql l) W (P a' ∘ₗ (P t ∘ₗ (G' ∘ₗ P a) ∘ₗ WeightedGroupAverage D f2)) := by rw [hG'c a ha]
      _ = LinearMap.trace (Ql l) W ((P t ∘ₗ (G' ∘ₗ P a) ∘ₗ WeightedGroupAverage D f2) ∘ₗ P a') := tc _ _
      _ = _ := by simp only [LinearMap.comp_assoc]
  rw [T1, T2, T3]
end DworkPolarisationAlgebra

end DworkFamily.G
end
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement
open scoped Classical
noncomputable section
namespace DworkFamily.G
namespace DworkPolarisationAlgebra
open DworkFibreRepresentation DworkFibreLabels

variable {l : ℕ} [Fact l.Prime] {W : Type} [AddCommGroup W] [Module (Ql l) W]

theorem gen_line (Λ : Submodule (Ol l) W) (hfg : Λ.FG) (v : W) (p : W →ₗ[Ql l] W)
    (hp : ∀ x ∈ Λ, p x ∈ Λ) (hl : ∀ x ∈ Λ, ∃ c : Ql l, p x = c • v)
    (hne : ∃ x ∈ Λ, p x ≠ 0) :
    ∃ w ∈ Λ, (∃ c : Ql l, c ≠ 0 ∧ w = c • v) ∧ ∀ x ∈ Λ, ∃ d : Ol l, p x = d • w := by
  obtain ⟨S, hS⟩ := hfg
  have hSΛ : ∀ s ∈ S, s ∈ Λ := fun s hs => hS ▸ Submodule.subset_span hs
  have h1 : ∀ x, ∃ c : Ql l, x ∈ Λ → p x = c • v := fun x => by
    by_cases hx : x ∈ Λ
    · obtain ⟨c, hc⟩ := hl x hx
      exact ⟨c, fun _ => hc⟩
    · exact ⟨0, fun h => absurd h hx⟩
  choose cf hcf using h1
  have h2 : ∃ s ∈ S, cf s ≠ 0 := by
    by_contra hcon
    push_neg at hcon
    obtain ⟨x, hx, hx0⟩ := hne
    refine hx0 ?_
    have hle : Λ ≤ (LinearMap.ker p).restrictScalars (Ol l) := by
      rw [← hS, Submodule.span_le]
      intro s hs
      have := hcf s (hSΛ s hs)
      rw [hcon s hs, zero_smul] at this
      exact this
    exact hle hx
  obtain ⟨s1, hs1, hs1c⟩ := h2
  obtain ⟨g, hgS, hmax⟩ := Finset.exists_max_image S (fun s => (Ol l).valuation (cf s)) ⟨s1, hs1⟩
  have hg0 : cf g ≠ 0 := fun e => by
    have := hmax s1 hs1
    simp only [e, map_zero, le_zero_iff] at this
    exact hs1c ((map_eq_zero _).1 this)
  refine ⟨p g, hp g (hSΛ g hgS), ⟨cf g, hg0, hcf g (hSΛ g hgS)⟩, ?_⟩
  have hle : Λ ≤ (Submodule.span (Ol l) {p g}).comap ((p.restrictScalars (Ol l))) := by
    rw [← hS, Submodule.span_le]
    intro s hs
    have hd : cf s / cf g ∈ Ol l := by
      rw [← ValuationSubring.valuation_le_one_iff, map_div₀]
      exact div_le_one_of_le₀ (hmax s hs) zero_le'
    refine Submodule.mem_span_singleton.2 ⟨⟨_, hd⟩, ?_⟩
    show (cf s / cf g) • p g = p s
    rw [hcf g (hSΛ g hgS), hcf s (hSΛ s hs), smul_smul, div_mul_cancel₀ _ hg0]
  intro x hx
  obtain ⟨d, hd⟩ := Submodule.mem_span_singleton.1 (hle hx)
  exact ⟨d, hd.symm⟩

theorem basis_of_proj {n : ℕ} (Λ : Submodule (Ol l) W) (hfg : Λ.FG) (v : Fin n → W)
    (hv : LinearIndependent (Ql l) v) (π : Fin n → (W →ₗ[Ql l] W)) (hπΛ : ∀ m, ∀ x ∈ Λ, π m x ∈ Λ)
    (hπv : ∀ m m', π m (v m') = if m = m' then v m else 0)
    (hΛ : ∀ x ∈ Λ, x ∈ Submodule.span (Ql l) (Set.range v))
    (hv' : ∀ m, v m ∈ Submodule.span (Ql l) (Λ : Set W)) :
    ∃ b : Module.Basis (Fin n) (Ol l) Λ, ∀ m, ∃ c : Ql l, (b m : W) = c • v m := by
  have hco : ∀ x ∈ Λ, ∃ c : Fin n → Ql l, x = ∑ i, c i • v i := fun x hx => by
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun (Ql l)).1 (hΛ x hx)
    exact ⟨c, hc.symm⟩
  have hπc : ∀ (c : Fin n → Ql l) m, π m (∑ i, c i • v i) = c m • v m := fun c m => by
    simp [map_sum, hπv]
  have hne : ∀ m, ∃ x ∈ Λ, π m x ≠ 0 := fun m => by
    by_contra hcon
    push_neg at hcon
    have hle : Submodule.span (Ql l) (Λ : Set W) ≤ LinearMap.ker (π m) :=
      Submodule.span_le.2 fun x hx => hcon x hx
    have h1 := hle (hv' m)
    rw [LinearMap.mem_ker, hπv, if_pos rfl] at h1
    exact hv.ne_zero m h1
  have hgen := fun m => gen_line Λ hfg (v m) (π m) (hπΛ m) (fun x hx => by
    obtain ⟨c, rfl⟩ := hco x hx
    exact ⟨c m, hπc c m⟩) (hne m)
  choose w hwΛ hwc hwd using hgen
  choose c hc0 hcw using hwc
  let w' : Fin n → Λ := fun m => ⟨w m, hwΛ m⟩
  have hli : LinearIndependent (Ol l) w' := by
    refine Fintype.linearIndependent_iff.2 fun g hg i => ?_
    have h1 : ∑ m, ((g m : Ql l) * c m) • v m = 0 := by
      have := congrArg (Subtype.val) hg
      rw [Submodule.coe_sum] at this
      simp only [Submodule.coe_smul, Submodule.coe_zero] at this
      rw [← this]
      refine Finset.sum_congr rfl fun m _ => ?_
      show _ = (g m : Ql l) • w m
      rw [hcw m, smul_smul]
    have h2 := Fintype.linearIndependent_iff.1 hv _ h1 i
    exact Subtype.ext ((mul_eq_zero.1 h2).resolve_right (hc0 i))
  have hsp : ⊤ ≤ Submodule.span (Ol l) (Set.range w') := by
    rintro ⟨x, hx⟩ -
    choose d hd using fun m => hwd m x hx
    refine (Submodule.mem_span_range_iff_exists_fun (Ol l)).2 ⟨d, Subtype.ext ?_⟩
    obtain ⟨cc, hcc⟩ := hco x hx
    rw [Submodule.coe_sum]
    simp only [Submodule.coe_smul]
    show ∑ m, d m • w m = x
    simp only [← hd]
    conv_rhs => rw [hcc]
    rw [hcc]
    exact Finset.sum_congr rfl fun m _ => hπc cc m
  refine ⟨Module.Basis.mk hli hsp, fun m => ⟨c m, ?_⟩⟩
  rw [Module.Basis.mk_apply]
  exact hcw m
end DworkPolarisationAlgebra
end DworkFamily.G
end
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement
open scoped Classical
noncomputable section
namespace DworkFamily.G
namespace DworkPolarisationAlgebra
open DworkFibreRepresentation DworkFibreLabels

variable {l : ℕ} [Fact l.Prime] {M n u : ℕ} {W : Type} [AddCommGroup W] [Module (Ql l) W]

theorem inv_natCast_succ_mem_integers (hl : ¬ l ∣ M + 1) : (((M + 1 : ℕ) : Ql l))⁻¹ ∈ Ol l := by
  have h1 : ‖((M + 1 : ℕ) : Ql l)‖ = 1 := by
    have : ((M + 1 : ℕ) : Ql l) = algebraMap ℚ_[l] (Ql l) ((M + 1 : ℕ) : ℚ_[l]) := (map_natCast _ _).symm
    rw [this]
    refine (PadicAlgCl.norm_extends l _).trans ?_
    exact Padic.norm_natCast_eq_one_iff.2 ((Nat.Prime.coprime_iff_not_dvd Fact.out).2 hl)
  have h2 : ‖(((M + 1 : ℕ) : Ql l))⁻¹‖ = 1 := by
    rw [norm_inv, h1, inv_one]
  have h3 : (Valued.v : Valuation (Ql l) NNReal) (((M + 1 : ℕ) : Ql l))⁻¹ = 1 := by
    rw [PadicAlgCl.valuation_def]
    exact NNReal.coe_injective (by simpa using h2)
  exact (Valuation.mem_valuationSubring_iff _ _).2 (le_of_eq h3)

theorem root_ne {z : Qb} (hz : z ^ (M + 1) = 1) : z ≠ 0 := fun e => by
  rw [e, zero_pow (Nat.succ_ne_zero _)] at hz
  exact zero_ne_one hz

theorem char_sum (j : Qb →+* Ql l) {c c' : ℕ} (hc : c < M + 1) (hc' : c' < M + 1) (hne : c ≠ c') :
    ∑ z ∈ Polynomial.nthRootsFinset (M + 1) (1 : Qb), (j z⁻¹) ^ c * (j z) ^ c' = 0 := by
  obtain ⟨ζ, hζ⟩ := prim M
  have hζ1 : ζ ^ (M + 1) = 1 := hζ.pow_eq_one
  have hζ0 : ζ ≠ 0 := root_ne hζ1
  set f : Qb → Ql l := fun z => (j z⁻¹) ^ c * (j z) ^ c' with hf
  have h1 : ∑ z ∈ Polynomial.nthRootsFinset (M + 1) (1 : Qb), f (ζ * z) =
      ∑ z ∈ Polynomial.nthRootsFinset (M + 1) (1 : Qb), f z := by
    refine Finset.sum_nbij' (fun z => ζ * z) (fun z => ζ⁻¹ * z) ?_ ?_ ?_ ?_ ?_
    · intro z hz
      exact T_mem.2 (by rw [mul_pow, hζ1, T_mem.1 hz, one_mul])
    · intro z hz
      exact T_mem.2 (by rw [mul_pow, inv_pow, hζ1, T_mem.1 hz, inv_one, one_mul])
    · intro z _
      exact inv_mul_cancel_left₀ hζ0 z
    · intro z _
      exact mul_inv_cancel_left₀ hζ0 z
    · exact fun _ _ => rfl
  have h2 : ∀ z, f (ζ * z) = f ζ * f z := fun z => by
    simp only [hf, mul_inv, map_mul, mul_pow]
    ring
  simp only [h2, ← Finset.mul_sum] at h1
  have h3 : f ζ ≠ 1 := fun e => by
    have e1 : j ((ζ⁻¹) ^ c * ζ ^ c') = 1 := by
      rw [map_mul, map_pow, map_pow]
      exact e
    have e2 : (ζ⁻¹) ^ c * ζ ^ c' = 1 := j.injective (by rw [e1, map_one])
    have e3 : ζ ^ c' = ζ ^ c := by
      rw [inv_pow] at e2
      exact (inv_mul_eq_one₀ (pow_ne_zero _ hζ0)).1 e2 |>.symm
    exact hne (hζ.pow_inj hc' hc e3).symm
  have h4 : (f ζ - 1) * ∑ z ∈ Polynomial.nthRootsFinset (M + 1) (1 : Qb), f z = 0 := by
    rw [sub_mul, one_mul, h1, sub_self]
  exact (mul_eq_zero.1 h4).resolve_left (sub_ne_zero.2 h3)

def prj (j : Qb →+* Ql l) (Z : Qb → (W →ₗ[Ql l] W)) (M c : ℕ) : W →ₗ[Ql l] W :=
  (((M + 1 : ℕ) : Ql l))⁻¹ • ∑ z ∈ Polynomial.nthRootsFinset (M + 1) (1 : Qb), ((j z⁻¹) ^ c) • Z z

theorem prj_eig (j : Qb →+* Ql l) (Z : Qb → (W →ₗ[Ql l] W)) {c c' : ℕ} (hc : c < M + 1) (hc' : c' < M + 1)
    {v : W} (hv : ∀ z : Qb, z ^ (M + 1) = 1 → Z z v = (j z) ^ c' • v) :
    prj j Z M c v = if c = c' then v else 0 := by
  have e : prj j Z M c v = ((((M + 1 : ℕ) : Ql l))⁻¹ *
      ∑ z ∈ Polynomial.nthRootsFinset (M + 1) (1 : Qb), (j z⁻¹) ^ c * (j z) ^ c') • v := by
    simp only [prj, LinearMap.smul_apply, LinearMap.sum_apply]
    rw [mul_smul, Finset.sum_smul]
    congr 1
    refine Finset.sum_congr rfl fun z hz => ?_
    rw [hv z (T_mem.1 hz), smul_smul]
  rw [e]
  split_ifs with h
  · subst h
    have h1 : ∀ z ∈ Polynomial.nthRootsFinset (M + 1) (1 : Qb), (j z⁻¹) ^ c * (j z) ^ c = 1 := fun z hz => by
      rw [← mul_pow, ← map_mul, inv_mul_cancel₀ (root_ne (T_mem.1 hz)), map_one, one_pow]
    have h2 : (Polynomial.nthRootsFinset (M + 1) (1 : Qb)).card = M + 1 := by
      have := T_card M
      rwa [Nat.card_eq_fintype_card, Fintype.card_coe] at this
    rw [Finset.sum_congr rfl h1, Finset.sum_const, h2, nsmul_eq_mul, mul_one,
      inv_mul_cancel₀ (by exact_mod_cast Nat.succ_ne_zero M), one_smul]
  · rw [char_sum j hc hc' h, mul_zero, zero_smul]

theorem prj_mem (j : Qb →+* Ql l) (Z : Qb → (W →ₗ[Ql l] W)) (c : ℕ) (hl : ¬ l ∣ M + 1) (Λ : Submodule (Ol l) W)
    (h : ∀ z : Qb, z ^ (M + 1) = 1 → ∀ x ∈ Λ, Z z x ∈ Λ) {x : W} (hx : x ∈ Λ) : prj j Z M c x ∈ Λ := by
  simp only [prj, LinearMap.smul_apply, LinearMap.sum_apply]
  refine Λ.smul_mem ⟨_, inv_natCast_succ_mem_integers hl⟩ (sum_mem fun z hz => ?_)
  have hz1 : z ^ (M + 1) = 1 := T_mem.1 hz
  have hr : (j z⁻¹) ^ c ∈ Ol l :=
    pow_mem (mem_integers_of_pow_succ_eq_one l (N := M) (by rw [← map_pow, inv_pow, hz1, inv_one, map_one])) _
  exact Λ.smul_mem ⟨_, hr⟩ (h z hz1 x hx)

theorem val_pow_ne (hp : DworkFamily.Par (M + 1) n u) {m m' : Fin n} (h : m ≠ m') :
    ((u : ZMod (M + 1)) ^ m.val).val ≠ ((u : ZMod (M + 1)) ^ m'.val).val := fun e => by
  have e1 := ZMod.val_injective (M + 1) e
  have hU : orderOf (u_unit hp).unit = n := by
    rw [← orderOf_units, IsUnit.unit_spec]
    exact hp.ord
  have e2 : (u_unit hp).unit ^ m.val = (u_unit hp).unit ^ m'.val :=
    Units.ext (by simpa using e1)
  have := pow_injOn_Iio_orderOf (x := (u_unit hp).unit)
  rw [hU] at this
  exact h (Fin.ext (this m.2 m'.2 e2))

theorem exists_symmetrisedLattice_eigenbasis (h2 : T.SymmetrisedLatticeFree) (h3 : T.SymmetrisedLatticeAutTrace) {L : Submodule (Ol l) W} {D : (Fin (M + 1) → Qb) → (W →ₗ[Ql l] W)}
    {P : ZMod (M + 1) → (W →ₗ[Ql l] W)} (j : Qb →+* Ql l) (Z : Qb → (W →ₗ[Ql l] W)) (hs : Sys l n u L D P)
    (hZN : ∀ z : Qb, z ^ (M + 1) = 1 → Nrm l n u D P 1 (Z z)) (hZ1 : Z 1 = LinearMap.id)
    (hZm : ∀ z z' : Qb, z ^ (M + 1) = 1 → z' ^ (M + 1) = 1 → Z (z * z') = Z z ∘ₗ Z z')
    (hZL : ∀ z : Qb, z ^ (M + 1) = 1 → ∀ v ∈ L, Z z v ∈ L)
    (hfr : Module.finrank (Ql l) (SymmetrisedEigenspace l j n u D P) = n)
    (hev : ∀ m < n, ∃ v ∈ SymmetrisedEigenspace l j n u D P, v ≠ 0 ∧ ∀ z : Qb, z ^ (M + 1) = 1 →
      Z z v = (j z ^ (((u : ZMod (M + 1)) ^ m).val)) • v) :
    ∃ b : Module.Basis (Fin n) (Ol l) (SymmetrisedEigenlattice l j n u L D P), ∀ z : Qb, z ^ (M + 1) = 1 → ∀ m : Fin n,
      Z z (b m : W) = (j z ^ (((u : ZMod (M + 1)) ^ m.val).val)) • (b m : W) := by
  have := hs.fd
  have hp := hs.par
  have hev' : ∀ m : Fin n, ∃ v ∈ SymmetrisedEigenspace l j n u D P, v ≠ 0 ∧ ∀ z : Qb, z ^ (M + 1) = 1 →
      Z z v = (j z ^ (((u : ZMod (M + 1)) ^ m.val).val)) • v := fun m => hev m m.2
  choose v hvS hv0 hvZ using hev'
  have hπv : ∀ m m', prj j Z M ((u : ZMod (M + 1)) ^ (m : Fin n).val).val (v m') = if m = m' then v m else 0 := by
    intro m m'
    rw [prj_eig j Z (ZMod.val_lt _) (ZMod.val_lt _) (hvZ m')]
    by_cases h : m = m'
    · subst h
      simp
    · rw [if_neg h, if_neg (val_pow_ne hp h)]
  have hli : LinearIndependent (Ql l) v := by
    refine Fintype.linearIndependent_iff.2 fun g hg i => ?_
    have h1 := congrArg (prj j Z M ((u : ZMod (M + 1)) ^ i.val).val) hg
    simp only [map_sum, map_smul, hπv, map_zero, smul_ite, smul_zero, Finset.sum_ite_eq,
      Finset.mem_univ, if_true] at h1
    exact (smul_eq_zero.1 h1).resolve_right (hv0 i)
  have hspan : Submodule.span (Ql l) (Set.range v) = SymmetrisedEigenspace l j n u D P := by
    refine Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.2 ?_) ?_
    · rintro _ ⟨m, rfl⟩
      exact hvS m
    · rw [finrank_span_eq_card hli, hfr, Fintype.card_fin]
  have hRestrictionMapsStabilizers : ∀ z : Qb, z ^ (M + 1) = 1 → ∀ x ∈ SymmetrisedEigenlattice l j n u L D P, Z z x ∈ SymmetrisedEigenlattice l j n u L D P := by
    intro z hz x hx
    have hz' : z⁻¹ ^ (M + 1) = 1 := by rw [inv_pow, hz, inv_one]
    have hz0 : z ≠ 0 := root_ne hz
    have i1 : Z z ∘ₗ Z z⁻¹ = LinearMap.id := by rw [← hZm z _ hz hz', mul_inv_cancel₀ hz0, hZ1]
    have i2 : Z z⁻¹ ∘ₗ Z z = LinearMap.id := by rw [← hZm _ z hz' hz, inv_mul_cancel₀ hz0, hZ1]
    have hA : DworkFamily.MemPowersMod (M + 1) n u 1 := ⟨0, hp.np.pos, by simp⟩
    exact ((h3 l j 1 1 (Z z) (Z z⁻¹) hs hA (one_mul 1) (hZN z hz) (hZN _ hz') i1 i2 (hZL z hz) (hZL _ hz')).1.2 x).2 hx
  obtain ⟨b0⟩ := (h2 l j hs).1
  have hb0 := ((h2 l j hs).2 b0).2
  obtain ⟨b, hb⟩ := basis_of_proj (SymmetrisedEigenlattice l j n u L D P) (symmetrisedLattice_fg j hs) v hli
    (fun m => prj j Z M ((u : ZMod (M + 1)) ^ m.val).val)
    (fun m x hx => prj_mem j Z _ hs.lN _ hRestrictionMapsStabilizers hx) hπv
    (fun x hx => by rw [hspan]; exact hx.2)
    (fun m => by
      have h1 := hvS m
      rw [← hb0] at h1
      refine Submodule.span_mono ?_ h1
      rintro _ ⟨i, rfl⟩
      exact (b0 i).2)
  refine ⟨b, fun z hz m => ?_⟩
  obtain ⟨c, hc⟩ := hb m
  rw [hc, map_smul, hvZ m z hz, smul_comm]
end DworkPolarisationAlgebra
end DworkFamily.G
end
end
section

namespace DworkFamily.G

open DworkPolarisationAlgebra in
theorem symmetrisedLatticePolarisation_holds (_h1 : T.EigenProjectorBasicFacts) : T.SymmetrisedLatticePolarisation := by
  intro l _ M n u W _ _ L D P j B a t t' Gs Gs' G G' e hs hB hBD hBP ha ht htt hNs hs1 hs2 hN hG1 hG2 hBG
  exact symmetrisedLatticePolarisation_aux j B a t t' Gs Gs' G G' e hs hB hBD hBP ha ht htt hNs hs1 hs2 hN hG1 hG2 hBG

open DworkPolarisationAlgebra in
theorem symmetrisedLatticeEigenbasis_holds (_h1 : T.EigenProjectorBasicFacts) (h2 : T.SymmetrisedLatticeFree) (h3 : T.SymmetrisedLatticeAutTrace) : T.SymmetrisedLatticeEigenbasis := by
  intro l _ M n u W _ _ L D P j Z hs hZN hZ1 hZm hZL hfr hev
  exact exists_symmetrisedLattice_eigenbasis h2 h3 j Z hs hZN hZ1 hZm hZL hfr hev
end DworkFamily.G

end
