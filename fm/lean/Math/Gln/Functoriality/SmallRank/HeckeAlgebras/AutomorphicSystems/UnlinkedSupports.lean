import Gln.Functoriality.SmallRank.AutomorphicForms.TensorProduct.WeakProductRanks
import Gln.Functoriality.SmallRank.HeckeAlgebras.AutomorphicSystems.SemilinearJointEigenvector
import Gln.Functoriality.SmallRank.HeckeAlgebras.AutomorphicSystems.TameCharacters
import Gln.Functoriality.SmallRank.GaloisRepresentations.TameLiftingRings.FlatnessAndPoints
import Gln.Functoriality.SmallRank.AutomorphicForms.LocalComponents.SupportTransport
import Gln.Functoriality.SmallRank.HeckeAlgebras.CongruenceInterpolation.CommonEigenvector
import Gln.Functoriality.SmallRank.HeckeAlgebras.AutomorphicSystems.FixedVectors
import Gln.Functoriality.SmallRank.HeckeAlgebras.AutomorphicSystems.BlockStructures
section

open scoped Matrix NumberField Classical
open IsDedekindDomain
open CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicRepresentationsGL WeilDeligneTheory BaseChangeAndInduction
open AutomorphicComparison (Rp GLv)
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm)
open AutomorphicTensorProduct (IsUnlinkedSegmentProduct Sm Ex str)

namespace TameTaylorWilesSystems
namespace HeckeEigensystems
noncomputable section

theorem small_exponent_of_unlinked {x : Pt} {a : Cl x} {M : Multiset (Cl x × ℕ)} {n : ℕ} (hM : IsUnlinkedSegmentProduct a M) (sm : Sm M)
    (ξ : Fin n → Chr x) (hc : ∀ i, Continuous (ξ i))
    (hs : supp a = Finset.univ.val.map fun i => ch (ξ i))
    (hr : ∀ i j, ξ i ≠ ξ j * nu x 1) (i : Fin n) :
    ∃ t : ℝ, |t| < 1 / 2 ∧ ∀ u : x.Kˣ, ‖(ξ i u : ℂ)‖ = ‖(u : x.K)‖ ^ t := by
  have hsupp := AutomorphicTensorProduct.IsUnlinkedSegmentProduct.supp hM
  have sub : ∀ p ∈ M, ∀ c ∈ str p, ∃ i', c = ch (ξ i') := fun p hp c hc' => by
    have : c ∈ supp a := hsupp ▸ Multiset.mem_bind.2 ⟨p, hp, hc'⟩
    rw [hs] at this
    obtain ⟨i', -, e⟩ := Multiset.mem_map.1 this
    exact ⟨i', e.symm⟩
  have hmem : ch (ξ i) ∈ M.bind str := hsupp ▸ hs ▸ Multiset.mem_map_of_mem _ (Finset.mem_univ_val i)
  obtain ⟨⟨c, k⟩, pM, hp⟩ := Multiset.mem_bind.1 hmem
  obtain ⟨j, hj, e⟩ := Multiset.mem_map.1 hp
  have hjk : j ≤ k := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
  have step : ∀ j' ≤ k, ∃ i', ξ i' = nu x ((j' : ℂ) - j) * ξ i := fun j' hj' => by
    have hc' : tw (nu x ((j' : ℂ) - (k : ℂ) / 2)) c ∈ str (c, k) :=
      Multiset.mem_map.2 ⟨j', Finset.mem_range.2 (Nat.lt_succ_iff.2 hj'), rfl⟩
    obtain ⟨i', e'⟩ := sub _ pM _ hc'
    have e2 : tw (nu x ((j' : ℂ) - (k : ℂ) / 2)) c = ch (nu x ((j' : ℂ) - j) * ξ i) := by
      rw [← twist_charClass, ← e, AutomorphicTensorProduct.tw_nu_nu]
      congr 2
      ring
    exact ⟨i', charClass_injective (e'.symm.trans e2)⟩
  have k0 : k = 0 := by
    by_contra hk
    rcases Nat.lt_or_ge j k with h | h
    · obtain ⟨i', e3⟩ := step (j + 1) h
      have e4 : ((j + 1 : ℕ) : ℂ) - j = 1 := by push_cast; ring
      rw [e4] at e3
      refine hr i' i (MonoidHom.ext fun u => ?_)
      have := DFunLike.congr_fun e3 u
      simpa [mul_comm] using this
    · obtain ⟨m, rfl⟩ : ∃ m, j = m + 1 := ⟨j - 1, by omega⟩
      obtain ⟨i', e3⟩ := step m (by omega)
      have e4 : (m : ℂ) - ((m + 1 : ℕ) : ℂ) = -1 := by push_cast; ring
      rw [e4] at e3
      refine hr i i' (MonoidHom.ext fun u => ?_)
      have h1 := DFunLike.congr_fun e3 u
      have h2 := DFunLike.congr_fun (nu_add (x := x) (-1) 1) u
      rw [neg_add_cancel, nu_zero] at h2
      simp only [MonoidHom.mul_apply, MonoidHom.one_apply] at h1 h2 ⊢
      rw [h1, mul_comm (nu x (-1) u), mul_assoc, ← h2, mul_one]
  subst k0
  have j0 : j = 0 := by omega
  subst j0
  have ec : c = ch (ξ i) := by
    have : tw (nu x (((0 : ℕ) : ℂ) - ((0 : ℕ) : ℂ) / 2)) c = ch (ξ i) := e
    rwa [show (((0 : ℕ) : ℂ) - ((0 : ℕ) : ℂ) / 2) = 0 by simp, AutomorphicTensorProduct.tw_nu_zero] at this
  obtain ⟨-, t, ht, ht'⟩ := sm _ pM
  refine ⟨t, ht', fun u => ?_⟩
  have := ht u
  simp only at this
  rw [ec] at this
  rwa [centralChar_charClass (hc i), dim_charClass (hc i), Nat.cast_one, one_mul] at this

end
end HeckeEigensystems
end TameTaylorWilesSystems
end
section

open scoped Matrix Classical NumberField
open IsDedekindDomain IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing
open LocalHarmonicAnalysis.LinkedSegments (cl supp)
set_option linter.unusedSectionVars false

namespace TameTaylorWilesSystems
namespace HeckeEigensystems
noncomputable section

theorem sum_fibres {s a : ℕ} {α : Type} (bb : Fin a → Fin s) (ξ : Fin s → α) (n : Fin s → ℕ)
    (hn : ∀ j, n j = (Finset.univ.filter fun i => bb i = j).card) :
    (∑ j, n j • ({ξ j} : Multiset α)) = Finset.univ.val.map fun i => ξ (bb i) := by
  have h1 : (Finset.univ.val.map bb) = ∑ j, n j • ({j} : Multiset (Fin s)) := by
    ext j'
    rw [Multiset.count_sum']
    simp only [Multiset.count_nsmul, Multiset.count_singleton]
    rw [Finset.sum_eq_single j' (fun j _ h => by simp [Ne.symm h]) (fun h => absurd (Finset.mem_univ _) h)]
    simp only [if_true, mul_one, hn]
    rw [Multiset.count_map, Finset.card_def, Finset.filter_val]
    congr 1
    exact Multiset.filter_congr fun x _ => by simp [eq_comm]
  have h2 : (Finset.univ.val.map fun i => ξ (bb i)) = (Finset.univ.val.map bb).map ξ := by
    rw [Multiset.map_map]; rfl
  rw [h2, h1]
  have := map_sum (Multiset.mapAddMonoidHom ξ) (fun j => n j • ({j} : Multiset (Fin s))) Finset.univ
  simp only [Multiset.coe_mapAddMonoidHom, map_nsmul] at this
  rw [this]
  simp

theorem jordanTypeEquations_of_tyI {a s : ℕ} {A : Type} [CommRing A] {n : Fin s → ℕ} {c : Fin s → A}
    {σ : Matrix (Fin a) (Fin a) A} (h : tyI n c σ = ⊥) : JordanTypeEquations n c σ := by
  have g0 : ∀ r ∈ ({r | ∃ i, r = (σ.charpoly - ∏ j, (Polynomial.X - Polynomial.C (c j)) ^ n j).coeff i} ∪
      {r | ∃ (I : Finset (Fin s)) (f g : Fin (a - ∑ j ∈ I, n j + 1) → Fin a),
        r = ((Polynomial.aeval σ (∏ j ∈ I, (Polynomial.X - Polynomial.C (c j)))).submatrix f g).det}), r = 0 :=
    fun r hr => by
      have : r ∈ tyI n c σ := Ideal.subset_span hr
      rwa [h, Ideal.mem_bot] at this
  refine ⟨?_, fun I f g => g0 _ (Or.inr ⟨I, f, g, rfl⟩)⟩
  rw [← sub_eq_zero]
  refine Polynomial.ext fun i => ?_
  simpa using g0 _ (Or.inl ⟨i, rfl⟩)

theorem jordanTypeEquations_conj₃ {a s : ℕ} {A : Type} [CommRing A] (bb : Fin a → Fin s) (c : Fin s → A) (n : Fin s → ℕ)
    (hn : ∀ j, n j = (Finset.univ.filter fun i => bb i = j).card) (M : Matrix (Fin a) (Fin a) A)
    (X : (Matrix (Fin a) (Fin a) A)ˣ) (hX : X.val * M * X⁻¹.val = Matrix.diagonal fun i => c (bb i)) :
    JordanTypeEquations n c M := jordanTypeEquations_of_tyI (TypeIdealGenerators.typeIdeal_eq_bot_of_conj_diagonal bb c n hn M X hX)

variable {l a : ℕ} [Fact l.Prime] {K : Fld} [NumberField K]

theorem principalSeries_of_iwahori_eigenvector (hF : TameTaylorWilesSystems.T.FinIdx) (hU : TameTaylorWilesSystems.T.IwahoriUOperatorsCommute) (hJ : TameTaylorWilesSystems.T.Jac) (hPs : TameTaylorWilesSystems.T.Psi) (hSg : AutomorphicTensorProduct.UnitaryCuspSmallCentres)
    (hG : BaseChangeAndInduction.Glob) (ι : Ql l ≃+* ℂ) (ha1 : 0 < a) (π : AutomorphicRepresentationsGL.Cusp K (Fin a)) (hun : π.Unitary)
    (w : Pl K) (P : Ideal Zb) (hw : Ov w P)
    {M : Type} [AddCommGroup M] [Module (Ql l) M] (τ : Representation (Ql l) (Gv w a) M)
    (W : Submodule (Ql l) M)
    (hW : W ≤ Submodule.span (Ql l) {f | ∃ φ : (π.loc w).Y →ₛₗ[ι.symm.toRingHom] M, (∀ y, φ y ∈ W) ∧
      (∀ h y, φ ((π.loc w).π h y) = τ h (φ y)) ∧ ∃ y, f = φ y})
    (ϖ : (Fv w)ˣ) (b : Fin a → ℕ) (hb : ∀ i, b i < a) (χ : Fin a → Fv w → Ql l) (u : ℕ → Ql l)
    (hϖ : Unif ϖ) (hmono : Monotone b) (hχ : ∀ j, IsTameChar w (χ j))
    (hdist : ∀ i j, b i ≠ b j → ∃ y, Valued.v y = 1 ∧ χ ⟨b i, hb i⟩ y ≠ χ ⟨b j, hb j⟩ y)
    (hpar : W ⊓ Iso τ (Par w b) (chB w b χ) ≠ ⊥) (f : M)
    (hf : f ∈ W ⊓ Iso τ (IwahoriSubgroup₃ w a) (chB w (fun i => i.val) fun i => χ ⟨b i, hb i⟩)) (hf0 : f ≠ 0)
    (hu : ∀ j ≤ a, u j ≠ 0 ∧ hkR τ (IwahoriSubgroup₃ w a) (IwahoriSubgroup₃ w a) (chB w (fun i => i.val) fun i => χ ⟨b i, hb i⟩)
      (diagonalPowerOnSet ϖ (firstS a j)) f = u j • f) {s : ℕ} (bb : Fin a → Fin s) (ξ : Fin s → G → ℂ)
    (hξ : ∀ i, ∀ g ∈ Ine P ⊓ Gal K, ξ (bb i) g = ι (χ ⟨b i, hb i⟩ (rc w P g))) (n : Fin s → ℕ)
    (hn : ∀ j, n j = (Finset.univ.filter fun i => bb i = j).card) :
    PolarisedDeformation.IsUnlinkedPrincipalSeries π P (∑ j, n j • ({ξ j} : Multiset (G → ℂ))) := by
  have hP := hw.1
  have hRc := T.rc K w P hw
  have hne0 : ∀ g ∈ Ine P ⊓ Gal K, rc w P g ≠ 0 := fun g hg e => by
    have := hRc.1 g hg
    rw [e, map_zero] at this
    exact zero_ne_one this
  obtain rfl : (PolarisedDeformation.pt K P hP).v = w := S1.place_eq_of_over hw hP
  obtain ⟨hgood, hgen, hgp, -⟩ := hG K a π (PolarisedDeformation.pt K P hP).v ha1
  obtain ⟨y, hy, hy0, hyu⟩ := S1.eig_vec hF hU ι (π.loc (PolarisedDeformation.pt K P hP).v) hgood τ W hW (fun i => χ ⟨b i, hb i⟩)
    (fun i => hχ _) ϖ hϖ u hf hf0 (fun j hj => (hu j hj).2)
  obtain ⟨ξ', hξc, hξs, hξu, -⟩ := hJ (PolarisedDeformation.pt K P hP) a (π.loc (PolarisedDeformation.pt K P hP).v) (fun i t => ι (χ ⟨b i, hb i⟩ t)) ϖ (fun j => ι (u j))
    hgood (fun i => S1.tame_map ι (hχ _)) hϖ y hy hy0
    (fun j hj => ⟨fun e => (hu j hj).1 (ι.injective (e.trans (map_zero ι).symm)), hyu j hj⟩)
  have hunl := hPs (PolarisedDeformation.pt K P hP) a (π.loc (PolarisedDeformation.pt K P hP).v) (AutomorphicTensorProduct.ψv (PolarisedDeformation.pt K P hP).v) b hb (fun j t => ι (χ j t)) ξ' hgp hgood hgen hmono
    (fun j => S1.tame_map ι (hχ j)) (fun i j hij => by
      obtain ⟨t, ht, hne⟩ := hdist i j hij; exact ⟨t, ht, fun e => hne (ι.injective e)⟩)
    (S1.par_ne hF ι (π.loc (PolarisedDeformation.pt K P hP).v) hgood τ W hW b χ hχ hpar) hξc hξs
  let ξv : Fin a → BaseChangeAndInduction.Chr (WeilDeligneTheory.ptV K (PolarisedDeformation.pt K P hP).v) := ξ'
  have hunl' : ∀ i j, ξv i ≠ ξv j * BaseChangeAndInduction.nu (WeilDeligneTheory.ptV K (PolarisedDeformation.pt K P hP).v) 1 := fun i j e => by
    refine hunl i j (MonoidHom.ext fun u => ?_)
    have h1 := DFunLike.congr_fun e u
    have h2 := DFunLike.congr_fun (PolarisedDeformation.kb.nu_eq P hP 1) u
    rw [MonoidHom.mul_apply, h2]
    exact h1
  have hξs' : supp (AutomorphicTensorProduct.localComponentClass π (PolarisedDeformation.pt K P hP).v) = Finset.univ.val.map fun i => BaseChangeAndInduction.ch (ξv i) := hξs
  obtain ⟨Ms, hMs, sm⟩ := hSg K (AutomorphicTensorProduct.cf π ha1) (PolarisedDeformation.pt K P hP).v hun
  have ht := small_exponent_of_unlinked (x := WeilDeligneTheory.ptV K (PolarisedDeformation.pt K P hP).v) (n := a) hMs sm ξv hξc hξs' hunl'
  have hpsv : PolarisedDeformation.kb.PSv π (PolarisedDeformation.pt K P hP).v (Finset.univ.val.map ξv) := by
    refine ⟨hξs'.trans (by rw [Multiset.map_map]; rfl), fun c hc => ?_⟩
    obtain ⟨i, -, rfl⟩ := Multiset.mem_map.1 hc
    obtain ⟨t, h1, h2⟩ := ht i
    exact ⟨hξc i, t, by simpa using h1, fun a => (h2 a).trans (by rw [AutomorphicTensorProduct.norm_nu]; simp)⟩
  refine PolarisedDeformation.kb.psu_of_psv_of_rel hP hpsv ?_
  rw [sum_fibres bb ξ n hn]
  refine Multiset.rel_map.2 (Multiset.rel_refl_of_refl_on fun i _ g hg => ?_)
  have hv := hRc.1 g hg
  obtain ⟨hWg, e⟩ := S1.rc_unit hP (Units.mk0 _ (hne0 g hg)) rfl
  rw [hξ i g hg]
  simp only [WeilDeligneTheory.chQ, WeilDeligneTheory.subgroupExtendByZero₃, dif_pos hWg]
  rw [e]
  exact hξu i _ hv

end
end HeckeEigensystems
end TameTaylorWilesSystems
end
section

open scoped Matrix Classical NumberField
open IsDedekindDomain IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing
open AutomorphicRepresentationsGL (Cusp)
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

namespace TameTaylorWilesSystems
namespace HeckeEigensystems
noncomputable section
variable {l a : ℕ} [Fact l.Prime] {K : Fld} [NumberField K]

def bl (β : ∀ w : Pl K, SymplecticTransfer.Blocks a) (w : Pl K) (i : Fin a) : ℕ := ((β w).blk i : ℕ)
def BlockParahoricSubgroup (β : ∀ w : Pl K, SymplecticTransfer.Blocks a) (w : Pl K) : Subgroup (Gv w a) := Par w (bl β w)

theorem bl_lt_rank (β : ∀ w : Pl K, SymplecticTransfer.Blocks a) (w : Pl K) (i : Fin a) : bl β w i < a := UnitaryFormTowers.blk_lt (β w) i
theorem blockIndex_monotone₂ (β : ∀ w : Pl K, SymplecticTransfer.Blocks a) (w : Pl K) : Monotone (bl β w) := fun _ _ h => (β w).mono h

variable {ι : Ql l ≃+* ℂ} {π' : Cusp K (Fin a)} {R' : Rep a (Ol l)} {D : Set (Ideal Zb)} {Y : PolarisedDeformation.TameTypeData l a}
  {T T₀ : Finset (Ideal Zb)} {Q : Finset (Pl K)} {β : ∀ w : Pl K, SymplecticTransfer.Blocks a}
  {χ : ∀ w : Pl K, Fin a → Fv w → Ql l}

structure P2 (ι : Ql l ≃+* ℂ) (π' : Cusp K (Fin a)) (R' : Rep a (Ol l)) (D : Set (Ideal Zb)) (Y : PolarisedDeformation.TameTypeData l a)
    (T T₀ : Finset (Ideal Zb)) (Q : Finset (Pl K)) (β : ∀ w : Pl K, SymplecticTransfer.Blocks a)
    (χ : ∀ w : Pl K, Fin a → Fv w → Ql l) : Prop where
  hk : PolarisedDeformation.Known K ι π' R' D
  ok : Y.Ok K D (red R')
  sub : Y.T ⊆ T
  cov : PolarisedDeformation.Cov l K T (D ∪ Y.U K)
  two : PolarisedDeformation.Two D ∅
  reps : PolarisedDeformation.GreenbergWilesCohomology.Reps (PolarisedDeformation.kp K) T₀
  inD : ∀ P ∈ T₀, P ∈ D
  cv : ∀ P ∈ D, ∃ P' ∈ T₀, Same (PolarisedDeformation.kp K) P' P
  far : ∃ P₁ ∈ T₀, ∃ P₂ ∈ T₀, PolarisedDeformation.Far P₁ P₂
  qm : ∀ P ∈ Y.T, ∃ w ∈ Q, Ov w P
  qo : ∀ w ∈ Q, ∃ P ∈ Y.T, Ov w P
  tame : ∀ w j, IsTameChar w (χ w j)
  near : ∀ w j y, ‖χ w j y - 1‖ < 1
  pw : ∀ w j y, ∃ N : ℕ, χ w j y ^ l ^ N = 1
  blk : ∀ w, ∀ P ∈ Y.T, Ov w P → (β w).r = Y.s P ∧ (∀ j : Fin (Y.s P), AutomorphicTensorProduct.sz (β w) j = Y.n P j) ∧
    ∀ (j : Fin (Y.s P)) (h : (j : ℕ) < a), χ w ⟨j, h⟩ (rc w P (Y.τ P)) = Y.c P j
  Trp : PolarisedDeformation.GreenbergWilesCohomology.Reps (PolarisedDeformation.kp K) T

theorem inU {Y : PolarisedDeformation.TameTypeData l a} {P : Ideal Zb} (h : P ∈ Y.T) : P ∈ Y.U K := S1.not_out h

namespace P2
variable (h : P2 ι π' R' D Y T T₀ Q β χ)
include h

theorem notD {P : Ideal Zb} (hP : P ∈ Y.T) : P ∉ D :=
  Set.disjoint_right.1 h.ok.disj (inU hP)

theorem max {P : Ideal Zb} (hP : P ∈ Y.T) : P.IsMaximal := h.ok.reps.1 P hP

theorem gdY {w : Pl K} {P : Ideal Zb} (hP : P ∈ Y.T) (hov : Ov w P) : Gd (PolarisedDeformation.kp K) T₀ w := fun P'' h' => by
  obtain ⟨g, hg, rfl⟩ := UnitaryFormTowers.same_place_of_liesOver hov h'
  refine ⟨fun P' hP' s => h.notD hP ?_, UnitaryFormTowers.spl_conj (h.ok.dv.spl P (inU hP)) hg⟩
  have h1 := UnitaryFormTowers.mem_D_of_same h.hk.dv (h.inD P' hP') s
  exact UnitaryFormTowers.mem_D_of_same h.hk.dv h1 (UnitaryFormTowers.same_symm (UnitaryFormTowers.same_mono (UnitaryFormTowers.subfield_le_self K) ⟨g, hg, rfl⟩))

theorem gdQ {w : Pl K} (hw : w ∈ Q) : Gd (PolarisedDeformation.kp K) T₀ w := by
  obtain ⟨P, hP, hov⟩ := h.qo w hw
  exact h.gdY hP hov

theorem w_eq {w w' : Pl K} {P : Ideal Zb} (hov : Ov w P) (hov' : Ov w' P) : w = w' :=
  HeightOneSpectrum.ext (hov.2.symm.trans hov'.2)

theorem apQ {w w' : Pl K} (hw : w ∈ Q) (hw' : w' ∈ Q) (hne : w ≠ w') : Apart (PolarisedDeformation.kp K) w w' := by
  obtain ⟨P, hP, hov⟩ := h.qo w hw
  obtain ⟨P', hP', hov'⟩ := h.qo w' hw'
  intro P1 P2 h1 h2 s
  have s1 : Same (PolarisedDeformation.kp K) P P1 := UnitaryFormTowers.same_mono (UnitaryFormTowers.subfield_le_self K) (UnitaryFormTowers.same_place_of_liesOver hov h1)
  have s2 : Same (PolarisedDeformation.kp K) P' P2 := UnitaryFormTowers.same_mono (UnitaryFormTowers.subfield_le_self K) (UnitaryFormTowers.same_place_of_liesOver hov' h2)
  have e := h.ok.reps.2 P hP P' hP' (UnitaryFormTowers.same_trans s1 (UnitaryFormTowers.same_trans s (UnitaryFormTowers.same_symm s2)))
  exact hne (h.w_eq hov (e ▸ hov'))

theorem mem_of_over_of_over {w : Pl K} {P₁ P : Ideal Zb} (hw : P₁ ∈ Y.T) (hov : Ov w P₁) (hov' : Ov w P) : P ∈ Y.U K :=
  fun o => o P₁ hw (UnitaryFormTowers.same_mono (UnitaryFormTowers.subfield_le_self K) (UnitaryFormTowers.same_place_of_liesOver hov hov'))

theorem excludedPrimesHypothesis_holds : S1.ExcludedPrimesHypothesis l (PolarisedDeformation.kp K) T₀ T Q := fun P hP ho => by
  obtain ⟨h1, h2⟩ := (h.cov P hP).1 ho
  refine ⟨fun P' hP' s => h1 (Or.inl (UnitaryFormTowers.mem_D_of_same h.hk.dv (h.inD P' hP') s)), h2, fun w hw hov => ?_⟩
  obtain ⟨P₁, hP₁, hov₁⟩ := h.qo w hw
  exact h1 (Or.inr (h.mem_of_over_of_over hP₁ hov₁ hov))

theorem hypotheses_erase_place {P₀ : Ideal Zb} {w₀ : Pl K} (h₀ : P₀ ∈ Y.T) (hov : Ov w₀ P₀) :
    S1.ExcludedPrimesHypothesis l (PolarisedDeformation.kp K) T₀ (T.erase P₀) (Q.erase w₀) := fun P hP ho => by
  by_cases s : Same (PolarisedDeformation.kp K) P₀ P
  · refine ⟨fun P' hP' s' => h.notD h₀ ?_, ?_, fun w hw hov' => ?_⟩
    · exact UnitaryFormTowers.mem_D_of_same h.hk.dv (UnitaryFormTowers.mem_D_of_same h.hk.dv (h.inD P' hP') s') (UnitaryFormTowers.same_symm s)
    · exact fun hl => h.ok.dv.ne P₀ (inU h₀) ((UnitaryFormTowers.same_nat s l).2 hl)
    · obtain ⟨hne, hwQ⟩ := Finset.mem_erase.1 hw
      obtain ⟨P₁, hP₁, hov₁⟩ := h.qo w hwQ
      have s1 : Same (PolarisedDeformation.kp K) P₁ P := UnitaryFormTowers.same_mono (UnitaryFormTowers.subfield_le_self K) (UnitaryFormTowers.same_place_of_liesOver hov₁ hov')
      have e := h.ok.reps.2 P₀ h₀ P₁ hP₁ (UnitaryFormTowers.same_trans s (UnitaryFormTowers.same_symm s1))
      exact hne (h.w_eq (e ▸ hov₁) hov)
  · have ho' : PolarisedDeformation.GreenbergWilesCohomology.Out (PolarisedDeformation.kp K) T P := fun P' hP' s' => by
      by_cases e : P' = P₀
      · exact s (e ▸ s')
      · exact ho P' (Finset.mem_erase.2 ⟨e, hP'⟩) s'
    obtain ⟨h1, h2, h3⟩ := h.excludedPrimesHypothesis_holds P hP ho'
    exact ⟨h1, h2, fun w hw => h3 w (Finset.mem_of_mem_erase hw)⟩

theorem gd1 {P₀ : Ideal Zb} {w₀ : Pl K} (h₀ : P₀ ∈ Y.T) (hov : Ov w₀ P₀) :
    Gd (PolarisedDeformation.kp K) (T.erase P₀) w₀ := fun P'' h' => by
  obtain ⟨g, hg, rfl⟩ := UnitaryFormTowers.same_place_of_liesOver hov h'
  refine ⟨fun P' hP' s => ?_, UnitaryFormTowers.spl_conj (h.ok.dv.spl P₀ (inU h₀)) hg⟩
  have s1 : Same (PolarisedDeformation.kp K) P₀ P' := UnitaryFormTowers.same_trans (UnitaryFormTowers.same_mono (UnitaryFormTowers.subfield_le_self K) ⟨g, hg, rfl⟩) (UnitaryFormTowers.same_symm s)
  obtain ⟨hne, hT⟩ := Finset.mem_erase.1 hP'
  exact hne (h.Trp.2 P₀ (h.sub h₀) P' hT s1).symm

end P2

end
end HeckeEigensystems
end TameTaylorWilesSystems
end
section

open scoped Matrix Classical NumberField
open IsDedekindDomain IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing
open AutomorphicRepresentationsGL (Cusp)
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

namespace TameTaylorWilesSystems
namespace HeckeEigensystems
noncomputable section
variable {l a : ℕ} [Fact l.Prime] {K : Fld} [NumberField K]

def cO (E : Cf l) (z : Ql l) : OE E := if hz : z ∈ OE E then ⟨z, hz⟩ else 1
theorem coe_toIntegers₃ {E : Cf l} {z : Ql l} (hz : z ∈ OE E) : (cO E z : Ql l) = z := by simp [cO, hz]

def χk (χ : ∀ w : Pl K, Fin a → Fv w → Ql l) (k : Bool) (w : Pl K) : Fin a → Fv w → Ql l :=
  if k then fun _ _ => 1 else χ w
def ηk (β : ∀ w : Pl K, SymplecticTransfer.Blocks a) (χ : ∀ w : Pl K, Fin a → Fv w → Ql l) (E : Cf l) (k : Bool) (w : Pl K)
    (g : Gv w a) : OE E := chB w (bl β w) (fun j y => cO E (χk χ k w j y)) g

variable {ι : Ql l ≃+* ℂ} {π' : Cusp K (Fin a)} {R' : Rep a (Ol l)} {D : Set (Ideal Zb)} {Y : PolarisedDeformation.TameTypeData l a}
  {T T₀ : Finset (Ideal Zb)} {Q : Finset (Pl K)} {β : ∀ w : Pl K, SymplecticTransfer.Blocks a}
  {χ : ∀ w : Pl K, Fin a → Fv w → Ql l} {E : Cf l}

theorem ηk_val {w : Pl K} (hm : ∀ j y, χ w j y ∈ OE E) (k : Bool) (g : Gv w a) :
    (ηk β χ E k w g : Ql l) = chB w (bl β w) (χk χ k w) g := by
  have hm' : ∀ j y, χk χ k w j y ∈ OE E := fun j y => by
    cases k
    · exact hm j y
    · exact one_mem _
  simp only [ηk, chB]
  rw [show ((∏ j, cO E (χk χ k w j (blockDet w (bl β w) j g)) : OE E) : Ql l) =
    ∏ j, (cO E (χk χ k w j (blockDet w (bl β w) j g)) : Ql l) from map_prod (OE E).subtype _ _]
  exact Finset.prod_congr rfl fun j _ => coe_toIntegers₃ (hm' j _)

namespace P2
variable (h : P2 ι π' R' D Y T T₀ Q β χ)
include h

theorem isTameChar_choice (k : Bool) (w : Pl K) (j : Fin a) : IsTameChar w (χk χ k w j) := by
  cases k
  · exact h.tame w j
  · exact UnitaryFormTowers.isTameChar_one

theorem admissible_blockParahoricSubgroup (hF : TameTaylorWilesSystems.T.FinIdx) (hm : ∀ w ∈ Q, ∀ j y, χ w j y ∈ OE E) (k : Bool) {Q₂ : Finset (Pl K)}
    (hQ₂ : Q₂ ⊆ Q) : IsAdmissibleOpenLevel (PolarisedDeformation.kp K) T₀ Q₂ (BlockParahoricSubgroup β) (fun w g => (ηk β χ E k w g : Ql l)) := by
  refine ⟨fun w hw => ?_, fun w hw w' hw' hne => h.apQ (hQ₂ hw) (hQ₂ hw') hne⟩
  have e : (fun g => (ηk β χ E k w g : Ql l)) = chB w (bl β w) (χk χ k w) :=
    funext fun g => ηk_val (hm w (hQ₂ hw)) k g
  obtain ⟨c1, cm, -⟩ := (hF K w a (bl β w) (bl β w) 1).2.2 (Ql l) a (χk χ k w) (h.isTameChar_choice k w)
  obtain ⟨k1, k2⟩ := S1.principalCongruence_le_parahoric_and_char_eq_one hF (bl β w) (χk χ k w) (h.isTameChar_choice k w)
  refine ⟨h.gdQ (hQ₂ hw), S1.parahoric_le_maximalCompact_of_finiteIndex hF _, ?_, fun x hx y hy => ?_, 1, k1, fun x hx => ?_⟩
  · exact (congrFun e 1).trans c1
  · exact (congrFun e (x * y)).trans ((cm x hx y hy).trans (by rw [← congrFun e x, ← congrFun e y]))
  · exact (congrFun e x).trans (k2 x hx)

theorem T0 : ∀ P ∈ T₀, P.IsMaximal ∧ PolarisedDeformation.Spl K P ∧ (l : Zb) ∉ P ∧ PolarisedDeformation.IsSupercuspidalAt₂ π' P := fun P hP =>
  ⟨h.hk.dv.max P (h.inD P hP), h.hk.dv.spl P (h.inD P hP), h.hk.dv.ne P (h.inD P hP),
    h.hk.sc P (h.inD P hP)⟩

theorem principalCongruence_le_blockParahoricSubgroup (hF : TameTaylorWilesSystems.T.FinIdx) (w : Pl K) : SymplecticTransfer.PrincipalCongruenceSubgroupGL w (Fin a) 1 ≤ BlockParahoricSubgroup β w :=
  S1.principalCongruenceGL_one_le.trans (S1.principalCongruence_le_parahoric_and_char_eq_one hF (bl β w) (χk χ false w) (h.isTameChar_choice false w)).1

end P2

theorem tr_eq {F L : Fld} [NumberField L] {T T' : Finset (Ideal Zb)} {Γ : Type} [Group Γ] {U U' : Subgroup Γ}
    (D : Fac F L T a Γ U) (D' : Fac F L T' a Γ U') (hi : D.i = D'.i) (w : Pl L) (A ι : Type) [CommRing A] :
    D.tr w A ι = D'.tr w A ι := by
  ext h f x
  simp [Fac.tr, hi]

namespace P2
variable (h : P2 ι π' R' D Y T T₀ Q β χ)
include h

theorem core (hAO : TameTaylorWilesSystems.T.AutOf) (hF : TameTaylorWilesSystems.T.FinIdx) (hFm : TameTaylorWilesSystems.T.FormsFiniteFreeBaseChange) (hH1 : TameTaylorWilesSystems.T.H1) (hBlk : ParahoricCharacters.IwahoriBlockCharacter)
    {𝒢 : DefiniteUnitaryGroupDatum l a K T₀} {𝒟 : UnitaryFormsDatum 𝒢 ι 0 π'} (hfE : FiniteDimensional ℚ_[l] E)
    (hρE : ∀ g i j, 𝒢.ρ g i j ∈ OE E) (hidx : a < (Gal (AutomorphyLiftingStatement.cyc l)).relIndex (Gal K))
    (hm : ∀ w ∈ Q, ∀ j y, χ w j y ∈ OE E) {P₀ : Ideal Zb} {w₀ : Pl K} (h₀ : P₀ ∈ Y.T) (hw₀ : w₀ ∈ Q)
    (hov : Ov w₀ P₀) (hq : (Ideal.absNorm w₀.asIdeal : kl l) = 1) (y : 𝒟.X) {Q' : Finset (Pl K)}
    {b' : Pl K → Fin a → ℕ} {χ' : ∀ w : Pl K, Fin a → Fv w → Ql l} (hB : Adm (PolarisedDeformation.kp K) T Q' b' χ')
    (hy : 𝒟.V y ⊓ 𝒢.D.CharacterIsotypicForms 𝒢.Δ (𝒢.τ 𝒟.ξ) (Q ∪ Q') (S1.CombinedLevel Q (BlockParahoricSubgroup β) b')
      (S1.ec Q (fun w g => (ηk β χ E false w g : Ql l)) b' χ') ≠ ⊥) {ϖ : (Fv w₀)ˣ} (hϖ : Unif ϖ) :
    ∃ f ∈ 𝒟.V y, f ≠ 0 ∧ f ∈ Iso (𝒢.D.tr w₀ (Ql l) (Fin 𝒢.n × Fin 𝒟.d)) (IwahoriSubgroup₃ w₀ a)
        (chB w₀ (fun i => i.val) fun i => χ w₀ ⟨bl β w₀ i, bl_lt_rank β w₀ i⟩) ∧
      ∃ u : ℕ → Ql l, ∀ j ≤ a, u j ≠ 0 ∧
        hkR (𝒢.D.tr w₀ (Ql l) (Fin 𝒢.n × Fin 𝒟.d)) (IwahoriSubgroup₃ w₀ a) (IwahoriSubgroup₃ w₀ a)
          (chB w₀ (fun i => i.val) fun i => χ w₀ ⟨bl β w₀ i, bl_lt_rank β w₀ i⟩) (diagonalPowerOnSet ϖ (firstS a j)) f = u j • f := by
  set T₁ := T.erase P₀ with hT₁
  set Q₁ := Q.erase w₀ with hQ₁
  have hQ₁Q : Q₁ ⊆ Q := Finset.erase_subset _ _
  have hHT1 := h.hypotheses_erase_place h₀ hov
  have hT₁m : ∀ P ∈ T₁, P.IsMaximal := fun P hP => h.Trp.1 P (Finset.mem_of_mem_erase hP)
  have hQgd : ∀ w ∈ Q₁, Gd (PolarisedDeformation.kp K) T₀ w := fun w hw => h.gdQ (hQ₁Q hw)
  have hsm := small_par 𝒢 E Q₁ hQgd (BlockParahoricSubgroup β) (fun w _ => h.principalCongruence_le_blockParahoricSubgroup hF w) hidx
  obtain ⟨D₁, hDi, hDp, hη⟩ := hAO l a K ι T₀ T₁ π' 𝒢 𝒟 Q₁ (BlockParahoricSubgroup β) E h.hk.odd h.hk.one h.hk.fd h.hk.w0.1.1
    h.T0 h.far hHT1 hT₁m hfE hρE hsm hQgd
  set η := ηk β χ E false with hηdef
  have hadm := h.admissible_blockParahoricSubgroup hF hm false hQ₁Q
  obtain ⟨τ, 𝒜, e, hτ, hx⟩ := hη η hadm
  let A : AutomorphicSystemOfCharacter 𝒢 𝒟 Q₁ (BlockParahoricSubgroup β) D₁ η := ⟨τ, 𝒜, e, hτ, fun x => (hx x).1, fun x => (hx x).2.1,
    fun x => (hx x).2.2.1, fun x => (hx x).2.2.2⟩
  set x₁ := A.e.symm y
  have hex : A.e x₁ = y := A.e.apply_symm_apply y
  set b₁ := Function.update b' w₀ (bl β w₀)
  set χ₁ := Function.update χ' w₀ (χ w₀)
  have hb₁ : b₁ w₀ = bl β w₀ := Function.update_self _ _ _
  have hχ₁ : χ₁ w₀ = χ w₀ := Function.update_self _ _ _
  have hgd₁ := h.gd1 h₀ hov
  have hne' : ∀ w ∈ Q', w ≠ w₀ := fun w hw e => by
    subst e
    exact (hB.1 w hw).1 P₀ hov |>.1 P₀ (h.sub h₀) (Same.refl _ _)
  have hout : ∀ w : Pl K, Gd (PolarisedDeformation.kp K) T w → Gd (PolarisedDeformation.kp K) T₁ w := fun w hw P hP =>
    ⟨fun P' hP' s => (hw P hP).1 P' (Finset.mem_of_mem_erase hP') s, (hw P hP).2⟩
  have hap₀ : ∀ w ∈ Q', Apart (PolarisedDeformation.kp K) w₀ w := fun w hw P1 P2 h1 h2 s =>
    ((hB.1 w hw).1 P2 h2).1 P₀ (h.sub h₀) (UnitaryFormTowers.same_trans
      (UnitaryFormTowers.same_mono (UnitaryFormTowers.subfield_le_self K) (UnitaryFormTowers.same_place_of_liesOver hov h1)) s)
  have hB₁ : Adm (PolarisedDeformation.kp K) T₁ (insert w₀ Q') b₁ χ₁ := by
    refine ⟨fun w hw => ?_, fun w hw w' hw' hne => ?_⟩
    · rcases Finset.mem_insert.1 hw with rfl | hw
      · rw [hb₁, hχ₁]
        exact ⟨hgd₁, blockIndex_monotone₂ β w, bl_lt_rank β w, h.tame w⟩
      · have e : w ≠ w₀ := hne' w hw
        rw [show b₁ w = b' w from Function.update_of_ne e _ _, show χ₁ w = χ' w from Function.update_of_ne e _ _]
        obtain ⟨g1, g2, g3, g4⟩ := hB.1 w hw
        exact ⟨hout w g1, g2, g3, g4⟩
    · rcases Finset.mem_insert.1 hw with rfl | h1 <;> rcases Finset.mem_insert.1 hw' with rfl | h2
      · exact absurd rfl hne
      · exact hap₀ w' h2
      · exact UnitaryFormTowers.apart_symm (hap₀ w h1)
      · exact hB.2 w h1 w' h2 hne
  have e1 : Q₁ ∪ insert w₀ Q' = Q ∪ Q' := by
    ext w
    simp only [hQ₁, Finset.mem_union, Finset.mem_erase, Finset.mem_insert]
    by_cases e : w = w₀
    · subst e; simp [hw₀]
    · simp [e]
  have e2 : S1.CombinedLevel Q₁ (BlockParahoricSubgroup β) b₁ = S1.CombinedLevel Q (BlockParahoricSubgroup β) b' := by
    funext w
    unfold S1.CombinedLevel
    by_cases e : w = w₀
    · subst e
      rw [if_neg (Finset.notMem_erase w Q), if_pos hw₀, hb₁]; rfl
    · by_cases hw : w ∈ Q
      · rw [if_pos (Finset.mem_erase.2 ⟨e, hw⟩), if_pos hw]
      · rw [if_neg fun h' => hw (hQ₁Q h'), if_neg hw, show b₁ w = b' w from Function.update_of_ne e _ _]
  have e3 : S1.ec Q₁ (fun w g => (η w g : Ql l)) b₁ χ₁ = S1.ec Q (fun w g => (η w g : Ql l)) b' χ' := by
    funext w g
    unfold S1.ec
    by_cases e : w = w₀
    · subst e
      rw [if_neg (Finset.notMem_erase w Q), if_pos hw₀, hb₁, hχ₁]
      exact (ηk_val (hm w hw₀) false g).symm
    · by_cases hw : w ∈ Q
      · rw [if_pos (Finset.mem_erase.2 ⟨e, hw⟩), if_pos hw]
      · rw [if_neg fun h' => hw (hQ₁Q h'), if_neg hw, show b₁ w = b' w from Function.update_of_ne e _ _,
          show χ₁ w = χ' w from Function.update_of_ne e _ _]
  have hocc : A.𝒜.OccursAtLevel₂ (insert w₀ Q') b₁ χ₁ x₁ := (occurs_iff_inf_forms_ne_bot hHT1 hDp A hB₁ x₁).2 (by
    rw [hex, e1, e2, e3]; exact hy)
  have hbb : ∀ i, b₁ w₀ i < a := fun i => by rw [hb₁]; exact bl_lt_rank β w₀ i
  obtain ⟨f, hfV, hf0, hfI, u, hu⟩ := iwahori_heckeOp_eigenvector D₁ hFm hH1 hBlk A.𝒜 hB₁ (Finset.mem_insert_self w₀ Q') hbb
    (fun j y _ => by rw [hχ₁]; exact h.near w₀ j y) hq hϖ x₁ hocc
  simp only [hb₁, hχ₁] at hfI hu
  have ht := tr_eq D₁ 𝒢.D (funext fun w => congrFun hDi w) w₀ (Ql l) (Fin 𝒢.n × Fin 𝒟.d)
  rw [ht] at hfI
  simp only [ht] at hu
  refine ⟨f, ?_, hf0, hfI, u, hu⟩
  have := A.hV x₁
  rwa [this, hex] at hfV

end P2
end
end HeckeEigensystems
end TameTaylorWilesSystems
end
section

open scoped Matrix Classical NumberField
open IsDedekindDomain IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing
open AutomorphicRepresentationsGL (Cusp)
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

namespace TameTaylorWilesSystems
namespace HeckeEigensystems
noncomputable section
variable {l a : ℕ} [Fact l.Prime] {K : Fld} [NumberField K]
variable {ι : Ql l ≃+* ℂ} {π' : Cusp K (Fin a)} {R' : Rep a (Ol l)} {D : Set (Ideal Zb)} {Y : PolarisedDeformation.TameTypeData l a}
  {T T₀ : Finset (Ideal Zb)} {Q : Finset (Pl K)} {β : ∀ w : Pl K, SymplecticTransfer.Blocks a}
  {χ : ∀ w : Pl K, Fin a → Fv w → Ql l} {E : Cf l}

def blockIndexCast (β : SymplecticTransfer.Blocks a) {s : ℕ} (hr : β.r = s) (i : Fin a) : Fin s := Fin.cast hr (β.blk i)

theorem blockIndexCast_val (β : SymplecticTransfer.Blocks a) {s : ℕ} (hr : β.r = s) (i : Fin a) : (blockIndexCast β hr i : ℕ) = (β.blk i : ℕ) := rfl

theorem size_eq_card_filter_blockIndexCast (β : SymplecticTransfer.Blocks a) {s : ℕ} (hr : β.r = s) {n : Fin s → ℕ} (hn : ∀ j : Fin s, AutomorphicTensorProduct.sz β j = n j)
    (j : Fin s) : n j = (Finset.univ.filter fun i => blockIndexCast β hr i = j).card := by
  rw [← hn j]
  unfold AutomorphicTensorProduct.sz
  congr 1
  ext i
  simp [Fin.ext_iff, blockIndexCast_val]

theorem blk_lt' (β : SymplecticTransfer.Blocks a) {s : ℕ} (hr : β.r = s) (j : Fin s) : (j : ℕ) < a := by
  obtain ⟨i, hi⟩ := β.surj (Fin.cast hr.symm j)
  have := UnitaryFormTowers.blk_lt β i
  rw [hi] at this
  simpa using this

namespace P2
variable (h : P2 ι π' R' D Y T T₀ Q β χ)
include h

theorem hq₀ {P : Ideal Zb} {w : Pl K} (hP : P ∈ Y.T) (hov : Ov w P) : (Ideal.absNorm w.asIdeal : kl l) = 1 := by
  have hm := PolarisedDeformation.th3.q_mod (inferInstance : FiniteDimensional ℚ K) hov.1 (h.ok.dv.ne P (inU hP)) (h.ok.q P hP)
  rw [residueCard_eq_absNorm₆ hov] at hm
  have := (CharP.natCast_eq_natCast (kl l) l).2 hm
  simpa using this

theorem mem_parahoric_isotypic_of_mem_forms (hF : TameTaylorWilesSystems.T.FinIdx) (hm : ∀ w ∈ Q, ∀ j y, χ w j y ∈ OE E) (k : Bool) {𝒢 : DefiniteUnitaryGroupDatum l a K T₀}
    {𝒟 : UnitaryFormsDatum 𝒢 ι 0 π'} {Q' : Finset (Pl K)} {b' : Pl K → Fin a → ℕ} {χ' : ∀ w : Pl K, Fin a → Fv w → Ql l}
    (hB : Adm (PolarisedDeformation.kp K) T Q' b' χ') {f : 𝒢.Γ → Fin 𝒢.n × Fin 𝒟.d → Ql l}
    (hf : f ∈ 𝒢.D.CharacterIsotypicForms 𝒢.Δ (𝒢.τ 𝒟.ξ) (Q ∪ Q') (S1.CombinedLevel Q (BlockParahoricSubgroup β) b')
      (S1.ec Q (fun w g => (ηk β χ E k w g : Ql l)) b' χ')) {w₀ : Pl K} (hw₀ : w₀ ∈ Q) :
    f ∈ Iso (𝒢.D.tr w₀ (Ql l) (Fin 𝒢.n × Fin 𝒟.d)) (Par w₀ (bl β w₀)) (chB w₀ (bl β w₀) (χk χ k w₀)) := by
  have := fix_in 𝒢.D (τ_one (𝒟 := 𝒟)) (fun w hw => τ_inv w hw)
    (S1.isAdmissibleOpenLevel_combinedLevel hF h.excludedPrimesHypothesis_holds (h.admissible_blockParahoricSubgroup hF hm k subset_rfl) hB) (Finset.mem_union_left _ hw₀) hf
  have e1 : S1.CombinedLevel Q (BlockParahoricSubgroup β) b' w₀ = Par w₀ (bl β w₀) := by simp only [S1.CombinedLevel, if_pos hw₀]; rfl
  have e2 : S1.ec Q (fun w g => (ηk β χ E k w g : Ql l)) b' χ' w₀ = chB w₀ (bl β w₀) (χk χ k w₀) := by
    funext g
    simp only [S1.ec, if_pos hw₀]
    exact ηk_val (hm w₀ hw₀) k g
  rwa [e1, e2] at this

theorem parahoricFixed_of_isotypic₂ (hF : TameTaylorWilesSystems.T.FinIdx) (hG : BaseChangeAndInduction.Glob) {𝒢 : DefiniteUnitaryGroupDatum l a K T₀} {𝒟 : UnitaryFormsDatum 𝒢 ι 0 π'} (y : 𝒟.X)
    {f : 𝒢.Γ → Fin 𝒢.n × Fin 𝒟.d → Ql l} (hfV : f ∈ 𝒟.V y) (hf0 : f ≠ 0) {w₀ : Pl K} (hw₀ : w₀ ∈ Q)
    (hf : f ∈ Iso (𝒢.D.tr w₀ (Ql l) (Fin 𝒢.n × Fin 𝒟.d)) (Par w₀ (bl β w₀)) (chB w₀ (bl β w₀) (χk χ true w₀)))
    {P : Ideal Zb} (hP : P ∈ Y.T) (hov : Ov w₀ P) : PolarisedDeformation.HasParahoricFixedVector (𝒟.π y) P (Y.n P) := by
  have ha : 0 < a := lt_trans zero_lt_one h.hk.one
  have hg := (hG K a (𝒟.π y) w₀ ha).1
  obtain ⟨n, φ, v, -, hv, hs⟩ := S1.par_vec hF ι ((𝒟.π y).loc w₀) hg (𝒢.D.tr w₀ (Ql l) _) (𝒟.V y)
    (loc_tr 𝒢 𝒟 y (h.gdQ hw₀)) (bl β w₀) (χk χ true w₀) (h.isTameChar_choice true w₀) ⟨hfV, hf⟩
  obtain ⟨i0, hi0⟩ : ∃ i, v i ≠ 0 := by
    by_contra hc; push Not at hc
    exact hf0 (by rw [hs]; exact Finset.sum_eq_zero fun i _ => by rw [hc i]; exact map_zero _)
  obtain ⟨hr, hsz, -⟩ := h.blk w₀ P hP hov
  refine ⟨hov.1, β w₀, hr, hsz, ?_⟩
  rw [S1.place_eq_of_over hov hov.1, UnitaryFormTowers.parahoric_blocks_eq]
  refine ⟨v i0, hi0, fun g hg' => ?_⟩
  have := S1.mem_Iso.1 (hv i0) g hg'
  rw [this]
  simp [chB, χk]

end P2
end
end HeckeEigensystems
end TameTaylorWilesSystems
end
section

open scoped Matrix Classical NumberField
open IsDedekindDomain IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing
open AutomorphicRepresentationsGL (Cusp)
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

namespace TameTaylorWilesSystems
namespace HeckeEigensystems
noncomputable section
variable {l a : ℕ} [Fact l.Prime] {K : Fld} [NumberField K]
variable {ι : Ql l ≃+* ℂ} {π' : Cusp K (Fin a)} {R' : Rep a (Ol l)} {D : Set (Ideal Zb)} {Y : PolarisedDeformation.TameTypeData l a}
  {T T₀ : Finset (Ideal Zb)} {Q : Finset (Pl K)} {β : ∀ w : Pl K, SymplecticTransfer.Blocks a}
  {χ : ∀ w : Pl K, Fin a → Fv w → Ql l} {E : Cf l}

namespace P2
variable (h : P2 ι π' R' D Y T T₀ Q β χ)
include h

theorem character_reciprocity_eq_blockIndexCast {P₀ : Ideal Zb} {w₀ : Pl K} (h₀ : P₀ ∈ Y.T) (hov : Ov w₀ P₀) (hr : (β w₀).r = Y.s P₀) (i : Fin a) :
    χ w₀ ⟨bl β w₀ i, bl_lt_rank β w₀ i⟩ (rc w₀ P₀ (Y.τ P₀)) = Y.c P₀ (blockIndexCast (β w₀) hr i) :=
  (h.blk w₀ P₀ h₀ hov).2.2 (blockIndexCast (β w₀) hr i) (bl_lt_rank β w₀ i)

theorem dist {P₀ : Ideal Zb} {w₀ : Pl K} (h₀ : P₀ ∈ Y.T) (hov : Ov w₀ P₀) (i j : Fin a)
    (hne : bl β w₀ i ≠ bl β w₀ j) : ∃ y, Valued.v y = 1 ∧
      χ w₀ ⟨bl β w₀ i, bl_lt_rank β w₀ i⟩ y ≠ χ w₀ ⟨bl β w₀ j, bl_lt_rank β w₀ j⟩ y := by
  have hr := (h.blk w₀ P₀ h₀ hov).1
  refine ⟨rc w₀ P₀ (Y.τ P₀), (TameTaylorWilesSystems.T.rc K w₀ P₀ hov).1 _ (h.ok.gen P₀ h₀).1, fun e => hne ?_⟩
  rw [h.character_reciprocity_eq_blockIndexCast h₀ hov hr, h.character_reciprocity_eq_blockIndexCast h₀ hov hr] at e
  have := h.ok.inj P₀ h₀ e
  show ((β w₀).blk i : ℕ) = ((β w₀).blk j : ℕ)
  rw [← blockIndexCast_val (β w₀) hr i, ← blockIndexCast_val (β w₀) hr j, this]

theorem eig (hAO : TameTaylorWilesSystems.T.AutOf) (hF : TameTaylorWilesSystems.T.FinIdx) (hFm : TameTaylorWilesSystems.T.FormsFiniteFreeBaseChange) (hH1 : TameTaylorWilesSystems.T.H1) (hBlk : ParahoricCharacters.IwahoriBlockCharacter)
    {𝒢 : DefiniteUnitaryGroupDatum l a K T₀} {𝒟 : UnitaryFormsDatum 𝒢 ι 0 π'} (hfE : FiniteDimensional ℚ_[l] E)
    (hρE : ∀ g i j, 𝒢.ρ g i j ∈ OE E) (hidx : a < (Gal (AutomorphyLiftingStatement.cyc l)).relIndex (Gal K))
    (hm : ∀ w ∈ Q, ∀ j y, χ w j y ∈ OE E) {P₀ : Ideal Zb} {w₀ : Pl K} (h₀ : P₀ ∈ Y.T) (hw₀ : w₀ ∈ Q)
    (hov : Ov w₀ P₀) (y : 𝒟.X) {Q' : Finset (Pl K)}
    {b' : Pl K → Fin a → ℕ} {χ' : ∀ w : Pl K, Fin a → Fv w → Ql l} (hB : Adm (PolarisedDeformation.kp K) T Q' b' χ')
    (hy : 𝒟.V y ⊓ 𝒢.D.CharacterIsotypicForms 𝒢.Δ (𝒢.τ 𝒟.ξ) (Q ∪ Q') (S1.CombinedLevel Q (BlockParahoricSubgroup β) b')
      (S1.ec Q (fun w g => (ηk β χ E false w g : Ql l)) b' χ') ≠ ⊥) :
    ∃ (ϖ : (Fv w₀)ˣ) (f : 𝒢.Γ → Fin 𝒢.n × Fin 𝒟.d → Ql l) (u : ℕ → Ql l), Unif ϖ ∧
      f ∈ 𝒟.V y ⊓ Iso (𝒢.D.tr w₀ (Ql l) (Fin 𝒢.n × Fin 𝒟.d)) (IwahoriSubgroup₃ w₀ a)
        (chB w₀ (fun i => i.val) fun i => χ w₀ ⟨bl β w₀ i, bl_lt_rank β w₀ i⟩) ∧ f ≠ 0 ∧
      (∀ j ≤ a, u j ≠ 0 ∧ hkR (𝒢.D.tr w₀ (Ql l) (Fin 𝒢.n × Fin 𝒟.d)) (IwahoriSubgroup₃ w₀ a) (IwahoriSubgroup₃ w₀ a)
          (chB w₀ (fun i => i.val) fun i => χ w₀ ⟨bl β w₀ i, bl_lt_rank β w₀ i⟩) (diagonalPowerOnSet ϖ (firstS a j)) f = u j • f) ∧
      𝒟.V y ⊓ Iso (𝒢.D.tr w₀ (Ql l) (Fin 𝒢.n × Fin 𝒟.d)) (Par w₀ (bl β w₀)) (chB w₀ (bl β w₀) (χ w₀)) ≠ ⊥ := by
  obtain ⟨ϖ, hϖ⟩ := IntegralEigenvalues₂.exists_unif w₀
  obtain ⟨f, hfV, hf0, hfI, u, hu⟩ := h.core hAO hF hFm hH1 hBlk hfE hρE hidx hm h₀ hw₀ hov (h.hq₀ h₀ hov) y hB hy hϖ
  refine ⟨ϖ, f, u, hϖ, ⟨hfV, hfI⟩, hf0, hu, ?_⟩
  obtain ⟨f₀, hf₀, hf₀0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hy
  have := h.mem_parahoric_isotypic_of_mem_forms hF hm false hB (Submodule.mem_inf.1 hf₀).2 hw₀
  exact (Submodule.ne_bot_iff _).2 ⟨f₀, ⟨(Submodule.mem_inf.1 hf₀).1, this⟩, hf₀0⟩

theorem type_false (hAO : TameTaylorWilesSystems.T.AutOf) (hF : TameTaylorWilesSystems.T.FinIdx) (hU : TameTaylorWilesSystems.T.IwahoriUOperatorsCommute) (hJ : TameTaylorWilesSystems.T.Jac) (hPs : TameTaylorWilesSystems.T.Psi)
    (hL : TameTaylorWilesSystems.T.PrincipalSeriesOfTraces) (hGW : TameTaylorWilesSystems.T.GaloisWeilCompatibility) (hLo : PolarisedDeformation.K.Lo) (hG : BaseChangeAndInduction.Glob) (hFm : TameTaylorWilesSystems.T.FormsFiniteFreeBaseChange) (hH1 : TameTaylorWilesSystems.T.H1)
    (hBlk : ParahoricCharacters.IwahoriBlockCharacter) {𝒢 : DefiniteUnitaryGroupDatum l a K T₀} {𝒟 : UnitaryFormsDatum 𝒢 ι 0 π'} (hfE : FiniteDimensional ℚ_[l] E)
    (hρE : ∀ g i j, 𝒢.ρ g i j ∈ OE E) (hidx : a < (Gal (AutomorphyLiftingStatement.cyc l)).relIndex (Gal K))
    (hm : ∀ w ∈ Q, ∀ j y, χ w j y ∈ OE E) {P₀ : Ideal Zb} {w₀ : Pl K} (h₀ : P₀ ∈ Y.T) (hw₀ : w₀ ∈ Q)
    (hov : Ov w₀ P₀) (y : 𝒟.X) {Q' : Finset (Pl K)}
    {b' : Pl K → Fin a → ℕ} {χ' : ∀ w : Pl K, Fin a → Fv w → Ql l} (hB : Adm (PolarisedDeformation.kp K) T Q' b' χ')
    (hy : 𝒟.V y ⊓ 𝒢.D.CharacterIsotypicForms 𝒢.Δ (𝒢.τ 𝒟.ξ) (Q ∪ Q') (S1.CombinedLevel Q (BlockParahoricSubgroup β) b')
      (S1.ec Q (fun w g => (ηk β χ E false w g : Ql l)) b' χ') ≠ ⊥) {R σ : Rep a (Ol l)}
    (hatt : PolarisedDeformation.IsAttachedIntegerExponent (𝒟.π y) ι (PolarisedDeformation.hf a) R) (hss : AutomorphicRepresentationsGL.IsSemisimpleOn₂ (Gal K) (gen R))
    (hi : AutomorphyLiftingStatement.Iso (Gal K) (gen σ) (gen R)) : TameTaylorWilesSystems.JordanTypeEquations (Y.n P₀) (Y.c P₀) (gen σ (Y.τ P₀)).val := by
  have ha : 0 < a := lt_trans zero_lt_one h.hk.one
  obtain ⟨ϖ, f, u, hϖ, hfI, hf0, hu, hpar⟩ := h.eig hAO hF hFm hH1 hBlk hfE hρE hidx hm h₀ hw₀ hov y hB hy
  have hm' := 𝒟.mem y
  have hps := S1.ps_field hF hU hJ hPs hL hGW hG ι K ha (𝒟.π y) (S1.regular_of_hasPrescribedLocalTypes hm' h.hk.odd h.hk.one h.hk.fd) hm'.wt R
    hatt hss w₀ P₀ hov (h.ok.dv.ne P₀ (inU h₀)) (exists_far_supercuspidal_place hLo ha h.hk.fd h.hk.w0.1.1 h.T0 h.far hm' hov.1)
    (𝒢.D.tr w₀ (Ql l) (Fin 𝒢.n × Fin 𝒟.d)) (𝒟.V y) (loc_tr 𝒢 𝒟 y (h.gdQ hw₀)) ϖ (bl β w₀) (bl_lt_rank β w₀) (χ w₀) u hϖ
    (blockIndex_monotone₂ β w₀) (h.tame w₀) (h.dist h₀ hov) hpar f hfI hf0 hu
  obtain ⟨X, hX, -⟩ := hps
  obtain ⟨hr, hsz, -⟩ := h.blk w₀ P₀ h₀ hov
  have hτ := (h.ok.gen P₀ h₀).1
  obtain ⟨Z, hZ⟩ := hi
  have hd := hX _ hτ
  have e : cj X (gen R) (Y.τ P₀) = (X * Z) * gen σ (Y.τ P₀) * (X * Z)⁻¹ := by
    simp only [cj, hZ _ hτ.2]; group
  refine jordanTypeEquations_conj₃ (blockIndexCast (β w₀) hr) (Y.c P₀) (Y.n P₀) (size_eq_card_filter_blockIndexCast (β w₀) hr hsz) _ (X * Z) ?_
  have e2 : ((X * Z : GL (Fin a) (Ql l)) * gen σ (Y.τ P₀) * (X * Z)⁻¹).val = Matrix.diagonal fun i => Y.c P₀ (blockIndexCast (β w₀) hr i) := by
    rw [← e, hd]
    congr 1
    funext i
    exact h.character_reciprocity_eq_blockIndexCast h₀ hov hr i
  exact e2

theorem exists_characters_of_forms_ne_bot (hAO : TameTaylorWilesSystems.T.AutOf) (hF : TameTaylorWilesSystems.T.FinIdx) (hU : TameTaylorWilesSystems.T.IwahoriUOperatorsCommute) (hJ : TameTaylorWilesSystems.T.Jac) (hPs : TameTaylorWilesSystems.T.Psi)
    (hSg : AutomorphicTensorProduct.UnitaryCuspSmallCentres) (hG : BaseChangeAndInduction.Glob) (hFm : TameTaylorWilesSystems.T.FormsFiniteFreeBaseChange) (hH1 : TameTaylorWilesSystems.T.H1)
    (hBlk : ParahoricCharacters.IwahoriBlockCharacter) {𝒢 : DefiniteUnitaryGroupDatum l a K T₀} {𝒟 : UnitaryFormsDatum 𝒢 ι 0 π'} (hfE : FiniteDimensional ℚ_[l] E)
    (hρE : ∀ g i j, 𝒢.ρ g i j ∈ OE E) (hidx : a < (Gal (AutomorphyLiftingStatement.cyc l)).relIndex (Gal K))
    (hm : ∀ w ∈ Q, ∀ j y, χ w j y ∈ OE E) {P₀ : Ideal Zb} {w₀ : Pl K} (h₀ : P₀ ∈ Y.T) (hw₀ : w₀ ∈ Q)
    (hov : Ov w₀ P₀) (y : 𝒟.X) {Q' : Finset (Pl K)}
    {b' : Pl K → Fin a → ℕ} {χ' : ∀ w : Pl K, Fin a → Fv w → Ql l} (hB : Adm (PolarisedDeformation.kp K) T Q' b' χ')
    (hy : 𝒟.V y ⊓ 𝒢.D.CharacterIsotypicForms 𝒢.Δ (𝒢.τ 𝒟.ξ) (Q ∪ Q') (S1.CombinedLevel Q (BlockParahoricSubgroup β) b')
      (S1.ec Q (fun w g => (ηk β χ E false w g : Ql l)) b' χ') ≠ ⊥) :
    ∃ ξ : Fin (Y.s P₀) → G → ℂ, (∀ j, ξ j (Y.τ P₀) = ι (Y.c P₀ j) ∧
      ∀ g ∈ Ine P₀ ⊓ Gal K, ∃ i : ℕ, ξ j g ^ l ^ i = 1) ∧
      PolarisedDeformation.IsUnlinkedPrincipalSeries (𝒟.π y) P₀ (∑ j, Y.n P₀ j • ({ξ j} : Multiset (G → ℂ))) := by
  have ha : 0 < a := lt_trans zero_lt_one h.hk.one
  obtain ⟨ϖ, f, u, hϖ, hfI, hf0, hu, hpar⟩ := h.eig hAO hF hFm hH1 hBlk hfE hρE hidx hm h₀ hw₀ hov y hB hy
  obtain ⟨hr, hsz, hc⟩ := h.blk w₀ P₀ h₀ hov
  let ξ : Fin (Y.s P₀) → G → ℂ := fun j g => ι (χ w₀ ⟨j, blk_lt' (β w₀) hr j⟩ (rc w₀ P₀ g))
  refine ⟨ξ, fun j => ⟨?_, fun g _ => ?_⟩, ?_⟩
  · exact congrArg ι (hc j _)
  · obtain ⟨N, hN⟩ := h.pw w₀ ⟨j, blk_lt' (β w₀) hr j⟩ (rc w₀ P₀ g)
    exact ⟨N, by simp only [ξ]; rw [← map_pow, hN, map_one]⟩
  · exact principalSeries_of_iwahori_eigenvector hF hU hJ hPs hSg hG ι ha (𝒟.π y) (𝒟.mem y).conjSelfDual₂.1 w₀ P₀ hov
      (𝒢.D.tr w₀ (Ql l) (Fin 𝒢.n × Fin 𝒟.d)) (𝒟.V y) (loc_tr 𝒢 𝒟 y (h.gdQ hw₀)) ϖ (bl β w₀) (bl_lt_rank β w₀) (χ w₀) u hϖ
      (blockIndex_monotone₂ β w₀) (h.tame w₀) (h.dist h₀ hov) hpar f hfI hf0 hu (blockIndexCast (β w₀) hr) ξ (fun i g _ => rfl) (Y.n P₀)
      (size_eq_card_filter_blockIndexCast (β w₀) hr hsz)

end P2
end
end HeckeEigensystems
end TameTaylorWilesSystems
end
section

open scoped Matrix Classical NumberField
open IsDedekindDomain IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing
open AutomorphicRepresentationsGL (Cusp)
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

namespace TameTaylorWilesSystems
namespace HeckeEigensystems
noncomputable section
variable {l a : ℕ} [Fact l.Prime] {K : Fld} [NumberField K]
variable {ι : Ql l ≃+* ℂ} {π' : Cusp K (Fin a)} {R' : Rep a (Ol l)} {D : Set (Ideal Zb)} {Y : PolarisedDeformation.TameTypeData l a}
  {T T₀ : Finset (Ideal Zb)} {Q : Finset (Pl K)} {β : ∀ w : Pl K, SymplecticTransfer.Blocks a}
  {χ : ∀ w : Pl K, Fin a → Fv w → Ql l} {E : Cf l}

theorem unram_iso {σ R : Rep a (Ol l)} (hi : AutomorphyLiftingStatement.Iso (Gal K) (gen σ) (gen R)) {P : Ideal Zb} (hR : Unram K P R) :
    Unram K P σ := fun g hg => by
  obtain ⟨Z, hZ⟩ := hi
  have e := hZ g hg.2
  have h1 : gen R g = 1 := by simp [gen, hR g hg]
  rw [h1] at e
  have h2 : gen σ g = 1 := by
    have h3 : gen σ g = Z⁻¹ * (Z * gen σ g * Z⁻¹) * Z := by group
    rw [h3, ← e]; group
  refine Units.ext (Matrix.map_injective (f := algebraMap (Ol l) (Ql l)) Subtype.val_injective ?_)
  have := congrArg Units.val h2
  have h4 : (1 : Matrix (Fin a) (Fin a) (Ol l)).map (algebraMap (Ol l) (Ql l)) = 1 :=
    Matrix.map_one _ (map_zero _) (map_one _)
  simpa [gen, h4] using this

namespace P2
variable (h : P2 ι π' R' D Y T T₀ Q β χ)
include h

theorem not_mem_prime_over_level : ∀ w ∈ Q, ∀ P', Ov w P' → (l : Zb) ∉ P' := fun w hw P' hov => by
  obtain ⟨P₁, hP₁, hov₁⟩ := h.qo w hw
  exact h.ok.dv.ne P' (h.mem_of_over_of_over hP₁ hov₁ hov)

variable {𝒢 : DefiniteUnitaryGroupDatum l a K T₀} {𝒟 : UnitaryFormsDatum 𝒢 ι 0 π'} {D' : Fac (PolarisedDeformation.kp K) K T a 𝒢.Γ (𝒢.D.levelAtPlaces Q (BlockParahoricSubgroup β))}

theorem localProperty_of_occurs (hG4 : ∀ (P : Ideal Zb) (s : ℕ) (b : Fin s → ℕ) (τ : G) (π : Cusp K (Fin a)) (R : Rep a (Ol l)),
      PolarisedDeformation.Rg π → π.Wt 0 → PolarisedDeformation.IsAttachedIntegerExponent π ι (PolarisedDeformation.hf a) R → (∀ P' ∈ D, PolarisedDeformation.IsSupercuspidalAt₂ π P') → Irr (Gal K) (red R) →
      (∀ P' : Ideal Zb, (l : Zb) ∈ P' → P'.IsMaximal → PolarisedDeformation.Sph π P') → P ∉ D → (l : Zb) ∉ P → PolarisedDeformation.Spl K P →
      loc K P ≤ Gal (AutomorphyLiftingStatement.cyc l) → (∀ g ∈ loc K P, red R g = 1) → TameTaylorWilesSystems.GeneratesProLInertia l K P τ → PolarisedDeformation.HasParahoricFixedVector π P b →
      TameTaylorWilesSystems.JordanTypeEquations b (fun _ => 1) (gen R τ).val)
    (hAO : TameTaylorWilesSystems.T.AutOf) (hF : TameTaylorWilesSystems.T.FinIdx) (hU : TameTaylorWilesSystems.T.IwahoriUOperatorsCommute) (hJ : TameTaylorWilesSystems.T.Jac) (hPs : TameTaylorWilesSystems.T.Psi)
    (hL : TameTaylorWilesSystems.T.PrincipalSeriesOfTraces) (hGW : TameTaylorWilesSystems.T.GaloisWeilCompatibility) (hLo : PolarisedDeformation.K.Lo) (hG : BaseChangeAndInduction.Glob) (hFm : TameTaylorWilesSystems.T.FormsFiniteFreeBaseChange) (hH1 : TameTaylorWilesSystems.T.H1)
    (hBlk : ParahoricCharacters.IwahoriBlockCharacter) (hfE : FiniteDimensional ℚ_[l] E)
    (hρE : ∀ g i j, 𝒢.ρ g i j ∈ OE E) (hidx : a < (Gal (AutomorphyLiftingStatement.cyc l)).relIndex (Gal K))
    (hm : ∀ w ∈ Q, ∀ j y, χ w j y ∈ OE E) (hp : D'.p = 𝒢.D.p) (k : Bool)
    (A : AutomorphicSystemOfCharacter 𝒢 𝒟 Q (BlockParahoricSubgroup β) D' (ηk β χ E k)) {x : A.𝒜.X} {Q' : Finset (Pl K)} {b' : Pl K → Fin a → ℕ}
    {χ' : ∀ w : Pl K, Fin a → Fv w → Ql l} (hB : Adm (PolarisedDeformation.kp K) T Q' b' χ') (hx : A.𝒜.OccursAtLevel₂ Q' b' χ' x)
    {σ : Rep a (Ol l)} (hσ : σ ∈ Lifts (Gal K) (red R')) (hi : AutomorphyLiftingStatement.Iso (Gal K) (gen σ) (gen (A.𝒜.r x)))
    {P : Ideal Zb} (hPT : P ∈ T) : Y.S K k P σ := by
  have ha : 0 < a := lt_trans zero_lt_one h.hk.one
  have hmax := h.Trp.1 P hPT
  have hadm := h.admissible_blockParahoricSubgroup hF hm k (Finset.Subset.refl Q)
  have box := fun {P₁ : Ideal Zb} (hP₁ : P₁.IsMaximal) (hl : (l : Zb) ∈ P₁) =>
    spherical_and_box_of_occurs hF hG hLo ha h.hk.fd h.hk.w0.1.1 h.excludedPrimesHypothesis_holds h.T0 h.far hp hadm h.not_mem_prime_over_level A hB hx hP₁ hl
  have hy := (occurs_iff_inf_forms_ne_bot h.excludedPrimesHypothesis_holds hp A hB x).1 hx
  refine ⟨fun hl => ?_, fun hPY => ?_⟩
  · exact PolarisedDeformation.th3.box_iso ⟨inferInstance, hmax, hl⟩ (S1.isRep_mono (A.𝒜.cont x) inf_le_right)
      (S1.isRep_mono hσ.1 inf_le_right) (iso_mono inf_le_right (iso_symm hi)) (box hmax hl).2
  obtain ⟨w₀, hw₀, hov⟩ := h.qm P hPY
  cases k
  · have := h.type_false hAO hF hU hJ hPs hL hGW hLo hG hFm hH1 hBlk hfE hρE hidx hm hPY hw₀ hov (A.e x) hB hy
      (A.hA x) (A.hS x) hi
    simpa using this
  · have hm' := 𝒟.mem (A.e x)
    have hatt : PolarisedDeformation.IsAttachedIntegerExponent (𝒟.π (A.e x)) ι (PolarisedDeformation.hf a) σ := by
      refine PolarisedDeformation.ka.att_of_charpoly_eq₂ (A.hA x) σ hσ.1 (fun g hg => (charpoly_iso hi hg).symm) ?_
      obtain ⟨-, B, hB'⟩ := A.hA x
      exact ⟨B, fun P₁ hP₁ ho => unram_iso hi (hB' P₁ hP₁ ho).2.1⟩
    have hsc : ∀ P' ∈ D, PolarisedDeformation.IsSupercuspidalAt₂ (𝒟.π (A.e x)) P' := fun P' hD => by
      obtain ⟨P'', h1, h2⟩ := h.cv P' hD
      exact S1.supercuspidal_of_unramifiedTwist₂ (hm'.ut P' (h.hk.dv.max P' hD) fun o => o P'' h1 h2) (h.hk.sc P' hD)
    have hIrr : Irr (Gal K) (red σ) := fun V hV => (h.hk.irr.mono inf_le_left) V fun g hg v hv => by
      rw [← hσ.2 g hg]; exact hV g hg v hv
    obtain ⟨f, hf, hf0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hy
    have hpar := h.mem_parahoric_isotypic_of_mem_forms hF hm true hB (Submodule.mem_inf.1 hf).2 hw₀
    have := hG4 P (Y.s P) (Y.n P) (Y.τ P) (𝒟.π (A.e x)) σ (S1.regular_of_hasPrescribedLocalTypes hm' h.hk.odd h.hk.one h.hk.fd) hm'.wt hatt hsc hIrr
      (fun P₁ hl hP₁ => (box hP₁ hl).1) (h.notD hPY) (h.ok.dv.ne P (inU hPY)) (h.ok.dv.spl P (inU hPY)) (h.ok.q P hPY)
      (fun g hg => by rw [hσ.2 g hg.2]; exact h.ok.triv P hPY g hg) (h.ok.gen P hPY)
      (h.parahoricFixed_of_isotypic₂ hF hG (A.e x) (Submodule.mem_inf.1 hf).1 hf0 hw₀ hpar hPY hov)
    simpa using this

theorem lev (hAO : TameTaylorWilesSystems.T.AutOf) (hF : TameTaylorWilesSystems.T.FinIdx) (hU : TameTaylorWilesSystems.T.IwahoriUOperatorsCommute) (hJ : TameTaylorWilesSystems.T.Jac) (hPs : TameTaylorWilesSystems.T.Psi)
    (hSg : AutomorphicTensorProduct.UnitaryCuspSmallCentres) (hG : BaseChangeAndInduction.Glob) (hFm : TameTaylorWilesSystems.T.FormsFiniteFreeBaseChange) (hH1 : TameTaylorWilesSystems.T.H1)
    (hBlk : ParahoricCharacters.IwahoriBlockCharacter) (hfE : FiniteDimensional ℚ_[l] E)
    (hρE : ∀ g i j, 𝒢.ρ g i j ∈ OE E) (hidx : a < (Gal (AutomorphyLiftingStatement.cyc l)).relIndex (Gal K))
    (hm : ∀ w ∈ Q, ∀ j y, χ w j y ∈ OE E) (hp : D'.p = 𝒢.D.p) (k : Bool)
    (A : AutomorphicSystemOfCharacter 𝒢 𝒟 Q (BlockParahoricSubgroup β) D' (ηk β χ E k)) {x : A.𝒜.X} (hx : A.𝒜.OccursAtLevel₂ ∅ 0 1 x) :
    Y.Lev ι k (𝒟.π (A.e x)) := by
  intro P hPY
  have hy := (occurs_iff_inf_forms_ne_bot h.excludedPrimesHypothesis_holds hp A adm_nil x).1 hx
  obtain ⟨w₀, hw₀, hov⟩ := h.qm P hPY
  cases k
  · simpa using h.exists_characters_of_forms_ne_bot hAO hF hU hJ hPs hSg hG hFm hH1 hBlk hfE hρE hidx hm hPY hw₀ hov (A.e x) adm_nil hy
  · obtain ⟨f, hf, hf0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hy
    have hpar := h.mem_parahoric_isotypic_of_mem_forms hF hm true adm_nil (Submodule.mem_inf.1 hf).2 hw₀
    simpa using h.parahoricFixed_of_isotypic₂ hF hG (A.e x) (Submodule.mem_inf.1 hf).1 hf0 hw₀ hpar hPY hov

end P2
end
end HeckeEigensystems
end TameTaylorWilesSystems
end
section

open scoped Matrix Classical NumberField
open IsDedekindDomain IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing
open AutomorphicRepresentationsGL (Cusp)
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

namespace TameTaylorWilesSystems
namespace HeckeEigensystems
noncomputable section

theorem ηk_true {l a : ℕ} [Fact l.Prime] {K : Fld} [NumberField K] (β : ∀ w : Pl K, SymplecticTransfer.Blocks a)
    (χ : ∀ w : Pl K, Fin a → Fv w → Ql l) (E : Cf l) (w : Pl K) (g : Gv w a) : ηk β χ E true w g = 1 := by
  have : cO E 1 = 1 := Subtype.ext (coe_toIntegers₃ (one_mem _))
  simp [ηk, χk, chB, this]

theorem cong_k {l a : ℕ} [Fact l.Prime] {K : Fld} [NumberField K] {ι : Ql l ≃+* ℂ} {π' : Cusp K (Fin a)}
    {R' : Rep a (Ol l)} {D : Set (Ideal Zb)} {Y : PolarisedDeformation.TameTypeData l a}
    {T T₀ : Finset (Ideal Zb)} {Q : Finset (Pl K)} {β : ∀ w : Pl K, SymplecticTransfer.Blocks a}
    {χ : ∀ w : Pl K, Fin a → Fv w → Ql l} {E : Cf l} (h : P2 ι π' R' D Y T T₀ Q β χ)
    (hm : ∀ w ∈ Q, ∀ j y, χ w j y ∈ OE E) {𝒢 : DefiniteUnitaryGroupDatum l a K T₀} {𝒟 : UnitaryFormsDatum 𝒢 ι 0 π'}
    {D' : Fac (PolarisedDeformation.kp K) K T a 𝒢.Γ (𝒢.D.levelAtPlaces Q (BlockParahoricSubgroup β))} (A : ∀ k, AutomorphicSystemOfCharacter 𝒢 𝒟 Q (BlockParahoricSubgroup β) D' (ηk β χ E k)) (k k' : Bool)
    {u : 𝒢.Γ} (hu : u ∈ 𝒢.D.levelAtPlaces Q (BlockParahoricSubgroup β)) (i j : Fin 𝒢.n × Fin 𝒟.d) :
    (A k).τ u i j - (A k').τ u i j ∈ maximalIdeal (OE E) := by
  let c : Bool → Ql l := fun k => ∏ w ∈ Q, (ηk β χ E k w (𝒢.D.p w u⁻¹) : Ql l)
  have hct : c true = 1 := Finset.prod_eq_one fun w _ => by rw [ηk_true]; rfl
  have hpar : ∀ w ∈ Q, 𝒢.D.p w u⁻¹ ∈ Par w (bl β w) := fun w hw => by
    rw [map_inv]
    exact inv_mem (((UnitaryFormTowers.mem_levelAtPlaces _ _ _ u).1 hu).2 w hw)
  have hcf : ‖c false - 1‖ < 1 := by
    have := (CgF.prod_congr_norm Q (fun w => (ηk β χ E false w (𝒢.D.p w u⁻¹) : Ql l)) (fun _ => 1) fun w hw => by
      rw [ηk_val (hm w hw)]
      exact ⟨(CgF.norm_blockChar_eq_one (h.isTameChar_choice false w) (hpar w hw)).le, by simp,
        ReductionIsomorphism.norm_blockChar_sub_one_lt_one (h.isTameChar_choice false w) (fun j y _ => h.near w j y) (hpar w hw)⟩).2.2
    rw [Finset.prod_const_one] at this
    exact this
  have hτ : ∀ k, ((A k).τ u i j : Ql l) = c k * 𝒢.τ 𝒟.ξ u i j := fun k => (A k).hτ u i j
  have ht : ‖𝒢.τ 𝒟.ξ u i j‖ ≤ 1 := by
    have h1 := hτ true
    rw [hct, one_mul] at h1
    rw [← h1]
    exact mem_padicClosureIntegers_iff_norm_le_one₂.1 (LocalLiftingRing.mem_coefficientRing_iff.1 ((A true).τ u i j).2).2
  have hd : ‖c k - c k'‖ < 1 := by
    cases k <;> cases k'
    · simp
    · rw [hct]; exact hcf
    · rw [hct, norm_sub_rev]; exact hcf
    · simp
  rw [mem_lam]
  have e : (((A k).τ u i j - (A k').τ u i j : OE E) : Ql l) = (c k - c k') * 𝒢.τ 𝒟.ξ u i j := by
    rw [sub_mul, ← hτ, ← hτ]; rfl
  rw [e, norm_mul]
  exact lt_of_le_of_lt (mul_le_of_le_one_right (norm_nonneg _) ht) hd

theorem iharaAvoidanceSystems_of_iwahoriBlockCharacter (hUD : T.DefiniteUnitaryDatumExists) (hAO : T.AutOf) (hST : T.TaylorWilesSystemsExist) (hF : T.FinIdx) (hU : T.IwahoriUOperatorsCommute) (hJ : T.Jac)
    (hPs : T.Psi) (hL : T.PrincipalSeriesOfTraces) (hGW : T.GaloisWeilCompatibility) (hLo : PolarisedDeformation.K.Lo) (hAt : PolarisedDeformation.K.At) (hG : BaseChangeAndInduction.Glob) (hSg : AutomorphicTensorProduct.UnitaryCuspSmallCentres)
    (hFm : T.FormsFiniteFreeBaseChange) (hH1 : T.H1) (hBlk : ParahoricCharacters.IwahoriBlockCharacter) (hG4 : G4') : PolarisedDeformation.IharaAvoidanceSystems := by
  intro a
  obtain ⟨C₁, hC₁⟩ := hG4 a
  refine ⟨max C₁ (a + 2), ?_⟩
  intro l _ K _ ι π' R' D Y T hk hTwo hLg hOk hYT hCov
  have ha : 0 < a := lt_trans zero_lt_one hk.one
  have hfk : FiniteDimensional ℚ K := inferInstance
  have hu : π'.Unitary := hk.w0.1.1
  have hlt : a + 2 < l := lt_of_le_of_lt (le_max_right _ _) hLg.1
  have hidx : a < (Gal (AutomorphyLiftingStatement.cyc l)).relIndex (Gal K) := by
    have := A2.relIndex_cyc (l := l) (K := K) fun P hP hl => hLg.2 P hP hl
    omega
  obtain ⟨T₀, hreps, hsub, hcov, hfar⟩ := UnitaryFormTowers.reps_D hk.dv hTwo
  have hne : T₀.Nonempty := by obtain ⟨P₁, h, -⟩ := hfar; exact ⟨P₁, h⟩
  let Q : Finset (Pl K) := Y.T.attach.image fun P => (PolarisedDeformation.pt K P.1 (hOk.reps.1 P.1 P.2)).v
  have qm : ∀ P ∈ Y.T, ∃ w ∈ Q, Ov w P := fun P hP =>
    ⟨_, Finset.mem_image_of_mem _ (Finset.mem_attach _ ⟨P, hP⟩), UnitaryFormTowers.liesOver_place₂ _⟩
  have qo : ∀ w ∈ Q, ∃ P ∈ Y.T, Ov w P := fun w hw => by
    obtain ⟨P, -, rfl⟩ := Finset.mem_image.1 hw
    exact ⟨P.1, P.2, UnitaryFormTowers.liesOver_place₂ _⟩
  choose β χ ζ N hζ ht hv hb using fun w : Pl K => loc_data ha hOk w
  obtain ⟨𝒢, h𝒢⟩ := hUD l a K ι T₀ π' hk.odd hk.one hk.fd hreps hne hk.w0.1
    (fun P h => ⟨hk.dv.spl P (hsub P h), hk.dv.ne P (hsub P h), hk.sc P (hsub P h)⟩)
  obtain ⟨𝒟⟩ := h𝒢 0 UnitaryFormTowers.isDominantConjSelfDualWeight_zero (Or.inl rfl)
  obtain ⟨E₁, hE₁, hρ₁⟩ := 𝒢.int
  obtain ⟨E₀, hE₁₀, hE₀, hζE, hE₀'⟩ := exists_field K hfk hk.att.1 E₁ hE₁ (Q.image ζ) (2 ^ a)
  refine ⟨E₀, hE₀, fun E hE hRes => ?_⟩
  have hfE := hRes.fd
  have hρE : ∀ g i j, 𝒢.ρ g i j ∈ OE E := fun g i j => by
    have := LocalLiftingRing.mem_coefficientRing_iff.1 (hρ₁ g i j)
    exact LocalLiftingRing.mem_coefficientRing_iff.2 ⟨hE (hE₁₀ this.1), this.2⟩
  have hpw : ∀ w j y, (χ w j y) ^ l ^ N w = 1 := fun w j y => by
    obtain ⟨n, e⟩ := hv w j y
    rw [e, ← pow_mul, mul_comm, pow_mul, hζ, one_pow]
  have h : P2 ι π' R' D Y T T₀ Q β χ := ⟨hk, hOk, hYT, hCov, hTwo, hreps, hsub, hcov, hfar, qm, qo, ht,
    fun w j y => RootOfUnityCharacter₂.close_one (hpw w j y), fun w j y => ⟨_, hpw w j y⟩, hb, hRes.reps⟩
  have hm : ∀ w ∈ Q, ∀ j y, χ w j y ∈ OE E := fun w hw j y => by
    obtain ⟨n, e⟩ := hv w j y
    refine LocalLiftingRing.mem_coefficientRing_iff.2 ⟨?_, (RootOfUnityCharacter₂.norm_root (pow_ne_zero _ (Fact.out : l.Prime).ne_zero) (hpw w j y)).le⟩
    rw [e]
    exact pow_mem (hE (hζE _ (Finset.mem_image_of_mem _ hw))) n
  have hsm := small_par 𝒢 E Q (fun w hw => h.gdQ hw) (BlockParahoricSubgroup β) (fun w _ => h.principalCongruence_le_blockParahoricSubgroup hF w) hidx
  obtain ⟨D', -, hDp, hη⟩ := hAO l a K ι T₀ T π' 𝒢 𝒟 Q (BlockParahoricSubgroup β) E hk.odd hk.one hk.fd hu h.T0 hfar h.excludedPrimesHypothesis_holds
    hRes.reps.1 hfE hρE hsm fun w hw => h.gdQ hw
  have hAd : ∀ k, Nonempty (AutomorphicSystemOfCharacter 𝒢 𝒟 Q (BlockParahoricSubgroup β) D' (ηk β χ E k)) := fun k => by
    obtain ⟨τ, 𝒜, e, hτ, hx⟩ := hη (ηk β χ E k) (h.admissible_blockParahoricSubgroup hF hm k (Finset.Subset.refl Q))
    exact ⟨⟨τ, 𝒜, e, hτ, fun x => (hx x).1, fun x => (hx x).2.1, fun x => (hx x).2.2.1, fun x => (hx x).2.2.2⟩⟩
  let A : ∀ k, AutomorphicSystemOfCharacter 𝒢 𝒟 Q (BlockParahoricSubgroup β) D' (ηk β χ E k) := fun k => (hAd k).some
  obtain ⟨y₀, hy₀⟩ := 𝒟.desc π' ⟨hk.w0.1, hk.w0.2, fun P hP hs => hk.sph P hP fun hD => hs (hk.dv.spl P hD),
    fun P hP _ => UnitaryFormTowers.unramifiedTwist_refl π' hP⟩
  have hglob := 𝒟.glob y₀ Q (BlockParahoricSubgroup β) (fun w g => (ηk β χ E true w g : Ql l)) (h.admissible_blockParahoricSubgroup hF hm true (Finset.Subset.refl Q))
    (fun w hw => ?_) (fun w hgd hap => ?_)
  rotate_left
  · rw [hy₀]
    obtain ⟨P, hP, hov⟩ := qo w hw
    obtain ⟨h1, h2⟩ := hk.sph P hov.1 (h.notD hP)
    rw [S1.place_eq_of_over hov h1] at h2
    obtain ⟨v, hv0, hvf⟩ := h2
    refine UnitaryFormTowers.iso_ne_bot hv0 (fun u hu' => hvf u ?_) _ fun g => ?_
    · rw [← UnitaryFormTowers.maximalCompact_eq_integralGL₃]; exact S1.parahoric_le_maximalCompact_of_finiteIndex hF _ hu'
    · rw [ηk_true]; simp
  · rw [hy₀]
    obtain ⟨P, hP⟩ := S1.exists_liesOver₂ w
    have hPD : P ∉ D := fun hD => by
      obtain ⟨P', hP', s'⟩ := hcov P hD
      exact (hgd P hP).1 P' hP' s'
    obtain ⟨h1, h2⟩ := hk.sph P hP.1 hPD
    rwa [S1.place_eq_of_over hP h1] at h2
  set x₀ := (A true).e.symm y₀
  have hex : (A true).e x₀ = y₀ := (A true).e.apply_symm_apply y₀
  have hocc : (A true).𝒜.OccursAtLevel₂ ∅ 0 1 x₀ := (occurs_empty_iff hDp (A true) x₀).2 (by rw [hex]; exact hglob)
  have hIrrK : Irr (Gal K) (red R') := hk.irr.mono inf_le_left
  have hAx : PolarisedDeformation.IsAttachedIntegerExponent π' ι (PolarisedDeformation.hf a) ((A true).𝒜.r x₀) := by
    have := (A true).hA x₀; rwa [hex, hy₀] at this
  obtain ⟨-, -, hri⟩ := (hAt l a K ι π' (PolarisedDeformation.hf a) R' ha hu hk.att).2.2.2.1 _ hAx
  obtain ⟨X, hX⟩ := hri hIrrK
  have hCg : HasSameResidualTraces K (red R') ((A true).𝒜.r x₀) := cg_conj X hX fun _ _ => rfl
  obtain ⟨hE₀a, hE₀b⟩ := hE₀' E hE hfE
  have hLg' : PolarisedDeformation.Lrg C₁ l K := ⟨lt_of_le_of_lt (le_max_left _ _) hLg.1, hLg.2⟩
  obtain ⟨d, M₀, hSys, hM⟩ := hST l a E (PolarisedDeformation.kp K) K T (red R') 𝒢.Γ (𝒢.D.levelAtPlaces Q (BlockParahoricSubgroup β)) 𝒢.Δ D' _ Bool
    (fun k => (A k).τ) (fun k => (A k).𝒜) (Y.S K) hRes hE₀a hE₀b
    (fun k k' u hu' i j => cong_k h hm A k k' hu' i j)
    (fun k x Q' b' χ' hB hocc' σ hσ hi P hPT =>
      h.localProperty_of_occurs (fun P s b τ π R r1 r2 r3 r4 r5 r6 r7 r8 r9 r10 r11 r12 r13 =>
          hC₁ l K ι π R D P s b τ r1 r2 r3 hLg' hk.dv hTwo r4 r5 r6 r7 r8 r9 r10 r11 r12 r13)
        hAO hF hU hJ hPs hL hGW hLo hG hFm hH1 hBlk hfE hρE hidx hm hDp k (A k) hB hocc' hσ hi hPT)
    ⟨true, x₀, hocc, hCg⟩
  refine ⟨d, M₀, hSys, fun b z => ?_⟩
  obtain ⟨x, hxo, hxi⟩ := (hM b).1 z
  have hbs := hSys.base b z
  refine ⟨𝒟.π ((A b).e x), out_mk hF hG ha h.excludedPrimesHypothesis_holds hDp (h.admissible_blockParahoricSubgroup hF hm b (Finset.Subset.refl Q)) (A b) hxo hbs.lift.1
    (unr_of hRes.reps.1 hbs.unr) hxi (fun P hP h1 h2 => ⟨fun P' hP' s => h1 (UnitaryFormTowers.mem_D_of_same hk.dv (hsub P' hP') s),
      fun w hw P' hov s => h2 fun o => ?_⟩) (fun P h1 _ => ?_) hk.dv.max,
    h.lev hAO hF hU hJ hPs hSg hG hFm hH1 hBlk hfE hρE hidx hm hDp b (A b) hxo⟩
  · obtain ⟨P₁, hP₁, hov₁⟩ := qo w hw
    exact h.mem_of_over_of_over hP₁ hov₁ hov (S1.out_same o s)
  · obtain ⟨P', hP', s'⟩ := hcov P h1
    exact fun o => o P' hP' s'

end
end HeckeEigensystems

theorem sys1 (hUD : T.DefiniteUnitaryDatumExists) (hAO : T.AutOf) (hST : T.TaylorWilesSystemsExist) (hF : T.FinIdx) (hAt : PolarisedDeformation.K.At) (hLo : PolarisedDeformation.K.Lo)
    (hG : BaseChangeAndInduction.Glob) : PolarisedDeformation.MinimalTaylorWilesSystem := HeckeEigensystems.sys1 hUD hAO hST hF hAt hLo hG
theorem iharaAvoidanceSystems_of_heckeEigensystems (hUD : T.DefiniteUnitaryDatumExists) (hAO : T.AutOf) (hST : T.TaylorWilesSystemsExist) (hF : T.FinIdx) (hU : T.IwahoriUOperatorsCommute) (hJ : T.Jac)
    (hPs : T.Psi) (hL : T.PrincipalSeriesOfTraces) (hGW : T.GaloisWeilCompatibility) (hLo : PolarisedDeformation.K.Lo) (hAt : PolarisedDeformation.K.At) (hG : BaseChangeAndInduction.Glob) (hSg : AutomorphicTensorProduct.UnitaryCuspSmallCentres)
    (hFm : T.FormsFiniteFreeBaseChange) (hH1 : T.H1) (hBlk : ParahoricCharacters.IwahoriBlockCharacter) (hG4 : HeckeEigensystems.G4') : PolarisedDeformation.IharaAvoidanceSystems :=
  HeckeEigensystems.iharaAvoidanceSystems_of_iwahoriBlockCharacter hUD hAO hST hF hU hJ hPs hL hGW hLo hAt hG hSg hFm hH1 hBlk hG4
end TameTaylorWilesSystems
end
