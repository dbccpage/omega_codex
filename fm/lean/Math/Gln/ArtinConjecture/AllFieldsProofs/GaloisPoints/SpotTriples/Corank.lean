import Gln.ArtinConjecture.AllFieldsProofs.GaloisPoints.SpotTriples.LevelChange
import Gln.ArtinConjecture.AllFields.GaloisPoints.ArrowsWithCharts
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.SelmerDeterminant
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Duality.SelmerAtPoints
import Mathlib.LinearAlgebra.LinearIndependent.BaseChange

set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section

namespace ArtinAllFieldsProofs.TripleLevelChange

open ArtinSoluble ArtinSoluble.CA ArtinSoluble.MatRep ArtinSoluble.Iwasawa IsLocalRing Module ArtinAllFields ArtinAllFields.Gal ArtinAllFields.BaseChange₃ ArtinAllFields.Fld

section Linear

variable {k₁ k₂ : Type} [Field k₁] [Field k₂]

theorem rank_map (f : k₁ →+* k₂) {m n : Type} [Fintype m] [Fintype n] (D : Matrix m n k₁) : (D.map f).rank = D.rank := by
  let := f.toAlgebra
  rw [Matrix.rank_eq_finrank_span_cols, Matrix.rank_eq_finrank_span_cols]
  set W := Submodule.span k₁ (Set.range D.col) with hW
  let F : (m → k₁) →ₗ[k₁] (m → k₂) := LinearMap.compLeft (Algebra.linearMap k₁ k₂) m
  have b := Module.finBasis k₁ W
  have hb : LinearIndependent k₂ fun i => F (b i : m → k₁) :=
    linearIndependent_algebraMap_comp_iff.2 (b.linearIndependent.map' W.subtype W.ker_subtype)
  have e : Submodule.span k₂ (Set.range (D.map f).col) = Submodule.span k₂ (Set.range fun i => F (b i : m → k₁)) := by
    have e1 : Set.range (D.map f).col = F '' Set.range D.col := by rw [← Set.range_comp]; rfl
    have e2 : Set.range (fun i => F (b i : m → k₁)) = F '' Set.range fun i => (b i : m → k₁) := by rw [← Set.range_comp]; rfl
    have e3 : Submodule.span k₁ (Set.range fun i => (b i : m → k₁)) = W := by
      rw [show (fun i => (b i : m → k₁)) = W.subtype ∘ b from rfl, Set.range_comp, Submodule.span_image, b.span_eq, Submodule.map_subtype_top]
    rw [e1, e2, ← Submodule.span_span_of_tower k₁ k₂ (F '' Set.range D.col), ← Submodule.map_span,
      ← Submodule.span_span_of_tower k₁ k₂ (F '' Set.range fun i => (b i : m → k₁)), ← Submodule.map_span, e3]
  rw [e, finrank_span_eq_card hb, Fintype.card_fin]

theorem finrank_ker_map (f : k₁ →+* k₂) {m n : Type} [Fintype m] [Fintype n] [DecidableEq n] (D : Matrix m n k₁) :
    finrank k₂ (LinearMap.ker (D.map f).mulVecLin) = finrank k₁ (LinearMap.ker D.mulVecLin) := by
  have h1 := (D.map f).mulVecLin.finrank_range_add_finrank_ker
  have h2 := D.mulVecLin.finrank_range_add_finrank_ker
  have h3 := rank_map f D
  rw [Module.finrank_fintype_fun_eq_card] at h1 h2
  simp only [Matrix.rank] at h3
  omega

theorem matVecLin_self {m n : Type} [Fintype m] [Fintype n] (D : Matrix m n k₁) :
    LinearMap.ker (matVecLin k₁ D) = LinearMap.ker D.mulVecLin := by
  congr 1

end Linear

variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {n : ℕ} {b : Frame F} {S : F.Lev} {z : Point (Y n b S)}
  {i l : Fin (n + 1)}

theorem zeta_spots [(z.characterRatioPrimes i l).IsPrime] (h0 : I0 n b S ≤ z.ker) (ok : Ok n b S) (h : i < l) (hc : ∀ w ∈ S, ¬ S.Collides (z.characterRatioPrimes i l) w) :
    (S.zeta ∈ z.characterRatioPrimes i l ↔ 0 < z.corank i l) ∧ corank S (z.characterRatioPrimes i l) = z.corank i l := by
  classical
  have : CA.IsCNL ℤ_[p] := {}
  have := System.zpFinite S.isLevel
  set 𝔭 := z.characterRatioPrimes i l with h𝔭
  set ℓ := Y0.chars n b S i / Y0.chars n b S l with hℓ
  set j : S.Λ →+* z.k := (quotientValueHom h0).comp (S.ev ℓ) with hj
  have eker : ∀ x, j x = 0 ↔ x ∈ 𝔭 := fun x => (mem_spots h0).symm
  have h𝔭' : 𝔭 = RingHom.ker j := Ideal.ext fun x => ((RingHom.mem_ker).trans (eker x)).symm
  have hU : ∀ g : F.G, j (of ℤ_[p] (S.toCl g)) = z.pt.ratio i l g := by
    intro g
    show quotientValueHom h0 (S.ev ℓ (of ℤ_[p] (S.toCl g))) = _
    rw [hℓ, ev_of i l g]
    show quotientValueHom h0 (((Y0.chars n b S i g) * (Y0.chars n b S l g)⁻¹ : (Y0 n b S)ˣ) : Y0 n b S) = _
    rw [Units.val_mul, map_mul, ← map_inv]
    exact congrArg₂ (· * ·) (pointCharacter₂_val h0 i g) (pointCharacter₂_val h0 l g⁻¹)
  have hZ : IsBalanced E F.K S.set (S.set \ E.P) := .xi F.le S.isLevel
  have hu := C.isRep_universalChar ℤ_[p] S.isLevel (K := F.K)
  set ρu := MatRep.ofChar (C.universalChar ℤ_[p] F.G S.set) with hρu
  obtain ⟨r, D, u, -, P, -⟩ := hu.exists_square hZ
  let f : 𝔭.ResidueField →+* z.k := Ideal.ResidueField.lift 𝔭 j h𝔭'.le (fun x hx => (isUnit_iff_ne_zero.2 fun e => hx ((eker x).1 e)))
  have hf : ∀ x, f (algebraMap S.Λ 𝔭.ResidueField x) = j x := fun x => Ideal.ResidueField.lift_algebraMap ..
  have hκ : (ρu.base 𝔭.ResidueField).IsRep S.Λ S.set := hu.base 𝔭.ResidueField
  have hloc : ∀ v ∈ S.set \ E.P, localInv (ρu.base 𝔭.ResidueField).lin v = ⊥ := fun v hv => C.localInv_eq_bot (by
    have := hc v hv.1
    simp only [Lev.Collides, not_forall] at this
    obtain ⟨g, hg, ne⟩ := this
    refine ⟨g, hg, fun e => ne ?_⟩
    rw [← Ideal.algebraMap_residueField_eq_zero, map_sub, map_one, sub_eq_zero]
    simpa [ρu, C.universalChar] using e)
  have Pκ := Presents.base_symbol P 𝔭.ResidueField
  have hfd : FiniteDimensional 𝔭.ResidueField ((ρu.base 𝔭.ResidueField).SelmerClasses S.Λ S.set (S.set \ E.P)) := by
    have := Selmer.finite_cocycles (E.complex.mono hZ.le) hZ.level hκ
    exact Module.Finite.map _ _
  obtain ⟨k, v, hv⟩ := hZ.isPrimeSet.exists_reps
  have hne := E.nonempty_Pbar.mono hZ.lower
  have eSel : finrank 𝔭.ResidueField ((ρu.base 𝔭.ResidueField).SelmerClasses S.Λ S.set (S.set \ E.P)) =
      finrank 𝔭.ResidueField (LinearMap.ker (matVecLin 𝔭.ResidueField (D.map (algebraMap S.Λ 𝔭.ResidueField)))) := by
    have := Selmer.finite_cocycles (E.complex.mono hZ.le) hZ.level hκ
    have h1 := Selmer.finrank_classes _ (hκ.range_cobd_le (S.set \ E.P))
    have h2 := Selmer.finrank_H1 hZ.stable hne hκ hv (Pκ.equiv 𝔭.ResidueField).finiteDimensional
    rw [show (ρu.base 𝔭.ResidueField).lin.invariants = ⊥ from eq_bot_iff.2 fun x hx => (hloc _ hne.some_mem).le fun g _ => hx g,
      finrank_bot, finrank_fintype_fun_eq_card] at h1
    rw [Finset.sum_eq_zero fun i _ => by rw [hloc _ (hv.mem i), finrank_bot], ← (Pκ.equiv 𝔭.ResidueField).finrank_eq] at h2
    linarith
  obtain ⟨ρ, hρ, hρ'⟩ := exists_ratioRep h0 i l
  have hd : ∀ w ∈ S.primes, Deep w → z.pt.χ i (frob w) ≠ z.pt.χ l (frob w) := fun w hw dw e => by
    refine hc w.place (S.mem_primes.1 hw) ((collides_spots' h0 i l w.place).2 ?_)
    rw [F.prime_place]
    exact collides_of_frob h0 dw e
  have ec := corank_eq_selmerCorank h0 ok.deep h hd ρ hρ'
  let : Algebra S.Λ z.k := j.toAlgebra
  let : Algebra (Y0 n b S) z.k := (quotientValueHom h0).toAlgebra
  let : Algebra S.Λ (Y0 n b S) := RingHom.toAlgebra (S.ev ℓ)
  have : IsScalarTower S.Λ (Y0 n b S) z.k := .of_algebraMap_eq fun _ => rfl
  have : IsScalarTower (Y n b S) (Y0 n b S) z.k := .of_algebraMap_eq fun _ => rfl
  have : IsLocalHom (algebraMap S.Λ (Y0 n b S)) := by
    let π := (Ideal.Quotient.mk (maximalIdeal (Y0 n b S))).comp (S.ev ℓ)
    have hπ : Function.Surjective π := fun c => by
      obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective c
      obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective c
      obtain ⟨a, ha⟩ := Y.exists_int y
      refine ⟨(a : S.Λ), ?_⟩
      rw [RingHom.comp_apply, map_intCast, Ideal.Quotient.eq, maximalIdeal_quotient_eq_map, ← map_intCast (Ideal.Quotient.mk (I0 n b S)), ← map_sub, ← neg_sub, map_neg]
      exact neg_mem (Ideal.mem_map_of_mem _ ha)
    let := Ideal.Quotient.field (maximalIdeal (Y0 n b S))
    have hm : RingHom.ker π = maximalIdeal S.Λ := eq_maximalIdeal (RingHom.ker_isMaximal_of_surjective π hπ)
    refine ⟨fun a ha => ?_⟩
    by_contra hu
    have : a ∈ RingHom.ker π := hm ▸ hu
    exact (Ideal.Quotient.eq_zero_iff_mem.1 this : _ ∈ maximalIdeal (Y0 n b S)) ha
  have : IsLocalHom (algebraMap (Y n b S) (Y0 n b S)) := by
    refine ⟨fun a ha => ?_⟩
    by_contra hu
    have : algebraMap (Y n b S) (Y0 n b S) a ∈ maximalIdeal (Y0 n b S) := by
      rw [maximalIdeal_quotient_eq_map]; exact Ideal.mem_map_of_mem _ hu
    exact this ha
  have eρ : ρ = ρu.base z.k := by
    ext g; simp [ρu, C.universalChar, hρ', ← hU g]; rfl
  have eH : ρ.H1 (Y n b S) S.set (S.set \ E.P) z.k = (ρu.base z.k).H1 S.Λ S.set (S.set \ E.P) z.k := by
    have hr : (ρu.base z.k).IsRep S.Λ S.set := hu.base z.k
    refine Submodule.ext fun c => ?_
    refine ((hρ.isSymbol_extend (Y0 n b S) S.isLevel.toIsPrimeSet hZ.stable).symm.trans ?_)
    rw [eρ]
    exact hr.isSymbol_extend (Y0 n b S) S.isLevel.toIsPrimeSet hZ.stable
  have ek : selmerCorank (Y n b S) S ρ = corank S 𝔭 := by
    rw [corank, eSel, selmerCorank, eH, ← ((Presents.base_symbol P z.k).equiv z.k).finrank_eq, matVecLin_self, matVecLin_self,
      ← finrank_ker_map f (D.map (algebraMap S.Λ 𝔭.ResidueField)), Matrix.map_map]
    have e : f ∘ algebraMap S.Λ 𝔭.ResidueField = algebraMap S.Λ z.k := funext hf
    rw [e]
  refine ⟨?_, ek.symm.trans ec.symm⟩
  rw [ec, ek, corank, Nat.pos_iff_ne_zero, ← hρu, Ne, Submodule.finrank_eq_zero, ← Selmer.selDet_ne_zero_iff F.odd hZ hκ hloc, not_not]
  have e1 := (C.selIdeal_eq F.le S.isLevel (RingHom.id S.Λ) ⟨fun _ a => a⟩ (ρ := ρu.base 𝔭.ResidueField)
    fun g => by simp [ρu, C.universalChar]).2
  rw [← hκ.span_selDet hZ] at e1
  rw [← Ideal.span_singleton_eq_bot, e1, Ideal.span_singleton_eq_bot, RingHom.id_apply, Ideal.algebraMap_residueField_eq_zero]
  rfl

end ArtinAllFieldsProofs.TripleLevelChange
