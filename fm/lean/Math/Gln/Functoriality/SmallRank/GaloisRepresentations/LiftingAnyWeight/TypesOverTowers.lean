import Gln.Functoriality.SmallRank.GaloisRepresentations.LiftingAnyWeight.InducedWeights
import Gln.Functoriality.SmallRank.GaloisRepresentations.DworkMonodromy.CharacterSums
section

open scoped Matrix Pointwise Classical Kronecker
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp Fixes Hecke)

noncomputable section
namespace AutomorphyLifting.X
open AutomorphyLifting.E
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HarrisFields Fil HasCongruentHeckePolynomials GaloisPatchingTheorem
namespace FillerWeightsOnCMType
open PolarisedDeformation.mh1 PolarisedDeformation.mt1
variable {l : ℕ} [Fact l.Prime]

theorem jordanType_kronecker_one {a s c : ℕ} {n : Fin s → ℕ} {A : Matrix (Fin a) (Fin a) (Ql l)} (h : _root_.TameTaylorWilesSystems.JordanTypeEquations n (fun _ => 1) A)
    (x : _root_.TameTaylorWilesSystems.Exact n A) :
    _root_.TameTaylorWilesSystems.JordanTypeEquations (fun j => c * n j) (fun _ => 1) (rx (A ⊗ₖ (1 : Matrix (Fin c) (Fin c) (Ql l)))) ∧
      _root_.TameTaylorWilesSystems.Exact (fun j => c * n j) (rx (A ⊗ₖ (1 : Matrix (Fin c) (Fin c) (Ql l)))) := by
  obtain ⟨h1, h2⟩ := (jordanTypeEquations_iff _ _).1 h
  have hs := sum_eq h1
  rw [hs] at h1
  have h0 := nil_of_charpoly h1
  have nil : IsNilpotent (rx (A ⊗ₖ (1 : Matrix (Fin c) (Fin c) (Ql l))) - 1) :=
    ⟨a, by rw [rx_sub_one_pow, kron_one_pow, h0]; simp [rx]⟩
  constructor
  · refine (jordanTypeEquations_iff _ _).2 ⟨?_, fun I => ?_⟩
    · rw [← Finset.mul_sum, hs, mul_comm c a]
      exact charpoly_of_nil nil
    · rw [rank_kronecker_one_sub_one_pow, ← Finset.mul_sum, mul_comm a c, ← Nat.mul_sub]
      exact Nat.mul_le_mul_left c (h2 I)
  · intro j hj
    obtain ⟨I, e1, e2⟩ := x j hj
    refine ⟨I, e1, ?_⟩
    rw [rank_kronecker_one_sub_one_pow, ← Finset.mul_sum, ← Nat.mul_add, mul_comm a c]
    exact Nat.mul_le_mul_left c e2

theorem type_tensor_conj_of_trivial {a c s : ℕ} {K : Fld} {r : Rep a (Ol l)} {W : Rep c (Ol l)} {n : Fin s → ℕ} {g τ : G}
    (rr : IsRep (Gal K) r) (hg : g ∈ Gal K) (hτ : τ ∈ Gal K) (w1 : W (g * τ * g⁻¹) = 1)
    (t : _root_.TameTaylorWilesSystems.JordanTypeEquations n (fun _ => 1) (gen r τ).val) (x : _root_.TameTaylorWilesSystems.Exact n (gen r τ).val) :
    _root_.TameTaylorWilesSystems.JordanTypeEquations (fun j => c * n j) (fun _ => 1) (gen (tn r W) (g * τ * g⁻¹)).val ∧
      _root_.TameTaylorWilesSystems.Exact (fun j => c * n j) (gen (tn r W) (g * τ * g⁻¹)).val := by
  have m' : g * τ * g⁻¹ ∈ Gal K := mul_mem (mul_mem hg hτ) (inv_mem hg)
  have e : r (g * τ * g⁻¹) * r g = r g * r τ := by
    rw [← rr.1 _ m' _ hg, ← rr.1 _ hg _ hτ]
    simp
  have e' : gen r (g * τ * g⁻¹) * gen r g = gen r g * gen r τ := by
    have := congrArg (Matrix.GeneralLinearGroup.map (algebraMap (Ol l) (Ql l))) e
    rwa [map_mul, map_mul] at this
  have e2 : (gen r (g * τ * g⁻¹)).val = (gen r g).val * (gen r τ).val * (gen r g)⁻¹.val := by
    rw [← Units.val_mul, ← Units.val_mul, eq_mul_inv_iff_mul_eq.2 e']
  rw [gen_tensor_val_of_eq_one w1, e2]
  exact jordanType_kronecker_one (PolarisedDeformation.th3.jordanTypeEquations_conj _ t) (PolarisedDeformation.th3.exact_conj_matrix _ x)

lemma loc_back {K : Fld} {Q : Ideal Zb} {g h : G} (hg : g ∈ Gal K) (hh : h ∈ loc K (g • Q)) :
    g⁻¹ * h * g ∈ loc K Q := by
  obtain ⟨h1, h2⟩ := Subgroup.mem_inf.1 hh
  refine Subgroup.mem_inf.2 ⟨?_, mul_mem (mul_mem (inv_mem hg) h2) hg⟩
  show (g⁻¹ * h * g) • Q = Q
  have : h • g • Q = g • Q := h1
  rw [mul_smul, mul_smul, this, inv_smul_smul]

lemma loc_cyc {K L : Fld} {Q : Ideal Zb} {g : G} (le : K ≤ L) (hg : g ∈ Gal K) (h : loc K Q ≤ Gal (cyc l)) :
    loc L (g • Q) ≤ Gal (cyc l) := fun x hx => by
  have := hf.normal_cyclotomicField l g _ (h (loc_back hg (hu.loc_anti le _ hx)))
  simpa [mul_assoc] using this

lemma red_triv {a : ℕ} {K L : Fld} {Q : Ideal Zb} {g h : G} {r : Rep a (Ol l)} {ρb : Rep a (kl l)}
    (le : K ≤ L) (rr : IsRep (Gal K) r) (io : Iso (Gal K) (red r) ρb) (hg : g ∈ Gal K)
    (t : ∀ x ∈ loc K Q, ρb x = 1) (hh : h ∈ loc L (g • Q)) : red r h = 1 := by
  have hK : h ∈ loc K (g • Q) := hu.loc_anti le _ hh
  have hb := loc_back hg hK
  obtain ⟨X, hX⟩ := io
  have h1 : red r (g⁻¹ * h * g) = 1 := by
    have := hX _ hb.2
    rw [t _ hb] at this
    have h2 : X⁻¹ * 1 * X = red r (g⁻¹ * h * g) := by rw [this]; group
    rw [← h2]
    group
  have e : r g * r (g⁻¹ * h * g) = r h * r g := by
    rw [← rr.1 _ hg _ hb.2, ← rr.1 _ hK.2 _ hg]
    simp [mul_assoc]
  have e' := congrArg (Matrix.GeneralLinearGroup.map (residue (Ol l))) e
  rw [map_mul, map_mul] at e'
  change red r g * red r (g⁻¹ * h * g) = red r h * red r g at e'
  rw [h1, mul_one] at e'
  exact mul_right_cancel (e'.symm.trans (one_mul _).symm)

lemma inertiaGenerator_conj_of_le {K L : Fld} {Q : Ideal Zb} {τ x : G} (hx : x ∈ Gal K) (h : _root_.TameTaylorWilesSystems.GeneratesProLInertia l K Q τ) (le : K ≤ L)
    (hI : Ine (x • Q) ⊓ Gal K ≤ Gal L) : _root_.TameTaylorWilesSystems.GeneratesProLInertia l L (x • Q) (x * τ * x⁻¹) := by
  have back : ∀ y ∈ Ine Q ⊓ Gal K, x * y * x⁻¹ ∈ Ine (x • Q) ⊓ Gal K := fun y hy =>
    ⟨hf.conj_mem_inertia_smul₁₀ hy.1, (Gal K).mul_mem ((Gal K).mul_mem hx hy.2) ((Gal K).inv_mem hx)⟩
  refine lgen_of_inertia_eq (k := K) (le_antisymm (fun y hy => ⟨hy.1, hI hy⟩) fun y hy => ⟨hy.1, Gal_anti le hy.2⟩) ?_
  refine ⟨back _ h.1, fun R _ f hf' sf pf g hg => ?_⟩
  obtain ⟨N, fN, sN⟩ := sf
  obtain ⟨N₀, f0, l0, n0, -⟩ := exists_normal' fN
  have hb : x⁻¹ * g * x ∈ Ine Q ⊓ Gal K := ⟨hf.inv_conj_mem_inertia_of_smul hg.1, (Gal K).mul_mem ((Gal K).mul_mem ((Gal K).inv_mem hx) hg.2) hx⟩
  have key := h.2 R (fun y => f (x * y * x⁻¹)) (fun a ha b hb' => by
      rw [← hf' _ (back a ha) _ (back b hb')]
      congr 1
      group)
    ⟨N₀, f0, fun y hy hy0 => sN _ (back y hy) (Gal_anti l0 (n0 x y hy0))⟩
    (fun y hy => pf _ (back y hy)) _ hb
  have e : x * (x⁻¹ * g * x) * x⁻¹ = g := by group
  simpa only [e] using key

lemma under_eq {K : Fld} {Q : Ideal Zb} {g : G} (hg : g ∈ Gal K) [NumberField K] :
    (g • Q).under (𝓞 K) = Q.under (𝓞 K) := by
  ext a
  show algebraMap (𝓞 K) Zb a ∈ g • Q ↔ algebraMap (𝓞 K) Zb a ∈ Q
  rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem, smul_alg (inv_mem hg)]

lemma pow_q {c : Ql l} {q : ℕ} (h : c ^ q = c) (f : ℕ) : c ^ q ^ f = c := by
  induction f with
  | zero => simp
  | succ f ih => rw [pow_succ, pow_mul, ih, h]

lemma root_up {K L : Fld} {Q : Ideal Zb} {g : G} {c : Ql l} (fK : FiniteDimensional ℚ K)
    (fL : FiniteDimensional ℚ L) (le : K ≤ L) (hQ : Q.IsMaximal) (hg : g ∈ Gal K)
    (h : c ^ _root_.TameTaylorWilesSystems.residueFieldCard₃ K Q = c) : c ^ _root_.TameTaylorWilesSystems.residueFieldCard₃ L (g • Q) = c := by
  have : NumberField K := ⟨⟩
  have : (g • Q).IsMaximal := smul_max _ hQ
  obtain ⟨f, -, e⟩ := DworkFamily.G.BaseFieldRootsOfUnity.exists_residueCard_eq_pow₂ le (g • Q)
  have e1 : _root_.TameTaylorWilesSystems.residueFieldCard₃ L (g • Q) = _root_.TameTaylorWilesSystems.residueFieldCard₃ K Q ^ f := by
    have e2 : _root_.TameTaylorWilesSystems.residueFieldCard₃ K (g • Q) = _root_.TameTaylorWilesSystems.residueFieldCard₃ K Q := by
      unfold _root_.TameTaylorWilesSystems.residueFieldCard₃
      rw [under_eq hg]
    rw [← e2]
    exact e
  rw [e1]
  exact pow_q h f

end FillerWeightsOnCMType
end AutomorphyLifting.X
end
end
section

open scoped Matrix Pointwise Classical Kronecker
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp Fixes Hecke)

noncomputable section
namespace AutomorphyLifting.X
open AutomorphyLifting.E
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HarrisFields Fil HasCongruentHeckePolynomials GaloisPatchingTheorem
namespace FillerWeightsOnCMType
open PolarisedDeformation.mh1 PolarisedDeformation.mt1

theorem tyT' (hFl : PolarisedDeformation.K.Fl) : TyT := by
  intro l n c _ K L Y ρb c0 fK tw ok hI
  have fL : Fd L := (PolarisedDeformation.ke.fieldTower_isUnramifiedCMField_and_le tw fK).1
  have le := le_of_fieldTower₃ tw
  have : FiniteDimensional ℚ K := fK.1.fd
  have : FiniteDimensional ℚ L := fL.1.fd
  have dU := ok.dv
  have lK : Gal K ≤ Gal (kp K) := Gal_anti fK.1.le
  have inU : ∀ Q ∈ Y.T, ∀ g ∈ Gal (kp K), g • Q ∈ Y.U K := fun Q h g hg o => o Q h ⟨g, hg, rfl⟩
  obtain ⟨B, hB⟩ := dU.fin
  obtain ⟨T', rT, tT, cT⟩ := reps_of hFl fL.1.tr.1 (S := {P : Ideal Zb | ∃ Q ∈ Y.T, ∃ g ∈ Gal K, P = g • Q}) (B := B)
    fun P h => by
      obtain ⟨Q, hQ, g, hg, rfl⟩ := h
      have := inU Q hQ g (lK hg)
      exact ⟨dU.max _ this, hB _ this⟩
  have pick : ∀ P, ∃ (Q : Ideal Zb) (g : G), P ∈ T' → Q ∈ Y.T ∧ g ∈ Gal K ∧ P = g • Q := fun P => by
    by_cases h : P ∈ T'
    · obtain ⟨Q, hQ, g, hg, e⟩ := tT P h
      exact ⟨Q, g, fun _ => ⟨hQ, hg, e⟩⟩
    · exact ⟨⊥, 1, fun z => (h z).elim⟩
  choose q x hq using pick
  have hPU : ∀ P ∈ T', P ∈ Y.U K := fun P h => by
    obtain ⟨a, b, e⟩ := hq P h
    rw [e]
    exact inU _ a _ (lK b)
  have hU : {P | ¬ GreenbergWilesCohomology.Out (kp L) T' P} = Y.U K := by
    ext P
    constructor
    · intro h
      obtain ⟨Q, hQ, g, hg, rfl⟩ := not_out h
      exact dU.inv Q (hPU Q hQ) g (Gal_anti (hu.totally_real_subfield_mono le) hg)
    · intro h
      obtain ⟨Q, hQ, g, hg, rfl⟩ := not_out h
      by_cases hgK : g ∈ Gal K
      · exact cT _ ⟨Q, hQ, g, hgK, rfl⟩
      · obtain ⟨c', hc⟩ := mh1.exists_conj
        have cL : c' ∈ Gal (kp L) := kb.conj_mem hc
        have cg : c' * g ∈ Gal K := fK.1.two c' (kb.conj_mem hc) g hg (fK.1.cx c' hc) hgK
        obtain ⟨P', h', t, ht, e⟩ := not_out (cT _ ⟨Q, hQ, _, cg, rfl⟩)
        intro o
        refine o P' h' ⟨c'⁻¹ * t, mul_mem (inv_mem cL) ht, ?_⟩
        rw [mul_smul, ← e, ← mul_smul]
        simp
  have dL : IsSplitPlaceSetAwayFromEll l L (Y.U K) := isSplitPlaceSetAwayFromEll_of_le fK fL le dU
  refine ⟨⟨T', fun P => Y.s (q P), fun P j => c * Y.n (q P) j, fun P => x P * Y.τ (q P) * (x P)⁻¹,
    fun P => Y.c (q P)⟩, hU, fun r W rr ir rW hW => ⟨⟨rT, ?_, by simp, fun P hP => ?_, fun P hP g hg => ?_,
      fun P hP => ?_, fun P hP j => Nat.mul_pos c0 (ok.pos _ (hq P hP).1 j), fun P hP => ?_,
      fun P hP => ok.inj _ (hq P hP).1, fun P hP j => ?_⟩, fun ex P hP => ?_⟩,
    fun P hP => ⟨q P, (hq P hP).1, x P, (hq P hP).2.1, (hq P hP).2.2, Equiv.refl _, fun _ => rfl⟩⟩
  · show IsSplitPlaceSetAwayFromEll l L {P | ¬ GreenbergWilesCohomology.Out (kp L) T' P}
    rw [hU]
    exact dL
  · obtain ⟨a, b, e⟩ := hq P hP
    have := loc_cyc (L := L) le b (ok.q _ a)
    rwa [← e] at this
  · obtain ⟨a, b, e⟩ := hq P hP
    refine reduction_tensorRep_eq_one ?_ ((hW P (hPU P hP)).2 g hg)
    rw [e] at hg
    exact red_triv le rr ir b (ok.triv _ a) hg
  · show ∑ j, c * Y.n (q P) j = n * c
    rw [← Finset.mul_sum, ok.sum _ (hq P hP).1, mul_comm]
  · obtain ⟨a, b, e⟩ := hq P hP
    have := inertiaGenerator_conj_of_le b (ok.gen _ a) le (hI _ (by rw [← e]; exact hPU P hP))
    rwa [← e] at this
  · obtain ⟨a, b, e⟩ := hq P hP
    obtain ⟨r1, r2⟩ := ok.root _ a j
    refine ⟨?_, r2⟩
    have mq : (q P).IsMaximal := by simpa using dU.max _ (inU _ a 1 (one_mem _))
    have := root_up (L := L) inferInstance inferInstance le mq b r1
    rwa [← e] at this
  · obtain ⟨a, b, e⟩ := hq P hP
    have hP' := hPU P hP
    have gen' := inertiaGenerator_conj_of_le b (ok.gen _ a) le (hI _ (by rw [← e]; exact hP'))
    have m1 := gen'.1
    rw [← e] at m1
    have w1 := (hW P hP').1 (x P * Y.τ (q P) * (x P)⁻¹) m1
    exact type_tensor_conj_of_trivial rr b (ok.gen _ a).1.2 w1 (ex _ a).1 (ex _ a).2

end FillerWeightsOnCMType
end AutomorphyLifting.X
end
end
