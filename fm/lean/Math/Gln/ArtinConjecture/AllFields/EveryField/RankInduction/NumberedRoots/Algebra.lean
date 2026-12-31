import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Complexes.FramePolydisc
import Gln.ArtinConjecture.AllFields.RigidSpaces.Stalk
import Gln.ArtinConjecture.AllFields.RigidSpaces.RegularLocalRings
import Gln.ArtinConjecture.AllFields.CharacterSpaces.InitialPoints
noncomputable section
open scoped Classical
namespace ArtinAllFields.EF.RankInduction₂.NumberedRoots
open ArtinSoluble ArtinSoluble.CA Gal IsLocalRing Function Fr
open Pat (OO ultraLimitHom StageIndex₂)
open Sh (Tame Datum)
variable {p n N : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {S : F.Lev} {W A B σ ι : Type} [CommRing W] [CommRing A] [CommRing B]

section
variable [IsCNL W] [Finite σ]

theorem ps_ex [IsCNL B] (c : W →+* B) [l : IsLocalHom c] (x : σ → B) (h : ∀ k, x k ∈ maximalIdeal B) :
    ∃ f : MvPowerSeries σ W →+* B, IsLocalHom f ∧ (∀ w, f (.C w) = c w) ∧ (∀ k, f (.X k) = x k) ∧
      ∀ g : MvPowerSeries σ W →+* B, (∀ w, g (.C w) = c w) → (∀ k, g (.X k) = x k) → f = g := by
  let _ := c.toAlgebra
  have : IsLocalHom (algebraMap W B) := l
  obtain ⟨e, he⟩ := Ser.exists_equiv (O := W) (σ := σ)
  obtain ⟨f, hf⟩ := AnalyticLocalRing.ex (O := W) x h
  have := (Ser.isLocalHom_iff f).2 fun k => hf k ▸ h k
  refine ⟨(f.comp e.symm.toAlgHom).toRingHom, ⟨fun a u => (this.1 _ u).of_map e.symm a⟩, (f.comp e.symm.toAlgHom).commutes, fun k => by simp [← he, hf], fun g a b => ?_⟩
  rw [Ser.hom_ext f (.comp ⟨g, a⟩ e.toAlgHom) fun k => by rw [hf, ← b, ← he]; rfl]
  exact RingHom.ext fun _ => congrArg g (e.apply_symm_apply _)

instance local_C : IsLocalHom (MvPowerSeries.C : W →+* MvPowerSeries σ W) := ⟨fun _ u => u.map MvPowerSeries.constantCoeff⟩

theorem ps_ext [IsCNL B] (f g : MvPowerSeries σ W →+* B) (_ : IsLocalHom f) (a : ∀ w, g (.C w) = f (.C w)) (b : ∀ k, g (.X k) = f (.X k)) : g = f := by
  obtain ⟨_, -, -, -, h⟩ := ps_ex (f.comp MvPowerSeries.C) _ fun k => map_nonunit f _ (X_mem k)
  exact (h g a b).symm.trans (h f (fun _ => rfl) fun _ => rfl)

theorem ps_dec (f : MvPowerSeries σ W) : ∃ c, ∀ I : Ideal (MvPowerSeries σ W), (∀ k, .X k ∈ I) → f - .C c ∈ I := by
  obtain ⟨e, h⟩ := Ser.exists_equiv (O := W) (σ := σ)
  have := Ideal.mem_map_of_mem e (Ser.sub_const_mem (e.symm f))
  rw [map_sub, e.commutes, e.apply_symm_apply, Ideal.map_span, ← Set.range_comp, comp_def, funext h] at this
  exact ⟨_, fun I k => Ideal.span_le.2 (Set.range_subset_iff.2 k) this⟩

theorem ps_le {I : Ideal (MvPowerSeries σ W)} (a : maximalIdeal W ≤ I.comap MvPowerSeries.C) (b : ∀ k, .X k ∈ I) : maximalIdeal _ ≤ I := fun f m => by
  obtain ⟨c, h⟩ := ps_dec f
  exact (I.sub_mem_iff_left (a fun u => (Submodule.sub_mem_iff_right _ m).1 (h _ X_mem) (u.map _))).1 (h I b)
end

theorem scal_le [IsScal p W] (f : W →+* A) {P : Ideal A} [P.IsPrime] (h : (p : A) ∈ P) : maximalIdeal W ≤ P.comap f :=
  (eq_maximalIdeal ((Ideal.comap_isPrime f P).isMaximal ((Submodule.ne_bot_iff _).2 ⟨(p : W), by simpa, NeZero.ne _⟩))).ge

theorem scal_local [IsScal p W] [IsLocalRing A] (f : W →+* A) (h : (p : A) ∈ maximalIdeal A) : IsLocalHom f := ⟨fun _ u => by_contra fun m => scal_le f h m u⟩

theorem p_of [IsScal p W] [IsLocalRing A] (f : W →+* A) [IsLocalHom f] : (p : A) ∈ maximalIdeal A := map_natCast f p ▸ map_nonunit f _ IsScal.p_mem

theorem dim_le [IsLocalRing A] [IsNoetherianRing A] [Fintype ι] (I : Ideal A) (a : ι → A) (m : ∀ i, a i ∈ maximalIdeal A)
    (h : ∀ P : Ideal A, P.IsPrime → I ≤ P → (∀ i, a i ∈ P) → maximalIdeal A ≤ P) :
    ringKrullDim (A ⧸ I) ≤ Fintype.card ι := by
  refine (ringKrullDim_le_iff_isMaximal_height_le _).2 fun Q hQ => ?_
  have e := eq_maximalIdeal (Ideal.comap_isMaximal_of_surjective _ Ideal.Quotient.mk_surjective (K := Q))
  have sp (P : Ideal (A ⧸ I)) : Ideal.span ↑(Finset.univ.image fun i => Ideal.Quotient.mk I (a i)) ≤ P ↔ ∀ i, a i ∈ P.comap (Ideal.Quotient.mk I) := by
    simp [Ideal.span_le, Set.range_subset_iff]
  have := Ideal.height_le_card_of_mem_minimalPrimes_span_finset (p := Q) ⟨⟨inferInstance, (sp _).2 (e ▸ m)⟩, fun P k _ =>
    (Ideal.comap_le_comap_iff_of_surjective _ Ideal.Quotient.mk_surjective ..).1 (e.le.trans (h _ (k.1.comap _) (Ideal.mk_ker.ge.trans (Ideal.ker_le_comap _)) ((sp _).1 k.2)))⟩
  exact WithBot.coe_le_coe.2 (this.trans (Nat.cast_le.2 Finset.card_image_le))

theorem finite_flat [IsCNL A] [IsRegularLocalRing A] [IsCNL B] (e : A ≃+* B) (f : A →+* B) [l : IsLocalHom f] (res : ∀ b, ∃ a, b - f a ∈ maximalIdeal B)
    (h : ∀ P : Ideal B, P.IsPrime → maximalIdeal A ≤ P.comap f → maximalIdeal B ≤ P) : f.Finite ∧ f.Flat := by
  refine ⟨finite_of_radical (maximalIdeal A) f (le_antisymm ((Ideal.IsPrime.radical_le_iff inferInstance).2 (map_maximalIdeal_le f)) ?_)
    (residue_surjective.forall.2 fun b => (res b).imp fun _ m => (Ideal.Quotient.eq.2 m).symm), ?_⟩
  · rw [Ideal.radical_eq_sInf]; exact le_sInf fun P k => h P k.2 (Ideal.le_comap_of_map_le k.1)
  let _ := f.toAlgebra
  have : IsLocalHom (algebraMap A B) := l
  have := IsRegularLocalRing.of_ringEquiv e
  have := RegularLocalRings.isCohenMacaulay_of_isRegularLocalRing₂ B
  refine RegularLocalRings.flat (A := A) (B := B) ?_
  grw [dim_le ((maximalIdeal A).map (algebraMap A B)) Empty.elim nofun fun P a b _ => h P a (Ideal.le_comap_of_map_le b), ringKrullDim_eq_of_ringEquiv e]; simp

section
variable (k m : ι × Fin N → σ)

def tr (r : σ → A) : σ → A := extend k (fun a => (Matrix.vandermonde fun i => r (m (a.1, i))).mulVec (fun j => r (k (a.1, j))) a.2) r

def Apart (r : σ → A) : Prop := ∀ v i j, i ≠ j → IsUnit (r (m (v, i)) - r (m (v, j)))

theorem map_tr (f : A →+* B) (r : σ → A) (c) : f (tr k m r c) = tr k m (fun c => f (r c)) c := by
  simp [tr, apply_extend f, comp_def, Matrix.mulVec, dotProduct]

variable {k m} (inj : Injective k) (off : ∀ a, ¬ ∃ b, k b = m a)
include inj off

theorem tr_unique {s : σ → A} (h : Apart m s) : ∃! r, tr k m r = s := by
  have bij (v) : Bijective (Matrix.vandermonde fun i => s (m (v, i))).mulVec := by
    have : IsUnit (Matrix.vandermonde fun i => s (m (v, i))) := by
      simp only [Matrix.isUnit_iff_isUnit_det, Matrix.det_vandermonde, IsUnit.prod_iff, Finset.mem_Ioi]
      exact fun _ _ _ l => h _ _ _ l.ne'
    exact ⟨Matrix.mulVec_injective_of_isUnit this, Matrix.mulVec_surjective_iff_isUnit.2 this⟩
  choose x hx using fun v => (bij v).2 fun i => s (k (v, i))
  refine ⟨extend k (fun a => x a.1 a.2) s, funext fun c => ?_, fun r e => funext fun c => ?_⟩ <;> obtain ⟨a, rfl⟩ | no := em (∃ a, k a = c)
  · simp only [tr, inj.extend_apply, extend_apply' _ _ _ (off _), hx]
  · simp only [tr, extend_apply' _ _ _ no]
  · rw [inj.extend_apply, ← (bij a.1).1 (a₁ := fun j => r (k (a.1, j))) (a₂ := x a.1)]
    rw [hx, ← e]; simp only [tr, inj.extend_apply, extend_apply' _ _ _ (off _)]
  · simp only [← e, tr, extend_apply' _ _ _ no]

open MvPolynomial in
theorem etale_tr {f f' : MvPolynomial σ W →+* B} (h : PEtale p f) (c : ∀ w, f' (C w) = f (C w)) (x : ∀ i, f' (X i) = tr k m (fun i => f (X i)) i)
    (ap : Apart m fun i => f (X i)) : PEtale p f' := by
  intro R T _ _ π su nil hp a b e
  replace e (z) : b (f' z) = π (a z) := congr($e z)
  have ap' : Apart m fun i => π (a (X i)) := fun v i j ne => by simpa only [← e, x, tr, extend_apply' _ _ _ (off _), map_sub] using (ap v i j ne).map b
  have up (z) (u : IsUnit (π z)) : IsUnit z := (nil.isUnit_quotient_mk_iff).1 (.of_map (RingHom.quotientKerEquivOfSurjective su) _ u)
  obtain ⟨r, hr, un⟩ := tr_unique inj off (s := fun i => a (X i)) fun v i j ne => up _ (by rw [map_sub]; exact ap' v i j ne)
  have : (fun i => b (f (X i))) = fun i => π (r i) := (tr_unique inj off ap').unique (funext fun i => by rw [← map_tr, ← x, e]) (funext fun i => by rw [← map_tr, hr])
  refine (existsUnique_congr fun g => and_congr_left' ⟨fun q => ?_, fun q => ?_⟩).1
    (h R T π su nil hp (eval₂Hom (a.comp C) r) b (ringHom_ext (by simp [← c, e]) fun i => by simpa using congrFun this i))
  · replace q (z) : g (f z) = _ := congr($q z)
    exact ringHom_ext (by simp [c, q]) (by simp [x, map_tr, q, hr])
  · subst q
    rw [← un (fun i => g (f (X i))) (by simp [x, map_tr])]
    exact ringHom_ext (by simp [c]) (by simp)
end

end ArtinAllFields.EF.RankInduction₂.NumberedRoots
