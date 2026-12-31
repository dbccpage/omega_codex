import Gln.ArtinConjecture.SolubleLayers.LinearMethod.GaloisRepresentations.Points.BoundaryRing
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.GaloisRepresentations.Nonvanishing.GeneralPrimes
noncomputable section
namespace ArtinSoluble.L.Rep
open R hiding Setting
open IsLocalRing Iwasawa
variable {p : ℕ} [Fact p.Prime] {D : Setting p} {X : Slice D.toR} [X.Principal]

open Moduli R.Setting in
theorem KatzDeterminantNonvanishing.not_nilpotent {D : R.Setting p} {E : ImagQuad p} {S} (hE : D.K ≤ E.E) (hS : D.IsGoodModulus S) (h : ∀ k : Fin 2, Nonzero D E k S) (k) :
    ¬ IsNilpotent ((D.VbarUniversalTwist (ZMod p) S k).SelmerDeterminant (Moduli.ClassGroupIwasawaAlgebra D S) E S) := primitive_iff.1 <| by
  have := zpFinite_proPClassGroup₂ hS.toIsPrimeSet
  have : CA.IsCNL (Moduli.ClassGroupIwasawaAlgebra D S) := {}
  have hb := IsBalanced.xi hE hS.toIsLevel
  have hV := isRep_vbarUniversalTwist D hS.pPlaces_subset k
  have h1 := Selmer.selIdeal_prod D.p_ne_two hb hV (fun i : ZMod p => isRep_tw D (S := S) (k + i.val)) fun g =>
    (D.charpoly_smul_permutationModuleBar (Moduli.tw D S k g : Moduli.ClassGroupIwasawaAlgebra D S) g).trans (Finset.prod_congr rfl fun i _ => by
      rw [Matrix.charpoly, Matrix.det_unique, Matrix.charmatrix_apply_eq, MatRep.ofChar_apply, coe_tw, coe_tw, coe_ωK,
        pow_add, mul_assoc])
  simp only [← hV.span_selDet hb, ← (isRep_tw D _).span_selDet hb, Ideal.prod_span_singleton] at h1
  refine primitive_of_dvd (Ideal.span_singleton_le_span_singleton.1 h1.ge) (primitive_prod fun i => ?_)
  rw [tw_mod]
  exact h ⟨_, Nat.mod_lt _ two_pos⟩

theorem exists_general {w : Place p} (hw : w ∉ D.R) (hg : D.Good w) (hd : w.IsDeep D.K) {φ : D.GK} (hφ : w.IsFrob D.K φ) :
    ∃ S, D.IsLarge S ∧ D.CStable S ∧ w ∉ S ∧ (∀ v ∈ S \ pPlaces p, General D v) ∧
      IsFreeFamily p ![toCl _ S φ, toCl _ S (D.cK φ)] ∧
      ∀ k, (D.VbarUniversalTwist (ZMod p) S k).SelmerDeterminant (Iwasawa (ZMod p) (Cl D.K.toSubgroup S)) D.E S ∉
        (Ideal.span {of (ZMod p) (toCl _ S φ) - 1}).radical := by
  obtain ⟨_, -, α, α1, ne⟩ := KatzDeterminantNonvanishing.exists_at_p φ D.E.v_mem
  obtain ⟨z, zε, gz⟩ := KatzDeterminantNonvanishing.exists_gen ne
  obtain ⟨Q, ps, ok, ev⟩ := (KatzDeterminantNonvanishing.eventually_L1₂ zε gz w).and ((KatzDeterminantNonvanishing.eventuallyInModuli_exists_notMem_pPlaces zε gz w).and (KatzDeterminantNonvanishing.eventuallyInModuli_isFreeFamily_frobenius zε gz hg hφ))
  obtain ⟨l1, ⟨v, hv, t⟩, -⟩ := ev _ (KatzDeterminantNonvanishing.good ps ok) Set.subset_union_right
  have hE : ∀ b, D.K ≤ (cond b D.E D.E.star).E := Bool.rec D.K_le_E D.K_le_E
  choose T lev le new nz using fun i : Bool × Fin 2 => KatzDeterminantNonvanishing.exists_nz zε gz w ((D.good_iff hg.1 hφ).1 hg).2 α1 (KatzDeterminantNonvanishing.good ps ok) l1 hv t (hE i.1) i.2
  let U := {v | KatzDeterminantNonvanishing.IsAdmissiblePrime α w v ∧ v.char ∈ ⋃ i, Place.char '' T i}
  have gd : D.IsGoodModulus (D.pR ∪ U) := KatzDeterminantNonvanishing.good ⟨fun g m v h => ⟨h.1.smul m, by rw [Place.char_smul]; exact h.2⟩,
    (Set.finite_iUnion fun i => (lev i).finite).subset (Set.image_subset_iff.2 fun _ h => h.2)⟩ fun _ h => h.1
  have sub : ∀ i, T i ⊆ D.pR ∪ U := fun i v m => or_iff_not_imp_left.2 fun n =>
    ⟨(em _).elim (ok v) fun k => new i v ⟨m, not_or.2 ⟨n, k⟩⟩, Set.mem_iUnion.2 ⟨i, v, m, rfl⟩⟩
  have QU := Set.subset_union_right.trans ((le default).trans (sub _))
  refine ⟨_, ⟨gd, (ev _ gd QU).2.1, fun S g l => (ev S g (QU.trans l)).1, fun S hS l E e k => ?_⟩,
    fun v => Or.imp (D.conjStable_basePlaces v) fun h => ⟨h.1.conj, by rw [Place.char_smul]; exact h.2⟩,
    (·.elim (·.elim hg.1 hw) fun h => h.1.ne 1 (one_smul ..)), ?_, (ev _ gd QU).2.2, fun k => KatzDeterminantNonvanishing.IsPrimitiveOnQuotient.notMem <| KatzDeterminantNonvanishing.isPrimitiveOnQuotient_universalTwist (k := k) D.K_le_E gd fun k =>
      (nz (true, k)).mono α1 D.K_le_E (lev _) gd (sub _) fun v h => (h.1.resolve_left fun m => h.2 (le _ (.inl m))).1⟩
  · obtain ⟨b, rfl⟩ : ∃ b, E = cond b D.E D.E.star := e.elim (⟨true, ·⟩) (⟨false, ·⟩)
    refine KatzDeterminantNonvanishing.not_nilpotent (hE b) hS (fun k => .mono ?_ (hE b) (lev (b, k)) hS ((sub _).trans l)) k
    exact Moduli.primitive_iff.2 fun ⟨n, e⟩ => KatzDeterminantNonvanishing.IsPrimitiveOnQuotient.notMem (nz (b, k)) ⟨n, e ▸ zero_mem _⟩
  · rintro v ⟨(h | h) | h, t⟩ y f
    · exact (t h).elim
    · exact D.R_ell v h y f
    obtain ⟨x, f', g⟩ := h.1.gen
    exact (g.congr (y := ⟨y, f.1⟩) le_rfl (KatzDeterminantNonvanishing.cl_frob t f' f)).2

end ArtinSoluble.L.Rep
