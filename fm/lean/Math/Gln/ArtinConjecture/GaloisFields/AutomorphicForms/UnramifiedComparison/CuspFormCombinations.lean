import Gln.ArtinConjecture.GaloisFields.Statements.LocalConstants.Propositions
import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.SatakeData.WeakTransfers
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.Twists.Main
set_option autoImplicit false
open NumberField IsDedekindDomain Filter
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.UnramifiedTensorGaloisPlaces
open ArtinGalois.Pair
open ArtinGalois.Aut (Sph)

variable {F : Type} [Field F] [NumberField F]

def IsPowerSumDatum (a : Dat F) (n : ℕ) : Prop :=
  ∀ᶠ v in cofinite, ∃ R : Multiset ℂ, R.card = n ∧ (0 : ℂ) ∉ R ∧ ∀ m, 0 < m → a v m = ps R m

theorem ae_symm {a b : Dat F} (h : EqAtAlmostAllPlaces a b) : EqAtAlmostAllPlaces b a := h.mono fun v hv m hm => (hv m hm).symm
theorem ae_trans {a b c : Dat F} (h : EqAtAlmostAllPlaces a b) (h' : EqAtAlmostAllPlaces b c) : EqAtAlmostAllPlaces a c :=
  (h.and h').mono fun v hv m hm => (hv.1 m hm).trans (hv.2 m hm)

theorem rk_unique {a : Dat F} {n k : ℕ} (h : IsPowerSumDatum a n) (h' : IsPowerSumDatum a k) : n = k := by
  have : Infinite (RamanujanSelberg.Pl F) := SymplecticTransfer.infPl
  obtain ⟨v, ⟨R, hR, hR0, e⟩, ⟨R', hR', hR0', e'⟩⟩ := (h.and h').exists
  rw [← hR, ← hR', ArtinGaloisProofs.WeakTransferDataEquality.eq_of_ps hR0 hR0' fun m hm => (e m hm).symm.trans (e' m hm)]

theorem rk_ae {a b : Dat F} {n : ℕ} (h : EqAtAlmostAllPlaces a b) (h' : IsPowerSumDatum a n) : IsPowerSumDatum b n :=
  (h.and h').mono fun v ⟨e, R, hR, h0, e'⟩ => ⟨R, hR, h0, fun m hm => (e m hm).symm.trans (e' m hm)⟩

theorem rk_form (f : RamanujanSelberg.Form F) (hf : Sph f.φ) : IsPowerSumDatum (cuspFormDatum f) f.n :=
  hf.mono fun v ⟨a, ha⟩ => ⟨a, ha.1, ArtinGaloisProofs.WeakTransferDataEquality.sat_zero f.cusp.ne ha, fun m _ => by
    rw [cuspFormDatum, ArtinGaloisProofs.WeakTransferDataEquality.sat_eq f ha]⟩

theorem isPowerSumDatum_isobaricDatum_rank (S : RamanujanSelberg.RealIsobaricSum F) (hS : IsSum S) : IsPowerSumDatum (isobaricSumDatum S) S.rank :=
  (ArtinGaloisProofs.WeakTransferDataEquality.sph_all hS.2).mono fun v h =>
    ⟨ArtinGaloisProofs.WeakTransferDataEquality.tot S v, ArtinGaloisProofs.WeakTransferDataEquality.card_tot h, ArtinGaloisProofs.WeakTransferDataEquality.zero_tot h, fun m _ => ArtinGaloisProofs.WeakTransferDataEquality.sumDatum_eq_powerSum_total hS.1 v m⟩

theorem rk_sum {ι : Type} [Fintype ι] (a : ι → Dat F) (n : ι → ℕ) (h : ∀ i, IsPowerSumDatum (a i) (n i)) :
    IsPowerSumDatum (fun v m => ∑ i, a i v m) (∑ i, n i) :=
  (eventually_all.2 h).mono fun v hv => by
    choose R hR h0 e using hv
    refine ⟨∑ i, R i, by simp [Multiset.card_sum, hR], ArtinGaloisProofs.WeakTransferDataEquality.zero_sum _ _ fun i _ => h0 i, fun m hm => ?_⟩
    rw [ArtinGaloisProofs.WeakTransferDataEquality.ps_sum]
    exact Finset.sum_congr rfl fun i _ => e i m hm

theorem rk_mul {a b : Dat F} {n : ℕ} (ha : IsPowerSumDatum a 1) (hb : IsPowerSumDatum b n) : IsPowerSumDatum (a * b) n :=
  (ha.and hb).mono fun v ⟨⟨Z, hZ, hZ0, eZ⟩, R, hR, hR0, eR⟩ => by
    obtain ⟨z, rfl⟩ := Multiset.card_eq_one.1 hZ
    have hz : z ≠ 0 := fun e => hZ0 (by simp [e])
    refine ⟨R.map (z * ·), by simp [hR], fun h => ?_, fun m hm => ?_⟩
    · obtain ⟨y, hy, e⟩ := Multiset.mem_map.1 h
      exact hR0 (((mul_eq_zero.1 e).resolve_left hz) ▸ hy)
    · rw [Pi.mul_apply, Pi.mul_apply, eZ m hm, eR m hm]
      simp [ps, Multiset.map_map, mul_pow, Multiset.sum_map_mul_left]

theorem isobaricDatum_apply_eq_sum_of_unitary {S : RamanujanSelberg.RealIsobaricSum F} (h : S.Unitary) (v : RamanujanSelberg.Pl F) (m : ℕ) : isobaricSumDatum S v m = ∑ i, cuspFormDatum (S.f i) v m :=
  Finset.sum_congr rfl fun i _ => by simp [h i]

theorem norm_sat {n : ℕ} {φ : RamanujanSelberg.G F n → ℂ} (hφ : RamanujanSelberg.IsCuspForm φ) (hn : n = 1) {v : RamanujanSelberg.Pl F} {a : Multiset ℂ}
    (ha : RamanujanSelberg.Sat v φ a) : ∃ z : ℂ, ‖z‖ = 1 ∧ a = {z} := by
  subst hn
  obtain ⟨z, rfl⟩ := Multiset.card_eq_one.1 ha.1
  refine ⟨z, ?_, rfl⟩
  obtain ⟨ϖ, hϖ⟩ := ArtinGaloisProofs.WeakTransferDataEquality.exists_unif v
  have h := ha.2.2 ϖ hϖ 1 le_rfl 1
  rw [ArtinGaloisProofs.e_tw.hecke_one ha.2.1, one_mul] at h
  have h1 : ArtinGaloisProofs.e_tw.chr hφ (Matrix.GeneralLinearGroup.det (RamanujanSelberg.finitePlaceEmbedding (n := 1) v (RamanujanSelberg.blockScalarDiagonal 1 ϖ))) = z := by
    rw [ArtinGaloisProofs.e_tw.chr_jFin_eq, ArtinGaloisProofs.e_tw.det_diagonal_embedding, h]
    simp [Multiset.esymm, Multiset.powersetCard_one, ArtinGaloisProofs.e_tw.chi_one hφ]
  rw [← h1]
  exact ArtinGaloisProofs.e_tw.chr_norm hφ _

theorem star_mul_self (f : RamanujanSelberg.Form F) (hn : f.n = 1) (hf : Sph f.φ) : EqAtAlmostAllPlaces (star (cuspFormDatum f) * cuspFormDatum f) 1 :=
  hf.mono fun v ⟨a, ha⟩ m _ => by
    obtain ⟨z, hz, rfl⟩ := norm_sat f.cusp hn ha
    have : (starRingEnd ℂ) (z ^ m) * z ^ m = 1 := by
      rw [Complex.conj_mul', norm_pow, hz]; simp
    simpa [cuspFormDatum, ArtinGaloisProofs.WeakTransferDataEquality.sat_eq f ha, ps] using this

theorem weighted_sum_eq_zero_of_ae_zero (hsmo : ArtinGalois.BaseChangeIntermediate.VirtualStrongMultiplicityOne) {ι : Type} [Fintype ι] (f : ι → RamanujanSelberg.Form F) (c G : ι → ℂ)
    (hs : ∀ i, Sph (f i).φ) (h : EqAtAlmostAllPlaces (fun v m => ∑ i, c i * cuspFormDatum (f i) v m) 0)
    (hG : ∀ i j, Near (f i) (f j) → G i = G j) : ∑ i, c i * G i = 0 := by
  let e := (Fintype.equivFin ι).symm
  have hN : ∀ i, ∑ j with Near (f i) (f j), c j = 0 := by
    intro i
    have h' := hsmo F _ (f ∘ e) (c ∘ e) (fun _ => hs _) (h.mono fun v hv m hm => by
      rw [← hv m hm]; exact e.sum_comp fun i => c i * cuspFormDatum (f i) v m) (e.symm i)
    rw [← h', Finset.sum_filter, Finset.sum_filter, ← e.sum_comp]
    simp
  let N : ι → ℕ := fun i => (Finset.univ.filter fun j => Near (f i) (f j)).card
  have hN0 : ∀ i, N i ≠ 0 := fun i =>
    (Finset.card_pos.2 ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, Eventually.of_forall fun _ _ _ => rfl⟩⟩).ne'
  have e1 : ∀ j, ∑ i with Near (f i) (f j), G i / N i = G j := by
    intro j
    have : ∀ i ∈ Finset.univ.filter (fun i => Near (f i) (f j)), G i / (N i : ℂ) = G j / N j := fun i hi => by
      have hij : Near (f i) (f j) := (Finset.mem_filter.1 hi).2
      rw [hG i j hij, show N i = N j from congrArg Finset.card (Finset.filter_congr fun k _ =>
        ⟨fun h => ae_trans (ae_symm hij) h, fun h => ae_trans hij h⟩)]
    rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul]
    rw [show (Finset.univ.filter fun i => Near (f i) (f j)).card = N j from
      congrArg Finset.card (Finset.filter_congr fun k _ => ⟨ae_symm, ae_symm⟩)]
    field_simp [hN0 j]
  calc ∑ i, c i * G i = ∑ j, ∑ i, if Near (f i) (f j) then c j * (G i / N i) else 0 := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← Finset.sum_filter, ← Finset.mul_sum, e1]
    _ = ∑ i, (G i / N i) * ∑ j with Near (f i) (f j), c j := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum, Finset.sum_filter]
        exact Finset.sum_congr rfl fun j _ => by split_ifs <;> ring
    _ = 0 := by simp [hN]

theorem ae_zero_restrict_near_closed (hsmo : ArtinGalois.BaseChangeIntermediate.VirtualStrongMultiplicityOne) {ι : Type} [Fintype ι] (f : ι → RamanujanSelberg.Form F) (c : ι → ℂ)
    (hs : ∀ i, Sph (f i).φ) (h : EqAtAlmostAllPlaces (fun v m => ∑ i, c i * cuspFormDatum (f i) v m) 0) (P : RamanujanSelberg.Form F → Prop)
    (hP : ∀ i j, Near (f i) (f j) → P (f i) → P (f j)) :
    EqAtAlmostAllPlaces (fun v m => ∑ i, (if P (f i) then c i else 0) * cuspFormDatum (f i) v m) 0 := by
  have hev : ∀ᶠ v in cofinite, ∀ i j, Near (f i) (f j) → ∀ m, 0 < m → cuspFormDatum (f i) v m = cuspFormDatum (f j) v m :=
    eventually_all.2 fun i => eventually_all.2 fun j => by
      by_cases hij : Near (f i) (f j)
      · exact hij.mono fun v hv _ => hv
      · exact Eventually.of_forall fun _ h => absurd h hij
  refine hev.mono fun v hv m hm => ?_
  refine Eq.trans ?_ (weighted_sum_eq_zero_of_ae_zero hsmo f c (fun i => if P (f i) then cuspFormDatum (f i) v m else 0) hs h fun i j hij => ?_)
  · exact Finset.sum_congr rfl fun i _ => by split_ifs <;> simp
  · simp only [hv i j hij m hm, show P (f i) ↔ P (f j) from ⟨hP i j hij, hP j i (ae_symm hij)⟩]

theorem sum_eq_of_ae_eq_of_near_invariant (hsmo : ArtinGalois.BaseChangeIntermediate.VirtualStrongMultiplicityOne) {ι κ : Type} [Fintype ι] [Fintype κ] (f : ι → RamanujanSelberg.Form F) (g : κ → RamanujanSelberg.Form F)
    (hf : ∀ i, Sph (f i).φ) (hg : ∀ i, Sph (g i).φ)
    (h : EqAtAlmostAllPlaces (fun v m => ∑ i, cuspFormDatum (f i) v m) (fun v m => ∑ i, cuspFormDatum (g i) v m))
    (G : RamanujanSelberg.Form F → ℂ) (hG : ∀ a b, Sph a.φ → Sph b.φ → Near a b → G a = G b) : ∑ i, G (f i) = ∑ i, G (g i) := by
  have hs : ∀ i, Sph (Sum.elim f g i).φ := fun i => by cases i <;> simp [hf, hg]
  have := weighted_sum_eq_zero_of_ae_zero hsmo (Sum.elim f g) (Sum.elim (fun _ => 1) fun _ => -1) (fun i => G (Sum.elim f g i)) hs
    (h.mono fun v hv m hm => by simp [Fintype.sum_sum_type, hv m hm]) fun i j hij => hG _ _ (hs i) (hs j) hij
  simpa [Fintype.sum_sum_type, add_neg_eq_zero] using this

theorem virtual_of_ae_eq_int_combination {ι : Type} [Fintype ι] (f : ι → RamanujanSelberg.Form F) (n : ι → ℤ) (hs : ∀ i, Sph (f i).φ) {a : Dat F}
    (h : EqAtAlmostAllPlaces a fun v m => ∑ i, (n i : ℂ) * cuspFormDatum (f i) v m) : IsVirtualSum a := by
  let e := (Fintype.equivFin ι).symm
  refine ⟨_, f ∘ e, n ∘ e, fun _ => hs _, h.mono fun v hv m hm => (hv m hm).trans ?_⟩
  exact (e.sum_comp fun i => (n i : ℂ) * cuspFormDatum (f i) v m).symm

theorem virtual_sub {a b : Dat F} (ha : IsVirtualSum a) (hb : IsVirtualSum b) : IsVirtualSum (a - b) := by
  obtain ⟨r, f, n, hf, e⟩ := ha
  obtain ⟨s, g, k, hg, e'⟩ := hb
  refine virtual_of_ae_eq_int_combination (Sum.elim f g) (Sum.elim n fun i => -k i) (fun i => by cases i <;> simp [hf, hg])
    ((e.and e').mono fun v hv m hm => ?_)
  simp [Fintype.sum_sum_type, hv.1 m hm, hv.2 m hm, sub_eq_add_neg]

theorem virtual_datS_of_isSum {S : RamanujanSelberg.RealIsobaricSum F} (h : IsSum S) : IsVirtualSum (isobaricSumDatum S) :=
  virtual_of_ae_eq_int_combination S.f (fun _ => 1) h.2 (Eventually.of_forall fun v m _ => by simp [isobaricDatum_apply_eq_sum_of_unitary h.1])

end ArtinGaloisProofs.UnramifiedTensorGaloisPlaces
