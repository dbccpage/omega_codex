import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.WeakInduction.BesselInequality
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Topology
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.e_core
open ArtinGalois.Pair ArtinGalois.BaseChangeIntermediate ArtinGalois.InducedConverseTheorem ArtinGaloisProofs.e_adj ArtinGaloisProofs.PointSequence ArtinGalois.Aut

section bdp
variable {F : Type} [Field F] [NumberField F]

def HasExponentBound (a : Dat F) : Prop := ∃ ϑ, 0 < ϑ ∧ ϑ ≤ 1 / 2 ∧ Bd ϑ a

theorem HasExponentBound.add {a b : Dat F} (ha : HasExponentBound a) (hb : HasExponentBound b) : HasExponentBound (a + b) := by
  obtain ⟨t, ht, ht', h⟩ := ha; obtain ⟨s, hs, hs', h'⟩ := hb
  exact ⟨min t s, lt_min ht hs, (min_le_left _ _).trans ht',
    bd_add (bd_mono (min_le_left _ _) h) (bd_mono (min_le_right _ _) h')⟩

theorem HasExponentBound.smul {a : Dat F} (c : ℂ) (ha : HasExponentBound a) : HasExponentBound (c • a) := by
  obtain ⟨t, ht, ht', h⟩ := ha; exact ⟨t, ht, ht', bd_smul c h⟩

theorem HasExponentBound.sub {a b : Dat F} (ha : HasExponentBound a) (hb : HasExponentBound b) : HasExponentBound (a - b) := by
  obtain ⟨t, ht, ht', h⟩ := ha; obtain ⟨s, hs, hs', h'⟩ := hb
  exact ⟨min t s, lt_min ht hs, (min_le_left _ _).trans ht',
    bd_sub (bd_mono (min_le_left _ _) h) (bd_mono (min_le_right _ _) h')⟩

theorem HasExponentBound.zero : HasExponentBound (0 : Dat F) := ⟨1 / 4, by norm_num, by norm_num, bd_zero _⟩

theorem HasExponentBound.mul_bdd {a η : Dat F} {C : ℝ} (hC : 0 ≤ C) (hη : Bdd C η) (ha : HasExponentBound a) : HasExponentBound (η * a) := by
  obtain ⟨t, ht, ht', h⟩ := ha; exact ⟨t, ht, ht', bd_mul_bdd hC hη h⟩

theorem HasExponentBound.of_bdd {a : Dat F} {C : ℝ} (hC : 0 ≤ C) (ha : Bdd C a) : HasExponentBound a :=
  ⟨1 / 4, by norm_num, by norm_num, bd_of_bdd hC (by norm_num) ha⟩

theorem HasExponentBound.of_bd {a : Dat F} {t : ℝ} (ht : 0 < t) (h : Bd t a) : HasExponentBound a :=
  ⟨min t (1 / 4), lt_min ht (by norm_num), (min_le_right _ _).trans (by norm_num), bd_mono (min_le_left _ _) h⟩

theorem HasExponentBound.sum {ι : Type} (s : Finset ι) (a : ι → Dat F) (h : ∀ i ∈ s, HasExponentBound (a i)) : HasExponentBound (∑ i ∈ s, a i) := by
  induction s using Finset.induction_on with
  | empty => simpa using (HasExponentBound.zero (F := F))
  | insert j s hj ih =>
    rw [Finset.sum_insert hj]
    exact (h j (Finset.mem_insert_self _ _)).add (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem ae_ip' {a a' b : Dat F} (ha : HasExponentBound a) (ha' : HasExponentBound a') (hb : HasExponentBound b) (he : EqAtAlmostAllPlaces a a') (hfa : HasFiniteNorm a)
    (hfb : HasFiniteNorm b) : HasFiniteNorm a' ∧ ip a' b = ip a b := by
  obtain ⟨t, ht, _, h⟩ := ha; obtain ⟨s, hs, _, h'⟩ := ha'; obtain ⟨r, hr, _, h''⟩ := hb
  have hm : 0 < min t (min s r) := lt_min ht (lt_min hs hr)
  exact datumInner_congr_ae hm (bd_mono (min_le_left _ _) h) (bd_mono ((min_le_right _ _).trans (min_le_left _ _)) h') he hfa hfb
    (bd_mono ((min_le_right _ _).trans (min_le_right _ _)) h'')

theorem dataInner_eq_of_ae_of_ae {a a' b b' : Dat F} (ha : HasExponentBound a) (ha' : HasExponentBound a') (hb : HasExponentBound b) (hb' : HasExponentBound b') (he : EqAtAlmostAllPlaces a a')
    (he' : EqAtAlmostAllPlaces b b') (hfa : HasFiniteNorm a) (hfb : HasFiniteNorm b) : ip a' b' = ip a b := by
  obtain ⟨hfa', e1⟩ := ae_ip' ha ha' hb he hfa hfb
  obtain ⟨hfb', e2⟩ := ae_ip' hb hb' ha' he' hfb hfa'
  rw [← e1, datumInner_conj_symm hfb' hfa', e2, ← datumInner_conj_symm hfb hfa']

end bdp

section bdp2
variable {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K]
theorem HasExponentBound.ind {b : Dat K} (hb : HasExponentBound b) : HasExponentBound (ind F b) := by
  obtain ⟨t, ht, ht', h⟩ := hb; exact ⟨t, ht, ht', ind_Bd h⟩
theorem HasExponentBound.res {a : Dat F} (ha : HasExponentBound a) : HasExponentBound (res K a) := by
  obtain ⟨t, ht, ht', h⟩ := ha; exact ⟨t, ht, ht', res_Bd h⟩
end bdp2

section lists
variable {F : Type} [Field F] [NumberField F]

theorem finiteNorm_formDatum (hO : Orth) {f : RamanujanSelberg.Form F} (hf : Sph f.φ) : HasFiniteNorm (cuspFormDatum f) := pair_fin (hO F f f hf hf).2

theorem ip_datF_eq_ite_near_of_orth (hO : Orth) {f g : RamanujanSelberg.Form F} (hf : Sph f.φ) (hg : Sph g.φ) :
    ip (cuspFormDatum f) (cuspFormDatum g) = if Near f g then 1 else 0 := datumInner_eq_of_pair (hO F f g hf hg).2

theorem hasExponentBound_formDatum (hL : LuoRudnickSarnakExponentBound) {f : RamanujanSelberg.Form F} (hf : Sph f.φ) : HasExponentBound (cuspFormDatum f) := by
  obtain ⟨t, ht, h⟩ := hL F f hf; exact HasExponentBound.of_bd ht h

def AllSpherical (L : List (RamanujanSelberg.Form F)) : Prop := ∀ f ∈ L, Sph f.φ

theorem finN_dL (hO : Orth) {L : List (RamanujanSelberg.Form F)} (h : AllSpherical L) : HasFiniteNorm (dL L) := by
  induction L with
  | nil => exact fin_zero
  | cons f L ih =>
    rw [listDatum_cons]
    exact fin_add (finiteNorm_formDatum hO (h f (List.mem_cons_self ..))) (ih fun g hg => h g (List.mem_cons_of_mem _ hg))

theorem bdP_dL (hL : LuoRudnickSarnakExponentBound) {L : List (RamanujanSelberg.Form F)} (h : AllSpherical L) : HasExponentBound (dL L) := by
  induction L with
  | nil => exact HasExponentBound.zero
  | cons f L ih =>
    rw [listDatum_cons]
    exact (hasExponentBound_formDatum hL (h f (List.mem_cons_self ..))).add (ih fun g hg => h g (List.mem_cons_of_mem _ hg))

theorem ip_dL_left_eq_sum (hO : Orth) {L : List (RamanujanSelberg.Form F)} (h : AllSpherical L) {b : Dat F} (hb : HasFiniteNorm b) :
    ip (dL L) b = (L.map fun f => ip (cuspFormDatum f) b).sum := by
  induction L with
  | nil => exact dataInner_zero_left hb
  | cons f L ih =>
    have h' : AllSpherical L := fun g hg => h g (List.mem_cons_of_mem _ hg)
    rw [listDatum_cons, datumInner_add_left (finiteNorm_formDatum hO (h f (List.mem_cons_self ..))) (finN_dL hO h') hb, ih h']
    simp

theorem allSpherical_append {L L' : List (RamanujanSelberg.Form F)} (h : AllSpherical L) (h' : AllSpherical L') : AllSpherical (L ++ L') := by
  intro f hf; rcases List.mem_append.1 hf with hf | hf; exacts [h f hf, h' f hf]

def toL (S : RamanujanSelberg.RealIsobaricSum F) : List (RamanujanSelberg.Form F) := List.ofFn S.f

theorem sumDatum_eq_listDatum_toList {S : RamanujanSelberg.RealIsobaricSum F} (hU : S.Unitary) : isobaricSumDatum S = dL (toL S) := by
  funext v m
  rw [listDatum_apply, toL, List.map_ofFn, List.sum_ofFn]
  simp [isobaricSumDatum, hU _]

theorem allSpherical_toList_of_isSum {S : RamanujanSelberg.RealIsobaricSum F} (h : IsSum S) : AllSpherical (toL S) := by
  intro f hf
  obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hf
  exact h.2 i

end lists
end ArtinGaloisProofs.e_core
