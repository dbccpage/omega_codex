import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.AutomorphicFamilies.LargeSieve.Defs
import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.AutomorphicFamilies.LargeSieve.ShintaniLocal
import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.RankinSelberg.SpectralTheory.ApproximateIdentities
noncomputable section
open NumberField Filter Topology MeasureTheory ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par ArtinGalois.AutomorphicAnalyticInputs
open scoped ArtinSoluble.X.A12.P3.SmoothApproximation.PoincareLemmaSymmetricSpace
namespace ArtinSoluble.X.Fr.LargeSieve₂
variable {k : Type} [Field k] [NumberField k] {r : ℕ}

namespace ShintaniFormula₃
open ArtinSoluble.X.A12.P3.SmoothApproximation PoincareLemmaSymmetricSpace Bump
open scoped Classical
variable (Z : Fix k r) {v : RamanujanSelberg.Pl k} {f : RamanujanSelberg.G k r → ℂ}

lemma mem_adelicUnipotent_iff₂ {u : RamanujanSelberg.G k r} : u ∈ AdelicUpperUnipotent k r ↔ SymplecticTransfer.UniT u := by
  rw [ArtinGaloisProofs.a12_unimod.adelicUnitriangular_eq]
  refine ⟨fun h i j le => ?_, fun h => ⟨fun i j l => (h i j l.le).trans (Matrix.one_apply_ne l.ne'), fun i => by simpa using h i i⟩⟩
  obtain rfl | l := le.eq_or_lt; exacts [by simpa using h.2 j, (h.1 l).trans (Matrix.one_apply_ne l.ne').symm]
lemma χ_eq (u) : Z.χ u = Z.ψ (SymplecticTransfer.supA u.val) := by rw [Fix.χ, SymplecticTransfer.superdiagonalSum_fin]; simp only [eq_comm (a := (_ + 1 : ℕ))]

lemma p_left {n} (hn : n ∈ AdelicUpperUnipotent k r) (f : RamanujanSelberg.G k r → ℂ) (g) : Z.P (fun x => f (n⁻¹ * x)) g * Z.χ n = Z.P f g := by
  have := Z.hU.2; have := ArtinGaloisProofs.a12_unimod.u_right Z; have := ArtinGaloisProofs.a12_unimod.countable_rational_unitriangular (k := k) (r := r)
  have : SMulInvariantMeasure ((RationalGeneralLinear k r).subgroupOf (AdelicUpperUnipotent k r)) (AdelicUpperUnipotent k r) Z.μU := ⟨fun a s _ => measure_preimage_mul Z.μU a.1 s⟩
  have mul (a b : AdelicUpperUnipotent k r) : Z.χ (a * b).1 = Z.χ a * Z.χ b := by
    simp only [χ_eq]; rw [Subgroup.coe_mul, SymplecticTransfer.superdiagonalSum_mul (mem_adelicUnipotent_iff₂.1 a.2) (mem_adelicUnipotent_iff₂.1 b.2), AddChar.map_add_eq_mul]; rfl
  have mp := measurePreserving_mul_right Z.μU ⟨n, hn⟩
  simp only [p_eq]; symm
  rw [← mp.setIntegral_preimage_emb (measurableEmbedding_mulRight _), ← integral_mul_const,
    (Z.fdU.preimage_of_equiv mp.quasiMeasurePreserving Function.bijective_id fun a u => mul_assoc a.1 u _).setIntegral_eq Z.fdU fun a u => ?_]
  · simp only [mul]; simp only [PoincareLemmaSymmetricSpace.ker, Subgroup.coe_mul, mul_inv_rev, mul_assoc]
  have o : Z.χ a.1.1 = 1 := by
    obtain ⟨γ, e : _ = a.1.1⟩ := a.2
    rw [χ_eq, ← e, ← Circle.coe_one, ← Z.triv (SymplecticTransfer.supA γ.val)]; simp only [SymplecticTransfer.supA, map_sum, apply_ite (algebraMap k (RamanujanSelberg.Ad k)), map_zero]; rfl
  rw [show a • u = a.1 * u from rfl, mul_assoc, mul a.1, o, one_mul]; exact congrArg (· * _) (ker_left ⟨a.1.1, a.2⟩ _ _)

lemma exists_ψ {Sg} (unr : Z.Unr Sg) (hv : v ∉ Sg) : ∃ ψ, SymplecticTransfer.Unram v ψ ∧
    ∀ u, SymplecticTransfer.UniT u → ∀ (f : RamanujanSelberg.G k r → ℂ) g, Z.P (fun x => f ((RamanujanSelberg.finitePlaceEmbedding v u)⁻¹ * x)) g = ψ (SymplecticTransfer.supA u.val) * Z.P f g := by
  obtain ⟨ι, e, un⟩ : ∃ ι : v.adicCompletion k →+ RamanujanSelberg.Ad k, (∀ u (i j : Fin r), (RamanujanSelberg.finitePlaceEmbedding v u).val i j = (1 : Matrix _ _ (RamanujanSelberg.Ad k)) i j + ι ((u.val - 1) i j)) ∧
      ∀ m : ℤ, (∀ y, ‖y‖ ≤ RamanujanSelberg.q v ^ m → Z.ψ (ι y) = 1) ↔ m ≤ 0 :=
    ⟨.mk' (fun x => (0, RestrictedProduct.single (fun w : RamanujanSelberg.Pl k => w.adicCompletionIntegers k) v x)) fun _ _ => Prod.ext (add_zero _).symm (RestrictedProduct.single_add ..),
      fun _ _ _ => rfl, unr v hv⟩
  refine ⟨Z.ψ⁻¹.compAddMonoidHom ι, ⟨by simpa [AddChar.map_neg_eq_inv] using un 0, by simpa [AddChar.map_neg_eq_inv, SymplecticTransfer.qv, RamanujanSelberg.q] using un 1⟩, fun u h f g => ?_⟩
  have s : SymplecticTransfer.supA (RamanujanSelberg.finitePlaceEmbedding v u).val = ι (SymplecticTransfer.supA u.val) := by
    simp only [SymplecticTransfer.supA, map_sum]; refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    split_ifs with h; simp [e, h.ne]; simp
  rw [← p_left Z (n := RamanujanSelberg.finitePlaceEmbedding v u) (mem_adelicUnipotent_iff₂.2 fun i j l => by simp [e, h i j l]) f g, χ_eq, s, mul_left_comm]; simp [AddChar.map_neg_eq_inv]

variable (v f) in
def UnitAt : Prop := ∀ x b, cpt v x = 1 → f (x * RamanujanSelberg.finitePlaceEmbedding v b) = if b ∈ RamanujanSelberg.KO v r then f x else 0

lemma UnitAt.eq [IsTotallyComplex k] (u : UnitAt v f) (x) : ∃ a z, ∀ b, f (x * RamanujanSelberg.finitePlaceEmbedding v b) = (if a * b ∈ RamanujanSelberg.KO v r then z else 0) ∧
    f ((RamanujanSelberg.finitePlaceEmbedding v b)⁻¹ * x) = if b⁻¹ * a ∈ RamanujanSelberg.KO v r then z else 0 := by
  obtain ⟨x, a, o, rfl⟩ : ∃ y a, cpt v y = 1 ∧ x = y * RamanujanSelberg.finitePlaceEmbedding v a := ⟨x * (RamanujanSelberg.finitePlaceEmbedding v (cpt v x))⁻¹, cpt v x, by rw [map_mul, map_inv, Bump.cpt_jFin, mul_inv_cancel], by simp⟩
  exact ⟨a, f x, fun b => ⟨by rw [mul_assoc, ← map_mul, u _ _ o], by rw [← map_inv, ← mul_assoc, jFin_mul, o, inv_one, one_mul, mul_one, mul_assoc, ← map_mul, u _ _ o]⟩⟩

lemma sum_reps {H : Type} [Group H] {K : Subgroup H} [DecidablePred (· ∈ K)] {g J J'} (h : DefiniteUnitaryGroup.IsReps K g J) (h' : DefiniteUnitaryGroup.IsReps K g⁻¹ J') (a) (z : ℂ) :
    ∑ j ∈ J, (if a * j ∈ K then z else 0) = ∑ j ∈ J', if j⁻¹ * a ∈ K then z else 0 := by
  have e {g J} (h : DefiniteUnitaryGroup.IsReps K g J) (a) : ∑ j ∈ J, (if j⁻¹ * a ∈ K then z else 0) = if ∃ u ∈ K, ∃ v ∈ K, a = u * g * v then z else 0 := by
    split_ifs with c
    · obtain ⟨u, hu, v, hv, rfl⟩ := c
      obtain ⟨j, m, un⟩ := h.2 u hu v hv
      rw [Finset.sum_eq_single_of_mem j m.1 fun i x n => if_neg fun y => n (un i ⟨x, y⟩), if_pos m.2]
    exact Finset.sum_eq_zero fun j m => if_neg fun x => let ⟨u, hu, v, hv, e⟩ := h.1 j m; c ⟨u, hu, _, mul_mem hv x, by rw [e]; group⟩
  simp only [← K.inv_mem_iff (x := a * _), mul_inv_rev, e h, e h', inv_eq_iff_eq_inv]
  refine if_congr ⟨?_, ?_⟩ rfl rfl <;> rintro ⟨u, x, v, y, rfl⟩ <;> exact ⟨_, inv_mem y, _, inv_mem x, by group⟩

lemma p_sum (c : Continuous f) (s : HasCompactSupport f) {ι : Type} (J : Finset ι) (e : ι → RamanujanSelberg.G k r ≃ₜ RamanujanSelberg.G k r) (g) :
    ∑ j ∈ J, Z.P (f ∘ e j) g = Z.P (fun x => ∑ j ∈ J, f (e j x)) g := by
  simp only [p_eq]; rw [← integral_finset_sum _ fun j _ => PoincareLemmaSymmetricSpace.integrable Z (c.comp (e j).continuous) (s.comp_homeomorph _) g]
  exact congrArg _ (funext fun u => (Finset.sum_mul ..).symm.trans (congrArg (· * _) (Summable.tsum_finsetSum fun j _ => PoincareLemmaSymmetricSpace.summable (s.comp_homeomorph (e j)) u.1 g).symm))

lemma step [IsTotallyComplex k] {Sg} (unr : Z.Unr Sg) (hv : v ∉ Sg) (cf : Continuous f) (sf : HasCompactSupport f) (u : UnitAt v f) {l : Fin r → ℤ} (hl : Antitone l)
    {s : Finset (GL (Fin r) (v.adicCompletion k))} {c : _ → ℂ} (H : ∀ t : Fin r → ℂ, (∀ b, t b ≠ 0) → weylNumeratorGL l t = (∑ g ∈ s, c g * sphericalHeckeEigenvalue₂ v t g⁻¹) * weylNumeratorGL 0 t) (d : ℂ) :
    ∑ g ∈ s, c g • RamanujanSelberg.hecke v g (d • Z.P f) = (dl v (-1 / 2) l * d) • Z.P fun x => f ((RamanujanSelberg.finitePlaceEmbedding v (SymplecticTransfer.tμ r v l))⁻¹ * x) := by
  obtain ⟨ψ, hψ, wh⟩ := exists_ψ Z unr hv
  choose J hJ using ArtinGaloisProofs.a12_satake.ex_reps (n := r) (v := v)
  choose a z R L using u.eq
  funext g
  have e := loc hψ (W := fun y => Z.P (fun x => f ((RamanujanSelberg.finitePlaceEmbedding v y)⁻¹ * x)) g)
    ⟨fun y b m => by simp only [L, mul_inv_rev, mul_assoc, mul_mem_cancel_left (inv_mem (show b ∈ RamanujanSelberg.KO v r by rwa [RamanujanSelberg.HeckeCosetSatake.integralGeneralLinearAt_eq_integralGL]))],
      fun n m y => by simp only [← wh n m, map_mul, mul_inv_rev, mul_assoc]⟩ hl (fun g => hJ g⁻¹) H
  rw [← RamanujanSelberg.HeckeCosetSatake.integralGeneralLinearAt_eq_integralGL] at hJ
  have rt (g y) : Z.P f (g * y) = Z.P (fun x => f (x * y)) g := by simp only [Fix.P, mul_assoc]
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [mul_right_comm, ← e, Finset.sum_mul]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [ArtinGaloisProofs.a12_satake.hecke_J (fun b m g => ?_) (one_mem _) (one_mem _) (by group : y = 1 * y * 1) (hJ y)]; swap
  · refine congrArg (d * ·) ((rt _ _).trans (congrArg (Z.P · g) (funext fun x => ?_)))
    simpa [R, mul_mem_cancel_right m] using (R x 1).symm.trans (congrArg f (by rw [map_one, mul_one] : _ = x))
  simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, rt]; rw [mul_assoc, mul_comm d]
  refine congrArg (fun x => _ * (x * d)) ((p_sum Z cf sf _ (fun j => .mulRight (RamanujanSelberg.finitePlaceEmbedding v j)) g).trans (.trans ?_ (p_sum Z cf sf _ (fun j => .mulLeft (RamanujanSelberg.finitePlaceEmbedding v j)⁻¹) g).symm))
  simp only [Homeomorph.coe_mulRight, Homeomorph.coe_mulLeft, R, L, sum_reps (hJ y) (hJ y⁻¹)]
end ShintaniFormula₃

open ArtinSoluble.X.A12.P3.SmoothApproximation in
theorem shintani (_ : ArtinGalois.BaseChangeLemmaOfInputs.In) (_ : SatakeG) [IsCMField k] (Z : Fix k r) {Sg T : Finset (RamanujanSelberg.Pl k)} (unr : Z.Unr Sg) {h} (hh : IsTest Sg h) (dj : Disjoint T Sg)
    {l : RamanujanSelberg.Pl k → Fin r → ℤ} (off : ∀ v ∉ T, l v = 0) (anti : ∀ v, Antitone (l v))
    (s : ∀ v : RamanujanSelberg.Pl k, Finset (GL (Fin r) (v.adicCompletion k))) (c : ∀ v : RamanujanSelberg.Pl k, GL (Fin r) (v.adicCompletion k) → ℂ)
    (H : ∀ v ∈ T, ∀ t : Fin r → ℂ, (∀ b, t b ≠ 0) → weylNumeratorGL (l v) t = (∑ g ∈ s v, c v g * sphericalHeckeEigenvalue₂ v t g⁻¹) * weylNumeratorGL 0 t) :
    ∃ t, IsTor T l t ∧ (∀ i, (∀ v, l v i = 0) → t.val i i = 1) ∧
      T.toList.foldr (fun v f => ∑ g ∈ s v, c v g • RamanujanSelberg.hecke v g f) (Z.P h) = (∏ v ∈ T, dl v (-1 / 2) (l v)) • Z.P fun x => h (t⁻¹ * x) := by
  classical
  have ind (L : List (RamanujanSelberg.Pl k)) (nd : L.Nodup) (sub : ∀ v ∈ L, v ∈ T) : ∃ t, Bump.inf t = 1 ∧ (∀ v, cpt v t = if v ∈ L then SymplecticTransfer.tμ r v (l v) else 1) ∧
      L.foldr (fun v f => ∑ g ∈ s v, c v g • RamanujanSelberg.hecke v g f) (Z.P h) = (L.map fun v => dl v (-1 / 2) (l v)).prod • Z.P fun x => h (t⁻¹ * x) := by
    induction L with | nil => exact ⟨1, by simp⟩ | cons v L ih => ?_
    rw [List.nodup_cons] at nd; rw [List.forall_mem_cons] at sub
    obtain ⟨t, i, f, e⟩ := ih nd.2 sub.2
    have hv := Finset.disjoint_left.1 dj sub.1
    refine ⟨RamanujanSelberg.finitePlaceEmbedding v (SymplecticTransfer.tμ r v (l v)) * t, by simp [i, Bump.inf_jFin], fun w => ?_, ?_⟩
    · obtain rfl | n := eq_or_ne w v; simp [f, nd, Bump.cpt_jFin]; simp [f, n, Bump.cpt_jFin_ne]
    rw [List.foldr_cons, e, ShintaniFormula₃.step Z (f := fun x => h (t⁻¹ * x)) unr hv (hh.cont.comp (Homeomorph.mulLeft t⁻¹).continuous) (hh.supp.comp_homeomorph (.mulLeft t⁻¹))
      (fun x b o => ?_) (anti v) (H v sub.1)]
    · simp only [List.map_cons, List.prod_cons, mul_inv_rev, mul_assoc]
    simp only [← mul_assoc]; split_ifs with m
    exacts [((hh.unit v hv).1 b m _).1, by_contra fun n => m (by simpa [f, nd, o, Bump.cpt_jFin] using (hh.unit v hv).2 _ n)]
  obtain ⟨t, i, f, e⟩ := ind _ T.nodup_toList (by simp)
  replace f (v) : (cpt v t).val = Matrix.diagonal fun i => (SymplecticTransfer.unif v ^ l v i).val :=
    congrArg Units.val ((f v).trans (ite_eq_left_iff.2 fun n => by simp [off v (by simpa using n)]))
  replace i := Matrix.ext_iff.2 (congrArg Units.val i)
  have one (a) := (i a a).trans (Matrix.one_apply_eq a)
  refine ⟨t, ⟨off, fun a b n => Prod.ext ((i a b).trans (Matrix.one_apply_ne n)) (Subtype.ext (funext fun v => ?_)), one, fun v a => ?_⟩,
    fun a z => Prod.ext (one a) (Subtype.ext (funext fun v => ?_)), by rwa [Finset.prod_map_toList] at e⟩
  · change (cpt v t).val a b = 0; rw [f, Matrix.diagonal_apply_ne _ n]
  · rw [f, Matrix.diagonal_apply_eq, ArtinGaloisProofs.a12_satake.val_zpow]
  change (cpt v t).val a a = 1; simp [f, z]

end ArtinSoluble.X.Fr.LargeSieve₂
