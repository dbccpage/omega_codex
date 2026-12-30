import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.ParallelLoci.Local
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.FlaggedLoci.GenericComponentSpan
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.FlaggedLoci.CoreRegularity
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Annihilation.PowerSeriesValues
noncomputable section
namespace ArtinAllFields.EF.MC.ThinLocus
open ArtinSoluble ArtinSoluble.CA Gal RankInduction₂ LocalAtP IsLocalRing Function
open FlaggedLoci (𝔡)
open scoped Classical ArtinAllFields.EF.MC.Annihilation
variable {p n : ℕ} [Fact p.Prime] {O B C : Type} [CommRing O] [IsScal p O] [CommRing B] [Algebra O B] [CommRing C] [IsCNL C] [Algebra O C]
  {D : Setting p} {𝔠 : Cond D.K}

theorem par_free : IsPar ({} : Cond D.K) n := ⟨⟨by simp, by simp⟩, by simp, by simp, by simp⟩
theorem par_core : IsPar (𝔡 D.K) n := IsPar.diag ⟨⟨by simp, by simp⟩, by simp, by simp, by simp⟩

theorem cut_le {P : Loc D.K n B} {Z} (h : ∀ v, Z v ⊆ 𝔠.cut v) : Cond.ideal O { cut := Z } P ≤ 𝔠.ideal O P := Ideal.span_mono fun r e => by
  cases e with
  | w => exact .w
  | tri v g i k o => exact .tri v g i k o
  | chr v g i => exact .chr v g i
  | tors v g j t => exact .tors v g j t
  | cut v g i k a => exact .cut v g i k (a.imp fun _ => .imp_left (h v ·))
  | _ => contradiction

variable [IsCNL B] {f : PlainLocalUniversalRing O D Empty n →ₐ[O] B} [IsLocalHom f] {δ : ∀ v : WildPrime D.K, Fin (n + 1) → Dec v.1 →* B}

variable (f δ) in
structure IsDiag : Prop where
  le : conditionLocalIdeal₂ O n (𝔡 D.K) ≤ RingHom.ker f
  chr : ∀ v g i, f ((uQ O D Empty n).δ v g i) = δ v i g
  y : ∀ v g, ((uQ O D Empty n).c v g).y.map f = .diagonal (δ v · g)
  cont : ∀ v i, IsCont B (δ v i)
  tors : ∀ (v : WildPrime D.K) (g : Dec v.1) i, g.1 ∈ Tors v.1 → δ v i g = 1
  par : ∀ v g, ∃ h, ∀ i, δ v i h = δ (base D v) i g

theorem exists_diag (l : conditionLocalIdeal₂ O n (𝔡 D.K) ≤ RingHom.ker f) : ∃ δ, IsDiag f δ := by
  obtain ⟨t, y, h, par, e⟩ := Lo.exists_par_flag_of_ploc_le_ker f l
  refine ⟨fun v i => ⟨⟨(y v · i i), by simp [(h.loc v).one]⟩, fun a b => (h.loc v).diag a b i⟩, l, fun v g i => congrArg (·.δ v g i) e.symm,
    fun v g => (congrArg (fun P => (P.c v g).y) e.symm).trans (Matrix.IsDiag.diagonal_diag fun i k ne =>
      (h.loc v).cut g i k (FlaggedLoci.across_univ (Fin.val_ne_of_ne ne))).symm, fun v i => (h.loc v).cont i i, fun v => (h.loc v).tors, fun v g => ?_⟩
  obtain ⟨g, rfl⟩ := Lo.pull_onto g
  refine ⟨if up v.1 then g else g⁻¹, fun i => (congrArg (fun x : Lo.TriangularComponentFamily D n B => x v (if up v.1 then g else g⁻¹) i i) par.symm).trans ?_⟩
  by_cases u : up v.1 <;> simp [Lo.par, u]

namespace IsDiag
variable (H : IsDiag f δ)
include H

theorem eqn {r} (h : (𝔡 D.K).Eqn O (uQ O D Empty n) r) : f r = 0 := H.le (Ideal.mem_sup_right h.mem)
theorem modp {a} (m : a ∈ maximalIdeal O) : algebraMap O B a = 0 := (f.commutes a).symm.trans (H.eqn (.modp a trivial m))
theorem p_eq : (p : B) = 0 := by simpa using H.modp IsScal.p_mem
theorem res (v i g) : residue B (δ v i g) = 1 := by rw [← H.chr]; exact Ideal.Quotient.eq.2 (Pl.uQ_map_co_mem_maximalIdeal f (.par (.δ v g i)))

theorem avoids (h : ∀ v, base D v = v → ∃ φ, Injective (δ v · φ)) : (uQ O D Empty n).Avoids O 1 (RingHom.ker f) := fun v i k ne => by
  obtain ⟨φ, inj⟩ := h _ (Lo.base_base v)
  obtain ⟨g, e⟩ := H.par v φ
  have o := H.modp (FlaggedLoci.eps_mem g.1 1)
  rw [map_sub, map_one, sub_eq_zero] at o
  refine ⟨g, ?_⟩
  rw [RingHom.sub_mem_ker_iff, map_mul, H.chr, H.chr, epow, f.commutes, o, one_mul, e, e]
  exact inj.ne ne

theorem lift (ρ : C →ₐ[O] B) (lρ : IsLocalHom ρ) (c : IsPar 𝔠 n) {y : Lo.TriangularComponentFamily D n C} (h : Lo.Flag 𝔠 O C 0 y) (e : ∀ v g, (y v g).map ρ = .diagonal (δ v · g)) :
    ∃ F : PlainLocalUniversalRing O D Empty n →ₐ[O] C, conditionLocalIdeal₂ O n 𝔠 ≤ RingHom.ker F ∧ (∀ r, ρ (F r) = f r) ∧
      ∀ v, base D v = v → ∀ g i k, F (((uQ O D Empty n).c v g).y i k) = y v g i k := by
  have an := FlaggedLoci.analyticLocalRing_of_isLocalHom f
  have : IsLocalHom (algebraMap O C) := ⟨fun a u => an.loc.1 a (by simpa using u.map ρ)⟩
  have E : (Lo.parLoc (Lo.flag 0 y)).map ρ = (uQ O D Empty n).map f := by
    rw [Lo.parLoc_map _ (map_zero ρ)]
    trans Lo.parLoc ((uQ O D Empty n).map f)
    · exact congrArg₂ Lo.flag (funext fun j => (map_zero ρ).trans (H.eqn (.zero j trivial)).symm) (congrArg Lo.par (funext₂ fun v g => (e v g).trans (H.y v g).symm))
    obtain ⟨t, y, -, par, e⟩ := Lo.exists_par_flag_of_ploc_le_ker f H.le
    rw [← e]; exact congrArg (Lo.flag t) par
  have co (a) : ρ ((Lo.parLoc (Lo.flag 0 y)).co a) = f (Ser.X O (.inl a)) := by rw [← RankInduction₂.Rep.loc_co_map, E, RankInduction₂.Rep.loc_co_map, uQ, RankInduction₂.Rep.loc_co_of]
  obtain ⟨F, hF⟩ := AnalyticLocalRing.ex (O := O) (Sum.elim (Lo.parLoc (Lo.flag 0 y)).co Empty.elim)
    (Sum.forall.2 ⟨fun a u => RankInduction₂.Rep.X_mem f _ (co a ▸ u.map ρ), (·.elim)⟩)
  have r (r) : ρ (F r) = f r := DFunLike.congr_fun (Ser.hom_ext f (ρ.comp F) (by simp [hF, co])).symm r
  have : IsLocalHom F := ⟨fun a u => .of_map f a (r a ▸ u.map ρ)⟩
  have m : (uQ O D Empty n).map F = Lo.flag 0 (Lo.par y) := by simp only [uQ, Lo.map_of, hF, Sum.elim_inl]; exact Lo.of_co _
  refine ⟨F, sup_le ?_ ?_, r, fun v b g i k => (congrArg (fun P => (P.c v g).y i k) m).trans (congrFun₂ (Lo.par_base (y := y) b g) i k)⟩
  · rw [Lo.std.plainLocalIdeal_le, m]; exact (h.parallel c).isPlLoc Lo.par_par
  · rw [Lo.ideal_le_ker, m]; exact (h.parallel c).ideal

open PowerSeries in
theorem twist [IsDomain B] (ν : ∀ v : WildPrime D.K, Dec v.1 →ₜ* Multiplicative ℤ_[p]) : ∃ 𝔮 : Ideal _, 𝔮.IsPrime ∧ conditionLocalIdeal₂ O n (𝔡 D.K) ≤ 𝔮 ∧ 𝔮 ≤ RingHom.ker f ∧
    ∀ v, base D v = v → ∀ g, (∀ i, δ v i g = 1) → let y := ((uQ O D Empty n).c v g).y
      (ν v g = 1 → ∀ i k, (y - 1) i k ∈ 𝔮) ∧ (ν v g = .ofAdd 1 → ∀ i k, y i i - y k k ∈ 𝔮 → i = k) := by
  have : PComplete p B := .of_mem (maximalIdeal B) (H.p_eq ▸ zero_mem _)
  obtain ⟨ρ, hρ⟩ : ∃ ρ : B⟦X⟧ →ₐ[O] B, ∀ x, ρ x = constantCoeff x := ⟨⟨constantCoeff, by simp [PowerSeries.algebraMap_apply]⟩, fun _ => rfl⟩
  have fl : Lo.Flag (𝔡 D.K) O B⟦X⟧ (0 : Fin n → B⟦X⟧) fun v g => .diagonal fun i => .C (δ v i g) * (onePow B (ν v g)).1 ^ i.1 := by
    refine ⟨fun _ _ => rfl, fun a _ m => by simp [PowerSeries.algebraMap_apply, H.modp m], fun v =>
      ⟨fun g i k o => Matrix.diagonal_apply_ne _ (by rintro rfl; simp [Out] at o), by simp, fun g h => ?_, fun i k => ?_,
        fun g i t => by simp [H.tors v g i t, Pres.hom_tors _ t], by simp [Cond.diag],
        fun g i k a => Matrix.diagonal_apply_ne _ (Fin.ne_of_val_ne (FlaggedLoci.across_ne a)), fun _ _ _ h => h.elim, fun _ _ _ h => h.elim⟩⟩
    · simp only [Matrix.diagonal_mul_diagonal, map_mul, Units.val_mul]; congr 1; funext i; ring
    · by_cases e : i = k <;> simp only [Matrix.diagonal_apply, e, if_true, if_false]
      exacts [((H.cont v k).localHom PowerSeries.C).mul ((Annihilation.isCont_onePow.comp (continuous_toAdd.comp (ν v).continuous)).pow _), .const _]
  obtain ⟨F, l, r, y⟩ := H.lift ρ ⟨fun x u => isUnit_iff_constantCoeff.2 (hρ x ▸ u)⟩ par_core fl fun v g => by simp [hρ, Annihilation.const_onePow]
  refine ⟨_, RingHom.ker_isPrime F, l, fun x (z : F x = 0) => by simp [← r, z], fun v b g o => ⟨fun e i k => ?_, fun e i k m => ?_⟩⟩
  · simp [y v b, o, e, Matrix.one_apply]
  · have one := Annihilation.onePow_nat (p := p) (R := B) 1
    rw [Nat.cast_one, pow_one] at one
    exact Fin.ext (Annihilation.pow_inj (k := ResidueField B) (by simpa [y v b, o, e, one] using congrArg (PowerSeries.map (residue B)) ((RingHom.sub_mem_ker_iff F).1 m)))

open TrivSqZeroExt in
theorem tan (Z : Lo.TriangularComponentFamily D n B) (h : ∀ v i k, IsCont B (Z v · i k) ∧ (∀ g h, Z v (g * h) i k = δ v i g * Z v h i k + Z v g i k * δ v k h) ∧
    (i = k → ∀ g : Dec v.1, g.1 ∈ Tors v.1 → Z v g i k = 0) ∧ (Out (up v.1) i k → ∀ g, Z v g i k = 0)) :
    ∃ d ∈ Tan f (conditionLocalIdeal₂ O n ({} : Cond D.K)), ∀ v, base D v = v → ∀ g i k, d (((uQ O D Empty n).c v g).y i k) = Z v g i k := by
  have := FlaggedLoci.isCNL_dualNumber (B := B)
  have : IsLocalHom (inlHom B B) := ⟨fun _ => isUnit_iff_isUnit_fst.1⟩
  obtain ⟨y, y1, y2⟩ : ∃ y : Lo.TriangularComponentFamily D n (DualNumber B), (∀ v g i k, (y v g i k).fst = if i = k then δ v i g else 0) ∧ ∀ v g i k, (y v g i k).snd = Z v g i k :=
    ⟨fun v g i k => (if i = k then δ v i g else 0, Z v g i k), fun _ _ _ _ => rfl, fun _ _ _ _ => rfl⟩
  choose c mul t o using h
  have fl : Lo.Flag ({} : Cond D.K) O (DualNumber B) 0 y := by
    refine ⟨fun _ _ => rfl, nofun, fun v => ⟨fun g i k q => ?_, ?_, fun g h => ?_, fun i k => ?_, fun g i m => ?_, by simp, by simp [Across], by simp, by simp⟩⟩
    · have ne : i ≠ k := by rintro rfl; simp [Out] at q
      ext <;> simp [y1, y2, ne, o v i k q]
    · have z (i k) : Z v 1 i k = 0 := by simpa using mul v i k 1 1
      ext i k <;> simp [y1, y2, z, Matrix.one_apply, apply_ite fst, apply_ite snd]
    · ext i k
      · by_cases e : i = k <;> simp [Matrix.mul_apply, fst_sum, y1, e]
      · simp [Matrix.mul_apply, snd_sum, y1, y2, mul, Finset.sum_add_distrib, -TrivSqZeroExt.snd_mul, DualNumber.snd_mul]
    · refine ((((H.cont v i).mul (.const (if i = k then 1 else 0))).localHom (inlHom B B)).add (((c v i k).localHom (inlHom B B)).mul (.const DualNumber.eps))).congr fun g => ?_
      ext <;> simp [y1, y2]
    · ext <;> simp [y1, y2, H.tors v g i m, t v i i rfl g m]
  obtain ⟨F, l, (r : ∀ r, (F r).fst = f r), e⟩ := H.lift (fstHom O B B) ⟨fun _ => isUnit_iff_isUnit_fst.2⟩ par_free fl fun v g => Matrix.ext (y1 v g)
  exact ⟨(sndHom B B).restrictScalars O ∘ₗ F.toLinearMap, ⟨fun a b => by simp [r, mul_comm (f b)], fun a m => congrArg snd (l m)⟩,
    fun v b g i k => (congrArg snd (e v b g i k)).trans (y2 ..)⟩

end ArtinAllFields.EF.MC.ThinLocus.IsDiag
