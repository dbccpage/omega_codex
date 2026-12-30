import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Complexes.UltrapowerPolydisc
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Complexes.LocalCharacterPolydisc
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.ComplexDefs
noncomputable section
open scoped Classical
namespace ArtinAllFields.EF.RankInduction₂.Fr
open ArtinSoluble ArtinSoluble.CA Gal IsLocalRing Function
open Pat (OO ultraLimitHom StageIndex₂)
variable {p n : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {W A B : Type} [CommRing W] [IsScal p W] [CommRing A] [CommRing B] {S : F.Lev}

theorem frame_equiv (𝔣 : RankInduction₂.Frame W n S) : ∃ e : OO 𝔣.Λ ≃+* Ser (OO W) (Fin 𝔣.r), ∀ a, 𝔣.ι a = Ser.ev (OO W) (fun k => Ser.X (OO W) (𝔣.var k)) (e a) := by
  obtain ⟨e, sc, x⟩ := exists_ser W (Fin 𝔣.r)
  have := Ser.hom_ext ⟨𝔣.ι.comp e.symm.toRingHom, Sh.Tot.ultralimit_surjective.forall.2 fun c => by simp [← sc, 𝔣.scalar]⟩ (Ser.ev (OO W) fun k => Ser.X (OO W) (𝔣.var k))
    fun k => by rw [Ser.ev_X fun _ => Ser.X_mem _, ← x, ← 𝔣.ι_X]; exact congrArg 𝔣.ι (e.symm_apply_apply _)
  exact ⟨e, by simp [← this]⟩

theorem map_rev (f : A →+* B) {P : Dat F n A} {P' : Dat F n B} {v} (h : ∀ i, f (P.a v i) = P'.a v i) (i) : f (P.rev v i) = P'.rev v i := by
  have : (P.Q v).map f = P'.Q v := by simp [Dat.Q, poly, Polynomial.map_sum, h]
  rw [Dat.rev, ← Polynomial.coeff_map, ← Polynomial.reflect_map, Polynomial.map_comp, this]; simp [Dat.rev]

theorem exists_prod (S : F.Lev) (χ : ∀ v : WildPrime F, v.1.H →* Aˣ) {I : Ideal A} (sm : ∀ v a, (χ v a).1 - 1 ∈ I) (c : ∀ v : WildPrime F, IsChar fun a : Dec v.1 => (χ v (cl _ _ a.1.1)).1) :
    ∃ δ : S.H →* Aˣ, (∀ a, (δ a).1 - 1 ∈ I) ∧ (∀ a, IsOfFinOrder a → δ a = 1) ∧ ∀ (v : WildPrime F) g, δ (S.loc v.1.place g) = χ v (cl _ _ g) := by
  have := Fintype.ofFinite (WildPrime F)
  let u (v : WildPrime F) : S.primes := ⟨v, S.mem_primes.2 (S.isLevel.2 v.2)⟩
  let π (v : WildPrime F) : S.H →* v.1.H := (S.proj (u v)).toMonoidHom
  refine ⟨∏ v, (χ v).comp (π v), ?_⟩
  simp only [MonoidHom.finsetProd_apply, MonoidHom.comp_apply]
  refine ⟨fun a => Ideal.Quotient.eq.1 (by simp [Ideal.Quotient.eq.2 (sm _ _)]), fun a t => Finset.prod_eq_one fun v _ => ?_, fun v g => ?_⟩
  · have t := (π v).isOfFinOrder t
    obtain ⟨g, e⟩ := toCl_surjective _ _ (π v a)
    rw [← e, ← cl_coe] at t ⊢
    exact Units.ext ((c v).tors ⟨⟨g, g.2.2⟩, g.2.1⟩ ⟨g.2.1, t⟩)
  rw [S.loc_place, Fintype.prod_eq_single v]
  · exact congrArg (χ v) (S.proj_incl (u v) _)
  · intro w ne
    have ne : w.1 ≠ v.1 := mt Subtype.ext ne
    exact (congrArg (χ w) (S.proj_incl_of_ne (u := u w) ne _)).trans (map_one _)

inductive Var (n : ℕ) (S : F.Lev) (m : WildPrime F → ℕ) : Type
  | w | δ (v : WildPrime F) (i : Fin (n + 1)) (k : Fin (m v)) | η (v : Sh.Tame S) (i : Fin (n + 1)) | a (v : Sh.Tame S) (i : Fin (n + 1))

instance finite_var {m} : Finite (Var n S m) := .of_equiv _ (proxy_equiv% (Var n S m))

def Var.co {m} (g : ∀ v : WildPrime F, Fin (m v) → Dec v.1) : Var n S m → TCo F n
  | w => .par .w | δ v i k => .par (.δ v (g v k) i) | η v i => .η ⟨v.1.1, v.2⟩ i | a v i => .a ⟨v.1.1, v.2⟩ i

theorem of_data {O σ : Type} [CommRing O] [IsScal p O] [Finite σ] {var : σ → TCo F n} (P : Dat F n (Ser O σ)) (sm : ∀ a, P.co a ∈ maximalIdeal _)
    (c : ∀ v i, IsChar (P.δ v · i)) (z : ∀ v : TamePrime F, v.1 ∉ S.primes → ∀ i, P.η v i = 0) (x : ∀ k, P.co (var k) = Ser.X O k)
    {j : Ser O σ →ₐ[O] 𝕋 O F n} (hj : ∀ k, j (Ser.X O k) = Ser.X O (var k)) {m : WildPrime F → ℕ} {g : ∀ v : WildPrime F, Fin (m v) → Dec v.1} (b : ∀ v, IsBasis (g v))
    (mem : ∀ v i k, ∃ a, var a = .par (.δ v (g v k) i)) :
    (∀ r, j r ∈ rel₀ O n S → r = 0) ∧ ∀ v a i, j (P.δ v a i) - (uT O F n).δ v a i ∈ rel₀ O n S := by
  have := Rep.isCompleteNoetherianLocal_series_of_finite (O := O) (σ := σ)
  refine ⟨fun r h => ?_, fun v a i => ?_⟩
  · have e := Ser.hom_ext ((P.hom O).comp j) (.id _ _) fun k => by simp [hj, Dat.hom, Ser.ev_X sm, x]
    rw [← Dat.map_hom (O := O) sm] at c z
    exact (AlgHom.congr_fun e r).symm.trans ((rel₀_le_ker (P.hom O)).2 ⟨c, z⟩ h)
  simp only [rel₀, Ser.cut, Ideal.mem_iInf, RingHom.sub_mem_ker_iff]
  intro B _ _ _ f _ h
  have : IsLocalHom (f.comp j).toRingHom := ⟨(Rep.local_comp f j).1⟩
  refine ((b v).ext (Rep.char_map (f.comp j).toRingHom (c v i)) (h.1 v i) (fun k => ?_) a).trans (by simp [uT, Dat.of, Par.of])
  obtain ⟨a, e⟩ := mem v i k
  have : P.δ v (g v k) i = 1 + Ser.X O a := eq_add_of_sub_eq' ((congrArg P.co e).symm.trans (x a))
  simp [this, hj, e, Dat.of, Par.of]

theorem nonempty_frame [IsScal p (OO W)] : Nonempty (RankInduction₂.Frame W n S) := by
  choose m g b using fun v : WildPrime F => exists_basis v.1
  obtain ⟨r, ⟨ν⟩⟩ := Finite.exists_equiv_fin (Var n S m)
  let X (a : Var n S m) : MvPowerSeries (Fin r) W := .X (ν a)
  have hp : (p : MvPowerSeries (Fin r) W) ∈ maximalIdeal _ := by
    intro u; exact IsScal.p_mem (O := W) (by simpa using u.map MvPowerSeries.constantCoeff)
  choose χ sm c val using fun i v => (b v).ex hp (fun k => X (.δ v i k)) fun _ => X_mem _
  choose δ sm' tors loc using fun i => exists_prod S (χ i) (sm i) (c i)
  obtain ⟨P, hδ, small, z, x⟩ : ∃ P : Dat F n (MvPowerSeries (Fin r) W), (∀ v a i, χ i v (cl _ _ a.1.1) = P.δ v a i) ∧ (∀ a, P.co a ∈ maximalIdeal _) ∧
      (∀ v : TamePrime F, v.1 ∉ S.primes → ∀ i, P.η v i = 0) ∧ ∀ a : Var n S m, P.co (a.co g) = X a := by
    refine ⟨⟨⟨X .w, fun v a i => χ i v (cl _ _ a.1.1)⟩, fun v i => if h : v.1 ∈ S.primes then X (.η ⟨⟨v, h⟩, v.2⟩ i) else 0,
      fun v i => if h : v.1 ∈ S.primes then X (.a ⟨⟨v, h⟩, v.2⟩ i) else 0⟩, fun _ _ _ => rfl, ?_, fun _ h _ => dif_neg h, ?_⟩
    · rintro ((_ | ⟨v, a, i⟩) | _ | _)
      · exact X_mem _
      · exact sm i v _
      all_goals simp only [Dat.co]; split_ifs; exacts [X_mem _, zero_mem _]
    · rintro (_ | ⟨v, i, k⟩ | ⟨v, i⟩ | ⟨v, i⟩)
      exacts [rfl, sub_eq_of_eq_add' (val i v k), dif_pos v.1.2, dif_pos v.1.2]
  simp only [hδ] at c
  obtain ⟨e, sc, eX⟩ := exists_ser W (Fin r)
  obtain ⟨j, hj⟩ := AnalyticLocalRing.ex (O := OO W) (fun k => Ser.X (OO W) ((ν.symm k).co g)) fun _ => Ser.X_mem _
  let κ := e.toRingHom.comp (const _)
  have : IsLocalHom κ := ⟨fun a u => (u.of_map e (const _ a)).of_map (const _) a⟩
  have x (a : Var n S m) : κ (P.co (a.co g)) = Ser.X _ (ν a) := (congrArg κ (x a)).trans (eX _)
  have jx (a : Var n S m) : j (κ (P.co (a.co g))) = Ser.X _ (a.co g) := by rw [x, hj, ν.symm_apply_apply]
  obtain ⟨inj, rel⟩ := of_data (S := S) (var := fun k => (ν.symm k).co g) (P.map κ) (fun a => by rw [Rep.dat_co_map]; exact map_nonunit κ _ (small a))
    (fun v i => Rep.char_map κ (c i v)) (fun v h i => (congrArg κ (z v h i)).trans κ.map_zero) (fun k => by rw [Rep.dat_co_map, x, ν.apply_symm_apply]) hj b
    fun v i k => ⟨ν (.δ v i k), by rw [ν.symm_apply_apply]; rfl⟩
  exact ⟨{
    r, tors
    y := ⟨δ, fun v => P.η ⟨v.1.1, v.2⟩, fun v i => (-1) ^ (i.1 + 1) * P.rev ⟨v.1.1, v.2⟩ (i + 1)⟩
    small := ⟨sm', fun v i => small (.η ⟨v.1.1, v.2⟩ i)⟩
    ι := j.toRingHom.comp e.toRingHom
    scalar c := (congrArg j (sc c)).trans (j.commutes _)
    var k := (ν.symm k).co g
    ι_X k := (congrArg j (eX k)).trans (hj k)
    mem k v i := by obtain _ | _ | _ | ⟨u, l⟩ := ν.symm k <;> rintro ⟨⟩; exact u.1.2
    inj := eq_bot_iff.2 fun a h => e.map_eq_zero_iff.1 (inj (e a) h)
    w := ν .w
    var_w := by rw [ν.symm_apply_apply]; rfl
    δ v a i := by simp only [loc, hδ]; exact rel v a i
    η v i := jx (.η v i)
    s v i := by
      change j.toRingHom.comp κ (_ * _) = _
      rw [map_mul, map_pow, map_neg, map_one, map_rev (j.toRingHom.comp κ) (P' := uT _ F n) fun i => jx (.a v i)] }⟩

end ArtinAllFields.EF.RankInduction₂.Fr
