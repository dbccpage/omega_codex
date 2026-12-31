import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Characters.CriticalPointsLemmas
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Characters.DeterminantMap
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Characters.GaloisDataExistence
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExplicitReciprocity.Reciprocity.Main
noncomputable section
namespace ArtinSoluble.L.CharacterCase
open C C.Mix Filter
open PadicHodge (Qp)
variable {p : ℕ} [Fact p.Prime] {B : Base p} {K : LimitField p} {P : Places B K} {S T : Set (Place p)} {z : ArtinSoluble.P.Roots p} {t : Bool}
  {W : Type} [CommRing W] [IsDomain W] [Algebra ℤ_[p] W] [Algebra W (𝕌 p)] [CA.IsCNL W] [PComplete p W] [Mix.Coef p W] {u : WeightSign B} {ω : K.toSubgroup →ₜ* ℤ_[p]ˣ}
  {d : P.LocalDeterminantGenerators (Iwasawa W (Cl K.toSubgroup T))}

variable {χ : Z.Twist K} {k : GQ → ℤ} (hK : Ground B K)
include hK

variable (t) in
theorem exists_crit (hT : IsLevel K T) : ∃ χ : Z.Twist K, Crit B T t χ ((half B t).indicator 1) := by
  obtain ⟨η, pt, e⟩ := AtZero.exists_eta' hK.fixed (good B t) (hK.isOver t) hT
  exact ⟨η, pt, fun g => by by_cases m : g ∈ half B t <;> simp [m, halfSystemType], exists_algSeq hK.fixed hT pt
    ((good B t).isEta.alg.res (fun g m => by simpa using hK.isOver t _ m) (FixedSeq.isOpen_comap hK.fixed)) one_pos fun g => congrArg (· ^ 1) (e g)⟩

theorem Crit.mul (hT : IsLevel K T) (h : Crit B T t χ k) {ν} (hν : IsPt T ν) (fin : IsOfFinOrder ν) : Crit B T t (χ * ν) k := by
  obtain ⟨n, n0, e⟩ := PointsOnArcs.fin_iff.1 fin
  have pt := pow_one ν ▸ AtZero.isPt_mul h.1 hν 1
  exact ⟨pt, h.crit, AtZero.alg_of_pow hK.fixed hT h.alg pt.unr n0 fun g => (mul_pow (χ g) (ν g) n).trans (by rw [e, mul_one])⟩

theorem Crit.mono (hS : IsLevel K S) (hT : IsLevel K T) (h : Crit B S t χ k) (sub : S ⊆ T) : Crit B T t χ k := 
  have pt : IsPt T χ := ⟨fun w n => h.unr w (mt (@sub w) n), h.1.2⟩
  ⟨pt, h.crit, AtZero.alg_of_pow hK.fixed hT h.alg pt.unr one_pos fun _ => rfl⟩

theorem crit_iff (hT : IsLevel K T) (hω : IsBranch ω) (un : Z.UnrOut T ω) {ψ : Z.Twist K}
    (e : ∀ g, (ψ g : Qp p) = (ω g : ℤ_[p]) • (χ g : Qp p)) :
    Crit B T t χ k ↔ IsPt T χ ∧ (halfSystemType B t).Crit k ∧ ∃ S ψ', IsAlgSeq B.toZ T ψ k S ψ' := by
  have sq : ∀ g, ψ g ^ 2 = χ g ^ 2 := fun g => Units.ext (by rw [Units.val_pow_eq_pow_val, e, smul_pow, ← Units.val_pow_eq_pow_val, hω.sq]; simp)
  exact ⟨fun h => ⟨h.1, h.crit, AtZero.alg_of_pow hK.fixed hT h.alg (fun w n g m => Units.ext (by rw [e, un w n g m, h.unr w n g m]; simp)) two_pos sq⟩,
    fun h => ⟨h.1, h.2.1, AtZero.alg_of_pow hK.fixed hT h.2.2 h.1.unr two_pos fun g => (sq g).symm⟩⟩

theorem Crit.exists_local (h : Crit B T t χ k) (v) {𝒢 : Type} [CommGroup 𝒢] [TopologicalSpace 𝒢] [IsFiniteZpModule p 𝒢] (A : Rec.Ab (P.F v) 𝒢) :
    ∃ (ψ : Rec.Char p 𝒢) (l : _), (∀ g, ψ (A.gal g) = χ (P.loc v g)) ∧ Rec.HasIntegerWeights (ψ.on A.art) l ∧
      ∀ b i, l (Rec.emb _ (P.s v b i)) = k (P.emb b ⟨v, i⟩) ∧ (1 ≤ k (P.emb b ⟨v, i⟩) ↔ b = t) := by
  classical
  obtain ⟨ψ, e : ∀ g, _ = χ (P.loc v g)⟩ := CriticalPoints.exists_char A (χ.comp (P.loc v)) fun _ => h.1.2 _
  obtain ⟨_, _, a⟩ := h.alg
  obtain ⟨χ₀, a, n, n0, pw⟩ := AtZero.exists_pow hK.fixed a
  have lc : ∀ s, B.toZ.loc (toAbsoluteGalois p (P.g v)) s = toAbsoluteGalois p (B.dec (P.g v) s) := fun s => by
    simpa [B.dec_apply, B.dec₀_eq] using B.toZ.loc_mul_left 1 (toAbsoluteGalois p (P.g v)) s
  obtain ⟨l, w, el, -⟩ := (a.zpow n).hasWts A (g := toAbsoluteGalois p (P.g v)) (ψ := ψ ^ n) (fun s => by rw [lc, P.fld]; exact (FixedSeq.ofAbsGaloisRat_mem hK.fixed).symm)
    (exists_isStd B).exists.choose (Classical.arbitrary _) fun s => show ArtinSoluble.P.toPadicComplex₂ ((ψ ^ n) _).1 = _ by simpa [lc, e] using pw (P.loc v s)
  obtain ⟨μ, eμ⟩ : ∃ μ : PadicAbsoluteGaloisGroup₂ p → (Qp p)ˣ, ∀ g : P.G v, μ g = ψ (A.gal g) := ⟨fun g => if m : g ∈ (P.F v).fixingSubgroup then ψ (A.gal ⟨g, m⟩) else 1, fun g => dif_pos g.2⟩
  have ch : ArtinSoluble.P.IsChar (P.F v).fixingSubgroup μ := ⟨fun a x b y => by rw [eμ ⟨a, x⟩, eμ ⟨b, y⟩, ← map_mul, ← map_mul, ← eμ]; rfl,
    continuousOn_iff_continuous_restrict.2 (Units.continuous_val.comp ((ψ.continuous.comp A.gal.continuous).congr fun g => (eμ g).symm))⟩
  rw [A.hasWts_iff (μ := μ ^ (n : ℤ)) fun g => by simp [eμ]] at w
  refine ⟨ψ, fun τ => l τ / n, e, (A.hasWts_iff eμ).2 fun s => ?_, fun b i =>
    ⟨by simp [el, n0.ne', lc, B.dec_apply, mul_assoc, Places.emb], ((h.crit _).trans mem_half).trans (by rw [TypesAndFrames.side_s P hK])⟩⟩
  specialize w s
  rw [ArtinSoluble.P.wt_zpow (P.F v).fixingSubgroup_isOpen ch] at w
  simpa [el, n0.ne'] using w

namespace Places

variable (P) in
theorem exists_far (v) : ∃ a, IsFar B (P.loc v a) := by
  obtain ⟨𝒢, _, _, _, ⟨A⟩⟩ := Rec.exists_ab _ B.odd (CriticalPoints.exists_root P hK v)
  obtain ⟨y, Y, y1, lim, inf, alg⟩ := CriticalPoints.exists_unit P hK v
  have y0 := norm_ne_zero_iff.1 (ne_zero_of_eq_one y1)
  obtain ⟨g, eg⟩ := A.gal_surj (A.art (.mk0 y y0))
  have val : ∀ (ψ : Rec.Char p 𝒢) (n : ℕ), ψ.on A.art (y ^ n) = ArtinSoluble.P.toPadicComplex₂ (ψ (A.gal g) ^ n).1 := fun ψ n => by
    have : ∀ u : (P.F v)ˣ, ψ.on A.art u = ArtinSoluble.P.toPadicComplex₂ (ψ (A.art u)).1 := fun u => by simp [Rec.Char.on]; try rfl
    rw [eg, ← map_pow, ← map_pow, ← this]; rfl
  refine ⟨g, ?_, fun T t χ k h fin => ?_⟩
  · have := val A.eps 1
    rw [pow_one, A.epsArtin (Classical.arbitrary _) y 0 (y1.trans (zpow_zero _).symm), alg, A.eps_gal] at this
    have : (PadicHodge.epsL g.1).1 = 1 := by simpa using this.symm
    rw [P.coe_loc, B.eps_dec]
    exact Units.ext (Subtype.ext ((algebraMap ℚ_[p] (Qp p)).injective (this.trans (map_one _).symm)))
  obtain ⟨ψ, l, e, w, q⟩ := h.exists_local hK v A
  obtain ⟨n, en, le⟩ := ((lim.eventually w).and (eventually_ge_atTop (orderOf (χ (P.loc v g))))).exists
  rw [val, e, orderOf_dvd_iff_pow_eq_one.1 (Nat.dvd_factorial fin.orderOf_pos le), Units.val_one, map_one,
    show Rec.algChar l (y ^ n.factorial) = Rec.algChar l y ^ (n.factorial : ℤ) by
      simp only [Rec.algChar, ← Finset.prod_zpow, ← zpow_natCast, map_zpow₀, ← zpow_mul, mul_comm], alg, ← zpow_mul] at en
  have s0 := (mul_eq_zero.1 (inf _ en.symm)).resolve_right (by positivity)
  have ne : (Finset.univ : Finset (Fin (P.a v))).Nonempty := ⟨⟨0, by have := A.two_le_finrank; rw [CriticalPoints.finrank] at this; omega⟩, by simp⟩
  have q := fun i => And.intro (q true i) (q false i)
  cases t
  exacts [(Finset.sum_neg (fun i _ => by have := q i; simp at this; omega) ne).ne s0, (Finset.sum_pos (fun i _ => by have := q i; simp at this; omega) ne).ne' s0]

theorem den_ne_zero (hT : IsLevel K T) {a b : ∀ v, P.G v} (ha : ∀ v, IsFar B (P.loc v (a v : P.G v))) (hb : ∀ v, IsFar B (P.loc v (b v : P.G v)))
    (h : Crit B T t χ k) : Mix.ev T W χ (P.den W T a b) ≠ 0 := by
  have : ∀ g, IsFar B g → (up χ g).1 - 1 ≠ 0 := fun g f e => f.inf _ _ _ _ h (by
    rw [show χ g = 1 from Units.ext (Mix.emb.injective ((sub_eq_zero.1 e).trans Mix.emb.map_one.symm))]; exact .one)
  simp only [den, map_prod, map_mul, map_sub, (hb _).eps, Units.val_one, map_one, h.1.ev_of hT]
  exact Finset.prod_ne_zero_iff.2 fun v _ => mul_ne_zero (this _ (ha v)) (this _ (hb v))

theorem _root_.ArtinSoluble.L.CharacterCase.CriticalPoints.reg (h : Crit B T t χ k) {v} {𝒢 : Type} [CommGroup 𝒢] [TopologicalSpace 𝒢] (A : Rec.Ab (P.F v) 𝒢) {ψ : Rec.Char p 𝒢}
    (e : ∀ g, ψ (A.gal g) = χ (P.loc v g)) : A.Reg ψ := by
  obtain ⟨g, one, inf⟩ := P.exists_far hK v
  rw [P.coe_loc, B.eps_dec] at one
  constructor <;> rintro rfl <;> apply inf _ _ _ _ h <;> rw [← e]
  · exact IsOfFinOrder.one
  rw [A.eps_gal, show PadicHodge.epsL g.1 = 1 from Units.ext ((congrArg (fun u : ℤ_[p]ˣ => algebraMap ℚ_[p] (Qp p) u.1) one).trans (map_one _))]; exact .one

variable (z) in
theorem IsDets.exists_isCharacterMultivector (hT : IsLevel K T) (hd : P.IsDets d) (h : Crit B T t χ k) :
    ∃ c, P.IsCharacterMultivector z t χ k (fun v => Mix.ev T W χ ∘ d v) c := by
  refine (Classical.skolem (p := fun v c => ∃ h : Fin (P.a v) → PadicAbsoluteGaloisGroup₂ p → ℂ_[p],
    (∀ i, Rec.IsExp (P.F v) z (fun s => χ (Lines.inK _ (B.dec (P.g v) s))) (P.s v t i) (k (P.emb t ⟨v, i⟩)) (h i)) ∧
    Gal.IsDagger (fun s => (Mix.up χ (P.loc v s) : 𝕌 p)) (Mix.ev T W χ ∘ d v) (fun i s => algebraMap ℂ_[p] _ (h i s.1)) c)).1 fun v => ?_
  obtain ⟨𝒢, _, _, _, ⟨A⟩⟩ := Rec.exists_ab _ B.odd (CriticalPoints.exists_root P hK v)
  obtain ⟨ψ, l, e, w, q⟩ := h.exists_local hK v A
  choose x hx using fun i => A.exists_isExp (z := z) w (((q t i).2.2 rfl).trans (q t i).1.ge)
  obtain ⟨d₀, h₀⟩ := exists_isDet₀ A (CriticalPoints.finrank P v)
  obtain ⟨u, eu⟩ := DetMap.ev_dets hT hd A h₀
  have reg := CriticalPoints.reg hK h A e
  have co := fun i => (hx i).isCocycle
  obtain ⟨c, -, -, dag⟩ := exists_dagger₀ h₀ (CriticalPoints.finrank P v) reg co
  obtain ⟨c, dag⟩ := DetMap.dagger_map dag (algebraMap ℂ_[p] (𝕌 p)) (u.isUnit.map (Mix.ev T W χ)).ne_zero
    ⟨0, by have := A.two_le_finrank; rw [CriticalPoints.finrank] at this; omega⟩
  refine ⟨c, x, fun i => ?_, ?_⟩
  · rw [← (q t i).1]; convert hx i with s
    unfold Rec.Ab.toGal; split_ifs with m
    · rw [e]; exact congrArg (χ · |>.1) (Lines.inK_of_mem _)
    · simp [Lines.inK, (P.fld v s).not.1 m]
  convert dag using 1 <;> funext g
  exacts [congrArg (Mix.emb ·.1) (e g).symm, eu χ ψ h.1 e g]

end Places

end ArtinSoluble.L.CharacterCase
