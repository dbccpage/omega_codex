import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Twists.HeckeData
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Complexes.UltrapowerPolydisc
import Gln.ArtinConjecture.AllFields.GaloisPoints.LargeLevels
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.TotalComplexLimit
noncomputable section
namespace ArtinAllFields.EF.RankInduction₂.HeckeTwists
open Gal Polynomial IsLocalRing ArtinSoluble.CA
open Pat (OO ultraLimitHom StageIndex₂)
variable {p n : ℕ} [Fact p.Prime] {E : ArtinSoluble.ImagQuad p} {F : Fld E} {S : F.Lev} {W A B : Type} [CommRing W] [CommRing A] [CommRing B]

theorem seq_ext [IsCNL B] {r : ℕ} (f g : (StageIndex₂ → MvPowerSeries (Fin r) W) →+* B) (c : ∀ c : StageIndex₂ → W, g (MvPowerSeries.C ∘ c) = f (MvPowerSeries.C ∘ c))
    (m : ∀ k, f (fun _ => .X k) ∈ maximalIdeal B) (x : ∀ k, f (fun _ => .X k) = g fun _ => .X k) (a) : f a = g a := by
  let π : MvPowerSeries (Fin r) (StageIndex₂ → W) →+* StageIndex₂ → MvPowerSeries (Fin r) W := RingHom.pi fun i => MvPowerSeries.map (Pi.evalRingHom _ i)
  have hC (c) : π (.C c) = MvPowerSeries.C ∘ c := _root_.funext fun i => MvPowerSeries.map_C (σ := Fin r) (Pi.evalRingHom (fun _ : StageIndex₂ => W) i) c
  have hX (k) : π (.X k) = fun _ => .X k := _root_.funext fun i => MvPowerSeries.map_X (σ := Fin r) (Pi.evalRingHom (fun _ : StageIndex₂ => W) i) k
  simp only [← hC, ← hX] at c m x
  let _ := ((f.comp π).comp MvPowerSeries.C).toAlgebra
  exact congr($(SerAux.alg_ext (maximalIdeal B) (F := ⟨f.comp π, fun _ => rfl⟩) (G := ⟨g.comp π, c⟩) m x) fun d i => a i d)

theorem twist_mem (K : A →+* B) (s : ℤ_[p] →+* A) (χ) {P : Dat F n B} (w : P.w ∈ K.range) (δ : ∀ v g i, P.δ v g i ∈ K.range) (η : ∀ v i, P.η v i ∈ K.range)
    {a : TCo F n} (rev : ∀ v i, a = .a v i → ∀ j : Fin (n + 1), P.rev v (j + 1) ∈ K.range) : (twist (K.comp s) χ P).co a ∈ K.range := by
  rcases a with (_ | ⟨v, g, i⟩) | ⟨v, i⟩ | ⟨v, i⟩
  · exact w
  · exact K.range.sub_mem (K.range.mul_mem ⟨_, rfl⟩ (δ v g i)) (one_mem _)
  · choose x e using η v
    refine ⟨(mv (s (χ (frob v.1))⁻¹.val) (s (χ (tau v.1))) (1 + poly x) - 1).coeff i, ?_⟩
    rw [← coeff_map, Polynomial.map_sub, mv_map, Polynomial.map_add, Polynomial.map_one, poly_map, show K ∘ x = _ from funext e]; rfl
  obtain ⟨Q, e⟩ := (mem_lifts (f := K) ((P.Q v).comp (X - 1))).1 <| (lifts_iff_coeff_lifts _).2 fun k => by
    obtain l | l := Nat.lt_or_ge n k
    · rw [comp_gt P v l]; exact ⟨if k = n + 1 then 1 else 0, by simp⟩
    have := rev v i rfl ⟨n - k, by omega⟩
    rwa [Dat.rev, coeff_reflect, revAt_le (by simp), show n + 1 - (n - k + 1) = k by omega] at this
  refine ⟨(mv (s (χ (frob v.1))⁻¹.val) (s (χ (frob v.1)) ^ (n + 1)) (Q.comp (X + 1))).coeff i, ?_⟩
  rw [← coeff_map, mv_map, Polynomial.map_comp, e]
  simp [comp_assoc, twist, Dat.co]

structure Adm (f : S.LevelClassGroup →* ℤ_[p]ˣ) : Prop where
  small : ∀ c, (p : ℤ_[p]) ∣ f c - 1
  tors : ∀ v, ∀ g ∈ Tors v, f (S.toCl g) = 1

variable {f : S.LevelClassGroup →* ℤ_[p]ˣ}

theorem Adm.isChar (h : Adm f) [IsLocalRing B] (hp : (p : B) ∈ maximalIdeal B) (s : ℤ_[p] →+* B) {v : F.Prime} {δ : Dec v → B} (c : IsChar δ) :
    IsChar fun g : Dec v => s (f (S.toCl g)) * δ g := by
  refine ⟨fun a b => by simp [c.mul]; ring, ArtinSoluble.isCont_self_iff.2 fun m g => ?_, fun g t => by simp [c.tors g t, h.tors v g t]⟩
  have o := (ArtinSoluble.IsFiniteZpModule.isOpen_range_pow (p := p) (G := S.LevelClassGroup) m).preimage (f := fun x : Dec v => S.toCl x / S.toCl g)
    (((map_continuous S.toCl).comp continuous_subtype_val).div' continuous_const)
  filter_upwards [o.mem_nhds (x := g) ⟨1, by simp⟩, ArtinSoluble.isCont_self_iff.1 c.cont m g] with x ⟨y, (e : y ^ p ^ m = _ / _)⟩ k
  refine Ideal.mul_sub_mul_mem _ (Ideal.mem_of_dvd _ ?_ (Ideal.pow_mem_pow hp m)) k
  rw [← eq_div_iff_mul_eq'.1 e]
  simpa [sub_mul] using map_dvd s (((pow_dvd_pow _ m.le_succ).trans (dvd_sub_pow_of_dvd_sub (h.small y) m)).mul_right (f (S.toCl g)))

section
variable {O : Type} [CommRing O] [IsScal p O] (s : ℤ_[p] →+* O)

theorem mem_rel₀ {r} (h : ∀ (B : Type) [CommRing B] [Algebra O B] [IsCNL B] (g : 𝕋 O F n →ₐ[O] B) [IsLocalHom g], rel₀ O n S ≤ RingHom.ker g → g r = 0) : r ∈ rel₀ O n S := by
  simp only [rel₀, Ser.cut, SetLike.le_def, Ideal.mem_iInf] at h ⊢
  exact fun B a b c g d e => h B g fun _ k => k B a b c g d e

namespace Adm
variable (h : Adm f)
include h
theorem map : (uT O F n).map (aut n (f ∘ S.toCl) s).toRingHom = twist ((algebraMap O _).comp s) (f ∘ S.toCl) (uT O F n) := map_aut s fun _ => h.small _
theorem w : aut n (f ∘ S.toCl) s (uT O F n).w = (uT O F n).w := congr($(h.map (n := n) s).w)
theorem δ (v g i) : aut n (f ∘ S.toCl) s ((uT O F n).δ v g i) = algebraMap O _ (s (f (S.toCl g))) * (uT O F n).δ v g i := congr($(h.map s).δ v g i)
theorem rev (v i) : aut n (f ∘ S.toCl) s ((uT O F n).rev v i) = algebraMap O _ (s (f (S.toCl (frob v.1)))) ^ i * (uT O F n).rev v i := by
  have := congr($(h.map (n := n) s).rev v i)
  rwa [rev_map, twist_rev] at this

theorem rel₀ {r} (m : r ∈ rel₀ O n S) : aut n (f ∘ S.toCl) s r ∈ rel₀ O n S := mem_rel₀ fun B _ _ _ g _ l => by
  have := Rep.local_comp g (aut n (f ∘ S.toCl) s)
  obtain ⟨c, z⟩ := (rel₀_le_ker g).1 l
  refine (rel₀_le_ker (g.comp (aut n (f ∘ S.toCl) s))).2 ⟨fun v i => ?_, fun v nv i => ?_⟩ m
  · simp only [AlgHom.comp_apply, h.δ, map_mul, g.commutes]
    exact h.isChar (fun u => p_mem (IsUnit.of_map g _ (by rwa [map_natCast]))) ((algebraMap O B).comp s) (c v i)
  have t : S.toCl (tau v.1) = 1 := (ArtinSoluble.cl_coe _).symm.trans (ArtinSoluble.cl_eq_one_of_mem_I (mt S.mem_primes.2 nv) (isTau_tau v.2).1.1.1)
  refine congr(($(h.map (n := n) s).map g.toRingHom).η v i).trans ?_
  have z : ((uT O F n).map g.toRingHom).η v = 0 := funext (z v nv)
  rw [twist_map]
  simp only [twist, z]
  simp [t, mv, poly]
end Adm
end

variable [IsScal p W] [Algebra ℤ_[p] W] (𝔣 : RankInduction₂.Frame W n S)

variable (W) in
def sc : ℤ_[p] →+* OO W := (Fr.const W).comp (algebraMap _ _)
def kap : 𝔣.Λ →+* 𝕋 (OO W) F n := 𝔣.ι.comp ((ultraLimitHom _).comp (Pi.constRingHom StageIndex₂ _))

theorem kap_sc (z) : kap 𝔣 (algebraMap ℤ_[p] _ z) = algebraMap _ _ (sc W z) := by rw [MvPowerSeries.algebraMap_apply]; exact 𝔣.scalar fun _ => _
theorem kap_X (k) : kap 𝔣 (.X k) = Ser.X _ (𝔣.var k) := 𝔣.ι_X k
theorem kap_η (v i) : kap 𝔣 (𝔣.y.η v i) = (uT (OO W) F n).η ⟨v.1.1, v.2⟩ i := 𝔣.η v i
theorem kap_s (v i) : kap 𝔣 (𝔣.y.s v i) = (-1) ^ (i.1 + 1) * (uT (OO W) F n).rev ⟨v.1.1, v.2⟩ (i + 1) := 𝔣.s v i
theorem kap_δ (v : WildPrime F) (g : Dec v.1) (i) : kap 𝔣 (𝔣.y.δ i (S.loc v.1.place g.1)).1 - (uT (OO W) F n).δ v g i ∈ rel₀ (OO W) n S := 𝔣.δ v g i

variable [IsScal p (OO W)]

variable (f) in
structure Res (φ : 𝔣.Λ →ₐ[W] 𝔣.Λ) : Prop where
  adm : Adm f
  loc : IsLocalHom φ
  ι : ∀ a : StageIndex₂ → 𝔣.Λ, 𝔣.ι (ultraLimitHom _ (φ ∘ a)) - aut n (f ∘ S.toCl) (sc W) (𝔣.ι (ultraLimitHom _ a)) ∈ rel₀ (OO W) n S

theorem Adm.exists_var (h : Adm f) (k) : ∃ c, kap 𝔣 c - aut n (f ∘ S.toCl) (sc W) (Ser.X _ (𝔣.var k)) ∈ RankInduction₂.rel₀ (OO W) n S := by
  obtain ⟨B, _, π, e⟩ : ∃ (B : Type) (_ : CommRing B) (π : 𝕋 (OO W) F n →+* B), ∀ {a b}, π a = π b ↔ a - b ∈ RankInduction₂.rel₀ (OO W) n S := ⟨_, _, _, Ideal.Quotient.eq⟩
  simp only [← e]
  rw [aut_X (χ := f ∘ S.toCl) _ fun _ => h.small _, ← Rep.dat_co_map, twist_map, ← show (kap 𝔣).comp (algebraMap _ _) = (algebraMap _ _).comp (sc W) from RingHom.ext (kap_sc 𝔣)]
  refine twist_mem (π.comp (kap 𝔣)) (algebraMap _ _) _ ⟨.X 𝔣.w, congrArg π ((kap_X 𝔣 _).trans (congrArg _ 𝔣.var_w))⟩ (fun v g i => ⟨_, e.2 (kap_δ 𝔣 v g i)⟩) (fun v i => ?_)
    fun v i q j => ⟨(-1) ^ (j.1 + 1) * 𝔣.y.s ⟨⟨v, 𝔣.mem k v i q⟩, v.2⟩ j, ?_⟩
  · by_cases m : v.1 ∈ S.primes
    · exact ⟨_, congrArg π (kap_η 𝔣 ⟨⟨v, m⟩, v.2⟩ i)⟩
    refine ⟨0, (e.2 ?_).symm⟩
    rw [map_zero, sub_zero]
    exact mem_rel₀ fun B _ _ _ g _ l => ((rel₀_le_ker g).1 l).2 v m i
  · simp [kap_s, rev_map, ← mul_assoc, ← mul_pow]

theorem exists_subst [IsCNL W] {r : ℕ} (c : Fin r → MvPowerSeries (Fin r) W) (m : ∀ k, ¬ IsUnit (c k)) :
    ∃ φ : MvPowerSeries (Fin r) W →ₐ[W] MvPowerSeries (Fin r) W, IsLocalHom φ ∧ ∀ k, φ (.X k) = c k := by
  obtain ⟨e, he⟩ := Ser.exists_equiv (O := W) (σ := Fin r)
  obtain ⟨g, hg⟩ := AnalyticLocalRing.ex (O := W) (fun k => e.symm (c k)) fun k u => m k (by simpa using u.map e)
  exact ⟨e.toAlgHom.comp (g.comp e.symm.toAlgHom), ⟨fun a u => by simpa using u⟩, fun k => by simp [← he, hg]⟩

theorem Adm.exists_res (h : Adm f) : ∃ φ, Res f 𝔣 φ := by
  choose c e using h.exists_var 𝔣
  have le : RankInduction₂.rel₀ (OO W) n S ≤ maximalIdeal _ := le_maximalIdeal fun t => by
    have := Fr.completeNoetherianLocal_powerSeries W (Fin 𝔣.r)
    have := Fr.isCNL_ultrapower 𝔣.Λ
    exact one_ne_zero (α := OO 𝔣.Λ) (𝔣.inj.le (t.ge trivial : 𝔣.ι 1 ∈ _))
  have X (a) : aut n (f ∘ S.toCl) (sc W) (Ser.X _ a) ∈ maximalIdeal _ := fun u => Ser.X_mem a (u.of_map _ _)
  obtain ⟨φ, l, x⟩ := exists_subst c fun k u => (Submodule.sub_mem_iff_left _ (X _)).1 (le (e k)) (u.map _)
  refine ⟨φ, h, l, fun a => mem_rel₀ fun B _ _ _ g _ l => ?_⟩
  generalize aut n (f ∘ S.toCl) (sc W) = σ at *
  rw [map_sub, sub_eq_zero]
  refine (seq_ext ((g.comp σ).toRingHom.comp (𝔣.ι.comp (ultraLimitHom _))) ((g.toRingHom.comp (𝔣.ι.comp (ultraLimitHom _))).comp (φ.toRingHom.compLeft StageIndex₂))
    (fun c => ?_) (fun k => ?_) (fun k => ?_) a).symm
  · change g (𝔣.ι (ultraLimitHom _ (φ ∘ MvPowerSeries.C ∘ c))) = g (σ (𝔣.ι (ultraLimitHom _ _)))
    rw [show φ ∘ MvPowerSeries.C ∘ c = MvPowerSeries.C ∘ c from funext fun i => φ.commutes (c i), 𝔣.scalar, σ.commutes]
  · change g (σ (kap 𝔣 (.X k))) ∈ _
    rw [kap_X]; exact fun u => X _ (u.of_map g _)
  · change g (σ (kap 𝔣 (.X k))) = g (kap 𝔣 (φ (.X k)))
    rw [x, kap_X, eq_comm, ← sub_eq_zero, ← map_sub]; exact l (e k)

namespace Res
variable {𝔣} {φ : 𝔣.Λ →ₐ[W] 𝔣.Λ} (h : Res f 𝔣 φ) {a b : 𝔣.Λ}
include h

theorem eq (e : aut n (f ∘ S.toCl) (sc W) (kap 𝔣 a) - kap 𝔣 b ∈ rel₀ (OO W) n S) : φ a = b := by
  have m : kap 𝔣 (φ a - b) ∈ rel₀ (OO W) n S := by rw [map_sub, ← sub_add_sub_cancel]; exact add_mem (h.ι fun _ => a) e
  have z := (Sh.Tot.ultralimit_eq_zero_iff₂ (a := fun _ => φ a - b)).1 (𝔣.inj.le m)
  exact sub_eq_zero.1 ((Ideal.iInf_pow_eq_bot_of_isLocalRing _ (maximalIdeal.isMaximal 𝔣.Λ).ne_top).le (Ideal.mem_iInf.2 fun k => Filter.eventually_const.1 (z k)))

theorem eq' (e : aut n (f ∘ S.toCl) (sc W) (kap 𝔣 a) = kap 𝔣 b) : φ a = b := h.eq (by rw [e, sub_self]; exact zero_mem _)

theorem w : φ (.X 𝔣.w) = .X 𝔣.w := h.eq' (by rw [kap_X, 𝔣.var_w]; exact h.adm.w _)

theorem δ (v : WildPrime F) (g : Dec v.1) (i) : φ (𝔣.y.δ i (S.loc v.1.place g.1)) = algebraMap ℤ_[p] _ (f (S.toCl g)) * (𝔣.y.δ i (S.loc v.1.place g.1)).1 := h.eq <| by
  have := sub_mem (h.adm.rel₀ (sc W) (kap_δ 𝔣 v g i)) (Ideal.mul_mem_left _ (algebraMap _ _ (sc W (f (S.toCl g)))) (kap_δ 𝔣 v g i))
  rwa [map_sub, h.adm.δ, mul_sub, sub_sub_sub_cancel_right, ← kap_sc 𝔣, ← map_mul] at this

theorem s (v i) : φ (𝔣.y.s v i) = algebraMap ℤ_[p] _ (f (S.toCl (frob v.1.1))) ^ (i.1 + 1) * 𝔣.y.s v i := h.eq' <| by
  simp only [map_mul, map_pow, kap_s, kap_sc, map_neg, map_one, h.adm.rev]; exact mul_left_comm ..

theorem η (v) : (1 + poly (φ ∘ 𝔣.y.η v)).comp (C (algebraMap ℤ_[p] _ (f (S.toCl (frob v.1.1)))) * (X + 1) - 1) =
    C (algebraMap ℤ_[p] _ (f (S.toCl (tau v.1.1)))) * (1 + poly (𝔣.y.η v)) := by
  have k {A : Type} [CommRing A] {P Q : A[X]} {c c' t : A} (i : c * c' = 1) (e : P = mv c' t Q) : P.comp (C c * (X + 1) - 1) = C t * Q := by
    have := congrArg (mv c 1) e
    rw [mv_mv, i] at this
    simpa [mv] using this
  have m {A B : Type} [CommRing A] [CommRing B] (g : A →+* B) (x : Fin (n + 1) → A) : (1 + poly x).map g = 1 + poly (g ∘ x) := by simp [poly_map]
  refine k (s_inv _ _) ((m φ.toRingHom _).symm.trans (Polynomial.ext fun j => (coeff_map _ _).trans (h.eq' ?_)))
  rw [← coeff_map, ← coeff_map, mv_map, m, kap_sc, kap_sc, show kap 𝔣 ∘ 𝔣.y.η v = _ from funext (kap_η 𝔣 v)]
  refine (coeff_map (aut n (f ∘ S.toCl) (sc W)).toRingHom _).symm.trans (congrArg (coeff · j) ((m _ _).trans ?_))
  exact congr(1 + poly ($(h.adm.map (n := n) (sc W)).η ⟨v.1.1, v.2⟩)).trans (twist_η ..)

end ArtinAllFields.EF.RankInduction₂.HeckeTwists.Res
