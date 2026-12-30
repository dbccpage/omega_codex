import Gln.ArtinConjecture.AllFields.BaseChange.SelmerClasses.Main
import Gln.ArtinConjecture.AllFields.BaseChange.Towers.ZetaChangeOfLevel
import Gln.ArtinConjecture.AllFields.BaseChange.Towers.UnitsKummerClasses
import Gln.ArtinConjecture.AllFields.Monodromy.InitialPointLemmas

set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace ArtinAllFieldsProofs.KummerDualityUnramified
open ArtinSoluble Iwasawa ArtinAllFields ArtinAllFields.Fld ArtinAllFields.BaseChange₃ TrivSqZeroExt
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F F' : Fld E} {S : F.Lev} {K : Type} [Field K] [CharP K p]

theorem q_cast_zero (F : Fld E) : (F.q : K) = 0 := by
  obtain ⟨n, hn, e⟩ := F.q_spec
  rw [e, Nat.cast_pow, CharP.cast_eq_zero, zero_pow hn.ne']

def dualPt [PComplete p K] (π : Pt ℤ_[p] S.LevelClassGroup K) : Pt ℤ_[p] S.LevelClassGroup (DualNumber K) where
  toFun μ := inl (π μ) + inr (S.int (π.taylor μ) F.dε)
  map_zero' := by
    have : S.int (0 : Iwasawa K S.LevelClassGroup) F.dε = 0 := moment_zero_left Lev.isFn_dε.continuous
    ext <;> simp [this]
  map_one' := by
    have h := Lev.int_dε_mul (S := S) (1 : Iwasawa K S.LevelClassGroup) 1
    simp only [mul_one, map_one, q_cast_zero, zero_mul, add_zero, one_mul] at h
    have : S.int (1 : Iwasawa K S.LevelClassGroup) F.dε = 0 := left_eq_add.1 h
    ext <;> simp [this]
  map_add' a b := by
    have : S.int (π.taylor a + π.taylor b) F.dε = S.int (π.taylor a) F.dε + S.int (π.taylor b) F.dε :=
      moment_add_left _ _ Lev.isFn_dε.continuous
    ext <;> simp [this]
  map_mul' a b := by
    ext
    · simp
    · simp [Lev.int_dε_mul, q_cast_zero]; ring

variable [PComplete p K] (π : Pt ℤ_[p] S.LevelClassGroup K)
@[simp] theorem fst_dualPt (μ) : (dualPt π μ).fst = π μ := by simp [dualPt]
@[simp] theorem snd_dualPt (μ) : (dualPt π μ).snd = S.int (π.taylor μ) F.dε := by simp [dualPt]

theorem snd_dualPt_zetaMul {f : F.G → ℤ_[p]} (hf : S.IsFn f) :
    (dualPt π (S.zetaMul f)).snd = π (S.zetaMul (F.dε * f)) := by
  rw [snd_dualPt, Lev.apply_zetaMul (Lev.isFn_dε.mul hf) π, mul_comm F.dε f]
  exact moment_moment_taylor₂ _ hf.continuous Lev.isFn_dε.continuous π

theorem padicIntHom_p_dvd {a b : S.Λ} {J : Ideal S.Λ} (hp : (p : S.Λ) ∈ J) (h : (p : S.Λ) ∣ a - b) : a - b ∈ J :=
  J.mem_of_dvd h hp

theorem dzeta_bar {R : Type} [CommRing R] [CharP R p] (x : S.Λ →+* R) {η : F.G → ℤ_[p]} (hη : η ∈ S.homs ℤ_[p]) :
    x (S.zetaDifferential (bar η)) = x (S.zetaMul η) := by
  rw [← sub_eq_zero, ← map_sub]
  obtain ⟨c, hc⟩ := Lev.der_toZMod ((Pt.univ ℤ_[p] S.LevelClassGroup).taylor S.zeta) hη
  refine (congrArg x hc).trans ?_
  rw [map_mul, map_natCast, CharP.cast_eq_zero, zero_mul]

theorem snd_dualPt_norm (le : F' ≤ F) (hd : F'.dε = F.dε ∘ Fld.res le) (μ) :
    (dualPt π (BaseChange₃.norm S le μ)).snd = (dualPt (π.comp (BaseChange₃.norm S le) : Pt ℤ_[p] (S.above le).LevelClassGroup K) μ).snd := by
  rw [snd_dualPt, snd_dualPt]
  let φ : (S.above le).LevelClassGroup →ₜ* S.LevelClassGroup := Cl.map (K := F.G) (L := F'.G) le le_rfl
  have h : π.taylor (push ℤ_[p] φ μ) = push K φ ((π.pull φ).taylor μ) := by
    exact RingHom.congr_fun (π.taylor_pull φ) μ
  rw [show BaseChange₃.norm S le μ = push ℤ_[p] φ μ from rfl, h]
  obtain ⟨c, hc⟩ := Lev.isFn_dε (S := S)
  have e : c ∘ S.toCl ∘ Fld.res le = (c ∘ φ) ∘ (S.above le).toCl := funext fun g => congrArg c (by
    refine (cl_coe _).symm.trans ?_
    refine Eq.trans ?_ (congrArg φ (cl_coe (g : F'.G)))
    exact (Cl.map_cl _ _ g.2).symm)
  rw [hd, hc, Lev.int_comp, moment_push c.continuous, Function.comp_assoc, e, Lev.int_comp]
  rfl

theorem centre_dualPt : (dualPt π).centre = RingHom.ker π := by
  ext μ
  simp [Pt.centre, TrivSqZeroExt.isUnit_iff_isUnit_fst]

theorem charP_of_p_mem {A : Type} [CommRing A] {J : Ideal A} [J.IsPrime] (hp : (p : A) ∈ J) :
    CharP (FractionRing (A ⧸ J)) p :=
  (CharP.charP_iff_prime_eq_zero Fact.out).2 (by
    rw [← map_natCast (algebraMap (A ⧸ J) (FractionRing (A ⧸ J))), ← map_natCast (Ideal.Quotient.mk J),
      Ideal.Quotient.eq_zero_iff_mem.2 hp, map_zero])

theorem smooth_transfer {𝔭 : Ideal S.Λ} (le : F' ≤ F) (hd : F'.dε = F.dε ∘ Fld.res le) (hS : S.HasSplitArtinAndInjectiveUnits) (hS' : (S.above le).HasSplitArtinAndInjectiveUnits)
    (h0 : S.IsZero 𝔭) (h1 : S.zeta' ∈ 𝔭) (hs : IsSimple S 𝔭) (hs' : IsSimple _ (𝔭.comap (BaseChange₃.norm S le)))
    {𝓔 : Set (F.G → ℤ_[p])} {𝓔' : Set (F'.G → ℤ_[p])} (h : SmoothOn S 𝔭 𝓔)
    (hl : ∀ η ∈ 𝓔, η ∈ S.homs ℤ_[p] ∧ ∃ η' ∈ 𝓔', η' ∈ (S.above le).homs ℤ_[p] ∧
      ∃ a ∈ (S.above le).U, (S.above le).kummerClass a = bar η' ∧ S.kummerClass ((S.above le).mapH S le a) = bar η) :
    SmoothOn (S.above le) (𝔭.comap (BaseChange₃.norm S le)) 𝓔' := by
  have := h0.prime
  let Ω := FractionRing (S.Λ ⧸ 𝔭)
  have : CharP Ω p := charP_of_p_mem h0.p_mem
  have : PComplete p Ω := .of_isNilpotent ⟨1, by rw [pow_one]; exact CharP.cast_eq_zero Ω p⟩
  let π : Pt ℤ_[p] S.LevelClassGroup Ω := (algebraMap (S.Λ ⧸ 𝔭) Ω).comp (Ideal.Quotient.mk 𝔭)
  have hπ : ∀ μ, π μ = 0 ↔ μ ∈ 𝔭 := fun μ => by
    simp [π, Ideal.Quotient.eq_zero_iff_mem]
  have hc : (dualPt π).centre = 𝔭 := by rw [centre_dualPt]; ext μ; exact hπ μ
  have : CharP (DualNumber Ω) p := charP_of_injective_algebraMap (R := Ω) (fun a b e => by simpa [TrivSqZeroExt.algebraMap_eq_inl'] using congrArg fst e) p
  have hx : dualPt π S.zeta = 0 := by
    ext
    · simpa using (hπ _).2 h0.zeta_mem
    · rw [snd_dualPt, ← Lev.apply_zetaMul Lev.isFn_dε π]; exact (hπ _).2 h1
  obtain ⟨u, hu⟩ := exists_projection le hS hS' (dualPt π) hx (by rwa [hc]) (by rwa [hc])
  intro a b c H
  obtain ⟨m₀, s₀, e₀⟩ := IsFractionRing.div_surjective (S.Λ ⧸ 𝔭) (u : DualNumber Ω).fst
  obtain ⟨hs₀, e₀⟩ := e₀
  obtain ⟨m₁, s₁, hs₁, e₁⟩ := IsFractionRing.div_surjective (S.Λ ⧸ 𝔭) (u : DualNumber Ω).snd
  obtain ⟨m₀, rfl⟩ := Ideal.Quotient.mk_surjective m₀
  obtain ⟨m₁, rfl⟩ := Ideal.Quotient.mk_surjective m₁
  obtain ⟨s₀, rfl⟩ := Ideal.Quotient.mk_surjective s₀
  obtain ⟨s₁, rfl⟩ := Ideal.Quotient.mk_surjective s₁
  change π m₀ / π s₀ = _ at e₀
  change π m₁ / π s₁ = _ at e₁
  have n₀ : π s₀ ≠ 0 := fun h => nonZeroDivisors.ne_zero hs₀ (Ideal.Quotient.eq_zero_iff_mem.2 ((hπ _).1 h))
  have n₁ : π s₁ ≠ 0 := fun h => nonZeroDivisors.ne_zero hs₁ (Ideal.Quotient.eq_zero_iff_mem.2 ((hπ _).1 h))
  have nu : (u : DualNumber Ω).fst ≠ 0 := (TrivSqZeroExt.isUnit_iff_isUnit_fst.1 u.isUnit).ne_zero
  rw [div_eq_iff n₀] at e₀
  rw [div_eq_iff n₁] at e₁
  set A := BaseChange₃.norm S le a with hA
  set B := BaseChange₃.norm S le b with hB
  set C := BaseChange₃.norm S le c with hC
  obtain ⟨ha, hb⟩ := h (A * m₀ * s₁ + B * m₁ * s₀) (B * m₀ * s₁) (C * s₀ * s₁) fun η hη => by
    obtain ⟨hη, η', hη', h', x, hxU, hk, hk'⟩ := hl η hη
    obtain ⟨n, hn⟩ := H η' hη'
    refine ⟨n, (hπ _).1 ?_⟩
    have hn0 := (hπ _).2 (Ideal.mem_comap.1 hn)
    simp only [map_add, map_mul, map_intCast, ← hA, ← hB, ← hC] at hn0
    have key := hu x hxU
    rw [hk, hk', dzeta_bar (dualPt π) hη] at key
    have key2 : dualPt π (BaseChange₃.norm S le ((S.above le).zetaMul η')) = u * dualPt π (S.zetaMul η) := by
      rw [← key]; exact (dzeta_bar ((dualPt π).comp (BaseChange₃.norm S le)) h').symm
    have k0 := congrArg fst key2
    have k1 := congrArg snd key2
    rw [fst_dualPt, fst_mul, fst_dualPt] at k0
    rw [snd_dualPt_norm π le hd, snd_dualPt_zetaMul _ (Lev.isFn_of_mem h'), DualNumber.snd_mul, fst_dualPt,
      snd_dualPt_zetaMul _ (Lev.isFn_of_mem hη), RingHom.comp_apply] at k1
    simp only [map_add, map_mul, map_intCast]
    rw [k0, k1] at hn0
    rw [e₀, e₁]
    linear_combination π s₀ * π s₁ * hn0
  have hb' : B ∈ 𝔭 := by
    refine (h0.prime.mem_or_mem ((h0.prime.mem_or_mem hb).resolve_right fun m => n₁ ((hπ _).2 m))).resolve_right fun m => ?_
    exact nu ((mul_eq_zero.1 (e₀.symm.trans ((hπ _).2 m))).resolve_right n₀)
  refine ⟨?_, hb'⟩
  have ha' : A * m₀ * s₁ ∈ 𝔭 := (Ideal.add_mem_iff_left _ (Ideal.mul_mem_right _ _ (Ideal.mul_mem_right _ _ hb'))).1 ha
  rcases h0.prime.mem_or_mem ha' with h | h
  · exact (h0.prime.mem_or_mem h).resolve_right fun m => nu ((mul_eq_zero.1 (e₀.symm.trans ((hπ _).2 m))).resolve_right n₀)
  · exact absurd ((hπ _).2 h) n₁

end ArtinAllFieldsProofs.KummerDualityUnramified
