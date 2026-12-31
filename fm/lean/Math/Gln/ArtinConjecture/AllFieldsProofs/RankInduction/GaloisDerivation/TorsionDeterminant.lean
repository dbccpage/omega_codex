import Gln.ArtinConjecture.AllFields.GaloisPoints.LocalGenerators
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Cochains.ContinuousCocycles
import Gln.ArtinConjecture.SolubleLayers.Algebra.CompleteLocalRings.Defs
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ArtinAllFieldsProofs.GaloisDeformationChart
open ArtinSoluble ArtinSoluble.CA IsLocalRing ArtinAllFields ArtinAllFields.Gal


private theorem det_sub_one_mem {R : Type*} [CommRing R] {m : Type*} [Fintype m] [DecidableEq m] (J : Ideal R)
    (M : Matrix m m R) (h : ∀ i k, (M - 1) i k ∈ J) : M.det - 1 ∈ J := by
  rw [← Ideal.Quotient.eq, RingHom.map_det, map_one]
  have e : (Ideal.Quotient.mk J).mapMatrix M = 1 := by
    ext i k
    have := Ideal.Quotient.eq.2 (show M i k - (1 : Matrix m m R) i k ∈ J from by simpa using h i k)
    simpa [Matrix.one_apply, apply_ite (Ideal.Quotient.mk J)] using this
  rw [e, Matrix.det_one]

private def bothIn {K : Type} [CommRing K] (I : Ideal K) : Ideal (DualNumber K) where
  carrier := {a | a.fst ∈ I ∧ a.snd ∈ I}
  add_mem' {a b} ha hb := ⟨by simpa using I.add_mem ha.1 hb.1, by simpa using I.add_mem ha.2 hb.2⟩
  zero_mem' := ⟨by simp, by simp⟩
  smul_mem' c a ha := ⟨by simpa using I.mul_mem_left c.fst ha.1, by
    simpa using I.add_mem (I.mul_mem_left c.fst ha.2) (I.mul_mem_left c.snd ha.1)⟩

private theorem pow_p_step {K : Type} [CommRing K] [IsLocalRing K] {p : ℕ} (hp : (p : K) ∈ maximalIdeal K)
    {a : DualNumber K} (ha : a.fst - 1 ∈ maximalIdeal K) :
    ∀ k : ℕ, (a ^ p ^ k).fst - 1 ∈ maximalIdeal K ^ (k + 1) ∧ (a ^ p ^ k).snd ∈ maximalIdeal K ^ k
  | 0 => by simpa using ha
  | k + 1 => by
    obtain ⟨h1, h2⟩ := pow_p_step hp ha k
    rw [pow_succ p k, pow_mul]
    generalize a ^ p ^ k = b at h1 h2
    have hb : b.fst - 1 ∈ maximalIdeal K := Ideal.pow_le_self (Nat.succ_ne_zero k) h1
    refine ⟨?_, ?_⟩
    · have hs : (∑ i ∈ Finset.range p, b.fst ^ i) ∈ maximalIdeal K := by
        have h : (∑ i ∈ Finset.range p, (b.fst ^ i - 1)) ∈ maximalIdeal K :=
          Ideal.sum_mem _ fun i _ => Ideal.mem_of_dvd _ (sub_one_dvd_pow_sub_one b.fst i) hb
        simpa [Finset.sum_sub_distrib] using add_mem h hp
      rw [TrivSqZeroExt.fst_pow, ← geom_sum_mul, pow_succ' (maximalIdeal K) (k + 1)]
      exact Ideal.mul_mem_mul hs h1
    · rw [TrivSqZeroExt.snd_pow, nsmul_eq_mul, smul_eq_mul, pow_succ' (maximalIdeal K) k]
      exact Ideal.mul_mem_mul hp (Ideal.mul_mem_left _ _ h2)

theorem det_eq_one_of_tors {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {n : ℕ}
    {K : Type} [CommRing K] [IsDomain K] [CharZero K] [IsCNL K] (hp : (p : K) ∈ maximalIdeal K)
    (ρ : F.G →* Matrix (Fin (n + 1)) (Fin (n + 1)) (DualNumber K))
    (res : ∀ g i k, ((ρ g - 1) i k).fst ∈ maximalIdeal K)
    (cont : ∀ i k, IsCont K fun g : F.G => ρ g i k)
    {v : F.Prime} (g : Dec v) (hg : (g : F.G) ∈ Tors v) (h0 : ((ρ g).map TrivSqZeroExt.fst).det = 1) :
    (ρ g).det = 1 := by
  let x : v.D := ⟨((g : F.G) : 𝔾 p), hg.1, (g : F.G).2⟩
  let ι : v.D →* F.G := Subgroup.inclusion inf_le_right
  let d : v.D →* DualNumber K := Matrix.detMonoidHom.comp (ρ.comp ι)
  have hres : ∀ y, (d y).fst - 1 ∈ maximalIdeal K := fun y => by
    have h := det_sub_one_mem ((maximalIdeal K).comap (TrivSqZeroExt.fstHom K K K)) (ρ (ι y))
      fun i k => res (ι y) i k
    simpa [d] using h
  have hfst : (d x).fst = 1 := by
    rw [← h0]
    exact RingHom.map_det (TrivSqZeroExt.fstHom K K K).toRingHom (ρ g)
  obtain ⟨m, hm, hxm⟩ := isOfFinOrder_iff_pow_eq_one.1 hg.2
  have hxk : x ^ m ∈ clKer v.D Set.univ := by
    have e : cl v.D Set.univ (g : 𝔾 p) = toCl v.D Set.univ x := dif_pos (show (g : 𝔾 p) ∈ v.D from x.2)
    rw [e, ← map_pow] at hxm
    exact (QuotientGroup.eq_one_iff _).1 hxm
  have hall : ∀ N : ℕ, (m : K) * (d x).snd ∈ maximalIdeal K ^ N := by
    intro N
    let J := bothIn (maximalIdeal K ^ N)
    let φ : v.D →* (DualNumber K ⧸ J)ˣ := MonoidHom.toHomUnits ((Ideal.Quotient.mk J).toMonoidHom.comp d)
    have mem : ∀ y, y ∈ φ.ker ↔ d y - 1 ∈ J := fun y => by
      rw [MonoidHom.mem_ker, ← Units.val_inj, ← Ideal.Quotient.eq, map_one]
      rfl
    have hopen : IsOpen (φ.ker : Set v.D) := by
      refine φ.ker.isOpen_of_mem_nhds (g := 1) ?_
      have hc : Continuous ι := continuous_inclusion inf_le_right
      have hev : ∀ᶠ y in nhds (1 : v.D), ∀ i k, (ρ (ι y) - 1) i k ∈ J := by
        refine Filter.eventually_all.2 fun i => Filter.eventually_all.2 fun k => ?_
        obtain ⟨M, -, -, hM⟩ := cont i k
        have h := (hc.tendsto 1).eventually (hM N (ι 1))
        filter_upwards [h] with y hy
        rw [map_one ι, map_one ρ, IsLocalRing.ringJacobson_eq_maximalIdeal] at hy
        change (ρ (ι y) i k - (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) (DualNumber K)) i k) ∈ J
        refine Submodule.smul_induction_on (p := fun z => z ∈ J) hy (fun r hr z _ => ?_) fun a b ha hb => J.add_mem ha hb
        exact ⟨by simpa using Ideal.mul_mem_right z.fst _ hr, by simpa using Ideal.mul_mem_right z.snd _ hr⟩
      filter_upwards [hev] with y hy
      exact (mem y).2 (det_sub_one_mem J _ hy)
    have h := Subgroup.mem_sInf.1 hxk φ.ker ⟨hopen, Abelianization.commutator_subset_ker φ, ⟨N, fun y => ?_⟩,
      fun w hw => absurd (Set.mem_univ w) hw⟩
    · have h2 := ((mem _).1 h).2
      simpa [map_pow, TrivSqZeroExt.snd_pow, hfst, nsmul_eq_mul] using h2
    · rw [mem, map_pow]
      obtain ⟨a, b⟩ := pow_p_step hp (hres y) N
      exact ⟨by simpa using Ideal.pow_le_pow_right (Nat.le_succ N) a, by simpa using b⟩
  have hz : (m : K) * (d x).snd = 0 :=
    IsHausdorff.haus (inferInstance : IsHausdorff (maximalIdeal K) K) _ fun N => by
      rw [SModEq.zero, smul_eq_mul, Ideal.mul_top]
      exact hall N
  have hs : (d x).snd = 0 := (mul_eq_zero.1 hz).resolve_left (Nat.cast_ne_zero.2 hm.ne')
  show d x = 1
  exact TrivSqZeroExt.ext (by simpa using hfst) (by simpa using hs)

end ArtinAllFieldsProofs.GaloisDeformationChart
