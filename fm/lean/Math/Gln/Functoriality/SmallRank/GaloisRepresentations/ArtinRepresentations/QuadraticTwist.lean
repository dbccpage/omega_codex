import Gln.Functoriality.SmallRank.GaloisRepresentations.ArtinRepresentations.LocalParameters
import Gln.Functoriality.SmallRank.ClassFieldTheory.HeckeCharacters.GaloisCharacters
import Gln.Functoriality.SmallRank.AutomorphicForms.SymmetricPowerDeduction.GaloisBrauerInduction
open scoped Matrix Classical Pointwise NumberField
open CharactersWithLocalConditions AutomorphyLiftingStatement SymmetricPowerDeduction SymmetricPowerDeduction.Loc SymmetricPowerDeduction.AutomorphicData NumberField WeilDeligneTheory Filter Topology
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace AutomorphicRepresentationsGL.ArtinLocalParameters₂
variable {F K : TotallyRealSubfield} {n : ℕ}

lemma nss {A : Type} [NormedRing A] [NormedAlgebra ℂ A] {a : A} (h : ∀ k : ℕ, ‖a ^ k - 1‖ ≤ 1 / 2) : a = 1 := by
  have key : ∀ m k : ℕ, ‖a ^ k - 1‖ ≤ (2 / 3) ^ m := fun m => by
    induction m with
    | zero => exact fun k => (h k).trans (by norm_num)
    | succ m ih =>
      intro k
      have e : (2 : ℂ) • (a ^ k - 1) = (a ^ (k + k) - 1) - (a ^ k - 1) * (a ^ k - 1) := by
        rw [pow_add, two_smul]; noncomm_ring
      have h1 := norm_sub_le (a ^ (k + k) - 1) ((a ^ k - 1) * (a ^ k - 1))
      rw [← e, norm_smul] at h1
      have h2 := (norm_mul_le (a ^ k - 1) (a ^ k - 1)).trans (mul_le_mul_of_nonneg_right (h k) (norm_nonneg _))
      have := ih (k + k)
      simp only [Complex.norm_ofNat] at h1
      rw [pow_succ]; linarith
  have := ge_of_tendsto' (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (2 / 3 : ℝ)) (by norm_num) (by norm_num))
    fun m => key m 1
  rwa [pow_one, norm_le_zero_iff, sub_eq_zero] at this

open scoped Matrix.Norms.Operator in
lemma open_ker {ρ : GG F →* WeilDeligneTheory.Mat n ℂ} (h : Continuous ρ) : ∃ M : Fld, FiniteDimensional ℚ M ∧ IsTrivialOnGaloisGroup ρ M := by
  have := F.fd
  have c : ContinuousOn (subgroupExtendByZero₃ ρ) (GG F) := continuousOn_iff_continuous_domRestrict.2 (by
    convert h using 1; funext g; exact subgroupExtendByZero_coe _ g)
  obtain ⟨M, a, -, -, d⟩ := exists_small c (s := Metric.closedBall 1 (1 / 2)) (by
    rw [show subgroupExtendByZero₃ ρ 1 = 1 from (subgroupExtendByZero_coe _ (1 : GG F)).trans (map_one ρ)]
    exact Metric.closedBall_mem_nhds _ (by norm_num)) F.K
  refine ⟨M, a, fun g hg => nss fun k => ?_⟩
  have := d _ (g ^ k).2 (pow_mem hg k)
  rwa [subgroupExtendByZero_coe, map_pow, mem_closedBall_iff_norm] at this

lemma exists_eta (F : TotallyRealSubfield) (j : TotallyRealFieldInfinitePlace F → Bool) : ∃ (η : GG F →* ℂˣ) (M : Fld), FiniteDimensional ℚ M ∧
    (∀ g : GG F, g.1 ∈ CharactersWithLocalConditions.Gal M → η g = 1) ∧ (∀ g, η g * η g = 1) ∧
    ∀ v (c : GG F), IsConjAt F.K v c → (η c : ℂ) = (-1) ^ (j v).toNat := by
  have o : IsOpen {x : (RP F.K → ℝ) × (CP F.K → ℂ) | ∀ w, 0 < x.1 w * if j w.1 then -1 else 1} := by
    simp only [Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun w => isOpen_lt continuous_const (by fun_prop)
  obtain ⟨a, ha⟩ := dense_inf.exists_mem_open o
    ⟨(fun w => if j w.1 then -1 else 1, 1), fun w => by cases hj : j w.1 <;> simp [hj]⟩
  have a0 : a ≠ 0 := by
    rintro rfl
    obtain ⟨w⟩ : Nonempty (TotallyRealFieldInfinitePlace F) := inferInstance
    simpa using ha ⟨w, F.tr.isReal w⟩
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq (a : Qb) two_pos
  have r0 : r ≠ 0 := by rintro rfl; exact a0 (Subtype.ext (by simpa using hr.symm))
  obtain ⟨θ, hθ⟩ := kummerB (GG F) r r0 fun g hg => by rw [hr]; exact mem_Gal.1 hg _ a.2
  refine ⟨θ, _, fd_adjoin r, fun g hg => ?_, fun g => ?_, ?_⟩
  · refine ((hθ g).resolve_right fun e => r0 ?_).1
    linear_combination (1 / 2 : Qb) * ((mem_Gal_adjoin.1 hg).symm.trans e.2)
  · rcases hθ g with e | e <;> simp [e.1]
  rintro v c ⟨φ, c1, c3⟩
  let w : RP F.K := ⟨v, F.tr.isReal v⟩
  have c2 : φ.comp (algebraMap F.K Qb) = v.embedding := by
    have := InfinitePlace.mk_eq_iff.1 (c1.trans v.mk_embedding.symm)
    rwa [emb_real, or_self] at this
  have e : φ r ^ 2 = reE w a := by
    rw [← map_pow, hr]
    exact (RingHom.congr_fun c2 a).trans (InfinitePlace.embedding_of_isReal_apply w.2 a).symm
  have n := Complex.mul_conj (φ r)
  have p := Complex.normSq_nonneg (φ r)
  have q : 0 < reE w a * if j v then -1 else 1 := ha w
  rw [← c3] at n
  rcases hθ c with ⟨u, s⟩ | ⟨u, s⟩ <;> rw [s] at n <;> rw [u]
  · have : reE w a = Complex.normSq (φ r) := Complex.ofReal_injective (by rw [← e, ← n, sq])
    cases hj : j v
    · simp
    · simp [hj] at q; linarith
  · have : -reE w a = Complex.normSq (φ r) := Complex.ofReal_injective (by
      rw [Complex.ofReal_neg, ← e, ← n, map_neg]; ring)
    cases hj : j v
    · simp [hj] at q; linarith
    · simp

lemma tr_of (F : TotallyRealSubfield) {L : Fld} (h : ∀ v (c : GG F), IsConjAt F.K v c → c.1 ∈ CharactersWithLocalConditions.Gal L) : IsTotallyReal L :=
  ⟨fun w => by
    obtain ⟨c, φ, -, h2, h3⟩ := conj_ex L w
    have cF : c ∈ GG F := by
      have := conj_mem h3 F 1
      rwa [inv_one, one_mul, mul_one] at this
    have := h (InfinitePlace.mk (φ.comp (algebraMap F.K Qb))) ⟨c, cF⟩ ⟨φ, rfl, h3⟩
    refine InfinitePlace.isReal_iff.2 (RingHom.ext fun x => ?_)
    rw [ComplexEmbedding.conjugate_coe_eq, ← h2, ← h3, mem_Gal.1 this _ x.2]⟩
lemma ker_fld {ρ : GG F →* WeilDeligneTheory.Mat n ℂ} {M : Fld} (hM : FiniteDimensional ℚ M) (h : IsTrivialOnGaloisGroup ρ M) :
    ∃ L : Fld, FiniteDimensional ℚ L ∧ CharactersWithLocalConditions.Gal L ≤ GG F ∧ ∀ g : GG F, g.1 ∈ CharactersWithLocalConditions.Gal L ↔ ρ g = 1 := by
  obtain ⟨N, hN, -, l1, l2⟩ := exists_normal_gal_le_gal hM F.fd
  obtain ⟨L, fd, e⟩ := fld_of_sub (ρ.ker.map (GG F).subtype) hN
    fun g hg => ⟨⟨g, l2 hg⟩, h _ (l1 hg), rfl⟩
  refine ⟨L, fd, e.le.trans (Subgroup.map_subtype_le _), fun g => ?_⟩
  rw [e]; exact ⟨fun ⟨a, b, c⟩ => (Subtype.ext c : a = g) ▸ b, fun a => ⟨g, a, rfl⟩⟩
lemma ker_nm' {Γ A : Type} [Group Γ] [Monoid A] {H N : Subgroup Γ} (χ : H →* A)
    (hχ : ∀ g : H, (g : Γ) ∈ N ↔ χ g = 1) (le : N ≤ H) : ∀ g ∈ H, ∀ n ∈ N, g * n * g⁻¹ ∈ N := fun g hg n hn =>
  (hχ (⟨g, hg⟩ * ⟨n, le hn⟩ * ⟨g, hg⟩⁻¹)).2 (by
    rw [map_mul, map_mul, (hχ ⟨n, le hn⟩).1 hn, mul_one, ← map_mul, mul_inv_cancel, map_one])
lemma exists_L {ρ : GG F →* WeilDeligneTheory.Mat n ℂ} {M : Fld} (hM : FiniteDimensional ℚ M) (h : IsTrivialOnGaloisGroup ρ M)
    (hc : ∀ v (c : GG F), IsConjAt F.K v c → ρ c = 1) : ∃ L : TotallyRealSubfield, SymmetricPowerDeduction.Gal F L ∧ IsTrivialOnGaloisGroup ρ L.K := by
  obtain ⟨L, fd, le, m⟩ := ker_fld hM h
  let L' : TotallyRealSubfield := ⟨L, fd, tr_of F fun v c a => (m c).2 (hc v c a)⟩
  exact ⟨L', ⟨GlobalParameters₂.le_of_absoluteGaloisSubgroup_le (E := L') le, ker_nm' ρ m le⟩, fun g => (m g).1⟩

theorem exists_hecke_of_finite_order_character (C : CFT) (BF : T.LocalComponentsAdmissible) (BI : T.LocInf) (H : LocalLanglandsGL) {χ : GG K →* ℂˣ} {M : Fld}
    (fd : FiniteDimensional ℚ M) (h : ∀ g : GG K, g.1 ∈ CharactersWithLocalConditions.Gal M → χ g = 1) :
    ∃ π : UC K.K, π.1.1 = 1 ∧ UC.par π = artinLocalParameters K (characterExtendByZero₃ χ) := by
  have hc := cont_fin (k := K.K) (χ := χ) fd h
  obtain ⟨η, a⟩ := exists_artin_heckeCharacter C hc
  obtain ⟨r, r0, hr⟩ := finOrd (k := K.K) (χ := χ) fd h
  have u : η.cusp.Unitary := η.unitary_of ((pow_eq_one_iff_of_nonneg (norm_nonneg _) r0.ne').1 (by
    rw [← norm_pow, ← Units.val_pow_eq_pow_val, a.pow hc r hr]; simp))
  refine ⟨⟨⟨1, η.cusp⟩, one_pos, u⟩, rfl, funext fun v => ?_⟩
  rcases v with v | w
  · exact (η.par_cusp BF H (pt K v)).trans (a.loc C hc v _ (pt K v).max (pt K v).ov)
  obtain ⟨r1, r2⟩ := a.re C hc ⟨w, K.tr.isReal w⟩
  have r1 := r1 (cj K w) (isConjAt_chosen_conjugation w)
  obtain ⟨e, he⟩ : ∃ e : Bool, (χ (cj K w) : ℂ) = (-1) ^ e.toNat := by
    rcases mul_self_eq_one_iff.1 (show (χ (cj K w) : ℂ) * χ (cj K w) = 1 by
      rw [← Units.val_mul, ← map_mul, show cj K w * cj K w = 1 from Subtype.ext (WeilDeligneTheory.F.conj_sq (isConjAt_chosen_conjugation w))]
      simp) with q | q
    exacts [⟨false, by simpa using q⟩, ⟨true, by simpa using q⟩]
  have e1 : characterExtendByZero₃ χ = ch (twR ((Units.coeHom ℂ).comp χ) (1 : GG K →* WeilDeligneTheory.Mat 1 ℂ)) := by
    unfold characterExtendByZero₃ ch; congr 1; funext g; simp [twistRep_apply₅]
  rw [e1, fam_real _ w e (by simp [twistRep_apply₅, he])]
  refine η.parR_cusp BI _ e 0 0 fun y => ?_
  rcases y.ne_zero.lt_or_gt with h | h
  · rw [show y = -1 * -y by simp, map_mul, r1, r2 _ (by simpa using h), mul_one]
    refine he.trans ?_
    simp [chR, sign_neg h]
  · simp [r2 y h, chR, sign_pos h]
end AutomorphicRepresentationsGL.ArtinLocalParameters₂
