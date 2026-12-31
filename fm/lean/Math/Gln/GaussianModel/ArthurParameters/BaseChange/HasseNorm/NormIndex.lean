import Gln.GaussianModel.Foundations.ArtinReciprocity.ProductOfPrimes
import Gln.GaussianModel.Foundations.ArtinReciprocity.FirstInequality

noncomputable section
namespace ArthurParameters.Change.Fields
open GaussianFoundations.Artin

section
open Subgroup
variable {G M P : Type*} [Group G] [Fintype G] [CommGroup M] [CommGroup P] [MulDistribMulAction G M] [MulDistribMulAction G P] (σ : G) {W : Subgroup M}
  {d : M →* P} (hd : ∀ (g : G) x, d (g • x) = g • d x)
include hd

theorem ambiguous_norms {D : Subgroup P} (sW : Stable G W) (sD : Stable G D) (le : W.map d ≤ D) (fin : (W.map d).relIndex D ≠ 0)
    (h90 : W ⊓ (nrm G).ker ≤ W.map (dif σ)) (hE : h1 σ (W ⊓ d.ker) = h0 σ (W ⊓ d.ker) ∧ h0 σ (W ⊓ d.ker) ≠ 0) :
    (W.map (nrm G) ⊓ d.ker).relIndex (W ⊓ d.ker ⊓ (dif σ).ker) * ((W.map d).map (nrm G)).relIndex ((W ⊓ (dif σ).ker).map d ⊓ D.map (nrm G)) ∣
      ((W ⊓ (dif σ).ker).map d ⊔ D.map (nrm G)).relIndex (D ⊓ (dif σ).ker) := by
  have snake (f : M →* M) (f' : P →* P) (c : ∀ x, d (f x) = f' (d x)) :
      ((W ⊓ f.ker).map d).relIndex (W.map d ⊓ f'.ker) = ((W ⊓ d.ker).map f).relIndex (W.map f ⊓ d.ker) := by
    have a : W.map d ⊓ f'.ker = (W ⊓ (d.comp f).ker).map d := by ext; simp; grind
    have b : W.map f ⊓ d.ker = (W ⊓ (d.comp f).ker).map f := by ext; simp; grind
    rw [a, b, ← relIndex_comap, ← relIndex_comap, comap_map_eq, comap_map_eq, ← inf_relIndex_right, ← inf_assoc,
      sup_inf_assoc_of_le _ inf_le_left, ← inf_relIndex_right (_ ⊔ _), ← inf_assoc (_ ⊔ _),
      sup_inf_assoc_of_le (z := W) _ inf_le_left, sup_comm, inf_comm d.ker, inf_comm f.ker]
  have sQ : Stable G (W.map d) := by rintro g _ ⟨x, m, rfl⟩; exact ⟨_, sW g x m, hd g x⟩
  have e90 := h90.antisymm (sW.dif_le σ)
  set Q := W.map d
  set R := (W ⊓ (dif σ).ker).map d
  have RQ : R ≤ Q ⊓ (dif σ).ker := by
    rintro _ ⟨x, ⟨m, k : _ = _⟩, rfl⟩; exact ⟨⟨x, m, rfl⟩, by simp [← map_dif σ hd, k]⟩
  have QD := inf_le_inf_right (dif σ).ker le
  have s1 : R.relIndex (Q ⊓ (dif σ).ker) = h1 σ (W ⊓ d.ker) := by
    rw [snake _ _ (map_dif σ hd), ← e90, h1, inf_right_comm]
  have s2 : h1 σ Q * (W.map (nrm G) ⊓ d.ker).relIndex (W ⊓ d.ker ⊓ (dif σ).ker) = h0 σ (W ⊓ d.ker) := by
    have : Q.map (dif σ) = (W ⊓ (nrm G).ker).map d := by
      rw [e90, map_map, map_map]; congr 1; ext; simp [map_dif σ hd]
    rw [h1, this, snake _ _ (map_nrm hd)]
    refine relIndex_mul_relIndex _ _ _ ?_ ((inf_le_inf_right _ (sW.nrm_le σ)).trans (inf_right_comm ..).le)
    rintro _ ⟨x, ⟨m, k : _ = _⟩, rfl⟩; exact ⟨⟨x, m, rfl⟩, by simp [map_nrm hd, k]⟩
  have dD : D.map (dif σ) ≤ D := (sD.dif_le σ).trans inf_le_left
  have l1 : Q.map (dif σ) ≤ Q ⊓ D.map (dif σ) := le_inf ((sQ.dif_le σ).trans inf_le_left) (map_mono le)
  have split := relIndex_split (dif σ) le
  set a := (Q ⊓ (dif σ).ker).relIndex (D ⊓ (dif σ).ker)
  have co : (Q ⊔ D.map (dif σ)).relIndex D ∣ a * h1 σ Q := by
    have x := relIndex_mul_relIndex Q _ D le_sup_left (sup_le le dD)
    rw [relIndex_sup_left] at x
    rw [← relIndex_mul_relIndex _ _ _ l1 inf_le_right, inf_relIndex_right] at split
    rw [h1, ← relIndex_mul_relIndex _ _ _ l1 (inf_le_inf_left _ ((sD.dif_le σ).trans inf_le_right)), ← mul_assoc]
    exact (dvd_of_eq (mul_left_cancel₀ (left_ne_zero_of_mul (x ▸ fin)) (by linarith))).mul_right _
  have NR : Q.map (nrm G) ≤ R := by rintro _ ⟨_, ⟨x, m, rfl⟩, rfl⟩; exact ⟨_, sW.nrm_le σ ⟨x, m, rfl⟩, map_nrm hd x⟩
  have nr : (Q.map (nrm G)).relIndex (D.map (nrm G)) ∣ a * h1 σ Q := by
    rw [← relIndex_comap]
    refine (relIndex_dvd_of_le_left _ (sup_le (le_comap_map _ _) ?_)).trans co
    rintro _ ⟨x, m, rfl⟩; rw [mem_comap, nrm_dif]; exact one_mem _
  rw [← relIndex_mul_relIndex _ _ _ (le_inf NR (map_mono le)) inf_le_right, inf_relIndex_right] at nr
  refine (mul_dvd_mul_iff_left (mul_ne_zero (left_ne_zero_of_mul (split ▸ fin)) (left_ne_zero_of_mul (s2 ▸ hE.2)))).1 ?_
  rw [← mul_assoc, mul_assoc a, s2, ← hE.1, ← s1, mul_comm a, relIndex_mul_relIndex _ _ _ RQ QD,
    ← relIndex_mul_relIndex R _ _ le_sup_left (sup_le (RQ.trans QD) (sD.nrm_le σ)), relIndex_sup_left, mul_comm, ← mul_assoc]
  exact mul_dvd_mul_right nr _

end

open NumberField Ideal Cover
open scoped nonZeroDivisors Pointwise IsMulCommutative
variable {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K] [IsGalois F K] [IsCyclic Gal(K/F)]

theorem second_inequality {B : Type} [CommGroup B] {r} {ψ : Ideal (𝓞 F) → B} (h₀ : Ray r ψ) (norm : ∀ 𝔞 : Ideal (𝓞 K), Away r 𝔞 → ψ (relNorm (𝓞 F) 𝔞) = 1) :
    (ψ '' {𝔞 | Away r 𝔞}).ncard ≤ Nat.card Gal(K/F) := by
  obtain ⟨t, pos, f, hf⟩ := exists_isFrob F K
  have h := h₀.mono (dvd_mul_right r t) (mul_pos h₀.one_lt.pos pos)
  have hf : IsFrob (r * t) f := fun P g m w => hf P g m (w.dvd (dvd_mul_left ..))
  have all (b : ψ '' {𝔞 | Away r 𝔞}) : ∃ p, p.IsMaximal ∧ Away (r * t) p ∧ ψ p = b :=
    have ⟨𝔞, w, e⟩ := b.2
    have ⟨p, prime, l, _, k⟩ := h₀.exists_prime w (r * t)
    ⟨p, isMaximal_of_prime prime, Nat.coprime_of_lt_prime h.one_lt.ne_bot l prime, k.trans e⟩
  choose p m w e using all
  obtain ⟨n, card⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.card_pos (α := Gal(K/F))).ne'
  have key (a b) (same : f (p a) = f (p b)) : a.1 * b.1 ^ n = 1 := by
    obtain ⟨q, _, x, y, z⟩ := exists_prime_prod hf h (p := fun i : Option (Fin n) => p (i.elim a fun _ => b)) (fun _ => m _) fun _ => w _
    obtain ⟨Q, _, ⟨rfl⟩⟩ := q.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 K)
    obtain ⟨g, k⟩ := exists_frob F Q
    rw [← hf Q g ‹_› x k, y.trans (c := f (p b) ^ Nat.card Gal(K/F)) (by rw [card]; simp [same, pow_succ']), pow_card_eq_one'] at k
    rw [← relNorm_eq_under k] at x z
    simpa [e] using z.symm.trans (norm _ ((away_relNorm.1 x).dvd (dvd_mul_right ..)))
  exact Nat.card_le_card_of_injective (f <| p ·) fun a b e => Subtype.ext <| mul_right_cancel ((key a b e).trans (key b b rfl).symm)

variable (L : GaussianFoundations.Artin.Level F K) {σ : Gal(K/F)}

theorem index_le (gen : ∀ g, g ∈ Subgroup.zpowers σ) {N} (dvd : N ∣ ((L.W ⊓ (dif σ).ker).map ideal ⊔ L.D.map (nrm Gal(K/F))).relIndex (L.D ⊓ (dif σ).ker)) :
    0 < N ∧ N ≤ Nat.card Gal(K/F) := by
  set T := (L.W ⊓ (dif σ).ker).map ideal ⊔ L.D.map (nrm Gal(K/F))
  let ψ (𝔞 : Ideal (𝓞 F)) := QuotientGroup.mk' T (frac (𝔞.map (algebraMap _ (𝓞 K))))
  have l := L.one_lt_pow
  have h : Ray (L.r ^ 6) ψ := by
    refine ⟨l, fun a b => by simp only [ψ, Ideal.map_mul, frac_mul (a.map.ne_bot l) (b.map.ne_bot l), map_mul], fun d p => ?_⟩
    obtain ⟨w, m, e⟩ := L.exists_invariant σ d p
    exact (QuotientGroup.eq_one_iff _).2 (Subgroup.mem_sup_left ⟨w, m, by rw [map_span, Set.image_singleton]; exact ideal_eq_frac e⟩)
  have one (𝔞 : Ideal (𝓞 K)) (a : Away L.r 𝔞) : ψ (relNorm (𝓞 F) 𝔞) = 1 := (QuotientGroup.eq_one_iff _).2
    (Subgroup.mem_sup_right ⟨_, ⟨𝔞, ⊤, a, away_top, Units.ext (by simp [coe_frac])⟩, L.nrm_frac a⟩)
  rw [← QuotientGroup.ker_mk' T, Subgroup.relIndex_ker] at dvd
  suffices sub : ((L.D ⊓ (dif σ).ker).map (QuotientGroup.mk' T) : Set _) ⊆ ψ '' {𝔞 | Away (L.r ^ 6) 𝔞} from
    have pos := Nat.card_pos_iff.2 ⟨inferInstance, h.finite.subset sub⟩
    ⟨Nat.pos_of_dvd_of_pos dvd pos, (Nat.le_of_dvd pos dvd).trans ((Set.ncard_le_ncard sub h.finite).trans
      (second_inequality h fun 𝔞 a => one 𝔞 (a.dvd (dvd_pow_self _ (by decide)))))⟩
  rintro _ ⟨I, ⟨⟨𝔞, 𝔟, a, b, e⟩, k⟩, rfl⟩
  obtain ⟨𝔡, f⟩ := dvd_iff_le.2 (map_le_of_le_comap (relNorm_le_comap (𝓞 F) 𝔟))
  have d := (away_mul.1 (f ▸ (away_relNorm.2 b).map)).2
  have l := L.one_lt
  have e : frac (𝔞 * 𝔡) = I * nrm Gal(K/F) (frac 𝔟) := by
    rw [L.nrm_frac b, f, frac_mul (a.ne_bot l) (d.ne_bot l), frac_mul (b.ne_bot l) (d.ne_bot l), ← e, ← mul_assoc, div_mul_cancel]
  obtain ⟨𝔠, c, f⟩ := L.descent (a.mul d) fun g => by rw [e, smul_mul', smul_nrm, smul_eq_self_of_mem_zpowers (gen g) ((dif_eq_one σ).1 k)]
  exact ⟨𝔠, c.pow_right 6, by
    simp only [ψ, f, e, L.nrm_frac b]; exact QuotientGroup.mk_mul_of_mem _ ((QuotientGroup.eq_one_iff _).1 (one 𝔟 b))⟩

theorem norm_of_ideal {t : 𝓞 F} (d : ((L.r ^ 6 : ℕ) : 𝓞 F) ∣ t - 1) (pos : Pos (t : F)) {𝔞 : Ideal (𝓞 K)} (e : relNorm (𝓞 F) 𝔞 = span {t}) :
    ∃ z : K, Algebra.norm F z = t := by
  obtain ⟨σ, gen⟩ := IsCyclic.exists_generator (α := Gal(K/F))
  obtain ⟨p, le⟩ := index_le L gen (ambiguous_norms σ ideal_smul L.stable_W L.stable_D L.map_W_le L.relIndex_W (L.hilbert90_W gen) (L.herbrand_units gen))
  set U := L.W ⊓ ideal.ker ⊓ (dif σ).ker
  set N := L.W.map (nrm Gal(K/F)) ⊓ ideal.ker
  let H : Subgroup (Cover K) := (nrm Gal(K/F)).range.comap (.mk' Cover.x fun _ _ => rfl)
  have norms (a) : nrm Gal(K/F) a ∈ H := ⟨a.x, by rw [nrm_def]; rfl⟩
  obtain ⟨c, dvd⟩ : Nat.card Gal(K/F) ∣ N.relIndex (H ⊓ U) := by
    obtain ⟨⟨a, _, e⟩, _⟩ := N.pow_relIndex_mem (K := H ⊓ U) (g := ⟨1, 0, 1⟩)
      ⟨⟨1, map_one _⟩, ⟨⟨one_mem _, by simp⟩, ideal_eq_one.2 ⟨1, by simp⟩⟩, (dif_eq_one σ).2 (by ext <;> simp [Cover.smul_def])⟩
    have pw (n : ℕ) : ((⟨1, 0, 1⟩ : Cover K) ^ n).k = n := by induction n <;> simp [pow_succ, Cover.mul_def, Cover.one_def, *]
    exact Int.natCast_dvd_natCast.1 ⟨a.k, by simpa [pw, nrm_def] using congr(($e.symm).k)⟩
  have split := Subgroup.relIndex_inf_mul_relIndex N H U
  rw [inf_eq_left.2 (show N ≤ H by rintro _ ⟨⟨a, -, rfl⟩, -⟩; exact norms a), dvd] at split
  rw [← split, mul_assoc, mul_assoc] at p le
  obtain ⟨a, b⟩ := mul_eq_one.1 (mul_eq_one.1 (((mul_le_iff_le_one_right Nat.card_pos).1 le).antisymm (Nat.pos_of_mul_pos_left p))).2
  obtain ⟨w, m, f⟩ := L.exists_invariant σ d pos
  have away : Away L.r 𝔞 := (away_relNorm.1 (e ▸ away_span d)).dvd (dvd_pow_self _ (by decide))
  obtain ⟨_, ⟨y, k, rfl⟩, same⟩ := Subgroup.relIndex_eq_one.1 b ⟨⟨w, m, rfl⟩, frac 𝔞, ⟨𝔞, ⊤, away, away_top, Units.ext (by simp [coe_frac])⟩, by
    rw [L.nrm_frac away, e, map_span, Set.image_singleton]; exact (ideal_eq_frac f).symm⟩
  replace m := div_mem m (L.stable_W.nrm_le σ ⟨y, k, rfl⟩)
  obtain ⟨z, e⟩ : w ∈ H := div_mul_cancel w _ ▸ H.mul_mem (Subgroup.relIndex_eq_one.1 a ⟨⟨m.1, by simp [map_nrm ideal_smul, same]⟩, m.2⟩) (norms y)
  exact ⟨z, (algebraMap F K).injective (.trans (by simp [Algebra.norm_eq_prod_automorphisms, nrm_apply]) ((congrArg Units.val e).trans f))⟩

omit L in
theorem norm_of_residues {t : 𝓞 F} (ne : t ≠ 0) (h : ∀ N : ℕ, N ≠ 0 → ∃ z : 𝓞 K, (N : 𝓞 F) ∣ Algebra.intNorm (𝓞 F) _ z - t) : ∃ z : K, Algebra.norm F z = t ^ 2 := by
  obtain ⟨L⟩ : Nonempty (GaussianFoundations.Artin.Level F K) := inferInstance
  obtain ⟨s, hs⟩ := mem_span_singleton.1 (absNorm_mem (span {t ^ 2}))
  obtain ⟨z, c, e⟩ := h (absNorm (span {t ^ 2}) * L.r ^ 6) (mul_ne_zero (by simp [ne]) L.one_lt_pow.ne_bot)
  let u := 1 + t * (s * L.r ^ 6 * c)
  replace e : Algebra.intNorm (𝓞 F) _ z = t * u := by rw [Nat.cast_mul, hs] at e; push_cast at e; linear_combination e
  have d : ((L.r ^ 6 : ℕ) : 𝓞 F) ∣ u - 1 := ⟨t * s * c, by simp [u]; ring⟩
  have co : IsCoprime (span {t}) (span {u}) := (isCoprime_span_singleton_iff ..).2 (isCoprime_one_right.add_mul_left_right _)
  have eq := relNorm_singleton (𝓞 F) z
  rw [e, ← span_singleton_mul_span_singleton] at eq
  obtain ⟨𝔞, 𝔟, a, b, f⟩ := exists_dvd_and_dvd_of_dvd_mul (Ideal.map_mul (algebraMap (𝓞 F) (𝓞 K)) .. ▸ eq ▸ dvd_iff_le.2 (map_le_of_le_comap (relNorm_le_comap (𝓞 F) (span {z}))))
  replace a := map_dvd (relNorm (𝓞 F)) a
  replace b := map_dvd (relNorm (𝓞 F)) b
  rw [relNorm_algebraMap] at a b
  rw [f, map_mul] at eq
  have same : relNorm (𝓞 F) 𝔟 = span {u} := dvd_antisymm ((co.symm.pow_left.of_isCoprime_of_dvd_left b).dvd_of_dvd_mul_left (Dvd.intro_left _ eq))
    ((co.pow_left.of_isCoprime_of_dvd_left a).symm.dvd_of_dvd_mul_left (Dvd.intro_left _ eq.symm))
  have u0 := (away_span d).ne_zero L.one_lt_pow
  obtain ⟨y, f⟩ := norm_of_ideal L (t := u ^ 2) (𝔞 := 𝔟 ^ 2) (d.trans (sub_one_dvd_pow_sub_one u 2)) (pos_sq u0) (by rw [map_pow, same, span_singleton_pow])
  have g : Algebra.norm F (z : K) = t * u := (Algebra.algebraMap_intNorm (A := 𝓞 F) (K := F) (L := K) z).symm.trans (congrArg _ e)
  exact ⟨z ^ 2 * y⁻¹, by rw [map_mul, Algebra.norm_inv, map_pow, f, g]; push_cast; field_simp⟩

end ArthurParameters.Change.Fields
