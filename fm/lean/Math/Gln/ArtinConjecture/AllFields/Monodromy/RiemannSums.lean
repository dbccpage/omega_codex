import Gln.ArtinConjecture.AllFields.Monodromy.CharacterPoints
import Gln.ArtinConjecture.SolubleLayers.Algebra.CompleteLocalRings.Completeness
noncomputable section
namespace ArtinAllFields.PointAux
open ArtinSoluble Iwasawa IsLocalRing Filter
variable {p : ℕ} {O R B Γ : Type} [CommRing O] [CommRing R] [CommRing B] [CommGroup Γ] [TopologicalSpace Γ]

theorem nakayama [IsNoetherianRing R] (F : R →+* B) (I : Ideal R) [IsAdicComplete I R] (hB : IsHausdorff (I.map F) B)
    {ι : Type} [Fintype ι] (t : ι → B) (h : ∀ b, ∃ c : ι → R, ∑ i, F (c i) * t i - b ∈ I.map F) (b : B) :
    ∃ c : ι → R, ∑ i, F (c i) * t i = b := by
  let _ := F.toAlgebra
  have : IsHausdorff I B := (IsHausdorff.map_algebraMap_iff (S := B)).1 hB
  have : IsAdicComplete I (ι → R) := CA.isAdicComplete_of_finite I
  refine surjective_of_mkQ_comp_surjective (I := I) (f := Fintype.linearCombination R t) ?_ b
  rintro ⟨b⟩
  exact (h b).imp fun c hc => (Submodule.Quotient.eq _).2 (by rw [Ideal.smul_top_eq_map]; exact hc)

variable (Γ) in
theorem exists_pSpan [Fact p.Prime] [IsFiniteZpModule p Γ] (k : Type) [Field k] [CharP k p] [PerfectRing k p] :
    ∃ (ι : Type) (_ : Fintype ι) (t : ι → Γ), ∀ μ : Iwasawa k Γ, ∃ c : ι → Iwasawa k Γ, ∑ i, c i ^ p * of k (t i) = μ := by
  classical
  obtain ⟨U, hU⟩ : ∃ U : OpenSubgroup Γ, ∀ a ∈ U, ∃ g, g ^ p ^ 1 = a := ⟨⟨_, IsFiniteZpModule.isOpen_range_pow Γ 1⟩, fun _ h => h⟩
  have := Fintype.ofFinite (Γ ⧸ U.toSubgroup)
  refine ⟨Γ ⧸ U.toSubgroup, this, Quotient.out, nakayama (frobenius (Iwasawa k Γ) p) (maximalIdeal _) ?_ _ fun μ => ?_⟩
  · exact .of_le_jacobson _ _ (le_trans (b := maximalIdeal _) (Ideal.map_le_iff_le_comap.2 fun a ha =>
      Ideal.pow_mem_of_mem (maximalIdeal _) ha p (Fact.out : p.Prime).pos) (maximalIdeal_le_jacobson _))
  have le : augIdeal k (U : Set Γ) ≤ (maximalIdeal _).map (frobenius (Iwasawa k Γ) p) := augIdeal_le.2 (by
    intro a ha
    obtain ⟨g, rfl⟩ := hU a ha
    have := Ideal.mem_map_of_mem (frobenius (Iwasawa k Γ) p) (Iwasawa.maximalIdeal_eq.ge (of_sub_one_mem_adicIdeal _ g))
    rw [map_sub, map_one] at this
    simpa [frobenius_def] using this)
  refine ⟨fun i => algebraMap k _ ((frobeniusEquiv k p).symm ((proj U μ).coeff i)), le ?_⟩
  rw [← ker_proj, RingHom.sub_mem_ker_iff]
  simp only [frobenius_def, ← map_pow, frobeniusEquiv_symm_pow_p, ← Algebra.smul_def, map_sum, map_smul, proj_of, QuotientGroup.out_eq']
  ext g
  simp

theorem mem_subring [Fact p.Prime] [IsFiniteZpModule p Γ] [IsCoef p O] (S : Subring (Iwasawa O Γ)) (h1 : ∀ g, of O g ∈ S)
    (h2 : ∀ μ, (p : Iwasawa O Γ) * μ ∈ S) (h3 : ∀ μ, μ ^ p ∈ S) (μ) : μ ∈ S := by
  have : CharP (ResidueField O) p := (CharP.charP_iff_prime_eq_zero Fact.out).2 (by
    rw [← map_natCast (residue O), residue_eq_zero_iff]; exact IsCoef.maximalIdeal_eq.ge (Ideal.mem_span_singleton_self _))
  obtain ⟨ι, _, t, h⟩ := exists_pSpan (p := p) Γ (ResidueField O)
  obtain ⟨c, hc⟩ := h (mapCoeff Γ (residue O) μ)
  choose d hd using fun i => mapCoeff_surjective (G := Γ) (residue_surjective (R := O)) (c i)
  have : μ - ∑ i, d i ^ p * of O (t i) ∈ RingHom.ker (mapCoeff Γ (residue O)) := by simp [hd, hc]
  rw [ker_mapCoeff _ (IsNoetherian.noetherian _), ker_residue, IsCoef.maximalIdeal_eq, Ideal.map_span, Set.image_singleton,
    map_natCast, Ideal.mem_span_singleton] at this
  obtain ⟨ν, e⟩ := this
  rw [eq_add_of_sub_eq e]
  exact add_mem (h2 _) (sum_mem fun i _ => mul_mem (h3 _) (h1 _))

theorem exists_ext_sub_mem [Fact p.Prime] {x y : B →+* R} (J : Ideal R) [IsHausdorff J R] (hp : (p : R) ∈ J) (h : ∀ μ, x μ - y μ ∈ J)
    (gen : ∀ S : Subring B, (∀ μ, x μ = y μ → μ ∈ S) → (∀ μ, (p : B) * μ ∈ S) → (∀ μ, μ ^ p ∈ S) → ∀ μ, μ ∈ S) : x = y := by
  have : ∀ (n : ℕ) μ, x μ - y μ ∈ J ^ (n + 1) := fun n => by
    induction n with
    | zero => simpa using h
    | succ n ih =>
      refine fun μ => Ideal.Quotient.eq.1 (gen (((Ideal.Quotient.mk (J ^ (n + 1 + 1))).comp x).eqLocus ((Ideal.Quotient.mk _).comp y))
        (fun μ e => congrArg (Ideal.Quotient.mk _) e) (fun μ => Ideal.Quotient.eq.2 ?_) (fun μ => Ideal.Quotient.eq.2 ?_) μ)
      · rw [pow_succ']; simpa [mul_sub] using Ideal.mul_mem_mul hp (ih μ)
      · simpa using SModEq.sub_mem.1 (SModEq.pow_add_one hp n.succ_ne_zero (SModEq.sub_mem.2 (ih μ)))
  exact RingHom.ext fun μ => sub_eq_zero.1 (Adic.eq_zero J fun n => Ideal.pow_le_pow_right n.le_succ (this n μ))

def riemannSum₂ {U : OpenSubgroup Γ} (c : Γ ⧸ U.toSubgroup → ℤ) : Level R U →+ R :=
  .mk' (fun x => x.coeff.sum fun g a => a * c g) fun x y => by simp [Finsupp.sum_add_index', add_mul]
@[simp] theorem riemannSum_single {U : OpenSubgroup Γ} (c : Γ ⧸ U.toSubgroup → ℤ) (g) (a : R) : riemannSum₂ c (.single g a) = a * c g := by
  simp [riemannSum₂]

theorem dvd_sub_iff {n : ℕ} {a b : R} : (p : R) ^ n ∣ a - b ↔ ∀ (B : Type) [CommRing B] (q : R →+* B), (p : B) ^ n = 0 → q a = q b :=
  ⟨fun h B _ q hq => by simpa [hq, sub_eq_zero] using map_dvd q h, fun h => Ideal.mem_span_singleton.1 (Ideal.Quotient.eq.1
    (h _ _ (by rw [← map_natCast (Ideal.Quotient.mk _), ← map_pow]; exact Ideal.Quotient.mk_singleton_self _)))⟩
theorem eq_zero [h : PComplete p R] {a : R} (e : ∀ n : ℕ, (p : R) ^ n ∣ a) : a = 0 :=
  have := h.out
  Adic.eq_zero (.span {(p : R)}) fun n => by rw [Ideal.span_singleton_pow]; exact Ideal.mem_span_singleton.2 (e n)
variable (p) in
theorem eq_of_forall_map_eq_mod_pow [PComplete p R] {a b : R} (h : ∀ (n : ℕ) (B : Type) [CommRing B] (q : R →+* B), (p : B) ^ n = 0 → q a = q b) : a = b :=
  sub_eq_zero.1 (eq_zero (p := p) fun n => dvd_sub_iff.2 (h n))
theorem quot_pow {J : Ideal R} {n : ℕ} (h : (p : R) ^ n ∈ J) : (p : R ⧸ J) ^ n = 0 := by
  simpa using Ideal.Quotient.eq_zero_iff_mem.2 h

variable [Fact p.Prime]
theorem padicIntHom_dvd_of_pow_dvd [PComplete p R] {c : ℤ_[p]} {r : R} (h : ∀ n : ℕ, (p : ℤ_[p]) ^ n ∣ c → (p : R) ^ n ∣ r) : padicIntHom p R c ∣ r := by
  by_cases hc : c = 0
  · simp [eq_zero fun n => h n (by simp [hc])]
  obtain ⟨u, n, rfl⟩ : ∃ (u : ℤ_[p]ˣ) (n : ℕ), c = u * (p : ℤ_[p]) ^ n := ⟨_, _, PadicInt.unitCoeff_spec hc⟩
  rw [map_mul, (u.isUnit.map _).mul_left_dvd]
  simpa using h n (dvd_mul_left _ _)

def ApproximatesModPow (f : Γ → ℤ_[p]) (n : ℕ) (U : OpenSubgroup Γ) (c : Γ ⧸ U.toSubgroup → ℤ) : Prop := ∀ g : Γ, (p : ℤ_[p]) ^ n ∣ f g - c g
variable {f : Γ → ℤ_[p]} {n : ℕ} {U V : OpenSubgroup Γ} {c : Γ ⧸ U.toSubgroup → ℤ} {c' : Γ ⧸ V.toSubgroup → ℤ}

theorem ApproximatesModPow.val (h : ApproximatesModPow f n U c) (z : ℤ_[p] →+* R) (q : R →+* B) (hq : (p : B) ^ n = 0) (g : Γ) : q (z (f g)) = c g := by
  simpa using dvd_sub_iff.1 (h g) B (q.comp z) hq

theorem ApproximatesModPow.compat (h : ApproximatesModPow f n U c) (h' : ApproximatesModPow f n V c') (μ : Iwasawa R Γ) : (p : R) ^ n ∣ riemannSum₂ c (proj U μ) - riemannSum₂ c' (proj V μ) := by
  refine dvd_sub_iff.2 fun B _ q hq => ?_
  rw [← transition_proj (inf_le_left : U ⊓ V ≤ U), ← transition_proj (inf_le_right : U ⊓ V ≤ V)]
  induction proj (U ⊓ V) μ using Level.induction with
  | add x y hx hy => simp only [map_add, hx, hy]
  | single g a =>
    have : (c g : B) = c' g := dvd_sub_iff.1 ((PadicInt.pow_p_dvd_int_iff (p := p) n (c g - c' g)).1
      (by simpa using dvd_sub (h' g) (h g))) B (Int.castRingHom B) hq
    rw [transition_single, transition_single]; simp [this]

variable [IsFiniteZpModule p Γ]
theorem eventually_exists_approximatesModPow (hf : Continuous f) (n : ℕ) : ∀ᶠ U in atBot, ∃ c, ApproximatesModPow f n U c := by
  have k : ∀ a b : ℤ_[p], (p : ℤ_[p]) ^ n ∣ a - b ↔ a.toZModPow n = b.toZModPow n := fun a b => by
    rw [← Ideal.mem_span_singleton, ← PadicInt.ker_toZModPow, RingHom.sub_mem_ker_iff]
  have : IsLocallyConstant fun g => (f g).toZModPow n := (IsLocallyConstant.iff_exists_open _).2 fun g =>
    ⟨_, (IsFiniteZpModule.isClopen_dvd n).isOpen.preimage (hf.sub (continuous_const (y := f g))), by simp, fun _ h => (k _ _).1 h⟩
  obtain ⟨V, hV⟩ := Integral.exists_inv ⟨_, this.comp fun a => (a.val : ℤ)⟩
  refine (eventually_le_atBot V).mono fun U le => ⟨fun g => ((f g.out).toZModPow n).val, fun g => (k _ _).2 ?_⟩
  have : (((f (g : Γ ⧸ U.toSubgroup).out).toZModPow n).val : ℤ) = ((f g).toZModPow n).val := hV.mono le _ _ (QuotientGroup.out_eq' _)
  beta_reduce
  rw [this, map_intCast, Int.cast_natCast, ZMod.natCast_zmod_val]

theorem spec [h : PComplete p R] (hf : Continuous f) (μ : Iwasawa R Γ) :
    ∀ n U c, ApproximatesModPow f n U c → (p : R) ^ n ∣ measureIntegral μ f - riemannSum₂ c (proj U μ) := by
  have := h.out
  refine Classical.epsilon_spec (p := fun r => ∀ n U c, ApproximatesModPow f n U c → (p : R) ^ n ∣ r - riemannSum₂ c (proj U μ)) ?_
  choose V d hd using fun n => (eventually_exists_approximatesModPow hf n).exists
  have := Adic.exists_lim (.span {(p : R)}) fun n => riemannSum₂ (d n) (proj (V n) μ)
  simp only [Ideal.span_singleton_pow, Ideal.mem_span_singleton] at this
  obtain ⟨r, hr⟩ := this fun m n le => (hd m).compat (fun g => (pow_dvd_pow _ le).trans (hd n g)) μ
  exact ⟨r, fun n U c hc => by simpa using dvd_sub ((hd n).compat hc μ) (hr n)⟩

theorem ApproximatesModPow.map_measureIntegral_eq_riemannSum [PComplete p R] (h : ApproximatesModPow f n U c) (hf : Continuous f) (q : R →+* B) (hq : (p : B) ^ n = 0) (μ : Iwasawa R Γ) :
    q (measureIntegral μ f) = q (riemannSum₂ c (proj U μ)) := dvd_sub_iff.1 (spec hf μ n U c h) B q hq

end ArtinAllFields.PointAux
