import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.Tate
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.FunctionalEquation.Hecke
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.FunctionalEquation.TameGaussSums
noncomputable section
namespace ArtinSoluble.C.Zeta.FunctionalEquation₂
open Z TateFactors NumberField
open AutomorphicRepresentationsGL (Hecke)

section
open ClassFieldsTheory.H WeilDeligneTheory.F
theorem epsilonFactor_of_unramified (x : WeilDeligneTheory.Pt) : ∃ γ, ∀ χ : x.Kˣ →* ℂˣ, Continuous χ → WeilDeligneTheory.cond x χ = 0 → tateEpsilonFactor x χ 0 = ((dx x).real x.O : ℂ)⁻¹ * χ γ ∧
    (¬ x.v.asIdeal ∣ differentIdeal ℤ (𝓞 x.k) → ∀ s, tateEpsilonFactor x χ s = 1) := by
  refine (ex_val x (-dif x)).imp fun γ hγ χ c h => ?_
  rw [← completion_ord_eq_iff] at hγ
  have : WeilDeligneTheory.tate x χ (WeilDeligneTheory.psi x) (dx x) = ((dx x).real x.O : ℂ)⁻¹ * χ γ := by
    rw [tate_unr c h hγ, mul_assoc, mul_comm]
    exact congrArg (· * _) (eq_inv_of_mul_eq_one_left (by linear_combination vol_sq x))
  refine ⟨epsilonFactor_zero.trans this, fun n s => ?_⟩
  have d : dif x = 0 := by rw [dif_eq, multiplicity_eq_zero_of_not_dvd n]; rfl
  rw [tateEpsilonFactor, this, h, vol_O, d, (cond_zero c).1 h γ (by rw [mem_completionUnits_iff_ord, hγ, d])]; simp

theorem tame_num (x : WeilDeligneTheory.Pt) : ∃ δ, HeckeSeries₂.gauss x.v (res x 1) (-(1 + dif x)) = -((dx x).real x.O / x.v.asIdeal.absNorm : ℂ) ∧
    ∀ χ : x.Kˣ →* ℂˣ, Continuous χ → Tr χ 1 → (1 - (sat x χ)⁻¹ * (x.v.asIdeal.absNorm : ℂ) ^ (-(1 - 0 : ℂ))) / tateEpsilonFactor x χ 0 =
      HeckeSeries₂.gauss x.v (res x χ) (-(1 + dif x)) * (1 - sat x χ * (x.v.asIdeal.absNorm : ℂ) ^ (-0 : ℂ)) +
        if WeilDeligneTheory.cond x χ = 0 then (x.v.asIdeal.absNorm - 1) * ((dx x).real x.O / x.v.asIdeal.absNorm : ℂ) * χ δ else 0 := by
  have a : -(1 + dif x) + dif x = -1 := by ring
  have b : -(1 + dif x) + (dif x + 1) = 0 := by ring
  have q := abs_ne x.v
  refine ⟨(SymplecticTransfer.unif x.v ^ dif x)⁻¹, ?_, fun χ c t => ?_⟩
  · have h := (cond_zero (x := x) (χ := 1) continuous_const).2 fun _ _ => rfl
    rw [gauss_unr continuous_const h, a, b]; simp [sat, h, HeckeSeries₂.geo, ClassFieldsTheory.H.q_eq, div_eq_mul_inv]
  split_ifs with h
  · rw [gauss_unr c h, a, b, epsilonFactor_zero, tate_unr c h (γ := SymplecticTransfer.unif x.v ^ dif x) (by
      rw [completion_ord_zpow, LocalCoefficients.Loc.od_uniformizer]; ring), mul_assoc (χ _ : ℂ),
      eq_inv_of_mul_eq_one_left (a := (x.q : ℂ) ^ dif x * (dx x).real x.O) (b := (dx x).real x.O) (by linear_combination vol_sq x)]
    simp [sat, h, HeckeSeries₂.geo, ClassFieldsTheory.H.q_eq, Complex.cpow_neg_one]; field_simp; ring
  · rw [gauss_ram c h, if_pos (by have := cond_le (m := 1) t; omega)]; simp [sat, h, epsilonFactor_zero]
end

def periodFactor {L : Type} [Field L] (ι : ℂ →+* L) (Ω : L) (a b : ℤ) : L := (a - 1).toNat.factorial * Ω ^ (-a) * (ι (2 * Real.pi * Complex.I) / Ω) ^ (-b)

open Complex in
theorem per_one {L : Type} [Field L] [CharZero L] (ι : ℂ →+* L) {Ω : L} (h : Ω ≠ 0) {a b : ℤ} (ha : 1 ≤ a) (hb : b ≤ 0) :
    ∃ u : L, u ^ (2 * 2) = 1 ∧ periodFactor ι Ω a b * ι (gInf a b) = u * periodFactor ι Ω (1 - b) (1 - a) := by
  obtain ⟨m, rfl⟩ := Int.le.dest ha
  obtain ⟨n, rfl⟩ := Int.exists_eq_neg_ofNat hb
  have G (n : ℕ) : Gammaℂ (1 + n) = 2 * ((2 * Real.pi : ℂ) ^ (n + 1))⁻¹ * n.factorial := by
    rw [Gammaℂ, add_comm, Gamma_nat_eq_factorial, cpow_neg, ← Nat.cast_succ, cpow_natCast]
  refine ⟨ι I ^ (2 * n + 1), by rw [pow_right_comm, ← map_pow]; simp, ?_⟩
  have : ι Real.pi ≠ 0 := by simp
  have := Nat.cast_ne_zero (R := L).2 m.factorial_ne_zero
  have := Nat.cast_ne_zero (R := L).2 n.factorial_ne_zero
  simp only [periodFactor, gInf, sub_neg_eq_add, Int.cast_add, Int.cast_neg, Int.cast_natCast, Int.cast_one, G, add_sub_cancel_left, sub_add_cancel_left, neg_neg,
    Int.toNat_natCast, zpow_neg, zpow_add₀ h, zpow_add₀ I_ne_zero, zpow_natCast, zpow_one, map_mul, map_div₀, map_inv₀, map_pow, map_natCast, map_ofNat,
    div_pow, mul_pow]
  field_simp; ring

variable {p : ℕ} [hp : Fact p.Prime] {B : Base p} {t : Typ B} {S I : Set QPlace} {χ : GQ → ℂ_[p]} {k : GQ → ℤ}
  {F : IntermediateField ℚ Qb} [NumberField F] {η : Hecke F} {v : QPlace}

theorem per_eq {d : ℕ} {σ : Fin d → GQ} {G : Subgroup GQ} (h : t.Good) (le : G ≤ t.k) (e : t.IsEnum G σ) :
    per t G k = ∏ i, periodFactor B.ι (t.Ω (σ i)) (k (σ i : GQ ⧸ G).out) (k (Qb.conj * (σ i : GQ ⧸ G).out)) := by
  have out (i) : (σ i : GQ ⧸ G).out ∈ t.Φ ∧ t.Ω (σ i : GQ ⧸ G).out = t.Ω (σ i) := by
    obtain ⟨g, q⟩ := QuotientGroup.mk_out_eq_mul G (σ i)
    exact q ▸ ⟨(h.mul_mem _ _ (le g.2)).2 (e.mem i), h.Ω_mul _ _ (le g.2)⟩
  rw [← finprod_eq_prod_of_fintype, ← finprod_mem_univ, eq_comm]
  refine finprod_mem_eq_of_bijOn (t := {c : GQ ⧸ G | c.out ∈ t.Φ}) (fun i => (σ i : GQ ⧸ G))
    ⟨fun i _ => (out i).1, fun i _ j _ q => Sum.inl_injective ((h.bijective_mk le e).1 q), fun c m => ?_⟩ fun i _ => by rw [(out i).2, periodFactor]
  obtain ⟨i, q, -⟩ := e.bij _ m
  exact ⟨i, trivial, (QuotientGroup.eq.2 q).trans c.out_eq'⟩

theorem wt_out (a : IsAlg B (grp F) χ k) (g : GQ) : k (g : GQ ⧸ grp F).out = k g ∧ k (Qb.conj * (g : GQ ⧸ grp F).out) = k (Qb.conj * g) := by
  obtain ⟨-, κ, -, -, e⟩ := exists_hecke a
  obtain ⟨x, q⟩ := QuotientGroup.mk_out_eq_mul (grp F) g
  have : emb F (g * x) = emb F g := RingHom.ext fun y => congrArg (fun z => Qb.toC (g z)) (x.2 y)
  simp only [← e, ← conj_emb, q, this, and_self]

variable (F v) in
theorem absNorm_eq : (pl F v).asIdeal.absNorm = v.char ^ Z.resDeg (grp F) v := by
  obtain ⟨x, hx : ord _ _ = _⟩ := HeckeSeries₂.ord_surj (pl F v) 1
  have h := ArtinReciprocity.isDeg F v x
  rw [hx] at h
  generalize art F v x = g at h
  obtain ⟨-, φ, hφ, m⟩ := ArtinReciprocity.isFrob h
  obtain ⟨f, -, hf⟩ := WeilDeligneTheory.exists_residueCard_eq_pow₃ (bot_le (a := F)) v.ideal
  have a := WeilDeligneTheory.isDeg_sub bot_le hf h
  have b := (WeilDeligneTheory.isDeg_iff (k := ⊥) (P := v.ideal) (φ := φ⁻¹) (g := g) (n := -Z.resDeg (grp F) v) (QPlace.isFrob_iff_isFrob_ideal_inv.1 hφ)).2
    ⟨(by simpa using m : (φ⁻¹ ^ (-Z.resDeg (grp F) v : ℤ))⁻¹ * g ∈ v.I), FrobeniusInertiaGalois₂.Gal_bot _⟩
  have := a.uniq b
  exact hf.trans (congrArg₂ _ (FrobeniusInertiaGalois₂.card_bot v.char_prime v.isMaximal v.char_mem) (by omega))

variable (F) in
theorem not_dvd (h : v.char ≠ p) : ¬ p ∣ (pl F v).asIdeal.absNorm := fun d =>
  h (Nat.prime_eq_prime_of_dvd_pow hp.1 v.char_prime (absNorm_eq F v ▸ d)).symm

theorem num_ne {x : ℝ} (g : Gen η x) (h : x < 1) (v) : num η v 0 ≠ 0 := by
  refine div_ne_zero (fun e => ?_) (epsilonFactor_ne_zero (lo_cont η v) 0)
  rw [sa_eq, sub_eq_zero] at e
  split_ifs at e
  · have q := one_pos.trans (one_lt_abs v)
    have := congrArg norm e
    rw [norm_mul, norm_inv, g.norm_loc, ord_uniformizer₂, Complex.norm_natCast_cpow_of_pos (by exact_mod_cast q), ← Real.rpow_neg q.le, ← Real.rpow_add q, norm_one] at this
    exact (Real.rpow_lt_one_of_one_lt_of_neg (one_lt_abs v) (by simpa)).ne' this
  · simp at e

theorem mem_image (h : IsFinitePlaceSet (grp F) S) : pl F v ∈ pl F '' S ↔ v ∈ S :=
  ⟨fun ⟨w, m, q⟩ => ((place_eq_iff_exists_smul F).1 q).elim fun g k => k.2 ▸ h.stable g k.1 w m, Set.mem_image_of_mem _⟩

theorem image_diff (h : IsFinitePlaceSet (grp F) I) : pl F '' (S \ I) = pl F '' S \ pl F '' I := by
  rw [← Set.image_diff_preimage, show pl F ⁻¹' (pl F '' I) = I from Set.ext fun _ => mem_image h]

theorem image_add : pl F '' (S ∪ primeOf (grp F) v) = insert (pl F v) (pl F '' S) := by
  have e : pl F '' primeOf (grp F) v = {pl F v} := Set.eq_singleton_iff_unique_mem.2
    ⟨⟨v, (place_eq_iff_exists_smul F).1 rfl, rfl⟩, Set.forall_mem_image.2 fun _ m => ((place_eq_iff_exists_smul F).2 m).symm⟩
  rw [Set.image_union, e, Set.union_singleton]

theorem mem_D (w : (PadicHeckeCharacter.pt F v).W) : w.1 ∈ v.D ⊓ grp F := (ArtinReciprocity.D_eq F v).ge ((WeilDeligneTheory.weil.le (PadicHeckeCharacter.pt F v)).2 w.2)

theorem exists_dual (av : IsPadicAvatar₂ B.ι η χ) : ∃ η', IsPadicAvatar₂ B.ι η' (cyc p / χ) ∧ Dual η η' := by
  have c : IsPadicAvatar₂ B.ι (Hecke.abs F 1) (cyc p) := by
    obtain ⟨j, c⟩ := PadicHeckeCharacter.exists_compatible_embedding B.ι
    rw [← Int.cast_one]
    refine (IsPadicAvatar₂.of_rc c (LocalCoefficients.Gal.alg_norm F 1) (by apply LocalCoefficients.Gal.rc_abs)).congr fun g _ => ?_
    have : UniformContinuousConstSMul ℤ_[p] (PadicAlgCl p) := ⟨fun a => uniformContinuous_const_smul (a : ℚ_[p])⟩
    rw [zpow_one]
    exact (congrArg _ (Algebra.algebraMap_eq_smul_one (R := ℤ_[p]) (A := PadicAlgCl p) _)).trans (UniformSpace.Completion.coe_smul _ _)
  have : IsPadicAvatar₂ B.ι ((η.pow (-1)).hmul (.abs F 1)) _ := (av.zpow (-1)).mul c
  refine ⟨_, this.congr fun g _ => by simp [inv_mul_eq_div], fun v => ?_⟩
  rw [lo_mul, lo_abs]; congr 1
  refine MonoidHom.ext fun (u : (v.adicCompletion F)ˣ) => ?_
  change (η.pow (-1)).loc v u = (η.loc v u)⁻¹
  simp only [Hecke.loc_apply]; exact zpow_neg_one (η.χ _)

theorem exists_monomial {L ι : Type} [Field L] [Fintype ι] (v : Pl F) (f : ι → WeilDeligneTheory.IdeleGroup₄ F →* Lˣ) (k : ι → ℤ) :
    ∃ m : (AdelicSymplecticBasics.Fv F v)ˣ →* L, ∀ u, m u = ∏ τ, (f τ (AutomorphicRepresentationsGL.localIdeleEmbedding₂ v u)).1 ^ k τ :=
  ⟨⟨⟨fun u => ∏ τ, (f τ (AutomorphicRepresentationsGL.localIdeleEmbedding₂ v u)).1 ^ k τ, by simp [← BaseChangeAndInduction.TateHarmonicGaussians.idele_at_place_eq]⟩,
    fun a b => by simp only [← BaseChangeAndInduction.TateHarmonicGaussians.idele_at_place_eq, map_mul, Units.val_mul, mul_zpow, Finset.prod_mul_distrib]⟩, fun _ => rfl⟩

variable (B F v k) in
theorem avatar_eq_loc_mul : ∃ m : (AdelicSymplecticBasics.Fv F (pl F v))ˣ →* ℂ_[p], ∀ χ (η : Hecke F), IsAlg B (grp F) χ k → IsPadicAvatar₂ B.ι η χ → ∀ w : (PadicHeckeCharacter.pt F v).W,
    χ w = B.ι (η.loc _ (PadicHeckeCharacter.recip F v w)) * m (PadicHeckeCharacter.recip F v w) := by
  obtain ⟨j, c⟩ := PadicHeckeCharacter.exists_compatible_embedding B.ι
  choose s hs using emb_onto F
  obtain ⟨m, hm⟩ := exists_monomial (pl F v) (fun τ : F →+* ℂ => WeilDeligneTheory.R.lAt (j.symm.toRingHom.comp τ)) fun τ => - -k (s τ)
  refine ⟨(algebraMap (PadicAlgCl p) ℂ_[p]).toMonoidHom.comp m, fun χ η a av w => ?_⟩
  obtain ⟨η', κ, av', al, e⟩ := exists_hecke a
  obtain rfl := av.unique av'
  obtain ⟨ν, r, hν⟩ := av.exists_rChar c al
  rw [← hν _ (PadicHeckeCharacter.mem_grp w), ← c _ (PadicHeckeCharacter.algebraic al _ _)]
  have key : ((ν w).1 : PadicAlgCl p) = j.symm (η.loc (pl F v) (PadicHeckeCharacter.recip F v w)) * m (PadicHeckeCharacter.recip F v w) := by
    simp only [hm, ← e, hs]
    exact r.loc v.ideal v.isMaximal w
  rw [key, UniformSpace.Completion.coe_mul]; rfl

variable (B F S k) in
def mono : Submonoid (Hecke F → ℂ) where
  carrier := {f | ∃ c ∈ UnramifiedUnits p, ∃ y ∈ grp F, ∀ χ η, Z.IsChar (grp F) S χ → IsAlg B (grp F) χ k → IsPadicAvatar₂ B.ι η χ → B.ι (f η) = c * χ y}
  one_mem' := ⟨1, one_mem _, 1, one_mem _, fun χ _ c _ _ => by simp [c.one]⟩
  mul_mem' := fun ⟨c, a, y, b, e⟩ ⟨c', a', y', b', e'⟩ => ⟨_, mul_mem a a', _, mul_mem b b', fun χ η x al av => by
    rw [Pi.mul_apply, map_mul, e χ η x al av, e' χ η x al av, x.mul _ b _ b', mul_mul_mul_comm]⟩

theorem sign_mem : ∀ v, (fun η => (lo η v (-1) : ℂ)) ∈ mono B S k F := (place_surjective_of_field F).forall.2 fun v => by
  obtain ⟨m, hm⟩ := avatar_eq_loc_mul B k F v
  obtain ⟨w, hw⟩ := PadicHeckeCharacter.recip_surj (K := F) (v := v) (-1)
  have : m (-1) ^ 2 = 1 := by rw [← map_pow, neg_one_sq, map_one]
  refine ⟨m (-1), UnramifiedUnits.sqrt (n := 1) B.odd hp.1.not_dvd_one (this.trans Nat.cast_one.symm), w, PadicHeckeCharacter.mem_grp w, fun χ η _ a av => ?_⟩
  rw [hm χ η a av, hw, mul_left_comm, ← sq, this, mul_one]; rfl

end ArtinSoluble.C.Zeta.FunctionalEquation₂
