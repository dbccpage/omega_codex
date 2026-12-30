import Gln.ArtinConjecture.AllFields.GaloisPoints.GeneratorsRelations.Reciprocity
import Gln.ArtinConjecture.SolubleLayers.Algebra.CompleteLocalRings.Completeness
noncomputable section
namespace ArtinAllFields.EF.MC.FlagPathCongruence
open ArtinSoluble Gal Filter ArtinSoluble.CA IsLocalRing
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {S : F.Lev} {B B' : Type} [CommRing B] [IsCNL B] [CommRing B'] [Nontrivial B']

theorem torsion_le (hF : F.F1) (hS : S.L1) (hd : S.IsDeep) {U : Subgroup S.LevelClassGroup} (h : ∀ v, Wild v → ∀ g ∈ Tors v, S.toCl g ∈ U) {c} (o : IsOfFinOrder c) : c ∈ U := by
  obtain ⟨s, e⟩ := (BaseChange₃.hypU_of_full (S := S) ⟨⟨E.v, ⟨1, one_mem _, one_smul ..⟩, hF _ E.v_mem⟩, ⟨E.star.v, E.star_P ▸ ⟨1, one_mem _, one_smul ..⟩, hF _ E.star.v_mem⟩, hS⟩).split
  rw [← e c, ← S.prod_incl_proj (s c), map_prod]
  refine prod_mem fun v _ => ?_
  have o : IsOfFinOrder (S.proj v (s c)) := (S.proj v).toMonoidHom.isOfFinOrder (s.toMonoidHom.isOfFinOrder o)
  obtain w | d := hd _ (S.mem_primes.1 v.2)
  · obtain ⟨g, hg, e⟩ : ∃ g ∈ Dec v.1, cl v.1.D .univ g = S.proj v (s c) :=
      let ⟨x, e⟩ := toCl_surjective _ _ (S.proj v (s c)); ⟨⟨x, x.2.2⟩, x.2.1, (cl_coe x).trans e⟩
    rw [← e, ← S.loc_place, S.artin_loc (S.mem_primes.1 v.2) g hg]
    exact h v w g ⟨hg, e ▸ o⟩
  · rw [BaseChange₃.UnitsAndCharacters.free_deep d _ o, map_one, map_one]; exact one_mem _

theorem pow_near (hp : (p : B) ∈ maximalIdeal B) {u : B} (h : u - 1 ∈ maximalIdeal B) (k : ℕ) : u ^ p ^ k - 1 ∈ maximalIdeal B ^ k :=
  Ideal.pow_le_pow_right k.le_succ (by simpa using SModEq.sub_mem.1 (SModEq.pow_pow_add_one hp (SModEq.sub_mem.2 h) k))

theorem char_lift [Algebra ℤ_[p] B] (hp : (p : B) ∈ maximalIdeal B) (hF : F.F1) (hS : S.L1) (hd : S.IsDeep) (π : B →+* B') (su : Function.Surjective π) (Δ : F.G → B)
    (one : Δ 1 = 1) (mul : ∀ g h, π (Δ (g * h)) = π (Δ g * Δ h)) (mem : ∀ g, Δ g - 1 ∈ maximalIdeal B) (cont : IsCont B Δ) (unr : ∀ g ∈ inertiaOff F.G S.set, Δ g = 1)
    (tors : ∀ v, Wild v → ∀ g ∈ Tors v, π (Δ g) = 1) : ∃ a : F.G →* B, IsCont B a ∧ (∀ g ∈ inertiaOff F.G S.set, a g = 1) ∧
      (∀ v, Wild v → ∀ g ∈ Tors v, a g = 1) ∧ ∀ g, π (Δ g) = π (a g) := by
  have := isCNL_of_surjective_of_nontrivial π su
  have := su.isLocalHom
  have hp' : (p : B') ∈ maximalIdeal B' := map_natCast π p ▸ map_nonunit π _ hp
  have m {u} : π u - 1 ∈ maximalIdeal B' ↔ u - 1 ∈ maximalIdeal B := by rw [← π.map_one, ← map_sub]; exact (isUnit_map_iff π _).not
  obtain ⟨χ, hχ⟩ : ∃ χ : S.LevelClassGroup →* B', ∀ g, χ (S.toCl g) = π (Δ g) := by
    let χ : F.G →* B' := ⟨⟨fun g => π (Δ g), by rw [one, map_one]⟩, fun g h => (mul g h).trans (map_mul ..)⟩
    exact ⟨(Units.coeHom _).comp (S.desc χ.toHomUnits), fun g => congrArg Units.val (S.desc_toCl (χ := χ.toHomUnits) (S.has_of_adic _ hp' (fun g => m.2 (mem g))
      (isCont_char_iff.1 (cont.localHom π)) fun w a g b => Units.ext ((congrArg π (unr g ⟨w, a, b⟩)).trans π.map_one)) g)⟩
  have mχ : ∀ c, χ c - 1 ∈ maximalIdeal B' := (toCl_surjective _ _).forall.2 fun g => hχ g ▸ m.2 (mem g)
  have line (f : Multiplicative ℤ_[p] →* S.LevelClassGroup) : ∃ a : Multiplicative ℤ_[p] →* B, ∀ z, π (a z) = χ (f z) := by
    obtain ⟨u, hu⟩ := su (χ (f (.ofAdd 1)))
    have mu := m.1 (hu ▸ mχ _)
    obtain ⟨a, a1, ma⟩ : ∃ a : Multiplicative ℤ_[p] →* B, a (.ofAdd 1) = u ∧ ∀ z, a z - 1 ∈ maximalIdeal B := by
      obtain ⟨e, he⟩ : ∃ e : PowerSeries ℤ_[p] →ₐ[ℤ_[p]] B, e .X = u - 1 := (exists_eval (σ := Unit) _ _ fun _ => mu).imp fun _ h => h ()
      refine ⟨⟨⟨fun z => e (PowerSeries.binomialSeries _ z.toAdd), by simp⟩, by simp⟩, ?_, fun z => Ideal.mem_of_dvd _ ?_ mu⟩
      · simpa [he] using congrArg e (PowerSeries.binomialSeries_nat (R := ℤ_[p]) 1)
      · change _ ∣ e _ - 1
        rw [← he, ← map_one e, ← map_sub e]
        exact map_dvd e ((PowerSeries.X_dvd_iff (φ := PowerSeries.binomialSeries _ z.toAdd - 1)).2 (by simp))
    refine ⟨a, fun z => sub_eq_zero.1 (eq_zero_of_mem_pow (maximalIdeal B') fun k => ?_)⟩
    obtain ⟨i, y, rfl⟩ : ∃ (i : ℕ) (y : Multiplicative ℤ_[p]), z = .ofAdd 1 ^ i * y ^ p ^ k := by
      obtain ⟨y, e⟩ := Ideal.mem_span_singleton.1 (z.toAdd.appr_spec k)
      exact ⟨z.toAdd.appr k, .ofAdd y, Multiplicative.toAdd.injective (by simp [← e])⟩
    simp only [map_mul, map_pow, a1, hu, ← mul_sub]
    exact Ideal.mul_mem_left _ _ (by simpa using sub_mem (pow_near hp' (m.2 (ma y)) k) (pow_near hp' (mχ (f y)) k))
  obtain ⟨a, ta, ha⟩ : ∃ a : S.LevelClassGroup →* B, (∀ c : CommGroup.torsion S.LevelClassGroup, a c = 1) ∧ ∀ c, π (a c) = χ c := by
    obtain ⟨r, e, he⟩ := IsFiniteZpModule.exists_equiv (p := p) (G := S.LevelClassGroup)
    let f := e.symm.toMulEquiv.toMonoidHom.comp (.inr _ _)
    choose a ha using fun i => line (f.comp (AddMonoidHom.single (fun _ : Fin r => ℤ_[p]) i).toMultiplicative)
    refine ⟨⟨⟨fun c => ∏ i, a i (.ofAdd ((e c).2.toAdd i)), by simp⟩, by simp [Finset.prod_mul_distrib]⟩, fun c => by simp [← he c], e.symm.surjective.forall.2 fun c => ?_⟩
    have t : χ c.1 = 1 := torsion_le (U := χ.ker) hF hS hd (fun v w g t => (hχ g).trans (tors v w g t)) c.1.2
    conv_rhs => rw [← Prod.fst_mul_snd c, map_mul, map_mul, he, t, one_mul]
    simp only [MonoidHom.coe_mk, OneHom.coe_mk, map_prod, ha, e.apply_symm_apply]
    change ∏ i, χ (f (.ofAdd (Pi.single i (c.2.toAdd i)))) = _
    rw [← map_prod, ← map_prod, ← ofAdd_sum, Finset.univ_sum_single]; rfl
  refine ⟨a.comp S.toCl.toMonoidHom, (isCont_char_iff (χ := (a.comp S.toCl.toMonoidHom).toHomUnits)).2 fun k => ?_, fun g ⟨w, x, y⟩ => ?_,
    fun v w g t => ta ⟨S.toCl g, ?_⟩, fun g => ((ha _).trans (hχ g)).symm⟩
  · filter_upwards [((IsFiniteZpModule.isOpen_range_pow (p := p) S.LevelClassGroup k).preimage S.toCl.continuous).mem_nhds (x := 1) ⟨1, by simp⟩] with g ⟨c, (e : c ^ _ = S.toCl g)⟩
    change a (S.toCl g) - 1 ∈ _
    rw [← e, map_pow]
    exact pow_near hp (m.1 (ha c ▸ mχ c)) k
  · exact (congrArg a (show S.toCl g = 1 from (QuotientGroup.eq_one_iff g).2 (Subgroup.mem_sInf.2 fun U h => h.2.2.2 w x y))).trans a.map_one
  · rw [← S.artin_loc (S.isLevel.2 w) g t.1, S.loc_place]
    exact S.art.toMonoidHom.isOfFinOrder ((S.incl v).toMonoidHom.isOfFinOrder t.2)

end ArtinAllFields.EF.MC.FlagPathCongruence
